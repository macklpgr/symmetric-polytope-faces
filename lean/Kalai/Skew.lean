import Kalai.Entropy
import Kalai.SkewData
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! A two-sided separation bound on classes of colored flags. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Skew
variable {I V K : Type*} [Fintype I] [Fintype V] [Fintype K]

def Separated (f : I → K) (S A : I → Finset V) : Prop :=
  ∀ i j, i ≠ j → f i = f j →
    (∃ v ∈ A i, v ∉ S j) ∨ (∃ v ∈ A j, v ∉ S i)

private def weight (b : V → ℝ) (s a : Finset V) (v : V) (x : Bool) : ℝ :=
  if x then (if v ∈ s then 1-b v else 0) else (if v ∈ a then 0 else b v)

def prob (b : V → ℝ) (s a : Finset V) : ℝ :=
  ∏ v, if v ∈ a then 1-b v else if v ∈ s then 1 else b v

private theorem prob_eq (b : V → ℝ) {s a : Finset V} (ha : a ⊆ s) :
    prob b s a = ∑ x : V → Bool, ∏ v, weight b s a v (x v) := by
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (weight b s a)]
  apply prod_congr rfl
  intro v _
  rw [Fintype.sum_bool]
  by_cases h : v ∈ a
  · simp [weight,h,ha h]
  · by_cases e : v ∈ s <;> simp [weight,h,e]

theorem prob_sum (f : I → K) (S A : I → Finset V)
    (ha : ∀ i, A i ⊆ S i) (sep : Separated f S A)
    (b : V → ℝ) (hb : ∀ v, 0 < b v) (hu : ∀ v, b v < 1) :
    ∑ i, prob b (S i) (A i) ≤ Fintype.card K := by
  let w (v : V) (x : Bool) := if x then 1-b v else b v
  have hw (v : V) (x : Bool) : 0 ≤ w v x := by
    unfold w; split
    · exact sub_nonneg.mpr (hu v).le
    · exact (hb v).le
  have full : ∑ x : V → Bool, ∏ v, w v (x v) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) w]
    simp [w]
  rw [← sum_fiberwise univ f]
  calc
    _ ≤ ∑ _k : K, (1:ℝ) := by
      apply sum_le_sum
      intro k _
      simp_rw [fun i => prob_eq b (ha i)]
      rw [sum_comm, ← full]
      apply sum_le_sum
      intro x _
      let W (i : I) := ∏ v, weight b (S i) (A i) v (x v)
      have excl (i j : I) (hi : W i ≠ 0) (hj : W j ≠ 0) (v : V)
          (e : v ∈ A i) (g : v ∉ S j) : False := by
        cases h : x v
        · exact hi (prod_eq_zero (mem_univ v) (by simp [weight,h,e]))
        · exact hj (prod_eq_zero (mem_univ v) (by simp [weight,h,g]))
      by_cases e : ∃ i, f i = k ∧ W i ≠ 0
      · obtain ⟨i,hi,wi⟩ := e
        rw [sum_eq_single_of_mem i (by simp [hi])]
        · apply prod_le_prod₀
          · intro v _
            unfold weight
            split <;> split <;> first | exact le_rfl | exact sub_nonneg.mpr (hu v).le | exact (hb v).le
          · intro v _
            cases h : x v <;> simp [w,weight] <;> split <;>
              first | exact le_rfl | exact sub_nonneg.mpr (hu v).le | exact (hb v).le
        · intro j hj hji
          by_contra wj
          rcases sep i j (Ne.symm hji) (hi.trans (mem_filter.mp hj).2.symm) with
            ⟨v,h1,h2⟩|⟨v,h1,h2⟩
          · exact excl i j wi wj v h1 h2
          · exact excl j i wj wi v h1 h2
      · rw [sum_eq_zero (fun i h => by
          by_contra ne
          exact e ⟨i,(mem_filter.mp h).2,ne⟩)]
        exact prod_nonneg fun v _ => hw _ _
    _ = _ := by simp

private theorem prob_pos (b : V → ℝ) (hb : ∀ v, 0 < b v) (hu : ∀ v, b v < 1)
    (S A : Finset V) : 0 < prob b S A := by
  apply prod_pos
  intro v _
  split
  · exact sub_pos.mpr (hu v)
  · split <;> first | exact one_pos | exact hb v

private theorem prob_log (b : V → ℝ) (hb : ∀ v, 0 < b v) (hu : ∀ v, b v < 1)
    {S A : Finset V} (ha : A ⊆ S) :
    log (prob b S A) = ∑ v ∈ A, log (1-b v) + (∑ v, log (b v)) - ∑ v ∈ S, log (b v) := by
  unfold prob
  have ite (Y : Finset V) (g : V → ℝ) : (∑ v ∈ Y, g v) = ∑ v, if v ∈ Y then g v else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [log_prod, ite A, ite S, ← sum_add_distrib, ← sum_sub_distrib]
  · apply sum_congr rfl
    intro v _
    by_cases h : v ∈ A
    · simp [h,ha h]
    · by_cases e : v ∈ S <;> simp [h,e]
  · intro v _
    split
    · exact (sub_pos.mpr (hu v)).ne'
    · split <;> first | exact one_ne_zero | exact (hb v).ne'

private theorem log_total [Nonempty I] (n : ℕ) (P : I → ℝ)
    (hp : ∀ i, 0 < P i) (hs : ∑ i, P i ≤ n.factorial) :
    (Fintype.card I:ℝ) * log ((Fintype.card I:ℝ) / n.factorial) ≤ -∑ i, log (P i) := by
  have c : 0 < (Fintype.card I:ℝ) := by positivity
  have f : 0 < (n.factorial:ℝ) := by positivity
  have h := sum_log_rel univ P (fun _ => (n.factorial:ℝ) / Fintype.card I)
    (fun i _ => hp i) (by intros; positivity) (by
      simp_rw [div_eq_mul_inv (P _)]
      rw [← sum_mul, ← div_eq_mul_inv,card_univ,div_le_iff₀ (by positivity),mul_div_cancel₀ _ c.ne']
      exact hs)
  rw [sum_const,card_univ,nsmul_eq_mul, ← inv_div, log_inv,mul_neg] at h
  linarith


/-- Entropy upper bound for a flag code, using only its two separation
properties, size and total score. -/
theorem entropy [Nonempty I] [DecidableEq V] (n : ℕ)
    (f : I → K) (S A : I → Finset V) (colors : Fintype.card K ≤ n.factorial)
    (ha : ∀ i, A i ⊆ S i) (sz : ∀ i, (S i).card = n)
    (pos : Separated f S A) (neg : Separated f S (fun i => S i \ A i))
    (z : V → ℝ) (hz : ∀ v, 0 < z v) (hz' : ∀ v, z v ≤ 1) (mass : ∑ v, z v = n)
    (score : (Fintype.card I:ℝ) * (∑ v, z v * log (z v)) ≤
      ∑ i, ∑ v ∈ S i, log (z v))
    {κ a : ℝ} (hk : 0 < 1+κ) (major : Majorant κ a) :
    log ((Fintype.card I:ℝ) / n.factorial) ≤
      a*n - (1+κ)*(∑ v, z v * log (z v)) := by
  let m := 1+κ
  let b (v : V) := exp (-(m*z v))
  have hb (v) : 0 < b v := exp_pos _
  have hu (v) : b v < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hk (hz v)))
  have logb (v) : log (b v) = -(m*z v) := log_exp _
  have total : ∑ v, log (b v) = -(m*n) := by
    simp_rw [logb]
    rw [sum_neg_distrib, ← mul_sum,mass]
  let B (i) := S i \ A i
  have aux (T : I → Finset V) (h : ∀ i, T i ⊆ S i) (s : Separated f S T) :
      (Fintype.card I:ℝ) * log ((Fintype.card I:ℝ) / n.factorial) ≤
        -∑ i, log (prob b (S i) (T i)) :=
    log_total n _ (fun i => prob_pos b hb hu (S i) (T i))
      ((prob_sum _ _ _ h s b hb hu).trans (by exact_mod_cast colors))
  have sub (i) : B i ⊆ S i := sdiff_subset
  have per (i) : -(log (prob b (S i) (A i)) + log (prob b (S i) (B i))) ≤
      2*(a*n-m*∑ v ∈ S i, log (z v)) := by
    rw [prob_log b hb hu (ha i),prob_log b hb hu (sub i),total]
    have h := sum_le_sum (s := S i) (fun v _ => major (z v) (hz v) (hz' v))
    change (∑ v ∈ S i, (m+m*log (z v)+ (-(m*z v))-1/2*log (1-b v))) ≤ _ at h
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,sz,nsmul_eq_mul,← mul_sum] at h
    have h' := sum_sdiff (f := fun v => log (1-b v)) (ha i)
    unfold B
    simp_rw [logb]
    linarith only [h,h']
  have h := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I:ℝ) by positivity)
  change _ ≤ _ * (a*n-m*_ )
  linarith only [h,aux A ha pos,aux B sub neg,mul_le_mul_of_nonneg_left score hk.le]

end Kalai.Skew
