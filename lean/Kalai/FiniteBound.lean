import Kalai.Branch
import Kalai.Seed
import Kalai.Counting
import Kalai.Local

/-!
# Six-face inequality for sixteen blocks

The blocks have lengths x, fourteen copies of y, and x.
Four faces encode the cuts. Two independently chosen marking families
control the remaining flag counts, one from either end of the flag.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Kalai.Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}

theorem Flag.sum_outputs_bound {g : Grading L r} (C : g.Flag)
    (S : Finset (Finset ℕ)) (hv : ∀ M ∈ S, ∀ j ∈ M, 0 < j ∧ j ≤ r)
    (hne : ∀ M ∈ S, M.Nonempty) :
    (∑ M ∈ S, (C.outputs M).card) ≤ Fintype.card L - 1 := by
  rw [← C.card_outputs_union S hv, ← card_univ, ← card_erase_of_mem (mem_univ (⊥ : L))]
  apply card_le_card
  intro X hX
  obtain ⟨M, hm, hx⟩ := mem_biUnion.mp hX
  obtain ⟨j,hj⟩ := hne M hm
  exact mem_erase.mpr ⟨Flag.output_ne_bot hx (hv M hm j hj).1 (hv M hm j hj).2 hj,mem_univ _⟩

private theorem cap (g : Grading L r) (S : Finset (Finset ℕ)) (hs : 0 < S.card)
    (hv : ∀ M ∈ S, ∀ j ∈ M, 0 < j ∧ j ≤ r) (hne : ∀ M ∈ S, M.Nonempty) :
    (∑ C : g.Flag, log (∑ M ∈ S, (C.outputs M).card)) ≤
    (g.flags : ℝ) * log (Fintype.card L - 1 : ℕ) := by
  have h (C : g.Flag) :
      log (∑ M ∈ S, (C.outputs M).card) ≤ log (Fintype.card L - 1 : ℕ) := by
    apply log_le_log
    · exact_mod_cast sum_pos (fun M _ => C.outputs_pos M) (card_pos.mp hs)
    · exact_mod_cast C.sum_outputs_bound S hv hne
  simpa [flags] using sum_le_sum (s := univ) (fun C _ => h C)

private def ends (x y j : ℕ) : ℕ :=
  if j = 0 then 0 else if j < 16 then (j-1)*y+x else 2*(7*y+x)

private theorem ends_mono (x y : ℕ) : Monotone (ends x y) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i = 0
  · simp [ends,h]
  by_cases hi : i+1 < 16
  · simp only [ends,ite_eq_right h,ite_eq_left (show i < 16 by omega),
      ite_eq_right (show i+1 ≠ 0 by omega),ite_eq_left hi]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right y (by omega)) x
  by_cases hi' : i = 15
  · subst i
    simp [ends]
    omega
  simp [ends,h,show ¬ i < 16 by omega,hi]

private theorem ends_symm (x y : ℕ) (j : ℕ) (hj : j ≤ 8) :
    ends x y (8+8-j) = 2*(7*y+x) - ends x y j := by
  by_cases h : j = 0
  · simp [ends,h]
  simp only [ends,ite_eq_right h,ite_eq_left (show j < 16 by omega),
    ite_eq_right (show 8+8-j ≠ 0 by omega),ite_eq_left (show 8+8-j < 16 by omega)]
  have he : (8+8-j-1)*y+(j-1)*y = 14*y := by
    rw [← Nat.add_mul,show 8+8-j-1+(j-1) = 14 by omega]
  omega

private theorem ends_fact (x y : ℕ) :
    factLog (ends x y) 8 = 7*log y.factorial + log x.factorial := by
  rw [factLog,show 8 = 7+1 from rfl,sum_range_succ']
  have diff (i : ℕ) (hi : i ∈ range 7) :
      ends x y (i+1+1) - ends x y (i+1) = y := by
    have := mem_range.mp hi
    simp only [ends, ite_eq_right (show i+1+1 ≠ 0 by omega),
      ite_eq_right (show i+1 ≠ 0 by omega),ite_eq_left (show i+1+1 < 16 by omega),
      ite_eq_left (show i+1 < 16 by omega),Nat.add_sub_cancel,Nat.succ_mul]
    omega
  rw [sum_congr rfl (fun i hi => congrArg (fun t : ℕ => log t.factorial) (diff i hi))]
  simp [ends]

private theorem mark_bound {x y j : ℕ} {M : Finset ℕ} (hy : x ≤ y) (hj : j < 8)
    (hb : (M.filter (fun t => t ≤ j*y+x)).card ≤ j*y+x-y) :
    through M (ends x y (j+1)) ≤ ends x y j := by
  have e : ends x y (j+1) = j*y+x := by
    simp [ends,show j+1<16 by omega]
  rw [e,through]
  apply hb.trans
  cases j with
  | zero => simp [ends,Nat.sub_eq_zero_of_le hy]
  | succ i =>
    simp [ends,show i+1<16 by omega,Nat.succ_mul]
    omega

private theorem six_from_log {F B N X Y : ℝ} (hf : 0 < F) (hb : 0 < B)
    (hn : 0 < N) (hx : 0 < X) (hy : 0 < Y)
    (h : F * log F + 2 * (F * log B) ≤
      F * (6 * log N) + 2 * (F * (7 * log Y + log X))) :
    F * B ^ 2 ≤ N ^ 6 * X ^ 2 * Y ^ 14 := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hf.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  apply (mul_le_mul_iff_right₀ hf).mp
  norm_num
  linarith only [h]

/-- Six-face bound for all positive endpoint lengths x ≤ y. -/
theorem finite_bound {x y : ℕ} (g : Grading L r) (hx : 0 < x) (hy : x ≤ y)
    (hr : r = 2*(7*y+x)) :
    (g.flags : ℝ) * (((Nat.choose y x : ℝ) * Nat.choose (2*(7*y+x)-(x+y)) (7*y))^2) ≤
    ((Fintype.card L - 1 : ℕ) : ℝ)^6 * (x.factorial : ℝ)^2 * (y.factorial : ℝ)^14 := by
  subst r
  obtain ⟨S, hcard, hS⟩ := block_markings x y 7 (by decide)
  have hs : 0 < S.card := by
    rw [hcard]
    exact Nat.mul_pos (Nat.choose_pos hy) (Nat.choose_pos (by omega))
  have hv := fun M h => (hS M h).1
  have hk : ∀ M ∈ S, ends x y 8 ≤ M.card := by
    intro M hm
    rw [(hS M hm).2.1]
    simp [ends]
  have hne : ∀ M ∈ S, M.Nonempty := by
    intro M hm
    apply card_pos.mp
    rw [(hS M hm).2.1]
    omega
  have hb : ∀ M ∈ S, ∀ j < 8, through M (ends x y (j+1)) ≤ ends x y j :=
    fun M hm j hj => mark_bound hy hj ((hS M hm).2.2 j)
  have hn : 0 < Fintype.card L - 1 := by
    let C : g.Flag := Classical.arbitrary _
    exact lt_of_lt_of_le (sum_pos (fun M _ => C.outputs_pos M) (card_pos.mp hs))
      (C.sum_outputs_bound S hv hne)
  have hc := ends_mono x y
  have hz : ends x y 0 = 0 := by simp [ends]
  have cut := g.cut_symm 4 8 (ends x y) hc hz (by simpa [ends] using hx)
    (by simp [ends]) (by decide) (ends_symm x y) g.flags_pos
  have left := g.branch_family (ends x y) 8 S hc hz hs hv hk hb
  have right := g.dual.branch_family (ends x y) 8 S hc hz hs hv hk hb
  have Lcap := cap g S hs hv hne
  have Rcap := cap g.dual S hs hv hne
  rw [g.flags_dual,Fintype.card_orderDual] at Rcap
  rw [g.flags_dual] at right
  rw [ends_fact] at left right
  rw [← Nat.cast_mul, ← hcard]
  refine six_from_log (Nat.cast_pos.mpr g.flags_pos) (Nat.cast_pos.mpr hs)
    (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
  norm_num at cut
  linarith only [left,right,cut,Lcap,Rcap]

end Kalai.Grading
