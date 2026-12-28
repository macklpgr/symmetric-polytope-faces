import Kalai.Weighted
import Kalai.Cuts
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination

/-! Moving marks in order. The state records one bound for every prefix. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r : ℕ} (g : Grading L r)

def outLog (M : Finset ℕ) : ℝ := ∑ C : g.Flag, log (C.outputs M).card
def winLog (a b : ℕ) : ℝ := ∑ C : g.Flag, log (C.window a b).card
def factLog (c : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, log (c (j+1) - c j).factorial

theorem out_nonneg (M : Finset ℕ) : 0 ≤ g.outLog M :=
  sum_nonneg fun C _ => log_nonneg (by exact_mod_cast C.outputs_pos M)

private theorem empty_win (q : ℕ) : g.winLog q q = 0 := by
  apply sum_eq_zero
  intro C _
  have eq : C.window q q = {C} := by
    ext D
    rw [Flag.mem_window, mem_singleton]
    exact ⟨fun h => Flag.ext (fun j hj => h j hj (le_total j q)), by rintro rfl; simp⟩
  simp [eq]

def through (M : Finset ℕ) (q : ℕ) := (M.filter fun t => t ≤ q).card

structure Stage (r : ℕ) (A M : Finset ℕ) (a : ℕ) : Prop where
  valid : ∀ j ∈ M, 0 < j ∧ j ≤ r
  size : M.card = A.card
  init : ∀ j, 0 < j → j ≤ a → j ∈ M
  bound : ∀ q, through M q ≤ max a (through A q)

variable {a q i : ℕ} {A M : Finset ℕ}

theorem Stage.start (hv : ∀ j ∈ M, 0 < j ∧ j ≤ r)
    (hp : ∀ j, 0 < j → j ≤ a → j ∈ M) : Stage r M M a :=
  ⟨hv,rfl,hp,fun _ => le_max_right _ _⟩

private theorem next_mark (h : Stage r A M a) (ha : a < q) (hq : q ≤ A.card)
    (hb : through A q ≤ a) :
    ∃ i, q < i ∧ i ≤ r ∧ Move M a i ∧ Stage r A (shift M a i) (a+1) := by
  let S := M.filter (fun j => a < j)
  have ne : S.Nonempty := by
    by_contra hem
    have hs : M ⊆ Ioc 0 a := by
      intro j hj
      exact mem_Ioc.mpr ⟨(h.valid j hj).1, le_of_not_gt fun k => hem ⟨j,mem_filter.mpr ⟨hj,k⟩⟩⟩
    have := card_le_card hs
    rw [Nat.card_Ioc,h.size] at this
    omega
  let i := S.min' ne
  have hh : i ∈ S := S.min'_mem ne
  obtain ⟨hi,hlt⟩ := mem_filter.mp hh
  have lo (j) (hj : j ∈ M) (hl : a < j) : i ≤ j :=
    S.min'_le _ (mem_filter.mpr ⟨hj,hl⟩)
  have nq : q < i := by
    by_contra! he
    have sub : insert i (Ioc 0 a) ⊆ M.filter (fun t => t ≤ q) := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hu
      · exact mem_filter.mpr ⟨hi, he⟩
      obtain ⟨l,u⟩ := mem_Ioc.mp hu
      exact mem_filter.mpr ⟨h.init j l u, u.trans ha.le⟩
    have bd := (card_le_card sub).trans (h.bound q)
    rw [card_insert_of_notMem (by simp [hlt.not_ge]), Nat.card_Ioc] at bd
    omega
  have gap (j) (hj : a < j) (hj' : j < i) : j ∉ M :=
    fun e => hj'.not_ge (lo _ e hj)
  refine ⟨i,nq,(h.valid _ hi).2,⟨h.init,gap,hi⟩,?_,?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with hj|hj
    · have := (h.valid _ hi).2
      omega
    exact h.valid _ (mem_erase.mp hj).2
  · have hni : a+1 ∉ M.erase i := by
      intro hk
      obtain ⟨hd,hm⟩ := mem_erase.mp hk
      exact gap _ (by omega) (by omega) hm
    rw [shift,card_insert_of_notMem hni,card_erase_of_mem hi,h.size]
    omega
  · intro j hl hu
    apply mem_insert.mpr
    rcases hu.eq_or_lt with he|he
    · exact .inl he
    exact .inr (mem_erase.mpr ⟨by omega, h.init j hl (by omega)⟩)
  · intro b
    by_cases hl : i ≤ b
    · have hi' : i ∈ M.filter (fun t => t ≤ b) := mem_filter.mpr ⟨hi,hl⟩
      have sub : ((shift M a i).filter (fun t => t ≤ b)) ⊆
          insert (a+1) ((M.filter (fun t => t ≤ b)).erase i) := by
        intro j hj
        obtain ⟨p,u⟩ := mem_filter.mp hj
        exact mem_insert.mpr ((mem_insert.mp p).imp_right fun v =>
          mem_erase.mpr ⟨(mem_erase.mp v).1,mem_filter.mpr ⟨(mem_erase.mp v).2,u⟩⟩)
      have k := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_erase_of_mem hi'] at k
      have pp := card_pos.mpr (show (M.filter fun t => t ≤ b).Nonempty from ⟨_,hi'⟩)
      have f := h.bound b
      unfold through at f ⊢
      omega
    · have sub : ((shift M a i).filter (fun t => t ≤ b)) ⊆ Ioc 0 (a+1) := by
        intro j hj
        obtain ⟨p,u⟩ := mem_filter.mp hj
        apply mem_Ioc.mpr
        rcases mem_insert.mp p with e|e
        · omega
        have m := (mem_erase.mp e).2
        exact ⟨(h.valid j m).1, by by_contra! hh; exact gap _ (by omega) (by omega) m⟩
      have := card_le_card sub
      rw [Nat.card_Ioc] at this
      unfold through
      omega

private theorem move_block {a : ℕ} {M : Finset ℕ} (h : Stage r A M a) (ha : a ≤ q) (hq : q ≤ A.card)
    (hb : through A q ≤ a) :
    ∃ N, Stage r A N q ∧ g.outLog N + g.winLog a q ≤
      g.outLog M + g.flags * log (q-a).factorial := by
  rcases ha.eq_or_lt with e|l
  · subst a
    exact ⟨M,h, by simp [g.empty_win]⟩
  obtain ⟨i,hqi,hi,hm,hs⟩ := next_mark h l hq hb
  obtain ⟨N,hn,bd⟩ := move_block hs (by omega : a+1 ≤ q) hq (by omega)
  have he : log (q-a).factorial = log (q-a : ℕ) + log (q-(a+1)).factorial := by
    conv => lhs; rw [show q-a = (q-(a+1))+1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show q-(a+1)+1 = q-a by omega]
    exact log_mul (by exact_mod_cast (show q-a ≠ 0 by omega)) (by positivity)
  have h1 : g.outLog (shift M a i) + g.winLog a q ≤
      g.outLog M + g.winLog (a+1) q + g.flags * log (q-a : ℕ) :=
    g.single_move hm l hqi.le hi
  refine ⟨N,hn,?_⟩
  rw [he,mul_add]
  linarith only [bd,h1]
termination_by q-a
decreasing_by omega

/-- A pass through any consecutive group of blocks. -/
theorem branch (c : ℕ → ℕ) (k n : ℕ) (hc : Monotone c)
    (hv : ∀ j ∈ A, 0 < j ∧ j ≤ r) (hp : ∀ j, 0 < j → j ≤ c k → j ∈ A)
    (hk : k ≤ n) (hs : c n ≤ A.card)
    (hb : ∀ j, k ≤ j → j < n → through A (c (j+1)) ≤ c j) :
    g.halfLog c n - g.halfLog c k ≤
      g.outLog A + g.flags * (factLog c n - factLog c k) := by
  suffices ∃ M, Stage r A M (c n) ∧
      g.outLog M + (g.halfLog c n - g.halfLog c k) ≤
        g.outLog A + g.flags * (factLog c n - factLog c k) by
    obtain ⟨M,_,b⟩ := this
    linarith only [g.out_nonneg M,b]
  induction n,hk using Nat.le_induction with
  | base => exact ⟨A,Stage.start hv hp,by simp⟩
  | succ m hm ih =>
    obtain ⟨M,hM,b⟩ := ih ((hc (Nat.le_succ m)).trans hs)
      (fun j hj hl => hb j hj (by omega))
    obtain ⟨N,hN,d⟩ := g.move_block hM (hc (Nat.le_succ m)) hs (hb m hm (by omega))
    refine ⟨N,hN,?_⟩
    have eq : g.halfLog c (m+1) = g.halfLog c m + g.winLog (c m) (c (m+1)) :=
      sum_range_succ _ _
    rw [eq,show factLog c (m+1) = factLog c m + log (c (m+1)-c m).factorial from
      sum_range_succ _ _]
    linarith only [b,d]

theorem total_pos (C : g.Flag) {S : Finset (Finset ℕ)} (hs : 0 < S.card) :
    0 < ∑ M ∈ S, (C.outputs M).card :=
  sum_pos (fun M _ => C.outputs_pos M) (card_pos.mp hs)

private theorem means (C : g.Flag) (S : Finset (Finset ℕ)) (hs : 0 < S.card) :
    ∑ M ∈ S, log (C.outputs M).card ≤
      (S.card : ℝ) * (log (∑ M ∈ S, (C.outputs M).card) - log S.card) := by
  let T : ℝ := ↑(∑ M ∈ S, (C.outputs M).card)
  have ht : 0 < T := Nat.cast_pos.mpr (g.total_pos C hs)
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hs
  have z := sum_log_rel S (fun M => ((C.outputs M).card : ℝ)) (fun _ => T / S.card)
    (fun M _ => Nat.cast_pos.mpr (C.outputs_pos _)) (fun _ _ => div_pos ht hp) (by
      simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
      change T * (T * (S.card : ℝ)⁻¹)⁻¹ ≤ _
      rw [mul_inv_rev,inv_inv,mul_comm,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one])
  rw [sum_const,nsmul_eq_mul,log_div ht.ne' hp.ne'] at z
  simpa only [T,Nat.cast_sum] using z

theorem branch_family (c : ℕ → ℕ) (n : ℕ) (S : Finset (Finset ℕ))
    (hc : Monotone c) (hz : c 0 = 0) (hs : 0 < S.card)
    (hv : ∀ M ∈ S, ∀ j ∈ M, 0 < j ∧ j ≤ r)
    (hk : ∀ M ∈ S, c n ≤ M.card)
    (hb : ∀ M ∈ S, ∀ j<n, through M (c (j+1)) ≤ c j) :
    g.halfLog c n + g.flags * Real.log S.card ≤
      (∑ C : g.Flag, Real.log (∑ M ∈ S, (C.outputs M).card)) + g.flags * factLog c n := by
  have one (M) (hM : M ∈ S) : g.halfLog c n ≤ g.outLog M + g.flags * factLog c n := by
    have b := g.branch c 0 n hc (hv M hM) (fun j hj h => by omega)
      (Nat.zero_le n) (hk M hM) (fun j _ l => hb M hM j l)
    simpa only [halfLog,factLog,range_zero,sum_empty,sub_zero] using b
  have b := sum_le_sum one
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
  have u := sum_le_sum (s := univ) (fun C (_ : C ∈ (univ : Finset g.Flag)) => g.means C S hs)
  rw [sum_comm, ← mul_sum, sum_sub_distrib, sum_const, card_univ,nsmul_eq_mul] at u
  change (∑ M ∈ S, g.outLog M) ≤ (S.card : ℝ) *
    ((∑ C : g.Flag, Real.log (∑ M ∈ S, (C.outputs M).card)) - g.flags * log S.card) at u
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs : 0 < (S.card : ℝ))
  linarith only [b,u]

end Kalai.Grading
