import Kalai.CutSchedule
import Kalai.Local
import Kalai.Seed

/-!
# A fourth power from three code letters and two local families

The second and third letters range over every compatible output.
It remains to pay for the first block and the final two blocks.
Both residual families fit into one lattice element.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r s : ℕ} (g : Grading L r)

private def localLog (S : Finset (Finset ℕ)) : ℝ :=
  ∑ C : g.Flag, Real.log (∑ M ∈ S, (C.outputs M).card)

private theorem joint (S : Finset (Finset ℕ)) (hr : r = 14*s)
    (hp : 0 < S.card) (hne : ∀ M ∈ S, M.Nonempty)
    (hv : ∀ M ∈ S, ∀ j ∈ M, 0 < j ∧ j ≤ 7*s) :
    g.localLog S + g.dual.localLog S ≤
      (g.flags:ℝ) * log (Fintype.card L - 1 : ℕ) := by
  unfold localLog
  rw [← Equiv.sum_comp g.reverseFlag
      (fun D => Real.log (∑ M ∈ S, (D.outputs M).card)), ← sum_add_distrib]
  have eq : (g.flags:ℝ) * log (Fintype.card L - 1 : ℕ) =
      ∑ _ : g.Flag, log (Fintype.card L - 1 : ℕ) := by simp [flags]
  rw [eq]
  apply sum_le_sum
  intro C _
  let D := g.reverseFlag C
  have b : 7*s ≤ r := by omega
  have e : D.get (r-7*s) = OrderDual.toDual (C.get (7*s)) := by
    rw [show D = g.reverseFlag C from rfl,g.reverse_get C (Nat.sub_le _ _),Nat.sub_sub_self b]
  have h := C.local_bound D S b e hne (by
    rw [show min (7*s) (r-7*s) = 7*s by omega]; exact hv)
  have hc : 0 < ∑ M ∈ S, ((C.outputs M).card : ℝ) := by exact_mod_cast g.total_pos C hp
  have hd : 0 < ∑ M ∈ S, ((D.outputs M).card : ℝ) := by exact_mod_cast g.dual.total_pos D hp
  rw [← log_mul hc.ne' hd.ne']
  exact log_le_log (mul_pos hc hd) (by exact_mod_cast h)

private theorem tail_cost (hr : r = 14*s) {S : Finset (Finset ℕ)}
    (hp : 0 < S.card)
    (hS : ∀ M ∈ S, (∀ j ∈ M, 0<j ∧ j≤7*s) ∧ M.card = 3*s ∧
      (M.filter (fun j => j ≤ s)).card = 0 ∧ (M.filter (fun j => j ≤ 3*s)).card ≤ s)
    (k : ℕ) (hk : k ≤ 2) :
    g.halfLog (schedule s) k + g.flags * log S.card ≤
      g.localLog S + g.flags * factLog (schedule s) k := by
  apply g.branch_family _ _ _ (schedule_mono s) (schedule_zero s) hp
  · intro M hM j hj
    have := (hS M hM).1 j hj
    omega
  · intro M hM
    exact ((schedule_mono s) hk).trans_eq ((schedule_two s).trans (hS M hM).2.1.symm)
  · intro M hM j hj
    obtain ⟨_,_,h1,h2⟩ := hS M hM
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simpa [through] using h1.le
    · simpa [through] using h2

private theorem costs (s : ℕ) :
    factLog (schedule s) 4 = log s.factorial + 3 * log (2*s).factorial := by
  norm_num [factLog, sum_range_succ,
    show 3*s-s=2*s by omega, show 5*s-3*s=2*s by omega, show 7*s-5*s=2*s by omega]
  ring

private theorem from_logs {F B N X Y : ℝ} (hf : 0 < F) (hb : 0 < B)
    (hn : 0 < N) (hx : 0 < X) (hy : 0 < Y)
    (h : F * log F + 2 * (F * log B) ≤
      F * (4 * log N) + 2 * (F * (log X + 3 * log Y))) :
    F * B ^ 2 ≤ N ^ 4 * X ^ 2 * Y ^ 6 := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hf.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  apply (mul_le_mul_iff_right₀ hf).mp
  norm_num
  linarith only [h]

/-- The finite quartic inequality at rank 14s. -/
theorem fourth_bound (hs : 0 < s) (hr : r = 14*s) :
    (g.flags:ℝ) * ((Nat.choose (2*s) s : ℝ) * Nat.choose (4*s) (2*s))^2 ≤
      ((Fintype.card L - 1 : ℕ) : ℝ)^4 * (s.factorial : ℝ)^2 * ((2*s).factorial : ℝ)^6 := by
  obtain ⟨S,hcard,hS⟩ := local_markings s hs
  have hp : 0 < S.card := hcard.symm ▸
    Nat.mul_pos (Nat.choose_pos (by omega : s ≤ 2*s)) (Nat.choose_pos (by omega : 2*s ≤ 4*s))
  have hne : ∀ M ∈ S, M.Nonempty := fun M h =>
    card_pos.mp (by rw [(hS M h).2.1]; omega)
  have hn : 0 < Fintype.card L - 1 := by
    have e : (⊥ : L) ≠ ⊤ := by
      intro eq
      have p := g.bot
      rw [eq,g.top] at p
      omega
    let : Nontrivial L := ⟨_,_,e⟩
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have cut := g.cut_four (schedule s) (schedule_mono _) (schedule_zero _)
    (by simpa using hs) ((schedule_eight s).trans hr.symm) (by rw [hr]; exact schedule_symm s)
  have fineStep := g.fine hs hr
  have coarseStep := g.dual.coarse hs hr
  have left := g.tail_cost hr hp hS 1 (by decide)
  have right := g.dual.tail_cost hr hp hS 2 le_rfl
  have combine := g.joint S hr hp hne (fun M h => (hS M h).1)
  rw [g.flags_dual] at right coarseStep
  rw [costs] at fineStep coarseStep
  unfold outLog at fineStep coarseStep
  rw [← Nat.cast_mul, ← hcard]
  apply from_logs (Nat.cast_pos.mpr g.flags_pos) (Nat.cast_pos.mpr hp)
    (Nat.cast_pos.mpr hn) (by positivity) (by positivity)
  linarith only [cut,fineStep,coarseStep,left,right,combine]

end Kalai.Grading
