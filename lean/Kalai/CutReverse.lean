import Kalai.Cuts

/-! Reversal of a flag exchanges the two halves of a symmetric subdivision. -/

noncomputable section
open Finset
open scoped Classical
namespace Kalai.Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ} (g : Grading L r)

private def rev (C : g.Flag) : g.dual.Flag :=
  Flag.ofFun (fun i => OrderDual.toDual (C.get (r-i)))
    (fun i _ => C.mono (by omega : r-(i+1) ≤ r-i))
    (by
      intro i hi
      change r - g.rk (C.get (r-i)) = i
      rw [C.rank (Nat.sub_le _ _), Nat.sub_sub_self hi])

private theorem rev_get (C : g.Flag) {i : ℕ} (hi : i ≤ r) :
    (g.rev C).get i = OrderDual.toDual (C.get (r-i)) := Flag.ofFun_get hi

private def unrev (D : g.dual.Flag) : g.Flag :=
  Flag.ofFun (fun i => OrderDual.ofDual (D.get (r-i)))
    (fun i _ => D.mono (by omega : r-(i+1) ≤ r-i))
    (by
      intro i hi
      have h := D.rank (Nat.sub_le r i)
      change r - g.rk (OrderDual.ofDual (D.get (r-i))) = r - i at h
      have h' := g.le_rank (OrderDual.ofDual (D.get (r-i)))
      omega)

private theorem unrev_get (D : g.dual.Flag) {i : ℕ} (hi : i ≤ r) :
    (g.unrev D).get i = OrderDual.ofDual (D.get (r-i)) := Flag.ofFun_get hi

/-- Reversing all ranks, including the top and bottom. -/
def reverseFlag : g.Flag ≃ g.dual.Flag where
  toFun := g.rev
  invFun := g.unrev
  left_inv C := by
    apply Flag.ext
    intro i hi
    rw [unrev_get _ _ hi, rev_get _ _ (Nat.sub_le _ _), Nat.sub_sub_self hi]
    rfl
  right_inv D := by
    apply Flag.ext
    intro i hi
    rw [rev_get _ _ hi, unrev_get _ _ (Nat.sub_le _ _), Nat.sub_sub_self hi]
    rfl

theorem reverse_get (C : g.Flag) {i : ℕ} (hi : i ≤ r) :
    (g.reverseFlag C).get i = OrderDual.toDual (C.get (r-i)) := g.rev_get C hi

variable [Fintype L]

theorem flags_dual : g.dual.flags = g.flags := Fintype.card_congr g.reverseFlag.symm

theorem window_reverse (C : g.Flag) {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) :
    ((g.reverseFlag C).window a b).card = (C.window (r-b) (r-a)).card := by
  have iff (D : g.Flag) :
      g.reverseFlag D ∈ (g.reverseFlag C).window a b ↔ D ∈ C.window (r-b) (r-a) := by
    rw [Flag.mem_window, Flag.mem_window]
    constructor
    · intro h j hj hu
      have e := h (r-j) (Nat.sub_le _ _) (by omega)
      rw [reverse_get _ _ (Nat.sub_le _ _), reverse_get _ _ (Nat.sub_le _ _),
          Nat.sub_sub_self hj] at e
      exact e
    · intro h j hj hu
      rw [reverse_get _ _ hj, reverse_get _ _ hj, h _ (Nat.sub_le _ _) (by omega)]
  symm
  refine card_bij (fun D _ => g.reverseFlag D)
    (fun D h => (iff D).mpr h) (fun _ _ _ _ he => g.reverseFlag.injective he) ?_
  intro E he
  obtain ⟨D,rfl⟩ := g.reverseFlag.surjective E
  exact ⟨D,(iff D).mp he,rfl⟩

/-- Pair the second half with the reversed first half. -/
theorem halfLog_split (c : ℕ → ℕ) (n : ℕ) (hc : Monotone c) (hr : c (n+n) = r)
    (hs : ∀ j, j ≤ n → c (n+n-j) = r - c j) :
    g.halfLog c (n+n) = g.halfLog c n + g.dual.halfLog c n := by
  unfold halfLog
  rw [sum_range_add]
  congr 1
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [← Equiv.sum_comp g.reverseFlag]
  apply sum_congr rfl
  intro C _
  have ha : c j ≤ r := (hc (show j ≤ n+n by omega)).trans_eq hr
  have hb : c (j+1) ≤ r := (hc (show j+1 ≤ n+n by omega)).trans_eq hr
  rw [show n + (n - 1 - j) = n+n-(j+1) by omega,
      show n+n-(j+1)+1 = n+n-j by omega, hs _ h, hs _ h.le, g.window_reverse C ha hb]

end Kalai.Grading

