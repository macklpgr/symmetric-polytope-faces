import Kalai.Marking
import Kalai.Entropy
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Coding chains of cuts

For 2^b consecutive blocks, possibly of different lengths, b nonbottom
elements suffice to recover all the cut faces. Splitting a flag across
all its cuts embeds every fixed-code fiber into a product of windows.
-/

noncomputable section
open Finset
open scoped Classical

namespace Kalai.Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ} (g : Grading L r)

def oddBlocks (r : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  (range (r+1)).filter fun j => ∃ k, c (2*k) < j ∧ j ≤ c (2*k+1)

theorem oddBlocks_iff {c : ℕ → ℕ} (hc : Monotone c) {j k : ℕ}
    (hl : c (2*k) < j) (hu : j ≤ c (2*k+2)) (hj : j ≤ r) :
    j ∈ oddBlocks r c ↔ j ≤ c (2*k+1) := by
  constructor
  · intro h
    obtain ⟨i,hi,hi'⟩ := (mem_filter.mp h).2
    have hik : i ≤ k := by
      by_contra! hn
      exact (hu.trans (hc (by omega : 2*k+2 ≤ 2*i))).not_gt hi
    exact hi'.trans (hc (by omega))
  exact fun h => mem_filter.mpr ⟨mem_range.mpr (by omega), k, hl, h⟩

/-- Binary encoding of all ranks in a chain of cuts. The first block
is taken nonempty so that every code symbol is a nonbottom element. -/
theorem encode (b : ℕ) (c : ℕ → ℕ) (hc : Monotone c) (h₀ : c 0 = 0)
    (h₁ : 0 < c 1) (hr : c (2^b) = r) :
    ∃ code : g.Flag → Fin b → {x : L // x ≠ ⊥}, ∀ C D, code C = code D →
      ∀ j, j ≤ 2^b → C.get (c j) = D.get (c j) := by
  induction b generalizing c with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i, fun C D _ j hj => ?_⟩
    rw [pow_zero] at hj hr
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simp [h₀]
    simp [hr]
  | succ b ih =>
    rw [pow_succ'] at hr
    have hb : 0 < (2:ℕ)^b := Nat.two_pow_pos b
    obtain ⟨code,p⟩ := ih (fun j => c (2*j))
      (fun _ _ h => hc (Nat.mul_le_mul_left _ h)) (by simpa using h₀)
      (h₁.trans_le (hc (by omega))) hr
    let M := oddBlocks r c
    have hi : 1 ≤ r := by have := hc (show 1 ≤ 2 * 2^b by omega); omega
    have hM : 1 ∈ M :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), 0, by simp [h₀], h₁⟩
    have hp (C : g.Flag) := card_pos.mp (C.outputs_pos M)
    let x (C : g.Flag) : {x : L // x ≠ ⊥} :=
      ⟨(hp C).choose, Flag.output_ne_bot (hp C).choose_spec Nat.zero_lt_one hi hM⟩
    refine ⟨fun C => Fin.cons (x C) (code C), ?_⟩
    intro C D he j hj
    have he₁ : x C = x D := by simpa using congrFun he 0
    have he₂ : code C = code D := by
      funext t; simpa using congrFun he t.succ
    have heven := p C D he₂
    rw [pow_succ'] at hj
    obtain ⟨k,hk⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j/2, by omega⟩
    rcases hk with rfl|rfl
    · exact heven k (by omega)
    have hl : c (2*k+2) ≤ r := (hc (by omega : 2*k+2 ≤ 2*2^b)).trans_eq hr
    have hdec (E : g.Flag) :
        E.get (c (2*k)) ⊔ ((x E).val ⊓ E.get (c (2*k+2))) = E.get (c (2*k+1)) :=
      Flag.decode (hp E).choose_spec (hc (by omega)) (hc (by omega)) hl
        (fun _ h h' => oddBlocks_iff hc h h' (h'.trans hl))
    have hleft := heven k (by omega)
    have hright := heven (k+1) (by omega)
    rw [show 2*(k+1)=2*k+2 by omega] at hright
    rw [← hdec C,← hdec D,he₁,hleft,hright]

/-- Sum of the logarithms of the numbers of fillings, over the
first n blocks and all complete flags. -/
def halfLog (c : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ C : g.Flag, Real.log (C.window (c j) (c (j+1))).card

end Kalai.Grading
