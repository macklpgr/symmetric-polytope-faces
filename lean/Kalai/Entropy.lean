import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary averaging over a finite partition. -/

noncomputable section
open Finset
open scoped Classical

namespace Kalai
variable {α : Type*}

/-- Sum an inequality known on each class of a partition. -/
theorem sum_on_classes [Fintype α] (w : α → Finset α)
    (self : ∀ x, x ∈ w x) (same : ∀ x y, y ∈ w x → w y = w x)
    (f g : α → ℝ) (h : ∀ x, ∑ y ∈ w x, f y ≤ ∑ y ∈ w x, g y) :
    ∑ y, f y ≤ ∑ y, g y := by
  have eq (x : α) : univ.filter (fun y => w y = w x) = w x := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun he => he ▸ self y, same x y⟩
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image w)
    (g := w) (fun i hi => mem_image_of_mem w hi) f,
    ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image w)
    (g := w) (fun i hi => mem_image_of_mem w hi) g]
  apply sum_le_sum
  intro z hz
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  rw [eq]
  exact h x

theorem sum_log_rel (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) (hg : ∀ x ∈ s, 0 < g x)
    (hs : ∑ x ∈ s, f x / g x ≤ s.card) :
    ∑ x ∈ s, Real.log (f x) ≤ ∑ x ∈ s, Real.log (g x) := by
  rw [← sub_nonpos, ← sum_sub_distrib]
  refine le_trans (b := ∑ x ∈ s, (f x / g x - 1)) (sum_le_sum ?_) ?_
  · intro x hx
    rw [← Real.log_div (hf x hx).ne' (hg x hx).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hf x hx) (hg x hx))
  · simpa [sum_sub_distrib] using sub_nonpos.mpr hs

end Kalai
