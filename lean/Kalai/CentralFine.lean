import Kalai.FineFinal
import Kalai.FineGrid

/-! The 296-step flag comparison, applied to all centrally symmetric polytopes. -/

noncomputable section
open Set Module Real
namespace Kalai

theorem Skew.Model.fine {U L : ℝ} (m : Skew.Model U L) (low : log 2 ≤ U) :
    log 2.4028988 < L := by
  obtain ⟨_,p⟩ := m.extract
  exact Skew.Fine.finish p low (Skew.Fine.grid p)

namespace Hull
open Kalai.Skew
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : ℕ}

/-- Flag-to-face comparison before using symmetry. -/
theorem skew_sharp_fine [FiniteDimensional ℝ E]
    (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
    (hint : (interior P).Nonempty) (dim : finrank ℝ E = d) (hd : 0 < d)
    (hlow : 2^d * d.factorial ≤ Nat.card (ProperFlags P d)) :
    (2.4028988:ℝ)^d < ordinaryCount P := by
  apply skew_consequence poly hint dim hd (w:=2) (by norm_num) (by norm_num)
    (by exact_mod_cast hlow)
  exact fun m h => m.fine h

/-- Strict in positive affine dimension. The full-flag input is discharged by
Kitamura's theorem on the centered realization. -/
theorem central_strict_fine (hd : 0 < d)
    (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
    (hne : P.Nonempty) (sym : ∃ c : E, ∀ x ∈ P, c+c-x ∈ P)
    (dim : finrank ℝ (affineSpan ℝ P).direction = d) :
    (2.4028988:ℝ)^d < ordinaryCount P := by
  obtain ⟨c,hc⟩ := sym
  obtain ⟨Q,hQ,hs,hi,he⟩ := centered_coordinates poly hne hc dim
  rw [← he]
  exact skew_sharp_fine hQ ⟨0,hi⟩ (by simp) hd (centered_full_flags hd hQ hs hi)

/-- Count nonempty faces, including the whole polytope, in every dimension. -/
theorem central_faces_fine (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
    (hne : P.Nonempty) (sym : ∃ c : E, ∀ x ∈ P, c+c-x ∈ P)
    (dim : finrank ℝ (affineSpan ℝ P).direction = d) :
    (2.4028988:ℝ)^d ≤
      Nat.card {S : Set E // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S} := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simpa only [pow_zero] using central_faces poly hne sym dim
  exact (central_strict_fine hd poly hne sym dim).le

end Hull
end Kalai
