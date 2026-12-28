import Kalai.SkewHull
import Kalai.SkewMulti

/-! Flag tradeoffs and numerical consequences on ordinary convex hulls. -/
noncomputable section
open Set Module Real
namespace Kalai.Hull
open Kalai.Skew

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}
  (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
  (hint : (interior P).Nonempty) (dim : finrank ℝ E = d) (hd : 0 < d)
include poly hint dim hd

/-- The estimate applies to every full-dimensional convex polytope. -/
theorem skew_flag_faces {κ a z R : ℝ}
    (hk : 0 < κ) (ha : 0 ≤ a) (hma : Majorant κ a) (hz : 0 < z) (hzh : z < 1/2)
    (hR : (z/(1/2))^(1/(1+κ)) ≤ R) (hR' : R < 1) :
    Nat.card (ProperFlags P d) / (d.factorial : ℝ) *
      (2 * exp ((2*Grid.D (1/2) z - 2*(a/κ)*(R/2-z)) / (1-R))) ^ d ≤
      (ordinaryCount P : ℝ)^((2-R)/(1-R)) :=
  skew_power_compare poly hint dim hd hk ha hma hz hzh hR hR'

/-- Specialization with the sharp full-flag input. -/
theorem skew_sharp_faces (hlow : 2^d * d.factorial ≤ Nat.card (ProperFlags P d)) :
    (2.40286:ℝ)^d < ordinaryCount P := by
  apply skew_consequence poly hint dim hd (w:=2) (by norm_num) (by norm_num)
    (by exact_mod_cast hlow)
  exact fun m h => m.sharp_multi h

/-- Specialization with the weaker full-flag input. -/
theorem skew_weak_faces (hlow : (π/2)^d * d.factorial ≤ (Nat.card (ProperFlags P d):ℝ)) :
    (2.213056:ℝ)^d < ordinaryCount P := by
  apply skew_consequence poly hint dim hd (by positivity) (by norm_num) hlow
  exact fun m h => m.weak_multi h

end Kalai.Hull
