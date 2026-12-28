import Kalai.RealPower
import Kalai.Hull

/-!
# Real exponents for ordinary convex polytopes

Both counts refer to subsets of the given polytope. Only the two numerical
specializations assume an external lower bound on full flags.
-/

noncomputable section
open Set Module
namespace Kalai.Hull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}
  (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
  (hint : (interior P).Nonempty) (dim : finrank ℝ E = d) (hd : 0 < d)
include poly hint dim hd

/-- The flag-to-face inequality holds for every real exponent at least two. -/
theorem flag_real (p : ℝ) (hp : 2 ≤ p) :
    (Nat.card (ProperFlags P d) / (d.factorial : ℝ)) * ((2:ℝ)^p-2)^d ≤
      (ordinaryCount P : ℝ)^p := by
  obtain ⟨L,_,_,_,g,hN,hW⟩ := ordinary_grading poly hint dim
  rw [hN,hW]
  exact g.flag_real hd p hp

/-- Specialization with the sharp full-flag input. -/
theorem real_sharp_faces (hlow : 2^d * d.factorial ≤ Nat.card (ProperFlags P d)) :
    (2.3063274:ℝ)^d ≤ ordinaryCount P := by
  obtain ⟨L,_,_,_,g,hN,hW⟩ := ordinary_grading poly hint dim
  rw [hW] at hlow
  rw [hN]
  exact g.real_sharp_faces hd hlow

/-- Specialization with the weaker full-flag input. -/
theorem real_weak_faces (hlow : (Real.pi/2)^d * d.factorial ≤ (Nat.card (ProperFlags P d):ℝ)) :
    (2.166849:ℝ)^d ≤ ordinaryCount P := by
  obtain ⟨L,_,_,_,g,hN,hW⟩ := ordinary_grading poly hint dim
  rw [hW] at hlow
  rw [hN]
  exact g.real_weak_faces hd hlow

end Kalai.Hull
