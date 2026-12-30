import Kalai.Routes
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace Kalai.Section

abbrev Space (n : ℕ) := Fin n → ℝ

/-- Homogeneous data of the section. A label is the image of a point under B. -/
structure Model (M r J : ℕ) where
  x : ℕ → Space (r+1)
  mass : Space (r+1) →ₗ[ℝ] ℝ
  B : Space (r+1) →ₗ[ℝ] Space (J-1)
  norm : ∀ i ∈ Finset.range (2*M), mass (x i) = 1
  indep : ∀ {S T}, Valid M r J S T → LinearIndependent ℝ (fun i : ↥S => x i)
  expose : ∀ {S T}, Valid M r J S T → ∃ f : Space (r+1) →ₗ[ℝ] ℝ,
    (∀ i ∈ S, f (x i) = 0) ∧ (∀ i ∈ Finset.range (2*M), i ∉ S → 0 < f (x i))
  span : ∀ {S T}, Valid M r J S T →
    Submodule.span ℝ (Set.range fun i : ↥T => B (x i)) = ⊤
  balance : ∀ {S T}, Valid M r J S T →
    ∃ w : ℕ → ℝ, (∀ i ∈ T, 0 < w i) ∧ ∑ i ∈ T, w i • B (x i) = 0

end Kalai.Section
