import Kalai.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A rank-sized real factorization of the nonincidence pattern. -/
noncomputable section
open scoped Classical
namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ}

structure Realization (g : Grading L r) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  vec : L → E
  form : L → E →ₗ[ℝ] ℝ
  nn : ∀ x y, 0 ≤ form y (vec x)
  zero : ∀ x y, form y (vec x) = 0 ↔ x ≤ y
  dim : Module.finrank ℝ E = r

variable [Fintype L] {g : Grading L r}

def Flag.atoms (C : g.Flag) (b : ℕ) : Finset L :=
  Finset.univ.filter (fun v => g.rk v = 1 ∧ v ≤ C.get b)

@[simp] theorem Flag.mem_atoms {C : g.Flag} {b : ℕ} {v : L} :
    v ∈ C.atoms b ↔ g.rk v = 1 ∧ v ≤ C.get b := by simp [Flag.atoms]

end Kalai.Grading
