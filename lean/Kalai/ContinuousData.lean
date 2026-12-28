import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! A two-segment form of the priced mask inequalities. -/

noncomputable section
open Real
namespace Kalai.Grid

def price (n k : ℕ) : ℝ := Real.log (Nat.choose n k : ℝ)

def D (y k : ℝ) : ℝ := y * log y - k * log k - (y-k) * log (y-k)

structure FiniteData (r k : ℕ) (A : ℕ → ℝ) (U L : ℝ) : Prop where
  zero : A 0 = 0
  nonneg : ∀ t, t ≤ r → 0 ≤ A t
  le : ∀ t, t ≤ r → A t ≤ U
  main : U - 2*A r + price (2*r) r ≤ L
  joint : 2 * (price r k + A r - A k) ≤ L
  convex : ∀ f x y, f < x → x < y → y ≤ r → x-f ≤ y-x →
    price x f + A x - A f + price (y-x) (x-f) ≤ price y x + A y - A x

structure Data (r k : ℝ) (A : ℝ → ℝ) (U L : ℝ) : Prop where
  zero : A 0 = 0
  main : U - 2*A r + D (2*r) r ≤ L
  joint : 2 * (D r k + A r - A k) ≤ L
  convex : ∀ f x y, 0 ≤ f → f < x → x < y → y ≤ r → x-f < y-x →
    D x f + A x - A f + D (y-x) (x-f) ≤ D y x + A y - A x

end Kalai.Grid
