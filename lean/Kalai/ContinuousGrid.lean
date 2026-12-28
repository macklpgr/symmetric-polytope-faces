import Kalai.ContinuousData
import Kalai.Pair

/-!
# Reduction of the symmetric cut inequalities to one variable

Take the middle cut of a rank 2r lattice and a second cut at k in the
left half. The joint complement inequality supplies an estimate for
the increment between the two cuts, and a one-sided shift on shorter
intervals supplies convexity along the geometric grid.
-/
noncomputable section
open Real
namespace Kalai.Grid

variable {r k : ℕ} {U L : ℝ}

private theorem reduce (m : Flow.Model (2*r) U L)
    (hj : 2 * (price r k + m.A 0 r - m.A 0 k) ≤ L) :
    ∃ A, FiniteData r k A U L := by
  have sr : m.A r (2*r) = m.A 0 r := by
    rw [m.symm _ _ (by omega : r ≤ 2*r) le_rfl, Nat.sub_self, show 2*r-r = r by omega]
  have mid : Flow.cost (2*r) r + m.A 0 (2*r) - m.A 0 r - m.A r (2*r) ≤ L :=
    m.cut r (by omega)
  refine ⟨m.A 0,m.zero,fun t ht => m.nonneg 0 t (by omega) (by omega),?_,?_,hj,?_⟩
  · intro t ht
    linarith only [m.total,m.superadd 0 t (2*r) (by omega) (by omega) le_rfl,
      m.nonneg t (2*r) (by omega) le_rfl]
  · change U - 2 * m.A 0 r + Flow.cost (2*r) r ≤ L
    linarith only [m.total,mid,sr]
  · intro f x y hf hx hy hh
    have h := m.mask y x f x (by omega) hf le_rfl (by omega)
    have z := m.superadd x (x+(x-f)) y (by omega) (by omega) (by omega)
    change Flow.cost x f + m.A 0 x - m.A 0 f + Flow.cost (y-x) (x-f) ≤
      Flow.cost y x + m.A 0 y - m.A 0 x
    linarith only [h,z,m.nonneg x y hx.le (by omega)]


/-- The one-variable data follow from the symmetric cut model at any
positive cut strictly below the middle rank. -/
theorem finite {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {r k : ℕ} (g : Grading L (2*r)) (h1 : 0 < k) (h2 : k < r) :
    ∃ A, FiniteData r k A (log (g.flags / ((2*r).factorial:ℝ))) (log (Fintype.card L)) :=
  reduce (Flow.model g) (Skew.pair g k h1 h2)

end Kalai.Grid
