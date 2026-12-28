import Kalai.Constants
import Kalai.FiniteBound
import Kalai.Fourth

/-!
# The all-dimension inequalities

The flag upper bounds require only a finite bounded lattice with a
grading satisfying refinement and the diamond condition. The lower
bounds on face counts take an explicit geometric flag input.
-/

open Real
noncomputable section
namespace Kalai.Grading

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  {d : ℕ} (g : Grading L (d+1))

/-- The degree-four flag bound. -/
theorem flag_four (hd : 0 < d) :
    (g.flags / (d.factorial : ℝ)) * 14^d ≤ ((Fintype.card L - 1 : ℕ) : ℝ)^4 := by
  have fin : FourthInput := by
    intro A _ _ _ r s u hs hr
    exact u.fourth_bound hs hr
  have h := all_ranks (by decide : 0 < 14) (fourth_rank_bound fin) fourthRate g hd
  rw [Real.pow_rpow_inv_natCast (by positivity : 0 ≤ (14 : ℝ)) (by decide : (14:ℕ) ≠ 0)] at h
  exact h

/-- The sixteen-block theorem with variable endpoints. -/
theorem flag_six {x y : ℕ} (hd : 0 < d) (hx : 0 < x) (hy : x < y) :
    (g.flags / (d.factorial : ℝ)) * (cutBase x y)^d ≤ ((Fintype.card L - 1 : ℕ) : ℝ)^6 := by
  have fin : SixthInput := by
    intro A _ _ _ r a b u ha hb hr
    exact u.finite_bound ha hb hr
  exact all_ranks (by unfold period; omega) (sixth_rank_bound fin hx hy)
    (denominator_rate hx hy) g hd

/-- The exact seed instance. -/
theorem flag_seed (hd : 0 < d) :
    (g.flags / (d.factorial : ℝ)) * (cutBase 1 2)^d ≤ ((Fintype.card L - 1 : ℕ) : ℝ)^6 :=
  g.flag_six hd (by decide) (by decide)

/-- Parameterized input for lower flag inequalities. -/
theorem faces_of_flags (hd : 0 < d) {k : ℝ} (hk : 0 < k)
    (h : k^d ≤ g.flags / (d.factorial : ℝ)) :
    (faceBase 4 14 k)^d ≤ ((Fintype.card L - 1 : ℕ) : ℝ) :=
  face_bound (by decide) (by positivity) hk (by positivity) h (g.flag_four hd)

/-- A conditional corollary of the Kuperberg and Winter flag input. -/
theorem faces_pi (hd : 0 < d) (h : (π/2)^d ≤ g.flags / (d.factorial : ℝ)) :
    (2.165518898517108 : ℝ)^d < ((Fintype.card L - 1 : ℕ) : ℝ) :=
  lt_of_lt_of_le (pow_lt_pow_left₀ fourth_pi.1 (by positivity) hd.ne')
    (g.faces_of_flags hd (by positivity) h)

/-- A conditional corollary of the sharp full-flag input. -/
theorem faces_sharp (hd : 0 < d) (h : 2^d * d.factorial ≤ g.flags) :
    (2.300326633791206 : ℝ)^d < ((Fintype.card L - 1 : ℕ) : ℝ) := by
  refine lt_of_lt_of_le (pow_lt_pow_left₀ fourth_sharp.1 (by positivity) hd.ne')
    (g.faces_of_flags hd (by positivity) ?_)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast h

end Kalai.Grading
