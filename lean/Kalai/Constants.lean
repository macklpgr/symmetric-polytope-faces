import Kalai.Limits
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact bases and rational certificates

All comparisons reduce to inequalities of positive integer powers after
bounding π. The geometric input is represented by a parameter `k` giving
a lower bound `k^d` for the normalized number of complete flags.
-/

open Real
noncomputable section
namespace Kalai

def faceBase (p : ℕ) (C k : ℝ) : ℝ := (k*C)^((p : ℝ)⁻¹)

theorem faceBase_pow {p : ℕ} {C k : ℝ} (hp : p ≠ 0) (hc : 0 < C) (hk : 0 < k) :
    faceBase p C k ^ p = k*C := Real.rpow_inv_natCast_pow (by positivity) hp

theorem face_bound {p d : ℕ} {C k N W : ℝ} (hp : p ≠ 0) (hc : 0 < C) (hk : 0 < k)
    (hn : 0 ≤ N) (flag_lower : k^d ≤ W) (flag_upper : W*C^d ≤ N^p) :
    (faceBase p C k)^d ≤ N := by
  apply le_of_pow_le_pow_left₀ hp hn
  rw [← pow_mul, Nat.mul_comm, pow_mul, faceBase_pow hp hc hk, mul_pow]
  exact (mul_le_mul_of_nonneg_right flag_lower (by positivity)).trans flag_upper

private theorem cinterval {x y : ℕ} {a b : ℝ} (hx : 0 < x) (hy : x < y)
    (hb : 0 < b) (ha : a^period x y < growth x y) (hd : growth x y < b^period x y) :
    a < cutBase x y ∧ cutBase x y < b := by
  constructor
  · apply lt_of_pow_lt_pow_left₀ (period x y) (cutBase_pos hx hy).le
    rwa [cutBase_pow hx hy]
  · apply lt_of_pow_lt_pow_left₀ (period x y) hb.le
    rwa [cutBase_pow hx hy]

theorem seed_interval :
    59.925954708373656 < cutBase 1 2 ∧ cutBase 1 2 < 59.925954708373657 := by
  apply cinterval (by decide) (by decide) (by positivity) <;>
    norm_num [growth, chooseBase, period, tailSize]

set_option exponentiation.threshold 1200 in
theorem tuned_interval :
    59.926975745752408 < cutBase 39 77 ∧ cutBase 39 77 < 59.926975745752409 := by
  apply cinterval (by decide) (by decide) (by positivity) <;>
    norm_num [growth, chooseBase, period, tailSize]

theorem tuned_improvement : cutBase 1 2 < cutBase 39 77 :=
  seed_interval.2.trans ((by norm_num : (59.925954708373657 : ℝ) < 59.926975745752408).trans
    tuned_interval.1)

private theorem finterval {p : ℕ} {C k a b l u v w : ℝ} (hp : p ≠ 0)
    (cc : l ≤ C ∧ C ≤ u) (kk : v ≤ k ∧ k ≤ w)
    (hl : 0 < l) (hv : 0 < v) (hb : 0 < b)
    (ha : a^p < v*l) (hu : w*u < b^p) :
    a < faceBase p C k ∧ faceBase p C k < b := by
  have hc := hl.trans_le cc.1
  have hk := hv.trans_le kk.1
  constructor
  · apply lt_of_pow_lt_pow_left₀ p (show 0 ≤ faceBase p C k by unfold faceBase; positivity)
    rw [faceBase_pow hp hc hk]
    exact ha.trans_le (mul_le_mul kk.1 cc.1 hl.le hk.le)
  · apply lt_of_pow_lt_pow_left₀ p hb.le
    rw [faceBase_pow hp hc hk]
    exact lt_of_le_of_lt (mul_le_mul kk.2 cc.2 hc.le (hk.le.trans kk.2)) hu

private theorem pi_half_bounds :
    3.14159265358979323846/2 ≤ π/2 ∧ π/2 ≤ 3.14159265358979323847/2 :=
  ⟨div_le_div_of_nonneg_right pi_gt_d20.le zero_le_two,
    div_le_div_of_nonneg_right pi_lt_d20.le zero_le_two⟩


theorem fourth_pi :
    2.165518898517108 < faceBase 4 14 (π/2) ∧
    faceBase 4 14 (π/2) < 2.165518898517109 := by
  apply finterval (by decide) ⟨le_rfl,le_rfl⟩ pi_half_bounds <;> norm_num

theorem fourth_sharp :
    2.300326633791206 < faceBase 4 14 2 ∧
    faceBase 4 14 2 < 2.300326633791207 := by
  apply finterval (by decide) ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩ <;> norm_num

theorem seed_pi :
    2.132827866831434 < faceBase 6 (cutBase 1 2) (π/2) ∧
    faceBase 6 (cutBase 1 2) (π/2) < 2.132827866831435 := by
  apply finterval (by decide) ⟨seed_interval.1.le,seed_interval.2.le⟩ pi_half_bounds <;> norm_num

theorem tuned_pi :
    2.132833923421118 < faceBase 6 (cutBase 39 77) (π/2) ∧
    faceBase 6 (cutBase 39 77) (π/2) < 2.132833923421119 := by
  apply finterval (by decide) ⟨tuned_interval.1.le,tuned_interval.2.le⟩ pi_half_bounds <;> norm_num

/-- The comparison uses the exponential of the full entropy coefficient. -/
theorem entropy_interval :
    2.141271903694457 < Real.exp (3807/5000) ∧
    Real.exp (3807/5000) < 2.141271903694458 := by
  have h := Real.exp_bound (x := 3807/5000) (n := 18) (by norm_num) (by decide)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith only [h.1,h.2]

theorem entropy_comparison :
    faceBase 6 (cutBase 39 77) (π/2) < Real.exp (3807/5000) ∧
    Real.exp (3807/5000) < faceBase 4 14 (π/2) :=
  ⟨tuned_pi.2.trans (lt_trans (by norm_num) entropy_interval.1),
    entropy_interval.2.trans (lt_trans (by norm_num) fourth_pi.1)⟩

def entropy (x : ℝ) := -x * log x - (1-x)*log (1-x)

/-- Identification with the entropy formula in the original proposal. -/
theorem seed_formula : cutBase 1 2 =
    30 * (2 : ℝ) ^ ((-4:ℝ)/5) * Real.exp ((9/5) * entropy (14/27)) := by
  have hg : growth 1 2 = (30:ℝ)^30 / (2:ℝ)^28 *
      ((2:ℝ)^2 * ((27:ℝ)^27 / ((14:ℝ)^14 * (13:ℝ)^13)))^2 := by
    norm_num [growth, period, chooseBase, tailSize]
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (cutBase_pos (by decide) (by decide)))
    (Set.mem_Ioi.mpr (by positivity))
  rw [cutBase, log_rpow (denominator_rate (by decide : 0 < 1) (by decide : 1 < 2)).base,
    hg, show period 1 2 = 30 by decide, entropy,
    show 1 - (14:ℝ)/27 = 13/27 by norm_num]
  simp (disch := positivity) only [log_mul,log_pow,log_exp,log_rpow,log_div]
  push_cast
  ring

/-- The displayed earlier base with the same flag input. -/
theorem prior_interval :
    2.010054989612422 < faceBase 4 (6 * √3) (π/2) ∧
    faceBase 4 (6 * √3) (π/2) < 2.010054989612423 := by
  have eq : faceBase 4 (6 * √3) (π/2)^8 = 27 * π^2 := by
    rw [show 8 = 4*2 from rfl, pow_mul, faceBase_pow (by decide) (by positivity) (by positivity),
      mul_pow, mul_pow, sq_sqrt (by norm_num)]
    ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 8 (by unfold faceBase; positivity)
    rw [eq]
    apply lt_trans _ (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ pi_gt_d20 (by norm_num)
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num))
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    rw [eq]
    apply (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ pi_lt_d20 pi_pos.le
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num : (0:ℝ) < 27)).trans
    norm_num
end Kalai
