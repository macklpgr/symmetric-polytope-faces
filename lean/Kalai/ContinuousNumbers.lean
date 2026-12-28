import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Rational certificates for the continuous power inequality

Choose p = m/q. It suffices to exhibit a rational a for which
a^q ≤ 2^m and b^m ≤ (w * (a-2))^q, where w is a lower bound on
the normalized flag base and b is the requested face base.
-/

noncomputable section
open Real
namespace Kalai.Grid

variable {U L : ℝ}

private theorem certificate
    (h : ∀ p : ℝ, 2 ≤ p → U + log ((2:ℝ)^p-2) ≤ p * L)
    {m q : ℕ} {w a b : ℝ} (hq : 0 < q) (hm : 2*q ≤ m)
    (hw : 0 < w) (ha : 2 < a) (hb : 0 < b) (hu : log w ≤ U)
    (left : a^q ≤ (2:ℝ)^m) (right : b^m ≤ (w*(a-2))^q) :
    log b ≤ L := by
  have hq' : (0:ℝ) < q := by positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ap : 0 < a := by linarith
  have p : 2 ≤ (m:ℝ)/q := (le_div_iff₀ hq').mpr (by exact_mod_cast hm)
  have val := log_le_log (pow_pos ap _) left
  rw [log_pow,log_pow] at val
  have a2 : a ≤ (2:ℝ)^((m:ℝ)/q) := by
    refine (log_le_log_iff ap (by positivity)).mp ?_
    rw [log_rpow (by norm_num)]
    apply le_of_mul_le_mul_left _ hq'
    rw [← mul_assoc,mul_div_cancel₀ _ hq'.ne']
    exact val
  have cost := log_le_log (sub_pos.mpr ha) (sub_le_sub a2 (le_refl (2:ℝ)))
  have gain := log_le_log (pow_pos hb _) right
  rw [log_pow,log_pow,log_mul hw.ne' (sub_pos.mpr ha).ne'] at gain
  have bound := mul_le_mul_of_nonneg_left (h _ p) hq'.le
  rw [← mul_assoc,mul_div_cancel₀ _ hq'.ne'] at bound
  apply le_of_mul_le_mul_left _ hm'
  exact gain.trans ((mul_le_mul_of_nonneg_left (add_le_add hu cost) hq'.le).trans bound)

theorem sharp_number (h : ∀ p : ℝ, 2 ≤ p → U + log ((2:ℝ)^p-2) ≤ p * L)
    (hu : log 2 ≤ U) : log 2.3063274 ≤ L := by
  apply certificate h (m := 103) (q := 29) (w := 2) (a := 11.7266915)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) hu
  · norm_num
  · norm_num

theorem weak_number (h : ∀ p : ℝ, 2 ≤ p → U + log ((2:ℝ)^p-2) ≤ p * L)
    (hu : log (π/2) ≤ U) : log 2.166849 ≤ L := by
  have lower : log 1.57079632 ≤ U :=
    (log_le_log (by norm_num) (by linarith only [pi_gt_d20] : (1.57079632:ℝ) ≤ π/2)).trans hu
  apply certificate h (m := 158) (q := 37) (w := 1.57079632) (a := 19.2965395)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) lower
  · norm_num
  · norm_num

end Kalai.Grid
