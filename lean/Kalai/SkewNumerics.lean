import Kalai.SkewLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Rational checks for the two one-segment comparisons. Each flag input
and each geometric majorant is listed in the theorem statement. -/
noncomputable section
open Real
namespace Kalai.Skew

set_option maxHeartbeats 2000000

private theorem ratio {x y α : ℝ} {p q : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (e : q*α = p) (h : x^p ≤ y^q) :
    x^α ≤ y := by
  have h' := log_le_log (pow_pos hx _) h
  rw [log_pow,log_pow] at h'
  apply (log_le_log_iff (by positivity) hy).mp
  rw [log_rpow hx]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : (0:ℝ) < q)
  rwa [← mul_assoc,e]

private theorem log_two : 0.69314717 ≤ log 2 ∧ log 2 ≤ 0.69314719 := by
  have h := abs_log_sub_add_sum_range_le (x := 1-(1:ℝ)/2) (by norm_num) 29
  rw [sub_sub_cancel,log_div (by norm_num) (by norm_num),log_one] at h
  norm_num1 at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith only [hl,hu]

private theorem log_small {x y : ℝ}
    (hx : |1-x| < 1)
    (h : -(∑ i ∈ Finset.range 16, (1-x)^(i+1)/((i:ℝ)+1)) +
      |1-x|^17/(1-|1-x|) ≤ y) : log x ≤ y := by
  have b := abs_log_sub_add_sum_range_le hx 16
  rw [sub_sub_cancel] at b
  linarith only [h,(abs_le.mp b).2]

private theorem log_small_lower {x y : ℝ}
    (hx : |1-x| < 1)
    (h : y ≤ -(∑ i ∈ Finset.range 16, (1-x)^(i+1)/((i:ℝ)+1)) -
      |1-x|^17/(1-|1-x|)) : y ≤ log x := by
  have b := abs_log_sub_add_sum_range_le hx 16
  rw [sub_sub_cancel] at b
  linarith only [h,(abs_le.mp b).1]

private theorem fourth_bound {x y : ℝ} (hx : 0 < x) (h : log (4*x) ≤ y) :
    log x ≤ y-2*0.69314717 := by
  rw [log_mul (by norm_num) hx.ne',show (4:ℝ) = 2^2 by norm_num, log_pow] at h
  norm_num at h
  linarith only [h,log_two.1]

private theorem twice_bound {x y : ℝ} (hx : 0 < x) (h : log (x/2) ≤ y) :
    log x ≤ y+0.69314719 := by
  rw [log_div hx.ne' (by norm_num)] at h
  linarith only [h,log_two.2]

variable {U L : ℝ} {A : ℝ → ℝ}

/-- The finite and scaled integration for any rational checkpoint. -/
theorem Profile.score (m : Profile U L A) {κ a z R : ℝ}
    (hk : 0 < κ) (ha : 0 ≤ a) (hma : Majorant κ a) (hz : 0 < z) (hzh : z < 1/2)
    (hR : (z/(1/2))^(1/(1+κ)) ≤ R) (hR' : R ≤ 1) :
    (1-R)*(U+log 2) + 2*Grid.D (1/2) z - 2*(a/κ)*(R/2-z) ≤ (2-R)*L := by
  have hs := m.compare κ a hk ha hma z (1/2) hz hzh le_rfl
  have hp := mul_le_mul_of_nonneg_right hR
    (add_nonneg (m.nonneg (1/2) (by norm_num) le_rfl) (by positivity : 0 ≤ a/κ*(1/2)))
  linarith only [m.joint z hz hzh, hs.trans hp,
    mul_le_mul_of_nonneg_left m.main (sub_nonneg.mpr hR')]

theorem Model.sharp (m : Model U L) (hma : Majorant 0.14 0.234696)
    (hU : log 2 ≤ U) : log 2.40067 < L := by
  obtain ⟨A,h⟩ := m.extract
  have hs := h.score (z:=0.191) (R:=0.42992126) (by norm_num) (by norm_num) hma
    (by norm_num) (by norm_num)
    (ratio (p:=50) (q:=57) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
    (by norm_num)
  have p := fourth_bound (x:=0.191) (y:=-0.26918747) (by norm_num)
    (log_small (by norm_num) (by norm_num))
  have q := fourth_bound (x:=0.309) (y:=0.21188037) (by norm_num)
    (log_small (by norm_num) (by norm_num))
  have b := twice_bound (x:=2.40067) (y:=0.18260070) (by norm_num)
    (log_small (by norm_num) (by norm_num))
  unfold Grid.D at hs
  rw [show (1:ℝ)/2-0.191=0.309 by norm_num,log_div (by norm_num) (by norm_num),log_one] at hs
  linarith only [hs,hU,log_two.1,log_two.2,p,q,b]

theorem Model.weak (m : Model U L) (hma : Majorant 0.3 0.188314)
    (hU : log (π/2) ≤ U) : log 2.21038 < L := by
  obtain ⟨A,h⟩ := m.extract
  have hs := h.score (z:=0.214) (R:=0.52058927) (by norm_num) (by norm_num) hma
    (by norm_num) (by norm_num)
    (ratio (p:=10) (q:=13) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
    (by norm_num)
  have p := fourth_bound (x:=0.214) (y:=-0.15548489) (by norm_num)
    (log_small (by norm_num) (by norm_num))
  have q := fourth_bound (x:=0.286) (y:=0.13453091) (by norm_num)
    (log_small (by norm_num) (by norm_num))
  have b := twice_bound (x:=2.21038) (y:=0.10001728) (by norm_num)
    (log_small (by norm_num) (by norm_num))
  have w := log_small_lower (x:=1.57079632/2) (y:=-0.24156449) (by norm_num) (by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at w
  have low := (log_le_log (by norm_num) (by linarith only [pi_gt_d20] :
    (1.57079632:ℝ) ≤ π/2)).trans hU
  unfold Grid.D at hs
  rw [show (1:ℝ)/2-0.214=0.286 by norm_num,log_div (by norm_num) (by norm_num),log_one] at hs
  linarith only [hs,low,w,log_two.1,log_two.2,p,q,b]

end Kalai.Skew
