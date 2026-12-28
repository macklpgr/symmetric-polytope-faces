import Kalai.SkewTangent

/-!
# Rational line certificates for the flag entropy

The inputs here are the two single-step certificates.
All bounds on logarithms are proved from a finite Taylor estimate.
-/

noncomputable section
open Real
namespace Kalai.Skew
namespace RationalLines

def partialLog (n : ℕ) (x : ℝ) :=
  2 * ∑ i ∈ Finset.range n, x ^ (2*i+1) / (2*(i:ℝ)+1)

def remainder (n : ℕ) (x : ℝ) :=
  2 * (|x| ^ (2*n+1) / (1-x^2))

private theorem bracket {u x l h : ℝ} {n : ℕ} (hx : |x| < 1)
    (he : u = (1+x)/(1-x))
    (hl : l ≤ partialLog n x - remainder n x)
    (hh : partialLog n x + remainder n x ≤ h) :
    l ≤ log u ∧ log u ≤ h := by
  rw [he]
  have b := abs_le.mp (sum_range_sub_log_div_le hx n)
  unfold partialLog remainder at *
  constructor <;> linarith only [b.1,b.2,hl,hh]

set_option maxHeartbeats 2000000 in
theorem two : 0.69314718055 ≤ log 2 ∧ log 2 ≤ 0.69314718057 := by
  apply bracket (x:=1/3) (n:=12) <;> norm_num [partialLog,remainder]

theorem shifted {u x l h : ℝ} {k : ℤ} (hx : |x| < 1)
    (he : u = (2:ℝ)^k*((1+x)/(1-x)))
    (hl : l ≤ partialLog 8 x - remainder 8 x +
      min ((k:ℝ)*0.69314718055) ((k:ℝ)*0.69314718057))
    (hh : partialLog 8 x + remainder 8 x +
      max ((k:ℝ)*0.69314718055) ((k:ℝ)*0.69314718057) ≤ h) :
    l ≤ log u ∧ log u ≤ h := by
  have hy : 0 < (1+x)/(1-x) := by
    have t := abs_lt.mp hx
    exact div_pos (by linarith) (by linarith)
  rw [he,log_mul (by positivity) hy.ne',log_zpow]
  have p := bracket (u:=(1+x)/(1-x)) (n:=8) hx rfl le_rfl le_rfl
  rcases le_total (0:ℝ) k with z|z
  · have l₁ := mul_le_mul_of_nonneg_left two.1 z
    have u₁ := mul_le_mul_of_nonneg_left two.2 z
    rw [min_eq_left (l₁.trans u₁)] at hl
    rw [max_eq_right (l₁.trans u₁)] at hh
    constructor <;> linarith only [l₁,u₁,p.1,p.2,hl,hh]
  · have l₁ := mul_le_mul_of_nonpos_left two.2 z
    have u₁ := mul_le_mul_of_nonpos_left two.1 z
    rw [min_eq_right (l₁.trans u₁)] at hl
    rw [max_eq_left (l₁.trans u₁)] at hh
    constructor <;> linarith only [l₁,u₁,p.1,p.2,hl,hh]

theorem checkpoint {κ a p l h U V : ℝ} (hp : 0 < p) (hu : p < 1)
    (hm : l ≤ log ((2-p)/(2-2*p)) ∧ log ((2-p)/(2-2*p)) ≤ h)
    (hU : log p ≤ U) (hV : V ≤ log (p/(2-p)))
    (h0 : 0 ≤ l) (h1 : h/p ≤ 1+κ) (h2 : 1+U-p ≤ 0)
    (h3 : l/p*(1+U-p)-1/2*V ≤ a) : Majorant κ a := by
  refine major_at hp hu ((div_le_div_of_nonneg_right hm.2 hp.le).trans h1) ?_
  have z := div_le_div_of_nonneg_right hm.1 hp.le
  have b := mul_le_mul_of_nonpos_right z h2
  have d := mul_le_mul_of_nonneg_left (show 1+log p-p ≤ 1+U-p by linarith only [hU])
    (div_nonneg (h0.trans hm.1) hp.le)
  linarith only [h3,d,b,hV]

end RationalLines
open RationalLines

set_option maxHeartbeats 2000000

theorem lineSharp : Majorant 0.14 0.234696 := by
  refine checkpoint (p:=0.71639007) (l:=0.816684655) (h:=0.816684659)
    (U:=(-0.333530468)) (V:=(-0.583206838)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=14917021/241804965) (l:=0.816684655) (h:=0.816684659) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-28360993/171639007) (l:=(-0.333530472)) (h:=(-0.333530468)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=14917021/271639007) (l:=(-0.583206838)) (h:=(-0.583206834)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

theorem lineWeak : Majorant 0.30 0.188314 := by
  refine checkpoint (p:=0.77757195) (l:=1.010843504) (h:=1.010843508)
    (U:=(-0.251579097)) (V:=(-0.452418187)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=6654317/42242805) (l:=1.010843504) (h:=1.010843508) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-4448561/35551439) (l:=(-0.251579101)) (h:=(-0.251579097)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=6654317/55551439) (l:=(-0.452418187)) (h:=(-0.452418183)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

end Kalai.Skew
