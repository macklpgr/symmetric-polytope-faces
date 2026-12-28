import Kalai.SkewNumerics
import Kalai.SkewLines

/-!
# Piecewise comparisons for the flag entropy

Check each tangent and each comparison factor by rational inequalities.
All bounds on logarithms are proved from a finite Taylor estimate.
-/

noncomputable section
open Real
namespace Kalai.Skew
namespace Piecewise

open RationalLines

private theorem ratio {x y α : ℝ} {p q : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (e : q*α = p) (h : x^p ≤ y^q) :
    x^α ≤ y := by
  have h' := log_le_log (pow_pos hx _) h
  rw [log_pow,log_pow] at h'
  apply (log_le_log_iff (by positivity) hy).mp
  rw [log_rpow hx]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : (0:ℝ) < q)
  rwa [← mul_assoc,e]

variable {U L : ℝ} {A : ℝ → ℝ}

private theorem step (p : Profile U L A) {κ a u v R : ℝ}
    (hk : 0 < κ) (ha : 0 ≤ a) (hm : Majorant κ a)
    (hu : 0 < u) (huv : u < v) (hv : v ≤ 1/2) (hR : (u/v) ^ (1/(1+κ)) ≤ R) :
    A u ≤ R * A v + a/κ*(R*v-u) := by
  have q := p.compare κ a hk ha hm u v hu huv hv
  have h := mul_le_mul_of_nonneg_right hR
    (add_nonneg (p.nonneg v (hu.trans huv).le hv)
    (mul_nonneg (div_nonneg ha hk.le) (hu.trans huv).le))
  linarith only [q,h]


private theorem ratio_lower {x y α : ℝ} {p q : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (e : q*α = p) (h : y^q ≤ x^p) :
    y ≤ x^α := by
  have h' := log_le_log (pow_pos hy _) h
  rw [log_pow,log_pow] at h'
  apply (log_le_log_iff hy (by positivity)).mp
  rw [log_rpow hx]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : (0:ℝ) < q)
  rwa [← mul_assoc,e]

private theorem step_negative (p : Profile U L A) {κ a u v R r : ℝ}
    (hl : -1/2 < κ) (hk : κ < 0) (ha : 0 ≤ a) (hm : Majorant κ a)
    (hu : 0 < u) (huv : u < v) (hv : v ≤ 1/2)
    (hr : r ≤ (u/v) ^ (1/(1+κ))) (hR : (u/v) ^ (1/(1+κ)) ≤ R) :
    A u ≤ R * A v + a/κ*(r*v-u) := by
  have q := p.compare_negative κ a hl hk ha hm u v hu huv hv
  have h₁ := mul_le_mul_of_nonneg_right hR (p.nonneg v (hu.trans huv).le hv)
  have h₂ := mul_le_mul_of_nonpos_right hr
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos ha hk.le) (hu.trans huv).le)
  linarith only [q,h₁,h₂]

-- Tangent certificates
set_option maxHeartbeats 2000000


private theorem sharp1 : Majorant (-0.04) 0.306758 := by
  refine checkpoint (p:=0.61859904) (l:=0.593855059) (h:=0.593855063)
    (U:=(-0.480297969)) (V:=(-0.803396145)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=-225317/4542195) (l:=0.593855059) (h:=0.593855063) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=(-1)) (x:=185311/1747811) (l:=(-0.480297973)) (h:=(-0.480297969)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=-225317/4091561) (l:=(-0.803396145)) (h:=(-0.803396141)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem sharp2 : Majorant 0.01 0.284005 := by
  refine checkpoint (p:=0.64974711) (l:=0.656244561) (h:=0.656244565)
    (U:=(-0.431172051)) (V:=(-0.731463956)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=-5075867/275126445) (l:=0.656244561) (h:=0.656244565) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=(-1)) (x:=14974711/114974711) (l:=(-0.431172055)) (h:=(-0.431172051)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=-5075867/264974711) (l:=(-0.731463956)) (h:=(-0.731463952)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem sharp3 : Majorant 0.06 0.263522 := by
  refine checkpoint (p:=0.67759426) (l:=0.718249890) (h:=0.718249894)
    (U:=(-0.389206605)) (V:=(-0.668659217)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=1639139/130601435) (l:=0.718249890) (h:=0.718249894) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=(-1)) (x:=8879713/58879713) (l:=(-0.389206609)) (h:=(-0.389206605)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=1639139/133879713) (l:=(-0.668659217)) (h:=(-0.668659213)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem sharp4 : Majorant 0.11 0.244989 := by
  refine checkpoint (p:=0.70259572) (l:=0.779881232) (h:=0.779881236)
    (U:=(-0.352973629)) (V:=(-0.613339194)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=2694679/62175535) (l:=0.779881232) (h:=0.779881236) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=(-1)) (x:=5064893/30064893) (l:=(-0.352973633)) (h:=(-0.352973629)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=2694679/67564893) (l:=(-0.613339194)) (h:=(-0.613339190)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem sharp5 : Majorant 0.16 0.228147 := by
  refine checkpoint (p:=0.72512806) (l:=0.841148514) (h:=0.841148518)
    (U:=(-0.321407003)) (V:=(-0.564252742)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=8769209/118717985) (l:=0.841148514) (h:=0.841148518) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-13743597/86256403) (l:=(-0.321407007)) (h:=(-0.321407003)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=8769209/136256403) (l:=(-0.564252742)) (h:=(-0.564252738)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem sharp6 : Majorant 0.21 0.212784 := by
  refine checkpoint (p:=0.74550553) (l:=0.902061668) (h:=0.902061672)
    (U:=(-0.293692725)) (V:=(-0.520425408)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=23651659/227247235) (l:=0.902061668) (h:=0.902061672) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-25449447/174550553) (l:=(-0.293692729)) (h:=(-0.293692725)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=23651659/274550553) (l:=(-0.520425408)) (h:=(-0.520425404)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem sharp7 : Majorant 0.26 0.198724 := by
  refine checkpoint (p:=0.76399230) (l:=0.962630254) (h:=0.962630258)
    (U:=(-0.269197566)) (V:=(-0.481084159)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=2919769/21800385) (l:=0.962630254) (h:=0.962630258) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-2360077/17639923) (l:=(-0.269197570)) (h:=(-0.269197566)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=2919769/27639923) (l:=(-0.481084159)) (h:=(-0.481084155)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem sharp8 : Majorant 0.31 0.185819 := by
  refine checkpoint (p:=0.78081214) (l:=1.022863875) (h:=1.022863879)
    (U:=(-0.247420694)) (V:=(-0.445605646)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=17121821/104796965) (l:=1.022863875) (h:=1.022863879) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-10959393/89040607) (l:=(-0.247420698)) (h:=(-0.247420694)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=17121821/139040607) (l:=(-0.445605646)) (h:=(-0.445605642)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem weak1 : Majorant 0.275 0.194738 := by
  refine checkpoint (p:=0.76920403) (l:=0.980735113) (h:=0.980735117)
    (U:=(-0.262399024)) (V:=(-0.470060118)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=1) (x:=30761209/215397985) (l:=0.980735113) (h:=0.980735117) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-23079597/176920403) (l:=(-0.262399028)) (h:=(-0.262399024)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=30761209/276920403) (l:=(-0.470060118)) (h:=(-0.470060114)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem weak2 : Majorant 0.35 0.176242 := by
  refine checkpoint (p:=0.79319690) (l:=1.070815761) (h:=1.070815765)
    (U:=(-0.231683789)) (V:=(-0.419658590)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=2) (x:=-4476217/28612279) (l:=1.070815761) (h:=1.070815765) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-2068031/17931969) (l:=(-0.231683793)) (h:=(-0.231683789)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=3795907/27931969) (l:=(-0.419658590)) (h:=(-0.419658586)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem weak3 : Majorant 0.425 0.159870 := by
  refine checkpoint (p:=0.81416146) (l:=1.160180017) (h:=1.160180021)
    (U:=(-0.205596577)) (V:=(-0.376046734)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=2) (x:=-15043489/133627343) (l:=1.160180017) (h:=1.160180021) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-9291927/90708073) (l:=(-0.205596581)) (h:=(-0.205596577)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=(-1)) (x:=22124219/140708073) (l:=(-0.376046734)) (h:=(-0.376046730)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem weak4 : Majorant 0.5 0.145309 := by
  refine checkpoint (p:=0.83257206) (l:=1.248858034) (h:=1.248858038)
    (U:=(-0.183235500)) (V:=(-0.338038491)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=2) (x:=-8599779/125342573) (l:=1.248858034) (h:=1.248858038) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-8371397/91628603) (l:=(-0.183235504)) (h:=(-0.183235500)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=0) (x:=-8371397/50000000) (l:=(-0.338038491)) (h:=(-0.338038487)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem weak5 : Majorant 0.575 0.132308 := by
  refine checkpoint (p:=0.84881209) (l:=1.336878971) (h:=1.336878975)
    (U:=(-0.163917446)) (V:=(-0.304711825)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=2) (x:=-5831537/236069119) (l:=1.336878971) (h:=1.336878975) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-15118791/184881209) (l:=(-0.163917450)) (h:=(-0.163917446)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=0) (x:=-15118791/100000000) (l:=(-0.304711825)) (h:=(-0.304711821)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem weak6 : Majorant 0.65 0.120659 := by
  refine checkpoint (p:=0.86319467) (l:=1.424271116) (h:=1.424271120)
    (U:=(-0.147115038)) (V:=(-0.275337028)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=2) (x:=4236269/223124797) (l:=1.424271116) (h:=1.424271120) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-13680533/186319467) (l:=(-0.147115042)) (h:=(-0.147115038)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=0) (x:=-13680533/100000000) (l:=(-0.275337028)) (h:=(-0.275337024)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1

private theorem weak7 : Majorant 0.725 0.110189 := by
  refine checkpoint (p:=0.87597791) (l:=1.511061806) (h:=1.511061810)
    (U:=(-0.132414403)) (V:=(-0.249327812)) (by norm_num) (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (shifted (k:=2) (x:=13184537/211619881) (l:=1.511061806) (h:=1.511061810) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  · exact (shifted (k:=0) (x:=-12402209/187597791) (l:=(-0.132414407)) (h:=(-0.132414403)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).2
  · exact (shifted (k:=0) (x:=-12402209/100000000) (l:=(-0.249327812)) (h:=(-0.249327808)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder])).1


private theorem binary (p : Profile U L A) {z D₀ w b : ℝ}
    (hU : w ≤ U) (hL : L ≤ b) (hz : 0 < z) (hz' : z < 1/2)
    (hD : D₀ ≤ Grid.D (1/2) z) :
    w+0.69314718055-2*A (1/2) ≤ b ∧ 2*(D₀+A (1/2)-A z) ≤ b := by
  constructor <;> linarith only [p.main, two.1, p.joint z hz hz',hU,hL,hD]

private theorem sharp_result (p : Profile U L A) (hU : log 2 ≤ U) :
    log 2.40286 < L := by
  by_contra! hL
  have hp : (-1.666008266) ≤ log (189/1000) ∧ log (189/1000) ≤ (-1.666008262) :=
    (shifted (k:=(-2)) (x:=-61/439) (l:=(-1.666008266)) (h:=(-1.666008262)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  have hq : (-1.167962369) ≤ log (311/1000) ∧ log (311/1000) ≤ (-1.167962365) :=
    (shifted (k:=(-2)) (x:=61/561) (l:=(-1.167962369)) (h:=(-1.167962365)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  have ht : 0.876659693 ≤ log 2.40286 ∧ log 2.40286 ≤ 0.876659697 :=
    (shifted (k:=1) (x:=20143/220143) (l:=0.876659693) (h:=0.876659697) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  have low := two.1.trans hU
  have hd : 0.331538263 ≤ Grid.D (1/2) 0.189 := by
    unfold Grid.D
    rw [show (1:ℝ)/2-0.189=311/1000 by norm_num,log_div (by norm_num) (by norm_num),log_one]
    linarith only [hp.2,hq.2,two.2]
  have h := binary p low (hL.trans ht.2) (by norm_num) (by norm_num) hd
  have e0 := step_negative p (r:=0.86596862) (u:=0.189) (v:=0.217) (R:=0.86596863)
    (by norm_num) (by norm_num) (by norm_num) sharp1
    (by norm_num) (by norm_num) (by norm_num)
    (ratio_lower (p:=25) (q:=24) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
    (ratio (p:=25) (q:=24) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e1 := step p (u:=0.217) (v:=0.254) (R:=0.85566347)
    (by norm_num) (by norm_num) sharp2
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=100) (q:=101) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e2 := step p (u:=0.254) (v:=0.294) (R:=0.87112705)
    (by norm_num) (by norm_num) sharp3
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=50) (q:=53) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e3 := step p (u:=0.294) (v:=0.335) (R:=0.88903978)
    (by norm_num) (by norm_num) sharp4
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=100) (q:=111) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e4 := step p (u:=0.335) (v:=0.379) (R:=0.89907916)
    (by norm_num) (by norm_num) sharp5
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=25) (q:=29) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e5 := step p (u:=0.379) (v:=0.425) (R:=0.90967138)
    (by norm_num) (by norm_num) sharp6
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=100) (q:=121) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e6 := step p (u:=0.425) (v:=0.474) (R:=0.91704228)
    (by norm_num) (by norm_num) sharp7
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=50) (q:=63) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e7 := step p (u:=0.474) (v:=1/2) (R:=0.96005573)
    (by norm_num) (by norm_num) sharp8
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=100) (q:=131) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  linarith only [h.1,h.2,e0,e1,e2,e3,e4,e5,e6,e7]

private theorem weak_result (p : Profile U L A) (hU : log (π/2) ≤ U) :
    log 2.213056 < L := by
  by_contra! hL
  have hp : (-1.537117253) ≤ log (43/200) ∧ log (43/200) ≤ (-1.537117249) :=
    (shifted (k:=(-2)) (x:=-7/93) (l:=(-1.537117253)) (h:=(-1.537117249)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  have hq : (-1.255266101) ≤ log (57/200) ∧ log (57/200) ≤ (-1.255266097) :=
    (shifted (k:=(-2)) (x:=7/107) (l:=(-1.255266101)) (h:=(-1.255266097)) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  have ht : 0.794374364 ≤ log 2.213056 ∧ log 2.213056 ≤ 0.794374368 :=
    (shifted (k:=1) (x:=3329/65829) (l:=0.794374364) (h:=0.794374368) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  have hw : 0.451582699 ≤ log (9817477/6250000) ∧ log (9817477/6250000) ≤ 0.451582703 :=
    (shifted (k:=1) (x:=-2682523/22317477) (l:=0.451582699) (h:=0.451582703) (by norm_num) (by norm_num)
      (by norm_num [partialLog,remainder]) (by norm_num [partialLog,remainder]))
  have low := (hw.1.trans (log_le_log (by norm_num) (by linarith only [pi_gt_d20] :
      (9817477/6250000:ℝ) ≤ π/2))).trans hU
  have hd : 0.341657452 ≤ Grid.D (1/2) 0.215 := by
    unfold Grid.D
    rw [show (1:ℝ)/2-0.215=57/200 by norm_num,log_div (by norm_num) (by norm_num),log_one]
    linarith only [hp.2,hq.2,two.2]
  have h := binary p low (hL.trans ht.2) (by norm_num) (by norm_num) hd
  have e0 := step p (u:=0.215) (v:=0.257) (R:=0.86940048)
    (by norm_num) (by norm_num) weak1
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=40) (q:=51) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e1 := step p (u:=0.257) (v:=0.298) (R:=0.89615444)
    (by norm_num) (by norm_num) weak2
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=20) (q:=27) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e2 := step p (u:=0.298) (v:=0.342) (R:=0.90787944)
    (by norm_num) (by norm_num) weak3
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=40) (q:=57) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e3 := step p (u:=0.342) (v:=0.39) (R:=0.91616635)
    (by norm_num) (by norm_num) weak4
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=2) (q:=3) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e4 := step p (u:=0.39) (v:=0.442) (R:=0.92360697)
    (by norm_num) (by norm_num) weak5
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=40) (q:=63) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e5 := step p (u:=0.442) (v:=0.498) (R:=0.93025449)
    (by norm_num) (by norm_num) weak6
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=20) (q:=33) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  have e6 := step p (u:=0.498) (v:=1/2) (R:=0.99767921)
    (by norm_num) (by norm_num) weak7
    (by norm_num) (by norm_num) (by norm_num)
    (ratio (p:=40) (q:=69) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num))
  linarith only [h.1,h.2,e0,e1,e2,e3,e4,e5,e6]


end Piecewise

theorem Model.sharp_multi {U L : ℝ} (m : Model U L) (hU : log 2 ≤ U) :
    log 2.40286 < L := by
  obtain ⟨_,p⟩ := m.extract
  exact Piecewise.sharp_result p hU

theorem Model.weak_multi {U L : ℝ} (m : Model U L) (hU : log (π/2) ≤ U) :
    log 2.213056 < L := by
  obtain ⟨_,p⟩ := m.extract
  exact Piecewise.weak_result p hU

end Kalai.Skew
