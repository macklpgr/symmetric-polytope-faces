import Kalai.IntegerLog

/-! Safe steps of the piecewise entropy comparison. Rank and height use
a common fixed-point denominator. Log bounds use a finer denominator. -/
noncomputable section
namespace Kalai.Skew.Fine
open Real RationalLines
def sc : ℕ := 10^18
theorem scpos : (0:ℝ) < sc := by norm_num [sc]

def tangent (a p m : ℕ) : Bool :=
  let x := 2*sc-p
  let y := 2*sc-2*p
  let l := lo 34 x y
  let h := hi 34 x y
  let t := lo 26 sc p
  let b := hi 34 x p
  decide (0 < p) && decide (p < sc) && sound 34 x y && sound 26 sc p && sound 34 x p &&
  decide (h*sc*sc ≤ m*p*unit) && decide (sc*unit ≤ sc*t+unit*p) &&
  decide (2*sc*l*(sc*unit)+sc*b*unit*p ≤
    2*sc*l*(sc*t+unit*p)+2*a*unit*unit*p)

set_option maxHeartbeats 2000000

private theorem tan_real {p a m s d l h t b : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hp : 0 < p) (hu : p < s) (hl : 0 ≤ l)
    (hM : l/d ≤ log ((2*s-p)/(2*s-2*p)) ∧ log ((2*s-p)/(2*s-2*p)) ≤ h/d)
    (ht : t/d ≤ log (s/p)) (hb : log ((2*s-p)/p) ≤ b/d)
    (hm : h*s*s ≤ m*p*d) (hneg : s*d ≤ s*t+d*p)
    (ha : 2*s*l*(s*d)+s*b*d*p ≤ 2*s*l*(s*t+d*p)+2*a*d*d*p) :
    Majorant (m/s-1) (a/s) := by
  have hx : 0 < 2*s-p := by linarith
  refine checkpoint (p:=p/s) (l:=l/d) (h:=h/d) (U:=-(t/d)) (V:=-(b/d))
    (by positivity) ((div_lt_one hs).mpr hu) ?_ ?_ ?_ (by positivity) ?_ ?_ ?_
  · rw [show (2-p/s)/(2-2*(p/s))=(2*s-p)/(2*s-2*p) by
      rw [show 2-p/s=(2*s-p)/s by field_simp, show 2-2*(p/s)=(2*s-2*p)/s by field_simp]
      exact div_div_div_cancel_right₀ hs.ne' _ _]
    exact hM
  · rw [← inv_div, log_inv]
    exact neg_le_neg ht
  · rw [show (p/s)/(2-p/s)=((2*s-p)/p)⁻¹ by
      rw [show 2-p/s=(2*s-p)/s by field_simp,div_div_div_cancel_right₀ hs.ne',inv_div],
      log_inv]
    exact neg_le_neg hb
  · rw [show 1+(m/s-1)=m/s by ring]
    field_simp
    linarith only [hm]
  · field_simp
    linarith only [hneg]
  · field_simp
    linarith only [ha]

theorem tangent_ok {a p m : ℕ} (hc : tangent a p m) :
    Majorant ((m:ℝ)/sc-1) ((a:ℝ)/sc) := by
  simp only [tangent,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,hu⟩,hM⟩,ht⟩,hb⟩,hm⟩,hn⟩,ha⟩ := hc
  have h₁ := log_ok hM
  have h₂ := (log_ok ht).1
  have h₃ := (log_ok hb).2
  rw [Nat.cast_sub (by omega : p ≤ 2*sc),Nat.cast_sub (by omega : 2*p ≤ 2*sc),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h₁
  rw [Nat.cast_sub (by omega : p ≤ 2*sc),Nat.cast_mul,Nat.cast_ofNat] at h₃
  refine tan_real scpos unit_pos (by positivity) (by exact_mod_cast hu) (by positivity)
    h₁ h₂ h₃ ?_ ?_ ?_
  · exact_mod_cast hm
  · exact_mod_cast hn
  · exact_mod_cast ha


def pass (v u x y m : ℕ) : Bool :=
  sound 5 v u && sound 5 x y &&
  ((decide (sc < m) && decide (m * hi 5 x y ≤ sc * lo 5 v u)) ||
   (decide (m < sc) && decide (sc * hi 5 v u ≤ m * lo 5 x y)))

def check (u v w z a p m : ℕ) : Bool :=
  decide (0 < u) && decide (u < v) && decide (2*v ≤ sc) && decide (0 < m) &&
  tangent a p m && pass v u (m*w+a*v-sc*w) (m*z+a*u-sc*z) m

private theorem ratio_ok {v u x y m : ℕ} (hc : pass v u x y m) :
    0 < y ∧ y ≤ x ∧
    ((sc < m ∧ (m:ℝ)*log ((x:ℝ)/y) ≤ (sc:ℝ)*log ((v:ℝ)/u)) ∨
     (m < sc ∧ (sc:ℝ)*log ((v:ℝ)/u) ≤ (m:ℝ)*log ((x:ℝ)/y))) := by
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hv,hx⟩,hr⟩ := hc
  have hv' := log_ok hv
  have hx' := log_ok hx
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at hx
  refine ⟨hx.1.1.1,hx.1.1.2,?_⟩
  rcases hr with ⟨hm,h⟩|⟨hm,h⟩
  · refine Or.inl ⟨hm,(mul_le_mul_of_nonneg_left hx'.2 (Nat.cast_nonneg m)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hv'.1 scpos.le))⟩
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos.le
  · refine Or.inr ⟨hm,(mul_le_mul_of_nonneg_left hv'.2 scpos.le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hx'.1 (Nat.cast_nonneg m)))⟩
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos.le

variable {U L : ℝ} {A : ℝ → ℝ}


private theorem travel (P : Profile U L A) {δ s u v m w z a x y : ℝ}
    (hd : 0 ≤ δ) (hs : 0 < s) (hu : 0 < u) (huv : u < v) (hv : 2*v ≤ s)
    (hm : 0 < m) (ha : 0 ≤ a) (ht : Majorant (m/s-1) (a/s))
    (ex : x = m*w+a*v-s*w) (ey : y = m*z+a*u-s*z)
    (hy : 0 < y) (hxy : y ≤ x)
    (hg : (s < m ∧ m*log (x/y) ≤ s*log (v/u)) ∨
      (m < s ∧ s*log (v/u) ≤ m*log (x/y)))
    (h : A (v/s) ≤ w/s+δ) : A (u/s) ≤ z/s+δ := by
  have hv' := hu.trans huv
  have hx := hy.trans_le hxy
  have hne : m - s ≠ 0 := by rcases hg with h|h <;> linarith [h.1]
  have hk : m/s-1 ≠ 0 := sub_ne_zero.mpr (by
    rw [Ne,div_eq_iff hs.ne']; simpa using sub_ne_zero.mp hne)
  have H := P.compare_signed _ _ (by rw [show 1+(m/s-1)=m/s by ring]; positivity)
    hk (by positivity) ht (u/s) (v/s) (by positivity) ((div_lt_div_iff_of_pos_right hs).mpr huv)
    ((div_le_iff₀ hs).mpr (by linarith))
  rw [div_div_div_cancel_right₀ hs.ne',show 1+(m/s-1)=m/s by ring, one_div, inv_div] at H
  let r := (u/v)^(s/m)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one hv').mpr huv.le) (by positivity)
  have hlog : log r = -(s/m * log (v/u)) := by
    unfold r
    rw [log_rpow (by positivity),← inv_div v u,log_inv,mul_neg]
  have e₁ : w/s+a/s/(m/s-1)*(v/s) = x/(s*(m-s)) := by
    rw [ex]; field_simp; ring
  have e₂ : z/s+a/s/(m/s-1)*(u/s) = y/(s*(m-s)) := by
    rw [ey]; field_simp; ring
  have key : r*(w/s+a/s/(m/s-1)*(v/s)) ≤ z/s+a/s/(m/s-1)*(u/s) := by
    rw [e₁,e₂,← mul_div_assoc]
    have hxlog : log (x/y) = log x-log y := log_div hx.ne' hy.ne'
    rcases hg with ⟨hsm,hg⟩|⟨hsm,hg⟩
    · apply div_le_div_of_nonneg_right _ (mul_pos hs (sub_pos.mpr hsm)).le
      apply (log_le_log_iff (mul_pos hr hx) hy).mp
      rw [log_mul hr.ne' hx.ne',hlog]
      field_simp
      rw [hxlog] at hg
      linarith
    · rw [div_eq_mul_inv,div_eq_mul_inv]
      apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr (mul_neg_of_pos_of_neg hs
        (sub_neg.mpr hsm)).le)
      apply (log_le_log_iff hy (mul_pos hr hx)).mp
      rw [log_mul hr.ne' hx.ne',hlog]
      field_simp
      rw [hxlog] at hg
      linarith
  have hh := mul_le_mul_of_nonneg_left h hr.le
  have hh' := mul_le_mul_of_nonneg_right hr' hd
  change _ ≤ r * _ at H
  linarith only [H,hh,hh',key]


theorem tick (P : Profile U L A) {δ : ℝ} (hd : 0 ≤ δ) {u v w z a p m : ℕ}
    (hc : check u v w z a p m)
    (h : A ((v:ℝ)/sc) ≤ (w:ℝ)/sc + δ) :
    A ((u:ℝ)/sc) ≤ (z:ℝ)/sc + δ := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hu,huv⟩,hv⟩,hm⟩,ht⟩,hr⟩ := hc
  obtain ⟨hy,hxy,hlog⟩ := ratio_ok hr
  have hy' := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hy)
  have hx' := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (hy.trans_le hxy))
  refine travel (x:=((m*w+a*v-sc*w:ℕ):ℝ)) (y:=((m*z+a*u-sc*z:ℕ):ℝ)) P hd scpos
    (by exact_mod_cast hu) (by exact_mod_cast huv) (by exact_mod_cast hv) (by exact_mod_cast hm)
    (Nat.cast_nonneg a) (tangent_ok ht) ?_ ?_ (by exact_mod_cast hy) (by exact_mod_cast hxy) ?_ h
  · rw [Nat.cast_sub hx']; push_cast; rfl
  · rw [Nat.cast_sub hy']; push_cast; rfl
  · rcases hlog with t|t
    · exact Or.inl ⟨by exact_mod_cast t.1,t.2⟩
    · exact Or.inr ⟨by exact_mod_cast t.1,t.2⟩
end Kalai.Skew.Fine
