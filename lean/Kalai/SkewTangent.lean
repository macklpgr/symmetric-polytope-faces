import Kalai.SkewData
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact scalar reduction for the blue probabilities. -/
open Real Set
noncomputable section
namespace Kalai.Skew

private def T (m x : ℝ) :=
  m + m*log x - m*x - 1/2*log (1-exp (-(m*x)))

private theorem slope {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (m : ℝ) :
    x * (1-exp (-(m*y))) ≤ y * (1-exp (-(m*x))) := by
  have hy := hx.trans_le hxy
  have e := convexOn_exp.2 (Set.mem_univ (-(m*y))) (Set.mem_univ 0 : (0:ℝ) ∈ univ)
    (show 0 ≤ x/y by positivity)
    (sub_nonneg.mpr ((div_le_one hy).mpr hxy)) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    show x/y * -(m*y) = -(m*x) by field_simp,exp_zero] at e
  have h := mul_le_mul_of_nonneg_left e hy.le
  field_simp at h
  rw [mul_comm y m] at h
  linarith only [h]

private theorem diff {x m : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (T m) (m*((2-x)*(1-exp (-(m*x)))-x)/(2*x*(1-exp (-(m*x))))) x := by
  have h : 0 < 1-exp (-(m*x)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (mul_pos hm hx)))
  have q := (hasDerivAt_id' x).const_mul m
  have d := ((q.neg.exp.const_sub 1).log h.ne').const_mul (1/2:ℝ)
  have t := ((((hasDerivAt_log hx.ne').const_mul m).const_add m).sub q).sub d
  convert t using 1
  · rfl
  simp only [Pi.neg_apply]
  field_simp
  ring

private theorem max_at {p m : ℝ} (hp : 0 < p) (hu : p < 1) (hm : 0 < m)
    (eq : (2-p)*(1-exp (-(m*p))) = p) {x : ℝ} (hx : 0 < x) (_hx' : x ≤ 1) :
    T m x ≤ T m p := by
  have dif : DifferentiableOn ℝ (T m) (Ioi 0) := fun t ht =>
    (diff hm ht).differentiableAt.differentiableWithinAt
  rcases le_total x p with e | e
  · have sub : Icc x p ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hx ht.1
    apply monotoneOn_of_deriv_nonneg (convex_Icc x p) (dif.mono sub).continuousOn
      (dif.mono (interior_subset.trans sub)) _ (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e
    intro t ht
    have ht' := interior_subset ht
    have h : 0 < t := sub ht'
    rw [(diff hm h).deriv]
    have d := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hm h)))
    refine div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr ?_)) (by positivity)
    have z := mul_le_mul_of_nonneg_left (slope h ht'.2 m) (show 0 ≤ 2-p by linarith)
    apply le_of_mul_le_mul_left _ hp
    linarith only [z,congrArg (fun q => t*q) eq,mul_nonneg hp.le (mul_nonneg
      (sub_nonneg.mpr ht'.2) d.le)]
  · have sub : Icc p x ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hp ht.1
    apply antitoneOn_of_deriv_nonpos (convex_Icc p x) (dif.mono sub).continuousOn
      (dif.mono (interior_subset.trans sub)) _ (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e
    intro t ht
    have ht' := interior_subset ht
    have h : 0 < t := sub ht'
    rw [(diff hm h).deriv]
    have d := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hm h)))
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm.le
      (sub_nonpos.mpr ?_)) (by positivity)
    have z := mul_le_mul_of_nonneg_left (slope hp ht'.1 m) (show 0 ≤ 2-p by linarith)
    apply le_of_mul_le_mul_left _ hp
    linarith only [z,congrArg (fun q => t*q) eq,mul_nonneg hp.le (mul_nonneg
      (sub_nonneg.mpr ht'.1) d.le)]


/-- A rational checkpoint for the one-variable inequality. -/
theorem major_at {p κ a : ℝ} (hp : 0 < p) (hu : p < 1)
    (small : log ((2-p)/(2-2*p))/p ≤ 1+κ)
    (bound : log ((2-p)/(2-2*p))/p*(1+log p-p) - 1/2*log (p/(2-p)) ≤ a) :
    Majorant κ a := by
  let m := log ((2-p)/(2-2*p))/p
  have ht : 0 < 2-2*p := by linarith
  have ht' : 0 < 2-p := by linarith
  have hm : 0 < m := div_pos (log_pos ((one_lt_div ht).mpr (by linarith))) hp
  have heq : 1-exp (-(m*p)) = p/(2-p) := by
    unfold m
    rw [div_mul_cancel₀ _ hp.ne',exp_neg,exp_log (by positivity),inv_div]
    field_simp
    ring
  have eq : (2-p)*(1-exp (-(m*p))) = p := by
    rw [heq,mul_div_cancel₀ _ ht'.ne']
  intro x hx hx'
  have h1 : 1+log x-x ≤ 0 := by linarith only [log_le_sub_one_of_pos hx]
  have h2 := mul_le_mul_of_nonpos_right (show m ≤ 1+κ from small) h1
  have h3 := log_le_log (sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos hm hx)))) (sub_le_sub_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (show m ≤ 1+κ from small) hx.le))) 1)
  have h4 := max_at hp hu hm eq hx hx'
  unfold T at h4
  rw [heq] at h4
  change m * _ - _ ≤ a at bound
  linarith only [bound,h2,h3,h4]

