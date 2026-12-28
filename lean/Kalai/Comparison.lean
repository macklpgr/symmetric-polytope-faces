import Kalai.ContinuousLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! From an absolute local entropy estimate to comparisons between any two scaled ranks.
The local geometric estimate is a separate input. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Kalai.Link

private theorem factor {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    1-v/x ≤ (x/(x+1))^v := by
  have hl := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) hx.ne'] at hl
  have e : (x+1)/x-1=1/x := by field_simp; ring
  rw [e] at hl
  rw [rpow_def_of_pos (by positivity),log_div hx.ne' (by positivity)]
  have h := Real.add_one_le_exp ((log x - log (x+1))*v)
  rw [div_eq_mul_one_div v x]
  linarith only [h,mul_le_mul_of_nonneg_left hl hv.le]

private theorem telescope (Z : ℕ → ℝ) {v C : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    {i j : ℕ} (hij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j →
      Z k ≤ (1-v/(k+1:ℝ)) * Z (k+1) + C * (v/(k+1:ℝ))) :
    Z i ≤ (((i:ℝ)+1)/(j+1))^v * Z j + C - C * (((i:ℝ)+1)/(j+1))^v ∨
    Z i ≤ C := by
  by_cases hc : Z i ≤ C
  · exact Or.inr hc
  left
  have hbase : 0 < Z i - C := sub_pos.mpr (not_le.mp hc)
  have aux : ∀ k, i ≤ k → k ≤ j →
      Z i - C ≤ (((i:ℝ)+1)/(k+1))^v * (Z k - C) := by
    intro k hik
    induction k, hik using Nat.le_induction with
    | base => intro _; simp [div_self (by positivity : (i:ℝ)+1 ≠ 0)]
    | succ k hik ih =>
      intro hk
      have ih' := ih (by omega)
      have hp : 0 < Z k - C :=
        pos_of_mul_pos_right (hbase.trans_le ih') (by positivity)
      have ht : Z k - C ≤ (1-v/(k+1:ℝ)) * (Z (k+1)-C) := by
        linarith only [step k hik (by omega)]
      have hn : 0 ≤ 1-v/(k+1:ℝ) := sub_nonneg.mpr
        ((div_le_one (by positivity)).mpr (hv'.trans (by simp)))
      have hp' := pos_of_mul_pos_right (hp.trans_le ht) hn
      have hfac := mul_le_mul_of_nonneg_right
        (factor (show 0 < (k:ℝ)+1 by positivity) hv) hp'.le
      refine ih'.trans ((mul_le_mul_of_nonneg_left (ht.trans hfac) (by positivity)).trans ?_)
      rw [← mul_assoc,← Real.mul_rpow (by positivity) (by positivity), Nat.cast_succ,
        div_mul_div_cancel₀ (by positivity)]
  linarith only [aux j hij le_rfl]

theorem finite (A : ℕ → ℝ) {κ a C : ℝ} (hk : 0 < κ) (ha : 0 ≤ a) (hc : 0 ≤ C)
    {i j : ℕ} (hij : i ≤ j) (hz : ∀ k, i ≤ k → k ≤ j → 0 ≤ A k)
    (localBound : ∀ k, i ≤ k → k < j →
      A (k+1) ≤ (1+κ)*(k+1:ℝ)*(A (k+1)-A k)+a*(k+1)+C) :
    A i + a/κ*i ≤ (((i:ℝ)+1)/(j+1))^(1/(1+κ)) * (A j + a/κ*j) + C := by
  let Z (k : ℕ) := A k + a/κ*k
  have vz : ∀ k, i ≤ k → k ≤ j → 0 ≤ Z k := by
    intro k hi hj
    exact add_nonneg (hz k hi hj) (by positivity)
  have h := telescope Z (C := C) (show 0 < 1/(1+κ) by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith) hij
  have step : ∀ k, i ≤ k → k < j →
      Z k ≤ (1-1/(1+κ)/(k+1:ℝ))*Z (k+1) + C*(1/(1+κ)/(k+1:ℝ)) := by
    intro k hi hj
    unfold Z
    rw [Nat.cast_succ]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (localBound k hi hj) hk.le]
  change Z i ≤ _ * Z j + C
  rcases h step with h|h
  · exact h.trans (sub_le_self _ (by positivity))
  · exact h.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (vz j hij le_rfl)))


/-- Passing the local estimates to any two positive limiting ranks. -/
theorem scaled {κ a C u v F G : ℝ} (hk : 0 < κ) (ha : 0 ≤ a) (hc : 0 ≤ C)
    {s i j : ℕ → ℕ} {A : ℕ → ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hv : 0 < v)
    (hi : Tendsto (fun n => (i n:ℝ)/s n) atTop (𝓝 u))
    (hj : Tendsto (fun n => (j n:ℝ)/s n) atTop (𝓝 v))
    (hf : Tendsto (fun n => A n (i n)/s n) atTop (𝓝 F))
    (hg : Tendsto (fun n => A n (j n)/s n) atTop (𝓝 G))
    (h : ∀ᶠ n in atTop, i n ≤ j n ∧
      (∀ k, i n ≤ k → k ≤ j n → 0 ≤ A n k) ∧
      (∀ k, i n ≤ k → k < j n →
        A n (k+1) ≤ (1+κ)*(k+1:ℝ)*(A n (k+1)-A n k)+a*(k+1)+C)) :
    F + a/κ*u ≤ (u/v)^(1/(1+κ)) * (G + a/κ*v) := by
  have hz : Tendsto (fun n => (1:ℝ) / s n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  have fac := ((hi.add hz).div (hj.add hz) (by simpa using hv.ne')).rpow_const
    (Or.inr (show 0 ≤ (1:ℝ)/(1+κ) by positivity))
  simp only [add_zero] at fac
  have lhs := hf.add (hi.const_mul (a/κ))
  have rhs := (fac.mul (hg.add (hj.const_mul (a/κ)))).add (hz.const_mul C)
  rw [mul_zero,add_zero] at rhs
  refine le_of_tendsto_of_tendsto lhs rhs ?_
  filter_upwards [h,hs.eventually (eventually_gt_atTop 0)] with n hn hn'
  have pos : 0 < (s n:ℝ) := by exact_mod_cast hn'
  have hf' := div_le_div_of_nonneg_right (finite (A n) hk ha hc hn.1 hn.2.1 hn.2.2) pos.le
  simp only [Pi.div_apply, ← add_div,div_div_div_cancel_right₀ pos.ne']
  rw [mul_one_div C]
  simpa only [add_div,mul_div_assoc,mul_one] using hf'

end Kalai.Link
