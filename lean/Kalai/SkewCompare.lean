import Kalai.Comparison

/-!
# A two-sided discrete comparison

For positive or negative shifted slopes, the terminal value of the translated
sequence may have either sign. Bound the product of the recurrence factors
from both sides by ratios of shifted powers.
-/
noncomputable section
open Real
namespace Kalai.Link

private theorem factor_upper {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    1-v/x ≤ (x/(x+1))^v := by
  have hl := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) hx.ne'] at hl
  have e : (x+1)/x-1=1/x := by field_simp; ring
  rw [e] at hl
  rw [rpow_def_of_pos (by positivity),log_div hx.ne' (by positivity)]
  have h := Real.add_one_le_exp ((log x - log (x+1))*v)
  rw [div_eq_mul_one_div v x]
  linarith only [h,mul_le_mul_of_nonneg_left hl hv.le]

private theorem factor_lower {x v : ℝ} (hv : 0 < v) (hx : v < x) :
    ((x-v)/(x+1-v))^v ≤ 1-v/(x+1) := by
  have hy : 0 < x+1-v := by linarith
  have hz : 0 < x-v := by linarith
  have hu : 0 < x+1 := by linarith
  have hs : 0 < (x-v)/(x+1-v) := div_pos hz hy
  have ht : 0 < 1-v/(x+1) := sub_pos.mpr ((div_lt_one hu).mpr (by linarith))
  apply (log_le_log_iff (rpow_pos_of_pos hs _) ht).mp
  rw [log_rpow hs]
  have h₁ := log_le_sub_one_of_pos hs
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at h₂
  have he : (1-v/(x+1))⁻¹-1 = -(((x-v)/(x+1-v)-1)*v) := by
    rw [show 1-v/(x+1)=(x+1-v)/(x+1) by field_simp]
    field_simp
    ring
  rw [he] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hv.le]

private theorem telescope_general (Z : ℕ → ℝ) {v : ℝ} (hv : 0 < v)
    {i j : ℕ} (hi : v < i) (hij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → Z k ≤ (1-v/(k+1:ℝ)) * Z (k+1)) :
    Z i ≤ max ((((i:ℝ)+1)/(j+1))^v * Z j) ((((i:ℝ)-v)/(j-v))^v * Z j) := by
  have aux (s : ℝ) (hs : 0 < (i:ℝ)+s)
      (fac : ∀ k : ℕ, i ≤ k →
        (1-v/(k+1:ℝ)) * Z j ≤ (((k:ℝ)+s)/(k+1+s))^v * Z j) :
      Z i ≤ (((i:ℝ)+s)/(j+s))^v * Z j := by
    have hj := add_le_add_left (show (i:ℝ) ≤ j by exact_mod_cast hij) s
    have hj' : 0 < (j:ℝ)+s := by linarith
    suffices ∀ k : ℕ, i ≤ k → k ≤ j → Z k ≤ (((k:ℝ)+s)/(j+s))^v * Z j from
      this _ le_rfl hij
    intro k hk hkj
    induction hkj using Nat.decreasingInduction with
    | self => simp [div_self hj'.ne']
    | of_succ k hkj ih =>
      have hki : (i:ℝ) ≤ k := by exact_mod_cast hk
      have hd : 0 < (k:ℝ)+s := by linarith
      have hn : 0 < (k:ℝ)+1+s := by linarith
      have hp : 0 ≤ 1-v/(k+1:ℝ) := sub_nonneg.mpr
        ((div_le_one (by positivity)).mpr (by linarith))
      refine (step _ hk hkj).trans ((mul_le_mul_of_nonneg_left (ih (by omega)) hp).trans ?_)
      rw [Nat.cast_succ,mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (fac _ hk) (by positivity)).trans ?_
      rw [← mul_assoc,mul_comm _ ((((k:ℝ)+s)/(k+1+s))^v),
        ← Real.mul_rpow (by positivity) (by positivity),div_mul_div_cancel₀ hn.ne']
  rcases le_total 0 (Z j) with h|h
  · apply le_max_of_le_left
    exact aux 1 (by positivity) fun k _ =>
      mul_le_mul_of_nonneg_right (factor_upper (by positivity) hv) h
  · apply le_max_of_le_right
    simp only [sub_eq_add_neg]
    exact aux (-v) (by linarith) fun k hk =>
      mul_le_mul_of_nonpos_right (factor_lower hv (hi.trans_le (by exact_mod_cast hk))) h

theorem finite_signed (A : ℕ → ℝ) {κ a C : ℝ}
    (hk : 0 < 1+κ) (hne : κ ≠ 0)
    {i j : ℕ} (hi : 1/(1+κ) < (i:ℝ)) (hij : i ≤ j)
    (localBound : ∀ k, i ≤ k → k < j →
      A (k+1) ≤ (1+κ)*(k+1:ℝ)*(A (k+1)-A k)+a*(k+1)+C) :
    A i + a/κ*i - C ≤
      max ((((i:ℝ)+1)/(j+1))^(1/(1+κ)) * (A j + a/κ*j - C))
        ((((i:ℝ)-1/(1+κ))/(j-1/(1+κ)))^(1/(1+κ)) * (A j + a/κ*j - C)) := by
  let Z (k : ℕ) := A k + a/κ*k - C
  apply telescope_general Z (by positivity) hi hij
  intro k h₁ h₂
  have h := localBound k h₁ h₂
  unfold Z
  rw [Nat.cast_succ]
  apply le_of_mul_le_mul_left _ (show 0 < (1+κ)*(k+1:ℝ) by positivity)
  have he : (1+κ)*((k:ℝ)+1) * ((1-1/(1+κ)/(k+1:ℝ))*(A (k+1)+a/κ*(k+1:ℝ)-C)) -
      (1+κ)*((k:ℝ)+1)*(A k+a/κ*k-C) =
      (1+κ)*(k+1:ℝ)*(A (k+1)-A k)+a*(k+1)+C-A (k+1) := by
    field_simp
    ring
  linarith only [he,h]

end Kalai.Link
