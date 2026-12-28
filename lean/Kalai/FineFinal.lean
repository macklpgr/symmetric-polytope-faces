import Kalai.IntegerLog
import Kalai.Central

/-! Endpoint checks for the finite sharp tangent schedule. -/

namespace Kalai.Skew.Fine
open Real

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem lower {n x y m : ℕ} (h : sound n x y) (hm : m ≤ lo n x y) :
    (m:ℝ) / unit ≤ log ((x:ℝ)/y) :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) unit_pos.le).trans (log_ok h).1

private theorem upper {n x y m : ℕ} (h : sound n x y) (hm : hi n x y ≤ m) :
    log ((x:ℝ)/y) ≤ (m:ℝ) / unit :=
  (log_ok h).2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) unit_pos.le)

private theorem log2_lo : 0.693147180559945 ≤ log 2 := by
  have h := lower (n:=23) (x:=2) (y:=1) (m:=693147180559945000000)
    (by decide +kernel) (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h

private theorem log2_hi : log 2 ≤ 0.693147180559946 := by
  have h := upper (n:=23) (x:=2) (y:=1) (m:=693147180559946000000)
    (by decide +kernel) (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h

private theorem target : log 2.4028988 ≤ 0.876675841843376 := by
  have h := upper (n:=29) (x:=24028988) (y:=10000000) (m:=876675841843376000000)
    (by decide +kernel) (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h

private theorem log_z : log 0.18924782 ≤ -1.664697905885482 := by
  have h := lower (n:=66) (x:=100000000) (y:=18924782) (m:=1664697905885482000000)
    (by decide +kernel) (by decide +kernel)
  have h' : 1.664697905885482 ≤ log ((0.18924782:ℝ)⁻¹) := by
    norm_num [unit] at h ⊢
    exact h
  rw [log_inv] at h'
  linarith only [h']

private theorem log_rest : log 0.31075218 ≤ -1.168759533330324 := by
  have h := lower (n:=39) (x:=100000000) (y:=31075218) (m:=1168759533330324000000)
    (by decide +kernel) (by decide +kernel)
  have h' : 1.168759533330324 ≤ log ((0.31075218:ℝ)⁻¹) := by
    norm_num [unit] at h ⊢
    exact h
  rw [log_inv] at h'
  linarith only [h']


/-- A finite upper comparison on the two specified ranks suffices. -/
theorem finish {U L : ℝ} {A : ℝ → ℝ} (p : Profile U L A) (hU : log 2 ≤ U)
    (h : ∀ δ : ℝ, 0 ≤ δ → A (1/2) ≤ (254809259636257833:ℝ)/10^18 + δ →
      A 0.18924782 ≤ (148132770927746838:ℝ)/10^18 + δ) : log 2.4028988 < L := by
  by_contra! hL
  have h0 : 0 ≤ A (1/2) - (254809259636257833:ℝ)/10^18 := by
    linarith only [p.main,hU,hL,target,log2_lo]
  have hs := h _ h0 (by linarith only)
  have hj := p.joint 0.18924782 (by norm_num) (by norm_num)
  unfold Grid.D at hj
  rw [show (1:ℝ)/2-0.18924782=0.31075218 by norm_num,
    log_div (by norm_num) (by norm_num),log_one] at hj
  linarith only [hL,target,hj,hs,log2_hi,log_z,log_rest]

end Kalai.Skew.Fine
