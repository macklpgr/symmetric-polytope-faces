import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exponential rates and Cartesian powers

We work with log rates so that polynomial losses disappear before passing
to a limit. The extra term `m * (log n - 1)` records factorial growth. In
balanced products the coefficient `m` cancels.
-/

open Filter Real
open scoped Topology
noncomputable section

namespace Kalai

/-- The log of `f n`, divided by `n`, is `m * (log n - 1) + log b + o(1)`. -/
structure Rate (f : ℕ → ℝ) (m b : ℝ) : Prop where
  pos : ∀ n, 0 < f n
  base : 0 < b
  tendsto : Tendsto (fun n : ℕ => log (f n) / n - m * (log n - 1)) atTop (𝓝 (log b))

namespace Rate

variable {f g : ℕ → ℝ} {m n a b : ℝ}

theorem mul (h : Rate f m a) (k : Rate g n b) :
    Rate (fun s => f s * g s) (m + n) (a * b) where
  pos s := mul_pos (h.pos s) (k.pos s)
  base := mul_pos h.base k.base
  tendsto := by
    rw [log_mul h.base.ne' k.base.ne']
    refine (h.tendsto.add k.tendsto).congr fun s => ?_
    rw [log_mul (h.pos s).ne' (k.pos s).ne']
    ring

theorem div (h : Rate f m a) (k : Rate g n b) :
    Rate (fun s => f s / g s) (m - n) (a / b) where
  pos s := div_pos (h.pos s) (k.pos s)
  base := div_pos h.base k.base
  tendsto := by
    rw [log_div h.base.ne' k.base.ne']
    refine (h.tendsto.sub k.tendsto).congr fun s => ?_
    rw [log_div (h.pos s).ne' (k.pos s).ne']
    ring

theorem pow (h : Rate f m a) (r : ℕ) :
    Rate (fun s => (f s)^r) (r*m) (a^r) where
  pos s := pow_pos (h.pos s) r
  base := pow_pos h.base r
  tendsto := by
    rw [log_pow]
    refine (h.tendsto.const_mul (r : ℝ)).congr fun s => ?_
    rw [log_pow]
    ring

theorem log_over_nat :
    Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem log_factorial :
    Tendsto (fun n : ℕ => log (n.factorial : ℝ) / n - (log n - 1)) atTop (𝓝 0) := by
  have h₁ := (Stirling.tendsto_stirlingSeq_sqrt_pi.log
    (show Real.sqrt Real.pi ≠ 0 by positivity)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := (tendsto_const_nhds (x := log 2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := h₁.add ((h₂.add log_over_nat).const_mul (1 / 2 : ℝ))
  simp only [zero_add, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Stirling.log_stirlingSeq_formula, log_mul two_ne_zero hn',
    log_div hn' (exp_pos 1).ne', log_exp]
  field_simp
  ring

theorem factorial (k : ℕ) (hk : 0 < k) :
    Rate (fun s => ((k*s).factorial : ℝ)) k ((k : ℝ)^k) where
  pos s := by positivity
  base := by positivity
  tendsto := by
    have h := ((log_factorial.comp (tendsto_atTop_mono
      (fun s => Nat.le_mul_of_pos_left s hk) tendsto_id)).add_const (log k)).const_mul (k : ℝ)
    rw [zero_add] at h
    rw [log_pow]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_def, Nat.cast_mul, log_mul hk' hn']
    field_simp
    ring

theorem choose (k j : ℕ) (hj : 0 < j) (hjk : j < k) :
    Rate (fun s => ((k*s).choose (j*s) : ℝ)) 0
      ((k : ℝ)^k / ((j : ℝ)^j * ((k-j : ℕ) : ℝ)^(k-j))) := by
  have h := (factorial k (hj.trans hjk)).div
    ((factorial j hj).mul (factorial (k-j) (Nat.sub_pos_of_lt hjk)))
  rw [Nat.cast_sub hjk.le, add_sub_cancel, sub_self] at h
  rw [Nat.cast_sub hjk.le]
  convert h using 1
  ext s
  rw [eq_div_iff (by positivity), ← mul_assoc, Nat.sub_mul]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right s hjk.le)

end Rate

end Kalai
