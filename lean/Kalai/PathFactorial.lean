import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Logarithmic estimates for counting the permutations of each outgoing queue. -/

namespace Kalai.Section.Tour
open Real

private theorem log_fact_succ (n : ℕ) :
    log ((n+1).factorial : ℝ) = log ((n:ℝ)+1) + log (n.factorial : ℝ) := by
  have hf := Nat.factorial_pos n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    log_mul (by positivity) (by positivity)]

private theorem log_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (by field_simp)

theorem fac_lo (n : ℕ) : (n:ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [log_fact_succ, Nat.cast_succ]
    by_cases hn : n = 0
    · subst n
      simp
    have h := log_step (a := n) (b := (n:ℝ)+1) (by positivity) (by positivity)
    linarith

theorem fac_hi (n : ℕ) : Real.log (n.factorial : ℝ) ≤ ((n:ℝ)+1)*Real.log n - n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [log_fact_succ, Nat.cast_succ]
    by_cases hn : n = 0
    · subst n
      simp
    have h := log_step (a := (n:ℝ)+1) (b := n) (by positivity) (by positivity)
    linarith

end Kalai.Section.Tour
