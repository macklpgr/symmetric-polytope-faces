import Kalai.TourData
import Kalai.PathFactorial
import Kalai.IntegerLog

/-!
# Checking the two strict inequalities for the circulation

Use the same integer logarithm bounds as the fine face certificate,
after removing a power of two from each factorial argument.
-/
namespace Kalai.Section.Tour
open Kalai.Skew.Fine Finset Real

private def lower (n : ℕ) := lo 24 n (2^n.log2) + n.log2 * lo 24 2 1
private def upper (n : ℕ) := hi 24 n (2^n.log2) + n.log2 * hi 24 2 1
private def safe (n : ℕ) := sound 24 n (2^n.log2)

set_option maxHeartbeats 1000000

private theorem logTwo :
    (lo 24 2 1:ℝ) ≤ log 2 * unit ∧ log 2 * unit ≤ (hi 24 2 1:ℝ) := by
  have h := log_ok (n:=24) (x:=2) (y:=1) (by decide +kernel)
  rw [Nat.cast_one, div_one, Nat.cast_ofNat, div_le_iff₀ unit_pos,
    le_div_iff₀ unit_pos] at h
  exact h

private theorem bounded {n : ℕ} (h : safe n) :
    (lower n:ℝ) ≤ log (n:ℝ) * unit ∧ log (n:ℝ) * unit ≤ (upper n:ℝ) := by
  have hn := log_ok (show sound 24 n (2^n.log2) from h)
  have hp : 0 < n := by
    simp only [safe,sound,Bool.and_eq_true,decide_eq_true_eq] at h
    exact lt_of_lt_of_le h.1.1.1 h.1.1.2
  rw [div_le_iff₀ unit_pos, le_div_iff₀ unit_pos,
    log_div (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, log_pow] at hn
  have hl := mul_le_mul_of_nonneg_left logTwo.1 (Nat.cast_nonneg (α:=ℝ) n.log2)
  have hh := mul_le_mul_of_nonneg_left logTwo.2 (Nat.cast_nonneg (α:=ℝ) n.log2)
  unfold lower upper
  push_cast
  constructor <;> linarith only [hl,hh,hn.1,hn.2]

private theorem lower_ok {n : ℕ} (h : safe n) :
    ((n * lower n:ℕ):ℝ) ≤ (log (n.factorial:ℝ) + n) * unit := by
  have a := mul_le_mul_of_nonneg_left (bounded h).1 (Nat.cast_nonneg (α:=ℝ) n)
  have b := mul_le_mul_of_nonneg_right (fac_lo n) unit_pos.le
  push_cast
  linarith only [a,b]

private theorem upper_ok {n : ℕ} (h : safe n) :
    (log (n.factorial:ℝ) + n) * unit ≤ (((n+1) * upper n + unit:ℕ):ℝ) := by
  have a := mul_le_mul_of_nonneg_left (bounded h).2 (show (0:ℝ) ≤ n+1 by positivity)
  have b := mul_le_mul_of_nonneg_right (fac_hi n) unit_pos.le
  push_cast
  linarith only [a,b]

private theorem valid_m : ∀ s, safe (m s) := by decide +kernel
private theorem valid_k : ∀ e, safe (k e) := by decide +kernel

private theorem count_gap :
    1557540 * hi 24 2 1 + ∑ e, ((k e+1) * upper (k e) + unit)
    < ∑ s, m s * lower (m s) := by decide +kernel

private theorem base_gap :
    2000000 * hi 24 2 1 < 1557540 * lo 32 24353 10000 := by decide +kernel

private theorem log_bound :
    1557540 * log 2 + ∑ e, log ((k e).factorial:ℝ)
    < ∑ s, log ((m s).factorial:ℝ) := by
  have cl : (∑ s, ((m s * lower (m s):ℕ):ℝ)) ≤
      ∑ s, (log ((m s).factorial:ℝ) + (m s:ℝ)) * unit :=
    sum_le_sum fun s _ => lower_ok (valid_m s)
  have cu : (∑ e, (log ((k e).factorial:ℝ) + (k e:ℝ)) * unit) ≤
      ∑ e, (((k e + 1) * upper (k e) + unit:ℕ):ℝ) :=
    sum_le_sum fun e _ => upper_ok (valid_k e)
  have g : (1557540:ℝ) * (hi 24 2 1:ℝ) +
      ∑ e, (((k e + 1) * upper (k e) + unit:ℕ):ℝ)
      < ∑ s, ((m s * lower (m s):ℕ):ℝ) := by exact_mod_cast count_gap
  have h := lt_of_lt_of_le (lt_of_le_of_lt
    (add_le_add (mul_le_mul_of_nonneg_left logTwo.2 (by norm_num : (0:ℝ) ≤ 1557540)) cu) g) cl
  have totals : (∑ s, (m s:ℝ)) = ∑ e, (k e:ℝ) := by
    exact_mod_cast (show (∑ s, m s) = ∑ e, k e by decide +kernel)
  rw [← sum_mul, ← sum_mul, sum_add_distrib, sum_add_distrib, totals] at h
  apply lt_of_mul_lt_mul_right _ unit_pos.le
  linarith only [h]

private theorem log_prod_fac {α : Type} [Fintype α] (n : α → ℕ) :
    log ((∏ i, (n i).factorial : ℕ) : ℝ) = ∑ i, log ((n i).factorial:ℝ) := by
  rw [Nat.cast_prod, log_prod]
  intro i _
  exact_mod_cast (Nat.factorial_pos (n i)).ne'

private theorem lt_from_log {a b : ℕ} (hb : (0:ℝ) < b)
    (h : (a:ℝ) * log 2 < log b) : 2 ^ a < b := by
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (log_lt_log_iff (pow_pos (by norm_num : (0:ℝ) < 2) a) hb).mp
  rwa [log_pow]

theorem many_circuits {N d : ℕ} (hdim : d = 1557540) (h : N * denom k = ∏ s, (m s).factorial) :
    2 ^ d < N := by
  have hd : 0 < denom k := prod_pos fun e _ => Nat.factorial_pos _
  have hp : 0 < N * denom k := h.symm ▸ (show 0 < ∏ s, (m s).factorial from
    prod_pos fun s _ => Nat.factorial_pos _)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hp)
  have hl := congrArg (fun x : ℕ => log (x:ℝ)) h
  change log ((N * denom k:ℕ):ℝ) = log ((∏ s, (m s).factorial : ℕ) : ℝ) at hl
  rw [Nat.cast_mul, log_mul hn.ne' (by positivity), denom, log_prod_fac, log_prod_fac] at hl
  apply lt_from_log hn
  rw [hdim, Nat.cast_ofNat]
  linarith only [hl,log_bound]

private theorem lt_from_logs {a b : ℕ}
    (h : 2 * (a:ℝ) * log 2 < (b:ℝ) * log 2.4353) :
    (4:ℝ)^a < 2.4353^b := by
  apply (log_lt_log_iff (pow_pos (by norm_num : (0:ℝ) < 4) a)
    (pow_pos (by norm_num : (0:ℝ) < 2.4353) b)).mp
  rw [log_pow, log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
  linarith only [h]

theorem base {a b : ℕ} (ha : a = 1000000) (hb : b = 1557540) :
    (4:ℝ)^a < 2.4353^b := by
  have h : (lo 32 24353 10000:ℝ) ≤ log 2.4353 * unit := by
    have h := (log_ok (n:=32) (x:=24353) (y:=10000) (by decide +kernel)).1
    rw [div_le_iff₀ unit_pos, Nat.cast_ofNat, Nat.cast_ofNat, show (24353:ℝ)/10000 = 2.4353 by norm_num] at h
    exact h
  have hg : (2000000:ℝ) * (hi 24 2 1:ℝ) < 1557540 * (lo 32 24353 10000:ℝ) :=
    by exact_mod_cast base_gap
  apply lt_from_logs
  rw [ha,hb]
  rw [Nat.cast_ofNat, Nat.cast_ofNat]
  apply lt_of_mul_lt_mul_right _ unit_pos.le
  linarith only [logTwo.2,h,hg]

end Kalai.Section.Tour
