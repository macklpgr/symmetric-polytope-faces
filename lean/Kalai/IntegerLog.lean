import Kalai.SkewLines
import Kalai.SkewLimit

/-! Integer evaluation of positive logarithms by the odd-power expansion.
The kernel evaluates natural numbers only. No compilation axiom is needed. -/
namespace Kalai.Skew.Fine
open Real RationalLines

def unit : ℕ := 10^21
def oddProd : ℕ → ℕ
  | 0 => 1
  | n+1 => oddProd n * (2*n+1)
def num (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => num a b n * (2*n+1) * b^2 + 2*a^(2*n+1)*b*oddProd n
def den (b n : ℕ) := b^(2*n)*oddProd n
def approx (n x y : ℕ) := unit*num (x-y) (x+y) n / den (x+y) n
def small (n a b : ℕ) : Bool :=
  decide (2*a^(2*n+1)*b*unit + b^(2*n)*a^2 ≤ b^(2*n)*b^2)
def sound (n x y : ℕ) : Bool :=
  decide (0 < y) && decide (y ≤ x) && small n (x-y) (x+y) && decide (1 ≤ approx n x y)

theorem prodpos (n : ℕ) : 0 < oddProd n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [oddProd]; exact Nat.mul_pos ih (by omega)

set_option maxHeartbeats 1000000
private theorem numerator {a b : ℕ} (hb : 0 < b) (n : ℕ) :
    (num a b n : ℝ) = partialLog n (a/(b:ℝ)) * den b n := by
  have hb' : (0:ℝ) < b := by positivity
  induction n with
  | zero => simp [num,partialLog]
  | succ n ih =>
    rw [num]
    push_cast
    rw [ih]
    unfold partialLog den
    rw [Finset.sum_range_succ, oddProd, Nat.mul_succ, pow_add (b:ℕ)]
    push_cast
    rw [div_pow, pow_add (b:ℝ) _ 1]
    field_simp
    ring

private theorem error {a b : ℕ} (hab : a < b) (n : ℕ) (h : small n a b) :
    remainder n ((a:ℝ)/b) * unit ≤ 1 := by
  have hb : (0:ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt hab
  have hq : (a:ℝ)/b < 1 := (div_lt_one hb).2 (by exact_mod_cast hab)
  have hm : 0 < 1 - ((a:ℝ)/b)^2 := by nlinarith [show 0 ≤ (a:ℝ)/b by positivity]
  have hx : 2*(a:ℝ)^(2*n+1)*b*unit + (b:ℝ)^(2*n)*a^2 ≤ (b:ℝ)^(2*n)*b^2 := by
    unfold small at h
    exact_mod_cast of_decide_eq_true h
  unfold remainder
  rw [abs_of_nonneg (by positivity), mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc,
      div_le_iff₀ hm, div_pow, div_pow, pow_add (b:ℝ) _ 1]
  field_simp
  linarith only [hx]


def lo (n x y : ℕ) := approx n x y - 1
def hi (n x y : ℕ) := approx n x y + 2

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

theorem log_ok {n x y : ℕ} (hc : sound n x y) :
    (lo n x y:ℝ) / unit ≤ log ((x:ℝ)/y) ∧ log ((x:ℝ)/y) ≤ (hi n x y:ℝ) / unit := by
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hy,hxy⟩,he⟩,hd⟩ := hc
  have hy' : (0:ℝ) < y := by positivity
  have hx : (0:ℝ) < x := by exact_mod_cast hy.trans_le hxy
  have hpos : 0 < x+y := by omega
  have hp : x-y < x+y := by omega
  have hp' : (0:ℝ) < ((x+y:ℕ):ℝ) := by positivity
  let t : ℝ := ((x-y:ℕ):ℝ)/((x+y:ℕ):ℝ)
  have ht : |t| < 1 := by
    unfold t
    rw [abs_of_nonneg (by positivity),div_lt_one hp']
    exact_mod_cast hp
  have ht' : (1+t)/(1-t) = (x:ℝ)/y := by
    unfold t
    rw [Nat.cast_sub hxy,Nat.cast_add]
    have hne : 1-((x:ℝ)-y)/(x+y) ≠ 0 := by
      apply ne_of_gt
      rw [sub_pos,div_lt_one (by positivity)]
      linarith
    rw [div_eq_div_iff hne hy'.ne']
    field_simp
    ring
  have r := abs_le.mp (sum_range_sub_log_div_le ht n)
  rw [ht'] at r
  have rr : -remainder n t ≤ partialLog n t - log ((x:ℝ)/y) ∧
      partialLog n t - log ((x:ℝ)/y) ≤ remainder n t := by
    unfold remainder partialLog
    constructor <;> linarith only [r.1,r.2]
  have hden : 0 < den (x+y) n := Nat.mul_pos (pow_pos hpos _) (prodpos n)
  have lb : (approx n x y:ℝ) * den (x+y) n ≤
      (unit:ℝ) * num (x-y) (x+y) n := by
    exact_mod_cast Nat.div_mul_le_self (unit*num (x-y) (x+y) n) (den (x+y) n)
  have ub : (unit:ℝ) * num (x-y) (x+y) n <
      ((approx n x y:ℝ)+1) * den (x+y) n := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_self (approx n x y))
  rw [numerator hpos,← mul_assoc] at lb ub
  have lo' := le_of_mul_le_mul_right lb (Nat.cast_pos.mpr hden)
  have hi' := lt_of_mul_lt_mul_right ub (Nat.cast_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left rr.1 unit_pos.le
  have h₂ := mul_le_mul_of_nonneg_left rr.2 unit_pos.le
  have h₃ : remainder n t * unit ≤ 1 := error hp n he
  change _ ≤ (unit:ℝ)*partialLog n t at lo'
  change (unit:ℝ)*partialLog n t < _ at hi'
  rw [lo,hi,Nat.cast_sub hd,Nat.cast_add,div_le_iff₀ unit_pos,le_div_iff₀ unit_pos]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  constructor <;> linarith only [lo',hi',h₁,h₂,h₃]
end Kalai.Skew.Fine
