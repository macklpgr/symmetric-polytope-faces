import Kalai.Analysis
import Kalai.Products
import Mathlib.Tactic.Linarith

/-!
# From a fixed subdivision to all dimensions

The eight-block and sixteen-block finite estimates are used on Cartesian
powers padded by a single fixed simplex. All rank corrections and all
contributions of the padding factor vanish after taking logarithmic rates.
-/

open Filter Real
open scoped Topology
noncomputable section

namespace Kalai

def period (x y : ℕ) := 2 * (7*y+x)

def tailSize (x y : ℕ) := period x y - (x+y)

/-- The finite factorial and binomial denominator. -/
def denominator (x y s : ℕ) : ℝ :=
  ((period x y * s).factorial : ℝ) /
      (((x*s).factorial : ℝ)^2 * ((y*s).factorial : ℝ)^14) *
    (((y*s).choose (x*s) : ℝ) * ((tailSize x y * s).choose (7*y*s) : ℝ))^2

def chooseBase (k j : ℕ) : ℝ :=
  (k : ℝ)^k / ((j : ℝ)^j * ((k-j : ℕ) : ℝ)^(k-j))

/-- Growth factor for one unit increase in `s`. -/
def growth (x y : ℕ) : ℝ :=
  (period x y : ℝ)^(period x y) / (((x : ℝ)^x)^2 * ((y : ℝ)^y)^14) *
    (chooseBase y x * chooseBase (tailSize x y) (7*y))^2

/-- Growth factor per step. -/
def cutBase (x y : ℕ) : ℝ :=
  growth x y ^ ((period x y : ℝ)⁻¹)

variable {x y : ℕ}

theorem denominator_rate (hx : 0 < x) (hy : x < y) :
    Rate (denominator x y) 0 (growth x y) := by
  have h := ((Rate.factorial (period x y) (by unfold period; omega)).div
    (((Rate.factorial x hx).pow 2).mul ((Rate.factorial y (hx.trans hy)).pow 14))).mul
    (((Rate.choose y x hx hy).mul
      (Rate.choose (tailSize x y) (7*y) (by omega)
        (by unfold tailSize period; omega))).pow 2)
  have hr : (period x y : ℝ) - (↑(2 : ℕ) * (x : ℝ) + ↑(14 : ℕ) * (y : ℝ)) +
      ↑(2 : ℕ) * (0 + 0 : ℝ) = 0 := by
    unfold period
    push_cast
    ring
  rw [hr] at h
  exact h

theorem cutBase_pos (hx : 0 < x) (hy : x < y) : 0 < cutBase x y :=
  Real.rpow_pos_of_pos (denominator_rate hx hy).base _

theorem cutBase_pow (hx : 0 < x) (hy : x < y) :
    (cutBase x y) ^ period x y = growth x y :=
  Real.rpow_inv_natCast_pow (denominator_rate hx hy).base.le (by unfold period; omega)

/-- Composing a log-rate with the affine sequence of indices from padding. -/
private theorem shift_rate {f : ℕ → ℝ} {b : ℝ} {d : ℕ} (hd : 0 < d)
    (h : Tendsto (fun s : ℕ => f s / (s : ℝ)) atTop (𝓝 b)) :
    Tendsto (fun k : ℕ => f (k*d+1) / k) atTop (𝓝 (b*d)) := by
  have hk : Tendsto (fun k : ℕ => k*d+1) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hd).trans (Nat.le_succ _)) tendsto_id
  have ht : Tendsto (fun k : ℕ => ((k*d+1 : ℕ) : ℝ) / k) atTop (𝓝 (d : ℝ)) := by
    have p := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (d : ℝ)
    rw [add_zero] at p
    refine p.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hpos
    push_cast
    field_simp
  refine ((h.comp hk).mul ht).congr fun k => ?_
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]


private theorem powers_limit {d q p : ℕ} {N W M V A : ℝ} {D : ℕ → ℝ}
    (hd : 0 < d) (hq : 0 < q) (hw : 0 < W) (hn : 0 < N) (hv : 0 < V) (hm : 0 < M)
    (rate : Rate D 0 A)
    (bound : ∀ k : ℕ, W^(q*k) * V * D (k*d+1) ≤ (N^(q*k)*M)^p * (↑(q*(k*d+1) : ℕ) : ℝ)) :
    W * (A ^ ((q : ℝ)⁻¹))^d ≤ N^p := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have const (c : ℝ) := (tendsto_const_nhds (x := c)).div_atTop cast
  have rateD : Tendsto (fun s => log (D s) / s) atTop (𝓝 (log A)) := by
    simpa only [zero_mul, sub_zero] using rate.tendsto
  have left := ((const (log V)).const_add ((q : ℝ) * log W)).add
    (shift_rate (f := fun s => log (D s)) hd rateD)
  have right := (((const (log M)).const_add ((q : ℝ) * log N)).const_mul (p : ℝ)).add
    ((const (log q)).add (shift_rate (f := fun s => log s) hd Rate.log_over_nat))
  have step : (q : ℝ) * log W + log A * d ≤ (p : ℝ) * (q * log N) := by
    simp only [add_zero, zero_mul] at left right
    apply le_of_tendsto_of_tendsto left right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have pos := rate.pos (k*d+1)
    have h := div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (bound k)) (show (0 : ℝ) ≤ k by positivity)
    rw [log_mul (by positivity : W^(q*k)*V ≠ 0) pos.ne',
      log_mul (by positivity : W^(q*k) ≠ 0) hv.ne',
      log_mul (by positivity : (N^(q*k)*M)^p ≠ 0)
        (by positivity : (↑(q*(k*d+1) : ℕ) : ℝ) ≠ 0),
      Nat.cast_mul q (k*d+1), log_mul (by positivity : (q : ℝ) ≠ 0)
        (by positivity : (↑(k*d+1 : ℕ) : ℝ) ≠ 0),
      log_pow, log_pow, log_mul (by positivity : N^(q*k) ≠ 0) hm.ne', log_pow] at h
    push_cast at h
    push_cast
    field_simp at h ⊢
    linarith only [h]
  apply (Real.log_le_log_iff (mul_pos hw (pow_pos (Real.rpow_pos_of_pos rate.base _) _))
    (by positivity)).mp
  rw [log_mul hw.ne' (by exact (pow_pos (Real.rpow_pos_of_pos rate.base _) _).ne'),
    log_pow, log_rpow rate.base, log_pow]
  field_simp
  linarith only [step]


/-- The finite exponent estimate at rank `r`, one more than the dimension. -/
def RankBound (q p : ℕ) (D : ℕ → ℝ) : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {r : ℕ} (g : Grading L r), r = q*s →
    (g.flags : ℝ) * D s ≤ ((Fintype.card L - 1 : ℕ) : ℝ)^p * r.factorial

/-- Power trick with arbitrary fixed stride, exponent and denominator. -/
theorem all_ranks {q p : ℕ} {D : ℕ → ℝ} {A : ℝ}
    (hq : 0 < q) (h : RankBound q p D) (rate : Rate D 0 A)
    {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} (g : Grading L (d+1)) (hd : 0 < d) :
    (g.flags / (d.factorial : ℝ)) * (A ^ ((q : ℝ)⁻¹))^d ≤
      ((Fintype.card L - 1 : ℕ) : ℝ)^p := by
  obtain ⟨M,V,hm,hv,pad⟩ := Realized.padding (q-1)
  have hw : 0 < g.flags / (d.factorial : ℝ) :=
    div_pos (Nat.cast_pos.mpr g.flags_pos) (by positivity)
  refine powers_limit hd hq hw (Realized.faces_pos g) hv hm rate ?_
  intro k
  let e := q*k*d + (q-1)
  have he : e + 1 = q*(k*d+1) := by
    unfold e
    rw [add_assoc, Nat.sub_add_cancel hq, Nat.mul_add q, Nat.mul_one, Nat.mul_assoc]
  obtain ⟨B,i₁,i₂,i₃,u,eq,hu⟩ := (Realized.of_grading g).powers pad hw hv (q*k)
  have z := h (k*d+1) (by omega) u he
  rw [← eq, Nat.factorial_succ, Nat.cast_mul] at z
  rw [← he]
  apply le_of_mul_le_mul_right _ (show 0 < (e.factorial : ℝ) by positivity)
  rw [mul_assoc, mul_comm (D _), ← mul_assoc, mul_assoc (_ ^ p)]
  exact (mul_le_mul_of_nonneg_right hu (rate.pos _).le).trans z


/-- The eight-block denominator has a particularly simple rate. The
two binomial terms contribute 2^12, cancelling all the inner block
factors from Stirling's formula. -/
def fourthDenominator (s : ℕ) : ℝ :=
  ((14*s).factorial : ℝ) / ((s.factorial : ℝ)^2 * ((2*s).factorial : ℝ)^6) *
    (((2*s).choose s : ℝ) * ((4*s).choose (2*s) : ℝ))^2

theorem fourthRate : Rate fourthDenominator 0 ((14 : ℝ)^14) := by
  have h := ((Rate.factorial 14 (by decide)).div
    (((Rate.factorial 1 (by decide)).pow 2).mul ((Rate.factorial 2 (by decide)).pow 6))).mul
    (((Rate.choose 2 1 (by decide) (by decide)).mul
      (Rate.choose 4 2 (by decide) (by decide))).pow 2)
  norm_num at h
  norm_num [fourthDenominator]
  exact h

/-- Convert a raw finite bound into a rank-normalized bound. -/
theorem rank_normalize {F W B L N : ℝ} (h : F * B ≤ N * L)
    (hl : 0 < L) (hw : 0 ≤ W) :
    F * (W / L * B) ≤ N * W := by
  calc
    F * (W / L * B) = (F*B) * (W/L) := by ring
    _ ≤ (N*L) * (W/L) := mul_le_mul_of_nonneg_right h (div_nonneg hw hl.le)
    _ = N * W := by field_simp

/-- Shape of the finite fourth-power estimate. -/
def FourthInput : Prop :=
  ∀ {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {r s : ℕ} (g : Grading L r),
    0 < s → r = 14*s →
      (g.flags : ℝ) * ((Nat.choose (2*s) s : ℝ) * Nat.choose (4*s) (2*s))^2 ≤
        ((Fintype.card L - 1 : ℕ) : ℝ)^4 * (s.factorial : ℝ)^2 * ((2*s).factorial : ℝ)^6

theorem fourth_rank_bound (fin : FourthInput) : RankBound 14 4 fourthDenominator := by
  intro s hs L _ _ _ r g hr
  subst r
  have h := fin g hs rfl
  rw [mul_assoc (_^4)] at h
  exact rank_normalize h (by positivity) (by positivity)

/-- Shape of the finite two-size estimate. -/
def SixthInput : Prop :=
  ∀ {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {r x y : ℕ} (g : Grading L r),
    0 < x → x ≤ y → r = 2*(7*y+x) →
      (g.flags : ℝ) * (((Nat.choose y x : ℝ) * Nat.choose (2*(7*y+x)-(x+y)) (7*y))^2) ≤
        ((Fintype.card L - 1 : ℕ) : ℝ)^6 * (x.factorial : ℝ)^2 * (y.factorial : ℝ)^14

theorem sixth_rank_bound (fin : SixthInput) (hx : 0 < x) (hy : x < y) :
    RankBound (period x y) 6 (denominator x y) := by
  intro s hs L _ _ _ r g hr
  subst r
  have z := fin (x := x*s) (y := y*s) g (by positivity) (Nat.mul_le_mul_right s hy.le)
    (by unfold period; ring)
  have eq : 2*(7*(y*s)+x*s)-(x*s+y*s) = tailSize x y*s := by
    rw [tailSize, period, Nat.sub_mul, Nat.add_mul x, Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc]
  rw [eq, ← Nat.mul_assoc 7, mul_assoc (_^6)] at z
  exact rank_normalize z (by positivity) (by positivity)

end Kalai

