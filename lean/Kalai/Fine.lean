import Kalai.PriceMoves
import Kalai.CutReverse
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Conditional cut inequalities for nonuniform integral ranks

Symmetrizing the mean log flag abundances gives the finite data for the
continuous argument. Here every cut position is an ordinary integer.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Flow

def cost (x k : ℕ) : ℝ := Real.log (x.choose k)

structure Model (R : ℕ) (U L : ℝ) where
  A : ℕ → ℕ → ℝ
  nonneg : ∀ i j, i ≤ j → j ≤ R → 0 ≤ A i j
  zero : A 0 0 = 0
  total : A 0 R = U
  superadd : ∀ i j l, i ≤ j → j ≤ l → l ≤ R → A i j + A j l ≤ A i l
  symm : ∀ i j, i ≤ j → j ≤ R → A i j = A (R-j) (R-i)
  cut : ∀ k, k ≤ R → cost R k + A 0 R - A 0 k - A k R ≤ L
  mask : ∀ y x f k, y ≤ R → f < x → x ≤ k → x+(k-f) ≤ y →
    cost x f + A 0 x - A 0 f +
      (cost (y-x) (k-f) + A x y - A x (x+(k-f)) - A (x+(k-f)) y) ≤
    cost y k + A 0 y - A 0 k - A k y

end Kalai.Flow

namespace Kalai.Grading
open Kalai.Grading.Flag
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r : ℕ} (g : Grading L r) {a b k x i j q : ℕ}

theorem abund_superadd (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ r) :
    g.abundance i j + g.abundance j k ≤ g.abundance i k := by
  have z := g.mass hi le_rfl hj hk
  rw [g.abund_short (Nat.le_succ _)] at z
  linarith only [z]

private theorem fare_drop (m : ℕ) (ha : a ≤ k) (hk : k ≤ x) (hx : x+m ≤ j)
    (hj : j ≤ b) (hb : b ≤ r) :
    g.fareLog a b (k+m) (x+m) j ≤ g.fareLog a b k x j := by
  rcases hk.eq_or_lt with h|h
  · subst x
    have he : runs (k+m) (k+m) j = runs k k j := by
      ext t
      simp only [mem_runs]
      omega
    simp only [fareLog,he,le_refl]
  induction m with
  | zero => simp
  | succ m ih =>
    have u := g.fare_batch 1 (a:=a) (k:=k+m) (x:=x+m) (by omega) (by omega)
      (by omega) hj hb
    have z := g.abund_superadd (Nat.le_succ (k+m)) (show k+m+1 ≤ x+m by omega) (by omega)
    rw [g.abund_short (show (k+m).succ ≤ (k+m)+1 from le_rfl)] at z
    rw [Nat.add_succ,Nat.add_succ x]
    linarith only [u,z,ih (by omega)]

/-- A two-run cut with enough steps in the second run to recover
the entire intervening log abundance. -/
theorem fine_mask {l x b f u : ℕ} (hl : l ≤ x) (hx : x ≤ b) (hb : b ≤ r)
    (hf : f ≤ x-l) (hu : u ≤ b-x) (he : x ≤ l+f+u) :
    g.Hraw l x (l+f) + g.Hraw x b (x+u) + g.abundance (l+f) x ≤
      g.Hraw l b (l+f+u) := by
  let t := x-(l+f)
  have hj : x+u ≤ b := by omega
  have z := g.fare_cost (Nat.le_add_right l f) (show l+f ≤ x by omega)
    (Nat.le_add_right x u) hj hb
  have u₁ := g.fare_batch t (Nat.le_add_right l f) (x:=x) (by omega) (by omega) hj hb
  have u₂ := g.fare_drop (u-t) (a:=l) (k:=l+f+t) (x:=x+t) (by omega)
    (by omega) (by omega) hj hb
  have v := g.fare_end (a:=l) (k:=l+f+u) (by omega) (by omega) hj hb
  rw [show l+f+t+(u-t) = l+f+u by omega, show x+t+(u-t) = x+u by omega] at u₂
  rw [show l+f+t=x by omega] at u₁ u₂
  rw [g.abund_short (Nat.le_succ _)] at u₁
  linarith only [z,u₁,u₂,v]

theorem Hraw_cost (hi : i ≤ k) (hk : k ≤ j) :
    g.Hraw i j k = Flow.cost (j-i) (k-i) + g.abundance i j -
      g.abundance i k - g.abundance k j := by
  have h : k-i ≤ j-i := by omega
  have hf : log (j-i).factorial =
      Flow.cost (j-i) (k-i) + log (k-i).factorial + log (j-k).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial h,Nat.cast_mul,Nat.cast_mul,Flow.cost,
      log_mul (by have := Nat.choose_pos h; positivity) (by positivity),
      log_mul (by exact_mod_cast (Nat.choose_pos h).ne') (by positivity),
      show j-i-(k-i)=j-k by omega]
  unfold Hraw abundance
  rw [hf]
  ring

open Kalai.Flow

theorem full_abundance :
    g.abundance 0 r = log (g.flags / (r.factorial:ℝ)) := by
  have e (C : g.Flag) : C.window 0 r = univ := by
    ext D
    simp only [Flag.mem_window,mem_univ,iff_true]
    intro j hj h
    rcases (show j = 0 ∨ j = r by omega) with rfl|rfl <;> simp
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  rw [abundance,winLog,Nat.sub_zero,log_div hp.ne' (by positivity)]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,flags] at hp ⊢
  field_simp

theorem abundance_reversed (hi : i ≤ r) (hj : j ≤ r) :
    g.dual.abundance i j = g.abundance (r-j) (r-i) := by
  unfold abundance winLog
  rw [g.flags_dual, ← Equiv.sum_comp g.reverseFlag (fun D => log (D.window i j).card)]
  simp only [g.window_reverse _ hi hj,show r-i-(r-j) = j-i by omega]

private theorem cut_cost (hk : k ≤ r) :
    cost r k + g.abundance 0 r - g.abundance 0 k - g.abundance k r ≤
      log (Fintype.card L) := by
  let : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  have z := g.Hraw_le (Nat.zero_le k) hk le_rfl
  rw [g.Hraw_cost (Nat.zero_le k) hk,Nat.sub_zero,Nat.sub_zero] at z
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  refine z.trans_eq ?_
  simp only [Grading.Flag.bot,Grading.Flag.top,Icc_bot_top,card_univ,
    sum_const,nsmul_eq_mul,Grading.flags] at hp ⊢
  field_simp

private theorem mask_cost {y x f k : ℕ} (hy : y ≤ r) (hf : f < x) (hx : x ≤ k)
    (hk : x+(k-f) ≤ y) :
    cost x f + g.abundance 0 x - g.abundance 0 f +
      (cost (y-x) (k-f) + g.abundance x y - g.abundance x (x+(k-f)) -
        g.abundance (x+(k-f)) y) ≤
    cost y k + g.abundance 0 y - g.abundance 0 k - g.abundance k y := by
  have z := g.fine_mask (x:=x) (l:=0) (f:=f) (u:=k-f)
    (Nat.zero_le _) (by omega) hy (by omega) (by omega) (by omega)
  rw [zero_add,show f+(k-f)=k by omega,g.Hraw_cost (Nat.zero_le f) hf.le,
    g.Hraw_cost (Nat.le_add_right x (k-f)) hk,
    g.Hraw_cost (Nat.zero_le k) (by omega)] at z
  simp only [Nat.sub_zero,Nat.add_sub_cancel_left] at z
  linarith only [z]

end Kalai.Grading

namespace Kalai.Flow

/-- Symmetrization preserves the cut bounds and superadditivity. -/
def model {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {R : ℕ} (g : Grading L R) :
    Model R (log (g.flags/(R.factorial:ℝ))) (log (Fintype.card L)) where
  A i j := (g.abundance i j + g.dual.abundance i j)/2
  nonneg _ _ hij hj := div_nonneg (add_nonneg (g.abund_nonneg hij hj)
    (g.dual.abund_nonneg hij hj)) (by norm_num)
  zero := by rw [g.abund_short (Nat.le_succ _),g.dual.abund_short (Nat.le_succ _)];norm_num
  total := by rw [g.full_abundance,g.dual.full_abundance,g.flags_dual];ring
  superadd _ _ _ hi hj hl := by
    linarith only [g.abund_superadd hi hj hl, g.dual.abund_superadd hi hj hl]
  symm i j hi hj := by
    rw [g.abundance_reversed (hi.trans hj) hj,
      g.abundance_reversed (Nat.sub_le _ _) (Nat.sub_le _ _),
      Nat.sub_sub_self (hi.trans hj),Nat.sub_sub_self hj,add_comm]
  cut _ hk := by
    have q := g.dual.cut_cost hk
    rw [Fintype.card_orderDual] at q
    linarith only [g.cut_cost hk,q]
  mask _ _ _ _ hy hf hx hk := by
    linarith only [g.mask_cost hy hf hx hk,g.dual.mask_cost hy hf hx hk]

end Kalai.Flow
