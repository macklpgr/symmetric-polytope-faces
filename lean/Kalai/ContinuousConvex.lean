import Kalai.ContinuousData
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Convexity on a geometric sequence of cuts

Subtract the shifted binomial entropy at each point. The mask
inequality then says that consecutive differences are increasing.
A bound for the last q differences controls their average.
-/

noncomputable section
open Real
namespace Kalai.Grid

private def phi (t : ℝ) := (t+1) * log (t+1) - t * log t

private theorem offset (x f : ℝ) : D x f + phi x - phi f = D (x+1) (f+1) := by
  unfold phi D
  rw [show x+1-(f+1) = x-f by ring]
  ring

private theorem scale {t a : ℝ} (ht : 0 < t) (ha : 1 < a) :
    D (a*t) t = t * D a 1 := by
  unfold D
  rw [show a*t-t = (a-1)*t by ring, log_mul (by linarith : a ≠ 0) ht.ne',
    log_mul (sub_pos.mpr ha).ne' ht.ne', log_one]
  ring

private theorem half {t : ℝ} (ht : 0 < t) : D (2*t) t = 2*t * log 2 := by
  rw [scale ht (by norm_num)]
  unfold D
  norm_num
  ring

private theorem discrete {n q : ℕ} (hq : 0 < q) (hn : q ≤ n)
    (P : ℕ → ℝ) (hz : P 0 = 0)
    (hh : ∀ i, i+2 ≤ n → P (i+1) - P i ≤ P (i+2) - P (i+1)) :
    (q:ℝ) * P n ≤ (n:ℝ) * (P n - P (n-q)) := by
  let v := fun i => P (i+1) - P i
  have mono (i j : ℕ) (hi : i ≤ j) (hj : j < n) : v i ≤ v j := by
    induction j,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hh j (by omega))
  have l (i : ℕ) (hi : i ≤ n-q) : P i ≤ i * v (n-q) := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      have e := mono i (n-q) (by omega) (by omega)
      have eq : v i = P (i+1) - P i := rfl
      rw [Nat.cast_succ]
      linarith only [e,eq,ih (by omega)]
  have u (i : ℕ) (hi : n-q ≤ i) (hi' : i ≤ n) :
      (i-(↑(n-q : ℕ):ℝ)) * v (n-q) ≤ P i - P (n-q) := by
    induction i,hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have e := mono (n-q) i hi hi'
      have eq : v i = P (i+1) - P i := rfl
      rw [Nat.cast_succ]
      linarith only [e,eq,ih (by omega)]
  have aux := u n (by omega) le_rfl
  have aux' := l _ le_rfl
  rw [Nat.cast_sub hn] at aux aux'
  linarith only [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr (Nat.cast_le.mpr hn)),
    mul_le_mul_of_nonneg_left aux' (by positivity : (0:ℝ) ≤ q)]

private theorem recurrence {r k U L a : ℝ} {A : ℝ → ℝ}
    (h : Data r k A U L) (ha : 1 < a)
    {f x y : ℝ} (hf : 0 ≤ f) (hr : y ≤ r)
    (e : x+1 = a * (f+1)) (e' : y+1 = a * (x+1)) :
    (A x - phi x) - (A f - phi f) ≤ (A y - phi y) - (A x - phi x) := by
  have hf' : 0 < f+1 := by linarith
  have hfx : f < x := by linarith only [e,mul_lt_mul_of_pos_right ha hf']
  have hx' : 0 < x+1 := by linarith
  have hxy : x < y := by linarith only [e',mul_lt_mul_of_pos_right ha hx']
  have ed : y-x = a * (x-f) := by linarith only [e,e']
  have hd := sub_pos.mpr hfx
  have hd' : x-f < y-x := by rw [ed];exact lt_mul_of_one_lt_left hd ha
  have eq : D (x+1) (f+1) + D (y-x) (x-f) = D (y+1) (x+1) := by
    rw [e',scale hx' ha,ed,scale hd ha,e,scale hf' ha]
    linarith only [congrArg (fun t => t * D a 1) e]
  rw [← offset,← offset] at eq
  linarith only [eq,h.convex f x y hf hfx hxy hr hd']

/-- The entropy inequality on the geometric grid. -/
theorem rational {m q : ℕ} (hq : 0 < q) (hm : 2*q < m)
    {r k : ℝ} (hr : r = (2:ℝ)^((m:ℝ)/q-1)-1) (hk : k = (2:ℝ)^((m:ℝ)/q-2)-1)
    {A : ℝ → ℝ} {U L : ℝ} (h : Data r k A U L) :
    U ≤ ((m:ℝ)/q)*L - (2*r)*log (2*r) := by
  let n := m - q
  let a := (2:ℝ)^((1:ℝ)/q)
  let t := fun i : ℕ => a^i - 1
  have hq' : (0:ℝ) < q := by positivity
  have hn : q ≤ n := by unfold n;omega
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have ht : StrictMono t := by
    intro i j hij
    unfold t
    linarith only [pow_lt_pow_right₀ ha hij]
  have et (i : ℕ) : t (i+1)+1 = a*(t i+1) := by
    simp only [t,sub_add_cancel,pow_succ,mul_comm]
  have e0 : t 0 = 0 := by simp [t]
  have en : (n:ℝ) = m-(q:ℝ) := by
    unfold n
    rw [Nat.cast_sub (by omega)]

  have ea : a^q = 2 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),
      div_mul_cancel₀ _ hq'.ne',Real.rpow_one]
  have er : t n = r := by
    unfold t a
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),en,hr]
    congr 2
    field_simp
  have hr' : 0 < r := e0 ▸ (ht (show 0 < n by omega)).trans_eq er
  have ek : t (n-q) = k := by
    unfold t a
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),Nat.cast_sub hn,en,hk]
    congr 2
    field_simp
    ring
  have e : r+1 = 2*(k+1) := by
    rw [← er, ← ek]
    simp only [t,sub_add_cancel]
    conv => lhs; rw [← Nat.sub_add_cancel hn, pow_add,ea,mul_comm]
  have el : log (r+1) = ((m:ℝ)/q-1)*log 2 := by
    rw [hr,sub_add_cancel,Real.log_rpow (by norm_num : (0:ℝ)<2)]
  have oe : D r k + phi r - phi k = (r+1)*log 2 := by
    rw [offset,e,half (by linarith)]
  have eq : phi r = (r+1) * (((m:ℝ)/q-1)*log 2) - r * log r := by
    rw [phi,el]
  let P := fun i => A (t i) - phi (t i)
  have hz : P 0 = 0 := by simp [P,e0,h.zero,phi]
  have cv (i : ℕ) (hi : i+2 ≤ n) : P (i+1) - P i ≤ P (i+2) - P (i+1) :=
    recurrence h ha (e0 ▸ ht.monotone (Nat.zero_le _))
      ((ht.monotone hi).trans_eq er) (et i) (et (i+1))
  have last : P n - P (n-q) ≤ L/2 - (r+1)*log 2 := by
    unfold P
    rw [er,ek]
    linarith only [h.joint,oe]
  have u := (discrete hq hn P hz cv).trans
    (mul_le_mul_of_nonneg_left last (Nat.cast_nonneg n))
  have hk' : A r - phi r ≤ ((m:ℝ)/q-1)*(L/2 - (r+1)*log 2) := by
    unfold P at u
    rw [er,en] at u
    apply le_of_mul_le_mul_left _ hq'
    convert u using 1
    field_simp
  have mu := h.main
  rw [half hr'] at mu
  rw [log_mul (by norm_num) hr'.ne']
  linarith only [mu,hk',eq]

end Kalai.Grid
