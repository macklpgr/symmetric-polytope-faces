import Kalai.Applications
import Kalai.ContinuousGrid
import Kalai.Constants
import Kalai.ContinuousData

/-!
# Limiting cut inequalities on a real grid

Scale integer ranks by an arbitrary positive sequence tending to infinity.
One ultrafilter refining the tail filter supplies simultaneous limits of
all bounded interval abundances. Prices have ordinary Stirling limits.
-/

open Real Filter
open scoped Topology
noncomputable section
namespace Kalai.Grid

structure Scale where
  val : ℕ → ℝ
  pos : ∀ n, 0 < val n
  large : Tendsto val atTop atTop

namespace Scale
variable (s : Scale)
def pt (t : ℝ) (n : ℕ) := ⌊t * s.val n⌋₊

theorem mono (n : ℕ) {x y : ℝ} (h : x ≤ y) : s.pt x n ≤ s.pt y n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (s.pos n).le)

def ratio (f : ℕ → ℕ) (a : ℝ) : Prop :=
  Tendsto (fun n => (f n:ℝ) / s.val n) atTop (𝓝 a)

theorem ratio_pt {t : ℝ} (ht : 0 ≤ t) : s.ratio (s.pt t) t := by
  have low := (tendsto_const_nhds (x:=t) (f:=atTop (α := ℕ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop s.large)
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards with n
    have := Nat.lt_floor_add_one (t*s.val n)
    rw [le_div_iff₀ (s.pos n), sub_mul, div_mul_cancel₀ _ (s.pos n).ne']
    unfold pt
    linarith only [this]
  · filter_upwards with n
    rw [div_le_iff₀ (s.pos n)]
    exact Nat.floor_le (mul_nonneg ht (s.pos n).le)

variable {s} {f g : ℕ → ℕ} {a b : ℝ}

theorem ratio.lt (h : s.ratio f a) (k : s.ratio g b) (hab : a < b) :
    ∀ᶠ n in atTop, f n < g n := by
  unfold ratio at *
  filter_upwards [h.eventually_lt k hab] with n hn
  exact_mod_cast (div_lt_div_iff_of_pos_right (s.pos n)).mp hn

theorem ratio.sub (h : s.ratio f a) (k : s.ratio g b) (hab : b < a) :
    s.ratio (fun n => f n - g n) (a-b) := by
  have he := k.lt h hab
  unfold ratio at *
  refine (h.sub k).congr' ?_
  filter_upwards [he] with n hn
  rw [Nat.cast_sub hn.le, sub_div]

private theorem ratio.factorial (h : s.ratio f a) (ha : 0 < a) :
    Tendsto (fun n => log (f n).factorial / s.val n -
      (f n:ℝ) / s.val n * (log (s.val n)-1)) atTop (𝓝 (a * log a)) := by
  unfold ratio at h
  have hf : Tendsto f atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (h.pos_mul_atTop ha s.large).congr fun n => ?_
    exact div_mul_cancel₀ _ (s.pos n).ne'
  have h₁ := (Rate.factorial 1 (by decide)).tendsto.comp hf
  simp only [Function.comp_def,one_mul,Nat.cast_one,one_pow,Real.log_one] at h₁
  have u := h.mul (h₁.add (h.log ha.ne'))
  rw [zero_add] at u
  refine u.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with n hn
  have hn' : (f n:ℝ) ≠ 0 := by positivity
  rw [log_div hn' (s.pos n).ne']
  field_simp
  ring

theorem ratio.choose (h : s.ratio f a) (k : s.ratio g b) (hb : 0 < b) (hab : b < a) :
    Tendsto (fun n => price (f n) (g n) / s.val n) atTop (𝓝 (D a b)) := by
  have u := ((h.factorial (hb.trans hab)).sub (k.factorial hb)).sub
    ((h.sub k hab).factorial (sub_pos.mpr hab))
  refine u.congr' ?_
  filter_upwards [k.lt h hab] with n hn
  have hc := Nat.choose_pos hn.le
  have e : log (f n).factorial = price (f n) (g n) + log (g n).factorial +
      log (f n-g n).factorial := by
    unfold price
    rw [← Nat.choose_mul_factorial_mul_factorial hn.le,Nat.cast_mul,Nat.cast_mul,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  rw [e,Nat.cast_sub hn.le]
  ring

theorem prices (s : Scale) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Tendsto (fun n => price (s.pt y n) (s.pt x n) / s.val n) atTop (𝓝 (D y x)) := by
  rcases hx.eq_or_lt with e|e
  · subst x
    simp [pt,D,price]
  exact (s.ratio_pt (hx.trans hxy.le)).choose (s.ratio_pt hx) e hxy

end Scale


private theorem bounded_limit (u : Ultrafilter ℕ) (hu : (u:Filter ℕ) ≤ atTop)
    {f g : ℕ → ℝ} {c : ℝ} (hg : Tendsto g atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) :
    ∃ x : ℝ, Tendsto f (u:Filter ℕ) (𝓝 x) := by
  have e' : (u.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (0:ℝ) (c+1)) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    apply hu
    filter_upwards [h,hg.eventually_lt_const (lt_add_one c)] with n hn he
    exact ⟨hn.1,hn.2.trans he.le⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ e'
  exact ⟨x,by rwa [Ultrafilter.coe_map] at hx⟩

theorem extract (s : Scale) {k r U L : ℝ} (hk : 0 < k) (hkr : k < r)
    (As : ℕ → ℕ → ℝ) (Vs Us Ls : ℕ → ℝ)
    (hU : Tendsto (fun n => Us n / s.val n) atTop (𝓝 U))
    (hL : Tendsto (fun n => Ls n / s.val n) atTop (𝓝 L))
    (hf : ∀ᶠ n in atTop, FiniteData (s.pt r n) (s.pt k n) (As n) (Vs n) (Ls n) ∧
      Us n ≤ Vs n ∧ Vs n ≤ 4 * Ls n) :
    ∃ A, Data r k A U L := by
  let u := Ultrafilter.of (atTop (α:=ℕ))
  have hu : (u:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hA : ∀ t : ℝ, ∃ a : ℝ, t ≤ r →
      Tendsto (fun n => As n (s.pt t n) / s.val n) (u:Filter ℕ) (𝓝 a) := by
    intro t
    by_cases ht : t ≤ r
    · suffices ∃ a : ℝ, Tendsto (fun n => As n (s.pt t n) / s.val n)
          (u:Filter ℕ) (𝓝 a) by
        obtain ⟨a,ha⟩ := this
        exact ⟨a,fun _ => ha⟩
      apply bounded_limit u hu (hL.const_mul (4:ℝ))
      filter_upwards [hf] with n hn
      have h := s.mono n ht
      rw [← mul_div_assoc]
      exact ⟨div_nonneg (hn.1.nonneg _ h) (s.pos n).le,
        div_le_div_of_nonneg_right ((hn.1.le _ h).trans hn.2.2) (s.pos n).le⟩
    exact ⟨0,fun he => (ht he).elim⟩
  choose A hA using hA
  have hr := hk.trans hkr
  have rk := s.ratio_pt hk.le
  have rr := s.ratio_pt hr.le
  have r2 : s.ratio (fun n => 2*s.pt r n) (2*r) := by
    unfold Scale.ratio at rr ⊢
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using rr.const_mul (2:ℝ)
  have left := (r2.choose rr hr (by linarith)).mono_left hu
  refine ⟨A,?_⟩
  constructor
  · apply tendsto_nhds_unique (hA 0 hr.le)
    apply tendsto_const_nhds.congr'
    apply hu
    filter_upwards [hf] with n hn
    simp [Scale.pt,hn.1.zero]
  · apply le_of_tendsto_of_tendsto
      (((hU.mono_left hu).sub ((hA r le_rfl).const_mul (2:ℝ))).add left) (hL.mono_left hu)
    apply hu
    filter_upwards [hf] with n hn
    rw [← mul_div_assoc, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hn.2.1,hn.1.main]) (s.pos n).le
  · apply le_of_tendsto_of_tendsto
      (((((s.prices hk.le hkr).mono_left hu).add (hA r le_rfl)).sub
        (hA k hkr.le)).const_mul (2:ℝ)) (hL.mono_left hu)
    apply hu
    filter_upwards [hf] with n hn
    rw [← add_div,← sub_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn.1.joint (s.pos n).le
  · intro f x y hf0 hfx hxy hyr hgap
    have rf := s.ratio_pt hf0
    have x0 := hf0.trans hfx.le
    have rx := s.ratio_pt x0
    have ry := s.ratio_pt (x0.trans hxy.le)
    have xr := hxy.le.trans hyr
    have h₁ := ry.sub rx hxy
    have h₂ := rx.sub rf hfx
    apply le_of_tendsto_of_tendsto
      (((((s.prices hf0 hfx).mono_left hu).add (hA x xr)).sub
        (hA f (hfx.le.trans xr))).add ((h₁.choose h₂ (sub_pos.mpr hfx) hgap).mono_left hu))
      ((((s.prices x0 hxy).mono_left hu).add (hA y hyr)).sub (hA x xr))
    apply hu
    filter_upwards [hf,rf.lt rx hfx,rx.lt ry hxy,h₂.lt h₁ hgap] with n hn ht hs he
    rw [← add_div,← sub_div,← add_div,← add_div,← sub_div]
    exact div_le_div_of_nonneg_right (hn.1.convex _ _ _ ht hs (s.mono n hyr) he.le) (s.pos n).le


section Powers

variable {d : ℕ} {r : ℝ}

private theorem count_large (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => n*d+1) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n hd).trans (Nat.le_succ _)) tendsto_id

private def paddingScale (hd : 0 < d) (hr : 0 < r) : Scale where
  val n := (↑(n*d+1:ℕ) : ℝ) / r
  pos n := by positivity
  large := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (count_large d hd)).atTop_div_const hr

variable (hd : 0 < d) (hr : 0 < r)

private theorem last_pt (n : ℕ) : (paddingScale hd hr).pt r n = n*d+1 := by
  unfold Scale.pt
  change ⌊r * (↑(n*d+1:ℕ) / r)⌋₊ = _
  rw [mul_div_cancel₀ _ hr.ne',Nat.floor_natCast]

private theorem linear_rate (a b : ℝ) :
    Tendsto (fun n : ℕ => (2*n*a + b) / (paddingScale hd hr).val n) atTop
      (𝓝 (2*r/d * a)) := by
  have h := ((tendsto_const_nhds (x := b - (2*r/d*a)/r)).div_atTop
      (paddingScale hd hr).large).const_add (2*r/d*a)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  dsimp [paddingScale]
  push_cast
  field_simp
  ring

private theorem rank_loss :
    Tendsto (fun n : ℕ => log (↑(2*(n*d+1):ℕ):ℝ) / (paddingScale hd hr).val n)
      atTop (𝓝 0) := by
  have tend : Tendsto (fun n : ℕ => 2*(n*d+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (n*d+1) (by decide : 0 < 2))
      (count_large d hd)
  have h := (Rate.log_over_nat.comp tend).const_mul (2*r)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_def,paddingScale,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

private theorem log_upper {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    (g : Grading L (d+1)) (hd : 0 < d) :
    log (g.flags / ((d+1).factorial:ℝ)) ≤ 4 * log (Fintype.card L) := by
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  have h : g.flags / ((d+1).factorial:ℝ) ≤ (Fintype.card L:ℝ)^4 := by
    calc
      _ ≤ g.flags / (d.factorial:ℝ) := by
        apply div_le_div_of_nonneg_left hp.le (by positivity)
        exact_mod_cast Nat.factorial_le (Nat.le_succ _)
      _ ≤ (g.flags / (d.factorial:ℝ))*14^d :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ _ := (g.flag_four hd).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.sub_le (Fintype.card L) 1) _)
  have a := Real.log_le_log (by positivity) h
  rw [log_pow,Nat.cast_ofNat] at a
  exact a

private theorem realize_window {n k : ℕ} {W N V M : ℝ}
    (prod : Realized ((2*n)*d + 1) (N^(2*n)*M) (W^(2*n)*V))
    (hw : 0 < W) (hn : 0 < N) (hv : 0 < V) (hm : 0 < M)
    (hk : 0 < k) (hkr : k < n*d+1)
 :
    ∃ A T, FiniteData (n*d+1) k A T (2*n*log N + log (2*M)) ∧
      2*n*log W + log V - log (↑(2*(n*d+1):ℕ):ℝ) ≤ T ∧ T ≤ 4*(2*n*log N + log (2*M)) := by
  obtain ⟨L,_,_,_,g,eq,hwg⟩ := prod
  have he : 2*n*d+1+1 = 2*(n*d+1) := by ring
  have window {b : ℕ} (w : Grading L b) (e : b = 2*(n*d+1)) :
      ∃ A, FiniteData (n*d+1) k A (log (w.flags / (b.factorial:ℝ)))
        (log (Fintype.card L)) := by
    subst b
    exact finite w hk hkr
  obtain ⟨A,data⟩ := window g he
  have hN : log (Fintype.card L) ≤ 2*n*log N + log (2*M) := by
    have := Realized.nontrivial g
    have hc : (Fintype.card L:ℝ) ≤ N^(2*n)*(2*M) := by
      rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,eq]
      have := Fintype.one_lt_card (α := L)
      exact_mod_cast (by omega : Fintype.card L ≤ 2*(Fintype.card L - 1))
    have h := Real.log_le_log (by positivity) hc
    rwa [log_mul (by positivity : N^(2*n) ≠ 0) (by positivity : 2*M ≠ 0),
      log_pow,Nat.cast_mul,Nat.cast_ofNat] at h
  refine ⟨A,log (g.flags / ((2*n*d+1+1).factorial:ℝ)),?_,?_,?_⟩
  · exact {data with
      main := data.main.trans hN
      joint := data.joint.trans hN}
  · have h : W^(2*n)*V / (↑(2*(n*d+1):ℕ):ℝ) ≤
        g.flags / ((2*n*d+1+1).factorial:ℝ) := by
      rw [← he,Nat.factorial_succ,Nat.cast_mul]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_comm (↑(2*n*d+1+1:ℕ):ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hwg (by positivity)
    have z := Real.log_le_log (by positivity) h
    rwa [log_div (by positivity : W^(2*n)*V ≠ 0)
      (by positivity : (↑(2*(n*d+1):ℕ):ℝ) ≠ 0),
      log_mul (by positivity : W^(2*n) ≠ 0) hv.ne',log_pow,Nat.cast_mul,Nat.cast_ofNat] at z
  · exact (log_upper g (by omega)).trans (by linarith only [hN])


end Powers

/-- Every finite graded lattice gives real-grid cut data. -/
theorem for_grading {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} (g : Grading L (d+1)) (hd : 0 < d)
    {r k : ℝ} (hk : 0 < k) (hkr : k < r) :
    ∃ A, Data r k A ((2*r/d)*Real.log (g.flags / (d.factorial:ℝ)))
      ((2*r/d)*Real.log ((Fintype.card L - 1 : ℕ):ℝ)) := by
  let W := g.flags / (d.factorial:ℝ)
  let N := ((Fintype.card L - 1 : ℕ):ℝ)
  have hw : 0 < W := div_pos (Nat.cast_pos.mpr g.flags_pos) (by positivity)
  have hn : 0 < N := Realized.faces_pos g
  have hr := hk.trans hkr
  let s := paddingScale hd hr
  obtain ⟨M,V,hm,hv,pad⟩ := Realized.padding 1
  let Us := fun n : ℕ => 2*n*log W + log V - log (↑(2*(n*d+1):ℕ):ℝ)
  let Ls := fun n : ℕ => 2*n*log N + log (2*M)
  have f (n : ℕ) : ∃ A T, 0 < s.pt k n → s.pt k n < s.pt r n →
      FiniteData (s.pt r n) (s.pt k n) A T (Ls n) ∧
        Us n ≤ T ∧ T ≤ 4 * Ls n := by
    rw [show s.pt r n = n*d+1 from last_pt hd hr n]
    by_cases hp : 0 < s.pt k n ∧ s.pt k n < n*d+1
    · obtain ⟨A,T,t⟩ := realize_window ((Realized.of_grading g).powers pad hw hv (2*n))
        hw hn hv hm hp.1 hp.2
      exact ⟨A,T,fun _ _ => t⟩
    exact ⟨0,0,fun h₁ h₂ => (hp ⟨h₁,h₂⟩).elim⟩
  choose As Vs hf using f
  refine extract s hk hkr As Vs Us Ls ?_ (linear_rate hd hr _ _) ?_
  · have h := (linear_rate hd hr (log W) (log V)).sub (rank_loss hd hr)
    simpa only [sub_zero,Us,sub_div] using h
  · have t := s.ratio_pt hk.le
    have z := (s.ratio_pt (le_refl (0:ℝ))).lt t hk
    filter_upwards [z,t.lt (s.ratio_pt hr.le) hkr] with n ha hb
    exact hf n (by simpa [Scale.pt] using ha) hb

end Kalai.Grid
