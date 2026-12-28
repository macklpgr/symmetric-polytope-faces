import Kalai.SkewNumerics
import Kalai.RealSupport
import Kalai.Pair

/-! A full-rank vector realization supplies every local entropy inequality on the
padded powers. The two-sided cut is supplied by the simultaneous recovery lemma. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Kalai.Skew
open Kalai.Grid

section Rates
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

end Rates

private structure Window (r : ℕ) (A : ℕ → ℝ) (U L : ℝ) : Prop where
  bounds : ∀ i, i ≤ r → 0 ≤ A i ∧ A i ≤ 4*L
  main : U - 2*A r + price (2*r) r ≤ L
  joint : ∀ k, 0 < k → k < r → 2 * (price r k + A r - A k) ≤ L
  affine : ∀ κ a : ℝ, 0 < 1+κ → Majorant κ a → ∀ k, k < r →
      A (k+1) ≤ (1+κ)*(k+1:ℝ)*(A (k+1)-A k)+a*(k+1)

private theorem vector_window
    {X : Type} [Lattice X] [BoundedOrder X] [Fintype X]
    {r : ℕ} (g : Grading X (2*r)) (hr : 0 < r) (vectors : HasVectors g) :
    Window r ((Flow.model g).A 0) (log (g.flags / ((2*r).factorial:ℝ)))
      (log (Fintype.card X)) := by
  have hu : log (g.flags / ((2*r).factorial:ℝ)) ≤ 4 * log (Fintype.card X) := by
    have he : 2*r = (2*r-1)+1 := by omega
    suffices ∀ b (w : Grading X b), b = (2*r-1)+1 →
        log (w.flags / (b.factorial:ℝ)) ≤ 4 * log (Fintype.card X) from this _ g he
    intro b w e
    subst b
    exact log_upper w (by omega)
  let m := Flow.model g
  constructor
  · intro i hi
    exact ⟨m.nonneg _ _ (Nat.zero_le i) (by omega),by
      change m.A 0 i ≤ _
      linarith only [m.superadd 0 i (2*r) (by omega) (by omega) le_rfl,
        m.nonneg i (2*r) (by omega) le_rfl,m.total,hu]⟩
  · have e : m.A r (2*r) = m.A 0 r := by
      rw [m.symm _ _ (by omega) le_rfl,Nat.sub_self,show 2*r-r=r by omega]
    change _ - 2*m.A 0 r + Flow.cost (2*r) r ≤ _
    linarith only [m.total,e,m.cut r (by omega)]
  · exact pair g
  · intro κ a hk h k hkr
    obtain ⟨_,_,_,_,⟨up⟩⟩ := vectors.dual
    obtain ⟨_,_,_,_,⟨down⟩⟩ := vectors.dual.dual
    have z := Grading.Realization.affine_down (g:=g) (b:=k) up (by omega) hk h
    have w := Grading.Realization.affine_down (g:=g.dual) (b:=k) down (by omega) hk h
    simp only [Flow.model]
    linarith only [z,w]

variable {d : ℕ}

private theorem realize_window {n : ℕ} {W N V M : ℝ}
    (prod : GeometricallyRealized ((2*n)*d + 1) (N^(2*n)*M) (W^(2*n)*V))
    (hw : 0 < W) (hn : 0 < N) (hv : 0 < V) (hm : 0 < M) :
    ∃ A, Window (n*d+1) A (2*n*log W + log V - log (↑(2*(n*d+1):ℕ):ℝ))
      (2*n*log N + log (2*M)) := by
  obtain ⟨L,_,_,_,g,eq,hwg,hvec⟩ := prod
  have he : 2*n*d+1+1 = 2*(n*d+1) := by ring
  have lift {b : ℕ} (w : Grading L b) (u : HasVectors w) (e : b = 2*(n*d+1)) :
      ∃ A, Window (n*d+1) A (log (w.flags / (b.factorial:ℝ))) (log (Fintype.card L)) := by
    subst b
    exact ⟨_,vector_window w (by omega) u⟩
  obtain ⟨A,hA⟩ := lift g hvec he
  have hN : log (Fintype.card L) ≤ 2*n*log N + log (2*M) := by
    have := Realized.nontrivial g
    have hc : (Fintype.card L:ℝ) ≤ N^(2*n)*(2*M) := by
      rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,eq]
      have := Fintype.one_lt_card (α := L)
      exact_mod_cast (by omega : Fintype.card L ≤ 2*(Fintype.card L - 1))
    have h := Real.log_le_log (by positivity) hc
    rwa [log_mul (by positivity : N^(2*n) ≠ 0) (by positivity : 2*M ≠ 0),
      log_pow,Nat.cast_mul,Nat.cast_ofNat] at h
  have lower : 2*n*log W + log V - log (↑(2*(n*d+1):ℕ):ℝ) ≤
      log (g.flags / ((2*n*d+1+1).factorial:ℝ)) := by
    have h : W^(2*n)*V / (↑(2*(n*d+1):ℕ):ℝ) ≤
        g.flags / ((2*n*d+1+1).factorial:ℝ) := by
      rw [← he,Nat.factorial_succ,Nat.cast_mul]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_comm (↑(2*n*d+1+1:ℕ):ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hwg (by positivity)
    have z := Real.log_le_log (by positivity) h
    rwa [log_div (by positivity : W^(2*n)*V ≠ 0)
      (by positivity : (↑(2*(n*d+1):ℕ):ℝ) ≠ 0),
      log_mul (by positivity : W^(2*n) ≠ 0) hv.ne',log_pow,Nat.cast_mul,Nat.cast_ofNat] at z
  refine ⟨A,fun i hi => ⟨(hA.bounds i hi).1,?_⟩,?_,?_,hA.affine⟩
  · linarith only [hN,(hA.bounds i hi).2]
  · linarith only [hA.main,hN,lower]
  · exact fun k hk hkr => (hA.joint k hk hkr).trans hN

/-- The model on actual Cartesian powers. No realization of the powers
needs to be supplied by the caller. -/
theorem model_of_vectors {N W : ℝ}
    (prod : GeometricallyRealized d N W) (hd : 0 < d) (hn : 0 < N) (hw : 0 < W) :
    Nonempty (Model (log W / d) (log N / d)) := by
  have hr : (0:ℝ) < 1/2 := by norm_num
  let s := paddingScale hd hr
  obtain ⟨M,V,hm,hv,pad⟩ := GeometricallyRealized.padding 1
  let Us := fun n : ℕ => 2*n*log W + log V - log (↑(2*(n*d+1):ℕ):ℝ)
  let Ls := fun n : ℕ => 2*n*log N + log (2*M)
  have h (n : ℕ) : ∃ A, Window (s.pt (1/2) n) A (Us n) (Ls n) := by
    rw [show s.pt (1/2) n = n*d+1 from last_pt hd hr n]
    exact realize_window (prod.powers pad hw hv (2*n)) hw hn hv hm
  choose A hA using h
  refine ⟨s,A,Us,Ls,?_,?_,fun n => (hA n).bounds,fun n => (hA n).main,
    fun n => (hA n).joint,?_⟩
  · have h := (linear_rate hd hr (log W) (log V)).sub (rank_loss hd hr)
    rw [sub_zero,show 2*((1:ℝ)/2)/d*log W=log W/d by ring] at h
    simpa only [Us,s,sub_div] using h
  · have h := linear_rate hd hr (log N) (log (2*M))
    rw [show 2*((1:ℝ)/2)/d*log N=log N/d by ring] at h
    exact h
  · intro κ a hk _ ha
    exact ⟨0,le_rfl,fun n k hkr => by simpa using (hA n).affine κ a hk ha k hkr⟩

theorem faces_of_model {N W w b : ℝ} (hd : 0 < d)
    (prod : GeometricallyRealized d N W) (hn : 0 < N) (hw : 0 < w) (hb : 0 < b)
    (hW : w^d ≤ W)
    (score : ∀ {U L : ℝ}, Model U L → log w ≤ U → log b < L) :
    b^d < N := by
  obtain ⟨m⟩ := model_of_vectors prod hd hn ((pow_pos hw _).trans_le hW)
  have dp : (0:ℝ) < d := by positivity
  have h := log_le_log (pow_pos hw _) hW
  rw [log_pow,mul_comm] at h
  have t := (lt_div_iff₀ dp).mp (score m ((le_div_iff₀ dp).mpr h))
  rw [mul_comm,← log_pow] at t
  exact (log_lt_log_iff (pow_pos hb _) hn).mp t

end Kalai.Skew
