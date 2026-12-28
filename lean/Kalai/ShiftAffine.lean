import Kalai.Coloring
import Kalai.Fine

/-! Averaging the flag coloring over arbitrary intervals. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading.Realization
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}
  {g : Grading L r} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (h : Realization g E) {a b : ℕ}

private def z (C : g.Flag) (a b : ℕ) (v : L) : ℝ :=
  b*((C.window a (a+b)).filter (fun D => D.get (a+1) = v)).card / (C.window a (a+b)).card

private theorem z_pos (C : g.Flag) (hr : a+b ≤ r) (hb : 0 < b)
    {v : L} (hv : v ∈ atomsOn C a b) : 0 < z C a b v := by
  obtain ⟨low,rk,hi⟩ := (mem_filter.mp hv).2
  have hw := C.window_pos a (a+b)
  have h : 0 < (C.tickets a (a+b) v).card :=
    (Flag.pricing g (le_refl a) (le_refl (a+b)) hr (Nat.le_add_right _ _)).pos C v
  rw [Flag.tickets,ite_eq_left ⟨low,hi⟩,rk] at h
  unfold z
  positivity

private theorem promo_sum (C : g.Flag) (hr : a+b ≤ r) (w : L → ℝ) :
    ∑ i : ↥(C.window a (a+b)), ∑ j ∈ range b,
      w ((g.promote a (a+j+1) i.val).get (a+1)) =
    b * ∑ D ∈ C.window a (a+b), w (D.get (a+1)) := by
  rw [sum_comm]
  have eq (j : ℕ) (hj : j ∈ range b) :
      ∑ i : ↥(C.window a (a+b)), w ((g.promote a (a+j+1) i.val).get (a+1)) =
      ∑ D ∈ C.window a (a+b), w (D.get (a+1)) := by
    let p := g.promote a (a+j+1)
    let W := C.window a (a+b)
    have ht := mem_range.mp hj
    have incl (D : g.Flag) (hd : D ∈ W) : p D ∈ W := by
      rw [show W = D.window a (a+b) from (Flag.window_eq hd).symm]
      exact Flag.window_sub (by omega : a+j+1 ≤ a+b)
        (g.promote_mem D (by omega : a < a+j+1) (by omega))
    have e : W.image p = W := eq_of_subset_of_card_le (image_subset_iff.mpr incl)
      (card_image_of_injective _ p.injective).ge
    rw [← sum_subtype (C.window a (a+b)) (fun _ => Iff.rfl)
      (fun D => w ((p D).get (a+1)))]
    exact (sum_image (f := fun D : g.Flag => w (D.get (a+1))) (s := W)
      p.injective.injOn).symm.trans (congrArg (fun T => ∑ D ∈ T, w (D.get (a+1))) e)
  rw [sum_congr rfl eq,sum_const,card_range,nsmul_eq_mul]

private theorem z_bound (C : g.Flag) (hr : a+b ≤ r) (v : L) : z C a b v ≤ 1 := by
  let w := fun x : L => if x = v then (1:ℝ) else 0
  have h (D : g.Flag) :
      (∑ j ∈ range b, w ((g.promote a (a+j+1) D).get (a+1))) ≤ 1 := by
    let u := fun j => (g.promote a (a+j+1) D).get (a+1)
    have inj : Set.InjOn u ↑(range b) := by
      have ne (i j : ℕ) (_ : i ∈ range b) (hj : j ∈ range b) (lt : i < j) : u i ≠ u j := by
        intro eq
        have l := mem_range.mp hj
        have hi := g.promote_mem D (by omega : a < a+i+1) (by omega)
        have mem : u i ≤ D.get (a+i+1) :=
          (Flag.mono _ (by omega : a+1 ≤ a+i+1)).trans
            (Flag.mem_window.mp hi _ (by omega) (.inr le_rfl)).le
        exact g.promote_escapes D (by omega : a < a+j+1) (by omega)
          (eq.ge.trans (mem.trans (D.mono (by omega))))
      intro i hi j hj eq
      exact le_antisymm (le_of_not_gt (fun e => ne j i hj hi e eq.symm))
        (le_of_not_gt (fun e => ne i j hi hj e eq))
    rw [← sum_image (f:=w) inj]
    simp only [w,sum_ite_eq']
    split <;> norm_num
  have e := sum_le_sum (s := univ) (fun D (_ : D ∈ @univ ↥(C.window a (a+b)) _) => h D.val)
  rw [promo_sum C hr w,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at e
  unfold z
  apply (div_le_one (Nat.cast_pos.mpr (C.window_pos _ _))).mpr
  simpa only [w,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using e

private theorem z_sum (C : g.Flag) (hr : a+b ≤ r) (hb : 0 < b) (w : L → ℝ) :
    ((C.window a (a+b)).card:ℝ) * ∑ v : ↥(atomsOn C a b), z C a b v.val * w v.val =
    b * ∑ D ∈ C.window a (a+b), w (D.get (a+1)) := by
  let W := C.window a (a+b)
  let U := atomsOn C a b
  have maps (D : g.Flag) (hd : D ∈ W) : D.get (a+1) ∈ U :=
    mem_filter.mpr ⟨mem_univ _,(Flag.mem_window.mp hd _ (by omega : a ≤ r) (.inl le_rfl)).ge.trans
      (D.mono (Nat.le_succ _)),D.rank (by omega),
      (D.mono (by omega : a+1 ≤ a+b)).trans (Flag.mem_window.mp hd _ hr (.inr le_rfl)).le⟩
  have hg := sum_fiberwise_of_maps_to (s:=W) (t:=U) (g:=fun D => D.get (a+1))
    maps (fun D => w (D.get (a+1)))
  rw [← sum_subtype U (fun _ => Iff.rfl) (fun v => z C a b v*w v),← hg,mul_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  have eq (D : g.Flag) (hD : D ∈ W.filter (fun D => D.get (a+1) = v)) :
      w (D.get (a+1)) = w v := congrArg w (mem_filter.mp hD).2
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  have hW : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (C.window_pos _ _)
  unfold z
  unfold W at *
  field_simp

private theorem fiber_eq (C : g.Flag) (hr : a+b ≤ r) (hb : 0 < b) (D : g.Flag)
    (hd : D ∈ C.window a (a+b)) :
    (C.window a (a+b)).filter (fun F => F.get (a+1) = D.get (a+1)) =
      D.window (a+1) (a+b) := by
  rw [← Flag.window_eq hd]
  ext F
  simp only [mem_filter,Flag.mem_window]
  constructor
  · rintro ⟨hf,eq⟩ j hj h
    by_cases e : j = a+1
    · exact e.symm ▸ eq
    exact hf j hj (by omega)
  · intro hf
    exact ⟨fun j hj h => hf j hj (by omega),hf _ (by omega) (.inl le_rfl)⟩

variable {κ t : ℝ}
include h in
private theorem class_bound (C : g.Flag) (hr : a+b ≤ r) (hb : 0 < b)
    (hk : 0 < 1+κ) (major : Skew.Majorant κ t) :
    ∑ D ∈ C.window a (a+b),
      (log (D.window a (a+b)).card - log b.factorial) ≤
    ∑ D ∈ C.window a (a+b),
      (t*b - (1+κ)*b*(log b+log (D.window (a+1) (a+b)).card-log (D.window a (a+b)).card)) := by
  let W := C.window a (a+b)
  let Z := fun v : ↥(atomsOn C a b) => z C a b v.val
  have hw : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (C.window_pos _ _)
  let : Nonempty ↥W := ⟨⟨C,C.self_window _ _⟩⟩
  let w := fun v => log (z C a b v)
  obtain ⟨f,S,A,sub,size,sp,sn,score⟩ := h.interval_coloring C a b hr w
  have mass : ∑ v, Z v = (b:ℝ) := by
    have e := z_sum C hr hb (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul] at e
    apply mul_left_cancel₀ hw.ne'
    exact e.trans (mul_comm _ _)
  have e := z_sum C hr hb w
  have bad := sum_le_sum (s:=univ) (fun i _ => score i)
  rw [promo_sum C hr w] at bad
  have zmax := Skew.entropy b f S A (card_labels b).le sub size sp sn Z
    (fun v => z_pos C hr hb v.property) (fun v => z_bound C hr v.val)
    mass (by rw [Fintype.card_coe]; exact e.le.trans bad) hk major
  rw [Fintype.card_coe,log_div hw.ne' (by positivity)] at zmax
  have hh := mul_le_mul_of_nonneg_left zmax hw.le
  unfold W Z at hh
  rw [mul_sub _ (t*_),mul_left_comm _ (1+κ),e] at hh
  have lhs : ∑ D ∈ C.window a (a+b),
      (log (D.window a (a+b)).card - log b.factorial) =
      ((C.window a (a+b)).card:ℝ) *
      (log (C.window a (a+b)).card - log b.factorial) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun D hd => by rw [Flag.window_eq hd])
  rw [lhs]
  refine hh.trans_eq ?_
  rw [← mul_assoc (1+κ),mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_congr rfl
  intro D hd
  have hp : (0:ℝ) < (D.window (a+1) (a+b)).card := Nat.cast_pos.mpr (D.window_pos _ _)
  unfold w z
  rw [fiber_eq C hr hb D hd,log_div (by positivity) hw.ne',log_mul (by positivity) hp.ne',
      Flag.window_eq hd]

include h in
theorem affine_up (hr : a+(b+1) ≤ r) (hk : 0 < 1+κ) (major : Skew.Majorant κ t) :
    g.abundance a (a+(b+1)) ≤
      (1+κ)*(b+1:ℝ)*(g.abundance a (a+(b+1))-g.abundance (a+1) (a+(b+1)))+
       t*(b+1) := by
  have rel := sum_on_classes (fun C : g.Flag => C.window a (a+(b+1)))
    (fun C => C.self_window _ _) (fun _ _ h => Flag.window_eq h)
    (fun D => log (D.window a (a+(b+1))).card - log (b+1).factorial)
    (fun D => t*(↑(b+1:ℕ):ℝ) - (1+κ)*(↑(b+1:ℕ):ℝ)*
      (log (↑(b+1:ℕ):ℝ)+log (D.window (a+1) (a+(b+1))).card-log (D.window a (a+(b+1))).card))
    (fun C => h.class_bound C hr (Nat.succ_pos _) hk major)
  have hf : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  unfold Grading.abundance Grading.winLog
  rw [show a+(b+1)-a=b+1 by omega,show a+(b+1)-(a+1)=b by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    log_mul (by positivity : (b+1:ℝ) ≠ 0) (by positivity : (b.factorial:ℝ) ≠ 0),
    sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at rel ⊢
  field_simp
  unfold Grading.flags at *
  linarith only [rel]

theorem affine_down (hd : Realization g.dual E) (hb : b < r)
    (hk : 0 < 1+κ) (major : Skew.Majorant κ t) :
    g.abundance 0 (b+1) ≤ (1+κ)*(b+1:ℝ)*(g.abundance 0 (b+1)-g.abundance 0 b)+t*(b+1) := by
  have e := hd.affine_up (a:=r-(b+1)) (b:=b) (by omega) hk major
  rw [show r-(b+1)+(b+1)=r by omega,show r-(b+1)+1=r-b by omega,
    g.abundance_reversed (Nat.sub_le _ _) le_rfl,
    g.abundance_reversed (Nat.sub_le _ _) le_rfl,
    Nat.sub_self,Nat.sub_sub_self hb,Nat.sub_sub_self hb.le] at e
  exact e

end Kalai.Grading.Realization
