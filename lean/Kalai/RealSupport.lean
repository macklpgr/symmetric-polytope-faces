import Kalai.ShiftAffine
import Kalai.Products
import Kalai.Geometric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Polytope realizations, polarity and Cartesian products. -/
noncomputable section
open Module Finset
open scoped Classical
namespace Kalai.Grading.Realization

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ} {g : Grading L r}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (h : g.Realization E)

def dual : g.dual.Realization (Module.Dual ℝ E) where
  vec x := h.form (OrderDual.ofDual x)
  form y := Module.Dual.eval ℝ E (h.vec (OrderDual.ofDual y))
  nn x y := h.nn (OrderDual.ofDual y) (OrderDual.ofDual x)
  zero x y := h.zero (OrderDual.ofDual y) (OrderDual.ofDual x)
  dim := by rw [Subspace.dual_finrank_eq,h.dim]

def simplex (d : ℕ) : (Simplex.grading d).Realization (Fin d → ℝ) where
  vec x i := if i ∈ x then 1 else 0
  form y := ∑ i ∈ yᶜ, LinearMap.proj i
  nn x y := by
    rw [LinearMap.sum_apply]
    exact sum_nonneg fun i _ => by simp only [LinearMap.proj_apply];split <;> norm_num
  zero x y := by
    rw [LinearMap.sum_apply,sum_eq_zero_iff_of_nonneg (fun i _ => by
      simp only [LinearMap.proj_apply];split <;> norm_num)]
    simp only [LinearMap.proj_apply,mem_compl,ite_eq_right_iff,one_ne_zero,imp_false]
    exact ⟨fun h i hi => by_contra fun e => h i e hi,fun e i hi he => hi (e he)⟩
  dim := by simp

section product
variable {R : Type*} [Lattice R] [BoundedOrder R] {d e : ℕ}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  {g₁ : Grading L (d+1)} {g₂ : Grading R (e+1)}
  (u : g₁.Realization E) (v : g₂.Realization F)

private def unitVec (x : L) := (h.form ⊥ (h.vec x))⁻¹ • h.vec x

omit [FiniteDimensional ℝ E] in
private theorem height (x : L) :
    h.form ⊥ (h.unitVec x) = if x = ⊥ then 0 else 1 := by
  rw [unitVec,map_smul,smul_eq_mul]
  split
  next e => rw [(h.zero x _).mpr e.le,mul_zero]
  next e => exact inv_mul_cancel₀ (mt (h.zero x _).mp (mt le_bot_iff.mp e))

omit [FiniteDimensional ℝ E] in
private theorem unit_nn (x y : L) : 0 ≤ h.form y (h.unitVec x) := by
  rw [unitVec,map_smul,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (h.nn _ _)) (h.nn _ _)

omit [FiniteDimensional ℝ E] in
private theorem unit_zero (x y : L) : h.form y (h.unitVec x) = 0 ↔ x ≤ y := by
  rw [unitVec,map_smul,smul_eq_mul,mul_eq_zero,inv_eq_zero,h.zero,h.zero]
  exact or_iff_right_of_imp (fun e => e.trans bot_le)

def gap : E × F →ₗ[ℝ] ℝ := (u.form ⊥).coprod (-(v.form ⊥))

private def pairedVec (x : FacePair L R) : ↥(LinearMap.ker (gap u v)) :=
  ⟨(u.unitVec x.fst,v.unitVec x.snd),by
    rw [LinearMap.mem_ker,gap,LinearMap.coprod_apply,LinearMap.neg_apply]
    simp only [height,x.sync,add_neg_cancel]⟩

variable [Nontrivial L] [Nontrivial R]
def pair : (FacePair.grading g₁ g₂).Realization ↥(LinearMap.ker (gap u v)) where
  vec := pairedVec u v
  form y := ((u.form y.fst).coprod (v.form y.snd)).domRestrict _
  nn x y := add_nonneg (u.unit_nn x.fst y.fst) (v.unit_nn x.snd y.snd)
  zero x y := by
    change u.form y.fst (u.unitVec x.fst)+v.form y.snd (v.unitVec x.snd)=0 ↔ _
    rw [add_eq_zero_iff_of_nonneg (u.unit_nn _ _) (v.unit_nn _ _),u.unit_zero,v.unit_zero]
    exact FacePair.le_iff.symm
  dim := by
    have hn : gap u v ≠ 0 := by
      intro h
      have z := LinearMap.congr_fun h (u.unitVec ⊤,0)
      simp [gap,height] at z
    have he := (gap u v).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hn),
      finrank_top,finrank_self,finrank_prod,u.dim,v.dim] at he
    omega
end product

end Kalai.Grading.Realization

namespace Kalai.Exposed
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (v : ι → E) [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]

def realization {r : ℕ} (hr : rank v ⊤ = r) :
    (grading v hr).Realization ↥(space v ⊤) := by
  choose f nn zero using fun X : Face v => X.property
  let w (i : ι) : ↥(space v ⊤) := ⟨v i,mem_space v (X:=⊤) (Set.mem_univ _)⟩
  refine { vec := fun x => ∑ i ∈ x.val.toFinset, w i
           form := fun y => (f y).domRestrict _
           nn := ?_,zero := ?_,dim := hr }
  · intro x y
    rw [map_sum]
    exact sum_nonneg fun i _ => nn y i
  · intro x y
    rw [map_sum]
    change (∑ i ∈ x.val.toFinset,f y (v i))=0 ↔ _
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => nn y i)]
    simp only [Set.mem_toFinset,← zero]
    exact ⟨fun h _ e => h _ e,fun h _ e => h e⟩
end Kalai.Exposed

namespace Kalai
def HasVectors {L : Type} [Lattice L] [BoundedOrder L] {r : ℕ} (g : Grading L r) : Prop :=
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E),
      Nonempty (g.Realization E)

def GeometricallyRealized (d : ℕ) (N W : ℝ) : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Fintype L) (g : Grading L (d+1)),
    N = ((Fintype.card L - 1 : ℕ) : ℝ) ∧ W * d.factorial ≤ (g.flags : ℝ) ∧ HasVectors g

namespace GeometricallyRealized
open Realized

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
  {R : Type} [Lattice R] [BoundedOrder R] [Fintype R]
  {d e : ℕ}

theorem of_grading (g : Grading L (d+1)) (h : HasVectors g) :
    GeometricallyRealized d ((Fintype.card L - 1 : ℕ) : ℝ) (g.flags / (d.factorial : ℝ)) :=
  ⟨L, inferInstance, inferInstance, inferInstance,g,rfl,le_of_eq (div_mul_cancel₀ _ (by positivity)),h⟩

theorem padding (d : ℕ) : ∃ M V, 0 < M ∧ 0 < V ∧ GeometricallyRealized d M V := by
  let g := Simplex.grading (d+1)
  exact ⟨_,_,faces_pos g, div_pos (by exact_mod_cast g.flags_pos) (by positivity),
    of_grading g ⟨Fin (d+1) → ℝ,inferInstance,inferInstance,inferInstance,
      ⟨Grading.Realization.simplex _⟩⟩⟩

omit [Fintype L] [Fintype R] in
theorem paired [Nontrivial L] [Nontrivial R] (g : Grading L (d+1)) (h : Grading R (e+1))
    (u : HasVectors g) (v : HasVectors h) : HasVectors (FacePair.grading g h) := by
  obtain ⟨E,_,_,_,⟨x⟩⟩ := u
  obtain ⟨F,_,_,_,⟨y⟩⟩ := v
  exact ⟨↥(LinearMap.ker (Grading.Realization.gap x y)),inferInstance,inferInstance,
    inferInstance,⟨x.pair y⟩⟩

theorem mul {d e : ℕ} {N W M V : ℝ} (p : GeometricallyRealized d N W) (q : GeometricallyRealized e M V)
    (hv : 0 < V) : GeometricallyRealized (d+e) (N*M) (W*V) := by
  obtain ⟨A,i₁,i₂,i₃,g,rfl,pg,ug⟩ := p
  obtain ⟨B,j₁,j₂,j₃,h,rfl,qh,vh⟩ := q
  let := nontrivial g
  let := nontrivial h
  refine ⟨FacePair A B,inferInstance,inferInstance,inferInstance,FacePair.grading g h,?_,?_,paired g h ug vh⟩
  · rw [FacePair.card,Nat.cast_mul]
  have f : ((d+e).choose d : ℝ) * d.factorial * e.factorial = (d+e).factorial := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d e))
  calc
    _ = W * d.factorial * (V * e.factorial) * ((d+e).choose d : ℝ) := by rw [← f]; ring
    _ ≤ g.flags * (h.flags : ℝ) * ((d+e).choose d : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul pg qh (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact_mod_cast Shuffle.flag_bound (g := g) (h := h)

/-- Cartesian powers with one fixed padding factor. -/
theorem powers {d e : ℕ} {N W M V : ℝ} (p : GeometricallyRealized d N W) (q : GeometricallyRealized e M V)
    (hw : 0 < W) (hv : 0 < V) (n : ℕ) :
    GeometricallyRealized (n*d+e) (N^n*M) (W^n*V) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.succ_mul, show n*d+d+e = d+(n*d+e) by omega,
      pow_succ',pow_succ',mul_assoc, mul_assoc W]
    exact p.mul ih (by positivity)

end GeometricallyRealized
end Kalai

namespace Kalai.HasVectors

variable {L : Type} [Lattice L] [BoundedOrder L] {r : ℕ} {g : Grading L r}

theorem dual (u : HasVectors g) : HasVectors g.dual := by
  obtain ⟨E,_,_,_,⟨h⟩⟩ := u
  exact ⟨Module.Dual ℝ E,inferInstance,inferInstance,inferInstance,⟨h.dual⟩⟩

theorem affine [Fintype L] (u : HasVectors g) {k : ℕ} (hk : k < r)
    {κ a : ℝ} (hκ : 0 < κ) (ha : Skew.Majorant κ a) :
    g.abundance 0 (k+1) ≤
      (1+κ)*(k+1:ℝ)*(g.abundance 0 (k+1)-g.abundance 0 k)+a*(k+1) := by
  obtain ⟨E,_,_,_,⟨h⟩⟩ := u.dual
  exact Grading.Realization.affine_down (g:=g) h hk (by linarith only [hκ]) ha

end Kalai.HasVectors

namespace Kalai.Exposed
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (v : ι → E) [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]

theorem hasVectors {r : ℕ} (hr : rank v ⊤ = r) : HasVectors (grading v hr) :=
  ⟨↥(space v ⊤),inferInstance,inferInstance,inferInstance,⟨realization v hr⟩⟩

end Kalai.Exposed
