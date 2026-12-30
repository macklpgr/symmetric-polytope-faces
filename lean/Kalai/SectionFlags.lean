import Kalai.Survival
import Kalai.Chains

/-! Counting the surviving flags. A strict chain of d proper faces
certifies both the dimension and all its ranks when dim P ≤ d. -/
noncomputable section
open Set Module
namespace Kalai.Section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}

private theorem dim_strict {A D : Set E} (ha : A.Nonempty) (ca : Convex ℝ A)
    (ea : IsExtreme ℝ P A) (hd : D ⊆ P) (h : A ⊂ D) :
    finrank ℝ (affineSpan ℝ A).direction < finrank ℝ (affineSpan ℝ D).direction := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine AffineSubspace.direction_lt_of_nonempty ?_ (ha.affineSpan ℝ)
  refine (affineSpan_mono ℝ h.1).lt_of_ne (fun e => h.2 ?_)
  intro x hx
  exact Hull.extreme_affine ea ca ha (hd hx) (e.symm ▸ subset_affineSpan ℝ D hx)

private theorem saturated (C : Fin d → Set E) (hd : 0 < d)
    (b : finrank ℝ (affineSpan ℝ P).direction ≤ d)
    (s : StrictMono C)
    (f : ∀ i, (C i).Nonempty ∧ C i ⊂ P ∧ Convex ℝ (C i) ∧ IsExtreme ℝ P (C i)) :
    finrank ℝ (affineSpan ℝ P).direction = d ∧
    ∀ i, finrank ℝ (affineSpan ℝ (C i)).direction = i.val := by
  have lt (i) := dim_strict (f i).1 (f i).2.2.1 (f i).2.2.2 Subset.rfl (f i).2.1
  let g : Fin d → Fin d := fun i => ⟨_,(lt i).trans_le b⟩
  have mono : StrictMono g := fun i j h =>
    dim_strict (f i).1 (f i).2.2.1 (f i).2.2.2 (f j).2.1.1 (s h)
  have rank (i) : finrank ℝ (affineSpan ℝ (C i)).direction = i.val :=
    congrArg Fin.val (mono.apply_eq (x:=i))
  refine ⟨le_antisymm b ?_,rank⟩
  have hl := lt ⟨d-1,by omega⟩
  rw [rank] at hl
  exact (show ∀ n : ℕ, d - 1 < n → d ≤ n by omega) _ hl

omit [FiniteDimensional ℝ E] in
private theorem finite_flags (f : Finite (Face P)) (d : ℕ) : Finite (Hull.ProperFlags P d) := by
  let e : Hull.ProperFlags P d → Fin d → Face P := fun C i =>
    ⟨C.val i,(C.property.2 i).1,(C.property.2 i).2.2.1,(C.property.2 i).2.2.2.1⟩
  refine Finite.of_injective e (fun C D h => Subtype.ext ?_)
  funext i
  exact congrArg Subtype.val (congrFun h i)

namespace Model
variable {M r J : ℕ} (m : Model M r J)

theorem flags (hJ : 2 ≤ J) (hr : r < 2*M) (A : Finset (Finset ℕ × Finset ℕ))
    (ha : A.Nonempty) (v : ∀ a ∈ A, Valid M r J a.1 a.2) :
    finrank ℝ (affineSpan ℝ m.poly).direction = r-J+1 ∧
    A.card * (r-J).factorial ≤ Nat.card (Hull.ProperFlags m.poly (r-J+1)) := by
  obtain ⟨L,card,hL⟩ := chains A v
  let lift (C : ↥L) (i : Fin (r-J+1)) := m.slice (C.val i)
  have refines (C D : ↥L) (i j) (h : lift C i ⊆ lift D j) : C.val i ⊆ D.val j := by
    obtain ⟨a,ha,hc⟩ := (hL C C.property).2
    obtain ⟨b,hb,hd⟩ := (hL D D.property).2
    exact m.survives hJ (v a ha) (hc i).1 ((hc i).2.trans (v a ha).small)
      (v b hb) (hd j).2 h
  have strict (C : ↥L) : StrictMono (lift C) := by
    intro i j h
    have l := (hL C C.property).1 h
    exact ⟨m.slice_mono l.1,fun w => l.2 (refines C C j i w)⟩
  have prop (C : ↥L) (i) : (lift C i).Nonempty ∧ lift C i ⊂ m.poly ∧
      Convex ℝ (lift C i) ∧ IsExtreme ℝ m.poly (lift C i) := by
    obtain ⟨a,ha,hc⟩ := (hL C C.property).2
    exact ⟨m.slice_ne hJ (v a ha) (hc i).1,m.proper hJ hr (v a ha) (hc i).2,
      m.slice_convex _,m.slice_extreme (v a ha) (hc i).2⟩
  obtain ⟨a,ha'⟩ := ha
  have ranks (C : ↥L) := saturated (lift C) (Nat.succ_pos _) (m.dim_le hJ (v a ha'))
    (strict C) (prop C)
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < L.card by
    rw [card]; exact Nat.mul_pos (Finset.card_pos.mpr ⟨a,ha'⟩) (Nat.factorial_pos _))
  refine ⟨(ranks ⟨c,hc⟩).1,?_⟩
  let e : ↥L → Hull.ProperFlags m.poly (r-J+1) := fun C =>
    ⟨lift C,strict C,fun i => ⟨(prop C i).1,(prop C i).2.1,(prop C i).2.2.1,
      (prop C i).2.2.2,(ranks C).2 i⟩⟩
  have inj : Function.Injective e := by
    intro C D eq
    apply Subtype.ext
    funext i
    have h : lift C i = lift D i := congrFun (congrArg Subtype.val eq) i
    exact Finset.Subset.antisymm (refines C D i i h.subset) (refines D C i i h.symm.subset)
  have := finite_flags m.counts.1 (r-J+1)
  have b := Nat.card_le_card_of_injective e inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card] at b
  exact b

end Model
end Kalai.Section
