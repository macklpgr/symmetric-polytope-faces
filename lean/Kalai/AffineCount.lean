import Kalai.Hull

/-! Nonempty convex extreme subsets are preserved by injective affine images.
The second result chooses coordinates on the affine span of a finite hull. -/

noncomputable section
open Set Module
open scoped Classical
namespace Kalai.Hull

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem image_extreme (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
    {P S : Set E} (hs : IsExtreme ℝ P S) : IsExtreme ℝ (f '' P) (f '' S) := by
  refine ⟨image_mono hs.subset, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ hm
  rw [← image_openSegment ℝ f x y] at hm
  obtain ⟨u,hu,he⟩ := hm
  have hm : z ∈ openSegment ℝ x y := hf he ▸ hu
  exact mem_image_of_mem f (hs.left_mem_of_mem_openSegment hx hy hz hm)

private theorem preimage_extreme (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
    {P : Set E} {S : Set F} (hs : IsExtreme ℝ (f '' P) S) :
    IsExtreme ℝ P (f ⁻¹' S) := by
  refine ⟨?_, ?_⟩
  · simpa only [preimage_image_eq _ hf] using preimage_mono (f := f) hs.subset
  · intro x hx y hy z hz hm
    apply hs.left_mem_of_mem_openSegment (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      (show f z ∈ S from hz)
    rw [← image_openSegment ℝ f]
    exact mem_image_of_mem _ hm

theorem ordinaryCount_image (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (P : Set E) :
    ordinaryCount (f '' P) = ordinaryCount P := by
  symm
  apply Nat.card_congr
  refine {
    toFun := fun S => ⟨f '' S.val,S.property.1.image f,S.property.2.1.affine_image f,
      image_extreme f hf S.property.2.2⟩
    invFun := fun T => ⟨f ⁻¹' T.val,?_,T.property.2.1.affine_preimage f,
      preimage_extreme f hf T.property.2.2⟩
    left_inv := fun S => Subtype.ext (preimage_image_eq S.val hf)
    right_inv := fun T => Subtype.ext ?_ }
  · obtain ⟨y,hy⟩ := T.property.1
    obtain ⟨x,_,rfl⟩ := T.property.2.2.subset hy
    exact ⟨x,hy⟩
  · exact image_preimage_eq_of_subset
      (T.property.2.2.subset.trans (image_subset_range f P))

/-- Translate a finite hull to its center and identify its affine span with the
coordinate space of the correct dimension. The ambient space may be larger. -/
theorem centered_coordinates {P : Set E} {d : ℕ} {c : E}
    (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
    (hne : P.Nonempty) (sym : ∀ x ∈ P, c + c - x ∈ P)
    (dim : finrank ℝ (affineSpan ℝ P).direction = d) :
    ∃ Q : Set (Fin d → ℝ), (∃ V : Finset (Fin d → ℝ), Q = convexHull ℝ (V : Set _)) ∧
      (∀ x ∈ Q, -x ∈ Q) ∧ 0 ∈ interior Q ∧ ordinaryCount Q = ordinaryCount P := by
  obtain ⟨V,hV⟩ := poly
  have cv : Convex ℝ P := hV.symm ▸ convex_convexHull ℝ (V : Set E)
  have hc : c ∈ P := by
    obtain ⟨p,hp⟩ := hne
    have h := cv hp (sym p hp) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rwa [show (1/2:ℝ) • p + (1/2:ℝ) • (c+c-p) = c by module] at h
  let D := (affineSpan ℝ P).direction
  have : Module.Finite ℝ D := by
    unfold D
    rw [hV,affineSpan_convexHull]
    exact finite_direction_affineSpan_of_finite ℝ V.finite_toSet
  let e : (Fin d → ℝ) ≃ₗ[ℝ] D :=
    LinearEquiv.ofFinrankEq _ _ (by simp [D,dim])
  let f : (Fin d → ℝ) →ᵃ[ℝ] E :=
    AffineMap.mk' (fun x => (e x : E) + c) (D.subtype.comp e.toLinearMap) 0
      (by intro x; simp [vsub_eq_sub,vadd_eq_add])
  have fe (x) : f x = (e x : E) + c := rfl
  have fi : Function.Injective f := by
    intro x y h
    rw [fe,fe] at h
    exact e.injective (Subtype.ext (add_right_cancel h))
  have hc' := subset_affineSpan ℝ P hc
  have hr : P ⊆ range f := by
    intro y hy
    have hm : y - c ∈ D := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hy) hc'
    obtain ⟨x,hx⟩ := e.surjective ⟨y-c,hm⟩
    exact ⟨x,by rw [fe,hx]; exact sub_add_cancel _ _⟩
  let Q := f ⁻¹' P
  have hQ : f '' Q = P := image_preimage_eq_of_subset hr
  have cvQ := cv.affine_preimage f
  have hsym (x) (hx : x ∈ Q) : -x ∈ Q := by
    have h := sym (f x) hx
    change f (-x) ∈ P
    rw [fe, map_neg,Submodule.coe_neg]
    rw [fe] at h
    rwa [show c+c-((e x : E)+c) = -(e x : E)+c by abel] at h
  have hiQ : (interior Q).Nonempty := by
    apply cvQ.interior_nonempty_iff_affineSpan_eq_top.mpr
    apply top_unique
    intro x _
    have hx : f x ∈ (affineSpan ℝ P : Set E) :=
      AffineSubspace.vadd_mem_of_mem_direction (e x).property hc'
    rw [← hQ,← AffineSubspace.map_span,AffineSubspace.coe_map] at hx
    obtain ⟨y,hy,he⟩ := hx
    exact fi he ▸ hy
  refine ⟨Q,?_,hsym,?_,by rw [← ordinaryCount_image f fi Q,hQ]⟩
  · have hV' : (V : Set E) ⊆ range f := (show (V : Set E) ⊆ P by
      rw [hV]; exact subset_convexHull ℝ _).trans hr
    have fin := V.finite_toSet.preimage fi.injOn
    refine ⟨fin.toFinset,?_⟩
    apply image_injective.mpr fi
    rw [hQ,AffineMap.image_convexHull,Set.Finite.coe_toFinset,image_preimage_eq_of_subset hV',←hV]
  · obtain ⟨x,hx⟩ := hiQ
    have h := cvQ.combo_interior_self_mem_interior hx (hsym x (interior_subset hx))
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa only [smul_neg,add_neg_cancel] using h

end Kalai.Hull
