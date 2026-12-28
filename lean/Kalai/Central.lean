import Kalai.SkewFinal
import Kalai.AffineCount
import Funk.MainTheorems

/-!
# A lower bound for all centrally symmetric polytopes

The sharp flag input is a theorem of the imported proof by Kitamura.
The equivalence below changes the packaging of a full flag only.
We then use affine coordinates on the span of the original polytope.
-/

noncomputable section
open Set Module
namespace Kalai.Hull

/-- The same proper faces in each dimension, in the same order. -/
def flagEquiv {d : ℕ} (P : Set (Fin d → ℝ)) : Funk.FullFlag P ≃ ProperFlags P d where
  toFun C := ⟨C.faces,C.chain,fun i =>
    ⟨C.nonempty i,C.proper i,C.convex i,C.extreme i,C.dimension i⟩⟩
  invFun C := {
    faces := C.val
    nonempty := fun i => (C.property.2 i).1
    proper := fun i => (C.property.2 i).2.1
    convex := fun i => (C.property.2 i).2.2.1
    extreme := fun i => (C.property.2 i).2.2.2.1
    dimension := fun i => (C.property.2 i).2.2.2.2
    chain := C.property.1 }
  left_inv _ := rfl
  right_inv _ := rfl

theorem centered_full_flags {d : ℕ} {P : Set (Fin d → ℝ)} (hd : 0 < d)
    (poly : ∃ V : Finset (Fin d → ℝ), P = convexHull ℝ (V : Set _))
    (sym : ∀ x ∈ P, -x ∈ P) (hint : 0 ∈ interior P) :
    2^d * d.factorial ≤ Nat.card (ProperFlags P d) := by
  have h : Funk.IsSymmetricConvexBody P := by
    refine ⟨?_,?_,sym,hint⟩
    · obtain ⟨V,rfl⟩ := poly
      exact V.finite_toSet.isCompact_convexHull ℝ
    · obtain ⟨V,rfl⟩ := poly
      exact convex_convexHull _ _
  rw [← Nat.card_congr (flagEquiv P)]
  exact (Funk.kalai_full_flags d hd P poly h).2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : ℕ}

/-- Strict form in positive affine dimension, including the whole polytope.
No assumptions about the center, ambient dimension, or flag count are needed. -/
theorem central_strict (hd : 0 < d)
    (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
    (hne : P.Nonempty) (sym : ∃ c : E, ∀ x ∈ P, c+c-x ∈ P)
    (dim : finrank ℝ (affineSpan ℝ P).direction = d) :
    (2.40286:ℝ)^d < ordinaryCount P := by
  obtain ⟨c,hc⟩ := sym
  obtain ⟨Q,hQ,hs,hi,he⟩ := centered_coordinates poly hne hc dim
  rw [← he]
  exact skew_sharp_faces hQ ⟨0,hi⟩ (by simp) hd (centered_full_flags hd hQ hs hi)

private theorem dimension_zero_count {Q : Set (Fin 0 → ℝ)} (hi : 0 ∈ interior Q)
    (cv : Convex ℝ Q) : ordinaryCount Q = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro A B
    apply Subtype.ext
    obtain ⟨a,ha⟩ := A.property.1
    obtain ⟨b,hb⟩ := B.property.1
    exact Set.Subset.antisymm (fun x _ => (Subsingleton.elim b x) ▸ hb)
      (fun x _ => (Subsingleton.elim a x) ▸ ha)
  · exact ⟨⟨Q,⟨0,interior_subset hi⟩,cv,IsExtreme.rfl⟩⟩

/-- The face bound in every dimension, with equality for a point. The right
side counts exactly the nonempty convex extreme subsets of the given set. -/
theorem central_faces (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
    (hne : P.Nonempty) (sym : ∃ c : E, ∀ x ∈ P, c+c-x ∈ P)
    (dim : finrank ℝ (affineSpan ℝ P).direction = d) :
    (2.40286:ℝ)^d ≤
      Nat.card {S : Set E // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S} := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · obtain ⟨c,hc⟩ := sym
    obtain ⟨Q,⟨V,hV⟩,_,hi,he⟩ := centered_coordinates poly hne hc dim
    change (2.40286:ℝ)^0 ≤ ordinaryCount P
    rw [← he,dimension_zero_count hi (hV.symm ▸ convex_convexHull ℝ (V : Set (Fin 0 → ℝ)))]
    norm_num
  exact (central_strict hd poly hne sym dim).le

end Kalai.Hull
