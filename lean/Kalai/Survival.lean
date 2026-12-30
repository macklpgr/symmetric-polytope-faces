import Kalai.Slice

/-! The marked positions absorb an arbitrary extra vertex with positive
weight. Thus the carrier recovers every chosen index, even for a section
of a lower-dimensional simplex. -/
noncomputable section
open Set Module
namespace Kalai.Section.Model
variable {M r J : ℕ} (m : Model M r J) {S T X Y : Finset ℕ}

/-- Shift a signed solution far enough along the positive relation. -/
private theorem positive (v : Valid M r J S T) (y : Space (J-1)) :
    ∃ u : ↥T → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i • m.B (m.x i) = y := by
  obtain ⟨w,hw,ew⟩ := m.balance v
  have mem : y ∈ Submodule.span ℝ (range fun i : ↥T => m.B (m.x i)) := by
    rw [m.span v]; exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  obtain ⟨b,hb⟩ := (finite_range fun i : ↥T => -c i / w i).bddAbove
  refine ⟨fun i => c i + (b+1)*w i, fun i => ?_,?_⟩
  · have l : -c i / w i ≤ b := hb (mem_range_self i)
    linarith only [(div_le_iff₀ (hw i i.property)).mp l,hw i i.property]
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,hc]
  have h : (∑ i : ↥T, w i • m.B (m.x i)) = 0 := by
    rw [Finset.univ_eq_attach,Finset.sum_attach T (fun i => w i • m.B (m.x i)),ew]
  simp only [h,smul_zero,add_zero]

theorem reaches (hJ : 2 ≤ J) (v : Valid M r J S T)
    (tx : T ⊆ X) {i : ℕ} (hi : i ∈ X) :
    ∃ y ∈ m.hull X, ∃ z ∈ m.slice X, z ∈ openSegment ℝ (m.x i) y := by
  obtain ⟨u,hu,eu⟩ := m.positive v (-m.B (m.x i))
  let a := ∑ j, u j
  have ne : T.Nonempty := Finset.card_pos.mp (by rw [v.sizeT]; omega)
  have : Nonempty ↥T := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have ha : 0 < a := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  let y := Finset.univ.centerMass u (fun j : ↥T => m.x j)
  have hy : y ∈ m.hull X := Finset.centerMass_mem_convexHull _
    (fun j _ => (hu j).le) ha (fun j _ => ⟨j,tx j.property,rfl⟩)
  have ey : m.B y = a⁻¹ • -m.B (m.x i) := by
    unfold y Finset.centerMass
    simp only [map_smul,map_sum,eu,a]
  have h : 0 < 1 + a := by positivity
  have e : 1/(1+a)+a/(1+a) = 1 := by rw [← add_div,div_self h.ne']
  let z := (1/(1+a)) • m.x i + (a/(1+a)) • y
  have seg : z ∈ openSegment ℝ (m.x i) y :=
    ⟨_,_,div_pos one_pos h,div_pos ha h,e,rfl⟩
  refine ⟨y,hy,z,⟨(convex_convexHull ℝ (m.x '' (X : Set ℕ))).openSegment_subset
    (subset_convexHull ℝ _ ⟨i,hi,rfl⟩) hy seg,?_⟩,seg⟩
  change m.B z = 0
  unfold z
  rw [map_add,map_smul,map_smul,ey,smul_smul,
    show a/(1+a)*a⁻¹ = 1/(1+a) by field_simp,smul_neg,add_neg_cancel]

theorem survives (hJ : 2 ≤ J) (v : Valid M r J S T) (tx : T ⊆ X)
    (xr : X ⊆ Finset.range (2*M)) {S' T' : Finset ℕ}
    (v' : Valid M r J S' T') (ys : Y ⊆ S') (h : m.slice X ⊆ m.slice Y) : X ⊆ Y := by
  intro i hi
  obtain ⟨y,hy,z,hz,seg⟩ := m.reaches hJ v tx hi
  obtain ⟨ex,ix⟩ := m.subface v' ys
  have hh : m.hull X ⊆ m.hull (Finset.range (2*M)) :=
    convexHull_mono (image_mono (Finset.coe_subset.mpr xr))
  exact ix i (xr hi) (ex.left_mem_of_mem_openSegment
    (hh (subset_convexHull ℝ _ ⟨i,hi,rfl⟩)) (hh hy) (h hz).1 seg)

theorem slice_ne (hJ : 2 ≤ J) (v : Valid M r J S T) (tx : T ⊆ X) :
    (m.slice X).Nonempty := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by rw [v.sizeT]; omega)
  obtain ⟨_,_,z,hz,_⟩ := m.reaches hJ v tx (tx hi)
  exact ⟨z,hz⟩

theorem proper (hJ : 2 ≤ J) (hr : r < 2*M) (v : Valid M r J S T)
    (xs : X ⊆ S) : m.slice X ⊂ m.poly := by
  refine ⟨(m.slice_extreme v xs).subset,fun h => ?_⟩
  have e := m.survives hJ v (v.sub.trans v.small) (Finset.Subset.refl _) v xs h
  have l := Finset.card_le_card (e.trans xs)
  rw [Finset.card_range,v.sizeS] at l
  omega

/-- All differences lie in ker B and have mass zero. Since the section
contains a point of mass one this inclusion in ker B is strict. -/
theorem dim_le (hJ : 2 ≤ J) (v : Valid M r J S T) :
    finrank ℝ (affineSpan ℝ m.poly).direction ≤ r-J+1 := by
  have full : LinearMap.range m.B = ⊤ := by
    apply top_unique
    rw [← m.span v]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨m.x i,rfl⟩
  have rank := m.B.finrank_range_add_finrank_ker
  rw [full,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at rank
  have mass (x) (hx : x ∈ m.poly) : m.mass x = 1 := by
    have h : m.hull (Finset.range (2*M)) ⊆ {z | m.mass z = 1} := by
      apply convexHull_min _ (convex_hyperplane m.mass.isLinear 1)
      rintro _ ⟨i,hi,rfl⟩
      exact m.norm i hi
    exact h hx.1
  have sub : (affineSpan ℝ m.poly).direction ≤ LinearMap.ker m.B ⊓ LinearMap.ker m.mass := by
    rw [direction_affineSpan,vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨(LinearMap.ker m.B).sub_mem hx.2 hy.2,LinearMap.mem_ker.mpr ?_⟩
    change m.mass (x - y) = 0
    rw [map_sub,mass x hx,mass y hy,sub_self]
  have lt : (affineSpan ℝ m.poly).direction < LinearMap.ker m.B := by
    refine lt_of_le_not_ge (sub.trans inf_le_left) (fun h => ?_)
    obtain ⟨x,hx⟩ := m.slice_ne hJ v (v.sub.trans v.small)
    exact one_ne_zero ((mass x hx).symm.trans (LinearMap.mem_ker.mp (sub (h hx.2)).2))
  have less := Submodule.finrank_lt_finrank_of_lt lt
  have arith (a b c d : ℕ) (ha : 2 ≤ a) (hb : a-1+b=c+1) (hd : d < b) :
      d ≤ c-a+1 := by omega
  exact arith J _ r _ hJ rank less

end Kalai.Section.Model
