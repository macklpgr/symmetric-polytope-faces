import Kalai.Hull
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Faces of a linear section

The carrier of a convex set F inside Q consists of all points of Q which
can occur with positive weight in a segment through F. It is the least
face containing F. For a face of a section, cutting its carrier back by
the same subspace recovers the face. This also proves polytopality of
the section, without an assumption that it meets the interior.
-/

noncomputable section
open Set Module
namespace Kalai.Section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q F G : Set E} {K : Submodule ℝ E}

def carrier (Q F : Set E) : Set E :=
  {x ∈ Q | ∃ y ∈ Q, ∃ z ∈ F, z ∈ openSegment ℝ x y}

theorem subset_carrier (h : F ⊆ Q) : F ⊆ carrier Q F :=
  fun x hx => ⟨h hx, x, h hx, x, hx, by simp⟩

theorem carrier_min (h : F ⊆ G) (e : IsExtreme ℝ Q G) : carrier Q F ⊆ G := by
  rintro x ⟨hx,y,hy,z,hz,w⟩
  exact e.left_mem_of_mem_openSegment hx hy (h hz) w

private theorem combine (cq : Convex ℝ Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ w ∈ Q, (a+b) • w = a • x + b • y := by
  have hp := add_pos ha hb
  refine ⟨_,cq hx hy (div_nonneg ha.le hp.le) (div_nonneg hb.le hp.le)
    (by rw [← add_div,div_self hp.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

theorem carrier_extreme (cq : Convex ℝ Q) : IsExtreme ℝ Q (carrier Q F) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro x hx y hy _ ⟨_,v,hv,z,hz,a,b,ha,hb,hab,he⟩ ⟨s,t,hs,ht,hst,rfl⟩
  obtain ⟨u,hu,h⟩ := combine cq hy hv (mul_pos ha ht) hb
  refine ⟨hx,u,hu,z,hz,a*s,a*t+b,mul_pos ha hs,add_pos (mul_pos ha ht) hb,
    by rw [← add_assoc,← mul_add,hst,mul_one,hab],?_⟩
  rw [h,← add_assoc,mul_smul,mul_smul,← smul_add,he]

private theorem reduce_weight (cq : Convex ℝ Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (ht : 0 < t) (hst : s+t=1) :
    ∃ w ∈ Q, a • x + b • y = (a*s) • x + (1-a*s) • w := by
  obtain ⟨w,hw,h⟩ := combine cq hx hy (mul_pos ha ht) hb
  refine ⟨w,hw,?_⟩
  rw [show 1-a*s=a*t+b by nlinarith, h,← add_assoc,← add_smul,← mul_add,hst,mul_one]

theorem carrier_convex (cq : Convex ℝ Q) (cf : Convex ℝ F) :
    Convex ℝ (carrier Q F) := by
  rintro x ⟨hx,y,hy,_,hf,a,b,ha,hb,hab,rfl⟩ x' ⟨hx',y',hy',_,hf',s,t,hs,ht,hst,rfl⟩
    c d hc hd hcd
  obtain ⟨w,hw,e⟩ := reduce_weight cq hx hy ha hb hab ht hst
  obtain ⟨v,hv,e'⟩ := reduce_weight cq hx' hy' hs ht hst hb hab
  rw [mul_comm s a] at e'
  refine ⟨cq hx hx' hc hd hcd,_,cq hw hv hc hd hcd,_,cf hf hf' hc hd hcd,
    a*s,1-a*s,mul_pos ha hs,by nlinarith,by ring,?_⟩
  rw [e,e']
  module

theorem recover_section (e : IsExtreme ℝ (Q ∩ K) F) :
    carrier Q F ∩ (K : Set E) = F := by
  apply Subset.antisymm
  · rintro x ⟨⟨hx,y,hy,z,hz,w⟩,hk⟩
    refine e.left_mem_of_mem_openSegment ⟨hx,hk⟩ ⟨hy,?_⟩ hz w
    obtain ⟨a,b,_,hb,_,rfl⟩ := w
    have h := K.sub_mem (e.subset hz).2 (K.smul_mem a hk)
    rw [add_sub_cancel_left] at h
    change y ∈ K
    simpa only [inv_smul_smul₀ hb.ne'] using K.smul_mem b⁻¹ h
  exact fun _ h => ⟨subset_carrier (e.subset.trans inter_subset_left) h,(e.subset h).2⟩

abbrev Face (P : Set E) := {F : Set E // F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ P F}

variable [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] (p : ι → E) (U : Submodule ℝ E)

local notation "H" => convexHull ℝ (range p)
local notation "D" => (Set.inter H (U : Set E))

/-- A nonempty face is determined by the generators in its carrier. -/
private def code (F : Face D) : {s : Set ι // s.Nonempty} := by
  let A := carrier H F.val
  have h : convexHull ℝ (p '' (p ⁻¹' A)) = A :=
    Hull.recover p (carrier_extreme (convex_convexHull _ _))
      (carrier_convex (convex_convexHull _ _) F.property.2.1)
  refine ⟨p ⁻¹' A,?_⟩
  by_contra hf
  rw [not_nonempty_iff_eq_empty.mp hf, image_empty, convexHull_empty] at h
  have hn : A.Nonempty := F.property.1.mono
    (subset_carrier (F.property.2.2.subset.trans inter_subset_left))
  exact hn.ne_empty h.symm

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem code_inj : Function.Injective (code p U) := by
  intro F G h
  have e : p ⁻¹' carrier H F.val = p ⁻¹' carrier H G.val := congrArg Subtype.val h
  have c : carrier H F.val = carrier H G.val := by
    rw [← Hull.recover p (carrier_extreme (convex_convexHull _ _))
      (carrier_convex (convex_convexHull _ _) F.property.2.1), e]
    exact Hull.recover p (carrier_extreme (convex_convexHull _ _))
      (carrier_convex (convex_convexHull _ _) G.property.2.1)
  apply Subtype.ext
  rw [← recover_section F.property.2.2, c, recover_section G.property.2.2]

omit [FiniteDimensional ℝ E] in
theorem finite_faces : Finite (Face D) := Finite.of_injective _ (code_inj p U)

omit [FiniteDimensional ℝ E] in
theorem face_bound : Hull.ordinaryCount D < 2 ^ Fintype.card ι := by
  classical
  have h := Nat.card_le_card_of_injective _ (code_inj p U)
  have l : Nat.card {s : Set ι // s.Nonempty} < Nat.card (Set ι) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    rintro hs
    obtain ⟨⟨s,hs⟩,e⟩ := hs ∅
    exact hs.ne_empty e
  simpa [Nat.card_eq_fintype_card,Hull.ordinaryCount,Face] using h.trans_lt l

theorem section_polytope : ∃ V : Finset E, D = convexHull ℝ (V : Set E) := by
  have := finite_faces p U
  let g : (D).extremePoints ℝ → Face D := fun x => ⟨{x.val},singleton_nonempty _,
    convex_singleton _,isExtreme_singleton.mpr x.property⟩
  have hf : ((D).extremePoints ℝ).Finite := by
    apply finite_coe_iff.mp
    apply Finite.of_injective g
    intro x y e
    exact Subtype.ext (singleton_injective (congrArg Subtype.val e))
  have hc : IsCompact D := ((finite_range p).isCompact_convexHull ℝ).inter_right
    U.isClosed_of_finiteDimensional
  refine ⟨hf.toFinset,?_⟩
  rw [hf.coe_toFinset,← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact (closure_convexHull_extremePoints hc ((convex_convexHull _ _).inter U.convex)).symm

end Kalai.Section
