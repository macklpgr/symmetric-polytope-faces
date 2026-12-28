import Kalai.Geometric
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exposed subsets of finite convex hulls

The preimage of a geometric exposed face under the generating map
records exactly the generators on that face. It recovers the face by
taking their convex hull. The generators can repeat and may be redundant.
-/

noncomputable section
open scoped Classical
open Set Module
namespace Kalai.Hull

/-- An actual subset of the ambient vector space with Mathlib's
exposed-face predicate. The empty set is allowed at this stage. -/
abbrev Faces {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :=
  {S : Set E // IsExposed ℝ P S}

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E)

theorem recover {S : Set E} (h : IsExtreme ℝ (convexHull ℝ (range p)) S)
    (hc : Convex ℝ S) : convexHull ℝ (p '' (p ⁻¹' S)) = S := by
  let P := convexHull ℝ (range p)
  let T := convexHull ℝ (p '' (p ⁻¹' S))
  have ht : T ⊆ S := convexHull_min (image_preimage_subset p S) hc
  have cv : Convex ℝ P := convex_convexHull _ _
  let U := {x ∈ P | x ∈ S → x ∈ T}
  have cu : Convex ℝ U := by
    refine convex_iff_openSegment_subset.mpr ?_
    intro x hx y hy z hz
    refine ⟨cv.openSegment_subset hx.1 hy.1 hz,fun hs => ?_⟩
    exact (convex_convexHull ℝ _).openSegment_subset
      (hx.2 (h.left_mem_of_mem_openSegment hx.1 hy.1 hs hz))
      (hy.2 (h.right_mem_of_mem_openSegment hx.1 hy.1 hs hz)) hz
  have sub : range p ⊆ U := by
    rintro _ ⟨i,rfl⟩
    exact ⟨subset_convexHull ℝ _ (mem_range_self _), fun hi =>
      subset_convexHull ℝ _ (mem_image_of_mem p (show i ∈ p ⁻¹' S from hi))⟩
  exact ht.antisymm (fun _ hx => (convexHull_min sub cu (h.subset hx)).2 hx)

def indices (S : Faces (convexHull ℝ (range p))) :
    Exposed.Face (Exposed.lift p) := by
  refine ⟨p ⁻¹' S.val,(Exposed.isFace_lift p _).mpr ?_⟩
  rcases S.val.eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact ⟨0,1,by simp,by simp [e]⟩
  obtain ⟨f,hf⟩ := S.property ⟨x,hx⟩
  rw [hf] at hx
  have hi (i : ι) := subset_convexHull ℝ (range p) (mem_range_self i)
  refine ⟨f.toLinearMap,f x,fun i => hx.2 _ (hi i),fun i => ?_⟩
  rw [mem_preimage,hf]
  change (_ ∧ _) ↔ f (p i) = f x
  exact ⟨fun h => le_antisymm (hx.2 _ (hi i)) (h.2 x hx.1),
    fun he => ⟨hi i,fun y hy => (hx.2 y hy).trans_eq he.symm⟩⟩

theorem indices_le {S T : Faces (convexHull ℝ (range p))} :
    indices p S ≤ indices p T ↔ S ≤ T := by
  constructor
  · intro h
    change S.val ⊆ T.val
    rw [← recover p S.property.isExtreme (S.property.convex (convex_convexHull _ _)),
      ← recover p T.property.isExtreme (T.property.convex (convex_convexHull _ _))]
    exact convexHull_mono (image_mono h)
  exact fun h => preimage_mono h

variable [FiniteDimensional ℝ E]

theorem indices_surjective : Function.Surjective (indices p) := by
  intro F
  obtain ⟨f,b,hn,he⟩ := (Exposed.isFace_lift p _).mp F.property
  let P := convexHull ℝ (range p)
  let S := {x ∈ P | f x = b}
  have upper : P ⊆ {x | f x ≤ b} := by
    apply convexHull_min _ (convex_halfSpace_le f.isLinear b)
    rintro _ ⟨i,rfl⟩
    exact hn i
  have face : IsExposed ℝ P S := by
    rintro ⟨z,hz⟩
    refine ⟨f.toContinuousLinearMap,?_⟩
    ext x
    constructor
    · rintro ⟨hx,e⟩
      exact ⟨hx,fun y hy => (show f y ≤ b from upper hy).trans_eq e.symm⟩
    · rintro ⟨hx,hmax⟩
      exact ⟨hx,le_antisymm (upper hx) (hz.2.ge.trans (hmax z hz.1))⟩
  refine ⟨⟨S,face⟩,Subtype.ext ?_⟩
  ext i
  change (p i ∈ P ∧ f (p i) = b) ↔ i ∈ F.val
  rw [he,and_iff_right (subset_convexHull ℝ _ (mem_range_self _))]

def facesEquiv : Faces (convexHull ℝ (range p)) ≃o Exposed.Face (Exposed.lift p) where
  toEquiv := Equiv.ofBijective (indices p) ⟨fun _ _ e =>
    le_antisymm ((indices_le p).mp e.le) ((indices_le p).mp e.ge), indices_surjective p⟩
  map_rel_iff' := indices_le p

/-- Number of nonempty exposed subsets, including the whole polytope. -/
def faceCount (P : Set E) := Nat.card {S : Faces P // S.val.Nonempty}

/-- Number of strictly increasing chains of d+2 exposed subsets. -/
def flagCount (P : Set E) (d : ℕ) := Nat.card {C : Fin (d+2) → Faces P // StrictMono C}

private theorem face_nonempty (S : Faces (convexHull ℝ (range p))) :
    S.val.Nonempty ↔ (facesEquiv p S).val.Nonempty := by
  change S.val.Nonempty ↔ (p ⁻¹' S.val).Nonempty
  constructor
  · intro h
    by_contra hn
    have e := recover p S.property.isExtreme (S.property.convex (convex_convexHull _ _))
    rw [not_nonempty_iff_eq_empty.mp hn,image_empty,convexHull_empty] at e
    exact h.ne_empty e.symm
  rintro ⟨i,hi⟩
  exact ⟨p i,hi⟩

private def chainEquiv (d : ℕ) :
    {C : Fin (d+2) → Faces (convexHull ℝ (range p)) // StrictMono C} ≃
    {C : Fin (d+2) → Exposed.Face (Exposed.lift p) // StrictMono C} where
  toFun C := ⟨facesEquiv p ∘ C.val,(facesEquiv p).strictMono.comp C.property⟩
  invFun D := ⟨(facesEquiv p).symm ∘ D.val,(facesEquiv p).symm.strictMono.comp D.property⟩
  left_inv _ := Subtype.ext (funext fun _ => (facesEquiv p).symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => (facesEquiv p).apply_symm_apply _)

variable [Fintype ι]

theorem faceCount_eq :
    faceCount (convexHull ℝ (range p)) = Exposed.faceCount (Exposed.lift p) := by
  unfold faceCount Exposed.faceCount
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (facesEquiv p).toEquiv (face_nonempty p))

theorem flagCount_eq (d : ℕ) :
    flagCount (convexHull ℝ (range p)) d = Exposed.flagCount (Exposed.lift p) d := by
  unfold flagCount Exposed.flagCount
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (chainEquiv p d)

variable {d : ℕ} {P : Set E}
  (gen : P = convexHull ℝ (range p))
  (hp : Submodule.span ℝ (range (Exposed.lift p)) = ⊤) (dim : finrank ℝ E = d) (hd : 0 < d)
include gen hp dim hd
open Kalai.WCut

theorem sharp_all :
    (flagCount P d / (d.factorial:ℝ))^64 * (factor dataSharp ^ 2)^d ≤
      (faceCount P : ℝ)^224 := by
  rw [gen,flagCount_eq,faceCount_eq]
  exact Exposed.points_sharp_all p hp dim hd

theorem weak_all :
    (flagCount P d / (d.factorial:ℝ))^960 * (factor dataWeak ^ 2)^d ≤
      (faceCount P : ℝ)^4032 := by
  rw [gen,flagCount_eq,faceCount_eq]
  exact Exposed.points_weak_all p hp dim hd

theorem sharp_faces (low : (2:ℝ)^d ≤ flagCount P d / (d.factorial:ℝ)) :
    (2.3053:ℝ)^d ≤ faceCount P := by
  rw [gen,flagCount_eq] at low
  rw [gen,faceCount_eq]
  exact Exposed.points_sharp_faces p hp dim hd low

theorem weak_faces (low : (Real.pi/2)^d ≤ flagCount P d / (d.factorial:ℝ)) :
    (2.16662:ℝ)^d ≤ faceCount P := by
  rw [gen,flagCount_eq] at low
  rw [gen,faceCount_eq]
  exact Exposed.points_weak_faces p hp dim hd low

end Kalai.Hull

open scoped Classical Topology
open Set Module Filter
namespace Kalai.Hull
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S P : Set E}

theorem extreme_affine (h : IsExtreme ℝ P S) (hc : Convex ℝ S)
    (hs : S.Nonempty) {x : E} (hp : x ∈ P) (ha : x ∈ affineSpan ℝ S) : x ∈ S := by
  obtain ⟨_,⟨y,hy,rfl⟩⟩ := (intrinsicInterior_nonempty hc).mpr hs
  let z : ℝ → affineSpan ℝ S := fun t =>
    ⟨t • (y.val - x) + y.val,(affineSpan ℝ S).smul_vsub_vadd_mem t y.property ha y.property⟩
  have hz : Continuous z := by
    exact Continuous.subtype_mk (by fun_prop : Continuous (fun t : ℝ => t • (y.val-x)+y.val)) _
  have ht : Tendsto z (𝓝[>] 0) (𝓝 y) := by
    have e : z 0 = y := Subtype.ext (by simp [z])
    exact e ▸ (hz.continuousAt (x := 0)).continuousWithinAt
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), (z t).val ∈ S :=
    ht.eventually_mem (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨t,hts,ht⟩ := (hh.and self_mem_nhdsWithin).exists
  have pt : 0 < t := ht
  have hm : y.val ∈ openSegment ℝ x (z t).val := by
    refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
    · rw [← add_div,add_comm,div_self (by positivity)]
    change _ + _ • (t • (y.val-x) + y.val) = y.val
    rw [div_eq_inv_mul,div_eq_inv_mul, mul_smul,mul_smul,← smul_add,
      one_smul,show t • x + (t • (y.val-x) + y.val) = (1+t) • y.val by module,
      inv_smul_smul₀ (by positivity)]
  exact h.left_mem_of_mem_openSegment hp (h.subset hts) (show y ∈ (Subtype.val : affineSpan ℝ S → E) ⁻¹' S from interior_subset hy) hm

omit [FiniteDimensional ℝ E] in
private theorem bounded_constant (A : AffineSubspace ℝ E) {f : E →L[ℝ] ℝ} {u : ℝ}
    (h : ∀ a ∈ A, f a < u) {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    f x = f y := by
  by_contra ne
  let t := (u - f y) / (f x - f y)
  have g : f (t • (x-y) + y) < u := h _ (A.smul_vsub_vadd_mem t hx hy hy)
  rw [map_add,map_smul,map_sub,smul_eq_mul] at g
  unfold t at g
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne),sub_add_cancel] at g
  exact (lt_irrefl _ g)


variable [Fintype ι] (p : ι → E)

/-- Every convex extreme subset of a finite hull is exposed. -/
theorem isExposed_of_extreme (h : IsExtreme ℝ (convexHull ℝ (range p)) S)
    (hc : Convex ℝ S) : IsExposed ℝ (convexHull ℝ (range p)) S := by
  rcases S.eq_empty_or_nonempty with e|hs
  · rw [e]; exact isExposed_empty
  let A := affineSpan ℝ S
  let B := range p \ S
  let T := convexHull ℝ B
  let Q := convexHull ℝ (range p)
  have outside : T ⊆ Q \ S := by
    apply convexHull_min _ (h.convex_sdiff (convex_convexHull _ _))
    exact fun _ hx => ⟨subset_convexHull ℝ _ hx.1,hx.2⟩
  have dj : Disjoint (A : Set E) T := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    exact (outside ht).2 (extreme_affine h hc hs (outside ht).1 hx)
  have cb : IsCompact T :=
    Set.Finite.isCompact_convexHull ℝ ((Set.finite_range p).subset sdiff_subset)
  obtain ⟨f,u,v,ha,hu,hb⟩ := geometric_hahn_banach_closed_compact A.convex
    A.isClosed_of_finiteDimensional (convex_convexHull _ _) cb dj
  let F := {x ∈ Q | ∀ y ∈ Q, (-f) y ≤ (-f) x}
  obtain ⟨x,hx⟩ := hs
  have hx' : x ∈ A := subset_affineSpan _ _ hx
  have lt (z) (hz : z ∈ B) : f x < f z :=
    (ha x hx').trans (hu.trans (hb z (subset_convexHull ℝ _ hz)))
  have lower : Q ⊆ {z | f x ≤ f z} := by
    apply convexHull_min _ (convex_halfSpace_ge f.toLinearMap.isLinear _)
    intro z hz
    by_cases h : z ∈ S
    · exact (bounded_constant A ha hx' (subset_affineSpan _ _ h)).le
    exact (lt z ⟨hz,h⟩).le
  have e : S = F := by
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨h.subset hz, fun y hy => ?_⟩
      change -f y ≤ -f z
      apply neg_le_neg
      rw [bounded_constant A ha (subset_affineSpan _ _ hz) hx']
      exact lower hy
    · have face : IsExposed ℝ Q F := fun _ => ⟨-f,rfl⟩
      rw [← recover p face.isExtreme (face.convex (convex_convexHull _ _))]
      apply convexHull_min _ hc
      rintro _ ⟨i,hi,rfl⟩
      by_contra hn
      have le : -f x ≤ -f (p i) := hi.2 x (h.subset hx)
      exact (lt (p i) ⟨mem_range_self i,hn⟩).not_ge (neg_le_neg_iff.mp le)
  exact fun _ => ⟨-f,e⟩

theorem isExposed_iff_extreme : IsExposed ℝ (convexHull ℝ (range p)) S ↔
    IsExtreme ℝ (convexHull ℝ (range p)) S ∧ Convex ℝ S :=
  ⟨fun h => ⟨h.isExtreme,h.convex (convex_convexHull _ _)⟩,
    fun h => isExposed_of_extreme p h.1 h.2⟩


omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem lift_spans (h : affineSpan ℝ (range p) = ⊤) :
    Submodule.span ℝ (range (Exposed.lift p)) = ⊤ := by
  let U := Submodule.span ℝ (range (Exposed.lift p))
  let A : AffineSubspace ℝ E := {
    carrier := {x | (x,1) ∈ U}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      have e := U.add_mem (U.smul_mem c (U.sub_mem
        (show (x,1) ∈ U from hx) (show (y,1) ∈ U from hy))) (show (z,1) ∈ U from hz)
      simpa [Prod.mk_sub_mk,Prod.smul_mk,Prod.mk_add_mk,vsub_eq_sub,vadd_eq_add] using e
  }
  have full : affineSpan ℝ (range p) ≤ A := by
    apply affineSpan_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (mem_range_self i)
  rw [h] at full
  have lifts (x : E) : (x,1) ∈ U := full (AffineSubspace.mem_top ℝ E x)
  apply top_unique
  rintro ⟨x,t⟩ _
  have e := U.add_mem (lifts x) (U.smul_mem (t-1) (lifts 0))
  simpa [Prod.smul_mk,Prod.mk_add_mk] using e

/-- Nonempty convex extreme subsets, with the whole polytope included. -/
def ordinaryCount (P : Set E) :=
  Nat.card {S : Set E // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S}

theorem ordinary_eq :
    ordinaryCount (convexHull ℝ (range p)) = faceCount (convexHull ℝ (range p)) := by
  apply Nat.card_congr
  exact {
    toFun := fun S => ⟨⟨S.val,isExposed_of_extreme p S.property.2.2 S.property.2.1⟩,
      S.property.1⟩
    invFun := fun F => ⟨F.val.val,F.property,F.val.property.convex (convex_convexHull _ _),
      F.val.property.isExtreme⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- A chain of nonempty proper convex extreme subsets, one in each
affine dimension below d. This uses the convention of Kitamura's
full-flag theorem, without importing its proof. -/
def ProperFlags (P : Set E) (d : ℕ) :=
  {C : Fin d → Set E // StrictMono C ∧ ∀ i, (C i).Nonempty ∧ C i ⊂ P ∧
    Convex ℝ (C i) ∧ IsExtreme ℝ P (C i) ∧
    finrank ℝ (affineSpan ℝ (C i)).direction = i.val}

variable {d : ℕ}

private def extend (C : ProperFlags (convexHull ℝ (range p)) d)
    (j : Fin (d+2)) : Faces (convexHull ℝ (range p)) :=
  if hj : j.val = 0 then ⟨∅,isExposed_empty⟩ else
  if h : j.val ≤ d then
    let i : Fin d := ⟨j.val-1,by omega⟩
    ⟨C.val i,isExposed_of_extreme p (C.property.2 i).2.2.2.1 (C.property.2 i).2.2.1⟩
  else ⟨_,IsExposed.refl _⟩

private theorem extend_mono (hn : (convexHull ℝ (range p)).Nonempty)
    (C : ProperFlags (convexHull ℝ (range p)) d) : StrictMono (extend p C) := by
  intro j k h
  have hjk : j.val < k.val := h
  unfold extend
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals try omega
  all_goals first
    | exact empty_ssubset.mpr hn
    | exact empty_ssubset.mpr (C.property.2 ⟨k.val-1,by omega⟩).1
    | exact (C.property.2 ⟨j.val-1,by omega⟩).2.1
    | exact C.property.1 (show (⟨j.val-1,by omega⟩ : Fin d) < ⟨k.val-1,by omega⟩ by
        apply Fin.mk_lt_mk.mpr; omega)

private theorem extend_at (C : ProperFlags (convexHull ℝ (range p)) d) (i : Fin d) :
    (extend p C ⟨i.val+1,by omega⟩).val = C.val i := by
  simp [extend,show i.val+1 ≤ d from i.isLt]

theorem proper_le_flags (hn : (convexHull ℝ (range p)).Nonempty) (d : ℕ) :
    Nat.card (ProperFlags (convexHull ℝ (range p)) d) ≤
      flagCount (convexHull ℝ (range p)) d := by
  let := Finite.of_equiv _ (chainEquiv p d).symm
  apply Nat.card_le_card_of_injective (fun C => ⟨extend p C,extend_mono p hn C⟩)
  intro C D h
  apply Subtype.ext
  funext i
  rw [← extend_at p C i,← extend_at p D i]
  exact congrArg (fun F : {C : Fin (d+2) → Faces (convexHull ℝ (range p)) // StrictMono C} =>
    (F.val ⟨i.val+1,by omega⟩).val) h


/-- The affine dimension increases strictly once a chain leaves the empty face. -/
private theorem face_dim_lt {A B P : Set E} (hA : IsExposed ℝ P A) (hc : Convex ℝ P)
    (hB : B ⊆ P) (ha : A.Nonempty) (hab : A ⊂ B) :
    finrank ℝ (affineSpan ℝ A).direction < finrank ℝ (affineSpan ℝ B).direction := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine AffineSubspace.direction_lt_of_nonempty ?_ (ha.affineSpan ℝ)
  refine (affineSpan_mono ℝ hab.1).lt_of_ne (fun he => hab.2 ?_)
  intro x hx
  exact extreme_affine hA.isExtreme (hA.convex hc) ha (hB hx)
    (he.symm ▸ subset_affineSpan ℝ B hx)

theorem proper_eq_flags (hn : (convexHull ℝ (range p)).Nonempty) (dim : finrank ℝ E = d) :
    Nat.card (ProperFlags (convexHull ℝ (range p)) d) =
      flagCount (convexHull ℝ (range p)) d := by
  let P := convexHull ℝ (range p)
  let ext : ProperFlags P d → {C : Fin (d+2) → Faces P // StrictMono C} :=
    fun C => ⟨extend p C,extend_mono p hn C⟩
  apply Nat.card_congr (Equiv.ofBijective ext ?_)
  constructor
  · intro C D h
    apply Subtype.ext
    funext i
    rw [← extend_at p C i,← extend_at p D i]
    exact congrArg (fun F : {C : Fin (d+2) → Faces P // StrictMono C} =>
      (F.val ⟨i.val+1,by omega⟩).val) h
  intro C
  have cp : Convex ℝ P := convex_convexHull _ _
  let Y (i : Fin (d+1)) := C.val i.succ
  have hy (i : Fin (d+1)) : (Y i).val.Nonempty := by
    obtain ⟨x,hx,_⟩ := nonempty_of_ssubset (show (C.val 0).val ⊂ (Y i).val from
      C.property (Fin.succ_pos i))
    exact ⟨x,hx⟩
  let φ : Fin (d+1) → Fin (d+1) := fun i =>
    ⟨finrank ℝ (affineSpan ℝ (Y i).val).direction,
      Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq dim)⟩
  have hm : StrictMono φ := by
    intro i j h
    exact face_dim_lt (Y i).property cp (Y j).property.subset (hy i)
      (C.property (Fin.succ_lt_succ_iff.mpr h))
  have he (i : Fin (d+1)) : finrank ℝ (affineSpan ℝ (Y i).val).direction = i.val :=
    congrArg Fin.val (hm.apply_eq (x := i))
  have bot : (C.val 0).val = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hl := face_dim_lt (C.val 0).property cp (Y 0).property.subset ⟨x,hx⟩
      (C.property (Fin.succ_pos 0))
    rw [he] at hl
    exact Nat.not_lt_zero _ hl
  have top : (Y (Fin.last d)).val = P := by
    refine ((Y (Fin.last d)).property.subset).eq_of_not_ssubset ?_
    intro hl
    have u := face_dim_lt (Y (Fin.last d)).property cp (Subset.refl P) (hy _) hl
    rw [he,Fin.val_last] at u
    exact (not_lt_of_ge ((Submodule.finrank_le _).trans_eq dim)) u
  let B : ProperFlags P d := ⟨fun i => (Y i.castSucc).val,
    (fun i j h => C.property (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h))),
    fun i => ⟨hy _,by
      exact (show (Y i.castSucc).val < (Y (Fin.last d)).val from
        C.property (Fin.succ_lt_succ_iff.mpr i.castSucc_lt_last)).trans_eq top,
      (Y i.castSucc).property.convex cp,(Y i.castSucc).property.isExtreme,he _⟩⟩
  refine ⟨B,Subtype.ext ?_⟩
  funext j
  apply Subtype.ext
  change (extend p B j).val = (C.val j).val
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [extend,bot]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa [extend, P, Y] using top.symm
  exact extend_at p B k


section
open Kalai.WCut

variable (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
  (hint : (interior P).Nonempty) (dim : finrank ℝ E = d) (hd : 0 < d)
include poly hint

theorem hull_data :
    ∃ (α : Type) (_ : Fintype α) (v : α → E),
      P = convexHull ℝ (range v) ∧ Submodule.span ℝ (range (Exposed.lift v)) = ⊤ ∧
      (convexHull ℝ (range v)).Nonempty := by
  obtain ⟨V,hV⟩ := poly
  let v := fun i : V => i.val
  have e : range v = V := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [← e] at hV
  rw [hV] at hint
  have sp := (convex_convexHull ℝ (range v)).interior_nonempty_iff_affineSpan_eq_top.mp hint
  rw [affineSpan_convexHull] at sp
  exact ⟨V,inferInstance,v,hV,lift_spans v sp,hint.mono interior_subset⟩

include dim in
/-- Simultaneous exact realization of both ordinary counts by a finite grading. -/
theorem ordinary_grading :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Fintype L)
      (g : Grading L (d+1)),
      ordinaryCount P = Fintype.card L - 1 ∧ Nat.card (ProperFlags P d) = g.flags := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  have hr : Exposed.rank (Exposed.lift v) ⊤ = d+1 := by rw [Exposed.rank_lift v hv,dim]
  refine ⟨Exposed.Face (Exposed.lift v),inferInstance,inferInstance,inferInstance,
    Exposed.grading _ hr,?_,?_⟩
  · rw [ordinary_eq v,faceCount_eq,Exposed.faceCount_eq]
  · rw [proper_eq_flags v hn dim,flagCount_eq,Exposed.flagCount_eq _ hr]

include dim hd

/-- Unconditional flag-to-face inequality, using actual convex subsets of P. -/
theorem ordinary_sharp_all :
    (Nat.card (ProperFlags P d) / (d.factorial:ℝ))^64 * (factor dataSharp ^ 2)^d ≤
      (ordinaryCount P : ℝ)^224 := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  rw [ordinary_eq v]
  refine le_trans ?_ (sharp_all v rfl hv dim hd)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (proper_le_flags v hn d)) (by positivity)) _)
      (by positivity)

/-- Second flag-to-face inequality, optimized at the weaker flag input. -/
theorem ordinary_weak_all :
    (Nat.card (ProperFlags P d) / (d.factorial:ℝ))^960 * (factor dataWeak ^ 2)^d ≤
      (ordinaryCount P : ℝ)^4032 := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  rw [ordinary_eq v]
  refine le_trans ?_ (weak_all v rfl hv dim hd)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (proper_le_flags v hn d)) (by positivity)) _)
      (by positivity)

/-- The only quantitative input on P is the sharp full flag lower bound. -/
theorem ordinary_sharp_faces
    (low : 2^d * d.factorial ≤ Nat.card (ProperFlags P d)) :
    (2.3053:ℝ)^d ≤ ordinaryCount P := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  rw [ordinary_eq v]
  apply sharp_faces v rfl hv dim hd
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast low.trans (proper_le_flags v hn d)

theorem ordinary_weak_faces
    (low : (Real.pi/2)^d * d.factorial ≤ (Nat.card (ProperFlags P d) : ℝ)) :
    (2.16662:ℝ)^d ≤ ordinaryCount P := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  rw [ordinary_eq v]
  apply weak_faces v rfl hv dim hd
  rw [le_div_iff₀ (by positivity)]
  exact low.trans (Nat.cast_le.mpr (proper_le_flags v hn d))

end
end Kalai.Hull
