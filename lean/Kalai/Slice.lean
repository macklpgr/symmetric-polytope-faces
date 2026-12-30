import Kalai.Carrier
import Kalai.MomentData

/-! A supporting simplex, its subfaces, and their sections. -/
noncomputable section
open Set Module
namespace Kalai.Section

private theorem interpolate {ι E : Type} [AddCommGroup E] [Module ℝ E]
    {p : ι → E} (h : LinearIndependent ℝ p) (z : ι → ℝ) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ i, f (p i) = z i := by
  obtain ⟨f,hf⟩ := ((Basis.span h).constr ℝ z).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := LinearMap.congr_fun hf ((Basis.span h) i)
  rw [Basis.constr_basis] at e
  simpa using e

private theorem supporting {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → E) {X S : Finset ℕ} (xs : X ⊆ S) (f : E →ₗ[ℝ] ℝ)
    (zero : ∀ i ∈ X, f (p i) = 0) (pos : ∀ i ∈ S, i ∉ X → 0 < f (p i)) :
    IsExtreme ℝ (convexHull ℝ (p '' S)) (convexHull ℝ (p '' X)) ∧
    ∀ i ∈ S, p i ∈ convexHull ℝ (p '' X) → i ∈ X := by
  let Q := convexHull ℝ (p '' S)
  let A := {z ∈ Q | f z = 0}
  have nn : Q ⊆ {z | 0 ≤ f z} := by
    apply convexHull_min _ (convex_halfSpace_ge f.isLinear 0)
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : i ∈ X
    · exact (zero i h).ge
    exact (pos i hi h).le
  have ex : IsExtreme ℝ Q A := by
    refine ⟨fun _ h => h.1,?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,_,rfl⟩
    refine ⟨hx,?_⟩
    have e := hz.2
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
    exact le_antisymm (le_of_mul_le_mul_left (by
      rw [mul_zero]
      exact (le_add_of_nonneg_right (mul_nonneg hb.le (nn hy))).trans_eq e) ha) (nn hx)
  have only (i : ℕ) (hi : i ∈ S) (h : p i ∈ A) : i ∈ X := by
    by_contra hn
    exact (pos i hi hn).ne h.2.symm
  have recov : convexHull ℝ (p '' X) = A := by
    let v : ↥S → E := fun i => p i
    have q : Q = convexHull ℝ (range v) := by unfold Q; rw [Set.image_eq_range]; rfl
    have cv : Convex ℝ A := (convex_convexHull _ _).inter (convex_hyperplane f.isLinear 0)
    have eq : p '' X = v '' (v ⁻¹' A) := by
      ext y
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,xs hi⟩,⟨subset_convexHull ℝ _ ⟨i,xs hi,rfl⟩,zero i hi⟩,rfl⟩
      rintro ⟨i,hi,rfl⟩
      exact ⟨i,only i i.property hi,rfl⟩
    rw [eq]
    exact Hull.recover v (q ▸ ex) cv
  rw [recov]
  exact ⟨ex,only⟩

namespace Model
variable {M r J : ℕ} (m : Model M r J) {S T X Y : Finset ℕ}

def hull (X : Finset ℕ) := convexHull ℝ (m.x '' (X : Set ℕ))
def slice (X : Finset ℕ) := m.hull X ∩ (LinearMap.ker m.B : Set _)
def poly := m.slice (Finset.range (2*M))

theorem slice_mono (h : X ⊆ Y) : m.slice X ⊆ m.slice Y :=
  inter_subset_inter_left _ (convexHull_mono (image_mono (Finset.coe_subset.mpr h)))

theorem slice_convex (X : Finset ℕ) : Convex ℝ (m.slice X) :=
  (convex_convexHull _ _).inter (LinearMap.ker m.B).convex

/-- Every subset of a supporting simplex spans a face and can be read
back by testing the original points for membership. -/
theorem subface (v : Valid M r J S T) (xs : X ⊆ S) :
    IsExtreme ℝ (m.hull (Finset.range (2*M))) (m.hull X) ∧
    ∀ i ∈ Finset.range (2*M), m.x i ∈ m.hull X → i ∈ X := by
  obtain ⟨f,hf,hpf⟩ := m.expose v
  obtain ⟨es,is⟩ := supporting m.x v.small f hf hpf
  obtain ⟨g,hg⟩ := interpolate (m.indep v) (fun i => if i.val ∈ X then 0 else 1)
  have gg (i : ℕ) (hi : i ∈ S) : g (m.x i) = if i ∈ X then 0 else 1 := hg ⟨i,hi⟩
  obtain ⟨ex,ix⟩ := supporting m.x xs g
    (fun i hi => by rw [gg i (xs hi),ite_eq_left hi])
    (fun i hi hn => by rw [gg i hi,ite_eq_right hn]; exact zero_lt_one)
  exact ⟨es.trans ex, fun i hi h => ix i (is i hi (ex.subset h)) h⟩

theorem slice_extreme (v : Valid M r J S T) (xs : X ⊆ S) :
    IsExtreme ℝ m.poly (m.slice X) := by
  refine ⟨m.slice_mono (xs.trans v.small), fun _ hx _ hy _ hz w => ?_⟩
  exact ⟨(m.subface v xs).1.left_mem_of_mem_openSegment hx.1 hy.1 hz.1 w,hx.2⟩

theorem counts : Finite (Face m.poly) ∧ Hull.ordinaryCount m.poly < 4^M ∧
    ∃ V : Finset (Space (r+1)), m.poly = convexHull ℝ (V : Set _) := by
  let p : ↥(Finset.range (2*M)) → _ := fun i => m.x i
  have h : m.poly = convexHull ℝ (range p) ∩ (LinearMap.ker m.B : Set _) := by
    unfold poly slice hull
    rw [Set.image_eq_range]
    rfl
  rw [h]
  refine ⟨finite_faces p _,?_,section_polytope p _⟩
  have b := face_bound p (LinearMap.ker m.B)
  simp [pow_mul,show (2:ℕ)^2 = 4 by decide] at b
  exact b
end Model
end Kalai.Section
