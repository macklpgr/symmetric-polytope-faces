import Kalai.Diamond
import Kalai.WeightedBound
import Mathlib.Order.Preorder.Finite

/-!
# Weighted bounds for finite point configurations

The counts in this file do not refer to a supplied grading. A face is
a set of indices, and a maximal flag is a strictly increasing chain of
the full length. The last coordinate of the homogeneous lift is one.
-/
noncomputable section
open scoped Classical
open Module
namespace Kalai.Exposed

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] (v : ι → E)

/-- All nonempty exposed index sets, including the full set. -/
def faceCount := Fintype.card {X : Face v // X.val.Nonempty}

/-- Strict face chains with d+2 entries, including the two endpoints. -/
def flagCount (d : ℕ) := Fintype.card {C : Fin (d+2) → Face v // StrictMono C}

section
variable [Fact (∃ f : E →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i))]

theorem faceCount_eq : faceCount v = Fintype.card (Face v) - 1 := by
  have eq (X : Face v) : X.val.Nonempty ↔ ¬ X = ⊥ := by
    rw [← Set.ne_empty_iff_nonempty]
    constructor
    · rintro h rfl
      exact h rfl
    · exact fun h e => h (Subtype.ext e)
  rw [faceCount,Fintype.card_congr (Equiv.subtypeEquivRight eq),
    Fintype.card_subtype_compl,Fintype.card_subtype_eq]

variable [FiniteDimensional ℝ E] {d : ℕ}

theorem flagCount_eq (hr : rank v ⊤ = d+1) :
    flagCount v d = (grading v hr).flags := by
  let g := grading v hr
  have he (C : Fin (d+2) → Face v) :
      StrictMono C ↔ Monotone C ∧ ∀ i, g.rk (C i) = i.val := by
    constructor
    · intro h
      let φ : Fin (d+2) → Fin (d+2) := fun i => ⟨g.rk (C i),Nat.lt_succ_of_le (g.le_rank _)⟩
      have hm : StrictMono φ := fun _ _ e => g.strict (h e)
      exact ⟨h.monotone,fun i => congrArg Fin.val (hm.apply_eq (x := i))⟩
    rintro ⟨h,hk⟩ i j ij
    apply (h ij.le).lt_of_ne
    intro e
    exact ij.ne (Fin.ext ((hk i).symm.trans ((congrArg g.rk e).trans (hk j))))
  exact Fintype.card_congr (Equiv.subtypeEquivRight he)

open Kalai.WCut

theorem sharp_all (hr : rank v ⊤ = d+1) (hd : 0 < d) :
    (flagCount v d / (d.factorial:ℝ))^64 * (factor dataSharp ^ 2)^d ≤
      (faceCount v : ℝ)^224 := by
  rw [faceCount_eq,flagCount_eq v hr]
  exact weighted_sharp_all (grading v hr) hd

theorem weak_all (hr : rank v ⊤ = d+1) (hd : 0 < d) :
    (flagCount v d / (d.factorial:ℝ))^960 * (factor dataWeak ^ 2)^d ≤
      (faceCount v : ℝ)^4032 := by
  rw [faceCount_eq,flagCount_eq v hr]
  exact weighted_weak_all (grading v hr) hd

theorem sharp_faces (hr : rank v ⊤ = d+1) (hd : 0 < d)
    (low : (2:ℝ)^d ≤ flagCount v d / (d.factorial:ℝ)) :
    (2.3053:ℝ)^d ≤ faceCount v := by
  rw [faceCount_eq]
  rw [flagCount_eq v hr] at low
  exact weighted_sharp_faces (grading v hr) hd low

theorem weak_faces (hr : rank v ⊤ = d+1) (hd : 0 < d)
    (low : (Real.pi/2)^d ≤ flagCount v d / (d.factorial:ℝ)) :
    (2.16662:ℝ)^d ≤ faceCount v := by
  rw [faceCount_eq]
  rw [flagCount_eq v hr] at low
  exact weighted_weak_faces (grading v hr) hd low

end

variable (p : ι → E)

/-- Embed affine points as vectors of height one. -/
def lift (i : ι) : E × ℝ := (p i,1)

instance : Fact (∃ f : E × ℝ →ₗ[ℝ] ℝ, ∀ i, 0 < f (lift p i)) :=
  ⟨LinearMap.snd ℝ E ℝ,fun _ => zero_lt_one⟩

omit [Fintype ι] in
theorem isFace_lift (S : Set ι) :
    IsFace (lift p) S ↔ ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ i, f (p i) ≤ b) ∧ ∀ i, i ∈ S ↔ f (p i) = b := by
  constructor
  · rintro ⟨h,hn,he⟩
    refine ⟨-(h.comp (LinearMap.inl ℝ E ℝ)),h (0,1),fun i => ?_,fun i => ?_⟩
    · have eq : lift p i = (p i,0) + (0,1) := by simp [lift]
      change -h (p i,0) ≤ _
      have k := hn i
      rw [eq,map_add] at k
      linarith only [k]
    · have eq : lift p i = (p i,0) + (0,1) := by simp [lift]
      rw [he,eq,map_add]
      change h (p i,0) + h (0,1) = 0 ↔ -h (p i,0) = h (0,1)
      constructor <;> intro k <;> linarith only [k]
  rintro ⟨f,b,hn,he⟩
  refine ⟨b • LinearMap.snd ℝ E ℝ - f.comp (LinearMap.fst ℝ E ℝ),fun i => ?_,fun i => ?_⟩
  · change 0 ≤ b*1 - f (p i)
    rw [mul_one]
    exact sub_nonneg.mpr (hn i)
  · rw [he]
    change f (p i) = b ↔ b*1 - f (p i) = 0
    rw [mul_one,sub_eq_zero,eq_comm]

variable [FiniteDimensional ℝ E]

omit [Fintype ι] in
theorem rank_lift (hp : Submodule.span ℝ (Set.range (lift p)) = ⊤) :
    rank (lift p) ⊤ = finrank ℝ E + 1 := by
  rw [rank,space,top_val,Set.image_univ,hp,finrank_top,finrank_prod,finrank_self]



variable {d : ℕ}
  (hp : Submodule.span ℝ (Set.range (lift p)) = ⊤) (dim : finrank ℝ E = d) (hd : 0 < d)
include hp dim hd
open Kalai.WCut

theorem points_sharp_all :
    (flagCount (lift p) d / (d.factorial:ℝ))^64 * (factor dataSharp ^ 2)^d ≤
      (faceCount (lift p) : ℝ)^224 :=
  sharp_all (lift p) (by rw [rank_lift p hp,dim]) hd

theorem points_weak_all :
    (flagCount (lift p) d / (d.factorial:ℝ))^960 * (factor dataWeak ^ 2)^d ≤
      (faceCount (lift p) : ℝ)^4032 :=
  weak_all (lift p) (by rw [rank_lift p hp,dim]) hd

theorem points_sharp_faces (low : (2:ℝ)^d ≤ flagCount (lift p) d / (d.factorial:ℝ)) :
    (2.3053:ℝ)^d ≤ faceCount (lift p) :=
  sharp_faces (lift p) (by rw [rank_lift p hp,dim]) hd low

theorem points_weak_faces (low : (Real.pi/2)^d ≤ flagCount (lift p) d / (d.factorial:ℝ)) :
    (2.16662:ℝ)^d ≤ faceCount (lift p) :=
  weak_faces (lift p) (by rw [rank_lift p hp,dim]) hd low

end Kalai.Exposed
