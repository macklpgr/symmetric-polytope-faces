import Kalai.RealHull
import Kalai.Central
import Kalai.CentralFine
import Kalai.Obstruction

/-!
# The theorems of the paper, stated with Mathlib notions only

A polytope is the convex hull of a finite set. Its faces are its convex
extreme subsets. The empty face is not counted, the polytope itself is.
A complete flag is given by its members of dimension 0, …, d - 1.
-/

open Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The number of nonempty faces, including the whole set. -/
noncomputable def faceNumber (P : Set E) : ℕ :=
  Nat.card {F : Set E // F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ P F}

/-- The number of complete flags of a polytope of dimension `d`. -/
noncomputable def flagNumber (P : Set E) (d : ℕ) : ℕ :=
  Nat.card {C : Fin d → Set E // StrictMono C ∧ ∀ i, (C i).Nonempty ∧ C i ⊂ P ∧
    Convex ℝ (C i) ∧ IsExtreme ℝ P (C i) ∧
    finrank ℝ (affineSpan ℝ (C i)).direction = i.val}

/-- Every centrally symmetric polytope of dimension `d ≥ 1` has more than
`2.40286 ^ d` nonempty faces. The polytope may lie in a space of larger dimension
and `c` is its center of symmetry. -/
theorem symmetric_polytope_faces {d : ℕ} (hd : 0 < d) (V : Finset E)
    (dim : finrank ℝ (affineSpan ℝ (V : Set E)).direction = d) (c : E)
    (sym : ∀ x ∈ convexHull ℝ (V : Set E), c + c - x ∈ convexHull ℝ (V : Set E)) :
    (2.40286 : ℝ) ^ d < faceNumber (convexHull ℝ (V : Set E)) := by
  have ne : (V : Set E).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, AffineSubspace.span_empty,
      AffineSubspace.direction_bot, finrank_bot] at dim
    omega
  exact Kalai.Hull.central_strict hd ⟨V, rfl⟩ (ne.convexHull) ⟨c, sym⟩
    (by rw [affineSpan_convexHull]; exact dim)

/-- The same with a certificate of 296 steps instead of eight. -/
theorem symmetric_polytope_faces_fine {d : ℕ} (hd : 0 < d) (V : Finset E)
    (dim : finrank ℝ (affineSpan ℝ (V : Set E)).direction = d) (c : E)
    (sym : ∀ x ∈ convexHull ℝ (V : Set E), c + c - x ∈ convexHull ℝ (V : Set E)) :
    (2.4028988 : ℝ) ^ d < faceNumber (convexHull ℝ (V : Set E)) := by
  have ne : (V : Set E).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, AffineSubspace.span_empty,
      AffineSubspace.direction_bot, finrank_bot] at dim
    omega
  exact Kalai.Hull.central_strict_fine hd ⟨V, rfl⟩ (ne.convexHull) ⟨c, sym⟩
    (by rw [affineSpan_convexHull]; exact dim)

section
variable [FiniteDimensional ℝ E] {d : ℕ} (hd : 0 < d) (dim : finrank ℝ E = d)
  (V : Finset E) (full : (interior (convexHull ℝ (V : Set E))).Nonempty)
include hd dim full

/-- For every polytope of dimension `d`, without symmetry: if it has at least
`2 ^ d * d!` complete flags, it has more than `2.40286 ^ d` nonempty faces. -/
theorem faces_of_many_flags
    (flags : 2 ^ d * d.factorial ≤ flagNumber (convexHull ℝ (V : Set E)) d) :
    (2.40286 : ℝ) ^ d < faceNumber (convexHull ℝ (V : Set E)) :=
  Kalai.Hull.skew_sharp_faces ⟨V, rfl⟩ full dim hd flags

/-- The same with a certificate of 296 steps instead of eight. -/
theorem faces_of_many_flags_fine
    (flags : 2 ^ d * d.factorial ≤ flagNumber (convexHull ℝ (V : Set E)) d) :
    (2.4028988 : ℝ) ^ d < faceNumber (convexHull ℝ (V : Set E)) :=
  Kalai.Hull.skew_sharp_fine ⟨V, rfl⟩ full dim hd flags

/-- The same with at least `(π / 2) ^ d * d!` complete flags. -/
theorem faces_of_flags
    (flags : (Real.pi / 2) ^ d * d.factorial ≤
      (flagNumber (convexHull ℝ (V : Set E)) d : ℝ)) :
    (2.213056 : ℝ) ^ d < faceNumber (convexHull ℝ (V : Set E)) :=
  Kalai.Hull.skew_weak_faces ⟨V, rfl⟩ full dim hd flags

/-- The power inequality, for every real `p ≥ 2` and without symmetry. -/
theorem flags_power (p : ℝ) (hp : 2 ≤ p) :
    (flagNumber (convexHull ℝ (V : Set E)) d / d.factorial : ℝ) * (2 ^ p - 2) ^ d ≤
      (faceNumber (convexHull ℝ (V : Set E)) : ℝ) ^ p :=
  Kalai.Hull.flag_real ⟨V, rfl⟩ full dim hd p hp
end

/-- In every sufficiently large dimension a polytope has at least the
flag count of the cube but fewer than 2.4353 ^ d nonempty faces.
No symmetry is asserted. See Kalai.Section.obstruction for the section. -/
theorem flag_count_obstruction :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ (n : ℕ) (V : Finset (Fin n → ℝ)),
      finrank ℝ (affineSpan ℝ (V : Set (Fin n → ℝ))).direction = d ∧
      2^d * d.factorial ≤ flagNumber (convexHull ℝ (V : Set (Fin n → ℝ))) d ∧
      (faceNumber (convexHull ℝ (V : Set (Fin n → ℝ))) : ℝ) < 2.4353^d := by
  obtain ⟨d₀,h⟩ := Filter.eventually_atTop.1 Kalai.Section.obstruction
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨M,r,J,_,_,_,_,⟨V,e⟩,dim,flags,count⟩ := h d hd
  rw [e,affineSpan_convexHull] at dim
  rw [e] at flags count
  exact ⟨r+1,V,dim,flags,count⟩
