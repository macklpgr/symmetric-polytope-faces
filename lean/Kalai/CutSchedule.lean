import Kalai.Branch
import Kalai.CutWeights

/-!
# The two alternating schedules on eight blocks

The fine marking has runs (0,s], (3s,5s], (7s,9s], (11s,13s].
The coarse marking has runs (0,3s], (7s,11s]. Both have 7s marks.
The prefix counts certify every intermediate-rank condition in the
branching step.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading

def schedule (s j : ℕ) : ℕ := if j = 0 then 0 else min ((2*j-1)*s) (14*s)

theorem schedule_mono (s : ℕ) : Monotone (schedule s) := by
  intro i j hij
  by_cases hi : i = 0
  · simp [hi,schedule]
  have hj : j ≠ 0 := by omega
  simp only [schedule,ite_eq_right hi,ite_eq_right hj]
  exact min_le_min (Nat.mul_le_mul_right _ (by omega)) le_rfl

@[simp] theorem schedule_zero (s : ℕ) : schedule s 0 = 0 := by simp [schedule]
@[simp] theorem schedule_one (s : ℕ) : schedule s 1 = s := by simp [schedule]; omega
@[simp] theorem schedule_two (s : ℕ) : schedule s 2 = 3*s := by simp [schedule]
@[simp] theorem schedule_three (s : ℕ) : schedule s 3 = 5*s := by simp [schedule]
@[simp] theorem schedule_four (s : ℕ) : schedule s 4 = 7*s := by simp [schedule]
@[simp] theorem schedule_five (s : ℕ) : schedule s 5 = 9*s := by simp [schedule]
@[simp] theorem schedule_six (s : ℕ) : schedule s 6 = 11*s := by simp [schedule]
@[simp] theorem schedule_seven (s : ℕ) : schedule s 7 = 13*s := by simp [schedule]
@[simp] theorem schedule_eight (s : ℕ) : schedule s 8 = 14*s := by simp [schedule]

theorem schedule_symm (s j : ℕ) (hj : j ≤ 4) :
    schedule s (4+4-j) = 14*s - schedule s j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num <;> omega

variable {r s : ℕ} {c : ℕ → ℕ}

private theorem odd_valid (j : ℕ) (h : j ∈ oddBlocks r c) : 0 < j ∧ j ≤ r := by
  obtain ⟨h₁,k,h₂,_⟩ := mem_filter.mp h
  exact ⟨(Nat.zero_le _).trans_lt h₂,Nat.le_of_lt_succ (mem_range.mp h₁)⟩

private theorem through_zero (r : ℕ) (c : ℕ → ℕ) :
    through (oddBlocks r c) 0 = 0 := by
  unfold through
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
  exact (odd_valid _ h₁).1.not_ge h₂

private theorem through_end (r : ℕ) (c : ℕ → ℕ) :
    through (oddBlocks r c) r = (oddBlocks r c).card := by
  unfold through
  rw [filter_true_of_mem (fun j hj => (odd_valid j hj).2)]

/-- Counting a prefix inside one pair of blocks. -/
private theorem through_pair (hc : Monotone c) (k : ℕ) {j : ℕ}
    (hl : c (2*k+1) ≤ j) (hu : j ≤ c (2*k+2)) (hj : j ≤ r) :
    through (oddBlocks r c) j =
      through (oddBlocks r c) (c (2*k)) + (c (2*k+1) - c (2*k)) := by
  let A := oddBlocks r c
  let S := A.filter (fun t => t ≤ c (2*k))
  let T := Ioc (c (2*k)) (c (2*k+1))
  have eq : A.filter (fun t => t ≤ j) = S ∪ T := by
    ext t
    rw [mem_filter,mem_union]
    constructor
    · rintro ⟨h₁,h₂⟩
      by_cases h : t ≤ c (2*k)
      · exact .inl (mem_filter.mpr ⟨h₁,h⟩)
      have ht := lt_of_not_ge h
      exact .inr (mem_Ioc.mpr ⟨ht,(oddBlocks_iff hc ht (h₂.trans hu) (h₂.trans hj)).mp h₁⟩)
    · rintro (h|h)
      · obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        exact ⟨h₁,h₂.trans ((hc (by omega)).trans hl)⟩
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),k,h₁,h₂⟩,h₂.trans hl⟩
  have disj : Disjoint S T := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_Ioc.mp h₂).1.not_ge (mem_filter.mp h₁).2
  change (A.filter (fun t => t ≤ j)).card = S.card + _
  rw [eq,card_union_of_disjoint disj]
  exact congrArg _ (Nat.card_Ioc _ _)


private theorem pair_end (hc : Monotone c) (k : ℕ) (h : c (2*k+2) ≤ r) :
    through (oddBlocks r c) (c (2*k+2)) =
      through (oddBlocks r c) (c (2*k)) + (c (2*k+1) - c (2*k)) :=
  through_pair hc k (hc (by omega)) le_rfl h

theorem fine_counts (s : ℕ) :
    let A := oddBlocks (14*s) (schedule s)
    A.card = 7*s ∧ through A (3*s) = s ∧ through A (5*s) = 3*s ∧ through A (7*s) = 3*s := by
  have le (j : ℕ) : schedule s j ≤ 14*s := by unfold schedule; split <;> omega
  have p₀ := pair_end (schedule_mono s) 0 (le _)
  have p₁ := pair_end (schedule_mono s) 1 (le _)
  have p₂ := pair_end (schedule_mono s) 2 (le _)
  have p₃ := pair_end (schedule_mono s) 3 (le _)
  have p₄ := through_pair (schedule_mono s) 1 le_rfl
    (schedule_mono s (show 2*1+1 ≤ 2*1+2 by decide)) (le _)
  norm_num [through_zero,through_end] at p₀ p₁ p₂ p₃ p₄
  dsimp
  omega

theorem coarse_counts (s : ℕ) :
    let A := oddBlocks (14*s) (fun j => schedule s (2*j))
    A.card = 7*s ∧ through A (5*s) = 3*s ∧ through A (7*s) = 3*s := by
  let d := fun j => schedule s (2*j)
  have hd : Monotone d := fun _ _ h => schedule_mono s (Nat.mul_le_mul_left _ h)
  have le (j : ℕ) : d j ≤ 14*s := by unfold d schedule; split <;> omega
  have p₀ := pair_end hd 0 (le _)
  have p₁ := pair_end hd 1 (le _)
  have p₂ := through_pair hd 0 (j := 5*s) (by norm_num [d]; omega) (by norm_num [d]; omega)
    (by omega : 5*s ≤ 14*s)
  norm_num [d,through_zero,through_end] at p₀ p₁ p₂
  dsimp
  omega

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] (g : Grading L r)

/-- The fine output pays for blocks two to four. -/
theorem fine {s : ℕ} (_hs : 0 < s) (hr : r = 14*s) :
    g.halfLog (schedule s) 4 - g.halfLog (schedule s) 1 ≤
      g.outLog (oddBlocks r (schedule s)) +
        g.flags * (factLog (schedule s) 4 - factLog (schedule s) 1) := by
  subst r
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fine_counts s
  refine g.branch _ _ _ (schedule_mono s) odd_valid ?_ (by decide) ?_ ?_
  · intro j hj hu
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [schedule_one] at hu; omega),
      0, by simpa using hj, hu⟩
  · rw [schedule_four,h₁]
  · intro j hj h
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl <;>
      norm_num <;> omega

/-- The coarse output pays for blocks three and four. -/
theorem coarse {s : ℕ} (_hs : 0 < s) (hr : r = 14*s) :
    g.halfLog (schedule s) 4 - g.halfLog (schedule s) 2 ≤
      g.outLog (oddBlocks r (fun j => schedule s (2*j))) +
        g.flags * (factLog (schedule s) 4 - factLog (schedule s) 2) := by
  subst r
  obtain ⟨h₁,h₂,h₃⟩ := coarse_counts s
  refine g.branch _ _ _ (schedule_mono s) odd_valid ?_ (by decide) ?_ ?_
  · intro j hj hu
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [schedule_two] at hu; omega),
      0, by simpa using hj, hu⟩
  · rw [schedule_four,h₁]
  · intro j hj h
    rcases (show j = 2 ∨ j = 3 by omega) with rfl|rfl <;> norm_num <;> omega

end Kalai.Grading

