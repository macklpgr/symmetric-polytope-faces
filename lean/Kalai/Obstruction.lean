import Kalai.Moments
import Kalai.SectionFlags
import Kalai.Paths
import Kalai.Tours

/-! The obstruction to a lower bound based solely on flag counts. -/
noncomputable section
open Module Filter
namespace Kalai.Section

/-- The section of the homogeneous moment curve hull by the polynomial map. -/
def cyclicSection (M r J : ℕ) : Set (Space (r+1)) :=
  convexHull ℝ (Moment.point (r+1) '' (Finset.range (2*M) : Set ℕ)) ∩
    (LinearMap.ker (Moment.cut M r J) : Set _)

theorem section_estimates {M r J : ℕ} (hJ : 2 ≤ J) (hjr : J < r)
    (hr : r < 2*M) (hm : M ≤ r-J) (A : Finset (Finset ℕ × Finset ℕ))
    (ha : A.Nonempty) (v : ∀ a ∈ A, Valid M r J a.1 a.2) :
    (∃ V : Finset (Space (r+1)), cyclicSection M r J = convexHull ℝ (V : Set _)) ∧
    finrank ℝ (affineSpan ℝ (cyclicSection M r J)).direction = r-J+1 ∧
    A.card * (r-J).factorial ≤ Nat.card (Hull.ProperFlags (cyclicSection M r J) (r-J+1)) ∧
    Hull.ordinaryCount (cyclicSection M r J) < 4^M := by
  obtain ⟨m,hx,hb⟩ := moments hJ hjr hm
  have e : cyclicSection M r J = m.poly := by
    unfold Model.poly Model.slice Model.hull
    rw [hx,hb]
    rfl
  rw [e]
  obtain ⟨dim,flags⟩ := m.flags hJ hr A ha v
  exact ⟨m.counts.2.2,dim,flags,m.counts.2.1⟩

theorem obstruction :
    ∀ᶠ d : ℕ in atTop, ∃ M r J : ℕ, r-J+1 = d ∧ 2 ≤ J ∧ J < r ∧ r < 2*M ∧
    (∃ V : Finset (Space (r+1)), cyclicSection M r J = convexHull ℝ (V : Set _)) ∧
    finrank ℝ (affineSpan ℝ (cyclicSection M r J)).direction = d ∧
    2^d * d.factorial ≤ Nat.card (Hull.ProperFlags (cyclicSection M r J) d) ∧
    (Hull.ordinaryCount (cyclicSection M r J) : ℝ) < 2.4353^d := by
  filter_upwards [show Abundant from abundant rich] with d h
  obtain ⟨M,r,J,A,rfl,hJ,hjr,hr,hm,ha,hf,hv⟩ := h
  have ne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) ha)
  obtain ⟨poly,dim,flags,count⟩ := section_estimates hJ hjr hr hm A ne hv
  refine ⟨M,r,J,rfl,hJ,hjr,hr,poly,dim,?_,lt_trans (by exact_mod_cast count) hf⟩
  rw [Nat.factorial_succ,← mul_assoc,mul_comm (2 ^ _)]
  exact le_trans (Nat.mul_le_mul_right _ ha) flags

end Kalai.Section
