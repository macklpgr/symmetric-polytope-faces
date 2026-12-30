import Kalai.TourWords

/-!
# A fixed circulation of one million blocks

The counts below omit one final return to state 1 from each state.
These are integer data. No limiting law for a Markov chain is required.
-/
namespace Kalai.Section.Tour
open Finset

def k : Edge → ℕ :=
  ![11098,167782,38736,11120,167813,53577,53579,38415,
    12468,38403,134586,38684,12530,134575,43315,43315]

def back : State → Edge := ![1,5,9,12]

def m : State → ℕ := ![217616,336972,172989,272419]

def row (s : State) (e : Edge) := if src e = s then k e else 0

def full (s : State) (e : Edge) := row s e + if back s = e then 1 else 0

def total (e : Edge) := full (src e) e

lemma row_total : ∀ s, ∑ e, row s e = m s := by decide +kernel
lemma source_of_pos : ∀ s e, 0 < full s e → src e = s := by decide +kernel
lemma target_back : ∀ s, dst (back s) = 1 := by decide +kernel
lemma balance : ∀ s, ∑ e, full s e =
    ∑ t, ∑ e, if dst e = s then full t e else 0 := by decide +kernel
lemma length_total : ∑ e, total e = 1000000 := by decide +kernel
lemma sum_wt : ∑ e, total e * wt e = 1776326 := by decide +kernel
lemma sum_mark : ∑ e, total e * mark e = 218786 := by decide +kernel

lemma denom_rows : (∏ s, denom (row s)) = denom k := by
  unfold denom
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  rw [prod_eq_single (src e)]
  · simp [row]
  · intro t _ ht
    simp [row, Ne.symm ht]
  · simp

/-- Permute the first `m s` departures and append the reserved return. -/
lemma lists_at (s : State) :
    ∃ A : Finset (List Edge), A.card * denom (row s) = (m s).factorial ∧
      ∀ l ∈ A, (∃ u, l = u ++ [back s]) ∧ ∀ e, l.count e = full s e := by
  obtain ⟨A,hcard,hcount⟩ := words (row s)
  refine ⟨A.image (fun l => l ++ [back s]), ?_, ?_⟩
  · rw [card_image_of_injective _ (by intro a b h; exact List.append_cancel_right h),
      hcard, row_total]
  · intro l hl
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    exact ⟨⟨u,rfl⟩, by intro e; simp [hcount u hu, full, List.count_cons]⟩

private lemma circuit {q : Queues}
    (hq : ∀ s, (∃ u, q s = u ++ [back s]) ∧ ∀ e, (q s).count e = full s e) :
    ∃ l, Walk 1 l 1 ∧ (∀ s, l.filter (fun e => src e == s) = q s) ∧
      l.length = 1000000 ∧ (l.map wt).sum = 1776326 ∧ (l.map mark).sum = 218786 := by
  have g : Good q 1 := by
    constructor
    · intro s e he
      apply source_of_pos
      rw [← (hq s).2]
      exact List.count_pos_iff.mpr he
    · intro s _
      obtain ⟨u,hu⟩ := (hq s).1
      exact ⟨u, back s, hu, target_back s⟩
    · intro s
      rw [list_length, incoming]
      simp_rw [list_arrivals, fun t => (hq t).2, balance]
  obtain ⟨l, hw, hl⟩ := g.read
  have hc : ∀ e, l.count e = total e := by
    intro e
    rw [total, ← (hq (src e)).2, ← hl, List.count_filter (by simp)]
  refine ⟨l,hw,hl,?_,?_,?_⟩
  · simpa only [list_length,hc] using length_total
  · simpa only [list_sum,hc] using sum_wt
  · simpa only [list_sum,hc] using sum_mark

theorem circuits :
    ∃ L : Finset (List Edge), L.card * denom k = ∏ s, (m s).factorial ∧
      ∀ l ∈ L, Walk 1 l 1 ∧ l.length = 1000000 ∧
        (l.map wt).sum = 1776326 ∧ (l.map mark).sum = 218786 := by
  classical
  choose A hc hq using lists_at
  let Q : Finset Queues := Fintype.piFinset A
  choose word hw hrec hs using
    fun q : Q => circuit (fun s => hq s (q.val s) (Fintype.mem_piFinset.mp q.property s))
  have hi : Function.Injective word := by
    intro x y h
    apply Subtype.ext
    funext s
    rw [← hrec x s, ← hrec y s, h]
  refine ⟨Q.attach.image word, ?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_attach, ← denom_rows, Fintype.card_piFinset,
      ← prod_mul_distrib]
    exact prod_congr rfl fun s _ => hc s
  · intro l hl
    obtain ⟨q,_,rfl⟩ := mem_image.mp hl
    exact ⟨hw q, hs q⟩

end Kalai.Section.Tour
