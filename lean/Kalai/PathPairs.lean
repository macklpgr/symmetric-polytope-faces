import Kalai.Routes

/-!
# Reading a walk as two sets of positions

Each edge determines which of the two positions are selected and which are
marked. The incoming state and these two subsets determine the edge. The
first state bit records the parity of the selected prefix. The second bit
records whether we may mark a position of this block.
-/

namespace Kalai.Section
open Finset

private def sel : Edge → Finset ℕ :=
  ![∅,{0,1},{1},∅,{0,1},{0,1},{0,1},{1},{1},{0},{0,1},{0},{0},{0,1},{0,1},{0,1}]

private def tag : Edge → Finset ℕ :=
  ![∅,∅,∅,∅,∅,{0},{1},∅,{1},∅,∅,∅,{0},∅,{0},{1}]

private def p (s : State) := s.val / 2
private def j (s : State) := s.val % 2

private theorem local_data : ∀ e : Edge,
    sel e ⊆ range 2 ∧ tag e ⊆ sel e ∧ (sel e).card = wt e ∧ (tag e).card = mark e ∧
    (p (src e) + (sel e).card) % 2 = p (dst e) ∧
    j (src e) + j (dst e) = 1 + (tag e).card := by
  decide +kernel

private theorem local_even : ∀ (e : Edge) (i : Fin 2), i.val ∉ sel e →
    (p (src e) + ((sel e).filter (· < i.val)).card) % 2 = 0 := by
  decide +kernel

private theorem local_alt : ∀ (e : Edge) (i : Fin 2), i.val ∈ tag e →
    (j (src e) + ((tag e).filter (· < i.val)).card + i.val / 2) % 2 = 1 := by
  decide +kernel

private theorem local_inj : ∀ e f : Edge,
    src e = src f → sel e = sel f → tag e = tag f → e = f := by
  decide +kernel

private def collect (g : Edge → Finset ℕ) : List Edge → Finset ℕ
  | [] => ∅
  | e :: l => g e ∪ (collect g l).image (· + 2)

private theorem disjoint_block {A : Finset ℕ} (h : A ⊆ range 2) (B : Finset ℕ) :
    Disjoint A (B.image (· + 2)) := by
  refine disjoint_left.mpr ?_
  intro i hi hi'
  have := mem_range.mp (h hi)
  obtain ⟨x, _, rfl⟩ := mem_image.mp hi'
  omega

private theorem collect_card {g : Edge → Finset ℕ} {a : Edge → ℕ}
    (hs : ∀ e, g e ⊆ range 2) (hc : ∀ e, (g e).card = a e) (l : List Edge) :
    (collect g l).card = (l.map a).sum := by
  induction l with
  | nil => simp [collect]
  | cons e l ih =>
    rw [collect, card_union_of_disjoint (disjoint_block (hs e) _),
      card_image_of_injective _ (by intro i k h; exact Nat.add_right_cancel h), hc, ih]
    simp

private theorem collect_small (l : List Edge) : collect sel l ⊆ range (2*l.length) := by
  induction l with
  | nil => simp [collect]
  | cons e l ih =>
    intro i hi
    rw [mem_range, List.length_cons]
    rw [collect, mem_union] at hi
    rcases hi with h | h
    · have := mem_range.mp ((local_data e).1 h)
      omega
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    have := mem_range.mp (ih hx)
    omega

private theorem collect_sub (l : List Edge) : collect tag l ⊆ collect sel l := by
  induction l with
  | nil => simp [collect]
  | cons e l ih =>
    rw [collect, collect]
    exact union_subset_union (local_data e).2.1 (image_mono _ ih)

private theorem collect_head {g : Edge → Finset ℕ} {e : Edge} {l : List Edge}
    {i : ℕ} (hi : i < 2) : i ∈ collect g (e :: l) ↔ i ∈ g e := by
  rw [collect, mem_union, mem_image]
  exact or_iff_left (by rintro ⟨x, _, h⟩; omega)

private theorem collect_tail {g : Edge → Finset ℕ} {e : Edge} (h : g e ⊆ range 2)
    (l : List Edge) (i : ℕ) : i+2 ∈ collect g (e :: l) ↔ i ∈ collect g l := by
  have h' : i+2 ∉ g e := by
    intro hi
    have := mem_range.mp (h hi)
    omega
  simp [collect, h']

private theorem prefix_head {g : Edge → Finset ℕ} {e : Edge} {l : List Edge}
    {i : ℕ} (hi : i < 2) :
    (collect g (e :: l)).filter (· < i) = (g e).filter (· < i) := by
  ext x
  rw [mem_filter, mem_filter]
  by_cases hx : x < i
  · rw [collect_head (hx.trans hi)]
  simp [hx]

private theorem prefix_tail {g : Edge → Finset ℕ} {e : Edge} (h : g e ⊆ range 2)
    (l : List Edge) (i : ℕ) :
    ((collect g (e :: l)).filter (· < i+2)).card =
      (g e).card + ((collect g l).filter (· < i)).card := by
  have h' : (g e).filter (· < i+2) = g e := by
    refine filter_eq_self.mpr ?_
    intro x hx
    have := mem_range.mp (h hx)
    omega
  rw [collect, filter_union, h', filter_image, card_union_of_disjoint (disjoint_block h _),
      card_image_of_injective _ (by intro x y he; exact Nat.add_right_cancel he)]
  simp

private theorem sel_even {s : State} {l : List Edge} (w : Walk s l 1) :
    ∀ i : ℕ, i ∉ collect sel l → (p s + ((collect sel l).filter (· < i)).card) % 2 = 0 := by
  induction l generalizing s with
  | nil =>
    rw [Walk] at w
    subst s
    simp [collect, p]
  | cons e l ih =>
    rw [Walk] at w
    obtain ⟨rfl, w⟩ := w
    intro i hi
    by_cases h : i < 2
    · rw [prefix_head h]
      exact local_even e ⟨i, h⟩ (mt (collect_head h).mpr hi)
    obtain ⟨x, rfl⟩ : ∃ x, i = x + 2 := ⟨i-2, by omega⟩
    rw [prefix_tail (local_data e).1]
    have ht := ih w x (mt (collect_tail (local_data e).1 l x).mpr hi)
    have hp := (local_data e).2.2.2.2.1
    omega

private theorem tag_alt {s : State} {l : List Edge} (w : Walk s l 1) :
    ∀ i ∈ collect tag l, (j s + ((collect tag l).filter (· < i)).card + i/2) % 2 = 1 := by
  induction l generalizing s with
  | nil => simp [collect]
  | cons e l ih =>
    rw [Walk] at w
    obtain ⟨rfl, w⟩ := w
    intro i hi
    by_cases h : i < 2
    · rw [prefix_head h]
      exact local_alt e ⟨i, h⟩ ((collect_head h).mp hi)
    obtain ⟨x, rfl⟩ : ∃ x, i = x + 2 := ⟨i-2, by omega⟩
    have hs := (local_data e).2.1.trans (local_data e).1
    rw [prefix_tail hs]
    have ht := ih w x ((collect_tail hs l x).mp hi)
    have hj := (local_data e).2.2.2.2.2
    omega

private theorem uncons {g : Edge → Finset ℕ} (hs : ∀ e, g e ⊆ range 2)
    {e f : Edge} {l k : List Edge} (h : collect g (e :: l) = collect g (f :: k)) :
    g e = g f ∧ collect g l = collect g k := by
  constructor
  · ext i
    by_cases hi : i < 2
    · rw [← collect_head (l := l) hi, h, collect_head hi]
    exact iff_of_false (fun h => hi (mem_range.mp (hs e h))) (fun h => hi (mem_range.mp (hs f h)))
  ext i
  rw [← collect_tail (hs e) l i, h, collect_tail (hs f)]

/-- The selected positions and marked positions, numbered from zero. -/
def walkPair (l : List Edge) := (collect sel l, collect tag l)

theorem walkPair_valid {l : List Edge} (w : Walk 1 l 1) :
    Valid l.length (l.map wt).sum (l.map mark).sum (walkPair l).1 (walkPair l).2 := by
  refine ⟨collect_small l, collect_sub l, collect_card (fun e => (local_data e).1)
    (fun e => (local_data e).2.2.1) l,
    collect_card (fun e => (local_data e).2.1.trans (local_data e).1)
      (fun e => (local_data e).2.2.2.1) l, ?_, ?_⟩
  · simpa [p, walkPair] using sel_even w
  intro i hi
  have h := tag_alt w i hi
  change (1 + _ + _) % 2 = 1 at h
  unfold walkPair
  dsimp
  omega

theorem walkPair_inj {s : State} {l k : List Edge} (wl : Walk s l 1) (wk : Walk s k 1)
    (hl : l.length = k.length) (he : walkPair l = walkPair k) : l = k := by
  induction l generalizing s k with
  | nil => simpa using hl.symm
  | cons e l ih =>
    cases k with
    | nil => simp at hl
    | cons f k =>
      rw [Walk] at wl wk
      have hS := uncons (g := sel) (fun u => (local_data u).1)
        (e := e) (f := f) (l := l) (k := k) (congrArg Prod.fst he)
      have hT := uncons (g := tag) (fun u => (local_data u).2.1.trans (local_data u).1)
        (e := e) (f := f) (l := l) (k := k) (congrArg Prod.snd he)
      have hef := local_inj e f (wl.1.trans wk.1.symm) hS.1 hT.1
      subst f
      exact congrArg (e :: ·) (ih wl.2 wk.2 (by simpa using hl) (Prod.ext hS.2 hT.2))

end Kalai.Section
