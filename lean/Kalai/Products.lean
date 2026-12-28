import Kalai.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Cartesian products of graded lattices

The bottom element is the empty face. A nonempty face of a Cartesian
product is a pair of nonempty faces. We construct this lattice and embed
all pairs of complete flags decorated with a shuffle of their post-vertex
steps into its complete flags.
-/

noncomputable section
open scoped Classical

namespace Kalai

variable {L R : Type*} [Lattice L] [BoundedOrder L] [Lattice R] [BoundedOrder R]

/-- Pairs of faces that are simultaneously empty or simultaneously nonempty. -/
structure FacePair (L R : Type*) [Lattice L] [BoundedOrder L] [Lattice R] [BoundedOrder R] where
  fst : L
  snd : R
  sync : fst = ⊥ ↔ snd = ⊥

namespace FacePair

@[ext] theorem ext {x y : FacePair L R} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance : PartialOrder (FacePair L R) :=
  PartialOrder.lift (fun x => (x.fst, x.snd)) (fun _ _ h =>
    ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem le_iff {x y : FacePair L R} : x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd := Iff.rfl

theorem lt_left {x y : FacePair L R} (p : x.fst < y.fst) (q : x.snd ≤ y.snd) : x < y :=
  (show x ≤ y from le_iff.mpr ⟨p.le,q⟩).lt_of_ne fun w => p.ne (congrArg fst w)

theorem lt_right {x y : FacePair L R} (p : x.fst ≤ y.fst) (q : x.snd < y.snd) : x < y :=
  (show x ≤ y from le_iff.mpr ⟨p,q.le⟩).lt_of_ne fun w => q.ne (congrArg snd w)

instance : OrderBot (FacePair L R) where
  bot := ⟨⊥, ⊥, ⟨fun _ => rfl,fun _ => rfl⟩⟩
  bot_le _ := le_iff.mpr ⟨bot_le, bot_le⟩

@[simp] theorem bot_fst : (⊥ : FacePair L R).fst = ⊥ := rfl
@[simp] theorem bot_snd : (⊥ : FacePair L R).snd = ⊥ := rfl

theorem eq_bot_fst {x : FacePair L R} : x = ⊥ ↔ x.fst = ⊥ :=
  ⟨fun e => e ▸ rfl, fun e => ext e (x.sync.mp e)⟩

theorem eq_bot_snd {x : FacePair L R} : x = ⊥ ↔ x.snd = ⊥ :=
  eq_bot_fst.trans x.sync

def supPair (x y : FacePair L R) : FacePair L R :=
  ⟨x.fst ⊔ y.fst, x.snd ⊔ y.snd, by simp only [sup_eq_bot_iff, x.sync, y.sync]⟩

def infPair (x y : FacePair L R) : FacePair L R :=
  if h : x.fst ⊓ y.fst ≠ ⊥ ∧ x.snd ⊓ y.snd ≠ ⊥ then
    ⟨x.fst ⊓ y.fst, x.snd ⊓ y.snd, iff_of_false h.1 h.2⟩
  else ⊥

instance : Lattice (FacePair L R) where
  sup := supPair
  le_sup_left _ _ := le_iff.mpr ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := le_iff.mpr ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h k := le_iff.mpr ⟨sup_le (le_iff.mp h).1 (le_iff.mp k).1,
    sup_le (le_iff.mp h).2 (le_iff.mp k).2⟩
  inf := infPair
  inf_le_left x y := by
    unfold infPair
    split
    · exact le_iff.mpr ⟨inf_le_left, inf_le_left⟩
    · exact bot_le
  inf_le_right x y := by
    unfold infPair
    split
    · exact le_iff.mpr ⟨inf_le_right, inf_le_right⟩
    · exact bot_le
  le_inf z x y hx hy := by
    have h := le_inf (le_iff.mp hx).1 (le_iff.mp hy).1
    have k := le_inf (le_iff.mp hx).2 (le_iff.mp hy).2
    unfold infPair
    split
    · exact le_iff.mpr ⟨h, k⟩
    · rename_i p
      by_cases hz : z = ⊥
      · exact hz.le
      · exact False.elim <| p ⟨fun e => hz <| eq_bot_fst.mpr <| le_bot_iff.mp (h.trans e.le),
          fun e => hz <| eq_bot_snd.mpr <| le_bot_iff.mp (k.trans e.le)⟩

instance [Nontrivial L] [Nontrivial R] : BoundedOrder (FacePair L R) where
  top := ⟨⊤, ⊤, iff_of_false top_ne_bot top_ne_bot⟩
  le_top _ := le_iff.mpr ⟨le_top, le_top⟩

/-- Separate the empty face from the product of the nonempty faces. -/
def split :
    FacePair L R ≃ Option ({x : L // x ≠ ⊥} × {y : R // y ≠ ⊥}) where
  toFun x := if h : x = ⊥ then none else some
    (⟨x.fst, mt eq_bot_fst.mpr h⟩, ⟨x.snd, mt eq_bot_snd.mpr h⟩)
  invFun
    | none => ⊥
    | some (x, y) => ⟨x, y, iff_of_false x.property y.property⟩
  left_inv x := by
    by_cases h : x = ⊥
    · subst x; simp
    · simp [h]
  right_inv v := by
    rcases v with _ | ⟨x,y⟩
    · simp
    · simp [eq_bot_fst, x.property]

instance [Fintype L] [Fintype R] : Fintype (FacePair L R) :=
  Fintype.ofEquiv _ split.symm

theorem card [Fintype L] [Fintype R] :
    Fintype.card (FacePair L R) - 1 = (Fintype.card L - 1) * (Fintype.card R - 1) := by
  rw [Fintype.card_congr split, Fintype.card_option, Fintype.card_prod, Nat.add_sub_cancel]
  simp only [Ne, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

variable {d e : ℕ} (g : Grading L (d+1)) (h : Grading R (e+1))

/-- Product dimension is additive on nonempty faces. -/
def rank (x : FacePair L R) : ℕ := g.rk x.fst + h.rk x.snd - 1

@[simp] theorem rank_bot : rank g h ⊥ = 0 := by simp [rank, g.bot, h.bot]

theorem rank_pos {x : L} (hx : x ≠ ⊥) : 0 < g.rk x := by
  simpa [g.bot] using g.strict (bot_lt_iff_ne_bot.mpr hx)

theorem fst_pos {x : FacePair L R} (hx : x ≠ ⊥) : 0 < g.rk x.fst :=
  rank_pos g (mt eq_bot_fst.mpr hx)

theorem snd_pos {x : FacePair L R} (hx : x ≠ ⊥) : 0 < h.rk x.snd :=
  rank_pos h (mt eq_bot_snd.mpr hx)

theorem strict : StrictMono (rank g h) := by
  intro x y l
  have hy : y ≠ ⊥ := (bot_le.trans_lt l).ne'
  have := fst_pos g hy
  have := snd_pos h hy
  obtain ⟨a,b⟩ := le_iff.mp l.le
  have := g.strict.monotone a
  have := h.strict.monotone b
  unfold rank
  rcases a.eq_or_lt with rfl' | a
  · have := h.strict (b.lt_of_ne fun p => l.ne (ext rfl' p))
    rw [rfl']
    omega
  · have := g.strict a
    omega

theorem step {x y : FacePair L R} (l : x < y) :
    ∃ z, x < z ∧ z ≤ y ∧ rank g h z = rank g h x + 1 := by
  have hy : y ≠ ⊥ := (bot_le.trans_lt l).ne'
  by_cases hx : x = ⊥
  · subst x
    obtain ⟨a,ha,ay,ea⟩ := g.step (bot_lt_iff_ne_bot.mpr (mt eq_bot_fst.mpr hy))
    obtain ⟨b,hb,by',eb⟩ := h.step (bot_lt_iff_ne_bot.mpr (mt eq_bot_snd.mpr hy))
    refine ⟨⟨a,b, iff_of_false ha.ne' hb.ne'⟩, bot_lt_iff_ne_bot.mpr
      (fun p => ha.ne' (eq_bot_fst.mp p)), le_iff.mpr ⟨ay, by'⟩, ?_⟩
    simp [rank, ea, eb, g.bot, h.bot]
  have := fst_pos g hx
  have := snd_pos h hx
  obtain ⟨a,b⟩ := le_iff.mp l.le
  rcases a.eq_or_lt with p | p
  · obtain ⟨v,hv,vy,ev⟩ := h.step (b.lt_of_ne (fun q => l.ne (ext p q)))
    refine ⟨⟨x.fst,v,iff_of_false (mt eq_bot_fst.mpr hx) (bot_le.trans_lt hv).ne'⟩,
      lt_right le_rfl hv,
      le_iff.mpr ⟨a,vy⟩, ?_⟩
    simp only [rank, ev]
    omega
  · obtain ⟨v,hv,vy,ev⟩ := g.step p
    refine ⟨⟨v,x.snd,iff_of_false (bot_le.trans_lt hv).ne' (mt eq_bot_snd.mpr hx)⟩,
      lt_left hv le_rfl,
      le_iff.mpr ⟨vy,b⟩, ?_⟩
    simp only [rank, ev]
    omega

def swap (x : FacePair L R) : FacePair R L := ⟨x.snd,x.fst,x.sync.symm⟩
@[simp] theorem swap_swap (x : FacePair L R) : x.swap.swap = x := rfl
@[simp] theorem swap_bot : (⊥ : FacePair L R).swap = ⊥ := rfl
@[simp] theorem swap_le {x y : FacePair L R} : x.swap ≤ y.swap ↔ x ≤ y := and_comm
@[simp] theorem swap_lt {x y : FacePair L R} : x.swap < y.swap ↔ x < y := by
  simp only [lt_iff_le_not_ge, swap_le]

/-- Two steps in the first coordinate, including at an empty lower endpoint. -/
theorem diamond_left {x y : FacePair L R} (l : x ≤ y)
    (e₁ : g.rk y.fst = g.rk x.fst + 2)
    (e₂ : x.snd = y.snd ∨ (x = ⊥ ∧ h.rk y.snd = 1)) :
    ∃ a b, a ≠ b ∧ Set.Ioo x y = {a,b} := by
  obtain ⟨u,v,ne,E⟩ := g.diamond (le_iff.mp l).1 e₁
  have hu : u ∈ Set.Ioo x.fst y.fst := E.symm ▸ (by simp : u ∈ ({u,v} : Set L))
  have hv : v ∈ Set.Ioo x.fst y.fst := E.symm ▸ (by simp : v ∈ ({u,v} : Set L))
  have hy : y.snd ≠ ⊥ := mt y.sync.mpr (bot_le.trans_lt hu.2).ne'
  let a : FacePair L R := ⟨u,y.snd,iff_of_false (bot_le.trans_lt hu.1).ne' hy⟩
  let b : FacePair L R := ⟨v,y.snd,iff_of_false (bot_le.trans_lt hv.1).ne' hy⟩
  refine ⟨a, b, fun p => ne (congrArg fst p), ?_⟩
  ext z
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨xz,zy⟩
    have kz := (le_iff.mp xz.le).2
    have ky := (le_iff.mp zy.le).2
    have hz : z ≠ ⊥ := (bot_le.trans_lt xz).ne'
    have r : z.snd = y.snd := by
      rcases e₂ with m | ⟨_,m⟩
      · exact le_antisymm ky (m ▸ kz)
      · exact h.eq_rank ky (le_antisymm (h.strict.monotone ky) (by rw [m]; exact snd_pos h hz))
    have m : x.fst < z.fst := by
      apply ((le_iff.mp xz.le).1).lt_of_ne
      intro p
      rcases e₂ with q | ⟨q,_⟩
      · exact xz.ne (ext p (q.trans r.symm))
      · exact hz (eq_bot_fst.mpr (p.symm.trans (eq_bot_fst.mp q)))
    have n := ((le_iff.mp zy.le).1).lt_of_ne (fun p => zy.ne (ext p r))
    have w : z.fst ∈ Set.Ioo x.fst y.fst := ⟨m,n⟩
    rw [E, Set.mem_insert_iff, Set.mem_singleton_iff] at w
    exact w.imp (fun p => ext p r) (fun p => ext p r)
  · rintro (rfl | rfl)
    · exact ⟨lt_left hu.1 (le_iff.mp l).2, lt_left hu.2 le_rfl⟩
    · exact ⟨lt_left hv.1 (le_iff.mp l).2, lt_left hv.2 le_rfl⟩

theorem diamond_right {x y : FacePair L R} (l : x ≤ y)
    (e₁ : h.rk y.snd = h.rk x.snd + 2)
    (e₂ : x.fst = y.fst ∨ (x = ⊥ ∧ g.rk y.fst = 1)) :
    ∃ a b, a ≠ b ∧ Set.Ioo x y = {a,b} := by
  obtain ⟨a,b,ne,E⟩ := diamond_left h g (swap_le.mpr l) e₁
    (e₂.imp_right fun p => ⟨by rw [p.1,swap_bot], p.2⟩)
  refine ⟨a.swap, b.swap, fun p => ne (congrArg swap p), ?_⟩
  ext z
  have v := Set.ext_iff.mp E z.swap
  simp only [Set.mem_Ioo, swap_lt, Set.mem_insert_iff, Set.mem_singleton_iff] at v ⊢
  exact v.trans ⟨Or.imp (congrArg swap) (congrArg swap),
    Or.imp (congrArg swap) (congrArg swap)⟩

theorem diamond {x y : FacePair L R} (l : x ≤ y) (E : rank g h y = rank g h x + 2) :
    ∃ a b, a ≠ b ∧ Set.Ioo x y = {a,b} := by
  have hy : y ≠ ⊥ := fun p => by rw [p,rank_bot] at E; omega
  have := fst_pos g hy
  have := snd_pos h hy
  unfold rank at E
  by_cases hx : x = ⊥
  · subst x
    simp only [bot_fst,bot_snd,g.bot,h.bot] at E
    by_cases p : g.rk y.fst = 2
    · exact diamond_left g h l (by simp [g.bot,p]) (.inr ⟨rfl,by omega⟩)
    · exact diamond_right g h l (by rw [bot_snd,h.bot]; omega) (.inr ⟨rfl,by omega⟩)
  have := fst_pos g hx
  have := snd_pos h hx
  obtain ⟨p,q⟩ := le_iff.mp l
  have := g.strict.monotone p
  have := h.strict.monotone q
  rcases p.eq_or_lt with u | u
  · rw [u] at E
    exact diamond_right g h l (by omega) (.inl u)
  rcases q.eq_or_lt with v | v
  · rw [v] at E
    exact diamond_left g h l (by omega) (.inl v)
  have := g.strict u
  have := h.strict v
  have e₁ : g.rk y.fst = g.rk x.fst + 1 := by omega
  have e₂ : h.rk y.snd = h.rk x.snd + 1 := by omega
  let a : FacePair L R := ⟨x.fst,y.snd,iff_of_false (mt eq_bot_fst.mpr hx) (mt eq_bot_snd.mpr hy)⟩
  let b : FacePair L R := ⟨y.fst,x.snd,iff_of_false (mt eq_bot_fst.mpr hy) (mt eq_bot_snd.mpr hx)⟩
  refine ⟨a,b,fun p => u.ne (show a.fst = b.fst from congrArg fst p), ?_⟩
  ext z
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨xz, zy⟩
    obtain ⟨p₁,p₂⟩ := le_iff.mp xz.le
    obtain ⟨q₁,q₂⟩ := le_iff.mp zy.le
    rcases p₁.eq_or_lt with k|k
    · exact .inl (ext k.symm (h.cover (p₂.lt_of_ne fun n => xz.ne (ext k n)) q₂ e₂))
    · have m := g.cover k q₁ e₁
      exact .inr (ext m (p₂.eq_of_not_lt fun n => zy.ne (ext m (h.cover n q₂ e₂))).symm)
  · rintro (rfl|rfl)
    · exact ⟨lt_right le_rfl v,
        lt_left u le_rfl⟩
    · exact ⟨lt_left u le_rfl,
        lt_right le_rfl v⟩

def grading [Nontrivial L] [Nontrivial R] : Grading (FacePair L R) (d+e+1) where
  rk := rank g h
  bot := rank_bot g h
  top := by
    change g.rk ⊤ + h.rk ⊤ - 1 = d+e+1
    rw [g.top,h.top]
    omega
  strict := strict g h
  step := step g h
  diamond := diamond g h

end FacePair

namespace Shuffle

open Finset

variable {d e : ℕ}

/-- The steps taken in the first factor, numbered from zero after the vertex. -/
abbrev Steps (d e : ℕ) := ↥((range (d+e)).powersetCard d)

def left (S : Steps d e) (i : ℕ) : ℕ := ((range i).filter (· ∈ S.val)).card
def right (S : Steps d e) (i : ℕ) : ℕ := ((range i).filter (· ∉ S.val)).card

theorem total (S : Steps d e) (i : ℕ) : left S i + right S i = i := by
  rw [left,right,card_filter_add_card_filter_not,card_range]

theorem left_mono (S : Steps d e) : Monotone (left S) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (range_mono h))

theorem right_mono (S : Steps d e) : Monotone (right S) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (range_mono h))

theorem left_end (S : Steps d e) : left S (d+e) = d := by
  obtain ⟨p,q⟩ := mem_powersetCard.mp S.property
  unfold left
  rw [show ((range (d+e)).filter (· ∈ S.val)) = S.val from by
    ext i; simp only [mem_filter, and_iff_right_of_imp (fun hi => p hi)], q]

theorem right_end (S : Steps d e) : right S (d+e) = e := by
  have h := total S (d+e)
  rw [left_end] at h
  omega

theorem left_le (S : Steps d e) {i : ℕ} (hi : i ≤ d+e) : left S i ≤ d :=
  (left_mono S hi).trans_eq (left_end S)

theorem right_le (S : Steps d e) {i : ℕ} (hi : i ≤ d+e) : right S i ≤ e :=
  (right_mono S hi).trans_eq (right_end S)

private theorem attained {f g : ℕ → ℕ} (hg : Monotone g)
    (s : ∀ i, f i + g i = i) {n k : ℕ} (hk : k ≤ f n) : ∃ i ≤ n, f i = k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by have := s 0; omega⟩
  | succ n ih =>
    by_cases h : k ≤ f n
    · obtain ⟨i,l,p⟩ := ih h
      exact ⟨i, by omega,p⟩
    · have := s n
      have := s (n+1)
      have : g n ≤ g (n+1) := hg (Nat.le_succ n)
      exact ⟨n+1,le_rfl,by omega⟩

theorem left_hits (S : Steps d e) {k : ℕ} (hk : k ≤ d) : ∃ i ≤ d+e, left S i = k :=
  attained (right_mono S) (total S) (hk.trans_eq (left_end S).symm)

theorem right_hits (S : Steps d e) {k : ℕ} (hk : k ≤ e) : ∃ i ≤ d+e, right S i = k :=
  attained (left_mono S) (fun i => by rw [add_comm,total])
    (hk.trans_eq (right_end S).symm)

theorem left_step (S : Steps d e) (i : ℕ) :
    left S (i+1) = left S i + if i ∈ S.val then 1 else 0 := by
  unfold left
  rw [range_add_one,filter_insert]
  split <;> simp_all

theorem ext {S T : Steps d e} (p : ∀ i ≤ d+e, left S i = left T i) : S = T := by
  apply Subtype.ext
  ext i
  by_cases h : i < d+e
  · have a := p (i+1) h
    rw [left_step, left_step, p i h.le, add_right_inj] at a
    split_ifs at a <;> simp_all
  · have hs : i ∉ S.val := fun w => h (mem_range.mp ((mem_powersetCard.mp S.property).1 w))
    have ht : i ∉ T.val := fun w => h (mem_range.mp ((mem_powersetCard.mp T.property).1 w))
    simp [hs,ht]

variable {g : Grading L (d+1)} {h : Grading R (e+1)}

theorem get_ne_bot (C : g.Flag) (j : ℕ) (hj : j ≤ d) : C.get (j+1) ≠ ⊥ := by
  intro p
  have t := C.rank (show j+1 ≤ d+1 by omega)
  rw [p,g.bot] at t
  omega

def chain (C : g.Flag) (D : h.Flag) (S : Steps d e) : ℕ → FacePair L R
  | 0 => ⊥
  | i+1 => if hi : i ≤ d+e then
      ⟨C.get (left S i + 1), D.get (right S i + 1),
        iff_of_false (get_ne_bot C _ (left_le S hi)) (get_ne_bot D _ (right_le S hi))⟩
    else ⊥

variable [Nontrivial L] [Nontrivial R]

def interleave (C : g.Flag) (D : h.Flag) (S : Steps d e) : (FacePair.grading g h).Flag :=
  Grading.Flag.ofFun (chain C D S) (by
    intro i hi
    cases i with
    | zero => exact bot_le
    | succ i =>
      rw [chain,chain, dite_eq_left (by omega), dite_eq_left (by omega)]
      exact FacePair.le_iff.mpr ⟨C.mono (Nat.succ_le_succ (left_mono S (Nat.le_succ i))),
        D.mono (Nat.succ_le_succ (right_mono S (Nat.le_succ i)))⟩) (by
    intro i hi
    cases i with
    | zero => exact FacePair.rank_bot g h
    | succ i =>
      have a := left_le S (show i ≤ d+e by omega)
      have b := right_le S (show i ≤ d+e by omega)
      rw [chain, dite_eq_left (by omega)]
      simp only [FacePair.grading, FacePair.rank,
        C.rank (Nat.succ_le_succ a), D.rank (Nat.succ_le_succ b)]
      have := total S i
      omega)

theorem interleave_fst (C : g.Flag) (D : h.Flag) (S : Steps d e) {i : ℕ} (hi : i ≤ d+e) :
    ((interleave C D S).get (i+1)).fst = C.get (left S i+1) := by
  unfold interleave
  rw [Grading.Flag.ofFun_get (by omega), chain, dite_eq_left hi]

theorem interleave_snd (C : g.Flag) (D : h.Flag) (S : Steps d e) {i : ℕ} (hi : i ≤ d+e) :
    ((interleave C D S).get (i+1)).snd = D.get (right S i+1) := by
  unfold interleave
  rw [Grading.Flag.ofFun_get (by omega), chain, dite_eq_left hi]

theorem injective :
    Function.Injective (fun x : g.Flag × h.Flag × Steps d e => interleave x.1 x.2.1 x.2.2) := by
  rintro ⟨C,D,S⟩ ⟨A,B,T⟩ z
  change interleave C D S = interleave A B T at z
  have m (i : ℕ) (hi : i ≤ d+e) : C.get (left S i+1) = A.get (left T i+1) := by
    rw [← interleave_fst C D S hi, z, interleave_fst A B T hi]
  have n (i : ℕ) (hi : i ≤ d+e) : D.get (right S i+1) = B.get (right T i+1) := by
    rw [← interleave_snd C D S hi, z, interleave_snd A B T hi]
  have e : S = T := by
    apply ext
    intro i hi
    have p := congrArg g.rk (m i hi)
    rw [C.rank (Nat.succ_le_succ (left_le S hi)), A.rank (Nat.succ_le_succ (left_le T hi))] at p
    omega
  subst T
  have p : C = A := by
    apply Grading.Flag.ext
    rintro (_|i) hi
    · simp
    obtain ⟨k,hk,rfl⟩ := left_hits S (Nat.le_of_succ_le_succ hi)
    exact m k hk
  have q : D = B := by
    apply Grading.Flag.ext
    rintro (_|i) hi
    · simp
    obtain ⟨k,hk,rfl⟩ := right_hits S (Nat.le_of_succ_le_succ hi)
    exact n k hk
  rw [p,q]

theorem flag_bound [Fintype L] [Fintype R] :
    g.flags * (h.flags * (d+e).choose d) ≤ (FacePair.grading g h).flags := by
  have k := Fintype.card_le_of_injective _ (injective (g := g) (h := h))
  simpa only [Grading.flags,Fintype.card_prod, Steps, Fintype.card_coe,card_powersetCard,
    card_range] using k

end Shuffle

namespace Simplex

open Finset

private theorem insert_middle {k : ℕ} {x y : Finset (Fin k)} {a : Fin k}
    (p : x ≤ y) (E : y.card = x.card + 2) (ha : a ∈ y \ x) :
    insert a x ∈ Set.Ioo x y := by
  obtain ⟨ay,ax⟩ := mem_sdiff.mp ha
  refine ⟨ssubset_insert ax, (show insert a x ≤ y from insert_subset ay p).lt_of_ne ?_⟩
  intro m
  rw [← m, card_insert_of_notMem ax] at E
  omega

/-- Boolean lattice, used only to choose a fixed padding dimension. -/
def grading (k : ℕ) : Grading (Finset (Fin k)) k where
  rk x := x.card
  bot := rfl
  top := by simp
  strict := fun _ _ h => card_lt_card h
  step := by
    intro x y h
    obtain ⟨a,ay,ax⟩ := exists_of_ssubset h
    exact ⟨insert a x, ssubset_insert ax, insert_subset ay h.le, card_insert_of_notMem ax⟩
  diamond := by
    intro x y p E
    obtain ⟨a,b,ab,df⟩ := card_eq_two.mp
      (show (y \ x).card = 2 by rw [card_sdiff_of_subset p,E]; omega)
    have ha : a ∈ y \ x := by rw [df]; simp
    have hb : b ∈ y \ x := by rw [df]; simp
    refine ⟨insert a x,insert b x, ?_,?_⟩
    · intro q
      have h : a ∈ insert b x := q ▸ mem_insert_self _ _
      exact (mem_sdiff.mp ha).2 ((mem_insert.mp h).resolve_left ab)
    · ext z
      rw [Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨xz, zy⟩
        obtain ⟨c,cz,cx⟩ := exists_of_ssubset xz
        have cm : c ∈ y \ x := mem_sdiff.mpr ⟨zy.le cz,cx⟩
        have zc : z = insert c x := by
          have := card_lt_card zy
          exact (eq_of_subset_of_card_le (insert_subset cz xz.le)
            (by rw [card_insert_of_notMem cx]; omega)).symm
        rw [df,mem_insert,mem_singleton] at cm
        rcases cm with rfl | rfl
        · exact .inl zc
        · exact .inr zc
      · rintro (rfl|rfl)
        · exact insert_middle p E ha
        · exact insert_middle p E hb

end Simplex

/-- Existence of a lattice with exactly `N` nonempty faces and at least
`W * d!` complete flags. -/
def Realized (d : ℕ) (N W : ℝ) : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Fintype L) (g : Grading L (d+1)),
    N = ((Fintype.card L - 1 : ℕ) : ℝ) ∧ W * d.factorial ≤ (g.flags : ℝ)

namespace Realized

theorem nontrivial {d : ℕ} (g : Grading L (d+1)) : Nontrivial L :=
  ⟨⊥,⊤,fun p => by have t := g.bot; rw [p,g.top] at t; omega⟩

theorem faces_pos [Fintype L] {d : ℕ} (g : Grading L (d+1)) :
    0 < ((Fintype.card L - 1 : ℕ) : ℝ) := by
  let := nontrivial g
  exact_mod_cast Nat.sub_pos_of_lt (Fintype.one_lt_card)

theorem of_grading {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} (g : Grading L (d+1)) :
    Realized d ((Fintype.card L - 1 : ℕ) : ℝ) (g.flags / (d.factorial : ℝ)) :=
  ⟨L, inferInstance, inferInstance, inferInstance,g,rfl,le_of_eq (div_mul_cancel₀ _ (by positivity))⟩

theorem padding (d : ℕ) : ∃ M V, 0 < M ∧ 0 < V ∧ Realized d M V := by
  let g := Simplex.grading (d+1)
  exact ⟨_,_,faces_pos g, div_pos (by exact_mod_cast g.flags_pos) (by positivity),of_grading g⟩

theorem mul {d e : ℕ} {N W M V : ℝ} (p : Realized d N W) (q : Realized e M V)
    (hv : 0 < V) : Realized (d+e) (N*M) (W*V) := by
  obtain ⟨A,i₁,i₂,i₃,g,rfl,pg⟩ := p
  obtain ⟨B,j₁,j₂,j₃,h,rfl,qh⟩ := q
  let := nontrivial g
  let := nontrivial h
  refine ⟨FacePair A B,inferInstance,inferInstance,inferInstance,FacePair.grading g h,?_,?_⟩
  · rw [FacePair.card,Nat.cast_mul]
  have f : ((d+e).choose d : ℝ) * d.factorial * e.factorial = (d+e).factorial := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d e))
  calc
    _ = W * d.factorial * (V * e.factorial) * ((d+e).choose d : ℝ) := by rw [← f]; ring
    _ ≤ g.flags * (h.flags : ℝ) * ((d+e).choose d : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul pg qh (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact_mod_cast Shuffle.flag_bound (g := g) (h := h)

/-- Cartesian powers with one fixed padding factor. -/
theorem powers {d e : ℕ} {N W M V : ℝ} (p : Realized d N W) (q : Realized e M V)
    (hw : 0 < W) (hv : 0 < V) (n : ℕ) :
    Realized (n*d+e) (N^n*M) (W^n*V) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.succ_mul, show n*d+d+e = d+(n*d+e) by omega,
      pow_succ',pow_succ',mul_assoc, mul_assoc W]
    exact p.mul ih (by positivity)

end Realized

end Kalai
