import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice

/-!
# Finite graded lattices and their flags

Ranks start at 0 at the bottom. The rank-two intervals have exactly two
interior elements. We derive the escape property for arbitrary intervals
and a sequence of diamond exchanges permuting all flags.
-/

noncomputable section
open scoped Classical

namespace Kalai

/-- Rank data on a bounded lattice. The two local axioms concern
refinement of a strict comparison and the diamond property. -/
structure Grading (L : Type*) [Lattice L] [BoundedOrder L] (r : ℕ) where
  rk : L → ℕ
  bot : rk ⊥ = 0
  top : rk ⊤ = r
  strict : StrictMono rk
  step : ∀ {x y}, x < y → ∃ z, x < z ∧ z ≤ y ∧ rk z = rk x + 1
  diamond : ∀ {x y}, x ≤ y → rk y = rk x + 2 →
    ∃ a b, a ≠ b ∧ Set.Ioo x y = {a,b}

namespace Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ} (g : Grading L r)

/-- Complete flags, with both extremal faces included. -/
def Flag := {C : Fin (r+1) → L // Monotone C ∧ ∀ i, g.rk (C i) = i.val}

instance [Fintype L] : Fintype g.Flag := by unfold Flag; infer_instance

def flags [Fintype L] : ℕ := Fintype.card g.Flag

theorem le_rank (x : L) : g.rk x ≤ r := (g.strict.monotone (le_top (a := x))).trans_eq g.top

theorem eq_rank {x y : L} (h : x ≤ y) (e : g.rk x = g.rk y) : x = y :=
  h.eq_of_not_lt fun l => (g.strict l).ne e

theorem cover {x z y : L} (hx : x < z) (hy : z ≤ y) (e : g.rk y = g.rk x + 1) : z = y :=
  g.eq_rank hy (le_antisymm (g.strict.monotone hy) (e ▸ g.strict hx))

theorem backStep {x y : L} (h : x < y) :
    ∃ z, x ≤ z ∧ z < y ∧ g.rk y = g.rk z + 1 := by
  obtain ⟨v, hx, hy, e⟩ := g.step h
  rcases hy.eq_or_lt with rfl | l
  · exact ⟨x, le_rfl, hx, e⟩
  obtain ⟨w, h₁, h₂, h₃⟩ := backStep l
  exact ⟨w, hx.le.trans h₁, h₂, h₃⟩
termination_by g.rk y - g.rk x
decreasing_by have := g.strict l; omega

def dual : Grading Lᵒᵈ r where
  rk x := r - g.rk (OrderDual.ofDual x)
  bot := by simp [g.top]
  top := by simp [g.bot]
  strict := by
    intro x y h
    have := g.strict (show OrderDual.ofDual y < OrderDual.ofDual x from h)
    have := g.le_rank (OrderDual.ofDual x)
    dsimp
    omega
  step := by
    intro x y h
    obtain ⟨v,hv,hw,e⟩ := g.backStep (show OrderDual.ofDual y < OrderDual.ofDual x from h)
    refine ⟨OrderDual.toDual v, hw, hv, ?_⟩
    have := g.le_rank (OrderDual.ofDual x)
    dsimp
    omega
  diamond := by
    intro x y h e
    obtain ⟨a,b,hab,he⟩ := g.diamond
      (show OrderDual.ofDual y ≤ OrderDual.ofDual x from h)
      (by have := g.le_rank (OrderDual.ofDual x); omega)
    refine ⟨OrderDual.toDual a, OrderDual.toDual b, hab, ?_⟩
    ext z
    change (OrderDual.ofDual z < OrderDual.ofDual x ∧ OrderDual.ofDual y < OrderDual.ofDual z) ↔
      OrderDual.ofDual z ∈ ({a,b} : Set L)
    rw [← he, Set.mem_Ioo, and_comm]

namespace Flag
variable {g}

/-- Evaluation at an ordinary rank, clamped to the top after rank r. -/
def get (C : g.Flag) (i : ℕ) : L := C.val ⟨min i r, by omega⟩

theorem mono (C : g.Flag) : Monotone C.get :=
  fun _ _ h => C.property.1 (Fin.mk_le_mk.mpr (min_le_min h le_rfl))

theorem rank (C : g.Flag) {i : ℕ} (hi : i ≤ r) : g.rk (C.get i) = i := by
  unfold get
  rw [C.property.2]
  exact min_eq_left hi

@[simp] theorem bot (C : g.Flag) : C.get 0 = ⊥ :=
  (g.eq_rank bot_le (g.bot.trans (C.rank (Nat.zero_le r)).symm)).symm

@[simp] theorem top (C : g.Flag) : C.get r = ⊤ :=
  g.eq_rank le_top ((C.rank le_rfl).trans g.top.symm)

@[ext] theorem ext {C D : g.Flag} (h : ∀ i, i ≤ r → C.get i = D.get i) : C = D := by
  apply Subtype.ext
  funext i
  have hi : i.val ≤ r := by omega
  simpa [get, min_eq_left hi] using h i hi

theorem strict (C : g.Flag) {i j : ℕ} (h : i < j) (hj : j ≤ r) :
    C.get i < C.get j :=
  (C.mono h.le).lt_of_ne fun e => h.ne
    ((C.rank (h.le.trans hj)).symm.trans ((congrArg g.rk e).trans (C.rank hj)))

def ofFun (f : ℕ → L) (hf : ∀ i, i < r → f i ≤ f (i+1))
    (he : ∀ i, i ≤ r → g.rk (f i) = i) : g.Flag :=
  ⟨fun i => f i, by
    refine ⟨?_, fun i => he _ (by omega)⟩
    intro i j h
    change f i.val ≤ f j.val
    have hmono : Monotone (fun n : ℕ => f (min n r)) := by
      apply monotone_nat_of_le_succ
      intro n
      by_cases hn : n < r
      · simpa [Nat.min_eq_left hn.le, Nat.min_eq_left hn] using hf n hn
      · simp [Nat.min_eq_right (show r ≤ n by omega), Nat.min_eq_right (show r ≤ n+1 by omega)]
    simpa [Nat.min_eq_left (show j.val ≤ r by omega), Nat.min_eq_left (show i.val ≤ r by omega)]
      using hmono (show i.val ≤ j.val from h)⟩

theorem ofFun_get {f : ℕ → L} {hf he} {i : ℕ} (hi : i ≤ r) :
    (ofFun (g := g) f hf he).get i = f i := by simp [ofFun, get, Nat.min_eq_left hi]

variable [Fintype L]

/-- Flags obtained by freely filling the interval from rank a to rank b. -/
def window (C : g.Flag) (a b : ℕ) : Finset g.Flag :=
  Finset.univ.filter (fun D => ∀ j, j ≤ r → j ≤ a ∨ b ≤ j → D.get j = C.get j)

variable {a b q : ℕ} {C D E : g.Flag}

@[simp] theorem mem_window : D ∈ C.window a b ↔
    ∀ j, j ≤ r → j ≤ a ∨ b ≤ j → D.get j = C.get j := by simp [window]

theorem self_window (C : g.Flag) (a b : ℕ) : C ∈ C.window a b :=
  mem_window.mpr (fun _ _ _ => rfl)

theorem window_eq (h : D ∈ C.window a b) : D.window a b = C.window a b := by
  ext E
  rw [mem_window, mem_window]
  exact ⟨fun p j l u => (p j l u).trans (mem_window.mp h j l u),
    fun p j l u => (p j l u).trans (mem_window.mp h j l u).symm⟩

theorem window_sub (h : q ≤ b) : C.window a q ⊆ C.window a b :=
  fun _ hd => mem_window.mpr (fun i l u => mem_window.mp hd i l (by omega))

theorem window_pos (C : g.Flag) (a b : ℕ) : 0 < (C.window a b).card :=
  Finset.card_pos.mpr ⟨_, C.self_window a b⟩

end Flag

theorem other {x y z : L} (hx : x < z) (hy : z < y)
    (e : g.rk y = g.rk x + 2) :
    ∃! w, x < w ∧ w < y ∧ w ≠ z := by
  obtain ⟨a,b,hab,h⟩ := g.diamond (hx.trans hy).le e
  have hv (v : L) : x < v ∧ v < y ↔ v = a ∨ v = b := by
    change v ∈ Set.Ioo x y ↔ _
    rw [h]
    simp
  rcases (hv z).mp ⟨hx,hy⟩ with rfl | rfl
  · have hb := (hv b).mpr (.inr rfl)
    exact ⟨b, ⟨hb.1,hb.2,Ne.symm hab⟩, fun w p =>
      ((hv w).mp ⟨p.1,p.2.1⟩).resolve_left p.2.2⟩
  · have ha := (hv a).mpr (.inl rfl)
    exact ⟨a, ⟨ha.1,ha.2,hab⟩, fun w p =>
      ((hv w).mp ⟨p.1,p.2.1⟩).resolve_right p.2.2⟩

theorem join_other {z v y : L} (hz : z ≤ y) (hv : v ≤ y)
    (e : g.rk y = g.rk z + 1) (ev : g.rk v = g.rk z) (ne : v ≠ z) :
    z ⊔ v = y :=
  g.cover (left_lt_sup.mpr (fun h => ne (g.eq_rank h ev))) (sup_le hz hv) e

/-- An element of the interval [x,y] escaping B has a first step also escaping B. -/
theorem escape {x y B : L} (hx : x ≤ B) (hxy : x ≤ y) (hy : ¬ y ≤ B) :
    ∃ z, x < z ∧ z ≤ y ∧ g.rk z = g.rk x + 1 ∧ ¬ z ≤ B := by
  obtain ⟨v,hv,hvy,ev⟩ := g.step (hxy.lt_of_ne (fun e => hy (e ▸ hx)))
  by_cases hB : v ≤ B
  · obtain ⟨w,hw,hwy,ew,hwB⟩ := escape hB hvy hy
    obtain ⟨z,⟨hz,hzw,ne⟩,_⟩ := g.other hv hw (by omega)
    have ez : g.rk z = g.rk v := by have := g.strict hz; have := g.strict hzw; omega
    refine ⟨z, hz, hzw.le.trans hwy, ez.trans ev, fun h => hwB ?_⟩
    rw [← g.join_other hw.le hzw.le ew ez ne]
    exact sup_le hB h
  exact ⟨v,hv,hvy,ev,hB⟩
termination_by g.rk y - g.rk x
decreasing_by
  have : v < y := hvy.lt_of_ne (fun e => hy (e ▸ hB))
  have := g.strict this
  omega

private def advance (x : L) : L :=
  if h : x < ⊤ then (g.step h).choose else x

private def walk : ℕ → L
  | 0 => ⊥
  | i + 1 => g.advance (walk i)

private theorem walk_rank (i : ℕ) (hi : i ≤ r) : g.rk (g.walk i) = i := by
  induction i with
  | zero => exact g.bot
  | succ i ih =>
    have hr := ih (by omega)
    have h : g.walk i < ⊤ := lt_top_iff_ne_top.mpr (fun he => by rw [he,g.top] at hr; omega)
    rw [walk,advance,dite_eq_left h,(g.step h).choose_spec.2.2,hr]

instance : Nonempty g.Flag := by
  refine ⟨.ofFun g.walk (fun i _ => ?_) g.walk_rank⟩
  rw [walk,advance]
  split
  next h => exact (g.step h).choose_spec.1.le
  next => exact le_rfl

theorem flags_pos [Fintype L] : 0 < g.flags := Fintype.card_pos

namespace Flag
variable {g}

private theorem exchange_exists (C : g.Flag) (a : ℕ) (h : a+2 ≤ r) :
    ∃! D : g.Flag, (∀ j, j ≤ r → j ≠ a+1 → D.get j = C.get j) ∧
      D.get (a+1) ≠ C.get (a+1) := by
  have e : g.rk (C.get (a+2)) = g.rk (C.get a) + 2 := by
    rw [C.rank h, C.rank (by omega : a ≤ r)]
  obtain ⟨w,⟨hl,hu,ne⟩,uniq⟩ := g.other
    (C.strict (Nat.lt_succ_self a) (by omega)) (C.strict (Nat.lt_succ_self _) h) e
  let f := fun i => if i = a+1 then w else C.get i
  have hm (i : ℕ) (_ : i < r) : f i ≤ f (i+1) := by
    unfold f
    by_cases hi : i = a+1
    · subst i; rw [ite_eq_left rfl,ite_eq_right (by omega)]; exact hu.le
    by_cases ha : i = a
    · subst i; rw [ite_eq_right hi,ite_eq_left rfl]; exact hl.le
    rw [ite_eq_right hi,ite_eq_right (by omega)]
    exact C.mono (by omega)
  have hr (i : ℕ) (hi : i ≤ r) : g.rk (f i) = i := by
    unfold f
    split
    next he =>
      have h₁ := g.strict hl
      have h₂ := g.strict hu
      rw [C.rank (by omega : a ≤ r)] at h₁
      rw [C.rank h] at h₂
      omega
    next => exact C.rank hi
  let D : g.Flag := ofFun f hm hr
  have hout (j : ℕ) (hj : j ≤ r) (hna : j ≠ a+1) : D.get j = C.get j := by
    rw [show D.get j = f j from ofFun_get hj, show f j = C.get j from ite_eq_right hna]
  have hin : D.get (a+1) = w := (ofFun_get (by omega : a+1 ≤ r)).trans (ite_eq_left rfl)
  refine ⟨D,⟨hout, by rw [hin]; exact ne⟩,?_⟩
  rintro E ⟨ho,hn⟩
  apply ext
  intro j hj
  by_cases hja : j = a+1
  · subst j
    rw [hin]
    apply uniq
    rw [← ho a (by omega) (by omega),← ho (a+2) h (by omega)]
    exact ⟨E.strict (by omega) hj, E.strict (by omega) h, hn⟩
  exact (ho j hj hja).trans (hout j hj hja).symm

end Flag

variable [Fintype L]

private theorem promoted (a i : ℕ) (h : a < i) (hi : i ≤ r) :
    ∃ e : Equiv.Perm g.Flag, ∀ C : g.Flag, e C ∈ C.window a i ∧
      ¬ (e C).get (a+1) ≤ C.get (i-1) := by
  by_cases he : i = a + 1
  · subst i
    exact ⟨Equiv.refl _, fun C =>
      ⟨C.self_window _ _, (C.strict (by omega) hi).not_ge⟩⟩
  have h' : a+2 ≤ r := by omega
  let f := fun C : g.Flag => (C.exchange_exists a h').choose
  have prop (C : g.Flag) := (C.exchange_exists a h').choose_spec.1
  have inv : Function.Involutive f := by
    intro C
    apply (Flag.exchange_exists (f C) a h').unique
    · exact prop (f C)
    · exact ⟨fun j hj hn => ((prop C).1 j hj hn).symm, (prop C).2.symm⟩
  obtain ⟨e,pe⟩ := promoted (a+1) i (by omega) hi
  refine ⟨e.trans (inv.toPerm _), fun C => ?_⟩
  change f (e C) ∈ C.window a i ∧ ¬ (f (e C)).get (a+1) ≤ C.get (i-1)
  have ho := Flag.mem_window.mp (pe C).1
  constructor
  · apply Flag.mem_window.mpr
    exact fun j hj hj' => ((prop (e C)).1 j hj (by omega)).trans (ho j hj (by omega))
  intro hl
  apply (pe C).2
  have hp : (f (e C)).get (a+1) ≤ (e C).get (a+2) := by
    rw [← (prop (e C)).1 (a+2) h' (by omega)]
    exact (f (e C)).mono (by omega)
  have hem : (e C).get (a+1) ≤ (e C).get (a+2) := (e C).mono (by omega)
  have hj := g.join_other hem hp
    (by rw [(e C).rank h',(e C).rank (by omega : a+1 ≤ r)])
    (by rw [(e C).rank (by omega : a+1 ≤ r),(f (e C)).rank (by omega : a+1 ≤ r)])
    (prop (e C)).2
  rw [← hj,ho (a+1) (by omega) (.inl le_rfl)]
  exact sup_le (C.mono (by omega)) hl
termination_by i-a
decreasing_by omega

/-- Diamond exchanges in decreasing order of rank in an open interval. -/
def promote (a i : ℕ) : Equiv.Perm g.Flag :=
  if h : a < i ∧ i ≤ r then (g.promoted a i h.1 h.2).choose else Equiv.refl _

theorem promote_mem (C : g.Flag) {a i : ℕ} (h : a < i) (hi : i ≤ r) :
    g.promote a i C ∈ C.window a i := by
  rw [promote,dite_eq_left (show a < i ∧ i ≤ r from ⟨h,hi⟩)]
  exact ((g.promoted a i h hi).choose_spec C).1

theorem promote_escapes (C : g.Flag) {a i : ℕ} (h : a < i) (hi : i ≤ r) :
    ¬ (g.promote a i C).get (a+1) ≤ C.get (i-1) := by
  rw [promote,dite_eq_left (show a < i ∧ i ≤ r from ⟨h,hi⟩)]
  exact ((g.promoted a i h hi).choose_spec C).2

end Grading
end Kalai
