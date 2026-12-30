import Kalai.Routes
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Fintype.Pi

/-!
# Reading a circuit from its outgoing queues

Each state lists its departures in order. Reserve the last departure
at every state for a return to state 1. A balanced system of queues
then produces a circuit, and the circuit remembers all the queues.
-/

namespace Kalai.Section.Tour

open Finset
abbrev Queues := State → List Edge

def incoming (q : Queues) (s : State) : ℕ :=
  ∑ t, (q t).countP (fun e => dst e == s)

def release (q : Queues) (s : State) (l : List Edge) : Queues :=
  Function.update q s l

private lemma sum_pop (f : List Edge → ℕ) {q : Queues} {s : State} {e : Edge}
    {l : List Edge} (h : q s = e :: l) {k : ℕ} (hk : f (e :: l) = f l + k) :
    (∑ t, f (q t)) = (∑ t, f (release q s l t)) + k := by
  rw [← sum_erase_add _ _ (mem_univ s), ← sum_erase_add _ (fun t => f (release q s l t))
    (mem_univ s), h, hk, ← add_assoc]
  have hp : (∑ t ∈ univ.erase s, f (q t)) =
      (∑ t ∈ univ.erase s, f (release q s l t)) :=
    sum_congr rfl fun t ht => by simp [release, (mem_erase.mp ht).1]
  simp [hp, release]

/-- A partial circuit starts at `s` and has to end at 1. -/
structure Good (q : Queues) (s : State) : Prop where
  located : ∀ t e, e ∈ q t → src e = t
  last : ∀ t, q t ≠ [] → ∃ l e, q t = l ++ [e] ∧ dst e = 1
  balance : ∀ t, (q t).length + (if t = 1 then 1 else 0) =
    incoming q t + (if t = s then 1 else 0)

private lemma Good.pop {q : Queues} {s : State} (g : Good q s) {e : Edge}
    {l : List Edge} (h : q s = e :: l) : Good (release q s l) (dst e) := by
  constructor
  · intro t a ha
    apply g.located
    by_cases ht : t = s
    · subst t
      simp [release] at ha
      simp [h,ha]
    · simpa [release,ht] using ha
  · intro t ht
    by_cases hts : t = s
    · subst t
      simp [release] at ht ⊢
      obtain ⟨u, a, hu, ha⟩ := g.last s (by simp [h])
      rw [h] at hu
      cases u with
      | nil => simp [ht] at hu
      | cons b u =>
        exact ⟨u, a, (List.cons.inj hu).2, ha⟩
    · simpa [release,hts] using g.last t (by simpa [release,hts] using ht)
  · intro t
    have h₁ : incoming q t = incoming (release q s l) t +
        (if t = dst e then 1 else 0) := by
      apply sum_pop (fun a => a.countP (fun x => dst x == t)) h
      simp only [List.countP_cons, beq_iff_eq]
      simp only [@eq_comm State (dst e) t]
    have h₂ : (q t).length =
        (release q s l t).length + (if t = s then 1 else 0) := by
      by_cases ht : t = s <;> simp [release,ht,h]
    have hb := g.balance t
    omega

private lemma Good.stopped {q : Queues} {s : State} (g : Good q s) (h : q s = []) :
    s = 1 ∧ ∀ t, q t = [] := by
  have hb := g.balance s
  simp [h] at hb
  split at hb
  next hs =>
    refine ⟨hs, ?_⟩
    intro t
    by_contra ht
    obtain ⟨l,e,hl,he⟩ := g.last t ht
    have hp : 0 < incoming q s := by
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨t,mem_univ _, List.countP_pos_iff.mpr ⟨e, by simp [hl], by simp [he,hs]⟩⟩
    omega
  next => omega

private lemma Good.readAux (n : ℕ) {q : Queues} {s : State} (g : Good q s)
    (hn : (∑ t, (q t).length) ≤ n) :
    ∃ l, Walk s l 1 ∧ ∀ t, l.filter (fun e => src e == t) = q t := by
  induction n using Nat.strong_induction_on generalizing q s with
  | ind n ih =>
    cases h : q s with
    | nil =>
      obtain ⟨hs,hq⟩ := g.stopped h
      exact ⟨[], hs, by simp [hq]⟩
    | cons e l =>
      have hp := sum_pop List.length h (k := 1) rfl
      have hs : src e = s := g.located s e (by simp [h])
      obtain ⟨u,hu,hq⟩ := ih (n-1) (by omega) (g.pop h) (by omega)
      refine ⟨e :: u, ⟨hs,hu⟩, fun t => ?_⟩
      by_cases ht : t = s
      · subst t
        simp [hs,hq,release,h]
      · simp [hs,hq,release,ht,Ne.symm ht]

theorem Good.read {q : Queues} {s : State} (g : Good q s) :
    ∃ l, Walk s l 1 ∧ ∀ t, l.filter (fun e => src e == t) = q t :=
  g.readAux _ le_rfl

lemma list_sum (l : List Edge) (f : Edge → ℕ) :
    (l.map f).sum = ∑ e, l.count e * f e := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp [List.count_cons, add_mul, sum_add_distrib, ih, ite_mul, add_comm]

lemma list_length (l : List Edge) : l.length = ∑ e, l.count e := by
  simpa using list_sum l (fun _ => 1)

lemma list_arrivals (l : List Edge) (t : State) :
    l.countP (fun e => dst e == t) =
      ∑ e, if dst e = t then l.count e else 0 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp [List.countP_cons, List.count_cons, ite_add_zero, sum_add_distrib, ih]
    rw [sum_eq_single e]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp

end Kalai.Section.Tour
