import Kalai.TourQueues
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Counting words with prescribed multiplicities

Strip the first letter, keeping the factorials on both sides of the
identity to avoid division. Each word is counted just once.
-/
namespace Kalai.Section.Tour
open Finset

def denom (n : Edge → ℕ) : ℕ := ∏ e, (n e).factorial

def dec (n : Edge → ℕ) (x : Edge) := Function.update n x (n x - 1)

private lemma dec_total (n : Edge → ℕ) (x : Edge) (h : 0 < n x) :
    (∑ e, dec n x e) + 1 = ∑ e, n e := by
  rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ n (mem_univ x)]
  have hp : (∑ e ∈ univ.erase x, dec n x e) = (∑ e ∈ univ.erase x, n e) :=
    sum_congr rfl fun e he => by simp [dec, (mem_erase.mp he).1]
  rw [hp, add_assoc]
  simp [dec, Nat.sub_add_cancel h]

private lemma dec_denom (n : Edge → ℕ) (x : Edge) (h : 0 < n x) :
    denom (dec n x) * n x = denom n := by
  unfold denom
  rw [← prod_erase_mul _ _ (mem_univ x), ← prod_erase_mul _ (fun e => (n e).factorial)
    (mem_univ x)]
  have hp : (∏ e ∈ univ.erase x, (dec n x e).factorial) =
      (∏ e ∈ univ.erase x, (n e).factorial) :=
    prod_congr rfl fun e he => by simp [dec, (mem_erase.mp he).1]
  rw [hp, mul_assoc, mul_comm _ (n x)]
  have hf := Nat.factorial_succ (n x - 1)
  rw [Nat.sub_add_cancel h] at hf
  simp [dec,hf]

private theorem words_aux (m : ℕ) (n : Edge → ℕ) (hn : ∑ e, n e = m) :
    ∃ A : Finset (List Edge), A.card * denom n = m.factorial ∧
      ∀ l ∈ A, ∀ e, l.count e = n e := by
  induction m generalizing n with
  | zero =>
    have h : ∀ e, n e = 0 := fun e => sum_eq_zero_iff.mp hn e (mem_univ _)
    exact ⟨{[]}, by simp [denom,h], by simp [h]⟩
  | succ m ih =>
    have hset : ∀ x : Edge, ∃ A : Finset (List Edge), A.card * denom n = m.factorial * n x ∧
        ∀ l ∈ A, (∃ u, l = x :: u) ∧ ∀ e, l.count e = n e := by
      intro x
      by_cases hx : 0 < n x
      · have ht : ∑ e, dec n x e = m := Nat.succ.inj ((dec_total n x hx).trans hn)
        obtain ⟨A, hA, hcount⟩ := ih (dec n x) ht
        refine ⟨A.image (List.cons x), ?_, ?_⟩
        · rw [card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2),
            ← dec_denom n x hx, ← mul_assoc, hA]
        · intro l hl
          obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
          refine ⟨⟨u,rfl⟩, fun e => ?_⟩
          by_cases he : e = x
          · subst e
            simp [hcount u hu, dec, Nat.sub_add_cancel hx]
          · simp [hcount u hu, dec, he, Ne.symm he]
      · exact ⟨∅, by simp [Nat.eq_zero_of_not_pos hx], by simp⟩
    choose A hA hcount using hset
    have hd : (↑(univ : Finset Edge) : Set Edge).PairwiseDisjoint A := by
      intro x _ y _ hxy
      refine disjoint_left.mpr ?_
      intro l hl hl'
      obtain ⟨a,ha⟩ := (hcount x l hl).1
      obtain ⟨b,hb⟩ := (hcount y l hl').1
      exact hxy (List.cons.inj (ha.symm.trans hb)).1
    refine ⟨univ.biUnion A, ?_, ?_⟩
    · rw [card_biUnion hd, sum_mul]
      simp_rw [hA]
      rw [← mul_sum, hn, Nat.factorial_succ, mul_comm]
    · intro l hl
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hl
      exact (hcount x l hx).2

theorem words (n : Edge → ℕ) :
    ∃ A : Finset (List Edge), A.card * denom n = (∑ e, n e).factorial ∧
      ∀ l ∈ A, ∀ e, l.count e = n e := words_aux _ n rfl

end Kalai.Section.Tour
