import Kalai.Routes
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod

/-! Maximal chains in the intervals [T,S] are obtained by choosing the order in
which the remaining positions enter. Their endpoints identify the interval. -/
noncomputable section
open Finset
namespace Kalai.Section

namespace Interval
variable {n : ℕ} {S T : Finset ℕ}

/-- Position `j` enters just after the rank assigned by the bijection `e`. -/
def grow (S T : Finset ℕ) (e : ↥(S \ T) ≃ Fin n) (i : Fin (n+1)) : Finset ℕ :=
  S.filter fun j => if hj : j ∈ S \ T then (e ⟨j, hj⟩).val < i.val else True

variable (e : ↥(S \ T) ≃ Fin n)

theorem mem (j : ↥(S \ T)) (i : Fin (n+1)) :
    j.val ∈ grow S T e i ↔ (e j).val < i.val := by
  simp only [grow, mem_filter, dite_eq_left j.property, (mem_sdiff.mp j.property).1, true_and]

theorem first (h : T ⊆ S) : grow S T e 0 = T := by
  ext j
  by_cases hj : j ∈ S \ T
  · simp only [mem e ⟨j,hj⟩, Fin.val_zero, Nat.not_lt_zero, (mem_sdiff.mp hj).2]
  simp only [grow, mem_filter, dite_eq_right hj, and_true]
  exact ⟨fun hjs => by_contra fun hjt => hj (mem_sdiff.mpr ⟨hjs,hjt⟩), fun hjt => h hjt⟩

theorem last : grow S T e (Fin.last n) = S := by
  ext j
  by_cases hj : j ∈ S \ T
  · rw [mem e ⟨j, hj⟩]
    exact iff_of_true (e _).isLt (mem_sdiff.mp hj).1
  simp only [grow, mem_filter, dite_eq_right hj, and_true]

theorem strict : StrictMono (grow S T e) := by
  intro i k hik
  have hik' : i.val < k.val := hik
  refine ⟨?_, ?_⟩
  · intro j hj
    by_cases h : j ∈ S \ T
    · exact (mem e ⟨j,h⟩ k).mpr (((mem e ⟨j,h⟩ i).mp hj).trans hik')
    simp only [grow, mem_filter, dite_eq_right h] at hj ⊢
    exact hj
  · let a : Fin n := ⟨i.val, by omega⟩
    obtain ⟨j,hj⟩ := e.surjective a
    intro h
    have hjk := (mem e j k).mpr (by rw [hj]; exact hik')
    have hji := (mem e j i).mp (h hjk)
    rw [hj] at hji
    exact (lt_irrefl i.val) hji

theorem unique {f : ↥(S \ T) ≃ Fin n} (h : grow S T e = grow S T f) : e = f := by
  ext j
  have he (i : Fin (n+1)) : (e j).val < i.val ↔ (f j).val < i.val := by
    rw [← mem e, ← mem f, h]
  have hf := he (f j).castSucc
  have hg := he (e j).castSucc
  simp only [Fin.val_castSucc] at hf hg
  omega

end Interval

open Kalai.Section.Interval in
theorem chains {M r J : ℕ} (A : Finset (Finset ℕ × Finset ℕ))
    (h : ∀ a ∈ A, Valid M r J a.1 a.2) :
    ∃ L : Finset (Fin (r-J+1) → Finset ℕ), L.card = A.card * (r-J).factorial ∧
      ∀ C ∈ L, StrictMono C ∧ ∃ a ∈ A, ∀ i, a.2 ⊆ C i ∧ C i ⊆ a.1 := by
  classical
  let idx (a : ↥A) : ↥(a.val.1 \ a.val.2) ≃ Fin (r-J) :=
    Fintype.equivFinOfCardEq (by
      have v := h a a.property
      rw [Fintype.card_coe, card_sdiff_of_subset v.sub, v.sizeS, v.sizeT])
  let c (u : ↥A × Equiv.Perm (Fin (r-J))) :=
    grow u.1.val.1 u.1.val.2 ((idx u.1).trans u.2)
  have inj : Function.Injective c := by
    rintro ⟨a,p⟩ ⟨b,q⟩ he
    change grow _ _ ((idx a).trans p) = grow _ _ ((idx b).trans q) at he
    have h0 := congrFun he 0
    have hl := congrFun he (Fin.last _)
    rw [first _ (h a a.property).sub, first _ (h b b.property).sub] at h0
    rw [last,last] at hl
    have hab : a = b := Subtype.ext (Prod.ext hl h0)
    subst b
    have heq := Interval.unique _ he
    congr 1
    ext i
    obtain ⟨j,rfl⟩ := (idx a).surjective i
    exact congrArg Fin.val (Equiv.congr_fun heq j)
  refine ⟨univ.image c, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_coe, Fintype.card_fin]
  intro C hC
  obtain ⟨⟨a,p⟩,_,rfl⟩ := mem_image.mp hC
  have mono := strict ((idx a).trans p)
  refine ⟨mono, a, a.property, fun i => ?_⟩
  have lo := mono.monotone (Fin.zero_le i)
  have hi := mono.monotone (Fin.le_last i)
  rw [first _ (h a a.property).sub] at lo
  rw [last] at hi
  exact ⟨lo,hi⟩

end Kalai.Section
