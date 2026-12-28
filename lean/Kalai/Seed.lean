import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Markings realizing simultaneous block bounds

The second block supplies exactly as many marks as the first has steps.
The later marks may be chosen freely, subject only to their number.
-/

namespace Kalai

open Finset

theorem two_pools (x y t r : ℕ) (xy : x+y ≤ r) :
    ∃ S : Finset (Finset ℕ),
      S.card = Nat.choose y x * Nat.choose (r-(x+y)) t ∧
      ∀ M ∈ S, (∀ j ∈ M, 0 < j ∧ j ≤ r) ∧ M.card = t+x ∧
        ∀ j : ℕ, (M.filter (fun z => z ≤ j*y+x)).card ≤ j*y+x-y := by
  let A := Ioc x (x+y)
  let B := Ioc (x+y) r
  let S := A.powersetCard x ×ˢ B.powersetCard (t)
  have parts {a b : Finset ℕ} (p : (a,b) ∈ S) :
      (a ⊆ A ∧ a.card = x) ∧ (b ⊆ B ∧ b.card = t) := by
    simpa only [S,mem_product, mem_powersetCard] using p
  have disj : ∀ i ∈ A, i ∉ B := by
    intro i hi hj
    exact (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2
  refine ⟨S.image (fun p => p.1 ∪ p.2),?_,?_⟩
  · rw [card_image_of_injOn]
    · simp only [S, card_product, card_powersetCard,A,B,Nat.card_Ioc,Nat.add_sub_cancel_left]
    · rintro ⟨a,b⟩ p ⟨c,d⟩ q eq
      change a ∪ b = c ∪ d at eq
      obtain ⟨⟨aa,_⟩,⟨bb,_⟩⟩ := parts p
      obtain ⟨⟨ca,_⟩,⟨db,_⟩⟩ := parts q
      apply Prod.ext
      · ext i
        change i ∈ a ↔ i ∈ c
        have E := Finset.ext_iff.mp eq i
        rw [mem_union,mem_union] at E
        exact ⟨fun t => (E.mp (.inl t)).resolve_right (fun u => disj i (aa t) (db u)),
          fun t => (E.mpr (.inl t)).resolve_right (fun u => disj i (ca t) (bb u))⟩
      · ext i
        change i ∈ b ↔ i ∈ d
        have E := Finset.ext_iff.mp eq i
        rw [mem_union,mem_union] at E
        exact ⟨fun t => (E.mp (.inr t)).resolve_left (fun u => disj i (ca u) (bb t)),
          fun t => (E.mpr (.inr t)).resolve_left (fun u => disj i (aa u) (db t))⟩
  · intro M hM
    obtain ⟨⟨a,b⟩,p,rfl⟩ := mem_image.mp hM
    obtain ⟨⟨aa,ac⟩,⟨bb,bc⟩⟩ := parts p
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with u|u
      · obtain ⟨l,t⟩ := mem_Ioc.mp (aa u)
        exact ⟨by omega,t.trans xy⟩
      · obtain ⟨l,t⟩ := mem_Ioc.mp (bb u)
        exact ⟨by omega,t⟩
    · rw [card_union_of_disjoint (disjoint_left.mpr fun i hi hj => disj i (aa hi) (bb hj)),ac,bc,
        add_comm]
    · rintro (_|j)
      · have h : ((a ∪ b).filter (fun t => t ≤ 0*y+x)) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          obtain ⟨u,v⟩ := mem_filter.mp hi
          rcases mem_union.mp u with u|u
          · have := (mem_Ioc.mp (aa u)).1; omega
          · have := (mem_Ioc.mp (bb u)).1; omega
        rw [h,card_empty]
        exact Nat.zero_le _
      · have sub : ((a ∪ b).filter (fun t => t ≤ (j+1)*y+x)) ⊆
            a ∪ Ioc (x+y) ((j+1)*y+x) := by
          intro t ht
          obtain ⟨u,v⟩ := mem_filter.mp ht
          exact mem_union.mpr ((mem_union.mp u).imp_right (fun w => mem_Ioc.mpr
            ⟨(mem_Ioc.mp (bb w)).1,v⟩))
        apply (card_le_card sub).trans
        apply (card_union_le _ _).trans
        rw [ac,Nat.card_Ioc,Nat.succ_mul]
        omega

/-- Half of a symmetric subdivision consists of a block of size `x`
followed by `m` blocks of size `y`. There are no marks in the first
block and at least `y` skipped steps up to each subsequent endpoint. -/
theorem block_markings (x y m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (Finset ℕ),
      S.card = Nat.choose y x * Nat.choose (2*(m*y+x)-(x+y)) (m*y) ∧
      ∀ M ∈ S, (∀ j ∈ M, 0 < j ∧ j ≤ 2*(m*y+x)) ∧ M.card = m*y+x ∧
        ∀ j : ℕ, (M.filter (fun t => t ≤ j*y+x)).card ≤ j*y+x-y := by
  exact two_pools x y (m*y) (2*(m*y+x)) (by
    have := Nat.le_mul_of_pos_left y hm
    omega)

/-- Two pools of marks in one half of the eight-block subdivision. -/
theorem local_markings (s : ℕ) (hs : 0<s) :
    ∃ S : Finset (Finset ℕ), S.card = Nat.choose (2*s) s * Nat.choose (4*s) (2*s) ∧
      ∀ M ∈ S, (∀ j ∈ M, 0<j ∧ j≤7*s) ∧ M.card = 3*s ∧
        (M.filter (fun j => j ≤ s)).card = 0 ∧ (M.filter (fun j => j ≤ 3*s)).card ≤ s := by
  obtain ⟨S, hS, h⟩ := two_pools s (2*s) (2*s) (7*s) (by omega)
  rw [show 7*s-(s+2*s)=4*s by omega] at hS
  refine ⟨S,hS,?_⟩
  intro M hM
  obtain ⟨valid,card,bd⟩ := h M hM
  have first := bd 0
  have second := bd 1
  rw [show 0*(2*s)+s = s by omega] at first
  rw [show 1*(2*s)+s = 3*s by omega] at second
  exact ⟨valid, by omega, by omega, by omega⟩

end Kalai
