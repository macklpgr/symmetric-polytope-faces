import Kalai.Marking
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# Packing two marking families into one face

A fixed middle element B splits any face W into its meet and join with B.
Every pair X ≤ B ≤ Y occurs, by relative complementation. We use this for
outputs of two marking families on the opposite sides of B.
-/

noncomputable section
open scoped Classical
open Finset

namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ} (g : Grading L r)
include g

/-- Enlarge W without changing its meet with B until its join with B is Y. -/
private theorem enlarge {B Y W : L} (hb : B ≤ Y) (hw : W ≤ Y) :
    ∃ V : L, V ⊓ B = W ⊓ B ∧ V ⊔ B = Y := by
  by_cases h : Y ≤ W ⊔ B
  · exact ⟨W, rfl, le_antisymm (sup_le hw hb) h⟩
  obtain ⟨Z,hz,hzy,hr,he⟩ := g.escape le_sup_left hw h
  have hmeet : Z ⊓ (W ⊔ B) = W := by
    have hlo := le_inf hz.le (le_sup_left : W ≤ W ⊔ B)
    refine hlo.eq_of_not_lt (fun lt => he ?_) |>.symm
    have hz' := g.cover lt inf_le_left hr
    exact hz'.ge.trans inf_le_right
  obtain ⟨V,hv,hvy⟩ := enlarge hb hzy
  refine ⟨V,hv.trans ?_,hvy⟩
  rw [← hmeet, inf_assoc, inf_eq_right.mpr (show B ≤ W ⊔ B from le_sup_right)]
termination_by g.rk Y - g.rk W
decreasing_by
  have := g.strict hz
  have := g.strict.monotone hzy
  omega

theorem relative_complement {X B Y : L} (hx : X ≤ B) (hy : B ≤ Y) :
    ∃ W : L, W ⊓ B = X ∧ W ⊔ B = Y := by
  simpa only [inf_eq_left.mpr hx] using g.enlarge hy (hx.trans hy)

variable [Fintype L]

theorem pair_bound (B : L) (s : Finset L) (t : Finset Lᵒᵈ)
    (hs : ∀ X ∈ s, X ≠ ⊥ ∧ X ≤ B) (ht : ∀ Y ∈ t, B ≤ OrderDual.ofDual Y) :
    s.card * t.card ≤ Fintype.card L - 1 := by
  rw [← card_product, ← card_univ, ← card_erase_of_mem (mem_univ (⊥ : L))]
  apply card_le_card_of_surjOn (fun W => (W ⊓ B, OrderDual.toDual (W ⊔ B)))
  rintro ⟨X,Y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨W,hx',hy'⟩ := g.relative_complement (hs X hx).2 (ht Y hy)
  have hn : W ≠ ⊥ := by
    intro he
    exact (hs X hx).1 (by rw [← hx',he,bot_inf_eq])
  exact ⟨W, mem_erase.mpr ⟨hn,mem_univ _⟩, Prod.ext hx' (congrArg OrderDual.toDual hy')⟩

namespace Flag
variable {g}

theorem outputs_below {C : g.Flag} {M : Finset ℕ} {X : L} {b : ℕ}
    (hx : X ∈ C.outputs M) (hb : b ≤ r) (hm : ∀ j ∈ M, j ≤ b) :
    X ≤ C.get b := by
  have eq := empty_run hx hb le_rfl (fun j hj _ h => hj.not_ge (hm j h))
  rw [C.top,inf_top_eq] at eq
  exact eq.le.trans inf_le_right

theorem card_outputs_union (C : g.Flag) (S : Finset (Finset ℕ))
    (hS : ∀ M ∈ S, ∀ j ∈ M, 0 < j ∧ j ≤ r) :
    (S.biUnion C.outputs).card = ∑ M ∈ S, (C.outputs M).card := by
  apply card_biUnion
  intro M hm N hn hne
  exact disjoint_left.mpr fun _ hx hy =>
    hne (output_unique hx hy (hS M hm) (hS N hn))

/-- Lower and upper marking families may differ. The lower marks are
nonempty, so their common encoding cannot be the bottom face. -/
theorem local_bound_of_families (C : g.Flag) (D : g.dual.Flag)
    (S T : Finset (Finset ℕ)) {b : ℕ} (hb : b ≤ r)
    (he : D.get (r-b) = OrderDual.toDual (C.get b))
    (hne : ∀ M ∈ S, M.Nonempty)
    (hS : ∀ M ∈ S, ∀ j ∈ M, 0 < j ∧ j ≤ b)
    (hT : ∀ M ∈ T, ∀ j ∈ M, 0 < j ∧ j ≤ r-b) :
    (∑ M ∈ S, (C.outputs M).card) * (∑ M ∈ T, (D.outputs M).card) ≤
      Fintype.card L - 1 := by
  rw [← C.card_outputs_union S (fun M h j hj =>
        ⟨(hS M h j hj).1,(hS M h j hj).2.trans hb⟩),
      ← D.card_outputs_union T (fun M h j hj =>
        ⟨(hT M h j hj).1,(hT M h j hj).2.trans (Nat.sub_le _ _)⟩)]
  apply g.pair_bound (C.get b)
  · intro X hx
    obtain ⟨M,hm,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj⟩ := hne M hm
    exact ⟨output_ne_bot hx' (hS M hm j hj).1 ((hS M hm j hj).2.trans hb) hj,
      outputs_below hx' hb (fun k hk => (hS M hm k hk).2)⟩
  · intro Y hy
    obtain ⟨M,hm,hy'⟩ := mem_biUnion.mp hy
    change Y ≤ OrderDual.toDual (C.get b)
    rw [← he]
    exact outputs_below hy' (Nat.sub_le _ _) (fun k hk => (hT M hm k hk).2)

theorem local_bound (C : g.Flag) (D : g.dual.Flag) (S : Finset (Finset ℕ))
    {b : ℕ} (hb : b ≤ r) (he : D.get (r-b) = OrderDual.toDual (C.get b))
    (hne : ∀ M ∈ S, M.Nonempty)
    (hS : ∀ M ∈ S, ∀ j ∈ M, 0 < j ∧ j ≤ min b (r-b)) :
    (∑ M ∈ S, (C.outputs M).card) * (∑ M ∈ S, (D.outputs M).card) ≤
      Fintype.card L - 1 :=
  C.local_bound_of_families D S S hb he hne
    (fun M h j hj => ⟨(hS M h j hj).1, le_trans (hS M h j hj).2 (min_le_left _ _)⟩)
    (fun M h j hj => ⟨(hS M h j hj).1, le_trans (hS M h j hj).2 (min_le_right _ _)⟩)

end Flag
end Kalai.Grading
