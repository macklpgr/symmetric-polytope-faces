import Mathlib.Data.Finset.Sigma
import Kalai.Marking
import Kalai.Entropy
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# The weighted single move

This is the argument of Bondarenko and Poliakova, Proposition C and
the first part of the proof of Proposition B. We work on complete flags.
A window fixes the exterior of an interval. In place of conditional
probabilities we sum contributions over equivalence classes.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r : ℕ} {g : Grading L r} {a i q : ℕ} {M : Finset ℕ}

/-- Each output carries a nonempty set of labels. Across the move the labels
depend only on the exterior of its window. -/
structure Labels (g : Grading L r) (α : Type*) (a i : ℕ) where
  set : g.Flag → L → Finset α
  pos : ∀ C X, 0 < (set C X).card
  eq : ∀ {C D}, D ∈ C.window a i → set D = set C

namespace Flag
variable {α : Type*} (p : Labels g α a i)

def options (C : g.Flag) (M : Finset ℕ) : Finset (Σ _ : L, α) :=
  (C.outputs M).sigma (p.set C)

theorem options_pos (C : g.Flag) (M : Finset ℕ) : 0 < (C.options p M).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (C.outputs_pos M)
  obtain ⟨t,ht⟩ := card_pos.mp (p.pos C x)
  exact card_pos.mpr ⟨⟨x,t⟩,mem_sigma.mpr ⟨hx,ht⟩⟩


/-- All choices of old flag with prescribed exterior whose last facet
misses the new first vertex. -/
private def candidates (C : g.Flag) (a i : ℕ) :=
  (C.window a i).filter (fun E => ¬ C.get (a+1) ≤ E.get (i-1))

private theorem has_min (C : g.Flag) (M : Finset ℕ) (ha : a < i) (hi : i ≤ r) :
    ∃ E ∈ C.candidates a i, ∀ D ∈ C.candidates a i,
      (E.options p M).card ≤ (D.options p M).card := by
  apply Finset.exists_min_image
  obtain ⟨D, rfl⟩ := (g.promote a i).surjective C
  refine ⟨D, mem_filter.mpr ⟨?_,g.promote_escapes D ha hi⟩⟩
  rw [window_eq (g.promote_mem D ha hi)]
  exact D.self_window _ _

private def cost (M : Finset ℕ) (ha : a < i) (hi : i ≤ r) (C : g.Flag) : ℝ :=
  (((C.has_min p M ha hi).choose.options p M).card : ℝ)

private theorem cost_pos (C : g.Flag) (M : Finset ℕ) (ha : a < i) (hi : i ≤ r) :
    0 < cost p M ha hi C := Nat.cast_pos.mpr (options_pos p _ _)

private theorem cost_le {C E : g.Flag} (M : Finset ℕ) (ha : a < i) (hi : i ≤ r)
    (he : E ∈ C.candidates a i) : cost p M ha hi C ≤ (E.options p M).card :=
  Nat.cast_le.mpr ((C.has_min p M ha hi).choose_spec.2 E he)

private theorem cost_eq {C D : g.Flag} (M : Finset ℕ) (ha : a < i) (hi : i ≤ r)
    (hd : D ∈ C.window a i) (he : D.get (a+1) = C.get (a+1)) :
    cost p M ha hi D = cost p M ha hi C := by
  have eq : D.candidates a i = C.candidates a i := by
    unfold candidates
    rw [window_eq hd, he]
  apply le_antisymm
  · exact cost_le p M ha hi (eq.symm ▸ (C.has_min p M ha hi).choose_spec.1)
  · exact cost_le p M ha hi (eq ▸ (D.has_min p M ha hi).choose_spec.1)

/-- Distinct vertices contribute disjoint sets of delayed outputs. -/
private theorem distinct_outputs (E : g.Flag) (R : Finset g.Flag)
    (hm : Move M a i) (ha : a < i) (hi : i ≤ r)
    (hR : ∀ D ∈ R, E ∈ D.candidates a i)
    (hinj : Set.InjOn (fun D : g.Flag => D.get (a+1)) R) :
    ∑ D ∈ R, ((D.options p (shift M a i)).card : ℝ) ≤ (E.options p M).card := by
  have sub (D) (hd : D ∈ R) := mem_filter.mp (hR D hd)
  have hj (D) (hd : D ∈ R) {X} (hx : X ∈ D.options p (shift M a i)) :
      X.1 ⊓ E.get i = D.get (a+1) := by
    rw [mem_window.mp (sub D hd).1 i hi (.inr le_rfl), outputs_get hm ha hi (mem_sigma.mp hx).1]
  have hp : (R : Set g.Flag).PairwiseDisjoint (fun D => D.options p (shift M a i)) := by
    intro D hd F hf hne
    exact disjoint_left.mpr (fun _ hx hy => hne (hinj hd hf
      ((hj D hd hx).symm.trans (hj F hf hy))))
  rw [← Nat.cast_sum, ← card_biUnion hp, Nat.cast_le]
  apply card_le_card
  intro X hx
  obtain ⟨D, hd, h⟩ := mem_biUnion.mp hx
  have hw : D ∈ E.window a i := by
    rw [window_eq (sub D hd).1]
    exact D.self_window _ _
  refine mem_sigma.mpr ⟨outputs_sub hm ha hi hw (sub D hd).2 (mem_sigma.mp h).1, ?_⟩
  rw [← p.eq hw]
  exact (mem_sigma.mp h).2


/-- The vertices outside a cheapest missing facet cost at most one.
The remaining vertices belong to a strictly smaller face. -/
private theorem peel (C : g.Flag) (hm : Move M a i) (ha : a < i) (hi : i ≤ r)
    (G : L) (R : Finset g.Flag) (hA : C.get a ≤ G)
    (hR : R ⊆ C.window a i)
    (hG : ∀ D ∈ R, D.get (a+1) ≤ G)
    (hinj : Set.InjOn (fun D : g.Flag => D.get (a+1)) R) :
    ∑ D ∈ R, ((D.options p (shift M a i)).card : ℝ) / cost p M ha hi D ≤
      ((g.rk G - a : ℕ) : ℝ) := by
  rcases R.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨F,hF,hmn⟩ := R.exists_min_image (cost p M ha hi) h
  let E := (F.has_min p M ha hi).choose
  have hE : E ∈ F.candidates a i := (F.has_min p M ha hi).choose_spec.1
  have eC : E ∈ C.window a i := by
    rw [← window_eq (hR hF)]
    exact (mem_filter.mp hE).1
  let B := E.get (i-1)
  have sub : C.get a ≤ G ⊓ B := by
    apply le_inf hA
    rw [← mem_window.mp eC a (by omega) (.inl le_rfl)]
    exact E.mono (show a ≤ i-1 by omega)
  have lt : G ⊓ B < G := inf_lt_left.mpr
    (fun hn => (mem_filter.mp hE).2 ((hG F hF).trans hn))
  let pred := fun D : g.Flag => D.get (a+1) ≤ B
  have recu := C.peel hm ha hi (G ⊓ B) (R.filter pred) sub
    ((filter_subset _ _).trans hR)
    (fun D hd => le_inf (hG D (mem_filter.mp hd).1) (mem_filter.mp hd).2)
    (hinj.mono (by exact_mod_cast filter_subset pred R))
  have ho : ∀ D ∈ R.filter (fun D => ¬ pred D), E ∈ D.candidates a i := by
    intro D hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨by rw [window_eq (hR h1)]; exact eC, h2⟩
  have out := E.distinct_outputs p _ hm ha hi ho
    (hinj.mono (by exact_mod_cast filter_subset (fun D => ¬ pred D) R))
  rw [← sum_filter_add_sum_filter_not R pred]
  have pos := F.cost_pos p M ha hi
  have hout :
      ∑ D ∈ R with ¬pred D, ((D.options p (shift M a i)).card : ℝ) / cost p M ha hi D ≤ 1 := by
    refine le_trans (b := ∑ D ∈ R with ¬pred D,
      ((D.options p (shift M a i)).card : ℝ) / cost p M ha hi F) (sum_le_sum ?_) ?_
    · intro D hd
      exact div_le_div_of_nonneg_left (by positivity) pos (hmn D (mem_filter.mp hd).1)
    · simp only [div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv, div_le_iff₀ pos, one_mul]
      exact out
  apply (add_le_add recu hout).trans
  have hr := g.strict lt
  have hl := g.strict.monotone sub
  rw [C.rank (by omega : a ≤ r)] at hl
  exact_mod_cast (show g.rk (G ⊓ B) - a + 1 ≤ g.rk G - a by omega)
termination_by g.rk G
decreasing_by exact g.strict lt

private theorem fiber (C : g.Flag) {D : g.Flag} (hd : D ∈ C.window a q) (ha : a < q)
    (hq : q ≤ r) :
    (C.window a q).filter (fun E => E.get (a+1) = D.get (a+1)) = D.window (a+1) q := by
  rw [← window_eq hd]
  ext E
  simp only [mem_filter, mem_window]
  constructor
  · rintro ⟨h,e⟩ j hj h'
    by_cases he : j = a + 1
    · subst j; exact e
    · exact h j hj (by omega)
  · intro h
    exact ⟨fun j hj h' => h j hj (by omega), h _ (by omega) (.inl le_rfl)⟩

/-- Sum a normalized charge p over a window, counting each first vertex once. -/
private theorem charge (C : g.Flag) (hm : Move M a i) (ha : a < q) (hq : q ≤ i) (hi : i ≤ r) :
    ∑ D ∈ C.window a q, ((D.options p (shift M a i)).card : ℝ) /
      (cost p M (ha.trans_le hq) hi D * (D.window (a+1) q).card) ≤ ((q-a : ℕ) : ℝ) := by
  let v := fun D : g.Flag => D.get (a+1)
  let W := C.window a q
  have hs : Set.SurjOn v (↑W) (↑(W.image v)) := by
    intro y hy
    exact mem_image.mp hy
  obtain ⟨R,hR,hinj,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have sub : R ⊆ W := hR
  have hqr := hq.trans hi
  have hai := ha.trans_le hq
  have bd := C.peel p hm hai hi (C.get q) R (C.mono ha.le) (sub.trans (window_sub hq))
    (by
      intro D hd
      rw [← mem_window.mp (sub hd) q hqr (.inr le_rfl)]
      exact D.mono ha) hinj
  rw [C.rank hqr] at bd
  refine le_trans ?_ bd
  rw [← sum_fiberwise_of_maps_to (g := v) (t := W.image v)
    (fun D hD => mem_image_of_mem v hD), ← he, sum_image hinj]
  apply sum_le_sum
  intro D hD
  rw [show (C.window a q).filter (fun E => v E = v D) = D.window (a+1) q from
    C.fiber (sub hD) ha hqr]
  have hd := window_sub hq (sub hD)
  have pos : 0 < ((D.window (a+1) q).card : ℝ) := Nat.cast_pos.mpr (D.window_pos _ _)
  have hc := D.cost_pos p M hai hi
  have eq := C.fiber (sub hD) ha hqr
  refine le_of_eq (Eq.trans (sum_congr rfl (g := fun _ : g.Flag =>
    ((D.options p (shift M a i)).card : ℝ) /
    (cost p M hai hi D * (D.window (a+1) q).card)) ?_) ?_)
  · intro E hE
    obtain ⟨hew, heq⟩ := mem_filter.mp (eq.symm ▸ hE)
    have hew' : E ∈ D.window a i := by rw [window_eq hd]; exact window_sub hq hew
    rw [options,options, p.eq hew', outputs_eq hm hai hi hew' heq, cost_eq p M hai hi hew' heq, window_eq hE]
  · rw [sum_const, nsmul_eq_mul]
    field_simp


private theorem log_bound (C : g.Flag) (hm : Move M a i) (ha : a < q) (hq : q ≤ i) (hi : i ≤ r) :
    ∑ D ∈ C.window a q, (log (D.options p (shift M a i)).card + log (D.window a q).card) ≤
    ∑ D ∈ C.window a q, (log (cost p M (ha.trans_le hq) hi D) +
      log (D.window (a+1) q).card + log (q-a : ℕ)) := by
  have hai := ha.trans_le hq
  have hs : 0 < ((q-a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ha
  have hw (D : g.Flag) : 0 < ((D.options p (shift M a i)).card : ℝ) :=
    Nat.cast_pos.mpr (D.options_pos p _)
  have hl (D : g.Flag) : 0 < ((D.window a q).card : ℝ) := Nat.cast_pos.mpr (D.window_pos _ _)
  have hr (D : g.Flag) : 0 < ((D.window (a+1) q).card : ℝ) := Nat.cast_pos.mpr (D.window_pos _ _)
  have hc (D : g.Flag) := D.cost_pos p M hai hi
  have h := C.charge p hm ha hq hi
  have hh := sum_log_rel (C.window a q)
    (fun D => (D.options p (shift M a i)).card * ((D.window a q).card : ℝ))
    (fun D => cost p M hai hi D * (D.window (a+1) q).card * ((q-a : ℕ) : ℝ))
    (fun D _ => mul_pos (hw D) (hl D))
    (fun D _ => mul_pos (mul_pos (hc D) (hr D)) hs) (by
      apply le_trans (b := (∑ D ∈ C.window a q, ((D.options p (shift M a i)).card : ℝ) /
        (cost p M hai hi D * (D.window (a+1) q).card)) *
        (((C.window a q).card : ℝ) / ((q-a : ℕ) : ℝ)))
      · rw [sum_mul]
        apply sum_le_sum
        intro D hd
        rw [window_eq hd, div_mul_div_comm]
      · refine (mul_le_mul_of_nonneg_right h (div_pos (hl C) hs).le).trans ?_
        rw [mul_div_cancel₀ _ hs.ne'])
  simp_rw [log_mul (hw _).ne' (hl _).ne', log_mul (mul_pos (hc _) (hr _)).ne' hs.ne',
    log_mul (hc _).ne' (hr _).ne'] at hh
  exact hh

end Flag


variable (g) in
/-- One move of a mark with an arbitrary intermediate rank. -/
theorem labelled_move {α : Type*} {M : Finset ℕ} {a i q : ℕ} (p : Labels g α a i)
    (hm : Move M a i) (ha : a < q) (hq : q ≤ i) (hi : i ≤ r) :
    (∑ C : g.Flag, Real.log (C.options p (shift M a i)).card) +
      (∑ C : g.Flag, Real.log (C.window a q).card) ≤
    (∑ C : g.Flag, Real.log (C.options p M).card) +
      (∑ C : g.Flag, Real.log (C.window (a+1) q).card) +
      (g.flags:ℝ) * Real.log (q-a : ℕ) := by
  have hai := ha.trans_le hq
  have hb := sum_on_classes (fun C : g.Flag => C.window a q)
    (fun C => C.self_window _ _) (fun _ _ h => Flag.window_eq h)
    (fun D => log (D.options p (shift M a i)).card + log (D.window a q).card)
    (fun D => log (Flag.cost p M hai hi D) + log (D.window (a+1) q).card + log (q-a : ℕ))
    (fun C => C.log_bound p hm ha hq hi)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hb
  refine hb.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [← Equiv.sum_comp (g.promote a i) (fun C => log (Flag.cost p M hai hi C))]
  apply sum_le_sum
  intro C _
  exact Real.log_le_log (Flag.cost_pos p _ M hai hi)
    (Flag.cost_le p M hai hi (mem_filter.mpr ⟨by
      rw [Flag.window_eq (g.promote_mem C hai hi)]
      exact C.self_window _ _, g.promote_escapes C hai hi⟩))

end Kalai.Grading
