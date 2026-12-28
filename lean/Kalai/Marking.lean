import Kalai.Finite

/-!
# Markings and recoverable outputs

A candidate output X determines its entire history along C, namely
X ⊓ C.get j at step j. Recording the rank increments of that history
describes precisely the permissible choices. In particular the same X
cannot belong to different markings of the same flag.
-/

noncomputable section
open scoped Classical

namespace Kalai.Grading

def shift (M : Finset ℕ) (a i : ℕ) : Finset ℕ := insert (a+1) (M.erase i)

structure Move (M : Finset ℕ) (a i : ℕ) : Prop where
  «prefix» : ∀ j, 0 < j → j ≤ a → j ∈ M
  gap : ∀ j, a < j → j < i → j ∉ M
  hit : i ∈ M

namespace Flag

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : ℕ} {g : Grading L r}

def traceStep (C : g.Flag) (M : Finset ℕ) (X : L) (j : ℕ) : Prop :=
  g.rk (X ⊓ C.get j) = g.rk (X ⊓ C.get (j-1)) + if j ∈ M then 1 else 0

private theorem trace_exists (C : g.Flag) (M : Finset ℕ) (k : ℕ) (hk : k ≤ r) :
    ∃ X, X ≤ C.get k ∧ ∀ j, 0 < j → j ≤ k → C.traceStep M X j := by
  induction k with
  | zero => exact ⟨⊥,bot_le,fun _ _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨X,hx,p⟩ := ih (by omega)
    have hl := C.strict (Nat.lt_succ_self _) hk
    by_cases h : k+1 ∈ M
    · obtain ⟨Y,hy,hy',hr,hb⟩ := g.escape hx (hx.trans hl.le) hl.not_ge
      have e : Y ⊓ C.get k = X := by
        refine le_antisymm ?_ (le_inf hy.le hx)
        by_contra hn
        have hlt := (le_inf hy.le hx).lt_of_ne (fun e => hn e.ge)
        have he := g.cover hlt inf_le_left hr
        exact hb (he ▸ (inf_le_right : Y ⊓ C.get k ≤ C.get k))
      have em (i : ℕ) (hi : i ≤ k) : Y ⊓ C.get i = X ⊓ C.get i := by
        rw [← e,inf_assoc,inf_eq_right.mpr (C.mono hi)]
      refine ⟨Y,hy',?_⟩
      intro j hj hj'
      rcases hj'.eq_or_lt with rfl | hlt
      · simpa [traceStep,h,inf_eq_left.mpr hy',e] using hr
      · unfold traceStep
        rw [em j (by omega),em (j-1) (by omega)]
        exact p j hj (by omega)
    · refine ⟨X,hx.trans hl.le,?_⟩
      intro j hj hj'
      rcases hj'.eq_or_lt with rfl | hlt
      · simp [traceStep,h,inf_eq_left.mpr hx,inf_eq_left.mpr (hx.trans hl.le)]
      exact p j hj (by omega)

variable [Fintype L]

def outputs (C : g.Flag) (M : Finset ℕ) : Finset L :=
  Finset.univ.filter fun X => ∀ j, 0 < j → j ≤ r → C.traceStep M X j

variable {M N : Finset ℕ} {C D : g.Flag} {X : L} {a i : ℕ}

@[simp] theorem mem_outputs : X ∈ C.outputs M ↔
    ∀ j, 0 < j → j ≤ r → C.traceStep M X j := by simp [outputs]

theorem outputs_pos (C : g.Flag) (M : Finset ℕ) : 0 < (C.outputs M).card := by
  obtain ⟨X,_,h⟩ := C.trace_exists M r le_rfl
  exact Finset.card_pos.mpr ⟨X,mem_outputs.mpr h⟩

theorem full_prefix (hx : X ∈ C.outputs M) (ha : a ≤ r)
    (hp : ∀ j, 0 < j → j ≤ a → j ∈ M) : C.get a ≤ X := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := ih (by omega) (fun j hj h' => hp j hj (by omega))
    have e := mem_outputs.mp hx (a+1) (by omega) ha
    unfold traceStep at e
    rw [ite_eq_left (hp _ (by omega) le_rfl),Nat.add_sub_cancel,
      inf_eq_right.mpr h,C.rank (by omega : a ≤ r)] at e
    exact (g.eq_rank inf_le_right (e.trans (C.rank ha).symm)).symm.le.trans inf_le_left

theorem empty_run (hx : X ∈ C.outputs M) (h : a ≤ i) (hi : i ≤ r)
    (hp : ∀ j, a < j → j ≤ i → j ∉ M) : X ⊓ C.get i = X ⊓ C.get a := by
  induction i, h using Nat.le_induction with
  | base => rfl
  | succ i hai ih =>
    have e := mem_outputs.mp hx (i+1) (by omega) hi
    unfold traceStep at e
    rw [ite_eq_right (hp _ (by omega) le_rfl),Nat.add_sub_cancel,Nat.add_zero] at e
    exact (g.eq_rank (inf_le_inf_left _ (C.mono (Nat.le_succ i))) e.symm).symm.trans
      (ih (by omega) (fun j hj h' => hp j hj (by omega)))

theorem outputs_get (hm : Move M a i) (ha : a < i) (hi : i ≤ r)
    (hx : X ∈ C.outputs (shift M a i)) : X ⊓ C.get i = C.get (a+1) := by
  have h := full_prefix hx (show a+1 ≤ r by omega) (by
    intro j hj h'
    by_cases he : j = a+1
    · simp [shift, he]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨by omega,hm.prefix j hj (by omega)⟩))
  rw [empty_run hx ha hi, inf_eq_right.mpr h]
  intro j hj h'
  simp only [shift,Finset.mem_insert,Finset.mem_erase]
  exact fun H => H.elim (fun _ => by omega) (fun p => hm.gap j (by omega) (by omega) p.2)

private theorem outputs_shifted (hm : Move M a i) (ha : a < i) (hi : i ≤ r)
    (he : X ⊓ C.get i = C.get (a+1))
    (ht : ∀ j, i < j → j ≤ r → C.traceStep (shift M a i) X j) :
    X ∈ C.outputs (shift M a i) := by
  have ht' (j : ℕ) (hj : j ≤ i) : X ⊓ C.get j = C.get (min (a+1) j) := by
    rw [← inf_eq_right.mpr (C.mono hj),← inf_assoc,he]
    rcases le_total (a+1) j with h | h
    · rw [min_eq_left h,inf_eq_left.mpr (C.mono h)]
    rw [min_eq_right h,inf_eq_right.mpr (C.mono h)]
  apply mem_outputs.mpr
  intro j hj hj'
  by_cases hlu : j ≤ i
  · unfold traceStep
    rw [ht' j hlu,ht' (j-1) (by omega),C.rank (show min (a+1) j ≤ r by omega),
      C.rank (show min (a+1) (j-1) ≤ r by omega)]
    by_cases hs : j ≤ a+1
    · have hmem : j ∈ shift M a i := by
        by_cases heq : j = a+1
        · simp [shift,heq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨by omega,hm.prefix j hj (by omega)⟩)
      rw [ite_eq_left hmem]; omega
    have hnot : j ∉ shift M a i := by
      simp only [shift,Finset.mem_insert,Finset.mem_erase]
      exact fun H => H.elim (fun _ => by omega) (fun p => hm.gap j (by omega) (by omega) p.2)
    rw [ite_eq_right hnot]; omega
  exact ht j (by omega) hj'

private theorem outputs_inc (hm : Move M a i) (ha : a < i) (hi : i ≤ r)
    (hd : D ∈ C.window a i) (he : D.get (a+1) = C.get (a+1)) :
    D.outputs (shift M a i) ⊆ C.outputs (shift M a i) := by
  intro X hx
  apply outputs_shifted hm ha hi
  · rw [← mem_window.mp hd i hi (.inr le_rfl),outputs_get hm ha hi hx,he]
  intro j hj h'
  have h := mem_outputs.mp hx j (by omega) h'
  unfold traceStep at h
  rw [mem_window.mp hd j h' (.inr hj.le),
    mem_window.mp hd (j-1) (by omega) (.inr (by omega))] at h
  exact h

theorem outputs_eq (hm : Move M a i) (ha : a < i) (hi : i ≤ r)
    (hd : D ∈ C.window a i) (he : D.get (a+1) = C.get (a+1)) :
    D.outputs (shift M a i) = C.outputs (shift M a i) :=
  Finset.Subset.antisymm (outputs_inc hm ha hi hd he)
    (outputs_inc hm ha hi (by rw [window_eq hd]; exact C.self_window _ _) he.symm)

/-- At the delayed step, any shifted output whose vertex escapes the
current old facet gives an output of the original marking. -/
theorem outputs_sub (hm : Move M a i) (ha : a < i) (hi : i ≤ r)
    (hd : D ∈ C.window a i) (he : ¬ D.get (a+1) ≤ C.get (i-1)) :
    D.outputs (shift M a i) ⊆ C.outputs M := by
  intro X hx
  have h₁ : X ⊓ C.get i = D.get (a+1) := by
    rw [← mem_window.mp hd i hi (.inr le_rfl), outputs_get hm ha hi hx]
  have ha' := mem_window.mp hd a (by omega) (.inl le_rfl)
  have h₂ : X ⊓ C.get (i-1) = C.get a := by
    rw [← inf_eq_right.mpr (C.mono (show i-1 ≤ i by omega)), ← inf_assoc, h₁]
    have hle : C.get a ≤ D.get (a+1) ⊓ C.get (i-1) :=
      le_inf (ha' ▸ D.mono (show a ≤ a+1 by omega)) (C.mono (by omega))
    refine (hle.eq_of_not_lt (fun h => he ?_)).symm
    have he' := g.cover h inf_le_left
      (by rw [D.rank (by omega : a+1 ≤ r),C.rank (by omega : a ≤ r)])
    exact he'.ge.trans inf_le_right
  have h₃ (j : ℕ) (hj : j < i) : X ⊓ C.get j = C.get (min a j) := by
    rw [← inf_eq_right.mpr (C.mono (show j ≤ i-1 by omega)),← inf_assoc,h₂]
    rcases le_total a j with h | h
    · rw [min_eq_left h,inf_eq_left.mpr (C.mono h)]
    rw [min_eq_right h,inf_eq_right.mpr (C.mono h)]
  apply mem_outputs.mpr
  intro j hj hr
  rcases lt_trichotomy j i with h|rfl|h
  · unfold traceStep
    rw [h₃ j h,h₃ (j-1) (by omega),C.rank (show min a j ≤ r by omega),
      C.rank (show min a (j-1) ≤ r by omega)]
    rcases le_or_gt j a with hj'|hj'
    · rw [ite_eq_left (hm.prefix j hj hj')]; omega
    rw [ite_eq_right (hm.gap j hj' h)]; omega
  · unfold traceStep
    rw [h₁,h₂,ite_eq_left hm.hit,D.rank (by omega : a+1 ≤ r),C.rank (by omega : a ≤ r)]
  have p := mem_outputs.mp hx j hj hr
  unfold traceStep at p
  rw [mem_window.mp hd j hr (.inr h.le),
    mem_window.mp hd (j-1) (by omega) (.inr (by omega))] at p
  simpa [traceStep,shift,show j ≠ a+1 by omega,h.ne'] using p

theorem output_ne_bot (hx : X ∈ C.outputs M) {j : ℕ} (hj : 0 < j)
    (hr : j ≤ r) (hm : j ∈ M) : X ≠ ⊥ := by
  have h := mem_outputs.mp hx j hj hr
  intro hX
  simp [traceStep,hm,hX] at h

theorem output_unique (hx : X ∈ C.outputs M) (hy : X ∈ C.outputs N)
    (hM : ∀ j ∈ M, 0 < j ∧ j ≤ r) (hN : ∀ j ∈ N, 0 < j ∧ j ≤ r) : M = N := by
  ext j
  by_cases hj : 0 < j ∧ j ≤ r
  · have h := mem_outputs.mp hx j hj.1 hj.2
    have k := mem_outputs.mp hy j hj.1 hj.2
    unfold traceStep at h k
    by_cases hm : j ∈ M <;> by_cases hn : j ∈ N <;> simp [hm, hn] at h k ⊢ <;> omega
  exact ⟨fun hm => False.elim (hj (hM j hm)),fun hn => False.elim (hj (hN j hn))⟩

private theorem decode_run (hx : X ∈ C.outputs M) (h : a ≤ i) (hi : i ≤ r)
    (hp : ∀ j, a < j → j ≤ i → j ∈ M) :
    C.get a ⊔ (X ⊓ C.get i) = C.get i := by
  induction i, h using Nat.le_induction with
  | base => exact sup_eq_left.mpr inf_le_right
  | succ i hai ih =>
    have h₁ := ih (by omega) (fun j hj h' => hp j hj (by omega))
    have e := mem_outputs.mp hx (i+1) (by omega) hi
    unfold traceStep at e
    rw [ite_eq_left (hp _ (by omega) le_rfl), Nat.add_sub_cancel] at e
    have h₂ : ¬ X ⊓ C.get (i+1) ≤ C.get i := by
      intro hl
      have := g.strict.monotone (le_inf (inf_le_left : X ⊓ C.get (i+1) ≤ X) hl)
      omega
    have h₃ : C.get i ≤ C.get a ⊔ (X ⊓ C.get (i+1)) := by
      rw [← h₁]
      exact sup_le_sup_left (inf_le_inf_left _ (C.mono (by omega))) _
    exact g.cover (h₃.lt_of_ne (fun he => h₂ (le_sup_right.trans he.ge)))
      (sup_le (C.mono (by omega)) inf_le_right)
      (by rw [C.rank hi,C.rank (by omega : i ≤ r)])

/-- A single output recovers every cut that ends an initial run
of marks in an interval with known endpoints. -/
theorem decode (hx : X ∈ C.outputs M) {m : ℕ} (ha : a ≤ m) (hb : m ≤ i)
    (hi : i ≤ r) (hp : ∀ j, a < j → j ≤ i → (j ∈ M ↔ j ≤ m)) :
    C.get a ⊔ (X ⊓ C.get i) = C.get m := by
  rw [empty_run hx hb hi (fun j hj h => fun hm =>
    hj.not_ge ((hp j (by omega) h).mp hm))]
  exact decode_run hx ha (by omega) (fun j hj h => (hp j hj (by omega)).mpr h)

end Flag
end Kalai.Grading
