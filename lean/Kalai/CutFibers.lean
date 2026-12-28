import Kalai.Cuts
import Mathlib.Data.Fintype.BigOperators

/-!
# Independent filling of the blocks between cuts

A flag having the prescribed cuts is equivalent to a choice of one
filling in each window. The two endpoints of each window stay fixed.
-/

noncomputable section
open Finset
open scoped Classical

namespace Kalai.Grading.Flag

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ} {g : Grading L r}
  {C D : g.Flag} {a b : ℕ}

private theorem patch (C D : g.Flag) (a b : ℕ)
    (ha : C.get a = D.get a) (hb : C.get b = D.get b) :
    ∃ E ∈ C.window a b, ∀ j, a ≤ j → j ≤ b → j ≤ r → E.get j = D.get j := by
  let f := fun j => if a ≤ j ∧ j ≤ b then D.get j else C.get j
  have hm (j : ℕ) (_ : j < r) : f j ≤ f (j+1) := by
    unfold f
    split_ifs with hj hk hk
    · exact D.mono (by omega)
    · have h : j = b := by omega
      rw [h, ← hb]
      exact C.mono (by omega)
    · have h : j+1 = a := by omega
      rw [h, ← ha]
      exact C.mono (by omega)
    · exact C.mono (by omega)
  have he (j : ℕ) (hj : j ≤ r) : g.rk (f j) = j := by
    unfold f
    split
    · exact D.rank hj
    · exact C.rank hj
  refine ⟨ofFun f hm he, mem_window.mpr ?_, ?_⟩
  · intro j hj h
    rw [ofFun_get hj]
    unfold f
    split
    · rcases (show j = a ∨ j = b by omega) with rfl|rfl
      · exact ha.symm
      · exact hb.symm
    · rfl
  · intro j h1 h2 h3
    rw [ofFun_get h3]
    exact ite_eq_left ⟨h1,h2⟩

/-- The fiber of the cut chain, as a set of complete flags. -/
def cutFiber (C : g.Flag) (c : ℕ → ℕ) (k : ℕ) :=
  univ.filter (fun D : g.Flag => ∀ j, j ≤ k → D.get (c j) = C.get (c j))

variable {c : ℕ → ℕ} {k : ℕ}

@[simp] theorem mem_cutFiber :
    D ∈ C.cutFiber c k ↔ ∀ j, j ≤ k → D.get (c j) = C.get (c j) := by simp [cutFiber]

private theorem covered (h₀ : c 0 = 0) {i : ℕ} (hi : i ≤ c k) (hk : 0 < k) :
    ∃ j < k, c j ≤ i ∧ i ≤ c (j+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : c k ≤ i
    · exact ⟨k,by omega,h,hi⟩
    have hp : 0 < k := by
      by_contra! hn
      rw [show k = 0 by omega, h₀] at h
      omega
    obtain ⟨j,hj,hj'⟩ := ih (le_of_not_ge h) hp
    exact ⟨j,by omega,hj'⟩

private theorem assemble (hc : Monotone c) (hk : c k ≤ r)
    (f : (j : Fin k) → ↥(C.window (c j) (c (j.val+1)))) :
    ∃ D ∈ C.cutFiber c k, ∀ j : Fin k, ∀ i, c j ≤ i → i ≤ c (j.val+1) →
      D.get i = (f j).val.get i := by
  induction k with
  | zero =>
    exact ⟨C, mem_cutFiber.mpr fun _ _ => rfl, fun j => Fin.elim0 j⟩
  | succ k ih =>
    have hk' : c k ≤ r := (hc (Nat.le_succ k)).trans hk
    obtain ⟨D,hD,hd⟩ := ih hk' (fun j => f j.castSucc)
    let A := f ⟨k,Nat.lt_succ_self k⟩
    have ha : C.get (c k) = A.val.get (c k) :=
      (mem_window.mp A.property _ hk' (.inl le_rfl)).symm
    have hb : C.get (c (k+1)) = A.val.get (c (k+1)) :=
      (mem_window.mp A.property _ hk (.inr le_rfl)).symm
    have H : D.get (c k) = C.get (c k) := mem_cutFiber.mp hD k le_rfl
    obtain ⟨E,hE,he⟩ := patch A.val D 0 (c k) (by simp) (ha.symm.trans H.symm)
    refine ⟨E,mem_cutFiber.mpr ?_,?_⟩
    · intro j hj
      by_cases h : j ≤ k
      · rw [he _ (Nat.zero_le _) (hc h) ((hc h).trans hk')]
        exact mem_cutFiber.mp hD _ h
      rw [show j = k+1 by omega, mem_window.mp hE _ hk (.inr (hc (Nat.le_succ k))),hb]
    · intro j i h₁ h₂
      by_cases h : j.val < k
      · have hl : i ≤ c k := h₂.trans (hc h)
        rw [he i (Nat.zero_le _) hl (hl.trans hk')]
        exact hd ⟨j.val,h⟩ i h₁ h₂
      have e : j = ⟨k,Nat.lt_succ_self k⟩ := Fin.ext (by simp; omega)
      subst j
      exact mem_window.mp hE i (h₂.trans hk) (.inr h₁)


/-- Number of flags having a prescribed cut chain. -/
theorem card_cutFiber (C : g.Flag) (hc : Monotone c) (h₀ : c 0 = 0)
    (hk : 0 < k) (hr : c k = r) :
    (C.cutFiber c k).card =
    ∏ j ∈ range k, (C.window (c j) (c (j+1))).card := by
  have hw (D : ↥(C.cutFiber c k)) (j : Fin k) :
      ∃ E ∈ C.window (c j) (c (j.val+1)), ∀ i, c j ≤ i → i ≤ c (j.val+1) → i ≤ r →
        E.get i = D.val.get i :=
    patch _ _ _ _ (mem_cutFiber.mp D.property j j.isLt.le).symm
      (mem_cutFiber.mp D.property _ j.isLt).symm
  let f : ↥(C.cutFiber c k) → ((j : Fin k) → ↥(C.window (c j) (c (j.val+1)))) :=
    fun D j => ⟨(hw D j).choose, (hw D j).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro D E h
    apply Subtype.ext
    apply ext
    intro i hi
    obtain ⟨j,hj,ha,hb⟩ := covered h₀ (hi.trans_eq hr.symm) hk
    let t : Fin k := ⟨j,hj⟩
    have hf : (f D t).val.get i = (f E t).val.get i := by rw [h]
    exact ((hw D t).choose_spec.2 _ ha hb hi).symm.trans
      (hf.trans ((hw E t).choose_spec.2 _ ha hb hi))
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨D,hD,hd⟩ := assemble hc hr.le u
    let d : ↥(C.cutFiber c k) := ⟨D,hD⟩
    refine ⟨d,?_⟩
    funext j
    apply Subtype.ext
    apply ext
    intro i hi
    by_cases h : c j ≤ i ∧ i ≤ c (j.val+1)
    · exact ((hw d j).choose_spec.2 i h.1 h.2 hi).trans (hd j _ h.1 h.2)
    have h' : i ≤ c j ∨ c (j.val+1) ≤ i := by omega
    exact (mem_window.mp (f d j).property i hi h').trans
      (mem_window.mp (u j).property i hi h').symm
  have e := Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  rw [Fintype.card_coe, Fintype.card_pi] at e
  simp only [Fintype.card_coe] at e
  exact e.trans (Fin.prod_univ_eq_prod_range
    (fun j => (C.window (c j) (c (j+1))).card) k)

end Kalai.Grading.Flag

