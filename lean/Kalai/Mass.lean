import Kalai.Branch

/-!
# Abundance is a nonnegative measure on rank intervals

The promoted atoms of all initial segments of a fixed flag give
independent rank increases in the sense needed for the counting bound.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r : ℕ} {g : Grading L r} {i j k l : ℕ}

namespace Flag

private theorem atom_frequency (C : g.Flag) (hik : i ≤ k) (hkl : k ≤ l) (hl : l ≤ r) :
    (l-i : ℕ) * (∑ D ∈ C.window i l, if D.get (i+1) ≤ C.get k then (1:ℝ) else 0)
      ≤ ((C.window i l).card : ℝ) * (k-i : ℕ) := by
  let W := C.window i l
  let f := fun D : g.Flag => if D.get (i+1) ≤ C.get k then (1:ℝ) else 0
  let b := fun t (D : g.Flag) => (g.rk (D.get t ⊓ C.get k) : ℝ)
  have H (t : ℕ) (hit : i ≤ t) (htl : t ≤ l) :
      ((t-i : ℕ) : ℝ) * (∑ D ∈ W, f D) + (W.card : ℝ) * i ≤ ∑ D ∈ W, b t D := by
    induction t, hit using Nat.le_induction with
    | base =>
      have e (D) (hD : D ∈ W) : (i:ℝ) = b i D := by
        unfold b
        rw [mem_window.mp hD _ (by omega) (.inl le_rfl),inf_eq_left.mpr (C.mono hik),
          C.rank (by omega : i ≤ r)]
      simpa using (sum_congr (s₁ := W) rfl e).le
    | succ t hit ih =>
      let p := g.promote i (t+1)
      have hm (D : g.Flag) : p D ∈ D.window i (t+1) :=
        g.promote_mem D (by omega) (by omega)
      have maps (D : g.Flag) (hd : D ∈ W) : p D ∈ W := by
        rw [show W = D.window i l from (window_eq hd).symm]
        exact window_sub htl (hm D)
      have he : W.image p = W := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr maps)
        exact (card_image_of_injective _ p.injective).ge
      have eq : (∑ D ∈ W, f D) = ∑ D ∈ W, f (p D) :=
        (congrArg (fun V => ∑ D ∈ V, f D) he.symm).trans (sum_image p.injective.injOn)
      have step (D : g.Flag) (_ : D ∈ W) : b t D + f (p D) ≤ b (t+1) D := by
        have le := inf_le_inf_right (C.get k) (D.mono (Nat.le_succ t))
        unfold f b
        split
        next h =>
          have hlt : D.get t ⊓ C.get k < D.get (t+1) ⊓ C.get k := by
            apply le.lt_of_not_ge
            intro hge
            have hle : (p D).get (i+1) ≤ D.get (t+1) := by
              rw [← mem_window.mp (hm D) _ (by omega) (.inr le_rfl)]
              exact (p D).mono (by omega)
            exact g.promote_escapes D (show i < t+1 by omega) (by omega)
              (((le_inf hle h).trans hge).trans inf_le_left)
          exact_mod_cast g.strict hlt
        next => simpa using Nat.cast_le (α := ℝ) |>.mpr (g.strict.monotone le)
      have hs := sum_le_sum step
      rw [sum_add_distrib, ← eq] at hs
      rw [show t+1-i = t-i+1 by omega, Nat.cast_add, Nat.cast_one]
      linarith only [ih (by omega), hs]
  have eq (D) (hd : D ∈ W) : b l D = (k:ℝ) := by
    unfold b
    rw [mem_window.mp hd _ hl (.inr le_rfl),inf_eq_right.mpr (C.mono hkl),C.rank (hkl.trans hl)]
  have hs := (H l (by omega) le_rfl).trans_eq (sum_congr rfl eq)
  rw [sum_const,nsmul_eq_mul] at hs
  rw [Nat.cast_sub hik, mul_sub]
  exact le_sub_iff_add_le.mpr hs

private theorem first_fiber (C : g.Flag) {D : g.Flag} (hd : D ∈ C.window i k)
    (hi : i < k) (hk : k ≤ r) :
    (C.window i k).filter (fun E => E.get (i+1) = D.get (i+1)) = D.window (i+1) k := by
  rw [← window_eq hd]
  ext E
  simp only [mem_filter, mem_window]
  constructor
  · rintro ⟨h,e⟩ t ht h'
    by_cases he : t = i + 1
    · subst t; exact e
    · exact h t ht (by omega)
  · intro h
    exact ⟨fun t ht h' => h t ht (by omega), h _ (by omega) (.inl le_rfl)⟩

private theorem atom_ratios (C : g.Flag) (hik : i < k) (hkl : k ≤ l) (hl : l ≤ r) :
    ((l-i : ℕ) : ℝ) * (∑ D ∈ C.window i k,
      ((D.window (i+1) l).card : ℝ) / (D.window (i+1) k).card)
      ≤ ((C.window i l).card : ℝ) * (k-i : ℕ) := by
  refine le_trans ?_ (C.atom_frequency hik.le hkl hl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let h := fun (D E : g.Flag) =>
    if D.get (i+1) = E.get (i+1) then (1:ℝ) / (D.window (i+1) k).card else 0
  have fold (D) (hd : D ∈ C.window i k) :
      ((D.window (i+1) l).card : ℝ) / (D.window (i+1) k).card =
        ∑ E ∈ C.window i l, h D E := by
    unfold h
    simp only [eq_comm (a := D.get (i+1)), ← sum_filter]
    rw [C.first_fiber (window_sub hkl hd) (hik.trans_le hkl) hl, sum_const,nsmul_eq_mul]
    ring
  rw [sum_congr rfl fold,sum_comm]
  apply sum_le_sum
  intro E _
  unfold h
  rw [← sum_filter]
  rcases ((C.window i k).filter (fun D => D.get (i+1) = E.get (i+1))).eq_empty_or_nonempty
    with e|⟨D,hD⟩
  · rw [e,sum_empty]
    split <;> simp
  obtain ⟨hd,he⟩ := mem_filter.mp hD
  have le : E.get (i+1) ≤ C.get k := by
    rw [← he, ← mem_window.mp hd _ (hkl.trans hl) (.inr le_rfl)]
    exact D.mono hik
  rw [ite_eq_left le, ← he, C.first_fiber hd hik (hkl.trans hl)]
  have pos : 0 < ((D.window (i+1) k).card : ℝ) := Nat.cast_pos.mpr (D.window_pos _ _)
  rw [sum_congr rfl (g := fun _ => (1:ℝ) / (D.window (i+1) k).card) (by
    intro F hf
    rw [window_eq hf]),sum_const,nsmul_eq_mul,mul_one_div,div_self pos.ne']

private theorem atom_log (C : g.Flag) (hik : i < k) (hkl : k ≤ l) (hl : l ≤ r) :
    (∑ D ∈ C.window i k,
      (log (D.window (i+1) l).card + log (D.window i k).card + log (l-i : ℕ))) ≤
    ∑ D ∈ C.window i k,
      (log (D.window (i+1) k).card + log (D.window i l).card + log (k-i : ℕ)) := by
  have wpos (D : g.Flag) (a b : ℕ) : 0 < ((D.window a b).card : ℝ) :=
    Nat.cast_pos.mpr (D.window_pos _ _)
  have p : 0 < ((l-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (hik.trans_le hkl)
  have q : 0 < ((k-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hik
  have bd := C.atom_ratios hik hkl hl
  have rel := sum_log_rel (C.window i k)
    (fun D => ((D.window (i+1) l).card : ℝ) * (D.window i k).card * ((l-i : ℕ) : ℝ))
    (fun D => ((D.window (i+1) k).card : ℝ) * (D.window i l).card * ((k-i : ℕ) : ℝ))
    (fun D _ => mul_pos (mul_pos (wpos D _ _) (wpos D _ _)) p)
    (fun D _ => mul_pos (mul_pos (wpos D _ _) (wpos D _ _)) q) (by
      have pos := mul_pos (wpos C i l) q
      refine le_trans (b := (((l-i : ℕ) : ℝ) * (∑ D ∈ C.window i k,
        ((D.window (i+1) l).card : ℝ) / (D.window (i+1) k).card)) *
        (((C.window i k).card : ℝ) / ((C.window i l).card * ((k-i : ℕ) : ℝ)))) ?_ ?_
      · rw [mul_sum,sum_mul]
        apply sum_le_sum
        intro D hd
        rw [window_eq hd,window_eq (window_sub hkl hd)]
        have hdpos := wpos D (i+1) k
        have hcpos := wpos C i l
        field_simp
        exact le_of_eq (by ring)
      · refine (mul_le_mul_of_nonneg_right bd (div_pos (wpos C _ _) pos).le).trans ?_
        rw [mul_div_cancel₀ _ pos.ne'])
  simp_rw [log_mul (mul_pos (wpos _ _ _) (wpos _ _ _)).ne' p.ne',
    log_mul (mul_pos (wpos _ _ _) (wpos _ _ _)).ne' q.ne',
    log_mul (wpos _ _ _).ne' (wpos _ _ _).ne'] at rel
  exact rel

end Flag

variable (g)

/-- Mean log of the number of interval flags divided by the simplex count. -/
def abundance (a b : ℕ) : ℝ :=
  g.winLog a b / g.flags - Real.log (b-a).factorial

private theorem atom_mass (hik : i < k) (hkl : k ≤ l) (hl : l ≤ r) :
    0 ≤ g.abundance i l - g.abundance (i+1) l - g.abundance i k + g.abundance (i+1) k := by
  have hf : 0 < (g.flags : ℝ) := Nat.cast_pos.mpr g.flags_pos
  have fact {a : ℕ} (ha : i < a) :
      log (a-i).factorial = log (a-i : ℕ) + log (a-(i+1)).factorial := by
    conv => lhs; rw [show a-i = a-(i+1)+1 by omega,Nat.factorial_succ,
      Nat.cast_mul,show a-(i+1)+1 = a-i by omega]
    exact log_mul (by exact_mod_cast (show a-i ≠ 0 by omega)) (by positivity)
  have hb := sum_on_classes (fun C : g.Flag => C.window i k)
    (fun C => C.self_window _ _) (fun _ _ h => Flag.window_eq h)
    (fun D => log (D.window (i+1) l).card + log (D.window i k).card + log (l-i : ℕ))
    (fun D => log (D.window (i+1) k).card + log (D.window i l).card + log (k-i : ℕ))
    (fun C => C.atom_log hik hkl hl)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hb
  change g.winLog (i+1) l + g.winLog i k + g.flags * log (l-i : ℕ) ≤
    g.winLog (i+1) k + g.winLog i l + g.flags * log (k-i : ℕ) at hb
  unfold abundance
  rw [fact (hik.trans_le hkl),fact hik]
  field_simp
  linarith only [hb]

/-- Positive mixed increment of mean log flag abundance. -/
theorem mass (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hl : l ≤ r) :
    0 ≤ g.abundance i l - g.abundance j l - g.abundance i k + g.abundance j k := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j _ ih => linarith only [ih (by omega),g.atom_mass hjk hkl hl]

theorem abund_short (h : j ≤ i+1) : g.abundance i j = 0 := by
  have he (C : g.Flag) : C.window i j = {C} := by
    ext D
    rw [Flag.mem_window,mem_singleton]
    exact ⟨fun p => Flag.ext (fun k hk => p _ hk (by omega)),by rintro rfl; simp⟩
  have fac : (j-i).factorial = 1 := by
    rcases (show j-i = 0 ∨ j-i = 1 by omega) with e|e <;> simp [e]
  simp [abundance,winLog,he,fac]

theorem abund_nonneg (hij : i ≤ j) (hj : j ≤ r) : 0 ≤ g.abundance i j := by
  induction j,hij using Nat.le_induction with
  | base => rw [g.abund_short (by omega : i ≤ i+1)]
  | succ j hij ih =>
    have h := g.mass hij le_rfl (Nat.le_succ j) hj
    rw [g.abund_short (le_refl (j+1)),g.abund_short (by omega : j ≤ j+1)] at h
    linarith only [h, ih (by omega)]

end Kalai.Grading
