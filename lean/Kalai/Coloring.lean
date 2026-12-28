import Kalai.Realization
import Kalai.Skew
import Mathlib.Tactic.Linarith

/-!
# Coloring flag bases

At each step a greedy list of at most rank-many atoms suffices to
maximize any assigned score among escaping atoms. A generic vector
expressed in the resulting bases separates flags by both signs.
-/

noncomputable section
open scoped Classical
open Finset Module
namespace Kalai.Grading.Realization

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}
  {g : Grading L r} {E : Type*} [AddCommGroup E] [Module ℝ E]
  (h : Realization g E)

theorem card_labels (b : ℕ) :
    Fintype.card ((i : Fin b) → Fin (i.val+1)) = b.factorial := by
  rw [Fintype.card_pi,Nat.factorial_eq_prod_range_add_one]
  simp_rw [Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range (fun i => i+1) b

private theorem generic (T : Finset (E →ₗ[ℝ] ℝ)) :
    ∃ x : E, ∀ f ∈ T, f ≠ 0 → f x ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert f T _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases he : f = 0
    · subst f
      exact ⟨x,by simpa using hx⟩
    obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
      by_contra! u
      exact he (LinearMap.ext u)
    let B := (insert f T).image (fun q => -(q x)/q y)
    obtain ⟨t,ht⟩ := B.exists_notMem
    refine ⟨x+t • y,fun q hq hn hz => ?_⟩
    rw [map_add,map_smul,smul_eq_mul] at hz
    by_cases e : q y = 0
    · rw [e,mul_zero,add_zero] at hz
      rcases mem_insert.mp hq with rfl|hq
      · exact hy e
      · exact hx q hq hn hz
    apply ht
    refine mem_image.mpr ⟨q,hq,?_⟩
    exact (div_eq_iff e).mpr (by linarith only [hz])

private theorem pool (g : Grading L r) (w : L → ℝ) (Z Y P : L) (hz : Z ≤ P) (hp : P ≤ Y) :
    ∃ S : Finset L, S.card ≤ g.rk Y - g.rk P ∧ ∀ X, P ≤ X → X < Y →
      ∃ u ∈ S, Z ≤ u ∧ g.rk u = g.rk Z + 1 ∧ u ≤ Y ∧ ¬ u ≤ X ∧
        ∀ v, Z ≤ v → g.rk v = g.rk Z + 1 → v ≤ Y → ¬ v ≤ X → w v ≤ w u := by
  rcases hp.eq_or_lt with rfl|e
  · exact ⟨∅,by simp,fun _ a b => (b.not_ge a).elim⟩
  obtain ⟨u,hu,hY,hr,hn⟩ := g.escape hz (hz.trans hp) e.not_ge
  let T := univ.filter (fun v => Z ≤ v ∧ g.rk v = g.rk Z + 1 ∧ v ≤ Y ∧ ¬ v ≤ P)
  obtain ⟨a,ha,hw⟩ := T.exists_max_image w ⟨u,by simp [T,hu.le,hr,hY,hn]⟩
  obtain ⟨az,ar,ay,an⟩ := (mem_filter.mp ha).2
  have he : P < P ⊔ a := left_lt_sup.mpr an
  have hb := g.strict he
  have hc : P ⊔ a ≤ Y := sup_le hp ay
  obtain ⟨S,sc,hs⟩ := pool g w Z Y (P ⊔ a) (hz.trans le_sup_left) hc
  refine ⟨insert a S,?_,fun X px xy => ?_⟩
  · have := card_insert_le a S
    have := g.strict.monotone hc
    omega
  by_cases ax : a ≤ X
  · obtain ⟨b,hb,h⟩ := hs X (sup_le px ax) xy
    exact ⟨b,mem_insert_of_mem hb,h⟩
  refine ⟨a,mem_insert_self _ _,az,ar,ay,ax,fun v vz vr vy vx => hw v ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,vz,vr,vy,fun vp => vx (vp.trans px)⟩
termination_by g.rk Y - g.rk P
decreasing_by
  have := g.strict.monotone hc
  omega

private structure Picks (C : g.Flag) where
  atRank : Fin r → L
  mem (i : Fin r) : atRank i ≤ C.get (i.val+1)
  out (i : Fin r) : ¬ atRank i ≤ C.get i

section
omit [Fintype L]
private theorem Picks.injective {C : g.Flag} (s : Picks C) :
    Function.Injective s.atRank := by
  intro i j e
  rcases lt_trichotomy i j with l|u|l
  · exact (s.out j (e ▸ (s.mem i).trans (C.mono l))).elim
  · exact u
  · exact (s.out i (e.symm ▸ (s.mem j).trans (C.mono l))).elim

private theorem positive {x y : L} (hn : ¬ x ≤ y) : 0 < h.form y (h.vec x) :=
  lt_of_le_of_ne (h.nn x y) (Ne.symm (mt (h.zero x y).mp hn))

private theorem independent {C : g.Flag} (s : Picks C) :
    LinearIndependent ℝ (fun i => h.vec (s.atRank i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a eq i
  by_contra hi
  let T := univ.filter (fun j => a j ≠ 0)
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := T.max' ht
  have hk : a k ≠ 0 := (mem_filter.mp (T.max'_mem ht)).2
  have z := congrArg (h.form (C.get k)) eq
  rw [map_zero,map_sum,sum_eq_single k] at z
  · rw [map_smul,smul_eq_mul] at z
    exact (mul_ne_zero hk (h.positive (s.out k)).ne') z
  · intro j _ ne
    by_cases e : a j = 0
    · simp [e]
    have le : j ≤ k := T.le_max' j (mem_filter.mpr ⟨mem_univ _,e⟩)
    rw [map_smul,(h.zero _ _).mpr ((s.mem j).trans (C.mono (le.lt_of_ne ne))),smul_zero]
  · simp

variable [FiniteDimensional ℝ E] {C D : g.Flag}

private def bases (s : Picks C) : Basis (Fin r) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank' _ (h.independent s)
    ((Fintype.card_fin r).trans h.dim.symm)

private theorem evaluation (s : Picks C) (c : E) (X : L) :
    ∑ j, ((h.bases s).coord j c) * h.form X (h.vec (s.atRank j)) = h.form X c := by
  have eq := congrArg (h.form X) ((h.bases s).sum_repr c)
  rw [map_sum] at eq
  simp_rw [map_smul,smul_eq_mul] at eq
  have val : ⇑(h.bases s) = fun i => h.vec (s.atRank i) :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  simpa only [Basis.coord_apply,val] using eq

private theorem vanishes (s : Picks C) {X : L} (k : Fin r) (hx : X ≤ C.get k) :
    (h.bases s).coord k (h.vec X) = 0 := by
  let a := fun j => (h.bases s).coord j (h.vec X)
  by_contra hn
  let T := univ.filter (fun j => a j ≠ 0)
  have ht : T.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  let i := T.max' ht
  have hi : a i ≠ 0 := (mem_filter.mp (T.max'_mem ht)).2
  have le : k ≤ i := T.le_max' k (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have z := h.evaluation s (h.vec X) (C.get i)
  rw [(h.zero _ _).mpr (hx.trans (C.mono le)),sum_eq_single i] at z
  · exact (mul_ne_zero hi (h.positive (s.out i)).ne') z
  · intro j _ ne
    by_cases e : a j = 0
    · exact mul_eq_zero_of_left e _
    have ji : j ≤ i := T.le_max' j (mem_filter.mpr ⟨mem_univ _,e⟩)
    rw [(h.zero _ _).mpr ((s.mem j).trans (C.mono (ji.lt_of_ne ne))),mul_zero]
  · simp

private theorem coord_ne (s : Picks C) (t : Picks D) (k : Fin r)
    (hne : C.get k ≠ D.get k) (hup : C.get (k.val+1) = D.get (k.val+1)) :
    (h.bases s).coord k ≠ (h.bases t).coord k := by
  intro e
  have ne : ¬ C.get k ≤ D.get k := fun le => hne (g.eq_rank le
    ((C.rank k.isLt.le).trans (D.rank k.isLt.le).symm))
  apply (h.positive ne).ne'
  rw [← h.evaluation t (h.vec (C.get k)) (D.get k)]
  apply sum_eq_zero
  intro j _
  rcases lt_trichotomy j k with l|u|l
  · rw [(h.zero _ _).mpr ((t.mem j).trans (D.mono l)),mul_zero]
  · subst j
    rw [← e,h.vanishes s k le_rfl,zero_mul]
  · have h1 : C.get k ≤ D.get j :=
      (C.mono (Nat.le_succ k.val)).trans (hup.le.trans (D.mono l))
    rw [h.vanishes t j h1,zero_mul]

private theorem compare (s : Picks C) (t : Picks D) (k : Fin r) (c : E)
    (same : ∀ j, k ≤ j → s.atRank j = t.atRank j)
    (later : ∀ j, k < j → (h.bases s).coord j c = (h.bases t).coord j c)
    (lt : (h.bases s).coord k c < (h.bases t).coord k c) :
    ∃ j : Fin r, j < k ∧ 0 < (h.bases s).coord j c ∧ ¬ s.atRank j ≤ D.get k := by
  by_contra bad
  have step (j : Fin r) :
      (h.bases s).coord j c * h.form (D.get k) (h.vec (s.atRank j)) ≤
      (h.bases t).coord j c * h.form (D.get k) (h.vec (t.atRank j)) := by
    rcases lt_trichotomy j k with l|u|l
    · rw [(h.zero _ _).mpr ((t.mem j).trans (D.mono l)),mul_zero]
      by_cases e : s.atRank j ≤ D.get k
      · rw [(h.zero _ _).mpr e,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt (fun h => bad ⟨j,l,h,e⟩)) (h.nn _ _)
    · subst j
      rw [same k le_rfl]
      exact mul_le_mul_of_nonneg_right lt.le (h.nn _ _)
    rw [same j l.le,later j l]
  have pos := h.positive (t.out k)
  have strict := sum_lt_sum (s := univ) (fun i _ => step i)
    ⟨k,mem_univ _,by rw [same k le_rfl]; exact mul_lt_mul_of_pos_right lt pos⟩
  rw [h.evaluation,h.evaluation] at strict
  exact lt_irrefl _ strict

private theorem suffix (s : Picks C) (t : Picks D) (k : Fin r) (c : E)
    (same : ∀ j, k ≤ j → s.atRank j = t.atRank j)
    (eq : ∀ j : Fin r, k < j → C.get j = D.get j) :
    ∀ j, k < j → (h.bases s).coord j c = (h.bases t).coord j c := by
  intro j hj
  by_contra ne
  let T := univ.filter (fun i => k < i ∧ (h.bases s).coord i c ≠ (h.bases t).coord i c)
  have ht : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj,ne⟩⟩
  let i := T.max' ht
  obtain ⟨ki,neq⟩ := (mem_filter.mp (T.max'_mem ht)).2
  have later : ∀ a, i < a → (h.bases s).coord a c = (h.bases t).coord a c := by
    intro a ia
    by_contra hn
    exact ia.not_ge (T.le_max' a (mem_filter.mpr ⟨mem_univ _,ki.trans ia,hn⟩))
  rcases neq.lt_or_gt with l|l
  · obtain ⟨a,ha,_,hn⟩ := h.compare s t i c (fun a ia => same a (ki.le.trans ia)) later l
    exact hn (((s.mem a).trans (C.mono ha)).trans (eq i ki).le)
  · obtain ⟨a,ha,_,hn⟩ := h.compare t s i c
      (fun a ia => (same a (ki.le.trans ia)).symm) (fun a ia => (later a ia).symm) l
    exact hn (((t.mem a).trans (D.mono ha)).trans (eq i ki).ge)

private theorem witness (s : Picks C) (t : Picks D) (k : Fin r) (c : E)
    (same : ∀ j, k ≤ j → s.atRank j = t.atRank j)
    (eq : ∀ j : Fin r, k < j → C.get j = D.get j)
    (lt : (h.bases s).coord k c < (h.bases t).coord k c) :
    ∃ j : Fin r, j < k ∧ 0 < (h.bases s).coord j c ∧ ∀ i, s.atRank j ≠ t.atRank i := by
  obtain ⟨j,hj,hp,hn⟩ := h.compare s t k c same (h.suffix s t k c same eq) lt
  refine ⟨j,hj,hp,fun i e => ?_⟩
  rcases lt_or_ge i k with l|u
  · exact hn (e.le.trans ((t.mem i).trans (D.mono l)))
  · exact hj.not_ge ((s.injective (e.trans (same i u).symm)).symm ▸ u)

include h in
private theorem generic_bases {I : Type*} [Fintype I] {F : I → g.Flag}
    (s : ∀ i, Picks (F i)) :
    ∃ c : E, ∀ i j k, (h.bases (s i)).coord k ≠ (h.bases (s j)).coord k →
      (h.bases (s i)).coord k c ≠ (h.bases (s j)).coord k c := by
  let f (a : I × I × Fin r) :=
    (h.bases (s a.1)).coord a.2.2 - (h.bases (s a.2.1)).coord a.2.2
  obtain ⟨c,hc⟩ := generic (univ.image f)
  refine ⟨c,fun i j k e h' => ?_⟩
  exact hc (f (i,j,k)) (mem_image_of_mem _ (mem_univ _))
    (sub_ne_zero.mpr e) (sub_eq_zero.mpr h')

end
variable [FiniteDimensional ℝ E] {b : ℕ}

/-- Atoms of the window interval, with the lower rank shifted to `a`. -/
def atomsOn (C : g.Flag) (a b : ℕ) : Finset L :=
  univ.filter (fun x => C.get a ≤ x ∧ g.rk x = a+1 ∧ x ≤ C.get (a+b))

variable {a : ℕ}

private theorem last_diff (C : g.Flag) (D F : ↥(C.window a (a+b))) (ne : D ≠ F) :
    ∃ k : Fin r, k.val < a+b ∧ D.val.get k ≠ F.val.get k ∧
    ∀ j : ℕ, k.val < j → j ≤ r → D.val.get j = F.val.get j := by
  have diff : ∃ i : ℕ, i ≤ r ∧ D.val.get i ≠ F.val.get i := by
    by_contra! hn
    exact ne (Subtype.ext (Flag.ext hn))
  let T := (range (r+1)).filter (fun i => D.val.get i ≠ F.val.get i)
  obtain ⟨i,hi,hd⟩ := diff
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩⟩
  let k := T.max' ht
  have hk : k ∈ T := T.max'_mem ht
  have kr := mem_range.mp (mem_filter.mp hk).1
  have kn := (mem_filter.mp hk).2
  have lt : k < r := by
    by_contra! hn
    exact kn (by rw [show k=r by omega,Flag.top,Flag.top])
  have kb : k < a+b := by
    by_contra! hn
    exact kn ((Flag.mem_window.mp D.property k lt.le (.inr hn)).trans
      (Flag.mem_window.mp F.property k lt.le (.inr hn)).symm)
  refine ⟨⟨k,lt⟩,kb,kn,fun j l u => ?_⟩
  by_contra jn
  exact (show k < j from l).not_ge (T.le_max' j (mem_filter.mpr ⟨mem_range.mpr (by omega),jn⟩))

private structure Plan (C : g.Flag) (a b : ℕ) (w : L → ℝ) where
  s (D : ↥(C.window a (a+b))) : Picks D.val
  f : ↥(C.window a (a+b)) → ((i : Fin b) → Fin (i.val+1))
  atom (D : ↥(C.window a (a+b))) (i : Fin r) (lo : a ≤ i.val) (hi : i.val < a+b) : (s D).atRank i ∈ atomsOn C a b
  score (D : ↥(C.window a (a+b))) (i : Fin r) (lo : a ≤ i.val) (hi : i.val < a+b) :
    w ((g.promote a (i.val+1) D.val).get (a+1)) ≤ w ((s D).atRank i)
  agree (D F : ↥(C.window a (a+b))) (eq : f D = f F) (i : Fin r)
    (e : D.val.get (i.val+1) = F.val.get (i.val+1)) :
    (s D).atRank i = (s F).atRank i

omit [Lattice L] [BoundedOrder L] [Fintype L] in
private theorem index_eq {S T : Finset L} {a b : L} (ha : a ∈ S) (hb : b ∈ T)
    (e : S = T) (eq : (S.equivFin ⟨a,ha⟩).val = (T.equivFin ⟨b,hb⟩).val) : a = b := by
  subst T
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext eq))

private def shift (hb : a+b ≤ r) (i : Fin b) : Fin r := ⟨a+i.val,by omega⟩

private theorem plan (C : g.Flag) (hb : a+b ≤ r) (w : L → ℝ) :
    Nonempty (Plan C a b w) := by
  choose P bound avail using fun Y : L => fun he : C.get a ≤ Y =>
    pool g w (C.get a) Y (C.get a) le_rfl he
  choose v hv hz hr hy hn hw using fun Y : L => fun he : C.get a ≤ Y =>
    fun X : L => fun hx : C.get a ≤ X => fun lt : X < Y => avail Y he X hx lt
  let I := ↥(C.window a (a+b))
  have ha (D : I) : C.get a = D.val.get a :=
    (Flag.mem_window.mp D.property a (by omega) (.inl le_rfl)).symm
  have step (D : I) (i : Fin r) : D.val.get i < D.val.get (i.val+1) :=
    D.val.strict (Nat.lt_succ_self i.val) i.isLt
  have incl (D : I) (i : Fin r) (hi : a ≤ i.val) : C.get a ≤ D.val.get i :=
    (ha D).le.trans (D.val.mono hi)
  let s (D : I) : Picks D.val := {
    atRank := fun i => if h : a ≤ i.val then
      v _ ((incl D i h).trans (step D i).le) _ (incl D i h) (step D i)
      else D.val.get (i.val+1)
    mem := by
      intro i
      split
      · exact hy _ _ _ _ _
      · exact le_rfl
    out := by
      intro i
      split
      · exact hn _ _ _ _ _
      · exact (step D i).not_ge }
  have mem (D : I) (i : Fin r) (l : a ≤ i.val) :
      (s D).atRank i ∈ P (D.val.get (i.val+1)) ((incl D i l).trans (step D i).le) := by
    simp only [s,dite_eq_left l]
    exact hv _ _ _ _ _
  let slot (D : I) (i : Fin r) (l : a ≤ i.val) : ℕ :=
    ((P _ _).equivFin ⟨(s D).atRank i,mem D i l⟩).val
  have small (D : I) (j : Fin b) :
      slot D (shift hb j) (Nat.le_add_right _ _) < j.val + 1 := by
    let i := shift hb j
    have h := bound (D.val.get (i.val+1))
      ((incl D i (Nat.le_add_right _ _)).trans (step D i).le)
    rw [D.val.rank i.isLt,C.rank (by omega : a ≤ r)] at h
    exact lt_of_lt_of_le (Fin.isLt _) (h.trans (by dsimp [i,shift];omega))
  let f (D : I) (j : Fin b) : Fin (j.val+1) :=
    ⟨slot D (shift hb j) (Nat.le_add_right _ _),small D j⟩
  refine ⟨⟨s,f,?_,?_,?_⟩⟩
  · intro D i lo hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_,((s D).mem i).trans ((D.val.mono hi).trans
      (Flag.mem_window.mp D.property _ hb (.inr le_rfl)).le)⟩
    · simp only [s,dite_eq_left lo]
      exact hz _ _ _ _ _
    · simp only [s,dite_eq_left lo]
      exact (hr _ _ _ _ _).trans (by rw [C.rank (by omega : a ≤ r)])
  · intro D i lo _
    have e : a < i.val+1 := by omega
    have hm := g.promote_mem D.val e i.isLt
    have hi : a+1 ≤ i.val+1 := e
    simp only [s,dite_eq_left lo]
    apply hw _ _ _ _ _
    · exact ((ha D).le.trans (Flag.mem_window.mp hm _ (by omega : a ≤ r) (.inl le_rfl)).ge).trans
        (Flag.mono _ (Nat.le_succ _))
    · rw [Flag.rank _ (hi.trans i.isLt),C.rank (by omega : a ≤ r)]
    · exact (Flag.mono _ hi).trans (Flag.mem_window.mp hm _ i.isLt (.inr le_rfl)).le
    · exact g.promote_escapes D.val e i.isLt
  · intro D F eq i e
    by_cases l : a ≤ i.val
    · by_cases u : i.val < a+b
      · let j : Fin b := ⟨i.val-a,by omega⟩
        have je : shift hb j = i := Fin.ext (Nat.add_sub_of_le l)
        have ee : slot D (shift hb j) (Nat.le_add_right _ _) =
            slot F (shift hb j) (Nat.le_add_right _ _) :=
          congrArg Fin.val (congrFun eq j)
        have sub : ∀ (q : Fin r) (h : a ≤ q.val), q = i →
            slot D q h = slot F q h → (s D).atRank i = (s F).atRank i := by
          rintro q h rfl he
          exact index_eq (mem D q h) (mem F q h) (by congr 1) he
        exact sub _ (Nat.le_add_right _ _) je ee
      have e' : D.val.get i = F.val.get i :=
        (Flag.mem_window.mp D.property i.val i.isLt.le (.inr (le_of_not_gt u))).trans
          (Flag.mem_window.mp F.property i.val i.isLt.le (.inr (le_of_not_gt u))).symm
      simp only [s,dite_eq_left l]
      congr 1
    · simpa only [s,dite_eq_right l] using e

include h in
/-- A factorial-size labeling and two complementary separating sets
of atoms in every rank window. The score comparison holds flag by flag. -/
theorem interval_coloring (C : g.Flag) (a b : ℕ) (hb : a+b ≤ r) (w : L → ℝ) :
    ∃ (f : ↥(C.window a (a+b)) → ((i : Fin b) → Fin (i.val+1)))
      (S A : ↥(C.window a (a+b)) → Finset ↥(atomsOn C a b)),
      (∀ i, A i ⊆ S i) ∧ (∀ i, (S i).card = b) ∧
      Skew.Separated f S A ∧ Skew.Separated f S (fun i => S i \ A i) ∧
      ∀ i, (∑ j ∈ Finset.range b, w ((g.promote a (a+j+1) i.val).get (a+1))) ≤
        ∑ v ∈ S i, w v.val := by
  obtain ⟨P⟩ := plan C hb w
  let I := ↥(C.window a (a+b))
  let u (i : I) (j : Fin b) : ↥(atomsOn C a b) :=
    ⟨(P.s i).atRank (shift hb j),P.atom i (shift hb j) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)⟩
  have inj (i : I) : Function.Injective (u i) := by
    intro j k eq
    have he : (P.s i).atRank (shift hb j) = (P.s i).atRank (shift hb k) :=
      congrArg Subtype.val eq
    exact Fin.ext (Nat.add_left_cancel (show a+j.val=a+k.val from
      congrArg (fun a : Fin r => a.val) ((P.s i).injective he)))
  obtain ⟨c,hc⟩ := h.generic_bases (F := fun i : I => i.val) P.s
  let S (i : I) := univ.image (u i)
  let A (i : I) := (univ.filter (fun j : Fin b =>
    0 < (h.bases (P.s i)).coord (shift hb j) c)).image (u i)
  have sep (x : E) (hx : ∀ i j k, (h.bases (P.s i)).coord k ≠ (h.bases (P.s j)).coord k →
      (h.bases (P.s i)).coord k x ≠ (h.bases (P.s j)).coord k x)
      (T : I → Finset ↥(atomsOn C a b))
      (ht : ∀ (i : I) (j : Fin b), 0 < (h.bases (P.s i)).coord (shift hb j) x →
        u i j ∈ T i) : Skew.Separated P.f S T := by
    intro D F ne eq
    obtain ⟨k,kb,kn,above⟩ := last_diff C D F ne
    have later (i : Fin r) (ki : k < i) : D.val.get i = F.val.get i :=
      above _ ki i.isLt.le
    have agree (i : Fin r) (ki : k ≤ i) : (P.s D).atRank i = (P.s F).atRank i :=
      P.agree D F eq i (above _ (Nat.lt_succ_of_le ki) i.isLt)
    have nd := hx D F k (h.coord_ne (P.s D) (P.s F) k kn
      (above _ (Nat.lt_succ_self _) k.isLt))
    rcases nd.lt_or_gt with lt|lt
    · obtain ⟨j,jk,hj,nj⟩ := h.witness (P.s D) (P.s F) k x agree later lt
      have lo : a ≤ j.val := by
        by_contra! jlow
        have e : D.val.get (j.val+1) = F.val.get (j.val+1) :=
          (Flag.mem_window.mp D.property _ j.isLt (.inl jlow)).trans
            (Flag.mem_window.mp F.property _ j.isLt (.inl jlow)).symm
        exact nj j (P.agree D F eq j e)
      let t : Fin b := ⟨j.val-a,by omega⟩
      have tj : shift hb t = j := Fin.ext (Nat.add_sub_of_le lo)
      refine .inl ⟨u D t,ht D t (by rw [tj]; exact hj),?_⟩
      intro hm
      obtain ⟨i,_,he⟩ := mem_image.mp hm
      apply nj (shift hb i)
      rw [← tj]
      exact congrArg Subtype.val he.symm
    · obtain ⟨j,jk,hj,nj⟩ := h.witness (P.s F) (P.s D) k x
        (fun i ki => (agree i ki).symm) (fun i ki => (later i ki).symm) lt
      have lo : a ≤ j.val := by
        by_contra! jlow
        have e : F.val.get (j.val+1) = D.val.get (j.val+1) :=
          (Flag.mem_window.mp F.property _ j.isLt (.inl jlow)).trans
            (Flag.mem_window.mp D.property _ j.isLt (.inl jlow)).symm
        exact nj j (P.agree F D eq.symm j e)
      let t : Fin b := ⟨j.val-a,by omega⟩
      have tj : shift hb t = j := Fin.ext (Nat.add_sub_of_le lo)
      refine .inr ⟨u F t,ht F t (by rw [tj]; exact hj),?_⟩
      intro hm
      obtain ⟨i,_,he⟩ := mem_image.mp hm
      apply nj (shift hb i)
      rw [← tj]
      exact congrArg Subtype.val he.symm
  refine ⟨P.f,S,A,fun i => image_mono (u i) (filter_subset _ _),?_,sep c hc A ?_,
    sep (-c) ?_ (fun i => S i \ A i) ?_,?_⟩
  · intro i
    rw [show S i = univ.image (u i) from rfl,card_image_of_injective _ (inj i),
      card_univ,Fintype.card_fin]
  · intro i j hj
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
  · intro i j k hn
    rw [map_neg,map_neg]
    exact mt neg_inj.mp (hc i j k hn)
  · intro i j hj
    rw [map_neg,neg_pos] at hj
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),fun hm => ?_⟩
    obtain ⟨t,ht,he⟩ := mem_image.mp hm
    have := inj i he
    subst t
    exact (mem_filter.mp ht).2.not_ge hj.le
  · intro i
    rw [show S i = univ.image (u i) from rfl,sum_image (inj i).injOn,
      ← Fin.sum_univ_eq_sum_range (fun j => w ((g.promote a (a+j+1) i.val).get (a+1))) b]
    exact sum_le_sum (fun j _ => P.score i (shift hb j) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _))

include h in
/-- A factorial-size labeling and two complementary separating sets
of atoms in every initial window. The score comparison holds flag by flag. -/
theorem window_coloring (C : g.Flag) (b : ℕ) (hb : b ≤ r) (_hp : 0 < b) (w : L → ℝ) :
    ∃ (f : ↥(C.window 0 b) → ((i : Fin b) → Fin (i.val+1)))
      (S A : ↥(C.window 0 b) → Finset ↥(C.atoms b)),
      (∀ i, A i ⊆ S i) ∧ (∀ i, (S i).card = b) ∧
      Skew.Separated f S A ∧ Skew.Separated f S (fun i => S i \ A i) ∧
      ∀ i, (∑ j ∈ Finset.range b, w ((g.promote 0 (j+1) i.val).get 1)) ≤
        ∑ v ∈ S i, w v.val := by
  have t := h.interval_coloring C 0 b (by omega) w
  have he : atomsOn C 0 b = C.atoms b := by simp [atomsOn,Flag.atoms]
  rw [he,Nat.zero_add] at t
  simpa only [Nat.zero_add] using t

end Kalai.Grading.Realization
