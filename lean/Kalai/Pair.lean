import Kalai.Fine
import Kalai.ContinuousData

/-!
# Simultaneous recovery on both sides of a cut

Group a second flag by the meet and join of its selected face with the
middle face of a reference flag. The groups permit alternation of primal
and dual moves, with a fixed law on the output rank.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r : ℕ} {g : Grading L r} {s k f x y : ℕ}

namespace Flag

/-- Rank-k flags grouped by meet and join. -/
def group (C : g.Flag) (k x y : ℕ) (U : L) :=
  univ.filter (fun D : g.Flag => D.get k ⊓ C.get x = U ∧ C.get x ⊔ D.get k = C.get y)

def pairs (C : g.Flag) (k f x y : ℕ) := C.group k x y (C.get f)

private theorem pos_pairs (C : g.Flag) (hf : f ≤ x) (hx : x ≤ y) (hy : y ≤ r)
    (hk : k = f+(y-x)) : 0 < (C.pairs k f x y).card := by
  obtain ⟨⟨U,D⟩,h⟩ := card_pos.mp (C.fare_pos (Nat.zero_le r) le_rfl (runs f x y))
  obtain ⟨_,hD,h1,h2⟩ := fare_decode (Nat.zero_le f) hf hx hy le_rfl h
  simp only [bot,top,bot_sup_eq,inf_top_eq] at h1 h2
  apply card_pos.mpr
  refine ⟨D,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [hk,hD]
  exact ⟨h1,h2⟩

/-- Nonvertices can be assigned dummy labels. -/
private def groupLabels (g : Grading L r) (k f : ℕ) (hx : x < y) (hy : y ≤ r) :
    Labels g g.Flag f (x+1) where
  set C U := if 0 < (C.group k (x+1) y U).card then C.group k (x+1) y U else univ
  pos C U := by
    split
    · assumption
    · exact Fintype.card_pos
  eq := by
    intro C D hd
    funext U
    have e : D.group k (x+1) y U = C.group k (x+1) y U := by
      ext F
      simp only [group,mem_filter,mem_window.mp hd _ hy (.inr hx),
        mem_window.mp hd _ (by omega : x+1 ≤ r) (.inr le_rfl)]
    simp only [e]

private theorem label_correct (C : g.Flag) (hf : f ≤ x) (hx : x < y) (hy : y ≤ r)
    (hk : k = f+(y-x)) {U : L} (hu : U ∈ C.outputs (runs f x (x+1))) :
    (groupLabels g k f hx hy).set C U = C.group k (x+1) y U := by
  have ha : C.get f ≤ U := full_prefix hu (by omega)
    (fun t ht ht' => mem_runs.mpr (.inl ⟨ht,ht'⟩))
  have hb : U ≤ C.get (x+1) := outputs_below hu (by omega) (by
    intro t ht
    rw [mem_runs] at ht
    omega)
  have hp : 0 < (C.tickets f (x+1) U).card :=
    (pricing g (a:=f) le_rfl (b:=x+1) le_rfl (by omega) (by omega)).pos C U
  rw [tickets,ite_eq_left ⟨ha,hb⟩,C.run_rank hf (Nat.le_succ x) (by omega) hu,
    show x.succ-x=1 by omega] at hp
  obtain ⟨E,he⟩ := card_pos.mp hp
  obtain ⟨hw,hU⟩ := mem_filter.mp he
  have h := E.pos_pairs (k:=k) (f:=f+1) (x:=x+1) (by omega) (by omega) hy (by omega)
  have e : E.pairs k (f+1) (x+1) y = C.group k (x+1) y U := by
    ext D
    simp only [pairs,group,mem_filter,hU,mem_window.mp hw _ hy (.inr hx),
      mem_window.mp hw _ (by omega : x+1 ≤ r) (.inr le_rfl)]
  rw [e] at h
  exact ite_eq_left h

private theorem old_card (C : g.Flag) (hf : f ≤ x) (hx : x < y) (hy : y ≤ r)
    (hk : k = f+(y-x)) :
    (C.options (groupLabels g k f hx hy) (runs f x (x+1))).card ≤ (C.pairs k f x y).card := by
  let T := C.options (groupLabels g k f hx hy) (runs f x (x+1))
  have dec {U : L} {D : g.Flag} (h : Sigma.mk U D ∈ T) :
      D.get k ⊓ C.get (x+1) = U ∧ C.get (x+1) ⊔ D.get k = C.get y := by
    obtain ⟨hu,hd⟩ := mem_sigma.mp h
    rw [C.label_correct hf hx hy hk hu] at hd
    exact (mem_filter.mp hd).2
  refine card_le_card_of_injOn Sigma.snd ?_ ?_
  · rintro ⟨U,D⟩ h
    have hu := (mem_sigma.mp h).1
    have m := decode hu (Nat.zero_le f) hf (by omega) (by intros; rw [mem_runs]; omega)
    have j' := decode hu (Nat.le_succ x) (show x+1 ≤ r by omega) le_rfl
      (by intros; rw [mem_runs]; omega)
    simp only [bot,bot_sup_eq] at m
    simp only [top,inf_top_eq] at j'
    obtain ⟨d1,d2⟩ := dec h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · change D.get k ⊓ C.get x = _
      rw [← m,← d1,inf_assoc,inf_eq_right.mpr (C.mono (Nat.le_succ x))]
    · change C.get x ⊔ D.get k = _
      rw [← d2,← j',sup_assoc,sup_eq_right.mpr (show U ≤ D.get k from d1 ▸ inf_le_left)]
  · rintro ⟨U,D⟩ h ⟨V,E⟩ h' e
    change D = E at e
    subst E
    rw [(dec h).1.symm.trans (dec h').1]

private theorem new_card (C : g.Flag) (hf : f ≤ x) (hx : x < y) (hy : y ≤ r)
    (hk : k = f+(y-x)) :
    (C.pairs k (f+1) (x+1) y).card ≤
      (C.options (groupLabels g k f hx hy) (runs (f+1) (x+1) (x+1))).card := by
  have h : C.get (f+1) ∈ C.outputs (runs (f+1) (x+1) (x+1)) := by
    obtain ⟨U,hU⟩ := card_pos.mp (C.outputs_pos (runs (f+1) (x+1) (x+1)))
    have e : C.get (f+1) = U := le_antisymm
      (full_prefix hU (by omega) (fun t h h' => mem_runs.mpr (.inl ⟨h,h'⟩)))
      (outputs_below hU (by omega) (by intro t ht; rw [mem_runs] at ht;omega))
    rw [e]
    exact hU
  have pos := C.pos_pairs (k:=k) (f:=f+1) (x:=x+1) (by omega) (by omega) hy (by omega)
  refine card_le_card_of_injOn (fun D => ⟨C.get (f+1),D⟩) ?_
    (fun _ _ _ _ he => congrArg Sigma.snd he)
  intro D hd
  unfold pairs at pos
  exact mem_sigma.mpr ⟨h,by simp only [groupLabels,ite_eq_left pos];exact hd⟩

end Flag

variable (g)
open Kalai.Grading.Flag

def pairLog (k f x y : ℕ) :=
  (∑ C : g.Flag, log (C.pairs k f x y).card) / g.flags

private theorem pair_move (hf : f ≤ x) (hx : x < y) (hy : y ≤ r) (hk : k = f+(y-x)) :
    g.pairLog k (f+1) (x+1) y + (g.abundance f (x+1) - g.abundance (f+1) (x+1))
      ≤ g.pairLog k f x y := by
  have mv : Move (runs f x (x+1)) f (x+1) := by
    constructor
    · intro t ht ht'
      exact mem_runs.mpr (.inl ⟨ht,ht'⟩)
    · intro t ht ht'
      rw [mem_runs];omega
    · rw [mem_runs];omega
  have eq : shift (runs f x (x+1)) f (x+1) = runs (f+1) (x+1) (x+1) := by
    ext t
    simp only [shift,mem_insert,mem_erase,mem_runs]
    omega
  let p := groupLabels g k f hx hy
  have z := g.labelled_move p mv (by omega : f < x+1) le_rfl (by omega)
  rw [eq] at z
  have old : (∑ C : g.Flag, log (C.options p (runs f x (x+1))).card) ≤
      ∑ C : g.Flag, log (C.pairs k f x y).card :=
    sum_le_sum fun C _ => log_le_log (Nat.cast_pos.mpr (C.options_pos p _))
      (Nat.cast_le.mpr (C.old_card hf hx hy hk))
  have new : (∑ C : g.Flag, log (C.pairs k (f+1) (x+1) y).card) ≤
      ∑ C : g.Flag, log (C.options p (runs (f+1) (x+1) (x+1))).card :=
    sum_le_sum fun C _ => log_le_log
      (Nat.cast_pos.mpr (C.pos_pairs (by omega) (by omega) hy (by omega)))
      (Nat.cast_le.mpr (C.new_card hf hx hy hk))
  have hF : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  have fac : log (x+1-f).factorial = log (x+1-f : ℕ) + log (x+1-(f+1)).factorial := by
    conv => lhs; rw [show x+1-f = x+1-(f+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,
      show x+1-(f+1)+1 = x+1-f by omega]
    exact log_mul (by exact_mod_cast (show x+1-f ≠ 0 by omega)) (by positivity)
  unfold pairLog abundance winLog
  rw [fac]
  field_simp
  linarith only [z,new,old]

private theorem pair_reverse (hk : k ≤ r) (hf : f ≤ r) (hx : x ≤ r) (hy : y ≤ r) :
    g.dual.pairLog (r-k) (r-y) (r-x) (r-f) = g.pairLog k f x y := by
  unfold pairLog
  rw [g.flags_dual,← Equiv.sum_comp g.reverseFlag
    (fun D => log (D.pairs (r-k) (r-y) (r-x) (r-f)).card)]
  congr 1
  apply sum_congr rfl
  intro C _
  have h (D : g.Flag) : g.reverseFlag D ∈ (g.reverseFlag C).pairs (r-k) (r-y) (r-x) (r-f) ↔
      D ∈ C.pairs k f x y := by
    simp only [pairs,group,mem_filter,mem_univ,true_and,g.reverse_get _ (Nat.sub_le _ _),
      Nat.sub_sub_self hk,Nat.sub_sub_self hf,Nat.sub_sub_self hx,Nat.sub_sub_self hy]
    change (D.get k ⊔ C.get x = C.get y ∧ C.get x ⊓ D.get k = C.get f) ↔ _
    rw [sup_comm,inf_comm,and_comm]
  have e : (C.pairs k f x y).card =
      ((g.reverseFlag C).pairs (r-k) (r-y) (r-x) (r-f)).card := by
    refine card_bij (fun D _ => g.reverseFlag D)
      (fun D hd => (h D).mpr hd) (fun _ _ _ _ he => g.reverseFlag.injective he) ?_
    intro E he
    obtain ⟨D,rfl⟩ := g.reverseFlag.surjective E
    exact ⟨D,(h D).mp he,rfl⟩
  rw [e]

private theorem pair_dual_move (hf : f < x) (hx : x ≤ y) (hy : y ≤ r)
    (hk : k = f+(y-x)) :
    g.pairLog k f (x-1) (y-1) + (g.abundance (x-1) y - g.abundance (x-1) (y-1))
      ≤ g.pairLog k f x y := by
  have z := g.dual.pair_move (f:=r-y) (x:=r-x) (y:=r-f) (k:=r-k)
    (by omega) (by omega) (by omega) (by omega)
  rw [show r-x+1=r-(x-1) by omega,show r-y+1=r-(y-1) by omega,
    g.pair_reverse (by omega : k ≤ r) (by omega : f ≤ r)
      (by omega : x-1 ≤ r) (by omega : y-1 ≤ r),
    g.pair_reverse (by omega : k ≤ r) (by omega : f ≤ r) (by omega : x ≤ r) hy,
    g.abundance_reversed (Nat.sub_le _ _) (Nat.sub_le _ _),
    g.abundance_reversed (Nat.sub_le _ _) (Nat.sub_le _ _),
    Nat.sub_sub_self hy,Nat.sub_sub_self (by omega : y-1 ≤ r),
    Nat.sub_sub_self (by omega : x-1 ≤ r)] at z
  exact z

private theorem pair_both {f x y : ℕ} (hf : f ≤ x) (hx : x ≤ y) (hy : y ≤ r) (he : x-f = y-x) :
    g.pairLog x x x x + (g.abundance f (x+1) - g.abundance x (x+1)) +
      (g.abundance x y - g.abundance x x) ≤ g.pairLog x f x y := by
  rcases hf.eq_or_lt with e|e
  · subst f
    rw [show y=x by omega]
    simp
  have a := g.pair_move hf (by omega : x < y) hy (by omega : x=f+(y-x))
  have b := g.pair_dual_move (f:=f+1) (x:=x+1) (k:=x)
      (by omega) (by omega : x+1 ≤ y) hy (by omega)
  have c := pair_both (f:=f+1) (x:=x) (y:=y-1)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at b
  linarith only [a,b,c]
termination_by x-f
decreasing_by omega


private theorem all_window (C : g.Flag) : C.window 0 r = univ := by
  ext D
  simp only [Flag.mem_window,mem_univ,iff_true]
  intro j hj h
  rcases (show j = 0 ∨ j = r by omega) with rfl|rfl <;> simp

namespace Flag
variable {g}

private theorem pair_invoice (C : g.Flag) (k f x y : ℕ) :
    ∑ D ∈ C.slice 0 r x, ((D.pairs k f x y).card:ℝ) /
       (D.block 0 r x f y).card ≤ (C.window 0 r).card := by
  let S := C.slice 0 r x
  let W := (univ : Finset g.Flag)
  let R (D : g.Flag) := D.pairs k f x y
  let T (D : g.Flag) := D.block 0 r x f y
  have uniq {D E F : g.Flag} (hd : D ∈ S) (he : E ∈ S) (hdf : F ∈ R D)
      (hef : F ∈ R E) : D ∈ T E := by
    have h1 := (mem_filter.mp hdf).2
    have h2 := (mem_filter.mp hef).2
    have e : D ∈ E.slice 0 r x := by rw [slice_eq he];exact hd
    rw [(mem_filter.mp e).2] at h1
    exact mem_filter.mpr ⟨e,h1.1.symm.trans h2.1,h1.2.symm.trans h2.2⟩
  let pay (D F : g.Flag) := if F ∈ R D then ((T D).card : ℝ)⁻¹ else 0
  have row (D) (_hd : D ∈ S) :
      ((D.pairs k f x y).card:ℝ) / (T D).card = ∑ F ∈ W, pay D F := by
    have e : W.filter (fun F => F ∈ R D) = R D :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr (subset_univ _))
    unfold pay
    rw [← sum_filter,e,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have col (F) : ∑ D ∈ S, pay D F ≤ 1 := by
    let U := S.filter (fun D => F ∈ R D)
    rw [show ∑ D ∈ S, pay D F = ∑ D ∈ U, ((T D).card : ℝ)⁻¹ from (sum_filter _ _).symm]
    rcases U.eq_empty_or_nonempty with e|⟨E,hE⟩
    · simp [e]
    obtain ⟨he,hef⟩ := mem_filter.mp hE
    have su : U ⊆ T E := fun D hd =>
      uniq (mem_filter.mp hd).1 he (mem_filter.mp hd).2 hef
    have pos : 0 < ((T E).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨E,uniq he he hef hef⟩)
    rw [sum_congr rfl (g := fun _ => ((T E).card:ℝ)⁻¹) (fun D hd =>
      by unfold T;rw [block_eq (su hd)]),sum_const,nsmul_eq_mul,← div_eq_mul_inv,
      div_le_iff₀ pos,one_mul]
    exact Nat.cast_le.mpr (card_le_card su)
  rw [all_window, sum_congr rfl row, sum_comm]
  exact (sum_le_sum (fun F (_ : F ∈ W) => col F)).trans (by simp [W])

private theorem pair_log_invoice (C : g.Flag) (hf : f ≤ x) (hx : x ≤ y) (hy : y ≤ r)
    (hk : k = f+(y-x)) :
    ∑ D ∈ C.slice 0 r x, (log (D.pairs k f x y).card + log (D.slice 0 r x).card) ≤
    ∑ D ∈ C.slice 0 r x, (log (D.slice 0 x f).card + log (D.slice x r y).card +
      log (D.window 0 r).card) := by
  have sp (D : g.Flag) (a b k : ℕ) : 0 < ((D.slice a b k).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,D.self_slice _ _ _⟩)
  have wp (D : g.Flag) : 0 < ((D.window 0 r).card : ℝ) := Nat.cast_pos.mpr (D.window_pos _ _)
  have fp (D : g.Flag) : 0 < ((D.pairs k f x y).card:ℝ) :=
    Nat.cast_pos.mpr (D.pos_pairs hf hx hy hk)
  have eq (D : g.Flag) : ((D.block 0 r x f y).card:ℝ) =
      (D.slice 0 x f).card * ((D.slice x r y).card:ℝ) := by
    rw [block,same_count D (Nat.zero_le f) hf hx hy le_rfl,Nat.cast_mul]
  have bp (D : g.Flag) : 0 < ((D.block 0 r x f y).card:ℝ) := by
    rw [eq]; exact mul_pos (sp _ _ _ _) (sp _ _ _ _)
  have z := sum_log_rel (C.slice 0 r x)
    (fun D => (D.pairs k f x y).card * ((D.slice 0 r x).card : ℝ))
    (fun D => (D.block 0 r x f y).card * ((D.window 0 r).card : ℝ))
    (fun D _ => mul_pos (fp D) (sp _ _ _ _)) (fun D _ => mul_pos (bp D) (wp D)) (by
      have u := C.pair_invoice k f x y
      have v := mul_le_mul_of_nonneg_right u (div_pos (sp C 0 r x) (wp C)).le
      rw [sum_mul,mul_div_cancel₀ _ (wp C).ne'] at v
      refine le_trans (sum_le_sum ?_) v
      intro D hd
      rw [slice_eq hd,window_eq (mem_filter.mp hd).1,div_mul_div_comm])
  simp only [log_mul (fp _).ne' (sp _ _ _ _).ne',log_mul (bp _).ne' (wp _).ne'] at z
  simp only [eq, log_mul (sp _ _ _ _).ne' (sp _ _ _ _).ne'] at z
  exact z

end Flag

private theorem pair_cost (hf : f ≤ x) (hx : x ≤ y) (hy : y ≤ r) (hk : k = f+(y-x)) :
    g.Hraw 0 x f + g.Hraw x r y + g.pairLog k f x y ≤ g.winLog 0 r / g.flags := by
  have z := sum_on_classes (fun C : g.Flag => C.slice 0 r x) (fun C => C.self_slice _ _ _)
    (fun _ _ h => slice_eq h) _ _ (fun C => C.pair_log_invoice hf hx hy hk)
  have hh : (∑ C : g.Flag, log (C.slice 0 r x).card) = g.winLog 0 x + g.winLog x r := by
    simp only [slice_card _ (Nat.zero_le x) (hx.trans hy) le_rfl,Nat.cast_mul,
      log_mul (Nat.cast_pos.mpr (window_pos _ _ _) : (0:ℝ) < _).ne'
        (Nat.cast_pos.mpr (window_pos _ _ _) : (0:ℝ) < _).ne',sum_add_distrib,winLog]
  simp only [sum_add_distrib,hh] at z
  rw [g.hraw_log (Nat.zero_le f) hf (by omega),g.hraw_log hx hy le_rfl,
    pairLog,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold winLog at *
  linarith only [z]

private theorem pair_end (hx : x ≤ r) :
    g.winLog 0 r / g.flags - g.Hraw 0 r x ≤ g.pairLog x x x x := by
  rw [g.hraw_log (Nat.zero_le x) hx le_rfl,← sub_div,sub_sub_cancel,pairLog]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro C _
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,C.self_slice _ _ _⟩))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro D hd
  exact mem_filter.mpr ⟨mem_univ _, by simp [(mem_filter.mp hd).2]⟩

/-- A single output recovers both flanking faces and earns both inner abundances. -/
theorem pair_cut (hf : f ≤ x) (hx : x ≤ y) (hy : y ≤ r) (he : x-f = y-x) :
    g.Hraw 0 x f + g.Hraw x r y + g.abundance f x + g.abundance x y ≤ g.Hraw 0 r x := by
  rcases hf.eq_or_lt with e|e
  · subst f
    rw [show y=x by omega]
    have a := g.pair_cost (f:=x) (y:=x) (x:=x) le_rfl le_rfl (by omega) (by simp : x=x+(x-x))
    rw [g.abund_short (Nat.le_succ _)]
    linarith only [a,g.pair_end (hx.trans hy)]
  have b := g.abund_superadd hf (Nat.le_succ x) (by omega)
  have c := g.pair_both hf hx hy he
  rw [g.abund_short (show x+1 ≤ x+1 from le_rfl),
    g.abund_short (Nat.le_succ x)] at c
  rw [g.abund_short (show x+1 ≤ x+1 from le_rfl)] at b
  linarith only [b,c,g.pair_cost hf hx hy (by omega : x=f+(y-x)),g.pair_end (hx.trans hy)]

end Kalai.Grading

namespace Kalai.Skew
open Kalai.Grid

variable {X : Type*} [Lattice X] [BoundedOrder X] [Fintype X]
  {s : ℕ} (g : Grading X (2*s))

/-- The tradeoff at symmetric distances is charged to the entropy of the middle face. -/
theorem pair_entropy (k : ℕ) (hk : k ≤ s) :
    2*(price s k + (Flow.model g).A 0 s - (Flow.model g).A 0 k) ≤ g.Hraw 0 (2*s) s := by
  have h := g.pair_cut hk (show s ≤ 2*s-k by omega) (Nat.sub_le _ _) (by omega)
  rw [g.Hraw_cost (Nat.zero_le k) hk,
    g.Hraw_cost (show s ≤ 2*s-k by omega) (Nat.sub_le _ _),
    Nat.sub_zero,Nat.sub_zero,show 2*s-s=s by omega,show 2*s-k-s=s-k by omega,
    Flow.cost,Flow.cost,Nat.choose_symm hk] at h
  simp only [Flow.model,price,g.abundance_reversed (Nat.zero_le _) (show s ≤ 2*s by omega),
    g.abundance_reversed (Nat.zero_le _) (show k ≤ 2*s by omega),Nat.sub_zero,show 2*s-s=s by omega]
  linarith only [h]

/-- The simultaneous bound for all interior cut positions. -/
theorem pair (k : ℕ) (_hk : 0 < k) (hks : k < s) :
    2*(price s k + (Flow.model g).A 0 s - (Flow.model g).A 0 k) ≤ log (Fintype.card X) := by
  let : LocallyFiniteOrder X := Fintype.toLocallyFiniteOrder
  refine (pair_entropy g k hks.le).trans ?_
  have z := g.Hraw_le (Nat.zero_le s) (by omega : s ≤ 2*s) le_rfl
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  refine z.trans_eq ?_
  simp only [Grading.Flag.bot,Grading.Flag.top,Icc_bot_top,card_univ,
    sum_const,nsmul_eq_mul,Grading.flags] at hp ⊢
  field_simp

end Kalai.Skew
