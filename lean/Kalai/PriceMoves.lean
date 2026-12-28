import Kalai.PriceWindows
import Kalai.Mass

/-!
# The two-run inequality for conditional cut entropies

A terminal face receives one label per filling through it. This allows
the single-move inequality to charge an output against its conditional
flag probability instead of the number of available faces.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r : ℕ} {g : Grading L r} {a b k x i j q : ℕ}

namespace Flag

omit [Fintype L] in
private theorem climb (C : g.Flag) {Y : L} (h : C.get a ≤ Y) (ha : a ≤ r) :
    ∃ D : g.Flag, D.get (g.rk Y) = Y ∧ ∀ t ≤ a, D.get t = C.get t := by
  let next (X : L) := if p : X < Y then (g.step p).choose else
    if q : X < ⊤ then (g.step q).choose else X
  let f : ℕ → L := Nat.rec (C.get 0) (fun t Z =>
    if t+1 ≤ a then C.get (t+1) else next Z)
  have fl (t) (h : t ≤ a) : f t = C.get t := by
    cases t
    · rfl
    · exact ite_eq_left h
  have step (t : ℕ) : f (t+1) = if t+1 ≤ a then C.get (t+1) else next (f t) := rfl
  have e (t : ℕ) (ht : t ≤ r) : g.rk (f t) = t := by
    induction t with
    | zero => exact C.rank (by omega)
    | succ t ih =>
      have u := ih (by omega)
      rw [step]
      split
      · exact C.rank ht
      unfold next
      split
      next h => rw [(g.step h).choose_spec.2.2,u]
      next =>
        have h : f t < ⊤ := lt_top_iff_ne_top.mpr (by
          intro he
          rw [he,g.top] at u
          omega)
        rw [dite_eq_left h,(g.step h).choose_spec.2.2,u]
  have hm (t) (_ : t < r) : f t ≤ f (t+1) := by
    rw [step]
    split
    · rw [fl t (by omega)]
      exact C.mono (by omega)
    unfold next
    split
    next h => exact (g.step h).choose_spec.1.le
    next =>
      split
      next h => exact (g.step h).choose_spec.1.le
      · exact le_rfl
  have lo := g.strict.monotone h
  rw [C.rank ha] at lo
  have bound (t) (ht : t ≤ g.rk Y) : f t ≤ Y := by
    induction t with
    | zero => exact (C.mono (Nat.zero_le _)).trans h
    | succ t ih =>
      rw [step]
      split
      next he => exact (C.mono he).trans h
      next =>
        have p := (ih (by omega)).lt_of_ne (fun he => by
          have u := e t (by have := g.le_rank Y; omega)
          rw [he] at u
          omega)
        unfold next; rw [dite_eq_left p]
        exact (g.step p).choose_spec.2.1
  refine ⟨ofFun f hm e,?_,fun t ht => ?_⟩
  · rw [ofFun_get (g.le_rank Y)]
    exact g.eq_rank (bound _ le_rfl) (e _ (g.le_rank Y))
  rw [ofFun_get (ht.trans ha),fl t ht]

private theorem pass (C : g.Flag) {Y : L} (h : C.get a ≤ Y) (h' : Y ≤ C.get b)
    (ha : a ≤ b) (hb : b ≤ r) : ∃ D ∈ C.window a b, D.get (g.rk Y) = Y := by
  obtain ⟨D,hD,hlo⟩ := C.climb h (ha.trans hb)
  obtain ⟨E,hE,hmid⟩ := D.climb (hD.le.trans h') (g.le_rank Y)
  rw [C.rank hb] at hE
  have hl := g.strict.monotone h
  have hu := g.strict.monotone h'
  rw [C.rank (ha.trans hb)] at hl
  rw [C.rank hb] at hu
  refine ⟨E.splice C hE,mem_window.mpr ?_,?_⟩
  · intro i hi hi'
    rw [splice_get _ _ _ hi]
    split
    · by_cases hj : i ≤ a
      · rw [hmid i (by omega),hlo i hj]
      · rw [show i = b by omega,hE]
    · rfl
  rw [splice_get _ _ _ (g.le_rank _),ite_eq_left hu,hmid _ le_rfl,hD]

def tickets (C : g.Flag) (a b : ℕ) (X : L) :=
  if C.get a ≤ X ∧ X ≤ C.get b then
    (C.window a b).filter (fun D => D.get (g.rk X) = X)
  else univ

def fare (C : g.Flag) (a b : ℕ) (M : Finset ℕ) :=
  (C.outputs M).sigma (C.tickets a b)

def pricing (g : Grading L r) (ha : a ≤ i) (hj : j ≤ b) (hb : b ≤ r)
    (hab : a ≤ b) : Labels g g.Flag i j where
  set C := C.tickets a b
  pos C X := by
    unfold tickets
    split
    next h =>
      obtain ⟨D,hd,e⟩ := C.pass h.1 h.2 hab hb
      exact card_pos.mpr ⟨D,mem_filter.mpr ⟨hd,e⟩⟩
    exact Fintype.card_pos
  eq := by
    intro C D hd
    have hu : D ∈ C.window a b :=
      mem_window.mpr (fun t ht h => mem_window.mp hd t ht (by omega))
    funext X
    rw [tickets,tickets,window_eq hu,mem_window.mp hu a (by omega) (.inl le_rfl),
      mem_window.mp hu b hb (.inr le_rfl)]

theorem fare_pos (C : g.Flag) (hab : a ≤ b) (hb : b ≤ r) (M : Finset ℕ) :
    0 < (C.fare a b M).card :=
  C.options_pos (pricing g le_rfl le_rfl hb hab) M

def runs (k x j : ℕ) := Ioc 0 k ∪ Ioc x j

@[simp] theorem mem_runs {t : ℕ} : t ∈ runs k x j ↔ (0 < t ∧ t ≤ k) ∨ (x < t ∧ t ≤ j) :=
  by simp [runs]

theorem run_rank (C : g.Flag) (hk : k ≤ x) (hx : x ≤ j) (hj : j ≤ r)
    {Y : L} (hy : Y ∈ C.outputs (runs k x j)) : g.rk Y = k+(j-x) := by
  have eq (t) (ht : t ≤ r) :
      g.rk (Y ⊓ C.get t) = min k t + (min j t - x) := by
    induction t with
    | zero => simp [g.bot]
    | succ t ih =>
      have u := mem_outputs.mp hy (t+1) (by omega) ht
      rw [traceStep,Nat.add_sub_cancel,ih (by omega)] at u
      simp only [u,mem_runs]
      split <;> omega
  simpa [min_eq_left (by omega : k ≤ r),min_eq_left hj] using eq r le_rfl

theorem fare_decode {C : g.Flag} (ha : a ≤ k) (hk : k ≤ x) (hx : x ≤ j)
    (hj : j ≤ b) (hb : b ≤ r) {Y : L} {D : g.Flag}
    (h : Sigma.mk Y D ∈ C.fare a b (runs k x j)) :
    D ∈ C.window a b ∧ D.get (k+(j-x)) = Y ∧
      C.get a ⊔ (Y ⊓ C.get x) = C.get k ∧
      C.get x ⊔ (Y ⊓ C.get b) = C.get j := by
  obtain ⟨hy,hd⟩ := mem_sigma.mp h
  have hlo : C.get a ≤ Y := full_prefix hy (by omega)
    (fun t h h' => mem_runs.mpr (.inl ⟨h,h'.trans ha⟩))
  have hup : Y ≤ C.get b := outputs_below hy hb (by
    intro t ht
    rw [mem_runs] at ht
    omega)
  change D ∈ C.tickets a b Y at hd
  rw [tickets,ite_eq_left ⟨hlo,hup⟩,mem_filter,C.run_rank hk hx (hj.trans hb) hy] at hd
  exact ⟨hd.1,hd.2,decode hy ha hk (by omega) (by intros; rw [mem_runs];omega),
    decode hy hx hj hb (by intros; rw [mem_runs];omega)⟩

theorem same_count (C : g.Flag) (ha : a ≤ k) (hk : k ≤ x) (hx : x ≤ j)
    (hj : j ≤ b) (hb : b ≤ r) :
    ((C.slice a b x).filter (fun D => D.get k = C.get k ∧ D.get j = C.get j)).card =
      (C.slice a x k).card * (C.slice x b j).card := by
  rw [← card_product]
  have eq (D) (hd : D ∈ (C.slice a b x).filter (fun D => D.get k = C.get k ∧
      D.get j = C.get j)) := (mem_filter.mp (mem_filter.mp hd).1).2
  refine card_bij (fun D hd => (D.splice C (eq D hd),C.splice D (eq D hd).symm)) ?_ ?_ ?_
  · intro D hd
    obtain ⟨hd,hk',hj'⟩ := mem_filter.mp hd
    have hw := mem_window.mp (mem_filter.mp hd).1
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_window.mpr ?_,?_⟩,mem_filter.mpr ⟨mem_window.mpr ?_,?_⟩⟩
    · intro i hi h
      rw [splice_get _ _ _ hi]
      split
      · by_cases e : i = x
        · subst i; exact (mem_filter.mp hd).2
        exact hw i hi (by omega)
      · rfl
    · rw [splice_get _ _ _ (show k ≤ r by omega),ite_eq_left hk,hk']
    · intro i hi h
      rw [splice_get _ _ _ hi]
      split
      · rfl
      · exact hw i hi (by omega)
    · rw [splice_get _ _ _ (show j ≤ r by omega)]
      split
      · rfl
      · exact hj'
  · intro D hd E he h
    apply ext
    intro i hi
    have hl := congrArg (fun p : g.Flag × g.Flag => p.1.get i) h
    have hr := congrArg (fun p : g.Flag × g.Flag => p.2.get i) h
    simp only [splice_get _ _ _ hi] at hl hr
    by_cases e : i ≤ x <;> simp [e] at hl hr <;> assumption
  · rintro ⟨D,E⟩ h
    obtain ⟨hl,hr⟩ := mem_product.mp h
    obtain ⟨hl,hk'⟩ := mem_filter.mp hl
    obtain ⟨hr,hj'⟩ := mem_filter.mp hr
    have hl' := mem_window.mp hl
    have hr' := mem_window.mp hr
    have hh := (hl' x (by omega) (.inr le_rfl)).trans (hr' x (by omega) (.inl le_rfl)).symm
    have hu : D.splice E hh ∈ (C.slice a b x).filter (fun D => D.get k = C.get k ∧
        D.get j = C.get j) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_window.mpr ?_,?_⟩,?_,?_⟩
      · intro i hi h
        rw [splice_get _ _ _ hi]
        split
        · exact hl' i hi (by omega)
        · exact hr' i hi (by omega)
      · rw [splice_get _ _ _ (show x ≤ r by omega),ite_eq_left le_rfl]
        exact hl' x (by omega) (.inr le_rfl)
      · rw [splice_get _ _ _ (show k ≤ r by omega),ite_eq_left hk,hk']
      · rw [splice_get _ _ _ (show j ≤ r by omega)]
        split
        · exact hl' j (by omega) (.inr hx)
        · exact hj'
    refine ⟨_,hu,Prod.ext (ext ?_) (ext ?_)⟩
    · intro i hi
      simp only [splice_get _ _ _ hi]
      split
      · rfl
      · exact (hl' i hi (by omega)).symm
    · intro i hi
      simp only [splice_get _ _ _ hi]
      split
      · exact (hr' i hi (by omega)).symm
      · rfl

def block (C : g.Flag) (a b x k j : ℕ) :=
  (C.slice a b x).filter (fun D => D.get k = C.get k ∧ D.get j = C.get j)

def sales (C : g.Flag) (a b k x j : ℕ) := (C.fare a b (runs k x j)).image Sigma.snd

theorem buyer (ha : a ≤ k) (hk : k ≤ x) (hx : x ≤ j) (hj : j ≤ b) (hb : b ≤ r)
    {C D : g.Flag} (h : D ∈ C.sales a b k x j) :
    D ∈ C.window a b ∧
    C.get a ⊔ (D.get (k+(j-x)) ⊓ C.get x) = C.get k ∧
    C.get x ⊔ (D.get (k+(j-x)) ⊓ C.get b) = C.get j := by
  obtain ⟨⟨Y,E⟩,hy,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2,h3⟩ := fare_decode ha hk hx hj hb hy
  change E ∈ _ ∧ _
  simpa only [h2] using And.intro h1 h3

theorem block_eq {C D : g.Flag} (hd : D ∈ C.block a b x k j) :
    D.block a b x k j = C.block a b x k j := by
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hd
  rw [block,block,slice_eq h1,h2,h3]

private theorem invoice (C : g.Flag) (ha : a ≤ k) (hk : k ≤ x) (hx : x ≤ j)
    (hj : j ≤ b) (hb : b ≤ r) :
    ∑ D ∈ C.slice a b x, ((D.fare a b (runs k x j)).card:ℝ) /
       (D.block a b x k j).card ≤ (C.window a b).card := by
  let S := C.slice a b x
  let W := C.window a b
  let R (D : g.Flag) := D.sales a b k x j
  let T (D : g.Flag) := D.block a b x k j
  have sub (D : g.Flag) (hd : D ∈ S) : R D ⊆ W := by
    intro E he
    rw [show W = D.window a b from (window_eq (mem_filter.mp hd).1).symm]
    exact (buyer ha hk hx hj hb he).1
  have size (D : g.Flag) : (R D).card = (D.fare a b (runs k x j)).card := by
    apply card_image_of_injOn
    rintro ⟨u,E⟩ he ⟨v,F⟩ hf h
    change E = F at h
    subst F
    have hu := (fare_decode ha hk hx hj hb he).2.1
    have hv := (fare_decode ha hk hx hj hb hf).2.1
    rw [hu.symm.trans hv]
  have uniq {D E F : g.Flag} (hd : D ∈ S) (he : E ∈ S) (hdf : F ∈ R D)
      (hef : F ∈ R E) : D ∈ T E := by
    have h1 := (buyer ha hk hx hj hb hdf).2
    have h2 := (buyer ha hk hx hj hb hef).2
    have e : D ∈ E.slice a b x := by rw [slice_eq he];exact hd
    obtain ⟨hw,hx'⟩ := mem_filter.mp e
    rw [mem_window.mp hw _ (by omega : a ≤ r) (.inl le_rfl),mem_window.mp hw _ hb (.inr le_rfl),
      hx'] at h1
    exact mem_filter.mpr ⟨e,h1.1.symm.trans h2.1,h1.2.symm.trans h2.2⟩
  let pay (D F : g.Flag) := if F ∈ R D then ((T D).card : ℝ)⁻¹ else 0
  have row (D) (hd : D ∈ S) :
      ((D.fare a b (runs k x j)).card:ℝ) / (T D).card = ∑ F ∈ W, pay D F := by
    have e : W.filter (fun F => F ∈ R D) = R D :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr (sub D hd))
    unfold pay
    rw [← sum_filter,e,sum_const,nsmul_eq_mul,size,div_eq_mul_inv]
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
  rw [sum_congr rfl row, sum_comm]
  exact (sum_le_sum (fun F (_ : F ∈ W) => col F)).trans (by simp [W])

private theorem log_invoice (C : g.Flag) (ha : a ≤ k) (hk : k ≤ x) (hx : x ≤ j)
    (hj : j ≤ b) (hb : b ≤ r) :
    ∑ D ∈ C.slice a b x, (log (D.fare a b (runs k x j)).card + log (D.slice a b x).card) ≤
    ∑ D ∈ C.slice a b x, (log (D.slice a x k).card + log (D.slice x b j).card +
      log (D.window a b).card) := by
  have hab := ha.trans (hk.trans (hx.trans hj))
  have sp (D : g.Flag) (a b k : ℕ) : 0 < ((D.slice a b k).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,D.self_slice _ _ _⟩)
  have wp (D : g.Flag) : 0 < ((D.window a b).card : ℝ) := Nat.cast_pos.mpr (D.window_pos _ _)
  have fp (D : g.Flag) : 0 < ((D.fare a b (runs k x j)).card:ℝ) :=
    Nat.cast_pos.mpr (D.fare_pos hab hb _)
  have eq (D : g.Flag) : ((D.block a b x k j).card:ℝ) =
      (D.slice a x k).card * ((D.slice x b j).card:ℝ) := by
    rw [block,same_count D ha hk hx hj hb,Nat.cast_mul]
  have bp (D : g.Flag) : 0 < ((D.block a b x k j).card:ℝ) := by
    rw [eq]; exact mul_pos (sp _ _ _ _) (sp _ _ _ _)
  have z := sum_log_rel (C.slice a b x)
    (fun D => (D.fare a b (runs k x j)).card * ((D.slice a b x).card : ℝ))
    (fun D => (D.block a b x k j).card * ((D.window a b).card : ℝ))
    (fun D _ => mul_pos (fp D) (sp _ _ _ _)) (fun D _ => mul_pos (bp D) (wp D)) (by
      have u := C.invoice ha hk hx hj hb
      have v := mul_le_mul_of_nonneg_right u (div_pos (sp C a b x) (wp C)).le
      rw [sum_mul,mul_div_cancel₀ _ (wp C).ne'] at v
      refine le_trans (sum_le_sum ?_) v
      intro D hd
      rw [slice_eq hd,window_eq (mem_filter.mp hd).1,div_mul_div_comm])
  simp only [log_mul (fp _).ne' (sp _ _ _ _).ne',log_mul (bp _).ne' (wp _).ne'] at z
  simp only [eq, log_mul (sp _ _ _ _).ne' (sp _ _ _ _).ne'] at z
  exact z
end Flag

variable (g)
open Kalai.Grading.Flag
def fareLog (a b k x j : ℕ) :=
  (∑ C : g.Flag, log (C.fare a b (runs k x j)).card) / g.flags

theorem fare_cost (ha : a ≤ k) (hk : k ≤ x) (hx : x ≤ j) (hj : j ≤ b) (hb : b ≤ r) :
    g.Hraw a x k + g.Hraw x b j + g.fareLog a b k x j ≤ g.winLog a b / g.flags := by
  have z := sum_on_classes (fun C : g.Flag => C.slice a b x) (fun C => C.self_slice _ _ _)
    (fun _ _ h => slice_eq h) _ _ (fun C => C.log_invoice ha hk hx hj hb)
  have hh : (∑ C : g.Flag, log (C.slice a b x).card) = g.winLog a x + g.winLog x b := by
    simp only [slice_card _ (ha.trans hk) (hx.trans hj) hb,Nat.cast_mul,
      log_mul (Nat.cast_pos.mpr (window_pos _ _ _) : (0:ℝ) < _).ne'
        (Nat.cast_pos.mpr (window_pos _ _ _) : (0:ℝ) < _).ne',sum_add_distrib,winLog]
  simp only [sum_add_distrib,hh] at z
  rw [g.hraw_log ha hk (by omega),g.hraw_log hx hj hb,fareLog,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold winLog at *
  linarith only [z]

theorem fare_end (ha : a ≤ k) (hk : k ≤ x) (hx : x ≤ b) (hb : b ≤ r) :
    g.winLog a b / g.flags - g.Hraw a b k ≤ g.fareLog a b k x x := by
  rw [g.hraw_log ha (hk.trans hx) hb,← sub_div,sub_sub_cancel,fareLog]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro C _
  have h : C.get k ∈ C.outputs (runs k x x) := by
    obtain ⟨X,hX⟩ := card_pos.mp (C.outputs_pos (runs k x x))
    have e : C.get k = X := le_antisymm
      (full_prefix hX (by omega) (fun t h h' => mem_runs.mpr (.inl ⟨h,h'⟩)))
      (outputs_below hX (by omega) (by intro t ht; rw [mem_runs] at ht;omega))
    rw [e];exact hX
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,C.self_slice _ _ _⟩))
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun D => ⟨C.get k,D⟩) ?_ (by
    intro D _ E _ he
    exact congrArg Sigma.snd he)
  intro D hd
  apply mem_sigma.mpr
  refine ⟨h,?_⟩
  change D ∈ C.tickets a b (C.get k)
  rw [tickets,ite_eq_left ⟨C.mono ha,C.mono (hk.trans hx)⟩,C.rank (by omega : k ≤ r)]
  exact hd

private theorem fare_step (ha : a ≤ k) (hk : k < q) (hq : q ≤ x)
    (hx : x < j) (hj : j ≤ b) (hb : b ≤ r) :
    g.fareLog a b (k+1) (x+1) j + (g.abundance k q - g.abundance (k+1) q)
        ≤ g.fareLog a b k x j := by
  have mv : Move (runs k x j) k (x+1) := by
    constructor
    · intro t ht ht'
      exact mem_runs.mpr (.inl ⟨ht,ht'⟩)
    · intro t ht ht'
      rw [mem_runs];omega
    · rw [mem_runs];omega
  have eq : shift (runs k x j) k (x+1) = runs (k+1) (x+1) j := by
    ext t
    simp only [shift,mem_insert,mem_erase,mem_runs]
    omega
  have z := g.labelled_move (pricing g ha (by omega : x+1 ≤ b) hb (by omega)) mv hk
    (by omega) (by omega)
  rw [eq] at z
  have hF : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  have fac : log (q-k).factorial = log (q-k : ℕ) + log (q-(k+1)).factorial := by
    conv => lhs; rw [show q-k = q-(k+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,
      show q-(k+1)+1 = q-k by omega]
    exact log_mul (by exact_mod_cast (show q-k ≠ 0 by omega)) (by positivity)
  unfold fareLog abundance winLog
  rw [fac]
  field_simp
  change (∑ C : g.Flag, log (C.fare a b (runs (k+1) (x+1) j)).card) +
      (∑ C : g.Flag, log (C.window k q).card) ≤
      (∑ C : g.Flag, log (C.fare a b (runs k x j)).card) +
      (∑ C : g.Flag, log (C.window (k+1) q).card) + g.flags * log (q-k : ℕ) at z
  linarith only [z]

theorem fare_batch (m : ℕ) (ha : a ≤ k) (hk : k+m ≤ x) (hx : x+m ≤ j)
    (hj : j ≤ b) (hb : b ≤ r) :
    g.fareLog a b (k+m) (x+m) j + (g.abundance k x - g.abundance (k+m) x)
        ≤ g.fareLog a b k x j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have z := g.fare_step (a := a) (k := k+m) (q := x) (x := x+m) (by omega) (by omega)
      (by omega) (by omega) hj hb
    have u := ih (by omega) (by omega)
    rw [Nat.add_succ, Nat.add_succ x]
    linarith only [z,u]

/-- Recover two cuts and price the delayed marks by the whole law of a third cut. -/
theorem price_mask {s : ℕ} (_hs : 0 < s) (hr : r = 16*s) (l x b f u : ℕ)
    (_hl : l ≤ x) (hx : x ≤ b) (hb : b ≤ 16) (_hf : f ≤ x-l) (hu : u ≤ b-x) (hlt : l+f<x) :
    g.Hraw (l*s) (x*s) ((l+f)*s) + g.Hraw (x*s) (b*s) ((x+u)*s) +
      (∑ t ∈ range u, (g.abundance ((l+f+t)*s) ((x+t)*s) -
        g.abundance ((l+f+t+1)*s) ((x+t)*s))) ≤ g.Hraw (l*s) (b*s) ((l+f+u)*s) := by
  have ml (i j : ℕ) (h : i ≤ j) := Nat.mul_le_mul_right s h
  have h₁ := ml l (l+f) (by omega)
  have h₂ := ml (l+f) x hlt.le
  have h₃ := ml x (x+u) (by omega)
  have h₄ := ml (x+u) b (by omega)
  have h₅ := (ml b 16 hb).trans_eq hr.symm
  have z := g.fare_cost h₁ h₂ h₃ h₄ h₅
  have z' := g.fare_end (ml l (l+f+u) (by omega)) (ml (l+f+u) (x+u) (by omega)) h₄ h₅
  have h (m : ℕ) (hm : m ≤ u) :
      g.fareLog (l*s) (b*s) ((l+f+m)*s) ((x+m)*s) ((x+u)*s) +
        (∑ t ∈ range m, (g.abundance ((l+f+t)*s) ((x+t)*s) -
          g.abundance ((l+f+t+1)*s) ((x+t)*s))) ≤
        g.fareLog (l*s) (b*s) ((l+f)*s) (x*s) ((x+u)*s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hz := g.fare_batch s (ml l (l+f+m) (by omega)) (x := (x+m)*s)
        (by rw [← Nat.succ_mul]; exact ml _ _ (by omega))
        (by rw [← Nat.succ_mul]; exact ml _ _ (by omega)) h₄ h₅
      rw [sum_range_succ,Nat.add_succ,Nat.add_succ x, Nat.succ_mul, Nat.succ_mul (x+m)]
      linarith only [hz, ih (by omega)]
  linarith only [z,z',h u le_rfl]

end Kalai.Grading
