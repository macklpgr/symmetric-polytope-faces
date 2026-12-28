import Kalai.Branch
import Kalai.Priced
import Kalai.Local
import Mathlib.Order.Interval.Finset.Defs

/-!
# Conditional cut entropies

Labels are flags on a fixed window, with a prescribed face at the cut.
Independent filling of the two subintervals gives the size of the fiber.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r : ℕ} (g : Grading L r) {a b k : ℕ}

def Hraw (a b k : ℕ) := (g.winLog a b - g.winLog a k - g.winLog k b) / (g.flags:ℝ)

namespace Flag
variable {g}

def slice (C : g.Flag) (a b k : ℕ) :=
  (C.window a b).filter (fun D => D.get k = C.get k)

theorem slice_eq {C D : g.Flag} (hd : D ∈ C.slice a b k) :
    D.slice a b k = C.slice a b k := by
  obtain ⟨h,e⟩ := mem_filter.mp hd
  rw [slice,slice,window_eq h,e]

theorem self_slice (C : g.Flag) (a b k : ℕ) : C ∈ C.slice a b k :=
  mem_filter.mpr ⟨C.self_window _ _,rfl⟩

/-- Splice two flags at a common face. -/
def splice (C D : g.Flag) (e : C.get k = D.get k) : g.Flag :=
  ofFun (fun i => if i ≤ k then C.get i else D.get i)
    (fun i _ => by
      split_ifs
      · exact C.mono (by omega)
      · have : i = k := by omega
        subst i
        rw [e]
        exact D.mono (by omega)
      · omega
      · exact D.mono (by omega))
    (fun i hi => by split <;> [exact C.rank hi;exact D.rank hi])

omit [Fintype L] in
theorem splice_get (C D : g.Flag) (e : C.get k = D.get k) {i : ℕ} (hi : i ≤ r) :
    (C.splice D e).get i = if i ≤ k then C.get i else D.get i := ofFun_get hi

theorem slice_card (C : g.Flag) (ha : a ≤ k) (hk : k ≤ b) (hb : b ≤ r) :
    (C.slice a b k).card = (C.window a k).card * (C.window k b).card := by
  rw [← card_product]
  have eq (D) (hd : D ∈ C.slice a b k) := (mem_filter.mp hd).2
  refine card_bij (fun D hd => (D.splice C (eq D hd),C.splice D (eq D hd).symm)) ?_ ?_ ?_
  · intro D hd
    have hw := mem_window.mp (mem_filter.mp hd).1
    apply mem_product.mpr
    constructor <;> apply mem_window.mpr <;> intro i hi h <;> rw [splice_get _ _ _ hi] <;> split
    · by_cases e : i = k
      · subst i; exact eq D hd
      exact hw i hi (by omega)
    · rfl
    · rfl
    · exact hw i hi (by omega)
  · intro D hd E he h
    apply ext
    intro i hi
    have hl := congrArg (fun p : g.Flag × g.Flag => p.1.get i) h
    have hr := congrArg (fun p : g.Flag × g.Flag => p.2.get i) h
    simp only [splice_get _ _ _ hi] at hl hr
    by_cases e : i ≤ k <;> simp [e] at hl hr <;> assumption
  · rintro ⟨D,E⟩ h
    obtain ⟨hl,hr⟩ := mem_product.mp h
    have hl' := mem_window.mp hl
    have hr' := mem_window.mp hr
    have hh := (hl' k (by omega) (.inr le_rfl)).trans (hr' k (by omega) (.inl le_rfl)).symm
    have hu : D.splice E hh ∈ C.slice a b k := by
      refine mem_filter.mpr ⟨mem_window.mpr ?_,?_⟩
      · intro i hi h
        rw [splice_get _ _ _ hi]
        split
        · exact hl' i hi (by omega)
        · exact hr' i hi (by omega)
      · rw [splice_get _ _ _ (show k ≤ r by omega),ite_eq_left le_rfl]
        exact hl' k (by omega) (.inr le_rfl)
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

end Flag

theorem hraw_log (ha : a ≤ k) (hk : k ≤ b) (hb : b ≤ r) :
    g.Hraw a b k = ((g.winLog a b) -
        (∑ C : g.Flag, log (C.slice a b k).card)) / (g.flags:ℝ) := by
  simp only [Hraw, winLog, Flag.slice_card _ ha hk hb,Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr (Flag.window_pos _ _ _) : (0:ℝ) < _).ne'
      (Nat.cast_pos.mpr (Flag.window_pos _ _ _) : (0:ℝ) < _).ne', sum_add_distrib,sub_add_eq_sub_sub]

theorem Hraw_le [LocallyFiniteOrder L] (ha : a ≤ k) (hk : k ≤ b) (hb : b ≤ r) :
    g.Hraw a b k ≤ (∑ C : g.Flag, Real.log (Finset.Icc (C.get a) (C.get b)).card) / (g.flags : ℝ) := by
  rw [g.hraw_log ha hk hb, winLog, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_on_classes (fun C : g.Flag => C.window a b) (fun C => C.self_window _ _)
    (fun _ _ h => Flag.window_eq h)
  intro C
  let S := Icc (C.get a) (C.get b)
  have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,left_mem_Icc.mpr
    (C.mono (ha.trans hk))⟩)
  have hw : 0 < ((C.window a b).card:ℝ) := Nat.cast_pos.mpr (C.window_pos _ _)
  have ht (D : g.Flag) : 0 < ((D.slice a b k).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,D.self_slice _ _ _⟩)
  have e (D : g.Flag) (hd : D ∈ C.window a b) :
      Icc (D.get a) (D.get b) = S := by
    rw [Flag.mem_window.mp hd _ (by omega : a ≤ r) (.inl le_rfl),
      Flag.mem_window.mp hd _ hb (.inr le_rfl)]
  let f := fun D : g.Flag => ((D.slice a b k).card : ℝ)⁻¹
  have row : ∑ D ∈ C.window a b, f D ≤ S.card := by
    rw [← sum_fiberwise_of_maps_to (g := fun D : g.Flag => D.get k) (t := S) (by
      intro D hd
      rw [← e D hd]
      exact mem_Icc.mpr ⟨D.mono ha,D.mono hk⟩)]
    refine le_trans (b := ∑ _x ∈ S, (1:ℝ)) (sum_le_sum ?_) (by simp)
    intro X _
    let T := (C.window a b).filter (fun D => D.get k = X)
    rcases T.eq_empty_or_nonempty with h | ⟨D,hd⟩
    · change ∑ D ∈ T, f D ≤ _
      simp [h]
    obtain ⟨hD,rfl⟩ := mem_filter.mp hd
    rw [← Flag.window_eq hD]
    change ∑ E ∈ D.slice a b k, f E ≤ _
    rw [sum_congr rfl (g := fun _ => ((D.slice a b k).card : ℝ)⁻¹)
      (fun E he => by unfold f; rw [Flag.slice_eq he]),sum_const,nsmul_eq_mul,mul_inv_cancel₀ (ht D).ne']
  have z := sum_log_rel (C.window a b)
    (fun D => (C.window a b).card / ((D.slice a b k).card:ℝ)) (fun _ => (S.card:ℝ))
    (fun D _ => div_pos hw (ht D)) (fun _ _ => hs) (by
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left row hw.le)
        (inv_nonneg.mpr hs.le)).trans_eq (mul_inv_cancel_right₀ hs.ne' _))
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (z.trans (le_of_eq (sum_congr rfl ?_)))
  · intro D hd
    rw [Flag.window_eq hd,log_div hw.ne' (ht D).ne']
  · intro D hd
    rw [e D hd]

end Kalai.Grading
