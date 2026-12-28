import Kalai.CutFibers
import Kalai.CutReverse
import Mathlib.Tactic.Ring

/-!
# Counting with many choices of code

All words compatible with a flag may be counted, provided two flags
with a common word agree at the prescribed cuts. For a fixed word the
sum of reciprocals of the cut fiber sizes is at most one.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ}
  {g : Grading L r} {c : ℕ → ℕ} {k : ℕ}
  {α : Type*} [Fintype α]

namespace Flag

theorem cutFiber_eq {C D : g.Flag} (h : D ∈ C.cutFiber c k) :
    D.cutFiber c k = C.cutFiber c k := by
  ext E
  rw [mem_cutFiber,mem_cutFiber]
  exact ⟨fun he j hj => (he j hj).trans (mem_cutFiber.mp h j hj),
    fun he j hj => (he j hj).trans (mem_cutFiber.mp h j hj).symm⟩

theorem cutFiber_pos (C : g.Flag) (c : ℕ → ℕ) (k : ℕ) :
    0 < (C.cutFiber c k).card :=
  card_pos.mpr ⟨C, mem_cutFiber.mpr (fun _ _ => rfl)⟩

end Flag

variable (g) in
/-- The number of available words bounds the multiplicity-weighted sum. -/
theorem code_sum (c : ℕ → ℕ) (k : ℕ) (A : g.Flag → Finset α)
    (h : ∀ C D, ∀ x ∈ A C, x ∈ A D → ∀ j, j ≤ k → C.get (c j) = D.get (c j)) :
    (∑ C : g.Flag, (A C).card / ((C.cutFiber c k).card : ℝ)) ≤ Fintype.card α := by
  let f := fun (C : g.Flag) (x : α) =>
    if x ∈ A C then ((C.cutFiber c k).card : ℝ)⁻¹ else 0
  have row (C : g.Flag) : ∑ x, f C x = (A C).card / ((C.cutFiber c k).card : ℝ) := by
    simp [f, div_eq_mul_inv]
  have col (x : α) : ∑ C, f C x ≤ 1 := by
    let S := univ.filter (fun C => x ∈ A C)
    rw [show ∑ C, f C x = ∑ C ∈ S, ((C.cutFiber c k).card : ℝ)⁻¹ from
      (sum_filter _ _).symm]
    rcases S.eq_empty_or_nonempty with hs | ⟨D,hD⟩
    · simp [hs]
    have sub : S ⊆ D.cutFiber c k := fun C hC =>
      Flag.mem_cutFiber.mpr (h C D x (mem_filter.mp hC).2 (mem_filter.mp hD).2)
    calc
      _ = ∑ _C ∈ S, ((D.cutFiber c k).card : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro C hC
        rw [Flag.cutFiber_eq (sub hC)]
      _ ≤ 1 := by
        have hp : 0 < ((D.cutFiber c k).card : ℝ) := Nat.cast_pos.mpr (D.cutFiber_pos _ _)
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
        exact Nat.cast_le.mpr (card_le_card sub)
  simp_rw [← row]
  rw [sum_comm]
  exact (sum_le_sum (fun x _ => col x)).trans (by simp)

variable (g) in
/-- Entropy bound for a set-valued code on flags. -/
theorem code_log (c : ℕ → ℕ) (k : ℕ) (hc : Monotone c) (h₀ : c 0 = 0)
    (hk : 0 < k) (hr : c k = r) (A : g.Flag → Finset α) (ha : ∀ C, 0 < (A C).card)
    (h : ∀ C D, ∀ x ∈ A C, x ∈ A D → ∀ j, j ≤ k → C.get (c j) = D.get (c j)) :
    (g.flags : ℝ) * log g.flags + (∑ C : g.Flag, log (A C).card) ≤
    (g.flags : ℝ) * log (Fintype.card α) + g.halfLog c k := by
  have hF : 0 < (g.flags : ℝ) := Nat.cast_pos.mpr g.flags_pos
  have hA (C : g.Flag) : 0 < ((A C).card : ℝ) := Nat.cast_pos.mpr (ha C)
  have hT (C : g.Flag) : 0 < ((C.cutFiber c k).card : ℝ) :=
    Nat.cast_pos.mpr (C.cutFiber_pos _ _)
  have hK : 0 < (Fintype.card α : ℝ) := by
    let C : g.Flag := Classical.arbitrary _
    exact (hA C).trans_le (Nat.cast_le.mpr (card_le_univ _))
  have hh := sum_log_rel univ
    (fun C => (g.flags : ℝ) * (A C).card)
    (fun C => (Fintype.card α : ℝ) * (C.cutFiber c k).card)
    (fun C _ => mul_pos hF (hA C)) (fun C _ => mul_pos hK (hT C)) (by
      simp_rw [← div_mul_div_comm]
      rw [← mul_sum,card_univ]
      refine (mul_le_mul_of_nonneg_left (g.code_sum c k A h) (div_pos hF hK).le).trans ?_
      rw [div_mul_cancel₀ _ hK.ne']
      exact le_rfl)
  simp_rw [log_mul hF.ne' (hA _).ne', log_mul hK.ne' (hT _).ne'] at hh
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul] at hh
  have eq : (∑ C : g.Flag, log (C.cutFiber c k).card) = g.halfLog c k := by
    rw [halfLog, sum_comm]
    apply sum_congr rfl
    intro C _
    rw [C.card_cutFiber hc h₀ hk hr,Nat.cast_prod,log_prod]
    exact fun i _ => (Nat.cast_pos.mpr (C.window_pos _ _) : (0:ℝ) < _).ne'
  rw [eq] at hh
  exact hh


theorem nonbot_card (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    Fintype.card {x : L // x ≠ ⊥} = Fintype.card L - 1 := by
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x : L => x = ⊥)

variable (g) in
theorem cut_log (b : ℕ) (c : ℕ → ℕ) (hc : Monotone c) (h₀ : c 0 = 0)
    (h₁ : 0 < c 1) (hr : c (2^b) = r) :
    (g.flags : ℝ) * log g.flags ≤ (g.flags : ℝ) * (b * log (Fintype.card L - 1 : ℕ)) +
      g.halfLog c (2^b) := by
  obtain ⟨code, hcode⟩ := g.encode b c hc h₀ h₁ hr
  have hh := g.code_log c (2^b) hc h₀ (Nat.two_pow_pos b) hr (fun C => {code C})
    (fun _ => by simp)
    (fun C D x h₁ h₂ => hcode C D ((mem_singleton.mp h₁).symm.trans (mem_singleton.mp h₂)))
  rw [Fintype.card_fun, Fintype.card_fin, nonbot_card, Nat.cast_pow, log_pow] at hh
  simpa using hh

variable (g) in
theorem cut_symm (b n : ℕ) (c : ℕ → ℕ) (hc : Monotone c)
    (h₀ : c 0 = 0) (h₁ : 0 < c 1) (hr : c (2^b) = r) (hn : n+n = 2^b)
    (hs : ∀ j, j ≤ n → c (n+n-j) = r - c j) (_hF : 0 < g.flags) :
    (g.flags : ℝ) * log g.flags ≤ (g.flags : ℝ) * (b * log (Fintype.card L - 1 : ℕ)) +
      (g.halfLog c n + g.dual.halfLog c n) := by
  rw [← g.halfLog_split c n hc (by rw [hn,hr]) hs,hn]
  exact g.cut_log b c hc h₀ h₁ hr

end Kalai.Grading

