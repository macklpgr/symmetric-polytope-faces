import Kalai.Counting
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-!
# Counting the choices at the final two levels

Refine a chain first in the dual lattice, then in the original one.
All pairs of compatible outputs give words, and the chain is determined
by each such word. The endpoints can be chosen at nonuniform spacings.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.Grading

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {r : ℕ} {g : Grading L r}
  {C D : g.Flag} {c : ℕ → ℕ} {k : ℕ}

private theorem refine_pairs (hc : Monotone c) (hr : c (2*k) = r)
    (he : ∀ j, j ≤ k → C.get (c (2*j)) = D.get (c (2*j)))
    {x : L} (hx : x ∈ C.outputs (oddBlocks r c)) (hy : x ∈ D.outputs (oddBlocks r c)) :
    ∀ j, j ≤ 2*k → C.get (c j) = D.get (c j) := by
  intro j hj
  obtain ⟨i,hi⟩ : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
  rcases hi with rfl|rfl
  · exact he i (by omega)
  have hl : c (2*i+2) ≤ r := (hc (show 2*i+2 ≤ 2*k by omega)).trans_eq hr
  have hdec (E : g.Flag) (hE : x ∈ E.outputs (oddBlocks r c)) :
      E.get (c (2*i)) ⊔ (x ⊓ E.get (c (2*i+2))) = E.get (c (2*i+1)) :=
    Flag.decode hE (hc (by omega)) (hc (by omega)) hl
      (fun _ h h' => oddBlocks_iff hc h h' (h'.trans hl))
  have hleft := he i (by omega)
  have hright := he (i+1) (by omega)
  rw [show 2*(i+1) = 2*i+2 by omega] at hright
  rw [← hdec C hx,← hdec D hy,hleft,hright]

omit [Fintype L] in
private theorem grid_reverse (hc : Monotone c) (hr : c k = r)
    (hs : ∀ j, j ≤ k → c (k-j) = r - c j) :
    (∀ j, j ≤ k → C.get (c j) = D.get (c j)) ↔
    (∀ j, j ≤ k → (g.reverseFlag C).get (c j) = (g.reverseFlag D).get (c j)) := by
  have aux (j) (hj : j ≤ k) :
      (g.reverseFlag C).get (c j) = (g.reverseFlag D).get (c j) ↔
      C.get (c (k-j)) = D.get (c (k-j)) := by
    have h := (hc hj).trans_eq hr
    rw [g.reverse_get _ h, g.reverse_get _ h, hs _ hj]
    rfl
  constructor
  · intro h j hj
    exact (aux _ hj).mpr (h _ (Nat.sub_le k j))
  · intro h j hj
    have := (aux _ (Nat.sub_le k j)).mp (h _ (Nat.sub_le k j))
    rwa [Nat.sub_sub_self hj] at this

private theorem refine_both (hc : Monotone c) (hr : c (4*k) = r)
    (hs : ∀ j, j ≤ 4*k → c (4*k-j) = r - c j)
    (he : ∀ j, j ≤ k → C.get (c (4*j)) = D.get (c (4*j)))
    {x : L} (hx : x ∈ C.outputs (oddBlocks r c)) (hy : x ∈ D.outputs (oddBlocks r c))
    {z : Lᵒᵈ} (hz : z ∈ (g.reverseFlag C).outputs (oddBlocks r (fun j => c (2*j))))
    (hw : z ∈ (g.reverseFlag D).outputs (oddBlocks r (fun j => c (2*j)))) :
    ∀ j, j ≤ 4*k → C.get (c j) = D.get (c j) := by
  have hc₂ : Monotone (fun j => c (2*j)) := fun _ _ h => hc (Nat.mul_le_mul_left _ h)
  have hc₄ : Monotone (fun j => c (4*j)) := fun _ _ h => hc (Nat.mul_le_mul_left _ h)
  have hg := (grid_reverse (C := C) (D := D) hc₄ hr
    (fun j hj => by rw [Nat.mul_sub]; exact hs _ (by omega))).mp he
  have hr₂ : c (2*(2*k)) = r := by rw [show 2*(2*k) = 4*k by omega,hr]
  have hh := refine_pairs hc₂ hr₂ (C := g.reverseFlag C) (D := g.reverseFlag D)
    (fun j hj => by rw [show 2*(2*j) = 4*j by omega]; exact hg j hj) hz hw
  have ht := (grid_reverse (C := C) (D := D) hc₂ hr₂
    (fun j hj => by rw [Nat.mul_sub, show 2*(2*k)=4*k by omega]; exact hs _ (by omega))).mpr hh
  rw [show 4*k = 2*(2*k) by omega]
  exact refine_pairs hc hr₂ ht hx hy

private def letters (C : g.Flag) (c : ℕ → ℕ) : Finset {x : L // x ≠ ⊥} :=
  (C.outputs (oddBlocks r c)).subtype (· ≠ ⊥)

private theorem letters_card (C : g.Flag) (h₀ : c 0 = 0) (h₁ : 0 < c 1) (hp : 0 < r) :
    (letters C c).card = (C.outputs (oddBlocks r c)).card := by
  rw [letters,card_subtype]
  apply congrArg Finset.card
  apply filter_true_of_mem
  intro x hx
  exact Flag.output_ne_bot hx Nat.zero_lt_one hp
    (mem_filter.mpr ⟨mem_range.mpr (by omega), 0, by simp [h₀], h₁⟩)


variable (g) in
/-- All choices at the two finest levels are retained, for any
symmetric partition into four times a power of two blocks. -/
theorem cut_weights_general (b : ℕ) (c : ℕ → ℕ) (hc : Monotone c)
    (h₀ : c 0 = 0) (h₁ : 0 < c 1) (hr : c (4*2^b) = r)
    (hs : ∀ j, j ≤ 4*2^b → c (4*2^b-j) = r - c j) :
    (g.flags : ℝ) * log g.flags +
      (∑ C : g.Flag, log (C.outputs (oddBlocks r c)).card) +
      (∑ C : g.dual.Flag, log (C.outputs (oddBlocks r (fun j => c (2*j)))).card) ≤
      (g.flags : ℝ) * (((b:ℝ) + 2) * log (Fintype.card L - 1 : ℕ)) +
      (g.halfLog c (2*2^b) + g.dual.halfLog c (2*2^b)) := by
  have hp : 0 < 4*2^b := by positivity
  have hrp : 0 < r := (h₁.trans_le (hc hp)).trans_eq hr
  obtain ⟨code,hcode⟩ := g.encode b (fun j => c (4*j))
    (fun _ _ h => hc (Nat.mul_le_mul_left _ h)) (by simpa using h₀)
    (h₁.trans_le (hc (by decide))) hr
  let d := fun j => c (2*j)
  let A (C : g.Flag) := ({code C} : Finset _) ×ˢ
    (letters C c ×ˢ letters (g.reverseFlag C) d)
  have hA (C : g.Flag) : (A C).card =
      (C.outputs (oddBlocks r c)).card * ((g.reverseFlag C).outputs (oddBlocks r d)).card := by
    unfold A
    rw [card_product,card_product,card_singleton,one_mul,
      letters_card C h₀ h₁ hrp, letters_card (c := d) (g.reverseFlag C)
        (by simpa [d] using h₀) (h₁.trans_le (hc (by decide))) hrp]
  have ha (C : g.Flag) : 0 < (A C).card := by
    rw [hA]
    exact Nat.mul_pos (C.outputs_pos _) (Flag.outputs_pos _ _)
  have hh := g.code_log c _ hc h₀ hp hr A ha (by
    rintro C D ⟨u,x,z⟩ hx hy
    simp only [A,mem_product,mem_singleton,letters,mem_subtype] at hx hy
    exact refine_both hc hr hs (hcode C D (hx.1.symm.trans hy.1))
      hx.2.1 hy.2.1 hx.2.2 hy.2.2)
  have hsum :
      (∑ C : g.Flag, log (A C).card) =
      (∑ C : g.Flag, log (C.outputs (oddBlocks r c)).card) +
      (∑ C : g.dual.Flag, log (C.outputs (oddBlocks r d)).card) := by
    rw [← Equiv.sum_comp g.reverseFlag, ← sum_add_distrib]
    apply sum_congr rfl
    intro C _
    rw [hA, Nat.cast_mul, log_mul]
    · exact (Nat.cast_pos.mpr (C.outputs_pos _) : (0:ℝ) < _).ne'
    · exact (Nat.cast_pos.mpr (Flag.outputs_pos _ _) : (0:ℝ) < _).ne'
  have hcard : Fintype.card Lᵒᵈ = Fintype.card L := rfl
  rw [hsum,← add_assoc,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hh
  simp only [Ne, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard] at hh
  rw [← sq, ← pow_add,Nat.cast_pow,log_pow,Nat.cast_add,
    Nat.cast_ofNat] at hh
  have e : 4*2^b = 2*2^b + 2*2^b := by omega
  rw [e, g.halfLog_split c _ hc (by rw [← e,hr]) (by rw [← e]; exact fun j hj => hs j (by omega))] at hh
  exact hh


variable (g) in
theorem cut_weights {s : ℕ} (hs : 0 < s) (hr : 16*s = r) :
    (g.flags : ℝ) * log g.flags +
      (∑ C : g.Flag, log (C.outputs (oddBlocks r (fun j => j*s))).card) +
      (∑ C : g.dual.Flag, log (C.outputs (oddBlocks r (fun j => j*(2*s)))).card) ≤
      (g.flags : ℝ) * ((4:ℝ) * log (Fintype.card L - 1 : ℕ)) +
      (g.halfLog (fun j => j*s) 8 + g.dual.halfLog (fun j => j*s) 8) := by
  have h := g.cut_weights_general 2 (fun j => j*s)
    (fun _ _ h => Nat.mul_le_mul_right _ h) (Nat.zero_mul s) (by simpa using hs)
    hr (fun j _ => by rw [Nat.sub_mul]; change 16*s - j*s = _; rw [hr])
  rw [show (fun j : ℕ => 2*j*s) = (fun j => j*(2*s)) from by funext j; ring,
      show ((2:ℕ):ℝ) + 2 = (4:ℝ) by norm_num] at h
  exact h



variable (g) in
/-- Eight blocks, allowing arbitrary symmetric lengths. -/
theorem cut_four (c : ℕ → ℕ) (hc : Monotone c) (h₀ : c 0 = 0)
    (h₁ : 0 < c 1) (hr : c 8 = r)
    (hs : ∀ j, j ≤ 4 → c (4+4-j) = r - c j) :
    (g.flags : ℝ) * log g.flags +
      (∑ C : g.Flag, log (C.outputs (oddBlocks r c)).card) +
      (∑ C : g.dual.Flag, log (C.outputs (oddBlocks r (fun j => c (2*j)))).card) ≤
    (g.flags : ℝ) * ((3:ℝ) * log (Fintype.card L - 1 : ℕ)) +
      (g.halfLog c 4 + g.dual.halfLog c 4) := by
  have hall : ∀ j, j ≤ 8 → c (8-j) = r - c j := by
    intro j hj
    by_cases h : j ≤ 4
    · exact hs _ h
    have he := hs (8-j) (by omega)
    rw [show 4+4-(8-j) = j by omega] at he
    have hl : c (8-j) ≤ r := (hc (Nat.sub_le 8 j)).trans_eq hr
    rw [he,Nat.sub_sub_self hl]
  have ht := g.cut_weights_general 1 c hc h₀ h₁ hr hall
  rw [show ((1:ℕ):ℝ) + 2 = (3:ℝ) by norm_num] at ht
  exact ht

end Kalai.Grading

