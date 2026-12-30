import Kalai.MomentData
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Moment points, supporting hyperplanes and positive relations

Take parameters `-i` so that negative factors in a nodal polynomial are counted
by positions *before* `i`. The constant coordinate homogenises both the cutting
map and the supporting functions. The top coefficient in Lagrange interpolation
supplies the positive relation on every marked subset.
-/
noncomputable section
namespace Kalai.Section
open Finset Polynomial

namespace Moment

def node (i : ℕ) : ℝ := -(i : ℝ)

def point (n i : ℕ) : Space n := fun k => (node i)^k.val

/-- A polynomial of degree less than `n` acts on the moment points by evaluation. -/
def test (n : ℕ) (P : ℝ[X]) : Space n →ₗ[ℝ] ℝ :=
  ∑ k : Fin n, P.coeff k.val • (LinearMap.proj k : Space n →ₗ[ℝ] ℝ)

theorem test_point {n : ℕ} {P : ℝ[X]} (h : P.natDegree < n) (i : ℕ) :
    test n P (point n i) = P.eval (node i) := by
  rw [test, LinearMap.sum_apply, eval_eq_sum_range' h, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem nodes (s : Finset ℕ) : Set.InjOn node s := by
  intro i _ j _ hij
  simpa [node] using hij

theorem independent {n : ℕ} {s : Finset ℕ} (hs : s.card ≤ n) :
    LinearIndependent ℝ (fun i : ↥s => point n i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hdeg : (Lagrange.basis s node i.val).natDegree < n := by
    rw [Lagrange.natDegree_basis (nodes s) i.property]
    have := card_pos.mpr (show s.Nonempty from ⟨i, i.property⟩)
    omega
  have he := congrArg (test n (Lagrange.basis s node i.val)) hg
  rw [map_sum, map_zero, sum_eq_single i] at he
  · simpa only [map_smul, test_point hdeg, Lagrange.eval_basis_self (nodes s) i.property,
      smul_eq_mul, mul_one] using he
  · intro j _ hj
    rw [map_smul, test_point hdeg, Lagrange.eval_basis_of_ne
      (show i.val ≠ j.val from fun h => hj (Subtype.ext h.symm)) j.property, smul_zero]
  · simp

private theorem sign_product (s : Finset ℕ) (m : ℕ) (f : ℕ → ℝ)
    (neg : ∀ i ∈ s, i < m → f i < 0) (pos : ∀ i ∈ s, ¬i < m → 0 < f i) :
    ∃ a : ℝ, 0 < a ∧ ∏ i ∈ s, f i = (-1) ^ (s.filter (· < m)).card * a := by
  refine ⟨(∏ i ∈ s with i < m, -f i) * (∏ i ∈ s with ¬ i < m, f i), ?_, ?_⟩
  · exact mul_pos
      (prod_pos fun i hi => neg_pos.mpr (neg i (mem_filter.mp hi).1 (mem_filter.mp hi).2))
      (prod_pos fun i hi => pos i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  · rw [← mul_assoc, ← prod_neg, prod_congr rfl (g := f) (fun i _ => neg_neg (f i))]
    exact (prod_filter_mul_prod_filter_not s (· < m) f).symm

private theorem sign_nodes {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    ∃ a : ℝ, 0 < a ∧ ∏ j ∈ s, (node i - node j) =
      (-1) ^ (s.filter (· < i)).card * a := by
  apply sign_product
  · intro j _ hj
    exact sub_neg.mpr (neg_lt_neg (Nat.cast_lt.mpr hj))
  · intro j hj hij
    have hji : i ≠ j := fun h => hi (h ▸ hj)
    exact sub_pos.mpr (neg_lt_neg (Nat.cast_lt.mpr (show i < j by omega)))

/-- The nodal polynomial vanishes exactly on the selected positions, with
positive values at all other positions by the evenness condition. -/
theorem supporting {M r J : ℕ} {S T : Finset ℕ} (h : Valid M r J S T) :
    ∃ f : Space (r+1) →ₗ[ℝ] ℝ,
      (∀ i ∈ S, f (point (r+1) i) = 0) ∧
      (∀ i ∈ range (2*M), i ∉ S → 0 < f (point (r+1) i)) := by
  have hdeg : (Lagrange.nodal S node).natDegree < r+1 := by
    rw [Lagrange.natDegree_nodal, h.sizeS]; exact Nat.lt_succ_self _
  refine ⟨test (r+1) (Lagrange.nodal S node), ?_, ?_⟩
  · intro i hi
    rw [test_point hdeg, Lagrange.eval_nodal]
    exact prod_eq_zero hi (sub_self _)
  · intro i _ hi
    obtain ⟨a, ha, he⟩ := sign_nodes hi
    rw [test_point hdeg, Lagrange.eval_nodal, he, (Nat.even_iff.mpr (h.even i hi)).neg_one_pow,
      one_mul]
    exact ha

/-- Roots lie halfway between consecutive blocks of two positions. -/
def blocks (M : ℕ) : ℝ[X] :=
  Lagrange.nodal (range (M-1)) (fun k => -(2 * (k : ℝ) + 3/2))

theorem sign_blocks {M i : ℕ} (hi : i ∈ range (2*M)) :
    ∃ a : ℝ, 0 < a ∧ (blocks M).eval (node i) = (-1) ^ (i / 2) * a := by
  have h : i < 2*M := mem_range.mp hi
  have hfilter : (range (M-1)).filter (· < i / 2) = range (i / 2) := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [blocks, Lagrange.eval_nodal]
  have he := sign_product (range (M-1)) (i / 2)
    (fun k => node i - -(2 * (k : ℝ) + 3/2))
  rw [hfilter, card_range] at he
  apply he
  · intro k _ hk
    have hh : 2 * (k : ℝ) + 2 ≤ i := by exact_mod_cast (show 2*k+2 ≤ i by omega)
    unfold node
    linarith
  · intro k _ hk
    have hh : (i : ℝ) ≤ 2 * k + 1 := by exact_mod_cast (show i ≤ 2*k+1 by omega)
    unfold node
    linarith

def cut (M r J : ℕ) : Space (r+1) →ₗ[ℝ] Space (J-1) :=
  LinearMap.pi fun k : Fin (J-1) => test (r+1) (blocks M * X ^ k.val)

theorem cut_point {M r J : ℕ} (hjr : J < r) (hm : M ≤ r-J) (i : ℕ) :
    cut M r J (point (r+1) i) = (blocks M).eval (node i) • point (J-1) i := by
  ext k
  have hdeg : (blocks M * X ^ k.val).natDegree < r+1 := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [blocks, Lagrange.natDegree_nodal, card_range, natDegree_X_pow]
    omega
  change test _ _ _ = _ * (node i)^k.val
  rw [test_point hdeg, eval_mul, eval_pow, eval_X]


private theorem blocks_ne {M i : ℕ} (hi : i ∈ range (2*M)) :
    (blocks M).eval (node i) ≠ 0 := by
  obtain ⟨a, ha, he⟩ := sign_blocks hi
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha.ne'

/-- Any `J-1` marked labels span the target since their nonzero scalar factors
can be removed. -/
theorem spanning {M r J : ℕ} {S T : Finset ℕ} (hJ : 2 ≤ J) (hjr : J < r)
    (hm : M ≤ r-J) (h : Valid M r J S T) :
    Submodule.span ℝ (Set.range fun i : ↥T => cut M r J (point (r+1) i)) = ⊤ := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card from h.sizeT.symm ▸ (show 0 < J by omega))
  have hcard : (T.erase i).card = J-1 := by rw [card_erase_of_mem hi, h.sizeT]
  have hspan := (independent hcard.le).span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_coe, hcard, Module.finrank_pi, Fintype.card_fin])
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hj : j.val ∈ T := (mem_erase.mp j.property).2
  have hn := blocks_ne (h.small (h.sub hj))
  have hmj : cut M r J (point (r+1) j) ∈
      Submodule.span ℝ (Set.range fun i : ↥T => cut M r J (point (r+1) i)) :=
    Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  rw [cut_point hjr hm] at hmj
  simpa only [inv_smul_smul₀ hn] using! Submodule.smul_mem _ ((blocks M).eval (node j))⁻¹ hmj

private def denom (T : Finset ℕ) (i : ℕ) : ℝ :=
  ∏ j ∈ T.erase i, (node i - node j)

private theorem correction_pos {M r J : ℕ} {S T : Finset ℕ} (h : Valid M r J S T)
    {i : ℕ} (hi : i ∈ T) : 0 < (blocks M).eval (node i) * denom T i := by
  obtain ⟨a, ha, ea⟩ := sign_blocks (h.small (h.sub hi))
  obtain ⟨b, hb, eb⟩ := sign_nodes (notMem_erase i T)
  have he : (T.erase i).filter (· < i) = T.filter (· < i) := by
    ext j
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  rw [he, neg_one_pow_eq_pow_mod_two, h.alt i hi] at eb
  rw [neg_one_pow_eq_pow_mod_two] at ea
  rw [ea, denom, eb, mul_mul_mul_comm, ← sq, ← pow_mul, mul_comm (i / 2 % 2),
    pow_mul, neg_one_sq, one_pow, one_mul]
  exact mul_pos ha hb

/-- For degrees below `J-1` the top coefficient in the interpolation formula
is zero. The block and denominator factors have matching signs. -/
theorem balanced {M r J : ℕ} {S T : Finset ℕ} (hjr : J < r) (hm : M ≤ r-J)
    (h : Valid M r J S T) : ∃ w : ℕ → ℝ,
      (∀ i ∈ T, 0 < w i) ∧ ∑ i ∈ T, w i • cut M r J (point (r+1) i) = 0 := by
  refine ⟨fun i => ((blocks M).eval (node i) * denom T i)⁻¹,
    fun _ hi => inv_pos.mpr (correction_pos h hi), ?_⟩
  ext k
  have hk : k.val < T.card - 1 := by rw [h.sizeT]; exact k.isLt
  have hdeg : (X ^ k.val : ℝ[X]).degree < T.card := by
    rw [degree_X_pow]
    exact_mod_cast (show k.val < T.card by omega)
  have hz := Lagrange.coeff_eq_sum (nodes T) hdeg
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; exact hk)] at hz
  rw [Finset.sum_apply, Pi.zero_apply, hz]
  apply sum_congr rfl
  intro i hi
  rw [cut_point hjr hm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    eval_pow, eval_X]
  change (_ * denom T i)⁻¹ * (_ * (node i)^k.val) = (node i)^k.val / denom T i
  have hn := blocks_ne (h.small (h.sub hi))
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hn, div_eq_mul_inv, mul_comm]

end Moment

open Moment in
theorem moments {M r J : ℕ} (hJ : 2 ≤ J) (hjr : J < r) (hm : M ≤ r-J) :
    ∃ m : Model M r J, m.x = point (r+1) ∧ m.B = cut M r J := by
  refine ⟨{
    x := point (r+1)
    mass := LinearMap.proj 0
    B := cut M r J
    norm := fun i _ => ?_
    indep := fun h => independent (h.sizeS.trans_le (Nat.le_succ r))
    expose := fun h => supporting h
    span := fun h => spanning hJ hjr hm h
    balance := fun h => balanced hjr hm h
  }, rfl, rfl⟩
  exact pow_zero (node i)

end Kalai.Section
