import Kalai.PathPairs
import Kalai.PathPowers
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From a finite family of walks to every large dimension

Write `d - 1 = n k + q`, with `k = r - J` the gain per walk. Each final
padding block contributes exactly one to the dimension. The two strict
inequalities in `Rich` absorb the bounded padding and the linear factor `d`.
-/
namespace Kalai.Section
open Finset Filter

private theorem flag_growth {a k : ℕ} (ha : 2^k < a) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q < k → (n*k+q+1) * 2^(n*k+q+1) ≤ a^n := by
  have h : (2:ℝ)^k < a := by exact_mod_cast ha
  have ha' : (0:ℝ) < a := lt_trans (by positivity) h
  have hr := (div_lt_one ha').mpr h
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hr).const_mul
    ((2:ℝ)*k*2^k)
  filter_upwards [lim.eventually (gt_mem_nhds (by simp : (2:ℝ)*k*2^k*0 < 1)),
    eventually_ge_atTop 1] with n hn hn'
  intro q hq
  have hk : k ≤ n*k := by simpa using Nat.mul_le_mul_right k hn'
  have hd : n*k+q+1 ≤ n*(2*k) := by rw [mul_left_comm n 2]; omega
  have hb : n*(2*k) * 2^(n*k+k) < a^n := by
    simp only [pow_one, div_pow, ← mul_div_assoc, div_lt_one (pow_pos ha' n)] at hn
    suffices (n:ℝ)*(2*k) * 2^(n*k+k) < (a:ℝ)^n by exact_mod_cast this
    rw [pow_add, mul_comm n k, pow_mul]
    convert hn using 1
    ring
  exact le_trans (Nat.mul_le_mul hd (Nat.pow_le_pow_right (by decide) (by omega))) hb.le

private theorem face_growth {M k : ℕ} (h : (4:ℝ)^M < 2.4353^k) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q < k → (4:ℝ)^(n*M+q) < 2.4353^(n*k+q+1) := by
  have hr := (one_lt_div (by positivity : (0:ℝ) < 4^M)).mpr h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop (4^k))]
    with n hn
  intro q hq
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_mul, ← pow_mul] at hn
  calc
    (4:ℝ)^(n*M+q) = 4^q * 4^(M*n) := by rw [add_comm, pow_add, mul_comm n M]
    _ ≤ 4^k * 4^(M*n) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq.le)
      (by positivity)
    _ < 2.4353^(k*n) := hn
    _ ≤ 2.4353^(n*k+q+1) := pow_le_pow_right₀ (by norm_num) (by rw [mul_comm k n]; omega)

private theorem many_copies {k : ℕ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => (d-1)/k) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro n
  filter_upwards [eventually_ge_atTop (n*k+1)] with d hd
  exact (Nat.le_div_iff_mul_le hk).mpr (by omega)

/-- All large dimensions occur, using sections directly with no product construction. -/
theorem abundant : Rich → Abundant := by
  rintro ⟨M,r,J,L,hJ,hr,hM,hk,ha,hf,hL⟩
  let k := r-J
  have hkp : 0 < k := Nat.sub_pos_of_lt hr
  have lim := many_copies hkp
  unfold Abundant
  filter_upwards [lim.eventually (flag_growth ha), lim.eventually (face_growth hf),
    lim.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with d fl fa hn hd
  let n := (d-1)/k
  let q := (d-1)%k
  have hq : q < k := Nat.mod_lt _ hkp
  have he : n*k+q+1 = d := by
    rw [mul_comm n k]
    unfold n q
    rw [Nat.div_add_mod]
    omega
  have hn' : 0 < n := hn
  have hfl : d * 2^d ≤ L.card^n := by rw [← he]; exact fl q hq
  have hfa : (4:ℝ)^(n*M+q) < 2.4353^d := by rw [← he]; exact fa q hq
  have hj' : J ≤ n*J := by simpa using Nat.mul_le_mul_right J (show 1 ≤ n from hn')
  have hr' := Nat.mul_lt_mul_of_pos_left hr hn'
  have hM' := Nat.mul_lt_mul_of_pos_left hM hn'
  rw [mul_left_comm n 2] at hM'
  have hk' := Nat.mul_le_mul_left n hk
  have he' : n*k = n*r-n*J := Nat.mul_sub _ _ _
  obtain ⟨K, hc, hw⟩ := padded_walks hL n q
  refine ⟨n*M+q, n*r+2*q, n*J+q, K.image walkPair, by omega, by omega, by omega,
    by omega, ?_, ?_, hfa, ?_⟩
  · rw [Nat.mul_sub] at hk'
    omega
  · have hinj : Set.InjOn walkPair ↑K := by
      intro x hx y hy hxy
      exact walkPair_inj (hw x hx).1 (hw y hy).1 ((hw x hx).2.1.trans (hw y hy).2.1.symm) hxy
    rw [card_image_of_injOn hinj, hc]
    exact hfl
  intro a ha'
  obtain ⟨l, hl, rfl⟩ := mem_image.mp ha'
  obtain ⟨w, hlen, hs, ht⟩ := hw l hl
  rw [← hlen, ← hs, ← ht]
  exact walkPair_valid w

end Kalai.Section
