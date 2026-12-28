import Kalai.ContinuousLimit
import Kalai.ContinuousNumbers
import Kalai.ContinuousConvex
import Kalai.Products

/-!
# A uniform estimate for all real exponents at least two

The cut argument is used at rational exponents only. Monotonicity
on the left passes from rational powers above p to p.
-/
noncomputable section
open Real
namespace Kalai.Grid

private theorem base_pos {p : ℝ} (hp : 2 ≤ p) : 0 < (2:ℝ)^p-2 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (show 1 < p by linarith)
  rwa [Real.rpow_one,← sub_pos] at h

theorem extend_rationals {U L : ℝ}
    (h : ∀ m q : ℕ, 0 < q → 2*q < m →
      U + log ((2:ℝ)^((m:ℝ)/q)-2) ≤ ((m:ℝ)/q)*L)
    (p : ℝ) (hp : 2 ≤ p) : U + log ((2:ℝ)^p-2) ≤ p*L := by
  by_contra! hn
  let ε := U + log ((2:ℝ)^p-2) - p*L
  have he : 0 < ε := sub_pos.mpr hn
  have hl : 0 < |L|+1 := by positivity
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn
    (show p < p + ε/(|L|+1) from lt_add_of_pos_right p (div_pos he hl))
  have hi : 0 ≤ a.num := Rat.num_nonneg.mpr
    ((Rat.cast_nonneg (K := ℝ)).mp (by linarith only [hp,ha]))
  have e : (a:ℝ) = (a.num.toNat:ℝ)/a.den := by
    rw [Rat.cast_def,← Int.cast_natCast a.num.toNat,Int.toNat_of_nonneg hi]
  have hd : (0:ℝ) < a.den := Nat.cast_pos.mpr a.den_pos
  have m : (2:ℝ)*a.den < a.num.toNat :=
    (lt_div_iff₀ hd).mp (by rw [← e]; exact hp.trans_lt ha)
  have u := h _ _ a.den_pos (show 2*a.den < a.num.toNat by exact_mod_cast m)
  rw [← e] at u
  have v := log_le_log (base_pos hp)
    (show (2:ℝ)^p-2 ≤ (2:ℝ)^(a:ℝ)-2 by linarith only [(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha.le)])
  have b := (lt_div_iff₀ hl).mp (show (a:ℝ)-p < ε/(|L|+1) by linarith only [hb])
  have f := mul_le_mul_of_nonneg_left (le_abs_self L) (sub_nonneg.mpr ha.le)
  unfold ε at b
  linarith only [u,v,b,f,ha]

/-- Extract a normalized log bound from the system at each scale. -/
theorem real_log {U L : ℝ}
    (sys : ∀ r k : ℝ, 0 < k → k < r → ∃ A, Data r k A (2*r*U) (2*r*L))
    (p : ℝ) (hp : 2 ≤ p) : U + log ((2:ℝ)^p-2) ≤ p*L := by
  refine extend_rationals ?_ p hp
  intro m q hq hm
  let z := (m:ℝ)/q
  let r := (2:ℝ)^(z-1)-1
  let k := (2:ℝ)^(z-2)-1
  have hz : 2 < z := (lt_div_iff₀ (by positivity : (0:ℝ)<q)).mpr (by exact_mod_cast hm)
  have hk : 0 < k := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
  have hkr : k < r := by
    unfold k r
    linarith only [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show z-2<z-1 by linarith)]
  obtain ⟨A,h⟩ := sys r k hk hkr
  have u : 2*r*U ≤ z*(2*r*L) - 2*r*log (2*r) := rational hq hm rfl rfl h
  have e : (2:ℝ)^z-2 = 2*r := by
    unfold r
    conv => lhs; rw [show z=1+(z-1) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    ring
  change U + log ((2:ℝ)^z-2) ≤ z*L
  rw [e]
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by linarith)
  linarith only [u]

end Kalai.Grid

namespace Kalai.Grading
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {d : ℕ} (g : Grading L (d+1))

private theorem Wpos : 0 < g.flags / (d.factorial:ℝ) :=
  div_pos (Nat.cast_pos.mpr g.flags_pos) (by positivity)

private theorem by_log (hd : 0 < d)
    (p : ℝ) (hp : 2 ≤ p) :
    log (g.flags / (d.factorial:ℝ)) / d + log ((2:ℝ)^p-2) ≤
      p * (log ((Fintype.card L - 1 : ℕ):ℝ) / d) := by
  apply Grid.real_log _ p hp
  intro r k hk hkr
  simpa only [div_mul_eq_mul_div,← mul_div_assoc] using Grid.for_grading g hd hk hkr

section
variable (hd : 0 < d)
include hd
/-- Continuous family, without any symmetry or lower flag hypothesis. -/
theorem flag_real (p : ℝ) (hp : 2 ≤ p) :
    (g.flags / (d.factorial : ℝ)) * ((2:ℝ)^p-2)^d ≤ ((Fintype.card L - 1 : ℕ):ℝ)^p := by
  have hn := Realized.faces_pos g
  have hw := Wpos g
  have hb := Grid.base_pos hp
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hw.ne' (by positivity),log_pow,log_rpow hn]
  have h := g.by_log hd p hp
  field_simp at h
  linarith

theorem real_sharp_faces (hlow : 2^d * d.factorial ≤ g.flags) :
    (2.3063274:ℝ)^d ≤ ((Fintype.card L - 1 : ℕ):ℝ) := by
  have hl : (2:ℝ)^d ≤ g.flags / (d.factorial:ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hlow)
  have h := log_le_log (by positivity) hl
  rw [log_pow] at h
  have z := Grid.sharp_number (g.by_log hd)
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [h]))
  apply (log_le_log_iff (by positivity) (Realized.faces_pos g)).mp
  rw [log_pow,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp z

theorem real_weak_faces (hlow : (π/2)^d * d.factorial ≤ (g.flags:ℝ)) :
    (2.166849:ℝ)^d ≤ ((Fintype.card L - 1 : ℕ):ℝ) := by
  have hl := (le_div_iff₀ (by positivity)).mpr hlow
  have h := log_le_log (by positivity) hl
  rw [log_pow] at h
  have z := Grid.weak_number (g.by_log hd)
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [h]))
  apply (log_le_log_iff (by positivity) (Realized.faces_pos g)).mp
  rw [log_pow,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp z
end
end Kalai.Grading
