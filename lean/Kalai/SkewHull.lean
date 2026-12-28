import Kalai.SkewPower
import Kalai.Hull

/-! The skew inequality for ordinary faces and flags in the original vector space. -/
noncomputable section
open Set Module Real
namespace Kalai.Hull
open Kalai.Skew

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}
  (poly : ∃ V : Finset E, P = convexHull ℝ (V : Set E))
  (hint : (interior P).Nonempty) (dim : finrank ℝ E = d) (hd : 0 < d)
include poly hint dim

/-- The ordinary counts are realized together with a rank-sized real factorization. -/
theorem geometric_ordinary :
    GeometricallyRealized d (ordinaryCount P)
      (Nat.card (ProperFlags P d) / (d.factorial : ℝ)) ∧
    (0:ℝ) < ordinaryCount P ∧ (0:ℝ) < Nat.card (ProperFlags P d) / (d.factorial : ℝ) := by
  obtain ⟨α,_,v,rfl,hv,hn⟩ := hull_data poly hint
  have hr : Exposed.rank (Exposed.lift v) ⊤ = d+1 := by rw [Exposed.rank_lift v hv,dim]
  let g := Exposed.grading _ hr
  have hg : HasVectors g :=
    ⟨↥(Exposed.space (Exposed.lift v) ⊤),inferInstance,inferInstance,inferInstance,
      ⟨Exposed.realization _ hr⟩⟩
  rw [ordinary_eq v,faceCount_eq,Exposed.faceCount_eq,proper_eq_flags v hn dim,
    flagCount_eq,Exposed.flagCount_eq _ hr]
  exact ⟨GeometricallyRealized.of_grading g hg,Realized.faces_pos g,
    div_pos (Nat.cast_pos.mpr g.flags_pos) (by positivity)⟩

include hd

theorem skew_profile :
    ∃ A, Profile (log (Nat.card (ProperFlags P d) / (d.factorial : ℝ)) / d)
      (log (ordinaryCount P) / d) A := by
  obtain ⟨p,hn,hw⟩ := geometric_ordinary poly hint dim
  obtain ⟨m⟩ := model_of_vectors p hd hn hw
  exact m.extract

/-- A continuum of flag-to-face bounds, stated without a face-count target. -/
theorem skew_tradeoff {κ a z R : ℝ}
    (hk : 0 < κ) (ha : 0 ≤ a) (hma : Majorant κ a) (hz : 0 < z) (hzh : z < 1/2)
    (hR : (z/(1/2))^(1/(1+κ)) ≤ R) (hR' : R ≤ 1) :
    (1-R)*(log (Nat.card (ProperFlags P d) / (d.factorial : ℝ)) / d + log 2)
      + 2*Grid.D (1/2) z - 2*(a/κ)*(R/2-z) ≤ (2-R)*(log (ordinaryCount P) / d) := by
  obtain ⟨_,model⟩ := skew_profile poly hint dim hd
  exact model.score hk ha hma hz hzh hR hR'

theorem skew_consequence {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hlow : w^d * d.factorial ≤ (Nat.card (ProperFlags P d):ℝ))
    (score : ∀ {U L : ℝ}, Model U L → log w ≤ U → log b < L) :
    b^d < (ordinaryCount P : ℝ) := by
  obtain ⟨p,hn,_⟩ := geometric_ordinary poly hint dim
  exact faces_of_model hd p hn hw hb ((le_div_iff₀ (by positivity)).mpr hlow) score

theorem skew_one_sharp (hma : Majorant 0.14 0.234696)
    (hlow : 2^d * d.factorial ≤ Nat.card (ProperFlags P d)) :
    (2.40067:ℝ)^d < ordinaryCount P := by
  apply skew_consequence poly hint dim hd (w:=2) (by norm_num) (by norm_num)
    (by exact_mod_cast hlow)
  exact fun m h => m.sharp hma h

theorem skew_one_weak (hma : Majorant 0.3 0.188314)
    (hlow : (π/2)^d * d.factorial ≤ (Nat.card (ProperFlags P d):ℝ)) :
    (2.21038:ℝ)^d < ordinaryCount P := by
  apply skew_consequence poly hint dim hd (by positivity) (by norm_num) hlow
  exact fun m h => m.weak hma h


/-- Multiplicative form of the flag-to-face inequality. -/
theorem skew_power_compare {κ a z R : ℝ}
    (hk : 0 < κ) (ha : 0 ≤ a) (hma : Majorant κ a) (hz : 0 < z) (hzh : z < 1/2)
    (hR : (z/(1/2))^(1/(1+κ)) ≤ R) (hR' : R < 1) :
    Nat.card (ProperFlags P d) / (d.factorial : ℝ) *
      (2 * exp ((2*Grid.D (1/2) z - 2*(a/κ)*(R/2-z)) / (1-R))) ^ d ≤
      (ordinaryCount P : ℝ)^((2-R)/(1-R)) := by
  obtain ⟨_,hn,hw⟩ := geometric_ordinary poly hint dim
  have hs := skew_tradeoff poly hint dim hd hk ha hma hz hzh hR hR'.le
  apply (log_le_log_iff (mul_pos hw (by positivity)) (by positivity)).mp
  rw [log_mul hw.ne' (by positivity),log_pow,log_mul (by norm_num) (exp_pos _).ne',
    log_exp,log_rpow hn]
  have hd' : 0 < (d:ℝ) := by positivity
  have hR'' : 0 < 1-R := sub_pos.mpr hR'
  field_simp at hs ⊢
  linarith only [hs]

end Kalai.Hull
