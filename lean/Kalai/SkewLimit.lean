import Kalai.SkewCompare
import Kalai.SkewData

/-! Scaling a local entropy majorant and the simultaneous two-sided gain. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Kalai.Skew
open Kalai.Grid

/-- Finite inequalities on the padded powers with rank tending to infinity. -/
structure Model (U L : ℝ) where
  s : Grid.Scale
  A : ℕ → ℕ → ℝ
  total : ℕ → ℝ
  cost : ℕ → ℝ
  flags : Tendsto (fun n => total n / s.val n) atTop (𝓝 U)
  faces : Tendsto (fun n => cost n / s.val n) atTop (𝓝 L)
  bounds : ∀ n i, i ≤ s.pt (1/2) n → 0 ≤ A n i ∧ A n i ≤ 4 * cost n
  main : ∀ n, total n - 2*A n (s.pt (1/2) n) +
    price (2*s.pt (1/2) n) (s.pt (1/2) n) ≤ cost n
  joint : ∀ n k, 0 < k → k < s.pt (1/2) n →
    2 * (price (s.pt (1/2) n) k + A n (s.pt (1/2) n) - A n k) ≤ cost n
  affine : ∀ κ a : ℝ, 0 < 1+κ → 0 ≤ a → Majorant κ a →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k, k < s.pt (1/2) n →
      A n (k+1) ≤ (1+κ)*(k+1:ℝ)*(A n (k+1)-A n k)+a*(k+1)+C

structure Profile (U L : ℝ) (A : ℝ → ℝ) : Prop where
  nonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → 0 ≤ A t
  main : U + log 2 - 2*A (1/2) ≤ L
  joint : ∀ z : ℝ, 0 < z → z < 1/2 →
    2 * (D (1/2) z + A (1/2) - A z) ≤ L
  compare_signed : ∀ κ a : ℝ, 0 < 1+κ → κ ≠ 0 → 0 ≤ a → Majorant κ a →
    ∀ u v : ℝ, 0 < u → u < v → v ≤ 1/2 →
      A u + a/κ*u ≤ (u/v)^(1/(1+κ)) * (A v + a/κ*v)

variable {U L : ℝ} {A : ℝ → ℝ}

theorem Profile.compare (p : Profile U L A) (κ a : ℝ) (hk : 0 < κ)
    (ha : 0 ≤ a) (hma : Majorant κ a) (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1/2) :
    A u + a/κ*u ≤ (u/v)^(1/(1+κ)) * (A v + a/κ*v) :=
  p.compare_signed κ a (by linarith) hk.ne' ha hma u v hu huv hv

theorem Profile.compare_negative (p : Profile U L A) (κ a : ℝ) (hl : -1/2 < κ)
    (hk : κ < 0) (ha : 0 ≤ a) (hma : Majorant κ a)
    (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1/2) :
    A u + a/κ*u ≤ (u/v)^(1/(1+κ)) * (A v + a/κ*v) :=
  p.compare_signed κ a (by linarith) hk.ne ha hma u v hu huv hv

theorem Model.extract (m : Model U L) : ∃ A, Profile U L A := by
  let f := Ultrafilter.of (atTop (α:=ℕ))
  have hf : (f:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let r := m.s.pt (1/2)
  have hA : ∀ t : ℝ, ∃ a : ℝ, t ≤ 1/2 →
      Tendsto (fun n => m.A n (m.s.pt t n) / m.s.val n) (f:Filter ℕ) (𝓝 a) := by
    intro t
    by_cases ht : t ≤ 1/2
    · let g := fun n => m.A n (m.s.pt t n) / m.s.val n
      have bound : (f.map g : Filter ℝ) ≤ 𝓟 (Set.Icc (0:ℝ) (4*L+1)) := by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        apply hf
        filter_upwards [(m.faces.const_mul (4:ℝ)).eventually_lt_const (lt_add_one (4*L))] with n hn
        rw [← mul_div_assoc] at hn
        have e := m.bounds n _ (m.s.mono n ht)
        exact ⟨div_nonneg e.1 (m.s.pos n).le,
          (div_le_div_of_nonneg_right e.2 (m.s.pos n).le).trans hn.le⟩
      obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ bound
      exact ⟨x,fun _ => by rwa [Ultrafilter.coe_map] at hx⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose A hA using hA
  have hr : m.s.ratio r (1/2) := m.s.ratio_pt (by norm_num)
  have h2 : m.s.ratio (fun n => 2*r n) 1 := by
    unfold Grid.Scale.ratio at hr ⊢
    have e := hr.const_mul (2:ℝ)
    norm_num at e
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using e
  refine ⟨A,?_⟩
  constructor
  · intro t _ ht
    apply ge_of_tendsto (hA t ht)
    filter_upwards with n
    exact div_nonneg (m.bounds n _ (m.s.mono n ht)).1 (m.s.pos n).le
  · have hp := (h2.choose hr (by norm_num) (by norm_num)).mono_left hf
    have hD : Grid.D 1 (1/2) = log 2 := by
      unfold Grid.D
      rw [show (1:ℝ)-1/2=1/2 by norm_num,Real.log_div (by norm_num) (by norm_num)]
      simp only [log_one]
      ring
    rw [hD] at hp
    apply le_of_tendsto_of_tendsto
      (((m.flags.mono_left hf).add hp).sub ((hA _ le_rfl).const_mul (2:ℝ))) (m.faces.mono_left hf)
    filter_upwards with n
    rw [← mul_div_assoc, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by unfold r; linarith only [m.main n]) (m.s.pos n).le
  · intro z hz hzr
    have hz' := m.s.ratio_pt hz.le
    have hz0 := (m.s.ratio_pt (le_refl (0:ℝ))).lt hz' hz
    apply le_of_tendsto_of_tendsto
      (((((hr.choose hz' hz hzr).mono_left hf).add (hA _ le_rfl)).sub
        (hA z hzr.le)).const_mul (2:ℝ)) (m.faces.mono_left hf)
    apply hf
    filter_upwards [hz0,hz'.lt hr hzr] with n hn hnk
    rw [← add_div, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (m.joint n _ (lt_of_le_of_lt (Nat.zero_le _) hn) hnk)
      (m.s.pos n).le
  · intro κ a hk hne ha hma u v hu huv hv
    obtain ⟨C,hc,step⟩ := m.affine κ a hk ha hma
    have hz : Tendsto (fun n => (1:ℝ)/m.s.val n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop m.s.large
    have ri := m.s.ratio_pt hu.le
    have rj := m.s.ratio_pt (hu.trans huv).le
    unfold Grid.Scale.ratio at ri rj
    have hfac := ((ri.add hz).div (rj.add hz) (by simpa using (hu.trans huv).ne')).rpow_const
      (Or.inr (show 0 ≤ (1:ℝ)/(1+κ) by positivity))
    simp only [add_zero] at hfac
    have hn : Tendsto (fun n : ℕ => (1/(1+κ):ℝ)/m.s.val n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop m.s.large
    have hfac' := ((ri.sub hn).div (rj.sub hn) (by simpa using (hu.trans huv).ne')).rpow_const
      (Or.inr (show 0 ≤ (1:ℝ)/(1+κ) by positivity))
    simp only [sub_zero] at hfac'
    have hc' : Tendsto (fun n : ℕ => C/m.s.val n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop m.s.large
    have lhs := ((hA u (huv.le.trans hv)).add
      ((ri.mono_left hf).const_mul (a/κ))).sub (hc'.mono_left hf)
    have rhs := ((hA v hv).add ((rj.mono_left hf).const_mul (a/κ))).sub (hc'.mono_left hf)
    have rhs' := ((hfac.mono_left hf).mul rhs).max ((hfac'.mono_left hf).mul rhs)
    rw [sub_zero] at lhs
    rw [max_self,sub_zero] at rhs'
    apply le_of_tendsto_of_tendsto lhs rhs'
    apply hf
    filter_upwards [hn.eventually_lt ri hu] with n hni
    have hi := (div_lt_div_iff_of_pos_right (m.s.pos n)).mp hni
    have hv' := m.s.mono n hv
    have h := Link.finite_signed (m.A n) hk hne hi (m.s.mono n huv.le)
      (fun j _ hj => step n j (hj.trans_le hv'))
    have pos := m.s.pos n
    have hl := div_le_div_of_nonneg_right h pos.le
    simp only [Pi.div_apply, ← add_div, ← sub_div, div_div_div_cancel_right₀ pos.ne']
    rw [← max_div_div_right pos.le] at hl
    simpa only [add_div,sub_div,mul_div_assoc] using hl

end Kalai.Skew
