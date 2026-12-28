import Kalai.Constants
import Kalai.WeightedData

/-!
# Analytic limit of a weighted cut certificate

Stirling's formula is used on a finite list of prices. Cartesian powers
remove the rank correction, the extra bottom element and the padding.
-/

open Filter Real
open scoped Topology
noncomputable section
namespace Kalai.WCut

def cutFactor (c : Cut) : ℝ :=
  let (l,r,k,w) := c
  chooseBase (r-l) k ^ w

def maskFactor (c : Mask) : ℝ :=
  let (l,x,r,f,g,w) := c
  (chooseBase (x-l) f * chooseBase (r-x) g / chooseBase (r-l) (f+g)) ^ w

def factor (D : Data) : ℝ :=
  (D.1.map cutFactor).prod * (D.2.map maskFactor).prod

def validCut (c : Cut) : Bool :=
  let (l,r,k,_) := c
  decide (k < r-l)

def validMask (c : Mask) : Bool :=
  let (l,x,r,f,g,_) := c
  decide (f < x-l ∧ g < r-x ∧ f+g < r-l)

def valid (D : Data) : Bool := D.1.all validCut && D.2.all validMask

private def Converges (f : ℕ → ℝ) (b : ℝ) : Prop :=
  0 < b ∧ Tendsto (fun s : ℕ => f s / s) atTop (𝓝 (log b))

private theorem price_tendsto (n k : ℕ) (h : k < n) :
    Converges (fun s => price s n k) (chooseBase n k) := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simp [Converges, price, chooseBase, (show (n:ℝ)^n ≠ 0 by positivity)]
  have u := Rate.choose n k hk h
  exact ⟨u.base,by simpa only [zero_mul,sub_zero,price,chooseBase] using u.tendsto⟩

private theorem cut_tendsto (c : Cut) (h : validCut c) :
    Converges (fun s => cutGain s c) (cutFactor c) := by
  obtain ⟨l,r,k,w⟩ := c
  have t := price_tendsto (r-l) k (by simpa [validCut] using h)
  refine ⟨pow_pos t.1 w,?_⟩
  simp only [cutGain,cutFactor,log_pow,mul_div_assoc]
  exact t.2.const_mul (w:ℝ)

private theorem mask_tendsto (c : Mask) (h : validMask c) :
    Converges (fun s => maskGain s c) (maskFactor c) := by
  obtain ⟨l,x,r,f,g,w⟩ := c
  simp [validMask] at h
  have a := price_tendsto (x-l) f h.1
  have b := price_tendsto (r-x) g h.2.1
  have c := price_tendsto (r-l) (f+g) h.2.2
  refine ⟨pow_pos (div_pos (mul_pos a.1 b.1) c.1) w,?_⟩
  simp only [maskGain,maskFactor,log_pow,
    log_div (mul_pos a.1 b.1).ne' c.1.ne',log_mul a.1.ne' b.1.ne']
  simp only [mul_div_assoc,sub_div,add_div]
  exact ((a.2.add b.2).sub c.2).const_mul (w:ℝ)

private theorem list_tendsto {α : Type} {p : α → Bool} {f : ℕ → α → ℝ} {g : α → ℝ}
    (base : ∀ c, p c → Converges (fun s => f s c) (g c))
    (T : List α) (ht : T.all p) :
    Converges (fun s => (T.map (f s)).sum) ((T.map g).prod) := by
  induction T with
  | nil => simp [Converges]
  | cons c t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ht
    have a := base c ht.1
    have b := ih ht.2
    refine ⟨mul_pos a.1 b.1,?_⟩
    simp only [List.map_cons,List.sum_cons,List.prod_cons,add_div,log_mul a.1.ne' b.1.ne']
    exact a.2.add b.2

theorem factor_rate (D : Data) (h : valid D) :
    0 < factor D ∧ Tendsto (fun s : ℕ => gain D s / s) atTop (𝓝 (log (factor D))) := by
  simp only [valid,Bool.and_eq_true] at h
  have a := list_tendsto cut_tendsto D.1 h.1
  have b := list_tendsto mask_tendsto D.2 h.2
  refine ⟨mul_pos a.1 b.1,?_⟩
  simp only [gain,factor,add_div,log_mul a.1.ne' b.1.ne']
  exact a.2.add b.2

set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
theorem sharp_cert : (2.3053:ℝ)^224 < 2^64 * factor dataSharp ^ 2 := by
  norm_num [factor,dataSharp,cutFactor,maskFactor,chooseBase]

set_option maxHeartbeats 2500000 in
set_option exponentiation.threshold 4096 in
theorem weak_cert : (2.16662:ℝ)^4032 < 1.57079^960 * factor dataWeak ^ 2 := by
  norm_num [factor,dataWeak,cutFactor,maskFactor,chooseBase]

private theorem shift_rate {f : ℕ → ℝ} {b : ℝ} {d : ℕ} (hd : 0 < d)
    (h : Tendsto (fun s : ℕ => f s / (s : ℝ)) atTop (𝓝 b)) :
    Tendsto (fun k : ℕ => f (k*d+1) / k) atTop (𝓝 (b*d)) := by
  have hk : Tendsto (fun k : ℕ => k*d+1) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hd).trans (Nat.le_succ _)) tendsto_id
  have ht : Tendsto (fun k : ℕ => ((k*d+1 : ℕ) : ℝ) / k) atTop (𝓝 (d : ℝ)) := by
    have p := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (d : ℝ)
    rw [add_zero] at p
    refine p.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hpos
    push_cast
    field_simp
  refine ((h.comp hk).mul ht).congr fun k => ?_
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]



/-- Finite log inequality applied to the padded Cartesian powers. -/
def WindowBound (D : Data) (u p : ℕ) : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {r : ℕ} (g : Grading L r), r = 16*s →
    (u:ℝ) * log (g.flags / (r.factorial:ℝ)) + 2 * gain D s ≤
      (p:ℝ) * log (Fintype.card L)

private theorem limit_step {d u p : ℕ} {N W M V : ℝ} {D : Data}
    (hd : 0 < d) (hw : 0 < W) (hn : 0 < N) (hv : 0 < V) (hm : 0 < M)
    (ok : valid D)
    (bound : ∀ k : ℕ,
      (u:ℝ) * log (W^(16*k) * V / (16 * (↑(k*d+1 : ℕ):ℝ))) + 2 * gain D (k*d+1)
        ≤ (p:ℝ) * log (N^(16*k) * M)) :
    W^(u*16) * (factor D ^ 2)^d ≤ N^(p*16) := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have const (c : ℝ) := (tendsto_const_nhds (x := c)).div_atTop cast
  have hD := factor_rate D ok
  have left := ((((const (log V)).const_add (16 * log W)).sub
    ((const (log 16)).add (shift_rate (f := fun s => log s) hd Rate.log_over_nat))).const_mul
      (u:ℝ)).add ((shift_rate hd hD.2).const_mul (2:ℝ))
  have right := ((const (log M)).const_add (16 * log N)).const_mul (p:ℝ)
  have step : (u:ℝ) * (16 * log W) + 2 * (log (factor D)*d) ≤ (p:ℝ) * (16 * log N) := by
    simp only [zero_mul, add_zero, sub_zero] at left right
    apply le_of_tendsto_of_tendsto left right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (k:ℝ) ≠ 0 := by positivity
    have h := div_le_div_of_nonneg_right (bound k) (show (0:ℝ) ≤ k by positivity)
    rw [log_div (by positivity : W^(16*k)*V ≠ 0) (by positivity : (16:ℝ)*↑(k*d+1 : ℕ) ≠ 0),
      log_mul (by positivity : W^(16*k) ≠ 0) hv.ne', log_pow,
      log_mul (by norm_num : (16:ℝ) ≠ 0) (by positivity : (↑(k*d+1 : ℕ):ℝ) ≠ 0),
      log_mul (by positivity : N^(16*k) ≠ 0) hm.ne', log_pow] at h
    push_cast at h
    push_cast
    field_simp at h ⊢
    linarith only [h]
  apply (Real.log_le_log_iff (mul_pos (pow_pos hw _) (pow_pos (pow_pos hD.1 _) _))
    (pow_pos hn _)).mp
  rw [log_mul (pow_pos hw _).ne' (pow_pos (pow_pos hD.1 _) _).ne',log_pow,log_pow,log_pow,log_pow]
  push_cast
  linarith only [step]

theorem all_ranks {d u p : ℕ} {D : Data} (ok : valid D) (bound : WindowBound D u p)
    {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] (g : Grading L (d+1)) (hd : 0 < d) :
    (g.flags / (d.factorial:ℝ))^(u*16) * (factor D ^ 2)^d ≤
      ((Fintype.card L - 1 : ℕ):ℝ)^(p*16) := by
  obtain ⟨M,V,hm,hv,pad⟩ := Realized.padding 15
  have hw : 0 < g.flags / (d.factorial:ℝ) :=
    div_pos (Nat.cast_pos.mpr g.flags_pos) (by positivity)
  refine limit_step hd hw (Realized.faces_pos g) hv
    (show 0 < 2*M by positivity) ok ?_
  intro k
  let e := 16*k*d + 15
  have he : e+1 = 16*(k*d+1) := by unfold e; ring
  obtain ⟨B,i₁,i₂,i₃,b,eq,hb⟩ := (Realized.of_grading g).powers pad hw hv (16*k)
  have z := bound (k*d+1) (by omega) b he
  refine le_trans (add_le_add_left ?_ _) (z.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    have hre : (16:ℝ) * ↑(k*d+1 : ℕ) = (↑(e+1:ℕ):ℝ) := by exact_mod_cast he.symm
    rw [hre, Nat.factorial_succ, Nat.cast_mul]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_comm (↑(e+1:ℕ):ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Realized.nontrivial b
    apply Real.log_le_log (by positivity)
    rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,eq]
    have hc := Fintype.one_lt_card (α := B)
    exact_mod_cast (by omega : Fintype.card B ≤ 2*(Fintype.card B - 1))


theorem sharp_all {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} (g : Grading L (d+1)) (hd : 0 < d)
    (hb : WindowBound dataSharp 4 14) :
    (g.flags / (d.factorial:ℝ))^64 * (factor dataSharp ^ 2)^d ≤
      ((Fintype.card L - 1 : ℕ):ℝ)^224 :=
  all_ranks (by decide) hb g hd

theorem weak_all {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} (g : Grading L (d+1)) (hd : 0 < d)
    (hb : WindowBound dataWeak 60 252) :
    (g.flags / (d.factorial:ℝ))^960 * (factor dataWeak ^ 2)^d ≤
      ((Fintype.card L - 1 : ℕ):ℝ)^4032 :=
  all_ranks (by decide) hb g hd

private theorem numerical {p u d : ℕ} {W N b C k : ℝ} (hp : p ≠ 0)
    (hN : 0 < N) (hb : 0 < b) (hk : 0 < k) (hc : 0 < C)
    (cert : b^p < k^u * C) (low : k^d ≤ W) (high : W^u * C^d ≤ N^p) :
    b^d ≤ N := by
  apply le_of_pow_le_pow_left₀ hp hN.le
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  have h := pow_le_pow_left₀ (pow_pos hb p).le cert.le d
  rw [mul_pow, ← pow_mul k, Nat.mul_comm u d, pow_mul k] at h
  exact h.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_pos hk d).le low u) (pow_pos hc d).le).trans high)

set_option maxRecDepth 5000

theorem sharp_faces {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} (g : Grading L (d+1)) (hd : 0 < d) (hb : WindowBound dataSharp 4 14)
    (low : (2:ℝ)^d ≤ g.flags / (d.factorial:ℝ)) :
    (2.3053:ℝ)^d ≤ ((Fintype.card L - 1 : ℕ):ℝ) :=
  numerical (b := 2.3053)
    (p := 224) (u := 64) (C := factor dataSharp ^ 2) (k := 2) (by decide) (Realized.faces_pos g) (by norm_num) (by norm_num)
    (pow_pos (factor_rate dataSharp (by decide)).1 _) sharp_cert low (sharp_all g hd hb)

set_option maxHeartbeats 3200000 in
set_option exponentiation.threshold 4096 in
theorem weak_faces {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    {d : ℕ} (g : Grading L (d+1)) (hd : 0 < d) (hb : WindowBound dataWeak 60 252)
    (low : (π/2)^d ≤ g.flags / (d.factorial:ℝ)) :
    (2.16662:ℝ)^d ≤ ((Fintype.card L - 1 : ℕ):ℝ) := by
  have hk : (1.57079:ℝ) ≤ π/2 := by linarith only [pi_gt_d6]
  have hc : 0 < factor dataWeak ^ 2 := pow_pos (factor_rate dataWeak (by decide)).1 2
  refine numerical (b := 2.16662)
    (p := 4032) (u := 960) (C := factor dataWeak ^ 2) (k := 1.57079) (by decide) (Realized.faces_pos g) (by norm_num) (by norm_num)
    hc ?_
    ((pow_le_pow_left₀ (by norm_num) hk d).trans low) (weak_all g hd hb)
  norm_num [factor,dataWeak,cutFactor,maskFactor,chooseBase]

end Kalai.WCut
