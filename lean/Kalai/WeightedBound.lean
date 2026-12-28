import Kalai.WeightedLimit
import Kalai.CutReverse
import Kalai.Mass
import Kalai.PriceMoves
import Kalai.WeightedLP
import Mathlib.Order.Interval.Finset.Basic

/-!
# Interval costs and finite weighted inequalities

Each block contains s consecutive steps. The interval budget is the
mean log number of faces in the closed interval between its endpoints.
Relative complementation pays for splitting a budget into adjacent pieces.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace Kalai.WCut

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
  {r s : ℕ} (g : Grading L r)

private def A (s i j : ℕ) := g.abundance (i*s) (j*s)

private theorem abundance_full (hr : r = 16*s) :
    A g s 0 16 = log (g.flags / (r.factorial:ℝ)) := by
  have e (C : g.Flag) : C.window 0 r = univ := by
    ext D
    simp only [Grading.Flag.mem_window, mem_univ, iff_true]
    intro j hj h
    rcases (show j = 0 ∨ j = r by omega) with rfl|rfl <;> simp
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  rw [A,zero_mul,← hr,Grading.abundance,Grading.winLog,Nat.sub_zero,
    log_div hp.ne' (by positivity)]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,Grading.flags] at hp ⊢
  field_simp

private theorem H_eq (s i j k : ℕ) (hk : k ≤ j-i) :
    H (A g s) s i j k =
      (g.winLog (i*s) (j*s) - g.winLog (i*s) ((i+k)*s) -
        g.winLog ((i+k)*s) (j*s)) / (g.flags:ℝ) := by
  have h := Nat.mul_le_mul_right s hk
  have hf : log ((j-i)*s).factorial =
      price s (j-i) k + log (k*s).factorial + log ((j-i)*s-k*s).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial h,Nat.cast_mul,Nat.cast_mul,price,
      log_mul (by have := Nat.choose_pos h; positivity) (by positivity),
      log_mul (by exact_mod_cast (Nat.choose_pos h).ne') (by positivity)]
  have e1 : (i+k)*s-i*s = k*s := by rw [add_mul,Nat.add_sub_cancel_left]
  have e2 : j*s-(i+k)*s = (j-i)*s-k*s := by rw [Nat.sub_mul,add_mul,Nat.sub_sub]
  unfold H A Grading.abundance
  rw [e1,e2,← Nat.sub_mul,hf]
  ring

section
variable [LocallyFiniteOrder L]

private def G (s i j : ℕ) :=
  (∑ C : g.Flag, log (Icc (C.get (i*s)) (C.get (j*s))).card) / (g.flags:ℝ)

omit [Fintype L] in
include g in
private theorem interval_split {X Y Z : L} (hx : X ≤ Y) (hy : Y ≤ Z) :
    log (Icc X Y).card + log (Icc Y Z).card ≤ log (Icc X Z).card := by
  have p : 0 < ((Icc X Y).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨X,mem_Icc.mpr ⟨le_rfl,hx⟩⟩)
  have q : 0 < ((Icc Y Z).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨Y,mem_Icc.mpr ⟨le_rfl,hy⟩⟩)
  rw [← log_mul p.ne' q.ne']
  apply Real.log_le_log (mul_pos p q)
  rw [← Nat.cast_mul,Nat.cast_le,← card_product]
  apply card_le_card_of_surjOn (fun W => (W ⊓ Y, W ⊔ Y))
  rintro ⟨B,D⟩ h
  obtain ⟨hb,hd⟩ := mem_product.mp h
  obtain ⟨hxb,hby⟩ := mem_Icc.mp hb
  obtain ⟨hyd,hdz⟩ := mem_Icc.mp hd
  obtain ⟨W,hw,hw'⟩ := g.relative_complement hby hyd
  refine ⟨W,mem_Icc.mpr ⟨?_,?_⟩,Prod.ext hw hw'⟩
  · exact (hxb.trans hw.ge).trans inf_le_left
  · exact le_sup_left.trans (hw'.le.trans hdz)

private theorem G_split (s : ℕ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    G g s i j + G g s j k ≤ G g s i k := by
  unfold G
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun C _ => interval_split g (C.mono (Nat.mul_le_mul_right s hij))
    (C.mono (Nat.mul_le_mul_right s hjk)))

private theorem G_total (hr : r = 16*s) :
    G g s 0 16 = log (Fintype.card L) := by
  have hp : 0 < (g.flags:ℝ) := Nat.cast_pos.mpr g.flags_pos
  simp only [G,zero_mul,← hr,Grading.Flag.bot,Grading.Flag.top,Icc_bot_top,card_univ,
    sum_const,nsmul_eq_mul,Grading.flags] at hp ⊢
  field_simp

private theorem interval_lp (hs : 0 < s) (hr : r = 16*s) :
    LP s (A g s) (G g s) (log (Fintype.card L)) where
  diag i _ := g.abund_short (Nat.le_succ _)
  block i hi := g.abund_nonneg (Nat.mul_le_mul_right s (Nat.le_succ i))
    ((Nat.mul_le_mul_right s hi).trans_eq hr.symm)
  mass i j hij hj := g.mass (Nat.mul_le_mul_right s (Nat.le_succ i))
    (Nat.mul_le_mul_right s (show i+1 ≤ j-1 by omega))
    (Nat.mul_le_mul_right s (Nat.sub_le j 1))
    ((Nat.mul_le_mul_right s hj).trans_eq hr.symm)
  total := G_total g hr
  same i _ := by simp [G]
  split _ _ _ h₁ h₂ _ := G_split g s h₁ h₂
  cut i j k hij hj hk := by
    rw [H_eq g _ _ _ _ hk]
    exact g.Hraw_le (Nat.mul_le_mul_right s (Nat.le_add_right i k))
      (Nat.mul_le_mul_right s (show i+k ≤ j by omega))
      ((Nat.mul_le_mul_right s hj).trans_eq hr.symm)
  mask l x b f u hl hx hb hf hu hlt := by
    rw [H_eq g _ _ _ _ hf,H_eq g _ _ _ _ hu,
      H_eq g _ _ _ _ (show f+u ≤ b-l by omega),← Nat.add_assoc l f u]
    exact g.price_mask hs hr l x b f u hl hx hb hf hu hlt

end

private theorem LP.replace {a b c d : ℕ → ℕ → ℝ} {z : ℝ}
    (h : LP s a b z) (ha : ∀ i j, i ≤ 16 → j ≤ 16 → c i j = a i j)
    (hb : ∀ i j, i ≤ 16 → j ≤ 16 → d i j = b i j) : LP s c d z := by
  have he (i j k : ℕ) (hk : i+k ≤ 16) (hj : j ≤ 16) :
      H c s i j k = H a s i j k := by
    unfold H
    rw [ha i j (by omega) hj,ha i (i+k) (by omega) hk,ha (i+k) j hk hj]
  constructor
  · intro i hi
    rw [ha i i hi hi,h.diag _ hi]
  · intro i hi
    rw [ha i (i+1) hi.le hi]
    exact h.block i hi
  · intro i j hij hj
    rw [ha i j (by omega) hj, ha (i+1) j (by omega) hj,
      ha i (j-1) (by omega) (by omega),ha (i+1) (j-1) (by omega) (by omega)]
    exact h.mass i j hij hj
  · rw [hb 0 16 (by decide) le_rfl, h.total]
  · intro i hi
    rw [hb i i hi hi,h.same _ hi]
  · intro i j k hij hjk hk
    rw [hb i j (by omega) (by omega), hb j k (by omega) hk,hb i k (by omega) hk]
    exact h.split i j k hij hjk hk
  · intro i j k hij hj hk
    rw [he i j k (by omega) hj, hb i j (by omega) hj]
    exact h.cut i j k hij hj hk
  · intro l x r f u hl hx hr hf hu hlt
    rw [he l x f (by omega) (by omega),he x r u (by omega) hr,he l r (f+u) (by omega) hr]
    refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) (h.mask l x r f u hl hx hr hf hu hlt)
    intro t ht
    rw [mem_range] at ht
    rw [ha (l+f+t) (x+t) (by omega) (by omega),
      ha (l+f+t+1) (x+t) (by omega) (by omega)]

private theorem rev_A (hr : r = 16*s) (i j : ℕ) (hi : i ≤ 16) (hj : j ≤ 16) :
    rev (A g s) i j = A g.dual s i j := by
  have p := (Nat.mul_le_mul_right s hi).trans_eq hr.symm
  have q := (Nat.mul_le_mul_right s hj).trans_eq hr.symm
  unfold rev A Grading.abundance Grading.winLog
  rw [g.flags_dual,Nat.sub_mul,Nat.sub_mul,← hr, ← Equiv.sum_comp g.reverseFlag
    (fun D => log (D.window (i*s) (j*s)).card)]
  simp only [g.window_reverse _ p q,show r-i*s-(r-j*s) = j*s-i*s by omega]

private theorem rev_G [LocallyFiniteOrder L] (hr : r = 16*s)
    (i j : ℕ) (hi : i ≤ 16) (hj : j ≤ 16) :
    rev (G g s) i j = G g.dual s i j := by
  have p := (Nat.mul_le_mul_right s hi).trans_eq hr.symm
  have q := (Nat.mul_le_mul_right s hj).trans_eq hr.symm
  unfold rev G
  rw [g.flags_dual,Nat.sub_mul,Nat.sub_mul,← hr, ← Equiv.sum_comp g.reverseFlag
    (fun D => log (Icc (D.get (i*s)) (D.get (j*s))).card)]
  congr 1
  apply sum_congr rfl
  intro C _
  rw [g.reverse_get C p, g.reverse_get C q]
  congr 2

private theorem build_bound {D : Data} {u p : ℕ}
    (cert : ∀ {s : ℕ} {a b : ℕ → ℕ → ℝ} {z : ℝ}, LP s a b z → LP s (rev a) (rev b) z →
      (u:ℝ) * a 0 16 + 2 * gain D s ≤ (p:ℝ) * z)
    : WindowBound D u p := by
  intro s hs L _ _ _ r g hr
  let : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  have lp := interval_lp g hs hr
  have ld := interval_lp g.dual hs hr
  have dual : LP s (rev (A g s)) (rev (G g s)) (log (Fintype.card L)) :=
    ld.replace (rev_A g hr) (rev_G g hr)
  rw [← abundance_full g hr]
  exact cert lp dual

theorem weighted_sharp : WindowBound dataSharp 4 14 := by
  apply build_bound
  intro s a b z h hd
  simpa only [Nat.cast_ofNat] using sharp_lp h hd

theorem weighted_weak : WindowBound dataWeak 60 252 := by
  apply build_bound
  intro s a b z h hd
  simpa only [Nat.cast_ofNat] using weak_lp h hd

section
variable {K : Type} [Lattice K] [BoundedOrder K] [Fintype K]
  {d : ℕ} (q : Grading K (d+1)) (hd : 0 < d)

include hd

theorem weighted_sharp_all :
    (q.flags / (d.factorial:ℝ))^64 * (factor dataSharp ^ 2)^d ≤
      ((Fintype.card K - 1 : ℕ):ℝ)^224 :=
  sharp_all q hd weighted_sharp

theorem weighted_weak_all :
    (q.flags / (d.factorial:ℝ))^960 * (factor dataWeak ^ 2)^d ≤
      ((Fintype.card K - 1 : ℕ):ℝ)^4032 :=
  weak_all q hd weighted_weak

theorem weighted_sharp_faces (low : (2:ℝ)^d ≤ q.flags / (d.factorial:ℝ)) :
    (2.3053:ℝ)^d ≤ ((Fintype.card K - 1 : ℕ):ℝ) :=
  sharp_faces q hd weighted_sharp low

theorem weighted_weak_faces (low : (π/2)^d ≤ q.flags / (d.factorial:ℝ)) :
    (2.16662:ℝ)^d ≤ ((Fintype.card K - 1 : ℕ):ℝ) :=
  weak_faces q hd weighted_weak low

end
end Kalai.WCut
