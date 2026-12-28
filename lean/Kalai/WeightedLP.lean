import Kalai.WeightedData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Direct linear certificates for the two 16-block inequalities. -/
noncomputable section
namespace Kalai.WCut
set_option maxHeartbeats 9000000
set_option maxRecDepth 5000

theorem sharp_lp {s : ℕ} {A G : ℕ → ℕ → ℝ} {L : ℝ}
    (h : LP s A G L) (hd : LP s (rev A) (rev G) L) :
    4 * A 0 16 + 2 * gain dataSharp s ≤ 14 * L := by
  linear_combination (norm := skip)
    3 * h.cut 0 8 3 (by decide) (by decide) (by decide) +
    4 * h.cut 0 16 8 (by decide) (by decide) (by decide) +
    3 * h.cut 8 16 5 (by decide) (by decide) (by decide) +
    3 * h.split 0 8 16 (by decide) (by decide) (by decide) +
    2 * h.mask 9 12 15 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 0 1 6 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 3 8 13 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 5 7 9 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 0 10 16 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 0 1 16 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 6 13 16 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 0 3 6 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 0 3 15 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 3 5 13 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 0 5 10 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    h.mask 1 13 16 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    7 * h.total +
    3 * hd.cut 0 8 3 (by decide) (by decide) (by decide) +
    4 * hd.cut 0 16 8 (by decide) (by decide) (by decide) +
    3 * hd.cut 8 16 5 (by decide) (by decide) (by decide) +
    3 * hd.split 0 8 16 (by decide) (by decide) (by decide) +
    2 * hd.mask 9 12 15 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 0 1 6 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 3 8 13 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 5 7 9 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 0 10 16 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 0 1 16 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 6 13 16 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 0 3 6 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 0 3 15 1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 3 5 13 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 0 5 10 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    hd.mask 1 13 16 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    7 * hd.total +
    h.mass 1 4 (by decide) (by decide) +
    2 * h.mass 1 8 (by decide) (by decide) +
    h.mass 1 11 (by decide) (by decide) +
    2 * h.mass 1 12 (by decide) (by decide) +
    2 * h.mass 1 13 (by decide) (by decide) +
    2 * h.mass 2 6 (by decide) (by decide) +
    2 * h.mass 2 8 (by decide) (by decide) +
    h.mass 2 9 (by decide) (by decide) +
    h.mass 2 11 (by decide) (by decide) +
    2 * h.mass 2 12 (by decide) (by decide) +
    2 * h.mass 2 13 (by decide) (by decide) +
    h.mass 3 6 (by decide) (by decide) +
    h.mass 3 9 (by decide) (by decide) +
    2 * h.mass 3 14 (by decide) (by decide) +
    2 * h.mass 3 15 (by decide) (by decide) +
    h.block 4 (by decide) +
    2 * h.mass 4 6 (by decide) (by decide) +
    2 * h.mass 4 7 (by decide) (by decide) +
    h.mass 4 9 (by decide) (by decide) +
    2 * h.mass 4 14 (by decide) (by decide) +
    2 * h.mass 4 15 (by decide) (by decide) +
    h.block 5 (by decide) +
    2 * h.mass 5 7 (by decide) (by decide) +
    h.mass 5 9 (by decide) (by decide) +
    2 * h.mass 5 10 (by decide) (by decide) +
    h.mass 5 14 (by decide) (by decide) +
    h.mass 5 15 (by decide) (by decide) +
    4 * h.block 6 (by decide) +
    2 * h.mass 6 9 (by decide) (by decide) +
    4 * h.mass 6 10 (by decide) (by decide) +
    2 * h.mass 6 11 (by decide) (by decide) +
    h.block 7 (by decide) +
    4 * h.mass 7 9 (by decide) (by decide) +
    2 * h.mass 7 10 (by decide) (by decide) +
    h.mass 7 11 (by decide) (by decide) +
    h.mass 7 12 (by decide) (by decide) +
    h.mass 7 13 (by decide) (by decide) +
    h.mass 7 14 (by decide) (by decide) +
    h.block 8 (by decide) +
    2 * h.mass 8 14 (by decide) (by decide) +
    2 * h.mass 8 15 (by decide) (by decide) +
    4 * h.block 9 (by decide) +
    2 * h.mass 9 11 (by decide) (by decide) +
    2 * h.mass 9 12 (by decide) (by decide) +
    h.block 10 (by decide) +
    2 * h.mass 10 12 (by decide) (by decide) +
    h.mass 10 13 (by decide) (by decide) +
    2 * h.mass 10 14 (by decide) (by decide) +
    h.block 11 (by decide) +
    h.mass 12 15 (by decide) (by decide)
  simp (disch := decide) only [gain, dataSharp,
    cutGain, maskGain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    H, rev, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.cast_ofNat, h.diag, Nat.cast_one]
  ring_nf
  exact le_rfl

theorem weak_lp {s : ℕ} {A G : ℕ → ℕ → ℝ} {L : ℝ}
    (h : LP s A G L) (hd : LP s (rev A) (rev G) L) :
    60 * A 0 16 + 2 * gain dataWeak s ≤ 252 * L := by
  linear_combination (norm := skip)
    17 * h.cut 0 3 1 (by decide) (by decide) (by decide) +
    16 * h.cut 0 5 2 (by decide) (by decide) (by decide) +
    15 * h.cut 0 7 3 (by decide) (by decide) (by decide) +
    78 * h.cut 0 16 8 (by decide) (by decide) (by decide) +
    4 * h.cut 3 11 4 (by decide) (by decide) (by decide) +
    13 * h.cut 3 13 5 (by decide) (by decide) (by decide) +
    4 * h.cut 5 11 3 (by decide) (by decide) (by decide) +
    12 * h.cut 5 16 6 (by decide) (by decide) (by decide) +
    15 * h.cut 7 9 1 (by decide) (by decide) (by decide) +
    15 * h.cut 9 16 4 (by decide) (by decide) (by decide) +
    8 * h.cut 11 16 3 (by decide) (by decide) (by decide) +
    13 * h.cut 13 16 2 (by decide) (by decide) (by decide) +
    4 * h.split 0 3 11 (by decide) (by decide) (by decide) +
    13 * h.split 0 3 13 (by decide) (by decide) (by decide) +
    4 * h.split 0 5 11 (by decide) (by decide) (by decide) +
    12 * h.split 0 5 16 (by decide) (by decide) (by decide) +
    15 * h.split 0 7 9 (by decide) (by decide) (by decide) +
    15 * h.split 0 9 16 (by decide) (by decide) (by decide) +
    8 * h.split 0 11 16 (by decide) (by decide) (by decide) +
    13 * h.split 0 13 16 (by decide) (by decide) (by decide) +
    12 * h.mask 1 3 7 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    4 * h.mask 2 5 11 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    2 * h.mask 2 7 12 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    42 * h.mask 0 1 16 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    4 * h.mask 2 6 8 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    10 * h.mask 4 9 14 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    12 * h.mask 5 8 16 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    6 * h.mask 0 8 13 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    6 * h.mask 0 8 16 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    18 * h.mask 1 9 13 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    6 * h.mask 1 10 16 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    14 * h.mask 2 7 12 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    18 * h.mask 0 2 15 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    18 * h.mask 1 8 16 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    126 * h.total +
    17 * hd.cut 0 3 1 (by decide) (by decide) (by decide) +
    16 * hd.cut 0 5 2 (by decide) (by decide) (by decide) +
    15 * hd.cut 0 7 3 (by decide) (by decide) (by decide) +
    78 * hd.cut 0 16 8 (by decide) (by decide) (by decide) +
    4 * hd.cut 3 11 4 (by decide) (by decide) (by decide) +
    13 * hd.cut 3 13 5 (by decide) (by decide) (by decide) +
    4 * hd.cut 5 11 3 (by decide) (by decide) (by decide) +
    12 * hd.cut 5 16 6 (by decide) (by decide) (by decide) +
    15 * hd.cut 7 9 1 (by decide) (by decide) (by decide) +
    15 * hd.cut 9 16 4 (by decide) (by decide) (by decide) +
    8 * hd.cut 11 16 3 (by decide) (by decide) (by decide) +
    13 * hd.cut 13 16 2 (by decide) (by decide) (by decide) +
    4 * hd.split 0 3 11 (by decide) (by decide) (by decide) +
    13 * hd.split 0 3 13 (by decide) (by decide) (by decide) +
    4 * hd.split 0 5 11 (by decide) (by decide) (by decide) +
    12 * hd.split 0 5 16 (by decide) (by decide) (by decide) +
    15 * hd.split 0 7 9 (by decide) (by decide) (by decide) +
    15 * hd.split 0 9 16 (by decide) (by decide) (by decide) +
    8 * hd.split 0 11 16 (by decide) (by decide) (by decide) +
    13 * hd.split 0 13 16 (by decide) (by decide) (by decide) +
    12 * hd.mask 1 3 7 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    4 * hd.mask 2 5 11 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    2 * hd.mask 2 7 12 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    42 * hd.mask 0 1 16 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    4 * hd.mask 2 6 8 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    10 * hd.mask 4 9 14 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    12 * hd.mask 5 8 16 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    6 * hd.mask 0 8 13 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    6 * hd.mask 0 8 16 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    18 * hd.mask 1 9 13 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    6 * hd.mask 1 10 16 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    14 * hd.mask 2 7 12 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    18 * hd.mask 0 2 15 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    18 * hd.mask 1 8 16 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
    126 * hd.total +
    12 * h.block 1 (by decide) +
    6 * h.mass 1 5 (by decide) (by decide) +
    12 * h.mass 1 6 (by decide) (by decide) +
    12 * h.mass 1 7 (by decide) (by decide) +
    42 * h.mass 1 8 (by decide) (by decide) +
    24 * h.mass 1 10 (by decide) (by decide) +
    18 * h.mass 1 11 (by decide) (by decide) +
    18 * h.mass 1 12 (by decide) (by decide) +
    18 * h.mass 1 14 (by decide) (by decide) +
    18 * h.block 2 (by decide) +
    18 * h.mass 2 6 (by decide) (by decide) +
    36 * h.mass 2 7 (by decide) (by decide) +
    40 * h.mass 2 8 (by decide) (by decide) +
    14 * h.mass 2 9 (by decide) (by decide) +
    32 * h.mass 2 10 (by decide) (by decide) +
    12 * h.mass 2 11 (by decide) (by decide) +
    16 * h.mass 2 12 (by decide) (by decide) +
    24 * h.mass 2 13 (by decide) (by decide) +
    36 * h.mass 2 14 (by decide) (by decide) +
    18 * h.mass 2 15 (by decide) (by decide) +
    18 * h.block 3 (by decide) +
    12 * h.mass 3 6 (by decide) (by decide) +
    18 * h.mass 3 7 (by decide) (by decide) +
    32 * h.mass 3 8 (by decide) (by decide) +
    26 * h.mass 3 9 (by decide) (by decide) +
    50 * h.mass 3 10 (by decide) (by decide) +
    30 * h.mass 3 11 (by decide) (by decide) +
    30 * h.mass 3 12 (by decide) (by decide) +
    38 * h.mass 3 13 (by decide) (by decide) +
    24 * h.mass 3 14 (by decide) (by decide) +
    8 * h.block 4 (by decide) +
    14 * h.mass 4 6 (by decide) (by decide) +
    2 * h.mass 4 7 (by decide) (by decide) +
    44 * h.mass 4 8 (by decide) (by decide) +
    64 * h.mass 4 9 (by decide) (by decide) +
    56 * h.mass 4 10 (by decide) (by decide) +
    26 * h.mass 4 11 (by decide) (by decide) +
    26 * h.mass 4 12 (by decide) (by decide) +
    30 * h.mass 4 13 (by decide) (by decide) +
    16 * h.mass 4 14 (by decide) (by decide) +
    18 * h.mass 4 15 (by decide) (by decide) +
    6 * h.block 5 (by decide) +
    30 * h.mass 5 8 (by decide) (by decide) +
    90 * h.mass 5 9 (by decide) (by decide) +
    62 * h.mass 5 10 (by decide) (by decide) +
    26 * h.mass 5 11 (by decide) (by decide) +
    26 * h.mass 5 12 (by decide) (by decide) +
    30 * h.mass 5 13 (by decide) (by decide) +
    12 * h.mass 5 14 (by decide) (by decide) +
    18 * h.mass 5 15 (by decide) (by decide) +
    74 * h.block 6 (by decide) +
    92 * h.mass 6 8 (by decide) (by decide) +
    114 * h.mass 6 9 (by decide) (by decide) +
    122 * h.mass 6 10 (by decide) (by decide) +
    62 * h.mass 6 11 (by decide) (by decide) +
    56 * h.mass 6 12 (by decide) (by decide) +
    50 * h.mass 6 13 (by decide) (by decide) +
    32 * h.mass 6 14 (by decide) (by decide) +
    24 * h.mass 6 15 (by decide) (by decide) +
    114 * h.block 7 (by decide) +
    160 * h.mass 7 9 (by decide) (by decide) +
    114 * h.mass 7 10 (by decide) (by decide) +
    90 * h.mass 7 11 (by decide) (by decide) +
    64 * h.mass 7 12 (by decide) (by decide) +
    26 * h.mass 7 13 (by decide) (by decide) +
    14 * h.mass 7 14 (by decide) (by decide) +
    114 * h.block 8 (by decide) +
    92 * h.mass 8 10 (by decide) (by decide) +
    30 * h.mass 8 11 (by decide) (by decide) +
    44 * h.mass 8 12 (by decide) (by decide) +
    32 * h.mass 8 13 (by decide) (by decide) +
    40 * h.mass 8 14 (by decide) (by decide) +
    42 * h.mass 8 15 (by decide) (by decide) +
    74 * h.block 9 (by decide) +
    2 * h.mass 9 12 (by decide) (by decide) +
    18 * h.mass 9 13 (by decide) (by decide) +
    36 * h.mass 9 14 (by decide) (by decide) +
    12 * h.mass 9 15 (by decide) (by decide) +
    6 * h.block 10 (by decide) +
    14 * h.mass 10 12 (by decide) (by decide) +
    12 * h.mass 10 13 (by decide) (by decide) +
    18 * h.mass 10 14 (by decide) (by decide) +
    12 * h.mass 10 15 (by decide) (by decide) +
    8 * h.block 11 (by decide) +
    6 * h.mass 11 15 (by decide) (by decide) +
    18 * h.block 12 (by decide) +
    18 * h.block 13 (by decide) +
    12 * h.block 14 (by decide)
  simp (disch := decide) only [gain, dataWeak,
    cutGain, maskGain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    H, rev, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.cast_ofNat, h.diag]
  ring_nf
  exact le_rfl
end Kalai.WCut
