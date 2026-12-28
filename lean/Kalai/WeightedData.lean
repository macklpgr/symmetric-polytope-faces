import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Explicit 16-block data for weighted cut inequalities. -/

noncomputable section

namespace Kalai.WCut

/-- Endpoints, relative cut position and multiplicity. -/
abbrev Cut := ℕ × ℕ × ℕ × ℕ

/-- Endpoints with internal partition rank, two prefix lengths and multiplicity. -/
abbrev Mask := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

abbrev Data := List Cut × List Mask

def price (s n k : ℕ) : ℝ := Real.log ((Nat.choose (n*s) (k*s) : ℕ) : ℝ)

def cutGain (s : ℕ) (c : Cut) : ℝ :=
  let (l,r,k,w) := c
  w * price s (r-l) k

def maskGain (s : ℕ) (c : Mask) : ℝ :=
  let (l,x,r,f,g,w) := c
  w * (price s (x-l) f + price s (r-x) g - price s (r-l) (f+g))

def gain (D : Data) (s : ℕ) : ℝ :=
  (D.1.map (cutGain s)).sum + (D.2.map (maskGain s)).sum

def dataSharp : Data :=
  ([ (0,8,3,3),
     (0,16,8,4),
     (8,16,5,3) ],
   [ (9,12,15,2,2,2),
     (0,1,6,0,3,1),
     (3,8,13,2,2,1),
     (5,7,9,1,1,1),
     (0,10,16,0,1,1),
     (0,1,16,0,10,1),
     (6,13,16,3,2,1),
     (0,3,6,0,1,1),
     (0,3,15,1,7,1),
     (3,5,13,1,4,1),
     (0,5,10,1,2,1),
     (1,13,16,5,2,1) ])

def dataWeak : Data :=
  ([ (0,3,1,17),
     (0,5,2,16),
     (0,7,3,15),
     (0,16,8,78),
     (3,11,4,4),
     (3,13,5,13),
     (5,11,3,4),
     (5,16,6,12),
     (7,9,1,15),
     (9,16,4,15),
     (11,16,3,8),
     (13,16,2,13) ],
   [ (1,3,7,1,2,12),
     (2,5,11,1,2,4),
     (2,7,12,1,1,2),
     (0,1,16,0,8,42),
     (2,6,8,2,1,4),
     (4,9,14,3,3,10),
     (5,8,16,1,3,12),
     (0,8,13,1,1,6),
     (0,8,16,1,2,6),
     (1,9,13,6,3,18),
     (1,10,16,4,3,6),
     (2,7,12,4,4,14),
     (0,2,15,0,4,18),
     (1,8,16,3,4,18) ])


def rev (A : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := A (16-j) (16-i)

def H (A : ℕ → ℕ → ℝ) (s i j k : ℕ) : ℝ :=
  A i j - A i (i+k) - A (i+k) j + price s (j-i) k

structure LP (s : ℕ) (A G : ℕ → ℕ → ℝ) (L : ℝ) : Prop where
  diag : ∀ i, i ≤ 16 → A i i = 0
  block : ∀ i, i < 16 → 0 ≤ A i (i+1)
  mass : ∀ i j, i+1 < j → j ≤ 16 →
    0 ≤ A i j - A (i+1) j - A i (j-1) + A (i+1) (j-1)
  total : G 0 16 = L
  same : ∀ i, i ≤ 16 → G i i = 0
  split : ∀ i j k, i ≤ j → j ≤ k → k ≤ 16 → G i j + G j k ≤ G i k
  cut : ∀ i j k, i ≤ j → j ≤ 16 → k ≤ j-i → H A s i j k ≤ G i j
  mask : ∀ l x r f g, l ≤ x → x ≤ r → r ≤ 16 → f ≤ x-l → g ≤ r-x → l+f < x →
    H A s l x f + H A s x r g +
      (∑ t ∈ Finset.range g, (A (l+f+t) (x+t) - A (l+f+t+1) (x+t))) ≤
    H A s l r (f+g)

end Kalai.WCut
