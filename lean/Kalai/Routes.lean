import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The two bits of a state are encoded by 2p+j. Two rows in the paper
each give two edges, one for each possible marked position. -/
namespace Kalai.Section

abbrev Edge := Fin 16
abbrev State := Fin 4

def src : Edge → State := ![0,0,0,1,1,1,1,1,1,2,2,3,3,3,3,3]
def dst : Edge → State := ![1,1,3,0,0,1,1,2,3,1,3,0,1,2,3,3]
def wt : Edge → ℕ := ![0,2,1,0,2,2,2,1,1,1,2,1,1,2,2,2]
def mark : Edge → ℕ := ![0,0,0,0,0,1,1,0,1,0,0,0,1,0,1,1]

def Walk : State → List Edge → State → Prop
  | s, [], t => s = t
  | s, e :: l, t => src e = s ∧ Walk (dst e) l t

def Rich : Prop :=
  ∃ (M r J : ℕ) (L : Finset (List Edge)),
    2 ≤ J ∧ J < r ∧ r < 2*M ∧ M ≤ r-J ∧
    2^(r-J) < L.card ∧ (4:ℝ)^M < 2.4353^(r-J) ∧
    ∀ l ∈ L, Walk 1 l 1 ∧ l.length = M ∧ (l.map wt).sum = r ∧ (l.map mark).sum = J

/-- Positions start at zero. The first parity condition detects unions of
neighbouring pairs, the second detects alternating block signs starting at +. -/
structure Valid (M r J : ℕ) (S T : Finset ℕ) : Prop where
  small : S ⊆ Finset.range (2*M)
  sub : T ⊆ S
  sizeS : S.card = r
  sizeT : T.card = J
  even : ∀ i : ℕ, i ∉ S → (S.filter (· < i)).card % 2 = 0
  alt : ∀ i ∈ T, (T.filter (· < i)).card % 2 = i / 2 % 2

open Filter in
def Abundant : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ (M r J : ℕ) (A : Finset (Finset ℕ × Finset ℕ)),
    r-J+1 = d ∧ 2 ≤ J ∧ J < r ∧ r < 2*M ∧ M ≤ r-J ∧
    d * 2^d ≤ A.card ∧ (4:ℝ)^M < 2.4353^d ∧ ∀ a ∈ A, Valid M r J a.1 a.2

end Kalai.Section
