import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Real
namespace Kalai.Skew

/-- One-variable inequality for the independent red/blue assignment. -/
def Majorant (κ a : ℝ) : Prop := ∀ z : ℝ, 0 < z → z ≤ 1 →
  1+κ+(1+κ)*log z-(1+κ)*z-1/2*log (1-exp (-((1+κ)*z))) ≤ a

end Kalai.Skew
