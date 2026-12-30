import Kalai.TourNumbers

namespace Kalai.Section

private theorem rich_at (M r J : ℕ)
    (hM : M = 1000000) (hr : r = 1776326) (hJ : J = 218786) : Rich := by
  have hd : r-J = 1557540 := by omega
  have hs : 2 ≤ J ∧ J < r ∧ r < 2*M ∧ M ≤ r-J := by omega
  obtain ⟨L,hL,hw⟩ := Tour.circuits
  refine ⟨M,r,J,L,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,
    Tour.many_circuits hd hL, Tour.base hM hd, ?_⟩
  rw [hM,hr,hJ]
  exact hw

/-- A single finite family of closed walks suffices for every large dimension. -/
theorem rich : Rich := rich_at _ _ _ rfl rfl rfl

end Kalai.Section
