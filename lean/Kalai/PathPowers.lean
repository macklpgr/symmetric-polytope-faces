import Kalai.Routes

/-! Concatenating fixed-length return walks multiplies their counts. -/
namespace Kalai.Section
open Finset

private theorem walk_append {s t u : State} {l k : List Edge} (hl : Walk s l t) (hk : Walk t k u) :
    Walk s (l ++ k) u := by
  induction l generalizing s with
  | nil =>
    rw [Walk] at hl
    subst t
    exact hk
  | cons e l ih =>
    rw [Walk] at hl
    rw [List.cons_append, Walk]
    exact ⟨hl.1, ih hl.2⟩

private theorem pad (q : ℕ) : Walk 1 (List.replicate q 5) 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ, Walk]
    exact ⟨rfl, ih⟩

/-- Use `n` freely chosen walks, then `q` copies of a one-block loop
with two positions selected and one marked. -/
theorem padded_walks {M r J : ℕ} {L : Finset (List Edge)}
    (h : ∀ l ∈ L, Walk 1 l 1 ∧ l.length = M ∧ (l.map wt).sum = r ∧ (l.map mark).sum = J)
    (n q : ℕ) : ∃ K : Finset (List Edge), K.card = L.card^n ∧ ∀ k ∈ K,
      Walk 1 k 1 ∧ k.length = n*M+q ∧ (k.map wt).sum = n*r+2*q ∧ (k.map mark).sum = n*J+q := by
  induction n with
  | zero =>
    refine ⟨{List.replicate q 5}, by simp, ?_⟩
    intro k hk
    rw [mem_singleton] at hk
    subst k
    refine ⟨pad q, by simp, ?_, ?_⟩
    · simp [List.sum_replicate, show wt 5 = 2 by rfl, mul_comm]
    simp [List.sum_replicate, show mark 5 = 1 by rfl]
  | succ n ih =>
    obtain ⟨K, hK, hw⟩ := ih
    let f : List Edge × List Edge → List Edge := fun a => a.1 ++ a.2
    refine ⟨(L ×ˢ K).image f, ?_, ?_⟩
    · have hinj : Set.InjOn f ↑(L ×ˢ K) := by
        intro x hx y hy hxy
        have hxl := (h _ (mem_product.mp hx).1).2.1
        have hyl := (h _ (mem_product.mp hy).1).2.1
        obtain ⟨h1,h2⟩ := List.append_inj (s₁ := x.1) (s₂ := y.1) (t₁ := x.2) (t₂ := y.2)
          hxy (hxl.trans hyl.symm)
        exact Prod.ext h1 h2
      rw [card_image_of_injOn hinj, card_product, hK, pow_succ']
    intro k hk
    obtain ⟨⟨l,t⟩, hlt, rfl⟩ := mem_image.mp hk
    obtain ⟨hl,ht⟩ := mem_product.mp hlt
    obtain ⟨wl,ll,rl,jl⟩ := h l hl
    obtain ⟨w',lt',rt',jt'⟩ := hw t ht
    refine ⟨walk_append wl w', ?_⟩
    simp only [f, List.length_append, List.map_append, List.sum_append, ll, rl, jl, lt', rt', jt',
      Nat.succ_mul]
    omega

end Kalai.Section
