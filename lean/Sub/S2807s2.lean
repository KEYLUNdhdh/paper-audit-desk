import Mathlib
import Audit.A2807
import Audit.A2807s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2807s2

open Audit.A2807 Audit.A2807s2

theorem solution : Audit.A2807.claim_2 ↔ Audit.A2807s2.claim_1 := by
  constructor
  · intro h Ob I _ _ Delta alpha r s hline himage X y hy
    rcases hy with ⟨Y, i, w, hm, rfl⟩
    have hal : alpha i ∈ Delta Y := by
      have h1 : alpha i ∈ Delta Y ∩ {z | ∃ n : ℤ, z = n • alpha i} := by
        rw [hline Y i]
        exact Or.inl rfl
      exact h1.1
    have key : ∀ (A B : Ob) (f : (I → ℤ) → (I → ℤ)),
        MorphGen r s A B f → ∀ v ∈ Delta A, f v ∈ Delta B := by
      intro A B f hm
      induction hm with
      | idMor Z =>
        intro v hv
        exact hv
      | genMor Z j =>
        intro v hv
        have hm2 : s j Z v ∈ s j Z '' Delta Z := ⟨v, hv, rfl⟩
        rw [himage Z j] at hm2
        exact hm2
      | compMor h1 h2 ih1 ih2 =>
        intro v hv
        exact ih2 _ (ih1 v hv)
    exact key Y X w hm (alpha i) hal
  · intro h I Xf _ _ _ r A Δ hroot X v hv
    rcases hv with ⟨l, i, rfl⟩
    have hcart : isCartanScheme r A := hroot.1
    have hinv : ∀ i X, r i (r i X) = X := hcart.2.1
    have hsimple : ∀ i X, Pi.single i (1 : ℤ) ∈ Δ X := by
      intro i X
      have h1 : Pi.single i (1 : ℤ) ∈
          {v ∈ Δ X | ∃ c : ℤ, v = c • Pi.single i (1 : ℤ)} := by
        rw [hroot.2.2.1 i X]
        exact Or.inl rfl
      exact h1.1
    have himage : ∀ i X, cartanRefl (A X) i '' Δ X = Δ (r i X) :=
      hroot.2.2.2.1
    have key : ∀ (l : List I) (X : Xf) (v : I → ℤ),
        v ∈ Δ (List.foldl (fun Y j => r j Y) X l) → weylAct r A X l v ∈ Δ X := by
      intro l
      induction l with
      | nil =>
        intro X v hv
        exact hv
      | cons j l ih =>
        intro X v hv
        rw [List.foldl_cons] at hv
        have h1 : weylAct r A (r j X) l v ∈ Δ (r j X) := ih (r j X) v hv
        have h2 : cartanRefl (A (r j X)) j (weylAct r A (r j X) l v) ∈
            cartanRefl (A (r j X)) j '' Δ (r j X) := ⟨_, h1, rfl⟩
        rw [himage j (r j X), hinv j X] at h2
        simpa [weylAct] using h2
    exact key l X _ (hsimple i _)

end Sub.S2807s2
