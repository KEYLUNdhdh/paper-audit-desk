import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s60

def SupportMatch3 {h n : ℕ} (c : Fin h → (Fin n → ℚ))
    (Γ : Fin h → Finset (Fin n)) : Prop :=
  ∀ j, Finset.univ.filter (fun i => c j i ≠ 0) = Γ j

def GenPos3 {h n : ℕ} (c : Fin h → (Fin n → ℚ))
    (Γ : Fin h → Finset (Fin n)) : Prop :=
  ∀ (J : Finset (Fin h)) (I : Finset (Fin n)), J.card = I.card →
    (∃ f : Fin h → Fin n, (∀ j ∈ J, f j ∈ Γ j) ∧ Set.InjOn f (J : Set (Fin h))) →
    ∀ mu : Fin h → ℚ,
      (∀ i ∈ I, ∑ j ∈ J, mu j * c j i = 0) → ∀ j ∈ J, mu j = 0

def claim_1 : Prop :=
  ∀ (q n h : ℕ), n ≤ q →
    ∀ (c : Fin h → (Fin n → ℚ)) (Γ : Fin h → Finset (Fin n)),
      SupportMatch3 c Γ → GenPos3 c Γ →
      (∀ (J : Finset (Fin h)) (mu : Fin h → ℚ),
        (∀ j ∈ J, mu j ≠ 0) →
        let cvec : Fin n → ℚ := ∑ j ∈ J, mu j • c j
        let I : Finset (Fin n) :=
          (J.biUnion Γ) \ Finset.univ.filter (fun i => cvec i ≠ 0)
        (I.card : ℤ) ≤ (J.card : ℤ) - 1) ∧
      ∀ S : Finset (Fin n),
        (∃ v ∈ Submodule.span ℚ (Set.range c),
          S = Finset.univ.filter (fun i => v i ≠ 0)) ↔
        ∃ (J : Finset (Fin h)) (I : Finset (Fin n)),
          S = (J.biUnion Γ) \ I ∧
          ∀ I' ⊆ I,
            (I'.card : ℤ) <
              ((I'.filter (fun i => ∃ j ∈ J, i ∈ Γ j)).card : ℤ)

end Audit.A3759s60
