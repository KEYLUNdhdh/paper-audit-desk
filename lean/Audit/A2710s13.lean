import Mathlib

set_option autoImplicit false

namespace Audit.A2710s13

noncomputable def klDiv {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def fStar {n : ℕ} (τ : ℝ) (a : Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  ⨆ z : Fin n → ℝ, ((∑ i, z i * u i) - τ * klDiv z a)

noncomputable def gStar {n : ℕ} (τ : ℝ) (b : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ⨆ x : Fin n → ℝ, ((∑ i, x i * v i) - τ * klDiv x b)

noncomputable def dualObj {n : ℕ} (τ η : ℝ) (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) : ℝ :=
  - fStar τ a (-u) - gStar τ b (-v)
    - η * ∑ i, ∑ j, Real.exp ((u i + v j - C i j) / η)

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (a b : Fin n → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
  ∀ (τ η : ℝ), 0 < τ → 0 < η →
  ∀ (C : Fin n → Fin n → ℝ), (∀ i, ∀ j, 0 ≤ C i j) →
    ((⨆ u : Fin n → ℝ, ⨆ v : Fin n → ℝ, dualObj τ η a b C u v)
      = ⨆ u : Fin n → ℝ, ⨆ v : Fin n → ℝ,
          (- fStar τ a (-u) - gStar τ b (-v)
            - η * ∑ i, ∑ j, Real.exp ((u i + v j - C i j) / η)))
    ∧ (∀ u : Fin n → ℝ,
        fStar τ a u
          = τ * (∑ i, Real.exp (u i / τ) * a i) - (∑ i, a i))
    ∧ (∀ v : Fin n → ℝ,
        gStar τ b v
          = τ * (∑ i, Real.exp (v i / τ) * b i) - (∑ i, b i))

end Audit.A2710s13
