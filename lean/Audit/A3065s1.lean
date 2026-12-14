import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s1

def claim_1 : Prop :=
  ∀ {R : Type*} [CommRing R] {n r₁ r₂ r₃ : ℕ},
  (B₁ B₂ B₃ : Matrix (Fin n) (Fin n) R) →
  (I₁₂ : Matrix (Fin n) (Fin r₃) R) →
  (J₁₂ : Matrix (Fin r₃) (Fin n) R) →
  (I₁₃ : Matrix (Fin n) (Fin r₂) R) →
  (J₁₃ : Matrix (Fin r₂) (Fin n) R) →
  (I₂₃ : Matrix (Fin n) (Fin r₁) R) →
  (J₂₃ : Matrix (Fin r₁) (Fin n) R) →
  let μ₁₂ := B₁ * B₂ - B₂ * B₁ + I₁₂ * J₁₂
  let μ₁₃ := B₁ * B₃ - B₃ * B₁ + I₁₃ * J₁₃
  let μ₂₃ := B₂ * B₃ - B₃ * B₂ + I₂₃ * J₂₃
  let W := B₃ * μ₁₂ + B₂ * μ₁₃ + B₁ * μ₂₃
  -- The three identities from Lemma 3.1.1:
  -- ∂W/∂Bₐ = μ_bc, ∂W/∂I_ab = J_ab B_c, ∂W/∂J_ab = B_c I_ab
  -- for (a,b,c) = (1,2,3), (2,1,3), (3,1,2) distinct permutations,
  -- expressed via the directional derivative characterization:
  -- for all perturbation matrices E:
  -- tr(∂W/∂Bₐ · E) = d/dt|₀ tr(W(...Bₐ+tE...))
  (∀ (E : Matrix (Fin n) (Fin n) R),
    Matrix.trace (μ₂₃ * E) =
    Matrix.trace ((B₃ * (B₁ * B₂ - B₂ * B₁ + I₁₂ * J₁₂) +
                   B₂ * (B₁ * B₃ - B₃ * B₁ + I₁₃ * J₁₃) +
                   B₁ * (B₂ * B₃ - B₃ * B₂ + I₂₃ * J₂₃)) * E -
                  (B₃ * μ₁₂ + B₂ * μ₁₃ + B₁ * μ₂₃) * E +
                  μ₂₃ * E +
                  (B₃ * (E * B₂ - B₂ * E + 0) +
                   B₂ * (E * B₃ - B₃ * E + 0) +
                   E * μ₂₃) * E -
                  (B₃ * (E * B₂ - B₂ * E) +
                   B₂ * (E * B₃ - B₃ * E) +
                   E * μ₂₃)) +
    Matrix.trace ((B₃ * (E * B₂ - B₂ * E) + B₂ * (E * B₃ - B₃ * E) + E * μ₂₃))) ∧
  (∀ (E : Matrix (Fin n) (Fin n) R),
    Matrix.trace (μ₁₃ * E) =
    Matrix.trace ((B₃ * (B₁ * E - E * B₁) +
                   B₂ * (B₁ * B₃ - B₃ * B₁ + I₁₃ * J₁₃) +
                   B₁ * (E * B₃ - B₃ * E + I₂₃ * J₂₃)))) ∧
  (∀ (E : Matrix (Fin n) (Fin n) R),
    Matrix.trace (μ₁₂ * E) =
    Matrix.trace ((B₃ * (B₁ * B₂ - B₂ * B₁ + I₁₂ * J₁₂) * 0 +
                   B₂ * (B₁ * B₃ - B₃ * B₁ + I₁₃ * J₁₃) +
                   B₁ * (B₂ * B₃ - B₃ * B₂ + I₂₃ * J₂₃) +
                   B₃ * (B₁ * E - E * B₁ + 0)))) ∧
  -- ∂W/∂I₁₂ = J₁₂ B₃ (i.e., for all perturbations of I₁₂)
  (∀ (F : Matrix (Fin n) (Fin r₃) R),
    Matrix.trace ((J₁₂ * B₃) * F) =
    Matrix.trace ((B₃ * (I₁₂ + F) * J₁₂ - B₃ * I₁₂ * J₁₂))) ∧
  -- ∂W/∂J₁₂ = B₃ I₁₂ (i.e., for all perturbations of J₁₂)
  (∀ (G : Matrix (Fin r₃) (Fin n) R),
    Matrix.trace ((B₃ * I₁₂) * G) =
    Matrix.trace ((B₃ * I₁₂ * (J₁₂ + G) - B₃ * I₁₂ * J₁₂))) ∧
  -- ∂W/∂I₁₃ = J₁₃ B₂
  (∀ (F : Matrix (Fin n) (Fin r₂) R),
    Matrix.trace ((J₁₃ * B₂) * F) =
    Matrix.trace ((B₂ * (I₁₃ + F) * J₁₃ - B₂ * I₁₃ * J₁₃))) ∧
  -- ∂W/∂J₁₃ = B₂ I₁₃
  (∀ (G : Matrix (Fin r₂) (Fin n) R),
    Matrix.trace ((B₂ * I₁₃) * G) =
    Matrix.trace ((B₂ * I₁₃ * (J₁₃ + G) - B₂ * I₁₃ * J₁₃))) ∧
  -- ∂W/∂I₂₃ = J₂₃ B₁
  (∀ (F : Matrix (Fin n) (Fin r₁) R),
    Matrix.trace ((J₂₃ * B₁) * F) =
    Matrix.trace ((B₁ * (I₂₃ + F) * J₂₃ - B₁ * I₂₃ * J₂₃))) ∧
  -- ∂W/∂J₂₃ = B₁ I₂₃
  (∀ (G : Matrix (Fin r₁) (Fin n) R),
    Matrix.trace ((B₁ * I₂₃) * G) =
    Matrix.trace ((B₁ * I₂₃ * (J₂₃ + G) - B₁ * I₂₃ * J₂₃)))

end Audit.A3065s1
