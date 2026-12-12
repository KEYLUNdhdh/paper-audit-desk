import Mathlib

set_option autoImplicit false

namespace Audit.A2657s1

def claim_1 : Prop :=
  ∀ (k d : ℕ) (eps : ℝ) (C0 : ℝ)
    (P : Finset (Fin d → ℝ))
    (L : Finset (Set (Fin d → ℝ)))
    (I : Finset ((Fin d → ℝ) × Set (Fin d → ℝ)))
    (ellC : Set (Fin d → ℝ) → Set (Fin d → ℂ))
    (dimC : Set (Fin d → ℂ) → ℕ)
    (degC : Set (Fin d → ℂ) → ℝ)
    (smoothAt : (Fin d → ℝ) → Set (Fin d → ℝ) → Prop)
    (tangent : (Fin d → ℝ) → Set (Fin d → ℝ) → AffineSubspace ℝ (Fin d → ℝ)),
    1 ≤ k →
    d = 2 * k →
    0 < eps →
    1 ≤ C0 →
    (∀ x ∈ I, x.1 ∈ P ∧ x.2 ∈ L ∧ x.1 ∈ x.2) →
    (∀ ℓ ∈ L,
      (∀ x : Fin d → ℝ, x ∈ ℓ ↔ (fun i => (x i : ℂ)) ∈ ellC ℓ) ∧
      dimC (ellC ℓ) = k ∧
      degC (ellC ℓ) ≤ C0) →
    (∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ ≠ ℓ' →
      ({p | p ∈ P ∧ (p, ℓ) ∈ I ∧ (p, ℓ') ∈ I}.ncard : ℝ) ≤ C0) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      ({ℓ | ℓ ∈ L ∧ (p, ℓ) ∈ I ∧ (p', ℓ) ∈ I}.ncard : ℝ) ≤ C0) →
    (∀ x ∈ I,
      smoothAt x.1 x.2 ∧
      x.1 ∈ tangent x.1 x.2 ∧
      Module.finrank ℝ (tangent x.1 x.2).direction = k) →
    (∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ ≠ ℓ' → ∀ p ∈ P,
      (p, ℓ) ∈ I → (p, ℓ') ∈ I → ∀ q,
      q ∈ tangent p ℓ → q ∈ tangent p ℓ' → q = p) →
    ((I.card : ℝ) ≤ Real.sqrt C0 * (P.card : ℝ) * Real.sqrt (L.card : ℝ) + (L.card : ℝ)) ∧
    ((I.card : ℝ) ≤ Real.sqrt C0 * (L.card : ℝ) * Real.sqrt (P.card : ℝ) + (P.card : ℝ))

end Audit.A2657s1
