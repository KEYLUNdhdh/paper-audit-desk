import Mathlib

set_option autoImplicit false

namespace Audit.A2706s12

def claim_1 : Prop :=
  ∀ (q n : ℕ) [Fact q.Prime], 0 < n →
    ∃ φ : GaloisField q n →ₐ[ZMod q] GaloisField q n,
      (∀ β : GaloisField q n, φ β = β ^ q) ∧
      (∀ σ : GaloisField q n →ₐ[ZMod q] GaloisField q n,
        ∃ i, i < n ∧ ∀ β : GaloisField q n, σ β = (⇑φ)^[i] β) ∧
      (∀ i j : ℕ, i < n → j < n →
        (∀ β : GaloisField q n, (⇑φ)^[i] β = (⇑φ)^[j] β) → i = j) ∧
      Nat.card (GaloisField q n →ₐ[ZMod q] GaloisField q n) = n

end Audit.A2706s12
