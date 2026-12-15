import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s11

def IsScalarLinearMDS (n k : ℕ) (E : Type) [Field E] (C : Submodule E (Fin n → E)) : Prop :=
  Module.finrank E C = k ∧
    ∀ S : Finset (Fin n), S.card = k →
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ i ∈ S, c₁ i = c₂ i) → c₁ = c₂

def LinearRepairAchieves (n k d l B : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)) : Prop :=
  ∀ (i : Fin n) (R : Finset (Fin n)), R.card = d →
    ∃ (φ : (R → E) →ₗ[F] (Fin B → F)) (ψ : (Fin B → F) →ₗ[F] E),
      ∀ c ∈ C, ψ (φ (fun j => c j.1)) = c i

def claim_1 : Prop :=
  ∀ (n k d r l q B : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
    (C : Submodule E (Fin n → E)) (h : ℕ → ℕ → E),
    (∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ q = p ^ m) →
    Fintype.card F = q →
    Fintype.card E = q ^ l →
    Module.finrank F E = l →
    0 < l →
    1 ≤ k →
    k + 1 ≤ d →
    d ≤ n - 1 →
    d = n - 1 →
    k + 2 ≤ n →
    r = n - k →
    2 ≤ r →
    IsScalarLinearMDS n k E C →
    ((d + 1 - k : ℕ) : ℚ) * (B : ℚ) = (d : ℚ) * (l : ℚ) →
    LinearRepairAchieves n k d l B F E C →
    (∀ c ∈ C, ∀ u : ℕ, 1 ≤ u → u ≤ r →
      ∑ j : Fin n, h u (j.val + 1) * c j = 0) →
    (∀ u v : ℕ, 1 ≤ u → u ≤ r → k + 1 ≤ v → v ≤ n →
      h u v = if u = v - k then 1 else 0) →
    (∀ u j : ℕ, 1 ≤ u → u ≤ r → 1 ≤ j → j ≤ k → h u j ≠ 0) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k → h 1 j = 1) →
    h 2 k ≠ 0 →
    ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
      h 2 j / h 2 k ∉
        IntermediateField.adjoin F
          {x : E | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧ i ≠ j ∧ x = h 2 i / h 2 k}

end Audit.A3416s11
