import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s2

def codeMem {K : Type} [Field K] (α v : ℕ → K) (N k h tw : ℕ) (η : K) (c : Fin N → K) : Prop :=
  ∃ a : ℕ → K, ∀ j : Fin N, c j = v (j.1 + 1) * ((∑ i ∈ Finset.range k, a i * (α (j.1 + 1)) ^ i) + η * a h * (α (j.1 + 1)) ^ (k - 1 + tw))
def selfDualTGRS {K : Type} [Field K] (α v : ℕ → K) (N k h tw : ℕ) (η : K) : Prop :=
  ∀ c : Fin N → K, codeMem α v N k h tw η c ↔ ∀ d : Fin N → K, codeMem α v N k h tw η d → (∑ j : Fin N, c j * d j) = 0
def claim_1 : Prop :=
  ∀ (p t s m : ℕ), Nat.Prime p → p ≠ 2 → 0 < t → 0 < s → 0 < m → s ∣ m / 2 →
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ m →
  ∀ (β η : K), β ≠ 0 → β ^ (p ^ s) ≠ β → η = -2 * β⁻¹ →
  ∀ (α v : ℕ → K),
    (∀ i j : ℕ, 1 ≤ i → i ≤ p ^ s - 1 → 1 ≤ j → j ≤ p ^ s - 1 → i ≠ j → α i ≠ α j) →
    (∀ i : ℕ, 1 ≤ i → i ≤ p ^ s - 1 → ∃ a : K, a ≠ 0 ∧ a ^ (p ^ s) = a ∧ α i = β + a) →
    (∀ a : K, a ≠ 0 → a ^ (p ^ s) = a → ∃ i : ℕ, 1 ≤ i ∧ i ≤ p ^ s - 1 ∧ α i = β + a) →
    (∀ i : ℕ, 1 ≤ i → i ≤ p ^ s → (v i) ^ 2 = (α i)⁻¹) →
    selfDualTGRS α v (p ^ s - 1) ((p ^ s - 1) / 2) (((p ^ s - 1) / 2) - 1) 1 η

end Audit.A3784s2
