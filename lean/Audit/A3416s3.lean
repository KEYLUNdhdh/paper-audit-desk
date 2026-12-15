import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s3

def rsCode {K : Type*} [Field K] {n k : ℕ} (α : Fin n → K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range fun m : Fin k => fun i => (α i) ^ m.val)

def claim_1 : Prop :=
  ∀ (pbase k n d : ℕ) [Fact pbase.Prime] (K : Type*) [Field K] [Algebra (ZMod pbase) K]
    (pSeq : Fin n → ℕ) (α : Fin n → K),
    0 < k → 0 < n → 0 < d → k < d → d < n →
    (∀ i, (pSeq i).Prime ∧ pSeq i % (d + 1 - k) = 1 ∧
      ∀ q, q.Prime → q % (d + 1 - k) = 1 → q < pSeq i → ∃ j, j < i ∧ pSeq j = q) →
    Function.Injective α →
    (∀ i, Module.finrank (ZMod pbase)
      (IntermediateField.adjoin (ZMod pbase) {α i}) = pSeq i) →
    Module.finrank (ZMod pbase) K =
      (d + 1 - k) * ∏ i : Fin n, pSeq i →
    ∀ i : Fin n, ∀ R : Finset (Fin n),
      i ∉ R → R.card = d →
      ∃ m : ℕ,
        (m : ℚ) = (d : ℚ) * (Module.finrank (ZMod pbase) K : ℚ) / (d + 1 - k : ℚ) ∧
        ∃ φ : Fin m → ((Fin n → K) →ₗ[ZMod pbase] ZMod pbase),
          (∀ t c c', (∀ j ∈ R, c j = c' j) → φ t c = φ t c') ∧
          (∀ c ∈ rsCode (k := k) α, ∀ c' ∈ rsCode (k := k) α,
            (∀ t, φ t c = φ t c') → c i = c' i)

end Audit.A3416s3
