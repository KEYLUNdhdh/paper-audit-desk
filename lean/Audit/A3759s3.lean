import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s3

def LocLe {n k : ℕ} {F : Type*} [Field F] (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), ∃ lam : Fin n → F,
    R.card ≤ r ∧ (∀ j ∈ R, j ≠ i) ∧ ∑ j ∈ R, lam j • c j = c i

def InfLoc {n k : ℕ} {F : Type*} [Field F] (c : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    Module.finrank F (Submodule.span F {x | ∃ i ∈ I, c i = x}) = k ∧
    ∀ i ∈ I, LocLe c i r

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] {q n k r : ℕ},
    Fintype.card F = q → IsPrimePow q →
    ∀ c : Fin n → Fin k → F,
      ∀ I : Finset (Fin n),
        Module.finrank F (Submodule.span F {x | ∃ i ∈ I, c i = x}) = k →
        (∀ i ∈ I, LocLe c i r) →
        ∃ e : Fin k → Fin n, Function.Injective e ∧
          (∀ i, e i ∈ I) ∧ (∀ i ∈ I, ∃ j, e j = i) ∧
          ∃ Phi : (Fin k → F) ≃ₗ[F] (Fin k → F),
            ∀ i, Phi (c (e i)) = Pi.single i 1 ∧
            ∃ rest : Fin (n - k) → Fin n, Function.Injective rest ∧
              (∀ s, rest s ∉ I) ∧ (∀ j, j ∈ I ∨ ∃ s, rest s = j) ∧
              Module.finrank F (Submodule.span F {x | ∃ i, c i = x}) = k

end Audit.A3759s3
