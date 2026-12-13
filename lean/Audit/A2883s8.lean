import Mathlib

set_option autoImplicit false

namespace Audit.A2883s8

def IsHadamardFactorizationOfIdentity (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j * A j i = if i = j then (1 : ℝ) else 0

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℝ,
    IsHadamardFactorizationOfIdentity n A →
    Real.sqrt (n : ℝ) ≤ (A.rank : ℝ)

end Audit.A2883s8
