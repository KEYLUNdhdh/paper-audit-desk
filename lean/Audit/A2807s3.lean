import Mathlib

set_option autoImplicit false

namespace Audit.A2807s3

def StrictAllLt {θ : ℕ} (β α : Fin θ →₀ ℕ) : Prop :=
  ∀ i : Fin θ, β i < α i

def IsMinimalHomogGenSet {k V : Type*} {θ : ℕ} [Field k] [AddCommGroup V]
    [Module k V] (I : Ideal (TensorAlgebra k V))
    (S : Set (TensorAlgebra k V))
    (dg : TensorAlgebra k V → (Fin θ →₀ ℕ)) : Prop :=
  Ideal.span S = I ∧
  (∀ s ∈ S, Ideal.span (S \ {s}) ≠ I) ∧
  (∀ s ∈ S, s ≠ 0) ∧
  (∀ (α : Fin θ →₀ ℕ) (s t : TensorAlgebra k V), s ∈ S → t ∈ S →
    dg s = α → dg t = α → s = t)

def claim_1 : Prop :=
  ∀ (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (θ : ℕ) (V : Type*) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V], Module.finrank k V = θ →
  ∀ (I : Ideal (TensorAlgebra k V))
    (dg : TensorAlgebra k V → (Fin θ →₀ ℕ))
    (S T : Set (TensorAlgebra k V)),
  IsMinimalHomogGenSet I S dg →
  IsMinimalHomogGenSet I T dg →
  ∀ s ∈ S, ∃ t ∈ T, dg t = dg s ∧ ∃ c : kˣ,
    s - (c : k) • t ∈
      Ideal.span {x : TensorAlgebra k V | x ∈ S ∧ StrictAllLt (dg x) (dg s)} ∧
    Ideal.span {x : TensorAlgebra k V | x ∈ S ∧ StrictAllLt (dg x) (dg s)} =
      Ideal.span {x : TensorAlgebra k V | x ∈ T ∧ StrictAllLt (dg x) (dg s)}

end Audit.A2807s3
