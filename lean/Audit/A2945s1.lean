import Mathlib

set_option autoImplicit false

namespace Audit.A2945s1

def claim_1 : Prop :=
  ∀ (α : Type) [TopologicalSpace α] (Ip : α → ℝ),
    (∃ f : α → ℝ, f = Ip) ∧
    (∀ x : α, ∀ r : ℝ, r < Ip x →
      ∃ U : Set α, U ∈ nhds x ∧ ∀ y ∈ U, r ≤ Ip y)

end Audit.A2945s1
