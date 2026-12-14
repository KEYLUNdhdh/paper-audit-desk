import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s4

noncomputable def claim_1 : Prop :=
  ∀ (n s p pp : ℕ) [Fact p.Prime], 0 < s → Nat.Prime pp → pp % s = 1 % s →
  ∀ (K : Type*) [Field K] [Algebra (ZMod p) K] (α : Fin n → K) (β : K) (i : Fin n)
    (Fi : IntermediateField (ZMod p) K),
    Fi = IntermediateField.adjoin (ZMod p) {x | ∃ j : Fin n, j ≠ i ∧ α j = x} →
    IntermediateField.adjoin (IntermediateField.adjoin (ZMod p) (Set.range α)) {β} = ⊤ →
    Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {α i}) = pp →
    let S1 : Submodule Fi K := Submodule.span Fi
      {x | ∃ u q : ℕ, u < s ∧ q ≤ (pp - 1) / s - 1 ∧ x = β ^ u * α i ^ (u + q * s)}
    let S2 : Submodule Fi K := Submodule.span Fi
      {∑ t ∈ Finset.range s, β ^ t * α i ^ (pp - 1)}
    let S : Submodule Fi K := S1 ⊔ S2
    Module.finrank Fi S = pp ∧
      (⨆ (t : ℕ) (_ : t < s), Submodule.map ((LinearMap.mul Fi K) (α i ^ t)) S) = ⊤

end Audit.A3416s4
