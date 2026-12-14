import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s29

def PrimePower (q : Nat) : Prop :=
  ∃ p : Nat, p.Prime ∧ ∃ e : Nat, 0 < e ∧ q = p ^ e
def claim_1 : Prop :=
  ∀ (n q : Nat) (F : Type*) [Field F] [Fintype F],
    q ≥ n → PrimePower q → Fintype.card F = q →
    ∀ V : Submodule F (Fin n → F), ∀ a ∈ V, ∀ b ∈ V,
      ∃ v ∈ V, {i : Fin n | v i ≠ 0} = {i : Fin n | a i ≠ 0} ∪ {i : Fin n | b i ≠ 0}

end Audit.A3759s29
