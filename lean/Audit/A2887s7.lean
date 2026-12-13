import Mathlib

set_option autoImplicit false

namespace Audit.A2887s7

def claim_1 : Prop :=
  ∀ (d : ℕ) (lam : ℕ → ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℂ E] (p : E →ₗ[ℂ] E) (f0 : E),
    p f0 =
      (∏ i ∈ Finset.Icc 1 d, (Nat.factorial (lam i) : ℂ)) • f0

end Audit.A2887s7
