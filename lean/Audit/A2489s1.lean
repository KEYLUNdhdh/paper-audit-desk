import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2489s1

def claim_1 : Prop :=
  ∀ (m : ℕ), Odd m → 1 < m → ∀ (F : Type*) [Field F] [CharP F 2] [Fintype F],
    Fintype.card F = 2^m →
    Function.Bijective (fun x : F => x + x^(2^((m+1)/2) - 1) + x^(2^m - 2^((m+1)/2) + 1))

end Audit.A2489s1
