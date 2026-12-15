import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s23

def Nge (m k : ℕ) : ℕ := m

def MB (m k B : ℕ) : ℕ := Nge m k - Nge m (B * k)

def claim_1 : Prop :=
  ∀ (m k B : ℕ), MB m k B = Nge m k - Nge m (B * k)

end Audit.A2708s23
