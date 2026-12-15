import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s3

def AlgCongr (b c a : ℂ) : Prop :=
  ∃ x : ℂ, IsIntegral ℤ x ∧ b - c = a * x

def claim_1 : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (E : Module.End ℂ W) (q : ℕ), Nat.Prime q → E ^ q = 1 →
    AlgCongr ((LinearMap.trace ℂ W E) ^ q) (Module.finrank ℂ W : ℂ) (q : ℂ) ∧
    ((∃ m : ℤ, (m : ℂ) = LinearMap.trace ℂ W E) →
      AlgCongr (LinearMap.trace ℂ W E) (Module.finrank ℂ W : ℂ) (q : ℂ))

end Audit.A3458s3
