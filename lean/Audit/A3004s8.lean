import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s8

def permAct (k : Nat) (π : Equiv.Perm (Fin k)) (f : (Fin k → ℚ) → ℚ) : (Fin k → ℚ) → ℚ :=
  fun x => f (fun i => x (π i))
def sgnQ (k : Nat) (π : Equiv.Perm (Fin k)) : ℚ :=
  ((Equiv.Perm.sign π : ℤ) : ℚ)
def antisymS (k : Nat) (f : (Fin k → ℚ) → ℚ) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (x : Fin k → ℚ), f (fun i => x (π i)) = sgnQ k π * f x
def antisymmetrizerS (k : Nat) (f : (Fin k → ℚ) → ℚ) : (Fin k → ℚ) → ℚ :=
  fun x => ∑ π : Equiv.Perm (Fin k), sgnQ k π * f (fun i => x (π i))
def claim_1 : Prop :=
  ∀ (k : Nat) (f : (Fin k → ℚ) → ℚ), antisymS k (antisymmetrizerS k f)

end Audit.A3004s8
