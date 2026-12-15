import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s9

def sgnQ (k : Nat) (π : Equiv.Perm (Fin k)) : ℚ :=
  ((Equiv.Perm.sign π : ℤ) : ℚ)
def signedAct (k : Nat) (g : Equiv.Perm (Fin k) × (Fin k → Bool)) (f : (Fin k → ℚ) → ℚ) : (Fin k → ℚ) → ℚ :=
  fun x => f (fun i => if g.2 (g.1 i) then 1 - x (g.1 i) else x (g.1 i))
def sgnSigned (k : Nat) (g : Equiv.Perm (Fin k) × (Fin k → Bool)) : ℚ :=
  sgnQ k g.1 * (-1) ^ (Finset.univ.filter (fun i => g.2 i = true)).card
def antisymW (k : Nat) (f : (Fin k → ℚ) → ℚ) : Prop :=
  ∀ (g : Equiv.Perm (Fin k) × (Fin k → Bool)) (x : Fin k → ℚ),
    f (fun i => if g.2 (g.1 i) then 1 - x (g.1 i) else x (g.1 i)) = sgnSigned k g * f x
def antisymmetrizerW (k : Nat) (f : (Fin k → ℚ) → ℚ) : (Fin k → ℚ) → ℚ :=
  fun x => ∑ g : Equiv.Perm (Fin k) × (Fin k → Bool),
    sgnSigned k g * f (fun i => if g.2 (g.1 i) then 1 - x (g.1 i) else x (g.1 i))
def claim_1 : Prop :=
  ∀ (k : Nat) (f : (Fin k → ℚ) → ℚ), antisymW k (antisymmetrizerW k f)

end Audit.A3004s9
