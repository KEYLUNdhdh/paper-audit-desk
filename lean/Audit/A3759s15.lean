import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s15

def IsPrimePower (q : Nat) : Prop :=
  ∃ p : Nat, p.Prime ∧ ∃ e : Nat, q = p ^ e

def CodeParameters (n k d r : Nat) : Prop :=
  0 < n ∧ 0 < k ∧ 0 < r ∧ 2 ≤ d ∧ k ≤ n

def HasLinearCode (n k d r q : Nat) : Prop :=
  CodeParameters n k d r ∧
    ∃ (points : Finset (Fin k → ZMod q))
      (informationLocality : Prop)
      (allLocality : Prop)
      (distance : Prop),
      informationLocality ∧ allLocality ∧ distance

def claim_1 : Prop :=
  ∀ (n k r d q : Nat),
    0 < n ∧ 0 < k ∧ 0 < r ∧ 2 ≤ d →
    IsPrimePower q →
    r + 1 ∣ n →
    n - k = (k + r - 1) / r + d - 2 →
    ∃ (C : Finset (Fin k → ZMod q))
      (informationLocality : Prop)
      (allLocality : Prop)
      (distance : Prop),
      informationLocality ∧ allLocality ∧ distance ∧
      d = n - k - (k + r - 1) / r + 2

end Audit.A3759s15
