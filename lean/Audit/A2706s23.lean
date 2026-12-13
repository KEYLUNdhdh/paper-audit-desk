import Mathlib

set_option autoImplicit false

namespace Audit.A2706s23

def rhoZ (q n : ℕ) (x : ZMod (q ^ n - 1)) : ℕ :=
  ((Finset.range n).image fun i => (x * (q : ZMod (q ^ n - 1)) ^ i).val).min.getD 0

def cyclotomicCoset (q n : ℕ) (x : ZMod (q ^ n - 1)) : Finset (ZMod (q ^ n - 1)) :=
  (Finset.range n).image fun i => x * (q : ZMod (q ^ n - 1)) ^ i

def claim_1 : Prop :=
  ∀ q n : ℕ, Nat.Prime q → 0 < n →
    ∀ x : ZMod (q ^ n - 1),
      (q : ZMod (q ^ n - 1)) * x ∈ cyclotomicCoset q n x ∧
      rhoZ q n ((q : ZMod (q ^ n - 1)) * x) = rhoZ q n x

end Audit.A2706s23
