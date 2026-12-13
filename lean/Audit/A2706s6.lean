import Mathlib

set_option autoImplicit false

namespace Audit.A2706s6

def rhoZ (q n : ℕ) (x : ZMod (q ^ n - 1)) : ℕ :=
  ((Finset.range n).image fun i => (x * (q : ZMod (q ^ n - 1)) ^ i).val).min.getD 0

def invF (q n : ℕ) (s : Finset (ZMod (q ^ n - 1))) : Finset ℕ :=
  s.image (rhoZ q n)

def claim_1 : Prop :=
  ∀ q n k : ℕ, Nat.Prime q → 0 < n →
    ∀ X Y : Finset (ZMod (q ^ n - 1)),
      X.card = q ^ k - 1 →
      Y.card = q ^ k - 1 →
      (∃ i : ℕ, Y = X.image fun x => x * (q : ZMod (q ^ n - 1)) ^ i) →
      invF q n X = invF q n Y

end Audit.A2706s6
