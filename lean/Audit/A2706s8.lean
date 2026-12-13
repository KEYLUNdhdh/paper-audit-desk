import Mathlib

set_option autoImplicit false

namespace Audit.A2706s8

def rhoZ (q n : ℕ) (x : ZMod (q ^ n - 1)) : ℕ :=
  ((Finset.range n).image fun i => (x * (q : ZMod (q ^ n - 1)) ^ i).val).min.getD 0

def invN (q n : ℕ) (s : Finset (ZMod (q ^ n - 1))) : Finset ℕ :=
  ((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => rhoZ q n (p.1 - p.2)

def claim_1 : Prop :=
  ∀ q n k : ℕ, Nat.Prime q → 0 < n →
    ∀ X Y : Finset (ZMod (q ^ n - 1)),
      X.card = q ^ k - 1 →
      Y.card = q ^ k - 1 →
      (∃ (a : ZMod (q ^ n - 1)) (i : ℕ),
        Y = X.image fun x => x * (q : ZMod (q ^ n - 1)) ^ i + a) →
      invN q n X = invN q n Y

end Audit.A2706s8
