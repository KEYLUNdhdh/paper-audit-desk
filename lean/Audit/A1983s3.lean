import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1983s3

def flr (n l : ℤ) : ℤ := (n - 2) / (l - 3)

def cel (n l : ℤ) : ℤ := (n - 2 + (l - 4)) / (l - 3)

def tval (n l : ℤ) : ℤ := cel n l

def egCard (n l : ℤ) : ℤ :=
  n + tval n l
    + (Nat.choose (Int.toNat (tval n l)) 2 : ℤ)
        * (n - 2 - flr n l * (l - 3))
    + (Nat.choose (Int.toNat (tval n l + flr n l - cel n l)) 2 : ℤ)
        * (l + 1 - n + flr n l * (l - 3))

def claim_1 : Prop :=
  ∀ n l : ℤ, 0 < n → 0 < l → 7 ≤ l → 2 * l ≤ n - 1 →
    egCard n l =
      n + tval n l
        + (Nat.choose (Int.toNat (tval n l)) 2 : ℤ)
            * (n - 2 - flr n l * (l - 3))
        + (Nat.choose (Int.toNat (tval n l + flr n l - cel n l)) 2 : ℤ)
            * (l + 1 - n + flr n l * (l - 3))

end Audit.A1983s3
