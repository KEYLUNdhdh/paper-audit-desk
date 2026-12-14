import Mathlib

set_option autoImplicit false

namespace Audit.A3348s28

def floorDiv (k p : Nat) : Nat := k / p

def residue (k p : Nat) : Nat := k % p

def binomRat (n r : Nat) : Rat := (n.choose r : Rat)

def R1Rat (q p k : Nat) : Rat :=
  (if (floorDiv k p) % 2 = 0 then 1 else -1) *
    binomRat (q / p - 1) (floorDiv k p)

def deltaNat (b k p : Nat) : Nat :=
  if residue b p > residue k p then 1 else 0

def SRat (q p k b : Nat) : Rat :=
  if b < p then
    (Finset.Icc 0 k).filter (fun i => i % p = b % p) |>.sum
      (fun i => R1Rat q p i)
  else
    0

def claim_1 : Prop :=
  ∀ q p k b : Nat,
    0 < p ∧ p < q ∧ p ∣ q ∧ k ≤ q ∧ b < p →
      SRat q p k b =
        -(if (floorDiv k p) % 2 = 0 then 1 else -1) *
            binomRat (q / p - 2) (floorDiv k p) +
          (deltaNat b k p : Rat) *
            (if (floorDiv k p) % 2 = 0 then 1 else -1) *
            binomRat (q / p - 1) (floorDiv k p)

end Audit.A3348s28
