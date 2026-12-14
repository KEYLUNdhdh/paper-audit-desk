import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s1

def primePower (q : Nat) : Prop :=
  ∃ p : Nat, p.Prime ∧ ∃ e : Nat, e > 0 ∧ q = p ^ e

def sameQCyclotomicCoset (q m i j : Nat) : Prop :=
  ∃ r : Nat, j = (i * q ^ r) % (q ^ m - 1)

def bchCode (q m δ : Nat) : Set (Fin (q ^ m - 1) → ZMod q) :=
  {v | ∀ i j : Fin (q ^ m - 1),
    sameQCyclotomicCoset q m i.val j.val → v i = v j}

def claim_1 : Prop :=
  ∀ q m : Nat, primePower q → m > 1 →
    ∀ δ δ' : Nat, 2 ≤ δ → δ < q ^ m - 1 →
      2 ≤ δ' → δ' < q ^ m - 1 → δ ≠ δ' →
      sameQCyclotomicCoset q m δ δ' →
      bchCode q m δ = bchCode q m δ'

end Audit.A3424s1
