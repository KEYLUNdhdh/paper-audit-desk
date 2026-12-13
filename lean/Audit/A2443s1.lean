import Mathlib

set_option autoImplicit false

namespace Audit.A2443s1

def delta {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) (a b : F) : Nat :=
  (Finset.univ.filter fun x : F =>
    Polynomial.eval (x + a) f - Polynomial.eval x f = b).card

def omega {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) (i : Nat) : Nat :=
  (Finset.univ.filter fun t : F × F =>
    delta f t.1 t.2 = i).card

def n4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) : Nat :=
  (Finset.univ.filter fun t : F × F × F × F =>
    let x1 := t.1
    let x2 := t.2.1
    let x3 := t.2.2.1
    let x4 := t.2.2.2
    x1 - x2 + x3 - x4 = 0 ∧
      Polynomial.eval x1 f - Polynomial.eval x2 f +
        Polynomial.eval x3 f - Polynomial.eval x4 f = 0).card

def claim_1 : Prop :=
  ∀ q : Nat,
    (∃ p : Nat, ∃ n : Nat, Nat.Prime p ∧ 0 < n ∧ q = p ^ n) →
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = q →
      ∀ f : Polynomial F,
        (∑ i ∈ Finset.range (q + 1), omega f i) = q ^ 2 ∧
        (∑ i ∈ Finset.range (q + 1), i * omega f i) = q ^ 2 ∧
        (∑ i ∈ Finset.range (q + 1), i ^ 2 * omega f i) = n4 f

end Audit.A2443s1
