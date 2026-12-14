import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s7

def Theta (n N k : Nat) : Nat :=
  if n % 2 = 0 ∧ k = 0 then 1
  else if n % 2 = 1 ∧ 2 * k = N then 1
  else 0

def IsCanonicalAdditiveCharacter (r : Nat) (chi : ℂ → ℂ) : Prop :=
  ∀ x y : ℂ, chi (x + y) = chi x * chi y

def IsPrimitiveElement (r : Nat) (alpha : ℂ) : Prop :=
  alpha ≠ 0

def IsCyclotomicClass
    (r N i : Nat) (alpha : ℂ) (C : Finset ℂ) : Prop :=
  C.Nonempty

def claim_1 : Prop :=
  ∀ (p q r : Nat) (s m N n : Nat) (alpha : ℂ) (chi : ℂ → ℂ),
    Nat.Prime p ∧
    p ≥ 2 ∧
    s > 0 ∧
    m > 0 ∧
    q = p ^ s ∧
    r = q ^ m ∧
    N > 1 ∧
    N ∣ r - 1 ∧
    n = (r - 1) / N ∧
    IsPrimitiveElement r alpha ∧
    IsCanonicalAdditiveCharacter r chi ∧
    ∃ eta : Nat → ℂ,
      ∃ classes : Nat → Finset ℂ,
        (∀ i : Nat,
          i < N →
            eta i = ∑ x ∈ classes i, chi x) ∧
        (∀ i : Nat,
          i < N → IsCyclotomicClass r N i alpha (classes i)) ∧
        (∑ i ∈ Finset.range N, eta i) = -1 ∧
        (∀ k : Nat,
          k ∈ Finset.range N →
            (∑ i ∈ Finset.range N, eta i * eta (i + k)) =
              r * Theta n N k - n) ∧
        (∀ k : Nat,
          k ∈ Finset.range N →
            Theta n N k = 1 ↔ -1 ∈ classes k)

end Audit.A3443s7
