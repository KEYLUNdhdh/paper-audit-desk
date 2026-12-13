import Mathlib

set_option autoImplicit false

namespace Audit.A2583s2

def BinomialOrTrinomial {K : Type} [Field K] (f : Polynomial K) : Prop :=
  f.support.card = 2 ∨ f.support.card = 3

def ThreeSparse {K : Type} [Field K] (n : ℕ) : Prop :=
  0 < n ∧ ∀ f : Polynomial K, Irreducible f → f ∣ (Polynomial.X ^ n - 1) → BinomialOrTrinomial f

def claim_1 : Prop :=
  ∀ (q r e : ℕ) (K : Type) [Field K] [Finite K],
    Nat.Prime r → Odd r → 0 < e → q = r ^ e → Nat.card K = q →
    Set.Finite {p : ℕ | Nat.Prime p ∧ ThreeSparse (K := K) p}

end Audit.A2583s2
