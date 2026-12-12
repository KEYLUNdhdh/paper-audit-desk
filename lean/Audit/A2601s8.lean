import Mathlib

set_option autoImplicit false

namespace Audit.A2601s8

def valuationQ (q : ℕ) (n : ℤ) : WithTop ℕ :=
  if n = 0 then ⊤ else ↑((Int.natAbs n).factorization q)

def claim_1 : Prop :=
  ∀ (L b : ℕ), 0 < b →
    ∀ (x : ℕ → ℤ), (∀ i : ℕ, x (i + 1) = x i + (b : ℤ)) →
      ∀ (q : ℕ), Nat.Prime q → ¬q ∣ b →
        (↑(tsum fun i : ℕ => L / q ^ (i + 1)) : WithTop ℕ) ≤
          valuationQ q (Finset.prod (Finset.Icc 1 L) x)

end Audit.A2601s8
