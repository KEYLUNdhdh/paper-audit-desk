import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s4

def binomInt (L : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then 0 else (Nat.choose L k.toNat : ℤ)

def claim_1 : Prop :=
  ∀ M : ℕ,
    ∃ (S : Finset (Polynomial ℂ)) (lam1 lam2 : ℕ),
      (S.card : ℤ) = binomInt 12 (M : ℤ) - binomInt 12 ((M : ℤ) - 1) ∧
      lam1 = 12 - M ∧
      lam2 = M ∧
      (∀ Q ∈ S, Q.Monic ∧ Q.degree = M ∧ Q ≠ 0)

end Audit.A3559s4
