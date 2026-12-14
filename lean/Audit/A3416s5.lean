import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s5

def IsFirstPrimesCong (s n : ℕ) (p : Fin n → ℕ) : Prop :=
  StrictMono p ∧
  (∀ i, Nat.Prime (p i) ∧ p i % s = 1) ∧
  ∀ q : ℕ, Nat.Prime q → q % s = 1 →
    (Finset.filter (fun t => Nat.Prime t ∧ t % s = 1) (Finset.Iic q)).card ≤ n →
    ∃ i, p i = q
def claim_1 : Prop :=
  ∀ {Fp Fm K : Type*} [Field Fp] [Field Fm] [Field K]
    [Algebra Fp Fm] [Algebra Fm K] [Algebra Fp K] [Finite K]
    {n s : ℕ} (pseq : Fin n → ℕ),
    IsFirstPrimesCong s n pseq →
    Module.finrank Fp Fm = ∏ i, pseq i →
    Module.finrank Fm K = s →
    Module.finrank Fp K = s * ∏ i, pseq i

end Audit.A3416s5
