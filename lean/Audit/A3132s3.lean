import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s3

def SymP (n : ℕ) (p : Fin n → ℕ) : ℕ :=
  ∏ i, ((i.val + 1) ^ (p i)) * Nat.factorial (p i)

def TpFinset (n : ℕ) (p : Fin n → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ => ∀ i : Fin n, Multiset.count (i.val + 1) τ.cycleType = p i

def CentFinset (n : ℕ) (p : Fin n → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ τ ∈ TpFinset n p, σ * τ = τ * σ

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℕ),
    (∑ i, (i.val + 1) * (p i)) = n →
    (TpFinset n p).card = Nat.factorial n / SymP n p ∧
    SymP n p = (CentFinset n p).card

end Audit.A3132s3
