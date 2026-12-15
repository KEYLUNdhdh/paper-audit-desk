import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s88

def Ncount (F : Type) [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((Finset.powersetCard k D).filter fun s => ∑ x ∈ s, x = b).card

def Ntot (F : Type) [Field F] [DecidableEq F] (D : Finset F) (n : ℕ) (b : F) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, Ncount F D k b

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (n : ℕ) (b : F),
    D.card = n → 0 < n →
    ((∃ s ∈ D.powerset, s.Nonempty ∧ ∑ x ∈ s, x = b) ↔
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 0 < Ncount F D k b) ∧
      ((∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 0 < Ncount F D k b) ↔ 0 < Ntot F D n b))

end Audit.A3348s88
