import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s13

def incOrig {K : Type*} [Field K] [DecidableEq K] (A B : Finset K) (Ls : Finset (K × K)) : ℕ :=
  (((A ×ˢ B) ×ˢ Ls).filter fun p => p.1.2 = p.2.1 * p.1.1 + p.2.2).card

def quadCount {K : Type*} [Field K] [DecidableEq K] (A B : Finset K) (Ls : Finset (K × K)) : ℕ :=
  (((A ×ˢ B) ×ˢ Ls).filter fun p => p.1.1 * p.2.1 + p.2.2 = p.1.2).card

def energyCount {K : Type*} [Field K] [DecidableEq K] (A : Finset K) (Ls : Finset (K × K)) : ℕ :=
  ((((A ×ˢ Ls) ×ˢ (A ×ˢ Ls)).filter fun p => p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2).card)

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [DecidableEq K] (A B : Finset K) (Ls : Finset (K × K)),
    incOrig A B Ls = quadCount A B Ls ∧
    (incOrig A B Ls : ℝ) = (B.card : ℝ) ^ ((1 : ℝ) / 2) * (energyCount A Ls : ℝ) ^ ((1 : ℝ) / 2)

end Audit.A3254s13
