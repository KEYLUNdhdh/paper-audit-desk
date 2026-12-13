import Mathlib

set_option autoImplicit false

namespace Audit.A2546s9

def PrimePower (k : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ k = p ^ e

def S (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  A.product B ∪ B.product A

def Balanced (m k : ℕ) (A B : Finset ℕ) : Prop :=
  A ∪ B = Finset.Icc 1 m ∧
  A ∩ B = ∅ ∧
  A.card = 2 * k ∧
  B.card = 2 * k

def claim_1 : Prop :=
  ∃ m k : ℕ,
    PrimePower k ∧
    m = 4 * k ∧
    ∃ A B C D : Finset ℕ,
      Balanced m k A B ∧
      Balanced m k C D ∧
      (A ∩ C).card = k ∧
      ∀ A' B' C' D' : Finset ℕ,
        Balanced m k A' B' →
        Balanced m k C' D' →
        (S A B ∩ S C D).card ≤ (S A' B' ∩ S C' D').card

end Audit.A2546s9
