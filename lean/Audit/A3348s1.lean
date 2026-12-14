import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s1

def Ncount {F : Type} [Field F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((D.powersetCard k).filter fun S => (∑ x ∈ S, x) = b).card
def Mcount {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  (Finset.univ.filter fun x : Fin k → F => (∀ i, x i ∈ D) ∧ Function.Injective x ∧ (∑ i, x i) = b).card
def claim_1 : Prop :=
  ∀ (p q n k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [Fact p.Prime],
    CharP F p → Fintype.card F = q →
    ∀ (D : Finset F), D.card = n → 0 < n → 1 ≤ k → k ≤ n → n = q - 1 →
    ∀ b : F,
      Mcount k b D =
        (Finset.univ.filter fun x : Fin k → F => (∀ i, x i ∈ D) ∧ Function.Injective x ∧ (∑ i, x i) = b).card ∧
      Mcount k b D = k.factorial * Ncount k b D

end Audit.A3348s1
