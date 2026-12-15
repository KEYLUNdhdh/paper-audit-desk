import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s57

def Aseq (k c j : ℕ) : ℝ :=
  (Nat.choose (k + c - 2 - j) (c - 2) : ℝ)
def Bseq (p q j : ℕ) : ℝ :=
  (Nat.choose (q / p - 1) (j / p) : ℝ)
def LogConcaveAt (a : ℕ → ℝ) (j : ℕ) : Prop :=
  a (j - 1) * a (j + 1) ≤ (a j) ^ 2
def claim_1 : Prop :=
  ∀ (p q k c j : ℕ), Nat.Prime p → p ∣ q → 1 ≤ j →
    LogConcaveAt (fun t => Aseq k c t) j ∧
    LogConcaveAt (fun t => Bseq p q t) j ∧
    LogConcaveAt (fun t => Aseq k c t * Bseq p q t) j

end Audit.A3269s57
