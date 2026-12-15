import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s47

def R1fun (p q k : ℕ) : ℝ :=
  -(-1 : ℝ) ^ (k / p) * (Nat.choose (q / p - 1) (k / p) : ℝ)
def R2fun (p q k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), R1fun p q j
def Sfun {F : Type} [Field F] [Fintype F] [DecidableEq F] (p q k : ℕ) (b : F) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), if (i : F) = b then R1fun p q i else 0
def claim_1 : Prop :=
  ∀ (p q k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Nat.Prime p → p ∣ q → p < q → Fintype.card F = q →
    ∀ b : F, R2fun p q k - (q : ℝ) * Sfun p q k b ≤
      ((q : ℝ) - (p : ℝ)) * (Nat.choose (q / p - 1) (k / p) : ℝ)

end Audit.A3348s47
