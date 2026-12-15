import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s50

open Finset
def Ncount {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((Finset.powersetCard k D).filter (fun s => ∑ x ∈ s, x = b)).card
def claim_1 : Prop :=
  ∀ (p q n k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Nat.Prime p → p ∣ q → p < q → Fintype.card F = q →
    ∀ (D : Finset F) (b : F), D.card = n → 1 ≤ k → k ≤ n → n ≤ q - 2 →
    |(Ncount k b D : ℝ) - (1 / (q : ℝ)) * (Nat.choose n k : ℝ)| ≤
      ((q : ℝ) - (p : ℝ)) / (q : ℝ) * (Nat.choose (k + q - n - 2) (q - n - 2) : ℝ) *
        (Nat.choose (q / p - 1) (k / p) : ℝ)

end Audit.A3348s50
