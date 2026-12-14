import Mathlib

set_option autoImplicit false

namespace Audit.A3348s20

open Finset
def Ncount {F : Type} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((Finset.powersetCard k D).filter (fun s => ∑ x ∈ s, x = b)).card
def claim_1 : Prop :=
  ∀ (p q k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Nat.Prime p → p ∣ q → Fintype.card F = q →
    2 * k ≤ q - 1 →
    (q : ℝ) * ((Ncount k (0 : F) (Finset.univ \ {0}) : ℝ) -
      (Ncount (k - 1) (0 : F) (Finset.univ \ {0}) : ℝ)) ≥
      (Nat.choose (q - 1) k : ℝ) - (Nat.choose (q - 1) (k - 1) : ℝ) -
        ((q : ℝ) - 1) * ((Nat.choose (q / p - 1) (k / p) : ℝ) -
          (Nat.choose (q / p - 1) ((k - 1) / p) : ℝ))

end Audit.A3348s20
