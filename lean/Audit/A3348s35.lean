import Mathlib

set_option autoImplicit false

namespace Audit.A3348s35

def Ncnt {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card
def binomQ (x : ℚ) (k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, (x - (i : ℚ))) / (Nat.factorial k : ℚ)
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p] [Fact p.Prime]
    (k : ℕ) (b : F), 2 < Fintype.card F → k % p = p - 1 → (∃ r : ℕ, b = (r : F)) →
    (Ncnt (Finset.univ \ {0, 1}) k b : ℚ) =
      (1 / (Fintype.card F : ℚ)) * (Nat.choose (Fintype.card F - 2) k : ℚ) +
        (-1 : ℚ) ^ (k + k / p) * (((Fintype.card F : ℚ) - (p : ℚ)) / (Fintype.card F : ℚ)) *
          binomQ ((Fintype.card F : ℚ) / (p : ℚ) - 2) (k / p)

end Audit.A3348s35
