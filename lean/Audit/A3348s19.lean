import Mathlib

set_option autoImplicit false

namespace Audit.A3348s19

noncomputable def Ncount (F : Type) [Field F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℚ :=
  (((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card : ℚ)
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (q : ℕ),
    CharP F 2 → Fintype.card F = q → 4 < q →
    Ncount F 3 0 (Finset.univ.filter (fun x : F => x ≠ 0))
      = (1 / (q : ℚ)) * (((Nat.choose (q - 1) 3 : ℕ) : ℚ)
        + ((q : ℚ) - 1) * ((q : ℚ) / 2 - 1))
    ∧ Ncount F 3 0 (Finset.univ.filter (fun x : F => x ≠ 0))
      = ((q : ℚ) - 1) * ((q : ℚ) - 2) / 6
    ∧ 0 < ((q : ℚ) - 1) * ((q : ℚ) - 2) / 6
    ∧ Ncount F 3 1 (Finset.univ.filter (fun x : F => x ≠ 0))
      = (1 / (q : ℚ)) * (((Nat.choose (q - 1) 3 : ℕ) : ℚ) - ((q : ℚ) / 2 - 1))
    ∧ Ncount F 3 1 (Finset.univ.filter (fun x : F => x ≠ 0))
      = ((q : ℚ) - 2) * ((q : ℚ) - 4) / 6
    ∧ 0 < ((q : ℚ) - 2) * ((q : ℚ) - 4) / 6

end Audit.A3348s19
