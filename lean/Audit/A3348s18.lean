import Mathlib

set_option autoImplicit false

namespace Audit.A3348s18

noncomputable def Ncount (F : Type) [Field F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℚ :=
  (((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card : ℚ)
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ),
    Nat.Prime p → Odd p → CharP F p → Fintype.card F = q → 4 < q →
    Ncount F 2 0 (Finset.univ.filter (fun x : F => x ≠ 0))
      = (1 / (q : ℚ)) * (((Nat.choose (q - 1) 2 : ℕ) : ℚ) + ((q : ℚ) - 1))
    ∧ Ncount F 2 0 (Finset.univ.filter (fun x : F => x ≠ 0)) = ((q : ℚ) - 1) / 2
    ∧ 0 < ((q : ℚ) - 1) / 2
    ∧ Ncount F 2 1 (Finset.univ.filter (fun x : F => x ≠ 0))
      = (1 / (q : ℚ)) * (((Nat.choose (q - 1) 2 : ℕ) : ℚ) - 1)
    ∧ Ncount F 2 1 (Finset.univ.filter (fun x : F => x ≠ 0)) = ((q : ℚ) - 3) / 2
    ∧ 0 < ((q : ℚ) - 3) / 2

end Audit.A3348s18
