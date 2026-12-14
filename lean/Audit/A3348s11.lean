import Mathlib

set_option autoImplicit false

namespace Audit.A3348s11

noncomputable def genChoose (x : ℚ) (k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, (x - (i : ℚ))) / (Nat.factorial k : ℚ)
noncomputable def Ncount (F : Type) [Field F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℚ :=
  (((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card : ℚ)
noncomputable def vfun (F : Type) [Zero F] [DecidableEq F] (q : ℕ) (b : F) : ℚ :=
  if b = 0 then (q : ℚ) - 1 else -1
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ),
    Nat.Prime p → CharP F p → Fintype.card F = q → ∀ (k : ℕ) (b : F),
    Ncount F k b (Finset.univ.filter (fun x : F => x ≠ 0))
      = (1 / (q : ℚ)) * ((Nat.choose (q - 1) k : ℕ) : ℚ)
        + (-1 : ℚ) ^ (k + k / p) * (vfun F q b / (q : ℚ))
          * genChoose ((q : ℚ) / (p : ℚ) - 1) (k / p)
    ∧ (¬ p ∣ k → Ncount F k b Finset.univ
        = (1 / (q : ℚ)) * ((Nat.choose q k : ℕ) : ℚ))
    ∧ (p ∣ k → Ncount F k b Finset.univ
        = (1 / (q : ℚ)) * ((Nat.choose q k : ℕ) : ℚ)
          + (-1 : ℚ) ^ (k + k / p) * (vfun F q b / (q : ℚ))
            * genChoose ((q : ℚ) / (p : ℚ)) (k / p))

end Audit.A3348s11
