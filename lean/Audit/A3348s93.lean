import Mathlib

set_option autoImplicit false

namespace Audit.A3348s93

def Mcount {F : Type} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → F => (∀ i, x i ∈ D) ∧ Function.Injective x ∧ (∑ i, x i) = b)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [Fact p.Prime] [CharP F p] (k : ℕ) (b : F),
    1 ≤ k → k ≤ Fintype.card F → p ∣ k →
    (Mcount (Finset.univ \ {0}) (k - 1) (-b) =
      Mcount (Finset.univ \ {0}) (k - 1) b) ∧
    (Mcount Finset.univ k b =
      Fintype.card F * Mcount (Finset.univ \ {0}) (k - 1) b)

end Audit.A3348s93
