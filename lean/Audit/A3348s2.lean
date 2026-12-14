import Mathlib

set_option autoImplicit false

namespace Audit.A3348s2

def Mcount {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → F => (∀ i, x i ∈ D) ∧ Function.Injective x ∧ ∑ i, x i = b)).card
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p], p.Prime →
    ∀ (k : ℕ) (b : F) (D : Finset F), b ≠ 0 →
      (D = Finset.univ ∨ D = Finset.univ.filter (fun x : F => x ≠ 0)) →
      Mcount D k b = Mcount D k 1

end Audit.A3348s2
