import Mathlib

set_option autoImplicit false

namespace Audit.A3348s30

def Ncnt {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (D : Finset F), D.Nonempty →
    ∀ b : F, (Ncnt D 0 b = 1 ↔ b = 0) ∧ (b ≠ 0 → Ncnt D 0 b = 0) ∧ (b = 0 → Ncnt D 0 b = 1)

end Audit.A3348s30
