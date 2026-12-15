import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s19

def Nnum {F : Type} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card
def claim_1 : Prop :=
  ∀ (F : Type) (q k : ℕ) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = q → ∀ (a b : F),
      Nnum (Finset.univ \ {a}) k b = Nnum (Finset.univ \ {0}) k (b - (k : F) * a)

end Audit.A3348s19
