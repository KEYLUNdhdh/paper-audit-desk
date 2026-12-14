import Mathlib

set_option autoImplicit false

namespace Audit.A3348s46

def Idx (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Finset.univ.filter (fun f => ∑ i, (f i).1 ≤ k)
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p q k c : ℕ) (b : F),
    Nat.Prime p → CharP F p → p < q → 2 ≤ c →
    (Idx k (c - 2)).card = Nat.choose (k + c - 2) (c - 2) ∧
    (Idx k (c - 2)).card = Nat.choose (k + c - 2) (c - 2)

end Audit.A3348s46
