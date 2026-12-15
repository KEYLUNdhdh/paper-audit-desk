import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s12

def qChar {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) : ℤ :=
  if α = 0 then 0
  else if ∃ x : F, x ≠ 0 ∧ x ^ 2 = α then 1
  else -1

def numPts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₂ a₄ a₆ : F) : ℕ :=
  ((Finset.univ : Finset (F × F)).filter
    (fun (x, y) => y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)).card + 1

def frobTrace {F : Type*} [Field F] [Fintype F] [DecidableEq F] (c : F) : ℤ :=
  (numPts (-(1 + c ^ 2)) (c ^ 2) 0 : ℤ) - ((Fintype.card F : ℤ) + 1)

def cSpec {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (i : ℕ) : ℕ :=
  ((Finset.univ : Finset F).filter
    (fun b => ((Finset.univ : Finset F).filter
      (fun x => f (x + 1) - c * f x = b)).card = i)).card

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p n : ℕ) (hp : Fact (Nat.Prime p)) (hn : n ≥ 1) (hp2 : p ≠ 2)
    (hcard : Fintype.card F = p ^ n)
    (hc : F) (hc0 : hc ≠ 0) (hc1 : hc ≠ 1) (hc2 : hc ≠ -1)
    (heta_neg1 : qChar (-1 : F) = -1)
    (heta_1mc : qChar (1 - hc) = -1)
    (heta_1pc : qChar (1 + hc) = 1),
    let d := (p ^ n + 1) / 2
    let f : F → F := fun x => x ^ d
    let a := frobTrace hc
    ((cSpec f hc 0 : ℚ) = (1 / 8) * (3 * (Fintype.card F : ℚ) + (a : ℚ) + 3 + 4 * (qChar (2 : F) : ℚ))) ∧
    ((cSpec f hc 1 : ℚ) = (1 / 4) * ((Fintype.card F : ℚ) - (a : ℚ) + 1)) ∧
    ((cSpec f hc 2 : ℚ) = (1 / 8) * (3 * (Fintype.card F : ℚ) + (a : ℚ) - 5 - 4 * (qChar (2 : F) : ℚ)))

end Audit.A3774s12
