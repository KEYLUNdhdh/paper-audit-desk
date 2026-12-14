import Mathlib

set_option autoImplicit false

namespace Audit.A3348s38

open Finset
def Ncount {F : Type*} [Field F] [DecidableEq F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p q c k : ℕ) (b : F)
    (a : Fin c → F),
    CharP F p → p.Prime → Fintype.card F = q → (∃ n : ℕ, q = p ^ n) →
    Function.Injective a →
    (q - c : ℚ) / 2 < (k : ℚ) →
    Ncount k b (Finset.univ \ Finset.image a Finset.univ) =
      Ncount (q - c - k) (-b - ∑ i, a i) (Finset.univ \ Finset.image a Finset.univ)

end Audit.A3348s38
