import Mathlib

set_option autoImplicit false

namespace Audit.A3348s51

def Ncnt {F : Type*} [DecidableEq F] [AddCommMonoid F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p k c : ℕ)
    (a : Fin c → F) (b : F),
    Nat.Prime p → CharP F p → Fintype.card F = p → 3 ≤ c → c ≤ p →
    Function.Injective a →
    (0 : F) ∈ Finset.univ.image a → (1 : F) ∈ Finset.univ.image a →
    let D : Finset F := Finset.univ \ Finset.univ.image a
    ∃ M : ℝ, 0 ≤ M ∧ M ≤ (Nat.choose (k + c - 2) k : ℝ) ∧
      (Ncnt k b D : ℝ) =
        (((Nat.choose (p - c) k : ℝ) -
          (-1 : ℝ) ^ k * (Nat.choose (k + c - 1) k : ℝ)) / (p : ℝ)) +
          (-1 : ℝ) ^ k * M

end Audit.A3348s51
