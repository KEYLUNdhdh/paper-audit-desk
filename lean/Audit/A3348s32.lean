import Mathlib

set_option autoImplicit false

namespace Audit.A3348s32

def Ncnt {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card
def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p]
    (a₁ a₂ b : F) (k : ℕ), a₁ ≠ a₂ →
    ((Ncnt (Finset.univ \ {a₁, a₂}) k b : ℤ) =
      (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (Ncnt (Finset.univ \ {a₁}) (k - i) (b - (i : F) * a₂) : ℤ)) +
        (-1 : ℤ) ^ k * (Ncnt (Finset.univ \ {a₁, a₂}) 0 (b - (k : F) * a₂) : ℤ)) ∧
    (a₁ = 0 →
      (Ncnt (Finset.univ \ {a₁, a₂}) k b : ℤ) =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i *
          (Ncnt (Finset.univ.filter (fun x => x ≠ 0)) (k - i) (b - (i : F) * a₂) : ℤ))

end Audit.A3348s32
