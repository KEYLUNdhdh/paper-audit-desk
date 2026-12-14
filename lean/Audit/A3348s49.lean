import Mathlib

set_option autoImplicit false

namespace Audit.A3348s49

def Ncnt {F : Type*} [DecidableEq F] [AddCommMonoid F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((D.powersetCard k).filter (fun s => (∑ x ∈ s, x) = b)).card
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p q n k c : ℕ)
    (D : Finset F) (a : Fin c → F) (b : F),
    Nat.Prime p → CharP F p → p < q → Fintype.card F = q →
    D.card = n → 1 ≤ k → k ≤ n → n ≤ q - 2 → 3 ≤ c → c ≤ q →
    Function.Injective a → D = Finset.univ \ Finset.univ.image a →
    k ≤ (q - c) / 2 →
    |(Ncnt k b D : ℝ) - (1 / (q : ℝ)) * (Nat.choose (q - c) k : ℝ)| ≤
      ((q - p : ℕ) : ℝ) / (q : ℝ) * (Nat.choose (k + c - 2) (c - 2) : ℝ) *
        (Nat.choose (q / p - 2) (k / p) : ℝ)

end Audit.A3348s49
