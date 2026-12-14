import Mathlib

set_option autoImplicit false

namespace Audit.A3348s33

def falling : ℚ → ℕ → ℚ
  | x, 0 => 1
  | x, k + 1 => falling x k * (x - (k : ℚ))

def genChoose (x : ℚ) (k : ℕ) : ℚ :=
  falling x k / (Nat.factorial k : ℚ)

def vFun {F : Type*} [Field F] [DecidableEq F] (q : ℕ) (b : F) : ℚ :=
  if b = 0 then (q : ℚ) - 1 else -1

def R1 (p q k : ℕ) : ℚ :=
  - ((-1 : ℚ) ^ (k / p)) * genChoose ((q : ℚ) / (p : ℚ) - 1) (k / p)

def Ncount {F : Type*} [Field F] [DecidableEq F] [Fintype F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [DecidableEq F] [Fintype F] {p : ℕ},
    Nat.Prime p → CharP F p → 2 < Fintype.card F →
    ∀ (k : ℕ) (b : F),
      (Ncount k b (Finset.univ \ {0, 1}) : ℚ) =
        1 / (Fintype.card F : ℚ) * genChoose ((Fintype.card F : ℚ) - 2) k -
          1 / (Fintype.card F : ℚ) * (-1 : ℚ) ^ k *
            ∑ j ∈ Finset.range (k + 1),
              vFun (Fintype.card F) (b - (k : F) + (j : F)) * R1 p (Fintype.card F) j

end Audit.A3348s33
