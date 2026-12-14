import Mathlib

set_option autoImplicit false

namespace Audit.A3348s50

def R1 (p q k : ℕ) : ℝ := -(-1 : ℝ) ^ (k / p) * (Nat.choose (q / p - 1) (k / p) : ℝ)
def RcAux (p q : ℕ) : ℕ → ℕ → ℝ
  | 0, k => R1 p q k
  | c + 1, k => ∑ j ∈ Finset.range (k + 1), RcAux p q c j
def Rc (p q c k : ℕ) : ℝ := RcAux p q (c - 1) k
def Sval {F : Type*} [Field F] [DecidableEq F] (p q k : ℕ) (b : F) : ℝ :=
  ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ((i % p : ℕ) : F) = b), R1 p q i
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p k c : ℕ) (b : F),
    Nat.Prime p → CharP F p → Fintype.card F = p → 2 ≤ c →
    Rc p p c k =
      -(∑ j ∈ Finset.range (k + 1), (Nat.choose (k + c - 2 - j) (c - 2) : ℝ)) ∧
    Rc p p c k = -(Nat.choose (k + c - 1) (c - 1) : ℝ) ∧
    (Sval p p k b = 0 ∨ Sval p p k b = -1)

end Audit.A3348s50
