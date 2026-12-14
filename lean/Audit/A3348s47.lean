import Mathlib

set_option autoImplicit false

namespace Audit.A3348s47

def R1 (p q k : ℕ) : ℝ := -(-1 : ℝ) ^ (k / p) * (Nat.choose (q / p - 1) (k / p) : ℝ)
def RcAux (p q : ℕ) : ℕ → ℕ → ℝ
  | 0, k => R1 p q k
  | c + 1, k => ∑ j ∈ Finset.range (k + 1), RcAux p q c j
def Rc (p q c k : ℕ) : ℝ := RcAux p q (c - 1) k
def Sval {F : Type*} [Field F] [DecidableEq F] (p q k : ℕ) (b : F) : ℝ :=
  ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ((i % p : ℕ) : F) = b), R1 p q i
def Idx (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Finset.univ.filter (fun f => ∑ i, (f i).1 ≤ k)
def Skc {F : Type*} [Field F] [DecidableEq F] (p q k c : ℕ) (b : F) (A : Fin (c - 2) → F) : ℝ :=
  ∑ f ∈ Idx k (c - 2), Sval p q (k - ∑ i, (f i).1)
    ((k : F) - (((∑ i, (f i).1 : ℕ)) : F) - b + ∑ i, ((f i).1 : F) * A i)
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p q k c : ℕ)
    (b : F) (A : Fin (c - 2) → F),
    Nat.Prime p → CharP F p → p < q → Fintype.card F = q → 2 ≤ c → c ≤ q →
    k ≤ (q - c) / 2 →
    (q : ℝ) * Skc p q k c b A - Rc p q c k ≤
      ((q - p : ℕ) : ℝ) * (Nat.choose (k + c - 2) (c - 2) : ℝ) *
        (Nat.choose (q / p - 1) (k / p) : ℝ)

end Audit.A3348s47
