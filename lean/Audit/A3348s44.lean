import Mathlib

set_option autoImplicit false

namespace Audit.A3348s44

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
def LinInd {F : Type*} [Field F] (p c : ℕ) (a : Fin c → F) : Prop :=
  ∀ f : Fin c → ℕ, (∑ i, ((f i : F) * a i)) = 0 → ∀ i, ((f i : ZMod p) = 0)
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p q c : ℕ) (a : Fin c → F)
    (A : Fin (c - 2) → F) (b : F),
    Nat.Prime p → CharP F p → 2 ≤ c → Function.Injective a →
    (0 : F) ∈ Finset.univ.image a → (1 : F) ∈ Finset.univ.image a →
    LinInd p (c + 1) (Fin.cons b a) →
    (∀ k : ℕ, Sval p q k ((k : F) - b) = 0) ∧
    (b ∉ Set.range (fun n : ℕ => (n : F))) ∧
    (∀ k : ℕ, Skc p q k c b A = 0) ∧
    (∀ k : ℕ, ∀ f ∈ Idx k (c - 2),
      ((k : F) - (((∑ i, (f i).1 : ℕ)) : F) - b + ∑ i, ((f i).1 : F) * A i) ∉
        Set.range (fun n : ℕ => (n : F)))

end Audit.A3348s44
