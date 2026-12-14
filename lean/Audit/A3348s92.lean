import Mathlib

set_option autoImplicit false

namespace Audit.A3348s92

def countM (F : Type) [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter fun x : Fin k → F => (∑ i, x i) = b ∧ Function.Injective x ∧ ∀ i, x i ∈ D).card

def countSystem (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter fun pxy : (Fin k → F) × (Fin k → F) =>
    (∑ i, pxy.1 i) = b ∧ Function.Injective pxy.1 ∧
    (∀ i j, j.val = 0 → 1 ≤ i.val → pxy.1 j - pxy.1 i = pxy.2 i) ∧
    (∀ i, 1 ≤ i.val → pxy.2 i ≠ 0) ∧
    (∀ i j, 1 ≤ i.val → 1 ≤ j.val → i ≠ j → pxy.2 i ≠ pxy.2 j)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p k : ℕ) (b : F),
    Nat.Prime p → CharP F p → 1 ≤ k → k ≤ Fintype.card F → p ∣ k →
    countM F Finset.univ k b = countSystem F k b ∧
    countM F Finset.univ k b = Fintype.card F * countM F (Finset.univ \ {0}) (k - 1) b

end Audit.A3348s92
