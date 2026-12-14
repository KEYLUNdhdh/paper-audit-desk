import Mathlib

set_option autoImplicit false

namespace Audit.A3348s1

def Ncount {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card

def Mcount {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun x : Fin k → F => (∑ i, x i = b) ∧ (∀ i, x i ∈ D) ∧ (∀ i j, i ≠ j → x i ≠ x j))).card

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p q n k : ℕ) (D : Finset F) (b : F),
    Nat.card F = q → CharP F p → D.card = n → 0 < n → 1 ≤ k → k ≤ n →
    (Mcount D k b = Nat.factorial k * Ncount D k b ∧
      Mcount D k b =
        (Finset.univ.filter (fun x : Fin k → F => (∑ i, x i = b) ∧ (∀ i, x i ∈ D) ∧ (∀ i j, i ≠ j → x i ≠ x j))).card)

end Audit.A3348s1
