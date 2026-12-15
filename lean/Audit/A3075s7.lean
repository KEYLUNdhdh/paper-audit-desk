import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s7

def univSupp (q n : ℕ) {F : Type} [Field F] (C : Set (Polynomial F)) : Set ℕ :=
  {i | i < n ∧ ∃ f ∈ C, ∃ a : ℕ → F, f = ∑ j ∈ Finset.range n, Polynomial.C (a j) * Polynomial.X ^ (q ^ j) ∧ a i ≠ 0}

def indepSupp (q n : ℕ) {F : Type} [Field F] (C : Set (Polynomial F)) (B : Finset ℕ) : Prop :=
  (∀ i ∈ B, i < n) ∧
  ∃ h : ℕ → F → F,
    (∀ i ∈ B, Function.Bijective (h i)) ∧
    ∀ a : F, (∑ i ∈ B, Polynomial.C (h i a) * Polynomial.X ^ (q ^ i)) ∈ C

def powAB (n : ℕ) (A : Set ℕ) (B : Finset ℕ) : Set ℕ :=
  {k | k < n ∧ ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ (p.1 + p.2) % n = k % n}

def claim_1 : Prop :=
  ∀ (q n : ℕ) (F : Type) [Field F] [Fintype F],
    (∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ q = p ^ r) →
    0 < n →
    Fintype.card F = q ^ n →
    ∀ (C1 C2 : Set (Polynomial F)) (τ : Polynomial F → Polynomial F),
      (∀ f ∈ C1, ∃ a : ℕ → F, f = ∑ j ∈ Finset.range n, Polynomial.C (a j) * Polynomial.X ^ (q ^ j)) →
      (∀ f ∈ C2, ∃ a : ℕ → F, f = ∑ j ∈ Finset.range n, Polynomial.C (a j) * Polynomial.X ^ (q ^ j)) →
      Function.Bijective τ →
      τ '' C1 = C2 →
      ∀ (A : Set ℕ),
        A = univSupp q n (τ '' {f | ∃ a : F, f = Polynomial.C a * Polynomial.X}) →
        ∀ B : Finset ℕ, indepSupp q n C1 B → powAB n A B ⊆ univSupp q n C2

end Audit.A3075s7
