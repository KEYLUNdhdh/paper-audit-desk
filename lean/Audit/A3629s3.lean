import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s3

open scoped BigOperators
def SymOn (M : Matrix ℕ ℕ ℝ) (s : ℕ) : Prop :=
  ∀ i j, i < s → j < s → M i j = M j i
def Corr (M A L : Matrix ℕ ℕ ℝ) (s : ℕ) : Prop :=
  (∀ i j, i < s → j < s → i ≠ j → M i j = - A i j) ∧
  (∀ i, i < s → A i i = ∑ j ∈ Finset.range s, M i j) ∧
  (∀ i j, i < s → j < s → 0 ≤ A i j) ∧
  (∀ i j, i < s → j < s → A i j = A j i) ∧
  (∀ i j, i < s → j < s → L i j = M i j - (if i = j then A i i else 0))
def Irr (A : Matrix ℕ ℕ ℝ) (s : ℕ) : Prop :=
  ∀ i j, i < s → j < s → Relation.ReflTransGen (fun a b => a < s ∧ b < s ∧ 0 < A a b) i j
def claim_1 : Prop :=
  ∀ (n m : ℕ) (Q A0 L0 : Matrix ℕ ℕ ℝ),
    2 ≤ m →
    m < n →
    SymOn Q n →
    Corr Q A0 L0 n →
    Irr A0 n →
    ∃ (Qseq Aseq Lseq : ℕ → Matrix ℕ ℕ ℝ) (Qred P : Matrix ℕ ℕ ℝ),
      Qseq 0 = Q ∧
      Aseq 0 = A0 ∧
      Lseq 0 = L0 ∧
      (∀ ℓ, ℓ ≤ n - m → Corr (Qseq ℓ) (Aseq ℓ) (Lseq ℓ) (n - ℓ)) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ n - m →
        Qseq (ℓ - 1) (n - ℓ) (n - ℓ) ≠ 0 ∧
        (∀ i j, i < n - ℓ → j < n - ℓ →
          Qseq ℓ i j = Qseq (ℓ - 1) i j -
            (Qseq (ℓ - 1) i (n - ℓ) * Qseq (ℓ - 1) j (n - ℓ) /
              Qseq (ℓ - 1) (n - ℓ) (n - ℓ)))) ∧
      (∀ ℓ, ℓ ≤ n - m →
        ((∀ i, i < n → A0 i i = 0) → ∀ i, i < n - ℓ → Aseq ℓ i i = 0) ∧
        ((∃ i, i < n ∧ 0 < A0 i i) → ∃ i, i < n - ℓ ∧ 0 < Aseq ℓ i i) ∧
        SymOn (Qseq ℓ) (n - ℓ) ∧
        Irr (Aseq ℓ) (n - ℓ)) ∧
      (∀ p q, m ≤ p → p < n → m ≤ q → q < n →
        (∑ r ∈ Finset.Ico m n, Q p r * P r q = if p = q then 1 else 0) ∧
        (∑ r ∈ Finset.Ico m n, P p r * Q r q = if p = q then 1 else 0)) ∧
      (∀ i j, i < m → j < m →
        Qred i j = Q i j -
          ∑ p ∈ Finset.Ico m n, ∑ q ∈ Finset.Ico m n, Q i p * P p q * Q q j) ∧
      (∀ i j, i < m → j < m → Qred i j = Qseq (n - m) i j) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ n - m → ∀ i, i < n - ℓ →
        (∑ j ∈ Finset.range (n - ℓ), Qseq ℓ i j) = Aseq ℓ i i ∧
        ((Aseq (ℓ - 1) (n - ℓ) (n - ℓ) = 0 →
          (∑ j ∈ Finset.range (n - ℓ), Qseq ℓ i j) = Aseq (ℓ - 1) i i) ∧
         (0 < Aseq (ℓ - 1) (n - ℓ) (n - ℓ) →
          (∑ j ∈ Finset.range (n - ℓ), Qseq ℓ i j) =
            Aseq (ℓ - 1) i i +
              Aseq (ℓ - 1) i (n - ℓ) *
                (1 - Lseq (ℓ - 1) (n - ℓ) (n - ℓ) /
                  (Lseq (ℓ - 1) (n - ℓ) (n - ℓ) + Aseq (ℓ - 1) (n - ℓ) (n - ℓ))))))

end Audit.A3629s3
