import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s3

def claim_1 : Prop :=
  ∀ (n r k : ℕ) (Matr : Type) (M U : Matr) (rank : Matr → ℕ)
    (IsFlat : Matr → Set (Fin (n + 1)) → Prop)
    (L : Finset (Set (Fin (n + 1)))) (mob : Set (Fin (n + 1)) → ℤ)
    (flatRank : Set (Fin (n + 1)) → ℕ)
    (χ reduced : Polynomial ℤ) (μ : ℕ → ℤ)
    (C : Type) (Δ : Matr → C) (Trunc : ℕ → Matr → Matr)
    (CremStar : C → C) (cup : C → C → C) (deg : C → ℤ),
    rank M = r + 1 →
    rank U = n + 1 →
    (∀ s : Set (Fin (n + 1)), IsFlat U s) →
    (∀ (j : ℕ) (N : Matr), rank (Trunc j N) = min (rank N) (j + 1)) →
    χ = ∑ F ∈ L, (mob F : Polynomial ℤ) * Polynomial.X ^ (r + 1 - flatRank F) →
    (Polynomial.X - 1) * reduced = χ →
    reduced = ∑ i ∈ Finset.range (r + 1), (-1 : Polynomial ℤ) ^ i * (μ i : Polynomial ℤ) * Polynomial.X ^ (r - i) →
    k ≤ r →
    μ k = deg (cup (Δ (Trunc (n - k) U)) (CremStar (Δ (Trunc k M))))

end Audit.A2862s3
