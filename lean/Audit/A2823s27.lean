import Mathlib

set_option autoImplicit false

namespace Audit.A2823s27

def gaussBinom (q s t : ℕ) : ℚ :=
  if t ≤ s then ∏ i ∈ Finset.range t, ((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1) else 0

def binomTwo (d : ℤ) : ℤ :=
  d * (d - 1) / 2

noncomputable def rankDist {K : Type} [Field K] {k m : ℕ} (C : Submodule K (Matrix (Fin k) (Fin m) K)) (i : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin k) (Fin m) K // M ∈ C ∧ M.rank = i}

noncomputable def dualRankDist {K : Type} [Field K] {k m : ℕ} (C : Submodule K (Matrix (Fin k) (Fin m) K)) (j : ℕ) : ℕ :=
  Nat.card {N : Matrix (Fin k) (Fin m) K // (∀ M : Matrix (Fin k) (Fin m) K, M ∈ C → Matrix.trace (M * N.transpose) = 0) ∧ N.rank = j}

noncomputable def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (q k m : ℕ),
    q = Fintype.card K →
    IsPrimePow q →
    0 < k →
    0 < m →
    ∀ (C : Submodule K (Matrix (Fin k) (Fin m) K)) (j : ℕ),
      j ≤ k →
      (dualRankDist C j : ℚ) =
        (1 : ℚ) / (Nat.card C : ℚ) *
          ∑ i ∈ Finset.range (k + 1),
            (rankDist C i : ℚ) *
              ∑ s ∈ Finset.range (k + 1),
                (-1 : ℚ) ^ ((j : ℤ) - (s : ℤ)) *
                  (q : ℚ) ^ ((m : ℤ) * (s : ℤ) + binomTwo ((j : ℤ) - (s : ℤ))) *
                    gaussBinom q (k - s) (k - j) *
                      gaussBinom q (k - i) s

end Audit.A2823s27
