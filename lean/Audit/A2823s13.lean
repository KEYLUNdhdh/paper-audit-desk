import Mathlib

set_option autoImplicit false

namespace Audit.A2823s13

def qBinom (q s t : ℕ) : ℚ :=
  if t > s then 0
  else if t = 0 then 1
  else ∏ i ∈ Finset.range t, ((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1)

noncomputable def rankDist (k m : ℕ) (K : Type) [Field K]
    (C : Submodule K (Matrix (Fin k) (Fin m) K)) (i : ℕ) : ℕ :=
  Nat.card { M // M ∈ C ∧ Matrix.rank M = i }

noncomputable def dualRankDist (k m : ℕ) (K : Type) [Field K]
    (C : Submodule K (Matrix (Fin k) (Fin m) K)) (i : ℕ) : ℕ :=
  Nat.card { N // (∀ M : Matrix (Fin k) (Fin m) K, M ∈ C →
      Matrix.trace (M * Matrix.transpose N) = 0) ∧ Matrix.rank N = i }

def aCoef (q k m cardC : ℕ) (A : ℕ → ℕ) (ν : ℕ) : ℚ :=
  (q : ℚ) ^ (m * ν) / (cardC : ℚ) *
    ∑ i ∈ Finset.range (k - ν + 1), (A i : ℚ) * qBinom q (k - i) ν

def claim_1 : Prop :=
  ∀ (q k m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    q = Fintype.card K →
    (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e) →
    0 < k → 0 < m →
    ∀ C : Submodule K (Matrix (Fin k) (Fin m) K),
      dualRankDist k m K C 0 = 1 ∧
      (∀ ν : ℕ, 1 ≤ ν → ν ≤ k →
        (dualRankDist k m K C ν : ℚ) =
          aCoef q k m (Nat.card ↥C) (rankDist k m K C) ν -
            ∑ j ∈ Finset.range ν,
              (dualRankDist k m K C j : ℚ) * qBinom q (k - j) (ν - j)) ∧
      (∀ ν : ℕ, k < ν → dualRankDist k m K C ν = 0)

end Audit.A2823s13
