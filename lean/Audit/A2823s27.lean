import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s27

noncomputable def qBin (q : ℕ) (s t : ℤ) : ℚ :=
  if s < 0 ∨ t < 0 ∨ s < t then 0
  else if t = 0 then 1
  else ∏ i ∈ Finset.Icc (1 : ℤ) t, (((q : ℚ) ^ ((s - i + 1).toNat) - 1) / ((q : ℚ) ^ (i.toNat) - 1))

noncomputable def binomTwo (r : ℤ) : ℕ :=
  (r * (r - 1) / 2).toNat

noncomputable def rankDist {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) : ℕ :=
  Nat.card {x // x ∈ C ∧ Matrix.rank x = i}

noncomputable def dualRankDist {F : Type} [Field F] [Fintype F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (j : ℕ) : ℕ :=
  Nat.card {x // (∀ M ∈ C, Matrix.trace (M * Matrix.transpose x) = 0) ∧ Matrix.rank x = j}

def claim_1 : Prop :=
  ∀ (q k m : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q →
    IsPrimePow q →
    0 < k →
    0 < m →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      ∀ j : ℕ, j ≤ k →
        ((dualRankDist C j : ℕ) : ℚ) =
          1 / ((Nat.card C : ℕ) : ℚ) *
            ∑ i ∈ Finset.range (k + 1),
              ∑ s ∈ Finset.range (k + 1),
                ((rankDist C i : ℕ) : ℚ) *
                  ((-1 : ℚ) ^ ((j : ℤ) - (s : ℤ)) *
                    (q : ℚ) ^ (m * s + binomTwo ((j : ℤ) - (s : ℤ))) *
                    qBin q ((k : ℤ) - (s : ℤ)) ((k : ℤ) - (j : ℤ)) *
                    qBin q ((k : ℤ) - (i : ℤ)) (s : ℤ))

end Audit.A2823s27
