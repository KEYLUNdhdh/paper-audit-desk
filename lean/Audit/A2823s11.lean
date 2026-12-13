import Mathlib

set_option autoImplicit false

namespace Audit.A2823s11

noncomputable def qGaussian (q s t : ℕ) : ℚ :=
  if s < t then 0 else ∏ i ∈ Finset.range t, ((q : ℚ) ^ (s - i) - 1) / ((q : ℚ) ^ (i + 1) - 1)

noncomputable def matRank {F : Type*} [Field F] {k m : ℕ} (M : Matrix (Fin k) (Fin m) F) : ℕ :=
  Module.finrank F (LinearMap.range (Matrix.mulVecLin M))

noncomputable def colSpanMat {F : Type*} [Field F] {k m : ℕ} (M : Matrix (Fin k) (Fin m) F) : Submodule F (Fin k → F) :=
  Submodule.span F (Set.range fun j i => M i j)

noncomputable def rankDist {F : Type*} [Field F] {k m : ℕ} (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) : ℕ :=
  Nat.card {M // M ∈ C ∧ matRank M = i}

def claim_1 : Prop :=
  ∀ (q k m : ℕ), IsPrimePow q → 0 < k → 0 < m →
  ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = q →
  ∀ (C : Submodule F (Matrix (Fin k) (Fin m) F)),
  ∀ (s : ℕ), s ≤ k →
    ((∑ U ∈ Finset.univ.filter (fun U : Submodule F (Fin k → F) => Module.finrank F U = s),
      Nat.card {M // M ∈ C ∧ colSpanMat M ≤ U}) : ℚ)
    = ∑ i ∈ Finset.range (k + 1), (rankDist C i : ℚ) * qGaussian q (k - i) (k - s)

end Audit.A2823s11
