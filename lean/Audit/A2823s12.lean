import Mathlib

set_option autoImplicit false

namespace Audit.A2823s12

def qBinom (q : ℕ) (s t : ℤ) : ℚ :=
  if s < 0 ∨ t < 0 ∨ t > s then 0
  else if t = 0 then 1
  else ∏ i ∈ Finset.Icc (1 : ℤ) t, (((q : ℚ) ^ (s - i + 1) - 1) / ((q : ℚ) ^ i - 1))
def dualCode {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) :
    Submodule F (Matrix (Fin k) (Fin m) F) where
  carrier := {N | ∀ M ∈ C, Matrix.trace (M * N.transpose) = 0}
  add_mem' := by
    intro a b ha hb M hM
    simp [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, ha M hM, hb M hM]
  zero_mem' := by
    intro M hM
    simp
  smul_mem' := by
    intro c a ha M hM
    simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, ha M hM]
noncomputable def rankDist {F : Type} [Field F] {k m : ℕ}
    (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin k) (Fin m) F //
    M ∈ C ∧ Module.finrank F (LinearMap.range M.mulVecLin) = i}
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k m ν : ℕ),
    0 < k → 0 < m → ν ≤ k →
    ∀ C : Submodule F (Matrix (Fin k) (Fin m) F),
      (∑ i ∈ Finset.range (k - ν + 1),
        (rankDist C i : ℚ) *
          qBinom (Fintype.card F) ((k : ℤ) - (i : ℤ)) (ν : ℤ)) =
      ((Nat.card C : ℚ) / ((Fintype.card F : ℚ) ^ (m * ν))) *
        (∑ j ∈ Finset.range (ν + 1),
          (rankDist (dualCode C) j : ℚ) *
            qBinom (Fintype.card F) ((k : ℤ) - (j : ℤ)) ((ν : ℤ) - (j : ℤ)))

end Audit.A2823s12
