import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s15

noncomputable def qConj (p m : ℕ) [Fact p.Prime] (x : GaloisField p (2 * m)) : GaloisField p (2 * m) :=
  x ^ (p ^ m)

noncomputable def conjMat {F : Type*} [Field F] {m n : ℕ} (f : F → F) (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j => f (A i j)

noncomputable def isEigenvalue {F : Type*} [Field F] {k : ℕ} (A : Matrix (Fin k) (Fin k) F) (μ : F) : Prop :=
  ∃ v : Fin k → F, v ≠ 0 ∧ Matrix.mulVec A v = μ • v

noncomputable def rowCode {F ι : Type*} [Field F] {k : ℕ} (G : Fin k → ι → F) : Submodule F (ι → F) :=
  Submodule.span F (Set.range G)

noncomputable def isHermitianLCD {F ι : Type*} [Field F] [Fintype ι] (f : F → F)
    (C : Submodule F (ι → F)) : Prop :=
  ∀ x ∈ C, (∀ c ∈ C, ∑ i, x i * f (c i) = 0) → x = 0

noncomputable def genMat {F : Type*} [Field F] {k l : ℕ} (α : F) (P : Matrix (Fin k) (Fin l) F) :
    Fin k → (Fin k ⊕ Fin l) → F :=
  fun i j => Sum.elim (fun a => if a = i then 1 else 0) (fun b => α * P i b) j

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 0 < m →
    ∀ (n k d : ℕ), k ≤ n →
      ∀ (P : Matrix (Fin k) (Fin (n - k)) (GaloisField p (2 * m)))
        (α : GaloisField p (2 * m)), α ≠ 0 →
          (isHermitianLCD (qConj p m)
              (rowCode (genMat α P)) ↔
            ¬ isEigenvalue
              (P * Matrix.transpose (conjMat (qConj p m) P))
              (-((α * qConj p m α)⁻¹)))

end Audit.A3454s15
