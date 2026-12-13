import Mathlib

set_option autoImplicit false

namespace Audit.A3137s1

noncomputable def maxMinorVal {r d : ℕ} {K : Type} [Field K]
    (M : Matrix (Fin r) (Fin d) K) (J : Finset (Fin d)) : K :=
  if h : J.card = r then
    Matrix.det (Matrix.of fun i j => M i (J.orderEmbOfFin h j))
  else
    0

noncomputable def embedMat {a b : ℕ} {Fq Fqm : Type} [Field Fq] [Field Fqm]
    [Algebra Fq Fqm] (A : Matrix (Fin a) (Fin b) Fq) :
    Matrix (Fin a) (Fin b) Fqm :=
  Matrix.of fun i j => algebraMap Fq Fqm (A i j)

noncomputable def claim_1 : Prop :=
  ∀ (q m n k r : ℕ) (Fq Fqm : Type) [Field Fq] [Field Fqm] [Algebra Fq Fqm]
      [Fintype Fq] [Fintype Fqm] [Fact (Nat.Prime q)],
    Fintype.card Fq = q →
    Fintype.card Fqm = q ^ m →
    0 < m →
    k + 1 ≤ n →
    Module.finrank Fq Fqm = m →
    ∀ (α : Fqm),
      LinearIndependent Fq (fun i : Fin m => α ^ i.val) →
      ∀ (Ky : Submodule Fqm (Fin n → Fqm)),
        Module.finrank Fqm Ky = k + 1 →
        ∀ (H : Matrix (Fin (n - k - 1)) (Fin n) Fqm),
          (∀ v : Fin n → Fqm,
            v ∈ Ky ↔ Matrix.vecMul v H.transpose = 0) →
          ∀ (S : Matrix (Fin m) (Fin r) Fq) (C : Matrix (Fin r) (Fin n) Fq),
            Matrix.vecMul (fun i : Fin m => α ^ i.val) (embedMat S) ≠ 0 →
            Matrix.vecMul
                (Matrix.vecMul (fun i : Fin m => α ^ i.val) (embedMat S))
                ((embedMat C) * H.transpose) = 0 →
            ∀ (J : Finset (Fin (n - k - 1))) (hJ : J.card = r),
              maxMinorVal ((embedMat C) * H.transpose) J = 0

end Audit.A3137s1
