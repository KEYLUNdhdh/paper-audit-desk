import Mathlib

set_option autoImplicit false

namespace Audit.A2887s2

def innerFun {ι : Type _} [Fintype ι] (x y : ι → ℂ) : ℂ :=
  ∑ i : ι, (starRingEnd ℂ) (x i) * y i
def basisVec {ι : Type _} [DecidableEq ι] (a : ι) : ι → ℂ :=
  fun i => if i = a then 1 else 0
def tensorOp {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (x : (Fin n → Fin d) → ℂ) : (Fin n → Fin d) → ℂ :=
  fun a => ∑ b : Fin n → Fin d, (∏ k : Fin n, U (a k) (b k)) * x b
def claim_1 : Prop :=
  ∀ (d n : ℕ) (lam : ℕ → ℕ) (l : ℕ → ℕ)
    (ta tb : ∀ c : ℕ, Fin (l c) → Fin d)
    (U : Matrix (Fin d) (Fin d) ℂ),
    (∀ a b : Fin n → Fin d,
      ∀ (q : ((Fin n → Fin d) → ℂ) →ₗ[ℂ] ((Fin n → Fin d) → ℂ)),
        innerFun (basisVec a) (q (tensorOp U (basisVec b))) =
          ∏ c ∈ Finset.Icc 1 (lam 1),
            Matrix.det (Matrix.of fun i j => U (ta c i) (tb c j)))

end Audit.A2887s2
