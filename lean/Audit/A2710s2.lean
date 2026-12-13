import Mathlib

set_option autoImplicit false

namespace Audit.A2710s2

noncomputable def klDiv {n : Nat} (x y : Fin n → Real) : Real :=
  ∑ i, (x i * Real.log (x i / y i) - x i + y i)

def rowSums {n : Nat} (X : Fin n → Fin n → Real) : Fin n → Real :=
  fun i => ∑ j, X i j

def colSums {n : Nat} (X : Fin n → Fin n → Real) : Fin n → Real :=
  fun j => ∑ i, X i j

def innerCT {n : Nat} (C X : Fin n → Fin n → Real) : Real :=
  ∑ i, ∑ j, C i j * X i j

noncomputable def fObj {n : Nat} (C X : Fin n → Fin n → Real) (a b : Fin n → Real) (tau : Real) : Real :=
  innerCT C X + tau * klDiv (rowSums X) a + tau * klDiv (colSums X) b

noncomputable def approxPrinted {n : Nat} (C X Xhat : Fin n → Fin n → Real) (a b : Fin n → Real) (tau eps : Real) : Prop :=
  innerCT C X + tau * klDiv (rowSums X) a + tau * klDiv (colSums X) b ≤
    innerCT C Xhat + tau * klDiv (rowSums Xhat) a + klDiv (colSums Xhat) b + eps

noncomputable def supNormVec {n : Nat} (v : Fin n → Real) : Real :=
  ⨆ i, |v i|

noncomputable def supNormMat {n : Nat} (C : Fin n → Fin n → Real) : Real :=
  ⨆ i, ⨆ j, |C i j|

noncomputable def rDef {n : Nat} (a b : Fin n → Real) (C : Fin n → Fin n → Real) (eta : Real) : Real :=
  max (supNormVec (fun i => Real.log (a i))) (supNormVec (fun i => Real.log (b i))) +
    max (Real.log (n : Real)) ((1 / eta) * supNormMat C - Real.log (n : Real))

noncomputable def sDef {n : Nat} (alpha beta : Real) : Real :=
  (1 / 2) * (alpha + beta) + 1 / 2 + 1 / (4 * Real.log (n : Real))

noncomputable def tDef {n : Nat} (alpha beta : Real) : Real :=
  ((alpha + beta) / 2) * (Real.log ((alpha + beta) / 2) + 2 * Real.log (n : Real) - 1) +
    Real.log (n : Real) + 5 / 2

noncomputable def uDef {n : Nat} (alpha beta tau eps : Real) : Real :=
  max (max (max (sDef (n := n) alpha beta + tDef (n := n) alpha beta) (2 * eps))
    (4 * eps * Real.log (n : Real) / tau)) (4 * eps * (alpha + beta) * Real.log (n : Real) / tau)

noncomputable def bMat {n : Nat} (C : Fin n → Fin n → Real) (eta : Real) (u v : Fin n → Real) : Fin n → Fin n → Real :=
  fun i j => Real.exp ((u i + v j - C i j) / eta)

noncomputable def sinkhornSeq {n : Nat} (a b : Fin n → Real) (C : Fin n → Fin n → Real) (eta tau : Real)
    (u v : Nat → Fin n → Real) : Prop :=
  (∀ i, u 0 i = 0) ∧ (∀ i, v 0 i = 0) ∧
    ∀ k, (Even k →
      (∀ i, u (k + 1) i =
        (u k i / eta + Real.log (a i) - Real.log (∑ j, bMat C eta (u k) (v k) i j)) *
          (eta * tau / (eta + tau))) ∧ (∀ i, v (k + 1) i = v k i)) ∧
    (Odd k →
      (∀ j, v (k + 1) j =
        (v k j / eta + Real.log (b j) - Real.log (∑ i, bMat C eta (u k) (v k) i j)) *
          (eta * tau / (eta + tau))) ∧ (∀ i, u (k + 1) i = u k i))

noncomputable def claim_1 : Prop :=
  ∀ (n : Nat) (_hn : 2 ≤ n) (a b : Fin n → Real) (C : Fin n → Fin n → Real)
    (tau eps alpha beta : Real),
    0 < alpha → 0 < beta → 0 < tau → 0 < eps →
    alpha = ∑ i, a i → beta = ∑ i, b i →
    (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i j, 0 ≤ C i j) →
    let U : Real := uDef (n := n) alpha beta tau eps;
    let eta : Real := eps / U;
    let R : Real := rDef a b C eta;
    eta = eps / U →
    ∀ (Xhat : Fin n → Fin n → Real),
      (∀ i j, 0 ≤ Xhat i j) →
      (∀ Y : Fin n → Fin n → Real, (∀ i j, 0 ≤ Y i j) →
        fObj C Xhat a b tau ≤ fObj C Y a b tau) →
      ∀ (k : Nat) (u v : Nat → Fin n → Real),
        sinkhornSeq a b C eta tau u v →
        (k : Real) ≥ 1 + (tau * U / eps + 1) *
          (Real.log (8 * eta * R) + Real.log (tau * (tau + 1)) + 3 * Real.log (U / eps)) →
        approxPrinted C (bMat C eta (u k) (v k)) Xhat a b tau eps

end Audit.A2710s2
