import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s2

noncomputable def normInf {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨆ i, |x i|

noncomputable def normMatInf {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  ⨆ i, ⨆ j, |C i j|

noncomputable def klVec {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def rowMarg {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X i j

noncomputable def colMarg {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, X i j

noncomputable def innerMat {n : ℕ} (C X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * X i j

noncomputable def fUOT {n : ℕ} (C X : Fin n → Fin n → ℝ) (τ : ℝ) (a b : Fin n → ℝ) : ℝ :=
  innerMat C X + τ * klVec (rowMarg X) a + τ * klVec (colMarg X) b

noncomputable def epsApprox {n : ℕ} (C X Xhat : Fin n → Fin n → ℝ) (τ ε : ℝ) (a b : Fin n → ℝ) : Prop :=
  innerMat C X + τ * klVec (rowMarg X) a + τ * klVec (colMarg X) b ≤
    innerMat C Xhat + τ * klVec (rowMarg Xhat) a + klVec (colMarg Xhat) b + ε

noncomputable def rVal {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (η : ℝ) : ℝ :=
  max (normInf (fun i => Real.log (a i))) (normInf (fun i => Real.log (b i))) +
    max (Real.log n) ((1 / η) * normMatInf C - Real.log n)

noncomputable def sVal (α β : ℝ) (n : ℕ) : ℝ :=
  (1 / 2) * (α + β) + 1 / 2 + 1 / (4 * Real.log n)

noncomputable def tVal (α β : ℝ) (n : ℕ) : ℝ :=
  ((α + β) / 2) * (Real.log ((α + β) / 2) + 2 * Real.log n - 1) +
    Real.log n + 5 / 2

noncomputable def uVal (ε τ α β : ℝ) (n : ℕ) : ℝ :=
  max (max (sVal α β n + tVal α β n) (2 * ε))
    (max (4 * ε * Real.log n / τ) (4 * ε * (α + β) * Real.log n / τ))

noncomputable def bMat {n : ℕ} (C : Fin n → Fin n → ℝ) (η : ℝ) (u v : Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => Real.exp ((u i + v j - C i j) / η)

noncomputable def sinkIter {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (η τ : ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (fun _ => 0, fun _ => 0)
  | k + 1 =>
    let u := (sinkIter a b C η τ k).1
    let v := (sinkIter a b C η τ k).2
    let ak := rowMarg (bMat C η u v)
    let bk := colMarg (bMat C η u v)
    if Even k then
      (fun i => (u i / η + Real.log (a i) - Real.log (ak i)) * (η * τ / (η + τ)), v)
    else
      (u, fun j => (v j / η + Real.log (b j) - Real.log (bk j)) * (η * τ / (η + τ)))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ ε η : ℝ) (Xhat : Fin n → Fin n → ℝ) (k : ℕ),
    (∀ i, 0 < a i) →
    (∀ i, 0 < b i) →
    (∀ i j, 0 ≤ C i j) →
    0 < τ →
    0 < ∑ i, a i →
    0 < ∑ i, b i →
    0 < ε →
    0 < η →
    η = ε / uVal ε τ (∑ i, a i) (∑ i, b i) n →
    (∀ i j, 0 ≤ Xhat i j) →
    (∀ Y : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ Y i j) →
      fUOT C Xhat τ a b ≤ fUOT C Y τ a b) →
    (k : ℝ) ≥ 1 + (τ * uVal ε τ (∑ i, a i) (∑ i, b i) n / ε + 1) *
      (Real.log (8 * η * rVal a b C η) + Real.log (τ * (τ + 1)) +
        3 * Real.log (uVal ε τ (∑ i, a i) (∑ i, b i) n / ε)) →
    epsApprox C
      (bMat C η (sinkIter a b C η τ k).1 (sinkIter a b C η τ k).2)
      Xhat τ ε a b

end Audit.A2710s2
