import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s12

noncomputable def mySign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

noncomputable def muOf (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X i j * b j

noncomputable def sse (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (b : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - muOf n m X b i) ^ 2

noncomputable def absNorm (m : ℕ) (b : Fin m → ℝ) : ℝ :=
  ∑ j, |b j|

noncomputable def currCorr (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (b : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, X i j * (y i - muOf n m X b i)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (beta : Fin m → ℝ) (t Chat : ℝ),
    (∑ i, y i = 0) →
    (∀ j, ∑ i, X i j = 0) →
    (∀ j, ∑ i, (X i j) ^ 2 = 1) →
    LinearIndependent ℝ (fun j i => X i j) →
    absNorm m beta ≤ t →
    (∀ b : Fin m → ℝ, absNorm m b ≤ t → sse n m X y beta ≤ sse n m X y b) →
    (∀ j, |currCorr n m X y beta j| ≤ Chat) →
    (∃ j, |currCorr n m X y beta j| = Chat) →
    ∀ j, beta j ≠ 0 →
      currCorr n m X y beta j = Chat * mySign (beta j) ∧
      mySign (beta j) = mySign (currCorr n m X y beta j)

end Audit.A3651s12
