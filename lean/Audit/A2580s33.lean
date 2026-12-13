import Mathlib

set_option autoImplicit false

namespace Audit.A2580s33

def weightedLeftDegree {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
  ∑ j, A i j j

def weightedRightDegree {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : ℝ :=
  ∑ i, A i j j

def graphRegular {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i i', weightedLeftDegree A i = weightedLeftDegree A i') ∧
    (∀ j j', weightedRightDegree A j = weightedRightDegree A j')

def weightCoeff {d : ℕ} (W : Fin d → Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = k),
    ∑ φ ∈ Finset.univ.filter (fun φ : Fin d → Fin d => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → φ i ≠ φ j),
      ∏ i ∈ S, W i (φ i)

noncomputable def polyOfWeights {d : ℕ} (W : Fin d → Fin d → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C ((-1 : ℝ) ^ k * weightCoeff W k) * Polynomial.X ^ (d - k)

noncomputable def mixedCharPolyDiag {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℝ) : Polynomial ℝ :=
  polyOfWeights (fun i j => A i j j)

noncomputable def matchingPoly {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℝ) : Polynomial ℝ :=
  polyOfWeights (fun i j => A i j j)

noncomputable def ourBound (ε : ℝ) : ℝ :=
  (1 + Real.sqrt ε) ^ 2

noncomputable def heilmannLiebBound (ε : ℝ) : ℝ :=
  (Real.sqrt ε + Real.sqrt (1 - ε)) ^ 2

def agreesToFirstOrder : Prop :=
  Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
    (fun ε : ℝ => ourBound ε - heilmannLiebBound ε)
    (fun ε : ℝ => Real.sqrt ε)

def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (ε : ℝ) (A : Fin d → Matrix (Fin d) (Fin d) ℝ),
    (∀ i a b, a ≠ b → A i a b = 0) →
    (∀ i, (A i).PosSemidef) →
    (∀ i j, 0 ≤ A i j j) →
    (∑ i, A i = 1) →
    (∀ i, Matrix.trace (A i) = ε) →
    graphRegular A ∧
      mixedCharPolyDiag A = matchingPoly A ∧
      (∀ x : ℝ, (mixedCharPolyDiag A).eval x = 0 → x ≤ ourBound ε) ∧
      agreesToFirstOrder

end Audit.A2580s33
