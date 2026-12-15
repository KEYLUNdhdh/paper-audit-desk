import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s3

def TripleMatrices (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ×
    Matrix (Fin n) (Fin n) ℂ

def firstMatrix {n : ℕ} (B : TripleMatrices n) : Matrix (Fin n) (Fin n) ℂ :=
  B.1

def secondMatrix {n : ℕ} (B : TripleMatrices n) : Matrix (Fin n) (Fin n) ℂ :=
  B.2.1

def thirdMatrix {n : ℕ} (B : TripleMatrices n) : Matrix (Fin n) (Fin n) ℂ :=
  B.2.2

def traceMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ i, A i i

def traceTriple
    (n : ℕ)
    (B₁ B₂ B₃ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  traceMatrix n (B₃ * (B₁ * B₂ - B₂ * B₁))

def criticalLocus (n : ℕ) : Set (TripleMatrices n) :=
  {B |
    ∀ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℂ,
      traceMatrix n
          (X₃ * (firstMatrix B * secondMatrix B - secondMatrix B * firstMatrix B) +
            thirdMatrix B * (X₁ * secondMatrix B - secondMatrix B * X₁) +
            thirdMatrix B * (firstMatrix B * X₂ - X₂ * firstMatrix B)) = 0}

def claim_1 : Prop :=
  ∀ n : ℕ,
    criticalLocus n =
      {B : TripleMatrices n |
        firstMatrix B * secondMatrix B = secondMatrix B * firstMatrix B ∧
          secondMatrix B * thirdMatrix B = thirdMatrix B * secondMatrix B ∧
          firstMatrix B * thirdMatrix B = thirdMatrix B * firstMatrix B}

end Audit.A3065s3
