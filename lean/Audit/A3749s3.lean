import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s3

def linearSurjectionFrom (q : ℕ) (S : Set (ZMod q)) (k : ℕ) : Prop :=
  ∃ ξ : Fin k → ZMod q,
    ∀ y : ZMod q, ∃ b : Fin k → S,
      Finset.sum Finset.univ (fun i => (b i).val * ξ i) = y

def tildeB (q : ℕ) (B : Set (ZMod q)) : Set (ZMod q) :=
  {x | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, ∃ b₅ ∈ B, ∃ b₆ ∈ B,
    x = b₁ * (b₂ - b₃) + b₄ * (b₅ - b₆)}

def claim_1 : Prop :=
  ∀ (q : ℕ), q.Prime →
    ∀ (B : Set (ZMod q)), B.Nonempty →
      ∀ (k : ℕ), 1 < k →
        linearSurjectionFrom q B k →
        linearSurjectionFrom q (tildeB q B) (k - 1)

end Audit.A3749s3
