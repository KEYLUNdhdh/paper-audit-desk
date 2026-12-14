import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s3

def Yspace (N : ℕ) : Type := { y : Fin N → ℝ // ∀ i, 0 < y i }
def Tspace (N : ℕ) : Type := { z : Fin N → Fin N → ℝ // ∀ k l, 0 < z k l }
def Op (A B : Type) : Type := (B → ℝ) → (A → ℝ)
def compOp {A B C : Type} (f : Op A B) (g : Op B C) : Op A C := fun h => f (g h)
def claim_1 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
  ∀ (θhat : ℕ → ℝ) (θc : Fin N → ℝ),
  (∀ (m : ℕ) (j : Fin N), 0 < θhat m + θc j) →
  ∀ (w : Yspace N → ℝ), (∀ y, w y ≠ 0) →
  ∀ (Pbarker : Op (Yspace N) (Yspace N))
    (Kbarker : Op (Yspace N) (Tspace N))
    (Piker : Op (Tspace N) (Tspace N)),
    compOp Pbarker Kbarker = compOp Kbarker Piker

end Audit.A3546s3
