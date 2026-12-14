import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s11

def Divisor (V : Type) := V → ℤ
def IsQReduced {V : Type} (outdeg : Set V → V → ℤ) (q : V) (D : Divisor V) : Prop :=
  (∀ v : V, v ≠ q → 0 ≤ D v) ∧ ∀ A : Set V, A.Nonempty → (∀ v : V, v ∈ A → v ≠ q) → ∃ v : V, v ∈ A ∧ D v < outdeg A v
def InAbsQ {V : Type} (Laplacian : Divisor V → Divisor V) (q : V) (D E : Divisor V) : Prop :=
  (∀ v : V, v ≠ q → 0 ≤ E v) ∧ ∃ f : Divisor V, ∀ v : V, E v - D v = Laplacian f v
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (outdeg : Set V → V → ℤ)
    (Laplacian : Divisor V → Divisor V)
    (b : Divisor V → ℚ)
    (q : V) (D : Divisor V),
    IsQReduced outdeg q D ↔
      InAbsQ Laplacian q D D ∧ ∀ D' : Divisor V, InAbsQ Laplacian q D D' → D' ≠ D → b D < b D'

end Audit.A3560s11
