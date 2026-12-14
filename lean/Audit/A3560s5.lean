import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s5

structure Graph where
  V : Type
  adj : V → V → ℕ

def laplacianAt (G : Graph) [Fintype G.V] (v : G.V) (f : G.V → ℤ) : ℤ :=
  Finset.sum Finset.univ (fun w => (G.adj v w : ℤ) * (f v - f w))

def chi (G : Graph) [DecidableEq G.V] (A : Finset G.V) (v : G.V) : ℤ :=
  if v ∈ A then 1 else 0

def claim_1 : Prop :=
  ∀ (G : Graph) [Fintype G.V] [DecidableEq G.V]
    (hNoLoops : ∀ v : G.V, G.adj v v = 0)
    (hSym : ∀ v w : G.V, G.adj v w = G.adj w v)
    (q : G.V)
    (b_q : G.V → (G.V → ℤ) → ℚ),
  (∀ (D f : G.V → ℤ) (E : G.V → ℤ),
    (∀ v : G.V, E v = D v + laplacianAt G v f) →
    b_q q E = b_q q D + Finset.sum Finset.univ (fun v => (f v - f q : ℚ))) ∧
  (∀ (D : G.V → ℤ) (A : Finset G.V),
    (∀ v ∈ A, v ≠ q) →
    let E : G.V → ℤ := fun v => D v - laplacianAt G v (chi G A)
    b_q q E = b_q q D - (A.card : ℚ))

end Audit.A3560s5
