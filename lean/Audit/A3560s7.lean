import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s7

structure Graph where
  V : Type
  adj : V → V → ℕ

def laplacianAt (G : Graph) [Fintype G.V] (v : G.V) (f : G.V → ℤ) : ℤ :=
  Finset.sum Finset.univ (fun w => (G.adj v w : ℤ) * (f v - f w))

def claim_1 : Prop :=
  ∀ (G : Graph) [Fintype G.V] [DecidableEq G.V]
    (hNoLoops : ∀ v : G.V, G.adj v v = 0)
    (hSym : ∀ v w : G.V, G.adj v w = G.adj w v)
    (hConn : ∀ u v : G.V, u ≠ v → ∃ w : G.V, G.adj u w > 0 ∧ G.adj w v > 0)
    (q : G.V)
    (D : G.V → ℤ),
  ∃ E : G.V → ℤ,
    (∃ f : G.V → ℤ, ∀ v : G.V, D v - E v = laplacianAt G v f) ∧
    (∀ v : G.V, v ≠ q → E v ≥ 0)

end Audit.A3560s7
