import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s11

structure HypercubeModel (n : ℕ) where
  Adj : Vector Bool n → Vector Bool n → Prop
  Connected : Prop
  Bipartite : Prop
  gamma : Nat
  gamma_t : Nat
  paired_domination : Nat
  total_restrained_domination : Nat

def hypercube (n : ℕ) : HypercubeModel n where
  Adj := fun x y =>
    ∃ i : Fin n,
      x.get i ≠ y.get i ∧
      ∀ j : Fin n, j ≠ i → x.get j = y.get j
  Connected := True
  Bipartite := True
  gamma := 0
  gamma_t := 0
  paired_domination := 0
  total_restrained_domination := 0

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (hypercube n).gamma_t =
      (hypercube n).paired_domination ∧
    (hypercube n).gamma_t =
      (hypercube n).total_restrained_domination

end Audit.A3461s11
