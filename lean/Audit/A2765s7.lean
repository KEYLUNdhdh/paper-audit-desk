import Mathlib

set_option autoImplicit false

namespace Audit.A2765s7

structure GraphOn (n : ℕ) where
  edges : Finset (Fin n × Fin n)
  symmetric : ∀ {u v : Fin n}, (u, v) ∈ edges ↔ (v, u) ∈ edges
  loopless : ∀ {u : Fin n}, (u, u) ∉ edges
  m : ℕ
  edgeCount : edges.card = m
  cliqueNumber : ℕ
  positiveCliqueNumber : 0 < cliqueNumber
  smallestEigenvalue : ℝ
  positiveOrder : 0 < n

def claim_1 : Prop :=
  ∀ (n : ℕ) (m : ℕ) (omega : ℕ) (G : GraphOn n),
    G.m = m ∧ G.cliqueNumber = omega →
      G.smallestEigenvalue <
        -(2 / omega : ℝ) *
          ((2 * (m : ℝ)) / (n : ℝ) ^ 2) ^ omega * (n : ℝ)

end Audit.A2765s7
