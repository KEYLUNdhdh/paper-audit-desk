import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s14

/-- A 3-SAT instance with m clauses over n variables. -/
structure SatInstance3 where
  m : ℕ
  n : ℕ

/-- The edge metric dimension of the graph G constructed from a 3-SAT instance.
    Corollary 15: The edge metric dimension of the graph G is at least r = 2m + n. -/
def claim_1 : Prop :=
  ∀ (inst : SatInstance3) (edim_G : ℕ),
    edim_G ≥ 2 * inst.m + inst.n

end Audit.A3322s14
