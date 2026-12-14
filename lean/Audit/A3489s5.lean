import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s5

abbrev FreeP (N m i : ℕ) : Prop := m < i ∧ i ≤ N - m
def Fhat (N m k : ℕ) : ℕ := if k ≥ N - m then 0 else if N / 2 ≤ k ∧ k < N - m then 2 * (N - m - k) else N - 2 * m
def OccCount (N m k : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun i => FreeP N m i ∧ ((1 ≤ i ∧ i ≤ N - k) ∨ (k + 1 ≤ i ∧ i ≤ N)))).card
def claim_1 : Prop := ∀ N m k : ℕ, 1 ≤ k → k < N → Fhat N m k = OccCount N m k ∧ ((k ≥ N - m → Fhat N m k = 0) ∧ ((N / 2 ≤ k ∧ k < N - m) → Fhat N m k = 2 * (N - m - k)) ∧ ((¬(k ≥ N - m) ∧ ¬(N / 2 ≤ k ∧ k < N - m)) → Fhat N m k = N - 2 * m))

end Audit.A3489s5
