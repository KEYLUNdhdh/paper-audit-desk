import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2789s1

def claim_1 : Prop :=
  ∀ (α : ℕ → ENNReal),
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → α (p + q) ≤ α p + α q) →
  let S := {m : ℕ | 1 ≤ m ∧ α m < ⊤}
  S.Nonempty →
  (∀ p q : ℕ, p ∈ S → q ∈ S → p + q ∈ S) ∧
  Filter.Tendsto (fun m : {n : ℕ // n ∈ S} => α m.val / (m.val : ENNReal))
    Filter.atTop
    (nhds (⨅ m : {n : ℕ // 1 ≤ n}, α m.val / (m.val : ENNReal)))

end Audit.A2789s1
