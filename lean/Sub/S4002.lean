import Audit.A1983
import Audit.A1983s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4002

open Audit.A1983 Audit.A1983s2
open scoped Classical
open Finset SimpleGraph Matrix

def tailCount (n l : ℕ) : ℕ := if lastSize n l = 0 then l-3 else lastSize n l

theorem node_iff_reach (n l i j : ℕ) :
    trackNode n l i j ↔ reach (l-3) (trackTotal n l) (tailCount n l) i j := by
  unfold trackNode reach tailCount
  split <;> omega

theorem layer_test (n l : ℕ) (ht : 2 ≤ trackTotal n l) (j : ℕ)
    (hj : 1 ≤ j) (hj' : j ≤ l-3) :
    (∀ i k : ℕ, 1 ≤ i → i ≤ trackTotal n l → 1 ≤ k → k ≤ trackTotal n l → i ≠ k →
      trackNode n l i j ∧ trackNode n l k j) ↔
      reach (l-3) (trackTotal n l) (tailCount n l) (trackTotal n l) j := by
  constructor
  · intro h
    exact (node_iff_reach ..).mp (h 1 (trackTotal n l) le_rfl (by omega)
      (by omega) le_rfl (by omega)).2
  · intro h i k hi hi' hk hk' _
    rw [node_iff_reach, node_iff_reach]
    exact ⟨⟨hi, hi', hj, hj', fun _ => h.2.2.2.2 rfl⟩,
      ⟨hk, hk', hj, hj', fun _ => h.2.2.2.2 rfl⟩⟩

theorem at_sixteen :
    Audit.A1983.claim_2 ↔ (∀ i k : ℕ, 1 ≤ i → i ≤ trackTotal 16 7 → 1 ≤ k →
    k ≤ trackTotal 16 7 → i ≠ k → trackNode 16 7 i 3 ∧ trackNode 16 7 k 3) := by
  rw [layer_test 16 7 (by decide) 3 (by decide) (by decide)]
  rfl

theorem solution : Audit.A1983.claim_2 ↔ Audit.A1983s2.claim_1 := by
  constructor
  · intro h
    have h' := at_sixteen.mp h 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num [trackNode, trackTotal, lastSize] at h'
  · intro h
    exact at_sixteen.mpr fun i k hi hi' hk hk' hik => h 16 7 (by decide) (by decide)
      i k 3 hi hi' hk hk' hik (by decide) (by decide)

end Sub.S4002
