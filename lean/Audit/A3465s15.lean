import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s15

def Is2Connected {β : Type*} (G : SimpleGraph β) : Prop :=
  ∀ v x y : β, x ≠ v → y ≠ v → ∃ p : G.Walk x y, v ∉ p.support

def BlueCycleIn {β : Type*} (B : SimpleGraph β) (V2 : Finset β) (m : ℕ) : Prop :=
  ∃ x : β, ∃ p : B.Walk x x, p.IsCycle ∧ p.length = m ∧ ∀ y ∈ p.support, y ∈ V2

def claim_1 : Prop :=
  ∀ {β : Type*} (B : SimpleGraph β) (V1 V2 : Finset β) (n m : ℕ) (δ : ℝ),
    1000 ≤ n →
    502 ≤ n →
    n + 2 ≤ m →
    2 * m ≤ 3 * n + 1 →
    n ≤ V1.card →
    V1.card < m →
    3 * (n : ℤ) - (m : ℤ) ≤ (V2.card : ℤ) →
    V2.card < 2 * n →
    (n : ℝ) - 1 ≤ δ →
    (2 * (n : ℝ) - 1) / 4 + 250 ≤ δ →
    (V2.card : ℝ) / 4 + 250 ≤ δ →
    Is2Connected (B.induce (↑V2)) →
    BlueCycleIn B V2 m

end Audit.A3465s15
