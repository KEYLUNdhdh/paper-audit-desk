import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s3

structure Hyp (n k : ℕ) where
  edges : Finset (Finset (Fin n))
  uniform : ∀ e ∈ edges, e.card = k
  nontriv : edges.Nonempty

def deg {n k : ℕ} (G : Hyp n k) (i : Fin n) : ℕ :=
  (G.edges.filter (fun e => i ∈ e)).card

def lapAct {n k : ℕ} (G : Hyp n k) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (deg G i : ℝ) * x i ^ (k - 1)
    - ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def IsCored {n k : ℕ} (G : Hyp n k) : Prop :=
  ∀ e ∈ G.edges, ∃ i ∈ e, deg G i = 1

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → ∀ G : Hyp n k, IsCored G →
    ∀ (x : Fin n → ℝ) (l : ℝ), x ≠ 0 → 1 ≤ l →
      (∀ i : Fin n, l * x i ^ (k - 1) = lapAct G x i) →
      (Even k → ∀ e ∈ G.edges, ∏ s ∈ e, x s ≤ 0) ∧
      (Odd k → ∀ e ∈ G.edges, ∀ i ∈ e, deg G i = 1 → ∏ s ∈ e.erase i, x s ≤ 0)

end Audit.A2916s3
