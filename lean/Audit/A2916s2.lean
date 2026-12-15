import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s2

structure Hyp (n k : ℕ) where
  edges : Finset (Finset (Fin n))
  uniform : ∀ e ∈ edges, e.card = k
  nontriv : edges.Nonempty

def deg {n k : ℕ} (G : Hyp n k) (i : Fin n) : ℕ :=
  (G.edges.filter (fun e => i ∈ e)).card

def maxDeg {n k : ℕ} (G : Hyp n k) : ℕ :=
  Finset.univ.sup (deg G)

def lapAct {n k : ℕ} (G : Hyp n k) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (deg G i : ℝ) * x i ^ (k - 1)
    - ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def isHL {n k : ℕ} (G : Hyp n k) (l : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, l * x i ^ (k - 1) = lapAct G x i

noncomputable def lamL {n k : ℕ} (G : Hyp n k) : ℝ :=
  sSup {l : ℝ | isHL G l}

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → ∀ G : Hyp n k,
    0 < maxDeg G → (maxDeg G : ℝ) ≤ lamL G

end Audit.A2916s2
