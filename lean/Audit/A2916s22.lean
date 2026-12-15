import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s22

structure Hyp (n k : ℕ) where
  edges : Finset (Finset (Fin n))
  uniform : ∀ e ∈ edges, e.card = k
  nontriv : edges.Nonempty

def deg {n k : ℕ} (G : Hyp n k) (i : Fin n) : ℕ :=
  (G.edges.filter (fun e => i ∈ e)).card

def lapAct {n k : ℕ} (G : Hyp n k) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (deg G i : ℝ) * x i ^ (k - 1)
    - ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def isHL {n k : ℕ} (G : Hyp n k) (l : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, l * x i ^ (k - 1) = lapAct G x i

def pathValid (k d t j : ℕ) : Prop :=
  (t = 0 ∧ j < k) ∨ (0 < t ∧ t < d ∧ 0 < j ∧ j < k)

def pathEdge {n : ℕ} (v : ℕ → ℕ → Fin n) (k t : ℕ) : Finset (Fin n) :=
  if t = 0 then (Finset.range k).image (v 0)
  else insert (v (t - 1) (k - 1)) ((Finset.Ico 1 k).image (v t))

def IsHyperpath (n k d : ℕ) (G : Hyp n k) : Prop :=
  ∃ v : ℕ → ℕ → Fin n,
    (∀ t j t' j', pathValid k d t j → pathValid k d t' j' →
      v t j = v t' j' → t = t' ∧ j = j') ∧
    (∀ i : Fin n, ∃ t j, pathValid k d t j ∧ v t j = i) ∧
    G.edges = (Finset.range d).image (pathEdge v k)

def claim_1 : Prop :=
  ∀ (n k s : ℕ), 3 ≤ k → k ≤ n → 3 ≤ s → ∀ G : Hyp n k,
    IsHyperpath n k s G → isHL G 1

end Audit.A2916s22
