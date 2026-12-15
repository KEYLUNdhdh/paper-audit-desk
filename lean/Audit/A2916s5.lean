import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s5

structure Hyp (n k : ℕ) where
  edges : Finset (Finset (Fin n))
  uniform : ∀ e ∈ edges, e.card = k
  nontriv : edges.Nonempty

def deg {n k : ℕ} (G : Hyp n k) (i : Fin n) : ℕ :=
  (G.edges.filter (fun e => i ∈ e)).card

def lapAct {n k : ℕ} (G : Hyp n k) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (deg G i : ℝ) * x i ^ (k - 1)
    - ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def qAct {n k : ℕ} (G : Hyp n k) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (deg G i : ℝ) * x i ^ (k - 1)
    + ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ s ∈ e.erase i, x s

def isHL {n k : ℕ} (G : Hyp n k) (l : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, l * x i ^ (k - 1) = lapAct G x i

def isHQ {n k : ℕ} (G : Hyp n k) (l : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i : Fin n, l * x i ^ (k - 1) = qAct G x i

noncomputable def lamL {n k : ℕ} (G : Hyp n k) : ℝ :=
  sSup {l : ℝ | isHL G l}

noncomputable def lamQ {n k : ℕ} (G : Hyp n k) : ℝ :=
  sSup {l : ℝ | isHQ G l}

def IsCored {n k : ℕ} (G : Hyp n k) : Prop :=
  ∀ e ∈ G.edges, ∃ i ∈ e, deg G i = 1

def IsOddBipartite {n k : ℕ} (G : Hyp n k) : Prop :=
  G.edges = ∅ ∨
    ∃ V1 V2 : Finset (Fin n),
      V1 ∪ V2 = Finset.univ ∧ Disjoint V1 V2 ∧ V1.Nonempty ∧ V2.Nonempty ∧
      ∀ e ∈ G.edges, Odd ((e ∩ V1).card)

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ n → Even k → ∀ G : Hyp n k,
    IsCored G → IsOddBipartite G ∧ lamL G = lamQ G

end Audit.A2916s5
