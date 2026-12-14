import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1746s2

noncomputable def degOf {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => G.Adj i j)).card

noncomputable def somborMat {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then
    Real.sqrt ((degOf G i : ℝ) ^ 2 + (degOf G j : ℝ) ^ 2) else 0

noncomputable def edgeSetOf {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => G.Adj p.1 p.2 ∧ p.1 < p.2)

noncomputable def soValueEdge {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n × Fin n) : ℝ :=
  (degOf G p.1 : ℝ) ^ 2 + (degOf G p.2 : ℝ) ^ 2

noncomputable def matchingsOf {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n × Fin n)) := by
  classical
  exact ((edgeSetOf G).powersetCard k).filter
    (fun M => ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

noncomputable def bValue {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  ∑ M ∈ matchingsOf G k, ∏ p ∈ M, soValueEdge G p

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ c : Fin n → Bool, ∀ i j, G.Adj i j → c i ≠ c j) →
    bValue G 0 = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n / 2 → bValue G k =
      ∑ M ∈ matchingsOf G k, ∏ p ∈ M, soValueEdge G p) ∧
    (∀ x : ℝ,
      Matrix.det (x • (1 : Matrix (Fin n) (Fin n) ℝ) - somborMat G) =
        ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℝ) ^ k * bValue G k * x ^ (n - 2 * k))

end Audit.A1746s2
