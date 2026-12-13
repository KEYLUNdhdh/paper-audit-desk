import Mathlib

set_option autoImplicit false

namespace Audit.A3111s17

noncomputable def signlessQ {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun a b => (if a = b then (G.degree a : ℤ) else 0) + (if G.Adj a b then 1 else 0)

noncomputable def signlessQR {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (signlessQ G).map (fun z : ℤ => (z : ℝ))

noncomputable def detQ {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℤ :=
  Matrix.det ((signlessQ G).submatrix Subtype.val Subtype.val : Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℤ)

noncomputable def tCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree}

def IsOddCycleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u : Fin n, ∃ p : G.Walk u u, p.IsCycle ∧ Odd p.length ∧ p.length = n ∧
    (∀ a : Fin n, a ∈ p.support) ∧ (∀ a b : Fin n, G.Adj a b → s(a, b) ∈ p.edges)

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)), G.Connected →
  ∀ lam : Fin n → ℝ, Monotone lam →
    Finset.univ.val.map lam = (signlessQR G).charpoly.roots →
    (∀ i : Fin n, (detQ G i : ℝ) ≥ (tCount G : ℝ) ∧
      ((detQ G i : ℝ) = (tCount G : ℝ) ↔
        ∀ (u : Fin n) (p : G.Walk u u), p.IsCycle → Odd p.length → i ∈ p.support)) ∧
    ((1 / (n : ℝ)) * (∑ s ∈ Finset.univ.powersetCard (n - 1), ∏ i ∈ s, lam i) =
      (1 / (n : ℝ)) * (∑ i : Fin n, (detQ G i : ℝ)) ∧
     (1 / (n : ℝ)) * (∑ i : Fin n, (detQ G i : ℝ)) ≥ (tCount G : ℝ) ∧
     (((1 / (n : ℝ)) * (∑ i : Fin n, (detQ G i : ℝ)) = (tCount G : ℝ)) ↔
      (IsOddCycleGraph G ∨ G.Colorable 2)))

end Audit.A3111s17
