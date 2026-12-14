import Mathlib

set_option autoImplicit false

namespace Audit.A3322s14

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (v : V)
    (e : {p : V × V // G.Adj p.1 p.2}) : ℕ :=
  min (G.dist v e.1.1) (G.dist v e.1.2)

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : {p : V × V // G.Adj p.1 p.2}, e₁ ≠ e₂ →
    ∃ s ∈ S, edgeDist G s e₁ ≠ edgeDist G s e₂

noncomputable def edim {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

def IsConstructedGraphForCorollary {V : Type} [DecidableEq V] [Fintype V]
    (m n : ℕ) (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  ∃ Vi Vj : ℕ → Finset V,
    (∀ i, i < n → (Vi i).card = 6) ∧
    (∀ j, j < m → (Vj j).card = 10) ∧
    (∀ i₁ i₂, i₁ < n → i₂ < n → i₁ ≠ i₂ → Disjoint (Vi i₁) (Vi i₂)) ∧
    (∀ j₁ j₂, j₁ < m → j₂ < m → j₁ ≠ j₂ → Disjoint (Vj j₁) (Vj j₂)) ∧
    (∀ i j, i < n → j < m → Disjoint (Vi i) (Vj j)) ∧
    ((Finset.range n).biUnion Vi ∪ (Finset.range m).biUnion Vj = Finset.univ) ∧
    ∃ A B C : ℕ → Finset V,
      (∀ i, i < n → A i ⊆ Vi i ∧ (A i).card = 4 ∧
        ∀ S : Finset V, IsEdgeMetricGenerator G S → ∃ x ∈ S, x ∈ A i) ∧
      (∀ j, j < m → B j ⊆ Vj j ∧ (B j).card = 2 ∧
        ∀ S : Finset V, IsEdgeMetricGenerator G S → ∃ x ∈ S, x ∈ B j) ∧
      (∀ j, j < m → C j ⊆ Vj j ∧ (C j).card = 2 ∧
        ∀ S : Finset V, IsEdgeMetricGenerator G S → ∃ x ∈ S, x ∈ C j) ∧
      (∀ j, j < m → Disjoint (B j) (C j))

def claim_1 : Prop :=
  ∀ (m n r : ℕ), r = 2 * m + n →
    ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      IsConstructedGraphForCorollary m n G → r ≤ edim G

end Audit.A3322s14
