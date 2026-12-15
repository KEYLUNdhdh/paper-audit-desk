import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s8

def famRel (a b c x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ 2 * a) ∨
  (Odd x ∧ y = x + 1 ∧ x ≤ 2 * a) ∨
  (x = 2 * a + 1 ∧ 2 * a + 2 ≤ y ∧ y ≤ 2 * a + 1 + b) ∨
  (c = 0 ∧ x = 0 ∧ y = 2 * a + 1) ∨
  (1 ≤ c ∧ x = 0 ∧ y = 2 * a + b + 2) ∨
  (∃ i, 2 * a + b + 2 ≤ i ∧ i + 1 ≤ 2 * a + b + c + 1 ∧ x = i ∧ y = i + 1) ∨
  (1 ≤ c ∧ x = 2 * a + b + c + 1 ∧ y = 2 * a + 1)

def familyGraph (a b c : ℕ) : SimpleGraph (Fin (2 * a + b + c + 2)) :=
  SimpleGraph.fromRel (fun x y => famRel a b c x.val y.val)

def IsMetricGenerator {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y

def EdgeOf {V : Type} [DecidableEq V] (G : SimpleGraph V) : Type :=
  {s : Finset V // ∃ u w : V, u ≠ w ∧ G.Adj u w ∧ s = {u, w}}

noncomputable def edgeDist {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : V) (e : EdgeOf G) : ℕ :=
  (e.1.image (fun u => G.dist v u)).min'
    (by
      obtain ⟨u, w, -, -, hs⟩ := e.2
      rw [hs]
      exact ⟨G.dist v u, Finset.mem_image.mpr ⟨u, Finset.mem_insert_self u {w}, rfl⟩⟩)

def IsEdgeMetricGenerator {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : EdgeOf G, e₁ ≠ e₂ → ∃ s ∈ S, edgeDist G s e₁ ≠ edgeDist G s e₂

noncomputable def metricDim {V : Type} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G S}

noncomputable def edgeMetricDim {V : Type} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 2 ≤ b → (familyGraph a b c).Connected →
    metricDim (familyGraph a b c) = a + b - 1 ∧
    edgeMetricDim (familyGraph a b c) = 2 * a + b - 2

end Audit.A3322s8
