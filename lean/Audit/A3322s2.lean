import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s2

noncomputable def distEdge {V : Type*} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  sInf {k | ∃ a b : V, e = s(a, b) ∧ k = min (G.dist v a) (G.dist v b)}

noncomputable def dimG {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y}

noncomputable def edimG {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ ∀ e1 e2 : Sym2 V, e1 ∈ G.edgeSet → e2 ∈ G.edgeSet → e1 ≠ e2 → ∃ s ∈ S, distEdge G s e1 ≠ distEdge G s e2}

def KRt (r t : ℕ) : SimpleGraph (Fin r ⊕ Fin t) where
  Adj a b := (∃ i j, a = Sum.inl i ∧ b = Sum.inr j) ∨ (∃ i j, a = Sum.inr j ∧ b = Sum.inl i)
  symm := by
    refine ⟨?_⟩
    intro a b h
    rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
    · exact Or.inr ⟨i, j, rfl, rfl⟩
    · exact Or.inl ⟨i, j, rfl, rfl⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    rcases h with ⟨i, j, h1, h2⟩ | ⟨i, j, h1, h2⟩ <;> simp [h1] at h2

def claim_1 : Prop :=
  ∀ r t : ℕ, 0 < r → 0 < t → ¬ (r = 1 ∧ t = 1) →
    edimG (KRt r t) = dimG (KRt r t) ∧ edimG (KRt r t) = r + t - 2

end Audit.A3322s2
