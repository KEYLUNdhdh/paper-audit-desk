import Mathlib

set_option autoImplicit false

namespace Audit.A3076s11

structure BHyp where
  V : Type
  E : Set (Set V)
  B : Set (Set V × Set V)
  Bsymm : ∀ X Y : Set V, (X, Y) ∈ B → (Y, X) ∈ B

def frameSet (M : BHyp) : Set (Set M.V) :=
  {K | K ∈ M.E ∧ K.ncard = 2}

noncomputable def indFun {α : Type} (S : Set α) : Set α → ℝ := by
  classical
  exact fun T => if T = S then 1 else 0

noncomputable def tFun {α : Type} (A B : Set α) : Set α → ℝ :=
  indFun (A ∪ B) - indFun A - indFun B + indFun (A ∩ B)

noncomputable def hFun {α : Type} [Fintype α] (H : Set (Set α)) (X : Set α) : Set α → ℝ := by
  classical
  exact fun T =>
    -(if T = X then (1 : ℝ) else 0)
      + (∑ e ∈ (Finset.univ.powerset : Finset (Finset α)), if (↑e : Set α) ⊆ X ∧ (↑e : Set α) ∈ H ∧ T = (↑e : Set α) then (1 : ℝ) else 0)
      - (∑ v : α, if v ∈ X then
          ((∑ e ∈ (Finset.univ.powerset : Finset (Finset α)), if (↑e : Set α) ⊆ X ∧ (↑e : Set α) ∈ H ∧ v ∈ (↑e : Set α) then (1 : ℝ) else 0) - 1)
            * (if T = {v} then (1 : ℝ) else 0)
        else 0)

def InCone {α : Type} (S : Set (Set α → ℝ)) (f : Set α → ℝ) : Prop :=
  ∃ s : Finset (Set α → ℝ), (∀ x ∈ s, x ∈ S) ∧
    ∃ c : (Set α → ℝ) → ℝ, (∀ x ∈ s, 0 ≤ c x) ∧ f = ∑ x ∈ s, c x • x

def WSpan (M : BHyp) : Submodule ℝ (Set M.V → ℝ) :=
  Submodule.span ℝ {f | ∃ A B : Set M.V, (A, B) ∈ M.B ∧ f = tFun A B}

def InQ {α : Type} (f : Set α → ℝ) : Prop :=
  ∃ a : ℝ, ∃ g : Set α → ℝ,
    InCone {x | (∃ A : Set α, x = indFun A) ∨ (∃ A B : Set α, x = tFun A B)} g ∧
    f = a • indFun ∅ + g

def IsThick (M : BHyp) [Fintype M.V] : Prop :=
  ∃ w ∈ WSpan M, ∃ q : Set M.V → ℝ, InQ q ∧ hFun (frameSet M) Set.univ = w + q

def frameGraph (M : BHyp) : SimpleGraph M.V where
  Adj a b := a ≠ b ∧ ({a, b} : Set M.V) ∈ frameSet M
  symm := ⟨fun {a b} h => ⟨Ne.symm h.1, by
    have hpair : ({b, a} : Set M.V) = {a, b} := by
      ext x
      simp [or_comm]
    rw [hpair]
    exact h.2⟩⟩
  loopless := ⟨fun {a} h => h.1 rfl⟩

def IsForestGraph {α : Type} (G : SimpleGraph α) : Prop :=
  ∀ ⦃u : α⦄ (w : G.Walk u u), ¬ w.IsCycle

def claim_1 : Prop :=
  ∀ (M1 M2 : BHyp) [Fintype M1.V] [Fintype M2.V] (F : Type)
    (φ1 : F → M1.V) (φ2 : F → M2.V),
    Function.Injective φ1 → Function.Injective φ2 →
    IsThick M1 → IsThick M2 →
    (∀ f g : F, ({φ1 f, φ1 g} : Set M1.V) ∈ frameSet M1 ↔
      ({φ2 f, φ2 g} : Set M2.V) ∈ frameSet M2) →
    IsForestGraph (SimpleGraph.induce (Set.range φ1) (frameGraph M1)) →
    ∀ (V : Type) [Fintype V] (τ1 : M1.V → V) (τ2 : M2.V → V)
      (E : Set (Set V)) (B : Set (Set V × Set V)),
      Function.Injective τ1 → Function.Injective τ2 →
      (∀ v1 v2, τ1 v1 = τ2 v2 ↔ ∃ f : F, φ1 f = v1 ∧ φ2 f = v2) →
      (∀ v : V, (∃ v1, τ1 v1 = v) ∨ (∃ v2, τ2 v2 = v)) →
      E = {S | (∃ K ∈ M1.E, S = τ1 '' K) ∨ (∃ K ∈ M2.E, S = τ2 '' K) ∨
        (∃ K1 ∈ M1.E, ∃ K2 ∈ M2.E, Set.range φ1 ⊆ K1 ∧ Set.range φ2 ⊆ K2 ∧
          S = τ1 '' K1 ∪ τ2 '' K2)} →
      B = {p : Set V × Set V | (∃ q ∈ M1.B, p = (τ1 '' q.1, τ1 '' q.2)) ∨
        (∃ q ∈ M2.B, p = (τ2 '' q.1, τ2 '' q.2)) ∨
        (∃ K1 ∈ M1.E, ∃ K2 ∈ M2.E, Set.range φ1 ⊆ K1 ∧ Set.range φ2 ⊆ K2 ∧
          p = (τ1 '' K1, τ2 '' K2))} →
      ∀ (hB : ∀ X Y : Set V, (X, Y) ∈ B → (Y, X) ∈ B),
      IsThick ⟨V, E, B, hB⟩

end Audit.A3076s11
