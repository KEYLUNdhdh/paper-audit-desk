import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s13

open Classical
structure BHyp where
  V : Type
  e : Set (Set V)
  b : Set (Set V × Set V)
noncomputable def ind {V : Type} (S : Set V) : Set V → ℝ := fun T => if T = S then 1 else 0
noncomputable def tFun {V : Type} (A B : Set V) : Set V → ℝ := ind (A ∪ B) - ind A - ind B + ind (A ∩ B)
def InQ {V : Type} (q : Set V → ℝ) : Prop :=
  ∃ a : ℝ, ∃ s : Finset (Set V → ℝ), ∃ c : (Set V → ℝ) → ℝ,
    q = a • ind (∅ : Set V) + ∑ v ∈ s, c v • v ∧ (∀ v ∈ s, 0 ≤ c v) ∧
    ∀ v ∈ s, (∃ A : Set V, v = ind A) ∨ (∃ A B : Set V, v = tFun A B)
noncomputable def hTop {V : Type} [Fintype V] (H : SimpleGraph V) : Set V → ℝ :=
  -ind Set.univ + ∑ e ∈ H.edgeFinset, ind e -
    ∑ v ∈ Finset.univ, ((Nat.card {u // H.Adj v u} : ℝ) - 1) • ind ({v} : Set V)
noncomputable def frameGraph (M : BHyp) : SimpleGraph M.V where
  Adj a b := a ≠ b ∧ ({a, b} : Set M.V) ∈ M.e
  symm := ⟨by
    intro a b h
    refine ⟨fun hh => h.1 hh.symm, ?_⟩
    rw [Set.pair_comm]
    exact h.2⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩
def ThickBh (M : BHyp) [Fintype M.V] : Prop :=
  ∃ w ∈ Submodule.span ℝ {v | ∃ A B, (A, B) ∈ M.b ∧ v = tFun A B},
    ∃ q, InQ q ∧ hTop (frameGraph M) = w + q
def IsForest {V : Type} (G : SimpleGraph V) : Prop := ∀ v : V, ∀ c : G.Walk v v, ¬ c.IsCycle
def IsRStep {M N : BHyp} {L X : Set M.V} : Prop :=
  ∃ τ1 : M.V → N.V, ∃ τ2 : L → N.V, Function.Injective τ1 ∧ Function.Injective τ2 ∧
    (∀ a b, τ1 a = τ2 b ↔ ∃ x : X, a = x.val ∧ b.val = x.val) ∧
    (∀ v, (∃ a, τ1 a = v) ∨ (∃ b, τ2 b = v)) ∧
    N.e = {K | ∃ K0 ∈ M.e, τ1 '' K0 = K} ∪ {K | ∃ K0 ∈ M.e, K0 ⊆ L ∧ τ2 '' {b : L | b.val ∈ K0} = K} ∪
      {K | ∃ K1 ∈ M.e, ∃ K2 ∈ M.e, K2 ⊆ L ∧ X ⊆ K1 ∧ X ⊆ K2 ∧ K = τ1 '' K1 ∪ τ2 '' {b : L | b.val ∈ K2}} ∧
    N.b = {p | ∃ p0 ∈ M.b, τ1 '' p0.1 = p.1 ∧ τ1 '' p0.2 = p.2} ∪
      {p | ∃ p0 ∈ M.b, p0.1 ⊆ L ∧ p0.2 ⊆ L ∧ τ2 '' {b : L | b.val ∈ p0.1} = p.1 ∧ τ2 '' {b : L | b.val ∈ p0.2} = p.2} ∪
      {p | ∃ K1 ∈ M.e, ∃ K2 ∈ M.e, K2 ⊆ L ∧ X ⊆ K1 ∧ X ⊆ K2 ∧ p = (τ1 '' K1, τ2 '' {b : L | b.val ∈ K2})}
inductive InC : BHyp → Prop where
  | trivial : InC ⟨Fin 2, {{0, 1}}, ∅⟩
  | step {M N : BHyp} {L X : Set M.V} (hM : InC M) (hL : L ∈ M.e) (hX : X ⊆ L)
      (hs : IsRStep (M := M) (N := N) (L := L) (X := X))
      (hforest : IsForest ((frameGraph M).induce X)) : InC N
def FrameIso (M : BHyp) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ e : M.V ≃ V, ∀ a b, G.Adj (e a) (e b) ↔ a ≠ b ∧ ({a, b} : Set M.V) ∈ M.e
noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∃ M : BHyp, [Fintype M.V] → InC M ∧ FrameIso M G) →
    ∃ M : BHyp, [Fintype M.V] → FrameIso M G ∧ ThickBh M

end Audit.A3076s13
