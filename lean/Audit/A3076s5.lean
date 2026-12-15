import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s5

open Classical
def IsHom {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) (f : V → W) : Prop :=
  ∀ ⦃a b⦄, H.Adj a b → G.Adj (f a) (f b)
noncomputable def homDensity {V W : Type} [Finite V] [Finite W] (H : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (Nat.card {f : V → W // IsHom H G f} : ℝ) / (Nat.card (V → W) : ℝ)
def SatisfiesSidorenko {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), (∃ a b, G.Adj a b) →
    (homDensity (⊤ : SimpleGraph (Fin 2)) G) ^ (H.edgeFinset.card) ≤ homDensity H G
structure Scheme (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) where
  prob : ∀ (W : Type) [Fintype W] [DecidableEq W], SimpleGraph W → (V → W) → ℝ
  nonneg : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (x : V → W), 0 ≤ prob W G x
  sum_one : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
    (∃ a b, G.Adj a b) → ∑ x, prob W G x = 1
  hom_support : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (x : V → W),
    prob W G x ≠ 0 → ∀ ⦃a b⦄, H.Adj a b → G.Adj (x a) (x b)
noncomputable def marg {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (p : (V → W) → ℝ) (S : Set V) (g : S → W) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f => ∀ a : S, f a.val = g a), p f
noncomputable def ind {V : Type} (S : Set V) : Set V → ℝ := fun T => if T = S then 1 else 0
noncomputable def tFun {V : Type} (A B : Set V) : Set V → ℝ := ind (A ∪ B) - ind A - ind B + ind (A ∩ B)
def InQ {V : Type} (q : Set V → ℝ) : Prop :=
  ∃ a : ℝ, ∃ s : Finset (Set V → ℝ), ∃ c : (Set V → ℝ) → ℝ,
    q = a • ind (∅ : Set V) + ∑ v ∈ s, c v • v ∧ (∀ v ∈ s, 0 ≤ c v) ∧
    ∀ v ∈ s, (∃ A : Set V, v = ind A) ∨ (∃ A B : Set V, v = tFun A B)
def CIpairFor {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : Scheme V H) (A B : Set V) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), (∃ a b, G.Adj a b) →
    ∀ g : (A ∪ B : Set V) → W,
      marg (f.prob W G) (A ∪ B) g *
        marg (f.prob W G) (A ∩ B) (fun x => g ⟨x.val, Or.inl x.property.1⟩) =
      marg (f.prob W G) A (fun x => g ⟨x.val, Or.inl x.property⟩) *
        marg (f.prob W G) B (fun x => g ⟨x.val, Or.inr x.property⟩)
def ISpairFor {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : Scheme V H) (A B : Set V) : Prop :=
  ∃ β : A ≃ B, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : B → W),
    marg (f.prob W G) B g = marg (f.prob W G) A (fun a => g (β a))
noncomputable def sFun {V : Type} [Fintype V] (H : SimpleGraph V) (A : Set V) : Set V → ℝ :=
  -ind A + ∑ e ∈ H.edgeFinset.filter (fun e => e ⊆ A), ind e
noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (f : Scheme V H) (A : Set V),
    (∃ c ∈ Submodule.span ℝ {v | ∃ A B, CIpairFor f A B ∧ v = tFun A B},
      ∃ i ∈ Submodule.span ℝ {v | ∃ A B, ISpairFor f A B ∧ v = ind A - ind B},
        ∃ q, InQ q ∧ sFun H A = c + i + q) →
    SatisfiesSidorenko (H.induce A)

end Audit.A3076s5
