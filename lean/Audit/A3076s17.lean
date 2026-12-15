import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s17

open Classical
structure BHyp where
  V : Type
  e : Set (Set V)
  b : Set (Set V × Set V)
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
noncomputable def subBh (M : BHyp) (K : Set M.V) : BHyp where
  V := K
  e := {L | ∃ L0 ∈ M.e, L0 ⊆ K ∧ Subtype.val '' L = L0}
  b := {p | ∃ p0 ∈ M.b, p0.1 ⊆ K ∧ p0.2 ⊆ K ∧ Subtype.val '' p.1 = p0.1 ∧ Subtype.val '' p.2 = p0.2}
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
noncomputable def margPair {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (p : (V → W) → ℝ) (a b : V) (u v : W) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f => f a = u ∧ f b = v), p f
noncomputable def tauEdgeProb {W : Type} [Fintype W] (G : SimpleGraph W) (u v : W) : ℝ :=
  if G.Adj u v then (Nat.card {p : W × W // G.Adj p.1 p.2} : ℝ)⁻¹ else 0
def EdgeUniform {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (f : Scheme V H) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), (∃ a b, G.Adj a b) →
    ∀ ⦃a b⦄, H.Adj a b → ∀ u v, margPair (f.prob W G) a b u v = tauEdgeProb G u v
def CIpairFor {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (f : Scheme V H) (A B : Set V) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), (∃ a b, G.Adj a b) →
    ∀ g : (A ∪ B : Set V) → W,
      marg (f.prob W G) (A ∪ B) g *
        marg (f.prob W G) (A ∩ B) (fun x => g ⟨x.val, Or.inl x.property.1⟩) =
      marg (f.prob W G) A (fun x => g ⟨x.val, Or.inl x.property⟩) *
        marg (f.prob W G) B (fun x => g ⟨x.val, Or.inr x.property⟩)
inductive InA : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}, Scheme V H → Prop where
  | base {f : Scheme (Fin 2) ⊤}
      (hprob : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (x : Fin 2 → W),
        f.prob W G x = if (∀ a b, a ≠ b → G.Adj (x a) (x b)) then
          (Nat.card {p : Fin 2 → W // ∀ a b, a ≠ b → G.Adj (p a) (p b)} : ℝ)⁻¹ else 0) : InA f
  | coupling {V V1 V2 : Type} [Fintype V] [DecidableEq V] [Fintype V1] [DecidableEq V1]
      [Fintype V2] [DecidableEq V2] {H : SimpleGraph V} {H1 : SimpleGraph V1} {H2 : SimpleGraph V2}
      {f : Scheme V H} {f1 : Scheme V1 H1} {f2 : Scheme V2 H2}
      (h1 : InA f1) (h2 : InA f2) (ι1 : V1 → V) (ι2 : V2 → V)
      (hi1 : Function.Injective ι1) (hi2 : Function.Injective ι2)
      (hunion : Set.range ι1 ∪ Set.range ι2 = Set.univ)
      (hm1 : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : V1 → W),
        (∑ x ∈ Finset.univ.filter (fun x => x ∘ ι1 = g), f.prob W G x) = f1.prob W G g)
      (hm2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : V2 → W),
        (∑ x ∈ Finset.univ.filter (fun x => x ∘ ι2 = g), f.prob W G x) = f2.prob W G g)
      (hCI : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : V → W),
        f.prob W G g * marg (f1.prob W G) (ι1 ⁻¹' Set.range ι2) (fun a => g (ι1 a.val)) =
          f1.prob W G (g ∘ ι1) * f2.prob W G (g ∘ ι2)) : InA f
def IsRStep {M N : BHyp} {L X : Set M.V} : Prop :=
  ∃ τ1 : M.V → N.V, ∃ τ2 : L → N.V, Function.Injective τ1 ∧ Function.Injective τ2 ∧
    (∀ a b, τ1 a = τ2 b ↔ ∃ x : X, a = x.val ∧ b.val = x.val) ∧
    (∀ v, (∃ a, τ1 a = v) ∨ (∃ b, τ2 b = v)) ∧
    N.e = {K | ∃ K0 ∈ M.e, τ1 '' K0 = K} ∪ {K | ∃ K0 ∈ M.e, K0 ⊆ L ∧ τ2 '' {b : L | b.val ∈ K0} = K} ∪
      {K | ∃ K1 ∈ M.e, ∃ K2 ∈ M.e, K2 ⊆ L ∧ X ⊆ K1 ∧ X ⊆ K2 ∧ K = τ1 '' K1 ∪ τ2 '' {b : L | b.val ∈ K2}} ∧
    N.b = {p | ∃ p0 ∈ M.b, τ1 '' p0.1 = p.1 ∧ τ1 '' p0.2 = p.2} ∪
      {p | ∃ p0 ∈ M.b, p0.1 ⊆ L ∧ p0.2 ⊆ L ∧ τ2 '' {b : L | b.val ∈ p0.1} = p.1 ∧ τ2 '' {b : L | b.val ∈ p0.2} = p.2} ∪
      {p | ∃ K1 ∈ M.e, ∃ K2 ∈ M.e, K2 ⊆ L ∧ X ⊆ K1 ∧ X ⊆ K2 ∧ p = (τ1 '' K1, τ2 '' {b : L | b.val ∈ K2})}
inductive IsReflection : BHyp → Prop where
  | trivial : IsReflection ⟨Fin 2, {{0, 1}}, ∅⟩
  | step {M N : BHyp} {L X : Set M.V} (hM : IsReflection M) (hL : L ∈ M.e) (hX : X ⊆ L)
      (hs : IsRStep (M := M) (N := N) (L := L) (X := X)) : IsReflection N
noncomputable def claim_1 : Prop :=
  ∀ (N : BHyp) [Fintype N.V] [DecidableEq N.V], IsReflection N →
    ∃! f : Scheme N.V (frameGraph N),
      EdgeUniform f ∧ (∀ p ∈ N.b, CIpairFor f p.1 p.2) ∧
      ∀ A ∈ N.e, ∃ fA : Scheme A (frameGraph (subBh N A)), InA fA ∧
        ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : A → W),
          fA.prob W G g = marg (f.prob W G) A g

end Audit.A3076s17
