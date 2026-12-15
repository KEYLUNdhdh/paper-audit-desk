import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s3

open Classical
def IsHom {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) (f : V → W) : Prop :=
  ∀ ⦃a b⦄, H.Adj a b → G.Adj (f a) (f b)
noncomputable def homDensity {V W : Type} [Finite V] [Finite W] (H : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (Nat.card {f : V → W // IsHom H G f} : ℝ) / (Nat.card (V → W) : ℝ)
noncomputable def edgeCount {V : Type} [Fintype V] (H : SimpleGraph V) : ℝ := (H.edgeFinset.card : ℝ)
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
noncomputable def Drel {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] (p : (V → W) → ℝ) : ℝ :=
  ∑ x, if p x = 0 then 0 else p x * Real.log (p x / (Nat.card (V → W) : ℝ)⁻¹)
noncomputable def De {W : Type} [Fintype W] (G : SimpleGraph W) : ℝ :=
  -Real.log (homDensity (⊤ : SimpleGraph (Fin 2)) G)
def IsForest {V : Type} (G : SimpleGraph V) : Prop := ∀ v : V, ∀ c : G.Walk v v, ¬ c.IsCycle
inductive InA2 : ∀ {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}, Scheme V H → Prop where
  | base {f : Scheme (Fin 2) ⊤}
      (hprob : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (x : Fin 2 → W),
        f.prob W G x = if (∀ a b, a ≠ b → G.Adj (x a) (x b)) then
          (Nat.card {p : Fin 2 → W // ∀ a b, a ≠ b → G.Adj (p a) (p b)} : ℝ)⁻¹ else 0) : InA2 f
  | coupling {V V1 V2 : Type} [Fintype V] [DecidableEq V] [Fintype V1] [DecidableEq V1]
      [Fintype V2] [DecidableEq V2] {H : SimpleGraph V} {H1 : SimpleGraph V1} {H2 : SimpleGraph V2}
      {f : Scheme V H} {f1 : Scheme V1 H1} {f2 : Scheme V2 H2}
      (h1 : InA2 f1) (h2 : InA2 f2) (ι1 : V1 → V) (ι2 : V2 → V)
      (hi1 : Function.Injective ι1) (hi2 : Function.Injective ι2)
      (hunion : Set.range ι1 ∪ Set.range ι2 = Set.univ)
      (hm1 : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : V1 → W),
        (∑ x ∈ Finset.univ.filter (fun x => x ∘ ι1 = g), f.prob W G x) = f1.prob W G g)
      (hm2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : V2 → W),
        (∑ x ∈ Finset.univ.filter (fun x => x ∘ ι2 = g), f.prob W G x) = f2.prob W G g)
      (hCI : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (g : V → W),
        f.prob W G g * marg (f1.prob W G) (ι1 ⁻¹' Set.range ι2) (fun a => g (ι1 a.val)) =
          f1.prob W G (g ∘ ι1) * f2.prob W G (g ∘ ι2))
      (hforest1 : IsForest (H1.induce (ι1 ⁻¹' Set.range ι2)))
      (hforest2 : IsForest (H2.induce (ι2 ⁻¹' Set.range ι1))) : InA2 f
noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (f : Scheme V H), InA2 f →
    (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), (∃ a b, G.Adj a b) →
      Drel (f.prob W G) ≤ edgeCount H * De G) ∧ SatisfiesSidorenko H

end Audit.A3076s3
