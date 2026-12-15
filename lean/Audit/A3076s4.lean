import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s4

open Classical
def IsHom {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) (f : V → W) : Prop :=
  ∀ ⦃a b⦄, H.Adj a b → G.Adj (f a) (f b)
noncomputable def homDensity {V W : Type} [Finite V] [Finite W] (H : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (Nat.card {f : V → W // IsHom H G f} : ℝ) / (Nat.card (V → W) : ℝ)
noncomputable def edgeCount {V : Type} [Fintype V] (H : SimpleGraph V) : ℝ := (H.edgeFinset.card : ℝ)
noncomputable def Drel {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] (p : (V → W) → ℝ) : ℝ :=
  ∑ x, if p x = 0 then 0 else p x * Real.log (p x / (Nat.card (V → W) : ℝ)⁻¹)
noncomputable def De {W : Type} [Fintype W] (G : SimpleGraph W) : ℝ :=
  -Real.log (homDensity (⊤ : SimpleGraph (Fin 2)) G)
noncomputable def kappaProb {W : Type} [Fintype W] (G : SimpleGraph W) (u : W) : ℝ :=
  (Nat.card {v // G.Adj u v} : ℝ) / (Nat.card {p : W × W // G.Adj p.1 p.2} : ℝ)
noncomputable def Dv {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) : ℝ :=
  ∑ u, if kappaProb G u = 0 then 0 else kappaProb G u * Real.log (kappaProb G u / (Nat.card W : ℝ)⁻¹)
noncomputable def margPair {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (p : (V → W) → ℝ) (a b : V) (u v : W) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f => f a = u ∧ f b = v), p f
noncomputable def margPoint {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (p : (V → W) → ℝ) (a : V) (u : W) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f => f a = u), p f
def IsForest {V : Type} (G : SimpleGraph V) : Prop := ∀ v : V, ∀ c : G.Walk v v, ¬ c.IsCycle
noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V), IsForest H →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), (∃ a b, G.Adj a b) →
      ∀ μ : (V → W) → ℝ,
        (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ x, μ x ≠ 0 → IsHom H G x) →
        (∀ ⦃a b⦄, H.Adj a b → ∀ u v, margPair μ a b u v =
          if G.Adj u v then (Nat.card {p : W × W // G.Adj p.1 p.2} : ℝ)⁻¹ else 0) →
        (∀ v u, margPoint μ v u = kappaProb G u) →
        De G * edgeCount H - Dv G * (2 * edgeCount H - (Fintype.card V : ℝ)) ≤ Drel μ

end Audit.A3076s4
