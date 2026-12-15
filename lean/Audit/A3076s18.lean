import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s18

structure BHyp (V : Type) [Fintype V] [DecidableEq V] where
  edges : Set (Finset V)
  rels : Set (Finset V × Finset V)
  frame : SimpleGraph V
  inC : Prop
  isReflection : Prop
structure Scheme {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) where
  mass : ∀ (W : Type) [Fintype W] [DecidableEq W], SimpleGraph W → (V → W) → ℝ
  inA : Prop
  inA1 : Prop
  inA2 : Prop
  ci : Set (Finset V × Finset V)
  isoPairs : Set (Finset V × Finset V)
def IsProbScheme {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (s : Scheme H) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), G.edgeSet.Nonempty →
    (∀ f, 0 ≤ s.mass W G f) ∧ (∑ f, s.mass W G f = 1) ∧
    (∀ f, s.mass W G f ≠ 0 → ∀ a b, H.Adj a b → G.Adj (f a) (f b))
def FrameOfReflection {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ N : BHyp V, N.isReflection ∧ N.frame = H
def CouplingFrame {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  ∃ s : Scheme H, s.inA ∧ IsProbScheme s
def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (N : BHyp V),
    N.isReflection → CouplingFrame N.frame

end Audit.A3076s18
