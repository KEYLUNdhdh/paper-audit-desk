import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s5

universe u

inductive LinIneq (I : Type u) where
  | single (σ : ℝ) (i : I) (C : ℝ) (hσ : |σ| = 1) : LinIneq I
  | pair (σ τ : ℝ) (i j : I) (C : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) : LinIneq I

def LinIneqHolds {I : Type u} (c : LinIneq I) (x : lp (fun _ : I => ℝ) ⊤) : Prop :=
  match c with
  | .single σ i C _ => σ * (x i) ≤ C
  | .pair σ τ i j C _ _ => σ * (x i) + τ * (x j) ≤ C

def IsInjectiveMetricSpace (X : Type u) [MetricSpace X] : Prop :=
  ∀ (B : Type u) [MetricSpace B] (A : Set B) (f : A → X),
    LipschitzWith 1 f →
    ∃ g : B → X, LipschitzWith 1 g ∧ ∀ a : A, g a.1 = f a

def claim_1 : Prop :=
  ∀ (I : Type u) [Nonempty I] (S : Set (LinIneq I))
    (Q : Set (lp (fun _ : I => ℝ) ⊤)),
    Q.Nonempty →
    (∀ x : lp (fun _ : I => ℝ) ⊤,
      x ∈ Q ↔ ∀ c ∈ S, LinIneqHolds c x) →
    IsInjectiveMetricSpace Q

end Audit.A2824s5
