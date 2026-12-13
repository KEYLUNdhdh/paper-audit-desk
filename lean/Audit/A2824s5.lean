import Mathlib

set_option autoImplicit false

namespace Audit.A2824s5

def InjectiveWith (Y : Type) (dY : Y → Y → ℝ) : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → Y),
    (∀ a a' : A, dY (f a) (f a') ≤ dist (a : B) (a' : B)) →
    ∃ g : B → Y,
      (∀ b b' : B, dY (g b) (g b') ≤ dist b b') ∧
      ∀ a : A, g (a : B) = f a

inductive LimConstraint (I : Type) where
  | one (σ : ℝ) (i : I) (C : ℝ)
  | two (σ : ℝ) (i : I) (τ : ℝ) (j : I) (C : ℝ)

def SatConstraint {I : Type} (c : LimConstraint I)
    (x : lp (fun _ : I => ℝ) ⊤) : Prop :=
  match c with
  | .one σ i C => σ * x i ≤ C
  | .two σ i τ j C => σ * x i + τ * x j ≤ C

def SignOK {I : Type} (c : LimConstraint I) : Prop :=
  match c with
  | .one σ _ _ => |σ| = 1
  | .two σ _ τ _ _ => |σ| = 1 ∧ |τ| = 1

def claim_1 : Prop :=
  ∀ (I : Type) [Nonempty I] (Q : Set (lp (fun _ : I => ℝ) ⊤)),
    Q.Nonempty →
    (∃ S : Set (LimConstraint I), (∀ c ∈ S, SignOK c) ∧
      Q = {x | ∀ c ∈ S, SatConstraint c x}) →
    InjectiveWith Q (fun a b => dist (a : lp (fun _ : I => ℝ) ⊤) (b : lp (fun _ : I => ℝ) ⊤))

end Audit.A2824s5
