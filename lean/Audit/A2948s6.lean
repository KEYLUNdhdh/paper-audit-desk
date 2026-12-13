import Mathlib

set_option autoImplicit false

namespace Audit.A2948s6

def WordBall (G : Type) [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ (L.length : ℝ) ≤ R ∧ L.prod = g}

def IsFinitelyGenerated (G : Type) [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ L.prod = g

def BallAt (G : Type) [Group G] (S : Set G) (x : G) (r : ℝ) : Set G :=
  {y | x⁻¹ * y ∈ WordBall G S r}

noncomputable def L2NormOn (G : Type) (f : G → ℝ) (B : Set G) : ℝ :=
  Real.sqrt (∑' x : B, (f x) ^ 2)

noncomputable def AverageOn (G : Type) (f : G → ℝ) (B : Set G) : ℝ :=
  (∑' x : B, f x) / (Nat.card B : ℝ)

noncomputable def GradVal (G : Type) [Group G] (S : Set G) (f : G → ℝ)
    (x : G) : ℝ :=
  Real.sqrt (∑' s : S, (f (x * s) - f x) ^ 2)

noncomputable def GradL2NormOn (G : Type) [Group G] (S : Set G)
    (f : G → ℝ) (B : Set G) : ℝ :=
  Real.sqrt (∑' x : B, (GradVal G S f x) ^ 2)

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), IsFinitelyGenerated G S →
    ∀ (f : G → ℝ) (x : G) (r : ℝ), 1 ≤ r →
      L2NormOn G (fun y => f y - AverageOn G f (BallAt G S x r))
          (BallAt G S x r) ≤
        2 * r * ((Nat.card (WordBall G S (2 * r)) : ℝ) /
          (Nat.card (WordBall G S r) : ℝ)) *
          GradL2NormOn G S f (BallAt G S x (3 * r))

end Audit.A2948s6
