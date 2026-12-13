import Mathlib

set_option autoImplicit false

namespace Audit.A2948s7

def WordBall (G : Type) [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ (L.length : ℝ) ≤ R ∧ L.prod = g}

def IsFinitelyGenerated (G : Type) [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ L.prod = g

def BallAt (G : Type) [Group G] (S : Set G) (x : G) (r : ℝ) : Set G :=
  {y | x⁻¹ * y ∈ WordBall G S r}

noncomputable def L2NormOn (G : Type) (f : G → ℝ) (B : Set G) : ℝ :=
  Real.sqrt (∑' x : B, (f x) ^ 2)

noncomputable def GradVal (G : Type) [Group G] (S : Set G) (f : G → ℝ)
    (x : G) : ℝ :=
  Real.sqrt (∑' s : S, (f (x * s) - f x) ^ 2)

noncomputable def GradL2NormOn (G : Type) [Group G] (S : Set G)
    (f : G → ℝ) (B : Set G) : ℝ :=
  Real.sqrt (∑' x : B, (GradVal G S f x) ^ 2)

noncomputable def LaplacianVal (G : Type) [Group G] (S : Set G)
    (f : G → ℝ) (x : G) : ℝ :=
  2 * (Nat.card S : ℝ) * f x - 2 * (∑' s : S, f (x * s))

def EpsHarmonicLipschitz (G : Type) [Group G] (S : Set G)
    (f : G → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ (∀ x : G, GradVal G S f x ≤ 1) ∧
    (∀ x : G, |LaplacianVal G S f x| ≤ ε)

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), IsFinitelyGenerated G S →
    ∀ (f : G → ℝ) (ε : ℝ), EpsHarmonicLipschitz G S f ε →
      ∀ (x : G) (r : ℝ), 1 ≤ r →
        ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
          GradL2NormOn G S f (BallAt G S x r) ≤
            C * ((Nat.card S : ℝ) ^ k) *
              ((1 / r) * L2NormOn G f (BallAt G S x (2 * r)) +
                ε * r * Real.sqrt (Nat.card (WordBall G S (2 * r)) : ℝ))

end Audit.A2948s7
