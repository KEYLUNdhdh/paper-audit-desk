import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s7

noncomputable def powSet {G : Type*} [Group G] (S : Finset G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => {g | ∃ a ∈ powSet S n, ∃ b ∈ S, g = a * b}
noncomputable def ballSet {G : Type*} [Group G] (S : Finset G) (r : ℝ) : Set G :=
  {g | ∃ n : ℕ, (n : ℝ) ≤ r ∧ g ∈ powSet S n}
noncomputable def centeredBall {G : Type*} [Group G] (S : Finset G) (x : G) (r : ℝ) : Set G :=
  {y | ∃ g ∈ ballSet S r, y = x * g}
noncomputable def l2Norm {G : Type*} (f : G → ℝ) (A : Set G) : ℝ :=
  Real.sqrt (∑' x : A, (f x) ^ 2)
noncomputable def gradMag {G : Type*} [Group G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  Real.sqrt (∑ s ∈ S, (f (x * s) - f x) ^ 2)
noncomputable def laplacian {G : Type*} [Group G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  2 * (S.card : ℝ) * f x - 2 * ∑ s ∈ S, f (x * s)
noncomputable def epsHarmonicLipschitz {G : Type*} [Group G] (S : Finset G) (eps : ℝ) (f : G → ℝ) : Prop :=
  0 < eps ∧ (∀ x : G, gradMag S f x ≤ 1) ∧ (∀ x : G, |laplacian S f x| ≤ eps)
noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧
    ∀ {G : Type*} [Group G] (S : Finset G),
      S.Nonempty →
      (∀ s ∈ S, s⁻¹ ∈ S) →
      (∀ g : G, ∃ n : ℕ, g ∈ powSet S n) →
      ∀ (eps : ℝ) (f : G → ℝ) (x : G) (r : ℝ), 1 ≤ r →
        epsHarmonicLipschitz S eps f →
        l2Norm (gradMag S f) (centeredBall S x r) ≤
          C * ((S.card : ℝ) ^ m) *
            (r⁻¹ * l2Norm f (centeredBall S x (2 * r)) +
              eps * r * Real.sqrt ((ballSet S (2 * r)).ncard : ℝ))

end Audit.A2948s7
