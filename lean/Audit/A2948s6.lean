import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s6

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
noncomputable def ballAvg {G : Type*} (f : G → ℝ) (A : Set G) : ℝ :=
  (A.ncard : ℝ)⁻¹ * ∑' x : A, f x
noncomputable def claim_1 : Prop :=
  ∀ {G : Type*} [Group G] (S : Finset G),
    S.Nonempty →
    (∀ s ∈ S, s⁻¹ ∈ S) →
    (∀ g : G, ∃ n : ℕ, g ∈ powSet S n) →
    ∀ (f : G → ℝ) (x : G) (r : ℝ), 1 ≤ r →
      l2Norm (fun y => f y - ballAvg f (centeredBall S x r)) (centeredBall S x r) ≤
        2 * r * ((ballSet S (2 * r)).ncard : ℝ) / ((ballSet S r).ncard : ℝ) *
          l2Norm (gradMag S f) (centeredBall S x (3 * r))

end Audit.A2948s6
