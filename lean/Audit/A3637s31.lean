import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s31

def EvenSupport {R : Type*} [Semiring R] (q : LaurentPolynomial R) : Prop :=
  ∀ k : ℤ, q.coeff k ≠ 0 → Even k

def HasFiniteAsymptoticDimension (α : Type*) [MetricSpace α] : Prop :=
  ∃ d : ℕ, ∀ r : ℝ, 0 < r →
    ∃ (cover : Fin (d + 1) → Set α) (pieces : Fin (d + 1) → Set (Set α)),
      (∀ x : α, ∃ i, x ∈ cover i) ∧
      (∀ i, ∀ A ∈ pieces i, A ⊆ cover i) ∧
      (∀ i, ∀ A ∈ pieces i, ∀ B ∈ pieces i, A ≠ B →
        ∀ a ∈ A, ∀ b ∈ B, r ≤ dist a b) ∧
      (∀ x : α, ∃ i, ∃ A ∈ pieces i, x ∈ A) ∧
      (∃ R : ℝ, ∀ i, ∀ A ∈ pieces i, ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ R)

def HasInfiniteRankAbelianSubgroup (G : Type*) [Group G] : Prop :=
  ∃ (ι : Type) (_ : Infinite ι) (H : Subgroup G)
    (φ : Multiplicative (ι →₀ ℤ) →* G),
    Function.Injective φ ∧
    (∀ z, φ z ∈ H) ∧
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x)

def RealizesAsWreathMatrices {G : Type*} [Group G] (R : Type*) [CommRing R] : Prop :=
  ∃ φ : G →* Matrix.SpecialLinearGroup (Fin 2) (LaurentPolynomial R),
    Function.Injective φ ∧
    (∀ x : G, ∃ (n : ℤ) (q : LaurentPolynomial R),
      EvenSupport q ∧
      (φ x).1 =
        !![LaurentPolynomial.T n, q; 0, LaurentPolynomial.T (-n)]) ∧
    (∀ (n : ℤ) (q : LaurentPolynomial R), EvenSupport q →
      ∃ x : G, (φ x).1 =
        !![LaurentPolynomial.T n, q; 0, LaurentPolynomial.T (-n)])

def HasExtensionByDirectSum {G : Type*} [Group G] (p : ℕ) : Prop :=
  ∃ (π : G →* Multiplicative ℤ),
    Function.Surjective π ∧
    Nonempty (↥π.ker ≃* Multiplicative (ℤ →₀ ZMod p))

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
  ∀ (G1 G2 : Type) [Group G1] [MetricSpace G1] [Group G2] [MetricSpace G2],
    RealizesAsWreathMatrices ℤ (G := G1) →
    RealizesAsWreathMatrices (ZMod p) (G := G2) →
    HasInfiniteRankAbelianSubgroup G1 ∧
    ¬ HasFiniteAsymptoticDimension G1 ∧
    HasFiniteAsymptoticDimension G2 ∧
    HasExtensionByDirectSum p (G := G2)

end Audit.A3637s31
