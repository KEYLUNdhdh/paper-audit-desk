import Mathlib

set_option autoImplicit false

namespace Audit.A2977

/-- (σ,τ)-derivation on a commutative algebra A over a commutative ring R:
    an R-linear map D with D(a*b) = D(a)*τ(b) + σ(a)*D(b). -/
def IsSTDeriv {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (σ τ : A →ₐ[R] A) (D : A →ₗ[R] A) : Prop :=
  ∀ a b : A, D (a * b) = D a * τ b + σ a * D b

/-- Lemma 3.1: In a commutative algebra, for a (σ,τ)-derivation D,
    D(x)*(τ y - σ y) = 0 for all x in ker(τ-σ) and all y. -/
def claim_1 : Prop :=
  ∀ (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (σ τ : A →ₐ[R] A) (D : A →ₗ[R] A), IsSTDeriv σ τ D →
    ∀ x : A, τ x - σ x = 0 → ∀ y : A, D x * (τ y - σ y) = 0

theorem prove_claim_1 : claim_1 := by
  intro R A _ _ _ σ τ D hD x hx y
  have hxy : x * y - y * x = 0 := by
    rw [mul_comm]
    exact sub_self _
  have hDxy : D (x * y - y * x) = 0 := by rw [hxy, map_zero]
  rw [map_sub, hD x y, hD y x] at hDxy
  -- goal: D x * (τ y - σ y) = 0 ; hx: τ x - σ x = 0
  have hτx : τ x = σ x := sub_eq_zero.mp hx
  -- τ x - σ x = 0 term
  rw [hτx] at hDxy
  have htmp : D x * τ y + σ x * D y - (D y * σ x + σ y * D x) = 0 := hDxy
  have : D x * τ y - D x * σ y = 0 := by
    calc
      D x * τ y - D x * σ y = D x * τ y + σ x * D y - (D y * σ x + σ y * D x) := by ring
      _ = 0 := htmp
  calc
    D x * (τ y - σ y) = D x * τ y - D x * σ y := by ring
    _ = 0 := this

/-- Lemma 3.1 (second part): if A is a domain and σ ≠ τ, then ker(τ-σ) ⊆ ker D. -/
def claim_2 : Prop :=
  ∀ (R A : Type*) [CommRing R] [CommRing A] [NoZeroDivisors A] [Algebra R A]
    (σ τ : A →ₐ[R] A) (D : A →ₗ[R] A), IsSTDeriv σ τ D → σ ≠ τ →
    ∀ x : A, τ x - σ x = 0 → D x = 0

theorem prove_claim_2 : claim_2 := by
  intro R A _ _ _ _ σ τ D hD hne x hx
  have hfirst := prove_claim_1 R A σ τ D hD x hx
  -- σ ≠ τ gives ∃ y, τ y ≠ σ y
  have hex : ∃ y : A, τ y ≠ σ y := by
    by_contra h
    apply hne
    ext y
    by_contra hy
    exact h ⟨y, by simpa [eq_comm] using hy⟩
  obtain ⟨y, hy⟩ := hex
  have hdiff : τ y - σ y ≠ 0 := sub_ne_zero.mpr hy
  exact (mul_eq_zero.mp (hfirst y)).resolve_right hdiff

end Audit.A2977
