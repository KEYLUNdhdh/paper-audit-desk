import Mathlib

set_option autoImplicit false

namespace Audit.A3349

def IsSTDeriv (A : Type*) [CommRing A] [Algebra ℂ A]
    (σ τ : A →ₐ[ℂ] A) (D : A →ₗ[ℂ] A) : Prop :=
  ∀ x y : A, D (x * y) = D x * τ y + σ x * D y

theorem sderiv_key {A : Type*} [CommRing A] [Algebra ℂ A]
    {σ τ : A →ₐ[ℂ] A} {D : A →ₗ[ℂ] A}
    (hD : IsSTDeriv A σ τ D) (x y : A) (hx : τ x = σ x) :
    D x * (τ y - σ y) = 0 := by
  have hxy := hD x y
  have hyx := hD y x
  have heq : D x * τ y + σ x * D y = D y * τ x + σ y * D x := by
    rw [← hxy, mul_comm x y, hyx]
  rw [hx] at heq
  have heq' : D x * τ y = D x * σ y := by
    rw [mul_comm (σ x) (D y)] at heq
    rw [mul_comm (σ y) (D x)] at heq
    rw [add_comm (D y * σ x) (D x * σ y)] at heq
    exact add_right_cancel heq
  simpa [mul_sub] using sub_eq_zero.mpr heq'

def claim_1 : Prop :=
  ∀ (A : Type*) [CommRing A] [Algebra ℂ A]
    (σ τ : A →ₐ[ℂ] A) (D : A →ₗ[ℂ] A),
    IsSTDeriv A σ τ D →
      (∀ x y : A, τ x = σ x → D x * (τ y - σ y) = 0) ∧
      (NoZeroDivisors A → σ ≠ τ → ∀ x : A, τ x = σ x → D x = 0)

theorem prove_claim_1 : claim_1 := by
  intro A _ _ σ τ D hD
  constructor
  · exact sderiv_key hD
  · intro hnd hne x hx
    letI : NoZeroDivisors A := hnd
    have hex : ∃ y : A, τ y ≠ σ y := by
      by_contra h
      push Not at h
      apply hne
      ext y
      exact (h y).symm
    rcases hex with ⟨y, hy⟩
    have hz : D x * (τ y - σ y) = 0 := sderiv_key hD x y hx
    have hdiff : τ y - σ y ≠ 0 := sub_ne_zero.mpr hy
    exact (mul_eq_zero.mp hz).resolve_right hdiff

end Audit.A3349
