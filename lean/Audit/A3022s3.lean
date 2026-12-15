import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3022s3

def IsMPrimaryIdeal (R : Type*) [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  I.radical = IsLocalRing.maximalIdeal R

def IsReductionOf (R : Type*) [CommRing R] (I Q : Ideal R) : Prop :=
  ∃ r : ℕ, I ^ (r + 1) = Q * I ^ r

def IsDVRProp (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∃ a : R, a ≠ 0 ∧ IsLocalRing.maximalIdeal R = Ideal.span {a}

def CohenMacaulayDimOne (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ringKrullDim R = 1 ∧
    ∀ p : Ideal R, p.IsPrime → p = ⊥ ∨ p = IsLocalRing.maximalIdeal R

def IntegralOverIdeal (R : Type*) [CommRing R] (I : Ideal R) (x : R) : Prop :=
  ∃ (n : ℕ) (p : Polynomial R),
    p.Monic ∧ p.natDegree = n ∧
    (∀ i : ℕ, i < n → p.coeff i ∈ I ^ (n - i)) ∧
    Polynomial.eval x p = 0

def colonIdeal (R : Type*) [CommRing R] (Q m : Ideal R) : Ideal R where
  carrier := {x | ∀ y ∈ m, x * y ∈ Q}
  add_mem' := by
    intro a b ha hb y hy
    rw [add_mul]
    exact Q.add_mem (ha y hy) (hb y hy)
  zero_mem' := by
    intro y hy
    simp
  smul_mem' := by
    intro c x hx y hy
    have h : (c • x) * y = c * (x * y) := by
      simp [smul_eq_mul, mul_assoc]
    rw [h]
    exact Q.mul_mem_left c (hx y hy)

noncomputable def cmType (R : Type*) [CommRing R] [IsLocalRing R] : ℤ :=
  (Nat.card (R ⧸ colonIdeal R (⊥ : Ideal R) (IsLocalRing.maximalIdeal R)) : ℤ)

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] [IsLocalRing R] (e1 : Ideal R → ℤ),
    CohenMacaulayDimOne R →
    (∀ I : Ideal R, IsMPrimaryIdeal R I →
      ∃ e0 : ℤ, 0 < e0 ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (Nat.card (R ⧸ I ^ (n + 1)) : ℤ) = e0 * ((n : ℤ) + 1) - e1 I) →
    ((∀ (I J : Ideal R) (a : R),
        IsMPrimaryIdeal R I → IsMPrimaryIdeal R J →
        a ∈ I → IsReductionOf R I (Ideal.span {a}) →
        I ≤ J → (∀ x ∈ J, IntegralOverIdeal R I x) →
        e1 I ≤ e1 J) ∧
     (¬ IsDVRProp R →
        ∀ (a : R),
          (∀ x : R, a * x = 0 → x = 0) →
          IsMPrimaryIdeal R (Ideal.span {a}) →
          e1 (colonIdeal R (Ideal.span {a}) (IsLocalRing.maximalIdeal R)) = cmType R))

end Audit.A3022s3
