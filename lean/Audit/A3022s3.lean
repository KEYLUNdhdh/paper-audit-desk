import Mathlib

set_option autoImplicit false

namespace Audit.A3022s3

noncomputable def lenZ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : ℤ :=
  ((Module.length R M).toNat : ℤ)
noncomputable def muN (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : ℕ :=
  ⨅ s : Finset M, ⨅ _ : Submodule.span R (s : Set M) = ⊤, s.card
noncomputable def muZ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : ℤ :=
  (muN R M : ℤ)
def cohenMacaulayDimOne (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ ringKrullDim R = 1 ∧
    ∃ a ∈ IsLocalRing.maximalIdeal R, (∀ x : R, a * x = 0 → x = 0) ∧
      ringKrullDim (R ⧸ Ideal.span {a}) = 0
def isMPrimary (R : Type) [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ I.radical = IsLocalRing.maximalIdeal R
def colonIdeal (R : Type) [CommRing R] (I J : Ideal R) : Ideal R where
  carrier := {x : R | ∀ y ∈ J, x * y ∈ I}
  zero_mem' := by
    intro y hy
    rw [zero_mul]
    exact I.zero_mem
  add_mem' := by
    intro x z hx hz y hy
    rw [add_mul]
    exact I.add_mem (hx y hy) (hz y hy)
  smul_mem' := by
    intro c x hx y hy
    rw [smul_eq_mul, mul_assoc]
    exact I.smul_mem c (hx y hy)
def integralOverIdeal (R : Type) [CommRing R] (I : Ideal R) (x : R) : Prop :=
  ∃ p : Polynomial R, p.Monic ∧ 0 < p.natDegree ∧
    Polynomial.eval x p ∈ I ∧
    ∀ i : ℕ, i < p.natDegree → p.coeff i ∈ I ^ (p.natDegree - i)
def isIntegralClosureIdeal (R : Type) [CommRing R] (I B : Ideal R) : Prop :=
  ∀ x : R, x ∈ B ↔ integralOverIdeal R I x
def isDVR (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  IsDomain R ∧ IsPrincipalIdealRing R ∧ ringKrullDim R = 1
noncomputable def typeR (R : Type) [CommRing R] [IsLocalRing R] : ℤ :=
  muZ R ↥(colonIdeal R ⊥ (IsLocalRing.maximalIdeal R))
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R], cohenMacaulayDimOne R →
  ∀ (I J B : Ideal R) (a : R) (r : ℕ) (e0I e1I e0J e1J : ℤ),
    isMPrimary R I → isMPrimary R J → a ∈ I →
    I ^ (r + 1) = Ideal.span {a} * I ^ r →
    (∀ n : ℕ, n < r → I ^ (n + 1) ≠ Ideal.span {a} * I ^ n) →
    0 < e0I → 0 < e0J →
    Filter.Eventually (fun n : ℕ => lenZ R (R ⧸ I ^ (n + 1)) =
      e0I * ((n : ℤ) + 1) - e1I) Filter.atTop →
    Filter.Eventually (fun n : ℕ => lenZ R (R ⧸ J ^ (n + 1)) =
      e0J * ((n : ℤ) + 1) - e1J) Filter.atTop →
    isIntegralClosureIdeal R I B → I ≤ J → J ≤ B →
    (¬ isDVR R →
      ∀ (b : R) (e0C e1C : ℤ) (Q : Ideal R),
        Q = Ideal.span {b} → b ∈ IsLocalRing.maximalIdeal R →
        (∀ x : R, b * x = 0 → x = 0) → ringKrullDim (R ⧸ Q) = 0 →
        0 < e0C →
        Filter.Eventually (fun n : ℕ =>
          lenZ R (R ⧸ (colonIdeal R Q (IsLocalRing.maximalIdeal R)) ^ (n + 1)) =
          e0C * ((n : ℤ) + 1) - e1C) Filter.atTop →
        e1C = typeR R) ∧
    e1I ≤ e1J

end Audit.A3022s3
