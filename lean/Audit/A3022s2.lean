import Mathlib

set_option autoImplicit false

namespace Audit.A3022s2

def CohenMacaulayDimOne (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  ringKrullDim R = 1 ∧ ∃ a : R, a ∈ IsLocalRing.maximalIdeal R ∧ ∀ x : R, a * x = 0 → x = 0

noncomputable def lenR (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : ℤ :=
  ((Module.length R M).toNat : ℤ)

noncomputable def muR (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M] : ℤ :=
  (Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
    (M ⧸ ((IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M))) : ℤ)

def quotientIQ (R : Type) [CommRing R] (I Q : Ideal R) : Type :=
  ↥I ⧸ Submodule.submoduleOf Q I

instance (R : Type) [CommRing R] (I Q : Ideal R) : AddCommGroup (quotientIQ R I Q) :=
  inferInstanceAs (AddCommGroup (↥I ⧸ Submodule.submoduleOf Q I))

instance (R : Type) [CommRing R] (I Q : Ideal R) : Module R (quotientIQ R I Q) :=
  inferInstanceAs (Module R (↥I ⧸ Submodule.submoduleOf Q I))

def claim_1 : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Nontrivial R]
    (I Q : Ideal R) (a : R) (r : ℕ) (e0 e1 : ℤ),
    CohenMacaulayDimOne R →
    I.radical = IsLocalRing.maximalIdeal R →
    I.IsPrimary →
    a ∈ I →
    Q = Ideal.span {a} →
    I ^ (r + 1) = Q * I ^ r →
    (∀ k : ℕ, k < r → ¬ I ^ (k + 1) = Q * I ^ k) →
    0 < e0 →
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      lenR R (R ⧸ I ^ (n + 1)) = e0 * ((Nat.choose (n + 1) 1 : ℕ) : ℤ) - e1) →
    (r : ℤ) ≤ e1 ∧
    muR R (quotientIQ R I Q) = muR R ↥I - 1 ∧
    muR R (quotientIQ R I Q) ≤ lenR R (quotientIQ R I Q) ∧
    lenR R (quotientIQ R I Q) = e0 - lenR R (R ⧸ I) ∧
    lenR R (quotientIQ R I Q) ≤ e1 ∧
    ((muR R (quotientIQ R I Q) = lenR R (quotientIQ R I Q)) ↔
      (IsLocalRing.maximalIdeal R * I ≤ Q ∧
        IsLocalRing.maximalIdeal R * I = IsLocalRing.maximalIdeal R * Q)) ∧
    ((lenR R (quotientIQ R I Q) = e1) ↔ I ^ 2 = Q * I)

end Audit.A3022s2
