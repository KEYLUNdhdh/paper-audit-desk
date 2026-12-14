import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s9

abbrev TotRing (R : Type*) [CommRing R] : Type _ :=
  Localization (nonZeroDivisors R)

def IntegOfHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Set B :=
  letI := f.toAlgebra
  {x | IsIntegral A x}

def CompIntegOfHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Set B :=
  {x | ∃ d : A, d ∈ nonZeroDivisors A ∧ ∀ n : ℕ, ∃ a : A, f a = f d * x ^ n}

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R]
    (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E)
    (Rplus : Subring (TotRing R))
    (Amalg : Subring (R × TotRing R))
    (Tri : Subring (R × TotRing R)),
    (∀ z : TotRing R, z ∈ Rplus ↔ ∃ r : R, ∃ e ∈ E, z = algebraMap R (TotRing R) r + e) →
    (∀ p : R × TotRing R, p ∈ Amalg ↔ ∃ e ∈ E, p.2 = algebraMap R (TotRing R) p.1 + e) →
    (∀ p : R × TotRing R, p ∈ Tri ↔ p.2 = algebraMap R (TotRing R) p.1) →
    let embAmalg : ↥Amalg →+* TotRing R × TotRing R :=
      (RingHom.prodMap (algebraMap R (TotRing R)) (RingHom.id (TotRing R))).comp Amalg.subtype
    let embTri : ↥Tri →+* TotRing R × TotRing R :=
      (RingHom.prodMap (algebraMap R (TotRing R)) (RingHom.id (TotRing R))).comp Tri.subtype
    let embProd : (R × ↥Rplus) →+* TotRing R × TotRing R :=
      RingHom.prodMap (algebraMap R (TotRing R)) Rplus.subtype
    let prodSet : Set (TotRing R × TotRing R) :=
      {p | p.1 ∈ IntegOfHom (algebraMap R (TotRing R)) ∧
        p.2 ∈ IntegOfHom Rplus.subtype}
    (IntegOfHom embAmalg = IntegOfHom embProd ∧
      IntegOfHom embAmalg = prodSet ∧
      ((∃ s : Finset (TotRing R), ∀ z : TotRing R, z ∈ Rplus ↔
        z ∈ Submodule.span R ↑s) →
        IntegOfHom embTri = prodSet)) ∧
    ((∃ r ∈ nonZeroDivisors R, algebraMap R (TotRing R) r ∈ E) →
      Nonempty (Localization (nonZeroDivisors ↥Amalg) ≃+*
        (TotRing R × TotRing R)) ∧
      Nonempty (Localization (nonZeroDivisors (R × ↥Rplus)) ≃+*
        (TotRing R × TotRing R)) ∧
      CompIntegOfHom embAmalg = CompIntegOfHom embProd)

end Audit.A3549s9
