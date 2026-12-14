import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s5

def claim_1 : Prop :=
  ∀ (R T Bsub S : Type) [CommRing R] [CommRing T] [CommRing S] [Algebra R T],
    Function.Injective (algebraMap R T) →
    (∀ x : T, ∃ s : R, s ∈ nonZeroDivisors R ∧ ∃ r : R,
      x * algebraMap R T s = algebraMap R T r) →
    ∀ (Esub : Submodule R T),
    (∀ e ∈ Esub, ∀ f ∈ Esub, e * f ∈ Esub) →
    ∀ (B : Subring T),
    (∀ z : T, z ∈ B ↔ ∃ r : R, ∃ e ∈ Esub, z = algebraMap R T r + e) →
    ∀ (EB : Ideal B),
    (∀ b : B, b ∈ EB ↔ (b : T) ∈ Esub) →
    ∀ (fRB : R →+* B),
    (∀ r : R, ((fRB r : B) : T) = algebraMap R T r) →
    ∀ (u' : S →+* R × B),
    Function.Injective u' →
    (∀ p : R × B, p ∈ Set.range u' ↔ (p.2 : T) - algebraMap R T p.1 ∈ Esub) →
    let v : R × B →+* R × (B ⧸ EB) :=
      RingHom.prodMap (RingHom.id R) (Ideal.Quotient.mk EB)
    let u : R →+* R × (B ⧸ EB) :=
      (RingHom.id R).prod ((Ideal.Quotient.mk EB).comp fRB)
    let v' : S →+* R := (RingHom.fst R B).comp u'
    Function.Surjective v ∧
    Function.Injective u ∧
    Function.Surjective v' ∧
    (∀ p : R × B, v p ∈ Set.range u ↔ p ∈ Set.range u') ∧
    v.comp u' = u.comp v' ∧
    ∀ (Z : Type) [CommRing Z] (a : Z →+* R × B) (b : Z →+* R),
      v.comp a = u.comp b →
      ∃! lift : Z →+* S, u'.comp lift = a ∧ v'.comp lift = b

end Audit.A3549s5
