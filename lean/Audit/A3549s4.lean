import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s4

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
    let O1 : Ideal S := RingHom.ker ((RingHom.fst R B).comp u')
    let O2 : Ideal S := RingHom.ker ((RingHom.snd R B).comp u')
    (IsDomain R ↔ IsDomain B) ∧
    (IsDomain R ↔ O1.IsPrime) ∧
    (IsDomain R ↔ O2.IsPrime) ∧
    (IsDomain R ↔ (IsReduced S ∧ O1.IsPrime ∧ O2.IsPrime))

end Audit.A3549s4
