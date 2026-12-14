import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s8

def claim_1 : Prop :=
  ∀ (R S D : Type) [CommRing R] [CommRing S] [CommRing D] [Algebra R S],
    let T := Localization (nonZeroDivisors R)
    ∀ (E : Submodule R T) (φ : S →+* T) (u : D →+* R × S),
      Function.Injective φ →
      Function.Injective u →
      (∀ z : T, (∃ s : S, φ s = z) ↔ ∃ (r : R) (e : T), e ∈ E ∧ z = algebraMap R T r + e) →
      φ ∘ algebraMap R S = algebraMap R T →
      (∀ (r : R) (s : S) (e : T), e ∈ E → φ s = algebraMap R T r + e → ∃ d : D, u d = (r, s)) →
      (∀ e f : T, e ∈ E → f ∈ E → e * f ∈ E) →
      (∃ d : R, d ∈ nonZeroDivisors R ∧ ∀ e : T, e ∈ E →
        ∃ r : R, algebraMap R T r = algebraMap R T d * e) →
      (((IsNoetherianRing R) ↔ (IsNoetherian R S)) ∧
        (IsNoetherian R S ↔ IsNoetherianRing (R × S)) ∧
        (IsNoetherianRing (R × S) ↔ IsNoetherianRing D))

end Audit.A3549s8
