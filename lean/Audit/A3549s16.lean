import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s16

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R),
    let v : (R × R) → (R ⧸ I) × (R ⧸ I) :=
      fun p => (Ideal.Quotient.mk I p.1, Ideal.Quotient.mk I p.2)
    let u : (R ⧸ I) → (R ⧸ I) × (R ⧸ I) :=
      fun q => (q, q)
    let v' : (R × R) → (R ⧸ I) :=
      fun p => Ideal.Quotient.mk I p.1
    ∃ S : Set (R × R),
      S = {p : R × R | p.1 - p.2 ∈ I} ∧
      ∀ (a : R × R) (b : R ⧸ I),
        a ∈ S → (v' a = b ↔ v a = u b)

end Audit.A3549s16
