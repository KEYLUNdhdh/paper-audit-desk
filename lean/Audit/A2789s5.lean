import Mathlib

set_option autoImplicit false

namespace Audit.A2789s5

def CompleteLocalNoetherianRing (R : Type) [CommRing R] : Prop :=
  IsLocalRing R ∧ IsNoetherianRing R

def DescendingIdealSequence (R : Type) [CommRing R] := ℕ → Ideal R

def DescendingIdealSequence.descending (R : Type) [CommRing R]
    (s : DescendingIdealSequence R) : Prop :=
  ∀ N : ℕ, s (N + 1) ≤ s N

def IdealIntersection (R : Type) [CommRing R]
    (s : DescendingIdealSequence R) : Ideal R :=
  Ideal.span {x : R | ∀ N : ℕ, x ∈ s N}

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R],
    CompleteLocalNoetherianRing R →
    ∀ (I : DescendingIdealSequence R) (J : DescendingIdealSequence R),
      I.descending ∧ J.descending →
      (let I' := IdealIntersection R I
       let J' := IdealIntersection R J
       (I' * J' = IdealIntersection R (fun N => I N * J N)) ∧
       ∀ K : Ideal R,
         IdealIntersection R (fun N => K + I N) = K + I')

end Audit.A2789s5
