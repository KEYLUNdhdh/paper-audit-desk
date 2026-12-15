import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s16

def prodList {A : Type*} [Monoid A] (U : ℕ → A) (l : ℕ) : A :=
  ((List.finRange l).map (fun j => U j.val)).prod
def prodBefore {A : Type*} [Monoid A] (U : ℕ → A) (j : ℕ) : A :=
  ((List.finRange j).map (fun h => U h.val)).prod
def claim_1 : Prop :=
  ∀ (A : Type*) [Ring A] (l : ℕ) (U : ℕ → A),
    1 - prodList U l =
      ((List.finRange l).map
        (fun j => prodBefore U j.val * (1 - U j.val))).sum

end Audit.A3004s16
