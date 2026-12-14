import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s27

open Finset
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ),
    (∀ j, ∑ i : Fin n, X j i = 0) →
    (∀ j, ∑ i : Fin n, (X j i) ^ 2 = 1) →
    (∑ i : Fin n, y i = 0) →
    ∀ (betaSeq : ℕ → (Fin m → ℝ)) (muSeq : ℕ → (Fin n → ℝ)),
      (∀ k i, muSeq k i = ∑ j : Fin m, X j i * betaSeq k j) →
      ∀ k, k ≤ m →
        (Finset.univ.filter (fun j => betaSeq k j ≠ 0)).card = k

end Audit.A3358s27
