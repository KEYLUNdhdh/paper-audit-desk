import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s6

def ksumset {G : Type} [AddCommGroup G] (A : Set G) (k : ℕ) : Set G :=
  {x | ∃ f : Fin k → G, ( ∀ i, f i ∈ A) ∧ ∑ i, f i = x}
def claim_1 : Prop :=
  ∀ {G : Type} [AddCommGroup G] (A : Set G), A.Finite →
    (∀ a ∈ A, -a ∈ A) →
    ∀ C : ℕ, 1 ≤ C → (ksumset A 4).ncard ≤ C * A.ncard →
    ∀ k : ℕ, 4 ≤ k →
      (ksumset A k).ncard ≤ Nat.choose (C + k - 3) (k - 2) * C * A.ncard

end Audit.A3562s6
