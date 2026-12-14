import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s9

def cDerivative (K : Type) [Field K] (F : K → K) (c a x : K) : K :=
  F (x + a) - c * F x

def claim_1 : Prop :=
  ∀ (p m : Nat), Nat.Prime p → 0 < m →
    ∀ (K : Type) [Field K] [Fintype K] (L : Subfield K) [Fintype L],
      Fintype.card L = p ^ m →
      Fintype.card K = (p ^ m) ^ 2 →
      ∀ (a₀ a₁ : K), a₀ ∈ (L : Set K) → a₁ ∈ (L : Set K) →
        a₁ ≠ a₀ ^ (p ^ m) →
        ∀ (c : K), c ∈ (L : Set K) → c ≠ 1 →
          let F : K → K := fun x => x ^ ((p ^ m) + 1) + a₀ * x ^ (p ^ m) + a₁ * x
          ∀ (a b x y z : K),
            cDerivative K F c a x = b →
            cDerivative K F c a y = b →
            cDerivative K F c a z = b →
            x = y ∨ x = z ∨ y = z

end Audit.A3475s9
