import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s5

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
    [DecidableRel ((· ∣ ·) : Polynomial F → Polynomial F → Prop)]
    (n J : ℕ)
    (a dmod p Q : ℕ → Polynomial F)
    (ν : ℕ → ℕ)
    (δ : ℕ → ℝ)
    (P : ℕ → Polynomial F → Polynomial F → ℝ),
    (∀ i, 1 ≤ i → i ≤ n → Polynomial.Monic (dmod i)) →
    (∀ i, 1 ≤ i → i ≤ J → Irreducible (p i)) →
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ J →
      (Fintype.card F) ^ (Polynomial.natDegree (p i)) ≤
        (Fintype.card F) ^ (Polynomial.natDegree (p j))) →
    (∏ i ∈ Finset.Icc 1 J, (p i) ^ (ν i)) =
      Finset.lcm (Finset.Icc 1 n) dmod →
    (∀ i, 1 ≤ i → i ≤ J → 0 ≤ δ i ∧ δ i ≤ 1 / 2) →
    ∀ (j : ℕ) (f d : Polynomial F),
      j ≤ J →
      Polynomial.Monic d →
      d ∣ ∏ i ∈ Finset.Icc 1 J, (p i) ^ (ν i) →
      P j f d ≤
        ((Fintype.card F : ℝ) ^ (Polynomial.natDegree d))⁻¹ *
          ∏ i ∈ Finset.Icc 1 j,
            (if p i ∣ d then (1 - δ i)⁻¹ else 1)

end Audit.A2648s5
