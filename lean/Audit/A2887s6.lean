import Mathlib

set_option autoImplicit false

namespace Audit.A2887s6

def coeffNat (d : ℕ) (lam : ℕ → ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 d, i ^ (lam i - lam (i + 1))

def claim_1 : Prop :=
  ∀ (d n : ℕ) (lam : ℕ → ℕ) (E : Type*) [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] (p q : E →ₗ[ℂ] E) (fa fb : E),
    lam (d + 1) = 0 →
    (∀ i : ℕ, 1 ≤ i → i < d → lam (i + 1) ≤ lam i) →
    (∑ i ∈ Finset.Icc 1 d, lam i) = n →
    (∀ x y : E, @inner ℂ E _ (q x) y = @inner ℂ E _ x (q y)) →
    (∀ x : E, q (q x) = ((coeffNat d lam : ℕ) : ℂ) • q x) →
    @inner ℂ E _ (q (p fa)) (q (p fb)) =
      @inner ℂ E _ (q (p fa)) (q (p fb)) ∧
    @inner ℂ E _ (q (p fa)) (q (p fb)) =
      @inner ℂ E _ (p fa) (q (q (p fb))) ∧
    @inner ℂ E _ (p fa) (q (q (p fb))) =
      ((coeffNat d lam : ℕ) : ℂ) * @inner ℂ E _ (p fa) (q (p fb))

end Audit.A2887s6
