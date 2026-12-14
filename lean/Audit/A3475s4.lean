import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s4

def absTrace {K : Type} [Field K] (m : ℕ) (x : K) : K :=
  Finset.sum (Finset.range m) fun i => x ^ (2 ^ i)

def solCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c a b : K) : ℕ :=
  Finset.card (Finset.univ.filter fun x => F (x + a) - c * F x = b)

def cDelta {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c : K) : ℕ :=
  Finset.sup Finset.univ fun a => Finset.sup Finset.univ fun b => solCount F c a b

def claim_1 : Prop :=
  ∀ (m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K = 2 ^ m →
    ∀ (γ : K), γ ≠ 0 →
    ∀ (c : K) (δ : ℕ) (f : Polynomial K),
      c ≠ 1 →
      cDelta (fun x => Polynomial.eval x f) c = δ →
      let F : K → K := fun x => Polynomial.eval x f * (absTrace m x + 1) + Polynomial.eval (x + γ) f * absTrace m x;
      (absTrace m γ = 0 → cDelta F c = δ) ∧ (absTrace m γ ≠ 0 → cDelta F c ≤ 2 * δ)

end Audit.A3475s4
