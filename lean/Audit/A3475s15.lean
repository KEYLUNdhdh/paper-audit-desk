import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s15

def trMap (p m n : ℕ) (K : Type*) [Field K] (x : K) : K :=
  ∑ i ∈ Finset.range n, x ^ ((p ^ m) ^ i)
def polyFun (p m n : ℕ) (K : Type*) [Field K] (u : K) (φ : K → K) (g : Polynomial K) (x : K) : K :=
  u * φ x + g.eval (trMap p m n K x)
def IsPcN (p m n : ℕ) (K : Type*) [Field K] (u c : K) (φ : K → K) (g : Polynomial K) : Prop :=
  ∀ a x y : K, polyFun p m n K u φ g (x + a) - c * polyFun p m n K u φ g x =
    polyFun p m n K u φ g (y + a) - c * polyFun p m n K u φ g y → x = y
def claim_1 : Prop :=
  ∀ (p m n : ℕ), Nat.Prime p → 0 < m → 0 < n → p ∣ n →
  ∀ (K : Type*) [Field K] [Fintype K] [CharP K p],
  Fintype.card K = (p ^ m) ^ n →
  ∀ (u c : K), u ^ (p ^ m) = u → u ≠ 0 → c ^ (p ^ m) = c → c ≠ 1 →
  ∀ (φ : K → K),
  (∀ x y : K, φ (x + y) = φ x + φ y) →
  (∀ (a x : K), a ^ (p ^ m) = a → φ (a * x) = a * φ x) →
  (∃ φp : Polynomial K, (∀ i : ℕ, (φp.coeff i) ^ (p ^ m) = φp.coeff i) ∧ ∀ x : K, φ x = φp.eval x) →
  (φ 1) ^ (p ^ m) = φ 1 → φ 1 ≠ 0 →
  ∀ (g : Polynomial K),
  (∀ x : K, x ^ (p ^ m) = x → (g.eval x) ^ (p ^ m) = g.eval x) →
  (IsPcN p m n K u c φ g ↔ ∀ x : K, φ x = 0 → trMap p m n K x = 0 → x = 0)

end Audit.A3475s15
