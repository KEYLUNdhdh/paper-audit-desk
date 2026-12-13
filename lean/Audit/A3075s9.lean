import Mathlib

set_option autoImplicit false

namespace Audit.A3075s9

def NormPow {K : Type*} [Field K] (q s n : ℕ) (η : K) : K :=
  η ^ (∑ i ∈ Finset.range n, (q ^ s) ^ i)

def Hcode {K : Type*} [Field K] (q n k s h : ℕ) (η : K) : Set (K → K) :=
  {f | ∃ a : ℕ → K, ∀ x : K, f x = (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) + η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def EquivalentCodes {K : Type*} [Field K] (A B : Set (K → K)) : Prop :=
  ∃ L₁ L₂ : K → K, Function.Bijective L₁ ∧ Function.Bijective L₂ ∧ B = (fun f => L₁ ∘ f ∘ L₂) '' A

def claim_1 : Prop :=
  ∀ (q n k s t g h : ℕ) (K : Type*) [Field K] [Fintype K],
    0 < q → 0 < n → 0 < k → 0 < s → 0 < t → 0 < g → 0 < h →
    (∃ p e : ℕ, p.Prime ∧ e ≠ 0 ∧ q = p ^ e) →
    Fintype.card K = q ^ n →
    Nat.gcd n s = 1 → Nat.gcd n t = 1 →
    ∀ η θ : K,
      NormPow q s n η ≠ (-1 : K) ^ (n * k) →
      NormPow q t n θ ≠ (-1 : K) ^ (n * k) →
      s % n ≠ t % n → (s + t) % n ≠ 0 →
      ((η = 0 ∧ θ = 0 ∧ 1 < k ∧ k < n - 1) → ¬ EquivalentCodes (Hcode q n k s g η) (Hcode q n k t h θ)) ∧
      ((η = 0 ∧ θ ≠ 0 ∧ 2 < k ∧ k < n - 2) → ¬ EquivalentCodes (Hcode q n k s g η) (Hcode q n k t h θ)) ∧
      ((η ≠ 0 ∧ θ ≠ 0 ∧ 2 < k ∧ k < n - 2) → ¬ EquivalentCodes (Hcode q n k s g η) (Hcode q n k t h θ))

end Audit.A3075s9
