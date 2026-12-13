import Mathlib

set_option autoImplicit false

namespace Audit.A3075s10

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def IsQPoly {K : Type} [Field K] (q n : ℕ) (f : K → K) : Prop :=
  ∃ a : ℕ → K, ∀ x : K, f x = ∑ i ∈ Finset.range n, a i * x ^ (q ^ i)

def twistFun {K : Type} [Field K] (ρ : K ≃+* K) (f : K → K) : K → K :=
  fun x => ρ (f (ρ.symm x))

def CodesEquiv {K : Type} [Field K] (q n : ℕ) (C D : Set (K → K)) : Prop :=
  ∃ L1 L2 : K → K, ∃ ρ : K ≃+* K,
    IsQPoly q n L1 ∧ Function.Bijective L1 ∧
    IsQPoly q n L2 ∧ Function.Bijective L2 ∧
    D = (fun f => L1 ∘ twistFun ρ f ∘ L2) '' C

def Hcode {K : Type} [Field K] (q s k : ℕ) (η : K) (h : ℕ) : Set (K → K) :=
  {f | ∃ a : ℕ → K, ∀ x : K, f x =
    (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) + η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def NormVal {K : Type} [Field K] (q s n : ℕ) (η : K) : K :=
  η ^ (∑ i ∈ Finset.range n, (q ^ s) ^ i)

def claim_1 : Prop :=
  ∀ (q n k s t g h : ℕ), IsPrimePower q → 0 < n → 0 < k → 0 < s → 0 < t → 0 < g → 0 < h →
  Nat.Coprime n s → Nat.Coprime n t → (k = 2 ∨ k = n - 2) →
  ∀ (K : Type) [Field K] [Fintype K], Nat.card K = q ^ n →
  ∀ η θ : K, NormVal q s n η ≠ (-1) ^ (n * k) → NormVal q t n θ ≠ (-1) ^ (n * k) →
  ¬ ((s : ℤ) ≡ (t : ℤ) [ZMOD (n : ℤ)] ∨ (s : ℤ) ≡ -(t : ℤ) [ZMOD (n : ℤ)]) →
  ((η = 0 ∨ θ = 0) ∨ (n ≠ 5 ∧ η ≠ 0 ∧ θ ≠ 0)) →
  ¬ CodesEquiv q n (Hcode q s k η g) (Hcode q t k θ h)

end Audit.A3075s10
