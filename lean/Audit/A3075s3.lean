import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s3

def Hset {K : Type*} [Field K] (q k s h : ℕ) (eta : K) : Set (K → K) :=
  {f | ∃ a : ℕ → K, ∀ x : K, f x =
    (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) +
      eta * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def IsFqLinear {K : Type*} [Field K] (q : ℕ) (C : Set (K → K)) : Prop :=
  (0 : K → K) ∈ C ∧
  (∀ f ∈ C, ∀ g ∈ C, (fun x : K => f x + g x) ∈ C) ∧
  (∀ c : K, c ^ q = c → ∀ f ∈ C, (fun x : K => c * f x) ∈ C)

def IsMRD {K : Type*} [Field K] (q n k : ℕ) (C : Set (K → K)) : Prop :=
  Nat.card C = q ^ (n * k) ∧
  ∀ f ∈ C, ∀ g ∈ C, f ≠ g →
    Nat.card {x : K // f x = g x} ≤ q ^ (k - 1)

def claim_1 : Prop :=
  ∀ (p e n k s h : ℕ), p.Prime →
    0 < e → 0 < n → 0 < k → 0 < s → 0 < h →
    Nat.Coprime n s → k < n →
    ∀ (K : Type) [Field K] [Fintype K],
      Nat.card K = (p ^ e) ^ n →
      ∀ eta : K,
        eta ^ (∑ i ∈ Finset.range n, (p ^ e) ^ (s * i)) ≠ (-1 : K) ^ (n * k) →
        IsFqLinear (p ^ e) (Hset (p ^ e) k s h eta) ∧
        IsMRD (p ^ e) n k (Hset (p ^ e) k s h eta)

end Audit.A3075s3
