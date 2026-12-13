import Mathlib

set_option autoImplicit false

namespace Audit.A3075s3

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def Hcode {K : Type} [Field K] (q s k : ℕ) (η : K) (h : ℕ) : Set (K → K) :=
  {f | ∃ a : ℕ → K, ∀ x : K, f x =
    (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) + η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def NormVal {K : Type} [Field K] (q s n : ℕ) (η : K) : K :=
  η ^ (∑ i ∈ Finset.range n, (q ^ s) ^ i)

def IsMRD {K : Type} [Field K] (q n k : ℕ) (P : Subfield K) (C : Set (K → K)) : Prop :=
  (∀ a : P, ∀ f ∈ C, ∀ g ∈ C, (fun x => (a : K) * f x + g x) ∈ C) ∧
  Nat.card C = q ^ (n * k) ∧
  (∀ f ∈ C, f ≠ 0 → Nat.card {x : K // f x = 0} ≤ q ^ (k - 1))

def claim_1 : Prop :=
  ∀ (q n k s h : ℕ), IsPrimePower q → 0 < n → 0 < k → 0 < s → 0 < h →
  Nat.Coprime n s → k < n →
  ∀ (K : Type) [Field K] [Fintype K], Nat.card K = q ^ n →
  ∀ (P : Subfield K), Nat.card P = q →
  ∀ η : K, NormVal q s n η ≠ (-1) ^ (n * k) →
  IsMRD q n k P (Hcode q s k η h)

end Audit.A3075s3
