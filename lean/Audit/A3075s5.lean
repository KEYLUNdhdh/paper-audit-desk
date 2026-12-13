import Mathlib

set_option autoImplicit false

namespace Audit.A3075s5

def frobPowQ {K : Type*} [Field K] (q n : ℕ) (r : ℤ) (x : K) : K :=
  x ^ (q ^ (r % (n : ℤ)).toNat)

def qExpDiff (q n : ℕ) (a b : ℤ) : ℤ :=
  ((q ^ (a % (n : ℤ)).toNat : ℕ) : ℤ) - ((q ^ (b % (n : ℤ)).toNat : ℕ) : ℤ)

def normToSubfield {K : Type*} [Field K] (q s n : ℕ) (η : K) : K :=
  ∏ i ∈ Finset.range n, η ^ (q ^ (s * i))

def hCode {K : Type*} [Field K] (q k s g : ℕ) (η : K) : Set (K → K) :=
  { f | ∃ a : ℕ → K, f = fun x => (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) + η * (a 0) ^ (q ^ g) * x ^ (q ^ (s * k)) }

def isPermQPoly {K : Type*} [Field K] (q n : ℕ) (L : K → K) : Prop :=
  Function.Bijective L ∧ ∃ a : ℕ → K, L = fun x => ∑ i ∈ Finset.range n, a i * x ^ (q ^ i)

def codesEquivalent {K : Type*} [Field K] (q n : ℕ) (C C' : Set (K → K)) : Prop :=
  ∃ L1 L2 : K → K, isPermQPoly q n L1 ∧ isPermQPoly q n L2 ∧
    ∃ ρ : K ≃+* K, C' = (fun f => fun x => L1 (ρ (f (ρ.symm (L2 x))))) '' C

def claim_1 : Prop :=
  ∀ (q n k s t g h : ℕ) (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] (η θ : K),
    (∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ p ^ m = q) →
    Fintype.card F = q →
    Module.finrank F K = n →
    0 < n → 0 < k → 0 < s → 0 < t → 0 < g → 0 < h →
    Nat.gcd n s = 1 → Nat.gcd n t = 1 →
    2 ≤ k → k ≤ n - 2 →
    normToSubfield q s n η ≠ (-1 : K) ^ (n * k) →
    normToSubfield q t n θ ≠ (-1 : K) ^ (n * k) →
    (codesEquivalent q n (hCode q k s g η) (hCode q k t h θ) ↔
      ((s % n = t % n ∧ g % n = h % n ∧
        ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ ∃ ρ : K ≃+* K, ∃ r : ℤ,
          θ * c ^ (((q ^ h : ℕ) : ℤ) - 1) * d ^ (qExpDiff q n (r + (h : ℤ)) (r + ((s * k : ℕ) : ℤ))) = frobPowQ q n r (ρ η)) ∨
       ((s : ℤ) % (n : ℤ) = (-(t : ℤ)) % (n : ℤ) ∧ (g : ℤ) % (n : ℤ) = (-(h : ℤ)) % (n : ℤ) ∧
        ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ ∃ ρ : K ≃+* K, ∃ r : ℤ,
          c ^ (((q ^ g : ℕ) : ℤ) - 1) * d ^ (qExpDiff q n (r + (g : ℤ)) (r + ((s * k : ℕ) : ℤ))) = frobPowQ q n r (ρ η) * θ ^ (q ^ (s * k)))))

end Audit.A3075s5
