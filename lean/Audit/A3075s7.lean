import Mathlib

set_option autoImplicit false

namespace Audit.A3075s7

def evalQ {K : Type} [Field K] (q n : Nat) (f : Fin n → K) (x : K) : K :=
  ∑ i, f i * x ^ (q ^ i.val)

def monomialCoeff {K : Type} [Zero K] {n : Nat} (hn : 0 < n) (a : K) : Fin n → K :=
  fun j => if j.val = 0 then a else 0

def univSupport {K : Type} [Zero K] {n : Nat} (C : Set (Fin n → K)) : Set (Fin n) :=
  {i | ∃ f ∈ C, f i ≠ 0}

def indepSupport {K : Type} [Zero K] {n : Nat} (B : Finset (Fin n)) (C : Set (Fin n → K)) : Prop :=
  ∃ h : Fin n → K → K, (∀ i, Function.Bijective (h i)) ∧ ∀ a : K,
    (fun j => if j ∈ B then h j a else 0) ∈ C

def supportPow {n : Nat} (A : Set (Fin n)) (B : Finset (Fin n)) : Set (Fin n) :=
  {k | ∃! p : Fin n × Fin n, p.1 ∈ A ∧ p.2 ∈ B ∧ k.val % n = (p.1.val + p.2.val) % n}

def equivByTau {K : Type} [Field K] (q n : Nat) (C1 C2 : Set (Fin n → K))
    (τ : (Fin n → K) → (Fin n → K)) : Prop :=
  ∃ L1 L2 : Fin n → K, ∃ ρ : K ≃+* K,
    Function.Bijective (evalQ q n L1) ∧ Function.Bijective (evalQ q n L2) ∧
    (∀ f x, evalQ q n (τ f) x =
      evalQ q n L1 (evalQ q n (fun i => ρ (f i)) (evalQ q n L2 x))) ∧
    τ '' C1 = C2

def claim_1 : Prop :=
  ∀ (q n : Nat) (K : Type) [Field K] [Fintype K] (hn : 0 < n),
    (∃ p m : Nat, Nat.Prime p ∧ 0 < m ∧ q = p ^ m) →
    Fintype.card K = q ^ n →
    ∀ C1 C2 : Set (Fin n → K), ∀ τ : (Fin n → K) → (Fin n → K),
      equivByTau q n C1 C2 τ →
      ∀ B : Finset (Fin n), indepSupport B C1 →
        supportPow
          (univSupport ((fun a => τ (monomialCoeff hn a)) '' Set.univ)) B ⊆
          univSupport C2

end Audit.A3075s7
