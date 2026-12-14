import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s8

def hamWeight {K : Type*} [Zero K] [DecidableEq K] {n : ℕ} (c : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

def twistedCode {K : Type*} [Field K] (n k t h : ℕ)
    (α : Fin n → K) (v : Fin n → K) (η : K) : Set (Fin n → K) :=
  {y | ∃ a : Fin k → K,
    y = fun j => v j *
      ((∑ i : Fin k, a i * (α j) ^ (i : ℕ)) +
        η * (if hh : h < k then a ⟨h, hh⟩ else 0) * (α j) ^ (k - 1 + t))}

def dualCode {K : Type*} [Field K] {n : ℕ} (C : Set (Fin n → K)) : Set (Fin n → K) :=
  {c | ∀ d ∈ C, ∑ i : Fin n, c i * d i = 0}

def isMDSZero {K : Type*} [Field K] [DecidableEq K] {n k : ℕ} (C : Set (Fin n → K)) : Prop :=
  (∀ c ∈ C, c ≠ 0 → (n : ℤ) + 1 - (k : ℤ) ≤ (hamWeight c : ℤ)) ∧
    ∃ c ∈ C, c ≠ 0 ∧ (hamWeight c : ℤ) = (n : ℤ) + 1 - (k : ℤ)

def isSelfDualMDS {K : Type*} [Field K] [DecidableEq K] (n k t h : ℕ)
    (α : Fin n → K) (v : Fin n → K) (η : K) : Prop :=
  twistedCode n k t h α v η = dualCode (twistedCode n k t h α v η) ∧
    isMDSZero (n := n) (k := k) (twistedCode n k t h α v η)

def claim_1 : Prop :=
  ∀ (s m t : ℕ) (K : Type*) [Field K] [Fintype K] [DecidableEq K] (S : Subfield K),
    0 < s → 0 < m → 0 < t → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
    Fintype.card K = 2 ^ m →
    Nat.card S = 2 ^ s →
    ∀ (α : Fin (2 ^ s) → K), Function.Injective α →
      (∀ x : K, x ∈ S ↔ ∃ i : Fin (2 ^ s), α i = x) →
      ∀ (v : Fin (2 ^ s) → K), (∀ i : Fin (2 ^ s), v i ≠ 0) →
        (∀ i : Fin (2 ^ s),
          v i = ∑ j ∈ Finset.univ \ {i}, ((α i - α j) ^ (2 ^ (m - 1)))⁻¹) →
        ∀ η : K, η ≠ 0 → η ∉ S →
          isSelfDualMDS (2 ^ s) (2 ^ (s - 1)) t (2 ^ (s - 1) - t) α v η

end Audit.A3782s8
