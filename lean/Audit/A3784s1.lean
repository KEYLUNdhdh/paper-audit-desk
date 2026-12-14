import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s1

def evalTwisted {F : Type*} [Field F] (k t h : ℕ) (η : F) (a : ℕ → F) (x : F) : F :=
  (∑ i ∈ Finset.range k, a i * x ^ i) + η * a h * x ^ (k - 1 + t)

def tgrsCode {F : Type*} [Field F] {n : ℕ} (k t h : ℕ) (η : F)
    (α v : Fin n → F) : Set (Fin n → F) :=
  {w | ∃ a : ℕ → F, ∀ i, w i = v i * evalTwisted k t h η a (α i)}

def dualCode {F : Type*} [Field F] {n : ℕ} (S : Set (Fin n → F)) : Set (Fin n → F) :=
  {w | ∀ c ∈ S, ∑ i, w i * c i = 0}

def hammingWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

def isMinDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (S : Set (Fin n → F)) (d : ℕ) : Prop :=
  (∃ c ∈ S, c ≠ 0 ∧ hammingWeight c = d) ∧
    ∀ c ∈ S, c ≠ 0 → d ≤ hammingWeight c

def isMMDS {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (S : Set (Fin n → F)) (k m0 : ℕ) : Prop :=
  ∃ d d' : ℕ, isMinDist S d ∧ isMinDist (dualCode S) d' ∧
    ((n : ℤ) + 1 - (k : ℤ) - (d : ℤ) = (m0 : ℤ)) ∧
    ((n : ℤ) + 1 - ((n : ℤ) - (k : ℤ)) - (d' : ℤ) = (m0 : ℤ))

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
    ∀ k s m t : ℕ,
      0 < k → 0 < s → 0 < m → 0 < t → s ∣ m → t ≤ 2 ^ (s - 1) - 2 →
      Nat.card F = 2 ^ m →
      ∀ η : F, η ≠ 0 →
      ∀ α : Fin (2 ^ s) → F, Function.Injective α →
        (∃ K : Subfield F, ∀ x : F, x ∈ K ↔ ∃ i, α i = x) →
        ∀ v : Fin (2 ^ s) → F,
          (∀ i, v i =
            ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
              (α i - α j) ^ (-(2 ^ (m - 1) : ℤ))) →
          let C := tgrsCode (2 ^ (s - 1)) t (2 ^ (s - 1) - t) η α v
          C = dualCode C ∧ isMMDS C (2 ^ (s - 1)) m ∧ m ≤ t

end Audit.A3784s1
