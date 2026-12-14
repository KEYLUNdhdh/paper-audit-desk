import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s3

def RSCode {K : Type} [Field K] (k n : ℕ) (α : Fin n → K) : Set (Fin n → K) :=
  {c | ∃ f : Polynomial K, f.degree < (k : WithBot ℕ) ∧ ∀ i, c i = Polynomial.eval (α i) f}

def IsPrimeCongruentOne (s p : ℕ) : Prop :=
  Nat.Prime p ∧ p ≡ 1 [MOD s]

def EnumeratesPrimesCongruentOne (s : ℕ) (pseq : ℕ → ℕ) : Prop :=
  StrictMono pseq ∧ (∀ i, IsPrimeCongruentOne s (pseq i)) ∧
    ∀ q, IsPrimeCongruentOne s q → ∃ i, pseq i = q

def AchievesCutSetBound (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [Algebra (ZMod ℓ) K]
    (k n d : ℕ) (pseq : ℕ → ℕ) (α : Fin n → K) : Prop :=
  ∀ (i : Fin n) (R : Finset (Fin n)), i ∉ R → R.card = d →
    (((d * pseq i.val *
      Module.finrank (ZMod ℓ)
        ↥(IntermediateField.adjoin (ZMod ℓ) (α '' {j | j ≠ i}))) : ℕ) : ℚ) =
        ((d * Module.finrank (ZMod ℓ) K : ℕ) : ℚ) / ((d + 1 - k : ℕ) : ℚ) ∧
      ∃ φ : (Fin n → K) → (Fin n → ↥(IntermediateField.adjoin (ZMod ℓ) (α '' {j | j ≠ i}))),
        ∀ c ∈ RSCode k n α, ∀ c' ∈ RSCode k n α,
          (∀ j ∈ R, φ c j = φ c' j) → c i = c' i

def IsMSRCodeWithRepairDegree (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [Algebra (ZMod ℓ) K]
    (k n d : ℕ) (pseq : ℕ → ℕ) (α : Fin n → K) : Prop :=
  AchievesCutSetBound ℓ k n d pseq α

def claim_1 : Prop :=
  ∀ (k n d : ℕ), 0 < k → 0 < n → 0 < d → k < d → d < n →
    ∀ (s : ℕ), s = d - k + 1 →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [Algebra (ZMod ℓ) K]
        (pseq : ℕ → ℕ) (α : Fin n → K),
        EnumeratesPrimesCongruentOne s pseq →
        Function.Injective α →
        (∀ i : Fin n,
          Module.finrank (ZMod ℓ) ↥(IntermediateField.adjoin (ZMod ℓ) {α i}) = pseq i.val) →
        (∀ i : Fin n,
          Module.finrank (ZMod ℓ)
              ↥(IntermediateField.adjoin (ZMod ℓ) (α '' {j | j ≠ i})) =
            ∏ j ∈ Finset.univ.erase i, pseq j.val) →
        Module.finrank ↥(IntermediateField.adjoin (ZMod ℓ) (Set.range α)) K = s →
        Module.finrank (ZMod ℓ) K = s * ∏ i : Fin n, pseq i.val →
        AchievesCutSetBound ℓ k n d pseq α ∧ IsMSRCodeWithRepairDegree ℓ k n d pseq α

end Audit.A3416s3
