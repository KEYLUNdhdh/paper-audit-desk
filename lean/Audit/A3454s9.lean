import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s9

noncomputable def hammingWeight {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F) : ℕ :=
  Nat.card {i : Fin n // v i ≠ 0}

def IsEuclideanLCDMDS {F : Type*} [Field F] (n k : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧
  (∀ v : Fin n → F, v ∈ C →
    (∀ c : Fin n → F, c ∈ C → ∑ i : Fin n, v i * c i = 0) → v = 0) ∧
  (∀ v : Fin n → F, v ∈ C → v ≠ 0 → n + 1 - k ≤ hammingWeight v)

def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Type*) [Field F] [Fintype F],
    p.Prime → 0 < m → CharP F p → Fintype.card F = p ^ m →
    ∀ n k : ℕ, k ≤ n → n ≤ p ^ m + 1 →
      (p = 2 → k ≤ p ^ m - 2) →
      (Odd p → k ≤ (p ^ m - 3) / 2) →
      (∃ C : Submodule F (Fin n → F), IsEuclideanLCDMDS n k C) ∧
      (∃ C : Submodule F (Fin n → F), IsEuclideanLCDMDS n (n - k) C)

end Audit.A3454s9
