import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s6

def RepairWith6 {n : ℕ} (F E : Type*) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)) (i : Fin n) (m : ℕ) : Prop :=
  ∃ Enc : ({j // j ≠ i} → E) →ₗ[F] (Fin m → F),
    ∃ Dec : (Fin m → F) →ₗ[F] E,
      ∀ c ∈ C, Dec (Enc (fun j => c j.1)) = c i
noncomputable def AchievesCutSet6 {n : ℕ} (F E : Type*) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)) (k d : ℕ) : Prop :=
  ∀ (i : Fin n) (R : Finset (Fin n)), i ∉ R → R.card = d →
    ∃ m : ℕ, m * (d + 1 - k) = d * Module.finrank F E ∧ RepairWith6 F E C i m
noncomputable def claim_1 : Prop :=
  ∀ (q n k d l : ℕ), 0 < q → 0 < n → 0 < k → k + 1 ≤ d → d ≤ n - 1 →
  ∀ (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] [Finite E],
    Nat.card F = q → Module.finrank F E = l →
    ∀ C : Submodule E (Fin n → E),
      Module.finrank E C = k →
      (∀ S : Finset (Fin n), S.card = k → ∀ c ∈ C, (∀ i ∈ S, c i = 0) → c = 0) →
      AchievesCutSet6 F E C k d →
      l ≥ ∏ i ∈ Finset.range (k - 1), Nat.nth Nat.Prime i

end Audit.A3416s6
