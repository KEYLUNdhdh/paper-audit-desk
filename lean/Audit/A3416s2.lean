import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s2

def RepairWith3 {n : ℕ} (F E : Type*) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)) (i : Fin n) (m : ℕ) : Prop :=
  ∃ Enc : ({j // j ≠ i} → E) →ₗ[F] (Fin m → F),
    ∃ Dec : (Fin m → F) →ₗ[F] E,
      ∀ c ∈ C, Dec (Enc (fun j => c j.1)) = c i
noncomputable def OptimalRepair3 {n : ℕ} (F E : Type*) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)) (i : Fin n) (k : ℕ) : Prop :=
  ∃ d : ℕ, k < d ∧ ∀ R : Finset (Fin n), i ∉ R → R.card = d →
    ∃ m : ℕ, (m : ℚ) * ((d : ℚ) + 1 - (k : ℚ)) =
      (d : ℚ) * (Module.finrank F E : ℚ) ∧ RepairWith3 F E C i m
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ), 0 < n → 0 < k → k ≤ n →
  ∀ (E F : Type*) [Field E] [Field F] [Algebra F E] [Finite E],
    n ≤ Nat.card E →
    ∃ Ω : Fin n → E, Function.Injective Ω ∧
      ∃ S : Finset (Fin n), S.card = Nat.primeCounting (n - k) ∧
        ∀ i ∈ S, OptimalRepair3 F E
          (Submodule.span E (Set.range fun t : Fin k => fun j => Ω j ^ (t : ℕ))) i k

end Audit.A3416s2
