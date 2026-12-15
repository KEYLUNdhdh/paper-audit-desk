import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s5

noncomputable def claim_1 : Prop :=
  ∀ (q k m : Nat) (F E : Type) [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E] [FiniteDimensional F E],
    0 < k → 0 < m → (∃ p n : Nat, Nat.Prime p ∧ 0 < n ∧ q = p ^ n) →
    Fintype.card F = q → Module.finrank F E = m →
    ∀ (e : (Fin m →₀ F) ≃ₗ[F] E),
      ∃! (e' : (Fin m →₀ F) ≃ₗ[F] E),
        ∀ i j : Fin m,
          Algebra.trace F E (e' (Finsupp.single i 1) * e (Finsupp.single j 1)) =
            if i = j then (1 : F) else 0

end Audit.A2823s5
