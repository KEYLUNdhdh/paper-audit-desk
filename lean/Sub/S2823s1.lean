import Mathlib
import Audit.A2823
import Audit.A2823s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s1

theorem solution : Audit.A2823.claim_1 ↔ Audit.A2823s1.claim_1 := by
  have htr : ∀ {F : Type} [Field F] {k m : ℕ}
      (M N : Matrix (Fin k) (Fin m) F),
      Audit.A2823.traceProd M N = Audit.A2823s1.traceProd M N := by
    intro F _ k m M N
    simp [Audit.A2823.traceProd, Audit.A2823s1.traceProd, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.transpose_apply]
  have hd : ∀ {F : Type} [Field F] {k m : ℕ}
      (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      Audit.A2823.delsarteDual C = Audit.A2823s1.dualSub C := by
    intro F _ k m C
    ext N
    change (∀ M ∈ C, Audit.A2823.traceProd M N = 0) ↔ ∀ M ∈ C, Audit.A2823s1.traceProd M N = 0
    simp [htr]
  constructor
  · intro hA F _ _ _ _hp k m hk hm C D
    have h := hA F k m hk hm C D
    simp only [hd] at h
    exact h
  · intro hB F _ _ k m hk hm C D
    classical
    have hp : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
    have h := hB F hp k m hk hm C D
    simp only [← hd] at h
    exact h

end Sub.S2823s1
