import Mathlib
import Audit.A3683
import Audit.A3683s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3683s1

theorem solution : Audit.A3683.claim_1 ↔ Audit.A3683s1.claim_1 := by
  have hper : ∀ (n : ℕ) (M : Fin n → Fin n → ℂ),
      Matrix.permanent M = Audit.A3683s1.perMat M := by
    intro n M
    unfold Matrix.permanent Audit.A3683s1.perMat
    apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
    intro σ
    apply Fintype.prod_equiv σ
    intro i
    simp
  have key : ∀ (n : ℕ) (v : Fin n → ℂ),
      (Matrix.permanent (fun i j => v i * star (v j)) =
        (Nat.factorial n : ℂ) * ∏ i, (Complex.normSq (v i) : ℂ)) ↔
      (Audit.A3683s1.perMat (fun i j => v i * star (v j)) =
        (Nat.factorial n : ℂ) * ∏ i, ((‖v i‖ ^ 2 : ℝ) : ℂ)) := by
    intro n v
    rw [hper n (fun i j => v i * star (v j))]
    have hprod : (∏ i, (Complex.normSq (v i) : ℂ)) =
        ∏ i, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Complex.normSq_eq_norm_sq]
    rw [hprod]
  exact ⟨fun h n v => (key n v).mp (h n v), fun h n v => (key n v).mpr (h n v)⟩

end Sub.S3683s1
