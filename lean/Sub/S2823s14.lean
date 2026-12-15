import Mathlib
import Audit.A2823
import Audit.A2823s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s14

theorem solution : Audit.A2823.claim_14 ↔ Audit.A2823s14.claim_1 := by
  have htrace : ∀ {F : Type} [Field F] {k m : ℕ} (M N : Matrix (Fin k) (Fin m) F),
      Audit.A2823.traceProd M N = Audit.A2823s14.traceProd M N := by
    intro F _ k m M N
    simp only [Audit.A2823.traceProd, Audit.A2823s14.traceProd, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
  have hdual : ∀ {F : Type} [Field F] {k m : ℕ}
      (C : Submodule F (Matrix (Fin k) (Fin m) F)),
      Audit.A2823.delsarteDual C = Audit.A2823s14.dualSub C := by
    intro F _ k m C
    ext N
    show (∀ M ∈ C, Audit.A2823.traceProd M N = 0) ↔
      ∀ M ∈ C, Audit.A2823s14.traceProd M N = 0
    constructor
    · intro h M hM
      rw [← htrace M N]
      exact h M hM
    · intro h M hM
      rw [htrace M N]
      exact h M hM
  have hrank : ∀ {F : Type} [Field F] [DecidableEq F] {k m : ℕ}
      (C : Submodule F (Matrix (Fin k) (Fin m) F)) (i : ℕ),
      Audit.A2823.rankDist C i = Audit.A2823s14.rankDist C i := by
    intro F _ _ k m C i
    unfold Audit.A2823.rankDist Audit.A2823s14.rankDist
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun ⟨⟨M, hM⟩, hr⟩ => rfl
      right_inv := fun ⟨M, hM, hr⟩ => rfl
    }
  constructor
  · intro hclaim
    intro F _ _ _ _ k m hk hm C D hfun
    have hall : ∀ i : ℕ, Audit.A2823.rankDist C i = Audit.A2823.rankDist D i := by
      intro i
      have hi := congrFun hfun i
      rw [hrank C i, hrank D i]
      exact hi
    have hres := hclaim F k m hk hm C D hall
    funext i
    have hi := hres i
    rw [← hdual C, ← hdual D, ← hrank, ← hrank]
    exact hi
  · intro hclaim
    intro F _ _ k m hk hm C D hall
    haveI : DecidableEq F := Classical.decEq F
    have hprime : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card (K := F)
    have hfun : (fun i => Audit.A2823s14.rankDist C i) =
        (fun i => Audit.A2823s14.rankDist D i) := by
      funext i
      have hi := hall i
      rw [← hrank C i, ← hrank D i]
      exact hi
    have hres := hclaim F hprime k m hk hm C D hfun
    intro i
    have hi := congrFun hres i
    rw [hrank, hrank, hdual C, hdual D]
    exact hi

end Sub.S2823s14
