import Mathlib
import Audit.A3349
import Audit.A3349s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3349s1

theorem solution : Audit.A3349.claim_1 ↔ Audit.A3349s1.claim_1 := by
  constructor
  · intro _h A _ _
    have aux : ∀ σ τ : Audit.A3349s1.CAlgebraEndomorphism A, σ ≠ τ →
        ∃ y : A, τ.toFun y ≠ σ.toFun y := by
      intro σ τ hne
      by_contra hc
      push_neg at hc
      obtain ⟨sf, s1, sm, ss⟩ := σ
      obtain ⟨tf, t1, tm, ts⟩ := τ
      apply hne
      have hf : sf = tf := funext fun y => (hc y).symm
      subst hf
      rfl
    intro σ τ D
    have key : ∀ x y : A, τ.toFun x = σ.toFun x →
        D.toFun x * (τ.toFun y - σ.toFun y) = 0 := by
      intro x y hx
      have e1 := D.derivation x y
      have e2 := D.derivation y x
      rw [mul_comm y x] at e2
      rw [hx] at e2
      have hxy : D.toFun x * τ.toFun y + σ.toFun x * D.toFun y =
          D.toFun y * σ.toFun x + σ.toFun y * D.toFun x := e1.symm.trans e2
      linear_combination hxy
    refine ⟨fun x hx y => key x y hx, fun hdom hne x hx => ?_⟩
    have hx' : τ.toFun x = σ.toFun x := hx
    obtain ⟨y, hy⟩ := aux σ τ hne
    have hprod := key x y hx'
    have hne0 : τ.toFun y - σ.toFun y ≠ 0 := sub_ne_zero.mpr hy
    haveI := hdom
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact h0
    · exact absurd h0 hne0
  · intro _h A _ _ σ τ D hST
    have key : ∀ x y : A, τ x = σ x → D x * (τ y - σ y) = 0 := by
      intro x y hx
      have e1 := hST x y
      have e2 := hST y x
      rw [mul_comm y x] at e2
      rw [hx] at e2
      have hxy : D x * τ y + σ x * D y = D y * σ x + σ y * D x :=
        e1.symm.trans e2
      linear_combination hxy
    refine ⟨fun x y hx => key x y hx, fun hnd hne x hx => ?_⟩
    have hex : ∃ y : A, τ y ≠ σ y := by
      by_contra hc
      push_neg at hc
      apply hne
      ext y
      exact (hc y).symm
    obtain ⟨y, hy⟩ := hex
    have hprod := key x y hx
    have hne0 : τ y - σ y ≠ 0 := sub_ne_zero.mpr hy
    haveI := hnd
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact h0
    · exact absurd h0 hne0

end Sub.S3349s1
