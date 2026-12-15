import Mathlib
import Audit.A2697
import Audit.A2697s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2697s9

theorem solution : Audit.A2697.claim_9 ↔ Audit.A2697s9.claim_1 := by
  constructor
  · intro h9
    intro B instA instG hdist a b c
    have ha0 : ∀ x : B, x * (0 : B) = x := by
      intro x
      have h := hdist x 0 0
      simp only [add_zero] at h
      exact (add_left_cancel h).symm
    have h01 : (0 : B) = 1 := by
      have h := ha0 1
      simpa using h
    have hb : Audit.A2697.isBraceMul (· * · : B → B → B) := by
      unfold Audit.A2697.isBraceMul
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x
        show (0 : B) * x = x
        rw [h01]
        exact one_mul x
      · intro x
        show x * (0 : B) = x
        exact ha0 x
      · intro x y z
        show (x * y) * z = x * (y * z)
        exact mul_assoc x y z
      · intro x
        refine ⟨x⁻¹ * (0 : B), ?_⟩
        show x * (x⁻¹ * (0 : B)) = (0 : B)
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      · intro x y z
        show x * (y + z) + x = x * y + x * z
        exact hdist x y z
    have hmain : ∀ x y z : B, Audit.A2697s9.lam (x * y) z =
        Audit.A2697s9.lam x (Audit.A2697s9.lam y z) :=
      fun x y z => h9 B (· * ·) hb x y z
    have hlamAdd : ∀ x y : B, x + Audit.A2697s9.lam x y = x * y := by
      intro x y
      show x + (x * y - x) = x * y
      abel
    refine ⟨hmain a b c, hlamAdd a b, ?_, ?_⟩
    · have hcomp : Audit.A2697s9.lam a ∘ Audit.A2697s9.lam b =
          Audit.A2697s9.lam (a * b) :=
        funext fun x => (hmain a b x).symm
      rw [hlamAdd a b, hcomp]
    · intro g h
      have hcomp : Audit.A2697s9.lam g ∘ Audit.A2697s9.lam h =
          Audit.A2697s9.lam (g * h) :=
        funext fun x => (hmain g h x).symm
      rw [hlamAdd g h, hcomp]
  · intro h1
    intro B instA mul hb a b c
    unfold Audit.A2697.isBraceMul at hb
    obtain ⟨h0a, ha0, hassoc, hvex, hdist⟩ := hb
    show mul (mul a b) c - mul a b = mul a (mul b c - b) - a
    rw [hassoc a b c]
    have h2 : mul a b + mul a (-b) = a + a := by
      have h := hdist a b (-b)
      simp only [add_neg_cancel, ha0] at h
      exact h.symm
    have hneg : mul a (-b) = a + a - mul a b := by
      rw [← h2]
      abel
    have h1d : mul a (mul b c + -b) + a = mul a (mul b c) + mul a (-b) :=
      hdist a (mul b c) (-b)
    have hW : mul a (mul b c + -b) = mul a (mul b c) + mul a (-b) - a := by
      rw [← h1d]
      abel
    have hW2 : mul a (mul b c - b) = mul a (mul b c) + mul a (-b) - a := by
      rw [sub_eq_add_neg (mul b c) b]
      exact hW
    rw [hW2, hneg]
    abel

end Sub.S2697s9
