import Mathlib
import Audit.A3222
import Audit.A3222s53

set_option autoImplicit false

namespace Sub.S3222s53

theorem solution : Audit.A3222.claim_53 ↔ Audit.A3222s53.claim_1 := by
  constructor
  · intro h
    exfalso
    have hg : ∀ i : Unit,
        Audit.A3222.rdGraph ((fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) i) := by
      intro i
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rfl
      · intro x y
        rfl
      · intro x y hne
        exact (hne (Matrix.zero_apply x y)).elim
    obtain ⟨h1, -⟩ := h Unit (fun _ => Fin 2)
      (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) hg
      (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    have hb : Audit.A3222.rdDiff (I := Unit) (X := fun _ => Fin 2)
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) = (fun _ => true) := by
      funext i
      rfl
    have he := (h1 (fun _ => true)).mpr hb
    have hc := he Unit.unit
    simp at hc
  · intro h
    exfalso
    have hβ : ∀ j : ℕ, j < 0 → (fun _ => 1) j = 0 ∨ (fun _ => 1) j = 1 := by
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    have hir : ∀ j : ℕ, j < 0 →
        (fun _ _ _ => False) j ((fun _ => 0) j) ((fun _ => 0) j) → False := by
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    obtain ⟨h1, -⟩ := h 0 (fun _ _ _ => False) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) hβ hir
    have hr : ∀ j : ℕ, j < 0 →
        Audit.A3222s53.diffCoord (fun _ => 0) (fun _ => 0) j = (fun _ => 1) j := by
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    have ha := h1.mpr hr
    have hc := (ha 0).2 rfl
    exact hc

end Sub.S3222s53
