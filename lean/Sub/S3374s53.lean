import Mathlib
import Audit.A3374
import Audit.A3374s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3374s53

theorem solution : Audit.A3374.claim_53 ↔ Audit.A3374s53.claim_1 := by
  apply iff_of_false
  · intro h
    have hg : Audit.A3374.rdGraph (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        simp
      · intro x y
        simp
      · intro x y hne
        simp at hne
    obtain ⟨h1, -⟩ := h Unit (fun _ => Fin 2) (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => hg) (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    have hb : Audit.A3374.rdEdge (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (Audit.A3374.rdDiff (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)))
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) := (h1 _).mpr rfl
    have hb2 := hb ()
    have hbt : Audit.A3374.rdDiff (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) () = true := by
      decide
    rw [hbt] at hb2
    simp at hb2
  · intro h
    have hβ : ∀ j : ℕ, j < 1 → (fun _ => (1 : ℕ)) j = 0 ∨ (fun _ => (1 : ℕ)) j = 1 :=
      fun _ _ => Or.inr rfl
    have hedge : ∀ j : ℕ, j < 1 →
        (fun _ _ _ => False) j ((fun _ => (0 : ℕ)) j) ((fun _ => (0 : ℕ)) j) → False :=
      fun _ _ hf => hf
    obtain ⟨hiff, -⟩ := h 1 (fun _ _ _ => False) (fun _ => (0 : ℕ)) (fun _ => (1 : ℕ))
      (fun _ => (1 : ℕ)) hβ hedge
    have hR : ∀ j : ℕ, j < 1 →
        Audit.A3374s53.diffCoord (fun _ => (0 : ℕ)) (fun _ => (1 : ℕ)) j = (fun _ => (1 : ℕ)) j := by
      intro j hj
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rfl
    have hA := hiff.mpr hR
    exact (hA 0).2 rfl

end Sub.S3374s53
