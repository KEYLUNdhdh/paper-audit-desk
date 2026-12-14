import Mathlib
import Audit.A3636
import Audit.A3636s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s53

theorem solution : Audit.A3636.claim_53 ↔ Audit.A3636s53.claim_1 := by
  have hne : (0 : Fin 2) ≠ 1 := by
    intro hh
    have hv := congrArg Fin.val hh
    simp at hv
  have h53 : ¬ Audit.A3636.claim_53 := by
    intro h
    have hg : ∀ i : Fin 1, Audit.A3636.rdGraph ((0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      intro i
      constructor
      · intro x
        simp
      · intro x y
        simp
      · intro x y hy
        simp at hy
    obtain ⟨h1, -⟩ := h (Fin 1) (fun _ => Fin 2) (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) hg (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    have hedge := (h1 (Audit.A3636.rdDiff (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => (1 : Fin 2)))).mpr rfl
    have hd : Audit.A3636.rdDiff (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => (1 : Fin 2)) 0 = true := by
      unfold Audit.A3636.rdDiff
      simp [hne]
    have h0 := hedge 0
    rw [hd] at h0
    simp at h0
  have h1claim : ¬ Audit.A3636s53.claim_1 := by
    intro h
    obtain ⟨hiff, -⟩ := h 1 (fun _ => Fin 2) (fun _ _ _ => False) (fun _ _ _ hf => hf) (fun _ _ hf => hf) (fun _ => 1) (fun _ => Or.inr rfl) (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    have hdiff : Audit.A3636s53.diffVec (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => (1 : Fin 2)) = (fun _ => 1) := by
      funext j
      simp [Audit.A3636s53.diffVec, hne]
    have hneps := hiff.mpr ⟨fun j => by rw [hdiff], hdiff⟩
    have hfalse : False := (hneps 0).2 rfl
    exact hfalse
  exact ⟨fun h => absurd h h53, fun h => absurd h h1claim⟩

end Sub.S3636s53
