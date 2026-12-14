import Mathlib
import Audit.A3222
import Audit.A3222s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3222s65

theorem solution : Audit.A3222.claim_65 ↔ Audit.A3222s65.claim_1 := by
  have h1 : ¬ Audit.A3222s65.claim_1 := by
    intro h
    have h2 := (h ⟨1, 5, 1, 1, 0⟩ ⟨rfl, by norm_num⟩).1
    norm_num at h2
  have h65 : ¬ Audit.A3222.claim_65 := by
    intro h
    have hg : ∀ i : Unit, Audit.A3222.sgGraph (0 : Matrix Unit Unit ℝ) := by
      intro i
      exact ⟨fun j => rfl, fun j l => rfl, fun j l => Or.inl rfl⟩
    have hr : ∀ i : Unit, Audit.A3222.sgRegular (0 : Matrix Unit Unit ℝ)
        ((fun _ : Unit => (0 : ℕ)) i) := by
      intro i j
      simp [Audit.A3222.sgDeg]
    have hcon := h Unit (fun _ => Unit) (fun _ => 0) (fun _ => (0 : ℕ)) hg hr
    have hleft : Audit.A3222.sgSize
        (Audit.A3222.sgCP (fun _ : Unit => (0 : Matrix Unit Unit ℝ))) = 0 := by
      simp [Audit.A3222.sgSize, Audit.A3222.sgDeg, Audit.A3222.sgCP]
    have hcard : Fintype.card (∀ _ : Unit, Unit) = 1 := Fintype.card_unique
    have hk : (∑ _ : Unit, ((0 : ℕ) : ℝ)) = 0 := by simp
    have key := hcon.1
    simp only [hk, hcard, hleft, Nat.cast_zero] at key
    norm_num at key
  exact iff_of_false h65 h1

end Sub.S3222s65
