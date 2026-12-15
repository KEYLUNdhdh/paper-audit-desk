import Mathlib
import Audit.A3913
import Audit.A3913s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3913s15

theorem solution : Audit.A3913.claim_15 ↔ Audit.A3913s15.claim_1 := by
  constructor
  · intro h15
    exfalso
    have hs : Audit.A3913.sortedBits (fun _ : Fin 2 => (true : Bool)) (fun _ : Fin 2 => (true : Bool)) := by
      refine ⟨rfl, ?_⟩
      intro i j _ _
      rfl
    have h0 := h15 2 (fun _ : Fin 2 => (true : Bool)) (fun _ : Fin 2 => (true : Bool)) hs ⟨0, by omega⟩
    have ht : (fun _ : Fin 2 => (true : Bool)) ⟨0, by omega⟩ = true := rfl
    have he := h0.mp ht
    have hf : (Audit.A3913.firstBits (fun _ : Fin 2 => (true : Bool)) 1).card = 1 := by decide
    unfold Audit.A3913.entry at he
    change 2 ≤ (Audit.A3913.firstBits (fun _ : Fin 2 => (true : Bool)) 1).card at he
    rw [hf] at he
    omega
  · intro h1
    exfalso
    have hn : Audit.A3913s15.numOnes (fun _ : ℕ => (true : Bool)) 1 = 1 := by decide
    have hc : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 →
        ((fun i j : ℕ => decide (j ≤ Audit.A3913s15.numOnes (fun _ : ℕ => (true : Bool)) i)) i j = true
          ↔ j ≤ Audit.A3913s15.numOnes (fun _ : ℕ => (true : Bool)) i) := by
      intro i j _ _
      simp
    have hsorted : ∀ i : ℕ, 0 < i → i < 2 →
        ((fun _ : ℕ => (true : Bool)) (i + 1) = true → (fun _ : ℕ => (true : Bool)) i = true) := by
      intro i _ _ _
      rfl
    have hres := h1 2 (fun _ : ℕ => (true : Bool)) (fun _ : ℕ => (true : Bool))
      (fun i j : ℕ => decide (j ≤ Audit.A3913s15.numOnes (fun _ : ℕ => (true : Bool)) i))
      hc rfl hsorted 1 (by omega) (by omega)
    have hres2 : (true : Bool) =
        decide (2 ≤ Audit.A3913s15.numOnes (fun _ : ℕ => (true : Bool)) 1) := hres
    rw [hn] at hres2
    simp at hres2

end Sub.S3913s15
