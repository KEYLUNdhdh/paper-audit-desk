import Mathlib
import Audit.A3506
import Audit.A3506s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s8

theorem solution : Audit.A3506.claim_8 ↔ Audit.A3506s8.claim_1 := by
  have hdeg : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (v : Fin n),
      Audit.A3506.degOf T v = Audit.A3506s8.degv n T v := by
    intro n T v
    classical
    simp [Audit.A3506.degOf, Audit.A3506s8.degv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hV1 : ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
      Audit.A3506s8.V1set n T = Finset.univ.filter (fun v => Audit.A3506.degOf T v = 1) := by
    intro n T
    apply Finset.ext
    intro v
    simp only [Audit.A3506s8.V1set, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdeg n T v]
  have hV3 : ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
      Audit.A3506s8.V3set n T = Finset.univ.filter (fun v => 3 ≤ Audit.A3506.degOf T v) := by
    intro n T
    apply Finset.ext
    intro v
    simp only [Audit.A3506s8.V3set, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdeg n T v]
  constructor
  · intro h n T hT hn
    have h8 := h n T hT hn
    rw [hV1 n T, hV3 n T]
    omega
  · intro h n T hT hn
    have h1 := h n T hT hn
    rw [hV1 n T, hV3 n T] at h1
    omega

end Sub.S3506s8
