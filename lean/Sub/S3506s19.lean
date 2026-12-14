import Mathlib
import Audit.A3506
import Audit.A3506s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s19

theorem solution : Audit.A3506.claim_19 ↔ Audit.A3506s19.claim_1 := by
  have h19 : ∀ (N : ℕ) (p : ℝ), (∑ t : Finset (Fin N), p ^ t.card * (1 - p) ^ (N - t.card)) = 1 := by
    intro N p
    calc (∑ t : Finset (Fin N), p ^ t.card * (1 - p) ^ (N - t.card))
        = ∑ t ∈ Finset.univ.powerset, (∏ _x ∈ t, p) * (∏ _x ∈ Finset.univ \ t, (1 - p)) := by
          rw [Finset.powerset_univ]
          apply Finset.sum_congr rfl
          intro t _
          have hc : (Finset.univ \ t).card = N - t.card := by
            rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
          rw [Finset.prod_const, Finset.prod_const, hc]
      _ = ∏ _x ∈ (Finset.univ : Finset (Fin N)), (p + (1 - p)) :=
          (Finset.prod_add (fun _ : Fin N => p) (fun _ : Fin N => (1 - p)) Finset.univ).symm
      _ = 1 := by
          rw [show p + (1 - p) = (1 : ℝ) by ring]
          simp
  have h1 : ∀ (N : ℕ) (p : ℝ), Finset.sum (Finset.range (N + 1)) (fun k => (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)) = 1 := by
    intro N p
    have h : (p + (1 - p)) ^ N = Finset.sum (Finset.range (N + 1)) (fun k => (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [← h, show p + (1 - p) = (1 : ℝ) by ring]
    simp
  unfold Audit.A3506.claim_19 Audit.A3506s19.claim_1
  constructor
  · intro _ N p _ _
    exact h1 N p
  · intro _ N p
    exact h19 N p

end Sub.S3506s19
