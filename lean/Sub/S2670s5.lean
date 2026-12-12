import Mathlib
import Audit.A2670
import Audit.A2670s5

set_option autoImplicit false

namespace Sub.S2670s5

theorem solution : Audit.A2670.claim_5 ↔ Audit.A2670s5.claim_1 := by
  constructor
  · intro _
    intro α instF Y Xseq Nseq Gseq lam mu hmu k
    have hmu_ne : mu ≠ 0 := ne_of_gt hmu
    have h2mu_ne : (2 : ℝ) * mu ≠ 0 := mul_ne_zero two_ne_zero hmu_ne
    have hconst : ∀ s : α → ℝ,
        lam * Audit.A2670s5.l1Norm s + mu / 2 * Audit.A2670s5.frobNormSq (s - (Y - Xseq (k + 1) - Nseq k + fun i => Gseq k i / mu)) =
        (lam * Audit.A2670s5.l1Norm s + Audit.A2670s5.innerProd (Gseq k) (Y - Xseq (k + 1) - s - Nseq k) + mu / 2 * Audit.A2670s5.frobNormSq (Y - Xseq (k + 1) - s - Nseq k)) + ∑ i, (Gseq k i) ^ 2 / (2 * mu) := by
      intro s
      unfold Audit.A2670s5.l1Norm Audit.A2670s5.innerProd Audit.A2670s5.frobNormSq
      simp only [Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hmu_ne, h2mu_ne]
      ring
    ext s
    unfold Audit.A2670s5.argminSet
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h t
      have ht := h t
      rw [hconst s, hconst t]
      linarith
    · intro h t
      have ht := h t
      rw [hconst s, hconst t] at ht
      linarith
  · intro _
    exact Audit.A2670.prove_claim_5

end Sub.S2670s5
