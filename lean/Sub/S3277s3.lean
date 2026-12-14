import Mathlib
import Audit.A3277
import Audit.A3277s3

set_option autoImplicit false

namespace Sub.S3277s3

theorem solution : Audit.A3277.claim_3 ↔ Audit.A3277s3.claim_1 := by
  constructor
  · intro h Z _ _ N hN A B G hA hB hG hC hD
    have hsub : G ⊆ A.product B := fun p hp => Finset.mem_product.mpr (hG p hp)
    have hA' : A.card ≤ N := by exact_mod_cast hA
    have hB' : B.card ≤ N := by exact_mod_cast hB
    have hC' : (G.image fun ab => ab.1 + ab.2).card ≤ N := by exact_mod_cast hC
    have hD' : (G.image fun ab => ab.1 + 2 • ab.2).card ≤ N := by exact_mod_cast hD
    have hres := h Z A B G N hN hsub hA' hB' hC' hD'
    simpa only [sub_eq_add_neg] using hres
  · intro h Z _ _ A B G N hN hsub hA hB hC hD
    have hG : ∀ p ∈ G, p.1 ∈ A ∧ p.2 ∈ B :=
      fun p hp => Finset.mem_product.mp (hsub hp)
    have hA' : (A.card : ℝ) ≤ N := by exact_mod_cast hA
    have hB' : (B.card : ℝ) ≤ N := by exact_mod_cast hB
    have hC' : ((G.image fun p => p.1 + p.2).card : ℝ) ≤ N := by exact_mod_cast hC
    have hD' : ((G.image fun p => p.1 + (2 : ℕ) • p.2).card : ℝ) ≤ N := by
      exact_mod_cast hD
    have hres := h Z N hN A B G hA' hB' hG hC' hD'
    simpa only [sub_eq_add_neg] using hres

end Sub.S3277s3
