import Mathlib
import Audit.A3277
import Audit.A3277s4

set_option autoImplicit false

namespace Sub.S3277s4

theorem solution : Audit.A3277.claim_4 ↔ Audit.A3277s4.claim_1 := by
  constructor
  · intro h Z _ _ N hN A B G hA hB hG hC
    have hsub : G ⊆ A.product B := by
      intro p hp
      exact Finset.mem_product.mpr (hG p hp)
    have h2 := h Z A B G N hN hsub (by exact_mod_cast hA) (by exact_mod_cast hB)
      (by exact_mod_cast hC)
    simpa only [sub_eq_add_neg] using h2
  · intro h Z _ _ A B G N hN hsub hA hB hC
    have hG : ∀ p ∈ G, p.1 ∈ A ∧ p.2 ∈ B := by
      intro p hp
      exact Finset.mem_product.mp (hsub hp)
    have h2 := h Z N hN A B G (by exact_mod_cast hA) (by exact_mod_cast hB) hG
      (by exact_mod_cast hC)
    simpa only [sub_eq_add_neg] using h2

end Sub.S3277s4
