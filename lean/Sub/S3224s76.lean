import Mathlib
import Audit.A3224
import Audit.A3224s76

set_option autoImplicit false

namespace Sub.S3224s76

theorem solution : Audit.A3224.claim_76 ↔ Audit.A3224s76.claim_1 := by
  apply iff_of_false
  · intro h
    have h2 := h 1 1 Nat.one_pos Nat.one_pos (by norm_num)
      (fun i hi hi2 => by omega)
    have h3 := h2.1
    norm_num at h3
  · intro h
    have h2 := h 1 0 ⟨by norm_num, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    have h3 := h2.1
    norm_num at h3

end Sub.S3224s76
