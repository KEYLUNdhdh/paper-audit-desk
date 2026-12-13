import Mathlib
import Audit.A2889
import Audit.A2889s19

set_option autoImplicit false

namespace Sub.S2889s19

theorem solution : Audit.A2889.claim_19 ↔ Audit.A2889s19.claim_1 := by
  apply iff_of_false
  · exact Audit.A2889.refute_claim_19
  · intro h
    have h5 := h 5 4 6 ⟨by norm_num, 5, 1, by norm_num, by norm_num, by norm_num⟩
      ⟨1, by norm_num, by norm_num, by decide, Or.inl (by norm_num)⟩
      (by norm_num) (by norm_num)
    obtain ⟨F, _, _, _, _, σ, _, C, D, hC, _, _⟩ := h5.1
    have hb : Module.finrank F C ≤ 4 := by
      have hle := Submodule.finrank_mono (le_top : C ≤ ⊤)
      simpa using hle
    have hbz : (Module.finrank F C : ℤ) ≤ 4 := by exact_mod_cast hb
    have hc := hC.1
    omega

end Sub.S2889s19
