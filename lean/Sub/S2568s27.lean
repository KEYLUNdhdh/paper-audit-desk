import Mathlib
import Audit.A2568
import Audit.A2568s27

set_option autoImplicit false

namespace Sub.S2568s27

theorem solution : Audit.A2568.claim_27 ↔ Audit.A2568s27.claim_1 := by
  have h2 : ¬ Audit.A2568s27.claim_1 := by
    intro h
    obtain ⟨k, hk, _⟩ := h 12 (by norm_num) 1 0 (by simp) (by simp)
    have hpos : (0 : ℝ) < (k : ℝ) := by rw [hk]; norm_num
    have hlt : (k : ℝ) < 1 := by rw [hk]; norm_num
    have hr : 0 < k := by exact_mod_cast hpos
    have hu : k < 1 := by exact_mod_cast hlt
    omega
  constructor
  · intro h
    exact (Audit.A2568.refute_claim_27 h).elim
  · intro h
    exact (h2 h).elim

end Sub.S2568s27
