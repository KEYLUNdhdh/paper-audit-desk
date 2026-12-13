import Mathlib
import Audit.A3036
import Audit.A3036s11

set_option autoImplicit false

namespace Sub.S3036s11

theorem solution : Audit.A3036.claim_11 ↔ Audit.A3036s11.claim_1 := by
  constructor
  · intro h n hn ι Nprime di d psiPrime lam psi_i hlam heq
    exact h lam psi_i _ hlam heq
  · intro h lam psi S hlam heq
    have hsum : (∑ j' ∈ ({⟨⟩} : Finset Unit), (1 / Real.sqrt ((1 : ℝ) * (fun _ => (1 : ℝ)) j')) * (fun _ => S) j') = S := by
      simp
    have hres := h 1 (by norm_num) Unit ({⟨⟩} : Finset Unit) 1 (fun _ => 1) (fun _ => S) lam psi hlam (by rw [hsum]; exact heq)
    rw [hsum] at hres
    exact hres

end Sub.S3036s11
