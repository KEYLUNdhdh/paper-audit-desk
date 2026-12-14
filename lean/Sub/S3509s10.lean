import Mathlib
import Audit.A3509
import Audit.A3509s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3509s10

theorem solution : Audit.A3509.claim_10 ↔ Audit.A3509s10.claim_1 := by
  refine iff_of_false ?_ ?_
  · intro h
    have h0 := h (ZMod 2) 0 Fin.elim0 linearIndependent_empty_type 0 (by norm_num)
    simp [Audit.A3509.xPoly] at h0
  · intro h
    have h0 := h (ZMod 2) 1 le_rfl (fun _ => 0) (fun l => if l = 0 then Polynomial.X else 0) 0
      (by norm_num) ?_
    · have h1 := h0.1.trans h0.2
      simp [Audit.A3509s10.Xpoly, Audit.A3509s10.Iset] at h1
    · intro l
      cases l with
      | zero => simp
      | succ l =>
        have h1 : 1 ∈ Finset.Ico 1 (2 ^ (l + 1)) := by
          simp only [Finset.mem_Ico, le_refl, true_and]
          exact Nat.one_lt_two_pow (Nat.succ_ne_zero l)
        simp [Finset.prod_eq_zero h1]

end Sub.S3509s10
