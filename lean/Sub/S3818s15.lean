import Mathlib
import Audit.A3818
import Audit.A3818s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3818s15

theorem solution : Audit.A3818.claim_15 ↔ Audit.A3818s15.claim_1 := by
  apply iff_of_false
  · intro h
    have hli : LinearIndependent (ZMod 2)
        (fun i : Fin 4 => Audit.A3818.haahWordBits (![5, 9, 6, 10] i)) := h.1
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin 4, (fun _ : Fin 4 => (1 : ZMod 2)) i •
        (fun i : Fin 4 => Audit.A3818.haahWordBits (![5, 9, 6, 10] i)) i = 0 := by
      decide
    have h0 := hli (fun _ => (1 : ZMod 2)) hsum 0
    exact one_ne_zero h0
  · intro h
    have hli : LinearIndependent (ZMod 2) Audit.A3818s15.orderedPauliBasisCode0 := h.1
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin 4, (fun _ : Fin 4 => (1 : ZMod 2)) i •
        Audit.A3818s15.orderedPauliBasisCode0 i = 0 := by
      decide
    have h0 := hli (fun _ => (1 : ZMod 2)) hsum 0
    exact one_ne_zero h0

end Sub.S3818s15
