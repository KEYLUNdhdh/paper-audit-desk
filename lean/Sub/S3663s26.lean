import Mathlib
import Audit.A3663
import Audit.A3663s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3663s26

theorem solution : Audit.A3663.claim_26 ↔ Audit.A3663s26.claim_1 := by
  constructor
  · intro hclaim
    exfalso
    have hgp : Audit.A3663.graphGP
        (fun (_ : Fin 0) (i : Fin 0) => Fin.elim0 i : Fin 0 → Fin 0 → ZMod 2) := by
      intro I J _
      constructor
      · intro a b _
        funext j
        exact Fin.elim0 j.1
      · intro b
        exact ⟨fun j => Fin.elim0 j.1, funext fun i => Fin.elim0 i.1⟩
    have helim : Audit.A3663.eliminated
        (fun (_ : Fin 0) (i : Fin 0) => Fin.elim0 i : Fin 0 → Fin 0 → ZMod 2) ∅ ∅ := by
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp [Audit.A3663.nz]
      · simp [Audit.A3663.unionN]
    have hcon := hclaim (ZMod 2) (Fin 0) 0
      (fun (_ : Fin 0) (i : Fin 0) => Fin.elim0 i : Fin 0 → Fin 0 → ZMod 2) hgp ∅ ∅ helim
    omega
  · intro hclaim
    exfalso
    have hcon := hclaim 1 1 2 (fun _ => {0}) (fun _ _ => 0) {0} (fun _ => 1) {0}
      (by intro j _; exact one_ne_zero) (by decide)
    omega

end Sub.S3663s26
