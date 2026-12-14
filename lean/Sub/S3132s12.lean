import Mathlib
import Audit.A3132
import Audit.A3132s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s12

theorem solution : Audit.A3132.claim_12 ↔ Audit.A3132s12.claim_1 := by
  have hperm : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := by
    intro σ
    ext i
    have hi : σ i = i := Subsingleton.elim _ _
    simpa using hi
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ
    simp [hperm σ]
  have hnum : Audit.A3132.numCycles (1 : Equiv.Perm (Fin 1)) = 1 := by
    simp [Audit.A3132.numCycles, Audit.A3132.permPartition]
  have hcycle : Audit.A3132s12.cycleCount (1 : Equiv.Perm (Fin 1)) = 1 := by
    simp [Audit.A3132s12.cycleCount]
  constructor
  · intro h12
    exfalso
    have h := h12 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 1 1 1 1
    norm_num [Audit.A3132.corr2pt, Audit.A3132.algDelta, Audit.A3132.omega, huniv, hnum] at h
  · intro h1
    exfalso
    have h := h1 1 2 3 4 1 1 1 1 1 1
    norm_num [Audit.A3132s12.corrOrig, Audit.A3132s12.corrSimplified, Audit.A3132s12.deltaFun, Audit.A3132s12.algMul, Audit.A3132s12.embedFun, Audit.A3132s12.omegaFun, huniv, hcycle] at h

end Sub.S3132s12
