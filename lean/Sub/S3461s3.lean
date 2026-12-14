import Mathlib
import Audit.A3461
import Audit.A3461s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3461s3

theorem solution : Audit.A3461.claim_3 ↔ Audit.A3461s3.claim_1 := by
  apply iff_of_true
  · intro n G t r _ _ ht hr
    obtain ⟨D, hDnd, hDr, hDlen⟩ := hr.1
    have h := ht.2 D hDnd hDr.1
    rw [hDlen] at h
    exact h
  · intro V _ G hI
    have huniv : Audit.A3461s3.IsTotalRestrainedDominating V G
        ((Finset.univ : Finset V) : Set V) := by
      constructor
      · intro v
        obtain ⟨u, hu⟩ := hI v
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u), hu⟩
      · intro v hv
        exact absurd (Finset.mem_coe.mpr (Finset.mem_univ v)) hv
    have hB : ({n : ℕ | ∃ S : Finset V, S.card = n ∧
        Audit.A3461s3.IsTotalRestrainedDominating V G (S : Set V)}).Nonempty :=
      ⟨_, Finset.univ, rfl, huniv⟩
    obtain ⟨S, hcard, hres⟩ := Nat.sInf_mem hB
    exact Nat.sInf_le ⟨S, hcard, hres.1⟩

end Sub.S3461s3
