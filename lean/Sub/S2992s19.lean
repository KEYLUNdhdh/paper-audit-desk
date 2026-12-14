import Mathlib
import Audit.A2992
import Audit.A2992s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2992s19

theorem solution : Audit.A2992.claim_19 ↔ Audit.A2992s19.claim_1 := by
  refine ⟨fun h => False.elim (?_), fun h => False.elim (?_)⟩
  · have h2 := h 3 (by norm_num) Nat.prime_three.isPrimePow 2
      ⟨1, by norm_num, by norm_num, Or.inl (by norm_num), by decide⟩ 3
      (by norm_num) (by norm_num)
    obtain ⟨_, hMDS, _⟩ := h2
    obtain ⟨hEA, _⟩ := hMDS
    obtain ⟨_, hd, _, _⟩ := hEA
    norm_num at hd
  · have h2 := h 3 2 3 ⟨by norm_num, 3, 1, Nat.prime_three, one_ne_zero, by norm_num⟩
      ⟨1, by norm_num, by norm_num, by decide, Or.inl (by norm_num)⟩
      (by norm_num) (by norm_num)
    obtain ⟨hCode, _, _⟩ := h2
    obtain ⟨F, fieldF, fintypeF, decEqF, hcard, σ, hσ, C, D, hC, hD, hhull⟩ := hCode
    letI := fieldF
    letI := fintypeF
    letI := decEqF
    obtain ⟨hfin, _, _⟩ := hC
    have hle : Module.finrank F C ≤ Module.finrank F (Fin 2 → F) :=
      Submodule.finrank_le C
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    have hfin' : Module.finrank F C = 3 := by exact_mod_cast hfin
    omega

end Sub.S2992s19
