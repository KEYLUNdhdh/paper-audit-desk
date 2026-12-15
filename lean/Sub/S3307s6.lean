import Mathlib
import Audit.A3307
import Audit.A3307s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s6

open MeasureTheory

theorem solution : Audit.A3307.claim_6 ↔ Audit.A3307s6.claim_1 := by
  constructor
  · intro h α _ μ _ B ε hmeas hε hbound
    obtain ⟨σ, hσinj, hσpos⟩ := h α μ B hmeas ⟨ε, hε, fun n => by
      have h1 := ENNReal.ofReal_le_ofReal (hbound n)
      rwa [ENNReal.ofReal_toReal (measure_ne_top μ (B n))] at h1⟩
    refine ⟨σ, hσinj, fun n => lt_of_lt_of_le (hσpos n) (measure_mono ?_)⟩
    intro x hx
    rw [Set.mem_iInter₂]
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact hx i (by omega)
  · intro h X _ μ _ B hmeas hε
    obtain ⟨ε, hεpos, hbound⟩ := hε
    obtain ⟨σ, hσinj, hσpos⟩ := h X μ B ε hmeas hεpos (fun n => by
      have h1 := ENNReal.toReal_mono (measure_ne_top μ (B n)) (hbound n)
      rwa [ENNReal.toReal_ofReal (le_of_lt hεpos)] at h1)
    refine ⟨fun k => σ (k+1), ?_, ?_⟩
    · intro a b hab
      have hab' : σ (a+1) = σ (b+1) := hab
      have h2 := hσinj hab'
      omega
    · intro n
      have hset : Audit.A3307.commonHits B (fun k => σ (k+1)) n
          = ⋂ i ∈ Finset.Icc 1 (n+1), B (σ i) := by
        ext x
        simp only [Audit.A3307.commonHits, Set.mem_setOf_eq, Set.mem_iInter₂, Finset.mem_Icc]
        constructor
        · intro hx i hi
          have h3 := hx (i-1) (by omega)
          rwa [Nat.sub_add_cancel hi.1] at h3
        · intro hx i hi
          exact hx (i+1) ⟨by omega, by omega⟩
      rw [hset]
      exact hσpos (n+1)

end Sub.S3307s6
