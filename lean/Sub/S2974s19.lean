import Mathlib
import Audit.A2974
import Audit.A2974s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2974s19

theorem solution : Audit.A2974.claim_19 ↔ Audit.A2974s19.claim_1 := by
  constructor
  · intro _
    exact Iff.rfl
  · intro _
    constructor
    · intro hS F huc hcard hmin
      have h2 := hS F huc hcard hmin
      have h1 : 1 < ((Audit.A2974.ground F).filter fun i => (1 / 2 : ℝ) ≤ Audit.A2974.freq F i).card := h2
      rw [Finset.one_lt_card] at h1
      obtain ⟨x, hx, y, hy, hxy⟩ := h1
      rw [Finset.mem_filter] at hx hy
      exact ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
    · intro hT F huc hcard hmin
      obtain ⟨x, hx, y, hy, hxy, hxf, hyf⟩ := hT F huc hcard hmin
      have hsub : ({x, y} : Finset ℕ) ⊆ (Audit.A2974.ground F).filter (fun i => (1 / 2 : ℝ) ≤ Audit.A2974.freq F i) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx, hxf⟩
        · exact Finset.mem_filter.mpr ⟨hy, hyf⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at hle
      exact hle

end Sub.S2974s19
