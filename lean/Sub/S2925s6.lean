import Mathlib
import Audit.A2925
import Audit.A2925s6

set_option autoImplicit false

namespace Sub.S2925s6

theorem solution : Audit.A2925.claim_6 ↔ Audit.A2925s6.claim_1 := by
  have h2 : ¬ Audit.A2925s6.claim_1 := by
    intro h
    rcases h 0 (fun _ => true) with ⟨x, d, hd, hx, hy, hz⟩ | hblue
    · have hnorm : ‖d‖ = 0 := by
        simp [EuclideanSpace.norm_eq]
      rw [hnorm] at hd
      norm_num at hd
    · obtain ⟨p, hp, hq⟩ := hblue 0 0
      simp at hp
  constructor
  · intro h
    exact absurd h Audit.A2925.refute_claim_6
  · intro h
    exact absurd h h2

end Sub.S2925s6
