import Mathlib
import Audit.A3109
import Audit.A3109s11

set_option autoImplicit false

namespace Sub.S3109s11

theorem solution : Audit.A3109.claim_11 ↔ Audit.A3109s11.claim_1 := by
  constructor
  · intro h t v ht
    obtain ⟨h1, h2, h3⟩ := ht
    have hh := h t v h1 h2 h3
    rcases le_total t 1 with ht1 | ht1
    · left
      refine ⟨h1, ht1, ?_, ?_⟩
      · rw [show (1 - (v * (1 - v) / 2) * (t - 1) ^ 2) = 1 - v * (1 - v) * (t - 1) ^ 2 / 2 by ring]
        exact (hh.1 ht1).1
      · rw [show (1 + (v * (1 - v) / 2) * (1 / t - 1) ^ 2) = 1 + v * (1 - v) * (1 / t - 1) ^ 2 / 2 by ring]
        exact (hh.1 ht1).2
    · right
      refine ⟨ht1, ?_, ?_⟩
      · rw [show (1 - (v * (1 - v) / 2) * (1 / t - 1) ^ 2) = 1 - v * (1 - v) * (1 / t - 1) ^ 2 / 2 by ring]
        exact (hh.2 ht1).1
      · rw [show (1 + (v * (1 - v) / 2) * (t - 1) ^ 2) = 1 + v * (1 - v) * (t - 1) ^ 2 / 2 by ring]
        exact (hh.2 ht1).2
  · intro h t v h1 h2 h3
    have hh := h t v ⟨h1, h2, h3⟩
    constructor
    · intro ht1
      rcases hh with ⟨-, -, ha, hb⟩ | ⟨ha1, hb1, hb2⟩
      · constructor
        · rwa [show (1 - v * (1 - v) * (t - 1) ^ 2 / 2) = 1 - (v * (1 - v) / 2) * (t - 1) ^ 2 by ring]
        · rwa [show (1 + v * (1 - v) * (1 / t - 1) ^ 2 / 2) = 1 + (v * (1 - v) / 2) * (1 / t - 1) ^ 2 by ring]
      · have ht_eq : t = 1 := le_antisymm ht1 ha1
        subst ht_eq
        constructor <;> simp
    · intro ht1
      rcases hh with ⟨-, ha1, ha, hb⟩ | ⟨-, ha, hb⟩
      · have ht_eq : t = 1 := le_antisymm ha1 ht1
        subst ht_eq
        constructor <;> simp
      · constructor
        · rwa [show (1 - v * (1 - v) * (1 / t - 1) ^ 2 / 2) = 1 - (v * (1 - v) / 2) * (1 / t - 1) ^ 2 by ring]
        · rwa [show (1 + v * (1 - v) * (t - 1) ^ 2 / 2) = 1 + (v * (1 - v) / 2) * (t - 1) ^ 2 by ring]

end Sub.S3109s11
