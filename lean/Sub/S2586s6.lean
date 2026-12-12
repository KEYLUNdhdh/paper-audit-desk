import Mathlib
import Audit.A2586
import Audit.A2586s6

set_option autoImplicit false

namespace Sub.S2586s6

theorem solution : Audit.A2586.claim_6 ↔ Audit.A2586s6.claim_1 := by
  constructor
  · intro h n k t _ht W hW
    obtain ⟨hent, hprod⟩ := hW
    have hW2 : Audit.A2586.weighIs (Fin n) k W := by
      refine ⟨?_, hprod⟩
      intro i j
      rcases hent i j with h1 | h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1
    have hp := h n k W hW2
    have heq : Audit.A2586.primeMat W = Audit.A2586s6.Wprime W := by
      ext p q
      simp [Audit.A2586.primeMat, Audit.A2586s6.Wprime, Matrix.of_apply]
    rw [heq] at hp
    obtain ⟨pent, pprod⟩ := hp
    refine ⟨?_, pprod⟩
    intro i j
    rcases pent i j with h1 | h1 | h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · intro h n k W hW
    obtain ⟨hent, hprod⟩ := hW
    have hW2 : Audit.A2586s6.IsWeighingMatrix k W := by
      refine ⟨?_, hprod⟩
      intro i j
      rcases hent i j with h1 | h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    have hp := h n k n rfl W hW2
    have heq : Audit.A2586s6.Wprime W = Audit.A2586.primeMat W := by
      ext p q
      simp [Audit.A2586s6.Wprime, Audit.A2586.primeMat, Matrix.of_apply]
    rw [heq] at hp
    obtain ⟨pent, pprod⟩ := hp
    refine ⟨?_, pprod⟩
    intro i j
    rcases pent i j with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1

end Sub.S2586s6
