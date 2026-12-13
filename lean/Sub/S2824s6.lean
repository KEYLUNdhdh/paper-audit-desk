import Mathlib
import Audit.A2824
import Audit.A2824s6

set_option autoImplicit false

namespace Sub.S2824s6

theorem solution : Audit.A2824.claim_6 ↔ Audit.A2824s6.claim_1 := by
  constructor
  · intro h X _ _
    obtain ⟨p, hle, hfix, hnon⟩ := h X
    refine ⟨fun f => ⟨(p f).1, (p f).2⟩, fun f x => hle f x, ?_, ?_⟩
    · intro f hf
      have hfA : f.1 ∈ Audit.A2824.ExtremalSet X := hf
      have h1 := hfix ⟨f.1, hfA⟩
      have h2 := congrArg Subtype.val h1
      exact h2
    · intro f g
      have h1 := hnon f g
      simpa [edist_dist, Real.dist_eq] using h1
  · intro h X _ _
    obtain ⟨p, hle, hfix, hnon⟩ := h X
    refine ⟨fun f => ⟨(p f).1, (p f).2⟩, fun f x => hle f x, ?_, ?_⟩
    · intro f
      apply Subtype.ext
      have hf : f.1 ∈ Audit.A2824s6.ESet X := f.2
      have h1 := hfix ⟨f.1, f.2.1⟩ hf
      exact h1
    · intro f g
      have h1 := hnon f g
      simpa [edist_dist, Real.dist_eq] using h1

end Sub.S2824s6
