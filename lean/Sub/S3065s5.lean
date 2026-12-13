import Mathlib
import Audit.A3065
import Audit.A3065s5

set_option autoImplicit false

namespace Sub.S3065s5

theorem solution : Audit.A3065.claim_5 ↔ Audit.A3065s5.claim_1 := by
  constructor
  · intro h n r₁ r₂ r₃ B₁ B₂ B₃ I₁₂ J₁₂ I₁₃ J₁₃ I₂₃ J₂₃ h1 h2 h3 h7 h8 h9 h4 h5 h6
    let M : Audit.A3065.FramedRep n r₁ r₂ r₃ := ⟨B₁, B₂, B₃, I₁₂, J₁₂, I₁₃, J₁₃, I₂₃, J₂₃⟩
    obtain ⟨hd1, hd2⟩ := h n r₁ r₂ r₃ M ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    constructor
    · intro v
      have hv := LinearMap.congr_fun hd1 v
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hv
      simp only [Audit.A3065.adhmD1, Audit.A3065.adhmD2, Audit.A3065s5.d1Fun, Audit.A3065s5.d2Fun, Matrix.toLin'_apply] at hv ⊢
      exact hv
    · intro x
      have hx := LinearMap.congr_fun hd2 x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx
      simp only [Audit.A3065.adhmD2, Audit.A3065.adhmD3, Audit.A3065s5.d2Fun, Audit.A3065s5.d3Fun, Matrix.toLin'_apply] at hx ⊢
      exact hx
  · intro h n r₁ r₂ r₃ M hM
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hM
    obtain ⟨hs1, hs2⟩ := h n r₁ r₂ r₃ M.B₁ M.B₂ M.B₃ M.I₁₂ M.J₁₂ M.I₁₃ M.J₁₃ M.I₂₃ M.J₂₃ h1 h2 h3 h7 h8 h9 h4 h5 h6
    constructor
    · apply LinearMap.ext
      intro v
      have hv := hs1 v
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      simp only [Audit.A3065.adhmD1, Audit.A3065.adhmD2, Audit.A3065s5.d1Fun, Audit.A3065s5.d2Fun, Matrix.toLin'_apply] at hv ⊢
      exact hv
    · apply LinearMap.ext
      intro x
      have hx := hs2 x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      simp only [Audit.A3065.adhmD2, Audit.A3065.adhmD3, Audit.A3065s5.d2Fun, Audit.A3065s5.d3Fun, Matrix.toLin'_apply] at hx ⊢
      exact hx

end Sub.S3065s5
