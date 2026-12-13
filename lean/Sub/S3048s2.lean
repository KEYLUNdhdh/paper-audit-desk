import Mathlib
import Audit.A3048
import Audit.A3048s2

set_option autoImplicit false

namespace Sub.S3048s2

theorem solution : Audit.A3048.claim_2 ↔ Audit.A3048s2.claim_1 := by
  constructor
  · intro _
    intro E _ _ K F _hK hF x hx
    obtain ⟨hxF, hx0, hxext⟩ := hx
    obtain ⟨hFK, hface⟩ := hF
    refine ⟨hFK hxF, hx0, ?_⟩
    intro y hyK z hzK hxyz
    have hxy : x - y = z := by
      rw [hxyz]
      simp
    have hxz : x - z = y := by
      rw [hxyz]
      simp
    have hyF : y ∈ F := hface x hxF y hyK (by rw [hxy]; exact hzK)
    have hzF : z ∈ F := hface x hxF z hzK (by rw [hxz]; exact hyK)
    obtain ⟨r, hr, hyr⟩ := hxext y hyF z hzF hxyz
    exact ⟨r, hr, hyr⟩
  · intro _
    intro E _ _ K F hFace x hx
    obtain ⟨hxF, hx0, hxext⟩ := hx
    obtain ⟨hFK, hface⟩ := hFace
    refine ⟨hFK hxF, hx0, ?_⟩
    intro y hyK hxyK
    have hyF : y ∈ F := hface x hxF y hyK hxyK
    have hxyF : x - y ∈ F := by
      apply hface x hxF (x - y) hxyK
      have h : x - (x - y) = y := by abel
      rw [h]
      exact hyK
    obtain ⟨t, ht, hy⟩ := hxext y hyF hxyF
    exact ⟨t, ht, hy⟩

end Sub.S3048s2
