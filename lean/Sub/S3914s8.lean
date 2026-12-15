import Mathlib
import Audit.A3914
import Audit.A3914s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3914s8

theorem solution : Audit.A3914.claim_8 ↔ Audit.A3914s8.claim_1 := by
  constructor
  · intro h8 G hG hFin χ hχ g
    haveI : Fintype G := Fintype.ofFinite G
    have hexp : ∀ x : G, x + x = 0 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · exact hχ x hx
    have hsq : ((χ.toFun g : ℂˣ) : ℂ) ^ 2 = 1 := by
      have h1 : χ.toFun g ^ 2 = χ.toFun (g + g) := by
        rw [pow_two, χ.map_add']
      rw [hexp g, χ.map_zero'] at h1
      have h2 := congrArg Units.val h1
      simpa using h2
    have hval : ((χ.toFun g : ℂˣ) : ℂ) = 1 ∨ ((χ.toFun g : ℂˣ) : ℂ) = -1 :=
      sq_eq_one_iff.mp hsq
    refine ⟨?_, ?_, χ.map_zero', ?_⟩
    · rw [pow_two, χ.map_add']
    · rw [hexp g, χ.map_zero']
    · rcases hval with hv | hv
      · left
        apply Units.ext
        simp [hv]
      · right
        apply Units.ext
        simp [hv]
  · intro h1 A hA hFin hexp χ x
    have hsq : (χ x) ^ 2 = 1 := by
      have hadd : χ (x + x) = χ x * χ x := AddChar.map_add_eq_mul χ x x
      rw [hexp x] at hadd
      have h0 : χ (0 : A) = 1 := by simp
      rw [h0] at hadd
      rw [pow_two]
      exact hadd.symm
    have hval : χ x = 1 ∨ χ x = -1 := sq_eq_one_iff.mp hsq
    refine ⟨hsq, hval, ?_⟩
    rcases hval with hv | hv <;> simp [Audit.A3914.cv, hv]

end Sub.S3914s8
