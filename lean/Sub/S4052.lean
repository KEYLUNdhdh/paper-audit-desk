import Audit.A4011
import Audit.A4011s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4052

open Audit.A4011 Audit.A4011s14
open scoped Classical Topology
open Filter Finset
theorem delta_compare (a : ℕ) :
    rivoalDelta a = oddDim ((a-1)/2) := by
  have e : rivoalZetaAt '' {j : ℕ | 3 ≤ j ∧ j ≤ a ∧ Odd j} =
      oddValue '' Set.Icc 1 ((a-1)/2) := by
    have eq (j : ℕ) : rivoalZetaAt (2*j+1) = oddValue j := by
      simp [rivoalZetaAt,oddValue,one_div]
    ext x
    constructor
    · rintro ⟨k,⟨hk,hka,j,rfl⟩,rfl⟩
      exact ⟨j,⟨by omega,by omega⟩,(eq j).symm⟩
    · rintro ⟨j,⟨h₁,h₂⟩,rfl⟩
      exact ⟨2*j+1,⟨by omega,by omega,j,rfl⟩,eq j⟩
  unfold rivoalDelta oddDim
  rw [e]

theorem solution : Audit.A4011.claim_14 ↔ Audit.A4011s14.claim_1 := by
  constructor
  · intro h a ha ho r hr hr'
    rw [← delta_compare]
    exact h a r ho ha hr hr'
  · intro h a r ho ha hr hr'
    rw [delta_compare]
    exact h a ha ho r hr hr'

end Sub.S4052
