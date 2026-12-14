import Mathlib
import Audit.A3422
import Audit.A3422s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3422s14

theorem claimA : Audit.A3422.claim_14 := by
  classical
  intro LΞ LΩ Ξ Ω _inst1 _inst2 f hf
  refine ⟨fun n hn S =>
    if h : ∃ a : Fin n → Ξ, Audit.A3422.tupleType LΞ Ξ a = S
    then Audit.A3422.tupleType LΩ Ω (fun i => f (Classical.choose h i))
    else ∅, ?_⟩
  intro n hn a
  have h : ∃ b : Fin n → Ξ,
      Audit.A3422.tupleType LΞ Ξ b = Audit.A3422.tupleType LΞ Ξ a := ⟨a, rfl⟩
  show Audit.A3422.tupleType LΩ Ω (fun i => f (a i)) =
    if h' : ∃ b : Fin n → Ξ,
      Audit.A3422.tupleType LΞ Ξ b = Audit.A3422.tupleType LΞ Ξ a
    then Audit.A3422.tupleType LΩ Ω (fun i => f (Classical.choose h' i))
    else ∅
  rw [dif_pos h]
  exact (hf n hn (Classical.choose h) a (fun i => Set.mem_univ _)
    (fun i => Set.mem_univ _) (Classical.choose_spec h)).symm

theorem claimB : Audit.A3422s14.claim_1 := by
  intro Xi Omega TX TO typXi typOmega f hf
  refine ⟨fun n => Classical.choose (hf n), ?_⟩
  intro n a
  exact Classical.choose_spec (hf n) a

theorem solution : Audit.A3422.claim_14 ↔ Audit.A3422s14.claim_1 :=
  iff_of_true claimA claimB

end Sub.S3422s14
