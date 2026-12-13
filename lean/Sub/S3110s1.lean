import Mathlib
import Audit.A3110
import Audit.A3110s1

set_option autoImplicit false

namespace Sub.S3110s1

theorem solution : Audit.A3110.claim_1 ↔ Audit.A3110s1.claim_1 := by
  constructor
  · intro h G _ _
    obtain ⟨ι, hFin, p, e, hpe, ⟨φ⟩⟩ := h G
    refine ⟨ι, hFin, Classical.decEq ι, p, fun _ => 1, fun i _ => e i,
      fun i => (hpe i).1, fun i j => (hpe i).2, ?_, ⟨φ.trans ?_⟩⟩
    · intro i a b hab
      exact le_rfl
    · exact {
        toFun := fun f i j => f i
        invFun := fun g i => g i ⟨0, Nat.zero_lt_one⟩
        left_inv := fun f => rfl
        right_inv := fun g => by
          funext i j
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
          rw [hj]
        map_add' := fun f t => rfl }
  · intro h G _ _
    obtain ⟨ι, hFin, hDec, pn, nn, e, hprime, he1, hmono, ⟨φ⟩⟩ := h G
    letI := hDec
    letI := hFin
    refine ⟨Σ i, Fin (nn i), inferInstance, fun k => pn k.1,
      fun k => e k.1 k.2, ?_, ⟨φ.trans ?_⟩⟩
    · intro k
      exact ⟨hprime k.1, he1 k.1 k.2⟩
    · exact {
        toFun := fun f k => f k.1 k.2
        invFun := fun g i j => g ⟨i, j⟩
        left_inv := fun f => rfl
        right_inv := fun g => by
          funext k
          obtain ⟨i, j⟩ := k
          rfl
        map_add' := fun f t => rfl }

end Sub.S3110s1
