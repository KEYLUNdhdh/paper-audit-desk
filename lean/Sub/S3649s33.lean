import Mathlib
import Audit.A3649
import Audit.A3649s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s33

theorem solution : Audit.A3649.claim_33 ↔ Audit.A3649s33.claim_1 := by
  have h33 : ¬ Audit.A3649.claim_33 := by
    intro h
    let G : SimpleGraph (Fin 5) :=
      SimpleGraph.fromRel (fun a b : Fin 5 =>
        (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))
    have hex : Audit.A3649.exceptional G 0 1 0 := by
      constructor
      · decide
      · intro v hv
        fin_cases v <;> first | exact (hv rfl).elim | decide
    have hbad := h (V := Fin 5) G (by norm_num) 0 1 (by norm_num) hex
    dsimp at hbad
    norm_num at hbad
  have h1 : ¬ Audit.A3649s33.claim_1 := by
    intro h
    have hbad := h 5 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at hbad
  constructor
  · intro hp
    exact (h33 hp).elim
  · intro hq
    exact (h1 hq).elim

end Sub.S3649s33
