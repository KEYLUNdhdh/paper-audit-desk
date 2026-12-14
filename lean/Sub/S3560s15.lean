import Mathlib
import Audit.A3560
import Audit.A3560s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3560s15

theorem solution : Audit.A3560.claim_15 ↔ Audit.A3560s15.claim_1 := by
  constructor
  · intro h
    exfalso
    let G : Audit.A3560.Multigraph Unit Empty := {
      src := Empty.elim
      dst := Empty.elim
      loopless := fun e => Empty.elim e
      nonempty := ⟨()⟩
      connected := fun u v => by
        cases u; cases v
        exact Relation.ReflTransGen.refl
    }
    have h1 := h Unit Empty G () (fun _ => 0)
    rcases h1 with ⟨_, _, h2⟩
    have hstep2 : Audit.A3560.Step2Run G () 0 (Audit.A3560.alg4Step1 G () (fun _ => 0))
        (Audit.A3560.alg4Step1 G () (fun _ => 0)) :=
      Audit.A3560.Step2Run.done _ (fun v hv => False.elim (hv (Subsingleton.elim v ())))
    rcases h2 0 _ hstep2 with ⟨_, _, h3⟩
    have herase : (Finset.univ : Finset Unit).erase () = ∅ := by decide
    have hstep3 : Audit.A3560.Alg4Step3Run G () 0
        (Audit.A3560.alg4Step1 G () (fun _ => 0))
        (Audit.A3560.alg4Step1 G () (fun _ => 0)) :=
      Audit.A3560.Alg4Step3Run.done _ (by rw [herase]; exact Audit.A3560.Alg4Burn.refl ∅)
    have hlt := h3 0 _ hstep3
    have hdeg : Audit.A3560.vertDeg G () = 0 := by
      simp [Audit.A3560.vertDeg]
    simp [hdeg] at hlt
  · intro h
    exfalso
    have h1 := h {
      V := Unit
      DivG := Unit
      q := ()
      K_plus := ()
      D1 := ()
      D2 := ()
      b_q := fun _ _ => 0
      sub_div := fun _ _ => ()
      step2_borrowing_moves := 1
      step3_firing_moves := 0
    }
    norm_num at h1

end Sub.S3560s15
