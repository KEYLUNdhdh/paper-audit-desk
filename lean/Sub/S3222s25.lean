import Mathlib
import Audit.A3222
import Audit.A3222s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3222s25

theorem solution : Audit.A3222.claim_25 ↔ Audit.A3222s25.claim_1 := by
  have h1 : ¬ Audit.A3222.claim_25 := by
    intro h
    let A : Audit.A3222.SgM (Fin 1) := 0
    let B : Audit.A3222.SgM (Fin 2) := Matrix.of (fun i j : Fin 2 => if i = j then 0 else 1)
    have hA : Audit.A3222.sgPath A 0 := by
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
      · refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩
      · simp [Audit.A3222.sgNegEdges, A]
      · intro i j
        fin_cases i
        fin_cases j
        norm_num [A, Audit.A3222.sgNext]
    have hB : Audit.A3222.sgPath B 0 := by
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
      · refine ⟨fun i => by simp [B], fun i j => ?_, fun i j => ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [B]
        · fin_cases i <;> fin_cases j <;> simp [B, Audit.A3222.sgEntry, Audit.A3222.sgSign]
      · simp [Audit.A3222.sgNegEdges, B]
        norm_num
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num [B, Audit.A3222.sgNext]
    have hc := (h 1 2 0 0 A B hA hB).2.2.1
    simp [Audit.A3222.sgPrintGrid] at hc
  have h2 : ¬ Audit.A3222s25.claim_1 := by
    intro h
    have hc := h 1 1 0 0 0 0 0 0 0 0 0 0 0 (fun _ _ => 0) (fun _ _ => 0) 0 0 False
      (Nat.zero_le _) (le_refl _) (Nat.zero_le _) (le_refl _)
    exact hc.1
  exact ⟨fun hp => absurd hp h1, fun hq => absurd hq h2⟩

end Sub.S3222s25
