import Mathlib
import Audit.A3046
import Audit.A3046s9

set_option autoImplicit false

namespace Sub.S3046s9

theorem solution : Audit.A3046.claim_9 ↔ Audit.A3046s9.claim_1 := by
  constructor
  · intro hA q η r k a c hq1 hq3 hη0 hη1 hk hcval hanti hdiff hsum ha1 ha2
    obtain ⟨M, hMle, hMrow, hMcol, hMfilter⟩ := hA q r η hq1 hq3 hη0 hη1 k hk.symm a c
      (fun j => by rcases hcval j with h | h | h <;> omega)
      ⟨fun x y hxy => hanti x y hxy, hdiff⟩
      (by push_cast; push_cast at hsum; linarith)
      (fun i => by
        have hi : i.val < 2 ∨ i.val = 2 := by have hlt := i.isLt; omega
        rcases hi with hi | hi
        · exact ⟨(ha1 i hi).1, by rw [if_pos hi]; exact (ha1 i hi).2⟩
        · exact ⟨(ha2 i hi).1, by rw [if_neg (by omega)]; exact (ha2 i hi).2⟩)
    refine ⟨M, fun i j => by have h := hMle i j; omega, hMrow, fun j hj => ?_, fun j hj => ?_, hMfilter⟩
    · have hlt : j.val < k := by omega
      rw [hMcol j, if_pos hlt]
    · have hlt : ¬ j.val < k := by omega
      rw [hMcol j, if_neg hlt]
  · intro hB q r η hq1 hq3 hη0 hη1 er her a c hc2 hc htot ha_bd
    obtain ⟨aij, haijval, haijrow, haij4, haij2, haijfilter⟩ := hB q η r er a c hq1 hq3 hη0 hη1 her.symm
      (fun j => by have h := hc2 j; omega)
      (fun i j hij => hc.1 hij)
      hc.2
      (by push_cast; push_cast at htot; linarith)
      (fun i hi => by have h := ha_bd i; rw [if_pos hi] at h; exact h)
      (fun i hi => by
        have h := ha_bd i
        rw [if_neg (by omega)] at h
        exact h)
    refine ⟨aij, fun i j => by rcases haijval i j with h | h | h <;> omega, haijrow, fun j => ?_, haijfilter⟩
    by_cases hj : j.val < er
    · rw [if_pos hj]
      exact haij4 j (by omega)
    · rw [if_neg hj]
      exact haij2 j (by omega)

end Sub.S3046s9
