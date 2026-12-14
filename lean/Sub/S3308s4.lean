import Mathlib
import Audit.A3308
import Audit.A3308s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s4

theorem solution : Audit.A3308.claim_4 ↔ Audit.A3308s4.claim_1 := by
  constructor
  · intro h4 m n hm hn x hx μ hμ ν hν τ hτ hsum1 hsum2
    haveI : NeZero m := ⟨hm.ne'⟩
    haveI : NeZero n := ⟨hn.ne'⟩
    have h := h4 m n μ hμ x hx
    dsimp only [Audit.A3308.bh, Audit.A3308.rowMass, Audit.A3308.colMass, Audit.A3308.allTerms] at h
    dsimp only
    simp only [hν, hτ]
    exact h
  · intro h1 m n instm instn L hL x hx
    haveI := instm
    haveI := instn
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    set S : ℝ := ∑ i, Audit.A3308.rowMass L i with hSdef
    have hrowpos : ∀ i, 0 < Audit.A3308.rowMass L i := by
      intro i
      unfold Audit.A3308.rowMass
      apply Finset.sum_pos
      · intro j _
        exact hL i j
      · exact Finset.univ_nonempty
    have hSpos : 0 < S := Finset.sum_pos (fun i _ => hrowpos i) Finset.univ_nonempty
    have hSne : S ≠ 0 := ne_of_gt hSpos
    have hν' : ∀ i, Audit.A3308.rowMass L i / S = ∑ j, L i j / S := by
      intro i
      unfold Audit.A3308.rowMass
      rw [Finset.sum_div]
    have hτ' : ∀ j, Audit.A3308.colMass L j / S = ∑ i, L i j / S := by
      intro j
      unfold Audit.A3308.colMass
      rw [Finset.sum_div]
    have hsum1' : ∑ i, Audit.A3308.rowMass L i / S = 1 := by
      rw [← Finset.sum_div, ← hSdef]
      exact div_self hSne
    have hsumcol : ∑ j, Audit.A3308.colMass L j = S := by
      rw [hSdef]
      unfold Audit.A3308.colMass Audit.A3308.rowMass
      exact Finset.sum_comm.symm
    have hsum2' : ∑ j, Audit.A3308.colMass L j / S = 1 := by
      rw [← Finset.sum_div, hsumcol]
      exact div_self hSne
    have h := h1 m n hm hn (x / S) (div_pos hx hSpos)
      (fun i j => L i j / S) (fun i j => div_pos (hL i j) hSpos)
      (fun i => Audit.A3308.rowMass L i / S) hν'
      (fun j => Audit.A3308.colMass L j / S) hτ' hsum1' hsum2'
    dsimp only at h
    have e1 : ∀ i, (x / S) / (Audit.A3308.rowMass L i / S) = x / Audit.A3308.rowMass L i := by
      intro i
      have hr : Audit.A3308.rowMass L i ≠ 0 := ne_of_gt (hrowpos i)
      field_simp
    have e2 : ∀ j, (x / S) / (Audit.A3308.colMass L j / S) = x / Audit.A3308.colMass L j := by
      intro j
      have hc : Audit.A3308.colMass L j ≠ 0 := by
        unfold Audit.A3308.colMass
        apply ne_of_gt
        apply Finset.sum_pos
        · intro i _
          exact hL i j
        · exact Finset.univ_nonempty
      field_simp
    have e3 : ∀ i j, (x / S) / (L i j / S) = x / L i j := by
      intro i j
      have hl : L i j ≠ 0 := ne_of_gt (hL i j)
      field_simp
    simp only [e1, e2, e3] at h
    exact h

end Sub.S3308s4
