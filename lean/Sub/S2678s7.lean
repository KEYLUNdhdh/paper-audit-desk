import Mathlib
import Audit.A2678
import Audit.A2678s7

set_option autoImplicit false

namespace Sub.S2678s7

theorem solution : Audit.A2678.claim_7 ↔ Audit.A2678s7.claim_1 := by
  constructor
  · intro h7 n A B hA hB
    by_cases hn : n = 0
    · subst hn
      simp [Matrix.trace]
    · haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hHerm : A.IsHermitian := hA.1
      have hnn : ∀ i, 0 ≤ hHerm.eigenvalues i := by
        intro i
        first
          | exact hHerm.eigenvalues_nonneg_of_posSemidef hA i
          | exact Matrix.IsHermitian.eigenvalues_nonneg_of_posSemidef hHerm hA i
          | exact hA.eigenvalues_nonneg i
          | exact Matrix.PosSemidef.eigenvalues_nonneg hA i
          | exact hHerm.eigenvalues_nonneg hA i
          | exact (hHerm.posSemidef_iff_eigenvalues_nonneg.mp hA) i
          | exact (Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg hHerm).mp hA i
      have hD : Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ))) = Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
        · simp [Matrix.conjTranspose_apply, Complex.star_def, hij, (Ne.symm hij)]
      have hDD : Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) * Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) = Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        simp only [Pi.mul_apply, Function.comp_apply]
        first
          | exact_mod_cast Real.mul_self_sqrt (hnn i)
          | rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn i)] <;> rfl
          | simp [Real.mul_self_sqrt (hnn i)]
      have hstar : Matrix.conjTranspose (star (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) = (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) ℂ, A = Matrix.conjTranspose C * C := by
        refine ⟨Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) * star (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), ?_⟩
        calc A = (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * star (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := hHerm.spectral_theorem
          _ = (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * (Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) * Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ))) * star (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by rw [hDD] <;> rfl
          _ = ((hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) * star (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) := by noncomm_ring
          _ = Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) * star (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) * (Matrix.diagonal (fun i => (Real.sqrt (hHerm.eigenvalues i) : ℂ)) * star (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) := by rw [Matrix.conjTranspose_mul, hstar, hD]
      exact h7 n A B ⟨C, hC⟩ hB
  · intro _
    exact Audit.A2678.prove_claim_7

end Sub.S2678s7
