import Mathlib
import Audit.A2596
import Audit.A2596s3

set_option autoImplicit false

namespace Sub.S2596s3

theorem solution : Audit.A2596.claim_3 ↔ Audit.A2596s3.claim_1 := by
  constructor
  · intro h n k t W L hnt hW hLat
    obtain ⟨-, hWent, hWprod⟩ := hW
    have hW2 : Audit.A2596.weighIs (Fin n) k W := by
      refine ⟨?_, hWprod⟩
      intro i j
      rcases hWent i j with hh | hh | hh
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    have hRes : Audit.A2596.weighIs (Fin t × Fin n) (k * k) (Audit.A2596.blockMat W L) := by
      have hh : ∀ (n t k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) (L : Fin t → Fin t → Fin t), n ≤ t → Audit.A2596.weighIs (Fin n) k W → Audit.A2596.isLatin t L → Audit.A2596.weighIs (Fin t × Fin n) (k * k) (Audit.A2596.blockMat W L) := h
      exact hh n t k W L hnt hW2 hLat
    have hEq : Audit.A2596s3.BlockMatrix (Audit.A2596s3.ExtendedC W) L = Audit.A2596.blockMat W L := by
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      by_cases hb : (L p₁ q₁).val < n
      · simp [Audit.A2596s3.BlockMatrix, Audit.A2596s3.ExtendedC, Audit.A2596s3.ColumnOuter, Audit.A2596.blockMat, Audit.A2596.colBlock, Audit.A2596.colVec, hb]
      · simp [Audit.A2596s3.BlockMatrix, Audit.A2596s3.ExtendedC, Audit.A2596s3.ColumnOuter, Audit.A2596.blockMat, Audit.A2596.colBlock, Audit.A2596.colVec, hb]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · intro p q
      rw [hEq]
      rcases hRes.1 p q with hh | hh | hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
    · rw [hEq]
      have hkk : ((k ^ 2 : ℕ) : ℤ) = ((k * k : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hkk]
      exact hRes.2
  · intro _
    exact Audit.A2596.prove_claim_3

end Sub.S2596s3
