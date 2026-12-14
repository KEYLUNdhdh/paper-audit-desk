import Mathlib
import Audit.A3313
import Audit.A3313s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3313s50

theorem solution : Audit.A3313.claim_50 ↔ Audit.A3313s50.claim_1 := by
  constructor
  · intro h m n A B
    obtain ⟨U, W, hUW, hWU, h1, h2⟩ := h (Fin m) (Fin n) A B
    unfold Audit.A3313.rdDiagBy at h1 h2
    obtain ⟨d1, hd1⟩ := h1
    obtain ⟨d2, hd2⟩ := h2
    exact ⟨W, U, hWU, hUW, d1, d2, hd1, hd2⟩
  · intro h V E _ _ _ _ A B
    set eV := Fintype.equivFin V with heV
    set eE := Fintype.equivFin E with heE
    set eP : (V × E) ≃ (Fin (Fintype.card V) × Fin (Fintype.card E)) :=
      Equiv.prodCongr eV eE with heP
    have hsubmul : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
        [DecidableEq β] (e : α ≃ β) (M N : Matrix β β ℂ),
        M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
      intro α β _ _ _ _ e M N
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun k => M (e i) k * N k (e j))
    have hsub1 : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
        [DecidableEq β] (e : α ≃ β),
        (1 : Matrix β β ℂ).submatrix e e = 1 := by
      intro α β _ _ _ _ e
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq e]
    have hsubdiag : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
        [DecidableEq β] (e : α ≃ β) (d : β → ℂ),
        (Matrix.diagonal d).submatrix e e = Matrix.diagonal (d ∘ e) := by
      intro α β _ _ _ _ e d
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq e]
    obtain ⟨S, T, hST, hTS, d1, d2, hd1, hd2⟩ :=
      h (Fintype.card V) (Fintype.card E)
        (A.submatrix eV.symm eV.symm) (B.submatrix eE.symm eE.symm)
    refine ⟨T.submatrix eP eP, S.submatrix eP eP, ?_, ?_, ?_, ?_⟩
    · rw [hsubmul eP T S, hTS, hsub1 eP]
    · rw [hsubmul eP S T, hST, hsub1 eP]
    · unfold Audit.A3313.rdDiagBy
      refine ⟨d1 ∘ eP, ?_⟩
      have hKA : Matrix.kronecker A (1 : Matrix E E ℂ) =
          (Matrix.kronecker (A.submatrix eV.symm eV.symm)
            (1 : Matrix (Fin (Fintype.card E)) (Fin (Fintype.card E)) ℂ)).submatrix eP eP := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        by_cases h2 : i2 = j2
        · subst h2
          simp [heP, Matrix.kronecker_apply, Matrix.submatrix_apply]
        · have h2' : eE i2 ≠ eE j2 := fun hh => h2 (eE.injective hh)
          simp [heP, Matrix.kronecker_apply, Matrix.submatrix_apply,
            Matrix.one_apply_ne h2, Matrix.one_apply_ne h2']
      calc T.submatrix eP eP * Matrix.kronecker A (1 : Matrix E E ℂ) *
            S.submatrix eP eP
          = (T * Matrix.kronecker (A.submatrix eV.symm eV.symm)
              (1 : Matrix (Fin (Fintype.card E)) (Fin (Fintype.card E)) ℂ) *
              S).submatrix eP eP := by
            rw [hKA, ← hsubmul, ← hsubmul]
        _ = Matrix.diagonal (d1 ∘ eP) := by
            rw [hd1, hsubdiag]
    · unfold Audit.A3313.rdDiagBy
      refine ⟨d2 ∘ eP, ?_⟩
      have hKB : Matrix.kronecker (1 : Matrix V V ℂ) B =
          (Matrix.kronecker (1 : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ)
            (B.submatrix eE.symm eE.symm)).submatrix eP eP := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        by_cases h1 : i1 = j1
        · subst h1
          simp [heP, Matrix.kronecker_apply, Matrix.submatrix_apply]
        · have h1' : eV i1 ≠ eV j1 := fun hh => h1 (eV.injective hh)
          simp [heP, Matrix.kronecker_apply, Matrix.submatrix_apply,
            Matrix.one_apply_ne h1, Matrix.one_apply_ne h1']
      calc T.submatrix eP eP * Matrix.kronecker (1 : Matrix V V ℂ) B *
            S.submatrix eP eP
          = (T * Matrix.kronecker
              (1 : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ)
              (B.submatrix eE.symm eE.symm) * S).submatrix eP eP := by
            rw [hKB, ← hsubmul, ← hsubmul]
        _ = Matrix.diagonal (d2 ∘ eP) := by
            rw [hd2, hsubdiag]

end Sub.S3313s50
