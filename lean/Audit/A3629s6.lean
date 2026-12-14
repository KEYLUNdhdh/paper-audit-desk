import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s6

open Matrix Finset

def PSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * (A i j * x j)

noncomputable def eig {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  if h : M.IsHermitian then h.eigenvalues i else 0

def enumFinset {n : ℕ} (s : Finset (Fin n)) : Fin s.card → Fin n :=
  fun i => s.orderEmbOfFin rfl i

noncomputable def compBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix (Fin βᶜ.card) (Fin βᶜ.card) ℝ :=
  A.submatrix (enumFinset βᶜ) (enumFinset βᶜ)

noncomputable def schurElim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix (Fin βᶜ.card) (Fin βᶜ.card) ℝ :=
  A.submatrix (enumFinset βᶜ) (enumFinset βᶜ) -
    A.submatrix (enumFinset βᶜ) (enumFinset β) *
      (A.submatrix (enumFinset β) (enumFinset β))⁻¹ *
      A.submatrix (enumFinset β) (enumFinset βᶜ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsHermitian → PSD A →
    ∀ (β : Finset (Fin n)), β.Nonempty → β ≠ Finset.univ →
      (A.submatrix (enumFinset β) (enumFinset β)).det ≠ 0 →
      ∀ r : Fin βᶜ.card,
        eig A ⟨r.val, by
          have hc : βᶜ.card = Fintype.card (Fin n) - β.card := Finset.card_compl β
          have hr := r.isLt
          simp at hc ⊢
          omega⟩ ≤ eig (schurElim A β) r ∧
        eig (schurElim A β) r ≤ eig (compBlock A β) r ∧
        eig (compBlock A β) r ≤
          eig A ⟨r.val + β.card, by
            have hc : βᶜ.card = Fintype.card (Fin n) - β.card := Finset.card_compl β
            have hr := r.isLt
            simp at hc ⊢
            omega⟩

end Audit.A3629s6
