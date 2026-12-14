import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s6

noncomputable def eigNat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : ℝ :=
  if h : M.IsHermitian then if hk : k < m then h.eigenvalues ⟨k, hk⟩ else 0 else 0

def embFin {n : ℕ} (s : Finset (Fin n)) : Fin s.card → Fin n :=
  fun i => s.orderEmbOfFin rfl i

def princ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    Matrix (Fin s.card) (Fin s.card) ℝ :=
  A.submatrix (embFin s) (embFin s)

def rect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : Finset (Fin n)) :
    Matrix (Fin s.card) (Fin t.card) ℝ :=
  A.submatrix (embFin s) (embFin t)

noncomputable def schurCompl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix (Fin βᶜ.card) (Fin βᶜ.card) ℝ :=
  princ A βᶜ - rect A βᶜ β * (princ A β)⁻¹ * rect A β βᶜ

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsHermitian → A.PosSemidef →
    ∀ β : Finset (Fin n),
      β.Nonempty → β ≠ Finset.univ →
      IsUnit (princ A β).det →
      ∀ r : ℕ, 1 ≤ r → r ≤ n - β.card →
        eigNat A (r - 1) ≤ eigNat (schurCompl A β) (r - 1) ∧
        eigNat (schurCompl A β) (r - 1) ≤ eigNat (princ A βᶜ) (r - 1) ∧
        eigNat (princ A βᶜ) (r - 1) ≤ eigNat A (r + β.card - 1)

end Audit.A3629s6
