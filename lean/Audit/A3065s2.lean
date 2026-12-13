import Mathlib

set_option autoImplicit false

namespace Audit.A3065s2

def reach {n m : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℂ)) (I : Matrix (Fin n) (Fin m) ℂ) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {y | ∃ P ∈ Algebra.adjoin ℂ S, ∃ v : Fin m → ℂ, P.mulVec (I.mulVec v) = y}
def stabN {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) : Prop := reach {B1, B2, B3} I12 ⊔ reach {B1, B2, B3} I13 ⊔ reach {B1, B2, B3} I23 = ⊤
def stabD {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) : Prop := reach {B1, B2} I12 ⊔ reach {B1, B3} I13 ⊔ reach {B2, B3} I23 = ⊤
def claim_1 : Prop := ∀ (n r1 r2 r3 : ℕ) (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (J12 : Matrix (Fin r3) (Fin n) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (J13 : Matrix (Fin r2) (Fin n) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (J23 : Matrix (Fin r1) (Fin n) ℂ),
  (B1 * B2 - B2 * B1 + I12 * J12 = 0) →
  (B1 * B3 - B3 * B1 + I13 * J13 = 0) →
  (B2 * B3 - B3 * B2 + I23 * J23 = 0) →
  (J12 * B3 = 0) → (J13 * B2 = 0) → (J23 * B1 = 0) →
  (B3 * I12 = 0) → (B2 * I13 = 0) → (B1 * I23 = 0) →
  (stabN B1 B2 B3 I12 I13 I23 ↔ stabD B1 B2 B3 I12 I13 I23)

end Audit.A3065s2
