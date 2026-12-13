import Mathlib

set_option autoImplicit false

namespace Audit.A3065s5

def d1Fun {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (J12 : Matrix (Fin r3) (Fin n) ℂ) (J13 : Matrix (Fin r2) (Fin n) ℂ) (J23 : Matrix (Fin r1) (Fin n) ℂ) (v : Fin n → ℂ) : (Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r1 → ℂ) × (Fin r2 → ℂ) × (Fin r3 → ℂ) := (B3.mulVec v, -(B2.mulVec v), B1.mulVec v, J23.mulVec v, -(J13.mulVec v), J12.mulVec v)
def d2Fun {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (J12 : Matrix (Fin r3) (Fin n) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (J13 : Matrix (Fin r2) (Fin n) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (J23 : Matrix (Fin r1) (Fin n) ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r1 → ℂ) × (Fin r2 → ℂ) × (Fin r3 → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r3 → ℂ) × (Fin r2 → ℂ) × (Fin r1 → ℂ) := (B2.mulVec x.1 + B3.mulVec x.2.1 + I23.mulVec x.2.2.2.1, -(B1.mulVec x.1) + B3.mulVec x.2.2.1 + I13.mulVec x.2.2.2.2.1, -(B1.mulVec x.2.1) - B2.mulVec x.2.2.1 + I12.mulVec x.2.2.2.2.2, J12.mulVec x.1, J13.mulVec x.2.1, J23.mulVec x.2.2.1)
def d3Fun {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r3 → ℂ) × (Fin r2 → ℂ) × (Fin r1 → ℂ)) : Fin n → ℂ := B1.mulVec x.1 + B2.mulVec x.2.1 + B3.mulVec x.2.2.1 + I12.mulVec x.2.2.2.1 + I13.mulVec x.2.2.2.2.1 + I23.mulVec x.2.2.2.2.2
def claim_1 : Prop := ∀ (n r1 r2 r3 : ℕ) (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (J12 : Matrix (Fin r3) (Fin n) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (J13 : Matrix (Fin r2) (Fin n) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (J23 : Matrix (Fin r1) (Fin n) ℂ),
  (B1 * B2 - B2 * B1 + I12 * J12 = 0) →
  (B1 * B3 - B3 * B1 + I13 * J13 = 0) →
  (B2 * B3 - B3 * B2 + I23 * J23 = 0) →
  (B3 * I12 = 0) → (B2 * I13 = 0) → (B1 * I23 = 0) →
  (J12 * B3 = 0) → (J13 * B2 = 0) → (J23 * B1 = 0) →
  ((∀ v : Fin n → ℂ, d2Fun B1 B2 B3 I12 J12 I13 J13 I23 J23 (d1Fun B1 B2 B3 J12 J13 J23 v) = 0) ∧
   (∀ x : (Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) × (Fin r1 → ℂ) × (Fin r2 → ℂ) × (Fin r3 → ℂ), d3Fun B1 B2 B3 I12 I13 I23 (d2Fun B1 B2 B3 I12 J12 I13 J13 I23 J23 x) = 0))

end Audit.A3065s5
