import Mathlib

set_option autoImplicit false

namespace Audit.A3065s1

def mu12 {n r3 : ℕ} (B1 B2 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (J12 : Matrix (Fin r3) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := B1 * B2 - B2 * B1 + I12 * J12
def mu13 {n r2 : ℕ} (B1 B3 : Matrix (Fin n) (Fin n) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (J13 : Matrix (Fin r2) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := B1 * B3 - B3 * B1 + I13 * J13
def mu23 {n r1 : ℕ} (B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (J23 : Matrix (Fin r1) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := B2 * B3 - B3 * B2 + I23 * J23
def WfrTr {n r1 r2 r3 : ℕ} (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (J12 : Matrix (Fin r3) (Fin n) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (J13 : Matrix (Fin r2) (Fin n) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (J23 : Matrix (Fin r1) (Fin n) ℂ) : ℂ := Matrix.trace (B3 * mu12 B1 B2 I12 J12 + B2 * mu13 B1 B3 I13 J13 + B1 * mu23 B2 B3 I23 J23)
def claim_1 : Prop := ∀ (n r1 r2 r3 : ℕ) (B1 B2 B3 : Matrix (Fin n) (Fin n) ℂ) (I12 : Matrix (Fin n) (Fin r3) ℂ) (J12 : Matrix (Fin r3) (Fin n) ℂ) (I13 : Matrix (Fin n) (Fin r2) ℂ) (J13 : Matrix (Fin r2) (Fin n) ℂ) (I23 : Matrix (Fin n) (Fin r1) ℂ) (J23 : Matrix (Fin r1) (Fin n) ℂ),
  (∀ H : Matrix (Fin n) (Fin n) ℂ, fderiv ℂ (fun X => WfrTr X B2 B3 I12 J12 I13 J13 I23 J23) B1 H = Matrix.trace (mu23 B2 B3 I23 J23 * H)) ∧
  (∀ H : Matrix (Fin n) (Fin n) ℂ, fderiv ℂ (fun X => WfrTr B1 X B3 I12 J12 I13 J13 I23 J23) B2 H = Matrix.trace (mu13 B1 B3 I13 J13 * H)) ∧
  (∀ H : Matrix (Fin n) (Fin n) ℂ, fderiv ℂ (fun X => WfrTr B1 B2 X I12 J12 I13 J13 I23 J23) B3 H = Matrix.trace (mu12 B1 B2 I12 J12 * H)) ∧
  (∀ H : Matrix (Fin n) (Fin r3) ℂ, fderiv ℂ (fun X => WfrTr B1 B2 B3 X J12 I13 J13 I23 J23) I12 H = Matrix.trace ((J12 * B3) * H)) ∧
  (∀ H : Matrix (Fin r3) (Fin n) ℂ, fderiv ℂ (fun X => WfrTr B1 B2 B3 I12 X I13 J13 I23 J23) J12 H = Matrix.trace (B3 * I12 * H)) ∧
  (∀ H : Matrix (Fin n) (Fin r2) ℂ, fderiv ℂ (fun X => WfrTr B1 B2 B3 I12 J12 X J13 I23 J23) I13 H = Matrix.trace ((J13 * B2) * H)) ∧
  (∀ H : Matrix (Fin r2) (Fin n) ℂ, fderiv ℂ (fun X => WfrTr B1 B2 B3 I12 J12 I13 X I23 J23) J13 H = Matrix.trace (B2 * I13 * H)) ∧
  (∀ H : Matrix (Fin n) (Fin r1) ℂ, fderiv ℂ (fun X => WfrTr B1 B2 B3 I12 J12 I13 J13 X J23) I23 H = Matrix.trace ((J23 * B1) * H)) ∧
  (∀ H : Matrix (Fin r1) (Fin n) ℂ, fderiv ℂ (fun X => WfrTr B1 B2 B3 I12 J12 I13 J13 I23 X) J23 H = Matrix.trace (B1 * I23 * H))

end Audit.A3065s1
