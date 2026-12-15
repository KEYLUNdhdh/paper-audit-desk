import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s16

def kronMat {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) : Matrix (m × p) (n × q) ℂ := fun x y => A x.1 y.1 * B x.2 y.2
def partialB {d : ℕ} (φ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := fun i j => ∑ b : Fin d, φ (i, b) (j, b)
def partialA {d : ℕ} (φ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := fun i j => ∑ a : Fin d, φ (a, i) (a, j)
def claim_1 : Prop := ∀ (d dout : ℕ) (N : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin dout) (Fin dout) ℂ) (Njoint : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ → Matrix (Fin dout × Fin d) (Fin dout × Fin d) ℂ) (U : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ) (φ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ), ρ = (d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) → partialB φ = ρ → partialA φ = ρ → ((∑ j : Fin d, ∑ k : Fin d, Njoint (kronMat (U j k) (1 : Matrix (Fin d) (Fin d) ℂ) * φ)) = kronMat (N (partialB φ)) (partialA φ)) ∧ ((∑ j : Fin d, ∑ k : Fin d, Njoint (kronMat (U j k) (1 : Matrix (Fin d) (Fin d) ℂ) * φ)) = kronMat (N ρ) ρ)

end Audit.A3828s16
