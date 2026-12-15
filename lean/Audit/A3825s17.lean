import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s17

def fidSq {n : ℕ} (sq : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) : ℂ := (Matrix.trace (sq ρ * σ * sq ρ)) ^ 2
def claim_1 : Prop := ∀ (n : ℕ) (sq : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (ρ σ : Matrix (Fin n) (Fin n) ℂ), (∀ x : Matrix (Fin n) (Fin n) ℂ, sq x * sq x = x) → fidSq sq ρ σ = (Matrix.trace (sq ρ * σ * sq ρ)) ^ 2

end Audit.A3825s17
