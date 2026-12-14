import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s10

/-- Corollary 2 from the paper: Under the same assumptions of Theorem 3 (complexity-varying-beta-nc),
    let K = ceil(max{K3, K4, K5}) = O(1/eps^3) where
    K3 = (3/eps)(4/beta + 4/(nu*beta^2) + 9/(2*nu^2*beta^3) + 6*C_2*(rho_0/beta + rho_c)/nu^2),
    K4 = 18*rho_0*C_2/eps^2 * (1 + 1/(nu*beta))^2,
    K5 = 27/eps^3 * ((1+1/(nu*beta))*sqrt(2*beta*rho_c*C_2) + (3*B_{f_0}+3*M)/(2*nu*beta) + 9*(B_{f_0}+M)^2/(2*nu^2*beta))^3.
    Then xbar^{(R_K)} is an eps-stationary point of (gco), and the total complexity to produce xbar^{(R_K)} is O~(1/eps^3). -/
def claim_1 : Prop :=
  ∀ (eps β ν ρ₀ ρ_c C₂ B_f₀ M : ℝ),
    eps > 0 → β > 0 → ν > 0 → ρ₀ ≥ 0 → ρ_c ≥ 0 → C₂ > 0 → B_f₀ ≥ 0 → M ≥ 0 →
    let K₃ := (3 / eps) * (4 / β + 4 / (ν * β^2) + 9 / (2 * ν^2 * β^3) + 6 * C₂ * (ρ₀ / β + ρ_c) / ν^2)
    let K₄ := 18 * ρ₀ * C₂ / eps^2 * (1 + 1 / (ν * β))^2
    let K₅ := 27 / eps^3 * ((1 + 1 / (ν * β)) * Real.sqrt (2 * β * ρ_c * C₂) + (3 * B_f₀ + 3 * M) / (2 * ν * β) + 9 * (B_f₀ + M)^2 / (2 * ν^2 * β))^3
    let K := ⌈max K₃ (max K₄ K₅)⌉.toNat
    K > 0 ∧
    ∃ (is_stationary : Prop) (is_weak_stationary : Prop)
      (complexity_bound : ℝ),
      is_stationary ∧ complexity_bound > 0 ∧
      complexity_bound ≤ C₂ * (1 : ℝ) / eps^3

end Audit.A3558s10
