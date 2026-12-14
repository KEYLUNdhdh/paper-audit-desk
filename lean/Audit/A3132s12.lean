import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s12

noncomputable def cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleFactorsFinset.card + (Finset.univ.filter fun i => σ i = i).card

noncomputable def omegaFun {n : ℕ} (N : ℕ) : Equiv.Perm (Fin n) → ℂ :=
  fun σ => (N : ℂ) ^ ((cycleCount σ : ℤ) - (n : ℤ))

noncomputable def embedFun {n : ℕ} (g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) → ℂ :=
  fun x => if x = g then 1 else 0

noncomputable def algMul {n : ℕ} (a b : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ :=
  fun g => ∑ x : Equiv.Perm (Fin n), a x * b (x⁻¹ * g)

noncomputable def deltaFun {n : ℕ} (a : Equiv.Perm (Fin n) → ℂ) : ℂ :=
  a 1

noncomputable def corrOrig {n : ℕ} (N1 N2 N3 : ℕ)
    (σ1 σ2 σ3 τ1 τ2 τ3 : Equiv.Perm (Fin n)) : ℂ :=
  ∑ μ1 : Equiv.Perm (Fin n), ∑ μ2 : Equiv.Perm (Fin n),
    ((N1 : ℂ) ^ n * (N2 : ℂ) ^ n * (N3 : ℂ) ^ n) *
      deltaFun (algMul (embedFun (μ1 * σ1 * μ2 * τ1⁻¹)) (omegaFun N1)) *
      deltaFun (algMul (embedFun (μ1 * σ2 * μ2 * τ2⁻¹)) (omegaFun N2)) *
      deltaFun (algMul (embedFun (μ1 * σ3 * μ2 * τ3⁻¹)) (omegaFun N3))

noncomputable def corrSimplified {n : ℕ} (N1 N2 N3 : ℕ)
    (σ1 σ2 σ3 τ1 τ2 τ3 : Equiv.Perm (Fin n)) : ℂ :=
  (n.factorial : ℂ) * ∑ μ : Equiv.Perm (Fin n),
    deltaFun (algMul (algMul (embedFun ((τ1⁻¹ * τ2)⁻¹ * μ⁻¹ * (σ1⁻¹ * σ2) * μ)) (omegaFun N1)) (omegaFun N2)) *
    deltaFun (algMul (algMul (embedFun ((τ1⁻¹ * τ3)⁻¹ * μ⁻¹ * (σ1⁻¹ * σ3) * μ)) (omegaFun N1)) (omegaFun N3))

def claim_1 : Prop :=
  ∀ (n : ℕ) (N1 N2 N3 : ℕ)
    (σ1 σ2 σ3 τ1 τ2 τ3 : Equiv.Perm (Fin n)),
    corrOrig N1 N2 N3 σ1 σ2 σ3 τ1 τ2 τ3 =
      corrSimplified N1 N2 N3 σ1 σ2 σ3 τ1 τ2 τ3

end Audit.A3132s12
