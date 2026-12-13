import Mathlib

set_option autoImplicit false

namespace Audit.A3132s13

noncomputable def omegaWeight (n : ℕ) (Na : ℕ) (σ : Equiv.Perm (Fin n)) : ℚ :=
  (Na : ℚ) ^ (((Multiset.card σ.cycleType : ℤ)) - (n : ℤ))

noncomputable def omegaA (n : ℕ) (Na : ℕ) : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n), (omegaWeight n Na σ) • MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) σ

def deltaPerm {n : ℕ} (g : Equiv.Perm (Fin n)) : ℚ :=
  if g = 1 then 1 else 0

noncomputable def corr2 (n : ℕ) (N1 N2 N3 : ℕ)
    (s t : Fin 3 → Equiv.Perm (Fin n)) : ℚ :=
  ∑ μ1 : Equiv.Perm (Fin n), ∑ μ2 : Equiv.Perm (Fin n),
    ∑ σ1 : Equiv.Perm (Fin n), ∑ σ2 : Equiv.Perm (Fin n), ∑ σ3 : Equiv.Perm (Fin n),
    ((N1 : ℚ) ^ n * (N2 : ℚ) ^ n * (N3 : ℚ) ^ n) *
    (omegaWeight n N1 σ1) * (omegaWeight n N2 σ2) * (omegaWeight n N3 σ3) *
    deltaPerm (μ1 * s 0 * μ2 * (t 0)⁻¹ * σ1) *
    deltaPerm (μ1 * s 1 * μ2 * (t 1)⁻¹ * σ2) *
    deltaPerm (μ1 * s 2 * μ2 * (t 2)⁻¹ * σ3)

def claim_1 : Prop :=
  ∀ (n : ℕ) (N : Fin 3 → ℕ) (i : Fin 3) (p : Equiv.Perm (Fin n)),
    MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) p * omegaA n (N i) = omegaA n (N i) * MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) p ∧
  ∀ (N1 N2 N3 : ℕ) (s t : Fin 3 → Equiv.Perm (Fin n))
    (γ1 γ2 γ1' γ2' : Equiv.Perm (Fin n)),
    corr2 n N1 N2 N3 (fun j => γ1 * s j * γ2) (fun j => γ1' * t j * γ2') =
      corr2 n N1 N2 N3 s t

end Audit.A3132s13
