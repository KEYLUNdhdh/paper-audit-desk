import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s22

noncomputable def degGamma (lam : ℝ) (z : ℂ) : ℂ :=
  ((lam : ℂ) ^ (-z) * Complex.Gamma z * Complex.Gamma ((lam : ℂ)⁻¹ - z)) / Complex.Gamma ((lam : ℂ)⁻¹)

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z : ℂ,
    (∀ k : ℕ, z ≠ -(k : ℂ)) → (∀ k : ℕ, z ≠ (lam : ℂ)⁻¹ + (k : ℂ)) →
    (degGamma lam z =
      ((lam : ℂ) ^ (-z) / Complex.Gamma ((lam : ℂ)⁻¹)) *
        (1 / (z * ((lam : ℂ)⁻¹ - z))) *
        tprod (fun n : ℕ =>
          ((((n : ℂ) + 1 + 1) / ((n : ℂ) + 1)) ^ ((lam : ℂ)⁻¹)) *
            (((n : ℂ) + 1) / (((n : ℂ) + 1) + z)) *
            (((n : ℂ) + 1) / (((n : ℂ) + 1) + ((lam : ℂ)⁻¹ - z)))
        ) ∧
    Filter.Tendsto
      (fun m : ℕ =>
        ((lam : ℂ) ^ (-z) / Complex.Gamma ((lam : ℂ)⁻¹)) *
          (1 / (z * ((lam : ℂ)⁻¹ - z))) *
          ((((m : ℂ) ^ ((lam : ℂ)⁻¹)) * (Nat.factorial (m - 1) : ℂ) /
              ∏ j ∈ Finset.range (m - 1), ((j : ℂ) + 1 + z)) *
            ((Nat.factorial (m - 1) : ℂ) /
              ∏ j ∈ Finset.range (m - 1), ((j : ℂ) + 1 + ((lam : ℂ)⁻¹ - z)))))
      Filter.atTop (nhds (degGamma lam z)) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        ((lam : ℂ) ^ (-z) / Complex.Gamma ((lam : ℂ)⁻¹)) *
          ((((n : ℂ) ^ ((lam : ℂ)⁻¹)) * ((Nat.factorial (n - 1) : ℂ)) ^ 2) /
            ((∏ j ∈ Finset.range n, (z + (j : ℂ))) *
              (∏ j ∈ Finset.range n, (((lam : ℂ)⁻¹ - z) + (j : ℂ))))))
      Filter.atTop (nhds (degGamma lam z)))

end Audit.A3331s22
