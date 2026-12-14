import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s2

noncomputable def condPhiRisk (phi : ℝ → ℝ) (eta : ℝ) (alpha : ℝ) : ℝ :=
  eta * phi alpha + (1 - eta) * phi (-alpha)

noncomputable def H (phi : ℝ → ℝ) (eta : ℝ) : ℝ :=
  sInf { condPhiRisk phi eta alpha | alpha : ℝ }

noncomputable def H_minus (phi : ℝ → ℝ) (eta : ℝ) : ℝ :=
  sInf { condPhiRisk phi eta alpha | (alpha : ℝ) (_ : alpha * (2 * eta - 1) ≤ 0) }

def ClassificationCalibrated (phi : ℝ → ℝ) : Prop :=
  ∀ eta : ℝ, eta ≠ 1 / 2 → H_minus phi eta > H phi eta

noncomputable def claim_1 : Prop :=
  ∀ (cX : Type*) [PseudoMetricSpace cX] [MeasurableSpace cX] [BorelSpace cX]
    (D : MeasureTheory.ProbabilityMeasure (cX × ℝ))
    (hD_supp : ∀ᵐ p : cX × ℝ ∂D.toMeasure, p.2 = 1 ∨ p.2 = -1)
    (phi : ℝ → ℝ)
    (h_calib : ClassificationCalibrated phi)
    (h_nonneg : ∀ x, phi x ≥ 0)
    (h_phi0 : phi 0 ≥ 1)
    (psi_inv : ℝ → ℝ)
    (ε : ℝ) (hε : ε ≥ 0)
    (reg_param : ℝ) (hreg : reg_param > 0)
    (f : cX → ℝ) (hf : Measurable f),
    let R_rob : (cX → ℝ) → ℝ := fun g =>
      D.toMeasure.real { p | ∃ x' : cX, dist p.1 x' ≤ ε ∧ g x' * p.2 ≤ 0 }
    let R_nat : (cX → ℝ) → ℝ := fun g =>
      D.toMeasure.real { p | g p.1 * p.2 ≤ 0 }
    let R_nat_star : ℝ := sInf { R_nat g | (g : cX → ℝ) (_ : Measurable g) }
    let R_phi : (cX → ℝ) → ℝ := fun g =>
      ∫ p, phi (g p.1 * p.2) ∂D.toMeasure
    let R_phi_star : ℝ := sInf { R_phi g | (g : cX → ℝ) (_ : Measurable g) }
    let DB_f_eps : Set cX :=
      { x | ∃ x', dist x x' ≤ ε ∧ f x * f x' ≤ 0 }
    let P_bdy : ℝ :=
      D.toMeasure.real { p | p.1 ∈ DB_f_eps ∧ f p.1 * p.2 > 0 }
    let E_max_phi : ℝ :=
      ∫ p, (sSup { phi (f x' * f p.1 / reg_param) | (x' : cX) (_ : dist p.1 x' ≤ ε) }) ∂D.toMeasure
    R_rob f - R_nat_star ≤ psi_inv (R_phi f - R_phi_star) + P_bdy ∧
    psi_inv (R_phi f - R_phi_star) + P_bdy ≤ psi_inv (R_phi f - R_phi_star) + E_max_phi

end Audit.A3471s2
