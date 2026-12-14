import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s9

def GeneratesLattice {d : ℕ} (Γ : AddSubgroup (Fin d → ℝ)) (w : Fin d → (Fin d → ℝ)) : Prop :=
  (∀ i, w i ∈ Γ) ∧ ∀ x : Fin d → ℝ, x ∈ Γ → x ∈ Submodule.span ℤ (Set.range w)

noncomputable def LatticeVolume {d : ℕ} (Γ : AddSubgroup (Fin d → ℝ)) : ℝ :=
  sInf {x : ℝ | ∃ w : Fin d → (Fin d → ℝ), LinearIndependent ℝ w ∧ GeneratesLattice Γ w ∧ x = |Matrix.det (Matrix.of fun i j => w j i)|}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (Γ : AddSubgroup (Fin d → ℝ)),
    DiscreteTopology Γ →
    (∃ w : Fin d → (Fin d → ℝ), LinearIndependent ℝ w ∧ GeneratesLattice Γ w) →
    ∃ w : Fin d → (Fin d → ℝ), LinearIndependent ℝ w ∧ GeneratesLattice Γ w ∧
      (∏ i, ‖w i‖) ≤ Real.rpow (C * (d : ℝ)) (C * (d : ℝ)) * LatticeVolume Γ

end Audit.A3562s9
