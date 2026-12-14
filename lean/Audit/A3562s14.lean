import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s14

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (B : Set (Fin d → ℝ)) (Γ : AddSubgroup (Fin d → ℝ)),
      IsOpen B → B.Nonempty → Convex ℝ B →
      (∀ x ∈ B, -x ∈ B) →
      (∃ v0 : Fin d → (Fin d → ℝ), LinearIndependent ℝ v0 ∧
        ∀ x, x ∈ Γ ↔ ∃ c : Fin d → ℤ, x = ∑ i, (c i) • v0 i) →
      ∃ w : Fin d → (Fin d → ℝ), (∀ i, w i ∈ Γ) ∧ LinearIndependent ℝ w ∧
        ∃ N : Fin d → ℕ, (∀ i, 0 < N i) ∧
          {x | ∃ m : Fin d → ℤ,
            (∀ i, -((N i : ℝ)) < (m i : ℝ) ∧ (m i : ℝ) < (N i : ℝ)) ∧
            x = ∑ i, (m i) • w i} ⊆ B ∩ (Γ : Set (Fin d → ℝ)) ∧
          B ∩ (Γ : Set (Fin d → ℝ)) ⊆
          {x | ∃ m : Fin d → ℤ,
            (∀ i, -((d : ℝ) ^ (C * (d : ℝ)) * (N i : ℝ)) < (m i : ℝ) ∧
                  (m i : ℝ) < (d : ℝ) ^ (C * (d : ℝ)) * (N i : ℝ)) ∧
            x = ∑ i, (m i) • w i}

end Audit.A3562s14
