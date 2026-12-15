import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s8

noncomputable def inradius (D : ℕ) (Ω : Set (Fin D → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ c : Fin D → ℝ, Metric.ball c r ⊆ Ω}

def claim_1 : Prop :=
  ∀ D : ℕ, ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧
    ∀ m : ℕ, 1 ≤ m →
      ∀ a : Fin D → ZMod m,
        ∀ Ω : Set (Fin D → ℝ),
          IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
          C * (m : ℝ) ≤ inradius D Ω →
          ∃ e : ℝ, |e| ≤ K * ((m : ℝ) / inradius D Ω) ∧
            ((Set.ncard {X : Fin D → ℤ | (fun i => ((X i : ℝ))) ∈ Ω ∧
                ∀ i, ((X i : ZMod m)) = a i} : ℝ) /
              (Set.ncard {X : Fin D → ℤ | (fun i => ((X i : ℝ))) ∈ Ω} : ℝ)) =
              (1 + e) * ((m : ℝ) ^ D)⁻¹

end Audit.A3138s8
