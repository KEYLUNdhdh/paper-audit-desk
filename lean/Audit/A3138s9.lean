import Mathlib

set_option autoImplicit false

namespace Audit.A3138s9

noncomputable def inradiusOf {D : ℕ} (Ω : Set (Fin D → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ c : Fin D → ℝ, 0 < r ∧ Metric.ball c r ⊆ Ω}

def isConvexBody {D : ℕ} (Ω : Set (Fin D → ℝ)) : Prop :=
  IsOpen Ω ∧ (∃ R : ℝ, ∀ x ∈ Ω, ‖x‖ ≤ R) ∧ Convex ℝ Ω

noncomputable def avgLat {D : ℕ} (Ω : Set (Fin D → ℝ)) (f : (Fin D → ℤ) → ℝ) : ℝ :=
  (∑' x : Fin D → ℤ, Set.indicator {x : Fin D → ℤ | (fun i => ((x i : ℤ) : ℝ)) ∈ Ω} f x) /
    (∑' x : Fin D → ℤ, Set.indicator {x : Fin D → ℤ | (fun i => ((x i : ℤ) : ℝ)) ∈ Ω} (fun _ => (1 : ℝ)) x)

noncomputable def avgMod {D m : ℕ} (f : (Fin D → ℤ) → ℝ) : ℝ :=
  (∑ y : Fin D → Fin m, f (fun i => (((y i).val : ℕ) : ℤ))) / ((m : ℝ) ^ D)

def claim_1 : Prop :=
  ∀ D : ℕ, ∃ C_D K_D : ℝ, 0 < C_D ∧ 0 ≤ K_D ∧
    ∀ m : ℕ, 1 ≤ m →
      ∀ f : (Fin D → ℤ) → ℝ,
        (∀ x, 0 ≤ f x) →
        (∀ x y : Fin D → ℤ, (∀ i, ((m : ℤ)) ∣ y i - x i) → f y = f x) →
        ∀ Ω : Set (Fin D → ℝ),
          isConvexBody Ω →
          C_D * (m : ℝ) ≤ inradiusOf Ω →
          ∃ ε : ℝ, avgLat Ω f = (1 + ε) * avgMod (D := D) (m := m) f ∧
            |ε| ≤ K_D * ((m : ℝ) / inradiusOf Ω)

end Audit.A3138s9
