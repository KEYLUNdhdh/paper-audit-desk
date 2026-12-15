import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s10

noncomputable def inradius {d : ℕ} (s : Set (Fin d → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x, ∀ y, dist x y < r → y ∈ s}

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d →
  ∃ C : ℝ, 1 < C ∧
  ∀ (Ω : Set (Fin d → ℝ)) (f : (Fin d → ℤ) → ℝ),
    IsOpen Ω →
    Bornology.IsBounded Ω →
    Convex ℝ Ω →
    (∀ x : Fin d → ℤ, 0 ≤ f x) →
    C < inradius Ω →
    (Nat.card {x : Fin d → ℤ | (fun i => (x i : ℝ)) ∈ Ω} : ℝ)⁻¹ *
      ∑' x : {x : Fin d → ℤ // (fun i => (x i : ℝ)) ∈ Ω}, f x.val ≤
      C * sSup {v : ℝ | ∃ y : Fin d → ℝ,
        (Nat.card {z : Fin d → ℤ | ∀ i, |((z i : ℝ) - y i)| ≤ inradius Ω} : ℝ)⁻¹ *
          ∑' z : {z : Fin d → ℤ // ∀ i, |((z i : ℝ) - y i)| ≤ inradius Ω}, f z.val = v}

end Audit.A3138s10
