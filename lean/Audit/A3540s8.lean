import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s8

noncomputable def dotR {d : Nat} (c w : Fin d → ℝ) : ℝ := ∑ i, c i * w i
noncomputable def zStarR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨅ w ∈ S, dotR c w
noncomputable def wStarSetR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {w | w ∈ S ∧ ∀ u ∈ S, dotR c w ≤ dotR c u}
noncomputable def suppR {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ := ⨆ w ∈ S, dotR c w
noncomputable def ellSR {d : Nat} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (hat c : Fin d → ℝ) : ℝ :=
  suppR S (fun i => c i - 2 * hat i) + 2 * dotR hat (wstar c) - zStarR S c
noncomputable def claim_1 : Prop :=
  ∀ {d p m n : Nat} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ))
    (lam : ℝ) (Omega : (Fin d → Fin p → ℝ) → ℝ),
    0 < n → 0 ≤ lam →
    S = {w | ∀ k : Fin m, b k ≤ ∑ i : Fin d, A k i * w i} →
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ cc : Fin d → ℝ, wstar cc ∈ wStarSetR S cc) →
    let Bx : (Fin d → Fin p → ℝ) → Fin n → (Fin d → ℝ) :=
      fun B i j => ∑ t : Fin p, B j t * x i t
    let lhs : (Fin d → Fin p → ℝ) → ℝ :=
      fun B => (n : ℝ)⁻¹ * (∑ i : Fin n, ellSR S wstar (Bx B i) (c i)) + lam * Omega B
    let rhs : (Fin d → Fin p → ℝ) → (Fin n → Fin m → ℝ) → ℝ :=
      fun B pp => (n : ℝ)⁻¹ * (∑ i : Fin n,
        (-(∑ k : Fin m, b k * pp i k)
         + 2 * (∑ a : Fin d, ∑ t : Fin p, wstar (c i) a * x i t * B a t)
         - zStarR S (c i))) + lam * Omega B
    let feas : (Fin d → Fin p → ℝ) → (Fin n → Fin m → ℝ) → Prop :=
      fun B pp => (∀ i : Fin n, ∀ a : Fin d,
        (∑ k : Fin m, A k a * pp i k) = 2 * Bx B i a - c i a) ∧
        (∀ i : Fin n, ∀ k : Fin m, 0 ≤ pp i k)
    (⨅ B : Fin d → Fin p → ℝ, lhs B) =
      ⨅ B : Fin d → Fin p → ℝ, ⨅ pp : Fin n → Fin m → ℝ, ⨅ _ : feas B pp, rhs B pp

end Audit.A3540s8
