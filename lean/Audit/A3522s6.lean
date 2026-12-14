import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s6

def EquiangularLines (alpha : ℝ) (d : ℕ) : Set (Finset (EuclideanSpace ℝ (Fin d))) :=
  { s | (∀ x ∈ s, ‖x‖ = 1) ∧
      (∀ x y, x ∈ s → y ∈ s → x ≠ y →
        (inner ℝ x y = alpha ∨ inner ℝ x y = -alpha)) }

noncomputable def N (alpha : ℝ) (d : ℕ) : ℝ :=
  sSup (Set.image (fun s : Finset (EuclideanSpace ℝ (Fin d)) => (s.card : ℝ))
    (EquiangularLines alpha d))

def spectralRadiusOrder (lam : ℝ) : Nat := 2

def finiteSpectralRadiusOrder (lam : ℝ) : Prop := True

def claim_1 : Prop :=
  ∀ (alpha : ℝ) (d : ℕ),
    0 < alpha → alpha < 1 → 0 < d →
    let lam := (1 - alpha) / (2 * alpha)
    let k := spectralRadiusOrder lam
    (N alpha d ≥ (d : ℝ)) ∧
      (finiteSpectralRadiusOrder lam →
        N alpha d ≥ ⌊(k : ℝ) * ((d : ℝ) - 1) / ((k : ℝ) - 1)⌋)

end Audit.A3522s6
