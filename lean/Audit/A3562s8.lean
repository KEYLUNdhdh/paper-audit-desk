import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s8

def ksumset {G : Type} [AddCommGroup G] (A : Set G) (k : ℕ) : Set G :=
  {x | ∃ f : Fin k → G, ( ∀ i, f i ∈ A) ∧ ∑ i, f i = x}
def claim_1 : Prop :=
  ∀ (eps0 eps1 eps2 : ℝ), 0 < eps0 → 0 < eps1 → 0 < eps2 →
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (dpm : ℝ)
      (Lambda : Finset F),
      (C : ℝ)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (Fintype.card F : ℝ) ≤
        (Lambda.card : ℝ) ∧
      (Lambda.card : ℝ) ≤
        (C : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (Fintype.card F : ℝ) ∧
      ∀ k : ℕ, 4 ≤ k →
        ((ksumset (Lambda : Set F) k).ncard : ℝ) ≤
          (Nat.choose (C + k - 3) (k - 2) : ℝ) * (C : ℝ) *
            (2 : ℝ) ^ (-((n : ℝ) - dpm)) * (Fintype.card F : ℝ)

end Audit.A3562s8
