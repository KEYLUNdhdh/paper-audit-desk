import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s15

open Filter
open scoped Topology

def FolnerSeqNat (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧ ∀ m : ℕ, Tendsto
    (fun N : ℕ => (((Finset.image (fun x : ℕ => x + m) (Φ N) \ Φ N) ∪
      (Φ N \ Finset.image (fun x : ℕ => x + m) (Φ N))).card : ℝ) / ((Φ N).card : ℝ))
    atTop (nhds 0)

def TrigPolyNat (a : ℕ → ℂ) : Prop :=
  ∃ J : ℕ, ∃ c : ℕ → ℂ, ∃ th : ℕ → ℝ,
    (∀ j : ℕ, j < J → 0 ≤ th j ∧ th j < 1) ∧
    ∀ n : ℕ, a n = ∑ j ∈ Finset.range J,
      c j * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (th j : ℂ))

def claim_1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ Φ : ℕ → Finset ℕ, FolnerSeqNat Φ →
    Tendsto
      (fun N : ℕ => (((Φ N).card : ℂ))⁻¹ * ∑ n ∈ Φ N,
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)))
      atTop (nhds 0) ∧
    ∀ a b : ℕ → ℂ, TrigPolyNat a → TrigPolyNat b →
      ∃ L : ℂ, Tendsto
        (fun N : ℕ => (((Φ N).card : ℂ))⁻¹ * ∑ n ∈ Φ N, a n * star (b n))
        atTop (nhds L)

end Audit.A3307s15
