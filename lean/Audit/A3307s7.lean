import Mathlib

set_option autoImplicit false

namespace Audit.A3307s7

noncomputable def folnerSeqN (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => (((Φ N).image (fun x => x + m) \ Φ N) ∪
      (Φ N \ (Φ N).image (fun x => x + m))).card / (Φ N).card)
    Filter.atTop (nhds 0)

noncomputable def upperDensN (Φ : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun N => (((Φ N : Set ℕ) ∩ A).ncard : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop

def densExistsGeN (Φ : ℕ → Finset ℕ) (A : Set ℕ) (ε : ℝ) : Prop :=
  ∃ x : ℝ, Filter.Tendsto
    (fun N => (((Φ N : Set ℕ) ∩ A).ncard : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds x) ∧ ε ≤ x

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ) (Aseq : ℕ → Set ℕ),
    folnerSeqN Φ →
    (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, densExistsGeN Φ (Aseq n) ε) →
    ∃ σ : ℕ → ℕ, Function.Injective σ ∧
      ∀ n : ℕ, 0 < upperDensN Φ (⋂ k ∈ Set.Icc 1 n, Aseq (σ k))

end Audit.A3307s7
