import Mathlib

set_option autoImplicit false

namespace Audit.A3041s3

def Word (k t : ℕ) : Type := Fin t → (Fin k ⊕ Fin k)

def letterVal {k : ℕ} (x : Fin k ⊕ Fin k) : FreeGroup (Fin k) :=
  match x with
  | Sum.inl i => FreeGroup.of i
  | Sum.inr i => (FreeGroup.of i)⁻¹

def evalWord {k t : ℕ} (w : Word k t) : FreeGroup (Fin k) :=
  ((List.finRange t).map fun i => letterVal (w i)).prod

noncomputable def bCount (pi : ∀ k t : ℕ, Word k t → ℕ∞) (k : ℕ) (m : ℕ∞) (t : ℕ) : ℕ :=
  Nat.card { w : Word k t // pi k t w = m }

def claim_1 : Prop :=
  ∀ (pi : ∀ k t : ℕ, Word k t → ℕ∞)
    (rk : ∀ k : ℕ, Subgroup (FreeGroup (Fin k)) → ℕ∞)
    (prim : ∀ k : ℕ, Subgroup (FreeGroup (Fin k)) → FreeGroup (Fin k) → Prop),
    (∀ k t (w : Word k t),
      pi k t w = ⨅ J : Subgroup (FreeGroup (Fin k)),
        ⨅ _ : evalWord w ∈ J, ⨅ _ : ¬ prim k J (evalWord w), rk k J) →
    (∀ k t (w : Word k t), pi k t w = 0 ↔ evalWord w = 1) →
    (∀ k t (w : Word k t), pi k t w ≠ ⊤ → pi k t w ≤ (k : ℕ∞)) →
    ∀ k : ℕ, 2 ≤ k →
      (Filter.Tendsto
        (fun t : ℕ => ((bCount pi k 0 (2 * t) : ℝ) ^ (((2 * t : ℕ) : ℝ)⁻¹)))
        Filter.atTop (nhds (2 * Real.sqrt (2 * (k : ℝ) - 1)))) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ k →
        (2 * (m : ℝ) - 1 ≤ Real.sqrt (2 * (k : ℝ) - 1) →
          Filter.Tendsto
            (fun t : ℕ => ((bCount pi k (m : ℕ∞) t : ℝ) ^ ((t : ℝ)⁻¹)))
            Filter.atTop (nhds (2 * Real.sqrt (2 * (k : ℝ) - 1)))) ∧
        (2 * (m : ℝ) - 1 ≥ Real.sqrt (2 * (k : ℝ) - 1) →
          Filter.Tendsto
            (fun t : ℕ => ((bCount pi k (m : ℕ∞) t : ℝ) ^ ((t : ℝ)⁻¹)))
            Filter.atTop
            (nhds ((2 * (m : ℝ) - 1) + (2 * (k : ℝ) - 1) / (2 * (m : ℝ) - 1))))) ∧
      (Filter.Tendsto
        (fun t : ℕ => ((bCount pi k ⊤ t : ℝ) ^ ((t : ℝ)⁻¹)))
        Filter.atTop (nhds (2 * (k : ℝ) - 2 + 2 / (2 * (k : ℝ) - 3))))

end Audit.A3041s3
