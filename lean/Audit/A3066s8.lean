import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s8

open MeasureTheory

noncomputable def fpRate {k : ℕ} (P : Measure ((Fin k → ℝ) × Bool)) (h : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ p in {p : (Fin k → ℝ) × Bool | p.2 = false}, h p.1 ∂P) /
    P.real {p : (Fin k → ℝ) × Bool | p.2 = false}

noncomputable def fnRate {k : ℕ} (P : Measure ((Fin k → ℝ) × Bool)) (h : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ p in {p : (Fin k → ℝ) × Bool | p.2 = true}, (1 - h p.1) ∂P) /
    P.real {p : (Fin k → ℝ) × Bool | p.2 = true}

noncomputable def costRate {k : ℕ} (P : Measure ((Fin k → ℝ) × Bool)) (a b : ℝ) (h : (Fin k → ℝ) → ℝ) : ℝ :=
  a * fpRate P h + b * fnRate P h

noncomputable def perfectCalibrated {k : ℕ} (P : Measure ((Fin k → ℝ) × Bool)) (h : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ v : ℝ, v ∈ Set.Icc (0 : ℝ) 1 →
    P.real {q : (Fin k → ℝ) × Bool | q.2 = true ∧ h q.1 = v} /
      P.real {q : (Fin k → ℝ) × Bool | h q.1 = v} = v

def claim_1 : Prop :=
  ∀ (k : ℕ) (P : Measure ((Fin k → ℝ) × Bool)), IsProbabilityMeasure P →
  ∀ (μt a b : ℝ) (ht ht' : (Fin k → ℝ) → ℝ),
    0 ≤ a → 0 ≤ b → (a ≠ 0 ∨ b ≠ 0) →
    μt = P.real {p : (Fin k → ℝ) × Bool | p.2 = true} →
    (∀ x, ht x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x, ht' x ∈ Set.Icc (0 : ℝ) 1) →
    perfectCalibrated P ht → perfectCalibrated P ht' →
    costRate P a b ht ≤ costRate P a b ht' →
    fpRate P ht ≤ fpRate P ht' ∧
    fnRate P ht ≤ fnRate P ht' ∧
    (fpRate P ht = fpRate P ht' → costRate P a b ht = costRate P a b ht') ∧
    (fnRate P ht = fnRate P ht' → costRate P a b ht = costRate P a b ht')

end Audit.A3066s8
