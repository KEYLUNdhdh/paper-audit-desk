import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s31

noncomputable def avgSqNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / (Φ N).card
noncomputable def besNormNat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (avgSqNat Φ f) Filter.atTop)
noncomputable def inL2Nat (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N, avgSqNat Φ f N ≤ C
noncomputable def exPhi (N : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ N) (2 ^ N + N)
noncomputable def exf (n : ℕ) : ℂ :=
  @ite ℂ (∃ k : ℕ, n = 2 ^ k) (Classical.propDecidable _)
    ((Real.sqrt (Nat.log 2 n) : ℝ) : ℂ) 0
noncomputable def truncf (k : ℕ) (n : ℕ) : ℂ :=
  @ite ℂ (‖exf n‖ ≤ (k : ℝ)) (Classical.propDecidable _) (exf n) 0
noncomputable def claim_1 : Prop :=
  inL2Nat exPhi exf ∧
  (∀ N : ℕ, 0 < N → avgSqNat exPhi exf N = 1) ∧
  (¬ ∃ g : ℕ → ℕ → ℂ, (∀ j : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖g j n‖ ≤ C) ∧
    Filter.Tendsto (fun j => besNormNat exPhi (fun n => exf n - g j n))
      Filter.atTop (nhds 0)) ∧
  Filter.Tendsto (fun k => besNormNat exPhi (truncf k)) Filter.atTop (nhds 0)

end Audit.A3307s31
