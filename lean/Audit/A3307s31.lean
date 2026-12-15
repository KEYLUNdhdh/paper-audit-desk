import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s31

noncomputable def PhiSeq : ℕ → Finset ℕ :=
  fun N => Finset.Ico (2 ^ N) (2 ^ N + N)

noncomputable def fFun : ℕ → ℂ :=
  fun n => ∑ k ∈ Finset.range (n + 1), (if n = 2 ^ k then ((Real.sqrt (k : ℝ) : ℂ)) else 0)

noncomputable def avgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / (Φ N).card

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => avgSq Φ f N) Filter.atTop)

noncomputable def truncFun (k : ℕ) : ℕ → ℂ :=
  fun n => if ‖fFun n‖ ≤ (k : ℝ) then fFun n else 0

def claim_1 : Prop :=
  (∀ N : ℕ, 1 ≤ N → avgSq PhiSeq fFun N = 1) ∧
  besSeminorm PhiSeq fFun = 1 ∧
  (¬ ∃ g : ℕ → ℕ → ℂ,
    (∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ, ‖g k n‖ ≤ M) ∧
    Filter.Tendsto (fun k => besSeminorm PhiSeq (fun n => fFun n - g k n)) Filter.atTop (nhds 0)) ∧
  Filter.Tendsto (fun k => besSeminorm PhiSeq (truncFun k)) Filter.atTop (nhds 0)

end Audit.A3307s31
