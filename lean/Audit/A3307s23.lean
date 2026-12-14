import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s23

noncomputable def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => ((((Φ N).image (fun x => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x => x + m))).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def AvgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

noncomputable def BesNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (AvgSq Φ f) Filter.atTop)

noncomputable def IsL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, AvgSq Φ f N ≤ C

noncomputable def InnerAvg (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Φ N, f n * (starRingEnd ℂ) (h n)) / (((Φ N).card : ℕ) : ℂ)

noncomputable def ShiftFun (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => f (n + m)

noncomputable def IsSubsequence (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Ψ = Φ ∘ σ

noncomputable def UpperDens (Φ : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun N => (Nat.card {n // n ∈ Φ N ∧ n ∈ A} : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop

noncomputable def IsCompactAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ,
    1 ≤ k ∧ k ≤ K ∧ BesNorm Φ (fun n => f (n + m) - f (n + k)) < ε

noncomputable def IsWeakMixingAlong (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ h : ℕ → ℂ, (∃ C : ℝ, ∀ n, ‖h n‖ ≤ C) →
    ∀ Ψ : ℕ → Finset ℕ, IsSubsequence Ψ Φ →
    (∀ n : ℕ, ∃ z : ℂ, Filter.Tendsto (InnerAvg Ψ (ShiftFun n f) h) Filter.atTop (nhds z)) →
    UpperDens Ψ {n : ℕ | ∃ z : ℂ,
      Filter.Tendsto (InnerAvg Ψ (ShiftFun n f) h) Filter.atTop (nhds z) ∧ ε < ‖z‖} = 0

noncomputable def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ →
  ∀ f h : ℕ → ℂ, IsL2 Φ f → IsL2 Φ h →
  IsCompactAlong Φ f → IsWeakMixingAlong Φ h →
  Filter.Tendsto (InnerAvg Φ f h) Filter.atTop (nhds 0)

end Audit.A3307s23
