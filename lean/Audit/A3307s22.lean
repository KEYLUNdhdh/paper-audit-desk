import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s22

noncomputable def isFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N : ℕ => (((Φ N).image (fun x : ℕ => x + m) \ Φ N) ∪
      (Φ N \ (Φ N).image (fun x : ℕ => x + m))).card / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def isSubseq (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ N : ℕ, Ψ N = Φ (φ N)

noncomputable def memL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ) ≤ C

noncomputable def shiftFn (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n : ℕ => f (n + m)

noncomputable def avgInner (Ψ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  ((Ψ N).card : ℂ)⁻¹ * ∑ n ∈ Ψ N, f n * star (h n)

noncomputable def upperDens (Ψ : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun N : ℕ => (((@Finset.filter ℕ (fun n : ℕ => n ∈ A)
      (Classical.decPred (fun n : ℕ => n ∈ A)) (Ψ N)).card : ℝ)) /
        ((Ψ N).card : ℝ))
    Filter.atTop

noncomputable def isBoundedFn (h : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖h n‖ ≤ C

noncomputable def isWeakMixing (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ (h : ℕ → ℂ), isBoundedFn h →
      ∀ (Ψ : ℕ → Finset ℕ), isSubseq Ψ Φ →
        ∀ (F : ℕ → ℂ),
          (∀ n : ℕ, Filter.Tendsto (avgInner Ψ (shiftFn n f) h)
            Filter.atTop (nhds (F n))) →
          upperDens Ψ {n : ℕ | ε < ‖F n‖} = 0

noncomputable def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), isFolnerSeq Φ →
    ∀ (f : ℕ → ℂ), memL2 Φ f → isWeakMixing Φ f →
      ∀ (Ψ : ℕ → Finset ℕ), isSubseq Ψ Φ →
        ∀ (h : ℕ → ℂ), memL2 Ψ h →
          ∀ (F : ℕ → ℂ),
            (∀ n : ℕ, Filter.Tendsto (avgInner Ψ (shiftFn n f) h)
              Filter.atTop (nhds (F n))) →
            Filter.Tendsto
              (fun N : ℕ => (∑ n ∈ Ψ N, ‖F n‖) / ((Ψ N).card : ℝ))
              Filter.atTop (nhds 0)

end Audit.A3307s22
