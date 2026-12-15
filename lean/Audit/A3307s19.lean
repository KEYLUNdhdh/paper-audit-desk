import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s19

noncomputable def besNormSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Filter.limsup (fun N => (∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)) Filter.atTop

noncomputable def besNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (besNormSq Φ f)

def inL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, besNormSq Φ f ≤ C

noncomputable def innerSeq (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Φ N, f n * starRingEnd ℂ (h n)) / ((Φ N).card : ℂ)

def innerExists (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ c : ℂ, Filter.Tendsto (fun N => innerSeq Φ f h N) Filter.atTop (nhds c)

def innerEqZero (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  Filter.Tendsto (fun N => innerSeq Φ f h N) Filter.atTop (nhds 0)

def isSubsequence (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ N : ℕ, Ψ N = Φ (σ N)

def eventuallyAgreesSubseq (Ψ Φ : ℕ → Finset ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ Filter.Eventually (fun N => Ψ N = Φ (σ N)) Filter.atTop

def isFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
    ∀ m : ℕ, Filter.Tendsto
      (fun N => ((((Φ N).image (fun n => n + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun n => n + m))).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def isProjectionFamily (U : (ℕ → Finset ℕ) → Set (ℕ → ℂ)) : Prop :=
  (∀ Φ : ℕ → Finset ℕ, isFolner Φ →
    (∀ u v : ℕ → ℂ, u ∈ U Φ → v ∈ U Φ → u + v ∈ U Φ) ∧
    (∀ (c : ℂ) (u : ℕ → ℂ), u ∈ U Φ → c • u ∈ U Φ) ∧
    (∀ u : ℕ → ℂ, u ∈ U Φ → (fun n => starRingEnd ℂ (u n)) ∈ U Φ) ∧
    (∀ c : ℂ, (fun _ => c) ∈ U Φ) ∧
    (∀ u v : ℕ → ℂ, u ∈ U Φ → v ∈ U Φ → innerExists Φ u v) ∧
    (∀ u v : ℕ → ℂ, u ∈ U Φ → v ∈ U Φ → (∀ n, (u n).im = 0) → (∀ n, (v n).im = 0) →
      (fun n => ((max (u n).re (v n).re : ℝ) : ℂ)) ∈ U Φ) ∧
    (∀ (s : ℕ → ℕ → ℂ) (u : ℕ → ℂ), (∀ j, s j ∈ U Φ) →
      Filter.Tendsto (fun j => besNorm Φ (s j - u)) Filter.atTop (nhds 0) → u ∈ U Φ)) ∧
  (∀ Φ Ψ : ℕ → Finset ℕ, isFolner Φ → eventuallyAgreesSubseq Ψ Φ → U Φ ⊆ U Ψ)

def inPerp (U : (ℕ → Finset ℕ) → Set (ℕ → ℂ)) (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  inL2 Φ f ∧ ∀ u : ℕ → ℂ, u ∈ U Φ → innerExists Φ u f ∧ innerEqZero Φ u f

def minimizes (U : (ℕ → Finset ℕ) → Set (ℕ → ℂ)) (Φ : ℕ → Finset ℕ) (f fU : ℕ → ℂ) : Prop :=
  besNorm Φ (f - fU) = ⨅ (g : ℕ → ℂ) (_ : g ∈ U Φ), besNorm Φ (f - g)

def claim_1 : Prop :=
  ∀ (U : (ℕ → Finset ℕ) → Set (ℕ → ℂ)), isProjectionFamily U →
  ∀ (Φ : ℕ → Finset ℕ), isFolner Φ →
  ∀ (f : ℕ → ℂ), inL2 Φ f →
  ∀ (Ψ : ℕ → Finset ℕ), isSubsequence Ψ Φ →
  ∀ (fU : ℕ → ℂ), fU ∈ U Ψ →
    (inPerp U Ψ (f - fU) ∧
      minimizes U Ψ f fU ∧
      (∀ a b : ℝ, (∀ n, (f n).im = 0 ∧ a ≤ (f n).re ∧ (f n).re ≤ b) →
        ∀ n, (fU n).im = 0 ∧ a ≤ (fU n).re ∧ (fU n).re ≤ b)) →
    (∀ fU' : ℕ → ℂ, fU' ∈ U Ψ → inPerp U Ψ (f - fU') →
      besNorm Ψ (fU - fU') = 0) ∧
    (∀ fU' : ℕ → ℂ, fU' ∈ U Ψ → minimizes U Ψ f fU' →
      besNorm Ψ (fU - fU') = 0)

end Audit.A3307s19
