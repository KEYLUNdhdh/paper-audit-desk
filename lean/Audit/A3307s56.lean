import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s56

def shiftR (m : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := f (n + m)

noncomputable def ultrafilterLimit (p : Ultrafilter ℕ) (g : ℕ → ℂ) : ℂ :=
  Classical.epsilon (fun x : ℂ => Filter.Tendsto g (p : Filter ℕ) (nhds x))

noncomputable def shiftU (p : Ultrafilter ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ultrafilterLimit p (fun m => f (n + m))

def setSubUltrafilter (A : Set ℕ) (p : Ultrafilter ℕ) : Set ℕ :=
  {n | {k | k + n ∈ A} ∈ p}

noncomputable def complexIndicator (A : Set ℕ) : ℕ → ℂ :=
  A.indicator 1

def claim_1 : Prop :=
  ∀ (f : ℕ → ℂ), (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) → ∀ m : ℕ,
    shiftU (pure m : Ultrafilter ℕ) f = shiftR m f ∧
    ∀ (A : Set ℕ) (p : Ultrafilter ℕ),
      complexIndicator (setSubUltrafilter A p) = shiftU p (complexIndicator A)

end Audit.A3307s56
