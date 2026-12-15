import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s77

def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => (((Φ N).image (fun x => x + m) \ Φ N).card + (Φ N \ (Φ N).image (fun x => x + m)).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

def InL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ N, (∑ x ∈ Φ N, ‖f x‖ ^ 2 : ℝ) / ((Φ N).card : ℝ) ≤ B

def InnerProdExists (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ z : ℂ, Filter.Tendsto
    (fun N => (∑ x ∈ Φ N, f x * star (h x)) / ((Φ N).card : ℂ))
    Filter.atTop (nhds z)

def claim_1 : Prop :=
  ∃ Φ : ℕ → Finset ℕ, ∃ f h : ℕ → ℂ,
    IsFolner Φ ∧ InL2 Φ f ∧ InL2 Φ h ∧ ¬InnerProdExists Φ f h

end Audit.A3307s77
