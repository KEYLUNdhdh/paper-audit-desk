import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s65

noncomputable def is_folner (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => (((Finset.image (fun n => n + m) (Phi N)) \ (Phi N) ∪
      (Phi N) \ (Finset.image (fun n => n + m) (Phi N))).card : ℝ) / ((Phi N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def shift_R (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => f (n + m)

noncomputable def besicovitch_seminorm (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N =>
    (1 / ((Phi N).card : ℝ)) * ∑ n ∈ Phi N, Complex.normSq (f n)) Filter.atTop)

def in_L2 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
    (fun N => (1 / ((Phi N).card : ℝ)) * ∑ n ∈ Phi N, Complex.normSq (f n))

def is_trig_poly (a : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (c : Fin J → ℂ) (theta : Fin J → ℝ),
    (∀ j, 0 ≤ theta j ∧ theta j < 1) ∧
    ∀ n, a n = ∑ j : Fin J, c j * Complex.exp (2 * Real.pi * Complex.I * (theta j : ℂ) * (n : ℂ))

noncomputable def is_compact_along (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  in_L2 Phi f ∧
  ∀ ε > 0, ∃ K : ℕ, ∀ m : ℕ,
    ∃ k ∈ Finset.Icc 1 K, besicovitch_seminorm Phi (shift_R m f - shift_R k f) < ε

noncomputable def bes (Phi : ℕ → Finset ℕ) : Set (ℕ → ℂ) :=
  {f | in_L2 Phi f ∧ ∀ ε > 0, ∃ a : ℕ → ℂ, is_trig_poly a ∧ besicovitch_seminorm Phi (f - a) < ε}

def claim_1 : Prop :=
  (∀ (a : ℕ → ℂ) (Phi : ℕ → Finset ℕ),
    is_folner Phi → is_trig_poly a → is_compact_along Phi a) ∧
  (∀ (Phi : ℕ → Finset ℕ),
    is_folner Phi →
    ∀ (f : ℕ → ℂ), f ∈ bes Phi → is_compact_along Phi f) ∧
  (∀ (Phi : ℕ → Finset ℕ),
    is_folner Phi →
    ∃ (V : Submodule ℂ (ℕ → ℂ)), (V : Set (ℕ → ℂ)) = {f : ℕ → ℂ | is_compact_along Phi f})

end Audit.A3307s65
