import Mathlib

set_option autoImplicit false

namespace Audit.A2678s33

noncomputable def ourBound (e : ℝ) : ℝ :=
  (1 + Real.sqrt e) ^ 2

noncomputable def heilmannLiebBound (e : ℝ) : ℝ :=
  (Real.sqrt e + Real.sqrt 1) ^ 2

noncomputable def agreesToFirstOrder (f g : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ e : ℝ, 0 < e → e < η → |(f e - g e) / Real.sqrt e| < δ

noncomputable def weightedRegular {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ c : ℂ, (∀ i, Finset.sum Finset.univ (fun j => A i j j) = c) ∧
    ∀ j, Finset.sum Finset.univ (fun i => A i j j) = c

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    (∀ i a b, a ≠ b → A i a b = 0) →
    (∀ i a, (A i a a).im = 0 ∧ 0 ≤ (A i a a).re) →
    (∀ i j, Finset.sum Finset.univ (fun a => A i a a) =
      Finset.sum Finset.univ (fun a => A j a a)) →
    (∀ a b, Finset.sum Finset.univ (fun i => A i a b) =
      (if a = b then (1 : ℂ) else 0)) →
    weightedRegular A ∧ agreesToFirstOrder ourBound heilmannLiebBound

end Audit.A2678s33
