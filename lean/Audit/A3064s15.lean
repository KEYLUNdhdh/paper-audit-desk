import Mathlib

set_option autoImplicit false

namespace Audit.A3064s15

noncomputable def innerSum (A : ℕ → ℕ → ℝ)
    (h : ∀ n, ∃ s : ℝ, HasSum (fun k => A n k) s) (n : ℕ) : ℝ :=
  Classical.choose (h n)

def claim_1 : Prop :=
  ∀ A : ℕ → ℕ → ℝ,
    ∀ h : ∀ n, ∃ s : ℝ, HasSum (fun k => A n k) s,
      ∃ L R : ℝ,
        HasSum (fun n => innerSum A h n) L ∧
        HasSum (fun n =>
          Finset.sum (Finset.range (n / 2 + 1))
            (fun k => A n (n - 2 * k))) R ∧
        L = R

end Audit.A3064s15
