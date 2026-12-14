import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s3

open Filter

def goodProb1 (Hfam : ℕ → ℕ) (X Y : Type) [Fintype X] [Fintype Y]
    (p : ℕ → X → Y → ℝ) (x : ℕ → X) : Prop :=
  Tendsto (fun m => ((∑ y, -((∑ xx, p m xx y)) * Real.log ((∑ xx, p m xx y))) -
      (∑ y, -((p m (x m) y) / (∑ yy, p m (x m) yy)) *
        Real.log ((p m (x m) y) / (∑ yy, p m (x m) yy)))) /
      ((Hfam m : ℝ) / Real.log (Hfam m : ℝ))) atTop (nhds 0)

def claim_1 : Prop :=
  ∀ (ε : ℝ) (HP : ℕ) (X Y : Type) [Fintype X] [Fintype Y]
    (Hfam : ℕ → ℕ) (PHfam : ℕ → ℕ) (p : ℕ → X → Y → ℝ) (x : ℕ → X)
    (Ex : ℕ → Finset Y),
    0 < ε →
    (∀ m, m ≤ Hfam m ∧ Hfam m ≤ HP ∧ 3 ≤ Hfam m ∧ 0 < PHfam m) →
    (∀ m, 0 < ∑ y, p m (x m) y) →
    goodProb1 Hfam X Y p x →
    (∀ m, (Ex m).card ≤ Real.exp (-(ε ^ 7) * ((Hfam m : ℝ) / Real.log (Hfam m : ℝ))) *
      (PHfam m : ℝ)) →
    Tendsto (fun m => (∑ y ∈ Ex m, p m (x m) y) / (∑ yy, p m (x m) yy)) atTop (nhds 0)

end Audit.A3478s3
