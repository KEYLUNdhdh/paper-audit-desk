import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s19

noncomputable def deltaD1 (G : Finset ℕ) (d : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  (((G.powersetCard d).image fun S => (F.filter fun A => S ⊆ A).card).min).getD 0
noncomputable def fracSet1 (n : ℕ) (F : Finset (Finset ℕ)) : Set ℝ :=
  {t | ∃ w : Finset ℕ → ℝ, (∀ A ∈ F, 0 ≤ w A ∧ w A ≤ 1) ∧ (∀ A ∉ F, w A = 0) ∧
    (∀ i ∈ Finset.range n, ∑ A ∈ F.filter (fun A => i ∈ A), w A ≤ 1) ∧
    t = ∑ A ∈ F, w A}
noncomputable def nuStar1 (n : ℕ) (F : Finset (Finset ℕ)) : ℝ :=
  sSup (fracSet1 n F)
noncomputable def mStarD1 (n k s d : ℕ) : ℕ :=
  (((Finset.range n).powersetCard k).powerset.filter
    (fun F => nuStar1 n F < (s : ℝ) + 1)).sup
    (fun F => deltaD1 (Finset.range n) d F)
def claim_1 : Prop :=
  ∃ s0 : ℕ, ∀ s : ℕ, s0 ≤ s → ∀ n k d : ℕ,
    1 ≤ d ∧ d ≤ k - 1 ∧ (s : ℝ) ≤ (n : ℝ) / (k : ℝ) ∧
    (n : ℝ) - (d : ℝ) ≥ 5 / 3 * ((k : ℝ) - (d : ℝ)) * (s : ℝ) - 2 / 3 * (s : ℝ) →
    mStarD1 n k s d = Nat.choose (n - d) (k - d) - Nat.choose (n - s - d) (k - d)

end Audit.A3526s19
