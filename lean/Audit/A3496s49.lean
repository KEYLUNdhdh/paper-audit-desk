import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3496s49

noncomputable def deltaD3 (G : Finset ℕ) (d : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  (((G.powersetCard d).image fun S => (F.filter fun A => S ⊆ A).card).min).getD 0
noncomputable def idx3 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1.1 : ℝ)⌋₊
noncomputable def countIn3 (R : ℕ → ℕ → Finset ℕ) (n v : ℕ) : ℕ :=
  ((Finset.Icc 1 (idx3 n)).filter fun i => v ∈ R n i).card
noncomputable def countPair3 (R : ℕ → ℕ → Finset ℕ) (n u v : ℕ) : ℕ :=
  ((Finset.Icc 1 (idx3 n)).filter fun i => u ∈ R n i ∧ v ∈ R n i).card
noncomputable def countEdge3 (R : ℕ → ℕ → Finset ℕ) (n : ℕ)
    (Fams : ℕ → Finset (Finset ℕ)) (A : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 (idx3 n)).filter fun i =>
    A ∈ Fams n ∧ A ⊆ R n i).card
def claim_1 : Prop :=
  ∀ k d : ℕ, ∀ x ε cstar : ℝ, 0 ≤ d → d ≤ k - 1 → x < 1 / (k : ℝ) → 0 < ε →
  ∀ Fams : ℕ → Finset (Finset ℕ),
    (∀ n : ℕ, Fams n ⊆ (Finset.range n).powersetCard k) →
    Filter.Eventually (fun n : ℕ =>
      (cstar + ε) * (Nat.choose (n - d) (k - d) : ℝ) <
        (deltaD3 (Finset.range n) d (Fams n) : ℝ)) Filter.atTop →
    ∃ R : ℕ → ℕ → Finset ℕ,
      (∀ n : ℕ, ∀ i ∈ Finset.Icc 1 (idx3 n), R n i ⊆ Finset.range n) ∧
      (∀ ε' : ℝ, 0 < ε' → Filter.Eventually (fun n : ℕ =>
        ∀ v ∈ Finset.range n,
          |(countIn3 R n v : ℝ) / (n : ℝ) ^ (0.2 : ℝ) - 1| < ε') Filter.atTop) ∧
      (∀ n u v : ℕ, u ∈ Finset.range n → v ∈ Finset.range n →
        countPair3 R n u v ≤ 2) ∧
      (∀ n : ℕ, ∀ A ∈ Fams n, countEdge3 R n Fams A ≤ 1) ∧
      (∀ ε' : ℝ, 0 < ε' → Filter.Eventually (fun n : ℕ =>
        ∀ i ∈ Finset.Icc 1 (idx3 n),
          |((R n i).card : ℝ) / (n : ℝ) ^ (0.1 : ℝ) - 1| < ε') Filter.atTop) ∧
      (∀ n : ℕ, ∀ i ∈ Finset.Icc 1 (idx3 n),
        (cstar + ε / 2) * (Nat.choose ((R n i).card - d) (k - d) : ℝ) ≤
          (deltaD3 (R n i) d ((Fams n).filter fun A => A ⊆ R n i) : ℝ))

end Audit.A3496s49
