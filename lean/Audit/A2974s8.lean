import Mathlib

set_option autoImplicit false

namespace Audit.A2974s8

noncomputable def claim_1 : Prop :=
  ∀ c : ℝ,
    0 < c →
    c ≤ 1 →
    ∃ (m i j : ℕ) (F : Finset (Finset ℕ)),
      2 ≤ m ∧
      i ∈ Finset.Icc 1 m ∧
      j ∈ Finset.Icc 1 m ∧
      j ≠ i ∧
      (∀ A ∈ F, A ⊆ Finset.Icc 1 m) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
      (∀ k : ℕ, k ∈ F.biUnion id ↔ k ∈ Finset.Icc 1 m) ∧
      let G := F.image (fun A => A \ {i});
      let Gj := G.filter (fun A => j ∈ A);
      let Fj := F.filter (fun A => j ∈ A);
      ((Gj.card : ℝ) / (G.card : ℝ) = c ∧
       (Fj.card : ℝ) / (F.card : ℝ) = 1 / (1 + 2 * (1 - c) / c))

end Audit.A2974s8
