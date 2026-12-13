import Mathlib

set_option autoImplicit false

namespace Audit.A2974s5

noncomputable def claim_1 : Prop :=
  ∀ (m i j : ℕ) (F : Finset (Finset ℕ)) (c : ℝ),
    2 ≤ m →
    i ∈ Finset.Icc 1 m →
    j ∈ Finset.Icc 1 m →
    j ≠ i →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ k : ℕ, k ∈ F.biUnion id ↔ k ∈ Finset.Icc 1 m) →
    let G := F.image (fun A => A \ {i});
    let Gj := G.filter (fun A => j ∈ A);
    let Gnj := G.filter (fun A => j ∉ A);
    let Fj := F.filter (fun A => j ∈ A);
    let x := ((F.filter (fun A => i ∉ A ∧ j ∈ A)) ∩ ((F.filter (fun B => i ∈ B ∧ j ∈ B)).image (fun B => B \ {i}))).card;
    let y := ((F.filter (fun A => i ∉ A ∧ j ∉ A)) ∩ ((F.filter (fun B => i ∈ B ∧ j ∉ B)).image (fun B => B \ {i}))).card;
    ((Gj.card : ℝ) / (G.card : ℝ) = c) →
    0 < c →
    c ≤ 1 →
    x = 0 →
    y = Gnj.card →
    (Fj.card : ℝ) / (F.card : ℝ) = 1 / (1 + 2 * (1 - c) / c)

end Audit.A2974s5
