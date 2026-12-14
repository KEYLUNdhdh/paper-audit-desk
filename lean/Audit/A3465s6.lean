import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s6

def LabeledCopies {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (U : ℕ → Finset α) (u : ℕ → α) (k ℓ : ℕ) : ℕ :=
  (((Finset.Icc 1 ℓ) ×ˢ
    (Finset.biUnion (Finset.Icc 1 ℓ) (fun j => U (k + j)))).filter
    (fun p => p.2 ∈ U (k + p.1) ∧ ∀ i ∈ Finset.Icc 1 k, G.Adj (u i) p.2)).card

def claim_1 : Prop :=
  ∀ {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (Reg : ℝ → Finset α → Finset α → ℝ → Prop) (δ : ℝ) (k : ℕ),
    0 < δ →
    ∃ η : ℝ, 0 < η ∧
      ∀ (ℓ : ℕ) (U : ℕ → Finset α) (d : ℕ → ℕ → ℝ),
        (∀ i ∈ Finset.Icc 1 k, ∀ i' ∈ Finset.Icc 1 k, i < i' →
          Reg η (U i) (U i') (d i i')) →
        (∀ i ∈ Finset.Icc 1 k, ∀ i' : ℕ, i ≤ k → k < i' → i' ≤ k + ℓ →
          Reg η (U i) (U i') (d i i')) →
        (∀ i ∈ Finset.Icc 1 k, ∀ i' ∈ Finset.Icc 1 k, i < i' → δ ≤ d i i') →
        ∃ u : ℕ → α,
          (∀ i ∈ Finset.Icc 1 k, u i ∈ U i) ∧
          (∀ i ∈ Finset.Icc 1 k, ∀ i' ∈ Finset.Icc 1 k, i < i' → G.Adj (u i) (u i')) ∧
          (∑ j ∈ Finset.Icc 1 ℓ,
            ((∏ i ∈ Finset.Icc 1 k, d i (k + j)) - δ) * ((U (k + j)).card : ℝ)) ≤
            (LabeledCopies G U u k ℓ : ℝ)

end Audit.A3465s6
