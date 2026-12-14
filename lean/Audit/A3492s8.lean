import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s8

/-- The Predictive Marker algorithm (arXiv:1802.05399v4, Lemma lem:robustness_chain):
    For any loss metric ℓ, any phase r, the expected length of any chain is at most
    1 + 𝒮_ℓ(η_{r,c}) where η_{r,c} is the cumulative error of the predictor on the
    elements in the chain and 𝒮_ℓ is the spread of the loss metric.
    Note: the paper writes 𝒮_ℓ here but S_ℓ in the definition of spread. -/
def claim_1 : Prop :=
  ∀ (ℓ : Type) (S_ℓ : ℝ → ℝ) (Phase : Type) (Chain : Type)
    (chains_in : Phase → Chain → Prop)
    (expected_length : Chain → ℝ)
    (η : Phase → Chain → ℝ),
    ∀ (r : Phase) (c : Chain),
    chains_in r c →
    expected_length c ≤ 1 + S_ℓ (η r c)

end Audit.A3492s8
