import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s10

def etaOf (m l t : ℕ) (G : Finset (Finset (Fin m))) (B : Fin t → Finset (Fin m)) : ℕ :=
  (Finset.univ.filter fun i => B i ∈ G ∧ (B i).card = l).card
def isMatchingFun (m l t : ℕ) (B : Fin t → Finset (Fin m)) : Prop :=
  (∀ i, (B i).card = l) ∧ ∀ i j, i ≠ j → Disjoint (B i) (B j)
def claim_1 : Prop :=
  ∀ m l t : ℕ, t * l ≤ m →
    ∀ G : Finset (Finset (Fin m)), G ⊆ Finset.univ.powersetCard l →
    ∀ β : ℝ, 0 < β →
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω],
    ∀ B : Ω → Fin t → Finset (Fin m), (∀ ω, isMatchingFun m l t (B ω)) →
    ((∑ ω, (etaOf m l t G (B ω) : ℝ)) / (Fintype.card Ω : ℝ) =
      ((G.card : ℝ) / (Nat.choose m l : ℝ)) * (t : ℝ)) ∧
    (((Finset.univ.filter fun ω =>
        β * (t : ℝ) ≤ |(etaOf m l t G (B ω) : ℝ) -
          ((G.card : ℝ) / (Nat.choose m l : ℝ)) * (t : ℝ)|).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * ((G.card : ℝ) / (Nat.choose m l : ℝ)) *
        (1 - (G.card : ℝ) / (Nat.choose m l : ℝ)) / (β ^ 2 * (t : ℝ)))

end Audit.A3526s10
