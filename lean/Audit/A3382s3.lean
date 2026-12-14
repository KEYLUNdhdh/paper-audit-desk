import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3382s3

def antiCnt {α : Type} [DecidableEq α] (Adj : α → α → Prop) [∀ a b, Decidable (Adj a b)] (u : α) (S : Finset α) : ℤ :=
  ((S.filter fun x => ¬ Adj u x).card : ℤ)

def commonNb {α : Type} [DecidableEq α] (Adj : α → α → Prop) [∀ a b, Decidable (Adj a b)] (P : Finset α) (C : Finset α) : Finset α :=
  C.filter fun x => ∀ v ∈ P, Adj v x

def isSBiplex {α : Type} [DecidableEq α] (Adj : α → α → Prop) [∀ a b, Decidable (Adj a b)] (s : ℕ) (L R B : Finset α) : Prop :=
  (∀ u ∈ B ∩ L, ((B ∩ R).card : ℤ) - (((B ∩ R).filter fun x => Adj u x).card : ℤ) ≤ (s : ℤ)) ∧
  (∀ v ∈ B ∩ R, ((B ∩ L).card : ℤ) - (((B ∩ L).filter fun x => Adj v x).card : ℤ) ≤ (s : ℤ))

def claim_1 : Prop :=
  ∀ {α : Type} [DecidableEq α] (Adj : α → α → Prop) [∀ a b, Decidable (Adj a b)]
    (L R PL PR CL CR : Finset α) (s ubL ubR : ℕ),
    Disjoint L R →
    PL ⊆ L → PR ⊆ R → CL ⊆ L → CR ⊆ R →
    Disjoint PL CL → Disjoint PR CR →
    (∀ u ∈ L, ∀ v ∈ R, Adj u v ↔ Adj v u) →
    (∀ u ∈ L, ∀ v ∈ L, ¬ Adj u v) →
    (∀ u ∈ R, ∀ v ∈ R, ¬ Adj u v) →
    ((PR.card = ubR ∨ CR = ∅) →
      ∀ B : Finset α,
        PL ∪ PR ⊆ B →
        B ⊆ (PL ∪ PR) ∪ (CL ∪ CR) →
        isSBiplex Adj s L R B →
        ((B ∩ L).card : ℤ) ≤ (PL.card : ℤ) + ((commonNb Adj PR CL).card : ℤ) +
          ∑ u ∈ PR, min ((s : ℤ) - antiCnt Adj u PL) (antiCnt Adj u CL)) ∧
    ((PL.card = ubL ∨ CL = ∅) →
      ∀ B : Finset α,
        PL ∪ PR ⊆ B →
        B ⊆ (PL ∪ PR) ∪ (CL ∪ CR) →
        isSBiplex Adj s L R B →
        ((B ∩ R).card : ℤ) ≤ (PR.card : ℤ) + ((commonNb Adj PL CR).card : ℤ) +
          ∑ u ∈ L, min ((s : ℤ) - antiCnt Adj u PR) (antiCnt Adj u CR))

end Audit.A3382s3
