import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s16

def crossDependent (Y : Type) [Fintype Y] [DecidableEq Y] (l : ℕ) (s : ℕ)
    (F : Fin (s + 1) → Finset (Finset Y)) : Prop :=
  ¬ ∃ f : Fin (s + 1) → Finset Y,
    (∀ i, f i ∈ F i) ∧ (∀ i j, i ≠ j → Disjoint (f i) (f j))

def nested (Y : Type) [Fintype Y] [DecidableEq Y] (s : ℕ)
    (F : Fin (s + 1) → Finset (Finset Y)) : Prop :=
  ∀ i j : Fin (s + 1), i ≤ j → F j ⊆ F i

def claim_1 : Prop :=
  ∀ (s l t : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
    (F : Fin (s + 1) → Finset (Finset Y)) (B : Fin t → Finset Y),
    1 ≤ t →
    (∀ A ∈ F (Fin.last s), A.card = l) →
    crossDependent Y l s F →
    nested Y s F →
    Fintype.card Y ≥ t * l →
    (∀ i, (B i).card = l) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    ∀ x q : ℕ, 1 ≤ x → x ≤ s + 1 → 1 ≤ q → q ≤ s + 1 → t ≥ s + x + 1 →
    let q2 : ℝ := ((Finset.univ.filter (fun i : Fin t => B i ∈ F (Fin.last s))).card : ℝ)
    let lhs : ℝ := (∑ i : Fin s, ((Finset.univ.filter (fun j : Fin t => B j ∈ F (Fin.castSucc i))).card : ℝ)) + q * q2
    (q2 ≥ x → lhs ≤ s * t + q * q2 - s * x) ∧
    (q2 ≤ x → lhs ≤ s * t - q2 * (x - q * q2 / (s + 1)))

end Audit.A3526s16
