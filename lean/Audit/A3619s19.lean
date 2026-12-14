import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s19

def WeightsRule {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    (∀ k i, η ≤ a k i i) ∧
    ∀ k i j, 0 < a k i j → η ≤ a k i j

def DoublyStochastic {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  (∀ k i j, 0 ≤ a k i j) ∧
  (∀ k i, ∑ j, a k i j = 1) ∧
  ∀ k j, ∑ i, a k i j = 1

def EdgeInf {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (j i : Fin m) : Prop :=
  ∀ N : ℕ, ∃ k, N ≤ k ∧ 0 < a k i j

def ConnectivityAssumption {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun p q => EdgeInf a p q) i j

def BoundedIntercommunication {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧
    ∀ j i, EdgeInf a j i → ∀ k : ℕ,
      ∃ t, k ≤ t ∧ t < k + B ∧ 0 < a t i j

def InteriorPointAssumption {n m : ℕ}
    (Xset : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ xbar : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ, 0 < δ ∧
    ∀ z : EuclideanSpace ℝ (Fin n), ‖z - xbar‖ ≤ δ → ∀ i, z ∈ Xset i

def GeneratedByProjectedConsensus {n m : ℕ}
    (Xset : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (a : ℕ → Fin m → Fin m → ℝ)
    (xseq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, xseq 0 i ∈ Xset i) ∧
  ∀ k i, xseq (k + 1) i ∈ Xset i ∧
    ∀ y ∈ Xset i,
      ‖(∑ j, a k i j • xseq k j) - xseq (k + 1) i‖ ≤
        ‖(∑ j, a k i j • xseq k j) - y‖

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < m →
  ∀ (Xset : Fin m → Set (EuclideanSpace ℝ (Fin n)))
  (a : ℕ → Fin m → Fin m → ℝ)
  (xseq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i, (Xset i).Nonempty) →
    (∀ i, IsClosed (Xset i)) →
    (∀ i, Convex ℝ (Xset i)) →
    (∃ xbar : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ, 0 < δ ∧
      ∀ z : EuclideanSpace ℝ (Fin n), ‖z - xbar‖ ≤ δ → ∀ i, z ∈ Xset i) →
    WeightsRule a →
    DoublyStochastic a →
    ConnectivityAssumption a →
    BoundedIntercommunication a →
    (∀ k i j, a k i j = 1 / (m : ℝ)) →
    GeneratedByProjectedConsensus Xset a xseq →
    ∃ xbar : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ, 0 < δ ∧
      (∀ z : EuclideanSpace ℝ (Fin n), ‖z - xbar‖ ≤ δ → ∀ i, z ∈ Xset i) ∧
      ∃ xtilde : EuclideanSpace ℝ (Fin n),
        (∀ i, xtilde ∈ Xset i) ∧
        (∀ i, Filter.Tendsto (fun k => xseq k i) Filter.atTop (nhds xtilde)) ∧
        ∀ k : ℕ,
          ∑ i, ‖xseq k i - xtilde‖ ^ 2 ≤
            (1 - 1 / (4 * ((1 / δ) * ∑ i, ‖xseq 0 i - xbar‖) ^ 2)) ^ k *
              ∑ i, ‖xseq 0 i - xtilde‖ ^ 2

end Audit.A3619s19
