import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s9

def IsBarePath (V : Type) [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (k : ℕ) (f : Fin (k + 1) → V) : Prop :=
  Function.Injective f ∧
  (∀ i : Fin k, T.Adj (f (Fin.castSucc i)) (f (Fin.succ i))) ∧
  (∀ i : Fin (k + 1), T.degree (f i) = 2)

def claim_1 : Prop :=
  ∀ (k l n : ℕ), 0 < k → 0 < l → 0 < n →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    Fintype.card V = n → T.IsTree →
    Set.ncard {v : V | T.degree v = 1} ≤ l →
    ∀ (m : ℕ) (f : Fin m → (Fin (k + 1) → V)),
      (∀ i : Fin m, IsBarePath V T k (f i)) →
      (∀ i j : Fin m, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j))) →
      ((n : ℝ) - (m : ℝ) * ((k : ℝ) + 1)) < (2 * (l : ℝ) - 2) * ((k : ℝ) + 1) →
      ((n : ℝ) - (2 * (l : ℝ) - 2) * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ≤ (m : ℝ)

end Audit.A3506s9
