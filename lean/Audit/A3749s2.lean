import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s2

def addSet {q : Nat} [Fact q.Prime] (S T : Finset (ZMod q)) : Finset (ZMod q) :=
  (S ×ˢ T).image fun p => p.1 + p.2
def diffSet {q : Nat} [Fact q.Prime] (S T : Finset (ZMod q)) : Finset (ZMod q) :=
  (S ×ˢ T).image fun p => p.1 - p.2
def prodSet {q : Nat} [Fact q.Prime] (S T : Finset (ZMod q)) : Finset (ZMod q) :=
  (S ×ˢ T).image fun p => p.1 * p.2
def essContained {q : Nat} [Fact q.Prime] (K : Nat) (B A : Finset (ZMod q)) : Prop :=
  ∃ C : Nat, ∃ X : Finset (ZMod q), 0 < C ∧
    ¬ B ⊆ ∅ ∧ (X.card : ℝ) ≤ (C : ℝ) * (K : ℝ) ^ C ∧ B ⊆ addSet X (diffSet A A)
def claim_1 : Prop :=
  ∀ (q : Nat) [Fact q.Prime] (A B : Finset (ZMod q)) (K : Nat),
    A.Nonempty → (1 : ZMod q) ∈ A → 1 ≤ K →
    ((diffSet (prodSet A A) (prodSet A A)).card : ℝ) ≤ (K : ℝ) * (A.card : ℝ) →
    (∃ C : Nat, 0 < C ∧ (((addSet A B).card : ℝ) ≤ (C : ℝ) * (K : ℝ) ^ C * (A.card : ℝ) ∨
      ((diffSet A B).card : ℝ) ≤ (C : ℝ) * (K : ℝ) ^ C * (A.card : ℝ))) →
    essContained K B A

end Audit.A3749s2
