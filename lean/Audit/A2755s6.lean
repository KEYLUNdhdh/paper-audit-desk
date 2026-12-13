import Mathlib

set_option autoImplicit false

namespace Audit.A2755s6

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V]
    (Adj : V → V → Prop)
    (Adj_symm : ∀ a b : V, Adj a b → Adj b a)
    (Adj_irrefl : ∀ a : V, ¬ Adj a a)
    (NGi : V → Finset V)
    (Vi : Finset V)
    (Nsucc : Finset V)
    (N2succ : Finset V)
    (vi : V)
    (S : Finset V)
    (k l : ℕ)
    (hk : 0 < k)
    (hl : 2 * (k : ℤ) - 1 ≤ (l : ℤ))
    (hS : S ⊆ N2succ)
    (hScard : (S.card : ℤ) ≤ (k : ℤ) - 1)
    (Cs : Finset V)
    (hCs : Cs = Nsucc)
    (IsMaximalLeaded : Finset V → Prop),
    ∀ u v : V,
      u ∈ S →
      v ∈ S →
      u ≠ v →
      ((Adj u v ∧
        ((NGi u ∩ NGi v ∩ Cs).card : ℤ) <
          (l : ℤ) - 2 * (k : ℤ) - max ((k : ℤ) - 3) 0) ∨
       (¬ Adj u v ∧
        ((NGi u ∩ NGi v ∩ Cs).card : ℤ) <
          (l : ℤ) - 2 * (k : ℤ) + 2 - max ((k : ℤ) - 3) 0)) →
      ∀ P : Finset V,
        IsMaximalLeaded P →
        (insert vi S) ⊆ P →
        l ≤ P.card →
        False

end Audit.A2755s6
