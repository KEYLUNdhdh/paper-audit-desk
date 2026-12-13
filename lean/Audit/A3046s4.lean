import Mathlib

set_option autoImplicit false

namespace Audit.A3046s4

open Classical

noncomputable def eAB {V : Type*} [Fintype V] (G : SimpleGraph V) (A' B' : Finset V) : ℕ :=
  Nat.card {p : V × V // p.1 ∈ A' ∧ p.2 ∈ B' ∧ G.Adj p.1 p.2}

def claim_1 : Prop :=
  ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) (A' B' : Finset (Fin n)),
    (∀ v : Fin n, D ≤ G.degree v) →
    Disjoint A' B' →
    A' ∪ B' = Finset.univ →
    (((D : ℤ) - (B'.card : ℤ) + 1) * (B'.card : ℤ) ≤ (eAB G A' B' : ℤ)) ∧
    (((n : ℤ) - 2 * (((n / 4 : ℕ)) : ℤ) - 1 ≤ (D : ℤ)) →
      ¬ (n % 4 = 0 ∧ D = n / 2 - 1 ∧ A'.card = n / 2 ∧ B'.card = n / 2) →
      ((D : ℤ) ≤ (eAB G A' B' : ℤ)))

end Audit.A3046s4
