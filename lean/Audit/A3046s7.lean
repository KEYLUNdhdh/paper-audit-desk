import Mathlib

set_option autoImplicit false

namespace Audit.A3046s7

noncomputable def eBetween {V : Type*} (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2}

noncomputable def crossDeg {V : Type*} (G : SimpleGraph V) (v : V) (T : Finset V) : ℕ :=
  Nat.card {w : V // w ∈ T ∧ G.Adj v w}

noncomputable def vertexDeg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {w : V // G.Adj v w}

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    n % 4 = 0 →
    (∀ v : Fin n, vertexDeg G v = n / 2 - 1) →
    ∀ (A' B' : Finset (Fin n)),
      Disjoint A' B' →
      A' ∪ B' = Finset.univ →
      A'.card = n / 2 →
      B'.card = n / 2 →
      ((∀ X : Finset (Fin n), X ⊆ A' →
        (eBetween G (A' \ X) B' : ℤ) ≥
          (eBetween G X B' : ℤ) - (X.card : ℤ) * ((X.card : ℤ) - 1)) ∧
       (∀ v : Fin n, v ∈ A' → (crossDeg G v B' : ℚ) ≤ (eBetween G A' B' : ℚ) / 2) ∧
       (∀ v : Fin n, v ∈ B' → (crossDeg G v A' : ℚ) ≤ (eBetween G A' B' : ℚ) / 2))

end Audit.A3046s7
