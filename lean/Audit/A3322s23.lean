import Mathlib

set_option autoImplicit false

namespace Audit.A3322s23

def hammingDistance (n : ℕ) (x y : Fin n → Bool) : ℕ :=
  Fintype.card {i : Fin n // x i ≠ y i}

def toggle (n : ℕ) (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

def QEdge (n : ℕ) : Type :=
  {e : (Fin n → Bool) × Fin n // e.1 e.2 = false}

def edgeDistance (n : ℕ) (e : QEdge n) (v : Fin n → Bool) : ℕ :=
  min (hammingDistance n e.val.1 v)
      (hammingDistance n (toggle n e.val.1 e.val.2) v)

def edgeMetricGenerator (n : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ e₁ e₂ : QEdge n, e₁ ≠ e₂ →
    ∃ s ∈ S, edgeDistance n e₁ s ≠ edgeDistance n e₂ s

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ S : Finset (Fin n → Bool), S.card ≤ n ∧ edgeMetricGenerator n S

end Audit.A3322s23
