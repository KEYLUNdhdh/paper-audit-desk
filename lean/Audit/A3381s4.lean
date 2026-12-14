import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3381s4

noncomputable def chromaticPolynomialValue (V : Type) [Fintype V]
    (G : SimpleGraph V) (j : ℕ) : ℕ :=
  Nat.card
    { c : V → Fin j //
      ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w }

noncomputable def chromaticPolynomialCoefficient (V : Type) [Fintype V]
    (G : SimpleGraph V) (i : ℕ) : ℤ :=
  Finset.sum (Finset.range (i + 1)) (fun k =>
    (-1 : ℤ) ^ (i - k) * (Nat.choose i k : ℤ) *
      chromaticPolynomialValue V G k)

noncomputable def chromaticMagnitude (V : Type) [Fintype V]
    (G : SimpleGraph V) (i : ℕ) : ℕ :=
  (chromaticPolynomialCoefficient V G i).natAbs

def signAlternating (V : Type) [Fintype V]
    (G : SimpleGraph V) : Prop :=
  ∀ i : ℕ, i < Fintype.card V →
    chromaticPolynomialCoefficient V G i *
      chromaticPolynomialCoefficient V G (i + 1) < 0

def strictlyLogConcave (V : Type) [Fintype V]
    (G : SimpleGraph V) : Prop :=
  ∀ i : ℕ, 0 < i → i < Fintype.card V →
    chromaticMagnitude V G (i - 1) * chromaticMagnitude V G (i + 1) <
      chromaticMagnitude V G i ^ 2

def noInternalZeros (V : Type) [Fintype V]
    (G : SimpleGraph V) : Prop :=
  ∀ i j k : ℕ,
    i < j → j < k → k ≤ Fintype.card V →
    chromaticPolynomialCoefficient V G i ≠ 0 →
    chromaticPolynomialCoefficient V G j = 0 →
    chromaticPolynomialCoefficient V G k ≠ 0 → False

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    signAlternating V G ∧
    strictlyLogConcave V G ∧
    noInternalZeros V G

end Audit.A3381s4
