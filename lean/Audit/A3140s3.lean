import Mathlib

set_option autoImplicit false

namespace Audit.A3140s3

def coordAt {p m : ℕ} (x : Fin m → ZMod p) (i : ℕ) : ZMod p :=
  if h : i < m then x ⟨i, h⟩ else 0

def pairTerm {p m : ℕ} (x : Fin m → ZMod p) (k : ℕ) : ZMod p :=
  coordAt x (2 * k) * coordAt x (2 * k + 1)

def pairSum {p m : ℕ} (x : Fin m → ZMod p) (j : ℕ) : ZMod p :=
  ∑ k ∈ Finset.range j, pairTerm x k

def IsQuadraticForm (p m : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  ∃ (e : (Fin m → ZMod p) ≃ₗ[ZMod p] K) (a : Fin m → Fin m → ZMod p),
    ∀ x : Fin m → ZMod p,
      Q (e x) = ∑ i : Fin m, ∑ j : Fin m,
        (if i.val ≤ j.val then a i j * x i * x j else 0)

def IsBentFunction (p m : ℕ) [NeZero p] {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (Q : K → ZMod p) : Prop :=
  ∀ lam : K,
    ‖∑ x : K,
      (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^
        ((Q x - Algebra.trace (ZMod p) K (lam * x)).val)‖ =
      (p : ℝ) ^ ((m : ℝ) / 2)

def EquivalentToTypeI (p m : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  Even m ∧
    ∃ e : (Fin m → ZMod p) ≃ₗ[ZMod p] K,
      ∀ x : Fin m → ZMod p, Q (e x) = pairSum x (m / 2)

def EquivalentToTypeIII (p m : ℕ) {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  Even m ∧
    ∃ (e : (Fin m → ZMod p) ≃ₗ[ZMod p] K) (ζ : ZMod p),
      ζ ≠ 0 ∧ ¬IsSquare ζ ∧
        ∀ x : Fin m → ZMod p,
          Q (e x) =
            pairSum x ((m - 2) / 2) + (coordAt x (m - 2)) ^ 2 -
              ζ * (coordAt x (m - 1)) ^ 2

def claim_1 : Prop :=
  ∀ (p m : ℕ) [NeZero p], Nat.Prime p → Odd p → 0 < m →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
      Fintype.card K = p ^ m →
      Module.finrank (ZMod p) K = m →
      ∀ Q : K → ZMod p,
        IsQuadraticForm p m Q →
        IsBentFunction p m Q →
        ∀ ε : ℤ,
          (EquivalentToTypeI p m Q → ε = 1) →
          (EquivalentToTypeIII p m Q → ε = -1) →
          (Odd m →
            ((Nat.card {x : K // x ≠ 0 ∧ Q x = 0} : ℕ) : ℤ) =
              (p : ℤ) ^ (m - 1) - 1) ∧
          (Even m →
            ((Nat.card {x : K // x ≠ 0 ∧ Q x = 0} : ℕ) : ℤ) =
              (p : ℤ) ^ (m - 1) +
                ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1)

end Audit.A3140s3
