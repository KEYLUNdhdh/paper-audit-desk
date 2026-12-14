import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s13

def ord2Aux (x : ℤ) : ℕ∞ :=
  if x = 0 then ⊤ else ((x.natAbs.factorization 2 : ℕ) : ℕ∞)

def alphaOf (d : ℕ) (lam : Fin (d + 1) → ℤ) : ℕ :=
  Finset.gcd Finset.univ fun k => (lam 0 - lam k).natAbs

def IsAssociationScheme {n d : ℕ}
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ) : Prop :=
  A 0 = 1 ∧
  (∀ i, Matrix.transpose (A i) = A i) ∧
  (Finset.sum Finset.univ A = Matrix.of fun _ _ => (1 : ℂ)) ∧
  (∀ i j, A i * A j = Finset.sum Finset.univ (fun k => ((p i j k : ℂ) • A k)))

def IsPermutationMatrixOfOrderTwoWithNoFixedPoints {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    Function.Involutive σ ∧
    (∀ x, σ x ≠ x) ∧
    T = Matrix.of fun i j => if σ i = j then (1 : ℂ) else 0

def PerfectStateTransferAt {n d : ℕ}
    (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (lam : Fin (d + 1) → ℤ) (t : ℝ) (u v : Fin n) : Prop :=
  ∃ c : ℂ,
    Matrix.mulVec
      (Finset.sum Finset.univ (fun j =>
        Complex.exp ((t : ℂ) * Complex.I * (lam j : ℂ)) • E j))
      (Pi.single u (1 : ℂ)) =
    c • Pi.single v (1 : ℂ)

def claim_1 : Prop :=
  ∀ (n d : ℕ)
    (Adj : Matrix (Fin n) (Fin n) ℂ)
    (A E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ)
    (lam : Fin (d + 1) → ℤ)
    (t : ℝ) (u v : Fin n)
    (T : Matrix (Fin n) (Fin n) ℂ),
    StrictAnti lam →
    IsAssociationScheme A p →
    Finset.sum Finset.univ E = 1 →
    (∀ j, Matrix.transpose (E j) = E j) →
    (∀ j k, E j * E k = if j = k then E j else 0) →
    (Adj = Finset.sum Finset.univ (fun j => ((lam j : ℂ) • E j))) →
    (∃ coeff : Fin (d + 1) → ℂ,
      Adj = Finset.sum Finset.univ (fun i => coeff i • A i)) →
    (∃ i, T = A i ∧ T u v = 1) →
    u ≠ v →
    (PerfectStateTransferAt E lam t u v ↔
      IsPermutationMatrixOfOrderTwoWithNoFixedPoints T ∧
      (∀ j, ∃ z : ℤ, (lam j : ℝ) = (z : ℝ)) ∧
      ((∀ j, T * E j = E j →
          ord2Aux (lam 0 - lam j) > ord2Aux ((alphaOf d lam : ℤ))) ∧
       (∀ l, T * E l ≠ E l →
          ord2Aux (lam 0 - lam l) = ord2Aux ((alphaOf d lam : ℤ))) ∧
       (∃ k : ℤ, Odd k ∧ t = (k : ℝ) * Real.pi / ((alphaOf d lam : ℕ) : ℝ))))

end Audit.A3528s13
