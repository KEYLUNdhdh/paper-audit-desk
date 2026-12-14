import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s7

noncomputable def euclideanWeight {K : Type} [Field K] {s : Nat} (x : Fin s → K) : Nat := by
  classical
  exact (Finset.univ.filter fun i => x i ≠ 0).card

def hasMinimumDistance {K : Type} [Field K] {s : Nat} (C : Submodule K (Fin s → K)) (d : Nat) : Prop :=
  ∀ x : Fin s → K, x ∈ C → x ≠ 0 → d ≤ euclideanWeight x

def isEuclideanSelfOrthogonal {K : Type} [Field K] {s : Nat} (C : Submodule K (Fin s → K)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∑ i, x i * y i = 0

def blockGenerator {K : Type} [Field K] {k r : Nat} (P : Matrix (Fin k) (Fin r) K) : Matrix (Fin k) (Fin (k + r)) K :=
  Matrix.of fun i j =>
    Fin.addCases
      (fun jj : Fin k => (1 : Matrix (Fin k) (Fin k) K) i jj)
      (fun jj : Fin r => P i jj)
      j

def codeOfBlockGenerator {K : Type} [Field K] {k r : Nat} (P : Matrix (Fin k) (Fin r) K) : Submodule K (Fin (k + r) → K) :=
  Submodule.span K (Set.range fun i => fun j => blockGenerator P i j)

def claim_1 : Prop :=
  ∀ (p m q k r d : Nat),
    Nat.Prime p →
    0 < m →
    q = p ^ m →
    ∀ (K : Type) [Field K] [Fintype K],
      Fintype.card K = q →
      ∀ (P : Matrix (Fin k) (Fin r) K),
        Module.finrank K (codeOfBlockGenerator P) = k →
        hasMinimumDistance (codeOfBlockGenerator P) d →
        (isEuclideanSelfOrthogonal (codeOfBlockGenerator P) ↔ P * P.transpose = -1)

end Audit.A3454s7
