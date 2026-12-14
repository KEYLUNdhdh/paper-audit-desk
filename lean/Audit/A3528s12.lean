import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s12

open Classical

noncomputable def isAssociationScheme {n d : ℕ}
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℕ) : Prop :=
  (∀ i u v, A i u v = 0 ∨ A i u v = 1) ∧
  A 0 = 1 ∧
  (∀ i, (A i).transpose = A i) ∧
  (∑ k : Fin (d + 1), A k) = Matrix.of (fun _ _ => 1) ∧
  (∀ i j, A i * A j = ∑ k : Fin (d + 1), (p i j k : ℝ) • A k)

noncomputable def isMetric {d : ℕ}
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℕ) : Prop :=
  (∀ i j k : Fin (d + 1), p i j k ≠ 0 → (i : ℕ) + (j : ℕ) ≥ (k : ℕ)) ∧
  (∀ i j : Fin (d + 1), (i : ℕ) + (j : ℕ) ≤ d →
    ∃ k : Fin (d + 1), (k : ℕ) = (i : ℕ) + (j : ℕ) ∧ p i j k ≠ 0)

noncomputable def isPPolynomial {n d : ℕ}
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ)
    (P : Fin (d + 1) → Fin (d + 1) → ℝ),
    (∀ i, E i * E i = E i) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧
    (∑ j : Fin (d + 1), E j) = 1 ∧
    (∀ i, A i = ∑ j : Fin (d + 1), P j i • E j) ∧
    (∀ k : Fin (d + 1), ∃ pk : Polynomial ℝ,
      pk.natDegree = (k : ℕ) ∧
      ∀ j : Fin (d + 1), P k j = pk.eval (P j ⟨1 % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩))

noncomputable def isDistanceRegularOfDiameter {n : ℕ}
    (X : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  X.Connected ∧
  (∀ u v : Fin n, X.dist u v ≤ d) ∧
  (∃ u v : Fin n, X.dist u v = d) ∧
  ∃ b c : ℕ → ℕ, ∀ (i : ℕ) (u v : Fin n), X.dist u v = i →
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = i - 1)).card = c i ∧
    (Finset.univ.filter (fun w => X.Adj v w ∧ X.dist u w = i + 1)).card = b i

noncomputable def distMatrix {n d : ℕ} (X : SimpleGraph (Fin n))
    (i : Fin (d + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun u v => if X.dist u v = (i : ℕ) then 1 else 0)

noncomputable def claim_1 : Prop :=
  ∀ (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℕ),
    isAssociationScheme A p →
    ((isMetric p ↔ isPPolynomial A) ∧
     (isPPolynomial A ↔ ∃ X : SimpleGraph (Fin n),
       isDistanceRegularOfDiameter X d ∧ ∀ i : Fin (d + 1), distMatrix X i = A i))

end Audit.A3528s12
