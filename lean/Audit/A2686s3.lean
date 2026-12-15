import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s3

def is_Hermitian_unital (q : ℕ) (pts : Finset (ℤ × ℤ × ℤ)) (lines : Finset (Finset (ℤ × ℤ × ℤ))) : Prop :=
  pts.card = q^3 + 1 ∧
  (∀ L ∈ lines, L.card = q + 1 ∧ L ⊆ pts) ∧
  (∀ p ∈ pts, ∀ r ∈ pts, p ≠ r → ∃! L, L ∈ lines ∧ p ∈ L ∧ r ∈ L)

def has_onan_configuration (pts : Finset (ℤ × ℤ × ℤ)) (lines : Finset (Finset (ℤ × ℤ × ℤ))) : Prop :=
  ∃ (l1 l2 l3 l4 : Finset (ℤ × ℤ × ℤ)),
    l1 ∈ lines ∧ l2 ∈ lines ∧ l3 ∈ lines ∧ l4 ∈ lines ∧
    l1 ≠ l2 ∧ l1 ≠ l3 ∧ l1 ≠ l4 ∧ l2 ≠ l3 ∧ l2 ≠ l4 ∧ l3 ≠ l4 ∧
    ∃ (p1 p2 p3 p4 p5 p6 : ℤ × ℤ × ℤ),
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧ p1 ≠ p6 ∧
      p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧ p2 ≠ p6 ∧
      p3 ≠ p4 ∧ p3 ≠ p5 ∧ p3 ≠ p6 ∧
      p4 ≠ p5 ∧ p4 ≠ p6 ∧
      p5 ≠ p6 ∧
      l1 = {p1, p2, p3} ∧ l2 = {p1, p4, p5} ∧ l3 = {p2, p4, p6} ∧ l4 = {p3, p5, p6}

def claim_1 : Prop :=
  ∀ (q : ℕ) (pts : Finset (ℤ × ℤ × ℤ)) (lines : Finset (Finset (ℤ × ℤ × ℤ))),
  q ≥ 2 →
  is_Hermitian_unital q pts lines →
  ¬ has_onan_configuration pts lines

end Audit.A2686s3
