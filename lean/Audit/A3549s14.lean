import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s14

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (I : Ideal R),
  I ≠ ⊤ → I ≠ ⊥ →
  let RI : Set (R × R) := {p | p.1 - p.2 ∈ I}
  let P1 := fun (P : Ideal R) => {p ∈ RI | p.1 ∈ P}
  let P2 := fun (P : Ideal R) => {p ∈ RI | p.2 ∈ P}
  let P0 := fun (P : Ideal R) => {p ∈ RI | p.1 ∈ P ∧ p.2 - p.1 ∈ P * I}
  let Pc := fun (P : Ideal R) => P1 P ∩ P2 P
  let O1 : Set (R × R) := {p ∈ RI | p.1 = 0}
  let O2 : Set (R × R) := {p ∈ RI | p.2 = 0}
  let isPrimeRI := fun (Q : Set (R × R)) =>
    Q ⊆ RI ∧ (∀ p ∈ Q, ∀ q ∈ Q, p + q ∈ Q) ∧
    (0, 0) ∈ Q ∧ (∀ p ∈ Q, -p ∈ Q) ∧
    (∀ a ∈ RI, ∀ p ∈ Q, a * p ∈ Q ∧ p * a ∈ Q) ∧
    (∀ a ∈ RI, ∀ b ∈ RI, a * b ∈ Q → a ∈ Q ∨ b ∈ Q) ∧
    Q ≠ RI
  let isMaxRI := fun (Q : Set (R × R)) =>
    Q ⊆ RI ∧ (∀ p ∈ Q, ∀ q ∈ Q, p + q ∈ Q) ∧
    (0, 0) ∈ Q ∧ (∀ p ∈ Q, -p ∈ Q) ∧
    (∀ a ∈ RI, ∀ p ∈ Q, a * p ∈ Q ∧ p * a ∈ Q) ∧
    (∀ Q' : Set (R × R), Q' ⊆ RI →
      (∀ p ∈ Q', ∀ q ∈ Q', p + q ∈ Q') → (0, 0) ∈ Q' →
      (∀ p ∈ Q', -p ∈ Q') →
      (∀ a ∈ RI, ∀ p ∈ Q', a * p ∈ Q' ∧ p * a ∈ Q') →
      (Q ⊆ Q') → (Q' = Q ∨ Q' = RI))
  let lyingOver := fun (Q : Set (R × R)) (P : Ideal R) =>
    Q ⊆ RI ∧ (∀ r : R, (r, r) ∈ Q ↔ r ∈ P)
  let sqrtRI := fun (Q : Set (R × R)) =>
    {p ∈ RI | ∃ (n : ℕ) (hn : 0 < n), ∀ (k : ℕ), k < n → ∃ (a : Set (R × R)),
      a ⊆ Q ∧ p^n = (0,0) ∨ p^n ∈ Q}
  (∀ (P : Ideal R), P.IsPrime →
    isPrimeRI (P1 P) ∧ isPrimeRI (P2 P) ∧
    (∀ Q : Set (R × R), isPrimeRI Q → lyingOver Q P →
      (Q = P1 P ∨ Q = P2 P)) ∧
    (P ≤ I →
      P1 P = P2 P ∧ P1 P = Pc P ∧
      Pc P = {p ∈ RI | ∀ (n : ℕ) (hn : 0 < n), p^n ∈ P0 P → p^n ∈ Pc P} ∧
      Pc P = P1 P) ∧
    (¬ P ≤ I →
      P1 P ≠ P2 P ∧
      Pc P = {p ∈ RI | ∃ (n : ℕ), p^n ∈ P0 P}) ∧
    (P.IsMaximal → isMaxRI (P1 P) ∧ isMaxRI (P2 P)) ∧
    (∀ r : R, r * r = 0 → r = 0 ↔
      ∀ p ∈ RI, p * p = (0, 0) → p = (0, 0))) ∧
  (∀ Q : Set (R × R), isPrimeRI Q →
    ((O1 ⊆ Q) →
      ∃ (P : Ideal R), P.IsPrime ∧ Q = P1 P ∧
        (P ≤ I → Q = P2 P) ∧ (¬ P ≤ I → P1 P ≠ P2 P)) ∧
    ((¬ O1 ⊆ Q) →
      ∃ (P : Ideal R), P.IsPrime ∧ ¬ P ≤ I ∧ Q = P2 P))

end Audit.A3549s14
