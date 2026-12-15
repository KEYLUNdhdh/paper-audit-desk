import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3277s7

def digit (n M a : ℕ) (i : Fin n) : ℕ :=
  (a / M ^ i.1) % M

def allowedA : Finset ℕ :=
  (Finset.range 9).filter (fun k => k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4)

def allowedB : Finset ℕ :=
  (Finset.range 9).filter (fun k => k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3)

def allowedC : Finset ℕ :=
  (Finset.range 9).filter (fun k => k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)

def allowedD : Finset ℕ :=
  (Finset.range 9).filter (fun k => k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8)

def allowedPairs : Finset (ℕ × ℕ) :=
  (Finset.range 9 ×ˢ Finset.range 9).filter
    (fun p =>
      p = (4, 0) ∨ p = (2, 1) ∨ p = (3, 1) ∨ p = (4, 1) ∨
      p = (0, 2) ∨ p = (2, 2) ∨ p = (0, 3) ∨ p = (2, 3))

def digitSet (n M : ℕ) (digits : Finset ℕ) : Finset ℕ :=
  (Finset.range (M ^ n)).filter
    (fun a => ∀ i : Fin n, digit n M a i ∈ digits)

def secondG (n M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.product
    (digitSet n M allowedA)
    (digitSet n M allowedB)).filter
    (fun p : ℕ × ℕ =>
      ∀ i : Fin n,
        (digit n M p.1 i, digit n M p.2 i) ∈ allowedPairs)

def claim_1 : Prop :=
  ∀ (n M : ℕ), 0 < n → 8 < M →
    let A := digitSet n M allowedA
    let B := digitSet n M allowedB
    let C := digitSet n M allowedC
    let D := digitSet n M allowedD
    let G := secondG n M
    let N := 4 ^ n
    A.card = N ∧
    B.card = N ∧
    C.card = N ∧
    D.card = N ∧
    G.card = 8 ^ n ∧
    ((N : ℝ) ^ (Real.log 8 / Real.log 4)) = (8 : ℝ) ^ n

end Audit.A3277s7
