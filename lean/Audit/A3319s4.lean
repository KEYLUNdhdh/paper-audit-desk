import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s4

open Classical

abbrev Point : Type := ℝ × ℝ

def Collinear (a b c : Point) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0

def GeneralPosition (P : Finset Point) : Prop :=
  ∀ ⦃a b c : Point⦄,
    a ∈ P → b ∈ P → c ∈ P → a ≠ b → a ≠ c → b ≠ c → ¬ Collinear a b c

def ConvexPosition (X : Finset Point) : Prop :=
  ∀ ⦃p : Point⦄,
    p ∈ X → p ∉ convexHull ℝ (↑(X.erase p))

def Cup (X : Finset Point) : Prop :=
  GeneralPosition X ∧ ConvexPosition X ∧
    ∀ ⦃p : Point⦄,
      p ∈ X →
        ∃ a b c : ℝ,
          a * p.1 + b * p.2 = c ∧
          (a, b) ≠ (0, 0) ∧
          ∀ ⦃q : Point⦄,
            q ∈ X → q ≠ p → a * q.1 + b * q.2 ≥ c

def Cap (X : Finset Point) : Prop :=
  GeneralPosition X ∧ ConvexPosition X ∧
    ∀ ⦃p : Point⦄,
      p ∈ X →
        ∃ a b c : ℝ,
          a * p.1 + b * p.2 = c ∧
          (a, b) ≠ (0, 0) ∧
          ∀ ⦃q : Point⦄,
            q ∈ X → q ≠ p → a * q.1 + b * q.2 ≤ c

noncomputable def f (k l : Nat) : Nat :=
  if h : ∃ N : Nat,
      ∀ P : Finset Point,
        P.card = N →
        GeneralPosition P →
        ∃ X : Finset Point,
          (X ⊆ P ∧ X.card = k ∧ Cup X) ∨
          (X ⊆ P ∧ X.card = l ∧ Cap X) then
    Nat.find h
  else
    0

abbrev TripleColor (N : Nat) : Type :=
  Fin N → Fin N → Fin N → Bool

def Transitive (N : Nat) (col : TripleColor N) : Prop :=
  ∀ a b c d : Fin N,
    a < b → b < c → c < d →
      ((col a b c = true ∧ col b c d = true) →
        col a b d = true ∧ col a c d = true) ∧
      ((col a b c = false ∧ col b c d = false) →
        col a b d = false ∧ col a c d = false)

def RedClique (k : Nat) (N : Nat) (col : TripleColor N)
    (S : Finset (Fin N)) : Prop :=
  S.card = k ∧
    ∀ a b c : Fin N,
      a < b → b < c → a ∈ S → b ∈ S → c ∈ S →
        col a b c = true

def BlueClique (l : Nat) (N : Nat) (col : TripleColor N)
    (S : Finset (Fin N)) : Prop :=
  S.card = l ∧
    ∀ a b c : Fin N,
      a < b → b < c → a ∈ S → b ∈ S → c ∈ S →
        col a b c = false

noncomputable def g (k l : Nat) : Nat :=
  if h : ∃ N : Nat,
      ∀ col : TripleColor N,
        Transitive N col →
        ∃ S : Finset (Fin N),
          RedClique k N col S ∨ BlueClique l N col S then
    Nat.find h
  else
    0

def claim_1 : Prop :=
  ∀ k l : Nat,
    2 ≤ k → 2 ≤ l →
      g k l = f k l ∧
      f k l = (k + l - 4).choose (k - 2) + 1

end Audit.A3319s4
