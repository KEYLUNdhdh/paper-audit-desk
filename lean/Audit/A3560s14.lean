import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s14

def Reach {V : Type} (adj : V → V → ℕ) : V → V → Prop := fun u v => Relation.ReflTransGen (fun a b => 0 < adj a b) u v

def DegV {V : Type} [Fintype V] (adj : V → V → ℕ) (v : V) : ℕ :=
  ∑ w : V, adj v w

def LapInt {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → ℕ) (f : V → ℤ) (v : V) : ℤ :=
  ∑ w : V, (adj v w : ℤ) * (f v - f w)

def QInt {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → ℕ) : Matrix V V ℤ :=
  fun i j => if i = j then (DegV adj i : ℤ) else - (adj i j : ℤ)

def QRat {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → ℕ) : Matrix V V ℚ :=
  fun i j => if i = j then (DegV adj i : ℚ) else - (adj i j : ℚ)

def DivDeg {V : Type} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

def KPlus {V : Type} [Fintype V] (adj : V → V → ℕ) : V → ℤ :=
  fun v => (DegV adj v : ℤ) - 1

def bqVal {V : Type} [Fintype V] [DecidableEq V] (L : Matrix V V ℚ) (q : V) (D : V → ℤ) : ℚ :=
  ∑ i : V, ∑ j : V,
    ((1 : ℚ) - if i = q then (Fintype.card V : ℚ) else 0) * L i j *
      ((D j : ℚ) - if j = q then (DivDeg D : ℚ) else 0)

def Step1Div {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → ℕ) (L : Matrix V V ℚ) (D : V → ℤ) : V → ℤ :=
  let t : V → ℤ := fun u => ⌊∑ w : V, L u w * (D w : ℚ)⌋
  fun v => D v - ∑ w : V, QInt adj v w * t w

def IndSing {V : Type} [DecidableEq V] (v : V) : V → ℤ :=
  fun x => if x = v then 1 else 0

def IndSet {V : Type} [DecidableEq V] (A : Finset V) : V → ℤ :=
  fun x => if x ∈ A then 1 else 0

def BorrowStep {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → ℕ) (q : V) (E E' : V → ℤ) : Prop :=
  ∃ v : V, v ≠ q ∧ E v < 0 ∧ ∀ x : V, E' x = E x + LapInt adj (IndSing v) x

def FireStep {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → ℕ) (q : V) (E E' : V → ℤ) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ q ∉ A ∧ (∀ x : V, x ≠ q → 0 ≤ E' x) ∧
    ∀ x : V, E' x = E x - LapInt adj (IndSet A) x

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → ℕ),
    (∀ u v : V, adj u v = adj v u) →
    (∀ v : V, adj v v = 0) →
    (∀ u v : V, Reach adj u v) →
    ∀ (q : V) (D : V → ℤ) (L : Matrix V V ℚ),
      QRat adj * L * QRat adj = QRat adj →
      (∀ v : V, L q v = 0) →
      (∀ v : V, L v q = 0) →
      let D1 : V → ℤ := Step1Div adj L D
      (∀ (n : ℕ) (seq : ℕ → V → ℤ),
        seq 0 = D1 →
        (∀ i : ℕ, i < n → BorrowStep adj q (seq i) (seq (i + 1))) →
        (∀ v : V, v ≠ q → 0 ≤ seq n v) →
        (n : ℚ) ≤ bqVal L q (fun v => KPlus adj v - D1 v)) ∧
      (∀ (D2 : V → ℤ),
        (∃ (n : ℕ) (seq : ℕ → V → ℤ), seq 0 = D1 ∧
          (∀ i : ℕ, i < n → BorrowStep adj q (seq i) (seq (i + 1))) ∧
          seq n = D2) →
        (∀ v : V, v ≠ q → 0 ≤ D2 v) →
        ∀ (n : ℕ) (seq : ℕ → V → ℤ),
          seq 0 = D2 →
          (∀ i : ℕ, i < n → FireStep adj q (seq i) (seq (i + 1))) →
          (n : ℚ) ≤ bqVal L q D2)

end Audit.A3560s14
