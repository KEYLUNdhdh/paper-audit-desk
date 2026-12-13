import Mathlib

set_option autoImplicit false

namespace Audit.A2920

def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

def repCount : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | a :: as, n =>
      if a = 0 then 0
      else ∑ k ∈ Finset.range (n / a + 1), repCount as (n - a * k)

def repCountZ (A : List ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then repCount A n.toNat else 0

noncomputable def pFrob (A : List ℕ) (p : ℕ) : ℤ :=
  sSup {n : ℤ | repCountZ A n ≤ p}

noncomputable def pSylv (A : List ℕ) (p : ℕ) : ℕ :=
  Set.ncard {n : ℕ | repCount A n ≤ p}

def IsAperySet (A : List ℕ) (p : ℕ) (m : Fin (A.head!) → ℕ) : Prop :=
  ∀ j : Fin (A.head!),
    m j % A.head! = j.val ∧
    (if p = 0 ∧ j.val = 0 then m j = 0
     else 0 < m j ∧ p + 1 ≤ repCount A (m j) ∧ (A.head! ≤ m j → repCount A (m j - A.head!) ≤ p))

private lemma head!_pos {A : List ℕ} (hne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a) : 0 < A.head! := by
  cases A with
  | nil => exact absurd rfl hne
  | cons x xs => exact hpos x List.mem_cons_self

/-- Lemma 1 (cor-mp): Expressions of p-Frobenius and p-Sylvester numbers via p-Apery set. -/
def claim_1 : Prop :=
  ∀ (k p μ : ℕ) (A : List ℕ) (m : Fin (A.head!) → ℕ),
    2 ≤ k → 1 ≤ μ →
    (hAne : A ≠ []) →
    (hApos : ∀ a ∈ A, 0 < a) →
    (∀ a ∈ A, A.head! ≤ a) →
    A.foldr Nat.gcd 0 = 1 →
    IsAperySet A p m →
    let a1 := A.head!
    pFrob A p = (((Finset.univ : Finset (Fin A.head!)).sup' ⟨⟨0, head!_pos hAne hApos⟩, Finset.mem_univ _⟩ m : ℕ) : ℤ) - (a1 : ℤ) ∧
    (pSylv A p : ℚ) = (∑ j : Fin a1, (m j : ℚ)) / (a1 : ℚ) - ((a1 : ℚ) - 1) / 2

/-- Theorem 1 (th:mar-lucas): 0-Frobenius number of Lucas triplets. -/
def claim_2 : Prop :=
  ∀ i k : ℕ, 3 ≤ i → 3 ≤ k →
    let r : ℤ := ((luc i : ℤ) - 1) / (Nat.fib k : ℤ)
    pFrob [luc i, luc (i + 2), luc (i + k)] 0 =
      if r = 0 ∨ (1 ≤ r ∧ ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) > (Nat.fib (k - 2) : ℤ) * luc i)
      then ((luc i : ℤ) - 1) * luc (i + 2) - luc i * (r * Nat.fib (k - 2) + 1)
      else (r * Nat.fib k - 1) * luc (i + 2) - luc i * ((r - 1) * Nat.fib (k - 2) + 1)

/-- Theorem 2 (th:d1): 1-Frobenius number of Fibonacci triplets. -/
def claim_3 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 2 ≤ k →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 1 =
        (2 * (Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) - Nat.fib i) ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 1)] 1 =
      ((Nat.fib (i - 2) : ℤ) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i + 1) - Nat.fib i ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i)] 1 =
      ((Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i) - Nat.fib i ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i - 1 →
      let r : ℤ := ((Nat.fib i : ℤ) - 1) / (Nat.fib k : ℤ)
      1 ≤ r →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 1 =
        if ((Nat.fib i : ℤ) - r * Nat.fib k) * Nat.fib (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * Nat.fib i
        then ((Nat.fib i : ℤ) - r * Nat.fib k - 1) * Nat.fib (i + 2) + (r + 1) * Nat.fib (i + k) - Nat.fib i
        else ((Nat.fib k : ℤ) - 1) * Nat.fib (i + 2) + r * Nat.fib (i + k) - Nat.fib i)

/-- Theorem 3 (th:d2): 2-Frobenius number of Fibonacci triplets. -/
def claim_4 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 3 ≤ k →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 2 =
        (3 * (Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) - Nat.fib i) ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 2)] 2 =
      (if Odd i
       then ((Nat.fib (i - 2) : ℤ) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i + 2) - Nat.fib i
       else ((Nat.fib (i + 2) : ℤ) - 1) * Nat.fib (i + 2) - Nat.fib i) ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 1)] 2 =
      ((Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i + 1) - Nat.fib i ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i)] 2 =
      (2 * (Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) - Nat.fib i ∧
    (5 ≤ i →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 1)] 2 =
        ((Nat.fib (i - 4) : ℤ) - 1) * Nat.fib (i + 2) + 3 * Nat.fib (2 * i - 1) - Nat.fib i) ∧
    (i = 4 →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 1)] 2 =
        (Nat.fib (i + 2) : ℤ) + 2 * Nat.fib (2 * i - 1) - Nat.fib i) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i - 2 →
      let r : ℤ := ((Nat.fib i : ℤ) - 1) / (Nat.fib k : ℤ)
      2 ≤ r →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 2 =
        if ((Nat.fib i : ℤ) - r * Nat.fib k) * Nat.fib (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * Nat.fib i
        then ((Nat.fib i : ℤ) - r * Nat.fib k - 1) * Nat.fib (i + 2) + (r + 2) * Nat.fib (i + k) - Nat.fib i
        else ((Nat.fib k : ℤ) - 1) * Nat.fib (i + 2) + (r + 1) * Nat.fib (i + k) - Nat.fib i)

/-- Theorem 4 (th:d3): 3-Frobenius number of Fibonacci triplets. -/
def claim_5 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 3 ≤ k →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 3 =
        (4 * (Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) - Nat.fib i) ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 2)] 3 =
      ((Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i + 2) - Nat.fib i ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 1)] 3 =
      ((Nat.fib i : ℤ) + Nat.fib (i - 2) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i + 1) - Nat.fib i ∧
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i)] 3 =
      ((Nat.fib i : ℤ) - 1) * Nat.fib (i + 2) + 2 * Nat.fib (2 * i) - Nat.fib i ∧
    (4 ≤ i →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 1)] 3 =
        ((Nat.fib (i - 2) : ℤ) - 1) * Nat.fib (i + 2) + 3 * Nat.fib (2 * i - 1) - Nat.fib i) ∧
    (6 ≤ i →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 2)] 3 =
        ((Nat.fib (i - 5) : ℤ) - 1) * Nat.fib (i + 2) + 5 * Nat.fib (2 * i - 2) - Nat.fib i) ∧
    (i = 5 →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 2)] 3 =
        (Nat.fib (i + 2) : ℤ) + 4 * Nat.fib (2 * i - 2) - Nat.fib i) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i - 3 →
      let r : ℤ := ((Nat.fib i : ℤ) - 1) / (Nat.fib k : ℤ)
      3 ≤ r →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 3 =
        if ((Nat.fib i : ℤ) - r * Nat.fib k) * Nat.fib (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * Nat.fib i
        then ((Nat.fib i : ℤ) - r * Nat.fib k - 1) * Nat.fib (i + 2) + (r + 3) * Nat.fib (i + k) - Nat.fib i
        else ((Nat.fib k : ℤ) - 1) * Nat.fib (i + 2) + (r + 2) * Nat.fib (i + k) - Nat.fib i)

/-- Theorem 5 (th:dp): General p-Frobenius number of Fibonacci triplets when r >= p. -/
def claim_6 : Prop :=
  ∀ i k p : ℕ, 3 ≤ i → 3 ≤ k →
    let r : ℤ := ((Nat.fib i : ℤ) - 1) / (Nat.fib k : ℤ)
    (p : ℤ) ≤ r → (r, (p : ℤ)) ≠ (0, 0) →
    pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] p =
      if ((Nat.fib i : ℤ) - r * Nat.fib k) * Nat.fib (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * Nat.fib i
      then ((Nat.fib i : ℤ) - r * Nat.fib k - 1) * Nat.fib (i + 2) + (r + p) * Nat.fib (i + k) - Nat.fib i
      else ((Nat.fib k : ℤ) - 1) * Nat.fib (i + 2) + (r + p - 1) * Nat.fib (i + k) - Nat.fib i

/-- Proposition (Section 6): 印刷原文在 (24,8) 之后以省略号结尾，未给出后续 (p,h) 的规则，
省略号部分无法形式化（见 meta.json 的 skipped）；此处只写已明确印刷的 22 对，
并已用 (p,h) = (23,7), i = 3, k = 10 证伪（见 refute_claim_7）。 -/
def claim_7 : Prop :=
  ∀ p h : ℕ,
    (p, h) ∈ [(3, 4), (4, 4), (5, 5), (6, 5), (7, 5), (8, 5), (9, 6), (10, 6), (11, 6),
      (12, 6), (13, 6), (14, 6), (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
      (21, 7), (22, 7), (23, 7), (24, 8)] →
    ∀ i k : ℕ, 3 ≤ i → 3 ≤ k → i + h ≤ k →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] p =
        pFrob [Nat.fib i, Nat.fib (i + 2)] p

/-- Theorem 6 (th:l1): 1-Frobenius number of Lucas triplets. -/
def claim_8 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 4 ≤ k →
      pFrob [luc i, luc (i + 2), luc (i + k)] 1 =
        (2 * (luc i : ℤ) - 1) * luc (i + 2) - luc i) ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 3)] 1 =
      ((Nat.fib (i + 3) : ℤ) - 1) * luc (i + 2) - luc i ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 2)] 1 =
      (3 * (Nat.fib (i - 1) : ℤ) - 1) * luc (i + 2) + luc (2 * i + 2) - luc i ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i + 1 →
      let r : ℤ := ((luc i : ℤ) - 1) / (Nat.fib k : ℤ)
      1 ≤ r →
      pFrob [luc i, luc (i + 2), luc (i + k)] 1 =
        if ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * luc i
        then ((luc i : ℤ) - r * Nat.fib k - 1) * luc (i + 2) + (r + 1) * luc (i + k) - luc i
        else ((Nat.fib k : ℤ) - 1) * luc (i + 2) + r * luc (i + k) - luc i)

/-- Theorem 7 (th:l2): 2-Frobenius number of Lucas triplets. -/
def claim_9 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 4 ≤ k →
      pFrob [luc i, luc (i + 2), luc (i + k)] 2 =
        (3 * (luc i : ℤ) - 1) * luc (i + 2) - luc i) ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 3)] 2 =
      ((luc i : ℤ) - 1) * luc (i + 2) + luc (2 * i + 3) - luc i ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 2)] 2 =
      (if Odd i
       then ((luc i : ℤ) - 1) * luc (i + 2) + luc (2 * i + 2) - luc i
       else (2 * (luc i : ℤ) - 1) * luc (i + 2) - luc i) ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 1)] 2 =
      (2 * (Nat.fib (i - 1) : ℤ) - 1) * luc (i + 2) + 2 * luc (2 * i + 1) - luc i ∧
    (i = 3 →
      pFrob [luc i, luc (i + 2), luc (2 * i)] 2 =
        (luc (i + 2) : ℤ) + 3 * luc (2 * i) - luc i) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i → ¬ (i = 3 ∧ k = 3) →
      let r : ℤ := ((luc i : ℤ) - 1) / (Nat.fib k : ℤ)
      2 ≤ r →
      pFrob [luc i, luc (i + 2), luc (i + k)] 2 =
        if ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * luc i
        then ((luc i : ℤ) - r * Nat.fib k - 1) * luc (i + 2) + (r + 2) * luc (i + k) - luc i
        else ((Nat.fib k : ℤ) - 1) * luc (i + 2) + (r + 1) * luc (i + k) - luc i)

/-- Theorem 8 (th:l3): 3-Frobenius number of Lucas triplets. -/
def claim_10 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 5 ≤ k →
      pFrob [luc i, luc (i + 2), luc (i + k)] 3 =
        (4 * (luc i : ℤ) - 1) * luc (i + 2) - luc i) ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 4)] 3 =
      (4 * (Nat.fib (i - 1) : ℤ) - Nat.fib (i - 2) - 1) * luc (i + 2) + luc (2 * i + 4) - luc i ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 3)] 3 =
      (4 * (Nat.fib (i + 1) : ℤ) - 1) * luc (i + 2) - luc i ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 2)] 3 =
      ((Nat.fib i : ℤ) + 2 * Nat.fib (i - 3) - 1) * luc (i + 2) + 2 * luc (2 * i + 2) - luc i ∧
    pFrob [luc i, luc (i + 2), luc (2 * i + 1)] 3 =
      ((Nat.fib (i - 1) : ℤ) - 1) * luc (i + 2) + 3 * luc (2 * i + 1) - luc i ∧
    (4 ≤ i →
      pFrob [luc i, luc (i + 2), luc (2 * i)] 3 =
        (2 * (Nat.fib (i - 3) : ℤ) - 1) * luc (i + 2) + 4 * luc (2 * i) - luc i) ∧
    (i = 3 →
      pFrob [luc i, luc (i + 2), luc (2 * i)] 3 =
        3 * (luc (i + 2) : ℤ) + 2 * luc (2 * i) - luc i) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i - 1 →
      let r : ℤ := ((luc i : ℤ) - 1) / (Nat.fib k : ℤ)
      3 ≤ r →
      pFrob [luc i, luc (i + 2), luc (i + k)] 3 =
        if ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * luc i
        then ((luc i : ℤ) - r * Nat.fib k - 1) * luc (i + 2) + (r + 3) * luc (i + k) - luc i
        else ((Nat.fib k : ℤ) - 1) * luc (i + 2) + (r + 2) * luc (i + k) - luc i)

/-- Theorem 9 (th:llp): General p-Frobenius number of Lucas triplets when r >= p. -/
def claim_11 : Prop :=
  ∀ i k p : ℕ, 3 ≤ i → 3 ≤ k →
    let r : ℤ := ((luc i : ℤ) - 1) / (Nat.fib k : ℤ)
    (p : ℤ) ≤ r → (r, (p : ℤ)) ≠ (0, 0) →
    pFrob [luc i, luc (i + 2), luc (i + k)] p =
      if ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * luc i
      then ((luc i : ℤ) - r * Nat.fib k - 1) * luc (i + 2) + (r + p) * luc (i + k) - luc i
      else ((Nat.fib k : ℤ) - 1) * luc (i + 2) + (r + p - 1) * luc (i + k) - luc i

/-- Theorem 10 (th:n1): 1-Sylvester number of Fibonacci triplets. -/
def claim_12 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 2 ≤ k →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 1 : ℚ) =
        (1 / 2 : ℚ) * (3 * (Nat.fib i : ℚ) * Nat.fib (i + 2) - Nat.fib i - Nat.fib (i + 2) + 1)) ∧
    (∀ k : ℕ, k = i ∨ k = i + 1 →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 1)] 1 : ℚ) =
        (1 / 2 : ℚ) * (3 * (Nat.fib i : ℚ) * Nat.fib (i + 2) - Nat.fib i - Nat.fib (i + 2) + 1) -
          (2 * (Nat.fib i : ℚ) - Nat.fib k) * Nat.fib (k - 2)) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i - 1 →
      let r : ℚ := (((Nat.fib i - 1) / Nat.fib k : ℕ) : ℚ)
      1 ≤ r →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 1 : ℚ) =
        (1 / 2 : ℚ) * (((Nat.fib i : ℚ) + 2 * Nat.fib k - 1) * Nat.fib (i + 2) - Nat.fib i + 1) -
          (r * Nat.fib i - ((r - 1) * (r + 2) / 2) * Nat.fib k) * Nat.fib (k - 2))

/-- Theorem 11 (th:n2): 2-Sylvester number of Fibonacci triplets. -/
def claim_13 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 3 ≤ k →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 2 : ℚ) =
        (1 / 2 : ℚ) * (5 * (Nat.fib i : ℚ) * Nat.fib (i + 2) - Nat.fib i - Nat.fib (i + 2) + 1)) ∧
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 2)] 2 : ℚ) =
      (1 / 2 : ℚ) * ((7 * (Nat.fib (i + 2) : ℚ) - 6 * Nat.fib i - 1) * Nat.fib i - Nat.fib (i + 2) + 1) ∧
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 1)] 2 : ℚ) =
      (1 / 2 : ℚ) * ((7 * (Nat.fib (i + 2) : ℚ) - 8 * Nat.fib i - 1) * Nat.fib i - Nat.fib (i + 2) + 1) ∧
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i)] 2 : ℚ) =
      (1 / 2 : ℚ) * (3 * (Nat.fib i : ℚ) * Nat.fib (i + 2) - Nat.fib i - Nat.fib (i + 2) + 1) ∧
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 1)] 2 : ℚ) =
      (1 / 2 : ℚ) * ((170 * (Nat.fib i : ℚ) - 1) * Nat.fib i +
        (24 * (Nat.fib (i + 2) : ℚ) - 125 * Nat.fib i - 1) * Nat.fib (i + 2) + 1) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i - 2 →
      let r : ℚ := (((Nat.fib i - 1) / Nat.fib k : ℕ) : ℚ)
      2 ≤ r →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 2 : ℚ) =
        (1 / 2 : ℚ) * (((Nat.fib i : ℚ) + 4 * Nat.fib k - 1) * Nat.fib (i + 2) - Nat.fib i + 1) -
          (1 / 2 : ℚ) * (2 * r * Nat.fib i - (r + 3) * (r - 2) * Nat.fib k) * Nat.fib (k - 2))

/-- Theorem 12 (th:n3): 3-Sylvester number of Fibonacci triplets (as printed). -/
def claim_14 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    (∀ k : ℕ, i + 3 ≤ k →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 3 : ℚ) =
        (1 / 2 : ℚ) * (7 * (Nat.fib i : ℚ) * Nat.fib (i + 2) - Nat.fib i - Nat.fib (i + 2) + 1)) ∧
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 2)] 3 : ℚ) =
      ((Nat.fib i : ℚ) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i + 2) - Nat.fib i ∧
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i + 1)] 3 : ℚ) =
      ((Nat.fib i : ℚ) + Nat.fib (i - 2) - 1) * Nat.fib (i + 2) + Nat.fib (2 * i + 1) - Nat.fib i ∧
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i)] 3 : ℚ) =
      (1 / 2 : ℚ) * ((5 * (Nat.fib i : ℚ) - 1) * Nat.fib (i + 2) - Nat.fib i + 1) -
        2 * (Nat.fib i : ℚ) * Nat.fib (i - 2) ∧
    (4 ≤ i →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 1)] 3 : ℚ) =
        (1 / 2 : ℚ) * (((Nat.fib i : ℚ) + 4 * Nat.fib (i - 1) - 1) * Nat.fib (i + 2) - Nat.fib i + 1) -
          2 * (Nat.fib (i - 1) : ℚ) * Nat.fib (i - 3)) ∧
    (5 ≤ i →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (2 * i - 2)] 3 : ℚ) =
        (1 / 2 : ℚ) * ((3 * (Nat.fib i : ℚ) - 1) * Nat.fib (i + 2) - Nat.fib i + 1) -
          (8 * (Nat.fib i : ℚ) - 15 * Nat.fib (i - 2)) * Nat.fib (i - 4)) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ i - 3 →
      let r : ℚ := (((Nat.fib i - 1) / Nat.fib k : ℕ) : ℚ)
      3 ≤ r →
      (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 3 : ℚ) =
        (1 / 2 : ℚ) * (((Nat.fib i : ℚ) + 6 * Nat.fib k - 1) * Nat.fib (i + 2) - Nat.fib i + 1) -
          (1 / 2 : ℚ) * (2 * r * Nat.fib i - (r + 4) * (r - 3) * Nat.fib k) * Nat.fib (k - 2))

/-- Theorem 13 (th:np): General p-Sylvester number of Fibonacci triplets when r >= p. -/
def claim_15 : Prop :=
  ∀ i k p : ℕ, 3 ≤ i → 3 ≤ k →
    let r : ℚ := (((Nat.fib i - 1) / Nat.fib k : ℕ) : ℚ)
    (p : ℚ) ≤ r →
    (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] p : ℚ) =
      (1 / 2 : ℚ) * (((Nat.fib i : ℚ) + 2 * p * Nat.fib k - 1) * Nat.fib (i + 2) - Nat.fib i + 1) -
        (1 / 2 : ℚ) * (2 * r * Nat.fib i - (r + p + 1) * (r - p) * Nat.fib k) * Nat.fib (k - 2)

/- Counterexamples for claim_7 and claim_14 -/

private lemma repCount_append_le (A : List ℕ) (c : ℕ) (hc : 0 < c) :
    ∀ n : ℕ, repCount A n ≤ repCount (A ++ [c]) n := by
  induction A with
  | nil =>
    intro n
    simp only [List.nil_append, repCount, Nat.ne_of_gt hc, ↓reduceIte]
    have h0 : 0 ∈ Finset.range (n / c + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have hle := Finset.single_le_sum (f := fun k => repCount [] (n - c * k)) (fun _ _ => Nat.zero_le _) h0
    simp only [Nat.mul_zero, Nat.sub_zero] at hle
    simpa only [repCount] using hle
  | @cons a as ih =>
    intro n
    by_cases ha : a = 0
    · subst ha
      simp [repCount]
    · simp only [List.cons_append, repCount, if_neg ha]
      exact Finset.sum_le_sum fun k _ => ih (n - a * k)

private lemma repCount_five_eq (m : ℕ) : repCount [5] m = if m % 5 = 0 then 1 else 0 := by
  simp only [repCount, OfNat.ofNat_ne_zero, ↓reduceIte]
  split_ifs with hm
  · have hmem : m / 5 ∈ Finset.range (m / 5 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hdm := Nat.div_add_mod m 5
    rw [Finset.sum_eq_single (m / 5)]
    · simp [show m - 5 * (m / 5) = 0 by omega]
    · intro k hk_mem hk
      have hk_le : k < m / 5 + 1 := Finset.mem_range.mp hk_mem
      simp [show m - 5 * k ≠ 0 by omega]
    · intro h; exact absurd hmem h
  · refine Finset.sum_eq_zero fun k hk_mem => ?_
    have hk_le : k < m / 5 + 1 := Finset.mem_range.mp hk_mem
    have hdm := Nat.div_add_mod m 5
    simp [show m - 5 * k ≠ 0 by omega]

private lemma repCount_five_mul (t : ℕ) : 1 ≤ repCount [5] (5 * t) := by
  rw [repCount_five_eq, if_pos (Nat.mul_mod_right 5 t)]

private lemma repCount_2_5_step_eq (m : ℕ) : repCount [2, 5] (m + 10) = repCount [2, 5] m + 1 := by
  have h1 : repCount [2, 5] (m + 10) =
      ∑ k ∈ Finset.range (5 + (m / 2 + 1)), repCount [5] (m + 10 - 2 * k) := by
    rw [repCount, if_neg (by norm_num), show (m + 10) / 2 + 1 = 5 + (m / 2 + 1) by omega]
  rw [h1, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (m / 2 + 1), repCount [5] (m + 10 - 2 * (5 + x))) =
      repCount [2, 5] m := by
    rw [repCount, if_neg (by norm_num)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  have hhead : (∑ j ∈ Finset.range 5, repCount [5] (m + 10 - 2 * j)) = 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, repCount_five_eq]
    have h0 : (m + 10 - 2 * 0) % 5 = m % 5 := by omega
    have h1' : (m + 10 - 2 * 1) % 5 = (m % 5 + 3) % 5 := by omega
    have h2 : (m + 10 - 2 * 2) % 5 = (m % 5 + 1) % 5 := by omega
    have h3 : (m + 10 - 2 * 3) % 5 = (m % 5 + 4) % 5 := by omega
    have h4 : (m + 10 - 2 * 4) % 5 = (m % 5 + 2) % 5 := by omega
    rw [h0, h1', h2, h3, h4]
    rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with hm | hm | hm | hm | hm <;>
      rw [hm] <;> decide
  rw [htail, hhead, add_comm]

private lemma repCount_2_5_step (m : ℕ) : repCount [2, 5] m + 1 ≤ repCount [2, 5] (m + 10) := by
  rw [repCount_2_5_step_eq]

private lemma repCount_2_5_eq (q r : ℕ) : repCount [2, 5] (10 * q + r) = q + repCount [2, 5] r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 10 * (q + 1) + r = (10 * q + r) + 10 by omega, repCount_2_5_step_eq, ih]
    omega

private lemma repCount_2_5_ge_mul_ten (q r : ℕ) : q ≤ repCount [2, 5] (10 * q + r) := by
  induction q with
  | zero => exact Nat.zero_le _
  | succ q ih =>
    have hstep := repCount_2_5_step (10 * q + r)
    rw [show 10 * (q + 1) + r = (10 * q + r) + 10 by omega]
    omega

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hmem : (23, 7) ∈ [(3, 4), (4, 4), (5, 5), (6, 5), (7, 5), (8, 5), (9, 6), (10, 6), (11, 6),
      (12, 6), (13, 6), (14, 6), (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
      (21, 7), (22, 7), (23, 7), (24, 8)] := by decide
  have heq := h 23 7 hmem 3 10 (by norm_num) (by norm_num) (by norm_num)
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib5 : Nat.fib 5 = 5 := by decide
  have hfib13 : Nat.fib 13 = 233 := by decide
  rw [hfib3, hfib5, hfib13] at heq
  have h233_eq : repCount [2, 5] 233 = 23 := by
    rw [show (233 : ℕ) = 10 * 23 + 3 by norm_num, repCount_2_5_eq]
    have h3 : repCount [2, 5] 3 = 0 := by decide
    omega
  have h233_in : repCountZ [2, 5] 233 ≤ 23 := by
    simp [repCountZ, h233_eq]
  have hbdd_pair : ∀ n : ℤ, 240 ≤ n → 23 < repCountZ [2, 5] n := by
    intro n hn
    have hn0 : 0 ≤ n := by omega
    simp only [repCountZ, if_pos hn0]
    have hm : 240 ≤ n.toNat := by omega
    have hq := repCount_2_5_ge_mul_ten 24 (n.toNat - 240)
    rw [show 10 * 24 + (n.toNat - 240) = n.toNat by omega] at hq
    omega
  have hsmall_pair : ∀ k : ℕ, 234 ≤ k → k < 240 → 23 < repCount [2, 5] k := by
    intro k hk1 hk2
    interval_cases k
    · rw [show (234 : ℕ) = 10 * 23 + 4 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 4 = 1 := by decide
      omega
    · rw [show (235 : ℕ) = 10 * 23 + 5 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 5 = 1 := by decide
      omega
    · rw [show (236 : ℕ) = 10 * 23 + 6 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 6 = 1 := by decide
      omega
    · rw [show (237 : ℕ) = 10 * 23 + 7 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 7 = 1 := by decide
      omega
    · rw [show (238 : ℕ) = 10 * 23 + 8 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 8 = 1 := by decide
      omega
    · rw [show (239 : ℕ) = 10 * 23 + 9 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 9 = 1 := by decide
      omega
  have hupp_pair : 233 ≤ pFrob [2, 5] 23 := by
    refine le_csSup ⟨240, ?_⟩ h233_in
    intro n hn
    change repCountZ [2, 5] n ≤ 23 at hn
    by_contra hlt
    have hgt : 234 ≤ n := by omega
    by_cases h240 : 240 ≤ n
    · have := hbdd_pair n h240; omega
    · have hn0 : 0 ≤ n := by omega
      rw [repCountZ, if_pos hn0] at hn
      have := hsmall_pair n.toNat (by omega) (by omega)
      omega
  have h233_triple : 23 < repCount [2, 5, 233] 233 := by
    have h1 : repCount [2, 5, 233] 233 =
        repCount [5, 233] 233 + ∑ x ∈ Finset.range (233 / 2), repCount [5, 233] (233 - 2 * (x + 1)) := by
      rw [repCount, if_neg (by norm_num)]
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h2 : repCount [2, 5] 233 =
        repCount [5] 233 + ∑ x ∈ Finset.range (233 / 2), repCount [5] (233 - 2 * (x + 1)) := by
      rw [repCount, if_neg (by norm_num)]
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h5_233 : repCount [5] 233 = 0 := by rw [repCount_five_eq]; norm_num
    have h5233_pos : 1 ≤ repCount [5, 233] 233 := by
      rw [repCount, if_neg (by norm_num)]
      have h0 : 0 ∈ Finset.range (233 / 5 + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
      have hsub := Finset.single_le_sum (f := fun k => repCount [233] (233 - 5 * k)) (fun _ _ => Nat.zero_le _) h0
      simp only [Nat.mul_zero, Nat.sub_zero] at hsub
      have h233_1 : 1 ≤ repCount [233] 233 := by
        rw [repCount, if_neg (by norm_num)]
        have hmem1 : 1 ∈ Finset.range (233 / 233 + 1) := Finset.mem_range.mpr (by norm_num)
        have hs := Finset.single_le_sum (f := fun k => repCount [] (233 - 233 * k)) (fun _ _ => Nat.zero_le _) hmem1
        simpa [repCount] using hs
      exact le_trans h233_1 hsub
    have htail_le : ∑ x ∈ Finset.range (233 / 2), repCount [5] (233 - 2 * (x + 1)) ≤
        ∑ x ∈ Finset.range (233 / 2), repCount [5, 233] (233 - 2 * (x + 1)) :=
      Finset.sum_le_sum fun x _ => repCount_append_le [5] 233 (by norm_num) _
    omega
  have hsmall_triple : ∀ k : ℕ, 233 ≤ k → k < 240 → 23 < repCount [2, 5, 233] k := by
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt
    · exact h233_triple
    · exact lt_of_lt_of_le (hsmall_pair k hk_gt hk2) (repCount_append_le [2, 5] 233 (by norm_num) k)
  have hgt_triple : ∀ n : ℤ, 233 ≤ n → 23 < repCountZ [2, 5, 233] n := by
    intro n hn
    have hn0 : 0 ≤ n := by omega
    simp only [repCountZ, if_pos hn0]
    by_cases h240 : 240 ≤ n
    · have h1 := hbdd_pair n h240
      simp only [repCountZ, if_pos hn0] at h1
      have h2 : repCount [2, 5] n.toNat ≤ repCount ([2, 5] ++ [233]) n.toNat :=
        repCount_append_le [2, 5] 233 (by norm_num) n.toNat
      simpa using lt_of_lt_of_le h1 h2
    · exact hsmall_triple n.toNat (by omega) (by omega)
  have hlow_triple : pFrob [2, 5, 233] 23 ≤ 232 := by
    refine csSup_le ⟨0, by decide⟩ ?_
    intro n hn
    change repCountZ [2, 5, 233] n ≤ 23 at hn
    by_contra hgt
    have := hgt_triple n (by omega)
    omega
  rw [heq] at hlow_triple
  omega

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have h2 := (h 3 (by norm_num)).2.1
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib5 : Nat.fib 5 = 5 := by decide
  have hfib8 : Nat.fib 8 = 21 := by decide
  rw [show 2 * 3 + 2 = 8 by norm_num, hfib3, hfib5, hfib8] at h2
  have hgt40 : ∀ n : ℕ, 40 ≤ n → 3 < repCount [2, 5, 21] n := by
    intro n hn
    have hq := repCount_2_5_ge_mul_ten 4 (n - 40)
    rw [show 10 * 4 + (n - 40) = n by omega] at hq
    have hle : repCount [2, 5] n ≤ repCount ([2, 5] ++ [21]) n :=
      repCount_append_le [2, 5] 21 (by norm_num) n
    simpa using lt_of_lt_of_le (by omega : 3 < repCount [2, 5] n) hle
  have hsmall : ∀ k : ℕ, 25 ≤ k → k < 40 → 3 < repCount [2, 5, 21] k := by
    intro k hk1 hk2
    interval_cases k <;> decide
  have hset : {n : ℕ | repCount [2, 5, 21] n ≤ 3} =
      ↑((Finset.range 25).filter (fun n => repCount [2, 5, 21] n ≤ 3)) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hn
      refine ⟨?_, hn⟩
      by_contra hge
      by_cases h40 : 40 ≤ n
      · exact absurd hn (Nat.not_le_of_lt (hgt40 n h40))
      · exact absurd hn (Nat.not_le_of_lt (hsmall n (by omega) (by omega)))
    · exact fun ⟨_, hn⟩ => hn
  have hsylv : pSylv [2, 5, 21] 3 = 25 := by
    unfold pSylv
    rw [hset, Set.ncard_coe_finset]
    decide
  rw [hsylv] at h2
  norm_num at h2

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have h1 := (h 3 (by norm_num)).2.1 3 (Or.inl rfl)
  have hfib1 : Nat.fib 1 = 1 := by decide
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib5 : Nat.fib 5 = 5 := by decide
  have hfib7 : Nat.fib 7 = 13 := by decide
  rw [show 2 * 3 + 1 = 7 by norm_num, show 3 - 2 = 1 by norm_num, hfib1, hfib3, hfib5, hfib7] at h1
  have hgt20 : ∀ n : ℕ, 20 ≤ n → 1 < repCount [2, 5, 13] n := by
    intro n hn
    have hq := repCount_2_5_ge_mul_ten 2 (n - 20)
    rw [show 10 * 2 + (n - 20) = n by omega] at hq
    have hle : repCount [2, 5] n ≤ repCount ([2, 5] ++ [13]) n :=
      repCount_append_le [2, 5] 13 (by norm_num) n
    simpa using lt_of_lt_of_le (by omega : 1 < repCount [2, 5] n) hle
  have hsmall : ∀ k : ℕ, 12 ≤ k → k < 20 → 1 < repCount [2, 5, 13] k := by
    intro k hk1 hk2
    interval_cases k <;> decide
  have hset : {n : ℕ | repCount [2, 5, 13] n ≤ 1} =
      ↑((Finset.range 12).filter (fun n => repCount [2, 5, 13] n ≤ 1)) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hn
      refine ⟨?_, hn⟩
      by_contra hge
      by_cases h20 : 20 ≤ n
      · exact absurd hn (Nat.not_le_of_lt (hgt20 n h20))
      · exact absurd hn (Nat.not_le_of_lt (hsmall n (by omega) (by omega)))
    · exact fun ⟨_, hn⟩ => hn
  have hsylv : pSylv [2, 5, 13] 1 = 11 := by
    unfold pSylv
    rw [hset, Set.ncard_coe_finset]
    decide
  rw [hsylv] at h1
  norm_num at h1

private lemma repCount_zero_of_pos {A : List ℕ} (hpos : ∀ a ∈ A, 0 < a) : repCount A 0 = 1 := by
  cases A with
  | nil => simp [repCount]
  | cons a as =>
    have ha : 0 < a := hpos a List.mem_cons_self
    simp only [repCount, Nat.ne_of_gt ha, ↓reduceIte, Nat.zero_div, zero_add,
      Finset.range_one, Finset.sum_singleton, mul_zero, Nat.sub_zero]
    exact repCount_zero_of_pos fun x hx => hpos x (List.mem_cons_of_mem a hx)

private lemma repCount_eq_zero_of_lt {A : List ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {n : ℕ} (hn0 : 0 < n) (hn : ∀ a ∈ A, n < a) : repCount A n = 0 := by
  induction A with
  | nil => simp [repCount, Nat.ne_of_gt hn0]
  | cons a as ih =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have hna : n < a := hn a List.mem_cons_self
    simp only [repCount, Nat.ne_of_gt ha, ↓reduceIte, Nat.div_eq_of_lt hna, zero_add,
      Finset.range_one, Finset.sum_singleton, mul_zero, Nat.sub_zero]
    exact ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      (fun x hx => hn x (List.mem_cons_of_mem a hx))

private lemma repCount_eq_zero_of_lt_head {A : List ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hle : ∀ a ∈ A, A.head! ≤ a) {n : ℕ} (hn0 : 0 < n) (hn : n < A.head!) :
    repCount A n = 0 :=
  repCount_eq_zero_of_lt hpos hn0 (fun a ha => lt_of_lt_of_le hn (hle a ha))

private lemma repCount_le_add_head {A : List ℕ} (hne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a) (n : ℕ) :
    repCount A n ≤ repCount A (n + A.head!) := by
  cases A with
  | nil => exact absurd rfl hne
  | cons a as =>
    have ha : 0 < a := hpos a List.mem_cons_self
    simp only [List.head!_cons, repCount, Nat.ne_of_gt ha, ↓reduceIte]
    have hdiv : (n + a) / a + 1 = (n / a + 1) + 1 := by
      rw [Nat.add_div_right _ ha]
    rw [hdiv]
    conv_rhs => rw [Finset.sum_range_succ']
    have htail : (∑ x ∈ Finset.range (n / a + 1), repCount as (n + a - a * (x + 1))) =
        ∑ k ∈ Finset.range (n / a + 1), repCount as (n - a * k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [mul_add, mul_one]
      omega
    rw [htail]
    exact Nat.le_add_right _ _

private lemma repCount_le_add_mul_head {A : List ℕ} (hne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a)
    (n t : ℕ) : repCount A n ≤ repCount A (n + t * A.head!) := by
  induction t with
  | zero => simpa using le_rfl
  | succ t ih =>
    rw [show n + (t + 1) * A.head! = (n + t * A.head!) + A.head! by ring]
    exact le_trans ih (repCount_le_add_head hne hpos _)

theorem prove_claim_1 : claim_1 := by
  intro k p μ A m _ _ hAne hApos hle _ hmA a1
  have ha1 : 0 < a1 := head!_pos hAne hApos
  have ha1_ne : (a1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1
  have hm_ge : ∀ j : Fin a1, ¬ (p = 0 ∧ j.val = 0) → a1 ≤ m j := by
    intro j hj
    have hspec := (hmA j).2
    rw [if_neg hj] at hspec
    obtain ⟨hmj_pos, hmj_rep, _⟩ := hspec
    by_cases hj0 : j.val = 0
    · have hmod := (hmA j).1
      rw [hj0] at hmod
      have hdvd : a1 ∣ m j := Nat.dvd_of_mod_eq_zero hmod
      exact Nat.le_of_dvd hmj_pos hdvd
    · by_contra hlt
      have hmj_lt : m j < a1 := by omega
      have hz := repCount_eq_zero_of_lt_head hApos hle hmj_pos hmj_lt
      rw [hz] at hmj_rep
      omega
  have hm_sub : ∀ j : Fin a1, ¬ (p = 0 ∧ j.val = 0) → repCount A (m j - a1) ≤ p := by
    intro j hj
    have hspec := (hmA j).2
    rw [if_neg hj] at hspec
    exact hspec.2.2 (hm_ge j hj)
  have hm_div : ∀ j : Fin a1, j.val + ((m j - j.val) / a1) * a1 = m j := by
    intro j
    by_cases hpj : p = 0 ∧ j.val = 0
    · have hspec := (hmA j).2
      rw [if_pos hpj] at hspec
      simp [hpj.2, hspec]
    · have hj_le : j.val ≤ m j := le_trans (le_of_lt j.isLt) (hm_ge j hpj)
      have hmod := (hmA j).1
      have hdm := Nat.div_add_mod (m j) a1
      rw [hmod] at hdm
      have hq : (m j - j.val) / a1 = m j / a1 := by
        have hm' : m j = a1 * (m j / a1) + j.val := by omega
        calc (m j - j.val) / a1 = (a1 * (m j / a1) + j.val - j.val) / a1 := by rw [← hm']
          _ = (a1 * (m j / a1)) / a1 := by rw [Nat.add_sub_cancel]
          _ = m j / a1 := Nat.mul_div_right _ ha1
      rw [hq, mul_comm]
      omega
  have hm_class_le : ∀ j : Fin a1, ∀ n : ℕ, n % a1 = j.val → n < m j → repCount A n ≤ p := by
    intro j n hn_mod hn_lt
    by_cases hpj : p = 0 ∧ j.val = 0
    · have hspec := (hmA j).2
      rw [if_pos hpj] at hspec
      omega
    · have hmj_ge := hm_ge j hpj
      have hmj_mod := (hmA j).1
      have hle_sub : n ≤ m j - a1 := by
        have h1 := Nat.div_add_mod n a1
        have h2 := Nat.div_add_mod (m j) a1
        rw [hn_mod] at h1
        rw [hmj_mod] at h2
        have hj_lt := j.isLt
        have hd : n / a1 + 1 ≤ m j / a1 := by
          by_contra hgt
          have hle_q : m j / a1 ≤ n / a1 := by omega
          have := Nat.add_le_add_right (Nat.mul_le_mul_left a1 hle_q) j.val
          omega
        have hm : a1 * (n / a1) + a1 ≤ a1 * (m j / a1) := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left a1 hd
        have hm2 : n + a1 ≤ m j := by omega
        exact Nat.le_sub_of_add_le hm2
      have hdiff : m j - a1 = n + (m j / a1 - 1 - n / a1) * a1 := by
        have h1 := Nat.div_add_mod n a1
        have h2 := Nat.div_add_mod (m j) a1
        rw [hn_mod] at h1
        rw [hmj_mod] at h2
        have hj_lt := j.isLt
        have h1' : 1 ≤ m j / a1 := by
          by_contra h0
          have hz : m j / a1 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
          rw [hz, mul_zero, zero_add] at h2
          omega
        have h2' : n / a1 + 1 ≤ m j / a1 := by
          by_contra hgt
          have hle_q : m j / a1 ≤ n / a1 := by omega
          have := Nat.add_le_add_right (Nat.mul_le_mul_left a1 hle_q) j.val
          omega
        have h1Z : (a1 : ℤ) * (n / a1) + j.val = n := by exact_mod_cast h1
        have h2Z : (a1 : ℤ) * (m j / a1) + j.val = m j := by exact_mod_cast h2
        zify [hmj_ge, h1', show n / a1 ≤ m j / a1 - 1 by omega]
        linear_combination h1Z - h2Z
      have hstep := repCount_le_add_mul_head hAne hApos n (m j / a1 - 1 - n / a1)
      rw [← hdiff] at hstep
      exact le_trans hstep (hm_sub j hpj)
  have hm_class_ge : ∀ j : Fin a1, ¬ (p = 0 ∧ j.val = 0) → ∀ n : ℕ, n % a1 = j.val → m j ≤ n →
      p + 1 ≤ repCount A n := by
    intro j hj n hn_mod hmj_le
    have hspec := (hmA j).2
    rw [if_neg hj] at hspec
    have hmj_mod := (hmA j).1
    have hdiff : n = m j + (n / a1 - m j / a1) * a1 := by
      have h1 := Nat.div_add_mod n a1
      have h2 := Nat.div_add_mod (m j) a1
      rw [hn_mod] at h1
      rw [hmj_mod] at h2
      have hj_lt := j.isLt
      have hdv : m j / a1 ≤ n / a1 := by
        by_contra hgt
        have hlt_q : n / a1 + 1 ≤ m j / a1 := by omega
        have hm : a1 * (n / a1) + a1 ≤ a1 * (m j / a1) := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left a1 hlt_q
        have := Nat.add_le_add_right hm j.val
        omega
      have h1Z : (a1 : ℤ) * (n / a1) + j.val = n := by exact_mod_cast h1
      have h2Z : (a1 : ℤ) * (m j / a1) + j.val = m j := by exact_mod_cast h2
      zify [hdv]
      linear_combination h2Z - h1Z
    have hstep := repCount_le_add_mul_head hAne hApos (m j) (n / a1 - m j / a1)
    rw [← hdiff] at hstep
    exact le_trans hspec.2.1 hstep
  have hfrob : pFrob A p = (((Finset.univ : Finset (Fin a1)).sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩ m : ℕ) : ℤ) - (a1 : ℤ) := by
    let M := (Finset.univ : Finset (Fin a1)).sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩ m
    by_cases hall : p = 0 ∧ a1 = 1
    · have hm0 : m ⟨0, ha1⟩ = 0 := by
        have hspec := (hmA ⟨0, ha1⟩).2
        rw [if_pos ⟨hall.1, rfl⟩] at hspec
        exact hspec
      have hM0 : M = 0 := by
        rw [← hm0]
        exact le_antisymm
          (Finset.sup'_le _ _ fun j _ => by
            have hj0 : j = ⟨0, ha1⟩ := Fin.ext (by omega)
            subst hj0
            exact le_rfl)
          (Finset.le_sup' m (Finset.mem_univ _))
      have hset : {n : ℤ | repCountZ A n ≤ p} = {n : ℤ | n < 0} := by
        ext n
        simp only [Set.mem_setOf_eq, repCountZ]
        by_cases hn : 0 ≤ n
        · simp only [hn, ↓reduceIte]
          have hrep : 1 ≤ repCount A n.toNat := by
            have := repCount_le_add_mul_head hAne hApos 0 n.toNat
            rw [repCount_zero_of_pos hApos,
              show (0 : ℕ) + n.toNat * A.head! = n.toNat by
                change 0 + n.toNat * a1 = n.toNat; rw [hall.2]; ring] at this
            exact this
          simp only [hall.1]
          constructor <;> intro <;> omega
        · simp only [hn, ↓reduceIte]
          constructor <;> intro <;> omega
      have hsSup : sSup {n : ℤ | n < 0} = -1 :=
        IsGreatest.csSup_eq ⟨by simp, fun y hy => by simp only [Set.mem_setOf_eq] at hy; omega⟩
      change pFrob A p = (M : ℤ) - (a1 : ℤ)
      simp [pFrob, hset, hsSup, hM0, hall.2]
    · obtain ⟨j0, _, hj0_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩ m
      have hnot0 : ¬ (p = 0 ∧ j0.val = 0) := by
        intro hpj
        have hspec0 := (hmA j0).2
        rw [if_pos hpj] at hspec0
        have hex : ∃ j1 : Fin a1, ¬ (p = 0 ∧ j1.val = 0) := by
          by_cases hp0 : p = 0
          · have ha1_gt : 1 < a1 := by omega
            exact ⟨⟨1, ha1_gt⟩, fun h => by simp at h⟩
          · exact ⟨⟨0, ha1⟩, fun h => hp0 h.1⟩
        obtain ⟨j1, hj1⟩ := hex
        have hle1 : a1 ≤ m j1 := hm_ge j1 hj1
        have hle_M : m j1 ≤ M := Finset.le_sup' m (Finset.mem_univ j1)
        omega
      have hM_ge : a1 ≤ M := by dsimp [M]; rw [hj0_eq]; exact hm_ge j0 hnot0
      have hg : IsGreatest {n : ℤ | repCountZ A n ≤ p} ((M : ℤ) - (a1 : ℤ)) := by
        refine ⟨?_, ?_⟩
        · simp only [Set.mem_setOf_eq, repCountZ]
          have hnn : 0 ≤ (M : ℤ) - (a1 : ℤ) := by omega
          have htn : ((M : ℤ) - (a1 : ℤ)).toNat = M - a1 := by omega
          simp only [hnn, ↓reduceIte, htn]
          have hsub_le := hm_sub j0 hnot0
          rw [← hj0_eq] at hsub_le
          exact hsub_le
        · intro n hn
          simp only [Set.mem_setOf_eq, repCountZ] at hn
          by_contra hlt
          push_neg at hlt
          have hn_pos : 0 < n := by omega
          have hnn : 0 ≤ n := by omega
          simp only [hnn, ↓reduceIte] at hn
          let k := n.toNat
          let j : Fin a1 := ⟨k % a1, Nat.mod_lt k ha1⟩
          change repCount A k ≤ p at hn
          by_cases hpj : p = 0 ∧ j.val = 0
          · have hk_eq : k = 0 + (k / a1) * a1 := by
              have h1 := Nat.div_add_mod k a1
              have hjv : k % a1 = 0 := hpj.2
              rw [hjv, add_zero] at h1
              rw [zero_add, mul_comm, h1]
            have hstep := repCount_le_add_mul_head hAne hApos 0 (k / a1)
            rw [repCount_zero_of_pos hApos, ← hk_eq] at hstep
            omega
          · have hmj_ge := hm_ge j hpj
            have hmj_le_M : m j ≤ M := Finset.le_sup' m (Finset.mem_univ j)
            have hmj_mod := (hmA j).1
            have hmj_lt : m j < k + a1 := by omega
            have hmj_le_k : m j ≤ k := by
              have h1 := Nat.div_add_mod k a1
              have h2 := Nat.div_add_mod (m j) a1
              rw [hmj_mod] at h2
              have hj_eq : j.val = k % a1 := rfl
              rw [hj_eq] at h2
              have hj_lt := j.isLt
              have hdv : m j / a1 ≤ k / a1 := by
                by_contra hgt
                have hlt_q : k / a1 + 1 ≤ m j / a1 := by omega
                have hm : a1 * (k / a1) + a1 ≤ a1 * (m j / a1) := by
                  simpa [Nat.mul_add] using Nat.mul_le_mul_left a1 hlt_q
                have := Nat.add_le_add_right hm j.val
                omega
              have hm2 := Nat.mul_le_mul_left a1 hdv
              omega
            have hbig := hm_class_ge j hpj k rfl hmj_le_k
            omega
      exact hg.csSup_eq
  let Fset : Finset ℕ :=
    (Finset.univ : Finset (Fin a1)).biUnion fun j =>
      (Finset.range ((m j - j.val) / a1)).image fun t => j.val + t * a1
  have hset_eq : {n : ℕ | repCount A n ≤ p} = ↑Fset := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Fset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      let j : Fin a1 := ⟨n % a1, Nat.mod_lt n ha1⟩
      refine ⟨j, n / a1, ?_, ?_⟩
      · by_cases hpj : p = 0 ∧ j.val = 0
        · have hk_eq : n = 0 + (n / a1) * a1 := by
            have h1 := Nat.div_add_mod n a1
            have hjv : n % a1 = 0 := hpj.2
            rw [hjv, add_zero] at h1
            rw [zero_add, mul_comm, h1]
          have hstep := repCount_le_add_mul_head hAne hApos 0 (n / a1)
          rw [repCount_zero_of_pos hApos, ← hk_eq] at hstep
          omega
        · have hn_lt : n < m j := by
            by_contra hge
            have hbig := hm_class_ge j hpj n rfl (by omega)
            omega
          have hmj_eq := hm_div j
          have h1 := Nat.div_add_mod n a1
          have hj_lt : j.val < a1 := j.isLt
          have hj_eq : n % a1 = j.val := rfl
          rw [hj_eq] at h1
          by_contra hge
          have hle_q : (m j - j.val) / a1 ≤ n / a1 := by omega
          have hm := Nat.mul_le_mul_right a1 hle_q
          rw [mul_comm a1 (n / a1)] at h1
          omega
      · have h1 := Nat.div_add_mod n a1
        rw [mul_comm, add_comm] at h1
        exact h1
    · rintro ⟨j, t, ht, rfl⟩
      have hj_lt : j.val < a1 := j.isLt
      have hmod : (j.val + t * a1) % a1 = j.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
      have hmj_eq := hm_div j
      have hle_t : t + 1 ≤ (m j - j.val) / a1 := ht
      have hm := Nat.mul_le_mul_right a1 hle_t
      rw [Nat.add_one_mul] at hm
      have hlt : j.val + t * a1 < m j := by omega
      exact hm_class_le j (j.val + t * a1) hmod hlt
  have hcard : pSylv A p = ∑ j : Fin a1, (m j - j.val) / a1 := by
    unfold pSylv
    rw [hset_eq, Set.ncard_coe_finset]
    dsimp only [Fset]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun t1 t2 ht => by
        have : t1 * a1 = t2 * a1 := by omega
        exact Nat.eq_of_mul_eq_mul_right ha1 this), Finset.card_range]
    · intro j1 _ j2 _ hj12
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨t1, _, rfl⟩ := hx1
      obtain ⟨t2, _, heq⟩ := hx2
      have h1 : (j1.val + t1 * a1) % a1 = j1.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j1.isLt]
      have h2 : (j2.val + t2 * a1) % a1 = j2.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j2.isLt]
      rw [heq] at h2
      exact hj12 (Fin.ext (h1.symm.trans h2))
  have hsylv : (pSylv A p : ℚ) = (∑ j : Fin a1, (m j : ℚ)) / (a1 : ℚ) - ((a1 : ℚ) - 1) / 2 := by
    rw [hcard]
    have hj_term : ∀ j : Fin a1, (((m j - j.val) / a1 : ℕ) : ℚ) = ((m j : ℚ) - (j.val : ℚ)) / (a1 : ℚ) := by
      intro j
      have hq := hm_div j
      have hle_j : j.val ≤ m j := by
        by_cases hpj : p = 0 ∧ j.val = 0
        · simp [hpj.2]
        · exact le_trans (le_of_lt j.isLt) (hm_ge j hpj)
      have hq_nat : ((m j - j.val) / a1 : ℕ) * a1 = m j - j.val := by omega
      have hq_rat : ((((m j - j.val) / a1 : ℕ) : ℚ)) * (a1 : ℚ) = (m j : ℚ) - (j.val : ℚ) := by
        rw [← Nat.cast_mul, hq_nat, Nat.cast_sub hle_j]
      field_simp [ha1_ne]
      linarith
    push_cast
    simp_rw [hj_term, ← Finset.sum_div, Finset.sum_sub_distrib]
    have hsum_j : ∑ j : Fin a1, (j.val : ℚ) = (a1 : ℚ) * ((a1 : ℚ) - 1) / 2 := by
      have hmul2 : (2 : ℚ) * ∑ j : Fin a1, (j.val : ℚ) = (a1 : ℚ) * ((a1 : ℚ) - 1) := by
        have h2 : ∑ j : Fin a1, j.val * 2 = a1 * (a1 - 1) := by
          have h1 := Finset.sum_range_id_mul_two a1
          rw [← Fin.sum_univ_eq_sum_range (fun x => x) a1] at h1
          simpa [← Finset.sum_mul] using h1
        rw [← Finset.sum_mul] at h2
        have hq : (∑ j : Fin a1, (j.val : ℚ)) * 2 = ((a1 * (a1 - 1) : ℕ) : ℚ) := by
          exact_mod_cast h2
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hq
        linarith
      linarith
    rw [hsum_j]
    field_simp [ha1_ne]
  exact ⟨hfrob, hsylv⟩

private lemma repCount_triple_eq_card {a1 a2 a3 : ℕ} (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (n : ℕ) :
    repCount [a1, a2, a3] n =
      (Finset.univ.filter (fun p : Fin (n / a1 + 1) × Fin (n / a2 + 1) × Fin (n / a3 + 1) =>
        a1 * p.1.val + a2 * p.2.1.val + a3 * p.2.2.val = n)).card := by
  have hfold : repCount [a1, a2, a3] n =
      ∑ k1 ∈ Finset.range (n / a1 + 1),
        ∑ k2 ∈ Finset.range ((n - a1 * k1) / a2 + 1),
          ((Finset.range ((n - a1 * k1 - a2 * k2) / a3 + 1)).filter
            (fun k3 => n - a1 * k1 - a2 * k2 - a3 * k3 = 0)).card := by
    simp only [repCount, Nat.ne_of_gt ha1, Nat.ne_of_gt ha2, Nat.ne_of_gt ha3, ↓reduceIte]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.card_filter]
  rw [hfold]
  simp_rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
      have h1 : a1 * p.1 ≤ n :=
        le_trans (Nat.mul_le_mul_left _ (by omega : p.1 ≤ n / a1)) (Nat.mul_div_le n a1)
      have h2 : a2 * p.2.1 ≤ n - a1 * p.1 :=
        le_trans (Nat.mul_le_mul_left _ (by omega : p.2.1 ≤ (n - a1 * p.1) / a2)) (Nat.mul_div_le _ a2)
      have h3 : a3 * p.2.2 ≤ n - a1 * p.1 - a2 * p.2.1 :=
        le_trans (Nat.mul_le_mul_left _ (by omega : p.2.2 ≤ (n - a1 * p.1 - a2 * p.2.1) / a3)) (Nat.mul_div_le _ a3)
      exact ⟨⟨p.1, hp.1⟩,
        ⟨p.2.1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha2).mpr (by rw [mul_comm]; omega))⟩,
        ⟨p.2.2, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha3).mpr (by rw [mul_comm]; omega))⟩⟩) ?_ ?_ ?_
  · rintro ⟨k1, ⟨k2, k3⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
    obtain ⟨hk1, hk2, hk3, hzero⟩ := hp
    have h1 : a1 * k1 ≤ n := by
      have : k1 ≤ n / a1 := by omega
      exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le n a1)
    have h2 : a2 * k2 ≤ n - a1 * k1 := by
      have : k2 ≤ (n - a1 * k1) / a2 := by omega
      exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ a2)
    have h3 : a3 * k3 ≤ n - a1 * k1 - a2 * k2 := by
      have : k3 ≤ (n - a1 * k1 - a2 * k2) / a3 := by omega
      exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ a3)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · rintro ⟨k1, ⟨k2, k3⟩⟩ hp1 ⟨k1', ⟨k2', k3'⟩⟩ hp2 heq
    dsimp only at heq
    have h1 : k1 = k1' := congrArg (fun x : Fin _ × Fin _ × Fin _ => x.1.val) heq
    have h2 : k2 = k2' := congrArg (fun x : Fin _ × Fin _ × Fin _ => x.2.1.val) heq
    have h3 : k3 = k3' := congrArg (fun x : Fin _ × Fin _ × Fin _ => x.2.2.val) heq
    subst h1; subst h2; subst h3; rfl
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : k1 ≤ n / a1 := by omega
    have h2 : k2 < (n - a1 * k1) / a2 + 1 := by
      have : a2 * k2 ≤ n - a1 * k1 := by omega
      have : k2 ≤ (n - a1 * k1) / a2 := (Nat.le_div_iff_mul_le ha2).mpr (by rw [mul_comm]; exact this)
      omega
    have h3 : k3 < (n - a1 * k1 - a2 * k2) / a3 + 1 := by
      have : a3 * k3 ≤ n - a1 * k1 - a2 * k2 := by omega
      have : k3 ≤ (n - a1 * k1 - a2 * k2) / a3 := (Nat.le_div_iff_mul_le ha3).mpr (by rw [mul_comm]; exact this)
      omega
    refine ⟨⟨k1, ⟨k2, k3⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      exact ⟨hk1, h2, h3, by omega⟩
    · ext <;> rfl

private lemma fib_gcd_two_step (i : ℕ) : Nat.gcd (Nat.fib i) (Nat.fib (i + 2)) = 1 := by
  have h1 : ∀ n : ℕ, Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) = 1 := by
    intro n
    induction n with
    | zero => simp [Nat.fib_zero, Nat.fib_one]
    | succ n ih =>
      rw [Nat.fib_add_two, Nat.gcd_add_self_right, Nat.gcd_comm, ih]
  rw [Nat.fib_add_two, add_comm (Nat.fib i), Nat.gcd_add_self_right]
  exact h1 i

private lemma luc_add_two (n : ℕ) : luc (n + 2) = luc (n + 1) + luc n := rfl

private lemma luc_gcd_two_step (i : ℕ) : Nat.gcd (luc i) (luc (i + 2)) = 1 := by
  have h1 : ∀ n : ℕ, Nat.gcd (luc n) (luc (n + 1)) = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [luc_add_two, add_comm (luc (n + 1)), Nat.gcd_add_self_right, Nat.gcd_comm, ih]
  rw [luc_add_two, Nat.gcd_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
  exact h1 i

private lemma fib_shift_id (i k : ℕ) (hk : 2 ≤ k) :
    (Nat.fib (i + k) : ℤ) = (Nat.fib (i + 2) : ℤ) * Nat.fib k - (Nat.fib i : ℤ) * Nat.fib (k - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · simp [Nat.fib_two, Nat.fib_zero]
    · have h1 : Nat.fib (i + 3) = Nat.fib (i + 1) + Nat.fib (i + 2) := Nat.fib_add_two
      have h2 : Nat.fib (i + 2) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
      have h3 : Nat.fib 3 = 2 := by decide
      have h4 : Nat.fib 1 = 1 := by decide
      rw [h3, h4]
      omega
    · have hk2 : k = (k - 2) + 2 := by omega
      have ih1 := ih (k - 1) (by omega) (by omega)
      have ih2 := ih (k - 2) (by omega) (by omega)
      have hfib_k : Nat.fib k = Nat.fib (k - 1) + Nat.fib (k - 2) := by
        conv_lhs => rw [hk2, Nat.fib_add_two]
        rw [show k - 2 + 1 = k - 1 by omega, add_comm]
      have hfib_k2 : Nat.fib (k - 2) = Nat.fib (k - 3) + Nat.fib (k - 4) := by
        conv_lhs => rw [show k - 2 = (k - 4) + 2 by omega, Nat.fib_add_two]
        rw [show k - 4 + 1 = k - 3 by omega, add_comm]
      have hfib_ik : Nat.fib (i + k) = Nat.fib (i + (k - 1)) + Nat.fib (i + (k - 2)) := by
        conv_lhs => rw [show i + k = (i + (k - 2)) + 2 by omega, Nat.fib_add_two]
        rw [show i + (k - 2) + 1 = i + (k - 1) by omega, add_comm]
      rw [show k - 1 - 2 = k - 3 by omega] at ih1
      rw [show k - 2 - 2 = k - 4 by omega] at ih2
      have hz1 : (Nat.fib (i + k) : ℤ) = Nat.fib (i + (k - 1)) + Nat.fib (i + (k - 2)) := by
        exact_mod_cast hfib_ik
      have hz2 : (Nat.fib k : ℤ) = Nat.fib (k - 1) + Nat.fib (k - 2) := by
        exact_mod_cast hfib_k
      have hz3 : (Nat.fib (k - 2) : ℤ) = Nat.fib (k - 3) + Nat.fib (k - 4) := by
        exact_mod_cast hfib_k2
      rw [hz1, ih1, ih2, hz2, hz3]
      ring

private lemma luc_shift_id (i k : ℕ) (hk : 2 ≤ k) :
    (luc (i + k) : ℤ) = (luc (i + 2) : ℤ) * Nat.fib k - (luc i : ℤ) * Nat.fib (k - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · simp [Nat.fib_two, Nat.fib_zero]
    · have h1 : luc (i + 3) = luc (i + 2) + luc (i + 1) := rfl
      have h2 : luc (i + 2) = luc (i + 1) + luc i := rfl
      have h3 : Nat.fib 3 = 2 := by decide
      have h4 : Nat.fib 1 = 1 := by decide
      rw [h3, h4]
      omega
    · have hk2 : k = (k - 2) + 2 := by omega
      have ih1 := ih (k - 1) (by omega) (by omega)
      have ih2 := ih (k - 2) (by omega) (by omega)
      have hfib_k : Nat.fib k = Nat.fib (k - 1) + Nat.fib (k - 2) := by
        conv_lhs => rw [hk2, Nat.fib_add_two]
        rw [show k - 2 + 1 = k - 1 by omega, add_comm]
      have hfib_k2 : Nat.fib (k - 2) = Nat.fib (k - 3) + Nat.fib (k - 4) := by
        conv_lhs => rw [show k - 2 = (k - 4) + 2 by omega, Nat.fib_add_two]
        rw [show k - 4 + 1 = k - 3 by omega, add_comm]
      have hluc_ik' : luc (i + k) = luc (i + (k - 1)) + luc (i + (k - 2)) := by
        have h' : i + k = (i + (k - 2)) + 2 := by omega
        rw [h']
        have h1 : i + (k - 2) + 1 = i + (k - 1) := by omega
        rw [luc_add_two, h1]
      rw [show k - 1 - 2 = k - 3 by omega] at ih1
      rw [show k - 2 - 2 = k - 4 by omega] at ih2
      have hz1 : (luc (i + k) : ℤ) = luc (i + (k - 1)) + luc (i + (k - 2)) := by
        exact_mod_cast hluc_ik'
      have hz2 : (Nat.fib k : ℤ) = Nat.fib (k - 1) + Nat.fib (k - 2) := by
        exact_mod_cast hfib_k
      have hz3 : (Nat.fib (k - 2) : ℤ) = Nat.fib (k - 3) + Nat.fib (k - 4) := by
        exact_mod_cast hfib_k2
      rw [hz1, ih1, ih2, hz2, hz3]
      ring

private lemma fib_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · decide
    · decide
    · have h2 := Nat.fib_add_two (n := n - 2)
      rw [show n - 2 + 2 = n by omega] at h2
      have hpos := ih (n - 2 + 1) (by omega) (by omega)
      omega

private lemma luc_pos (n : ℕ) : 0 < luc n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · decide
    · decide
    · have h2 := luc_add_two (n - 2)
      rw [show n - 2 + 2 = n by omega] at h2
      have hpos := ih (n - 2) (by omega)
      omega

private lemma fib_mono_step (n : ℕ) : Nat.fib n ≤ Nat.fib (n + 1) := by
  cases n with
  | zero => simp [Nat.fib_zero, Nat.fib_one]
  | succ n => rw [Nat.fib_add_two]; omega

private lemma fib_mono {a b : ℕ} (h : a ≤ b) : Nat.fib a ≤ Nat.fib b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (fib_mono_step _)

private lemma luc_mono {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : luc a ≤ luc b := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := le_trans ha hm
    have hm_step : luc m ≤ luc (m + 1) := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, luc_add_two]
      have : m - 1 + 1 = m := by omega
      rw [this]
      omega
    exact le_trans ih hm_step

private lemma fib_two_mul_lt (i : ℕ) (hi : 3 ≤ i) : 2 * Nat.fib i < Nat.fib (i + 2) := by
  have h1 : Nat.fib (i + 2) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
  have h2 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
    have : i + 1 = (i - 1) + 2 := by omega
    rw [this, Nat.fib_add_two, show i - 1 + 1 = i by omega, add_comm]
  have hpos := fib_pos_of_pos (n := i - 1) (by omega)
  omega

private lemma luc_two_mul_lt (i : ℕ) (hi : 3 ≤ i) : 2 * luc i < luc (i + 2) := by
  have h1 : luc (i + 2) = luc (i + 1) + luc i := luc_add_two i
  have h2 : luc (i + 1) = luc i + luc (i - 1) := by
    have : i + 1 = (i - 1) + 2 := by omega
    rw [this, luc_add_two, show i - 1 + 1 = i by omega]
  have hpos := luc_pos (i - 1)
  omega

private lemma fib_shift_gt (i k : ℕ) (hi : 3 ≤ i) (hk : 3 ≤ k) :
    Nat.fib i * Nat.fib (k - 2) < Nat.fib (i + k) := by
  have hk2 : 2 ≤ k := by omega
  have hsh := fib_shift_id i k hk2
  have h2 := fib_two_mul_lt i hi
  have hfk : Nat.fib (k - 2) < Nat.fib k := by
    have : k = (k - 2) + 2 := by omega
    conv_rhs => rw [this, Nat.fib_add_two]
    have hpos := fib_pos_of_pos (n := k - 2 + 1) (by omega)
    omega
  have hposk : 0 < Nat.fib k := fib_pos_of_pos (by omega)
  nlinarith

private lemma luc_shift_gt (i k : ℕ) (hi : 3 ≤ i) (hk : 3 ≤ k) :
    luc i * Nat.fib (k - 2) < luc (i + k) := by
  have hk2 : 2 ≤ k := by omega
  have hsh := luc_shift_id i k hk2
  have h2 := luc_two_mul_lt i hi
  have hfk : Nat.fib (k - 2) < Nat.fib k := by
    have : k = (k - 2) + 2 := by omega
    conv_rhs => rw [this, Nat.fib_add_two]
    have hpos := fib_pos_of_pos (n := k - 2 + 1) (by omega)
    omega
  have hposk : 0 < Nat.fib k := fib_pos_of_pos (by omega)
  nlinarith

private lemma apery_triple_invA2 {a1 a2 : ℕ} (ha1 : 0 < a1) (hgcd : Nat.gcd a1 a2 = 1) :
    let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
    ∀ j : ℕ, j < a1 → (j * invA2 * a2) % a1 = j := by
  dsimp only
  have ha1Z : (0 : ℤ) < a1 := by exact_mod_cast ha1
  have hu_nn : 0 ≤ Nat.gcdA a2 a1 % (a1 : ℤ) := Int.emod_nonneg _ (ne_of_gt ha1Z)
  have hgab := Nat.gcd_eq_gcd_ab a2 a1
  rw [Nat.gcd_comm, hgcd] at hgab
  have hcongr : ((a2 : ℤ) * (Nat.gcdA a2 a1 % (a1 : ℤ))) % (a1 : ℤ) = (1 : ℤ) % (a1 : ℤ) := by
    have h1 : ((a2 : ℤ) * Nat.gcdA a2 a1 + (a1 : ℤ) * Nat.gcdB a2 a1) % (a1 : ℤ) = (1 : ℤ) % (a1 : ℤ) := by
      push_cast at hgab
      rw [← hgab]
    rw [Int.add_mul_emod_self_left] at h1
    rw [← h1, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod]
  intro j hj
  have hZ : (((j * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat * a2) % a1 : ℕ) : ℤ) = (j : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hu_nn]
    calc ((j : ℤ) * (Nat.gcdA a2 a1 % (a1 : ℤ)) * (a2 : ℤ)) % (a1 : ℤ)
        = ((j : ℤ) * ((a2 : ℤ) * (Nat.gcdA a2 a1 % (a1 : ℤ)))) % (a1 : ℤ) := by ring_nf
      _ = ((j : ℤ) * (((a2 : ℤ) * (Nat.gcdA a2 a1 % (a1 : ℤ))) % (a1 : ℤ))) % (a1 : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = ((j : ℤ) * ((1 : ℤ) % (a1 : ℤ))) % (a1 : ℤ) := by rw [hcongr]
      _ = ((j : ℤ) * 1) % (a1 : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = (j : ℤ) % (a1 : ℤ) := by ring_nf
      _ = (j : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)
  exact_mod_cast hZ

private def aperyYZ (a1 Fk p u : ℕ) : ℕ × ℕ :=
  let r := (a1 - 1) / Fk
  let l := (a1 - 1) % Fk
  let h := u / Fk
  let x := u % Fk
  if h < r - p then (p * Fk + x, h)
  else
    let q := h - (r - p)
    if x ≤ l then ((p - q) * Fk + x, r - p + 2 * q)
    else ((p - 1 - q) * Fk + x, r - p + 1 + 2 * q)

private def aperyM (a1 a2 a3 Fk p : ℕ) (j : Fin a1) : ℕ :=
  let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
  let u := (j.val * invA2 + (a1 - (p * Fk) % a1)) % a1
  let yz := aperyYZ a1 Fk p u
  yz.1 * a2 + yz.2 * a3

private lemma aperyYZ_sum_eq {a1 Fk p u : ℕ} (ha1 : 0 < a1) (hFk : 0 < Fk)
    (hp : p ≤ (a1 - 1) / Fk) (hu : u < a1) :
    (aperyYZ a1 Fk p u).1 + (aperyYZ a1 Fk p u).2 * Fk = u + p * Fk := by
  unfold aperyYZ
  dsimp only
  let r := (a1 - 1) / Fk
  let l := (a1 - 1) % Fk
  let h := u / Fk
  let x := u % Fk
  have hu_dm : h * Fk + x = u := by
    have := Nat.div_add_mod u Fk
    dsimp [h, x]; nlinarith
  have hx_lt : x < Fk := Nat.mod_lt u hFk
  have hle_r : h ≤ r := Nat.div_le_div_right (by omega)
  split_ifs with hlt hxl
  · dsimp only [h, x] at hu_dm ⊢
    linarith only [hu_dm]
  · have hqp : h - (r - p) ≤ p := by omega
    have hrp : r - p ≤ h := by omega
    dsimp only [h, x, r] at *
    zify [hp, hle_r, hqp, hrp]
    linarith [show (h : ℤ) * Fk + x = u by exact_mod_cast hu_dm]
  · have hlt_r : h < r := by
      by_contra hge
      have heq : h = r := by omega
      have ha_dm := Nat.div_add_mod (a1 - 1) Fk
      have : h * Fk + l = a1 - 1 := by
        rw [mul_comm] at ha_dm
        change r * Fk + l = a1 - 1 at ha_dm
        rw [← heq] at ha_dm
        exact ha_dm
      omega
    have hqp : h - (r - p) ≤ p - 1 := by omega
    have hrp : r - p ≤ h := by omega
    have hp1 : 1 ≤ p := by omega
    dsimp only [h, x, r] at *
    zify [hp, hp1, hle_r, hqp, hrp]
    linarith [show (h : ℤ) * Fk + x = u by exact_mod_cast hu_dm]

private lemma aperyYZ_Y_lt {a1 Fk p u : ℕ} (ha1 : 0 < a1) (hFk : 0 < Fk)
    (hp : p ≤ (a1 - 1) / Fk) (hu : u < a1) :
    (aperyYZ a1 Fk p u).1 < a1 := by
  unfold aperyYZ
  dsimp only
  let r := (a1 - 1) / Fk
  let l := (a1 - 1) % Fk
  let h := u / Fk
  let x := u % Fk
  have hx_lt : x < Fk := Nat.mod_lt u hFk
  have hle_r : h ≤ r := Nat.div_le_div_right (by omega)
  have ha_dm : r * Fk + l = a1 - 1 := by
    have := Nat.div_add_mod (a1 - 1) Fk
    dsimp [r, l]; nlinarith
  split_ifs with hlt hxl
  · have hr1 : p + 1 ≤ r := by
      dsimp only [r] at hlt ⊢
      exact Nat.succ_le_of_lt (Nat.lt_of_sub_pos (lt_of_le_of_lt (Nat.zero_le _) hlt))
    have hmul : (p + 1) * Fk ≤ r * Fk := Nat.mul_le_mul_right Fk hr1
    rw [Nat.add_one_mul] at hmul
    dsimp only [x] at hx_lt ⊢
    omega
  · have hval : p - (u / Fk - ((a1 - 1) / Fk - p)) = r - h := by
      dsimp only [r, h] at *
      omega
    dsimp only
    rw [hval]
    by_cases hh0 : h = 0
    · have hrp : r = p := by
        dsimp only [r, h] at *
        omega
      dsimp only [h] at hh0 ⊢
      rw [hh0, Nat.sub_zero, hrp]
      dsimp only [r, l, x] at ha_dm hxl hrp ⊢
      rw [← hrp]
      omega
    · have hr_lt : r - h + 1 ≤ r := by dsimp only [r, h] at *; omega
      have hmul : (r - h + 1) * Fk ≤ r * Fk := Nat.mul_le_mul_right Fk hr_lt
      rw [Nat.add_one_mul] at hmul
      dsimp only [x] at hx_lt ⊢
      omega
  · have hle : u / Fk ≤ r := Nat.div_le_div_right (by omega)
    have hne : u / Fk ≠ r := by
      intro heq
      have hu_dm := Nat.div_add_mod u Fk
      have hx_le : x ≤ l := by
        have : r * Fk + x = u := by
          rw [← show u / Fk = r from heq, mul_comm]
          exact hu_dm
        omega
      exact hxl hx_le
    have h1p : 1 ≤ p := by dsimp only [r] at *; omega
    have hval : p - 1 - (u / Fk - ((a1 - 1) / Fk - p)) = r - 1 - h := by
      dsimp only [r, h] at *
      omega
    dsimp only
    rw [hval]
    have hlt_r : (r - 1 - h) + 1 ≤ r := by dsimp only [r, h] at *; omega
    have hmul : ((r - 1 - h) + 1) * Fk ≤ r * Fk := Nat.mul_le_mul_right Fk hlt_r
    rw [Nat.add_one_mul] at hmul
    dsimp only [x] at hx_lt ⊢
    omega

private lemma triple_fin_ext {A B C : ℕ} {x y : Fin A × Fin B × Fin C}
    (h1 : x.1.val = y.1.val) (h2 : x.2.1.val = y.2.1.val) (h3 : x.2.2.val = y.2.2.val) : x = y :=
  Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

private lemma aperyYZ_Z_le {a1 Fk p u : ℕ} (ha1 : 0 < a1) (hFk : 0 < Fk)
    (hp : p ≤ (a1 - 1) / Fk) (hu : u < a1) :
    (aperyYZ a1 Fk p u).2 ≤ (a1 - 1) / Fk + p := by
  unfold aperyYZ
  dsimp only
  have hle_r : u / Fk ≤ (a1 - 1) / Fk := Nat.div_le_div_right (by omega)
  split_ifs with hlt hxl
  · omega
  · omega
  · have hne : u / Fk ≠ (a1 - 1) / Fk := by
      intro heq
      have ha_dm := Nat.div_add_mod (a1 - 1) Fk
      have hu_dm := Nat.div_add_mod u Fk
      rw [heq] at hu_dm
      have : u % Fk ≤ (a1 - 1) % Fk := by omega
      exact hxl this
    omega

private lemma apery_triple_isAperySet {a1 a2 a3 Fk Fk2 p : ℕ}
    (ha1 : 0 < a1) (ha2 : a1 ≤ a2) (ha2_2 : 2 * a1 < a2) (hFk : 0 < Fk) (hFk2 : 0 < Fk2)
    (hFk_gt : Fk2 < Fk) (ha3_gt : a1 * Fk2 < a3) (hgcd : Nat.gcd a1 a2 = 1)
    (hshift : (a3 : ℤ) = (a2 : ℤ) * Fk - (a1 : ℤ) * Fk2) (hp : p ≤ (a1 - 1) / Fk) :
    IsAperySet [a1, a2, a3] p (aperyM a1 a2 a3 Fk p) := by
  have ha3_pos : 0 < a3 := by nlinarith
  have ha2_pos : 0 < a2 := by omega
  let r := (a1 - 1) / Fk
  let l := (a1 - 1) % Fk
  have ha_dm : r * Fk + l = a1 - 1 := by
    have := Nat.div_add_mod (a1 - 1) Fk
    dsimp [r, l]; nlinarith
  intro j
  let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
  let u := (j.val * invA2 + (a1 - (p * Fk) % a1)) % a1
  have hu_lt : u < a1 := Nat.mod_lt _ ha1
  let Yu := (aperyYZ a1 Fk p u).1
  let Zu := (aperyYZ a1 Fk p u).2
  have hYZ_sum : Yu + Zu * Fk = u + p * Fk := aperyYZ_sum_eq ha1 hFk hp hu_lt
  have hY_lt : Yu < a1 := aperyYZ_Y_lt ha1 hFk hp hu_lt
  have hZ_le : Zu ≤ r + p := aperyYZ_Z_le ha1 hFk hp hu_lt
  have hm_eq : aperyM a1 a2 a3 Fk p j = Yu * a2 + Zu * a3 := rfl
  have hm_mod : aperyM a1 a2 a3 Fk p j % a1 = j.val := by
    have hmod_u : ((u + p * Fk) * a2) % a1 = j.val := by
      have h1 : (((u + p * Fk : ℕ) : ℤ) * a2) % (a1 : ℤ) = (j.val : ℤ) := by
        have hu_congr : (u : ℤ) % (a1 : ℤ) = ((j.val : ℤ) * invA2 - ((p * Fk : ℕ) : ℤ)) % (a1 : ℤ) := by
          dsimp [u]
          have hsub_lt : (p * Fk) % a1 < a1 := Nat.mod_lt _ ha1
          have h1' : (((j.val * invA2 + (a1 - (p * Fk) % a1) : ℕ) : ℤ)) % (a1 : ℤ) =
              ((j.val : ℤ) * invA2 - (((p * Fk) % a1 : ℕ) : ℤ) + a1) % (a1 : ℤ) := by
            push_cast [Nat.cast_sub (le_of_lt hsub_lt)]
            ring_nf
          push_cast
          rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
          have hrem : (((p * Fk) % a1 : ℕ) : ℤ) % (a1 : ℤ) = ((p * Fk : ℕ) : ℤ) % (a1 : ℤ) := by
            push_cast
            exact Int.emod_emod_of_dvd _ (dvd_refl _)
          have hadd_a1 : ((j.val : ℤ) * invA2 + (a1 : ℤ) - ((p * Fk) % a1 : ℕ)) % (a1 : ℤ) =
              ((j.val : ℤ) * invA2 - ((p * Fk) % a1 : ℕ)) % (a1 : ℤ) := by
            rw [show (j.val : ℤ) * invA2 + (a1 : ℤ) - ((p * Fk) % a1 : ℕ) =
                ((j.val : ℤ) * invA2 - ((p * Fk) % a1 : ℕ)) + (a1 : ℤ) * 1 by ring]
            exact Int.add_mul_emod_self_left _ _ _
          rw [Nat.cast_sub (le_of_lt hsub_lt)]
          calc ((j.val : ℤ) * invA2 + ((a1 : ℤ) - (((p * Fk) % a1 : ℕ) : ℤ))) % (a1 : ℤ)
              = ((j.val : ℤ) * invA2 + (a1 : ℤ) - (((p * Fk) % a1 : ℕ) : ℤ)) % (a1 : ℤ) := by ring_nf
            _ = ((j.val : ℤ) * invA2 - (((p * Fk) % a1 : ℕ) : ℤ)) % (a1 : ℤ) := hadd_a1
            _ = (((j.val : ℤ) * invA2 % (a1 : ℤ)) - ((((p * Fk) % a1 : ℕ) : ℤ) % (a1 : ℤ))) % (a1 : ℤ) := Int.sub_emod _ _ _
            _ = (((j.val : ℤ) * invA2 % (a1 : ℤ)) - (((p * Fk : ℕ) : ℤ) % (a1 : ℤ))) % (a1 : ℤ) := by rw [hrem]
            _ = _ := (Int.sub_emod _ _ _).symm
        calc (((u + p * Fk : ℕ) : ℤ) * a2) % (a1 : ℤ)
            = (((((u : ℤ) % a1 + (p * Fk : ℕ)) % a1)) * a2) % a1 := by
              push_cast
              simp only [Int.mul_emod, Int.add_emod, Int.emod_emod]
          _ = (((((j.val : ℤ) * invA2 - (p * Fk : ℕ)) % a1 + (p * Fk : ℕ)) % a1) * a2) % a1 := by
              rw [hu_congr]
          _ = (((j.val : ℤ) * invA2) * a2) % a1 := by
              rw [Int.emod_add_emod, sub_add_cancel]
              simp only [Int.mul_emod, Int.emod_emod]
          _ = (j.val : ℤ) := by
              exact_mod_cast apery_triple_invA2 ha1 hgcd j.val j.isLt
      exact_mod_cast h1
    have hZ_congr : ((Yu * a2 + Zu * a3 : ℕ) : ℤ) % (a1 : ℤ) = (j.val : ℤ) := by
      calc ((Yu * a2 + Zu * a3 : ℕ) : ℤ) % (a1 : ℤ)
          = ((Yu : ℤ) * a2 + (Zu : ℤ) * ((a2 : ℤ) * Fk - (a1 : ℤ) * Fk2)) % (a1 : ℤ) := by
            push_cast; rw [hshift]
        _ = ((((Yu + Zu * Fk : ℕ) : ℤ) * a2) + (a1 : ℤ) * (-(Zu : ℤ) * Fk2)) % (a1 : ℤ) := by
            push_cast; ring_nf
        _ = (((Yu + Zu * Fk : ℕ) : ℤ) * a2) % (a1 : ℤ) := Int.add_mul_emod_self_left _ _ _
        _ = (((u + p * Fk : ℕ) : ℤ) * a2) % (a1 : ℤ) := by rw [hYZ_sum]
        _ = (j.val : ℤ) := by exact_mod_cast hmod_u
    rw [hm_eq]
    exact_mod_cast hZ_congr
  refine ⟨hm_mod, ?_⟩
  split_ifs with hpj
  · have hp0 : p = 0 := hpj.1
    have hj0 : j.val = 0 := hpj.2
    have hu0 : u = 0 := by simp [u, hp0, hj0]
    rw [hm_eq]
    simp [Yu, Zu, hu0, hp0, aperyYZ]
    split_ifs <;> simp <;> omega
  · have hu_pos_or_p : 0 < u + p * Fk := by
      by_contra h0
      have hu0 : u = 0 := by omega
      have hp0 : p = 0 := by
        have : p * Fk = 0 := by omega
        exact (mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt hFk)
      have hj0 : j.val = 0 := by
        have h' : ((u + p * Fk) * a2) % a1 = j.val := by
          have := hm_mod
          rw [hm_eq] at this
          calc ((u + p * Fk) * a2) % a1 = ((Yu + Zu * Fk) * a2) % a1 := by rw [hYZ_sum]
            _ = _ := by
              have hZ : (((Yu + Zu * Fk : ℕ) : ℤ) * a2) % a1 = ((Yu * a2 + Zu * a3 : ℕ) : ℤ) % a1 := by
                push_cast; rw [hshift]
                rw [show (Yu : ℤ) * a2 + (Zu : ℤ) * (a2 * Fk - a1 * Fk2) =
                    ((Yu : ℤ) + Zu * Fk) * a2 + a1 * (-(Zu : ℤ) * Fk2) by ring]
                rw [Int.add_mul_emod_self_left]
              exact_mod_cast hZ.trans (congrArg Nat.cast this)
        simp [hu0, hp0] at h'
        exact h'.symm
      exact hpj ⟨hp0, hj0⟩
    have hm_pos : 0 < aperyM a1 a2 a3 Fk p j := by
      rw [hm_eq]
      nlinarith
    -- Characterize representations of m = Yu * a2 + Zu * a3
    have hrep_char : ∀ (N X Y Z : ℕ), N = Yu * a2 + Zu * a3 →
        a1 * X + a2 * Y + a3 * Z = N →
        ((Y + Z * Fk = Yu + Zu * Fk ∧ ∃ c ≤ Yu / Fk, Z = Zu + c ∧ Y = Yu - c * Fk ∧ X = c * Fk2) ∨
         (a1 ≤ Yu + Zu * Fk ∧ Y + Z * Fk = Yu + Zu * Fk - a1 ∧
           Z ≤ (Yu + Zu * Fk - a1) / Fk ∧ Y = Yu + Zu * Fk - a1 - Z * Fk ∧
           (X : ℤ) = (a2 : ℤ) + ((Z : ℤ) - Zu) * Fk2 ∧ 1 ≤ X)) := by
      intro N X Y Z hN heq
      rw [hN] at heq
      have hZ_eq : ((Y + Z * Fk : ℤ) - (Yu + Zu * Fk)) * a2 = (((Z : ℤ) - Zu) * Fk2 - X) * a1 := by
        have := congrArg (Nat.cast (R := ℤ)) heq
        push_cast at this
        rw [hshift] at this
        linarith
      have hdvd : (a1 : ℤ) ∣ ((Y + Z * Fk : ℤ) - (Yu + Zu * Fk)) := by
        have hcop : IsCoprime (a1 : ℤ) (a2 : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          simpa using hgcd
        exact hcop.dvd_of_dvd_mul_right ⟨((Z : ℤ) - Zu) * Fk2 - X, by rw [mul_comm (a1 : ℤ)]; exact hZ_eq⟩
      obtain ⟨M, hM⟩ := hdvd
      have hYZ_M : (Y + Z * Fk : ℤ) = (Yu + Zu * Fk : ℤ) + M * a1 := by linarith
      have hX_M : (X : ℤ) = ((Z : ℤ) - Zu) * Fk2 - M * a2 := by
        have h1 : (M * a1) * a2 = (((Z : ℤ) - Zu) * Fk2 - X) * a1 := by
          rw [mul_comm M (a1 : ℤ), ← hM]; exact hZ_eq
        have ha1Z : (a1 : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1
        have h2 : M * a2 = ((Z : ℤ) - Zu) * Fk2 - X := mul_right_cancel₀ ha1Z (by linarith)
        linarith
      have hM_le : M ≤ 0 := by
        by_contra hM_pos
        have hM1 : 1 ≤ M := by omega
        have hZFk : ((Z : ℤ) - Zu) * Fk ≤ Yu + M * a1 := by
          linarith only [hYZ_M, show (0 : ℤ) ≤ Y by positivity]
        have h1_XM : M * (a2 : ℤ) ≤ ((Z : ℤ) - Zu) * Fk2 := by
          linarith only [hX_M, show (0 : ℤ) ≤ X by positivity]
        have hXM : M * (Fk * a2 : ℤ) ≤ ((Z : ℤ) - Zu) * Fk * Fk2 := by
          nlinarith only [h1_XM, show (0 : ℤ) ≤ Fk by positivity]
        have hFa : (Fk : ℤ) * a2 = (a3 : ℤ) + (a1 : ℤ) * Fk2 := by linarith [hshift]
        have h2_XM : ((Z : ℤ) - Zu) * Fk * Fk2 ≤ (Yu + M * a1) * Fk2 :=
          mul_le_mul_of_nonneg_right hZFk (by positivity)
        have hbad : M * (a3 : ℤ) ≤ (Yu : ℤ) * Fk2 := by
          have hd1 : M * (Fk * a2 : ℤ) = M * a3 + M * a1 * Fk2 := by rw [hFa]; ring
          have hd2 : ((Yu : ℤ) + M * a1) * Fk2 = (Yu : ℤ) * Fk2 + M * a1 * Fk2 := by ring
          linarith only [hXM, h2_XM, hd1, hd2]
        have ha3Z : (a1 : ℤ) * Fk2 < (a3 : ℤ) := by exact_mod_cast ha3_gt
        have hY_Z : (Yu : ℤ) < a1 := by exact_mod_cast hY_lt
        have hMa : (a3 : ℤ) ≤ M * a3 := le_mul_of_one_le_left (by positivity) hM1
        have hYF : (Yu : ℤ) * Fk2 < (a1 : ℤ) * Fk2 :=
          mul_lt_mul_of_pos_right hY_Z (by exact_mod_cast hFk2)
        linarith only [hbad, hMa, hYF, ha3Z]
      have hM_ge : -1 ≤ M := by
        by_contra hM_lt
        have hM2 : M ≤ -2 := by omega
        have hMa : M * (a1 : ℤ) ≤ -2 * a1 := by
          nlinarith only [hM2, show (0 : ℤ) ≤ a1 by positivity]
        have hbound : (Yu : ℤ) + Zu * Fk ≤ 2 * a1 - 2 := by
          have : p * Fk ≤ a1 - 1 := by
            have := Nat.mul_le_mul_right Fk hp
            exact le_trans this (Nat.div_mul_le_self (a1 - 1) Fk)
          have h1 : Yu + Zu * Fk = u + p * Fk := hYZ_sum
          zify [show 1 ≤ a1 by omega] at h1 hu_lt this ⊢
          linarith only [h1, hu_lt, this]
        linarith only [hYZ_M, hMa, hbound, show (0 : ℤ) ≤ Y by positivity, show (0 : ℤ) ≤ Z * Fk by positivity]
      rcases (by omega : M = 0 ∨ M = -1) with rfl | rfl
      · left
        have h1 : Y + Z * Fk = Yu + Zu * Fk := by
          exact_mod_cast (by linarith only [hYZ_M] : (Y : ℤ) + Z * Fk = Yu + Zu * Fk)
        have hX0 : (X : ℤ) = ((Z : ℤ) - Zu) * Fk2 := by simpa using hX_M
        have hZu_le : Zu ≤ Z := by
          by_contra hlt
          have : (Z : ℤ) - Zu ≤ -1 := by omega
          have : ((Z : ℤ) - Zu) * Fk2 ≤ -1 := by nlinarith only [this, show (1 : ℤ) ≤ Fk2 by exact_mod_cast hFk2]
          omega
        have hZ_mul : (Z - Zu) * Fk ≤ Yu := by
          have : ((Z : ℤ) - Zu) * Fk ≤ Yu := by linarith only [h1]
          exact_mod_cast (by zify [hZu_le]; exact this : (((Z - Zu) * Fk : ℕ) : ℤ) ≤ Yu)
        have hsub_mul : (Z - Zu) * Fk + Zu * Fk = Z * Fk := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hZu_le]
        refine ⟨h1, Z - Zu, (Nat.le_div_iff_mul_le hFk).mpr hZ_mul, by omega, by omega,
          by zify [hZu_le] at hX0 ⊢; linarith only [hX0]⟩
      · right
        have ha1_le : a1 ≤ Yu + Zu * Fk := by
          have : (0 : ℤ) ≤ Y + Z * Fk := by positivity
          have : (a1 : ℤ) ≤ Yu + Zu * Fk := by linarith only [this, hYZ_M]
          exact_mod_cast this
        have h1 : Y + Z * Fk = Yu + Zu * Fk - a1 := by omega
        have hZ_div : Z ≤ (Yu + Zu * Fk - a1) / Fk := by
          have : Z * Fk ≤ Yu + Zu * Fk - a1 := by omega
          exact (Nat.le_div_iff_mul_le hFk).mpr this
        have hX_pos : (1 : ℤ) ≤ X := by
          have hrf : r * Fk ≤ a1 - 1 := Nat.div_mul_le_self (a1 - 1) Fk
          have hpF : p * Fk ≤ a1 - 1 := le_trans (Nat.mul_le_mul_right Fk hp) hrf
          have hZu_le : Zu ≤ 2 * r := by dsimp only [r] at *; omega
          have hZb : (Zu : ℤ) * Fk2 ≤ 2 * (a1 - 1) := by
            have hfk2_le : Fk2 ≤ Fk := le_of_lt hFk_gt
            have h1_le : Zu * Fk2 ≤ Zu * Fk := Nat.mul_le_mul_left Zu hfk2_le
            have h2_le : Zu * Fk ≤ 2 * r * Fk := Nat.mul_le_mul_right Fk hZu_le
            have h3_le : 2 * r * Fk ≤ 2 * (a1 - 1) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_left 2 hrf
            have hle : Zu * Fk2 ≤ 2 * (a1 - 1) := le_trans h1_le (le_trans h2_le h3_le)
            zify [ha1] at hle
            exact hle
          have ha2_Z : 2 * (a1 : ℤ) + 1 ≤ a2 := by exact_mod_cast ha2_2
          have hZ_nn : 0 ≤ (Z : ℤ) * Fk2 := by positivity
          linarith only [hX_M, hZb, ha2_Z, hZ_nn]
        refine ⟨ha1_le, h1, hZ_div, by omega, by linarith, by exact_mod_cast hX_pos⟩
    let qc := Yu / Fk
    have hqc_sum : qc + (if a1 ≤ Yu + Zu * Fk then (Yu + Zu * Fk - a1) / Fk + 1 else 0) = p := by
      have ha1_dm : a1 = r * Fk + l + 1 := by omega
      have hu_dm : u = (u / Fk) * Fk + u % Fk := by
        have := Nat.div_add_mod u Fk
        rw [mul_comm] at this
        exact this.symm
      have hx_lt : u % Fk < Fk := Nat.mod_lt u hFk
      have hl_lt : l < Fk := Nat.mod_lt (a1 - 1) hFk
      by_cases hlt : u / Fk < r - p
      · have hy_eq : Yu = p * Fk + u % Fk := by
          simp only [Yu, aperyYZ]
          change (if u / Fk < r - p then (p * Fk + u % Fk, u / Fk) else _).1 = _
          rw [if_pos hlt]
        have hyk : Yu / Fk = p := by
          rw [hy_eq]
          have h1 : p ≤ (p * Fk + u % Fk) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
          have h2 : (p * Fk + u % Fk) / Fk < p + 1 :=
            (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
          omega
        have hno : ¬ (a1 ≤ Yu + Zu * Fk) := by
          rw [hYZ_sum]
          have hmul1 := Nat.mul_le_mul_right Fk (by omega : u / Fk + 1 ≤ r - p)
          rw [Nat.add_one_mul] at hmul1
          have hmul2 : (r - p) * Fk + p * Fk = r * Fk := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        simp only [qc, hyk, hno, ↓reduceIte, add_zero]
      · by_cases hxl : u % Fk ≤ l
        · let q0 := u / Fk - (r - p)
          have hy_eq : Yu = (p - q0) * Fk + u % Fk := by
            simp only [Yu, aperyYZ]
            change (if u / Fk < r - p then _ else if u % Fk ≤ l then ((p - (u / Fk - (r - p))) * Fk + u % Fk, _) else _).1 = _
            rw [if_neg hlt, if_pos hxl]
          have hyk : Yu / Fk = p - q0 := by
            rw [hy_eq]
            have h1 : p - q0 ≤ ((p - q0) * Fk + u % Fk) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
            have h2 : ((p - q0) * Fk + u % Fk) / Fk < p - q0 + 1 :=
              (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
            omega
          by_cases hq0 : q0 = 0
          · have hno : ¬ (a1 ≤ Yu + Zu * Fk) := by
              rw [hYZ_sum]
              have hdiv_eq : u / Fk = r - p := by dsimp [q0] at hq0; omega
              have hu_eq : u = (r - p) * Fk + u % Fk := by conv_lhs => rw [hu_dm, hdiv_eq]
              have hmul2 : (r - p) * Fk + p * Fk = r * Fk := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              omega
            simp only [qc, hyk, hq0, Nat.sub_zero, hno, ↓reduceIte, add_zero]
          · have hexp : (u / Fk) * Fk + p * Fk = r * Fk + q0 * Fk := by
              have h1 : u / Fk = r - p + q0 := by dsimp [q0]; omega
              rw [h1, add_mul, add_assoc]
              have h2 : (r - p) * Fk + p * Fk = r * Fk := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              omega
            have hqm : q0 * Fk = (q0 - 1) * Fk + Fk := by
              rw [← Nat.sub_add_cancel (by omega : 1 ≤ q0), add_mul, one_mul,
                Nat.sub_add_cancel (by omega)]
            have hcond' : a1 ≤ Yu + Zu * Fk := by rw [hYZ_sum]; omega
            have hdiv' : (Yu + Zu * Fk - a1) / Fk = q0 - 1 := by
              rw [hYZ_sum]
              have h1 : q0 - 1 ≤ (u + p * Fk - a1) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
              have h2 : (u + p * Fk - a1) / Fk < q0 := (Nat.div_lt_iff_lt_mul hFk).mpr (by omega)
              omega
            simp only [qc, hyk, hcond', ↓reduceIte, hdiv']
            have : q0 ≤ p := by
              have : u / Fk ≤ r := Nat.div_le_div_right (by omega)
              dsimp [q0]; omega
            omega
        · let q0 := u / Fk - (r - p)
          have hr_ne : u / Fk ≠ r := by
            intro heq
            rw [heq] at hu_dm
            exact hxl (by omega)
          have hq0_lt : q0 ≤ p - 1 := by
            have : u / Fk ≤ r := Nat.div_le_div_right (by omega)
            dsimp [q0]; omega
          have hy_eq : Yu = (p - 1 - q0) * Fk + u % Fk := by
            simp only [Yu, aperyYZ]
            change (if u / Fk < r - p then _ else if u % Fk ≤ l then _ else ((p - 1 - (u / Fk - (r - p))) * Fk + u % Fk, _)).1 = _
            rw [if_neg hlt, if_neg hxl]
          have hyk : Yu / Fk = p - 1 - q0 := by
            rw [hy_eq]
            have h1 : p - 1 - q0 ≤ ((p - 1 - q0) * Fk + u % Fk) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
            have h2 : ((p - 1 - q0) * Fk + u % Fk) / Fk < p - 1 - q0 + 1 :=
              (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
            omega
          have hexp : (u / Fk) * Fk + p * Fk = r * Fk + q0 * Fk := by
            have h1 : u / Fk = r - p + q0 := by dsimp [q0]; omega
            rw [h1, add_mul, add_assoc]
            have h2 : (r - p) * Fk + p * Fk = r * Fk := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            omega
          have hcond' : a1 ≤ Yu + Zu * Fk := by rw [hYZ_sum]; omega
          have hdiv' : (Yu + Zu * Fk - a1) / Fk = q0 := by
            rw [hYZ_sum]
            have h1 : q0 ≤ (u + p * Fk - a1) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
            have h2 : (u + p * Fk - a1) / Fk < q0 + 1 := (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
            omega
          have h1p : 1 ≤ p := by
            have : u / Fk < r := lt_of_le_of_ne (Nat.div_le_div_right (by omega)) hr_ne
            omega
          simp only [qc, hyk, hcond', ↓reduceIte, hdiv']
          omega
    have hrep_m : p + 1 ≤ repCount [a1, a2, a3] (aperyM a1 a2 a3 Fk p j) := by
      rw [repCount_triple_eq_card ha1 ha2_pos ha3_pos, hm_eq]
      let S := Finset.univ.filter (fun q : Fin ((Yu * a2 + Zu * a3) / a1 + 1) ×
        Fin ((Yu * a2 + Zu * a3) / a2 + 1) × Fin ((Yu * a2 + Zu * a3) / a3 + 1) =>
        a1 * q.1.val + a2 * q.2.1.val + a3 * q.2.2.val = Yu * a2 + Zu * a3)
      change p + 1 ≤ S.card
      -- Construct an injection Fin (p + 1) -> S using c for M=0 (0 <= c <= Yu/Fk) and Z for M=-1
      have hcard_split : (Finset.Icc 0 qc).card +
          (if a1 ≤ Yu + Zu * Fk then ((Yu + Zu * Fk - a1) / Fk + 1) else 0) = p + 1 := by
        rw [Nat.card_Icc, tsub_zero]
        linarith only [hqc_sum]
      -- Use two disjoint subsets of S for M=0 and M=-1
      let S0 := (Finset.Icc 0 qc).image fun c =>
        (c * Fk2, Yu - c * Fk, Zu + c)
      let S1 := if a1 ≤ Yu + Zu * Fk then
        (Finset.range ((Yu + Zu * Fk - a1) / Fk + 1)).image fun Z =>
          ((a2 + Z * Fk2 - Zu * Fk2), Yu + Zu * Fk - a1 - Z * Fk, Z)
        else ∅
      have hS0_sub : ∀ t ∈ S0, ∃ q ∈ S, (q.1.val, q.2.1.val, q.2.2.val) = t := by
        intro t ht
        simp only [S0, Finset.mem_image, Finset.mem_Icc] at ht
        obtain ⟨c, ⟨_, hc⟩, rfl⟩ := ht
        have hcfk : c * Fk ≤ Yu := le_trans (Nat.mul_le_mul_right Fk hc) (Nat.div_mul_le_self Yu Fk)
        have heq : a1 * (c * Fk2) + a2 * (Yu - c * Fk) + a3 * (Zu + c) = Yu * a2 + Zu * a3 := by
          have hz := congrArg (Nat.cast (R := ℤ)) (rfl : a1 * (c * Fk2) + a2 * (Yu - c * Fk) + a3 * (Zu + c) = a1 * (c * Fk2) + a2 * (Yu - c * Fk) + a3 * (Zu + c))
          have hZ : ((a1 * (c * Fk2) + a2 * (Yu - c * Fk) + a3 * (Zu + c) : ℕ) : ℤ) =
              ((Yu * a2 + Zu * a3 : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hcfk]
            rw [hshift]
            ring
          exact_mod_cast hZ
        have hb1 : c * Fk2 < (Yu * a2 + Zu * a3) / a1 + 1 := by
          have hmul : (c * Fk2) * a1 ≤ Yu * a2 + Zu * a3 := by rw [mul_comm]; omega
          have hdiv : c * Fk2 ≤ (Yu * a2 + Zu * a3) / a1 := (Nat.le_div_iff_mul_le ha1).mpr hmul
          omega
        have hb2 : Yu - c * Fk < (Yu * a2 + Zu * a3) / a2 + 1 := by
          have hmul : (Yu - c * Fk) * a2 ≤ Yu * a2 + Zu * a3 := by rw [mul_comm]; omega
          have hdiv : Yu - c * Fk ≤ (Yu * a2 + Zu * a3) / a2 := (Nat.le_div_iff_mul_le ha2_pos).mpr hmul
          omega
        have hb3 : Zu + c < (Yu * a2 + Zu * a3) / a3 + 1 := by
          have hmul : (Zu + c) * a3 ≤ Yu * a2 + Zu * a3 := by rw [mul_comm]; omega
          have hdiv : Zu + c ≤ (Yu * a2 + Zu * a3) / a3 := (Nat.le_div_iff_mul_le ha3_pos).mpr hmul
          omega
        refine ⟨⟨⟨c * Fk2, hb1⟩, ⟨Yu - c * Fk, hb2⟩, ⟨Zu + c, hb3⟩⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      have hS1_sub : ∀ t ∈ S1, ∃ q ∈ S, (q.1.val, q.2.1.val, q.2.2.val) = t := by
        intro t ht
        dsimp only [S1] at ht
        split_ifs at ht with hcond
        · simp only [Finset.mem_image, Finset.mem_range] at ht
          obtain ⟨Z, hZ, rfl⟩ := ht
          have hZfk : Z * Fk ≤ Yu + Zu * Fk - a1 :=
            le_trans (Nat.mul_le_mul_right Fk (by omega : Z ≤ (Yu + Zu * Fk - a1) / Fk))
              (Nat.div_mul_le_self _ Fk)
          have hZfk2 : Zu * Fk2 < a2 := by
            have hrf : r * Fk ≤ a1 - 1 := Nat.div_mul_le_self (a1 - 1) Fk
            have h1_le : Zu * Fk2 ≤ Zu * Fk := Nat.mul_le_mul_left Zu (le_of_lt hFk_gt)
            have h2_le : Zu * Fk ≤ 2 * r * Fk := Nat.mul_le_mul_right Fk (by omega)
            have h3_le : 2 * r * Fk ≤ 2 * (a1 - 1) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_left 2 hrf
            omega
          have heq : a1 * (a2 + Z * Fk2 - Zu * Fk2) + a2 * (Yu + Zu * Fk - a1 - Z * Fk) + a3 * Z =
              Yu * a2 + Zu * a3 := by
            have hZ_int : ((a1 * (a2 + Z * Fk2 - Zu * Fk2) + a2 * (Yu + Zu * Fk - a1 - Z * Fk) + a3 * Z : ℕ) : ℤ) =
                ((Yu * a2 + Zu * a3 : ℕ) : ℤ) := by
              push_cast [Nat.cast_sub (by omega : Zu * Fk2 ≤ a2 + Z * Fk2),
                Nat.cast_sub hZfk, Nat.cast_sub hcond]
              rw [hshift]
              ring
            exact_mod_cast hZ_int
          have hb1 : a2 + Z * Fk2 - Zu * Fk2 < (Yu * a2 + Zu * a3) / a1 + 1 := by
            have hmul : (a2 + Z * Fk2 - Zu * Fk2) * a1 ≤ Yu * a2 + Zu * a3 := by rw [mul_comm]; omega
            have hdiv : a2 + Z * Fk2 - Zu * Fk2 ≤ (Yu * a2 + Zu * a3) / a1 := (Nat.le_div_iff_mul_le ha1).mpr hmul
            omega
          have hb2 : Yu + Zu * Fk - a1 - Z * Fk < (Yu * a2 + Zu * a3) / a2 + 1 := by
            have hmul : (Yu + Zu * Fk - a1 - Z * Fk) * a2 ≤ Yu * a2 + Zu * a3 := by rw [mul_comm]; omega
            have hdiv : Yu + Zu * Fk - a1 - Z * Fk ≤ (Yu * a2 + Zu * a3) / a2 := (Nat.le_div_iff_mul_le ha2_pos).mpr hmul
            omega
          have hb3 : Z < (Yu * a2 + Zu * a3) / a3 + 1 := by
            have hmul : Z * a3 ≤ Yu * a2 + Zu * a3 := by rw [mul_comm]; omega
            have hdiv : Z ≤ (Yu * a2 + Zu * a3) / a3 := (Nat.le_div_iff_mul_le ha3_pos).mpr hmul
            omega
          refine ⟨⟨⟨_, hb1⟩, ⟨_, hb2⟩, ⟨Z, hb3⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩
        · simp at ht
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro t ht0 ht1
        simp only [S0, Finset.mem_image, Finset.mem_Icc] at ht0
        dsimp only [S1] at ht1
        split_ifs at ht1 with hcond
        swap
        · exact False.elim (Finset.notMem_empty t ht1)
        simp only [Finset.mem_image, Finset.mem_range] at ht1
        obtain ⟨c, ⟨_, hc⟩, hte0⟩ := ht0
        obtain ⟨Z, hZ, hte1⟩ := ht1
        have hY_eq := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1 + p.2.2 * Fk) (hte0.trans hte1.symm)
        dsimp at hY_eq
        have hcfk : c * Fk ≤ Yu := le_trans (Nat.mul_le_mul_right Fk hc) (Nat.div_mul_le_self Yu Fk)
        have hZfk : Z * Fk ≤ Yu + Zu * Fk - a1 :=
          le_trans (Nat.mul_le_mul_right Fk (by omega : Z ≤ (Yu + Zu * Fk - a1) / Fk))
            (Nat.div_mul_le_self _ Fk)
        have hY_Z : Yu - c * Fk + c * Fk + Zu * Fk = Yu + Zu * Fk - a1 - Z * Fk + Z * Fk := by
          linarith only [hY_eq, show (Zu + c) * Fk = Zu * Fk + c * Fk by ring]
        rw [Nat.sub_add_cancel hcfk, Nat.sub_add_cancel hZfk] at hY_Z
        omega
      have hcard0 : S0.card = (Finset.Icc 0 qc).card := by
        rw [Finset.card_image_of_injective _ (fun c1 c2 h => by
          have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h; dsimp at this; omega)]
      have hcard1 : S1.card = if a1 ≤ Yu + Zu * Fk then (Yu + Zu * Fk - a1) / Fk + 1 else 0 := by
        dsimp only [S1]
        split_ifs with hcond
        · rw [Finset.card_image_of_injective _ (fun z1 z2 h => by
            have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h; dsimp at this; exact this)]
          exact Finset.card_range _
        · rfl
      have hsub_union : (S0 ∪ S1).card ≤ S.card := by
        refine Finset.card_le_card_of_injOn
          (fun t => if h : t ∈ S0 then (Classical.choose (hS0_sub t h)) else
            if h1 : t ∈ S1 then (Classical.choose (hS1_sub t h1)) else
              ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩)
          ?_ ?_
        · intro t ht
          rcases Finset.mem_union.mp ht with ht0 | ht1
          · simp only [ht0, ↓reduceDIte]
            exact (Classical.choose_spec (hS0_sub t ht0)).1
          · have hnot0 : t ∉ S0 := Finset.disjoint_right.mp hdisj ht1
            simp only [hnot0, ↓reduceDIte, ht1]
            exact (Classical.choose_spec (hS1_sub t ht1)).1
        · intro t1 ht1 t2 ht2 heq
          have get_triple : ∀ t (ht : t ∈ S0 ∪ S1),
              let q := if h : t ∈ S0 then (Classical.choose (hS0_sub t h)) else
                if h1 : t ∈ S1 then (Classical.choose (hS1_sub t h1)) else
                  ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩
              (q.1.val, q.2.1.val, q.2.2.val) = t := by
            intro t ht
            rcases Finset.mem_union.mp ht with ht0 | ht1
            · simp only [ht0, ↓reduceDIte]
              exact (Classical.choose_spec (hS0_sub t ht0)).2
            · have hnot0 : t ∉ S0 := Finset.disjoint_right.mp hdisj ht1
              simp only [hnot0, ↓reduceDIte, ht1]
              exact (Classical.choose_spec (hS1_sub t ht1)).2
          have hq1 := get_triple t1 ht1
          have hq2 := get_triple t2 ht2
          have hfun := congrArg (fun q : Fin ((Yu * a2 + Zu * a3) / a1 + 1) ×
            Fin ((Yu * a2 + Zu * a3) / a2 + 1) × Fin ((Yu * a2 + Zu * a3) / a3 + 1) =>
            (q.1.val, q.2.1.val, q.2.2.val)) heq
          dsimp only at hfun hq1 hq2
          rw [hq1, hq2] at hfun
          exact hfun
      rw [← hcard_split, ← hcard0, ← hcard1, ← Finset.card_union_of_disjoint hdisj]
      exact hsub_union
    have hm_sub_le : a1 ≤ aperyM a1 a2 a3 Fk p j →
        repCount [a1, a2, a3] (aperyM a1 a2 a3 Fk p j - a1) ≤ p := by
      intro hm_a1
      rw [repCount_triple_eq_card ha1 ha2_pos ha3_pos]
      let T := Finset.univ.filter (fun q : Fin ((aperyM a1 a2 a3 Fk p j - a1) / a1 + 1) ×
        Fin ((aperyM a1 a2 a3 Fk p j - a1) / a2 + 1) × Fin ((aperyM a1 a2 a3 Fk p j - a1) / a3 + 1) =>
        a1 * q.1.val + a2 * q.2.1.val + a3 * q.2.2.val = aperyM a1 a2 a3 Fk p j - a1)
      change T.card ≤ p
      -- Inject T into (Fin (Yu / Fk)) ⊕ (Fin (if a1 ≤ Yu + Zu*Fk then (Yu+Zu*Fk-a1)/Fk+1 else 0))!
      -- Equivalently, build an injection T -> (Icc 1 qc) ∪ (range ...) whose card is p!
      let U0 := (Finset.Icc 1 qc).image fun c => (0, c)
      let U1 := if a1 ≤ Yu + Zu * Fk then
        (Finset.range ((Yu + Zu * Fk - a1) / Fk + 1)).image fun Z => (1, Z)
        else ∅
      have hcardU : (U0 ∪ U1).card = p := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx0 hx1 => by
          simp only [U0, Finset.mem_image] at hx0
          dsimp only [U1] at hx1
          split_ifs at hx1
          · simp only [Finset.mem_image] at hx1
            rcases hx0 with ⟨_, _, rfl⟩
            rcases hx1 with ⟨_, _, h⟩
            cases h
          · simp at hx1)]
        have hc0 : U0.card = qc := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Nat.card_Icc,
            Nat.add_sub_cancel]
        have hc1 : U1.card = if a1 ≤ Yu + Zu * Fk then (Yu + Zu * Fk - a1) / Fk + 1 else 0 := by
          dsimp only [U1]
          split_ifs
          · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
            exact Finset.card_range _
          · rfl
        rw [hc0, hc1]
        exact hqc_sum
      refine le_trans ?_ hcardU.le
      refine Finset.card_le_card_of_injOn
        (fun q => if q.2.1.val + q.2.2.val * Fk = Yu + Zu * Fk then (0, q.2.2.val - Zu) else (1, q.2.2.val))
        ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have heq_m : a1 * (q.1.val + 1) + a2 * q.2.1.val + a3 * q.2.2.val = Yu * a2 + Zu * a3 := by
          rw [mul_add, mul_one, ← hm_eq]; omega
        rcases hrep_char (Yu * a2 + Zu * a3) (q.1.val + 1) q.2.1.val q.2.2.val rfl heq_m with
          ⟨hs, c, hc, hZ, _, hX⟩ | ⟨hcond, hs, hZd, _, _, _⟩
        · simp only [hs, ↓reduceIte]
          have hc_pos : 1 ≤ c := by
            by_contra hc0
            have : c = 0 := by omega
            rw [this, zero_mul] at hX
            omega
          rw [hZ, show Zu + c - Zu = c by omega]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_Icc.mpr ⟨hc_pos, hc⟩, rfl⟩)
        · have hne : q.2.1.val + q.2.2.val * Fk ≠ Yu + Zu * Fk := by omega
          simp only [hne, ↓reduceIte]
          refine Finset.mem_union_right _ ?_
          dsimp only [U1]
          rw [if_pos hcond]
          exact Finset.mem_image.mpr ⟨q.2.2.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hZd), rfl⟩
      · intro q1 hq1 q2 hq2 heq
        simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        have hm1 : a1 * (q1.1.val + 1) + a2 * q1.2.1.val + a3 * q1.2.2.val = Yu * a2 + Zu * a3 := by
          rw [mul_add, mul_one, ← hm_eq]; omega
        have hm2 : a1 * (q2.1.val + 1) + a2 * q2.2.1.val + a3 * q2.2.2.val = Yu * a2 + Zu * a3 := by
          rw [mul_add, mul_one, ← hm_eq]; omega
        have h1 := hrep_char (Yu * a2 + Zu * a3) (q1.1.val + 1) q1.2.1.val q1.2.2.val rfl hm1
        have h2 := hrep_char (Yu * a2 + Zu * a3) (q2.1.val + 1) q2.2.1.val q2.2.2.val rfl hm2
        dsimp only at heq
        split_ifs at heq with hs1 hs2 hns2
        · have hZ : q1.2.2.val - Zu = q2.2.2.val - Zu := congrArg Prod.snd heq
          rcases h1 with ⟨_, c1, _, hZ1, hY1, hX1⟩ | ⟨ha1_1, hs1', _, _, _, _⟩
          · rcases h2 with ⟨_, c2, _, hZ2, hY2, hX2⟩ | ⟨ha1_2, hs2', _, _, _, _⟩
            · have hc12 : c1 = c2 := by
                rw [hZ1, hZ2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hZ
                exact hZ
              have hX : q1.1.val = q2.1.val := by
                have : q1.1.val + 1 = q2.1.val + 1 := by rw [hX1, hX2, hc12]
                exact Nat.add_right_cancel this
              exact triple_fin_ext hX (hY1.trans (hc12 ▸ hY2.symm)) (hZ1.trans (hc12 ▸ hZ2.symm))
            · exact absurd hs2 (by omega)
          · exact absurd hs1 (by omega)
        · cases heq
        · cases heq
        · have hZ : q1.2.2.val = q2.2.2.val := congrArg Prod.snd heq
          rcases h1 with ⟨hs1', _, _, _, _, _⟩ | ⟨_, _, _, hY1, hX1, _⟩
          · exact absurd hs1' hs1
          · rcases h2 with ⟨hs2'', _, _, _, _, _⟩ | ⟨_, _, _, hY2, hX2, _⟩
            · exact absurd hs2'' hns2
            · have hXeq : q1.1.val = q2.1.val :=
                Nat.add_right_cancel (Int.ofNat.inj (hX1.trans (by rw [hZ]; exact hX2.symm)))
              exact triple_fin_ext hXeq (hY1.trans (hZ ▸ hY2.symm)) hZ
    exact ⟨hm_pos, hrep_m, hm_sub_le⟩

private lemma apery_triple_u_roundtrip {a1 a2 Fk p : ℕ} (ha1 : 0 < a1) (hgcd : Nat.gcd a1 a2 = 1) :
    let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
    ∀ u : ℕ, u < a1 →
      (((((u + p * Fk) * a2) % a1) * invA2 + (a1 - (p * Fk) % a1)) % a1) = u := by
  dsimp only
  have ha1Z : (0 : ℤ) < a1 := by exact_mod_cast ha1
  have hu_nn : 0 ≤ Nat.gcdA a2 a1 % (a1 : ℤ) := Int.emod_nonneg _ (ne_of_gt ha1Z)
  have hgab := Nat.gcd_eq_gcd_ab a2 a1
  rw [Nat.gcd_comm, hgcd] at hgab
  intro u hu
  have hsub_lt : (p * Fk) % a1 < a1 := Nat.mod_lt _ ha1
  let A := ((u + p * Fk) * a2) % a1
  have hA : (A : ℤ) = ((u + p * Fk : ℕ) : ℤ) * a2 - (a1 : ℤ) * ((((u + p * Fk) * a2) / a1 : ℕ) : ℤ) := by
    dsimp [A]
    have hdm := Nat.div_add_mod ((u + p * Fk) * a2) a1
    have := congrArg (Nat.cast (R := ℤ)) hdm
    push_cast at this ⊢
    linarith
  have hPF : (((p * Fk) % a1 : ℕ) : ℤ) = ((p * Fk : ℕ) : ℤ) - (a1 : ℤ) * (((p * Fk) / a1 : ℕ) : ℤ) := by
    have hdm := Nat.div_add_mod (p * Fk) a1
    have := congrArg (Nat.cast (R := ℤ)) hdm
    push_cast at this ⊢
    linarith
  have hinv : ((Nat.gcdA a2 a1 % (a1 : ℤ)).toNat : ℤ) =
      Nat.gcdA a2 a1 - (a1 : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ)) := by
    rw [Int.toNat_of_nonneg hu_nn]
    have := Int.mul_ediv_add_emod (Nat.gcdA a2 a1) a1
    linarith
  have hZ : (((A * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat + (a1 - (p * Fk) % a1)) % a1 : ℕ) : ℤ) = (u : ℤ) := by
    push_cast [Nat.cast_sub (le_of_lt hsub_lt)]
    have hprod : (A : ℤ) * ((Nat.gcdA a2 a1 % (a1 : ℤ)).toNat : ℤ) + ((a1 : ℤ) - (((p * Fk) % a1 : ℕ) : ℤ)) =
        (u : ℤ) + (a1 : ℤ) * (
          - (u + (p * Fk : ℤ)) * Nat.gcdB a2 a1
          - ((((u + p * Fk) * a2) / a1 : ℕ) : ℤ) * Nat.gcdA a2 a1
          - (A : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ))
          + (((p * Fk) / a1 : ℕ) : ℤ)
          + 1) := by
      have ha2g : (a2 : ℤ) * Nat.gcdA a2 a1 = 1 - (a1 : ℤ) * Nat.gcdB a2 a1 := by
        push_cast at hgab; linarith [hgab]
      calc (A : ℤ) * ((Nat.gcdA a2 a1 % (a1 : ℤ)).toNat : ℤ) + ((a1 : ℤ) - (((p * Fk) % a1 : ℕ) : ℤ))
          = (A : ℤ) * Nat.gcdA a2 a1 - (A : ℤ) * ((a1 : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ))) +
              ((a1 : ℤ) - (((p * Fk) % a1 : ℕ) : ℤ)) := by rw [hinv]; ring
        _ = ((u + (p * Fk : ℤ)) * ((a2 : ℤ) * Nat.gcdA a2 a1) -
              (a1 : ℤ) * ((((u + p * Fk) * a2) / a1 : ℕ) : ℤ) * Nat.gcdA a2 a1) -
              (A : ℤ) * ((a1 : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ))) +
              ((a1 : ℤ) - ((p * Fk : ℤ) - (a1 : ℤ) * (((p * Fk) / a1 : ℕ) : ℤ))) := by
              rw [hA, hPF]; push_cast; ring
        _ = _ := by rw [ha2g]; ring
    rw [show (((p * Fk) % a1 : ℕ) : ℤ) = ((p : ℤ) * Fk) % a1 by push_cast; rfl] at hprod
    rw [hprod, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hu)
  exact_mod_cast hZ

private lemma apery_triple_sup_r0 {a1 a2 a3 Fk : ℕ} (ha1 : 0 < a1) (hFk : 0 < Fk)
    (hgcd : Nat.gcd a1 a2 = 1) (hr0 : (a1 - 1) / Fk = 0) :
    Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩ (aperyM a1 a2 a3 Fk 0) = (a1 - 1) * a2 := by
  have ha1_lt : a1 - 1 < Fk := by
    by_contra hge
    have : 1 ≤ (a1 - 1) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
    omega
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
    let u := (j.val * invA2 + (a1 - (0 * Fk) % a1)) % a1
    have hu_lt : u < a1 := Nat.mod_lt _ ha1
    have hu_fk : u < Fk := lt_of_lt_of_le hu_lt (by omega)
    have hu_div : u / Fk = 0 := Nat.div_eq_of_lt hu_fk
    have hu_mod : u % Fk = u := Nat.mod_eq_of_lt hu_fk
    have hyz : aperyYZ a1 Fk 0 u = (u, 0) := by
      unfold aperyYZ
      dsimp only
      rw [hr0, hu_div, hu_mod, Nat.mod_eq_of_lt ha1_lt]
      have hueq : u ≤ a1 - 1 := by omega
      simp [hueq]
    show (aperyYZ a1 Fk 0 u).1 * a2 + (aperyYZ a1 Fk 0 u).2 * a3 ≤ (a1 - 1) * a2
    rw [hyz]
    dsimp only
    simp only [zero_mul, add_zero]
    exact Nat.mul_le_mul_right a2 (by omega)
  · let j0 : Fin a1 := ⟨((a1 - 1 + 0 * Fk) * a2) % a1, Nat.mod_lt _ ha1⟩
    have hu0 := apery_triple_u_roundtrip (a1 := a1) (a2 := a2) (Fk := Fk) (p := 0) ha1 hgcd (a1 - 1) (by omega)
    have hval : aperyM a1 a2 a3 Fk 0 j0 = (a1 - 1) * a2 := by
      simp only [aperyM, j0]
      rw [hu0]
      have hu_fk : a1 - 1 < Fk := ha1_lt
      simp [aperyYZ, hr0, Nat.mod_eq_of_lt hu_fk]
    rw [← hval]
    exact Finset.le_sup' (aperyM a1 a2 a3 Fk 0) (Finset.mem_univ j0)

private lemma apery_triple_sup_gen {a1 a2 a3 Fk Fk2 p : ℕ} (ha1 : 0 < a1) (hFk : 0 < Fk)
    (ha3_gt : a1 * Fk2 < a3) (hgcd : Nat.gcd a1 a2 = 1)
    (hshift : (a3 : ℤ) = (a2 : ℤ) * Fk - (a1 : ℤ) * Fk2)
    (hp : p ≤ (a1 - 1) / Fk) (hnz : ¬ ((a1 - 1) / Fk = 0 ∧ p = 0)) :
    let r := (a1 - 1) / Fk
    let l := (a1 - 1) % Fk
    Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩ (aperyM a1 a2 a3 Fk p) =
      max (l * a2 + (r + p) * a3) ((Fk - 1) * a2 + (r + p - 1) * a3) := by
  dsimp only
  let r := (a1 - 1) / Fk
  let l := (a1 - 1) % Fk
  have hr_pos : 1 ≤ r := by omega
  have ha_dm : r * Fk + l = a1 - 1 := by
    have := Nat.div_add_mod (a1 - 1) Fk
    dsimp [r, l]; nlinarith
  have h2a3 : Fk * a2 < 2 * a3 := by
    have hZ : ((Fk * a2 : ℕ) : ℤ) = (a3 : ℤ) + (a1 : ℤ) * Fk2 := by push_cast; linarith [hshift]
    have : (a1 : ℤ) * Fk2 < (a3 : ℤ) := by exact_mod_cast ha3_gt
    nlinarith
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
    let u := (j.val * invA2 + (a1 - (p * Fk) % a1)) % a1
    have hu_lt : u < a1 := Nat.mod_lt _ ha1
    show (aperyYZ a1 Fk p u).1 * a2 + (aperyYZ a1 Fk p u).2 * a3 ≤
      max (l * a2 + (r + p) * a3) ((Fk - 1) * a2 + (r + p - 1) * a3)
    unfold aperyYZ
    dsimp only
    have hx_lt : u % Fk < Fk := Nat.mod_lt u hFk
    split_ifs with hlt hxl
    · refine le_max_of_le_right ?_
      have h1 : p * Fk + u % Fk ≤ (p + 1) * Fk - 1 := by rw [Nat.add_one_mul]; omega
      have h2 : u / Fk ≤ r - p - 1 := by
        dsimp only [r] at hlt ⊢
        exact Nat.le_sub_one_of_lt hlt
      have h3 : (p * Fk + u % Fk) * a2 + (u / Fk) * a3 ≤
          ((p + 1) * Fk - 1) * a2 + (r - p - 1) * a3 := by nlinarith only [h1, h2]
      have h4 : ((p + 1) * Fk - 1) * a2 + (r - p - 1) * a3 ≤
          (Fk - 1) * a2 + (r + p - 1) * a3 := by
        have hfk1 : (p + 1) * Fk - 1 = p * Fk + (Fk - 1) := by rw [Nat.add_one_mul]; omega
        rw [hfk1]
        have h2p : p + 1 ≤ r := by
          have hsub_pos : 0 < r - p := lt_of_le_of_lt (Nat.zero_le _) hlt
          exact Nat.succ_le_of_lt (Nat.lt_of_sub_pos hsub_pos)
        have h2a3_le : Fk * a2 ≤ 2 * a3 := by omega
        have hadd : ((Fk - 1) * a2 + (r + p - 1) * a3 : ℤ) =
            (p * Fk + (Fk - 1)) * a2 + (r - p - 1) * a3 + p * (2 * a3 - Fk * a2) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ r + p), Nat.cast_sub (by omega : p ≤ r),
            Nat.cast_sub (by omega : 1 ≤ r - p), Nat.cast_sub (by omega : 1 ≤ Fk),
            Nat.cast_sub h2a3_le]
          ring
        have hnn : (0 : ℤ) ≤ (p : ℤ) * (2 * a3 - Fk * a2) :=
          mul_nonneg (by positivity) (by linarith only [show (Fk : ℤ) * a2 < 2 * a3 by exact_mod_cast h2a3])
        exact_mod_cast (by
          push_cast [Nat.cast_sub (by omega : 1 ≤ r + p), Nat.cast_sub (by omega : p ≤ r),
            Nat.cast_sub (by omega : 1 ≤ r - p), Nat.cast_sub (by omega : 1 ≤ Fk)] at hadd ⊢
          linarith only [hadd, hnn] :
          (((p * Fk + (Fk - 1)) * a2 + (r - p - 1) * a3 : ℕ) : ℤ) ≤ ((Fk - 1) * a2 + (r + p - 1) * a3 : ℕ))
      exact le_trans h3 h4
    · refine le_max_of_le_left ?_
      let q := u / Fk - (r - p)
      have hq : q ≤ p := by
        have : u / Fk ≤ r := Nat.div_le_div_right (by omega)
        dsimp [r, q] at *; omega
      have hadd : (l * a2 + (r + p) * a3 : ℤ) =
          ((p - q) * Fk + l) * a2 + (r - p + 2 * q) * a3 + (p - q) * (2 * a3 - Fk * a2) := by
        push_cast [Nat.cast_sub (by omega : Fk * a2 ≤ 2 * a3), Nat.cast_sub hq,
          Nat.cast_sub (show p ≤ r by dsimp [r] at hp ⊢; exact hp)]
        ring
      have hsub : (p - q) * Fk + u % Fk ≤ (p - q) * Fk + l := by dsimp [r, l, q] at *; omega
      have hmul_sub : ((p - q) * Fk + u % Fk) * a2 + (r - p + 2 * q) * a3 ≤
          ((p - q) * Fk + l) * a2 + (r - p + 2 * q) * a3 := by nlinarith only [hsub]
      have hle_l : (((p - q) * Fk + l) * a2 + (r - p + 2 * q) * a3 : ℤ) ≤ l * a2 + (r + p) * a3 := by
        have hnn : (0 : ℤ) ≤ ((p - q : ℕ) : ℤ) * (2 * a3 - Fk * a2) :=
          mul_nonneg (by positivity) (by linarith only [show (Fk : ℤ) * a2 < 2 * a3 by exact_mod_cast h2a3])
        push_cast [Nat.cast_sub hq, Nat.cast_sub (show p ≤ r by dsimp [r] at hp ⊢; exact hp)] at hadd hnn
        linarith only [hadd, hnn]
      have hq_nat : ((p - q) * Fk + l) * a2 + (r - p + 2 * q) * a3 ≤ l * a2 + (r + p) * a3 := by
        exact_mod_cast hle_l
      dsimp only [q, r, l] at hmul_sub hq_nat ⊢
      exact le_trans hmul_sub hq_nat
    · refine le_max_of_le_right ?_
      let q := u / Fk - (r - p)
      have hle_u : u / Fk ≤ r := Nat.div_le_div_right (by omega)
      have hne : u / Fk ≠ r := by
        intro heq
        have h1 := Nat.div_add_mod u Fk
        rw [heq] at h1
        have h2 := Nat.div_add_mod (a1 - 1) Fk
        dsimp only [r, l] at h1 h2 hxl ⊢
        omega
      have hq : q ≤ p - 1 := by dsimp [r, q] at *; omega
      have h1p : 1 ≤ p := by
        have hlt_r : u / Fk < r := lt_of_le_of_ne hle_u hne
        dsimp only [r] at hlt_r hlt
        omega
      have hadd : ((Fk - 1) * a2 + (r + p - 1) * a3 : ℤ) =
          ((p - 1 - q) * Fk + (Fk - 1)) * a2 + (r - p + 1 + 2 * q) * a3 +
            (p - 1 - q) * (2 * a3 - Fk * a2) := by
        push_cast [Nat.cast_sub (by omega : Fk * a2 ≤ 2 * a3), Nat.cast_sub hq, Nat.cast_sub h1p,
          Nat.cast_sub (show p ≤ r by dsimp [r] at hp ⊢; exact hp),
          Nat.cast_sub (show 1 ≤ Fk by omega), Nat.cast_sub (show 1 ≤ r + p by omega)]
        ring
      have hsub : (p - 1 - q) * Fk + u % Fk ≤ (p - 1 - q) * Fk + (Fk - 1) := by omega
      have hmul_sub : ((p - 1 - q) * Fk + u % Fk) * a2 + (r - p + 1 + 2 * q) * a3 ≤
          ((p - 1 - q) * Fk + (Fk - 1)) * a2 + (r - p + 1 + 2 * q) * a3 := by nlinarith only [hsub]
      have hr2_nat : ((p - 1 - q) * Fk + (Fk - 1)) * a2 + (r - p + 1 + 2 * q) * a3 ≤
          (Fk - 1) * a2 + (r + p - 1) * a3 := by
        zify [hq, h1p, show p ≤ r by dsimp [r] at hp ⊢; exact hp,
          show 1 ≤ Fk by omega, show 1 ≤ r + p by omega]
        have hnn : (0 : ℤ) ≤ ((p - 1 - q : ℕ) : ℤ) * (2 * a3 - Fk * a2) :=
          mul_nonneg (by positivity) (by linarith only [show (Fk : ℤ) * a2 < 2 * a3 by exact_mod_cast h2a3])
        push_cast [Nat.cast_sub hq, Nat.cast_sub h1p, Nat.cast_sub (show p ≤ r by dsimp [r] at hp ⊢; exact hp),
          Nat.cast_sub (show 1 ≤ Fk by omega), Nat.cast_sub (show 1 ≤ r + p by omega)] at hadd hnn ⊢
        linarith only [hadd, hnn]
      dsimp only [q, r] at hmul_sub hr2_nat ⊢
      exact le_trans hmul_sub hr2_nat
  · let j1 : Fin a1 := ⟨((a1 - 1 + p * Fk) * a2) % a1, Nat.mod_lt _ ha1⟩
    have hu1 := apery_triple_u_roundtrip (a1 := a1) (a2 := a2) (Fk := Fk) (p := p) ha1 hgcd (a1 - 1) (by omega)
    have hdiv1 : (a1 - 1) / Fk = r := rfl
    have hmod1 : (a1 - 1) % Fk = l := rfl
    have hval1 : aperyM a1 a2 a3 Fk p j1 = l * a2 + (r + p) * a3 := by
      simp only [aperyM, j1]
      rw [hu1]
      unfold aperyYZ
      dsimp only
      rw [hdiv1, hmod1]
      have hnot : ¬ (r < r - p) := by dsimp only [r]; omega
      rw [if_neg hnot, if_pos le_rfl]
      have hq : r - (r - p) = p := by dsimp only [r] at hp ⊢; omega
      rw [hq, Nat.sub_self, zero_mul, zero_add]
      congr 2; dsimp only [r]; omega
    refine max_le ?_ ?_
    · rw [← hval1]
      exact Finset.le_sup' (aperyM a1 a2 a3 Fk p) (Finset.mem_univ j1)
    · by_cases hl_top : Fk - 1 ≤ l
      · have hle : (Fk - 1) * a2 + (r + p - 1) * a3 ≤ l * a2 + (r + p) * a3 :=
          add_le_add (Nat.mul_le_mul_right a2 hl_top)
            (Nat.mul_le_mul_right a3 (by dsimp only [r] at hr_pos ⊢; omega))
        rw [← hval1] at hle
        exact le_trans hle (Finset.le_sup' (aperyM a1 a2 a3 Fk p) (Finset.mem_univ j1))
      · let u2 := r * Fk - 1
        have hu2_lt : u2 < a1 := by
          have : r * Fk ≤ a1 - 1 := Nat.div_mul_le_self (a1 - 1) Fk
          have : 1 ≤ r * Fk := Nat.mul_pos hr_pos hFk
          dsimp only [u2]; omega
        let j2 : Fin a1 := ⟨((u2 + p * Fk) * a2) % a1, Nat.mod_lt _ ha1⟩
        have hu2 := apery_triple_u_roundtrip (a1 := a1) (a2 := a2) (Fk := Fk) (p := p) ha1 hgcd u2 hu2_lt
        have hdiv2 : u2 / Fk = r - 1 := by
          have hr_fk : 1 ≤ r * Fk := Nat.mul_pos hr_pos hFk
          have h1_le : (r - 1) * Fk ≤ u2 := by
            rw [Nat.sub_mul, one_mul]
            dsimp only [u2]; omega
          have h2_lt : u2 < r * Fk := by dsimp only [u2]; omega
          have h1 : r - 1 ≤ u2 / Fk := (Nat.le_div_iff_mul_le hFk).mpr h1_le
          have h2 : u2 / Fk < r := (Nat.div_lt_iff_lt_mul hFk).mpr h2_lt
          omega
        have hmod2 : u2 % Fk = Fk - 1 := by
          have hdm := Nat.div_add_mod u2 Fk
          rw [hdiv2, mul_comm, Nat.sub_mul, one_mul] at hdm
          dsimp only [u2] at hdm ⊢
          have hFk_le : Fk ≤ r * Fk := Nat.le_mul_of_pos_left Fk hr_pos
          omega
        have hxl2 : ¬ (u2 % Fk ≤ l) := by rw [hmod2]; exact hl_top
        have hval2 : aperyM a1 a2 a3 Fk p j2 = (Fk - 1) * a2 + (r + p - 1) * a3 := by
          simp only [aperyM, j2]
          rw [hu2]
          unfold aperyYZ
          dsimp only
          rw [hdiv2, hmod2]
          by_cases hp0 : p = 0
          · have hlt2 : r - 1 < r - p := by omega
            rw [if_pos hlt2, hp0, zero_mul, zero_add, Nat.add_zero]
          · have hnot2 : ¬ (r - 1 < r - p) := by dsimp only [r] at *; omega
            rw [if_neg hnot2, if_neg hl_top]
            have hq : r - 1 - (r - p) = p - 1 := by dsimp only [r] at hp ⊢; omega
            rw [hq, Nat.sub_self, zero_mul, zero_add]
            congr 2; dsimp only [r]; omega
        rw [← hval2]
        exact Finset.le_sup' (aperyM a1 a2 a3 Fk p) (Finset.mem_univ j2)

private lemma apery_triple_j_roundtrip {a1 a2 Fk p : ℕ} (ha1 : 0 < a1) (hgcd : Nat.gcd a1 a2 = 1) :
    let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
    ∀ j : ℕ, j < a1 →
      ((((j * invA2 + (a1 - (p * Fk) % a1)) % a1 + p * Fk) * a2) % a1) = j := by
  dsimp only
  have ha1Z : (0 : ℤ) < a1 := by exact_mod_cast ha1
  have hu_nn : 0 ≤ Nat.gcdA a2 a1 % (a1 : ℤ) := Int.emod_nonneg _ (ne_of_gt ha1Z)
  have hgab := Nat.gcd_eq_gcd_ab a2 a1
  rw [Nat.gcd_comm, hgcd] at hgab
  intro j hj
  have hsub_lt : (p * Fk) % a1 < a1 := Nat.mod_lt _ ha1
  let U := (j * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat + (a1 - (p * Fk) % a1)) % a1
  have hU : (U : ℤ) = (j : ℤ) * ((Nat.gcdA a2 a1 % (a1 : ℤ)).toNat : ℤ) +
      ((a1 : ℤ) - (((p * Fk) % a1 : ℕ) : ℤ)) -
      (a1 : ℤ) * (((j * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat + (a1 - (p * Fk) % a1)) / a1 : ℕ) : ℤ) := by
    dsimp [U]
    have hdm := Nat.div_add_mod (j * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat + (a1 - (p * Fk) % a1)) a1
    have := congrArg (Nat.cast (R := ℤ)) hdm
    push_cast [Nat.cast_sub (le_of_lt hsub_lt)] at this ⊢
    linarith
  have hPF : (((p * Fk) % a1 : ℕ) : ℤ) = ((p * Fk : ℕ) : ℤ) - (a1 : ℤ) * (((p * Fk) / a1 : ℕ) : ℤ) := by
    have hdm := Nat.div_add_mod (p * Fk) a1
    have := congrArg (Nat.cast (R := ℤ)) hdm
    push_cast at this ⊢
    linarith
  have hinv : ((Nat.gcdA a2 a1 % (a1 : ℤ)).toNat : ℤ) =
      Nat.gcdA a2 a1 - (a1 : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ)) := by
    rw [Int.toNat_of_nonneg hu_nn]
    have := Int.mul_ediv_add_emod (Nat.gcdA a2 a1) a1
    linarith
  have hZ : ((((U + p * Fk) * a2) % a1 : ℕ) : ℤ) = (j : ℤ) := by
    push_cast
    have ha2g : (a2 : ℤ) * Nat.gcdA a2 a1 = 1 - (a1 : ℤ) * Nat.gcdB a2 a1 := by
      push_cast at hgab; linarith [hgab]
    have hprod : ((U : ℤ) + (p * Fk : ℤ)) * (a2 : ℤ) =
        (j : ℤ) + (a1 : ℤ) * (
          - (j : ℤ) * Nat.gcdB a2 a1
          - (j : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ)) * a2
          + a2
          + (((p * Fk) / a1 : ℕ) : ℤ) * a2
          - (((j * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat + (a1 - (p * Fk) % a1)) / a1 : ℕ) : ℤ) * a2) := by
      rw [hU, hPF, hinv]
      calc (((j : ℤ) * (Nat.gcdA a2 a1 - (a1 : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ))) +
              ((a1 : ℤ) - ((p * Fk : ℤ) - (a1 : ℤ) * (((p * Fk) / a1 : ℕ) : ℤ))) -
              (a1 : ℤ) * (((j * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat + (a1 - (p * Fk) % a1)) / a1 : ℕ) : ℤ)) +
              (p * Fk : ℤ)) * (a2 : ℤ)
          = (j : ℤ) * ((a2 : ℤ) * Nat.gcdA a2 a1) + (a1 : ℤ) * (
              - (j : ℤ) * (Nat.gcdA a2 a1 / (a1 : ℤ)) * a2
              + a2
              + (((p * Fk) / a1 : ℕ) : ℤ) * a2
              - (((j * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat + (a1 - (p * Fk) % a1)) / a1 : ℕ) : ℤ) * a2) := by ring
        _ = _ := by rw [ha2g]; ring
    rw [hprod, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)
  exact_mod_cast hZ

private lemma apery_triple_sum {a1 a2 a3 Fk Fk2 p : ℕ} (ha1 : 0 < a1) (hFk : 0 < Fk)
    (hgcd : Nat.gcd a1 a2 = 1) (hshift : (a3 : ℤ) = (a2 : ℤ) * Fk - (a1 : ℤ) * Fk2)
    (hp : p ≤ (a1 - 1) / Fk) :
    let r : ℚ := (((a1 - 1) / Fk : ℕ) : ℚ)
    (∑ j : Fin a1, (aperyM a1 a2 a3 Fk p j : ℚ)) / (a1 : ℚ) - ((a1 : ℚ) - 1) / 2 =
      (1 / 2 : ℚ) * (((a1 : ℚ) + 2 * p * Fk - 1) * a2 - a1 + 1) -
        (1 / 2 : ℚ) * (2 * r * a1 - (r + p + 1) * (r - p) * Fk) * Fk2 := by
  dsimp only
  let r := (a1 - 1) / Fk
  let l := (a1 - 1) % Fk
  have ha_dm : r * Fk + l = a1 - 1 := by
    have := Nat.div_add_mod (a1 - 1) Fk
    dsimp [r, l]; nlinarith
  have hl_lt : l < Fk := Nat.mod_lt (a1 - 1) hFk
  let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
  have hreidx : ∑ j : Fin a1, (aperyM a1 a2 a3 Fk p j : ℤ) =
      ∑ u ∈ Finset.range a1, ((aperyYZ a1 Fk p u).1 * a2 + (aperyYZ a1 Fk p u).2 * a3 : ℤ) := by
    refine Finset.sum_nbij'
      (fun j => (j.val * invA2 + (a1 - (p * Fk) % a1)) % a1)
      (fun u => ⟨((u + p * Fk) * a2) % a1, Nat.mod_lt _ ha1⟩) ?_ ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ ha1))
    · intro u _; exact Finset.mem_univ _
    · intro j _
      apply Fin.ext
      exact apery_triple_j_roundtrip ha1 hgcd j.val j.isLt
    · intro u hu
      exact apery_triple_u_roundtrip ha1 hgcd u (Finset.mem_range.mp (Finset.mem_coe.mp hu))
    · intro j _
      rfl
  have hsplit_YZ : ∑ u ∈ Finset.range a1, ((aperyYZ a1 Fk p u).1 * a2 + (aperyYZ a1 Fk p u).2 * a3 : ℤ) =
      (∑ u ∈ Finset.range a1, ((u + p * Fk : ℕ) : ℤ)) * a2 -
        (∑ u ∈ Finset.range a1, ((aperyYZ a1 Fk p u).2 : ℤ)) * a1 * Fk2 := by
    have hterm : ∀ u ∈ Finset.range a1,
        ((aperyYZ a1 Fk p u).1 * a2 + (aperyYZ a1 Fk p u).2 * a3 : ℤ) =
        ((u + p * Fk : ℕ) : ℤ) * a2 - ((aperyYZ a1 Fk p u).2 : ℤ) * a1 * Fk2 := by
      intro u hu
      have hsum := aperyYZ_sum_eq ha1 hFk hp (Finset.mem_range.mp hu) (p := p)
      have hsumZ : ((aperyYZ a1 Fk p u).1 : ℤ) + ((aperyYZ a1 Fk p u).2 : ℤ) * Fk = ((u + p * Fk : ℕ) : ℤ) := by
        exact_mod_cast hsum
      calc ((aperyYZ a1 Fk p u).1 * a2 + (aperyYZ a1 Fk p u).2 * a3 : ℤ)
          = ((aperyYZ a1 Fk p u).1 : ℤ) * a2 + ((aperyYZ a1 Fk p u).2 : ℤ) * ((a2 : ℤ) * Fk - (a1 : ℤ) * Fk2) := by
            rw [hshift]
        _ = (((aperyYZ a1 Fk p u).1 : ℤ) + ((aperyYZ a1 Fk p u).2 : ℤ) * Fk) * a2 -
              ((aperyYZ a1 Fk p u).2 : ℤ) * a1 * Fk2 := by ring
        _ = _ := by rw [hsumZ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hsum_u : (2 : ℤ) * ∑ u ∈ Finset.range a1, ((u + p * Fk : ℕ) : ℤ) =
      ((a1 : ℤ) + 2 * p * Fk - 1) * a1 := by
    have h1 : (2 : ℤ) * ∑ u ∈ Finset.range a1, (u : ℤ) = (a1 : ℤ) * ((a1 : ℤ) - 1) := by
      have hn := Finset.sum_range_id_mul_two a1
      have hq : (∑ u ∈ Finset.range a1, u * 2 : ℕ) = a1 * (a1 - 1) := by
        simpa [← Finset.sum_mul] using hn
      have hz : ((∑ u ∈ Finset.range a1, u * 2 : ℕ) : ℤ) = ((a1 * (a1 - 1) : ℕ) : ℤ) := by
        exact_mod_cast hq
      push_cast [Nat.cast_sub (by omega : 1 ≤ a1)] at hz
      linarith
    have h2 : ∑ u ∈ Finset.range a1, ((u + p * Fk : ℕ) : ℤ) =
        (∑ u ∈ Finset.range a1, (u : ℤ)) + (a1 : ℤ) * (p * Fk) := by
      simp_rw [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [h2]; linarith
  let B0 := (Finset.range (r - p) ×ˢ Finset.range Fk)
  let B1 := (Finset.range (p + 1) ×ˢ Finset.Icc 0 l)
  let B2 := (Finset.range p ×ˢ Finset.Ico (l + 1) Fk)
  have hsumZ : (2 : ℤ) * ∑ u ∈ Finset.range a1, ((aperyYZ a1 Fk p u).2 : ℤ) =
      2 * (r : ℤ) * a1 - ((r : ℤ) + p + 1) * ((r : ℤ) - p) * Fk := by
    let S0 := B0.image (fun b => b.1 * Fk + b.2)
    let S1 := B1.image (fun b => (r - p + b.1) * Fk + b.2)
    let S2 := B2.image (fun b => (r - p + b.1) * Fk + b.2)
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro u hu0 hu1
      simp only [S0, S1, B0, B1, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hu0 hu1
      rcases hu0 with ⟨⟨h, x⟩, ⟨hh, hx⟩, rfl⟩
      rcases hu1 with ⟨⟨q, x'⟩, ⟨_, hx'⟩, heq⟩
      dsimp only at hh hx hx' heq
      have h1 : h + 1 ≤ r - p + q := by dsimp [r] at *; omega
      have h2 := Nat.mul_le_mul_right Fk h1
      rw [Nat.add_one_mul] at h2
      omega
    have hdisj02 : Disjoint S0 S2 := by
      rw [Finset.disjoint_left]; intro u hu0 hu2
      simp only [S0, S2, B0, B2, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hu0 hu2
      rcases hu0 with ⟨⟨h, x⟩, ⟨hh, hx⟩, rfl⟩
      rcases hu2 with ⟨⟨q, x'⟩, ⟨_, hx'⟩, heq⟩
      dsimp only at hh hx hx' heq
      have h1 : h + 1 ≤ r - p + q := by dsimp [r] at *; omega
      have h2 := Nat.mul_le_mul_right Fk h1
      rw [Nat.add_one_mul] at h2
      omega
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [S1, S2, B1, B2, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Finset.mem_Ico] at hu1 hu2
      rcases hu1 with ⟨⟨q1, x1⟩, ⟨_, hx1⟩, heq1⟩
      rcases hu2 with ⟨⟨q2, x2⟩, ⟨_, hx2⟩, heq2⟩
      dsimp only at hx1 hx2 heq1 heq2
      have heq : (r - p + q1) * Fk + x1 = (r - p + q2) * Fk + x2 := heq1.trans heq2.symm
      have hdiv1 : ((r - p + q1) * Fk + x1) / Fk = r - p + q1 := by
        have h1 : r - p + q1 ≤ ((r - p + q1) * Fk + x1) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
        have h2 : ((r - p + q1) * Fk + x1) / Fk < r - p + q1 + 1 := (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
        omega
      have hdiv2 : ((r - p + q2) * Fk + x2) / Fk = r - p + q2 := by
        have h1 : r - p + q2 ≤ ((r - p + q2) * Fk + x2) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
        have h2 : ((r - p + q2) * Fk + x2) / Fk < r - p + q2 + 1 := (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
        omega
      have h12 : r - p + q1 = r - p + q2 := by rw [← hdiv1, ← hdiv2, heq]
      have hq12 : q1 = q2 := by omega
      subst hq12
      omega
    have hcov : Finset.range a1 = S0 ∪ S1 ∪ S2 := by
      ext u
      simp only [Finset.mem_range, Finset.mem_union, S0, S1, S2, B0, B1, B2, Finset.mem_image,
        Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · intro hu
        have hdm := Nat.div_add_mod u Fk
        rw [mul_comm] at hdm
        have hx_lt : u % Fk < Fk := Nat.mod_lt u hFk
        by_cases hlt : u / Fk < r - p
        · left; left; exact ⟨⟨u / Fk, u % Fk⟩, ⟨hlt, hx_lt⟩, by dsimp only; omega⟩
        · by_cases hxl : u % Fk ≤ l
          · left; right; exact ⟨⟨u / Fk - (r - p), u % Fk⟩, ⟨by
              have : u / Fk ≤ r := Nat.div_le_div_right (by omega)
              dsimp only [r] at *; omega, by omega, hxl⟩, by
              dsimp only
              have : r - p + (u / Fk - (r - p)) = u / Fk := by dsimp only [r] at *; omega
              rw [this]; omega⟩
          · right; exact ⟨⟨u / Fk - (r - p), u % Fk⟩, ⟨by
              have hle : u / Fk ≤ r := Nat.div_le_div_right (by omega)
              have hne : u / Fk ≠ r := by intro heq; rw [heq] at hdm; omega
              dsimp only [r] at *; omega, by omega, hx_lt⟩, by
              dsimp only
              have : r - p + (u / Fk - (r - p)) = u / Fk := by dsimp only [r] at *; omega
              rw [this]; omega⟩
      · rintro ((⟨⟨h, x⟩, ⟨hh, hx⟩, rfl⟩ | ⟨⟨q, x⟩, ⟨hq, hx1, hx2⟩, rfl⟩) | ⟨⟨q, x⟩, ⟨hq, hx1, hx2⟩, rfl⟩)
        · dsimp only at hh hx ⊢
          have h1 := Nat.mul_le_mul_right Fk (by omega : h + 1 ≤ r - p)
          rw [Nat.add_one_mul] at h1
          have h2 := Nat.mul_le_mul_right Fk (by omega : r - p ≤ r)
          omega
        · dsimp only at hq hx1 hx2 ⊢
          have h1 := Nat.mul_le_mul_right Fk (by omega : r - p + q ≤ r)
          omega
        · dsimp only at hq hx1 hx2 ⊢
          have h1 := Nat.mul_le_mul_right Fk (by omega : r - p + q + 1 ≤ r)
          rw [Nat.add_one_mul] at h1
          omega
    have hc_S0 : ∑ u ∈ S0, ((aperyYZ a1 Fk p u).2 : ℤ) =
        (Fk : ℤ) * ∑ h ∈ Finset.range (r - p), (h : ℤ) := by
      rw [Finset.sum_image (by
        intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, B0, Finset.mem_product, Finset.mem_range] at hb1 hb2
        dsimp only at heq
        have h1 : b1.1 = b2.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have hm := Nat.mul_le_mul_right Fk (by omega : b1.1 + 1 ≤ b2.1)
            rw [Nat.add_one_mul] at hm; omega
          · have hm := Nat.mul_le_mul_right Fk (by omega : b2.1 + 1 ≤ b1.1)
            rw [Nat.add_one_mul] at hm; omega
        exact Prod.ext h1 (by rw [h1] at heq; omega))]
      have hterm : ∀ b ∈ B0, ((aperyYZ a1 Fk p (b.1 * Fk + b.2)).2 : ℤ) = (b.1 : ℤ) := by
        intro b hb
        simp only [B0, Finset.mem_product, Finset.mem_range] at hb
        have hdiv : (b.1 * Fk + b.2) / Fk = b.1 := by
          have h1 : b.1 ≤ (b.1 * Fk + b.2) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
          have h2 : (b.1 * Fk + b.2) / Fk < b.1 + 1 := (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
          omega
        have h2 : (aperyYZ a1 Fk p (b.1 * Fk + b.2)).2 = b.1 := by
          unfold aperyYZ; dsimp only; rw [hdiv, if_pos hb.1]
        rw [h2]
      rw [Finset.sum_congr rfl hterm]
      dsimp only [B0]
      rw [Finset.sum_product]; dsimp only
      have hswap : ∑ h ∈ Finset.range (r - p), ∑ _ ∈ Finset.range Fk, (h : ℤ) =
          (Fk : ℤ) * ∑ h ∈ Finset.range (r - p), (h : ℤ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      exact hswap
    have hc_S1 : ∑ u ∈ S1, ((aperyYZ a1 Fk p u).2 : ℤ) =
        ((l : ℤ) + 1) * ∑ q ∈ Finset.range (p + 1), ((r : ℤ) - p + 2 * q) := by
      rw [Finset.sum_image (by
        intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, B1, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb1 hb2
        dsimp only at heq
        have h1 : r - p + b1.1 = r - p + b2.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have hm := Nat.mul_le_mul_right Fk (by omega : r - p + b1.1 + 1 ≤ r - p + b2.1)
            rw [Nat.add_one_mul] at hm; omega
          · have hm := Nat.mul_le_mul_right Fk (by omega : r - p + b2.1 + 1 ≤ r - p + b1.1)
            rw [Nat.add_one_mul] at hm; omega
        have h11 : b1.1 = b2.1 := by omega
        exact Prod.ext h11 (by rw [h11] at heq; omega))]
      have hterm : ∀ b ∈ B1, ((aperyYZ a1 Fk p ((r - p + b.1) * Fk + b.2)).2 : ℤ) = (r : ℤ) - p + 2 * b.1 := by
        intro b hb
        simp only [B1, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
        have hdiv : ((r - p + b.1) * Fk + b.2) / Fk = r - p + b.1 := by
          have h1 : r - p + b.1 ≤ ((r - p + b.1) * Fk + b.2) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
          have h2 : ((r - p + b.1) * Fk + b.2) / Fk < r - p + b.1 + 1 := (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
          omega
        have hmod : ((r - p + b.1) * Fk + b.2) % Fk = b.2 := by
          have := Nat.div_add_mod ((r - p + b.1) * Fk + b.2) Fk
          rw [hdiv, mul_comm] at this; omega
        have hnot : ¬ ((r - p + b.1) < (a1 - 1) / Fk - p) := by dsimp only [r]; omega
        have hle_l : b.2 ≤ (a1 - 1) % Fk := hb.2.2
        simp only [aperyYZ, hdiv, hmod, if_neg hnot, if_pos hle_l]
        have hsub : r - p + b.1 - ((a1 - 1) / Fk - p) = b.1 := by dsimp only [r]; omega
        rw [hsub]
        change ((r - p + 2 * b.1 : ℕ) : ℤ) = _
        push_cast [Nat.cast_sub (by omega : p ≤ r)]
        ring
      rw [Finset.sum_congr rfl hterm]
      dsimp only [B1]
      rw [Finset.sum_product]; dsimp only
      simp only [Finset.sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      push_cast; ring
    have hc_S2 : ∑ u ∈ S2, ((aperyYZ a1 Fk p u).2 : ℤ) =
        ((Fk : ℤ) - 1 - l) * ∑ q ∈ Finset.range p, ((r : ℤ) - p + 1 + 2 * q) := by
      rw [Finset.sum_image (by
        intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, B2, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hb1 hb2
        dsimp only at heq
        have h1 : r - p + b1.1 = r - p + b2.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have hm := Nat.mul_le_mul_right Fk (by omega : r - p + b1.1 + 1 ≤ r - p + b2.1)
            rw [Nat.add_one_mul] at hm; omega
          · have hm := Nat.mul_le_mul_right Fk (by omega : r - p + b2.1 + 1 ≤ r - p + b1.1)
            rw [Nat.add_one_mul] at hm; omega
        have h11 : b1.1 = b2.1 := by omega
        exact Prod.ext h11 (by rw [h11] at heq; omega))]
      have hterm : ∀ b ∈ B2, ((aperyYZ a1 Fk p ((r - p + b.1) * Fk + b.2)).2 : ℤ) = (r : ℤ) - p + 1 + 2 * b.1 := by
        intro b hb
        simp only [B2, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hb
        have hdiv : ((r - p + b.1) * Fk + b.2) / Fk = r - p + b.1 := by
          have h1 : r - p + b.1 ≤ ((r - p + b.1) * Fk + b.2) / Fk := (Nat.le_div_iff_mul_le hFk).mpr (by omega)
          have h2 : ((r - p + b.1) * Fk + b.2) / Fk < r - p + b.1 + 1 := (Nat.div_lt_iff_lt_mul hFk).mpr (by rw [Nat.add_one_mul]; omega)
          omega
        have hmod : ((r - p + b.1) * Fk + b.2) % Fk = b.2 := by
          have := Nat.div_add_mod ((r - p + b.1) * Fk + b.2) Fk
          rw [hdiv, mul_comm] at this; omega
        have hnot : ¬ ((r - p + b.1) < (a1 - 1) / Fk - p) := by dsimp only [r]; omega
        have hnot_l : ¬ (b.2 ≤ (a1 - 1) % Fk) := by dsimp only [l] at hb; omega
        simp only [aperyYZ, hdiv, hmod, if_neg hnot, if_neg hnot_l]
        have hsub : r - p + b.1 - ((a1 - 1) / Fk - p) = b.1 := by dsimp only [r]; omega
        rw [hsub]
        change ((r - p + 1 + 2 * b.1 : ℕ) : ℤ) = _
        push_cast [Nat.cast_sub (by omega : p ≤ r)]
        ring
      rw [Finset.sum_congr rfl hterm]
      dsimp only [B2]
      rw [Finset.sum_product]; dsimp only
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      push_cast [Nat.cast_sub (by omega : l + 1 ≤ Fk)]
      ring
    have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
    rw [hcov, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01, hc_S0, hc_S1, hc_S2]
    have hid : ∀ n : ℕ, (2 : ℤ) * ∑ x ∈ Finset.range n, (x : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hq : (∑ x ∈ Finset.range n, x * 2 : ℕ) = n * (n - 1) := by
          simpa [← Finset.sum_mul] using Finset.sum_range_id_mul_two n
        have hz : ((∑ x ∈ Finset.range n, x) * 2 : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by
          rw [← Finset.sum_mul] at hq
          exact_mod_cast hq
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hz
        linarith
    have hs1_q : ∑ q ∈ Finset.range (p + 1), ((r : ℤ) - p + 2 * q) = ((p : ℤ) + 1) * r := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have hq := hid (p + 1)
      push_cast at hq ⊢
      linarith
    have hs2_q : ∑ q ∈ Finset.range p, ((r : ℤ) - p + 1 + 2 * q) = (p : ℤ) * r := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have hq := hid p
      linarith
    have hs0_h := hid (r - p)
    push_cast [Nat.cast_sub (by omega : p ≤ r)] at hs0_h
    have ha_dmZ : (r : ℤ) * Fk + l = (a1 : ℤ) - 1 := by zify [ha1] at ha_dm; exact ha_dm
    rw [hs1_q, hs2_q]
    nlinarith only [hs0_h, ha_dmZ]
  have ha1_ne : (a1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1
  have hQ_all : (2 * a1 : ℚ) * ((∑ j : Fin a1, (aperyM a1 a2 a3 Fk p j : ℚ)) / (a1 : ℚ) - ((a1 : ℚ) - 1) / 2) =
      (a1 : ℚ) * (((a1 : ℚ) + 2 * p * Fk - 1) * a2 - a1 + 1) -
        (a1 : ℚ) * (2 * (r : ℚ) * a1 - ((r : ℚ) + p + 1) * ((r : ℚ) - p) * Fk) * Fk2 := by
    have hZ_sum : (2 : ℤ) * ∑ j : Fin a1, (aperyM a1 a2 a3 Fk p j : ℤ) =
        ((a1 : ℤ) + 2 * p * Fk - 1) * a1 * a2 -
          (2 * (r : ℤ) * a1 - ((r : ℤ) + p + 1) * ((r : ℤ) - p) * Fk) * a1 * Fk2 := by
      rw [hreidx, hsplit_YZ]
      linear_combination (a2 : ℤ) * hsum_u - (a1 : ℤ) * Fk2 * hsumZ
    have hZ_Q := congrArg (Int.cast (R := ℚ)) hZ_sum
    push_cast [Nat.cast_sub (by omega : p ≤ r)] at hZ_Q ⊢
    field_simp [ha1_ne]
    linarith
  field_simp [ha1_ne] at hQ_all ⊢
  linarith

theorem prove_claim_6 : claim_6 := by
  intro i k p hi hk r hp hnz
  have ha1 : 0 < Nat.fib i := fib_pos_of_pos (by omega)
  have ha2 : Nat.fib i ≤ Nat.fib (i + 2) := fib_mono (by omega)
  have ha2_2 : 2 * Nat.fib i < Nat.fib (i + 2) := fib_two_mul_lt i hi
  have hFk : 0 < Nat.fib k := fib_pos_of_pos (by omega)
  have hFk2 : 0 < Nat.fib (k - 2) := fib_pos_of_pos (by omega)
  have hFk_gt : Nat.fib (k - 2) < Nat.fib k := by
    have : k = (k - 2) + 2 := by omega
    conv_rhs => rw [this, Nat.fib_add_two]
    have := fib_pos_of_pos (n := k - 2 + 1) (by omega)
    omega
  have ha3_gt : Nat.fib i * Nat.fib (k - 2) < Nat.fib (i + k) := fib_shift_gt i k hi hk
  have hgcd : Nat.gcd (Nat.fib i) (Nat.fib (i + 2)) = 1 := fib_gcd_two_step i
  have hshift := fib_shift_id i k (by omega)
  have hr_nat : r = ((Nat.fib i - 1) / Nat.fib k : ℕ) := by
    dsimp [r]
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Nat.fib i), ← Int.natCast_ediv]
  have hp_nat : p ≤ (Nat.fib i - 1) / Nat.fib k := by
    have : (p : ℤ) ≤ (((Nat.fib i - 1) / Nat.fib k : ℕ) : ℤ) := by rw [← hr_nat]; exact hp
    exact_mod_cast this
  have hnz_nat : ¬ ((Nat.fib i - 1) / Nat.fib k = 0 ∧ p = 0) := by
    intro h0
    apply hnz
    ext <;> simp [hr_nat, h0.1, h0.2]
  have hAp := apery_triple_isAperySet ha1 ha2 ha2_2 hFk hFk2 hFk_gt ha3_gt hgcd hshift hp_nat
  have hAne : [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] ≠ [] := by simp
  have hApos : ∀ a ∈ [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)], 0 < a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ha1
    · exact by omega
    · exact fib_pos_of_pos (by omega)
  have hAle : ∀ a ∈ [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)],
      ([Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]).head! ≤ a := by
    intro a ha
    simp only [List.head!_cons, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · exact le_rfl
    · exact ha2
    · exact fib_mono (by omega)
  have hAgcd : ([Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]).foldr Nat.gcd 0 = 1 := by
    simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right]
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hc1 := (prove_claim_1 2 p 1 [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]
    (aperyM (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) (Nat.fib k) p)
    le_rfl le_rfl hAne hApos hAle hAgcd hAp).1
  have hc1' : pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] p =
      ((Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩
        (aperyM (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) (Nat.fib k) p) : ℕ) : ℤ) -
        (Nat.fib i : ℤ) := hc1
  have hsup := apery_triple_sup_gen ha1 hFk ha3_gt hgcd hshift hp_nat hnz_nat
  rw [hc1', hsup]
  let rn := (Nat.fib i - 1) / Nat.fib k
  let ln := (Nat.fib i - 1) % Nat.fib k
  have ha_dm : rn * Nat.fib k + ln = Nat.fib i - 1 := by
    have h := Nat.div_add_mod (Nat.fib i - 1) (Nat.fib k); rw [mul_comm] at h; exact h
  have hL_eq : ((ln * Nat.fib (i + 2) + (rn + p) * Nat.fib (i + k) : ℕ) : ℤ) - Nat.fib i =
      ((Nat.fib i : ℤ) - r * Nat.fib k - 1) * Nat.fib (i + 2) + (r + p) * Nat.fib (i + k) - Nat.fib i := by
    have hlZ : (ln : ℤ) = (Nat.fib i : ℤ) - r * Nat.fib k - 1 := by
      have : (rn : ℤ) * Nat.fib k + ln = (Nat.fib i : ℤ) - 1 := by
        zify [show 1 ≤ Nat.fib i by omega] at ha_dm; exact ha_dm
      rw [hr_nat]; linarith
    push_cast; rw [hlZ, ← hr_nat]
  have hR_eq : (((Nat.fib k - 1) * Nat.fib (i + 2) + (rn + p - 1) * Nat.fib (i + k) : ℕ) : ℤ) - Nat.fib i =
      ((Nat.fib k : ℤ) - 1) * Nat.fib (i + 2) + (r + p - 1) * Nat.fib (i + k) - Nat.fib i := by
    have hrp : 1 ≤ rn + p := by omega
    push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.fib k), Nat.cast_sub hrp]
    rw [hr_nat]
  have hdiff : ((ln * Nat.fib (i + 2) + (rn + p) * Nat.fib (i + k) : ℕ) : ℤ) -
      (((Nat.fib k - 1) * Nat.fib (i + 2) + (rn + p - 1) * Nat.fib (i + k) : ℕ) : ℤ) =
      ((Nat.fib i : ℤ) - r * Nat.fib k) * Nat.fib (i + 2) - (Nat.fib (k - 2) : ℤ) * Nat.fib i := by
    have hlZ : (ln : ℤ) = (Nat.fib i : ℤ) - r * Nat.fib k - 1 := by
      have : (rn : ℤ) * Nat.fib k + ln = (Nat.fib i : ℤ) - 1 := by
        zify [show 1 ≤ Nat.fib i by omega] at ha_dm; exact ha_dm
      rw [hr_nat]; linarith
    have hrp : 1 ≤ rn + p := by omega
    push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.fib k), Nat.cast_sub hrp]
    rw [hlZ, hshift]
    ring
  split_ifs with hcond
  · rw [← hL_eq]
    congr 1
    exact_mod_cast max_eq_left (by omega : (Nat.fib k - 1) * Nat.fib (i + 2) + (rn + p - 1) * Nat.fib (i + k) ≤
      ln * Nat.fib (i + 2) + (rn + p) * Nat.fib (i + k))
  · rw [← hR_eq]
    congr 1
    exact_mod_cast max_eq_right (by omega : ln * Nat.fib (i + 2) + (rn + p) * Nat.fib (i + k) ≤
      (Nat.fib k - 1) * Nat.fib (i + 2) + (rn + p - 1) * Nat.fib (i + k))

theorem prove_claim_15 : claim_15 := by
  intro i k p hi hk r hp
  have ha1 : 0 < Nat.fib i := fib_pos_of_pos (by omega)
  have ha2 : Nat.fib i ≤ Nat.fib (i + 2) := fib_mono (by omega)
  have ha2_2 : 2 * Nat.fib i < Nat.fib (i + 2) := fib_two_mul_lt i hi
  have hFk : 0 < Nat.fib k := fib_pos_of_pos (by omega)
  have hFk2 : 0 < Nat.fib (k - 2) := fib_pos_of_pos (by omega)
  have hFk_gt : Nat.fib (k - 2) < Nat.fib k := by
    have : k = (k - 2) + 2 := by omega
    conv_rhs => rw [this, Nat.fib_add_two]
    have := fib_pos_of_pos (n := k - 2 + 1) (by omega)
    omega
  have ha3_gt : Nat.fib i * Nat.fib (k - 2) < Nat.fib (i + k) := fib_shift_gt i k hi hk
  have hgcd : Nat.gcd (Nat.fib i) (Nat.fib (i + 2)) = 1 := fib_gcd_two_step i
  have hshift := fib_shift_id i k (by omega)
  have hp_nat : p ≤ (Nat.fib i - 1) / Nat.fib k := by
    dsimp only [r] at hp
    exact_mod_cast hp
  have hAp := apery_triple_isAperySet ha1 ha2 ha2_2 hFk hFk2 hFk_gt ha3_gt hgcd hshift hp_nat
  have hAne : [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] ≠ [] := by simp
  have hApos : ∀ a ∈ [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)], 0 < a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ha1
    · exact by omega
    · exact fib_pos_of_pos (by omega)
  have hAle : ∀ a ∈ [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)],
      ([Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]).head! ≤ a := by
    intro a ha
    simp only [List.head!_cons, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · exact le_rfl
    · exact ha2
    · exact fib_mono (by omega)
  have hAgcd : ([Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]).foldr Nat.gcd 0 = 1 := by
    simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right]
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hc1 := (prove_claim_1 2 p 1 [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]
    (aperyM (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) (Nat.fib k) p)
    le_rfl le_rfl hAne hApos hAle hAgcd hAp).2
  have hc1' : (pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] p : ℚ) =
      (∑ j : Fin (Nat.fib i), (aperyM (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) (Nat.fib k) p j : ℚ)) /
        (Nat.fib i : ℚ) - ((Nat.fib i : ℚ) - 1) / 2 := hc1
  have hsum := apery_triple_sum (a1 := Nat.fib i) (a2 := Nat.fib (i + 2)) (a3 := Nat.fib (i + k))
    (Fk := Nat.fib k) (Fk2 := Nat.fib (k - 2)) (p := p) ha1 hFk hgcd hshift hp_nat
  rw [hc1', hsum]

theorem prove_claim_11 : claim_11 := by
  intro i k p hi hk r hp hnz
  have ha1 : 0 < luc i := luc_pos i
  have ha2 : luc i ≤ luc (i + 2) := luc_mono (by omega) (by omega)
  have ha2_2 : 2 * luc i < luc (i + 2) := luc_two_mul_lt i hi
  have hFk : 0 < Nat.fib k := fib_pos_of_pos (by omega)
  have hFk2 : 0 < Nat.fib (k - 2) := fib_pos_of_pos (by omega)
  have hFk_gt : Nat.fib (k - 2) < Nat.fib k := by
    have : k = (k - 2) + 2 := by omega
    conv_rhs => rw [this, Nat.fib_add_two]
    have := fib_pos_of_pos (n := k - 2 + 1) (by omega)
    omega
  have ha3_gt : luc i * Nat.fib (k - 2) < luc (i + k) := luc_shift_gt i k hi hk
  have hgcd : Nat.gcd (luc i) (luc (i + 2)) = 1 := luc_gcd_two_step i
  have hshift := luc_shift_id i k (by omega)
  have hr_nat : r = ((luc i - 1) / Nat.fib k : ℕ) := by
    dsimp [r]
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ luc i), ← Int.natCast_ediv]
  have hp_nat : p ≤ (luc i - 1) / Nat.fib k := by
    have : (p : ℤ) ≤ (((luc i - 1) / Nat.fib k : ℕ) : ℤ) := by rw [← hr_nat]; exact hp
    exact_mod_cast this
  have hnz_nat : ¬ ((luc i - 1) / Nat.fib k = 0 ∧ p = 0) := by
    intro h0
    apply hnz
    ext <;> simp [hr_nat, h0.1, h0.2]
  have hAp := apery_triple_isAperySet ha1 ha2 ha2_2 hFk hFk2 hFk_gt ha3_gt hgcd hshift hp_nat
  have hAne : [luc i, luc (i + 2), luc (i + k)] ≠ [] := by simp
  have hApos : ∀ a ∈ [luc i, luc (i + 2), luc (i + k)], 0 < a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact luc_pos _
  have hAle : ∀ a ∈ [luc i, luc (i + 2), luc (i + k)],
      ([luc i, luc (i + 2), luc (i + k)]).head! ≤ a := by
    intro a ha
    simp only [List.head!_cons, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · exact le_rfl
    · exact ha2
    · exact luc_mono (by omega) (by omega)
  have hAgcd : ([luc i, luc (i + 2), luc (i + k)]).foldr Nat.gcd 0 = 1 := by
    simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right]
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hc1 := (prove_claim_1 2 p 1 [luc i, luc (i + 2), luc (i + k)]
    (aperyM (luc i) (luc (i + 2)) (luc (i + k)) (Nat.fib k) p)
    le_rfl le_rfl hAne hApos hAle hAgcd hAp).1
  have hc1' : pFrob [luc i, luc (i + 2), luc (i + k)] p =
      ((Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩
        (aperyM (luc i) (luc (i + 2)) (luc (i + k)) (Nat.fib k) p) : ℕ) : ℤ) -
        (luc i : ℤ) := hc1
  have hsup := apery_triple_sup_gen ha1 hFk ha3_gt hgcd hshift hp_nat hnz_nat
  rw [hc1', hsup]
  let rn := (luc i - 1) / Nat.fib k
  let ln := (luc i - 1) % Nat.fib k
  have ha_dm : rn * Nat.fib k + ln = luc i - 1 := by
    have h := Nat.div_add_mod (luc i - 1) (Nat.fib k); rw [mul_comm] at h; exact h
  have hL_eq : ((ln * luc (i + 2) + (rn + p) * luc (i + k) : ℕ) : ℤ) - luc i =
      ((luc i : ℤ) - r * Nat.fib k - 1) * luc (i + 2) + (r + p) * luc (i + k) - luc i := by
    have hlZ : (ln : ℤ) = (luc i : ℤ) - r * Nat.fib k - 1 := by
      have : (rn : ℤ) * Nat.fib k + ln = (luc i : ℤ) - 1 := by
        zify [show 1 ≤ luc i by omega] at ha_dm; exact ha_dm
      rw [hr_nat]; linarith
    push_cast; rw [hlZ, ← hr_nat]
  have hR_eq : (((Nat.fib k - 1) * luc (i + 2) + (rn + p - 1) * luc (i + k) : ℕ) : ℤ) - luc i =
      ((Nat.fib k : ℤ) - 1) * luc (i + 2) + (r + p - 1) * luc (i + k) - luc i := by
    have hrp : 1 ≤ rn + p := by omega
    push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.fib k), Nat.cast_sub hrp]
    rw [hr_nat]
  have hdiff : ((ln * luc (i + 2) + (rn + p) * luc (i + k) : ℕ) : ℤ) -
      (((Nat.fib k - 1) * luc (i + 2) + (rn + p - 1) * luc (i + k) : ℕ) : ℤ) =
      ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) - (Nat.fib (k - 2) : ℤ) * luc i := by
    have hlZ : (ln : ℤ) = (luc i : ℤ) - r * Nat.fib k - 1 := by
      have : (rn : ℤ) * Nat.fib k + ln = (luc i : ℤ) - 1 := by
        zify [show 1 ≤ luc i by omega] at ha_dm; exact ha_dm
      rw [hr_nat]; linarith
    have hrp : 1 ≤ rn + p := by omega
    push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.fib k), Nat.cast_sub hrp]
    rw [hlZ, hshift]
    ring
  split_ifs with hcond
  · rw [← hL_eq]
    congr 1
    exact_mod_cast max_eq_left (by omega : (Nat.fib k - 1) * luc (i + 2) + (rn + p - 1) * luc (i + k) ≤
      ln * luc (i + 2) + (rn + p) * luc (i + k))
  · rw [← hR_eq]
    congr 1
    exact_mod_cast max_eq_right (by omega : ln * luc (i + 2) + (rn + p) * luc (i + k) ≤
      (Nat.fib k - 1) * luc (i + 2) + (rn + p - 1) * luc (i + k))

theorem prove_claim_2 : claim_2 := by
  intro i k hi hk r
  have ha1 : 0 < luc i := luc_pos i
  have ha2 : luc i ≤ luc (i + 2) := luc_mono (by omega) (by omega)
  have ha2_2 : 2 * luc i < luc (i + 2) := luc_two_mul_lt i hi
  have hFk : 0 < Nat.fib k := fib_pos_of_pos (by omega)
  have hFk2 : 0 < Nat.fib (k - 2) := fib_pos_of_pos (by omega)
  have hFk_gt : Nat.fib (k - 2) < Nat.fib k := by
    have : k = (k - 2) + 2 := by omega
    conv_rhs => rw [this, Nat.fib_add_two]
    have := fib_pos_of_pos (n := k - 2 + 1) (by omega)
    omega
  have ha3_gt : luc i * Nat.fib (k - 2) < luc (i + k) := luc_shift_gt i k hi hk
  have hgcd : Nat.gcd (luc i) (luc (i + 2)) = 1 := luc_gcd_two_step i
  have hshift := luc_shift_id i k (by omega)
  have hr_nat : r = ((luc i - 1) / Nat.fib k : ℕ) := by
    dsimp [r]
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ luc i), ← Int.natCast_ediv]
  by_cases hr0 : r = 0
  · have hrn0 : (luc i - 1) / Nat.fib k = 0 := by
      have : (((luc i - 1) / Nat.fib k : ℕ) : ℤ) = 0 := by rw [← hr_nat, hr0]
      exact_mod_cast this
    have hAp := apery_triple_isAperySet ha1 ha2 ha2_2 hFk hFk2 hFk_gt ha3_gt hgcd hshift (p := 0) (by omega)
    have hAne : [luc i, luc (i + 2), luc (i + k)] ≠ [] := by simp
    have hApos : ∀ a ∈ [luc i, luc (i + 2), luc (i + k)], 0 < a := by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact luc_pos _
    have hAle : ∀ a ∈ [luc i, luc (i + 2), luc (i + k)],
        ([luc i, luc (i + 2), luc (i + k)]).head! ≤ a := by
      intro a ha; simp only [List.head!_cons, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · exact le_rfl
      · exact ha2
      · exact luc_mono (by omega) (by omega)
    have hAgcd : ([luc i, luc (i + 2), luc (i + k)]).foldr Nat.gcd 0 = 1 := by
      simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right]
      apply Nat.eq_one_of_dvd_one
      rw [← hgcd]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hc1 := (prove_claim_1 2 0 1 [luc i, luc (i + 2), luc (i + k)]
      (aperyM (luc i) (luc (i + 2)) (luc (i + k)) (Nat.fib k) 0)
      le_rfl le_rfl hAne hApos hAle hAgcd hAp).1
    have hc1' : pFrob [luc i, luc (i + 2), luc (i + k)] 0 =
        ((Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩
          (aperyM (luc i) (luc (i + 2)) (luc (i + k)) (Nat.fib k) 0) : ℕ) : ℤ) -
          (luc i : ℤ) := hc1
    have hsup := apery_triple_sup_r0 (a1 := luc i) (a2 := luc (i + 2)) (a3 := luc (i + k))
      ha1 hFk hgcd hrn0
    rw [hc1', hsup, if_pos (Or.inl hr0), hr0]
    push_cast [Nat.cast_sub (by omega : 1 ≤ luc i)]
    ring
  · have hr1 : 1 ≤ r := by
      have : 0 ≤ r := by rw [hr_nat]; exact Int.natCast_nonneg _
      omega
    have hc11 := prove_claim_11 i k 0 hi hk (by omega) (by intro h; exact hr0 (congrArg Prod.fst h))
    rw [hc11]
    have hne : ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) ≠ (Nat.fib (k - 2) : ℤ) * luc i := by
      intro heq
      have hdvd : (luc i : ℤ) ∣ ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) :=
        ⟨Nat.fib (k - 2), by linarith⟩
      have hcop : IsCoprime (luc i : ℤ) (luc (i + 2) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]; simpa using hgcd
      have hd1 : (luc i : ℤ) ∣ (luc i : ℤ) - r * Nat.fib k := hcop.dvd_of_dvd_mul_right hdvd
      have hpos_rem : 0 < (luc i : ℤ) - r * Nat.fib k := by
        have hdm : ((luc i - 1) / Nat.fib k) * Nat.fib k ≤ luc i - 1 := Nat.div_mul_le_self _ _
        have : r * Nat.fib k ≤ (luc i : ℤ) - 1 := by
          rw [hr_nat]
          zify [show 1 ≤ luc i by omega] at hdm ⊢
          exact hdm
        linarith
      have hlt_rem : (luc i : ℤ) - r * Nat.fib k < luc i := by
        have : 1 ≤ r * Nat.fib k := by nlinarith
        linarith
      have hle_div := Int.le_of_dvd hpos_rem hd1
      linarith
    have h_iff : (r = 0 ∨ 1 ≤ r ∧ ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) > (Nat.fib (k - 2) : ℤ) * luc i) ↔
        ((luc i : ℤ) - r * Nat.fib k) * luc (i + 2) ≥ (Nat.fib (k - 2) : ℤ) * luc i := by
      constructor
      · rintro (h0 | ⟨_, hgt⟩)
        · exact absurd h0 hr0
        · exact le_of_lt hgt
      · intro hge
        right
        exact ⟨hr1, lt_of_le_of_ne hge hne.symm⟩
    split_ifs with h1 h2 h3
    · push_cast; dsimp only [r] at *
      linear_combination ((↑(luc i) - 1) / ↑(Nat.fib k)) * hshift
    · exact absurd (h_iff.mpr h1) h2
    · exact absurd (h_iff.mp h3) h1
    · push_cast; dsimp only [r] at *
      linear_combination (((↑(luc i) - 1) / ↑(Nat.fib k) - 1) * hshift)

private def aperyYZ_p1_r0 (a1 Fk u : ℕ) : ℕ × ℕ :=
  if a1 + u < Fk then (a1 + u, 0) else (a1 + u - Fk, 1)

private def aperyM_p1_r0 (a1 a2 a3 Fk : ℕ) (j : Fin a1) : ℕ :=
  let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
  let u := (j.val * invA2 + (a1 - Fk % a1)) % a1
  -- Wait: use p = 0 shift for Z=0 (u_shift = (j.val * invA2) % a1) vs (a1 + u) mod a1 = u!
  -- Wait: for aperyYZ_p1_r0, Y_u + Z_u * Fk = a1 + u ≡ u (mod a1)! So invA2 * j.val % a1 directly matches!
  let u0 := (j.val * invA2) % a1
  let yz := aperyYZ_p1_r0 a1 Fk u0
  yz.1 * a2 + yz.2 * a3

private lemma aperyM_p1_r0_eq (a1 a2 a3 Fk : ℕ) (j : Fin a1) :
    aperyM_p1_r0 a1 a2 a3 Fk j =
      (aperyYZ_p1_r0 a1 Fk ((j.val * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat) % a1)).1 * a2 +
      (aperyYZ_p1_r0 a1 Fk ((j.val * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat) % a1)).2 * a3 := rfl

private lemma apery_p1_r0_isAperySet {a1 a2 a3 Fk Fk2 : ℕ}
    (ha1 : 0 < a1) (ha2 : a1 ≤ a2) (ha2_2 : 2 * a1 < a2) (hFk : a1 ≤ Fk)
    (hFk2 : 0 < Fk2) (ha3_pos : 0 < a3) (hFk2_a2 : Fk < 2 * a1 → Fk2 < a2) (hgcd : Nat.gcd a1 a2 = 1)
    (hshift : (a3 : ℤ) = (a2 : ℤ) * Fk - (a1 : ℤ) * Fk2)
    (hy_bnd : min (Fk - 1) (2 * a1 - 1) * Fk2 < a3 ∨ (2 * a1 - 1) * a2 < a3) :
    IsAperySet [a1, a2, a3] 1 (aperyM_p1_r0 a1 a2 a3 Fk) := by
  have ha2_pos : 0 < a2 := by omega
  intro j
  let invA2 := (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat
  let u := (j.val * invA2) % a1
  have hu_lt : u < a1 := Nat.mod_lt _ ha1
  let Yu := (aperyYZ_p1_r0 a1 Fk u).1
  let Zu := (aperyYZ_p1_r0 a1 Fk u).2
  have hYZ_sum : Yu + Zu * Fk = a1 + u := by
    unfold aperyYZ_p1_r0 at *
    dsimp [Yu, Zu, aperyYZ_p1_r0]
    split_ifs with hlt
    · omega
    · omega
  have hY_lt_Fk : Yu < Fk := by
    unfold aperyYZ_p1_r0 at *
    dsimp [Yu, aperyYZ_p1_r0]
    split_ifs with hlt <;> omega
  have hY_le_min : Yu ≤ min (Fk - 1) (2 * a1 - 1) := by
    unfold aperyYZ_p1_r0 at *
    dsimp [Yu, aperyYZ_p1_r0]
    split_ifs with hlt <;> omega
  have hZ_le_1 : Zu ≤ 1 := by
    unfold aperyYZ_p1_r0 at *
    dsimp [Zu, aperyYZ_p1_r0]
    split_ifs <;> omega
  have hZu_fk2 : Zu * Fk2 < a2 := by
    unfold aperyYZ_p1_r0 at *
    dsimp [Zu, aperyYZ_p1_r0]
    split_ifs with hlt
    · simpa using ha2_pos
    · have := hFk2_a2 (by omega)
      omega
  have hm_eq : aperyM_p1_r0 a1 a2 a3 Fk j = Yu * a2 + Zu * a3 := rfl
  have hm_mod : aperyM_p1_r0 a1 a2 a3 Fk j % a1 = j.val := by
    have hu0 := apery_triple_j_roundtrip (a1 := a1) (a2 := a2) (Fk := Fk) (p := 0) ha1 hgcd j.val j.isLt
    simp only [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_zero] at hu0
    have hadd_mod : (u * a2) % a1 = j.val := by
      have hdm := Nat.div_add_mod (j.val * invA2) a1
      have : (j.val * invA2) * a2 = (u + (j.val * invA2 / a1) * a1) * a2 := by dsimp [u]; nlinarith
      have h1 : (((u + (j.val * invA2 / a1) * a1) * a2) % a1) = (u * a2) % a1 := by
        rw [add_mul, mul_right_comm _ a1 a2, Nat.add_mul_mod_self_right]
      have h2 := apery_triple_invA2 ha1 hgcd j.val j.isLt
      rw [← this, h2] at h1
      exact h1.symm
    have hZ_congr : ((Yu * a2 + Zu * a3 : ℕ) : ℤ) % (a1 : ℤ) = (j.val : ℤ) := by
      calc ((Yu * a2 + Zu * a3 : ℕ) : ℤ) % (a1 : ℤ)
          = ((Yu : ℤ) * a2 + (Zu : ℤ) * ((a2 : ℤ) * Fk - (a1 : ℤ) * Fk2)) % (a1 : ℤ) := by
            push_cast; rw [hshift]
        _ = ((((Yu + Zu * Fk : ℕ) : ℤ) * a2) + (a1 : ℤ) * (-(Zu : ℤ) * Fk2)) % (a1 : ℤ) := by
            push_cast; ring_nf
        _ = (((Yu + Zu * Fk : ℕ) : ℤ) * a2) % (a1 : ℤ) := Int.add_mul_emod_self_left _ _ _
        _ = ((((u + 1 * a1 : ℕ) : ℤ) * a2)) % (a1 : ℤ) := by rw [hYZ_sum, add_comm a1 u]; simp
        _ = ((u : ℤ) * a2 + (a1 : ℤ) * a2) % (a1 : ℤ) := by push_cast; ring_nf
        _ = ((u : ℤ) * a2) % (a1 : ℤ) := Int.add_mul_emod_self_left _ _ _
        _ = (j.val : ℤ) := by exact_mod_cast hadd_mod
    rw [hm_eq]
    exact_mod_cast hZ_congr
  refine ⟨hm_mod, ?_⟩
  rw [if_neg (by simp)]
  have hm_pos : 0 < aperyM_p1_r0 a1 a2 a3 Fk j := by
    rw [hm_eq]
    nlinarith
  have hrep_2 : 2 ≤ repCount [a1, a2, a3] (aperyM_p1_r0 a1 a2 a3 Fk j) := by
    rw [repCount_triple_eq_card ha1 ha2_pos ha3_pos, hm_eq]
    have hx_valid : a1 * (a2 - Zu * Fk2) + a2 * u + a3 * 0 = Yu * a2 + Zu * a3 := by
      have hz : ((a1 * (a2 - Zu * Fk2) + a2 * u + a3 * 0 : ℕ) : ℤ) = ((Yu * a2 + Zu * a3 : ℕ) : ℤ) := by
        have hle : Zu * Fk2 ≤ a2 := le_of_lt hZu_fk2
        push_cast [Nat.cast_sub hle]
        have : (Yu : ℤ) + Zu * Fk = a1 + u := by exact_mod_cast hYZ_sum
        rw [hshift]; linear_combination -(a2 : ℤ) * this
      exact_mod_cast hz
    have h1x : a2 - Zu * Fk2 < (Yu * a2 + Zu * a3) / a1 + 1 := by
      have hdiv : a2 - Zu * Fk2 ≤ (Yu * a2 + Zu * a3) / a1 := (Nat.le_div_iff_mul_le ha1).mpr (by
        rw [mul_comm, ← hx_valid]; exact Nat.le_add_right _ _)
      omega
    have h1y : u < (Yu * a2 + Zu * a3) / a2 + 1 := by
      have hdiv : u ≤ (Yu * a2 + Zu * a3) / a2 := (Nat.le_div_iff_mul_le ha2_pos).mpr (by
        rw [mul_comm, ← hx_valid]; omega)
      omega
    have h1z : 0 < (Yu * a2 + Zu * a3) / a3 + 1 := Nat.zero_lt_succ _
    have h0x : 0 < (Yu * a2 + Zu * a3) / a1 + 1 := Nat.zero_lt_succ _
    have h0y : Yu < (Yu * a2 + Zu * a3) / a2 + 1 := by
      have hdiv : Yu ≤ (Yu * a2 + Zu * a3) / a2 := (Nat.le_div_iff_mul_le ha2_pos).mpr (Nat.le_add_right _ _)
      omega
    have h0z : Zu < (Yu * a2 + Zu * a3) / a3 + 1 := by
      have hdiv : Zu ≤ (Yu * a2 + Zu * a3) / a3 := (Nat.le_div_iff_mul_le ha3_pos).mpr (by
        rw [mul_comm]; exact Nat.le_add_left _ _)
      omega
    let p0 : Fin ((Yu * a2 + Zu * a3) / a1 + 1) × Fin ((Yu * a2 + Zu * a3) / a2 + 1) ×
        Fin ((Yu * a2 + Zu * a3) / a3 + 1) := ⟨⟨0, h0x⟩, ⟨Yu, h0y⟩, ⟨Zu, h0z⟩⟩
    let p1 : Fin ((Yu * a2 + Zu * a3) / a1 + 1) × Fin ((Yu * a2 + Zu * a3) / a2 + 1) ×
        Fin ((Yu * a2 + Zu * a3) / a3 + 1) := ⟨⟨a2 - Zu * Fk2, h1x⟩, ⟨u, h1y⟩, ⟨0, h1z⟩⟩
    have hne : p0 ≠ p1 := by
      intro h
      have hx := congrArg (fun p => p.1.val) h
      dsimp [p0, p1] at hx
      have : 1 ≤ a2 - Zu * Fk2 := by omega
      omega
    let S := Finset.univ.filter (fun q : Fin ((Yu * a2 + Zu * a3) / a1 + 1) ×
      Fin ((Yu * a2 + Zu * a3) / a2 + 1) × Fin ((Yu * a2 + Zu * a3) / a3 + 1) =>
      a1 * q.1.val + a2 * q.2.1.val + a3 * q.2.2.val = Yu * a2 + Zu * a3)
    change 2 ≤ S.card
    have hm0 : p0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p0, mul_comm]⟩
    have hm1 : p1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [p1] using hx_valid⟩
    have hsub : ({p0, p1} : Finset _).card ≤ S.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hm0, Finset.singleton_subset_iff.mpr hm1⟩)
    rw [Finset.card_pair hne] at hsub
    exact hsub
  have hm_sub_le : a1 ≤ aperyM_p1_r0 a1 a2 a3 Fk j →
      repCount [a1, a2, a3] (aperyM_p1_r0 a1 a2 a3 Fk j - a1) ≤ 1 := by
    intro hm_a1
    rw [repCount_triple_eq_card ha1 ha2_pos ha3_pos]
    rw [Finset.card_le_one]
    intro q1 hq1 q2 hq2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    have hsub_char : ∀ (X Y Z : ℕ), a1 * X + a2 * Y + a3 * Z = aperyM_p1_r0 a1 a2 a3 Fk j - a1 →
        X = a2 - Zu * Fk2 - 1 ∧ Y = u ∧ Z = 0 := by
      intro X Y Z heq
      have hm_sub : a1 * (X + 1) + a2 * Y + a3 * Z = Yu * a2 + Zu * a3 := by
        rw [mul_add, mul_one, ← hm_eq]; omega
      have hZ_eq : ((Y + Z * Fk : ℤ) - (Yu + Zu * Fk)) * a2 = (((Z : ℤ) - Zu) * Fk2 - ((X : ℤ) + 1)) * a1 := by
        have := congrArg (Nat.cast (R := ℤ)) hm_sub
        push_cast at this
        rw [hshift] at this
        linarith
      have hdvd : (a1 : ℤ) ∣ ((Y + Z * Fk : ℤ) - (Yu + Zu * Fk)) := by
        have hcop : IsCoprime (a1 : ℤ) (a2 : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]; simpa using hgcd
        exact hcop.dvd_of_dvd_mul_right ⟨((Z : ℤ) - Zu) * Fk2 - ((X : ℤ) + 1), by rw [mul_comm (a1 : ℤ)]; exact hZ_eq⟩
      obtain ⟨M, hM⟩ := hdvd
      have hYZ_M : (Y + Z * Fk : ℤ) = (Yu + Zu * Fk : ℤ) + M * a1 := by linarith
      have hX_M : (X : ℤ) + 1 = ((Z : ℤ) - Zu) * Fk2 - M * a2 := by
        have h1 : (M * a1) * a2 = (((Z : ℤ) - Zu) * Fk2 - ((X : ℤ) + 1)) * a1 := by
          rw [mul_comm M (a1 : ℤ), ← hM]; exact hZ_eq
        have ha1Z : (a1 : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1
        have h2 : M * a2 = ((Z : ℤ) - Zu) * Fk2 - ((X : ℤ) + 1) := mul_right_cancel₀ ha1Z (by linarith)
        linarith
      have hM_le : M ≤ 0 := by
        by_contra hM_pos
        have hM1 : 1 ≤ M := by omega
        rcases hy_bnd with hmin | hbig
        · have hZFk : ((Z : ℤ) - Zu) * Fk ≤ Yu + M * a1 := by
            linarith only [hYZ_M, show (0 : ℤ) ≤ Y by positivity]
          have h1_XM : M * (a2 : ℤ) ≤ ((Z : ℤ) - Zu) * Fk2 := by
            linarith only [hX_M, show (0 : ℤ) ≤ X by positivity]
          have hXM : M * (Fk * a2 : ℤ) ≤ ((Z : ℤ) - Zu) * Fk * Fk2 := by
            nlinarith only [h1_XM, show (0 : ℤ) ≤ Fk by positivity]
          have hFa : (Fk : ℤ) * a2 = (a3 : ℤ) + (a1 : ℤ) * Fk2 := by linarith [hshift]
          have h2_XM : ((Z : ℤ) - Zu) * Fk * Fk2 ≤ (Yu + M * a1) * Fk2 :=
            mul_le_mul_of_nonneg_right hZFk (by positivity)
          have hbad : M * (a3 : ℤ) ≤ (Yu : ℤ) * Fk2 := by
            have hd1 : M * (Fk * a2 : ℤ) = M * a3 + M * a1 * Fk2 := by rw [hFa]; ring
            have hd2 : ((Yu : ℤ) + M * a1) * Fk2 = (Yu : ℤ) * Fk2 + M * a1 * Fk2 := by ring
            linarith only [hXM, h2_XM, hd1, hd2]
          have ha3Z : ((min (Fk - 1) (2 * a1 - 1) : ℕ) : ℤ) * Fk2 < (a3 : ℤ) := by exact_mod_cast hmin
          have hY_Z : (Yu : ℤ) ≤ ((min (Fk - 1) (2 * a1 - 1) : ℕ) : ℤ) := by exact_mod_cast hY_le_min
          have hMa : (a3 : ℤ) ≤ M * a3 := le_mul_of_one_le_left (by positivity) hM1
          have hYF : (Yu : ℤ) * Fk2 ≤ ((min (Fk - 1) (2 * a1 - 1) : ℕ) : ℤ) * Fk2 :=
            mul_le_mul_of_nonneg_right hY_Z (by positivity)
          linarith only [hbad, hMa, hYF, ha3Z]
        · have hZ0 : Z = 0 := by
            by_contra hZp
            have : 1 ≤ Z := by omega
            have hle_big : Yu * a2 + Zu * a3 ≤ (2 * a1 - 1) * a2 := by
              unfold aperyYZ_p1_r0 at *
              dsimp [Yu, Zu, aperyYZ_p1_r0] at *
              split_ifs with hlt
              · dsimp only
                simp only [zero_mul, add_zero]
                exact Nat.mul_le_mul_right a2 (by omega)
              · have ha3_lt : a3 < Fk * a2 := by
                  have : (a3 : ℤ) < Fk * a2 := by linarith [hshift, show (0 : ℤ) < a1 * Fk2 by positivity]
                  exact_mod_cast this
                have h2 : Fk ≤ a1 + u := by omega
                have h3 : (a1 + u - Fk) * a2 + a3 < (a1 + u) * a2 := by
                  have hFk_le : a1 + u - Fk + Fk = a1 + u := by omega
                  have := congrArg (· * a2) hFk_le
                  rw [add_mul] at this
                  omega
                have h4 : (a1 + u) * a2 ≤ (2 * a1 - 1) * a2 := Nat.mul_le_mul_right a2 (by omega)
                omega
            have hle1 : a2 * Y + a3 * Z ≤ Yu * a2 + Zu * a3 := by nlinarith only [hm_sub]
            have hle2 : a3 ≤ a3 * Z := by
              simpa [mul_comm] using Nat.mul_le_mul_right a3 (by omega : 1 ≤ Z)
            have hle3 : a3 ≤ (2 * a1 - 1) * a2 :=
              le_trans (le_trans hle2 (Nat.le_add_left _ _)) (le_trans hle1 hle_big)
            exact absurd hle3 (not_le_of_gt hbig)
          subst hZ0
          rw [Nat.cast_zero, zero_sub] at hX_M
          have hXM0 : M * (a2 : ℤ) ≤ (-(Zu : ℤ)) * Fk2 := by
            linarith only [hX_M, show (0 : ℤ) ≤ X by positivity]
          have hnonpos : (-(Zu : ℤ)) * Fk2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
          have hMa : (a2 : ℤ) ≤ M * a2 := le_mul_of_one_le_left (by positivity) hM1
          linarith only [hXM0, hnonpos, hMa, show (0 : ℤ) < a2 by exact_mod_cast ha2_pos]
      have hM_ge : -1 ≤ M := by
        by_contra hM_lt
        have hM2 : M ≤ -2 := by omega
        have hMa : M * (a1 : ℤ) ≤ -2 * a1 := by nlinarith only [hM2, show (0 : ℤ) ≤ a1 by positivity]
        have hbound : (Yu : ℤ) + Zu * Fk ≤ 2 * a1 - 1 := by
          have : (Yu : ℤ) + Zu * Fk = a1 + u := by exact_mod_cast hYZ_sum
          linarith only [this, show (u : ℤ) < a1 by exact_mod_cast hu_lt]
        linarith only [hYZ_M, hMa, hbound, show (0 : ℤ) ≤ Y by positivity, show (0 : ℤ) ≤ Z * Fk by positivity]
      rcases (by omega : M = 0 ∨ M = -1) with rfl | rfl
      · exfalso
        have h1 : Y + Z * Fk = a1 + u := by
          exact_mod_cast (by
            linarith only [hYZ_M, show (Yu : ℤ) + Zu * Fk = a1 + u by exact_mod_cast hYZ_sum] :
            (Y : ℤ) + Z * Fk = a1 + u)
        have hX0 : (X : ℤ) + 1 = ((Z : ℤ) - Zu) * Fk2 := by linarith only [hX_M]
        have hZ_gt : Zu < Z := by
          by_contra hle
          have hleZ : (Z : ℤ) - Zu ≤ 0 := by omega
          have hnp : ((Z : ℤ) - Zu) * Fk2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hleZ (by positivity)
          linarith only [hX0, hnp, show (0 : ℤ) ≤ X by positivity]
        by_cases hlt : a1 + u < Fk
        · have hZu0 : Zu = 0 := by dsimp [Zu, aperyYZ_p1_r0]; rw [if_pos hlt]
          have hZ1 : 1 ≤ Z := by omega
          exact not_le_of_gt hlt (le_trans (Nat.le_mul_of_pos_left Fk hZ1) (h1 ▸ Nat.le_add_left _ _))
        · have hZu1 : Zu = 1 := by dsimp [Zu, aperyYZ_p1_r0]; rw [if_neg hlt]
          have hZ2 : 2 ≤ Z := by omega
          have h2a : 2 * a1 ≤ Z * Fk := le_trans (by omega : 2 * a1 ≤ 2 * Fk) (Nat.mul_le_mul_right Fk hZ2)
          exact absurd (le_trans h2a (h1 ▸ Nat.le_add_left _ _)) (by omega)
      · have hYZ1 : Y + Z * Fk = u := by
          exact_mod_cast (by
            linarith only [hYZ_M, show (Yu : ℤ) + Zu * Fk = a1 + u by exact_mod_cast hYZ_sum] :
            (Y : ℤ) + Z * Fk = u)
        have hZ0 : Z = 0 := by
          by_contra hZp
          exact absurd (le_trans (Nat.le_mul_of_pos_left Fk (Nat.pos_of_ne_zero hZp))
            (hYZ1 ▸ Nat.le_add_left _ _)) (by omega)
        subst hZ0
        have hY : Y = u := by rw [zero_mul, add_zero] at hYZ1; exact hYZ1
        have hX : X = a2 - Zu * Fk2 - 1 := by
          have hle : Zu * Fk2 ≤ a2 := le_of_lt hZu_fk2
          rw [Nat.cast_zero, zero_sub] at hX_M
          zify [hle, show 1 ≤ a2 - Zu * Fk2 by omega]
          linarith only [hX_M]
        exact ⟨hX, hY, rfl⟩
    obtain ⟨hx1, hy1, hz1⟩ := hsub_char q1.1.val q1.2.1.val q1.2.2.val hq1
    obtain ⟨hx2, hy2, hz2⟩ := hsub_char q2.1.val q2.2.1.val q2.2.2.val hq2
    exact Prod.ext (Fin.ext (by rw [hx1, hx2])) (Prod.ext (Fin.ext (by rw [hy1, hy2])) (Fin.ext (by rw [hz1, hz2])))
  exact ⟨hm_pos, hrep_2, hm_sub_le⟩

private lemma apery_p1_r0_max {a1 a2 a3 Fk Fk2 : ℕ}
    (ha1 : 0 < a1) (ha2 : a1 ≤ a2) (ha2_2 : 2 * a1 < a2) (hFk : a1 ≤ Fk)
    (hFk2 : 0 < Fk2) (ha3_pos : 0 < a3) (hFk2_a2 : Fk < 2 * a1 → Fk2 < a2) (hgcd : Nat.gcd a1 a2 = 1)
    (hshift : (a3 : ℤ) = (a2 : ℤ) * Fk - (a1 : ℤ) * Fk2) :
    Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩ (aperyM_p1_r0 a1 a2 a3 Fk) =
      if 2 * a1 ≤ Fk then (2 * a1 - 1) * a2
      else if Fk = a1 then (a1 - 1) * a2 + a3
      else max ((Fk - 1) * a2) ((2 * a1 - 1 - Fk) * a2 + a3) := by
  have ha2_pos : 0 < a2 := by omega
  split_ifs with h2f hfeq
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ => ?_
      rw [aperyM_p1_r0_eq]
      let u := (j.val * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat) % a1
      have hu : u < a1 := Nat.mod_lt _ ha1
      have hlt : a1 + u < Fk := by omega
      change (aperyYZ_p1_r0 a1 Fk u).1 * a2 + (aperyYZ_p1_r0 a1 Fk u).2 * a3 ≤ (2 * a1 - 1) * a2
      simp only [aperyYZ_p1_r0, hlt, ↓reduceIte, zero_mul, add_zero]
      exact Nat.mul_le_mul_right a2 (by omega)
    · let j0 : Fin a1 := ⟨((a1 - 1) * a2) % a1, Nat.mod_lt _ ha1⟩
      -- Use apery_triple_u_roundtrip with p=0!
      have hu_r := apery_triple_u_roundtrip (a1 := a1) (a2 := a2) (Fk := Fk) (p := 0) ha1 hgcd (a1 - 1) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.sub_zero] at hu_r
      rw [Nat.add_mod_right] at hu_r
      have hval : aperyM_p1_r0 a1 a2 a3 Fk j0 = (2 * a1 - 1) * a2 := by
        rw [aperyM_p1_r0_eq]
        dsimp only [j0]
        rw [hu_r]
        have hlt : a1 + (a1 - 1) < Fk := by omega
        simp only [aperyYZ_p1_r0, hlt, ↓reduceIte, zero_mul, add_zero]
        congr 1; omega
      rw [← hval]
      exact Finset.le_sup' (aperyM_p1_r0 a1 a2 a3 Fk) (Finset.mem_univ j0)
  · have hfk_eq : Fk = a1 := hfeq
    rw [hfk_eq] at hFk2_a2 hshift ⊢
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ => ?_
      rw [aperyM_p1_r0_eq]
      let u := (j.val * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat) % a1
      have hu : u < a1 := Nat.mod_lt _ ha1
      have hnot : ¬ (a1 + u < a1) := by omega
      change (aperyYZ_p1_r0 a1 a1 u).1 * a2 + (aperyYZ_p1_r0 a1 a1 u).2 * a3 ≤ (a1 - 1) * a2 + a3
      simp only [aperyYZ_p1_r0, hnot, ↓reduceIte, one_mul, Nat.add_sub_cancel_left]
      have : u * a2 ≤ (a1 - 1) * a2 := Nat.mul_le_mul_right a2 (by omega)
      omega
    · let j0 : Fin a1 := ⟨((a1 - 1) * a2) % a1, Nat.mod_lt _ ha1⟩
      have hu_r := apery_triple_u_roundtrip (a1 := a1) (a2 := a2) (Fk := a1) (p := 0) ha1 hgcd (a1 - 1) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.sub_zero] at hu_r
      rw [Nat.add_mod_right] at hu_r
      have hval : aperyM_p1_r0 a1 a2 a3 a1 j0 = (a1 - 1) * a2 + a3 := by
        rw [aperyM_p1_r0_eq]
        dsimp only [j0]
        rw [hu_r]
        have hnot : ¬ (a1 + (a1 - 1) < a1) := by omega
        simp [aperyYZ_p1_r0, hnot]
      rw [← hval]
      exact Finset.le_sup' (aperyM_p1_r0 a1 a2 a3 a1) (Finset.mem_univ j0)
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ => ?_
      rw [aperyM_p1_r0_eq]
      let u := (j.val * (Nat.gcdA a2 a1 % (a1 : ℤ)).toNat) % a1
      have hu : u < a1 := Nat.mod_lt _ ha1
      change (aperyYZ_p1_r0 a1 Fk u).1 * a2 + (aperyYZ_p1_r0 a1 Fk u).2 * a3 ≤
        max ((Fk - 1) * a2) ((2 * a1 - 1 - Fk) * a2 + a3)
      unfold aperyYZ_p1_r0
      split_ifs with hlt
      · refine le_max_of_le_left ?_
        simp only [zero_mul, add_zero]
        exact Nat.mul_le_mul_right a2 (by omega)
      · refine le_max_of_le_right ?_
        simp only [one_mul]
        have h1 : (a1 + u - Fk) * a2 ≤ (2 * a1 - 1 - Fk) * a2 := Nat.mul_le_mul_right a2 (by omega)
        omega
    · refine max_le ?_ ?_
      · let u1 := Fk - 1 - a1
        have hu1_lt : u1 < a1 := by omega
        let j1 : Fin a1 := ⟨(u1 * a2) % a1, Nat.mod_lt _ ha1⟩
        have hu_r := apery_triple_u_roundtrip (a1 := a1) (a2 := a2) (Fk := Fk) (p := 0) ha1 hgcd u1 hu1_lt
        simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.sub_zero] at hu_r
        rw [Nat.add_mod_right] at hu_r
        have hval : aperyM_p1_r0 a1 a2 a3 Fk j1 = (Fk - 1) * a2 := by
          rw [aperyM_p1_r0_eq]
          dsimp only [j1]
          rw [hu_r]
          have hlt : a1 + u1 < Fk := by omega
          simp only [aperyYZ_p1_r0, hlt, ↓reduceIte, zero_mul, add_zero]
          congr 1; omega
        rw [← hval]
        exact Finset.le_sup' (aperyM_p1_r0 a1 a2 a3 Fk) (Finset.mem_univ j1)
      · let j2 : Fin a1 := ⟨((a1 - 1) * a2) % a1, Nat.mod_lt _ ha1⟩
        have hu_r := apery_triple_u_roundtrip (a1 := a1) (a2 := a2) (Fk := Fk) (p := 0) ha1 hgcd (a1 - 1) (by omega)
        simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.sub_zero] at hu_r
        rw [Nat.add_mod_right] at hu_r
        have hval : aperyM_p1_r0 a1 a2 a3 Fk j2 = (2 * a1 - 1 - Fk) * a2 + a3 := by
          rw [aperyM_p1_r0_eq]
          dsimp only [j2]
          rw [hu_r]
          have hnot : ¬ (a1 + (a1 - 1) < Fk) := by omega
          simp only [aperyYZ_p1_r0, hnot, ↓reduceIte, one_mul]
          congr 1; congr 1; omega
        rw [← hval]
        exact Finset.le_sup' (aperyM_p1_r0 a1 a2 a3 Fk) (Finset.mem_univ j2)

private lemma fib_eq_luc_rel (n : ℕ) (hn : 1 ≤ n) : luc n = Nat.fib (n + 1) + Nat.fib (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · decide
    · decide
    · have hl : luc n = luc (n - 1) + luc (n - 2) := by
        have : n = (n - 2) + 2 := by omega
        conv_lhs => rw [this, luc_add_two]
        rw [show n - 2 + 1 = n - 1 by omega]
      have hf1 : Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1) := by
        have : n + 1 = (n - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show n - 1 + 1 = n by omega]
      have hf2 : Nat.fib (n - 1) = Nat.fib (n - 2) + Nat.fib (n - 3) := by
        have : n - 1 = (n - 3) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show n - 3 + 1 = n - 2 by omega]
      have ih1 := ih (n - 1) (by omega) (by omega)
      have ih2 := ih (n - 2) (by omega) (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at ih1
      rw [show n - 2 + 1 = n - 1 by omega, show n - 2 - 1 = n - 3 by omega] at ih2
      omega

theorem prove_claim_3 : claim_3 := by
  intro i hi
  have ha1 : 0 < Nat.fib i := fib_pos_of_pos (by omega)
  have ha2 : Nat.fib i ≤ Nat.fib (i + 2) := fib_mono (by omega)
  have ha2_2 : 2 * Nat.fib i < Nat.fib (i + 2) := fib_two_mul_lt i hi
  have hgcd : Nat.gcd (Nat.fib i) (Nat.fib (i + 2)) = 1 := fib_gcd_two_step i
  have hp1_helper : ∀ k : ℕ, 3 ≤ k → Nat.fib i ≤ Nat.fib k →
      (min (Nat.fib k - 1) (2 * Nat.fib i - 1) * Nat.fib (k - 2) < Nat.fib (i + k) ∨
        (2 * Nat.fib i - 1) * Nat.fib (i + 2) < Nat.fib (i + k)) →
      (Nat.fib k < 2 * Nat.fib i → Nat.fib (k - 2) < Nat.fib (i + 2)) →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 1 =
        (if 2 * Nat.fib i ≤ Nat.fib k then ((2 * Nat.fib i - 1) * Nat.fib (i + 2) : ℤ)
         else if Nat.fib k = Nat.fib i then ((Nat.fib i - 1) * Nat.fib (i + 2) + Nat.fib (i + k) : ℤ)
         else (max ((Nat.fib k - 1) * Nat.fib (i + 2)) ((2 * Nat.fib i - 1 - Nat.fib k) * Nat.fib (i + 2) + Nat.fib (i + k)) : ℤ)) -
          (Nat.fib i : ℤ) := by
    intro k hk hfk_ge hyb hfk2_lt
    have hFk2 : 0 < Nat.fib (k - 2) := fib_pos_of_pos (by omega)
    have ha3_pos : 0 < Nat.fib (i + k) := fib_pos_of_pos (by omega)
    have hshift := fib_shift_id i k (by omega)
    have hAp := apery_p1_r0_isAperySet ha1 ha2 ha2_2 hfk_ge hFk2 ha3_pos hfk2_lt hgcd hshift hyb
    have hAne : [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] ≠ [] := by simp
    have hApos : ∀ a ∈ [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)], 0 < a := by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact fib_pos_of_pos (by omega)
    have hAle : ∀ a ∈ [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)],
        ([Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]).head! ≤ a := by
      intro a ha; simp only [List.head!_cons, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl <;> exact fib_mono (by omega)
    have hAgcd : ([Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]).foldr Nat.gcd 0 = 1 := by
      simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right]
      apply Nat.eq_one_of_dvd_one
      rw [← hgcd]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hc1 := (prove_claim_1 2 1 1 [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)]
      (aperyM_p1_r0 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) (Nat.fib k))
      le_rfl le_rfl hAne hApos hAle hAgcd hAp).1
    have hc1' : pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] 1 =
        ((Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩
          (aperyM_p1_r0 (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) (Nat.fib k)) : ℕ) : ℤ) -
          (Nat.fib i : ℤ) := hc1
    have hsup := apery_p1_r0_max ha1 ha2 ha2_2 hfk_ge hFk2 ha3_pos hfk2_lt hgcd hshift
    rw [hc1', hsup]
    split_ifs
    · push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * Nat.fib i)]; rfl
    · push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.fib i)]; rfl
    · push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.fib k),
        Nat.cast_sub (by omega : 1 ≤ 2 * Nat.fib i),
        Nat.cast_sub (by omega : Nat.fib k ≤ 2 * Nat.fib i - 1)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hfk_ge : Nat.fib i ≤ Nat.fib k := fib_mono (by omega)
    have h2fk : 2 * Nat.fib i ≤ Nat.fib k := by
      have h1 : Nat.fib (i + 2) ≤ Nat.fib k := fib_mono hk
      omega
    have hbig : (2 * Nat.fib i - 1) * Nat.fib (i + 2) < Nat.fib (i + k) := by
      have hk2 : Nat.fib (2 * i + 2) ≤ Nat.fib (i + k) := fib_mono (by omega)
      have hsh := fib_shift_id i (i + 2) (by omega)
      rw [show i + (i + 2) = 2 * i + 2 by omega, show i + 2 - 2 = i by omega] at hsh
      have hi1 : Nat.fib (i + 2) = 2 * Nat.fib i + Nat.fib (i - 1) := by
        have ha : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
        have hb : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
          have : i + 1 = (i - 1) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 1 + 1 = i by omega]
        omega
      have hi0 : Nat.fib i = Nat.fib (i - 1) + Nat.fib (i - 2) := by
        have : i = (i - 2) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 2 + 1 = i - 1 by omega]
      have hpos1 : 0 < Nat.fib (i - 1) := fib_pos_of_pos (by omega)
      have hmono : Nat.fib (i - 2) ≤ Nat.fib (i - 1) := fib_mono (by omega)
      have hk2Z : (Nat.fib (2 * i + 2) : ℤ) ≤ Nat.fib (i + k) := by exact_mod_cast hk2
      have hi1Z : (Nat.fib (i + 2) : ℤ) = 2 * Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hi1
      have hi0Z : (Nat.fib i : ℤ) = Nat.fib (i - 1) + Nat.fib (i - 2) := by exact_mod_cast hi0
      have hpos1Z : (0 : ℤ) < Nat.fib (i - 1) := by exact_mod_cast hpos1
      have hmonoZ : (Nat.fib (i - 2) : ℤ) ≤ Nat.fib (i - 1) := by exact_mod_cast hmono
      have hnn2Z : (0 : ℤ) ≤ Nat.fib (i - 2) := by positivity
      have ha1Z : (0 : ℤ) < Nat.fib i := by exact_mod_cast ha1
      zify [show 1 ≤ 2 * Nat.fib i by omega]
      nlinarith only [hk2Z, hsh, hi1Z, hi0Z, hpos1Z, hmonoZ, hnn2Z, ha1Z]
    rw [hp1_helper k (by omega) hfk_ge (Or.inr hbig) (fun h => by omega), if_pos h2fk]
  · have hfk_ge : Nat.fib i ≤ Nat.fib (i + 1) := fib_mono (by omega)
    have hfk_lt : Nat.fib (i + 1) < 2 * Nat.fib i := by
      have hb : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hpos1 : 0 < Nat.fib (i - 1) := fib_pos_of_pos (by omega)
      have hmono : Nat.fib (i - 2) ≤ Nat.fib (i - 1) := fib_mono (by omega)
      have hi0 : Nat.fib i = Nat.fib (i - 1) + Nat.fib (i - 2) := by
        have : i = (i - 2) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 2 + 1 = i - 1 by omega]
      have hpos2 : 0 < Nat.fib (i - 2) := fib_pos_of_pos (by omega)
      omega
    have hfk_gt : Nat.fib (i + 1) ≠ Nat.fib i := by
      have hb : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hpos1 : 0 < Nat.fib (i - 1) := fib_pos_of_pos (by omega)
      omega
    have hyb : min (Nat.fib (i + 1) - 1) (2 * Nat.fib i - 1) * Nat.fib (i + 1 - 2) < Nat.fib (i + (i + 1)) := by
      let m := min (Nat.fib (i + 1) - 1) (2 * Nat.fib i - 1)
      have hm_le : m ≤ Nat.fib (i + 1) - 1 := min_le_left _ _
      have hm_mul : m * Nat.fib (i - 1) ≤ (Nat.fib (i + 1) - 1) * Nat.fib (i - 1) :=
        Nat.mul_le_mul_right _ hm_le
      have hb : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have ha : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
      have hsh := fib_shift_id i (i + 1) (by omega)
      rw [show i + 1 - 2 = i - 1 by omega] at hsh ⊢
      change m * Nat.fib (i - 1) < Nat.fib (i + (i + 1))
      have hpos1Z : (0 : ℤ) < Nat.fib (i - 1) := by exact_mod_cast fib_pos_of_pos (by omega : 0 < i - 1)
      have ha1Z : (0 : ℤ) < Nat.fib i := by exact_mod_cast ha1
      zify [show 1 ≤ Nat.fib (i + 1) by omega] at hm_mul
      have hbZ : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hb
      have haZ : (Nat.fib (i + 2) : ℤ) = Nat.fib (i + 1) + Nat.fib i := by exact_mod_cast ha
      zify
      nlinarith only [hm_mul, hsh, hbZ, haZ, hpos1Z, ha1Z]
    have hfk2_lt : Nat.fib (i + 1 - 2) < Nat.fib (i + 2) := by
      have : Nat.fib (i + 1 - 2) ≤ Nat.fib i := fib_mono (by omega)
      omega
    conv_lhs => rw [show 2 * i + 1 = i + (i + 1) by omega]
    rw [hp1_helper (i + 1) (by omega) hfk_ge (Or.inl hyb) (fun _ => hfk2_lt),
      if_neg (by omega), if_neg hfk_gt]
    have hsh := fib_shift_id i (i + 1) (by omega)
    rw [show i + (i + 1) = 2 * i + 1 by omega, show i + 1 - 2 = i - 1 by omega] at hsh
    have hb : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
      have : i + 1 = (i - 1) + 2 := by omega
      conv_lhs => rw [this, Nat.fib_add_two, add_comm]
      rw [show i - 1 + 1 = i by omega]
    have hi0 : Nat.fib i = Nat.fib (i - 1) + Nat.fib (i - 2) := by
      have : i = (i - 2) + 2 := by omega
      conv_lhs => rw [this, Nat.fib_add_two, add_comm]
      rw [show i - 2 + 1 = i - 1 by omega]
    have hsubZ : 2 * (Nat.fib i : ℤ) - 1 - Nat.fib (i + 1) = Nat.fib (i - 2) - 1 := by
      have hi0Z : (Nat.fib i : ℤ) = Nat.fib (i - 1) + Nat.fib (i - 2) := by exact_mod_cast hi0
      have hbZ : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hb
      linarith only [hi0Z, hbZ]
    have hmax : ((Nat.fib (i + 1) : ℤ) - 1) * Nat.fib (i + 2) ≤
        (2 * (Nat.fib i : ℤ) - 1 - Nat.fib (i + 1)) * Nat.fib (i + 2) + Nat.fib (2 * i + 1) := by
      have ha_eq : Nat.fib (i + 2) = 2 * Nat.fib i + Nat.fib (i - 1) := by
        have := Nat.fib_add_two (n := i); omega
      rcases (by omega : i = 3 ∨ 4 ≤ i) with rfl | hi4
      · decide
      · have hi3 : Nat.fib (i - 1) = Nat.fib (i - 2) + Nat.fib (i - 3) := by
          have : i - 1 = (i - 3) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 3 + 1 = i - 2 by omega]
        have hm3 : Nat.fib (i - 3) ≤ Nat.fib (i - 2) := fib_mono (by omega)
        have hpos3 : 0 < Nat.fib (i - 3) := fib_pos_of_pos (by omega)
        have hbZ : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hb
        have hi0Z : (Nat.fib i : ℤ) = Nat.fib (i - 1) + Nat.fib (i - 2) := by exact_mod_cast hi0
        have haZ : (Nat.fib (i + 2) : ℤ) = 2 * Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast ha_eq
        have hi3Z : (Nat.fib (i - 1) : ℤ) = Nat.fib (i - 2) + Nat.fib (i - 3) := by exact_mod_cast hi3
        have hm3Z : (Nat.fib (i - 3) : ℤ) ≤ Nat.fib (i - 2) := by exact_mod_cast hm3
        have hpos3Z : (0 : ℤ) < Nat.fib (i - 3) := by exact_mod_cast hpos3
        nlinarith only [hbZ, hi0Z, hsh, haZ, hi3Z, hm3Z, hpos3Z]
    rw [show i + (i + 1) = 2 * i + 1 by omega, max_eq_right hmax, hsubZ]
  · have hfk_ge : Nat.fib i ≤ Nat.fib i := le_rfl
    have hyb : min (Nat.fib i - 1) (2 * Nat.fib i - 1) * Nat.fib (i - 2) < Nat.fib (i + i) := by
      let m := min (Nat.fib i - 1) (2 * Nat.fib i - 1)
      have hgt := fib_shift_gt i i hi hi
      have hm_mul : m * Nat.fib (i - 2) ≤ (Nat.fib i - 1) * Nat.fib (i - 2) :=
        Nat.mul_le_mul_right _ (min_le_left _ _)
      change m * Nat.fib (i - 2) < Nat.fib (i + i)
      have hpos2Z : (0 : ℤ) < Nat.fib (i - 2) := by exact_mod_cast fib_pos_of_pos (by omega : 0 < i - 2)
      zify [ha1] at hm_mul
      have hgtZ : (Nat.fib i : ℤ) * Nat.fib (i - 2) < Nat.fib (i + i) := by exact_mod_cast hgt
      zify
      nlinarith only [hm_mul, hgtZ, hpos2Z]
    have hfk2_lt : Nat.fib (i - 2) < Nat.fib (i + 2) := by
      have : Nat.fib (i - 2) ≤ Nat.fib i := fib_mono (by omega)
      omega
    conv_lhs => rw [show 2 * i = i + i by omega]
    rw [hp1_helper i hi hfk_ge (Or.inl hyb) (fun _ => hfk2_lt), if_neg (by omega), if_pos rfl]
    rw [show i + i = 2 * i by omega]
  · intro k hk1 hk2 r hr
    simpa using prove_claim_6 i k 1 hi hk1 (by exact_mod_cast hr) (fun h => absurd (congrArg Prod.snd h) (by norm_num))

theorem prove_claim_8 : claim_8 := by
  intro i hi
  have ha1 : 0 < luc i := luc_pos i
  have ha2 : luc i ≤ luc (i + 2) := luc_mono (by omega) (by omega)
  have ha2_2 : 2 * luc i < luc (i + 2) := luc_two_mul_lt i hi
  have hgcd : Nat.gcd (luc i) (luc (i + 2)) = 1 := luc_gcd_two_step i
  have hp1_helper : ∀ k : ℕ, 3 ≤ k → luc i ≤ Nat.fib k →
      (min (Nat.fib k - 1) (2 * luc i - 1) * Nat.fib (k - 2) < luc (i + k) ∨
        (2 * luc i - 1) * luc (i + 2) < luc (i + k)) →
      (Nat.fib k < 2 * luc i → Nat.fib (k - 2) < luc (i + 2)) →
      pFrob [luc i, luc (i + 2), luc (i + k)] 1 =
        (if 2 * luc i ≤ Nat.fib k then ((2 * luc i - 1) * luc (i + 2) : ℤ)
         else if Nat.fib k = luc i then ((luc i - 1) * luc (i + 2) + luc (i + k) : ℤ)
         else (max ((Nat.fib k - 1) * luc (i + 2)) ((2 * luc i - 1 - Nat.fib k) * luc (i + 2) + luc (i + k)) : ℤ)) -
          (luc i : ℤ) := by
    intro k hk hfk_ge hyb hfk2_lt
    have hFk2 : 0 < Nat.fib (k - 2) := fib_pos_of_pos (by omega)
    have ha3_pos : 0 < luc (i + k) := luc_pos _
    have hshift := luc_shift_id i k (by omega)
    have hAp := apery_p1_r0_isAperySet ha1 ha2 ha2_2 hfk_ge hFk2 ha3_pos hfk2_lt hgcd hshift hyb
    have hAne : [luc i, luc (i + 2), luc (i + k)] ≠ [] := by simp
    have hApos : ∀ a ∈ [luc i, luc (i + 2), luc (i + k)], 0 < a := by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact luc_pos _
    have hAle : ∀ a ∈ [luc i, luc (i + 2), luc (i + k)],
        ([luc i, luc (i + 2), luc (i + k)]).head! ≤ a := by
      intro a ha; simp only [List.head!_cons, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl <;> exact luc_mono (by omega) (by omega)
    have hAgcd : ([luc i, luc (i + 2), luc (i + k)]).foldr Nat.gcd 0 = 1 := by
      simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right]
      apply Nat.eq_one_of_dvd_one
      rw [← hgcd]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hc1 := (prove_claim_1 2 1 1 [luc i, luc (i + 2), luc (i + k)]
      (aperyM_p1_r0 (luc i) (luc (i + 2)) (luc (i + k)) (Nat.fib k))
      le_rfl le_rfl hAne hApos hAle hAgcd hAp).1
    have hc1' : pFrob [luc i, luc (i + 2), luc (i + k)] 1 =
        ((Finset.univ.sup' ⟨⟨0, ha1⟩, Finset.mem_univ _⟩
          (aperyM_p1_r0 (luc i) (luc (i + 2)) (luc (i + k)) (Nat.fib k)) : ℕ) : ℤ) -
          (luc i : ℤ) := hc1
    have hsup := apery_p1_r0_max ha1 ha2 ha2_2 hfk_ge hFk2 ha3_pos hfk2_lt hgcd hshift
    rw [hc1', hsup]
    split_ifs
    · push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * luc i)]; rfl
    · push_cast [Nat.cast_sub (by omega : 1 ≤ luc i)]; rfl
    · push_cast [Nat.cast_sub (by omega : 1 ≤ Nat.fib k),
        Nat.cast_sub (by omega : 1 ≤ 2 * luc i),
        Nat.cast_sub (by omega : Nat.fib k ≤ 2 * luc i - 1)]; rfl
  have hl_eq : luc i = Nat.fib i + 2 * Nat.fib (i - 1) := by
    have h1 := fib_eq_luc_rel i (by omega)
    have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
      have : i + 1 = (i - 1) + 2 := by omega
      conv_lhs => rw [this, Nat.fib_add_two, add_comm]
      rw [show i - 1 + 1 = i by omega]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hfk4 : 2 * luc i ≤ Nat.fib (i + 4) := by
      have hf2 : Nat.fib (i + 2) = 2 * Nat.fib i + Nat.fib (i - 1) := by
        have := Nat.fib_add_two (n := i)
        have h1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
          have : i + 1 = (i - 1) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 1 + 1 = i by omega]
        omega
      have hf3 : Nat.fib (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 1) := by rw [Nat.fib_add_two, add_comm]
      have hf4 : Nat.fib (i + 4) = Nat.fib (i + 3) + Nat.fib (i + 2) := by rw [Nat.fib_add_two, add_comm]
      have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hpos1 : 0 < Nat.fib (i - 1) := fib_pos_of_pos (by omega)
      have hm : Nat.fib (i - 1) ≤ Nat.fib i := fib_mono (by omega)
      omega
    have h2fk : 2 * luc i ≤ Nat.fib k := le_trans hfk4 (fib_mono hk)
    have hbig : (2 * luc i - 1) * luc (i + 2) < luc (i + k) := by
      have hmono : luc (2 * i + 4) ≤ luc (i + k) := luc_mono (by omega) (by omega)
      have hsh := luc_shift_id i (i + 4) (by omega)
      rw [show i + (i + 4) = 2 * i + 4 by omega, show i + 4 - 2 = i + 2 by omega] at hsh
      have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
      have hf3 : Nat.fib (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 1) := by rw [Nat.fib_add_two, add_comm]
      have hf4 : Nat.fib (i + 4) = Nat.fib (i + 3) + Nat.fib (i + 2) := by rw [Nat.fib_add_two, add_comm]
      have hm : Nat.fib (i - 1) ≤ Nat.fib i := fib_mono (by omega)
      have hmonoZ : (luc (2 * i + 4) : ℤ) ≤ luc (i + k) := by exact_mod_cast hmono
      have ha22Z : 2 * (luc i : ℤ) < luc (i + 2) := by exact_mod_cast ha2_2
      have hl_eqZ : (luc i : ℤ) = Nat.fib i + 2 * Nat.fib (i - 1) := by exact_mod_cast hl_eq
      have hf1Z : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hf1
      have hf2Z : (Nat.fib (i + 2) : ℤ) = Nat.fib (i + 1) + Nat.fib i := by exact_mod_cast hf2
      have hf3Z : (Nat.fib (i + 3) : ℤ) = Nat.fib (i + 2) + Nat.fib (i + 1) := by exact_mod_cast hf3
      have hf4Z : (Nat.fib (i + 4) : ℤ) = Nat.fib (i + 3) + Nat.fib (i + 2) := by exact_mod_cast hf4
      have hmZ : (Nat.fib (i - 1) : ℤ) ≤ Nat.fib i := by exact_mod_cast hm
      have ha1Z : (0 : ℤ) < luc i := by exact_mod_cast ha1
      have hfposZ : (0 : ℤ) ≤ Nat.fib (i - 1) := by positivity
      have hfp0Z : (0 : ℤ) < Nat.fib i := by exact_mod_cast fib_pos_of_pos (by omega : 0 < i)
      zify [show 1 ≤ 2 * luc i by omega]
      nlinarith only [hmonoZ, hsh, ha22Z, hl_eqZ, hf1Z, hf2Z, hf3Z, hf4Z, hmZ, ha1Z, hfposZ, hfp0Z]
    rw [hp1_helper k (by omega) (by omega) (Or.inr hbig) (fun h => by omega), if_pos h2fk]
  · have hfk_ge : luc i ≤ Nat.fib (i + 3) := by
      have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
      have hf3 : Nat.fib (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 1) := by rw [Nat.fib_add_two, add_comm]
      omega
    have hyb : min (Nat.fib (i + 3) - 1) (2 * luc i - 1) * Nat.fib (i + 3 - 2) < luc (i + (i + 3)) := by
      let m := min (Nat.fib (i + 3) - 1) (2 * luc i - 1)
      have hsh := luc_shift_id i (i + 3) (by omega)
      rw [show i + 3 - 2 = i + 1 by omega] at hsh ⊢
      have hm_mul : m * Nat.fib (i + 1) ≤ (2 * luc i - 1) * Nat.fib (i + 1) :=
        Nat.mul_le_mul_right _ (min_le_right _ _)
      change m * Nat.fib (i + 1) < luc (i + (i + 3))
      have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
      have hf3 : Nat.fib (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 1) := by rw [Nat.fib_add_two, add_comm]
      zify [show 1 ≤ 2 * luc i by omega] at hm_mul
      have ha22Z : 2 * (luc i : ℤ) < luc (i + 2) := by exact_mod_cast ha2_2
      have hf1Z : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hf1
      have hf2Z : (Nat.fib (i + 2) : ℤ) = Nat.fib (i + 1) + Nat.fib i := by exact_mod_cast hf2
      have hf3Z : (Nat.fib (i + 3) : ℤ) = Nat.fib (i + 2) + Nat.fib (i + 1) := by exact_mod_cast hf3
      have ha1Z : (0 : ℤ) < luc i := by exact_mod_cast ha1
      have hf0Z : (0 : ℤ) < Nat.fib i := by exact_mod_cast fib_pos_of_pos (by omega : 0 < i)
      have hf1pZ : (0 : ℤ) ≤ Nat.fib (i - 1) := by positivity
      zify
      nlinarith only [hm_mul, hsh, ha22Z, hf1Z, hf2Z, hf3Z, ha1Z, hf0Z, hf1pZ]
    have hfk2_lt : Nat.fib (i + 3 - 2) < luc (i + 2) := by
      have h2 := fib_eq_luc_rel (i + 2) (by omega)
      have hpos3 : 0 < Nat.fib (i + 3) := fib_pos_of_pos (by omega)
      rw [show i + 3 - 2 = i + 1 by omega]
      rw [show i + 2 + 1 = i + 3 by omega, show i + 2 - 1 = i + 1 by omega] at h2
      omega
    conv_lhs => rw [show 2 * i + 3 = i + (i + 3) by omega]
    rw [hp1_helper (i + 3) (by omega) hfk_ge (Or.inl hyb) (fun _ => hfk2_lt)]
    rw [show i + (i + 3) = 2 * i + 3 by omega]
    rcases (by omega : i = 3 ∨ 4 ≤ i) with rfl | hi4
    · have hf6 : Nat.fib 6 = 8 := by decide
      have hl3 : luc 3 = 4 := by decide
      rw [if_pos (by rw [hf6, hl3])]
      push_cast [hf6, hl3]
      decide
    · have hnot2 : ¬ (2 * luc i ≤ Nat.fib (i + 3)) := by
        have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
          have : i + 1 = (i - 1) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 1 + 1 = i by omega]
        have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
        have hf3 : Nat.fib (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 1) := by rw [Nat.fib_add_two, add_comm]
        have hi0 : Nat.fib i = Nat.fib (i - 1) + Nat.fib (i - 2) := by
          have : i = (i - 2) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 2 + 1 = i - 1 by omega]
        have hi3 : Nat.fib (i - 1) = Nat.fib (i - 2) + Nat.fib (i - 3) := by
          have : i - 1 = (i - 3) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 3 + 1 = i - 2 by omega]
        have hpos3 : 0 < Nat.fib (i - 3) := fib_pos_of_pos (by omega)
        omega
      have hne : Nat.fib (i + 3) ≠ luc i := by
        have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
          have : i + 1 = (i - 1) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 1 + 1 = i by omega]
        have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
        have hf3 : Nat.fib (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 1) := by rw [Nat.fib_add_two, add_comm]
        have hpos : 0 < Nat.fib i := fib_pos_of_pos (by omega)
        omega
      rw [if_neg hnot2, if_neg hne]
      have hsh := luc_shift_id i (i + 3) (by omega)
      rw [show i + (i + 3) = 2 * i + 3 by omega, show i + 3 - 2 = i + 1 by omega] at hsh
      have hmax : (2 * (luc i : ℤ) - 1 - Nat.fib (i + 3)) * luc (i + 2) + luc (2 * i + 3) ≤
          ((Nat.fib (i + 3) : ℤ) - 1) * luc (i + 2) := by
        have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
          have : i + 1 = (i - 1) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 1 + 1 = i by omega]
        have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
        have hf3 : Nat.fib (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 1) := by rw [Nat.fib_add_two, add_comm]
        have hi0 : Nat.fib i = Nat.fib (i - 1) + Nat.fib (i - 2) := by
          have : i = (i - 2) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 2 + 1 = i - 1 by omega]
        have hi3 : Nat.fib (i - 1) = Nat.fib (i - 2) + Nat.fib (i - 3) := by
          have : i - 1 = (i - 3) + 2 := by omega
          conv_lhs => rw [this, Nat.fib_add_two, add_comm]
          rw [show i - 3 + 1 = i - 2 by omega]
        have hl2 : luc (i + 2) = 2 * luc i + luc (i - 1) := by
          have h1 : luc (i + 2) = luc (i + 1) + luc i := luc_add_two i
          have h2 : luc (i + 1) = luc i + luc (i - 1) := by
            have : i + 1 = (i - 1) + 2 := by omega
            conv_lhs => rw [this, luc_add_two]
            rw [show i - 1 + 1 = i by omega]
          omega
        have hl1_eq := fib_eq_luc_rel (i - 1) (by omega)
        have hm3 : Nat.fib (i - 3) ≤ Nat.fib (i - 2) := fib_mono (by omega)
        have hpos3 : 0 < Nat.fib (i - 3) := fib_pos_of_pos (by omega)
        have hl_eqZ : (luc i : ℤ) = Nat.fib i + 2 * Nat.fib (i - 1) := by exact_mod_cast hl_eq
        have hf1Z : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hf1
        have hf2Z : (Nat.fib (i + 2) : ℤ) = Nat.fib (i + 1) + Nat.fib i := by exact_mod_cast hf2
        have hf3Z : (Nat.fib (i + 3) : ℤ) = Nat.fib (i + 2) + Nat.fib (i + 1) := by exact_mod_cast hf3
        have hi0Z : (Nat.fib i : ℤ) = Nat.fib (i - 1) + Nat.fib (i - 2) := by exact_mod_cast hi0
        have hi3Z : (Nat.fib (i - 1) : ℤ) = Nat.fib (i - 2) + Nat.fib (i - 3) := by exact_mod_cast hi3
        have hl2Z : (luc (i + 2) : ℤ) = 2 * luc i + luc (i - 1) := by exact_mod_cast hl2
        have hl1Z : (luc (i - 1) : ℤ) = Nat.fib (i - 1 + 1) + Nat.fib (i - 1 - 1) := by exact_mod_cast hl1_eq
        rw [show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega] at hl1Z
        have hm3Z : (Nat.fib (i - 3) : ℤ) ≤ Nat.fib (i - 2) := by exact_mod_cast hm3
        have hpos3Z : (0 : ℤ) < Nat.fib (i - 3) := by exact_mod_cast hpos3
        have hdiff2 : 2 * (luc i : ℤ) - Nat.fib (i + 3) = Nat.fib (i - 3) := by
          linarith only [hl_eqZ, hf1Z, hf2Z, hf3Z, hi0Z, hi3Z]
        have hL2 : (luc (i + 2) : ℤ) = 11 * Nat.fib (i - 2) + 7 * Nat.fib (i - 3) := by
          linarith only [hl2Z, hl1Z, hl_eqZ, hi0Z, hi3Z]
        have hL0 : (luc i : ℤ) = 4 * Nat.fib (i - 2) + 3 * Nat.fib (i - 3) := by
          linarith only [hl_eqZ, hi0Z, hi3Z]
        have hF1 : (Nat.fib (i + 1) : ℤ) = 3 * Nat.fib (i - 2) + 2 * Nat.fib (i - 3) := by
          linarith only [hf1Z, hi0Z, hi3Z]
        have hrew : (2 * (luc i : ℤ) - 1 - Nat.fib (i + 3)) * luc (i + 2) + luc (2 * i + 3) -
            (Nat.fib (i + 3) - 1) * luc (i + 2) =
            (luc (i + 2) : ℤ) * (2 * luc i - Nat.fib (i + 3)) - luc i * Nat.fib (i + 1) := by
          rw [hsh]; ring
        have hdiff_id : (11 * (Nat.fib (i - 2) : ℤ) + 7 * Nat.fib (i - 3)) * Nat.fib (i - 3) -
            (4 * Nat.fib (i - 2) + 3 * Nat.fib (i - 3)) * (3 * Nat.fib (i - 2) + 2 * Nat.fib (i - 3)) =
            -(11 * (Nat.fib (i - 2) : ℤ) * Nat.fib (i - 2) + 6 * Nat.fib (i - 2) * Nat.fib (i - 3) +
              (Nat.fib (i - 2) + Nat.fib (i - 3)) * (Nat.fib (i - 2) - Nat.fib (i - 3))) := by ring
        rw [← sub_nonpos, hrew, hdiff2, hL2, hL0, hF1, hdiff_id]
        nlinarith only [hm3Z, hpos3Z]
      rw [max_eq_left hmax]
  · have hfk_ge : luc i ≤ Nat.fib (i + 2) := by
      have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
      have hm : Nat.fib (i - 1) ≤ Nat.fib i := fib_mono (by omega)
      omega
    have hfk_lt : Nat.fib (i + 2) < 2 * luc i := by
      have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
      have hpos1 : 0 < Nat.fib (i - 1) := fib_pos_of_pos (by omega)
      omega
    have hfk_ne : Nat.fib (i + 2) ≠ luc i := by
      have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
        have : i + 1 = (i - 1) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 1 + 1 = i by omega]
      have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
      have hi0 : Nat.fib i = Nat.fib (i - 1) + Nat.fib (i - 2) := by
        have : i = (i - 2) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 2 + 1 = i - 1 by omega]
      have hpos2 : 0 < Nat.fib (i - 2) := fib_pos_of_pos (by omega)
      omega
    have hyb : min (Nat.fib (i + 2) - 1) (2 * luc i - 1) * Nat.fib (i + 2 - 2) < luc (i + (i + 2)) := by
      let m := min (Nat.fib (i + 2) - 1) (2 * luc i - 1)
      have hsh := luc_shift_id i (i + 2) (by omega)
      rw [show i + 2 - 2 = i by omega] at hsh ⊢
      have hm_mul : m * Nat.fib i ≤ (Nat.fib (i + 2) - 1) * Nat.fib i :=
        Nat.mul_le_mul_right _ (min_le_left _ _)
      change m * Nat.fib i < luc (i + (i + 2))
      zify [show 1 ≤ Nat.fib (i + 2) by omega] at hm_mul
      have ha22Z : 2 * (luc i : ℤ) < luc (i + 2) := by exact_mod_cast ha2_2
      have hl_eqZ : (luc i : ℤ) = Nat.fib i + 2 * Nat.fib (i - 1) := by exact_mod_cast hl_eq
      have hposZ : (0 : ℤ) < Nat.fib i := by exact_mod_cast fib_pos_of_pos (by omega : 0 < i)
      have hf0Z : (0 : ℤ) ≤ Nat.fib (i - 1) := by positivity
      have hfleZ : (Nat.fib i : ℤ) ≤ Nat.fib (i + 2) := by exact_mod_cast fib_mono (by omega : i ≤ i + 2)
      zify
      nlinarith only [hm_mul, hsh, ha22Z, hl_eqZ, hposZ, hf0Z, hfleZ]
    have hfk2_lt : Nat.fib (i + 2 - 2) < luc (i + 2) := by
      rw [show i + 2 - 2 = i by omega]
      have := fib_eq_luc_rel i (by omega)
      have hm : Nat.fib i ≤ Nat.fib (i + 1) := fib_mono (by omega)
      omega
    conv_lhs => rw [show 2 * i + 2 = i + (i + 2) by omega]
    rw [hp1_helper (i + 2) (by omega) hfk_ge (Or.inl hyb) (fun _ => hfk2_lt),
      if_neg (by omega), if_neg hfk_ne]
    rw [show i + (i + 2) = 2 * i + 2 by omega]
    have hsh := luc_shift_id i (i + 2) (by omega)
    rw [show i + (i + 2) = 2 * i + 2 by omega, show i + 2 - 2 = i by omega] at hsh
    have hf1 : Nat.fib (i + 1) = Nat.fib i + Nat.fib (i - 1) := by
      have : i + 1 = (i - 1) + 2 := by omega
      conv_lhs => rw [this, Nat.fib_add_two, add_comm]
      rw [show i - 1 + 1 = i by omega]
    have hf2 : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by rw [Nat.fib_add_two, add_comm]
    have hsubZ : 2 * (luc i : ℤ) - 1 - Nat.fib (i + 2) = 3 * Nat.fib (i - 1) - 1 := by
      have hl_eqZ : (luc i : ℤ) = Nat.fib i + 2 * Nat.fib (i - 1) := by exact_mod_cast hl_eq
      have hf1Z : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hf1
      have hf2Z : (Nat.fib (i + 2) : ℤ) = Nat.fib (i + 1) + Nat.fib i := by exact_mod_cast hf2
      linarith only [hl_eqZ, hf1Z, hf2Z]
    have hmax : ((Nat.fib (i + 2) : ℤ) - 1) * luc (i + 2) ≤
        (2 * (luc i : ℤ) - 1 - Nat.fib (i + 2)) * luc (i + 2) + luc (2 * i + 2) := by
      have hi0 : Nat.fib i = Nat.fib (i - 1) + Nat.fib (i - 2) := by
        have : i = (i - 2) + 2 := by omega
        conv_lhs => rw [this, Nat.fib_add_two, add_comm]
        rw [show i - 2 + 1 = i - 1 by omega]
      have hm2 : Nat.fib (i - 2) ≤ Nat.fib (i - 1) := fib_mono (by omega)
      have ha22Z : 2 * (luc i : ℤ) < luc (i + 2) := by exact_mod_cast ha2_2
      have hl_eqZ : (luc i : ℤ) = Nat.fib i + 2 * Nat.fib (i - 1) := by exact_mod_cast hl_eq
      have hf1Z : (Nat.fib (i + 1) : ℤ) = Nat.fib i + Nat.fib (i - 1) := by exact_mod_cast hf1
      have hf2Z : (Nat.fib (i + 2) : ℤ) = Nat.fib (i + 1) + Nat.fib i := by exact_mod_cast hf2
      have hi0Z : (Nat.fib i : ℤ) = Nat.fib (i - 1) + Nat.fib (i - 2) := by exact_mod_cast hi0
      have hm2Z : (Nat.fib (i - 2) : ℤ) ≤ Nat.fib (i - 1) := by exact_mod_cast hm2
      have ha1Z : (0 : ℤ) < luc i := by exact_mod_cast ha1
      have hf0Z : (0 : ℤ) ≤ Nat.fib (i - 2) := by positivity
      have hf1pZ : (0 : ℤ) ≤ Nat.fib (i - 1) := by positivity
      nlinarith only [hsh, ha22Z, hl_eqZ, hf1Z, hf2Z, hi0Z, hm2Z, ha1Z, hf0Z, hf1pZ]
    rw [max_eq_right hmax, hsubZ]
  · intro k hk1 hk2 r hr
    simpa using prove_claim_11 i k 1 hi hk1 (by exact_mod_cast hr) (fun h => absurd (congrArg Prod.snd h) (by norm_num))

end Audit.A2920
