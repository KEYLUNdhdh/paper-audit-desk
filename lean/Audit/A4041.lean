import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4041

open Finset

def ASMEntry (z : ℤ) : Prop := z = -1 ∨ z = 0 ∨ z = 1

def RowAlternating {n : ℕ} (a : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j k : Fin n, j < k → a i j ≠ 0 → a i k ≠ 0 →
    (∀ l : Fin n, j < l → l < k → a i l = 0) → a i j + a i k = 0

def ColAlternating {n : ℕ} (a : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j k : Fin n, i < k → a i j ≠ 0 → a k j ≠ 0 →
    (∀ l : Fin n, i < l → l < k → a l j = 0) → a i j + a k j = 0

def IsASM (n : ℕ) (a : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, ASMEntry (a i j)) ∧
  (∀ i, ∑ j, a i j = 1) ∧
  (∀ j, ∑ i, a i j = 1) ∧
  RowAlternating a ∧ ColAlternating a

def skewExt {n : ℕ} (a : Fin n → Fin n → ℤ) (i j : ℕ) : ℤ :=
  if hi : i < n then if hj : j < n then a ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

def Sgen (f : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (i : ℤ) + (j : ℤ) - 2 * ∑ i' ∈ Finset.range i, ∑ j' ∈ Finset.range j, f i' j'

def S {n : ℕ} (a : Fin n → Fin n → ℤ) (i j : ℕ) : ℤ := Sgen (skewExt a) i j

lemma Sgen_step (f : ℕ → ℕ → ℤ) (i j : ℕ) :
    2 * f i j = Sgen f i (j + 1) + Sgen f (i + 1) j - Sgen f i j - Sgen f (i + 1) (j + 1) := by
  simp only [Sgen, Finset.sum_range_succ]
  ring

/-- Section 3: a_ij = (a*_(i-1,j) + a*_(i,j-1) - a*_(i-1,j-1) - a*_ij)/2, i.e. the skewed summation
determines the matrix. Stated doubled to stay in the integers. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → ℤ) (i j : ℕ) (hi : i < n) (hj : j < n),
    2 * a ⟨i, hi⟩ ⟨j, hj⟩ = S a i (j + 1) + S a (i + 1) j - S a i j - S a (i + 1) (j + 1)

theorem prove_claim_1 : claim_1 := by
  intro n a i j hi hj
  have h1 : skewExt a i j = a ⟨i, hi⟩ ⟨j, hj⟩ := by simp [skewExt, hi, hj]
  rw [← h1]
  exact Sgen_step (skewExt a) i j

/-- Section 3: the boundary entries of the skewed summation: a*_i0 = a*_0i = i and
a*_in = a*_ni = n - i for 0 ≤ i ≤ n. -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → ℤ), IsASM n a →
    (∀ i : ℕ, i ≤ n → S a i 0 = i) ∧
    (∀ j : ℕ, j ≤ n → S a 0 j = j) ∧
    (∀ i : ℕ, i ≤ n → S a i n = n - i) ∧
    (∀ j : ℕ, j ≤ n → S a n j = n - j)

theorem prove_claim_2 : claim_2 := by
  intro n a ha
  obtain ⟨hentry, hrow, hcol, hrowalt, hcolalt⟩ := ha
  have hinner : ∀ i' ∈ Finset.range n, ∑ j' ∈ Finset.range n, skewExt a i' j' = 1 := by
    intro i' hi'
    have hi'n : i' < n := Finset.mem_range.mp hi'
    have hcongr : ∑ j' ∈ Finset.range n, skewExt a i' j'
        = ∑ j' ∈ Finset.range n, (if h : j' < n then a ⟨i', hi'n⟩ ⟨j', h⟩ else 0) := by
      apply Finset.sum_congr rfl
      intro j' hj'
      simp [skewExt, hi'n, Finset.mem_range.mp hj']
    rw [hcongr, ← Fin.sum_univ_eq_sum_range (fun j' => if h : j' < n then a ⟨i', hi'n⟩ ⟨j', h⟩ else 0)]
    simp
    exact hrow ⟨i', hi'n⟩
  have hcolinner : ∀ j' ∈ Finset.range n, ∑ i' ∈ Finset.range n, skewExt a i' j' = 1 := by
    intro j' hj'
    have hj'n : j' < n := Finset.mem_range.mp hj'
    have hcongr : ∑ i' ∈ Finset.range n, skewExt a i' j'
        = ∑ i' ∈ Finset.range n, (if h : i' < n then a ⟨i', h⟩ ⟨j', hj'n⟩ else 0) := by
      apply Finset.sum_congr rfl
      intro i' hi'
      simp [skewExt, hj'n, Finset.mem_range.mp hi']
    rw [hcongr, ← Fin.sum_univ_eq_sum_range (fun i' => if h : i' < n then a ⟨i', h⟩ ⟨j', hj'n⟩ else 0)]
    simp
    exact hcol ⟨j', hj'n⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [S, Sgen]
  · intro j hj
    simp [S, Sgen]
  · intro i hi
    have h1 : ∑ i' ∈ Finset.range i, ∑ j' ∈ Finset.range n, skewExt a i' j' = (i : ℤ) := by
      have h2 : ∑ i' ∈ Finset.range i, ∑ j' ∈ Finset.range n, skewExt a i' j'
          = ∑ i' ∈ Finset.range i, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i' hi'
        exact hinner i' (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi') hi))
      rw [h2]
      simp
    simp only [S, Sgen, h1]
    ring
  · intro j hj
    have h1 : ∑ i' ∈ Finset.range n, ∑ j' ∈ Finset.range j, skewExt a i' j' = (j : ℤ) := by
      rw [Finset.sum_comm]
      have h2 : ∑ y ∈ Finset.range j, ∑ x ∈ Finset.range n, skewExt a x y = ∑ y ∈ Finset.range j, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact hcolinner y (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hy) hj))
      rw [h2]
      simp
    simp only [S, Sgen, h1]
    ring
def inDiamond (n : ℕ) (a b : ℤ) : Prop :=
  Int.natAbs a + Int.natAbs b ≤ n + 1 ∧
  Int.natAbs (a + 1) + Int.natAbs b ≤ n + 1 ∧
  Int.natAbs a + Int.natAbs (b + 1) ≤ n + 1 ∧
  Int.natAbs (a + 1) + Int.natAbs (b + 1) ≤ n + 1

instance (n : ℕ) (a b : ℤ) : Decidable (inDiamond n a b) := by
  unfold inDiamond; infer_instance

def aztecCells (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).product
    (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1))).filter
    (fun p => inDiamond n p.1 p.2)

def dominoCells (d : (ℤ × ℤ) × Bool) : Finset (ℤ × ℤ) :=
  if d.2 = true then {(d.1.1, d.1.2), (d.1.1 + 1, d.1.2)}
  else {(d.1.1, d.1.2), (d.1.1, d.1.2 + 1)}

def IsTiling (n : ℕ) (T : Finset ((ℤ × ℤ) × Bool)) : Prop :=
  (∀ d ∈ T, ∀ c ∈ dominoCells d, c ∈ aztecCells n) ∧
  (∀ d ∈ T, ∀ e ∈ T, d ≠ e → dominoCells d ∩ dominoCells e = ∅) ∧
  (∀ c ∈ aztecCells n, ∃ d ∈ T, c ∈ dominoCells d)

instance (n : ℕ) (T : Finset ((ℤ × ℤ) × Bool)) : Decidable (IsTiling n T) := by
  unfold IsTiling; infer_instance

def candidateDominoes (n : ℕ) : Finset ((ℤ × ℤ) × Bool) :=
  (((Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).product
    (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1))).product
    (Finset.univ : Finset Bool)).filter
    (fun d => ∀ c ∈ dominoCells d, c ∈ aztecCells n)

def tilings (n : ℕ) : Finset (Finset ((ℤ × ℤ) × Bool)) :=
  (candidateDominoes n).powerset.filter (fun T => IsTiling n T)

def AD (n : ℕ) : ℕ := (tilings n).card

def vcount (T : Finset ((ℤ × ℤ) × Bool)) : ℕ :=
  (T.filter (fun d => d.2 = false)).card

/-- Introduction: the number of domino tilings of the Aztec diamond of order n is 2^(n(n+1)/2). -/
def claim_3 : Prop := ∀ n : ℕ, AD n = 2 ^ (n * (n + 1) / 2)

end Audit.A4041
