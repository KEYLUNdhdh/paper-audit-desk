import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2812

/-- Set of non-negative integer solutions x to ∑ i, x i * a i = n. -/
def denumSet {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter fun x => ∑ i, x i * a i = n

/-- Denumerant d(n; a_1, ..., a_k): number of non-negative integer representations of n. -/
def denum {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : ℕ :=
  (denumSet a n).card

/-- Predicate characterizing the i-th element m_i^(p) of the p-Apery set modulo a_1. -/
def isAperyElem {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ) (p i m : ℕ) : Prop :=
  let a0 := a ⟨0, by omega⟩
  m % a0 = i ∧ p < denum a m ∧ (m < a0 ∨ denum a (m - a0) ≤ p)

/-- Power sum s_p^(μ)(a_1, ..., a_k) = ∑_{d(n) ≤ p} n^μ. -/
noncomputable def sPowSum {k : ℕ} (a : Fin k → ℕ) (p μ : ℕ) : ℚ :=
  ∑' n : ℕ, if denum a n ≤ p then (n : ℚ) ^ μ else 0

/-- Weighted power sum s_{λ, p}^(μ)(a_1, ..., a_k) = ∑_{d(n) ≤ p} λ^n n^μ. -/
noncomputable def sWeightedSum {k : ℕ} (a : Fin k → ℕ) (p μ : ℕ) (lam : ℂ) : ℂ :=
  ∑' n : ℕ, if denum a n ≤ p then lam ^ n * (n : ℂ) ^ μ else 0

/-- Eulerian number <n, m> defined by the explicit alternating sum formula. -/
def eulerian (n m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * ((m - k + 1 : ℕ) : ℤ) ^ n

/-- Theorem 1: explicit formula for s_p^(μ)(a_1, ..., a_k) via the p-Apery set and Bernoulli numbers. -/
def claim_1 : Prop :=
  ∀ (k p μ : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    (∀ i, 0 < a i) →
    Finset.univ.gcd a = 1 →
    (∀ i, a ⟨0, by omega⟩ ≤ a i) →
    ∀ (m : ℕ → ℕ),
      (∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) →
      sPowSum a p μ =
        (1 / ((μ : ℚ) + 1)) *
          ∑ κ ∈ Finset.range (μ + 1),
            ((μ + 1).choose κ : ℚ) * bernoulli κ *
              ((a ⟨0, by omega⟩ : ℚ) ^ ((κ : ℤ) - 1)) *
              (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℚ) ^ (μ + 1 - κ)) +
        (bernoulli (μ + 1) / ((μ : ℚ) + 1)) * ((a ⟨0, by omega⟩ : ℚ) ^ (μ + 1) - 1)

/-- Corollary 1: formulas (4), (5), (6) for g_p, n_p, s_p. -/
def claim_2 : Prop :=
  ∀ (k p : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ) (ha_pos : ∀ i, 0 < a i),
    Finset.univ.gcd a = 1 →
    (∀ i, a ⟨0, by omega⟩ ≤ a i) →
    ∀ (m : ℕ → ℕ),
      (∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) →
      IsGreatest {n : ℤ | 0 ≤ n ∧ denum a n.toNat ≤ p}
        ((((Finset.range (a ⟨0, by omega⟩)).sup'
          (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt (ha_pos ⟨0, by omega⟩))) m : ℕ) : ℤ) -
          (a ⟨0, by omega⟩ : ℤ)) ∧
      sPowSum a p 0 =
        (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℚ)) / (a ⟨0, by omega⟩ : ℚ) -
          ((a ⟨0, by omega⟩ : ℚ) - 1) / 2 ∧
      sPowSum a p 1 =
        (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℚ) ^ 2) / (2 * (a ⟨0, by omega⟩ : ℚ)) -
          (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℚ)) / 2 +
          ((a ⟨0, by omega⟩ : ℚ) ^ 2 - 1) / 12

/-- Corollary 2: two-variable formulas for g_p(a, b), n_p(a, b), s_p(a, b). -/
def claim_3 : Prop :=
  ∀ (p a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b →
    IsGreatest {n : ℤ | 0 ≤ n ∧ denum ![a, b] n.toNat ≤ p}
      (((p : ℤ) + 1) * (a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ)) ∧
    sPowSum ![a, b] p 0 =
      (1 / 2 : ℚ) * ((2 * (p : ℚ) + 1) * a * b - a - b + 1) ∧
    sPowSum ![a, b] p 1 =
      (1 / 12 : ℚ) *
        (2 * (3 * (p : ℚ) ^ 2 + 3 * p + 1) * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 -
          3 * (2 * p + 1) * a * b * (a + b) +
          (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 3 * a * b - 1)

/-- Theorem 2: weighted power sum formula using Eulerian numbers and p-Apery set. -/
def claim_4 : Prop :=
  ∀ (k p μ : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    (∀ i, 0 < a i) →
    Finset.univ.gcd a = 1 →
    (∀ i, a ⟨0, by omega⟩ ≤ a i) →
    ∀ (lam : ℂ), lam ^ (a ⟨0, by omega⟩) ≠ 1 →
    ∀ (m : ℕ → ℕ),
      (∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) →
      sWeightedSum a p μ lam =
        ∑ n ∈ Finset.range (μ + 1),
          ((-(a ⟨0, by omega⟩ : ℂ)) ^ n / (lam ^ (a ⟨0, by omega⟩) - 1) ^ (n + 1)) *
            (μ.choose n : ℂ) *
            (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a ⟨0, by omega⟩)) *
            (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℂ) ^ (μ - n) * lam ^ (m i)) +
        ((-1 : ℂ) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
          ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * lam ^ j

/-- Theorem 3: weighted sum formula for μ = 1 when λ^{a_1} ≠ 1. -/
def claim_5 : Prop :=
  ∀ (k p : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    (∀ i, 0 < a i) →
    Finset.univ.gcd a = 1 →
    (∀ i, a ⟨0, by omega⟩ ≤ a i) →
    ∀ (lam : ℂ), lam ^ (a ⟨0, by omega⟩) ≠ 1 →
    ∀ (m : ℕ → ℕ),
      (∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) →
      sWeightedSum a p 1 lam =
        (1 / (lam ^ (a ⟨0, by omega⟩) - 1)) *
          (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℂ) * lam ^ (m i)) -
        ((a ⟨0, by omega⟩ : ℂ) * lam ^ (a ⟨0, by omega⟩) / (lam ^ (a ⟨0, by omega⟩) - 1) ^ 2) *
          (∑ i ∈ Finset.range (a ⟨0, by omega⟩), lam ^ (m i)) +
        lam / (lam - 1) ^ 2

/-- Corollary 3: two-variable weighted sum formula when λ^a ≠ 1 and λ^b ≠ 1. -/
def claim_6 : Prop :=
  ∀ (p a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b →
    ∀ (lam : ℂ), lam ^ a ≠ 1 → lam ^ b ≠ 1 →
      sWeightedSum ![a, b] p 1 lam =
        lam / (lam - 1) ^ 2 +
        ((a : ℂ) * b * lam ^ (p * a * b) * (((p : ℂ) + 1) * lam ^ (a * b) - p)) /
          ((lam ^ a - 1) * (lam ^ b - 1)) -
        (lam ^ (p * a * b) * (lam ^ (a * b) - 1) *
          (((a : ℂ) + b) * lam ^ (a + b) - a * lam ^ a - b * lam ^ b)) /
          ((lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)

/-- Theorem 4: weighted sum formula when λ ≠ 0, 1 and λ^{a_1} = 1. -/
def claim_7 : Prop :=
  ∀ (k p : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    (∀ i, 0 < a i) →
    Finset.univ.gcd a = 1 →
    (∀ i, a ⟨0, by omega⟩ ≤ a i) →
    ∀ (lam : ℂ), lam ≠ 0 → lam ≠ 1 → lam ^ (a ⟨0, by omega⟩) = 1 →
    ∀ (m : ℕ → ℕ),
      (∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) →
      sWeightedSum a p 1 lam =
        (1 / (2 * (a ⟨0, by omega⟩ : ℂ))) *
          (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℂ) ^ 2 * lam ^ i) -
        (1 / 2 : ℂ) * (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℂ) * lam ^ i) +
        lam / (lam - 1) ^ 2

/-- Corollary 4: alternating sum formula for λ = -1 and odd a_1. -/
def claim_8 : Prop :=
  ∀ (k p : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    (∀ i, 0 < a i) →
    Finset.univ.gcd a = 1 →
    (∀ i, a ⟨0, by omega⟩ ≤ a i) →
    Odd (a ⟨0, by omega⟩) →
    ∀ (m : ℕ → ℕ),
      (∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) →
      sWeightedSum a p 1 (-1 : ℂ) =
        -(1 / 2 : ℂ) * (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (-1 : ℂ) ^ (m i) * (m i : ℂ)) +
        ((a ⟨0, by omega⟩ : ℂ) / 4) * (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (-1 : ℂ) ^ (m i)) -
        1 / 4

/-- Examples subsection: printed μ = 6 specialization display of Theorem 1 with lower bound i = 1. -/
def claim_9 : Prop :=
  ∀ (k p : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ),
    (∀ i, 0 < a i) →
    Finset.univ.gcd a = 1 →
    (∀ i, a ⟨0, by omega⟩ ≤ a i) →
    ∀ (m : ℕ → ℕ),
      (∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) →
      sPowSum a p 6 =
        (1 / (7 * (a ⟨0, by omega⟩ : ℚ))) *
          (∑ i ∈ Finset.Ico 1 (a ⟨0, by omega⟩), (m i : ℚ) ^ 7) -
        (1 / 2 : ℚ) * (∑ i ∈ Finset.Ico 1 (a ⟨0, by omega⟩), (m i : ℚ) ^ 6) +
        ((a ⟨0, by omega⟩ : ℚ) / 2) * (∑ i ∈ Finset.Ico 1 (a ⟨0, by omega⟩), (m i : ℚ) ^ 5) -
        ((a ⟨0, by omega⟩ : ℚ) ^ 3 / 6) * (∑ i ∈ Finset.Ico 1 (a ⟨0, by omega⟩), (m i : ℚ) ^ 3) +
        ((a ⟨0, by omega⟩ : ℚ) ^ 5 / 42) * (∑ i ∈ Finset.Ico 1 (a ⟨0, by omega⟩), (m i : ℚ))

/-- Eq. (12) (label eq:1b1) and the ζ_5 example values s_{ζ_5, p}(7, 5) for p = 0..5. -/
def claim_10 : Prop :=
  (∀ (p a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b →
    ∀ (lam : ℂ), lam ≠ 1 → lam ^ b = 1 →
      sWeightedSum ![a, b] p 1 lam =
        ((a : ℂ) * b * ((2 * (p : ℂ) + 1) * a - 1)) / (2 * (lam ^ a - 1)) -
        ((a : ℂ) ^ 2 * lam ^ a) / (lam ^ a - 1) ^ 2 +
        lam / (lam - 1) ^ 2) ∧
  (∀ (ζ : ℂ), IsPrimitiveRoot ζ 5 →
    sWeightedSum ![7, 5] 0 1 ζ = 34 * ζ + 2 * ζ ^ 2 + 65 * ζ ^ 3 + 13 * ζ ^ 4 ∧
    sWeightedSum ![7, 5] 1 1 ζ = 286 * ζ + 156 * ζ ^ 2 + 366 * ζ ^ 3 + 216 * ζ ^ 4 + 105 ∧
    sWeightedSum ![7, 5] 2 1 ζ = 784 * ζ + 555 * ζ ^ 2 + 912 * ζ ^ 3 + 664 * ζ ^ 4 + 455 ∧
    sWeightedSum ![7, 5] 3 1 ζ = 1525 * ζ + 1199 * ζ ^ 2 + 1703 * ζ ^ 3 + 1357 * ζ ^ 4 + 1050 ∧
    sWeightedSum ![7, 5] 4 1 ζ = 2512 * ζ + 2088 * ζ ^ 2 + 2739 * ζ ^ 3 + 2295 * ζ ^ 4 + 1890 ∧
    sWeightedSum ![7, 5] 5 1 ζ = 3744 * ζ + 3222 * ζ ^ 2 + 4020 * ζ ^ 3 + 3478 * ζ ^ 4 + 2975)

/-! ## Core helper lemmas for denumerants, finiteness, and p-Apery partitions -/

theorem denumSet_mem {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) {n : ℕ} {x : Fin k → ℕ} :
    x ∈ denumSet a n ↔ ∑ i, x i * a i = n := by
  simp only [denumSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hle : x i ≤ ∑ j, x j * a j := by
      have h1 : x i ≤ x i * a i := Nat.le_mul_of_pos_right (x i) (ha i)
      have h2 : x i * a i ≤ ∑ j, x j * a j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (x j * a j)) (Finset.mem_univ i)
      omega
    omega

theorem denum_add_le {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    denum a n ≤ denum a (n + a ⟨0, by omega⟩) := by
  let i0 : Fin k := ⟨0, by omega⟩
  refine Finset.card_le_card_of_injOn (fun x => Function.update x i0 (x i0 + 1)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, denumSet_mem ha] at hx ⊢
    calc ∑ i, Function.update x i0 (x i0 + 1) i * a i
        = (x i0 + 1) * a i0 + ∑ i ∈ Finset.univ.erase i0, x i * a i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          simp only [Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_erase] at hi
          rw [Function.update_of_ne hi.1]
      _ = (x i0 * a i0 + ∑ i ∈ Finset.univ.erase i0, x i * a i) + a i0 := by ring
      _ = n + a i0 := by
          rw [Finset.add_sum_erase Finset.univ (fun i => x i * a i) (Finset.mem_univ i0), hx]
  · intro x _ y _ hxy
    ext i
    by_cases hi : i = i0
    · subst hi
      have h0 := congrFun hxy i0
      simp only [Function.update_self] at h0
      omega
    · have h1 := congrFun hxy i
      simpa [Function.update_of_ne hi] using h1

theorem denum_mono_mul {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) (n t : ℕ) :
    denum a n ≤ denum a (n + t * a ⟨0, by omega⟩) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact le_trans ih (denum_add_le hk ha _)

theorem finset_gcd_linear_comb {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (f i : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s hx ih =>
    rcases ih with ⟨c, hc⟩
    rw [Finset.gcd_insert]
    have hgab := Nat.gcd_eq_gcd_ab (f x) (s.gcd f)
    refine ⟨fun i => if i = x then Nat.gcdA (f x) (s.gcd f) else Nat.gcdB (f x) (s.gcd f) * c i, ?_⟩
    rw [Finset.sum_insert hx]
    have hs : ∑ i ∈ s, (if i = x then Nat.gcdA (f x) (s.gcd f) else Nat.gcdB (f x) (s.gcd f) * c i) *
        (f i : ℤ) = Nat.gcdB (f x) (s.gcd f) * ∑ i ∈ s, c i * (f i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ x := fun h => hx (h ▸ hi)
      simp only [hne, ↓reduceIte]
      ring
    dsimp only
    rw [if_pos rfl, hs, hc]
    rw [mul_comm _ (f x : ℤ), mul_comm _ ((s.gcd f : ℕ) : ℤ), ← hgab]
    rfl

theorem denum_gt_of_large {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hgcd : Finset.univ.gcd a = 1) (p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, p < denum a n := by
  classical
  rcases finset_gcd_linear_comb (Finset.univ : Finset (Fin k)) a with ⟨c, hc⟩
  rw [hgcd] at hc
  let P : ℕ := ∏ i, a i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => ha i
  have ha_dvd_P : ∀ i, a i ∣ P := fun i => Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  have hP_div_pos : ∀ i, 0 < P / a i := fun i => Nat.div_pos (Nat.le_of_dvd hP_pos (ha_dvd_P i)) (ha i)
  let M : ℕ := ∑ i : Fin k, P * (c i).natAbs * (P / a i) * a i
  refine ⟨M + p * P, fun n hn => ?_⟩
  let m : ℕ := n - (M + p * P)
  let q : ℕ := m / P
  let r : ℕ := m % P
  have hr_lt : r < P := Nat.mod_lt m hP_pos
  have hm_eq : m = q * P + r := by rw [mul_comm]; exact (Nat.div_add_mod m P).symm
  have hn_eq : (n : ℤ) = ((q + p : ℕ) : ℤ) * P + (M : ℤ) + (r : ℤ) := by
    have h1 : n = (q + p) * P + M + r := by
      have h2 : n = m + (M + p * P) := (Nat.sub_add_cancel hn).symm
      rw [h2, hm_eq]
      ring
    exact_mod_cast h1
  let base : Fin k → ℤ := fun i =>
    (P : ℤ) * ((c i).natAbs : ℤ) * ((P / a i : ℕ) : ℤ) + (r : ℤ) * c i
  have hbase_nonneg : ∀ i, 0 ≤ base i := fun i => by
    have h1 : (1 : ℤ) ≤ ((P / a i : ℕ) : ℤ) := Int.ofNat_le.mpr (hP_div_pos i)
    have h2 : (r : ℤ) * c i ≥ -((P : ℤ) * ((c i).natAbs : ℤ)) := by
      have hr_le : (r : ℤ) ≤ P := by exact_mod_cast le_of_lt hr_lt
      have hci : -((c i).natAbs : ℤ) ≤ c i := by omega
      nlinarith [abs_nonneg (c i), Int.natCast_nonneg (c i).natAbs]
    have h3 : (P : ℤ) * ((c i).natAbs : ℤ) ≤ (P : ℤ) * ((c i).natAbs : ℤ) * ((P / a i : ℕ) : ℤ) := by
      nlinarith [mul_nonneg (Int.natCast_nonneg P) (Int.natCast_nonneg (c i).natAbs)]
    change 0 ≤ (P : ℤ) * ((c i).natAbs : ℤ) * ((P / a i : ℕ) : ℤ) + (r : ℤ) * c i
    linarith
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let xs : ℕ → (Fin k → ℕ) := fun s i =>
    if i = i0 then (q + p - s) * (P / a i) + (base i).toNat
    else if i = i1 then s * (P / a i) + (base i).toNat
    else (base i).toNat
  have hxs_inj : Set.InjOn xs (Finset.range (p + 1) : Set ℕ) := by
    intro s hs t ht hst
    have h1 := congrFun hst i1
    dsimp only [xs] at h1
    rw [if_neg hi01.symm, if_pos rfl, if_neg hi01.symm, if_pos rfl] at h1
    have hpos1 : 0 < P / a i1 := hP_div_pos i1
    nlinarith
  have hxs_mem : ∀ s ∈ Finset.range (p + 1), xs s ∈ denumSet a n := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [denumSet_mem ha]
    have hsumZ : ∑ i, (xs s i : ℤ) * (a i : ℤ) = (n : ℤ) := by
      have hsplit : ∀ f : Fin k → ℤ,
          ∑ i, f i = f i0 + f i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, f i := fun f => by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)]
        have hi1m : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i0) f hi1m]
        ring
      have hterm_base : ∑ i, (base i).toNat * (a i : ℤ) = (M : ℤ) + (r : ℤ) := by
        have hbn : ∀ i, ((base i).toNat : ℤ) = base i := fun i => Int.toNat_of_nonneg (hbase_nonneg i)
        simp_rw [hbn, base, add_mul, Finset.sum_add_distrib]
        have hM : ∑ i : Fin k, (P : ℤ) * ((c i).natAbs : ℤ) * ((P / a i : ℕ) : ℤ) * (a i : ℤ) = (M : ℤ) := by
          push_cast [M]; rfl
        have hr : ∑ i : Fin k, (r : ℤ) * c i * (a i : ℤ) = (r : ℤ) := by
          calc ∑ i : Fin k, (r : ℤ) * c i * (a i : ℤ)
              = (r : ℤ) * ∑ i : Fin k, c i * (a i : ℤ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = (r : ℤ) * 1 := by rw [hc]; simp
            _ = (r : ℤ) := mul_one _
        rw [hM, hr]
      have hmul_div : ∀ i, ((P / a i : ℕ) : ℤ) * (a i : ℤ) = (P : ℤ) := fun i => by
        exact_mod_cast Nat.div_mul_cancel (ha_dvd_P i)
      calc ∑ i, (xs s i : ℤ) * (a i : ℤ)
          = ((q + p - s : ℕ) : ℤ) * ((P / a i0 : ℕ) : ℤ) * (a i0 : ℤ) +
            ((s : ℤ) * ((P / a i1 : ℕ) : ℤ) * (a i1 : ℤ)) +
            (∑ i, ((base i).toNat : ℤ) * (a i : ℤ)) := by
            rw [hsplit (fun i => (xs s i : ℤ) * (a i : ℤ)),
                hsplit (fun i => ((base i).toNat : ℤ) * (a i : ℤ))]
            have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (xs s i : ℤ) * (a i : ℤ) =
                ∑ i ∈ (Finset.univ.erase i0).erase i1, ((base i).toNat : ℤ) * (a i : ℤ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hi
              dsimp only [xs]
              rw [if_neg hi.2.1, if_neg hi.1]
            rw [hrest]
            dsimp only [xs]
            rw [if_pos rfl, if_neg hi01.symm, if_pos rfl]
            push_cast
            ring
        _ = ((q + p - s : ℕ) : ℤ) * P + (s : ℤ) * P + ((M : ℤ) + (r : ℤ)) := by
            rw [mul_assoc _ _ (a i0 : ℤ), hmul_div i0, mul_assoc _ _ (a i1 : ℤ), hmul_div i1, hterm_base]
        _ = ((q + p : ℕ) : ℤ) * P + (M : ℤ) + (r : ℤ) := by
            have hle : s ≤ q + p := le_trans (Nat.lt_succ_iff.mp hs) (Nat.le_add_left p q)
            have hsub : ((q + p - s : ℕ) : ℤ) = ((q + p : ℕ) : ℤ) - (s : ℤ) := Int.ofNat_sub hle
            rw [hsub]
            ring
        _ = (n : ℤ) := hn_eq.symm
    exact_mod_cast hsumZ
  have hcard : (Finset.range (p + 1)).card ≤ (denumSet a n).card :=
    Finset.card_le_card_of_injOn xs (fun s hs => Finset.mem_coe.mpr (hxs_mem s (Finset.mem_coe.mp hs))) hxs_inj
  rw [Finset.card_range] at hcard
  exact Nat.lt_of_succ_le hcard

theorem nonRepSet_finite {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hgcd : Finset.univ.gcd a = 1) (p : ℕ) :
    {n : ℕ | denum a n ≤ p}.Finite := by
  rcases denum_gt_of_large hk a ha hgcd p with ⟨N, hN⟩
  refine (Finset.finite_toSet (Finset.range N)).subset fun n hn => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  rw [not_lt] at hge
  have hlt := hN n hge
  change denum a n ≤ p at hn
  omega

theorem nonRep_iff_lt_apery {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (p : ℕ) (m : ℕ → ℕ)
    (hm : ∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) (n : ℕ) :
    denum a n ≤ p ↔ n < m (n % a ⟨0, by omega⟩) := by
  set a0 := a ⟨0, by omega⟩
  have ha0 : 0 < a0 := ha ⟨0, by omega⟩
  have hi : n % a0 < a0 := Nat.mod_lt n ha0
  rcases hm (n % a0) hi with ⟨hmod, hgt, hprev⟩
  dsimp only [a0] at hmod hgt hprev
  change m (n % a0) % a0 = n % a0 at hmod
  change p < denum a (m (n % a0)) at hgt
  change m (n % a0) < a0 ∨ denum a (m (n % a0) - a0) ≤ p at hprev
  constructor
  · intro hle
    by_contra hge
    rw [not_lt] at hge
    have hdvd : a0 ∣ n - m (n % a0) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : n = n - m (n % a0) + m (n % a0) := (Nat.sub_add_cancel hge).symm
      have hmod_eq : ((n - m (n % a0)) % a0 + m (n % a0) % a0) % a0 = n % a0 := by
        rw [← Nat.add_mod, ← hsub]
      rw [hmod] at hmod_eq
      have hlt1 : (n - m (n % a0)) % a0 < a0 := Nat.mod_lt _ ha0
      rcases Nat.lt_or_ge ((n - m (n % a0)) % a0 + n % a0) a0 with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
      · have : ((n - m (n % a0)) % a0 + n % a0) % a0 = (n - m (n % a0)) % a0 + n % a0 - a0 := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod_eq; omega
    have hmul : n = m (n % a0) + ((n - m (n % a0)) / a0) * a0 := by
      have := Nat.div_mul_cancel hdvd
      omega
    have hmono := denum_mono_mul hk ha (m (n % a0)) ((n - m (n % a0)) / a0)
    change denum a (m (n % a0)) ≤ denum a (m (n % a0) + ((n - m (n % a0)) / a0) * a0) at hmono
    rw [← hmul] at hmono
    omega
  · intro hlt
    rcases hprev with hsmall | hle_prev
    · have : m (n % a0) = n % a0 := by
        rw [Nat.mod_eq_of_lt hsmall] at hmod
        exact hmod
      have hle_mod : n % a0 ≤ n := Nat.mod_le n a0
      omega
    · have hge_a0 : a0 ≤ m (n % a0) := by
        by_contra hlt_a0
        rw [not_le] at hlt_a0
        have : m (n % a0) = n % a0 := by
          rw [Nat.mod_eq_of_lt hlt_a0] at hmod
          exact hmod
        have := Nat.mod_le n a0
        omega
      have hdvd1 : a0 ∣ m (n % a0) - n := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hsub : m (n % a0) = (m (n % a0) - n) + n := (Nat.sub_add_cancel (le_of_lt hlt)).symm
        have hmod_eq : ((m (n % a0) - n) % a0 + n % a0) % a0 = n % a0 := by
          rw [← Nat.add_mod, ← hsub, hmod]
        have hlt1 : (m (n % a0) - n) % a0 < a0 := Nat.mod_lt _ ha0
        rcases Nat.lt_or_ge ((m (n % a0) - n) % a0 + n % a0) a0 with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
        · have : ((m (n % a0) - n) % a0 + n % a0) % a0 = (m (n % a0) - n) % a0 + n % a0 - a0 := by
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hmod_eq; omega
      have hle_sub : n ≤ m (n % a0) - a0 := by
        rcases hdvd1 with ⟨t, ht⟩
        have htpos : 1 ≤ t := by
          by_contra ht0
          have : t = 0 := by omega
          subst this; omega
        have : m (n % a0) - n ≥ a0 := by nlinarith
        omega
      have hdvd : a0 ∣ (m (n % a0) - a0) - n := by
        have hsub_eq : (m (n % a0) - a0) - n = (m (n % a0) - n) - a0 := by omega
        rw [hsub_eq]
        exact Nat.dvd_sub hdvd1 (dvd_refl a0)
      have hmul : m (n % a0) - a0 = n + (((m (n % a0) - a0) - n) / a0) * a0 := by
        have := Nat.div_mul_cancel hdvd
        omega
      have hmono := denum_mono_mul hk ha n (((m (n % a0) - a0) - n) / a0)
      change denum a n ≤ denum a (n + (((m (n % a0) - a0) - n) / a0) * a0) at hmono
      rw [← hmul] at hmono
      exact le_trans hmono hle_prev

theorem tsum_nonRep_eq_apery_sum {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hgcd : Finset.univ.gcd a = 1) (p : ℕ)
    (m : ℕ → ℕ) (hm : ∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i))
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (f : ℕ → M) :
    (∑' n : ℕ, if denum a n ≤ p then f n else 0) =
      ∑ i ∈ Finset.range (a ⟨0, by omega⟩),
        ∑ t ∈ Finset.range ((m i - i) / a ⟨0, by omega⟩), f (i + t * a ⟨0, by omega⟩) := by
  set a0 := a ⟨0, by omega⟩
  have ha0 : 0 < a0 := ha ⟨0, by omega⟩
  have hfin := nonRepSet_finite hk a ha hgcd p
  have htsum : (∑' n : ℕ, if denum a n ≤ p then f n else 0) =
      ∑ n ∈ hfin.toFinset, f n := by
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : denum a n ≤ p := hfin.mem_toFinset.mp hn
      exact if_pos hn'
    · intro n hn
      have hn' : ¬ denum a n ≤ p := mt hfin.mem_toFinset.mpr hn
      exact if_neg hn'
  rw [htsum]
  symm
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij'
    (fun n => ⟨n % a0, n / a0⟩)
    (fun q => q.1 + q.2 * a0)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Set.Finite.mem_toFinset] at hn
    change denum a n ≤ p at hn
    rw [nonRep_iff_lt_apery hk a ha p m hm n] at hn
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    have hi : n % a0 < a0 := Nat.mod_lt n ha0
    refine ⟨hi, ?_⟩
    have hmod : m (n % a0) % a0 = n % a0 := (hm (n % a0) hi).1
    have hge : n % a0 ≤ m (n % a0) := by
      by_cases hlt_m : m (n % a0) < a0
      · have : m (n % a0) = n % a0 := by
          rw [Nat.mod_eq_of_lt hlt_m] at hmod
          exact hmod
        omega
      · have := Nat.mod_le (m (n % a0)) a0
        omega
    have hdvd : a0 ∣ m (n % a0) - n % a0 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : m (n % a0) = (m (n % a0) - n % a0) + n % a0 := (Nat.sub_add_cancel hge).symm
      have hmod_eq : ((m (n % a0) - n % a0) % a0 + (n % a0) % a0) % a0 = n % a0 := by
        rw [← Nat.add_mod, ← hsub, hmod]
      have hlt1 : (m (n % a0) - n % a0) % a0 < a0 := Nat.mod_lt _ ha0
      have hmod_idem : (n % a0) % a0 = n % a0 := Nat.mod_eq_of_lt hi
      rw [hmod_idem] at hmod_eq
      rcases Nat.lt_or_ge ((m (n % a0) - n % a0) % a0 + n % a0) a0 with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
      · have : ((m (n % a0) - n % a0) % a0 + n % a0) % a0 =
            (m (n % a0) - n % a0) % a0 + n % a0 - a0 := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod_eq; omega
    have hdiv := Nat.div_mul_cancel hdvd
    have hlt_mul : n < n % a0 + ((m (n % a0) - n % a0) / a0) * a0 := by
      change n < m (n % a0) at hn
      omega
    have hn_eq : n = n % a0 + (n / a0) * a0 := by
      rw [add_comm, mul_comm]; exact (Nat.div_add_mod n a0).symm
    nlinarith
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
    rw [Set.Finite.mem_toFinset]
    change denum a (q.1 + q.2 * a0) ≤ p
    rw [nonRep_iff_lt_apery hk a ha p m hm (q.1 + q.2 * a0)]
    have hmod_pt : (q.1 + q.2 * a0) % a0 = q.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq.1]
    change q.1 + q.2 * a0 < m ((q.1 + q.2 * a0) % a0)
    rw [hmod_pt]
    have hmod_m : m q.1 % a0 = q.1 := (hm q.1 hq.1).1
    have hge : q.1 ≤ m q.1 := by
      by_cases h0 : m q.1 < a0
      · have : m q.1 = q.1 := by
          rw [Nat.mod_eq_of_lt h0] at hmod_m
          exact hmod_m
        omega
      · have := Nat.mod_le (m q.1) a0
        omega
    have hdvd : a0 ∣ m q.1 - q.1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : m q.1 = (m q.1 - q.1) + q.1 := (Nat.sub_add_cancel hge).symm
      have hmod_eq : ((m q.1 - q.1) % a0 + q.1 % a0) % a0 = q.1 := by
        rw [← Nat.add_mod, ← hsub, hmod_m]
      have hlt1 : (m q.1 - q.1) % a0 < a0 := Nat.mod_lt _ ha0
      have hq_mod : q.1 % a0 = q.1 := Nat.mod_eq_of_lt hq.1
      rw [hq_mod] at hmod_eq
      rcases Nat.lt_or_ge ((m q.1 - q.1) % a0 + q.1) a0 with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
      · have : ((m q.1 - q.1) % a0 + q.1) % a0 = (m q.1 - q.1) % a0 + q.1 - a0 := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod_eq; omega
    have hdiv := Nat.div_mul_cancel hdvd
    have hmq : q.1 + (m q.1 - q.1) / a0 * a0 = m q.1 := by omega
    nlinarith [hq.2, hmq]
  · intro n _
    dsimp only
    rw [add_comm, mul_comm]; exact Nat.div_add_mod n a0
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq.1]
    · simp only [Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt hq.1, zero_add]
  · intro n _
    dsimp only
    rw [add_comm (n % a0), mul_comm (n / a0), Nat.div_add_mod]

/-! ## Proof of Claim 1 (Theorem 1) -/

theorem sum_apery_pow_eq_bernoulli_sub (l i a μ : ℕ) (ha : 0 < a) :
    ((μ : ℚ) + 1) * ∑ t ∈ Finset.range l, ((i : ℚ) + t * a) ^ μ =
      (a : ℚ) ^ μ *
        ((Polynomial.bernoulli (μ + 1)).eval (((i + l * a : ℕ) : ℚ) / a) -
          (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / a)) := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (((i + (l + 1) * a : ℕ) : ℚ) / a) = 1 + (((i + l * a : ℕ) : ℚ) / a) := by
      push_cast
      field_simp [haq]
      ring
    rw [h1, Polynomial.bernoulli_eval_one_add]
    have h2 : (a : ℚ) ^ μ * (↑(μ + 1) * (↑(i + l * a) / (a : ℚ)) ^ μ) =
        ((μ : ℚ) + 1) * ((i : ℚ) + (l : ℚ) * a) ^ μ := by
      push_cast
      rw [div_pow, ← mul_assoc, mul_comm ((a : ℚ) ^ μ) ((μ : ℚ) + 1), mul_assoc]
      congr 1
      rw [mul_div_cancel₀ _ (pow_ne_zero μ haq)]
    push_cast at h2 ⊢
    linarith

theorem poly_eq_C_of_deriv_eq_zero {P : Polynomial ℚ} (h : P.derivative = 0) :
    P = Polynomial.C (P.eval 0) := by
  ext j
  cases j with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k =>
    have hc : P.derivative.coeff k = 0 := by rw [h]; simp
    rw [Polynomial.coeff_derivative] at hc
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    simpa [Polynomial.coeff_C_succ] using (mul_eq_zero.mp hc).resolve_right hne

theorem raabe_bernoulli (a : ℕ) (ha : 0 < a) :
    ∀ n : ℕ, 1 ≤ n →
      ((a : ℚ) ^ (n - 1)) •
        (∑ i ∈ Finset.range a,
          (Polynomial.bernoulli n).comp
            ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))) =
      Polynomial.bernoulli n := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  intro n hn
  refine Nat.strong_induction_on n (fun n ih hn => by
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · -- n = 1
      ext k
      simp only [Nat.sub_self, pow_zero, one_smul, Polynomial.bernoulli_one]
      have hcomp : ∀ i : ℕ,
          (Polynomial.X - Polynomial.C (2⁻¹ : ℚ)).comp
            ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹)) =
          Polynomial.C ((a : ℚ)⁻¹) * Polynomial.X + Polynomial.C ((i : ℚ) * (a : ℚ)⁻¹ - 2⁻¹) := by
        intro i
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_mul,
          ← Polynomial.C_mul]
        rw [add_sub_assoc, ← map_sub Polynomial.C]
        ring
      simp_rw [hcomp, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum Polynomial.C]
      have hsum_id : (∑ i ∈ Finset.range a, (i : ℚ)) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
        have := Finset.sum_range_id a
        have hcast : ((∑ i ∈ Finset.range a, i : ℕ) : ℚ) = ((a * (a - 1) / 2 : ℕ) : ℚ) := by rw [this]
        have h2 : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
        rw [Nat.cast_div h2 (by norm_num)] at hcast
        push_cast at hcast
        have hsub : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
          rw [Nat.cast_sub ha, Nat.cast_one]
        rw [hsub] at hcast
        simpa using hcast
      have h1 : (∑ _i ∈ Finset.range a, (a : ℚ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [haq]
      have h2 : (∑ i ∈ Finset.range a, ((i : ℚ) * (a : ℚ)⁻¹ - 2⁻¹)) = -(2⁻¹ : ℚ) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_id, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        field_simp [haq]
        ring
      rw [h1, h2]
      simp only [Polynomial.C_1, one_mul, Polynomial.C_neg]
      ring
    · -- n >= 2, write n = m + 1 with 1 <= m
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm1 : 1 ≤ m := by omega
      let P : Polynomial ℚ :=
        ((a : ℚ) ^ m) •
          (∑ i ∈ Finset.range a,
            (Polynomial.bernoulli (m + 1)).comp
              ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))) -
        Polynomial.bernoulli (m + 1)
      have hP_deriv : P.derivative = 0 := by
        dsimp [P]
        rw [Polynomial.derivative_sub, Polynomial.derivative_smul, Polynomial.derivative_sum]
        have hterm : ∀ i ∈ Finset.range a,
            ((Polynomial.bernoulli (m + 1)).comp
              ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))).derivative =
            Polynomial.C ((a : ℚ)⁻¹) *
              (Polynomial.C ((m + 1 : ℕ) : ℚ) * (Polynomial.bernoulli m).comp
                ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))) := by
          intro i _
          rw [Polynomial.derivative_comp, Polynomial.derivative_bernoulli]
          have hd : ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹)).derivative =
              Polynomial.C ((a : ℚ)⁻¹) := by
            simp [Polynomial.derivative_mul, Polynomial.derivative_add]
          rw [hd, Nat.add_sub_cancel, Polynomial.mul_comp, Polynomial.natCast_comp,
              ← map_natCast Polynomial.C]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
            Polynomial.derivative_bernoulli, Nat.add_sub_cancel, ← map_natCast Polynomial.C (m + 1)]
        have him := ih m (Nat.lt_succ_self m) hm1
        rw [Polynomial.smul_eq_C_mul] at him ⊢
        have hpow : (a : ℚ) ^ m * (a : ℚ)⁻¹ = (a : ℚ) ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          field_simp [haq]
        calc Polynomial.C ((a : ℚ) ^ m) * (Polynomial.C ((a : ℚ)⁻¹) *
                (Polynomial.C ((m + 1 : ℕ) : ℚ) *
                  ∑ i ∈ Finset.range a, (Polynomial.bernoulli m).comp
                    ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹)))) -
              Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.bernoulli m
            = Polynomial.C ((m + 1 : ℕ) : ℚ) *
                (Polynomial.C ((a : ℚ) ^ m * (a : ℚ)⁻¹) *
                  ∑ i ∈ Finset.range a, (Polynomial.bernoulli m).comp
                    ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))) -
              Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.bernoulli m := by
              rw [Polynomial.C_mul]; ring
          _ = Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.bernoulli m -
              Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.bernoulli m := by
              rw [hpow, him]
          _ = 0 := sub_self _
      have hc : P = Polynomial.C (P.eval 0) := poly_eq_C_of_deriv_eq_zero hP_deriv
      let c : ℚ := P.eval 0
      -- Now integrate via Q at m + 2
      let Q : Polynomial ℚ :=
        ((a : ℚ) ^ (m + 1)) •
          (∑ i ∈ Finset.range a,
            (Polynomial.bernoulli (m + 2)).comp
              ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))) -
        Polynomial.bernoulli (m + 2)
      have hQ_deriv : Q.derivative = ((m + 2 : ℕ) : ℚ) • P := by
        dsimp [Q, P]
        rw [Polynomial.derivative_sub, Polynomial.derivative_smul, Polynomial.derivative_sum]
        have hterm : ∀ i ∈ Finset.range a,
            ((Polynomial.bernoulli (m + 2)).comp
              ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))).derivative =
            Polynomial.C ((a : ℚ)⁻¹) *
              (Polynomial.C ((m + 2 : ℕ) : ℚ) * (Polynomial.bernoulli (m + 1)).comp
                ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))) := by
          intro i _
          rw [Polynomial.derivative_comp, Polynomial.derivative_bernoulli]
          have hd : ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹)).derivative =
              Polynomial.C ((a : ℚ)⁻¹) := by
            simp [Polynomial.derivative_mul, Polynomial.derivative_add]
          rw [hd, show m + 2 - 1 = m + 1 from rfl, Polynomial.mul_comp, Polynomial.natCast_comp,
              ← map_natCast Polynomial.C]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
            Polynomial.derivative_bernoulli, show m + 2 - 1 = m + 1 from rfl,
            ← map_natCast Polynomial.C (m + 2)]
        simp only [Polynomial.smul_eq_C_mul, smul_sub]
        have hpow : (a : ℚ) ^ (m + 1) * (a : ℚ)⁻¹ = (a : ℚ) ^ m := by
          rw [pow_succ]; field_simp [haq]
        have h1 : Polynomial.C ((a : ℚ) ^ (m + 1)) * (Polynomial.C ((a : ℚ)⁻¹) *
            (Polynomial.C ((m + 2 : ℕ) : ℚ) *
              ∑ i ∈ Finset.range a, (Polynomial.bernoulli (m + 1)).comp
                ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹)))) =
            Polynomial.C ((m + 2 : ℕ) : ℚ) * (Polynomial.C ((a : ℚ) ^ m) *
              ∑ i ∈ Finset.range a, (Polynomial.bernoulli (m + 1)).comp
                ((Polynomial.X + Polynomial.C (i : ℚ)) * Polynomial.C ((a : ℚ)⁻¹))) := by
          rw [← mul_assoc, ← Polynomial.C_mul, hpow]; ring
        rw [h1]
      have hQ_deriv_const : Q.derivative = Polynomial.C (((m + 2 : ℕ) : ℚ) * c) := by
        rw [hQ_deriv, hc, Polynomial.smul_eq_C_mul, Polynomial.C_mul]
      have hQ_lin : Q = Polynomial.C (Q.eval 0) + Polynomial.C (((m + 2 : ℕ) : ℚ) * c) * Polynomial.X := by
        have hsub : (Q - (Polynomial.C (Q.eval 0) + Polynomial.C (((m + 2 : ℕ) : ℚ) * c) * Polynomial.X)).derivative = 0 := by
          rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C,
              Polynomial.derivative_C_mul_X, zero_add, hQ_deriv_const, sub_self]
        have hd := poly_eq_C_of_deriv_eq_zero hsub
        have hd0 : (Q - (Polynomial.C (Q.eval 0) + Polynomial.C (((m + 2 : ℕ) : ℚ) * c) * Polynomial.X)).eval 0 = 0 := by
          simp
        rw [hd0, Polynomial.C_0, sub_eq_zero] at hd
        exact hd
      have hQ_diff : Q.eval 1 - Q.eval 0 = 0 := by
        have hB10 : (Polynomial.bernoulli (m + 2)).eval 1 - (Polynomial.bernoulli (m + 2)).eval 0 = 0 := by
          have := Polynomial.bernoulli_eval_one_add (m + 2) 0
          rw [add_zero] at this
          rw [this]
          simp [zero_pow (by omega : m + 2 - 1 ≠ 0)]
        have hsum_diff :
            (∑ i ∈ Finset.range a,
              (Polynomial.bernoulli (m + 2)).eval ((1 + (i : ℚ)) * (a : ℚ)⁻¹)) -
            (∑ i ∈ Finset.range a,
              (Polynomial.bernoulli (m + 2)).eval ((0 + (i : ℚ)) * (a : ℚ)⁻¹)) = 0 := by
          have hs1 : ∑ i ∈ Finset.range a,
              (Polynomial.bernoulli (m + 2)).eval ((1 + (i : ℚ)) * (a : ℚ)⁻¹) =
              ∑ i ∈ Finset.Ico (1 : ℕ) (a + 1),
                (Polynomial.bernoulli (m + 2)).eval ((i : ℚ) * (a : ℚ)⁻¹) := by
            rw [Finset.range_eq_Ico, ← Finset.sum_Ico_add (fun (i : ℕ) => (Polynomial.bernoulli (m + 2)).eval ((i : ℚ) * (a : ℚ)⁻¹)) 0 a 1]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; push_cast; ring
          have hs0 : ∑ i ∈ Finset.range a,
              (Polynomial.bernoulli (m + 2)).eval ((0 + (i : ℚ)) * (a : ℚ)⁻¹) =
              ∑ i ∈ Finset.range a,
                (Polynomial.bernoulli (m + 2)).eval ((i : ℚ) * (a : ℚ)⁻¹) := by
            refine Finset.sum_congr rfl fun i _ => by simp
          rw [hs1, hs0, Finset.range_eq_Ico]
          have hIco1 := Finset.sum_eq_sum_Ico_succ_bot ha
            (fun i => (Polynomial.bernoulli (m + 2)).eval ((i : ℚ) * (a : ℚ)⁻¹))
          have hIco2 : ∑ i ∈ Finset.Ico 1 (a + 1),
              (Polynomial.bernoulli (m + 2)).eval ((i : ℚ) * (a : ℚ)⁻¹) =
              (∑ i ∈ Finset.Ico 1 a,
                (Polynomial.bernoulli (m + 2)).eval ((i : ℚ) * (a : ℚ)⁻¹)) +
              (Polynomial.bernoulli (m + 2)).eval ((a : ℚ) * (a : ℚ)⁻¹) :=
            Finset.sum_Ico_succ_top ha _
          rw [hIco1, hIco2]
          simp only [Nat.cast_zero, zero_mul, mul_inv_cancel₀ haq]
          linarith [hB10]
        dsimp [Q]
        simp only [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_finsetSum,
          Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, smul_eq_mul]
        have : (a : ℚ) ^ (m + 1) * ∑ i ∈ Finset.range a,
            (Polynomial.bernoulli (m + 2)).eval ((1 + (i : ℚ)) * (a : ℚ)⁻¹) -
            (Polynomial.bernoulli (m + 2)).eval 1 -
            ((a : ℚ) ^ (m + 1) * ∑ i ∈ Finset.range a,
              (Polynomial.bernoulli (m + 2)).eval ((0 + (i : ℚ)) * (a : ℚ)⁻¹) -
              (Polynomial.bernoulli (m + 2)).eval 0) =
            (a : ℚ) ^ (m + 1) *
              ((∑ i ∈ Finset.range a, (Polynomial.bernoulli (m + 2)).eval ((1 + (i : ℚ)) * (a : ℚ)⁻¹)) -
               (∑ i ∈ Finset.range a, (Polynomial.bernoulli (m + 2)).eval ((0 + (i : ℚ)) * (a : ℚ)⁻¹))) -
            ((Polynomial.bernoulli (m + 2)).eval 1 - (Polynomial.bernoulli (m + 2)).eval 0) := by ring
        rw [this, hsum_diff, hB10, mul_zero, sub_zero]
      have hc0 : c = 0 := by
        have he1 := congrArg (Polynomial.eval 1) hQ_lin
        have he0 := congrArg (Polynomial.eval 0) hQ_lin
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          mul_one, mul_zero, add_zero] at he1 he0
        have hmul0 : ((m + 2 : ℕ) : ℚ) * c = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (by exact_mod_cast Nat.succ_ne_zero (m + 1))
      dsimp only [c] at hc0
      rw [hc0, Polynomial.C_0, sub_eq_zero] at hc
      simpa using hc) hn

theorem raabe_bernoulli_eval_zero (a μ : ℕ) (ha : 0 < a) :
    (a : ℚ) ^ μ * ∑ i ∈ Finset.range a, (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / a) =
      bernoulli (μ + 1) := by
  have hr := congrArg (Polynomial.eval 0) (raabe_bernoulli a ha (μ + 1) (by omega))
  simp only [Nat.add_sub_cancel, Polynomial.eval_smul, Polynomial.eval_finsetSum,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, zero_add, smul_eq_mul, Polynomial.bernoulli_eval_zero] at hr
  simpa only [div_eq_mul_inv] using hr

theorem prove_claim_1 : claim_1 := by
  intro k p μ hk a ha_pos hgcd _ha_min m hm
  set a0 := a ⟨0, by omega⟩
  have ha0_pos : 0 < a0 := ha_pos ⟨0, by omega⟩
  have ha0q : (a0 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha0_pos
  have hpart := tsum_nonRep_eq_apery_sum hk a ha_pos hgcd p m hm (fun n => (n : ℚ) ^ μ)
  change sPowSum a p μ = _
  dsimp [sPowSum]
  rw [hpart]
  have hmu1 : ((μ : ℚ) + 1) ≠ 0 := by positivity
  rw [← mul_right_inj' hmu1]
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range a0,
      ((μ : ℚ) + 1) * ∑ t ∈ Finset.range ((m i - i) / a0), ((i + t * a0 : ℕ) : ℚ) ^ μ =
        (a0 : ℚ) ^ μ * ((Polynomial.bernoulli (μ + 1)).eval ((m i : ℚ) / a0) -
          (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / a0)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsum := sum_apery_pow_eq_bernoulli_sub ((m i - i) / a0) i a0 μ ha0_pos
    have hmi_mod : m i % a0 = i := (hm i hi).1
    have hmi_ge : i ≤ m i := by
      by_cases hlt : m i < a0
      · have : m i = i := by
          rw [Nat.mod_eq_of_lt hlt] at hmi_mod
          exact hmi_mod
        omega
      · have hmod_le : m i % a0 ≤ m i := Nat.mod_le (m i) a0
        omega
    have hdvd : a0 ∣ m i - i := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : m i = (m i - i) + i := (Nat.sub_add_cancel hmi_ge).symm
      have hmod_eq : ((m i - i) % a0 + i % a0) % a0 = i := by
        rw [← Nat.add_mod, ← hsub, hmi_mod]
      have hlt1 : (m i - i) % a0 < a0 := Nat.mod_lt _ ha0_pos
      have hi_mod : i % a0 = i := Nat.mod_eq_of_lt hi
      rw [hi_mod] at hmod_eq
      rcases Nat.lt_or_ge ((m i - i) % a0 + i) a0 with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
      · have : ((m i - i) % a0 + i) % a0 = (m i - i) % a0 + i - a0 := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod_eq; omega
    have hmi_eq : i + ((m i - i) / a0) * a0 = m i := by
      have := Nat.div_mul_cancel hdvd
      omega
    rw [hmi_eq] at hsum
    simpa [Nat.cast_add, Nat.cast_mul] using hsum
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub,
      raabe_bernoulli_eval_zero a0 μ ha0_pos]
  have hB_exp : ∀ i ∈ Finset.range a0,
      (a0 : ℚ) ^ μ * (Polynomial.bernoulli (μ + 1)).eval ((m i : ℚ) / a0) =
        ∑ κ ∈ Finset.range (μ + 1),
          ((μ + 1).choose κ : ℚ) * bernoulli κ * ((a0 : ℚ) ^ ((κ : ℤ) - 1)) *
            (m i : ℚ) ^ (μ + 1 - κ) +
        (a0 : ℚ) ^ μ * bernoulli (μ + 1) := by
    intro i _
    change (a0 : ℚ) ^ μ *
      (∑ κ ∈ Finset.range (μ + 2),
        Polynomial.monomial (μ + 1 - κ) (bernoulli κ * ((μ + 1).choose κ : ℚ))).eval
          ((m i : ℚ) / a0) = _
    rw [Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_range_succ]
    simp only [Polynomial.eval_monomial, Nat.sub_self, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Finset.mem_range] at hκ
    rw [div_pow]
    have hpow : (a0 : ℚ) ^ μ / (a0 : ℚ) ^ (μ + 1 - κ) = (a0 : ℚ) ^ ((κ : ℤ) - 1) := by
      rw [← zpow_natCast (a0 : ℚ) μ, ← zpow_natCast (a0 : ℚ) (μ + 1 - κ), ← zpow_sub₀ ha0q]
      congr 1
      omega
    calc (a0 : ℚ) ^ μ *
          (bernoulli κ * ((μ + 1).choose κ : ℚ) *
            ((m i : ℚ) ^ (μ + 1 - κ) / (a0 : ℚ) ^ (μ + 1 - κ)))
        = ((a0 : ℚ) ^ μ / (a0 : ℚ) ^ (μ + 1 - κ)) *
            (bernoulli κ * ((μ + 1).choose κ : ℚ) * (m i : ℚ) ^ (μ + 1 - κ)) := by ring
      _ = ((μ + 1).choose κ : ℚ) * bernoulli κ * ((a0 : ℚ) ^ ((κ : ℤ) - 1)) *
            (m i : ℚ) ^ (μ + 1 - κ) := by rw [hpow]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hB_exp, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_comm]
  have hrhs_mul :
      ((μ : ℚ) + 1) *
        ((1 / ((μ : ℚ) + 1)) *
          ∑ κ ∈ Finset.range (μ + 1),
            ((μ + 1).choose κ : ℚ) * bernoulli κ *
              ((a0 : ℚ) ^ ((κ : ℤ) - 1)) *
              (∑ i ∈ Finset.range a0, (m i : ℚ) ^ (μ + 1 - κ)) +
          (bernoulli (μ + 1) / ((μ : ℚ) + 1)) * ((a0 : ℚ) ^ (μ + 1) - 1)) =
        ∑ κ ∈ Finset.range (μ + 1),
          (∑ i ∈ Finset.range a0,
            ((μ + 1).choose κ : ℚ) * bernoulli κ * ((a0 : ℚ) ^ ((κ : ℤ) - 1)) *
              (m i : ℚ) ^ (μ + 1 - κ)) +
          (a0 : ℚ) * ((a0 : ℚ) ^ μ * bernoulli (μ + 1)) - bernoulli (μ + 1) := by
    have h1 : ((μ : ℚ) + 1) * (1 / ((μ : ℚ) + 1)) = 1 := mul_one_div_cancel hmu1
    have h2 : ((μ : ℚ) + 1) * (bernoulli (μ + 1) / ((μ : ℚ) + 1)) = bernoulli (μ + 1) :=
      mul_div_cancel₀ _ hmu1
    rw [mul_add, ← mul_assoc, h1, one_mul, ← mul_assoc, h2]
    have hsum_eq : ∑ κ ∈ Finset.range (μ + 1),
        (∑ i ∈ Finset.range a0,
          ((μ + 1).choose κ : ℚ) * bernoulli κ * ((a0 : ℚ) ^ ((κ : ℤ) - 1)) *
            (m i : ℚ) ^ (μ + 1 - κ)) =
        ∑ κ ∈ Finset.range (μ + 1),
          ((μ + 1).choose κ : ℚ) * bernoulli κ * ((a0 : ℚ) ^ ((κ : ℤ) - 1)) *
            (∑ i ∈ Finset.range a0, (m i : ℚ) ^ (μ + 1 - κ)) := by
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [← Finset.mul_sum]
    rw [hsum_eq, pow_succ']
    ring
  rw [hrhs_mul]

/-! ## Refutations of Claim 2, Claim 3, Claim 9, Claim 10 -/

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h0 := h 2 0 (by norm_num) ![1, 2] (fun i => by fin_cases i <;> norm_num)
    (by decide) (fun i => by fin_cases i <;> norm_num) (fun _ => 0)
    (fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      refine ⟨by norm_num, ?_, Or.inl (by norm_num)⟩
      have hmem : (fun _ : Fin 2 => 0) ∈ denumSet ![1, 2] 0 := by
        rw [denumSet_mem (fun i => by fin_cases i <;> norm_num)]
        simp
      exact Finset.card_pos.mpr ⟨_, hmem⟩)
  have h1 := h0.1.1
  simp at h1

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h0 := h 0 1 2 (by norm_num) (by norm_num) (by decide)
  have h1 := h0.1.1
  norm_num at h1

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  let a : Fin 2 → ℕ := ![2, 3]
  have ha : ∀ i, 0 < a i := fun i => by fin_cases i <;> norm_num [a]
  have hgcd : Finset.univ.gcd a = 1 := by decide
  have hmin : ∀ i, a ⟨0, by omega⟩ ≤ a i := fun i => by fin_cases i <;> norm_num [a]
  let m : ℕ → ℕ := fun i => if i = 0 then 6 else 9
  have hm : ∀ i < a ⟨0, by omega⟩, isAperyElem (by norm_num) a 1 i (m i) := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by
      have : i < 2 := by simpa [a] using hi
      omega
    rcases hi2 with rfl | rfl
    · refine ⟨by norm_num [a, m], ?_, Or.inr ?_⟩
      · have hmem1 : ![3, 0] ∈ denumSet a 6 := by
          rw [denumSet_mem ha]; decide
        have hmem2 : ![0, 2] ∈ denumSet a 6 := by
          rw [denumSet_mem ha]; decide
        have hne : (![3, 0] : Fin 2 → ℕ) ≠ ![0, 2] := by decide
        have hsub : ({![3, 0], ![0, 2]} : Finset (Fin 2 → ℕ)) ⊆ denumSet a 6 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hc
        change 1 < (denumSet a 6).card
        omega
      · have hsub : denumSet a 4 ⊆ {![2, 0]} := by
          intro x hx
          rw [denumSet_mem ha] at hx
          have hx01 : x 0 * 2 + x 1 * 3 = 4 := by
            simpa [Fin.sum_univ_two, a] using hx
          have hx1 : x 1 = 0 := by omega
          have hx0 : x 0 = 2 := by omega
          rw [Finset.mem_singleton]
          ext j; fin_cases j <;> simp [hx0, hx1]
        have hc := Finset.card_le_card hsub
        simpa [denum, a, m] using hc
    · refine ⟨by norm_num [a, m], ?_, Or.inr ?_⟩
      · have hmem1 : ![3, 1] ∈ denumSet a 9 := by
          rw [denumSet_mem ha]; decide
        have hmem2 : ![0, 3] ∈ denumSet a 9 := by
          rw [denumSet_mem ha]; decide
        have hne : (![3, 1] : Fin 2 → ℕ) ≠ ![0, 3] := by decide
        have hsub : ({![3, 1], ![0, 3]} : Finset (Fin 2 → ℕ)) ⊆ denumSet a 9 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hc
        change 1 < (denumSet a 9).card
        omega
      · have hsub : denumSet a 7 ⊆ {![2, 1]} := by
          intro x hx
          rw [denumSet_mem ha] at hx
          have hx01 : x 0 * 2 + x 1 * 3 = 7 := by
            simpa [Fin.sum_univ_two, a] using hx
          have hx1 : x 1 = 1 := by omega
          have hx0 : x 0 = 2 := by omega
          rw [Finset.mem_singleton]
          ext j; fin_cases j <;> simp [hx0, hx1]
        have hc := Finset.card_le_card hsub
        simpa [denum, a, m] using hc
  have htrue := prove_claim_1 2 1 6 (by norm_num) a ha hgcd hmin m hm
  have hfalse := h 2 1 (by norm_num) a ha hgcd hmin m hm
  have heq := htrue.symm.trans hfalse
  simp only [a, m, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_ofNat] at heq
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  have hb6 : bernoulli 6 = 1 / 42 := by
    have hs := sum_bernoulli 7
    have hc70 : Nat.choose 7 0 = 1 := by decide
    have hc71 : Nat.choose 7 1 = 7 := by decide
    have hc72 : Nat.choose 7 2 = 21 := by decide
    have hc73 : Nat.choose 7 3 = 35 := by decide
    have hc74 : Nat.choose 7 4 = 35 := by decide
    have hc75 : Nat.choose 7 5 = 21 := by decide
    have hc76 : Nat.choose 7 6 = 7 := by decide
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
      bernoulli_one, bernoulli_two, hb3, hb4, hb5, hc70, hc71, hc72, hc73, hc74, hc75, hc76] at hs
    norm_num at hs
    linarith
  have hc72 : Nat.choose 7 2 = 21 := by decide
  have hc74 : Nat.choose 7 4 = 35 := by decide
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5, hb6, hb7,
    hc72, hc74, Finset.sum_range_succ, Finset.sum_range_zero] at heq

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  obtain ⟨h1, h2⟩ := h
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 :=
    Complex.isPrimitiveRoot_exp 5 (by norm_num)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have heq1 := h1 2 7 5 (by norm_num) (by norm_num) (by decide) ζ
    (hroot.ne_one (by norm_num)) (hroot.pow_eq_one)
  have heq2 := (h2 ζ hroot).2.2.1
  have hz5 : ζ ^ 5 = 1 := hroot.pow_eq_one
  have hz1 : ζ ≠ 1 := hroot.ne_one (by norm_num)
  have hz2 : ζ ^ 2 ≠ 1 := fun h => by
    have hdvd := hroot.dvd_of_pow_eq_one 2 h
    norm_num at hdvd
  have hz7 : ζ ^ 7 = ζ ^ 2 := by
    calc ζ ^ 7 = ζ ^ 5 * ζ ^ 2 := by ring
      _ = 1 * ζ ^ 2 := by rw [hz5]
      _ = ζ ^ 2 := one_mul _
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have := hroot.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, pow_zero, pow_one, add_assoc] using this
  have hdiff : ((7 : ℂ) * 5 * ((2 * (2 : ℂ) + 1) * 7 - 1)) / (2 * (ζ ^ 7 - 1)) -
      ((7 : ℂ) ^ 2 * ζ ^ 7) / (ζ ^ 7 - 1) ^ 2 + ζ / (ζ - 1) ^ 2 =
      784 * ζ + 555 * ζ ^ 2 + 912 * ζ ^ 3 + 664 * ζ ^ 4 + 455 := by
    calc ((7 : ℂ) * 5 * ((2 * (2 : ℂ) + 1) * 7 - 1)) / (2 * (ζ ^ 7 - 1)) -
          ((7 : ℂ) ^ 2 * ζ ^ 7) / (ζ ^ 7 - 1) ^ 2 + ζ / (ζ - 1) ^ 2
        = sWeightedSum ![7, 5] 2 1 ζ := by simpa using heq1.symm
      _ = 784 * ζ + 555 * ζ ^ 2 + 912 * ζ ^ 3 + 664 * ζ ^ 4 + 455 := heq2
  rw [hz7] at hdiff
  have hden1 : ζ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz2
  have hden2 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hpoly : (7 : ℂ) * 5 * ((2 * (2 : ℂ) + 1) * 7 - 1) * ((ζ ^ 2 - 1) * (ζ - 1) ^ 2) -
      2 * ((7 : ℂ) ^ 2 * ζ ^ 2) * (ζ - 1) ^ 2 + 2 * ζ * (ζ ^ 2 - 1) ^ 2 =
      2 * (ζ ^ 2 - 1) ^ 2 * (ζ - 1) ^ 2 *
        (784 * ζ + 555 * ζ ^ 2 + 912 * ζ ^ 3 + 664 * ζ ^ 4 + 455) := by
    field_simp [hden1, hden2] at hdiff
    linear_combination hdiff
  have hmul0 : 2 * (ζ ^ 2 - 1) ^ 2 * (ζ - 1) ^ 2 * ζ = 0 := by
    linear_combination
      -(1 * hpoly) -
      (2100 - 4736 * ζ - 198 * ζ ^ 2 + 6700 * ζ ^ 3 - 3034 * ζ ^ 4 -
        2160 * ζ ^ 5 + 1328 * ζ ^ 6) * hsum
  have hz0 : ζ = 0 := by
    rcases mul_eq_zero.mp hmul0 with hpre | hz0
    · exfalso
      rcases mul_eq_zero.mp hpre with hpre2 | hne2
      · rcases mul_eq_zero.mp hpre2 with h2z | hne1
        · norm_num at h2z
        · exact pow_ne_zero 2 hden1 hne1
      · exact pow_ne_zero 2 hden2 hne2
    · exact hz0
  have h01 : (0 : ℂ) ^ 5 = 1 := by rw [← hz0, hz5]
  norm_num at h01


/-! ## Geometric sum helpers and Proofs of Claims 5, 7, 8 -/

theorem geom_sum_mul_sub_one (y : ℂ) (l : ℕ) :
    (y - 1) * ∑ t ∈ Finset.range l, y ^ t = y ^ l - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem geom_linear_sum_mul_sub_one (y : ℂ) (l : ℕ) :
    (y - 1) ^ 2 * ∑ t ∈ Finset.range l, (t : ℂ) * y ^ t =
      (l : ℂ) * y ^ l * (y - 1) - y * (y ^ l - 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom_quad_sum_mul_sub_one (y : ℂ) (l : ℕ) :
    (y - 1) * ∑ t ∈ Finset.range l, (t : ℂ) ^ 2 * y ^ t =
      (l : ℂ) ^ 2 * y ^ l - ∑ t ∈ Finset.range l, (2 * (t : ℂ) + 1) * y ^ (t + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_range_id_complex (l : ℕ) :
    ∑ t ∈ Finset.range l, (t : ℂ) = (l : ℂ) * ((l : ℂ) - 1) / 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem th1_no_min {k p : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha_pos : ∀ i, 0 < a i) (hgcd : Finset.univ.gcd a = 1)
    (lam : ℂ) (hlam : lam ^ (a ⟨0, by omega⟩) ≠ 1)
    (m : ℕ → ℕ) (hm : ∀ i < a ⟨0, by omega⟩, isAperyElem hk a p i (m i)) :
    sWeightedSum a p 1 lam =
      (1 / (lam ^ (a ⟨0, by omega⟩) - 1)) *
        (∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℂ) * lam ^ (m i)) -
      ((a ⟨0, by omega⟩ : ℂ) * lam ^ (a ⟨0, by omega⟩) / (lam ^ (a ⟨0, by omega⟩) - 1) ^ 2) *
        (∑ i ∈ Finset.range (a ⟨0, by omega⟩), lam ^ (m i)) +
      lam / (lam - 1) ^ 2 := by
  set a0 := a ⟨0, by omega⟩
  have ha0_pos : 0 < a0 := ha_pos ⟨0, by omega⟩
  have hlam1 : lam ≠ 1 := fun h => hlam (by rw [h, one_pow])
  have hd_a0 : lam ^ a0 - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hd_1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hpart := tsum_nonRep_eq_apery_sum hk a ha_pos hgcd p m hm (fun n => lam ^ n * (n : ℂ))
  dsimp [sWeightedSum]
  simp only [pow_one]
  rw [hpart]
  have hterm : ∀ i ∈ Finset.range a0,
      ∑ t ∈ Finset.range ((m i - i) / a0), lam ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) =
        (m i : ℂ) * lam ^ (m i) / (lam ^ a0 - 1) -
        (i : ℂ) * lam ^ i / (lam ^ a0 - 1) -
        (a0 : ℂ) * lam ^ a0 * lam ^ (m i) / (lam ^ a0 - 1) ^ 2 +
        (a0 : ℂ) * lam ^ a0 * lam ^ i / (lam ^ a0 - 1) ^ 2 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hmi_mod : m i % a0 = i := (hm i hi).1
    have hmi_ge : i ≤ m i := by
      by_cases hlt : m i < a0
      · have : m i = i := by rw [Nat.mod_eq_of_lt hlt] at hmi_mod; exact hmi_mod
        omega
      · have := Nat.mod_le (m i) a0; omega
    have hdvd : a0 ∣ m i - i := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : m i = (m i - i) + i := (Nat.sub_add_cancel hmi_ge).symm
      have hmod_eq : ((m i - i) % a0 + i % a0) % a0 = i := by
        rw [← Nat.add_mod, ← hsub, hmi_mod]
      have hlt1 : (m i - i) % a0 < a0 := Nat.mod_lt _ ha0_pos
      have hi_mod : i % a0 = i := Nat.mod_eq_of_lt hi
      rw [hi_mod] at hmod_eq
      rcases Nat.lt_or_ge ((m i - i) % a0 + i) a0 with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
      · have : ((m i - i) % a0 + i) % a0 = (m i - i) % a0 + i - a0 := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod_eq; omega
    have hmi_eq : i + ((m i - i) / a0) * a0 = m i := by
      have := Nat.div_mul_cancel hdvd; omega
    set l := (m i - i) / a0
    have hli_c : (i : ℂ) + (l : ℂ) * (a0 : ℂ) = (m i : ℂ) := by exact_mod_cast hmi_eq
    have hlam_m : lam ^ i * (lam ^ a0) ^ l = lam ^ (m i) := by
      rw [← pow_mul, ← pow_add, mul_comm a0 l, hmi_eq]
    have hsum_split :
        ∑ t ∈ Finset.range l, lam ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) =
          lam ^ i * ((i : ℂ) * ∑ t ∈ Finset.range l, (lam ^ a0) ^ t +
            (a0 : ℂ) * ∑ t ∈ Finset.range l, (t : ℂ) * (lam ^ a0) ^ t) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, pow_mul]
      push_cast
      ring
    rw [hsum_split]
    have hs0 := geom_sum_mul_sub_one (lam ^ a0) l
    have hs1 := geom_linear_sum_mul_sub_one (lam ^ a0) l
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_a0)
    calc (lam ^ a0 - 1) ^ 2 *
          (lam ^ i * ((i : ℂ) * ∑ t ∈ Finset.range l, (lam ^ a0) ^ t +
            (a0 : ℂ) * ∑ t ∈ Finset.range l, (t : ℂ) * (lam ^ a0) ^ t))
        = lam ^ i * ((i : ℂ) * (lam ^ a0 - 1) * ((lam ^ a0 - 1) * ∑ t ∈ Finset.range l, (lam ^ a0) ^ t) +
            (a0 : ℂ) * ((lam ^ a0 - 1) ^ 2 * ∑ t ∈ Finset.range l, (t : ℂ) * (lam ^ a0) ^ t)) := by ring
      _ = lam ^ i * ((i : ℂ) * (lam ^ a0 - 1) * ((lam ^ a0) ^ l - 1) +
            (a0 : ℂ) * ((l : ℂ) * (lam ^ a0) ^ l * (lam ^ a0 - 1) - lam ^ a0 * ((lam ^ a0) ^ l - 1))) := by
            rw [hs0, hs1]
      _ = ((i : ℂ) + (l : ℂ) * (a0 : ℂ)) * (lam ^ i * (lam ^ a0) ^ l) * (lam ^ a0 - 1) -
            (i : ℂ) * lam ^ i * (lam ^ a0 - 1) -
            (a0 : ℂ) * lam ^ a0 * (lam ^ i * (lam ^ a0) ^ l) +
            (a0 : ℂ) * lam ^ a0 * lam ^ i := by ring
      _ = (m i : ℂ) * lam ^ (m i) * (lam ^ a0 - 1) -
            (i : ℂ) * lam ^ i * (lam ^ a0 - 1) -
            (a0 : ℂ) * lam ^ a0 * lam ^ (m i) +
            (a0 : ℂ) * lam ^ a0 * lam ^ i := by rw [hli_c, hlam_m]
      _ = (lam ^ a0 - 1) ^ 2 *
            ((m i : ℂ) * lam ^ (m i) / (lam ^ a0 - 1) -
             (i : ℂ) * lam ^ i / (lam ^ a0 - 1) -
             (a0 : ℂ) * lam ^ a0 * lam ^ (m i) / (lam ^ a0 - 1) ^ 2 +
             (a0 : ℂ) * lam ^ a0 * lam ^ i / (lam ^ a0 - 1) ^ 2) := by
            field_simp [hd_a0]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have ha0_0 := geom_sum_mul_sub_one lam a0
  have ha0_1 := geom_linear_sum_mul_sub_one lam a0
  have hS0 : ∑ i ∈ Finset.range a0, lam ^ i = (lam ^ a0 - 1) / (lam - 1) := by
    field_simp [hd_1]; rw [mul_comm _ (lam - 1)]; exact ha0_0
  have hS1 : ∑ i ∈ Finset.range a0, (i : ℂ) * lam ^ i =
      ((a0 : ℂ) * lam ^ a0 * (lam - 1) - lam * (lam ^ a0 - 1)) / (lam - 1) ^ 2 := by
    field_simp [hd_1]; rw [mul_comm _ ((lam - 1) ^ 2)]; exact ha0_1
  rw [hS0, hS1]
  field_simp [hd_a0, hd_1]
  ring

theorem prove_claim_5 : claim_5 := by
  intro k p hk a ha_pos hgcd _ha_min lam hlam m hm
  exact th1_no_min hk a ha_pos hgcd lam hlam m hm

theorem prove_claim_7 : claim_7 := by
  intro k p hk a ha_pos hgcd _ha_min lam hlam0 hlam1 hlam_pow m hm
  set a0 := a ⟨0, by omega⟩
  have ha0_pos : 0 < a0 := ha_pos ⟨0, by omega⟩
  have ha0c : (a0 : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha0_pos
  have hd1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hpart := tsum_nonRep_eq_apery_sum hk a ha_pos hgcd p m hm (fun n => lam ^ n * (n : ℂ))
  dsimp [sWeightedSum]
  simp only [pow_one]
  rw [hpart]
  have hterm : ∀ i ∈ Finset.range a0,
      ∑ t ∈ Finset.range ((m i - i) / a0), lam ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) =
        ((m i : ℂ) ^ 2 / (2 * (a0 : ℂ)) - (m i : ℂ) / 2) * lam ^ i -
        ((i : ℂ) ^ 2 / (2 * (a0 : ℂ)) - (i : ℂ) / 2) * lam ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hmi_mod : m i % a0 = i := (hm i hi).1
    have hmi_ge : i ≤ m i := by
      by_cases hlt : m i < a0
      · have : m i = i := by rw [Nat.mod_eq_of_lt hlt] at hmi_mod; exact hmi_mod
        omega
      · have := Nat.mod_le (m i) a0; omega
    have hdvd : a0 ∣ m i - i := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : m i = (m i - i) + i := (Nat.sub_add_cancel hmi_ge).symm
      have hmod_eq : ((m i - i) % a0 + i % a0) % a0 = i := by
        rw [← Nat.add_mod, ← hsub, hmi_mod]
      have hlt1 : (m i - i) % a0 < a0 := Nat.mod_lt _ ha0_pos
      have hi_mod : i % a0 = i := Nat.mod_eq_of_lt hi
      rw [hi_mod] at hmod_eq
      rcases Nat.lt_or_ge ((m i - i) % a0 + i) a0 with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
      · have : ((m i - i) % a0 + i) % a0 = (m i - i) % a0 + i - a0 := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod_eq; omega
    have hmi_eq : i + ((m i - i) / a0) * a0 = m i := by
      have := Nat.div_mul_cancel hdvd; omega
    set l := (m i - i) / a0
    have hli_c : (i : ℂ) + (l : ℂ) * (a0 : ℂ) = (m i : ℂ) := by exact_mod_cast hmi_eq
    have hsum_split :
        ∑ t ∈ Finset.range l, lam ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) =
          lam ^ i * ((l : ℂ) * (i : ℂ) + (a0 : ℂ) * ∑ t ∈ Finset.range l, (t : ℂ)) := by
      have hconst : ∑ _t ∈ Finset.range l, lam ^ i * (i : ℂ) = lam ^ i * ((l : ℂ) * (i : ℂ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [mul_add, ← hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, mul_comm t a0, pow_mul, hlam_pow, one_pow, mul_one]
      push_cast
      ring
    rw [hsum_split, sum_range_id_complex]
    have hl_eq : (l : ℂ) = ((m i : ℂ) - (i : ℂ)) / (a0 : ℂ) := by
      field_simp [ha0c]; linear_combination hli_c
    rw [hl_eq]
    field_simp [ha0c]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hS0 : ∑ i ∈ Finset.range a0, lam ^ i = 0 := by
    have := geom_sum_mul_sub_one lam a0
    rw [hlam_pow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left hd1
  have hS0_shift : ∑ i ∈ Finset.range a0, lam ^ (i + 1) = 0 := by
    have : ∑ i ∈ Finset.range a0, lam ^ (i + 1) = lam * ∑ i ∈ Finset.range a0, lam ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    rw [this, hS0, mul_zero]
  have hS1 : ∑ i ∈ Finset.range a0, (i : ℂ) * lam ^ i = (a0 : ℂ) / (lam - 1) := by
    have hmul := geom_linear_sum_mul_sub_one lam a0
    rw [hlam_pow, sub_self, mul_zero, sub_zero] at hmul
    apply mul_left_cancel₀ (pow_ne_zero 2 hd1)
    calc (lam - 1) ^ 2 * ∑ i ∈ Finset.range a0, (i : ℂ) * lam ^ i
        = (a0 : ℂ) * 1 * (lam - 1) := hmul
      _ = (lam - 1) ^ 2 * ((a0 : ℂ) / (lam - 1)) := by field_simp [hd1]
  have hS1_shift : ∑ i ∈ Finset.range a0, (2 * (i : ℂ) + 1) * lam ^ (i + 1) =
      2 * (a0 : ℂ) * lam / (lam - 1) := by
    have hsp : ∑ i ∈ Finset.range a0, (2 * (i : ℂ) + 1) * lam ^ (i + 1) =
        2 * lam * ∑ i ∈ Finset.range a0, (i : ℂ) * lam ^ i + ∑ i ∈ Finset.range a0, lam ^ (i + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [hsp, hS1, hS0_shift, add_zero]
    ring
  have hS2 : ∑ i ∈ Finset.range a0, (i : ℂ) ^ 2 * lam ^ i =
      ((a0 : ℂ) ^ 2 * (lam - 1) - 2 * (a0 : ℂ) * lam) / (lam - 1) ^ 2 := by
    have hq := geom_quad_sum_mul_sub_one lam a0
    rw [hlam_pow, mul_one, hS1_shift] at hq
    apply mul_left_cancel₀ hd1
    calc (lam - 1) * ∑ i ∈ Finset.range a0, (i : ℂ) ^ 2 * lam ^ i
        = (a0 : ℂ) ^ 2 - 2 * (a0 : ℂ) * lam / (lam - 1) := hq
      _ = (lam - 1) * (((a0 : ℂ) ^ 2 * (lam - 1) - 2 * (a0 : ℂ) * lam) / (lam - 1) ^ 2) := by
          field_simp [hd1]
  have hfirst :
      ∑ i ∈ Finset.range a0, ((m i : ℂ) ^ 2 / (2 * (a0 : ℂ)) - (m i : ℂ) / 2) * lam ^ i =
        (1 / (2 * (a0 : ℂ))) * ∑ i ∈ Finset.range a0, (m i : ℂ) ^ 2 * lam ^ i -
        (1 / 2 : ℂ) * ∑ i ∈ Finset.range a0, (m i : ℂ) * lam ^ i := by
    symm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsecond :
      ∑ i ∈ Finset.range a0, ((i : ℂ) ^ 2 / (2 * (a0 : ℂ)) - (i : ℂ) / 2) * lam ^ i =
        -(lam / (lam - 1) ^ 2) := by
    have hsp : ∑ i ∈ Finset.range a0, ((i : ℂ) ^ 2 / (2 * (a0 : ℂ)) - (i : ℂ) / 2) * lam ^ i =
        (1 / (2 * (a0 : ℂ))) * ∑ i ∈ Finset.range a0, (i : ℂ) ^ 2 * lam ^ i -
        (1 / 2 : ℂ) * ∑ i ∈ Finset.range a0, (i : ℂ) * lam ^ i := by
      symm
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsp, hS2, hS1]
    field_simp [ha0c, hd1]
    ring
  rw [hfirst, hsecond]
  change (1 / (2 * (a0 : ℂ))) * ∑ i ∈ Finset.range a0, (m i : ℂ) ^ 2 * lam ^ i -
      (1 / 2 : ℂ) * ∑ i ∈ Finset.range a0, (m i : ℂ) * lam ^ i - -(lam / (lam - 1) ^ 2) =
    (1 / (2 * (a0 : ℂ))) * ∑ i ∈ Finset.range a0, (m i : ℂ) ^ 2 * lam ^ i -
      (1 / 2 : ℂ) * ∑ i ∈ Finset.range a0, (m i : ℂ) * lam ^ i + lam / (lam - 1) ^ 2
  rw [sub_neg_eq_add]

theorem prove_claim_8 : claim_8 := by
  intro k p hk a ha_pos hgcd ha_min hodd m hm
  set a0 := a ⟨0, by omega⟩
  have hneg_pow : (-1 : ℂ) ^ a0 = -1 := Odd.neg_one_pow hodd
  have hne : (-1 : ℂ) ^ a0 ≠ 1 := by rw [hneg_pow]; norm_num
  have hth := prove_claim_5 k p hk a ha_pos hgcd ha_min (-1 : ℂ) hne m hm
  change (-1 : ℂ) ^ a0 = -1 at hneg_pow
  rw [hth, hneg_pow]
  have hsum1 : ∑ i ∈ Finset.range a0, (m i : ℂ) * (-1 : ℂ) ^ (m i) =
      ∑ i ∈ Finset.range a0, (-1 : ℂ) ^ (m i) * (m i : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  change (1 / ((-1 : ℂ) - 1)) * ∑ i ∈ Finset.range (a ⟨0, by omega⟩), (m i : ℂ) * (-1 : ℂ) ^ (m i) -
      ((a ⟨0, by omega⟩ : ℂ) * (-1 : ℂ) / ((-1 : ℂ) - 1) ^ 2) *
        ∑ i ∈ Finset.range (a ⟨0, by omega⟩), (-1 : ℂ) ^ (m i) +
      (-1 : ℂ) / ((-1 : ℂ) - 1) ^ 2 = _
  rw [hsum1]
  ring

/-! ## Proof of Claim 6 (Corollary 3) -/

theorem denum_two_var_apery (a b p j : ℕ) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hj : j < a) :
    p < denum ![a, b] (b * (p * a + j)) ∧
    (b * (p * a + j) < a ∨ denum ![a, b] (b * (p * a + j) - a) ≤ p) := by
  let arr : Fin 2 → ℕ := ![a, b]
  have harr_pos : ∀ i : Fin 2, 0 < arr i := fun i => by fin_cases i <;> assumption
  constructor
  · let phi : ℕ → (Fin 2 → ℕ) := fun s => ![s * b, p * a + j - s * a]
    have hinj : Set.InjOn phi (Finset.range (p + 1) : Set ℕ) := by
      intro s _ t _ hst
      have h0 := congrFun hst 0
      simp only [phi, Matrix.cons_val_zero] at h0
      exact Nat.eq_of_mul_eq_mul_right hb h0
    have hmem : ∀ s ∈ Finset.range (p + 1), phi s ∈ denumSet arr (b * (p * a + j)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [denumSet_mem harr_pos]
      have hle : s * a ≤ p * a + j := by nlinarith
      simp only [phi, arr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hsub : (p * a + j - s * a) * b = (p * a + j) * b - s * a * b := Nat.sub_mul _ _ _
      zify [hle]
      ring
    have hcard : (Finset.range (p + 1)).card ≤ (denumSet arr (b * (p * a + j))).card :=
      Finset.card_le_card_of_injOn phi (fun s hs => Finset.mem_coe.mpr (hmem s (Finset.mem_coe.mp hs))) hinj
    rw [Finset.card_range] at hcard
    exact Nat.lt_of_succ_le hcard
  · by_cases hlt : b * (p * a + j) < a
    · exact Or.inl hlt
    · right
      rw [not_lt] at hlt
      let psi : ℕ → (Fin 2 → ℕ) := fun s => ![s * b - 1, p * a + j - s * a]
      have hsub : denumSet arr (b * (p * a + j) - a) ⊆ (Finset.Ico 1 (p + 1)).image psi := by
        intro x hx
        rw [denumSet_mem harr_pos] at hx
        have hx01 : x 0 * a + x 1 * b = b * (p * a + j) - a := by
          simpa [arr, Fin.sum_univ_two] using hx
        have hx_eq : (x 0 + 1) * a + x 1 * b = b * (p * a + j) := by
          have : (x 0 + 1) * a + x 1 * b = x 0 * a + x 1 * b + a := by ring
          rw [this, hx01, Nat.sub_add_cancel hlt]
        have hdvd_b : b ∣ (x 0 + 1) * a := by
          refine ⟨p * a + j - x 1, ?_⟩
          have hle1 : x 1 * b ≤ b * (p * a + j) := by omega
          have hle2 : x 1 ≤ p * a + j := by nlinarith
          zify [hle2]
          linarith
        have hcop_ba : Nat.Coprime b a := hcop.symm
        have hdvd : b ∣ x 0 + 1 := hcop_ba.dvd_of_dvd_mul_right hdvd_b
        rcases hdvd with ⟨s, hs⟩
        have hs1 : 1 ≤ s := by
          by_contra hs0
          have : s = 0 := by omega
          subst this; omega
        have hmul_b : (s * a + x 1) * b = (p * a + j) * b := by
          calc (s * a + x 1) * b = (b * s) * a + x 1 * b := by ring
            _ = (x 0 + 1) * a + x 1 * b := by rw [← hs]
            _ = b * (p * a + j) := hx_eq
            _ = (p * a + j) * b := mul_comm _ _
        have hlin : s * a + x 1 = p * a + j := Nat.eq_of_mul_eq_mul_right hb hmul_b
        have hsp : s ≤ p := by nlinarith
        rw [Finset.mem_image]
        refine ⟨s, Finset.mem_Ico.mpr ⟨hs1, Nat.lt_succ_of_le hsp⟩, ?_⟩
        have h0' : x 0 = s * b - 1 := by rw [mul_comm s b]; omega
        have h1' : x 1 = p * a + j - s * a := by omega
        ext i
        fin_cases i
        · simpa [psi] using h0'.symm
        · simpa [psi] using h1'.symm
      have hcard := Finset.card_le_card hsub
      have himg := Finset.card_image_le (s := Finset.Ico 1 (p + 1)) (f := psi)
      have hico : (Finset.Ico 1 (p + 1)).card = p := by simp
      change (denumSet arr (b * (p * a + j) - a)).card ≤ p
      omega

theorem prove_claim_6 : claim_6 := by
  intro p a b ha hb hcop lam hlam_a hlam_b
  let arr : Fin 2 → ℕ := ![a, b]
  have harr_pos : ∀ i : Fin 2, 0 < arr i := fun i => by fin_cases i <;> assumption
  have hgcd : Finset.univ.gcd arr = 1 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.gcd_insert, Finset.gcd_singleton]
    simp only [arr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : GCDMonoid.gcd a (normalize b) ∣ a := gcd_dvd_left a (normalize b)
    have h2 : GCDMonoid.gcd a (normalize b) ∣ b :=
      dvd_trans (gcd_dvd_right a (normalize b)) (associated_normalize b).dvd'
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  -- Modular inverse of b mod a
  have hgab := Nat.gcd_eq_gcd_ab b a
  rw [hcop.symm.gcd_eq_one] at hgab
  have ha_ne : (a : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  let inv : ℕ := ((Nat.gcdA b a % (a : ℤ) + a) % a).toNat
  have hinv_lt : inv < a := by
    have hmod_nonneg : 0 ≤ (Nat.gcdA b a % (a : ℤ) + a) % a :=
      Int.emod_nonneg _ ha_ne
    have hmod_lt : (Nat.gcdA b a % (a : ℤ) + a) % a < a :=
      Int.emod_lt_of_pos _ (by exact_mod_cast ha)
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hmod_nonneg]
    exact hmod_lt
  have hinv_mul : (b * inv) % a = 1 % a := by
    have hZ : ((b : ℤ) * (inv : ℤ)) % (a : ℤ) = 1 % (a : ℤ) := by
      have hmod_nonneg : 0 ≤ (Nat.gcdA b a % (a : ℤ) + a) % a := Int.emod_nonneg _ ha_ne
      have hinvZ : (inv : ℤ) = (Nat.gcdA b a % (a : ℤ) + a) % a := Int.toNat_of_nonneg hmod_nonneg
      rw [hinvZ, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h1 : (b : ℤ) * (Nat.gcdA b a % (a : ℤ) + a) =
          (b : ℤ) * Nat.gcdA b a - (b : ℤ) * (Nat.gcdA b a / a * a) + (b : ℤ) * a := by
        have hdm := Int.mul_ediv_add_emod (Nat.gcdA b a) a
        linear_combination (b : ℤ) * hdm
      have h2 : (b : ℤ) * Nat.gcdA b a = 1 - (a : ℤ) * Nat.gcdB b a := by
        linear_combination -hgab
      have h3 : ((b : ℤ) * (Nat.gcdA b a % (a : ℤ) + a)) =
          1 + (a : ℤ) * (-(Nat.gcdB b a) - (b : ℤ) * (Nat.gcdA b a / a) + (b : ℤ)) := by
        rw [h1, h2]; ring
      rw [h3, Int.add_mul_emod_self_left]
    exact_mod_cast hZ
  let m : ℕ → ℕ := fun i => b * (p * a + (inv * i) % a)
  have hm : ∀ i < arr ⟨0, by omega⟩, isAperyElem (by norm_num) arr p i (m i) := by
    intro i hi
    have hia : i < a := by simpa [arr] using hi
    change m i % a = i ∧ p < denum arr (m i) ∧ (m i < a ∨ denum arr (m i - a) ≤ p)
    have hj_lt : (inv * i) % a < a := Nat.mod_lt _ ha
    have hmod_i : m i % a = i := by
      dsimp [m]
      calc (b * (p * a + (inv * i) % a)) % a
          = ((b * (p * a)) + b * ((inv * i) % a)) % a := by rw [mul_add]
        _ = (b * ((inv * i) % a)) % a := by
            rw [Nat.add_mod, show b * (p * a) = (b * p) * a by ring, Nat.mul_mod_left, zero_add,
                Nat.mod_mod]
        _ = ((b * inv) * i) % a := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
        _ = ((b * inv) % a * (i % a)) % a := Nat.mul_mod _ _ _
        _ = (1 % a * (i % a)) % a := by rw [hinv_mul]
        _ = (1 * i) % a := (Nat.mul_mod 1 i a).symm
        _ = i := by rw [one_mul, Nat.mod_eq_of_lt hia]
    exact ⟨hmod_i, denum_two_var_apery a b p ((inv * i) % a) ha hb hcop hj_lt⟩
  have hth := th1_no_min (by norm_num) arr harr_pos hgcd lam (by simpa [arr] using hlam_a) m hm
  change sWeightedSum arr p 1 lam = _ at hth
  have hsum_bij : ∀ (g : ℕ → ℂ),
      ∑ i ∈ Finset.range a, g (m i) = ∑ j ∈ Finset.range a, g (b * (p * a + j)) := by
    intro g
    refine Finset.sum_nbij' (fun i => (inv * i) % a) (fun j => (b * j) % a) ?_ ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_range]; exact Nat.mod_lt _ ha
    · intro j _; rw [Finset.mem_range]; exact Nat.mod_lt _ ha
    · intro i hi
      rw [Finset.mem_range] at hi
      calc (b * ((inv * i) % a)) % a
          = ((b * inv) * i) % a := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
        _ = ((b * inv) % a * (i % a)) % a := Nat.mul_mod _ _ _
        _ = (1 % a * (i % a)) % a := by rw [hinv_mul]
        _ = (1 * i) % a := (Nat.mul_mod 1 i a).symm
        _ = i := by rw [one_mul, Nat.mod_eq_of_lt hi]
    · intro j hj
      rw [Finset.mem_range] at hj
      calc (inv * ((b * j) % a)) % a
          = ((inv * b) * j) % a := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
        _ = ((b * inv) % a * (j % a)) % a := by rw [mul_comm inv b, Nat.mul_mod]
        _ = (1 % a * (j % a)) % a := by rw [hinv_mul]
        _ = (1 * j) % a := (Nat.mul_mod 1 j a).symm
        _ = j := by rw [one_mul, Nat.mod_eq_of_lt hj]
    · intro i _; rfl
  have hS1_val : ∑ i ∈ Finset.range a, (m i : ℂ) * lam ^ (m i) =
      (b : ℂ) * lam ^ (p * a * b) *
        ((p : ℂ) * a * ∑ j ∈ Finset.range a, (lam ^ b) ^ j +
          ∑ j ∈ Finset.range a, (j : ℂ) * (lam ^ b) ^ j) := by
    rw [hsum_bij (fun x => (x : ℂ) * lam ^ x)]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : lam ^ (b * (p * a) + b * j) = lam ^ (p * a * b) * (lam ^ b) ^ j := by
      rw [show b * (p * a) = p * a * b by ring, pow_add, pow_mul lam b j]
    rw [hpow]
    push_cast
    ring
  have hS0_val : ∑ i ∈ Finset.range a, lam ^ (m i) =
      lam ^ (p * a * b) * ∑ j ∈ Finset.range a, (lam ^ b) ^ j := by
    rw [hsum_bij (fun x => lam ^ x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, show b * (p * a) = p * a * b by ring, pow_add, pow_mul lam b j]
  have hlam1 : lam ≠ 1 := fun h => hlam_a (by rw [h, one_pow])
  have hd_1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hd_a : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlam_a
  have hd_b : lam ^ b - 1 ≠ 0 := sub_ne_zero.mpr hlam_b
  have hg0 : ∑ j ∈ Finset.range a, (lam ^ b) ^ j = (lam ^ (a * b) - 1) / (lam ^ b - 1) := by
    have h := geom_sum_mul_sub_one (lam ^ b) a
    rw [← pow_mul, mul_comm b a] at h
    field_simp [hd_b]
    rw [mul_comm _ (lam ^ b - 1)]
    exact h
  have hg1 : ∑ j ∈ Finset.range a, (j : ℂ) * (lam ^ b) ^ j =
      ((a : ℂ) * lam ^ (a * b) * (lam ^ b - 1) - lam ^ b * (lam ^ (a * b) - 1)) / (lam ^ b - 1) ^ 2 := by
    have h := geom_linear_sum_mul_sub_one (lam ^ b) a
    rw [← pow_mul, mul_comm b a] at h
    field_simp [hd_b]
    rw [mul_comm _ ((lam ^ b - 1) ^ 2)]
    exact h
  change sWeightedSum arr p 1 lam = _
  rw [hth]
  rw [show arr ⟨0, by omega⟩ = a from rfl]
  rw [hS1_val, hS0_val, hg0, hg1]
  have hpow_add : lam ^ (a + b) = lam ^ a * lam ^ b := pow_add lam a b
  rw [hpow_add]
  field_simp [hd_1, hd_a, hd_b]
  ring

/-! ## Proof of Claim 4 (Theorem 2) -/

theorem poly_sub_comp_X_sub_one_deg (P : Polynomial ℤ) (n : ℕ) (hdeg : P.natDegree ≤ n + 1) :
    (P - P.comp (Polynomial.X - 1)).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rcases Nat.lt_or_ge (n + 1) j with hgt | hle
  · have hP : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
    have hcomp_deg : (P.comp (Polynomial.X - 1)).natDegree ≤ n + 1 := by
      have hx1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
      calc (P.comp (Polynomial.X - 1)).natDegree
          ≤ P.natDegree * (Polynomial.X - 1 : Polynomial ℤ).natDegree := Polynomial.natDegree_comp_le
        _ ≤ (n + 1) * 1 := Nat.mul_le_mul hdeg (by rw [hx1])
        _ = n + 1 := mul_one _
    have hC : (P.comp (Polynomial.X - 1)).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hcomp_deg hgt)
    rw [Polynomial.coeff_sub, hP, hC, sub_self]
  · have hj_eq : j = n + 1 := by omega
    subst hj_eq
    let R : Polynomial ℤ := P - Polynomial.C (P.coeff (n + 1)) * Polynomial.X ^ (n + 1)
    have hR_deg : R.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
      by_cases hm_eq : m = n + 1
      · subst hm_eq; simp
      · have hgt : n + 1 < m := by omega
        have hP0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
        simp [hm_eq, hP0]
    have hR_comp_deg : (R.comp (Polynomial.X - 1)).natDegree ≤ n := by
      have hx1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
      calc (R.comp (Polynomial.X - 1)).natDegree
          ≤ R.natDegree * (Polynomial.X - 1 : Polynomial ℤ).natDegree := Polynomial.natDegree_comp_le
        _ ≤ n * 1 := Nat.mul_le_mul hR_deg (by rw [hx1])
        _ = n := mul_one _
    have hR_comp_0 : (R.comp (Polynomial.X - 1)).coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR_comp_deg (Nat.lt_succ_self n))
    have hR_0 : R.coeff (n + 1) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_pos rfl, sub_self]
    have hmonic : (Polynomial.X - 1 : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C 1
    have hpow_monic : ((Polynomial.X - 1 : Polynomial ℤ) ^ (n + 1)).Monic := hmonic.pow (n + 1)
    have hpow_deg : ((Polynomial.X - 1 : Polynomial ℤ) ^ (n + 1)).natDegree = n + 1 := by
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
    have hpow_coeff : ((Polynomial.X - 1 : Polynomial ℤ) ^ (n + 1)).coeff (n + 1) = 1 := by
      simpa [hpow_deg] using hpow_monic.coeff_natDegree
    have hP_eq : P = R + Polynomial.C (P.coeff (n + 1)) * Polynomial.X ^ (n + 1) := by
      dsimp [R]; ring
    have hsub_eq : P - P.comp (Polynomial.X - 1) =
        (R - R.comp (Polynomial.X - 1)) +
        Polynomial.C (P.coeff (n + 1)) * (Polynomial.X ^ (n + 1) - (Polynomial.X - 1) ^ (n + 1)) := by
      conv_lhs => rw [hP_eq]
      simp only [Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      ring
    rw [hsub_eq, Polynomial.coeff_add, Polynomial.coeff_sub, hR_0, hR_comp_0, sub_zero, zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl,
        hpow_coeff, sub_self, mul_zero]

theorem poly_fin_diff_zero (n : ℕ) (P : Polynomial ℤ) (hdeg : P.natDegree ≤ n) :
    ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * P.eval (-(k : ℤ)) = 0 := by
  induction n generalizing P with
  | zero =>
    have hP := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hP]
    simp [Finset.sum_range_succ]
  | succ n ih =>
    let Q := P - P.comp (Polynomial.X - 1)
    have hQ_deg : Q.natDegree ≤ n := poly_sub_comp_X_sub_one_deg P n hdeg
    have hih := ih Q hQ_deg
    have hsplit :
        ∑ k ∈ Finset.range (n + 3), (-1 : ℤ) ^ k * ((n + 2).choose k : ℤ) * P.eval (-(k : ℤ)) =
          ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * Q.eval (-(k : ℤ)) := by
      have h1 : ∑ k ∈ Finset.range (n + 3),
          (-1 : ℤ) ^ k * ((n + 2).choose k : ℤ) * P.eval (-(k : ℤ)) =
          P.eval 0 + ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (k + 1) * (((n + 1).choose (k + 1) + (n + 1).choose k : ℕ) : ℤ) *
              P.eval (-((k + 1 : ℕ) : ℤ)) +
            (-1 : ℤ) ^ (n + 2) * P.eval (-((n + 2 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, neg_zero,
          Nat.choose_self, mul_one]
        have hch : ∀ k ∈ Finset.range (n + 1), (n + 2).choose (k + 1) = (n + 1).choose (k + 1) + (n + 1).choose k :=
          fun k _ => by rw [Nat.choose_succ_succ, add_comm]
        have hinner : ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (k + 1) * ((n + 2).choose (k + 1) : ℤ) * P.eval (-((k + 1 : ℕ) : ℤ)) =
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ (k + 1) * (((n + 1).choose (k + 1) + (n + 1).choose k : ℕ) : ℤ) *
                P.eval (-((k + 1 : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hch k hk]
        rw [hinner]
        ring
      have hQ_eval : ∀ k : ℕ, Q.eval (-(k : ℤ)) = P.eval (-(k : ℤ)) - P.eval (-((k + 1 : ℕ) : ℤ)) := by
        intro k
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
        congr 2
        push_cast
        ring
      simp_rw [hQ_eval, mul_sub, Finset.sum_sub_distrib]
      rw [h1]
      have hS1 : ∑ k ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * P.eval (-(k : ℤ)) =
          P.eval 0 + ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) * P.eval (-((k + 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ']
        simp [pow_zero, Nat.choose_zero_right]
        rw [add_comm _ (P.eval 0)]
      have hS2 : ∑ k ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * P.eval (-((k + 1 : ℕ) : ℤ)) =
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * P.eval (-((k + 1 : ℕ) : ℤ))) +
          (-1 : ℤ) ^ (n + 1) * P.eval (-((n + 2 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, mul_one]
      rw [hS1, hS2]
      have hsum_split : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (k + 1) * (((n + 1).choose (k + 1) + (n + 1).choose k : ℕ) : ℤ) *
            P.eval (-((k + 1 : ℕ) : ℤ)) =
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) * P.eval (-((k + 1 : ℕ) : ℤ))) -
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * P.eval (-((k + 1 : ℕ) : ℤ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [pow_succ']
        ring
      rw [hsum_split, pow_succ' (-1 : ℤ) (n + 1)]
      ring
    rw [hsplit]
    exact hih

theorem int_fin_diff_pow_zero (n : ℕ) (x : ℤ) :
    ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * (x - (k : ℤ)) ^ n = 0 := by
  let P : Polynomial ℤ := (Polynomial.C x + Polynomial.X) ^ n
  have hdeg : P.natDegree ≤ n := by
    have h1 : (Polynomial.C x + Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    calc P.natDegree ≤ n * (Polynomial.C x + Polynomial.X).natDegree := Polynomial.natDegree_pow_le
      _ ≤ n * 1 := Nat.mul_le_mul_left n h1
      _ = n := mul_one n
  have h := poly_fin_diff_zero n P hdeg
  simpa [P, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    sub_eq_add_neg] using h

theorem eulerian_self_eq_zero (n : ℕ) (hn : 1 ≤ n) : eulerian n n = 0 := by
  have h := int_fin_diff_pow_zero n ((n + 1 : ℕ) : ℤ)
  rw [Finset.sum_range_succ] at h
  have hlast : (-1 : ℤ) ^ (n + 1) * ((n + 1).choose (n + 1) : ℤ) *
      (((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ n = 0 := by
    simp [zero_pow (by omega : n ≠ 0)]
  rw [hlast, add_zero] at h
  dsimp [eulerian]
  rw [← h]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp hk
  congr 1
  congr 1
  omega

theorem eulerian_symm (n j : ℕ) (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    eulerian n (n - j) = eulerian n (j - 1) := by
  have h := int_fin_diff_pow_zero n (j : ℤ)
  have hsplit : Finset.range (n + 2) = Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) (n + 2)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range j) ({j} ∪ Finset.Ico (j + 1) (n + 2)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
    omega
  have hdisj2 : Disjoint ({j} : Finset ℕ) (Finset.Ico (j + 1) (n + 2)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton] at h
  have hmid : (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((j : ℤ) - (j : ℤ)) ^ n = 0 := by
    simp [zero_pow (by omega : n ≠ 0)]
  rw [hmid, zero_add] at h
  have hleft : ∑ k ∈ Finset.range j, (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * ((j : ℤ) - (k : ℤ)) ^ n =
      eulerian n (j - 1) := by
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq]
    dsimp [eulerian]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hle : k ≤ j - 1 := Nat.lt_succ_iff.mp hk
    congr 1
    congr 1
    omega
  have hright : ∑ k ∈ Finset.Ico (j + 1) (n + 2),
      (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * ((j : ℤ) - (k : ℤ)) ^ n =
      -(eulerian n (n - j)) := by
    rw [← neg_inj]
    rw [neg_neg, ← Finset.sum_neg_distrib]
    dsimp [eulerian]
    refine Finset.sum_nbij' (fun k => n + 1 - k) (fun k' => n + 1 - k') ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k' hk'; rw [Finset.mem_range] at hk'; rw [Finset.mem_Ico]; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k' hk'; rw [Finset.mem_range] at hk'; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hle : k ≤ n + 1 := by omega
      have hch_eq : (n + 1).choose k = (n + 1).choose (n + 1 - k) := (Nat.choose_symm hle).symm
      have hcast : ((j : ℤ) - (k : ℤ)) ^ n = (-1 : ℤ) ^ n * ((n - j - (n + 1 - k) + 1 : ℕ) : ℤ) ^ n := by
        rw [show (j : ℤ) - (k : ℤ) = (-1 : ℤ) * ((n - j - (n + 1 - k) + 1 : ℕ) : ℤ) by omega, mul_pow]
      have hpow_neg : (-1 : ℤ) ^ k * (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n + 1 - k)) := by
        have h1 : (-1 : ℤ) ^ (n + 1 - k) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (n + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2 : (-1 : ℤ) ^ (n + 1 - k) * (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ k := by
          rw [h1]
        have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [mul_assoc, hsq, mul_one] at h2
        rw [h2, pow_succ']
        ring
      calc -((-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * ((j : ℤ) - (k : ℤ)) ^ n)
          = -((-1 : ℤ) ^ k * ((n + 1).choose (n + 1 - k) : ℤ) *
              ((-1 : ℤ) ^ n * ((n - j - (n + 1 - k) + 1 : ℕ) : ℤ) ^ n)) := by
              rw [hch_eq, hcast]
        _ = -((-1 : ℤ) ^ k * (-1 : ℤ) ^ n) * ((n + 1).choose (n + 1 - k) : ℤ) *
              ((n - j - (n + 1 - k) + 1 : ℕ) : ℤ) ^ n := by ring
        _ = (-1 : ℤ) ^ (n + 1 - k) * ((n + 1).choose (n + 1 - k) : ℤ) *
              ((n - j - (n + 1 - k) + 1 : ℕ) : ℤ) ^ n := by rw [hpow_neg, neg_neg]
  rw [hleft, hright] at h
  linarith

noncomputable def eulerPoly (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (eulerian n (n - j) : ℂ) * Polynomial.X ^ j

theorem poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | @cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

theorem poly_coeff_mul_eq_sum_range (P Q : Polynomial ℂ) (j : ℕ) :
    (P * Q).coeff j = ∑ k ∈ Finset.range (j + 1), P.coeff k * Q.coeff (j - k) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b) j

theorem coeff_one_sub_pow_mul_sum (M n j : ℕ) (hn : n ≤ M) (hj : j ≤ M) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ (n + 1) *
      ∑ r ∈ Finset.range (M + 1), Polynomial.C ((r : ℂ) ^ n) * Polynomial.X ^ r).coeff j =
      (eulerPoly n).coeff j := by
  have hexp : (1 - Polynomial.X : Polynomial ℂ) ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 2),
        Polynomial.C ((-1 : ℂ) ^ k * ((n + 1).choose k : ℂ)) * Polynomial.X ^ k := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
    have hnegX : (-Polynomial.X : Polynomial ℂ) ^ k = Polynomial.C ((-1 : ℂ) ^ k) * Polynomial.X ^ k := by
      rw [show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1 : ℂ) * Polynomial.X by simp]
      rw [mul_pow, ← Polynomial.C_pow]
    rw [hnegX, ← map_natCast Polynomial.C, mul_right_comm, ← Polynomial.C_mul]
  rw [poly_coeff_mul_eq_sum_range]
  have hcoeff1 : ∀ k : ℕ, ((1 - Polynomial.X : Polynomial ℂ) ^ (n + 1)).coeff k =
      if k ≤ n + 1 then (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) else 0 := by
    intro k
    rw [hexp, poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk1 hk2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  have hcoeff2 : ∀ k ∈ Finset.range (j + 1),
      (∑ r ∈ Finset.range (M + 1), Polynomial.C ((r : ℂ) ^ n) * Polynomial.X ^ r).coeff (j - k) =
        ((j - k : ℕ) : ℂ) ^ n := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    rw [if_pos (by omega)]
  have hsum_eq : ∑ k ∈ Finset.range (j + 1),
      ((1 - Polynomial.X : Polynomial ℂ) ^ (n + 1)).coeff k *
        (∑ r ∈ Finset.range (M + 1), Polynomial.C ((r : ℂ) ^ n) * Polynomial.X ^ r).coeff (j - k) =
      ∑ k ∈ Finset.range (j + 1),
        (if k ≤ n + 1 then (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * ((j - k : ℕ) : ℂ) ^ n else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hcoeff1 k, hcoeff2 k hk]
    split_ifs <;> ring
  rw [hsum_eq]
  have hE_coeff : (eulerPoly n).coeff j =
      if j ≤ n then (eulerian n (n - j) : ℂ) else 0 := by
    dsimp [eulerPoly]
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h1 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  rw [hE_coeff]
  rcases Nat.lt_or_ge n j with hgt | hle
  · -- j > n: LHS = ∑_{k=0}^{n+1} ... = 0 = RHS
    rw [if_neg (not_le_of_gt hgt)]
    have hsub : ∑ k ∈ Finset.range (j + 1),
        (if k ≤ n + 1 then (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * ((j - k : ℕ) : ℂ) ^ n else 0) =
        ∑ k ∈ Finset.range (n + 2),
          (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * ((j - k : ℕ) : ℂ) ^ n := by
      have hle_j : n + 2 ≤ j + 1 := by omega
      rw [← Finset.sum_filter (p := fun k => k ≤ n + 1)]
      refine Finset.sum_congr ?_ fun k _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsub]
    have hZ := int_fin_diff_pow_zero n (j : ℤ)
    have hC := congrArg (Int.cast : ℤ → ℂ) hZ
    push_cast at hC
    rw [← hC]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkj : k ≤ j := by omega
    rw [Nat.cast_sub hkj]
  · -- j <= n
    rw [if_pos hle]
    have hsub : ∑ k ∈ Finset.range (j + 1),
        (if k ≤ n + 1 then (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * ((j - k : ℕ) : ℂ) ^ n else 0) =
        ∑ k ∈ Finset.range (j + 1),
          (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * ((j - k : ℕ) : ℂ) ^ n := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact if_pos (by omega)
    rw [hsub]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [eulerian]
      · simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.choose_zero_right,
          Nat.cast_one, Nat.sub_self, Nat.cast_zero, zero_pow (by omega : n ≠ 0), mul_zero]
        rw [Nat.sub_zero, eulerian_self_eq_zero n hn_pos, Int.cast_zero]
    · have hn_pos : 1 ≤ n := le_trans hj_pos hle
      rw [eulerian_symm n j hn_pos hj_pos hle]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_pow (by omega : n ≠ 0), mul_zero, add_zero]
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [show Finset.range j = Finset.range ((j - 1) + 1) by rw [← hj_eq]]
      dsimp [eulerian]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkj : k ≤ j - 1 := Nat.lt_succ_iff.mp hk
      have hsub_eq : j - k = (j - 1) - k + 1 := by omega
      rw [hsub_eq]
      push_cast
      rfl

theorem eulerPoly_rec (m : ℕ) (hm : 1 ≤ m) :
    Polynomial.X * ∑ n ∈ Finset.range m,
        Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) * (Polynomial.X - 1) ^ (m - n) * eulerPoly n +
      Polynomial.C ((-1 : ℂ) ^ m) * (Polynomial.X - 1) * eulerPoly m = 0 := by
  let L : Polynomial ℂ :=
    Polynomial.X * ∑ n ∈ Finset.range m,
        Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) * (Polynomial.X - 1) ^ (m - n) * eulerPoly n +
      Polynomial.C ((-1 : ℂ) ^ m) * (Polynomial.X - 1) * eulerPoly m
  have hE_deg : ∀ n, (eulerPoly n).natDegree ≤ n := by
    intro n
    dsimp [eulerPoly]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun j hj => ?_⟩
    rw [Finset.mem_range] at hj
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simp only [Polynomial.natDegree_X_pow]
    omega
  have hL_deg : L.natDegree ≤ m + 1 := by
    dsimp [L]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have hsum_deg : (∑ n ∈ Finset.range m,
          Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) * (Polynomial.X - 1) ^ (m - n) * eulerPoly n).natDegree ≤ m := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le m, fun n hn => ?_⟩
        rw [Finset.mem_range] at hn
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) * (Polynomial.X - 1) ^ (m - n)).natDegree ≤ m - n := by
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
        have h2 := hE_deg n
        omega
      simp only [Polynomial.natDegree_X]
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (Polynomial.C ((-1 : ℂ) ^ m) * (Polynomial.X - 1)).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
      have h2 := hE_deg m
      omega
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_zero]
  rcases Nat.lt_or_ge (m + 1) j with hgt | hj
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg hgt)
  · let S : ℕ → Polynomial ℂ := fun n =>
      ∑ r ∈ Finset.range (m + 2), Polynomial.C ((r : ℂ) ^ n) * Polynomial.X ^ r
    have hL_rew : L = Polynomial.C ((-1 : ℂ) ^ m) *
        (Polynomial.X * ∑ n ∈ Finset.range (m + 1),
          Polynomial.C (m.choose n : ℂ) * (1 - Polynomial.X) ^ (m - n) * eulerPoly n -
         eulerPoly m) := by
      dsimp [L]
      have hsum_rew :
          Polynomial.X * ∑ n ∈ Finset.range m,
              Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) * (Polynomial.X - 1) ^ (m - n) * eulerPoly n =
            Polynomial.C ((-1 : ℂ) ^ m) * (Polynomial.X * ∑ n ∈ Finset.range m,
              Polynomial.C (m.choose n : ℂ) * (1 - Polynomial.X) ^ (m - n) * eulerPoly n) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        have hsub : Polynomial.X - 1 = Polynomial.C (-1 : ℂ) * (1 - Polynomial.X) := by
          simp only [map_neg, map_one]; ring
        rw [hsub, mul_pow, ← Polynomial.C_pow]
        have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (m - n) = (-1 : ℂ) ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hn)]
        have hCm : Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) * Polynomial.C ((-1 : ℂ) ^ (m - n)) =
            Polynomial.C ((-1 : ℂ) ^ m) * Polynomial.C (m.choose n : ℂ) := by
          rw [← Polynomial.C_mul, ← Polynomial.C_mul, mul_assoc, hpow, mul_comm]
        calc Polynomial.X * (Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) *
                (Polynomial.C ((-1 : ℂ) ^ (m - n)) * (1 - Polynomial.X) ^ (m - n)) * eulerPoly n)
            = (Polynomial.C ((m.choose n : ℂ) * (-1 : ℂ) ^ n) * Polynomial.C ((-1 : ℂ) ^ (m - n))) *
                (Polynomial.X * ((1 - Polynomial.X) ^ (m - n) * eulerPoly n)) := by ring
          _ = (Polynomial.C ((-1 : ℂ) ^ m) * Polynomial.C (m.choose n : ℂ)) *
                (Polynomial.X * ((1 - Polynomial.X) ^ (m - n) * eulerPoly n)) := by rw [hCm]
          _ = Polynomial.C ((-1 : ℂ) ^ m) * (Polynomial.X * (Polynomial.C (m.choose n : ℂ) * (1 - Polynomial.X) ^ (m - n) * eulerPoly n)) := by ring
      rw [hsum_rew, Finset.sum_range_succ (f := fun n => Polynomial.C (m.choose n : ℂ) * (1 - Polynomial.X) ^ (m - n) * eulerPoly n)]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Polynomial.C_1, one_mul]
      ring
    -- Use congruence mod X^{m+2} for each term in L
    let R := Polynomial.C ((-1 : ℂ) ^ m) * ((1 - Polynomial.X) ^ (m + 1) *
        (Polynomial.X * ∑ n ∈ Finset.range (m + 1), Polynomial.C (m.choose n : ℂ) * S n - S m))
    have hcoeff_eq : L.coeff j = R.coeff j := by
      rw [hL_rew]
      dsimp [R]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      congr 1
      have hterm_congr : ∀ n ∈ Finset.range (m + 1), ∀ t ≤ m + 1,
          ((1 - Polynomial.X) ^ (m - n) * eulerPoly n).coeff t =
            ((1 - Polynomial.X) ^ (m + 1) * S n).coeff t := by
        intro n hn t ht
        rw [Finset.mem_range] at hn
        have hpow_eq : (1 - Polynomial.X : Polynomial ℂ) ^ (m + 1) * S n =
            (1 - Polynomial.X) ^ (m - n) * ((1 - Polynomial.X) ^ (n + 1) * S n) := by
          rw [← mul_assoc, ← pow_add, show m - n + (n + 1) = m + 1 by omega]
        rw [hpow_eq, Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        rw [Finset.mem_antidiagonal] at hab
        congr 1
        exact (coeff_one_sub_pow_mul_sum (m + 1) n ab.2 (by omega) (by omega)).symm
      rw [mul_sub, Polynomial.coeff_sub]
      have hleft :
          (Polynomial.X * ∑ n ∈ Finset.range (m + 1),
            Polynomial.C (m.choose n : ℂ) * (1 - Polynomial.X) ^ (m - n) * eulerPoly n).coeff j =
          ((1 - Polynomial.X) ^ (m + 1) *
            (Polynomial.X * ∑ n ∈ Finset.range (m + 1), Polynomial.C (m.choose n : ℂ) * S n)).coeff j := by
        simp only [Finset.mul_sum, poly_sum_coeff]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        have h1 : (Polynomial.X * (Polynomial.C (m.choose n : ℂ) * (1 - Polynomial.X) ^ (m - n) * eulerPoly n)).coeff j =
            (m.choose n : ℂ) * (Polynomial.X * ((1 - Polynomial.X) ^ (m - n) * eulerPoly n)).coeff j := by
          have : Polynomial.X * (Polynomial.C (m.choose n : ℂ) * (1 - Polynomial.X) ^ (m - n) * eulerPoly n) =
              Polynomial.C (m.choose n : ℂ) * (Polynomial.X * ((1 - Polynomial.X) ^ (m - n) * eulerPoly n)) := by ring
          rw [this, Polynomial.coeff_C_mul]
        have h2 : ((1 - Polynomial.X) ^ (m + 1) * (Polynomial.X * (Polynomial.C (m.choose n : ℂ) * S n))).coeff j =
            (m.choose n : ℂ) * (Polynomial.X * ((1 - Polynomial.X) ^ (m + 1) * S n)).coeff j := by
          have : (1 - Polynomial.X) ^ (m + 1) * (Polynomial.X * (Polynomial.C (m.choose n : ℂ) * S n)) =
              Polynomial.C (m.choose n : ℂ) * (Polynomial.X * ((1 - Polynomial.X) ^ (m + 1) * S n)) := by ring
          rw [this, Polynomial.coeff_C_mul]
        have hstep : (Polynomial.X * ((1 - Polynomial.X) ^ (m - n) * eulerPoly n)).coeff j =
            (Polynomial.X * ((1 - Polynomial.X) ^ (m + 1) * S n)).coeff j := by
          cases j with
          | zero => simp
          | succ j' =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
            exact hterm_congr n (Finset.mem_range.mpr hn) j' (by omega)
        exact h1.trans ((congrArg ((m.choose n : ℂ) * ·) hstep).trans h2.symm)
      have hright : (eulerPoly m).coeff j = ((1 - Polynomial.X) ^ (m + 1) * S m).coeff j :=
        (coeff_one_sub_pow_mul_sum (m + 1) m j (by omega) hj).symm
      rw [hleft, hright, ← Polynomial.coeff_sub]
    have htele : Polynomial.X * ∑ n ∈ Finset.range (m + 1), Polynomial.C (m.choose n : ℂ) * S n - S m =
        Polynomial.C (((m + 2 : ℕ) : ℂ) ^ m) * Polynomial.X ^ (m + 2) := by
      dsimp [S]
      have hbin : ∑ n ∈ Finset.range (m + 1),
          Polynomial.C (m.choose n : ℂ) *
            ∑ r ∈ Finset.range (m + 2), Polynomial.C ((r : ℂ) ^ n) * Polynomial.X ^ r =
          ∑ r ∈ Finset.range (m + 2), Polynomial.C (((r + 1 : ℕ) : ℂ) ^ m) * Polynomial.X ^ r := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hdist : ∑ n ∈ Finset.range (m + 1), Polynomial.C (m.choose n : ℂ) * (Polynomial.C ((r : ℂ) ^ n) * Polynomial.X ^ r) =
            (∑ n ∈ Finset.range (m + 1), Polynomial.C (m.choose n : ℂ) * Polynomial.C ((r : ℂ) ^ n)) * Polynomial.X ^ r := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [hdist]
        congr 1
        have hadd := add_pow (r : ℂ) (1 : ℂ) m
        simp only [one_pow, mul_one] at hadd
        have hC : ((r + 1 : ℕ) : ℂ) ^ m = ((r : ℂ) + 1) ^ m := by push_cast; rfl
        rw [hC, hadd, map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Polynomial.C_mul, mul_comm]
      rw [hbin, Finset.mul_sum]
      have hshift : ∑ r ∈ Finset.range (m + 2),
          Polynomial.X * (Polynomial.C (((r + 1 : ℕ) : ℂ) ^ m) * Polynomial.X ^ r) =
          ∑ r ∈ Finset.range (m + 2), Polynomial.C (((r + 1 : ℕ) : ℂ) ^ m) * Polynomial.X ^ (r + 1) := by
        refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']; ring
      rw [hshift, Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.cast_zero, zero_pow (by omega : m ≠ 0), Polynomial.C_0, zero_mul, add_zero]
      ring
    rw [hcoeff_eq]
    dsimp [R]
    rw [htele]
    have hmon : (Polynomial.C ((-1 : ℂ) ^ m) * ((1 - Polynomial.X) ^ (m + 1) *
        (Polynomial.C (((m + 2 : ℕ) : ℂ) ^ m) * Polynomial.X ^ (m + 2)))).coeff j = 0 := by
      have hrew : Polynomial.C ((-1 : ℂ) ^ m) * ((1 - Polynomial.X) ^ (m + 1) *
          (Polynomial.C (((m + 2 : ℕ) : ℂ) ^ m) * Polynomial.X ^ (m + 2))) =
          Polynomial.X ^ (m + 2) *
            (Polynomial.C ((-1 : ℂ) ^ m * ((m + 2 : ℕ) : ℂ) ^ m) * (1 - Polynomial.X) ^ (m + 1)) := by
        rw [Polynomial.C_mul]; ring
      rw [hrew, Polynomial.coeff_X_pow_mul']
      simp [if_neg (not_le_of_gt (by omega : j < m + 2))]
    exact hmon

noncomputable def GPoly (μ : ℕ) (y : ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (μ + 1),
    Polynomial.C (((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * (eulerPoly n).eval y) *
      Polynomial.X ^ (μ - n)

theorem GPoly_step (μ : ℕ) (y z : ℂ) (hy : y ≠ 1) :
    y * (GPoly μ y).eval (z + 1) - (GPoly μ y).eval z = z ^ μ := by
  have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  dsimp [GPoly]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.mul_sum]
  have hfirst : ∑ n ∈ Finset.range (μ + 1),
      y * (((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * (eulerPoly n).eval y *
        (z + 1) ^ (μ - n)) =
      ∑ k ∈ Finset.range (μ + 1),
        (y * ∑ n ∈ Finset.range (μ - k + 1),
          ((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * ((μ - n).choose k : ℂ) *
            (eulerPoly n).eval y) * z ^ k := by
    have hrew : ∀ n ∈ Finset.range (μ + 1),
        y * (((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * (eulerPoly n).eval y *
          (z + 1) ^ (μ - n)) =
        ∑ k ∈ Finset.range (μ + 1),
          if k ≤ μ - n then
            y * (((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * ((μ - n).choose k : ℂ) *
              (eulerPoly n).eval y) * z ^ k
          else 0 := by
      intro n _
      rw [add_pow]
      simp only [one_pow, mul_one, Finset.mul_sum]
      rw [← Finset.sum_filter (p := fun k => k ≤ μ - n)]
      refine Finset.sum_congr ?_ fun k _ => by ring
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter (p := fun n => k ≤ μ - n)]
    refine Finset.sum_congr ?_ fun n _ => by ring
    ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hsecond : ∑ n ∈ Finset.range (μ + 1),
      ((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * (eulerPoly n).eval y * z ^ (μ - n) =
      ∑ k ∈ Finset.range (μ + 1),
        ((-1 : ℂ) ^ (μ - k) / (y - 1) ^ (μ - k + 1)) * (μ.choose (μ - k) : ℂ) *
          (eulerPoly (μ - k)).eval y * z ^ k := by
    rw [← Finset.sum_range_reflect (fun k =>
      ((-1 : ℂ) ^ (μ - k) / (y - 1) ^ (μ - k + 1)) * (μ.choose (μ - k) : ℂ) *
        (eulerPoly (μ - k)).eval y * z ^ k) (μ + 1)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have hle : n ≤ μ := Nat.lt_succ_iff.mp hn
    have hsub1 : μ + 1 - 1 - n = μ - n := by omega
    rw [hsub1, Nat.sub_sub_self hle]
  rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (μ + 1),
      (y * ∑ n ∈ Finset.range (μ - k + 1),
        ((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * ((μ - n).choose k : ℂ) *
          (eulerPoly n).eval y) * z ^ k -
      ((-1 : ℂ) ^ (μ - k) / (y - 1) ^ (μ - k + 1)) * (μ.choose (μ - k) : ℂ) *
        (eulerPoly (μ - k)).eval y * z ^ k =
      if k = μ then z ^ μ else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hku : k = μ
    · subst hku
      rw [if_pos rfl]
      simp only [Nat.sub_self, Finset.sum_range_one, pow_zero, one_div, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_zero, Nat.choose_self, mul_one, zero_add]
      have he0 : (eulerPoly 0).eval y = 1 := by simp [eulerPoly, eulerian]
      rw [he0]
      field_simp [hy1]
    · rw [if_neg hku]
      set m := μ - k
      have hm_pos : 1 ≤ m := by omega
      have hmul_choose : ∀ n < m, μ.choose n * (μ - n).choose k = μ.choose m * m.choose n := by
        intro n hn
        have hkn : k = (μ - n) - (m - n) := by omega
        have h1 : (μ - n).choose k = (μ - n).choose (m - n) := by
          rw [hkn, Nat.choose_symm (by omega)]
        rw [h1]
        have hpos : 0 < n.factorial * (m - n).factorial * (μ - m).factorial := by positivity
        apply Nat.mul_right_cancel hpos
        calc (μ.choose n * (μ - n).choose (m - n)) * (n.factorial * (m - n).factorial * (μ - m).factorial)
            = (μ.choose n * n.factorial) * ((μ - n).choose (m - n) * (m - n).factorial * (μ - m).factorial) := by ring
          _ = (μ.choose n * n.factorial) * ((μ - n).factorial) := by
              congr 1
              have hsub : μ - n - (m - n) = μ - m := by omega
              rw [← hsub]
              exact Nat.choose_mul_factorial_mul_factorial (by omega)
          _ = μ.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
          _ = (μ.choose m * m.factorial * (μ - m).factorial) := (Nat.choose_mul_factorial_mul_factorial (by omega)).symm
          _ = μ.choose m * (m.choose n * n.factorial * (m - n).factorial) * (μ - m).factorial := by
              rw [Nat.choose_mul_factorial_mul_factorial (le_of_lt hn)]
          _ = (μ.choose m * m.choose n) * (n.factorial * (m - n).factorial * (μ - m).factorial) := by ring
      have hrec := congrArg (Polynomial.eval y) (eulerPoly_rec m hm_pos)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_zero] at hrec
      rw [Finset.sum_range_succ (f := fun n =>
        ((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * ((μ - n).choose k : ℂ) * (eulerPoly n).eval y) m]
      have hmk : (μ - m).choose k = 1 := by
        rw [show μ - m = k by omega, Nat.choose_self]
      have hsplit_m :
          y * ∑ n ∈ Finset.range m,
              ((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * ((μ - n).choose k : ℂ) * (eulerPoly n).eval y =
            ((μ.choose m : ℂ) / (y - 1) ^ (m + 1)) *
              (y * ∑ n ∈ Finset.range m,
                (m.choose n : ℂ) * (-1 : ℂ) ^ n * (y - 1) ^ (m - n) * (eulerPoly n).eval y) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        have hch := congrArg (Nat.cast : ℕ → ℂ) (hmul_choose n hn)
        push_cast at hch
        have hpow_y : (y - 1) ^ (m + 1) = (y - 1) ^ (n + 1) * (y - 1) ^ (m - n) := by
          rw [← pow_add, show n + 1 + (m - n) = m + 1 by omega]
        rw [hpow_y]
        have hch_m : (μ.choose n : ℂ) * ((μ - n).choose k : ℂ) = (μ.choose m : ℂ) * (m.choose n : ℂ) := hch
        calc y * (((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * ((μ - n).choose k : ℂ) * (eulerPoly n).eval y)
            = y * ((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * ((μ.choose m : ℂ) * (m.choose n : ℂ)) * (eulerPoly n).eval y := by
              rw [← hch_m]; ring
          _ = (μ.choose m : ℂ) / ((y - 1) ^ (n + 1) * (y - 1) ^ (m - n)) *
                (y * ((m.choose n : ℂ) * (-1 : ℂ) ^ n * (y - 1) ^ (m - n) * (eulerPoly n).eval y)) := by
              field_simp [hy1]
      rw [mul_add, hsplit_m, hmk, Nat.cast_one]
      have hlast : (y * (((-1 : ℂ) ^ m / (y - 1) ^ (m + 1)) * (μ.choose m : ℂ) * 1 * (eulerPoly m).eval y)) * z ^ k -
          ((-1 : ℂ) ^ m / (y - 1) ^ (m + 1)) * (μ.choose m : ℂ) * (eulerPoly m).eval y * z ^ k =
          ((μ.choose m : ℂ) / (y - 1) ^ (m + 1)) * ((-1 : ℂ) ^ m * (y - 1) * (eulerPoly m).eval y) * z ^ k := by
        ring
      calc ((μ.choose m : ℂ) / (y - 1) ^ (m + 1) *
              (y * ∑ n ∈ Finset.range m, (m.choose n : ℂ) * (-1 : ℂ) ^ n * (y - 1) ^ (m - n) * (eulerPoly n).eval y) +
            y * (((-1 : ℂ) ^ m / (y - 1) ^ (m + 1)) * (μ.choose m : ℂ) * 1 * (eulerPoly m).eval y)) * z ^ k -
          ((-1 : ℂ) ^ m / (y - 1) ^ (m + 1)) * (μ.choose m : ℂ) * (eulerPoly m).eval y * z ^ k
          = (μ.choose m : ℂ) / (y - 1) ^ (m + 1) *
              (y * ∑ n ∈ Finset.range m, (m.choose n : ℂ) * (-1 : ℂ) ^ n * (y - 1) ^ (m - n) * (eulerPoly n).eval y) * z ^ k +
            ((y * (((-1 : ℂ) ^ m / (y - 1) ^ (m + 1)) * (μ.choose m : ℂ) * 1 * (eulerPoly m).eval y)) * z ^ k -
              ((-1 : ℂ) ^ m / (y - 1) ^ (m + 1)) * (μ.choose m : ℂ) * (eulerPoly m).eval y * z ^ k) := by ring
        _ = ((μ.choose m : ℂ) / (y - 1) ^ (m + 1)) *
              (y * ∑ n ∈ Finset.range m, (m.choose n : ℂ) * (-1 : ℂ) ^ n * (y - 1) ^ (m - n) * (eulerPoly n).eval y +
                (-1 : ℂ) ^ m * (y - 1) * (eulerPoly m).eval y) * z ^ k := by
              rw [hlast]; ring
        _ = ((μ.choose m : ℂ) / (y - 1) ^ (m + 1)) * 0 * z ^ k := by rw [hrec]
        _ = 0 := by ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range, lt_add_one, ↓reduceIte]

theorem prove_claim_4 : claim_4 := by
  intro k p μ hk a ha_pos hgcd _ha_min lam hlam m hm
  set a0 := a ⟨0, by omega⟩
  have ha0_pos : 0 < a0 := ha_pos ⟨0, by omega⟩
  have hpart := tsum_nonRep_eq_apery_sum hk a ha_pos hgcd p m hm (fun n => lam ^ n * (n : ℂ) ^ μ)
  dsimp [sWeightedSum]
  rw [hpart]
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hdenum0 : denum a 0 = 1 := by
      have hset0 : denumSet a 0 = {0} := by
        ext x
        rw [denumSet_mem ha_pos, Finset.mem_singleton]
        constructor
        · intro hx
          ext i
          have hle : x i * a i ≤ ∑ j, x j * a j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le (x j * a j)) (Finset.mem_univ i)
          rw [hx] at hle
          have hxi0 : x i * a i = 0 := Nat.eq_zero_of_le_zero hle
          rcases Nat.mul_eq_zero.mp hxi0 with h | h
          · exact h
          · exact absurd h (Nat.ne_of_gt (ha_pos i))
        · intro hx; subst hx; simp
      dsimp [denum]
      rw [hset0, Finset.card_singleton]
    have hmi_pos : ∀ i ∈ Finset.range a0, 1 ≤ i → 0 < m i := by
      intro i hi hi1
      rw [Finset.mem_range] at hi
      have hmod := (hm i hi).1
      by_contra h0
      have hm0 : m i = 0 := by omega
      rw [hm0, Nat.zero_mod] at hmod
      omega
    have hlhs_zero : ∀ i ∈ Finset.range a0, 1 ≤ i →
        ∑ t ∈ Finset.range ((m i - i) / a0), (0 : ℂ) ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) ^ μ = 0 := by
      intro i hi hi1
      refine Finset.sum_eq_zero fun t _ => ?_
      have hpos : i + t * a0 ≠ 0 := by omega
      simp [zero_pow hpos]
    have hm0_eq_zero : p = 0 → m 0 = 0 := by
      intro hp0
      subst hp0
      have hmod : m 0 % a0 = 0 := (hm 0 ha0_pos).1
      by_cases hlt : m 0 < a0
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        exact hmod
      · exfalso
        rw [not_lt] at hlt
        rcases (hm 0 ha0_pos).2.2 with hlt2 | hle
        · exact absurd hlt2 (not_lt_of_ge hlt)
        · have hdvd : a0 ∣ m 0 := Nat.dvd_of_mod_eq_zero hmod
          rcases hdvd with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            by_contra hq0
            have : q = 0 := by omega
            subst this; simp at hq; omega
          let y : Fin k → ℕ := fun j => if j = ⟨0, by omega⟩ then q - 1 else 0
          have hy_mem : y ∈ denumSet a (m 0 - a0) := by
            rw [denumSet_mem ha_pos]
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · have : y ⟨0, by omega⟩ * a ⟨0, by omega⟩ = (q - 1) * a0 := by
                simp only [y, ↓reduceIte]; rfl
              rw [this, hq, Nat.sub_mul, one_mul, mul_comm q a0]
            · intro j _ hj; simp [y, hj]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hpos_card : 0 < denum a (m 0 - a0) := Finset.card_pos.mpr ⟨y, hy_mem⟩
          change denum a (m 0 - a0) ≤ 0 at hle
          omega
    have hlhs :
        ∑ i ∈ Finset.range a0, ∑ t ∈ Finset.range ((m i - i) / a0),
          (0 : ℂ) ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) ^ μ =
          if p = 0 then 0 else if μ = 0 then 1 else 0 := by
      have hrest : ∑ i ∈ Finset.range (a0 - 1),
          ∑ t ∈ Finset.range ((m (i + 1) - (i + 1)) / a0),
            (0 : ℂ) ^ ((i + 1) + t * a0) * (((i + 1) + t * a0 : ℕ) : ℂ) ^ μ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        refine Finset.sum_eq_zero fun t _ => ?_
        have hpos : i + 1 + t * a0 ≠ 0 := by omega
        rw [zero_pow hpos, zero_mul]
      have ha0_eq : a0 = (a0 - 1) + 1 := by omega
      have hsplit0 : ∑ i ∈ Finset.range a0,
          ∑ t ∈ Finset.range ((m i - i) / a0),
            (0 : ℂ) ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) ^ μ =
          (∑ t ∈ Finset.range ((m 0 - 0) / a0),
            (0 : ℂ) ^ (0 + t * a0) * ((0 + t * a0 : ℕ) : ℂ) ^ μ) +
          ∑ i ∈ Finset.range (a0 - 1),
            ∑ t ∈ Finset.range ((m (i + 1) - (i + 1)) / a0),
              (0 : ℂ) ^ ((i + 1) + t * a0) * (((i + 1) + t * a0 : ℕ) : ℂ) ^ μ := by
        have h := Finset.sum_range_succ'
          (fun i => ∑ t ∈ Finset.range ((m i - i) / a0),
            (0 : ℂ) ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) ^ μ) (a0 - 1)
        rw [← ha0_eq] at h
        rw [h, add_comm]
      rw [hsplit0, hrest, add_zero]
      by_cases hp0 : p = 0
      · rw [if_pos hp0, hm0_eq_zero hp0]
        simp
      · rw [if_neg hp0]
        have hm0_pos : 0 < m 0 := by
          by_contra hm0
          have hm0_eq : m 0 = 0 := by omega
          have hgt := (hm 0 ha0_pos).2.1
          rw [hm0_eq, hdenum0] at hgt
          omega
        have hdvd : a0 ∣ m 0 := Nat.dvd_of_mod_eq_zero (hm 0 ha0_pos).1
        have hl0_pos : 0 < (m 0 - 0) / a0 := by
          rw [Nat.sub_zero]
          exact Nat.div_pos (Nat.le_of_dvd hm0_pos hdvd) ha0_pos
        have hl0_eq : (m 0 - 0) / a0 = ((m 0 - 0) / a0 - 1) + 1 := by omega
        conv_lhs => rw [hl0_eq, Finset.sum_range_succ']
        have hsum_tail : ∑ t ∈ Finset.range ((m 0 - 0) / a0 - 1),
            (0 : ℂ) ^ (0 + (t + 1) * a0) * ((0 + (t + 1) * a0 : ℕ) : ℂ) ^ μ = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hpos : 0 + (t + 1) * a0 ≠ 0 := by
            have : 0 < (t + 1) * a0 := Nat.mul_pos (Nat.succ_pos t) ha0_pos
            omega
          rw [zero_pow hpos, zero_mul]
        rw [hsum_tail, zero_add]
        by_cases hμ0 : μ = 0
        · subst hμ0; simp
        · simp [hμ0, zero_pow hμ0]
    rw [hlhs]
    have hsum_i0 : ∀ n ∈ Finset.range (μ + 1),
        ∑ i ∈ Finset.range a0, (m i : ℂ) ^ (μ - n) * (0 : ℂ) ^ (m i) =
          if p = 0 then (0 : ℂ) ^ (μ - n) else 0 := by
      intro n _
      have ha0_eq : a0 = (a0 - 1) + 1 := by omega
      conv_lhs => rw [ha0_eq, Finset.sum_range_succ']
      have hrest0 : ∑ i ∈ Finset.range (a0 - 1), (m (i + 1) : ℂ) ^ (μ - n) * (0 : ℂ) ^ (m (i + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hlt_a0 : i + 1 < a0 := by omega
        have hpos := hmi_pos (i + 1) (Finset.mem_range.mpr hlt_a0) (by omega)
        simp [zero_pow (Nat.ne_of_gt hpos)]
      rw [hrest0, zero_add]
      by_cases hp0 : p = 0
      · rw [if_pos hp0, hm0_eq_zero hp0]
        simp
      · rw [if_neg hp0]
        have hm0_pos : 0 < m 0 := by
          by_contra hm0
          have hm0_eq : m 0 = 0 := by omega
          have hgt := (hm 0 ha0_pos).2.1
          rw [hm0_eq, hdenum0] at hgt
          omega
        simp [zero_pow (Nat.ne_of_gt hm0_pos)]
    have heul_zero : ∀ n, ∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * (0 : ℂ) ^ (j * a0) =
        (eulerian n n : ℂ) := by
      intro n
      rw [Finset.sum_range_succ']
      have hrest : ∑ j ∈ Finset.range n, (eulerian n (n - (j + 1)) : ℂ) * (0 : ℂ) ^ ((j + 1) * a0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hpos : (j + 1) * a0 ≠ 0 := by positivity
        simp [zero_pow hpos]
      rw [hrest, zero_add, Nat.sub_zero, zero_mul, pow_zero, mul_one]
    have heul_zero2 : ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * (0 : ℂ) ^ j =
        (eulerian μ μ : ℂ) := by
      rw [Finset.sum_range_succ']
      have hrest : ∑ j ∈ Finset.range μ, (eulerian μ (μ - (j + 1)) : ℂ) * (0 : ℂ) ^ (j + 1) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp
      rw [hrest, zero_add, Nat.sub_zero, pow_zero, mul_one]
    rw [heul_zero2]
    have hpow0 : (0 : ℂ) ^ a0 = 0 := zero_pow (Nat.ne_of_gt ha0_pos)
    rw [hpow0]
    by_cases hp0 : p = 0
    · rw [if_pos hp0]
      have hsum_s : ∑ n ∈ Finset.range (μ + 1),
          (-(a0 : ℂ)) ^ n / ((0 : ℂ) - 1) ^ (n + 1) * (μ.choose n : ℂ) *
            (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * (0 : ℂ) ^ (j * a0)) *
            (∑ i ∈ Finset.range a0, (m i : ℂ) ^ (μ - n) * (0 : ℂ) ^ (m i)) =
          ∑ n ∈ Finset.range (μ + 1),
            (-(a0 : ℂ)) ^ n / ((0 : ℂ) - 1) ^ (n + 1) * (μ.choose n : ℂ) * (eulerian n n : ℂ) *
              (0 : ℂ) ^ (μ - n) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [heul_zero n, hsum_i0 n hn, if_pos hp0]
      rw [hsum_s]
      by_cases hμ0 : μ = 0
      · subst hμ0; simp [eulerian]
      · have heu0 : eulerian μ μ = 0 := eulerian_self_eq_zero μ (by omega)
        have hterm0 : ∀ n ∈ Finset.range (μ + 1),
            (-(a0 : ℂ)) ^ n / ((0 : ℂ) - 1) ^ (n + 1) * (μ.choose n : ℂ) * (eulerian n n : ℂ) *
              (0 : ℂ) ^ (μ - n) = 0 := by
          intro n hn
          rw [Finset.mem_range] at hn
          by_cases hnu : n = μ
          · subst hnu; simp [heu0]
          · simp [zero_pow (by omega : μ - n ≠ 0)]
        rw [Finset.sum_eq_zero hterm0, heu0]
        simp
    · rw [if_neg hp0]
      have hterm0 : ∀ n ∈ Finset.range (μ + 1),
          (-(a0 : ℂ)) ^ n / ((0 : ℂ) - 1) ^ (n + 1) * (μ.choose n : ℂ) *
            (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * (0 : ℂ) ^ (j * a0)) *
            (∑ i ∈ Finset.range a0, (m i : ℂ) ^ (μ - n) * (0 : ℂ) ^ (m i)) = 0 := by
        intro n hn
        rw [hsum_i0 n hn, if_neg hp0, mul_zero]
      rw [Finset.sum_eq_zero hterm0, zero_add]
      by_cases hμ0 : μ = 0
      · subst hμ0; simp [eulerian]
      · simp [hμ0, eulerian_self_eq_zero μ (by omega)]
  · have hlam1 : lam ≠ 1 := fun h => hlam (by rw [h, one_pow])
    have ha0c : (a0 : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha0_pos
    set y : ℂ := lam ^ a0
    have hy : y ≠ 1 := hlam
    let F : ℕ → ℂ := fun x => lam ^ x * (a0 : ℂ) ^ μ * (GPoly μ y).eval ((x : ℂ) / a0)
    have hF_step : ∀ x : ℕ, F (x + a0) - F x = lam ^ x * (x : ℂ) ^ μ := by
      intro x
      dsimp [F]
      have hdiv : ((x + a0 : ℕ) : ℂ) / (a0 : ℂ) = (x : ℂ) / a0 + 1 := by
        push_cast; field_simp [ha0c]
      rw [hdiv, pow_add]
      have hgs := GPoly_step μ y ((x : ℂ) / a0) hy
      calc lam ^ x * lam ^ a0 * (a0 : ℂ) ^ μ * (GPoly μ y).eval ((x : ℂ) / a0 + 1) -
            lam ^ x * (a0 : ℂ) ^ μ * (GPoly μ y).eval ((x : ℂ) / a0)
          = lam ^ x * (a0 : ℂ) ^ μ *
              (y * (GPoly μ y).eval ((x : ℂ) / a0 + 1) - (GPoly μ y).eval ((x : ℂ) / a0)) := by ring
        _ = lam ^ x * (a0 : ℂ) ^ μ * ((x : ℂ) / a0) ^ μ := by rw [hgs]
        _ = lam ^ x * (x : ℂ) ^ μ := by
            rw [div_pow]; field_simp [ha0c]
    have htele :
        ∑ i ∈ Finset.range a0, ∑ t ∈ Finset.range ((m i - i) / a0),
          lam ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) ^ μ =
          ∑ i ∈ Finset.range a0, F (m i) - ∑ i ∈ Finset.range a0, F i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hmi_mod : m i % a0 = i := (hm i hi).1
      have hmi_ge : i ≤ m i := by
        by_cases hlt : m i < a0
        · have : m i = i := by rw [Nat.mod_eq_of_lt hlt] at hmi_mod; exact hmi_mod
          omega
        · have := Nat.mod_le (m i) a0; omega
      have hdvd : a0 ∣ m i - i := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hsub : m i = (m i - i) + i := (Nat.sub_add_cancel hmi_ge).symm
        have hmod_eq : ((m i - i) % a0 + i % a0) % a0 = i := by
          rw [← Nat.add_mod, ← hsub, hmi_mod]
        have hlt1 : (m i - i) % a0 < a0 := Nat.mod_lt _ ha0_pos
        rw [Nat.mod_eq_of_lt hi] at hmod_eq
        rcases Nat.lt_or_ge ((m i - i) % a0 + i) a0 with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
        · have : ((m i - i) % a0 + i) % a0 = (m i - i) % a0 + i - a0 := by
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hmod_eq; omega
      have hmi_eq : i + ((m i - i) / a0) * a0 = m i := by
        have := Nat.div_mul_cancel hdvd; omega
      set l := (m i - i) / a0
      have hstep_t : ∀ t : ℕ, lam ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) ^ μ =
          F (i + (t + 1) * a0) - F (i + t * a0) := by
        intro t
        rw [Nat.succ_mul, ← add_assoc, hF_step]
      have hsum_t : ∑ t ∈ Finset.range l, lam ^ (i + t * a0) * ((i + t * a0 : ℕ) : ℂ) ^ μ =
          ∑ t ∈ Finset.range l, (F (i + (t + 1) * a0) - F (i + t * a0)) :=
        Finset.sum_congr rfl fun t _ => hstep_t t
      rw [hsum_t, Finset.sum_range_sub (fun t => F (i + t * a0)) l]
      simp only [zero_mul, add_zero, hmi_eq]
    -- Show ∑ i < a0, F i = (GPoly μ lam).eval 0 via the polynomial annihilation trick
    have hsum_Fi : ∑ i ∈ Finset.range a0, F i = (GPoly μ lam).eval 0 := by
      let P : Polynomial ℂ :=
        ∑ i ∈ Finset.range a0, Polynomial.C (lam ^ i * (a0 : ℂ) ^ μ) *
          (GPoly μ y).comp ((Polynomial.X + Polynomial.C (i : ℂ)) * Polynomial.C ((a0 : ℂ)⁻¹)) -
        GPoly μ lam
      have hP_eval : ∀ x : ℕ, lam ^ x * P.eval (x : ℂ) =
          ∑ i ∈ Finset.range a0, F (x + i) - lam ^ x * (GPoly μ lam).eval (x : ℂ) := by
        intro x
        simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [F]
        have hdiv : ((x : ℂ) + (i : ℂ)) * (a0 : ℂ)⁻¹ = ((x + i : ℕ) : ℂ) / a0 := by
          push_cast; ring
        rw [hdiv, pow_add]
        ring
      have hP_step : ∀ x : ℕ, lam * P.eval ((x : ℂ) + 1) - P.eval (x : ℂ) = 0 := by
        intro x
        have h1 := hP_eval (x + 1)
        have h0 := hP_eval x
        have hdiff_F : ∑ i ∈ Finset.range a0, F (x + 1 + i) - ∑ i ∈ Finset.range a0, F (x + i) =
            F (x + a0) - F x := by
          have ha : ∑ i ∈ Finset.range a0, F (x + i) + F (x + a0) =
              F x + ∑ i ∈ Finset.range a0, F (x + 1 + i) := by
            rw [← Finset.sum_range_succ (fun i => F (x + i)) a0]
            rw [Finset.sum_range_succ' (fun i => F (x + i)) a0]
            simp only [add_zero, add_comm 1 _]
            ring_nf
          linear_combination -ha
        have hdiff_G : lam ^ (x + 1) * (GPoly μ lam).eval ((x + 1 : ℕ) : ℂ) -
            lam ^ x * (GPoly μ lam).eval (x : ℂ) = lam ^ x * (x : ℂ) ^ μ := by
          have hgs := GPoly_step μ lam (x : ℂ) hlam1
          have hx1 : ((x + 1 : ℕ) : ℂ) = (x : ℂ) + 1 := by push_cast; ring
          rw [hx1, pow_succ]
          calc lam ^ x * lam * (GPoly μ lam).eval ((x : ℂ) + 1) - lam ^ x * (GPoly μ lam).eval (x : ℂ)
              = lam ^ x * (lam * (GPoly μ lam).eval ((x : ℂ) + 1) - (GPoly μ lam).eval (x : ℂ)) := by ring
            _ = lam ^ x * (x : ℂ) ^ μ := by rw [hgs]
        have hzero : lam ^ (x + 1) * P.eval ((x + 1 : ℕ) : ℂ) - lam ^ x * P.eval (x : ℂ) = 0 := by
          rw [h1, h0]
          calc (∑ i ∈ Finset.range a0, F (x + 1 + i) -
                  lam ^ (x + 1) * (GPoly μ lam).eval ((x + 1 : ℕ) : ℂ)) -
                (∑ i ∈ Finset.range a0, F (x + i) - lam ^ x * (GPoly μ lam).eval (x : ℂ))
              = (∑ i ∈ Finset.range a0, F (x + 1 + i) - ∑ i ∈ Finset.range a0, F (x + i)) -
                  (lam ^ (x + 1) * (GPoly μ lam).eval ((x + 1 : ℕ) : ℂ) -
                    lam ^ x * (GPoly μ lam).eval (x : ℂ)) := by ring
            _ = (F (x + a0) - F x) - lam ^ x * (x : ℂ) ^ μ := by rw [hdiff_F, hdiff_G]
            _ = 0 := by rw [hF_step x, sub_self]
        have hx1 : ((x + 1 : ℕ) : ℂ) = (x : ℂ) + 1 := by push_cast; ring
        rw [hx1, pow_succ] at hzero
        have hfac : lam ^ x * (lam * P.eval ((x : ℂ) + 1) - P.eval (x : ℂ)) = 0 := by
          linear_combination hzero
        exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero x hlam0)
      let Q : Polynomial ℂ := Polynomial.C lam * P.comp (Polynomial.X + 1) - P
      have hQ_eval : ∀ x : ℕ, Q.eval (x : ℂ) = 0 := by
        intro x
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact hP_step x
      have hQ_zero : Q = 0 := by
        by_contra hne
        let pts : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (Nat.cast : ℕ → ℂ)
        have hsub : pts ⊆ Q.roots.toFinset := by
          intro c hc
          rw [Finset.mem_image] at hc
          rcases hc with ⟨x, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hQ_eval x
        have hcard1 : pts.card = Q.natDegree + 1 := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        have hcard2 : Q.roots.toFinset.card ≤ Q.natDegree :=
          le_trans (Multiset.toFinset_card_le Q.roots) (Polynomial.card_roots' Q)
        have hle := Finset.card_le_card hsub
        omega
      have hP_zero : P = 0 := by
        by_contra hP_ne
        have hQ_eq : Polynomial.C lam * P.comp (Polynomial.X + 1) = P := sub_eq_zero.mp hQ_zero
        have hlc := congrArg Polynomial.leadingCoeff hQ_eq
        have hmonic : (Polynomial.X + 1 : Polynomial ℂ).Monic := Polynomial.monic_X_add_C 1
        have hdeg1 : (Polynomial.X + 1 : Polynomial ℂ).natDegree ≠ 0 := by
          rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]; norm_num
        have hcomp_lc : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
          rw [Polynomial.leadingCoeff_comp hdeg1, hmonic.leadingCoeff, one_pow, mul_one]
        have hcomp_ne : P.comp (Polynomial.X + 1) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hQ_eq
          exact hP_ne hQ_eq.symm
        have hC_lc : (Polynomial.C lam * P.comp (Polynomial.X + 1)).leadingCoeff =
            lam * (P.comp (Polynomial.X + 1)).leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        rw [hC_lc, hcomp_lc] at hlc
        have hP_lc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        have hlam_eq : lam = 1 := by
          have : (lam - 1) * P.leadingCoeff = 0 := by linear_combination hlc
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hP_lc)
        exact hlam1 hlam_eq
      have h0 := congrArg (fun R : Polynomial ℂ => R.eval 0) hP_zero
      simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_zero, zero_add] at h0
      have h0' : ∑ i ∈ Finset.range a0, F i - (GPoly μ lam).eval 0 = 0 := by
        have heq : ∑ i ∈ Finset.range a0, F i =
            ∑ i ∈ Finset.range a0, lam ^ i * (a0 : ℂ) ^ μ * (GPoly μ y).eval ((i : ℂ) * (a0 : ℂ)⁻¹) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [F]
          rw [div_eq_mul_inv]
        rw [heq]
        exact h0
      exact sub_eq_zero.mp h0'
    -- Expand ∑ F(m i) and - (GPoly μ lam).eval 0 into the claim_4 formula
    have hF_sum_exp : ∑ i ∈ Finset.range a0, F (m i) =
        ∑ n ∈ Finset.range (μ + 1),
          ((-(a0 : ℂ)) ^ n / (lam ^ a0 - 1) ^ (n + 1)) * (μ.choose n : ℂ) *
            (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a0)) *
            (∑ i ∈ Finset.range a0, (m i : ℂ) ^ (μ - n) * lam ^ (m i)) := by
      dsimp [F, GPoly]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hrew : ∀ i ∈ Finset.range a0,
          lam ^ m i * (a0 : ℂ) ^ μ * ∑ n ∈ Finset.range (μ + 1),
            ((-1 : ℂ) ^ n / (y - 1) ^ (n + 1)) * (μ.choose n : ℂ) * (eulerPoly n).eval y *
              ((m i : ℂ) / a0) ^ (μ - n) =
          ∑ n ∈ Finset.range (μ + 1),
            ((-(a0 : ℂ)) ^ n / (lam ^ a0 - 1) ^ (n + 1)) * (μ.choose n : ℂ) *
              (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a0)) *
              ((m i : ℂ) ^ (μ - n) * lam ^ (m i)) := by
        intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        have he_eval : (eulerPoly n).eval y =
            ∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a0) := by
          dsimp [eulerPoly]
          simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          dsimp [y]
          rw [← pow_mul, mul_comm a0 j]
        rw [he_eval, div_pow]
        have ha_split : (a0 : ℂ) ^ μ / (a0 : ℂ) ^ (μ - n) = (a0 : ℂ) ^ n := by
          have : (a0 : ℂ) ^ μ = (a0 : ℂ) ^ (μ - n) * (a0 : ℂ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hn)]
          rw [this]
          field_simp [ha0c]
        have hneg_a : (-(a0 : ℂ)) ^ n = (-1 : ℂ) ^ n * (a0 : ℂ) ^ n := by
          rw [neg_eq_neg_one_mul, mul_pow]
        rw [hneg_a, ← ha_split]
        dsimp [y]
        field_simp [ha0c]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum]
    have hG0_exp : -(GPoly μ lam).eval 0 =
        ((-1 : ℂ) ^ (μ + 1) / (lam - 1) ^ (μ + 1)) *
          ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * lam ^ j := by
      dsimp [GPoly]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hterm0 : ∀ n ∈ Finset.range (μ + 1),
          ((-1 : ℂ) ^ n / (lam - 1) ^ (n + 1)) * (μ.choose n : ℂ) * (eulerPoly n).eval lam *
            (0 : ℂ) ^ (μ - n) =
          if n = μ then ((-1 : ℂ) ^ μ / (lam - 1) ^ (μ + 1)) * (eulerPoly μ).eval lam else 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        by_cases hnu : n = μ
        · subst hnu; simp [Nat.choose_self]
        · rw [if_neg hnu]
          simp [zero_pow (by omega : μ - n ≠ 0)]
      rw [Finset.sum_congr rfl hterm0]
      simp only [Finset.sum_ite_eq', Finset.mem_range, lt_add_one, ↓reduceIte]
      have he_eval : (eulerPoly μ).eval lam =
          ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * lam ^ j := by
        dsimp [eulerPoly]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [he_eval, pow_succ' (-1 : ℂ) μ]
      ring
    rw [htele, hF_sum_exp, hsum_Fi, sub_eq_add_neg, hG0_exp]

end Audit.A2812
