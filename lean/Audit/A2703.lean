import Mathlib

set_option autoImplicit false

namespace Audit.A2703

/-- Number of walks of length n from a to b staying in the quarter plane, by recursion on n. -/
def walkCountB (S : Finset (ℤ × ℤ)) : ℕ → ℤ × ℤ → ℤ × ℤ → ℕ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b =>
      ∑ s ∈ S, if 0 ≤ (a.1 + s.1) ∧ 0 ≤ (a.2 + s.2) then
        walkCountB S n (a.1 + s.1, a.2 + s.2) b else 0

/-- Number of excursions of length n, starting and ending at the origin. -/
def excursionCountB (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  walkCountB S n (0, 0) (0, 0)

/-- Characteristic polynomial of a step set, as a sum of monomials over the reals. -/
noncomputable def chiB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, x ^ s.1 * y ^ s.2

/-- Derivative of the characteristic polynomial with respect to x, written monomial by monomial. -/
noncomputable def chiXB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.1 : ℝ) * x ^ (s.1 - 1) * y ^ s.2

/-- Derivative of the characteristic polynomial with respect to y, written monomial by monomial. -/
noncomputable def chiYB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.2 : ℝ) * x ^ s.1 * y ^ (s.2 - 1)

/-- Second derivative with respect to x twice, written monomial by monomial. -/
noncomputable def chiXXB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, ((s.1 : ℝ) * ((s.1 : ℝ) - 1)) * x ^ (s.1 - 2) * y ^ s.2

/-- Mixed second derivative, written monomial by monomial. -/
noncomputable def chiXYB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, ((s.1 : ℝ) * (s.2 : ℝ)) * x ^ (s.1 - 1) * y ^ (s.2 - 1)

/-- Second derivative with respect to y twice, written monomial by monomial. -/
noncomputable def chiYYB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, ((s.2 : ℝ) * ((s.2 : ℝ) - 1)) * x ^ s.1 * y ^ (s.2 - 2)

/-- Step set of Example 23 in the paper. -/
def S23B : Finset (ℤ × ℤ) := {(-1, 0), (0, 1), (1, 0), (1, -1), (0, -1)}

/-- Step set with steps (1,0), (0,1), (-1,-1), used for Theorem 4 below. -/
def S0B : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, -1)}

/-- A rational sequence is D-finite as a sequence when it satisfies a nontrivial linear recurrence with polynomial coefficients. -/
def DFiniteSeqB (a : ℕ → ℚ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 1) → Polynomial ℚ), (∃ i, p i ≠ 0) ∧
    ∀ n : ℕ, (∑ i : Fin (k + 1), (p i).eval (n : ℚ) * a (n + i.val)) = 0

/-- A rational power series is D-finite when it satisfies a nontrivial linear differential equation with polynomial coefficients. -/
def DFiniteSeriesB (a : ℕ → ℚ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 1) → Polynomial ℚ), (∃ i, p i ≠ 0) ∧
    (∑ i : Fin (k + 1), (p i : PowerSeries ℚ) *
      ((⇑PowerSeries.derivative)^[i.val] (PowerSeries.mk a))) = 0

/-- The 51 step sets listed in Table 1 of the appendix, decoded from the step pictures there. -/
def list51B : Finset (Finset (ℤ × ℤ)) := {
  {(-1, -1), (0, -1), (1, 0), (0, 1)},
  {(-1, -1), (1, -1), (1, 0), (0, 1)},
  {(-1, -1), (1, 0), (0, 1), (1, 1)},
  {(0, -1), (-1, 0), (0, 1), (1, 1)},
  {(-1, -1), (1, -1), (0, 1), (1, 1)},
  {(1, -1), (-1, 0), (1, 0), (0, 1)},
  {(0, -1), (1, -1), (-1, 0), (0, 1)},
  {(-1, -1), (1, -1), (-1, 0), (0, 1)},
  {(-1, -1), (1, -1), (-1, 1), (0, 1)},
  {(1, -1), (-1, 0), (-1, 1), (0, 1)},
  {(1, -1), (-1, 0), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (-1, 0), (1, 1)},
  {(-1, -1), (0, -1), (-1, 1), (1, 1)},
  {(0, -1), (-1, 0), (-1, 1), (1, 1)},
  {(0, -1), (1, -1), (-1, 1), (1, 1)},
  {(-1, -1), (1, 0), (-1, 1), (0, 1), (1, 1)},
  {(0, -1), (1, 0), (-1, 1), (0, 1), (1, 1)},
  {(0, -1), (1, -1), (-1, 0), (1, 0), (0, 1)},
  {(-1, -1), (0, -1), (-1, 0), (1, 0), (0, 1)},
  {(-1, -1), (-1, 0), (1, 0), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (-1, 0), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (-1, 1), (0, 1), (1, 1)},
  {(0, -1), (-1, 0), (-1, 1), (0, 1), (1, 1)},
  {(0, -1), (1, -1), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (1, -1), (-1, 0), (0, 1), (1, 1)},
  {(1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (1, -1), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (1, -1), (-1, 0), (0, 1)},
  {(-1, -1), (0, -1), (1, -1), (-1, 1), (0, 1)},
  {(0, -1), (1, -1), (-1, 0), (-1, 1), (0, 1)},
  {(-1, -1), (1, -1), (-1, 0), (-1, 1), (0, 1)},
  {(-1, -1), (0, -1), (1, -1), (1, 0), (0, 1)},
  {(0, -1), (-1, 0), (1, 0), (0, 1), (1, 1)},
  {(0, -1), (1, -1), (1, 0), (-1, 1), (0, 1)},
  {(-1, -1), (1, -1), (1, 0), (-1, 1), (0, 1)},
  {(-1, -1), (0, -1), (-1, 0), (-1, 1), (1, 1)},
  {(0, -1), (1, -1), (-1, 0), (-1, 1), (1, 1)},
  {(-1, -1), (0, -1), (1, -1), (1, 0), (0, 1), (1, 1)},
  {(-1, -1), (1, -1), (-1, 0), (1, 0), (0, 1), (1, 1)},
  {(1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (1, -1), (1, 0), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1)},
  {(-1, -1), (0, -1), (1, -1), (-1, 0), (-1, 1), (0, 1)},
  {(-1, -1), (0, -1), (-1, 0), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (1, -1), (-1, 0), (0, 1), (1, 1)},
  {(0, -1), (1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (1, -1), (-1, 0), (-1, 1), (1, 1)},
  {(-1, -1), (0, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)},
  {(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1)},
  {(0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)}
}

/-- Small step sets: both coordinates of every step lie in {-1, 0, 1}. -/
def smallStepSetB (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ s ∈ S, (s.1 = -1 ∨ s.1 = 0 ∨ s.1 = 1) ∧ (s.2 = -1 ∨ s.2 = 0 ∨ s.2 = 1)

/-- The step set is contained in a closed half plane through the origin. -/
def inHalfPlaneB (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ u : ℝ × ℝ, u ≠ (0, 0) ∧
    ∀ s ∈ S, 0 ≤ u.1 * (s.1 : ℝ) + u.2 * (s.2 : ℝ)

/-- Aperiodic in the paper sense: no integer d greater than 1 divides every length of a walk to a given endpoint. -/
def aperiodicB (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ (i j d : ℕ), 1 < d →
    (∀ n : ℕ, walkCountB S n (0, 0) ((i : ℤ), (j : ℤ)) ≠ 0 → d ∣ n) → False

/-- Asymptotic equivalence of two real sequences, ratio tending to 1. -/
def asympEquivB (a b : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n => a n / b n) Filter.atTop (nhds 1)

/-- Correlation coefficient c from Theorem 4, at a point x y. -/
noncomputable def cOfB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  chiXYB S x y / Real.sqrt (chiXXB S x y * chiYYB S x y)

/-- Singular exponent alpha from Theorem 4, at a point x y. -/
noncomputable def alphaOfB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  -1 - Real.pi / Real.arccos (-cOfB S x y)

/-- Theorem 1: excursions for the 51 step sets are not D-finite, as a series and as a sequence. -/
def claim_1 : Prop :=
  ∀ S : Finset (ℤ × ℤ), S ∈ list51B →
    ¬ DFiniteSeriesB (fun n => (excursionCountB S n : ℚ)) ∧
    ¬ DFiniteSeqB (fun n => (excursionCountB S n : ℚ))

/-- Theorem 3: arithmetic criterion for a generating series not to be D-finite. -/
def claim_2 : Prop :=
  ∀ (a : ℕ → ℤ) (K ρ α : ℝ), 0 < K → 0 < ρ →
    asympEquivB (fun n => (a n : ℝ)) (fun n => K * ρ ^ n * (n : ℝ) ^ α) →
    (¬ IsAlgebraic ℚ ρ ∨ Irrational α) →
    ¬ DFiniteSeriesB (fun n => (a n : ℚ))

/-- Theorem 4 as printed: critical point, and the two asymptotic cases. -/
def claim_3 : Prop :=
  ∀ S : Finset (ℤ × ℤ), smallStepSetB S → ¬ inHalfPlaneB S →
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ chiXB S p.1 p.2 = 0 ∧ chiYB S p.1 p.2 = 0) ∧
    ∀ x0 y0 : ℝ, 0 < x0 → 0 < y0 → chiXB S x0 y0 = 0 → chiYB S x0 y0 = 0 →
      ∃ K : ℝ, 0 < K ∧
        (aperiodicB S →
          asympEquivB (fun n => (excursionCountB S n : ℝ))
            (fun n => K * (chiB S x0 y0) ^ n * (n : ℝ) ^ (alphaOfB S x0 y0))) ∧
        (¬ aperiodicB S →
          (∀ n : ℕ, excursionCountB S (2 * n + 1) = 0) ∧
          asympEquivB (fun n => (excursionCountB S (2 * n) : ℝ))
            (fun n => K * (chiB S x0 y0) ^ (2 * n) * (2 * (n : ℝ)) ^ (alphaOfB S x0 y0)))

/-- Proof of Theorem 4: first moments of the reweighted step, lines 507 to 510. -/
def claim_4 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (x y : ℝ), x ≠ 0 → y ≠ 0 → chiB S x y ≠ 0 →
    (∑ s ∈ S, (s.1 : ℝ) * (x ^ s.1 * y ^ s.2 / chiB S x y)) =
        x / chiB S x y * chiXB S x y ∧
    (∑ s ∈ S, (s.2 : ℝ) * (x ^ s.1 * y ^ s.2 / chiB S x y)) =
        y / chiB S x y * chiYB S x y

/-- Proof of Theorem 4: second moments at a critical point, lines 527 to 535. -/
def claim_5 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (x y : ℝ), 0 < x → 0 < y →
    chiXB S x y = 0 → chiYB S x y = 0 → chiB S x y ≠ 0 →
    (∑ s ∈ S, (s.1 : ℝ) ^ 2 * (x ^ s.1 * y ^ s.2 / chiB S x y)) =
        x ^ 2 * chiXXB S x y / chiB S x y ∧
    (∑ s ∈ S, (s.1 : ℝ) * (s.2 : ℝ) * (x ^ s.1 * y ^ s.2 / chiB S x y)) =
        x * y * chiXYB S x y / chiB S x y ∧
    (∑ s ∈ S, (s.2 : ℝ) ^ 2 * (x ^ s.1 * y ^ s.2 / chiB S x y)) =
        y ^ 2 * chiYYB S x y / chiB S x y

/-- Proof of Theorem 4: correlation coefficient formula, lines 533 to 535. -/
def claim_6 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (x y : ℝ), 0 < x → 0 < y →
    chiXB S x y = 0 → chiYB S x y = 0 →
    0 < chiB S x y → 0 < chiXXB S x y → 0 < chiYYB S x y →
    (∑ s ∈ S, (s.1 : ℝ) * (s.2 : ℝ) * (x ^ s.1 * y ^ s.2 / chiB S x y)) /
        Real.sqrt ((∑ s ∈ S, (s.1 : ℝ) ^ 2 * (x ^ s.1 * y ^ s.2 / chiB S x y)) *
          (∑ s ∈ S, (s.2 : ℝ) ^ 2 * (x ^ s.1 * y ^ s.2 / chiB S x y))) =
      chiXYB S x y / Real.sqrt (chiXXB S x y * chiYYB S x y)

/-- Example: characteristic polynomial of the step set of Example 23. -/
def claim_7 : Prop :=
  ∀ x y : ℝ, chiB S23B x y = x⁻¹ + y⁻¹ + x + y + x * y⁻¹

/-- Example: derivative numerators for Example 23, equation on lines 701 to 703. -/
def claim_8 : Prop :=
  ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
    x ^ 2 * y * chiXB S23B x y = x ^ 2 + x ^ 2 * y - y ∧
    y ^ 2 * chiYB S23B x y = y ^ 2 - x - 1

/-- Example: the polynomial R in Step 4, line 741. -/
def claim_9 : Prop :=
  ∀ x : ℝ, x ≠ 0 →
    x ^ 3 * (8 * ((x ^ 2 + 1) / (2 * x)) ^ 3 + 8 * ((x ^ 2 + 1) / (2 * x)) ^ 2 +
      6 * ((x ^ 2 + 1) / (2 * x)) + 1) =
      x ^ 6 + 2 * x ^ 5 + 6 * x ^ 4 + 5 * x ^ 3 + 6 * x ^ 2 + 2 * x + 1

/-- Theorem 4 counterexample step: third excursion count for steps (1,0), (0,1), (-1,-1). -/
def claim_10 : Prop :=
  excursionCountB S0B 3 = 2

/-- Theorem 4 counterexample step: excursion lengths for that step set are multiples of 3. -/
def claim_11 : Prop :=
  ∀ n : ℕ, excursionCountB S0B n ≠ 0 → 3 ∣ n

theorem zpowStepB {x : ℝ} (hx : x ≠ 0) (i : ℤ) : x ^ i = x * x ^ (i - 1) := by
  rw [mul_comm x (x ^ (i - 1)), ← zpow_add_one₀ hx, show i - 1 + 1 = i by omega]

theorem zpowStep2B {x : ℝ} (hx : x ≠ 0) (i : ℤ) : x ^ i = x ^ 2 * x ^ (i - 2) := by
  have h2z : x ^ (2 : ℤ) = x ^ 2 := by norm_num
  rw [← h2z, ← zpow_add₀ hx]
  congr 1
  omega

theorem zpowStepMidB {x : ℝ} (hx : x ≠ 0) (i : ℤ) : x ^ (i - 1) = x * x ^ (i - 2) := by
  rw [zpowStepB hx (i - 1), show i - 1 - 1 = i - 2 by omega]

theorem driftSumX_aux {S : Finset (ℤ × ℤ)} {x y : ℝ} (hx : x ≠ 0) :
    (∑ s ∈ S, (s.1 : ℝ) * x ^ s.1 * y ^ s.2) = x * chiXB S x y := by
  unfold chiXB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [zpowStepB hx s.1]
  ring

theorem driftSumY_aux {S : Finset (ℤ × ℤ)} {x y : ℝ} (hy : y ≠ 0) :
    (∑ s ∈ S, (s.2 : ℝ) * x ^ s.1 * y ^ s.2) = y * chiYB S x y := by
  unfold chiYB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [zpowStepB hy s.2]
  ring

theorem secondSumX_aux {S : Finset (ℤ × ℤ)} {x y : ℝ} (hx : x ≠ 0) :
    (∑ s ∈ S, (s.1 : ℝ) ^ 2 * x ^ s.1 * y ^ s.2) =
      x * chiXB S x y + x ^ 2 * chiXXB S x y := by
  unfold chiXB chiXXB
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [zpowStep2B hx s.1, zpowStepMidB hx s.1]
  ring

theorem crossSum_aux {S : Finset (ℤ × ℤ)} {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∑ s ∈ S, (s.1 : ℝ) * (s.2 : ℝ) * x ^ s.1 * y ^ s.2) =
      x * y * chiXYB S x y := by
  unfold chiXYB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [zpowStepB hx s.1, zpowStepB hy s.2]
  ring

theorem secondSumY_aux {S : Finset (ℤ × ℤ)} {x y : ℝ} (hy : y ≠ 0) :
    (∑ s ∈ S, (s.2 : ℝ) ^ 2 * x ^ s.1 * y ^ s.2) =
      y * chiYB S x y + y ^ 2 * chiYYB S x y := by
  unfold chiYB chiYYB
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [zpowStep2B hy s.2, zpowStepMidB hy s.2]
  ring

theorem walkCountB_mod3_aux : ∀ (n : ℕ) (a b : ℤ × ℤ),
    walkCountB S0B n a b ≠ 0 →
      ((b.1 + b.2) - (a.1 + a.2)) ≡ (n : ℤ) [ZMOD 3] := by
  intro n
  induction n with
  | zero =>
    intro a b h
    simp only [walkCountB] at h
    split at h
    · next heq =>
      subst heq
      simp
    · exact absurd rfl h
  | succ n ih =>
    intro a b h
    have hsum : (∑ s ∈ S0B, if 0 ≤ (a.1 + s.1) ∧ 0 ≤ (a.2 + s.2) then
        walkCountB S0B n (a.1 + s.1, a.2 + s.2) b else 0) ≠ 0 := h
    obtain ⟨s, hsS, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    by_cases hcond : 0 ≤ (a.1 + s.1) ∧ 0 ≤ (a.2 + s.2)
    · rw [if_pos hcond] at hsne
      have hstep : s.1 + s.2 ≡ (1 : ℤ) [ZMOD 3] := by
        simp only [S0B, Finset.mem_insert, Finset.mem_singleton] at hsS
        rcases hsS with rfl | rfl | rfl <;> decide
      have hih := ih (a.1 + s.1, a.2 + s.2) b hsne
      have hdecomp : (b.1 + b.2) - (a.1 + a.2) =
          ((b.1 + b.2) - ((a.1 + s.1) + (a.2 + s.2))) + (s.1 + s.2) := by ring
      rw [hdecomp, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
      exact Int.ModEq.add hih hstep
    · rw [if_neg hcond] at hsne
      exact absurd rfl hsne

theorem prove_claim_4 : claim_4 := by
  intro S x y hx hy hchi
  constructor
  · calc (∑ s ∈ S, (s.1 : ℝ) * (x ^ s.1 * y ^ s.2 / chiB S x y))
        = (∑ s ∈ S, (s.1 : ℝ) * x ^ s.1 * y ^ s.2) / chiB S x y := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = (x * chiXB S x y) / chiB S x y := by rw [driftSumX_aux hx]
      _ = x / chiB S x y * chiXB S x y := by ring
  · calc (∑ s ∈ S, (s.2 : ℝ) * (x ^ s.1 * y ^ s.2 / chiB S x y))
        = (∑ s ∈ S, (s.2 : ℝ) * x ^ s.1 * y ^ s.2) / chiB S x y := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = (y * chiYB S x y) / chiB S x y := by rw [driftSumY_aux hy]
      _ = y / chiB S x y * chiYB S x y := by ring

theorem prove_claim_5 : claim_5 := by
  intro S x y hx hy hX hY hchi
  refine ⟨?_, ?_, ?_⟩
  · calc (∑ s ∈ S, (s.1 : ℝ) ^ 2 * (x ^ s.1 * y ^ s.2 / chiB S x y))
        = (∑ s ∈ S, (s.1 : ℝ) ^ 2 * x ^ s.1 * y ^ s.2) / chiB S x y := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = (x * chiXB S x y + x ^ 2 * chiXXB S x y) / chiB S x y := by
          rw [secondSumX_aux hx.ne']
      _ = x ^ 2 * chiXXB S x y / chiB S x y := by rw [hX]; ring
  · calc (∑ s ∈ S, (s.1 : ℝ) * (s.2 : ℝ) * (x ^ s.1 * y ^ s.2 / chiB S x y))
        = (∑ s ∈ S, (s.1 : ℝ) * (s.2 : ℝ) * x ^ s.1 * y ^ s.2) / chiB S x y := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = (x * y * chiXYB S x y) / chiB S x y := by
          rw [crossSum_aux hx.ne' hy.ne']
      _ = x * y * chiXYB S x y / chiB S x y := by ring
  · calc (∑ s ∈ S, (s.2 : ℝ) ^ 2 * (x ^ s.1 * y ^ s.2 / chiB S x y))
        = (∑ s ∈ S, (s.2 : ℝ) ^ 2 * x ^ s.1 * y ^ s.2) / chiB S x y := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = (y * chiYB S x y + y ^ 2 * chiYYB S x y) / chiB S x y := by
          rw [secondSumY_aux hy.ne']
      _ = y ^ 2 * chiYYB S x y / chiB S x y := by rw [hY]; ring

theorem prove_claim_6 : claim_6 := by
  intro S x y hx hy hX hY hchi hXX hYY
  obtain ⟨hII, hIJ, hJJ⟩ := prove_claim_5 S x y hx hy hX hY hchi.ne'
  rw [hIJ, hII, hJJ]
  have hprod : (0 : ℝ) < chiXXB S x y * chiYYB S x y := mul_pos hXX hYY
  have hden : Real.sqrt ((x ^ 2 * chiXXB S x y / chiB S x y) *
        (y ^ 2 * chiYYB S x y / chiB S x y)) =
      (x * y / chiB S x y) * Real.sqrt (chiXXB S x y * chiYYB S x y) := by
    have heq : (x ^ 2 * chiXXB S x y / chiB S x y) *
          (y ^ 2 * chiYYB S x y / chiB S x y) =
        (x * y / chiB S x y) ^ 2 * (chiXXB S x y * chiYYB S x y) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_nonneg (mul_pos hx hy).le hchi.le)]
  rw [hden]
  have hxy : x * y / chiB S x y ≠ 0 :=
    div_ne_zero (mul_ne_zero hx.ne' hy.ne') hchi.ne'
  have hsne : Real.sqrt (chiXXB S x y * chiYYB S x y) ≠ 0 :=
    (Real.sqrt_pos.mpr hprod).ne'
  field_simp

theorem prove_claim_7 : claim_7 := by
  intro x y
  simp [chiB, S23B]
  ring

theorem prove_claim_8 : claim_8 := by
  intro x y hx hy
  constructor
  · simp [chiXB, S23B]
    field_simp
    ring
  · simp [chiYB, S23B]
    field_simp
    ring

theorem prove_claim_9 : claim_9 := by
  intro x hx
  field_simp
  ring

theorem prove_claim_10 : claim_10 := by
  show excursionCountB S0B 3 = 2
  decide

theorem prove_claim_11 : claim_11 := by
  intro n hn
  have hmod := walkCountB_mod3_aux n (0, 0) (0, 0) hn
  have hdvd : (3 : ℤ) ∣ (n : ℤ) := Int.modEq_zero_iff_dvd.mp (by simpa using hmod.symm)
  exact_mod_cast hdvd

theorem refute_claim_3 : ¬ claim_3 := by
  intro hclaim
  have hsmall : smallStepSetB S0B := by
    intro s hs
    simp only [S0B, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hhalf : ¬ inHalfPlaneB S0B := by
    rintro ⟨u, hu0, hu⟩
    have h1 := hu (1, 0) (by simp [S0B])
    have h2 := hu (0, 1) (by simp [S0B])
    have h3 := hu (-1, -1) (by simp [S0B])
    simp at h1 h2 h3
    have hu1 : u.1 = 0 := by linarith
    have hu2 : u.2 = 0 := by linarith
    exact hu0 (Prod.ext hu1 hu2)
  obtain ⟨huniq, hmain⟩ := hclaim S0B hsmall hhalf
  obtain ⟨p, hp, -⟩ := huniq
  obtain ⟨x0, y0⟩ := p
  obtain ⟨hx0, hy0, hX, hY⟩ := hp
  obtain ⟨K, hKpos, haper, hper⟩ := hmain x0 y0 hx0 hy0 hX hY
  have hnotaper : ¬ aperiodicB S0B := by
    intro ha
    refine ha 0 0 3 (by norm_num) (fun n hn => ?_)
    apply prove_claim_11
    simpa [excursionCountB] using hn
  obtain ⟨hodd, -⟩ := hper hnotaper
  have h3 := hodd 1
  have h10 : excursionCountB S0B 3 = 2 := prove_claim_10
  norm_num at h3
  omega

end Audit.A2703
