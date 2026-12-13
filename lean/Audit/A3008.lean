import Mathlib

set_option autoImplicit false

namespace Audit.A3008

/-- Even trigonometric polynomial with coefficient sequence a, summed to degree n. -/
noncomputable def trigPoly (n : ℕ) (a : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * Real.cos ((k : ℝ) * φ)

/-- Membership in P_n exactly as redefined inside the printed statement of Theorem 2:
every coefficient up to n is nonnegative and a_1 > a_0. The nonnegativity of the
polynomial values, present in the global definition on page 2, is absent there. -/
def inPprinted (n : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ k, k ≤ n → 0 ≤ a k) ∧ a 0 < a 1

/-- Membership in P_n by the global definition: the printed conditions plus
the polynomial being nonnegative at every real point. -/
def inPintended (n : ℕ) (a : ℕ → ℝ) : Prop :=
  inPprinted n a ∧ ∀ φ : ℝ, 0 ≤ trigPoly n a φ

/-- Landau ratio (f_n(0) - a_0) / (sqrt(a_1) - sqrt(a_0))^2 for a coefficient sequence. -/
noncomputable def landauRatio (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  (trigPoly n a 0 - a 0) / ((Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2)

/-- The set of ratio values over a class of trigonometric polynomials. -/
def ratioSet (P : ℕ → (ℕ → ℝ) → Prop) (n : ℕ) : Set ℝ :=
  {r | ∃ a, P n a ∧ r = landauRatio n a}

/-- Landau quantity V_n for a class P, as an infimum of ratios. -/
noncomputable def Vn (P : ℕ → (ℕ → ℝ) → Prop) (n : ℕ) : ℝ :=
  sInf (ratioSet P n)

/-- Error function in Corollary 1 with R = 6.315; X^(1/2) is sqrt X. -/
noncomputable def eps0 (x : ℝ) : ℝ :=
  Real.sqrt (8 / (17 * Real.pi)) *
    Real.sqrt (Real.sqrt (Real.log x / 6.315)) *
    Real.exp (-Real.sqrt (Real.log x / 6.315))

/-- Logarithmic integral from 2 to x. -/
noncomputable def liFun (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- Coefficient sequence 0, 1, 0, 0, ... used for the printed class. -/
def printedWitness (k : ℕ) : ℝ :=
  if k = 1 then 1 else 0

/-- Coefficient sequence 3/2, 2, 1, 0, 0, ... from the introduction example. -/
noncomputable def intendedWitness (k : ℕ) : ℝ :=
  if k = 0 then 3 / 2 else if k = 1 then 2 else if k = 2 then 1 else 0

/-- At zero the numerator f_n(0) - a_0 is the sum of the remaining coefficients. -/
lemma trig_zero_sub (n : ℕ) (a : ℕ → ℝ) :
    trigPoly n a 0 - a 0 = ∑ k ∈ Finset.range n, a (k + 1) := by
  unfold trigPoly
  simp only [mul_zero, Real.cos_zero, mul_one]
  rw [Finset.sum_range_succ']
  simp

/-- For the printed class the numerator is a sum of nonnegative terms. -/
lemma numerator_nonneg {n : ℕ} {a : ℕ → ℝ} (h : inPprinted n a) :
    0 ≤ trigPoly n a 0 - a 0 := by
  rw [trig_zero_sub]
  apply Finset.sum_nonneg
  intro k hk
  apply h.1
  have hk' : k < n := Finset.mem_range.mp hk
  omega

/-- For the printed class the Landau ratio is nonnegative. -/
lemma ratio_nonneg_printed {n : ℕ} {a : ℕ → ℝ} (h : inPprinted n a) :
    0 ≤ landauRatio n a := by
  unfold landauRatio
  exact div_nonneg (numerator_nonneg h) (sq_nonneg _)

/-- For the intended class the Landau ratio is nonnegative as well. -/
lemma ratio_nonneg_intended {n : ℕ} {a : ℕ → ℝ} (h : inPintended n a) :
    0 ≤ landauRatio n a :=
  ratio_nonneg_printed h.1

/-- The printed witness belongs to the printed class in every degree at least 1. -/
lemma printedWitness_mem {n : ℕ} (_hn : 1 ≤ n) : inPprinted n printedWitness := by
  constructor
  · intro k _
    unfold printedWitness
    split <;> norm_num
  · unfold printedWitness
    norm_num

/-- The printed witness has ratio exactly 1 in every degree at least 1. -/
lemma printedWitness_ratio {n : ℕ} (hn : 1 ≤ n) :
    landauRatio n printedWitness = 1 := by
  unfold landauRatio
  rw [trig_zero_sub]
  have hsum : ∑ k ∈ Finset.range n, printedWitness (k + 1) = 1 := by
    have hterm : ∀ k : ℕ, printedWitness (k + 1) = if k = 0 then (1 : ℝ) else 0 := by
      intro k
      unfold printedWitness
      by_cases hk : k = 0
      · subst hk
        norm_num
      · simp [hk]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    have h0mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [hk0]
    · intro hcon
      exact absurd h0mem hcon
  rw [hsum]
  unfold printedWitness
  norm_num

/-- The value at one point of the intended witness sequence. -/
lemma intendedWitness_zero : intendedWitness 0 = 3 / 2 := by
  unfold intendedWitness
  norm_num

/-- The second value of the intended witness sequence. -/
lemma intendedWitness_one : intendedWitness 1 = 2 := by
  unfold intendedWitness
  norm_num

/-- The intended witness polynomial equals 3/2 + 2 cos φ + cos(2φ) in degree at least 2. -/
lemma intendedWitness_trig {n : ℕ} (hn : 2 ≤ n) (φ : ℝ) :
    trigPoly n intendedWitness φ =
      3 / 2 + 2 * Real.cos φ + Real.cos (2 * φ) := by
  have hsub : Finset.range 3 ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  have hsum : (∑ k ∈ Finset.range (n + 1), intendedWitness k * Real.cos ((k : ℝ) * φ)) =
      ∑ k ∈ Finset.range 3, intendedWitness k * Real.cos ((k : ℝ) * φ) := by
    apply Eq.symm
    apply Finset.sum_subset hsub
    intro k _ hk3
    have hge : ¬ k < 3 := fun hlt => hk3 (Finset.mem_range.mpr hlt)
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    unfold intendedWitness
    simp [hk0, hk1, hk2]
  unfold trigPoly
  rw [hsum]
  simp only [Finset.sum_range_succ, intendedWitness]
  norm_num

/-- The intended witness polynomial is nonnegative everywhere. -/
lemma intendedWitness_nonneg {n : ℕ} (hn : 2 ≤ n) (φ : ℝ) :
    0 ≤ trigPoly n intendedWitness φ := by
  rw [intendedWitness_trig hn φ, Real.cos_two_mul]
  have h : (3 : ℝ) / 2 + 2 * Real.cos φ + (2 * Real.cos φ ^ 2 - 1) =
      2 * (Real.cos φ + 1 / 2) ^ 2 := by ring
  rw [h]
  positivity

/-- The intended witness belongs to the intended class in every degree at least 2. -/
lemma intendedWitness_mem {n : ℕ} (hn : 2 ≤ n) : inPintended n intendedWitness := by
  constructor
  · constructor
    · intro k _
      unfold intendedWitness
      split_ifs <;> norm_num
    · rw [intendedWitness_zero, intendedWitness_one]
      norm_num
  · intro φ
    exact intendedWitness_nonneg hn φ

/-- The ratio of the intended witness is 3 over (sqrt 2 - sqrt (3/2))^2. -/
lemma intendedWitness_ratio {n : ℕ} (hn : 2 ≤ n) :
    landauRatio n intendedWitness =
      3 / ((Real.sqrt 2 - Real.sqrt (3 / 2)) ^ 2) := by
  unfold landauRatio
  rw [intendedWitness_trig hn 0, intendedWitness_zero, intendedWitness_one]
  norm_num

/-- Theorem 1: no zeros of zeta(σ + it) for |t| ≥ 2 and σ > 1 - 1/(5.573412 log |t|). -/
def claim_1 : Prop :=
  ∀ σ t : ℝ, 2 ≤ |t| →
    1 - 1 / (5.573412 * Real.log |t|) < σ →
    riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0

/-- Theorem 2 as printed: with P_n as redefined in its statement, the limit V
satisfies 34.468305 < V < 34.4889920009. The limit is indexed from degree 1. -/
def claim_2 : Prop :=
  ∃ V : ℝ, Filter.Tendsto (fun k => Vn inPprinted (k + 1)) Filter.atTop (nhds V) ∧
    34.468305 < V ∧ V < 34.4889920009

/-- Corollary 1: bounds for θ(x) - x and ψ(x) - x by x ε_0(x) for x ≥ 149 and x ≥ 23. -/
def claim_3 : Prop :=
  (∀ x : ℝ, 149 ≤ x → |Chebyshev.theta x - x| ≤ x * eps0 x) ∧
    (∀ x : ℝ, 23 ≤ x → |Chebyshev.psi x - x| ≤ x * eps0 x)

/-- Corollary 2: bound for π(x) - li(x) when x ≥ 229. -/
def claim_4 : Prop :=
  ∀ x : ℝ, 229 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - liFun x| ≤
      0.2593 * x / (Real.log x) ^ ((3 : ℝ) / 4) *
        Real.exp (-Real.sqrt (Real.log x / 6.315))

/-- Theorem 2 intended: with P_n including nonnegativity of values, the limit V
satisfies the same bounds. The limit is indexed from degree 2. -/
def claim_5 : Prop :=
  ∃ V : ℝ, Filter.Tendsto (fun k => Vn inPintended (k + 2)) Filter.atTop (nhds V) ∧
    34.468305 < V ∧ V < 34.4889920009

/-- Proof step: f_n(0) - a_0 equals the sum from k = 1 to n of a_k, for all n and a. -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), trigPoly n a 0 - a 0 = ∑ k ∈ Finset.range n, a (k + 1)

/-- Proof step: in the printed class with degree at least 1 the denominator is
positive and the ratio is nonnegative. -/
def claim_7 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), inPprinted n a → 1 ≤ n →
    0 < (Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2 ∧ 0 ≤ landauRatio n a

/-- Proof step for the printed class: V_n ≤ 1 in every degree at least 1. -/
def claim_8 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Vn inPprinted n ≤ 1

/-- Introduction example as printed: (1 + cos φ)^2 = 3/2 + 2 cos φ + cos(2φ). -/
def claim_9 : Prop :=
  ∀ φ : ℝ, (1 + Real.cos φ) ^ 2 =
    3 / 2 + 2 * Real.cos φ + Real.cos (2 * φ)

/-- Introduction example intended: (1 + cos φ)^2 has cos(2φ) coefficient 1/2. -/
def claim_10 : Prop :=
  ∀ φ : ℝ, (1 + Real.cos φ) ^ 2 =
    3 / 2 + 2 * Real.cos φ + (1 / 2) * Real.cos (2 * φ)

/-- Proof step for the intended class: exhibiting 3/2, 2, 1 gives an upper bound
on V_n in every degree at least 2. -/
def claim_11 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Vn inPintended n ≤ 3 / ((Real.sqrt 2 - Real.sqrt (3 / 2)) ^ 2)

/-- Proof step for Corollary 1: ε_0(x) is positive for x > 1. -/
def claim_12 : Prop :=
  ∀ x : ℝ, 1 < x → 0 < eps0 x

/-- Proof step for Corollary 2: the right hand side is positive for x ≥ 229. -/
def claim_13 : Prop :=
  ∀ x : ℝ, 229 ≤ x →
    0 < 0.2593 * x / (Real.log x) ^ ((3 : ℝ) / 4) *
      Real.exp (-Real.sqrt (Real.log x / 6.315))

theorem prove_claim_6 : claim_6 := by
  intro n a
  exact trig_zero_sub n a

theorem prove_claim_7 : claim_7 := by
  intro n a h hn
  constructor
  · have ha0 : 0 ≤ a 0 := h.1 0 (Nat.zero_le n)
    have hlt : Real.sqrt (a 0) < Real.sqrt (a 1) := Real.sqrt_lt_sqrt ha0 h.2
    exact pow_pos (sub_pos.mpr hlt) 2
  · exact ratio_nonneg_printed h

theorem prove_claim_8 : claim_8 := by
  intro n hn
  unfold Vn
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨a, ha, rfl⟩
    exact ratio_nonneg_printed ha
  · exact ⟨printedWitness, printedWitness_mem hn, (printedWitness_ratio hn).symm⟩

theorem refute_claim_2 : ¬ claim_2 := by
  rintro ⟨V, hlim, hlb, -⟩
  have hle : V ≤ 1 := by
    apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    apply Filter.Eventually.of_forall
    intro k
    exact prove_claim_8 (k + 1) (by omega)
  linarith

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have h0 := h 0
  simp at h0
  norm_num at h0

theorem prove_claim_10 : claim_10 := by
  intro φ
  rw [Real.cos_two_mul]
  ring

theorem prove_claim_11 : claim_11 := by
  intro n hn
  unfold Vn
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨a, ha, rfl⟩
    exact ratio_nonneg_intended ha
  · exact ⟨intendedWitness, intendedWitness_mem hn, (intendedWitness_ratio hn).symm⟩

theorem prove_claim_12 : claim_12 := by
  intro x hx
  unfold eps0
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h1 : (0 : ℝ) < 8 / (17 * Real.pi) := by
    positivity
  apply mul_pos
  · apply mul_pos
    · exact Real.sqrt_pos.mpr h1
    · apply Real.sqrt_pos.mpr
      apply Real.sqrt_pos.mpr
      positivity
  · exact Real.exp_pos _

theorem prove_claim_13 : claim_13 := by
  intro x hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog : (0 : ℝ) < Real.log x := by
    apply Real.log_pos
    linarith
  apply mul_pos
  · apply div_pos
    · positivity
    · exact Real.rpow_pos_of_pos hlog _
  · exact Real.exp_pos _

end Audit.A3008
