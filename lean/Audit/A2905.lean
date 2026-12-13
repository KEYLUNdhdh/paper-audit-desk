import Mathlib

set_option autoImplicit false

namespace Audit.A2905

/-- Theorem 1: for T at least exp 1, the absolute value of S(T) is at most 0.111 log T plus 0.275 log log T plus 2.450. Here S(T) is encoded through the displayed relation (sdeee) of the paper: for sigma1 in (1,2], pi times S(T) equals the argument change of zeta along the diagonal segment from 0 to sigma1 plus iT, plus the argument change of a(s) along the horizontal segment from sigma1 plus iT to 1/2 plus iT, minus the argument change of s minus 1 along the same horizontal segment. Argument changes along a segment are encoded by continuous lifts theta1, theta2, theta3 of the corresponding values on the unit interval; only differences of lift values occur, so the encoding does not depend on adding a constant to a lift. This claim is open: the unconditional bound is the main result of the paper and is not proved here. -/
def claim_1 : Prop :=
  ∀ (T σ1 : ℝ) (θ1 θ2 θ3 : ℝ → ℝ),
    Real.exp 1 ≤ T → 1 < σ1 → σ1 ≤ 2 →
    ContinuousOn θ1 (Set.Icc (0 : ℝ) 1) →
    ContinuousOn θ2 (Set.Icc (0 : ℝ) 1) →
    ContinuousOn θ3 (Set.Icc (0 : ℝ) 1) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      riemannZeta ((u : ℂ) * ((σ1 : ℂ) + (T : ℂ) * Complex.I)) =
        (‖riemannZeta ((u : ℂ) * ((σ1 : ℂ) + (T : ℂ) * Complex.I))‖ : ℂ) *
          Complex.exp ((θ1 u : ℂ) * Complex.I)) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta (((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) =
        (‖((((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta (((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp ((θ2 u : ℂ) * Complex.I)) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      (((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1 =
        (‖(((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1‖ : ℂ) *
          Complex.exp ((θ3 u : ℂ) * Complex.I)) →
    |(θ1 1 - θ1 0 + (θ2 1 - θ2 0) - (θ3 1 - θ3 0)) / Real.pi| ≤
      0.111 * Real.log T + 0.275 * Real.log (Real.log T) + 2.450

/-- Corollary 1: for T at least T0 and T0 at least exp 1, the zero counting expression for N(T) is at most 0.111 log T plus 0.275 log log T plus 2.450 plus 0.2 over T0. Here N(T) is the sum over zeros rho of zeta with real part strictly between 0 and 1 and imaginary part strictly between 0 and T of the multiplicity at rho (the untop0 value of meromorphicOrderAt, converted to a natural number), and S(T) in the deduction is encoded exactly as in claim_1 through relation (sdeee) with continuous lifts on the same two segments for the same T and sigma1. This claim is open: it depends on Theorem 1 and on the full derivation of (3.11). -/
def claim_2 : Prop :=
  ∀ (T T0 σ1 : ℝ) (θ1 θ2 θ3 : ℝ → ℝ),
    Real.exp 1 ≤ T0 → T0 ≤ T → 1 < σ1 → σ1 ≤ 2 →
    ContinuousOn θ1 (Set.Icc (0 : ℝ) 1) →
    ContinuousOn θ2 (Set.Icc (0 : ℝ) 1) →
    ContinuousOn θ3 (Set.Icc (0 : ℝ) 1) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      riemannZeta ((u : ℂ) * ((σ1 : ℂ) + (T : ℂ) * Complex.I)) =
        (‖riemannZeta ((u : ℂ) * ((σ1 : ℂ) + (T : ℂ) * Complex.I))‖ : ℂ) *
          Complex.exp ((θ1 u : ℂ) * Complex.I)) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta (((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) =
        (‖((((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta (((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp ((θ2 u : ℂ) * Complex.I)) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      (((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1 =
        (‖(((σ1 - u * (σ1 - 1 / 2) : ℝ) : ℂ) + (T : ℂ) * Complex.I) - 1‖ : ℂ) *
          Complex.exp ((θ3 u : ℂ) * Complex.I)) →
    |(((∑ᶠ ρ : ℂ, if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T then (meromorphicOrderAt riemannZeta ρ).untop₀.toNat else 0) : ℕ) : ℝ) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) - 7 / 8| ≤
      0.111 * Real.log T + 0.275 * Real.log (Real.log T) + 2.450 + 0.2 / T0

/-- Lemma 1 (Jensen formula), as printed: the printed integrand is log f(a + R exp(i phi)) without absolute value bars around f, encoded here with the principal complex logarithm, and the equality is read in the complex numbers with the real sides cast to the complex numbers. The left side uses R to the n over the product of the moduli of the zero offsets. -/
def claim_3 : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (n : ℕ) (z : Fin n → ℂ),
    0 < R →
    AnalyticOnNhd ℂ f (Metric.closedBall a R) →
    f a ≠ 0 →
    (∀ k : Fin n, z k ∈ Metric.closedBall a R) →
    (∀ k : Fin n, f (z k) = 0) →
    (∀ u : ℂ, MeromorphicOn.divisor f (Metric.closedBall a R) u =
      ((Finset.univ.filter (fun k => z k = u)).card : ℤ)) →
    ((Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) : ℝ) : ℂ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.log (f (a + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) / (2 * Real.pi) -
        ((Real.log ‖f a‖ : ℝ) : ℂ)

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h1 := h (fun _ => Complex.I) 0 1 0 (fun k => (0 : ℂ)) one_pos analyticOnNhd_const Complex.I_ne_zero
    (fun k => absurd k.isLt (Nat.not_lt_zero _))
    (fun k => absurd k.isLt (Nat.not_lt_zero _))
    (fun u => by
      simp [MeromorphicOn.divisor_const])
  have hlogI : Complex.log Complex.I = (Real.pi / 2 : ℝ) * Complex.I := by
    rw [Complex.log_I]
    push_cast
    ring
  have hint : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.log ((fun _ => Complex.I) (0 + ((1 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) =
      (2 * Real.pi) * ((Real.pi / 2 : ℝ) * Complex.I) := by
    rw [intervalIntegral.integral_const]
    simp [hlogI]
  rw [hint] at h1
  simp at h1

/-- Lemma 2 (Backlund trick form): part (i) gives at least n-1-floor(NE/pi) zeros of the real part of a(sigma plus iT) to the N on the left interval, and part (ii) gives the reflection inequalities and, when sigma1 has the printed form in eta, the product bound (finalae). Here a(s) is the actual function (s minus 1) times riemannZeta s, N is a positive natural number, E at (delta, T0) is given by an arbitrary function Efun applied to delta and T0, and the two printed argument changes are encoded by continuous lifts thetap and thetam of a(sigma plus iT) on the sigma segments from 1/2 to 1/2 plus delta and from 1/2 to 1/2 minus delta respectively; the hypothesis is that the sum of the two lift differences has absolute value less than Efun delta T0, with no later estimate on E assumed. The counts m and mf are linked by an integer equality with mf equal to the natural floor of N times Efun delta T0 over pi. This claim is open. -/
def claim_4 : Prop :=
  ∀ (N n m mf : ℕ) (T T0 δ σ1 η : ℝ) (Efun : ℝ → ℝ → ℝ) (u : Fin n → ℝ)
      (θp θm : ℝ → ℝ),
    0 < N →
    (m : ℤ) = (n : ℤ) - 1 - (mf : ℤ) →
    mf = Nat.floor ((N : ℝ) * Efun δ T0 / Real.pi) →
    0 < δ → 1 ≤ T0 → T0 ≤ T →
    ContinuousOn θp (Set.Icc (1 / 2 : ℝ) (1 / 2 + δ)) →
    ContinuousOn θm (Set.Icc (1 / 2 - δ : ℝ) (1 / 2)) →
    (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + δ),
      (((σ : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) =
        (‖(((σ : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp ((θp σ : ℂ) * Complex.I)) →
    (∀ σ ∈ Set.Icc (1 / 2 - δ : ℝ) (1 / 2),
      (((σ : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) =
        (‖(((σ : ℂ) + (T : ℂ) * Complex.I) - 1) *
          riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp ((θm σ : ℂ) * Complex.I)) →
    |(θp (1 / 2 + δ) - θp (1 / 2)) + (θm (1 / 2 - δ) - θm (1 / 2))| < Efun δ T0 →
    1 < σ1 → σ1 ≤ 2 → 0 < η → η ≤ 1 / 2 →
    (∀ i : Fin n, u i ∈ Set.Icc (1 / 2 : ℝ) σ1) →
    (∀ i : Fin n, Complex.re (((((u i : ℂ) + (T : ℂ) * Complex.I) - 1) *
      riemannZeta ((u i : ℂ) + (T : ℂ) * Complex.I)) ^ N) = 0) →
    Function.Injective u →
    (∀ i j : Fin n, i ≤ j → u j ≤ u i) →
    ∃ v : Fin m → ℝ,
      Function.Injective v ∧
      (∀ j : Fin m, v j ∈ Set.Icc (1 - σ1 : ℝ) (1 / 2 : ℝ)) ∧
      (∀ j : Fin m, Complex.re (((((v j : ℂ) + (T : ℂ) * Complex.I) - 1) *
        riemannZeta ((v j : ℂ) + (T : ℂ) * Complex.I)) ^ N) = 0) ∧
      (∀ i j : Fin m, i ≤ j → v i ≤ v j) ∧
      (∀ (j : Fin m) (i : Fin n), i.val = j.val → 1 - v j ≤ u i) ∧
      (σ1 = 1 / 2 + Real.sqrt 2 * (1 / 2 + η) →
        (∏ i : Fin n, |1 + η - u i|) * (∏ j : Fin m, |1 + η - v j|) ≤
          (1 / 2 + η) ^ ((2 * (n : ℤ) - 1 - (mf : ℤ))))

/-- Lemma 3 (Phragmen-Lindelof principle with logarithmic factors): in the strip a at most sigma at most b, with Q plus a greater than 1, growth at most C exp(exp(k|t|)) for 0 less than k less than pi over (b-a), and the two printed boundary bounds with (log of the modulus) factors, the printed interpolated bound with (modulus of the complex logarithm) factors holds throughout the strip. Both forms are encoded exactly as printed. -/
def claim_5 : Prop :=
  ∀ (f : ℂ → ℂ) (a b Q k C A B α1 α2 β1 β2 : ℝ),
    1 < Q + a → 0 < k → k < Real.pi / (b - a) → 0 < C →
    β1 ≤ α1 → 0 ≤ α1 → 0 ≤ α2 → 0 ≤ β1 → 0 ≤ β2 → a < b →
    DifferentiableOn ℂ f {s : ℂ | a < s.re ∧ s.re < b} →
    ContinuousOn f {s : ℂ | a ≤ s.re ∧ s.re ≤ b} →
    (∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ < C * Real.exp (Real.exp (k * |s.im|))) →
    (∀ s : ℂ, s.re = a →
      ‖f s‖ ≤ A * ‖(Q : ℂ) + s‖ ^ α1 * (Real.log ‖(Q : ℂ) + s‖) ^ α2) →
    (∀ s : ℂ, s.re = b →
      ‖f s‖ ≤ B * ‖(Q : ℂ) + s‖ ^ β1 * (Real.log ‖(Q : ℂ) + s‖) ^ β2) →
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖f s‖ ≤ (A * ‖(Q : ℂ) + s‖ ^ α1 * ‖Complex.log ((Q : ℂ) + s)‖ ^ α2) ^ ((b - s.re) / (b - a)) *
        (B * ‖(Q : ℂ) + s‖ ^ β1 * ‖Complex.log ((Q : ℂ) + s)‖ ^ β2) ^ ((s.re - a) / (b - a))

/-- Proof step, equation (3.11) numerical bound: for T at least 1, the three explicit terms are at most 0.2 over T. -/
def claim_6 : Prop :=
  ∀ T : ℝ, 1 ≤ T →
    (1 / (4 * Real.pi)) * Real.arctan (1 / (2 * T)) +
      (T / (4 * Real.pi)) * Real.log (1 + 1 / (4 * T ^ 2)) +
      1 / (3 * Real.pi * T) ≤ 0.2 / T

theorem prove_claim_6 : claim_6 := by
  intro T hT
  have hTpos : 0 < T := by linarith
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have ha1 : Real.arctan (1 / (2 * T)) ≤ 1 / (2 * T) :=
    Real.arctan_le_self (by positivity)
  have ha2 : Real.log (1 + 1 / (4 * T ^ 2)) ≤ 1 / (4 * T ^ 2) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (4 * T ^ 2) by positivity)
    linarith
  have ht1 : (1 / (4 * Real.pi)) * Real.arctan (1 / (2 * T)) ≤
      (1 / (4 * Real.pi)) * (1 / (2 * T)) :=
    mul_le_mul_of_nonneg_left ha1 (by positivity)
  have ht2 : (T / (4 * Real.pi)) * Real.log (1 + 1 / (4 * T ^ 2)) ≤
      (T / (4 * Real.pi)) * (1 / (4 * T ^ 2)) :=
    mul_le_mul_of_nonneg_left ha2 (by positivity)
  calc (1 / (4 * Real.pi)) * Real.arctan (1 / (2 * T)) +
        (T / (4 * Real.pi)) * Real.log (1 + 1 / (4 * T ^ 2)) +
        1 / (3 * Real.pi * T)
      ≤ (1 / (4 * Real.pi)) * (1 / (2 * T)) + (T / (4 * Real.pi)) * (1 / (4 * T ^ 2)) +
          1 / (3 * Real.pi * T) := by linarith
    _ = (25 / 48) / (Real.pi * T) := by
        field_simp
        ring
    _ ≤ 0.2 / T := by
        rw [div_le_div_iff₀ (by positivity) hTpos]
        nlinarith [mul_pos (sub_pos.mpr hpi) hTpos]

/-- Proof step, equation (3.333) numerical bound: for T at least 1 and sigma1 between 0 and 2, the two arctan terms are at most 0.8 over T. -/
def claim_7 : Prop :=
  ∀ (T σ1 : ℝ), 1 ≤ T → 1 < σ1 → σ1 ≤ 2 →
    (1 / Real.pi) * Real.arctan (1 / (2 * T)) + (1 / Real.pi) * Real.arctan (σ1 / T) ≤
      0.8 / T

theorem prove_claim_7 : claim_7 := by
  intro T σ1 hT hσ1pos hσ1
  have hTpos : 0 < T := by linarith
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have ha1 : Real.arctan (1 / (2 * T)) ≤ 1 / (2 * T) :=
    Real.arctan_le_self (by positivity)
  have ha2 : Real.arctan (σ1 / T) ≤ σ1 / T :=
    Real.arctan_le_self (div_nonneg (by linarith) hTpos.le)
  have hle2 : σ1 / T ≤ 2 / T := by
    rw [div_le_div_iff₀ hTpos hTpos]
    nlinarith [mul_le_mul_of_nonneg_right hσ1 hTpos.le]
  have ht1 : (1 / Real.pi) * Real.arctan (1 / (2 * T)) ≤ (1 / Real.pi) * (1 / (2 * T)) :=
    mul_le_mul_of_nonneg_left ha1 (by positivity)
  have ht2 : (1 / Real.pi) * Real.arctan (σ1 / T) ≤ (1 / Real.pi) * (2 / T) :=
    mul_le_mul_of_nonneg_left (le_trans ha2 hle2) (by positivity)
  calc (1 / Real.pi) * Real.arctan (1 / (2 * T)) + (1 / Real.pi) * Real.arctan (σ1 / T)
      ≤ (1 / Real.pi) * (1 / (2 * T)) + (1 / Real.pi) * (2 / T) := by linarith
    _ = (5 / 2) / (Real.pi * T) := by
        field_simp
        ring
    _ ≤ 0.8 / T := by
        rw [div_le_div_iff₀ (by positivity) hTpos]
        nlinarith [mul_pos (sub_pos.mpr hpi) hTpos]

/-- Proof step after equation (wwbw): the increments of the argument of a(sigma plus iT) to the N on the n plus 1 subintervals are each at most pi in absolute value; with N a positive natural number, the total increment divided by N satisfies the printed equality and the printed bound (n+1) pi over N. -/
def claim_8 : Prop :=
  ∀ (inc : ℕ → ℝ) (N n : ℕ), 0 < N →
    (∀ i ∈ Finset.range (n + 1), |inc i| ≤ Real.pi) →
    |(∑ i ∈ Finset.range (n + 1), inc i) / (N : ℝ)| =
        (1 / (N : ℝ)) * |∑ i ∈ Finset.range (n + 1), inc i| ∧
    |(∑ i ∈ Finset.range (n + 1), inc i) / (N : ℝ)| ≤ ((n : ℝ) + 1) * Real.pi / (N : ℝ)

theorem prove_claim_8 : claim_8 := by
  intro inc N n hN hinc
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : |∑ i ∈ Finset.range (n + 1), inc i| ≤ ((n : ℝ) + 1) * Real.pi := by
    calc |∑ i ∈ Finset.range (n + 1), inc i|
        ≤ ∑ i ∈ Finset.range (n + 1), |inc i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), Real.pi := Finset.sum_le_sum hinc
      _ = ((n : ℝ) + 1) * Real.pi := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos hNpos, one_div, inv_mul_eq_div]
  · rw [abs_div, abs_of_pos hNpos]
    exact (div_le_div_iff_of_pos_right hNpos).mpr hsum

/-- Proof step: the derivation of the bound (nbound) from Jensen equation (JF1) and the product bound (finalae). Here n is the printed number of right hand zeros, f is the function from (wwbw), the integral is J from (71), and the term log of the norm of f at 1 plus eta is the printed term. The hypotheses are the expanded form of (JF1) for the n plus m zeros in the circle, with R equal to r times (1/2 plus eta), and the expanded logarithmic form of (finalae); the floor count mf satisfies (mf : ℝ) at most NE over pi and m equals n minus 1 minus mf as real numbers. -/
def claim_9 : Prop :=
  ∀ (f : ℂ → ℂ) (n m mf cnt : ℕ) (u : Fin n → ℝ) (v : Fin m → ℝ) (r η NE : ℝ),
    1 < r → 0 < η → η ≤ 1 / 2 → 0 ≤ NE →
    cnt = n + m → (m : ℝ) = (n : ℝ) - 1 - (mf : ℝ) → (mf : ℝ) ≤ NE / Real.pi →
    ((cnt : ℝ) * Real.log (r * (1 / 2 + η)) -
        Real.log ((∏ i : Fin n, |1 + η - u i|) * (∏ j : Fin m, |1 + η - v j|)) =
      (∫ φ in (-(Real.pi / 2))..(3 * Real.pi / 2), Real.log ‖f (((1 + η : ℝ) : ℂ) + ((r * (1 / 2 + η) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖) / (2 * Real.pi) - Real.log ‖f ((1 + η : ℝ) : ℂ)‖) →
    (Real.log ((∏ i : Fin n, |1 + η - u i|) * (∏ j : Fin m, |1 + η - v j|)) ≤
      (cnt : ℝ) * Real.log (1 / 2 + η)) →
    (n : ℝ) ≤ (∫ φ in (-(Real.pi / 2))..(3 * Real.pi / 2), Real.log ‖f (((1 + η : ℝ) : ℂ) + ((r * (1 / 2 + η) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖) / (4 * Real.pi * Real.log r) -
      Real.log ‖f ((1 + η : ℝ) : ℂ)‖ / (2 * Real.log r) + 1 / 2 + NE / (2 * Real.pi)

theorem prove_claim_9 : claim_9 := by
  intro f n m mf cnt u v r η NE hr1 hη0 hη1 hNE0 hcnt hm hmf hJF hP
  set J : ℝ := (∫ φ in (-(Real.pi / 2))..(3 * Real.pi / 2), Real.log ‖f (((1 + η : ℝ) : ℂ) + ((r * (1 / 2 + η) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖) with hJdef
  set lF : ℝ := Real.log ‖f ((1 + η : ℝ) : ℂ)‖ with hlFdef
  have hr0 : (0 : ℝ) < r := by linarith
  have hs : (0 : ℝ) < 1 / 2 + η := by linarith
  have hlogr : (0 : ℝ) < Real.log r := Real.log_pos hr1
  have hlogR : Real.log (r * (1 / 2 + η)) = Real.log r + Real.log (1 / 2 + η) :=
    Real.log_mul hr0.ne' hs.ne'
  rw [hlogR] at hJF
  have hexp : (cnt : ℝ) * (Real.log r + Real.log (1 / 2 + η)) =
      (cnt : ℝ) * Real.log r + (cnt : ℝ) * Real.log (1 / 2 + η) := by ring
  rw [hexp] at hJF
  have hkey : (cnt : ℝ) * Real.log r ≤ J / (2 * Real.pi) - lF := by linarith
  have h2 : (0 : ℝ) < 2 * Real.log r := by linarith
  have heq : (J / (4 * Real.pi * Real.log r) - lF / (2 * Real.log r)) * (2 * Real.log r) =
      J / (2 * Real.pi) - lF := by
    field_simp
    ring
  have hx2 : (cnt : ℝ) / 2 = ((cnt : ℝ) * Real.log r) / (2 * Real.log r) := by
    field_simp
  have hdiv : (cnt : ℝ) / 2 ≤ J / (4 * Real.pi * Real.log r) - lF / (2 * Real.log r) := by
    rw [hx2, div_le_iff₀ h2, heq]
    exact hkey
  have hcntR : (cnt : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast hcnt
  have hn_eq : (n : ℝ) = ((cnt : ℝ) + (mf : ℝ) + 1) / 2 := by linarith
  have hNE : NE / (2 * Real.pi) = (NE / Real.pi) / 2 := by ring
  linarith

/-- Proof step: the product bound (finalae) derived from the reflection inequalities. The factors indexed from 1 to m are paired, each pair is at most (1/2 plus eta) squared by the quadratic estimate, and each unpaired factor is at most 1/2 plus eta; the total exponent is n plus m, which equals 2n-1-floor(NE over pi) in the situation of Lemma 2. -/
def claim_10 : Prop :=
  ∀ (u v : ℕ → ℝ) (n m : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 2 → m ≤ n →
    (∀ i ∈ Finset.range n, 1 / 2 ≤ u i) →
    (∀ i ∈ Finset.range n, u i ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + η)) →
    (∀ i ∈ Finset.range m, v i ≤ 1 / 2) →
    (∀ i ∈ Finset.range m, 1 - v i ≤ u i) →
    (∏ i ∈ Finset.range n, |1 + η - u i|) * (∏ i ∈ Finset.range m, |1 + η - v i|) ≤
      (1 / 2 + η) ^ (n + m)

theorem prove_claim_10 : claim_10 := by
  intro u v n m η hη0 hη1 hmn hu1 hu2 hv1 hrefl
  have hs0 : (0 : ℝ) < 1 / 2 + η := by linarith
  have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2le2 : Real.sqrt 2 ≤ 2 := by
    have h1 : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hpair : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + η) →
      |1 + η - x| * (η + x) ≤ (1 / 2 + η) ^ 2 := by
    intro x hx1 hx2
    by_cases hx : x ≤ 1 + η
    · have habs : |1 + η - x| = 1 + η - x := abs_of_nonneg (by linarith)
      rw [habs]
      have hident : (1 + η - x) * (η + x) = (1 / 2 + η) ^ 2 - (x - 1 / 2) ^ 2 := by ring
      rw [hident]
      nlinarith [sq_nonneg (x - 1 / 2)]
    · push_neg at hx
      have habs : |1 + η - x| = x - (1 + η) := by
        rw [abs_of_neg (by linarith : (1 + η - x) < 0)]
        ring
      have hfact : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by linarith
      have e1 : (1 / 2 + Real.sqrt 2 * (1 / 2 + η)) - 1 - η =
          (1 / 2 + η) * (Real.sqrt 2 - 1) := by ring
      have e2 : (1 / 2 + Real.sqrt 2 * (1 / 2 + η)) + η =
          (1 / 2 + η) * (Real.sqrt 2 + 1) := by ring
      have hσeq : ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) - 1 - η) *
            ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) + η) = (1 / 2 + η) ^ 2 := by
        rw [e1, e2]
        calc ((1 / 2 + η) * (Real.sqrt 2 - 1)) * ((1 / 2 + η) * (Real.sqrt 2 + 1))
            = (1 / 2 + η) ^ 2 * ((Real.sqrt 2 - 1) * (Real.sqrt 2 + 1)) := by ring
          _ = (1 / 2 + η) ^ 2 := by rw [hfact]; ring
      have hmono : (x - 1 - η) * (x + η) ≤
          ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) - 1 - η) *
            ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) + η) := by
        have hdiff : ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) - 1 - η) *
              ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) + η) - (x - 1 - η) * (x + η) =
            ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) - x) *
              ((1 / 2 + Real.sqrt 2 * (1 / 2 + η)) + x - 1) := by ring
        have h1 : (0 : ℝ) ≤ (1 / 2 + Real.sqrt 2 * (1 / 2 + η)) - x := by linarith
        have h2 : (0 : ℝ) ≤ (1 / 2 + Real.sqrt 2 * (1 / 2 + η)) + x - 1 := by
          have hnn : (0 : ℝ) ≤ Real.sqrt 2 * (1 / 2 + η) :=
            mul_nonneg (Real.sqrt_nonneg 2) hs0.le
          linarith
        linarith [mul_nonneg h1 h2]
      rw [habs]
      linarith [hmono, hσeq]
  have hunpair : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 1 / 2 + Real.sqrt 2 * (1 / 2 + η) →
      |1 + η - x| ≤ 1 / 2 + η := by
    intro x hx1 hx2
    rw [abs_le]
    constructor
    · have hle : Real.sqrt 2 * (1 / 2 + η) ≤ 2 * (1 / 2 + η) :=
        mul_le_mul_of_nonneg_right hsqrt2le2 hs0.le
      linarith
    · linarith
  have hsplit : (∏ i ∈ Finset.range n, |1 + η - u i|) =
      (∏ i ∈ Finset.range m, |1 + η - u i|) * (∏ i ∈ Finset.Ico m n, |1 + η - u i|) := by
    have h := Finset.prod_Ico_consecutive (fun i => |1 + η - u i|) (Nat.zero_le m) hmn
    simp only [Finset.range_eq_Ico]
    exact h.symm
  have hmem : ∀ i ∈ Finset.range m, i ∈ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn)
  have hpairprod : (∏ i ∈ Finset.range m, |1 + η - u i|) *
        (∏ i ∈ Finset.range m, |1 + η - v i|) ≤ ((1 / 2 + η) ^ 2) ^ m := by
    rw [← Finset.prod_mul_distrib]
    calc (∏ i ∈ Finset.range m, (|1 + η - u i| * |1 + η - v i|))
        ≤ ∏ _i ∈ Finset.range m, (1 / 2 + η) ^ 2 := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
          · intro i hi
            have hvle : |1 + η - v i| ≤ η + u i := by
              have hvi := hv1 i hi
              have hre := hrefl i hi
              rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + η - v i)]
              linarith
            exact le_trans (mul_le_mul_of_nonneg_left hvle (abs_nonneg _))
              (hpair (u i) (hu1 i (hmem i hi)) (hu2 i (hmem i hi)))
      _ = ((1 / 2 + η) ^ 2) ^ m := by simp [Finset.prod_const, Finset.card_range]
  have hunpairprod : (∏ i ∈ Finset.Ico m n, |1 + η - u i|) ≤ (1 / 2 + η) ^ (n - m) := by
    calc (∏ i ∈ Finset.Ico m n, |1 + η - u i|)
        ≤ ∏ _i ∈ Finset.Ico m n, (1 / 2 + η) := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact abs_nonneg _
          · intro i hi
            have hi2 : i ∈ Finset.range n := by
              simp only [Finset.mem_Ico] at hi
              exact Finset.mem_range.mpr hi.2
            exact hunpair (u i) (hu1 i hi2) (hu2 i hi2)
      _ = (1 / 2 + η) ^ (n - m) := by simp [Finset.prod_const, Nat.card_Ico]
  have hnonneg1 : (0 : ℝ) ≤ (∏ i ∈ Finset.Ico m n, |1 + η - u i|) :=
    Finset.prod_nonneg (fun i _ => abs_nonneg _)
  calc (∏ i ∈ Finset.range n, |1 + η - u i|) * (∏ i ∈ Finset.range m, |1 + η - v i|)
      = ((∏ i ∈ Finset.range m, |1 + η - u i|) *
          (∏ i ∈ Finset.range m, |1 + η - v i|)) *
          (∏ i ∈ Finset.Ico m n, |1 + η - u i|) := by rw [hsplit]; ring
    _ ≤ ((1 / 2 + η) ^ 2) ^ m * (1 / 2 + η) ^ (n - m) :=
        mul_le_mul hpairprod hunpairprod hnonneg1 (by positivity)
    _ = (1 / 2 + η) ^ (n + m) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega

/-- Proof step, the identity used before equation (schle2): the squared norm of the complex logarithm is the squared real logarithm of the modulus plus the squared argument. -/
def claim_11 : Prop :=
  ∀ z : ℂ, z ≠ 0 → ‖Complex.log z‖ ^ 2 = (Real.log ‖z‖) ^ 2 + (Complex.arg z) ^ 2

theorem prove_claim_11 : claim_11 := by
  intro z _
  have h3 : ‖Complex.log z‖ ^ 2 = (Complex.log z).re ^ 2 + (Complex.log z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h3, Complex.log_re, Complex.log_im]

/-- Proof step, equation (schle): for Q0 at most 1000 and T0 at least ten to the sixth with T at least T0, when the squared modulus of Q0 plus s lies between T squared and (T plus 2) squared plus 1002 squared, the log modulus differs from log T by at most 6 over T0, and hence by at most one hundred thousand inverse, which is the printed second part of (schle). -/
def claim_12 : Prop :=
  ∀ (Q0 : ℝ) (s : ℂ) (T T0 : ℝ), Q0 ≤ 1000 → 1000000 ≤ T0 → T0 ≤ T →
    T ^ 2 ≤ ‖(Q0 : ℂ) + s‖ ^ 2 → ‖(Q0 : ℂ) + s‖ ^ 2 ≤ (T + 2) ^ 2 + 1002 ^ 2 →
    |Real.log ‖(Q0 : ℂ) + s‖ - Real.log T| ≤ 6 / T0 ∧
      |Real.log ‖(Q0 : ℂ) + s‖ - Real.log T| ≤ 1 / 100000

theorem prove_claim_12 : claim_12 := by
  intro Q0 s T T0 hQ0 hT0ge hT0T hsq1 hsq2
  set u : ℝ := ‖(Q0 : ℂ) + s‖ with hu_def
  have hT0pos : 0 < T0 := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le hT0pos hT0T
  have hu0 : (0 : ℝ) ≤ u := by
    rw [hu_def]
    exact norm_nonneg _
  have hu : 0 < u := by
    by_contra hle
    push_neg at hle
    have hu00 : u = 0 := le_antisymm hle hu0
    rw [hu00] at hsq1
    simp at hsq1
    linarith [pow_pos hTpos 2]
  have hTu : T ≤ u := by
    by_contra hlt
    push_neg at hlt
    have hlt2 : u ^ 2 < T ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show (0 : ℝ) < T + u by linarith)]
    linarith
  have hdiff1 : (u - T) * (u + T) ≤ 4 * T + 1002 ^ 2 + 4 := by nlinarith
  have hdiff2 : u - T ≤ (4 * T + 1002 ^ 2 + 4) / (2 * T) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * T)]
    have hle : (u - T) * (2 * T) ≤ (u - T) * (u + T) :=
      mul_le_mul_of_nonneg_left (by linarith : 2 * T ≤ u + T) (sub_nonneg.mpr hTu)
    linarith
  have hlogeq : Real.log u - Real.log T = Real.log (u / T) :=
    (Real.log_div hu.ne' hTpos.ne').symm
  have hlogle : Real.log (u / T) ≤ (4 * T + 1002 ^ 2 + 4) / (2 * T ^ 2) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hTpos)
    have h2 : u / T - 1 = (u - T) / T := by field_simp
    have h4 : (u - T) * T ≤ (4 * T + 1002 ^ 2 + 4) / 2 := by
      have h := mul_le_mul_of_nonneg_right hdiff2 hTpos.le
      have heq : ((4 * T + 1002 ^ 2 + 4) / (2 * T)) * T = (4 * T + 1002 ^ 2 + 4) / 2 := by
        field_simp
      rwa [heq] at h
    have h3 : (u - T) / T ≤ (4 * T + 1002 ^ 2 + 4) / (2 * T ^ 2) := by
      rw [div_le_div_iff₀ hTpos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 2 * T by linarith)]
    rw [h2] at h1
    exact le_trans h1 h3
  have hfinal : (4 * T + 1002 ^ 2 + 4) / (2 * T ^ 2) ≤ 6 / T0 := by
    rw [div_le_div_iff₀ (by positivity) hT0pos]
    have hA : (4 * T + 1002 ^ 2 + 4) * T0 ≤ (4 * T + 1002 ^ 2 + 4) * T :=
      mul_le_mul_of_nonneg_left hT0T (by positivity)
    have hB : (1002 : ℝ) ^ 2 + 4 ≤ 8 * T := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hB hTpos.le]
  have hnn : 0 ≤ Real.log u - Real.log T := by
    rw [hlogeq]
    apply Real.log_nonneg
    rw [le_div_iff₀ hTpos]
    linarith
  have hfirst : |Real.log u - Real.log T| ≤ 6 / T0 := by
    rw [abs_of_nonneg hnn, hlogeq]
    exact le_trans hlogle hfinal
  have h6 : (6 : ℝ) / T0 ≤ 1 / 100000 := by
    rw [div_le_iff₀ hT0pos]
    linarith
  exact ⟨hfirst, le_trans hfirst h6⟩

/-- Proof step: the bound (Odl) for T up to 6.8 times ten to the sixth implies the Theorem 1 bound in that range, since the right hand side is at least 2.450 there. -/
def claim_13 : Prop :=
  ∀ (S : ℝ → ℝ) (T : ℝ), Real.exp 1 ≤ T → T ≤ 6.8 * 10 ^ 6 →
    (∀ U : ℝ, 0 ≤ U → U ≤ 6.8 * 10 ^ 6 → |S U| ≤ 2) →
    |S T| ≤ 0.111 * Real.log T + 0.275 * Real.log (Real.log T) + 2.450

theorem prove_claim_13 : claim_13 := by
  intro S T hTe hTle hOdl
  have hlog1 : 1 ≤ Real.log T := by
    have h := (Real.log_le_log_iff (Real.exp_pos 1) (lt_of_lt_of_le (Real.exp_pos 1) hTe)).mpr hTe
    rwa [Real.log_exp] at h
  have hloglog : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog1
  have hS := hOdl T (le_trans (Real.exp_pos 1).le hTe) hTle
  have e1 : (0 : ℝ) ≤ 0.111 * Real.log T := mul_nonneg (by norm_num) (by linarith)
  have e2 : (0 : ℝ) ≤ 0.275 * Real.log (Real.log T) := mul_nonneg (by norm_num) hloglog
  linarith

/-- Proof step: assembling the bound for the zeta value at it from the functional equation and the estimate (Gestimate) at sigma equal to 0 together with the quoted estimate (Best), for t at least 50. -/
def claim_14 : Prop :=
  ∀ t : ℝ, 50 ≤ t →
    ‖riemannZeta ((t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (‖(1 : ℂ) + (t : ℂ) * Complex.I‖ / (2 * Real.pi)) *
        ‖riemannZeta (1 + (t : ℂ) * Complex.I)‖ →
    ‖riemannZeta (1 + (t : ℂ) * Complex.I)‖ ≤ Real.log t →
    ‖riemannZeta ((t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (‖(1 : ℂ) + (t : ℂ) * Complex.I‖ / (2 * Real.pi)) * Real.log t

theorem prove_claim_14 : claim_14 := by
  intro t ht50 hfun hbest
  exact le_trans hfun (mul_le_mul_of_nonneg_left hbest (Real.sqrt_nonneg _))

/-- Proof step: the ordering of the three angles phi_1, phi_2, phi_3 from their printed arcsin definitions, under r greater than 1 and 1 plus eta at most r times (1/2 plus eta). -/
def claim_15 : Prop :=
  ∀ (η r : ℝ), 0 < η → η ≤ 1 / 2 → 1 < r → 1 + η ≤ r * (1 / 2 + η) →
    0 ≤ Real.arcsin (η / (r * (1 / 2 + η))) ∧
    Real.arcsin (η / (r * (1 / 2 + η))) ≤ Real.arcsin (1 / r) ∧
    Real.arcsin (1 / r) ≤ Real.arcsin ((1 + η) / (r * (1 / 2 + η))) ∧
    Real.arcsin ((1 + η) / (r * (1 / 2 + η))) ≤ Real.pi / 2

theorem prove_claim_15 : claim_15 := by
  intro η r hη0 hη1 hr1 hrη
  have hs : (0 : ℝ) < 1 / 2 + η := by linarith
  have hr0 : 0 < r := by linarith
  have ha1nn : (0 : ℝ) ≤ η / (r * (1 / 2 + η)) :=
    div_nonneg hη0.le (mul_nonneg hr0.le hs.le)
  have ha1le : η / (r * (1 / 2 + η)) ≤ 1 / r := by
    rw [div_le_div_iff₀ (mul_pos hr0 hs) hr0]
    nlinarith [mul_le_mul_of_nonneg_left (show η ≤ 1 / 2 + η by linarith) hr0.le]
  have h1rle : 1 / r ≤ (1 + η) / (r * (1 / 2 + η)) := by
    rw [div_le_div_iff₀ hr0 (mul_pos hr0 hs)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 / 2 + η) ≤ 1 + η by linarith) hr0.le]
  have ha3le1 : (1 + η) / (r * (1 / 2 + η)) ≤ 1 := by
    rw [div_le_one (mul_pos hr0 hs)]
    exact hrη
  refine ⟨?_, Real.arcsin_le_arcsin ha1le, Real.arcsin_le_arcsin h1rle, ?_⟩
  · have h := Real.arcsin_le_arcsin ha1nn
    simpa using h
  · have h := Real.arcsin_le_arcsin ha3le1
    simpa using h

/-- Proof step, equation (schle2): from (schle) and the argument bound pi over 2, with log T at least 13.8 as in the printed context T0 at least ten to the sixth, the complex logarithm modulus is at most 1.007 log T and its logarithm is at most log log T plus 0.007. -/
def claim_16 : Prop :=
  ∀ (z : ℂ) (T T0 : ℝ), z ≠ 0 → 1000000 ≤ T0 → T0 ≤ T →
    |Real.log ‖z‖ - Real.log T| ≤ 6 / T0 →
    |Complex.arg z| ≤ Real.pi / 2 →
    13.8 ≤ Real.log T →
    ‖Complex.log z‖ ≤ 1.007 * Real.log T ∧
      Real.log ‖Complex.log z‖ ≤ Real.log (Real.log T) + 0.007

theorem prove_claim_16 : claim_16 := by
  intro z T T0 hz hT0ge hT0T hschle harg hlogT
  have hT0pos : 0 < T0 := by linarith
  have hδ : 6 / T0 ≤ 6 / 1000000 := by
    rw [div_le_div_iff₀ hT0pos (by norm_num)]
    linarith
  have hδnn : (0 : ℝ) ≤ 6 / T0 := by positivity
  have hLnn : (0 : ℝ) ≤ Real.log T := by linarith
  have habs := abs_le.mp hschle
  have hlogupos : 0 < Real.log ‖z‖ := by linarith
  have hlogu_le : Real.log ‖z‖ ≤ Real.log T + 6 / T0 := by linarith
  have hident : ‖Complex.log z‖ ^ 2 =
      (Real.log ‖z‖) ^ 2 + (Complex.arg z) ^ 2 := by
    have h3 : ‖Complex.log z‖ ^ 2 = (Complex.log z).re ^ 2 + (Complex.log z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h3, Complex.log_re, Complex.log_im]
  have harg2 : (Complex.arg z) ^ 2 ≤ 1.58 ^ 2 := by
    rw [← sq_abs (Complex.arg z)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact le_trans harg (by linarith [Real.pi_lt_d2])
  have hsq : ‖Complex.log z‖ ^ 2 ≤ (1.007 * Real.log T) ^ 2 := by
    rw [hident]
    have e1 : 13.8 * Real.log T ≤ (Real.log T) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlogT) hLnn]
    have e2 : (6 / T0) * Real.log T ≤ (6 / 1000000) * Real.log T :=
      mul_le_mul_of_nonneg_right hδ hLnn
    have e3 : (6 / T0) ^ 2 ≤ (6 / 1000000) * Real.log T := by
      have g2 : (6 / T0) * (6 / T0) ≤ (6 / 1000000) * (6 / T0) :=
        mul_le_mul_of_nonneg_right hδ hδnn
      have g3 : (6 / 1000000) * (6 / T0) ≤ (6 / 1000000) * Real.log T := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
      nlinarith
    have e4 : (0.014049 : ℝ) * (13.8 * Real.log T) ≤ 0.014049 * (Real.log T) ^ 2 :=
      mul_le_mul_of_nonneg_left e1 (by norm_num)
    have e5 : (1.58 : ℝ) ^ 2 ≤
        0.014049 * (13.8 * Real.log T) - 2 * ((6 / 1000000) * Real.log T) -
          (6 / 1000000) * Real.log T := by
      nlinarith [mul_le_mul_of_nonneg_right hlogT (show (0 : ℝ) ≤ 0.1938522 by norm_num)]
    have hmain : (Real.log ‖z‖) ^ 2 + (Complex.arg z) ^ 2 ≤
        (Real.log T + 6 / T0) ^ 2 + 1.58 ^ 2 := by
      exact add_le_add (pow_le_pow_left₀ hlogupos.le hlogu_le 2) harg2
    have htarget : (Real.log T + 6 / T0) ^ 2 + 1.58 ^ 2 ≤ (1.007 * Real.log T) ^ 2 := by
      nlinarith [e2, e3, e4, e5]
    exact le_trans hmain htarget
  have hpart1 : ‖Complex.log z‖ ≤ 1.007 * Real.log T := by
    have h := abs_le_of_sq_le_sq hsq (by positivity)
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hpos : 0 < ‖Complex.log z‖ := by
    have hge : (Real.log ‖z‖) ^ 2 ≤ ‖Complex.log z‖ ^ 2 := by
      rw [hident]
      nlinarith [sq_nonneg (Complex.arg z)]
    have h := abs_le_of_sq_le_sq hge (norm_nonneg _)
    rw [abs_of_pos hlogupos] at h
    linarith
  refine ⟨hpart1, ?_⟩
  have hlogle : Real.log ‖Complex.log z‖ ≤ Real.log (1.007 * Real.log T) :=
    Real.log_le_log hpos hpart1
  have hlog1007 : Real.log (1.007 : ℝ) ≤ 0.007 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.007 by norm_num)
    linarith
  have hLpos : (0 : ℝ) < Real.log T := by linarith
  rw [Real.log_mul (by norm_num) hLpos.ne'] at hlogle
  linarith

/-- Lemma 1 (intended) (Jensen formula): for f holomorphic on the closed disc of radius R around a, with f(a) nonzero, and with z_1 to z_n listing the zeros inside the closed disc counted with multiplicity (the divisor condition), log(R^n over the product of the radii) equals the circle average of log of the absolute value of f minus log of the absolute value of f(a). This records the intended modulus form separately from claim_3, which follows the printed form without absolute value bars in the integrand. -/
def claim_17 : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (n : ℕ) (z : Fin n → ℂ),
    0 < R →
    AnalyticOnNhd ℂ f (Metric.closedBall a R) →
    f a ≠ 0 →
    (∀ k : Fin n, z k ∈ Metric.closedBall a R) →
    (∀ k : Fin n, f (z k) = 0) →
    (∀ u : ℂ, MeromorphicOn.divisor f (Metric.closedBall a R) u =
      ((Finset.univ.filter (fun k => z k = u)).card : ℤ)) →
    Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖f (a + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖) / (2 * Real.pi) -
        Real.log ‖f a‖

theorem prove_claim_17 : claim_17 := by
  intro f a R n z hR hf hfne hzball hzroot hmult
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall a |R|) := by
    rwa [abs_of_pos hR]
  have hJ := AnalyticOnNhd.circleAverage_log_norm hf' hfne
  rw [abs_of_pos hR] at hJ
  have hcirc : Real.circleAverage (fun w => Real.log ‖f w‖) a R =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖f (a + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖) / (2 * Real.pi) := by
    have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖f (circleMap a R θ)‖) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖f (a + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ := by
      apply intervalIntegral.integral_congr
      intro θ _
      change Real.log ‖f (circleMap a R θ)‖ =
        Real.log ‖f (a + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      rw [show circleMap a R θ = a + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl]
    rw [Real.circleAverage_def, smul_eq_mul, hint, div_eq_inv_mul, mul_comm]
  have hne : ∀ k : Fin n, ‖a - z k‖ ≠ 0 := by
    intro k
    have hka : z k ≠ a := by
      intro h
      apply hfne
      rw [← h]
      exact hzroot k
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hka))
  have hsum : (∑ᶠ u : ℂ, ((MeromorphicOn.divisor f (Metric.closedBall a R) u : ℝ) *
        Real.log (R * ‖a - u‖⁻¹))) =
      ∑ k : Fin n, Real.log (R * ‖a - z k‖⁻¹) := by
    have hsupp : Function.support (fun u : ℂ =>
        ((MeromorphicOn.divisor f (Metric.closedBall a R) u : ℝ) *
          Real.log (R * ‖a - u‖⁻¹))) ⊆ Finset.image z Finset.univ := by
      intro u hu
      simp only [Function.mem_support, ne_eq] at hu
      have hdiv0 : MeromorphicOn.divisor f (Metric.closedBall a R) u ≠ 0 := by
        intro h0
        apply hu
        simp [h0]
      rw [hmult u] at hdiv0
      have hpos : 0 < (Finset.univ.filter (fun k => z k = u)).card :=
        Nat.pos_of_ne_zero (fun h => hdiv0 (by exact_mod_cast h))
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hterm : ∀ u ∈ Finset.image z Finset.univ,
        ((MeromorphicOn.divisor f (Metric.closedBall a R) u : ℝ) *
          Real.log (R * ‖a - u‖⁻¹)) =
        ((Finset.univ.filter (fun k => z k = u)).card : ℝ) * Real.log (R * ‖a - u‖⁻¹) := by
      intro u _
      rw [hmult u]
      norm_cast
    rw [Finset.sum_congr rfl hterm]
    have hfiber : (∑ k : Fin n, Real.log (R * ‖a - z k‖⁻¹)) =
        ∑ u ∈ Finset.image z Finset.univ,
          ((Finset.univ.filter (fun k => z k = u)).card : ℝ) * Real.log (R * ‖a - u‖⁻¹) := by
      calc (∑ k : Fin n, Real.log (R * ‖a - z k‖⁻¹))
          = ∑ u ∈ Finset.image z Finset.univ,
              ∑ k ∈ Finset.univ.filter (fun k => z k = u), Real.log (R * ‖a - z k‖⁻¹) := by
            rw [Finset.sum_fiberwise_of_maps_to (t := Finset.image z Finset.univ) (g := z)
              (fun k _ => Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)]
        _ = ∑ u ∈ Finset.image z Finset.univ,
              ((Finset.univ.filter (fun k => z k = u)).card : ℝ) *
                Real.log (R * ‖a - u‖⁻¹) := by
            apply Finset.sum_congr rfl
            intro u _
            calc (∑ k ∈ Finset.univ.filter (fun k => z k = u), Real.log (R * ‖a - z k‖⁻¹))
                = ∑ _k ∈ Finset.univ.filter (fun k => z k = u), Real.log (R * ‖a - u‖⁻¹) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [(Finset.mem_filter.mp hk).2]
              _ = ((Finset.univ.filter (fun k => z k = u)).card : ℝ) *
                    Real.log (R * ‖a - u‖⁻¹) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
    exact hfiber.symm
  have hlogprod : (∑ k : Fin n, Real.log (R * ‖a - z k‖⁻¹)) =
      Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) := by
    have hnormeq : ∀ k : Fin n, ‖z k - a‖ = ‖a - z k‖ := fun k => norm_sub_rev _ _
    calc (∑ k : Fin n, Real.log (R * ‖a - z k‖⁻¹))
        = ∑ k : Fin n, (Real.log R - Real.log ‖a - z k‖) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Real.log_mul hR.ne' (inv_ne_zero (hne k)), Real.log_inv]
          ring
      _ = (n : ℝ) * Real.log R - ∑ k : Fin n, Real.log ‖a - z k‖ := by
          rw [Finset.sum_sub_distrib]
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) := by
          have hprod : (∏ k : Fin n, ‖z k - a‖) = ∏ k : Fin n, ‖a - z k‖ :=
            Finset.prod_congr rfl (fun k _ => hnormeq k)
          rw [hprod, Real.log_div (pow_ne_zero n hR.ne')
            (Finset.prod_ne_zero_iff.mpr (fun k _ => hne k)), Real.log_pow,
            Real.log_prod (fun k _ => hne k)]
  rw [hcirc, hsum, hlogprod] at hJ
  linarith

end Audit.A2905
