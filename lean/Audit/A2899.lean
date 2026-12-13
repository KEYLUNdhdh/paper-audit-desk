import Mathlib

set_option autoImplicit false

namespace Audit.A2899

open scoped BigOperators
open Classical

/-!
Formalisation of Tao (2015), arXiv:1509.05422v4:
The logarithmically averaged Chowla and Elliott conjectures for two-point correlations.
-/

-- ============================================================================
-- Shared Definitions
-- ============================================================================

/-- The discrete interval {n in N : 1 <= n and x/omega < n <= x}. -/
noncomputable def logInterval (x ω : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n => x / ω < (n : ℝ) ∧ (n : ℝ) ≤ x)

/-- Normalization sum sum_{x/omega < n <= x} 1/n. -/
noncomputable def logWeight (x ω : ℝ) : ℝ :=
  ∑ n ∈ logInterval x ω, (1 : ℝ) / (n : ℝ)

/-- Logarithmic probability P(P(n)) on logInterval x omega. -/
noncomputable def logProb (x ω : ℝ) (P : ℕ → Prop) : ℝ :=
  (∑ n ∈ (logInterval x ω).filter (fun n => P n), (1 : ℝ) / (n : ℝ)) / logWeight x ω

/-- Logarithmic expectation E[f(n)] on logInterval x omega. -/
noncomputable def logExpect (x ω : ℝ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ logInterval x ω, (((1 : ℝ) / (n : ℝ)) : ℂ) * f n) / (logWeight x ω : ℂ)

/-- The set P_H of primes p with (eps^2 / 2) * H <= p <= eps^2 * H. -/
noncomputable def primesInterval (ε : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊ε ^ 2 * (H : ℝ)⌋₊).filter
    (fun p => p.Prime ∧ ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * (H : ℝ))

/-- Product P_H of primes in primesInterval eps H. -/
noncomputable def primeProd (ε : ℝ) (H : ℕ) : ℕ :=
  ∏ p ∈ primesInterval ε H, p

theorem primeProd_pos (ε : ℝ) (H : ℕ) : 0 < primeProd ε H := by
  unfold primeProd
  exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)

instance instNeZeroPrimeProd (ε : ℝ) (H : ℕ) : NeZero (primeProd ε H) :=
  ⟨(primeProd_pos ε H).ne'⟩

/-- w is a nearest point to z in the Gaussian integer lattice eps^2 * Z[i]. -/
def IsNearestLattice (ε : ℝ) (z w : ℂ) : Prop :=
  ∃ u v : ℤ,
    w = ((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) ∧
    ∀ u' v' : ℤ,
      ‖z - w‖ ≤ ‖z - ((ε ^ 2 : ℝ) : ℂ) * ((u' : ℂ) + (v' : ℂ) * Complex.I)‖

/-- The discretized random vector X_H(n) = (g_{i, eps^2}(a*n + j))_{i=1,2; j=1..H}. -/
def XVec (a H : ℕ) (g_round : Fin 2 → ℕ → ℂ) (n : ℕ) : Fin 2 × Fin H → ℂ :=
  fun ij => g_round ij.1 (a * n + (ij.2.val + 1))

/-- The modular random variable Y_H(n) = (n mod P_H) in Z / P_H Z. -/
noncomputable def YMod (ε : ℝ) (H : ℕ) (n : ℕ) : ZMod (primeProd ε H) :=
  (n : ZMod (primeProd ε H))

/-- Shannon entropy H(X) of a discrete random variable on logInterval x omega. -/
noncomputable def logEntropy {α : Type*} (x ω : ℝ) (X : ℕ → α) : ℝ :=
  ∑ u ∈ (logInterval x ω).image X,
    logProb x ω (fun n => X n = u) * Real.log (1 / logProb x ω (fun n => X n = u))

/-- Conditional probability P(E | F) = P(E and F) / P(F). -/
noncomputable def logCondProb (x ω : ℝ) (E F : ℕ → Prop) : ℝ :=
  logProb x ω (fun n => E n ∧ F n) / logProb x ω F

/-- Conditional entropy H(X | Y = y). -/
noncomputable def logCondEntropyAt {α β : Type*} (x ω : ℝ) (X : ℕ → α) (Y : ℕ → β) (y : β) : ℝ :=
  ∑ u ∈ ((logInterval x ω).filter (fun n => Y n = y)).image X,
    logCondProb x ω (fun n => X n = u) (fun n => Y n = y) *
      Real.log (1 / logCondProb x ω (fun n => X n = u) (fun n => Y n = y))

/-- Mutual information I(X, Y) = H(X) + H(Y) - H(X, Y). -/
noncomputable def logMutualInfo {α β : Type*} (x ω : ℝ) (X : ℕ → α) (Y : ℕ → β) : ℝ :=
  logEntropy x ω X + logEntropy x ω Y - logEntropy x ω (fun n => (X n, Y n))

/-- Safe 1-based lookup into x : Fin 2 x Fin H -> C at integer index k. -/
def lookupX {H : ℕ} (x : Fin 2 × Fin H → ℂ) (i : Fin 2) (k : ℤ) : ℂ :=
  if hk : 1 ≤ k ∧ k ≤ (H : ℤ) then
    x (i, ⟨(k - 1).toNat, by omega⟩)
  else 0

/-- The bilinear graph sum F(x, y) from (2.11). -/
noncomputable def F_sum (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (c : ℕ → ℂ)
    (x : Fin 2 × Fin H → ℂ) (y : ZMod (primeProd ε H)) : ℂ :=
  ∑ p ∈ primesInterval ε H, c p *
    ∑ j ∈ Finset.Icc 1 H,
      if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
         ((a : ℤ) * (y.val : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
      then lookupX x 0 (j : ℤ) * lookupX x 1 ((j : ℤ) + (p : ℤ) * h)
      else 0

/-- Additive character e(alpha) = exp(2 * pi * i * alpha). -/
noncomputable def eChar (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))

/-- Prime exponential sum S_H(alpha) from (3.11). -/
noncomputable def S_H (ε : ℝ) (H : ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) * eChar (α * (p : ℝ))

/-- Large spectrum set Xi_H in {0, ..., H - 1} = Z / H Z. -/
noncomputable def Xi_H (a : ℕ) (b h : ℤ) (ε : ℝ) (H : ℕ) (c : ℕ → ℂ) : Finset ℕ :=
  (Finset.range H).filter (fun ξ =>
    ∃ η ∈ Finset.range a,
      ε ^ 2 / Real.log (H : ℝ) ≤
        ‖S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) -
          ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖)

/-- Completely multiplicative arithmetic function on N = {1, 2, ...}. -/
def IsCompletelyMultiplicative (g : ℕ → ℂ) : Prop :=
  g 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n

-- ============================================================================
-- Claims
-- ============================================================================

/-- Lemma 2.5 (Approximate affine invariance). -/
def claim_1 : Prop :=
  ∀ H_plus : ℕ, 1 ≤ H_plus → ∀ C : ℝ, 0 ≤ C → ∀ δ : ℝ, 0 < δ →
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
        ∀ q : ℕ, 1 ≤ q → q ≤ H_plus →
          ∀ r : ℤ, |r| ≤ (H_plus : ℤ) →
            (∀ P : ℤ → Prop,
              |logProb x ω (fun n => P (n : ℤ) ∧ ((n : ℤ) ≡ r [ZMOD (q : ℤ)])) -
                (1 / (q : ℝ)) * logProb x ω (fun n => P ((q : ℤ) * (n : ℤ) + r))| ≤ δ) ∧
            (∀ X : ℤ → ℂ, (∀ m : ℤ, ‖X m‖ ≤ C) →
              ‖logExpect x ω (fun n => if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then X (n : ℤ) else 0) -
                (1 / (q : ℂ)) * logExpect x ω (fun n => X ((q : ℤ) * (n : ℤ) + r))‖ ≤ δ)

/-- Lemma 3.2 (Entropy decrement argument). -/
def claim_2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ H_minus₀ : ℕ, ∀ H_minus : ℕ, H_minus₀ ≤ H_minus →
      ∃ H_plus₀ : ℕ, ∀ H_plus : ℕ, H_plus₀ ≤ H_plus →
        ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
          ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
            ∀ g g_round : Fin 2 → ℕ → ℂ,
              (∀ i n, 1 ≤ n → ‖g i n‖ = 1) →
              (∀ i n, 1 ≤ n → IsNearestLattice ε (g i n) (g_round i n)) →
              ∃ H : ℕ, H_minus ≤ H ∧ H ≤ H_plus ∧ a ∣ H ∧
                logMutualInfo x ω (XVec a H g_round) (YMod ε H) ≤
                  (H : ℝ) / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))))

/-- Lemma 3.3 (Weak uniform distribution). -/
def claim_3 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
    ∀ η : ℕ → ℝ, (∀ k, 0 ≤ η k) → Filter.Tendsto η Filter.atTop (nhds 0) →
      ∀ δ : ℝ, 0 < δ →
        ∃ H_minus₀ : ℕ, ∀ H_minus : ℕ, H_minus₀ ≤ H_minus →
          ∀ H_plus : ℕ, H_minus ≤ H_plus →
            ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
              ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
                ∀ H : ℕ, H_minus ≤ H → H ≤ H_plus →
                  ∀ g g_round : Fin 2 → ℕ → ℂ,
                    (∀ i n, 1 ≤ n → ‖g i n‖ = 1) →
                    (∀ i n, 1 ≤ n → IsNearestLattice ε (g i n) (g_round i n)) →
                    ∀ u : Fin 2 × Fin H → ℂ,
                      0 < logProb x ω (fun n => XVec a H g_round n = u) →
                      logEntropy x ω (YMod ε H) -
                        logCondEntropyAt x ω (YMod ε H) (XVec a H g_round) u ≤
                          η H_minus * ((H : ℝ) / Real.log (H : ℝ)) →
                      ∀ E : Finset (ZMod (primeProd ε H)),
                        (E.card : ℝ) ≤
                          Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) *
                            (primeProd ε H : ℝ) →
                        logCondProb x ω (fun n => YMod ε H n ∈ E)
                          (fun n => XVec a H g_round n = u) ≤ δ

/-- Lemma 3.5 (Hoeffding inequality). -/
def claim_4 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ b h : ℤ, h ≠ 0 →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ = 1) →
          ∀ g g_round : Fin 2 → ℕ → ℂ,
            (∀ i m, 1 ≤ m → ‖g i m‖ = 1) →
            (∀ i m, 1 ≤ m → IsNearestLattice ε (g i m) (g_round i m)) →
            ∀ n₀ : ℕ, 1 ≤ n₀ →
              let x := XVec a H g_round n₀
              let avg : ℂ := ((primeProd ε H : ℂ)⁻¹) *
                ∑ y' : ZMod (primeProd ε H), F_sum a b h ε H c x y'
              let E : Finset (ZMod (primeProd ε H)) :=
                Finset.univ.filter (fun y =>
                  ε ^ 2 * ((H : ℝ) / Real.log (H : ℝ)) ≤ ‖F_sum a b h ε H c x y - avg‖)
              (E.card : ℝ) ≤
                Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) * (primeProd ε H : ℝ)

/-- Lemma 3.6 (Circle method estimate). -/
def claim_5 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ b h : ℤ,
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → a ∣ H →
          ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ = 1) →
            ∀ x₁ x₂ : ℤ → ℂ,
              (∀ j : ℤ, 1 ≤ j → j ≤ (H : ℤ) → ‖x₁ j‖ ≤ 1 ∧ ‖x₂ j‖ ≤ 1) →
              ‖∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) *
                  ∑ j ∈ Finset.Icc 1 H,
                    if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
                       ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
                    then x₁ (j : ℤ) * x₂ ((j : ℤ) + (p : ℤ) * h)
                    else 0‖ ≤
                C * ((H : ℝ) / Real.log (H : ℝ)) *
                  (ε ^ 2 +
                    ∑ ξ ∈ Xi_H a b h ε H c,
                      (1 / (H : ℝ)) *
                        ‖∑ j ∈ Finset.Icc 1 H,
                          x₁ (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))‖)

/-- Theorem 2.3 (Logarithmically averaged nonasymptotic Elliott conjecture). -/
def claim_6 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ b h : ℤ, h ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
        ∀ g₁ g₂ : ℕ → ℂ,
          IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
          (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) →
          (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ A →
            ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ A * x →
              A ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
                (1 - (g₁ p * star (χ (p : ZMod q)) *
                  ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)) →
          ‖∑ n ∈ logInterval x ω,
            (g₁ (Int.toNat ((a : ℤ) * (n : ℤ) + b)) *
              g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + b + h))) / (n : ℂ)‖ ≤
            ε * Real.log ω

-- ============================================================================
-- Part 1: Harmonic bounds and Proof of claim_1 (Lemma 2.5)
-- ============================================================================

theorem harmonic_lower {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / (a : ℝ)) ≤ ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha' : (0 : ℝ) < (a : ℝ) := by positivity
    have h1 : Real.log (((a : ℝ) + 1) / (a : ℝ)) ≤ ((a : ℝ) + 1) / (a : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : ((a : ℝ) + 1) / (a : ℝ) - 1 = 1 / (a : ℝ) := by field_simp; ring
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ha' : (0 : ℝ) < (a : ℝ) := by positivity
    have hk' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog : Real.log (((((k + 1 : ℕ) : ℝ) + 1) / (a : ℝ))) =
        Real.log (((k : ℝ) + 1) / (a : ℝ)) +
        Real.log ((((k : ℝ) + 1) + 1) / ((k : ℝ) + 1)) := by
      push_cast
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hstep : Real.log ((((k : ℝ) + 1) + 1) / ((k : ℝ) + 1)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) by positivity)
      have h2 : (((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

theorem harmonic_upper {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha' : (a : ℝ) ≠ 0 := by positivity
    rw [div_self ha', Real.log_one, add_zero]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ha' : (0 : ℝ) < (a : ℝ) := by positivity
    have hk' : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := le_trans ha hk
      positivity
    have hk1' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) =
        Real.log ((k : ℝ) / (a : ℝ)) - Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ -Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

theorem x_omega_props {A x ω : ℝ} (hA : 1 ≤ A) (h1 : A ≤ ω)
    (h2 : ω ≤ x / Real.log x) (h3 : x / Real.log x ≤ x) :
    1 < x ∧ 1 ≤ Real.log x ∧ Real.log x ≤ x / ω ∧
      Real.log A ≤ Real.log ω ∧ Real.log A ≤ Real.log x ∧ Real.log A ≤ x / ω := by
  have hω_pos : 0 < ω := by linarith
  have hxlog_pos : 0 < x / Real.log x := lt_of_lt_of_le hω_pos h2
  have hx_pos : 0 < x := lt_of_lt_of_le hxlog_pos h3
  have hlogx_pos : 0 < Real.log x := by
    by_contra hle
    push_neg at hle
    have : x / Real.log x ≤ 0 := div_nonpos_of_nonneg_of_nonpos hx_pos.le hle
    linarith
  have hx_gt1 : 1 < x := by
    by_contra hle
    push_neg at hle
    have : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hle
    linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have hmul : x ≤ x * Real.log x := by
      rwa [div_le_iff₀ hlogx_pos] at h3
    nlinarith
  have hx_ge_ω : ω ≤ x := le_trans h2 h3
  have hx_ge_A : A ≤ x := le_trans h1 hx_ge_ω
  have hxdiv : Real.log x ≤ x / ω := by
    rw [le_div_iff₀ hω_pos]
    have hmul : ω * Real.log x ≤ x := by
      rwa [le_div_iff₀ hlogx_pos] at h2
    linarith
  have hlogA_ω : Real.log A ≤ Real.log ω := Real.log_le_log (by linarith) h1
  have hlogA_x : Real.log A ≤ Real.log x := Real.log_le_log (by linarith) hx_ge_A
  exact ⟨hx_gt1, hlogx_ge1, hxdiv, hlogA_ω, hlogA_x, le_trans hlogA_x hxdiv⟩

theorem logInterval_eq_Icc {x ω : ℝ} (hxω : 1 ≤ x / ω) (hx : 0 ≤ x) :
    logInterval x ω = Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊ := by
  ext n
  simp only [logInterval, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hn2⟩, hlt, _⟩
    have hfl : ⌊x / ω⌋₊ < n := (Nat.floor_lt (by linarith)).mpr hlt
    exact ⟨by omega, hn2⟩
  · rintro ⟨hn1, hn2⟩
    have h1 : 1 ≤ n := by omega
    have hlt : x / ω < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (by omega)
    have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn2
    exact ⟨⟨h1, hn2⟩, hlt, hle⟩

theorem logWeight_ge_half_log {A x ω : ℝ} (hA : Real.exp 4 ≤ A) (h1 : A ≤ ω)
    (h2 : ω ≤ x / Real.log x) (h3 : x / Real.log x ≤ x) :
    (1 / 2) * Real.log ω ≤ logWeight x ω ∧ (1 / 2) * Real.log A ≤ logWeight x ω ∧
      2 ≤ logWeight x ω := by
  have hexp4 : (1 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hA1 : 1 ≤ A := le_trans hexp4 hA
  obtain ⟨hx_gt1, hlogx_ge1, hxdiv, hlogA_ω, _, hlogA_xω⟩ := x_omega_props hA1 h1 h2 h3
  have hlogA_ge4 : 4 ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos 4) hA
    rwa [Real.log_exp] at this
  have hxω_ge4 : 4 ≤ x / ω := le_trans hlogA_ge4 hlogA_xω
  have hω_pos : 0 < ω := by linarith
  have hω_ge4 : 4 ≤ ω := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hle_Icc : ⌊x / ω⌋₊ + 1 ≤ ⌊x⌋₊ := by
    have hfl1 : (⌊x / ω⌋₊ : ℝ) ≤ x / ω := Nat.floor_le (by linarith)
    have hdiff : (⌊x / ω⌋₊ : ℝ) + 1 ≤ x := by
      have : x / ω ≤ x / 4 := by
        gcongr
      linarith
    have : ⌊x / ω⌋₊ + 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hdiff)
    exact this
  have hW_eq : logWeight x ω = ∑ n ∈ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight
    rw [logInterval_eq_Icc (by linarith) (by linarith)]
  rw [hW_eq]
  have hlow := harmonic_lower (a := ⌊x / ω⌋₊ + 1) (b := ⌊x⌋₊) (by omega) hle_Icc
  have hnum : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hden : ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ x / ω + 1 := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ x / ω by linarith)]
  have hratio : x / (x / ω + 1) ≤ (((⌊x⌋₊ : ℝ) + 1) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ)) := by
    gcongr
  have hlog_step : Real.log ω - 1 ≤ Real.log (x / (x / ω + 1)) := by
    have hrew : x / (x / ω + 1) = ω / (1 + ω / x) := by
      have hx0 : x ≠ 0 := by linarith
      have hω0 : ω ≠ 0 := by linarith
      field_simp
    rw [hrew, Real.log_div (by positivity) (by positivity)]
    have hωx : ω / x ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact le_trans h2 h3
    have h1log : Real.log (1 + ω / x) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ω / x by positivity)
      linarith
    linarith
  have hlog_le : Real.log (x / (x / ω + 1)) ≤ Real.log (((⌊x⌋₊ : ℝ) + 1) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) hratio
  have hW_ge : Real.log ω - 1 ≤ ∑ n ∈ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (n : ℝ) :=
    le_trans hlog_step (le_trans hlog_le hlow)
  have hlogω_ge4 : 4 ≤ Real.log ω := le_trans hlogA_ge4 hlogA_ω
  refine ⟨by linarith, by linarith, by linarith⟩

theorem finset_sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

theorem harmonic_tail_bound {u : ℝ} {K : ℕ} (hK : 1 ≤ K) (hu : 2 * (K : ℝ) ≤ u) :
    ∑ m ∈ Finset.Icc ⌊u / (2 * (K : ℝ))⌋₊ ⌊u⌋₊, (1 : ℝ) / (m : ℝ) ≤
      1 + Real.log (4 * (K : ℝ)) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have ha_ge1 : 1 ≤ ⌊u / (2 * (K : ℝ))⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have hab : ⌊u / (2 * (K : ℝ))⌋₊ ≤ ⌊u⌋₊ :=
    Nat.floor_mono (div_le_self (by linarith) (by linarith))
  have hb_ge1 : 1 ≤ ⌊u⌋₊ := le_trans ha_ge1 hab
  have hup := harmonic_upper ha_ge1 hab
  have hinv : 1 / (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast ha_ge1
  have hfl_low : u / (4 * (K : ℝ)) ≤ (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) := by
    have h1 : u / (2 * (K : ℝ)) - 1 < (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor (u / (2 * (K : ℝ)))
    have h2 : (1 : ℝ) ≤ u / (2 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : u / (4 * (K : ℝ)) ≤ u / (2 * (K : ℝ)) / 2 := by
      have : u / (2 * (K : ℝ)) / 2 = u / (4 * (K : ℝ)) := by ring
      linarith
    have h4 : u / (2 * (K : ℝ)) / 2 ≤ (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) := by exact_mod_cast ha_ge1
      have hlt : u / (2 * (K : ℝ)) < (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith
    linarith
  have hfl_hi : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hrat : (⌊u⌋₊ : ℝ) / (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) ≤ 4 * (K : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : u = (4 * (K : ℝ)) * (u / (4 * (K : ℝ))) := by field_simp
    calc (⌊u⌋₊ : ℝ) ≤ u := hfl_hi
      _ = (4 * (K : ℝ)) * (u / (4 * (K : ℝ))) := this
      _ ≤ (4 * (K : ℝ)) * (⌊u / (2 * (K : ℝ))⌋₊ : ℝ) := by gcongr
  have hlog : Real.log ((⌊u⌋₊ : ℝ) / (⌊u / (2 * (K : ℝ))⌋₊ : ℝ)) ≤ Real.log (4 * (K : ℝ)) :=
    Real.log_le_log (by positivity) hrat
  linarith

set_option maxHeartbeats 800000 in
theorem affine_invariance_expect :
    ∀ H_plus : ℕ, 1 ≤ H_plus → ∀ M : ℝ, 0 ≤ M → ∀ δ : ℝ, 0 < δ →
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
          ∀ q : ℕ, 1 ≤ q → q ≤ H_plus →
            ∀ r : ℤ, |r| ≤ (H_plus : ℤ) →
              ∀ X : ℤ → ℂ, (∀ m : ℤ, ‖X m‖ ≤ M) →
                ‖logExpect x ω (fun n => if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then X (n : ℤ) else 0) -
                  (1 / (q : ℂ)) * logExpect x ω (fun n => X ((q : ℤ) * (n : ℤ) + r))‖ ≤ δ := by
  intro H_plus hHp M hM δ hδ
  set K : ℝ := 2 + Real.log (4 * (H_plus : ℝ)) + (H_plus : ℝ)
  have hK_pos : 0 < K := by
    have h1 : (1 : ℝ) ≤ 4 * (H_plus : ℝ) := by
      have : (1 : ℝ) ≤ (H_plus : ℝ) := by exact_mod_cast hHp
      linarith
    have h2 : 0 ≤ Real.log (4 * (H_plus : ℝ)) := Real.log_nonneg h1
    positivity
  set B : ℝ := max (2 * (H_plus : ℝ) + 4)
    ((M * ((H_plus : ℝ) * (1 + K / 2) + 4 * K) + 1) / δ)
  refine ⟨Real.exp B, ?_, ?_⟩
  · have hB0 : (0 : ℝ) ≤ B := le_trans (by positivity) (le_max_left _ _)
    have := Real.add_one_le_exp B
    linarith
  intro A hA x ω hAω hωx hxlog q hq1 hqH r hr X hX
  have hB_ge4 : 4 ≤ B := le_trans (by linarith [show (0 : ℝ) ≤ (H_plus : ℝ) by positivity]) (le_max_left _ _)
  have hexp4 : Real.exp 4 ≤ A := le_trans (Real.exp_le_exp.mpr hB_ge4) hA
  have hA1 : 1 ≤ A := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  obtain ⟨hx_gt1, hlogx_ge1, hxdiv, hlogA_ω, hlogA_x, hlogA_xω⟩ := x_omega_props hA1 hAω hωx hxlog
  obtain ⟨hW_ω, hW_A, hW_ge2⟩ := logWeight_ge_half_log hexp4 hAω hωx hxlog
  have hlogA_geB : B ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos B) hA
    rwa [Real.log_exp] at this
  have hlogA_pos : 0 < Real.log A := by linarith
  have hxω_ge : 2 * (H_plus : ℝ) + 4 ≤ x / ω := by
    have : 2 * (H_plus : ℝ) + 4 ≤ B := le_max_left _ _
    linarith
  have hx_ge : 2 * (H_plus : ℝ) + 4 ≤ x := by
    have : x / ω ≤ x := div_le_self (by linarith) (by linarith)
    linarith
  have hr_abs : |(r : ℝ)| ≤ (H_plus : ℝ) := by exact_mod_cast hr
  have hr_lo : -((H_plus : ℝ)) ≤ (r : ℝ) := (abs_le.mp hr_abs).1
  have hr_hi : (r : ℝ) ≤ (H_plus : ℝ) := (abs_le.mp hr_abs).2
  set I := logInterval x ω
  set W := logWeight x ω
  have hW_pos : 0 < W := by linarith
  set J : Finset ℕ := (Finset.Icc 1 (⌊x⌋₊ + H_plus)).filter
    (fun m => x / ω < (q : ℝ) * (m : ℝ) + (r : ℝ) ∧ (q : ℝ) * (m : ℝ) + (r : ℝ) ≤ x)
  -- Bijection from J to I.filter (n ≡ r [ZMOD q])
  have hsum_eq :
      ∑ n ∈ I, (((1 : ℝ) / (n : ℝ)) : ℂ) *
        (if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then X (n : ℤ) else 0) =
      ∑ m ∈ J, (((1 : ℝ) / ((q : ℝ) * (m : ℝ) + (r : ℝ))) : ℂ) *
        X ((q : ℤ) * (m : ℤ) + r) := by
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun m => ((q : ℤ) * (m : ℤ) + r).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [J, Finset.mem_filter, Finset.mem_Icc] at hm
      have hpos_r : (1 : ℝ) ≤ (q : ℝ) * (m : ℝ) + (r : ℝ) := by linarith
      have hpos_z : (1 : ℤ) ≤ (q : ℤ) * (m : ℤ) + r := by
        have : (0 : ℝ) < (q : ℝ) * (m : ℝ) + (r : ℝ) := by linarith
        have hz : (0 : ℤ) < (q : ℤ) * (m : ℤ) + r := by exact_mod_cast this
        omega
      have htoNat : ((((q : ℤ) * (m : ℤ) + r).toNat : ℕ) : ℤ) = (q : ℤ) * (m : ℤ) + r :=
        Int.toNat_of_nonneg (by omega)
      have htoNatR : ((((q : ℤ) * (m : ℤ) + r).toNat : ℕ) : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by
        exact_mod_cast htoNat
      simp only [Finset.mem_filter, I, logInterval, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, (Nat.le_floor_iff (by linarith)).mpr (by linarith)⟩,
        by linarith, by linarith⟩, ?_⟩
      rw [htoNat]
      change ((q : ℤ) * (m : ℤ) + r) ≡ r [ZMOD (q : ℤ)]
      rw [Int.modEq_iff_dvd]
      exact ⟨-(m : ℤ), by ring⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, J, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have h1 : (0 : ℤ) ≤ (q : ℤ) * (m₁ : ℤ) + r := by
        have : (0 : ℝ) < (q : ℝ) * (m₁ : ℝ) + (r : ℝ) := by linarith
        exact_mod_cast this.le
      have h2 : (0 : ℤ) ≤ (q : ℤ) * (m₂ : ℤ) + r := by
        have : (0 : ℝ) < (q : ℝ) * (m₂ : ℝ) + (r : ℝ) := by linarith
        exact_mod_cast this.le
      have hz : (q : ℤ) * (m₁ : ℤ) + r = (q : ℤ) * (m₂ : ℤ) + r := by
        have := congrArg (fun k : ℕ => (k : ℤ)) heq
        rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
      have hq0 : (q : ℤ) ≠ 0 := by omega
      have : (m₁ : ℤ) = (m₂ : ℤ) := mul_left_cancel₀ hq0 (by omega)
      exact_mod_cast this
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, I, logInterval, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨⟨hn1, hn2⟩, hn_gt, hn_le⟩, hmod⟩
      have hdvd : (q : ℤ) ∣ ((n : ℤ) - r) := (Int.modEq_iff_dvd.mp hmod.symm)
      rcases hdvd with ⟨mz, hmz⟩
      have hnr_pos : (0 : ℤ) < (n : ℤ) - r := by
        have : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by linarith
        exact_mod_cast this
      have hmz_pos : (1 : ℤ) ≤ mz := by nlinarith
      refine ⟨mz.toNat, ?_, ?_⟩
      · have hm_eq : (mz.toNat : ℤ) = mz := Int.toNat_of_nonneg (by omega)
        have hqm : (q : ℤ) * (mz.toNat : ℤ) + r = (n : ℤ) := by rw [hm_eq]; linarith
        have hqmR : (q : ℝ) * (mz.toNat : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hqm
        have hle_top : mz.toNat ≤ ⌊x⌋₊ + H_plus := by
          have : (mz.toNat : ℤ) ≤ (n : ℤ) - r := by nlinarith
          have : (mz.toNat : ℤ) ≤ (⌊x⌋₊ : ℤ) + (H_plus : ℤ) := by
            have : (n : ℤ) ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast hn2
            have := (abs_le.mp hr).1
            omega
          omega
        simp only [Finset.mem_coe, J, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hle_top⟩, by linarith, by linarith⟩
      · have hm_eq : (mz.toNat : ℤ) = mz := Int.toNat_of_nonneg (by omega)
        have hqm : (q : ℤ) * (mz.toNat : ℤ) + r = (n : ℤ) := by rw [hm_eq]; linarith
        change ((q : ℤ) * (mz.toNat : ℤ) + r).toNat = n
        rw [hqm]
        exact Int.toNat_natCast n
    · intro m hm
      simp only [J, Finset.mem_filter, Finset.mem_Icc] at hm
      have hpos : (0 : ℤ) ≤ (q : ℤ) * (m : ℤ) + r := by
        have : (0 : ℝ) < (q : ℝ) * (m : ℝ) + (r : ℝ) := by linarith
        exact_mod_cast this.le
      have htoNat : ((((q : ℤ) * (m : ℤ) + r).toNat : ℕ) : ℤ) = (q : ℤ) * (m : ℤ) + r :=
        Int.toNat_of_nonneg hpos
      have htoNatC : ((((q : ℤ) * (m : ℤ) + r).toNat : ℕ) : ℂ) = (q : ℂ) * (m : ℂ) + (r : ℂ) := by
        exact_mod_cast htoNat
      rw [htoNat]
      push_cast
      rw [htoNatC]
  -- Bound the symmetric differences J \ I and I \ J
  have hJI_bound : ∑ m ∈ J \ I, (1 : ℝ) / (m : ℝ) ≤ K := by
    set S1 := Finset.Icc ⌊(x / ω) / (2 * (H_plus : ℝ))⌋₊ ⌊x / ω⌋₊
    set S2 := Finset.Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + H_plus)
    have hsub : J \ I ⊆ S1 ∪ S2 := by
      intro m hm
      rw [Finset.mem_sdiff] at hm
      rcases hm with ⟨hmJ, hmI⟩
      simp only [J, Finset.mem_filter, Finset.mem_Icc] at hmJ
      simp only [I, logInterval, Finset.mem_filter, Finset.mem_Icc] at hmI
      rw [Finset.mem_union]
      by_cases hle : (m : ℝ) ≤ x / ω
      · left
        simp only [S1, Finset.mem_Icc]
        refine ⟨?_, (Nat.le_floor_iff (by linarith)).mpr hle⟩
        have hqm : x / ω - (H_plus : ℝ) < (q : ℝ) * (m : ℝ) := by linarith
        have hhalf : (x / ω) / 2 ≤ (q : ℝ) * (m : ℝ) := by linarith
        have hqH' : (q : ℝ) ≤ (H_plus : ℝ) := by exact_mod_cast hqH
        have hm_ge : (x / ω) / (2 * (H_plus : ℝ)) ≤ (m : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        exact Nat.floor_le_of_le hm_ge
      · right
        push_neg at hle
        have hgt : x < (m : ℝ) := by
          by_contra hle2
          push_neg at hle2
          exact hmI ⟨⟨hmJ.1.1, (Nat.le_floor_iff (by linarith)).mpr hle2⟩, hle, hle2⟩
        simp only [S2, Finset.mem_Icc]
        have hfl : ⌊x⌋₊ < m := (Nat.floor_lt (by linarith)).mpr hgt
        exact ⟨by omega, hmJ.1.2⟩
    have hle1 : ∑ m ∈ J \ I, (1 : ℝ) / (m : ℝ) ≤ ∑ m ∈ S1 ∪ S2, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    have hle2 : ∑ m ∈ S1 ∪ S2, (1 : ℝ) / (m : ℝ) ≤
        (∑ m ∈ S1, (1 : ℝ) / (m : ℝ)) + ∑ m ∈ S2, (1 : ℝ) / (m : ℝ) :=
      finset_sum_union_le (fun m => by positivity)
    have hS1 : ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (4 * (H_plus : ℝ)) :=
      harmonic_tail_bound hHp (by linarith)
    have hS2 : ∑ m ∈ S2, (1 : ℝ) / (m : ℝ) ≤ (H_plus : ℝ) := by
      calc ∑ m ∈ S2, (1 : ℝ) / (m : ℝ)
          ≤ ∑ _m ∈ S2, (1 : ℝ) := Finset.sum_le_sum (fun m hm => by
            simp only [S2, Finset.mem_Icc] at hm
            have hm1 : 1 ≤ m := by omega
            rw [div_le_one (by positivity)]
            exact_mod_cast hm1)
        _ = (S2.card : ℝ) := by simp
        _ ≤ (H_plus : ℝ) := by
            simp only [S2, Nat.card_Icc]
            have : ⌊x⌋₊ + H_plus + 1 - (⌊x⌋₊ + 1) = H_plus := by omega
            rw [this]
    linarith
  have hIJ_bound : ∑ m ∈ I \ J, (1 : ℝ) / (m : ℝ) ≤ K := by
    set S1 := Finset.Icc (⌊x / ω⌋₊ + 1) (⌊x / ω⌋₊ + H_plus + 1)
    set S2 := Finset.Icc ⌊x / (2 * (H_plus : ℝ))⌋₊ ⌊x⌋₊
    have hsub : I \ J ⊆ S1 ∪ S2 := by
      intro m hm
      rw [Finset.mem_sdiff] at hm
      rcases hm with ⟨hmI, hmJ⟩
      simp only [I, logInterval, Finset.mem_filter, Finset.mem_Icc] at hmI
      simp only [J, Finset.mem_filter, Finset.mem_Icc] at hmJ
      rw [Finset.mem_union]
      have hlt_or_gt : (q : ℝ) * (m : ℝ) + (r : ℝ) ≤ x / ω ∨ x < (q : ℝ) * (m : ℝ) + (r : ℝ) := by
        by_contra hnot
        push_neg at hnot
        exact hmJ ⟨⟨hmI.1.1, by omega⟩, hnot.1, hnot.2⟩
      rcases hlt_or_gt with hlow | hhi
      · left
        simp only [S1, Finset.mem_Icc]
        have hfl : ⌊x / ω⌋₊ < m := (Nat.floor_lt (by linarith)).mpr hmI.2.1
        have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hm_le : (m : ℝ) ≤ x / ω + (H_plus : ℝ) := by nlinarith
        have hfl2 : m ≤ ⌊x / ω⌋₊ + H_plus + 1 := by
          have : (m : ℝ) < (⌊x / ω⌋₊ : ℝ) + 1 + (H_plus : ℝ) := by
            linarith [Nat.lt_floor_add_one (x / ω)]
          have : (m : ℝ) < ((⌊x / ω⌋₊ + H_plus + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this.le
        exact ⟨by omega, hfl2⟩
      · right
        simp only [S2, Finset.mem_Icc]
        have hqH' : (q : ℝ) ≤ (H_plus : ℝ) := by exact_mod_cast hqH
        have hm_ge : x / (2 * (H_plus : ℝ)) ≤ (m : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        exact ⟨Nat.floor_le_of_le hm_ge, hmI.1.2⟩
    have hle1 : ∑ m ∈ I \ J, (1 : ℝ) / (m : ℝ) ≤ ∑ m ∈ S1 ∪ S2, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    have hle2 : ∑ m ∈ S1 ∪ S2, (1 : ℝ) / (m : ℝ) ≤
        (∑ m ∈ S1, (1 : ℝ) / (m : ℝ)) + ∑ m ∈ S2, (1 : ℝ) / (m : ℝ) :=
      finset_sum_union_le (fun m => by positivity)
    have hS1 : ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) ≤ (H_plus : ℝ) + 1 := by
      calc ∑ m ∈ S1, (1 : ℝ) / (m : ℝ)
          ≤ ∑ _m ∈ S1, (1 : ℝ) := Finset.sum_le_sum (fun m hm => by
            simp only [S1, Finset.mem_Icc] at hm
            have hm1 : 1 ≤ m := by omega
            rw [div_le_one (by positivity)]
            exact_mod_cast hm1)
        _ = (S1.card : ℝ) := by simp
        _ ≤ (H_plus : ℝ) + 1 := by
            simp only [S1, Nat.card_Icc]
            have : ⌊x / ω⌋₊ + H_plus + 1 + 1 - (⌊x / ω⌋₊ + 1) = H_plus + 1 := by omega
            rw [this]; push_cast; linarith
    have hS2 : ∑ m ∈ S2, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (4 * (H_plus : ℝ)) :=
      harmonic_tail_bound hHp (by linarith)
    linarith
  have hJ_sum_le : ∑ m ∈ J, (1 : ℝ) / (m : ℝ) ≤ W + K := by
    have hsub : J ⊆ I ∪ (J \ I) := fun m hm => by
      by_cases h : m ∈ I
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm, h⟩)
    calc ∑ m ∈ J, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ I ∪ (J \ I), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ m ∈ I, (1 : ℝ) / (m : ℝ)) + ∑ m ∈ J \ I, (1 : ℝ) / (m : ℝ) :=
          finset_sum_union_le (fun _ => by positivity)
      _ ≤ W + K := by change W + _ ≤ W + K; linarith
  -- Compare S1 with Smid, and Smid with S2
  set S1 : ℂ := ∑ m ∈ J, (((1 : ℝ) / ((q : ℝ) * (m : ℝ) + (r : ℝ))) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)
  set Smid : ℂ := (1 / (q : ℂ)) * ∑ m ∈ J, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)
  set S2 : ℂ := (1 / (q : ℂ)) * ∑ m ∈ I, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)
  have hS1_Smid : ‖S1 - Smid‖ ≤ (M * (H_plus : ℝ) / Real.log A) * (W + K) := by
    have hrew : S1 - Smid =
        ∑ m ∈ J, ((((1 : ℝ) / ((q : ℝ) * (m : ℝ) + (r : ℝ)) -
          (1 : ℝ) / ((q : ℝ) * (m : ℝ))) : ℝ) : ℂ) * X ((q : ℤ) * (m : ℤ) + r) := by
      simp only [S1, Smid, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      push_cast; ring
    rw [hrew]
    calc ‖∑ m ∈ J, _‖
        ≤ ∑ m ∈ J, ‖((((1 : ℝ) / ((q : ℝ) * (m : ℝ) + (r : ℝ)) -
            (1 : ℝ) / ((q : ℝ) * (m : ℝ))) : ℝ) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ J, (M * (H_plus : ℝ) / Real.log A) * ((1 : ℝ) / (m : ℝ)) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          simp only [J, Finset.mem_filter, Finset.mem_Icc] at hm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by
            have := hm.1.1; positivity
          have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
          have hqmr_pos : (0 : ℝ) < (q : ℝ) * (m : ℝ) + (r : ℝ) := by linarith
          have hdiff : (1 : ℝ) / ((q : ℝ) * (m : ℝ) + (r : ℝ)) - (1 : ℝ) / ((q : ℝ) * (m : ℝ)) =
              -(r : ℝ) / (((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + (r : ℝ))) := by
            field_simp; ring
          rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hq_pos hm_pos) hqmr_pos)]
          have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          have hden : (m : ℝ) * Real.log A ≤ ((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + (r : ℝ)) := by
            have h1 : (m : ℝ) ≤ (q : ℝ) * (m : ℝ) := le_mul_of_one_le_left hm_pos.le hq_ge1
            have h2 : Real.log A ≤ (q : ℝ) * (m : ℝ) + (r : ℝ) := by linarith
            exact mul_le_mul h1 h2 hlogA_pos.le (mul_nonneg hq_pos.le hm_pos.le)
          have hfrac : |(r : ℝ)| / (((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + (r : ℝ))) ≤
              (H_plus : ℝ) / ((m : ℝ) * Real.log A) := by
            have hden1_pos : 0 < ((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + (r : ℝ)) :=
              mul_pos (mul_pos hq_pos hm_pos) hqmr_pos
            have hden2_pos : 0 < (m : ℝ) * Real.log A := mul_pos hm_pos hlogA_pos
            calc |(r : ℝ)| / (((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + (r : ℝ)))
                ≤ (H_plus : ℝ) / (((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + (r : ℝ))) :=
                  div_le_div_of_nonneg_right hr_abs hden1_pos.le
              _ ≤ (H_plus : ℝ) / ((m : ℝ) * Real.log A) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg H_plus) hden2_pos hden
          have hXm := hX ((q : ℤ) * (m : ℤ) + r)
          calc |(r : ℝ)| / (((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + (r : ℝ))) *
                ‖X ((q : ℤ) * (m : ℤ) + r)‖
              ≤ ((H_plus : ℝ) / ((m : ℝ) * Real.log A)) * M :=
                mul_le_mul hfrac hXm (norm_nonneg _) (div_nonneg (Nat.cast_nonneg H_plus) (mul_pos hm_pos hlogA_pos).le)
            _ = (M * (H_plus : ℝ) / Real.log A) * ((1 : ℝ) / (m : ℝ)) := by ring
      _ = (M * (H_plus : ℝ) / Real.log A) * ∑ m ∈ J, (1 : ℝ) / (m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (M * (H_plus : ℝ) / Real.log A) * (W + K) :=
          mul_le_mul_of_nonneg_left hJ_sum_le (div_nonneg (mul_nonneg hM (Nat.cast_nonneg H_plus)) hlogA_pos.le)
  have hSmid_S2 : ‖Smid - S2‖ ≤ M * (2 * K) := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hdiff_sum :
        (∑ m ∈ J, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) -
        (∑ m ∈ I, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) =
        (∑ m ∈ J \ I, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) -
        (∑ m ∈ I \ J, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) := by
      have h1 := Finset.sum_sdiff (s₁ := J ∩ I) (s₂ := J)
        (f := fun m => (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) Finset.inter_subset_left
      have h2 := Finset.sum_sdiff (s₁ := J ∩ I) (s₂ := I)
        (f := fun m => (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) Finset.inter_subset_right
      have hs1 : J \ (J ∩ I) = J \ I := by ext m; simp
      have hs2 : I \ (J ∩ I) = I \ J := by ext m; simp
      rw [hs1] at h1
      rw [hs2] at h2
      linear_combination -h1 + h2
    have hrew : Smid - S2 = (1 / (q : ℂ)) *
        ((∑ m ∈ J \ I, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) -
         (∑ m ∈ I \ J, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r))) := by
      simp only [Smid, S2, ← mul_sub, hdiff_sum]
    rw [hrew, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hq_inv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge1
    have hterm : ∀ T : Finset ℕ,
        ‖∑ m ∈ T, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)‖ ≤
          M * ∑ m ∈ T, (1 : ℝ) / (m : ℝ) := by
      intro T
      calc ‖∑ m ∈ T, _‖
          ≤ ∑ m ∈ T, ‖(((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ T, M * ((1 : ℝ) / (m : ℝ)) := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            have h1 : ‖(((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)‖ =
                (1 / (m : ℝ)) * ‖X ((q : ℤ) * (m : ℤ) + r)‖ := by
              rw [norm_mul]
              congr 1
              push_cast
              rw [norm_div, norm_one, Complex.norm_natCast]
            rw [h1]
            have := hX ((q : ℤ) * (m : ℤ) + r)
            calc (1 / (m : ℝ)) * ‖X ((q : ℤ) * (m : ℤ) + r)‖
                ≤ (1 / (m : ℝ)) * M := by gcongr
              _ = M * (1 / (m : ℝ)) := mul_comm _ _
        _ = M * ∑ m ∈ T, (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
    have hsub_le :
        ‖(∑ m ∈ J \ I, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r)) -
         (∑ m ∈ I \ J, (((1 : ℝ) / (m : ℝ)) : ℂ) * X ((q : ℤ) * (m : ℤ) + r))‖ ≤ M * (2 * K) := by
      calc ‖_ - _‖
          ≤ ‖∑ m ∈ J \ I, _‖ + ‖∑ m ∈ I \ J, _‖ := norm_sub_le _ _
        _ ≤ M * (∑ m ∈ J \ I, (1 : ℝ) / (m : ℝ)) + M * (∑ m ∈ I \ J, (1 : ℝ) / (m : ℝ)) :=
            add_le_add (hterm _) (hterm _)
        _ ≤ M * K + M * K := add_le_add (mul_le_mul_of_nonneg_left hJI_bound hM)
            (mul_le_mul_of_nonneg_left hIJ_bound hM)
        _ = M * (2 * K) := by ring
    calc (q : ℝ)⁻¹ * ‖_‖
        ≤ 1 * (M * (2 * K)) := mul_le_mul hq_inv hsub_le (norm_nonneg _) (by positivity)
      _ = M * (2 * K) := one_mul _
  -- Combine and divide by W
  have hgoal_eq :
      logExpect x ω (fun n => if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then X (n : ℤ) else 0) -
        (1 / (q : ℂ)) * logExpect x ω (fun n => X ((q : ℤ) * (n : ℤ) + r)) =
      (S1 - S2) / (W : ℂ) := by
    unfold logExpect
    change (∑ n ∈ I, _) / (W : ℂ) - (1 / (q : ℂ)) * ((∑ n ∈ I, _) / (W : ℂ)) = (S1 - S2) / (W : ℂ)
    rw [hsum_eq]
    simp only [S1, S2]
    ring
  rw [hgoal_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hW_pos.le]
  have hnum : ‖S1 - S2‖ ≤ (M * (H_plus : ℝ) / Real.log A) * (W + K) + M * (2 * K) := by
    calc ‖S1 - S2‖ = ‖(S1 - Smid) + (Smid - S2)‖ := by ring_nf
      _ ≤ ‖S1 - Smid‖ + ‖Smid - S2‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hS1_Smid hSmid_S2
  have hstep1 : ‖S1 - S2‖ / W ≤
      M * ((H_plus : ℝ) * (1 + K / 2) + 4 * K) / Real.log A := by
    have hW_ge2' : 2 ≤ W := hW_ge2
    have hW_A' : (1 / 2) * Real.log A ≤ W := hW_A
    have hKW : K / W ≤ K / 2 := div_le_div_of_nonneg_left hK_pos.le (by norm_num) hW_ge2'
    have hinvW : 1 / W ≤ 2 / Real.log A := by
      rw [div_le_div_iff₀ hW_pos hlogA_pos]
      linarith
    have halg : ((M * (H_plus : ℝ) / Real.log A) * (W + K) + M * (2 * K)) / W =
        (M * (H_plus : ℝ) / Real.log A) * (1 + K / W) + (M * (2 * K)) * (1 / W) := by
      rw [add_div, mul_div_assoc, add_div, div_self hW_pos.ne', mul_one_div]
    calc ‖S1 - S2‖ / W
        ≤ ((M * (H_plus : ℝ) / Real.log A) * (W + K) + M * (2 * K)) / W :=
          div_le_div_of_nonneg_right hnum hW_pos.le
      _ = (M * (H_plus : ℝ) / Real.log A) * (1 + K / W) + (M * (2 * K)) * (1 / W) := halg
      _ ≤ (M * (H_plus : ℝ) / Real.log A) * (1 + K / 2) + (M * (2 * K)) * (2 / Real.log A) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          · exact mul_le_mul_of_nonneg_left hinvW (by positivity)
      _ = M * ((H_plus : ℝ) * (1 + K / 2) + 4 * K) / Real.log A := by ring
  have hB_ge2 : (M * ((H_plus : ℝ) * (1 + K / 2) + 4 * K) + 1) / δ ≤ Real.log A :=
    le_trans (le_max_right _ _) hlogA_geB
  have hfinal : M * ((H_plus : ℝ) * (1 + K / 2) + 4 * K) / Real.log A ≤ δ := by
    rw [div_le_iff₀ hlogA_pos]
    have hmul : M * ((H_plus : ℝ) * (1 + K / 2) + 4 * K) + 1 ≤ δ * Real.log A := by
      rw [div_le_iff₀ hδ] at hB_ge2; linarith
    linarith
  exact le_trans hstep1 hfinal

theorem prove_claim_1 : claim_1 := by
  intro H_plus hHp C hC δ hδ
  obtain ⟨A₀, hA₀, hmain⟩ := affine_invariance_expect H_plus hHp (max C 1) (by positivity) δ hδ
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA x ω hAω hωx hxlog q hq1 hqH r hr
  refine ⟨?_, ?_⟩
  · intro P
    let XP : ℤ → ℂ := fun m => if P m then (1 : ℂ) else 0
    have hXP : ∀ m : ℤ, ‖XP m‖ ≤ max C 1 := by
      intro m
      simp only [XP]
      split_ifs <;> simp [le_max_right]
    have hE := hmain A hA x ω hAω hωx hxlog q hq1 hqH r hr XP hXP
    have hre1 : (logExpect x ω (fun n => if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then XP (n : ℤ) else 0)).re =
        logProb x ω (fun n => P (n : ℤ) ∧ ((n : ℤ) ≡ r [ZMOD (q : ℤ)])) := by
      unfold logExpect logProb
      have hW_re : ((logWeight x ω : ℝ) : ℂ) = Complex.ofReal (logWeight x ω) := rfl
      rw [Complex.div_ofReal_re, Complex.re_sum]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [XP]
      by_cases h1 : P (n : ℤ) <;> by_cases h2 : (n : ℤ) ≡ r [ZMOD (q : ℤ)] <;> simp [h1, h2]
    have hre2 : ((1 / (q : ℂ)) * logExpect x ω (fun n => XP ((q : ℤ) * (n : ℤ) + r))).re =
        (1 / (q : ℝ)) * logProb x ω (fun n => P ((q : ℤ) * (n : ℤ) + r)) := by
      unfold logExpect logProb
      have hq_c : (1 / (q : ℂ)) = Complex.ofReal (1 / (q : ℝ)) := by push_cast; rfl
      rw [hq_c, Complex.re_ofReal_mul, Complex.div_ofReal_re, Complex.re_sum]
      congr 2
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [XP]
      by_cases h1 : P ((q : ℤ) * (n : ℤ) + r) <;> simp [h1]
    have habs : |logProb x ω (fun n => P (n : ℤ) ∧ ((n : ℤ) ≡ r [ZMOD (q : ℤ)])) -
        (1 / (q : ℝ)) * logProb x ω (fun n => P ((q : ℤ) * (n : ℤ) + r))| =
        |(logExpect x ω (fun n => if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then XP (n : ℤ) else 0) -
          (1 / (q : ℂ)) * logExpect x ω (fun n => XP ((q : ℤ) * (n : ℤ) + r))).re| := by
      rw [Complex.sub_re, hre1, hre2]
    rw [habs]
    exact le_trans (Complex.abs_re_le_norm _) hE
  · intro X hX
    exact hmain A hA x ω hAω hωx hxlog q hq1 hqH r hr X (fun m => le_trans (hX m) (le_max_left C 1))

-- ============================================================================
-- Part 2: Prime interval bounds, Lattice box, Entropy, and Proofs of claim_2 & claim_3
-- ============================================================================

theorem real_log_four_le_two : Real.log 4 ≤ 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have := Real.log_le_log (by positivity) h4
  rwa [Real.log_exp] at this

theorem log_primeProd_le (ε : ℝ) (H : ℕ) :
    Real.log (primeProd ε H : ℝ) ≤ Real.log 4 * ε ^ 2 * (H : ℝ) := by
  have hprod : Real.log (primeProd ε H : ℝ) = ∑ p ∈ primesInterval ε H, Real.log (p : ℝ) := by
    unfold primeProd
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.1.ne_zero
  rw [hprod]
  have hsub : primesInterval ε H ⊆ (Finset.Ioc 0 ⌊ε ^ 2 * (H : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [primesInterval, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, hp.1.2⟩, hp.2.1⟩
  have hsum_le : ∑ p ∈ primesInterval ε H, Real.log (p : ℝ) ≤ Chebyshev.theta (ε ^ 2 * (H : ℝ)) := by
    unfold Chebyshev.theta
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2.one_le
      exact_mod_cast this
    exact Real.log_nonneg hp1
  have htheta := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ ε ^ 2 * (H : ℝ) by positivity)
  linarith

theorem primesInterval_card_le {ε : ℝ} {H : ℕ} (hε : 0 < ε) (hH4 : 4 ≤ H)
    (hHε : 4 / ε ^ 4 ≤ (H : ℝ)) :
    ((primesInterval ε H).card : ℝ) ≤ 4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hsqrt_le : Real.sqrt (H : ℝ) ≤ ε ^ 2 / 2 * (H : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hmul : 4 ≤ ε ^ 4 * (H : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hHε
    nlinarith [sq_nonneg (ε ^ 2 * (H : ℝ))]
  have hlog_half : (1 / 2) * Real.log (H : ℝ) ≤ Real.log (ε ^ 2 / 2 * (H : ℝ)) := by
    have h1 : Real.log (Real.sqrt (H : ℝ)) = (1 / 2) * Real.log (H : ℝ) := by
      rw [Real.log_sqrt hHpos.le]; ring
    rw [← h1]
    exact Real.log_le_log (Real.sqrt_pos.mpr hHpos) hsqrt_le
  have hsum_ge : ((primesInterval ε H).card : ℝ) * ((1 / 2) * Real.log (H : ℝ)) ≤
      Real.log (primeProd ε H : ℝ) := by
    have hprod : Real.log (primeProd ε H : ℝ) = ∑ p ∈ primesInterval ε H, Real.log (p : ℝ) := by
      unfold primeProd
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Finset.mem_filter.mp hp).2.1.ne_zero
    rw [hprod]
    calc ((primesInterval ε H).card : ℝ) * ((1 / 2) * Real.log (H : ℝ))
        = ∑ _p ∈ primesInterval ε H, ((1 / 2) * Real.log (H : ℝ)) := by simp
      _ ≤ ∑ p ∈ primesInterval ε H, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_ge : ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
          exact le_trans hlog_half (Real.log_le_log (by positivity) hp_ge)
  have hup := log_primeProd_le ε H
  have h2 : Real.log 4 * ε ^ 2 * (H : ℝ) ≤ 2 * ε ^ 2 * (H : ℝ) := by
    have h1 := real_log_four_le_two
    have hnn : 0 ≤ ε ^ 2 * (H : ℝ) := by positivity
    calc Real.log 4 * ε ^ 2 * (H : ℝ) = Real.log 4 * (ε ^ 2 * (H : ℝ)) := by ring
      _ ≤ 2 * (ε ^ 2 * (H : ℝ)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = 2 * ε ^ 2 * (H : ℝ) := by ring
  rw [le_div_iff₀ hlogH_pos]
  have hhalf_eq : ((primesInterval ε H).card : ℝ) * ((1 / 2) * Real.log (H : ℝ)) =
      (1 / 2) * (((primesInterval ε H).card : ℝ) * Real.log (H : ℝ)) := by ring
  linarith

theorem sum_inv_primesInterval_le {ε : ℝ} {H : ℕ} (hε : 0 < ε) (hH4 : 4 ≤ H)
    (hHε : 4 / ε ^ 4 ≤ (H : ℝ)) :
    ∑ p ∈ primesInterval ε H, (1 : ℝ) / (p : ℝ) ≤ 8 / Real.log (H : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hcard := primesInterval_card_le hε hH4 hHε
  have hstep : ∑ p ∈ primesInterval ε H, (1 : ℝ) / (p : ℝ) ≤
      ((primesInterval ε H).card : ℝ) / (ε ^ 2 / 2 * (H : ℝ)) := by
    calc ∑ p ∈ primesInterval ε H, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ primesInterval ε H, (1 : ℝ) / (ε ^ 2 / 2 * (H : ℝ)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_ge : ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
          exact one_div_le_one_div_of_le (by positivity) hp_ge
      _ = ((primesInterval ε H).card : ℝ) / (ε ^ 2 / 2 * (H : ℝ)) := by
          simp [div_eq_mul_inv]
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  calc ∑ p ∈ primesInterval ε H, (1 : ℝ) / (p : ℝ)
      ≤ ((primesInterval ε H).card : ℝ) / (ε ^ 2 / 2 * (H : ℝ)) := hstep
    _ ≤ (4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) / (ε ^ 2 / 2 * (H : ℝ)) := by gcongr
    _ = 8 / Real.log (H : ℝ) := by field_simp; ring

/-- Finite bounding box for nearest lattice points to the unit circle. -/
noncomputable def latticeBox (ε : ℝ) : Finset ℂ :=
  let L : ℤ := (⌊2 / ε ^ 2⌋₊ + 1 : ℕ)
  ((Finset.Icc (-L) L) ×ˢ (Finset.Icc (-L) L)).image
    (fun uv => ((ε ^ 2 : ℝ) : ℂ) * ((uv.1 : ℂ) + (uv.2 : ℂ) * Complex.I))

theorem nearestLattice_norm_le_two {ε : ℝ} {z w : ℂ} (hz : ‖z‖ = 1)
    (hw : IsNearestLattice ε z w) : ‖w‖ ≤ 2 := by
  rcases hw with ⟨u, v, rfl, hmin⟩
  have h0 := hmin 0 0
  simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, sub_zero, hz] at h0
  calc ‖((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)‖
      = ‖z - (z - ((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ := by ring_nf
    _ ≤ ‖z‖ + ‖z - ((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

theorem nearestLattice_mem_box {ε : ℝ} (hε : 0 < ε) {z w : ℂ} (hz : ‖z‖ = 1)
    (hw : IsNearestLattice ε z w) : w ∈ latticeBox ε := by
  have hnorm : ‖w‖ ≤ 2 := nearestLattice_norm_le_two hz hw
  rcases hw with ⟨u, v, rfl, _⟩
  unfold latticeBox
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  refine ⟨u, v, ⟨?_, ?_⟩, rfl⟩
  · have hre : |(((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)).re| ≤ 2 :=
      le_trans (Complex.abs_re_le_norm _) hnorm
    have hre_eq : (((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)).re = ε ^ 2 * (u : ℝ) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.intCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im]
      ring
    rw [hre_eq, abs_mul, abs_of_pos (by positivity)] at hre
    have hu_abs : |(u : ℝ)| ≤ 2 / ε ^ 2 := by
      rwa [le_div_iff₀ (by positivity), mul_comm]
    have hlt : 2 / ε ^ 2 < ((⌊2 / ε ^ 2⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have habs_z : |u| ≤ ((⌊2 / ε ^ 2⌋₊ + 1 : ℕ) : ℤ) := by
      have : |(u : ℝ)| ≤ ((⌊2 / ε ^ 2⌋₊ + 1 : ℕ) : ℝ) := le_trans hu_abs hlt.le
      exact_mod_cast this
    exact abs_le.mp habs_z
  · have him : |(((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)).im| ≤ 2 :=
      le_trans (Complex.abs_im_le_norm _) hnorm
    have him_eq : (((ε ^ 2 : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)).im = ε ^ 2 * (v : ℝ) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im]
      ring
    rw [him_eq, abs_mul, abs_of_pos (by positivity)] at him
    have hv_abs : |(v : ℝ)| ≤ 2 / ε ^ 2 := by
      rwa [le_div_iff₀ (by positivity), mul_comm]
    have hlt : 2 / ε ^ 2 < ((⌊2 / ε ^ 2⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have habs_z : |v| ≤ ((⌊2 / ε ^ 2⌋₊ + 1 : ℕ) : ℤ) := by
      have : |(v : ℝ)| ≤ ((⌊2 / ε ^ 2⌋₊ + 1 : ℕ) : ℝ) := le_trans hv_abs hlt.le
      exact_mod_cast this
    exact abs_le.mp habs_z

theorem latticeBox_nonempty (ε : ℝ) : (latticeBox ε).Nonempty := by
  unfold latticeBox
  refine ⟨0, ?_⟩
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨0, 0, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩

-- Generic finite-weight Shannon entropy helpers
noncomputable def finProb (Ω : Finset ℕ) (w : ℕ → ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ n ∈ Ω.filter P, w n

noncomputable def finEntropy {α : Type*} (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) : ℝ :=
  ∑ u ∈ Ω.image X,
    finProb Ω w (fun n => X n = u) * Real.log (1 / finProb Ω w (fun n => X n = u))

theorem finProb_pos_of_mem_image {α : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → α}
    (hw : ∀ n ∈ Ω, 0 < w n) {u : α} (hu : u ∈ Ω.image X) :
    0 < finProb Ω w (fun n => X n = u) := by
  unfold finProb
  obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.sum_pos' (fun n hn => (hw n (Finset.mem_filter.mp hn).1).le)
    ⟨n₀, Finset.mem_filter.mpr ⟨hn₀, rfl⟩, hw n₀ hn₀⟩

theorem finProb_sum_image {α : Type*} (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) :
    ∑ u ∈ Ω.image X, finProb Ω w (fun n => X n = u) = ∑ n ∈ Ω, w n := by
  unfold finProb
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (fun n hn => Finset.mem_image_of_mem X hn)]

theorem finProb_le_one {α : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → α}
    (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1) (u : α) :
    finProb Ω w (fun n => X n = u) ≤ 1 := by
  unfold finProb
  calc ∑ n ∈ Ω.filter (fun n => X n = u), w n
      ≤ ∑ n ∈ Ω, w n := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n hn _ => hw n hn)
    _ = 1 := hsum

theorem finEntropy_eq_sum_negMulLog {α : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → α}
    (hw : ∀ n ∈ Ω, 0 < w n) {S : Finset α} (hS : ∀ n ∈ Ω, X n ∈ S) :
    finEntropy Ω w X = ∑ u ∈ S, Real.negMulLog (finProb Ω w (fun n => X n = u)) := by
  unfold finEntropy
  have hsub : Ω.image X ⊆ S := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact hS n hn
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    have hp : 0 < finProb Ω w (fun n => X n = u) := finProb_pos_of_mem_image hw hu
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  · intro u _ hu
    have h0 : finProb Ω w (fun n => X n = u) = 0 := by
      unfold finProb
      apply Finset.sum_eq_zero
      intro n hn
      exfalso
      exact hu (Finset.mem_image.mpr ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩)
    rw [h0, Real.negMulLog_zero]

theorem finEntropy_nonneg {α : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → α}
    (hw : ∀ n ∈ Ω, 0 < w n) (hsum : ∑ n ∈ Ω, w n = 1) :
    0 ≤ finEntropy Ω w X := by
  unfold finEntropy
  refine Finset.sum_nonneg (fun u hu => ?_)
  have hp : 0 < finProb Ω w (fun n => X n = u) := finProb_pos_of_mem_image hw hu
  have hp1 : finProb Ω w (fun n => X n = u) ≤ 1 := finProb_le_one (fun n hn => (hw n hn).le) hsum u
  have hinv : 1 ≤ 1 / finProb Ω w (fun n => X n = u) := (one_le_div hp).mpr hp1
  exact mul_nonneg hp.le (Real.log_nonneg hinv)

theorem finProb_nonneg {Ω : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ Ω, 0 ≤ w n) (P : ℕ → Prop) :
    0 ≤ finProb Ω w P :=
  Finset.sum_nonneg (fun n hn => hw n (Finset.mem_filter.mp hn).1)

theorem finEntropy_le_log_card {α : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → α}
    (hw : ∀ n ∈ Ω, 0 < w n) (hsum : ∑ n ∈ Ω, w n = 1)
    {S : Finset α} (hS : ∀ n ∈ Ω, X n ∈ S) (hSne : S.Nonempty) :
    finEntropy Ω w X ≤ Real.log (S.card : ℝ) := by
  have hSsub : Ω.image X ⊆ S := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact hS n hn
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast hSne.card_pos
  have hsub : finEntropy Ω w X - Real.log (S.card : ℝ) ≤ 0 := by
    have hsum_p : ∑ u ∈ Ω.image X, finProb Ω w (fun n => X n = u) = 1 := by
      rw [finProb_sum_image, hsum]
    calc finEntropy Ω w X - Real.log (S.card : ℝ)
        = finEntropy Ω w X - (∑ u ∈ Ω.image X, finProb Ω w (fun n => X n = u)) *
            Real.log (S.card : ℝ) := by rw [hsum_p, one_mul]
      _ = ∑ u ∈ Ω.image X, finProb Ω w (fun n => X n = u) *
            (Real.log (1 / finProb Ω w (fun n => X n = u)) - Real.log (S.card : ℝ)) := by
          unfold finEntropy
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ ∑ u ∈ Ω.image X, finProb Ω w (fun n => X n = u) *
            (1 / (finProb Ω w (fun n => X n = u) * (S.card : ℝ)) - 1) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hp := finProb_pos_of_mem_image hw hu
          have hlog : Real.log (1 / finProb Ω w (fun n => X n = u)) - Real.log (S.card : ℝ) =
              Real.log (1 / (finProb Ω w (fun n => X n = u) * (S.card : ℝ))) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp
          rw [hlog]
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le
      _ = ∑ u ∈ Ω.image X, (1 / (S.card : ℝ) - finProb Ω w (fun n => X n = u)) := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          have hp := (finProb_pos_of_mem_image hw hu).ne'
          field_simp
      _ = ((Ω.image X).card : ℝ) / (S.card : ℝ) - 1 := by
          rw [Finset.sum_sub_distrib, hsum_p, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 0 := by
          have hcard_le : ((Ω.image X).card : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hSsub
          have hdiv : ((Ω.image X).card : ℝ) / (S.card : ℝ) ≤ 1 :=
            (div_le_one hScard_pos).mpr hcard_le
          linarith
  linarith

theorem finEntropy_comp_eq {α β : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → α}
    (f : α → β) (hf : Set.InjOn f (Ω.image X : Set α)) :
    finEntropy Ω w (f ∘ X) = finEntropy Ω w X := by
  unfold finEntropy
  have himg : Ω.image (f ∘ X) = (Ω.image X).image f := by
    ext b; simp [Function.comp]
  rw [himg, Finset.sum_image (fun u hu v hv heq => hf hu hv heq)]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hpeq : finProb Ω w (fun n => (f ∘ X) n = f u) = finProb Ω w (fun n => X n = u) := by
    unfold finProb
    congr 1
    ext n
    simp only [Finset.mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨hn, hfx⟩
      exact ⟨hn, hf (Finset.mem_image_of_mem X hn) hu hfx⟩
    · rintro ⟨hn, hx⟩
      exact ⟨hn, congrArg f hx⟩
  rw [hpeq]

theorem finEntropy_pair_le {α β : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → α} {Y : ℕ → β}
    (hw : ∀ n ∈ Ω, 0 < w n) (hsum : ∑ n ∈ Ω, w n = 1) :
    finEntropy Ω w (fun n => (X n, Y n)) ≤ finEntropy Ω w X + finEntropy Ω w Y := by
  set PXY := Ω.image (fun n => (X n, Y n))
  have hsumX : finEntropy Ω w X =
      ∑ uv ∈ PXY, finProb Ω w (fun n => (X n, Y n) = uv) *
        Real.log (1 / finProb Ω w (fun n => X n = uv.1)) := by
    unfold finEntropy
    have hfib := Finset.sum_fiberwise_of_maps_to (s := PXY) (t := Ω.image X) (g := Prod.fst)
      (f := fun uv => finProb Ω w (fun n => (X n, Y n) = uv) *
        Real.log (1 / finProb Ω w (fun n => X n = uv.1)))
      (fun uv huv => by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp huv
        exact Finset.mem_image_of_mem X hn)
    rw [← hfib]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hcongr : ∑ uv ∈ PXY.filter (fun uv => uv.1 = u),
        finProb Ω w (fun n => (X n, Y n) = uv) * Real.log (1 / finProb Ω w (fun n => X n = uv.1)) =
        (∑ uv ∈ PXY.filter (fun uv => uv.1 = u), finProb Ω w (fun n => (X n, Y n) = uv)) *
          Real.log (1 / finProb Ω w (fun n => X n = u)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun uv huv => by rw [(Finset.mem_filter.mp huv).2])
    rw [hcongr]
    congr 1
    have hmarg : ∑ uv ∈ PXY.filter (fun uv => uv.1 = u), finProb Ω w (fun n => (X n, Y n) = uv) =
        finProb Ω w (fun n => X n = u) := by
      unfold finProb
      rw [← Finset.sum_fiberwise_of_maps_to (s := Ω.filter (fun n => X n = u))
        (t := PXY.filter (fun uv => uv.1 = u)) (g := fun n => (X n, Y n)) (f := w)
        (fun n hn => by
          rw [Finset.mem_filter] at hn ⊢
          exact ⟨Finset.mem_image_of_mem _ hn.1, hn.2⟩)]
      refine Finset.sum_congr rfl (fun uv huv => ?_)
      congr 1; ext n
      simp only [Finset.mem_filter] at huv ⊢
      constructor
      · rintro ⟨hn, heq⟩; exact ⟨⟨hn, by rw [← huv.2]; exact congrArg Prod.fst heq⟩, heq⟩
      · rintro ⟨⟨hn, _⟩, heq⟩; exact ⟨hn, heq⟩
    exact hmarg.symm
  have hsumY : finEntropy Ω w Y =
      ∑ uv ∈ PXY, finProb Ω w (fun n => (X n, Y n) = uv) *
        Real.log (1 / finProb Ω w (fun n => Y n = uv.2)) := by
    unfold finEntropy
    have hfib := Finset.sum_fiberwise_of_maps_to (s := PXY) (t := Ω.image Y) (g := Prod.snd)
      (f := fun uv => finProb Ω w (fun n => (X n, Y n) = uv) *
        Real.log (1 / finProb Ω w (fun n => Y n = uv.2)))
      (fun uv huv => by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp huv
        exact Finset.mem_image_of_mem Y hn)
    rw [← hfib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hcongr : ∑ uv ∈ PXY.filter (fun uv => uv.2 = v),
        finProb Ω w (fun n => (X n, Y n) = uv) * Real.log (1 / finProb Ω w (fun n => Y n = uv.2)) =
        (∑ uv ∈ PXY.filter (fun uv => uv.2 = v), finProb Ω w (fun n => (X n, Y n) = uv)) *
          Real.log (1 / finProb Ω w (fun n => Y n = v)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun uv huv => by rw [(Finset.mem_filter.mp huv).2])
    rw [hcongr]
    congr 1
    have hmarg : ∑ uv ∈ PXY.filter (fun uv => uv.2 = v), finProb Ω w (fun n => (X n, Y n) = uv) =
        finProb Ω w (fun n => Y n = v) := by
      unfold finProb
      rw [← Finset.sum_fiberwise_of_maps_to (s := Ω.filter (fun n => Y n = v))
        (t := PXY.filter (fun uv => uv.2 = v)) (g := fun n => (X n, Y n)) (f := w)
        (fun n hn => by
          rw [Finset.mem_filter] at hn ⊢
          exact ⟨Finset.mem_image_of_mem _ hn.1, hn.2⟩)]
      refine Finset.sum_congr rfl (fun uv huv => ?_)
      congr 1; ext n
      simp only [Finset.mem_filter] at huv ⊢
      constructor
      · rintro ⟨hn, heq⟩; exact ⟨⟨hn, by rw [← huv.2]; exact congrArg Prod.snd heq⟩, heq⟩
      · rintro ⟨⟨hn, _⟩, heq⟩; exact ⟨hn, heq⟩
    exact hmarg.symm
  have hdiff : finEntropy Ω w (fun n => (X n, Y n)) - (finEntropy Ω w X + finEntropy Ω w Y) ≤ 0 := by
    rw [hsumX, hsumY]
    have hPXY : finEntropy Ω w (fun n => (X n, Y n)) =
        ∑ uv ∈ PXY, finProb Ω w (fun n => (X n, Y n) = uv) *
          Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)) := by
      unfold finEntropy
      congr 1; ext uv; simp [PXY]
    rw [hPXY, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    calc ∑ uv ∈ PXY,
          (finProb Ω w (fun n => (X n, Y n) = uv) *
              Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)) -
            (finProb Ω w (fun n => (X n, Y n) = uv) *
              Real.log (1 / finProb Ω w (fun n => X n = uv.1)) +
             finProb Ω w (fun n => (X n, Y n) = uv) *
              Real.log (1 / finProb Ω w (fun n => Y n = uv.2))))
        ≤ ∑ uv ∈ PXY,
          (finProb Ω w (fun n => X n = uv.1) * finProb Ω w (fun n => Y n = uv.2) -
            finProb Ω w (fun n => (X n, Y n) = uv)) := by
          refine Finset.sum_le_sum (fun uv huv => ?_)
          have hpXY := finProb_pos_of_mem_image (X := fun n => (X n, Y n)) hw
            (by simpa [PXY] using huv)
          obtain ⟨n₀, hn₀, hEq⟩ := Finset.mem_image.mp huv
          have hpX := finProb_pos_of_mem_image (X := X) hw
            (Finset.mem_image.mpr ⟨n₀, hn₀, congrArg Prod.fst hEq⟩)
          have hpY := finProb_pos_of_mem_image (X := Y) hw
            (Finset.mem_image.mpr ⟨n₀, hn₀, congrArg Prod.snd hEq⟩)
          have hlog : Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)) -
              Real.log (1 / finProb Ω w (fun n => X n = uv.1)) -
              Real.log (1 / finProb Ω w (fun n => Y n = uv.2)) =
              Real.log ((finProb Ω w (fun n => X n = uv.1) * finProb Ω w (fun n => Y n = uv.2)) /
                finProb Ω w (fun n => (X n, Y n) = uv)) := by
            simp only [one_div, Real.log_inv]
            rw [Real.log_div (by positivity) hpXY.ne', Real.log_mul hpX.ne' hpY.ne']
            ring
          have hstep := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (show 0 < (finProb Ω w (fun n => X n = uv.1) *
              finProb Ω w (fun n => Y n = uv.2)) / finProb Ω w (fun n => (X n, Y n) = uv) by
              positivity)) hpXY.le
          have hmul_eq : finProb Ω w (fun n => (X n, Y n) = uv) *
              ((finProb Ω w (fun n => X n = uv.1) * finProb Ω w (fun n => Y n = uv.2)) /
                finProb Ω w (fun n => (X n, Y n) = uv) - 1) =
              finProb Ω w (fun n => X n = uv.1) * finProb Ω w (fun n => Y n = uv.2) -
                finProb Ω w (fun n => (X n, Y n) = uv) := by
            have := hpXY.ne'
            field_simp
          have hdist : finProb Ω w (fun n => (X n, Y n) = uv) *
              Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)) -
            (finProb Ω w (fun n => (X n, Y n) = uv) *
              Real.log (1 / finProb Ω w (fun n => X n = uv.1)) +
             finProb Ω w (fun n => (X n, Y n) = uv) *
              Real.log (1 / finProb Ω w (fun n => Y n = uv.2))) =
            finProb Ω w (fun n => (X n, Y n) = uv) *
              (Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)) -
               Real.log (1 / finProb Ω w (fun n => X n = uv.1)) -
               Real.log (1 / finProb Ω w (fun n => Y n = uv.2))) := by ring
          rw [hdist, hlog]
          linarith [hstep, hmul_eq]
      _ = (∑ uv ∈ PXY, finProb Ω w (fun n => X n = uv.1) * finProb Ω w (fun n => Y n = uv.2)) -
            ∑ uv ∈ PXY, finProb Ω w (fun n => (X n, Y n) = uv) := Finset.sum_sub_distrib _ _
      _ ≤ (∑ uv ∈ (Ω.image X) ×ˢ (Ω.image Y),
            finProb Ω w (fun n => X n = uv.1) * finProb Ω w (fun n => Y n = uv.2)) - 1 := by
          have hsub : PXY ⊆ (Ω.image X) ×ˢ (Ω.image Y) := by
            intro uv huv
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp huv
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem X hn, Finset.mem_image_of_mem Y hn⟩
          have hsum1 : ∑ uv ∈ PXY, finProb Ω w (fun n => (X n, Y n) = uv) = 1 := by
            have hPeq : PXY = @Finset.image ℕ (α × β) (Classical.decEq _) (fun n => (X n, Y n)) Ω := by
              ext uv; simp [PXY]
            rw [hPeq, finProb_sum_image, hsum]
          rw [hsum1]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun uv : α × β => finProb Ω w (fun n => X n = uv.1) * finProb Ω w (fun n => Y n = uv.2))
            hsub (fun uv _ _ => by
              unfold finProb
              exact mul_nonneg (Finset.sum_nonneg (fun n hn => (hw n (Finset.mem_filter.mp hn).1).le))
                (Finset.sum_nonneg (fun n hn => (hw n (Finset.mem_filter.mp hn).1).le)))
          linarith
      _ = 0 := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum, finProb_sum_image, finProb_sum_image, hsum]
          ring
  linarith

theorem finEntropy_pair_eq_add_cond {α β : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ}
    {X : ℕ → α} {Y : ℕ → β} (hw : ∀ n ∈ Ω, 0 < w n) :
    finEntropy Ω w (fun n => (X n, Y n)) =
      finEntropy Ω w Y +
        ∑ y ∈ Ω.image Y, finProb Ω w (fun n => Y n = y) *
          finEntropy (Ω.filter (fun n => Y n = y))
            (fun n => w n / finProb Ω w (fun n => Y n = y)) X := by
  set PXY := Ω.image (fun n => (X n, Y n))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := PXY) (t := Ω.image Y) (g := Prod.snd)
    (f := fun uv => finProb Ω w (fun n => (X n, Y n) = uv) *
      Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)))
    (fun uv huv => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp huv
      exact Finset.mem_image_of_mem Y hn)
  have hPXY : finEntropy Ω w (fun n => (X n, Y n)) =
      ∑ uv ∈ PXY, finProb Ω w (fun n => (X n, Y n) = uv) *
        Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)) := by
    unfold finEntropy
    congr 1; ext uv; simp [PXY]
  rw [hPXY, ← hfib]
  unfold finEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  set py := finProb Ω w (fun n => Y n = y)
  have hpy : 0 < py := finProb_pos_of_mem_image hw hy
  set Ωy := Ω.filter (fun n => Y n = y)
  have hbij : ∑ uv ∈ PXY.filter (fun uv => uv.2 = y),
      finProb Ω w (fun n => (X n, Y n) = uv) *
        Real.log (1 / finProb Ω w (fun n => (X n, Y n) = uv)) =
      ∑ u ∈ Ωy.image X,
        finProb Ω w (fun n => (X n, Y n) = (u, y)) *
          Real.log (1 / finProb Ω w (fun n => (X n, Y n) = (u, y))) := by
    symm
    refine Finset.sum_nbij (fun u => (u, y)) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
      simp only [Ωy, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨n, hn.1, by simp [hn.2]⟩, rfl⟩
    · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
    · intro uv huv
      rw [Finset.mem_coe, Finset.mem_filter] at huv
      obtain ⟨n, hn, hEq⟩ := Finset.mem_image.mp huv.1
      refine ⟨uv.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, ?_, ?_⟩), ?_⟩
      · simp only [Ωy, Finset.mem_filter]
        exact ⟨hn, by rw [← huv.2]; exact congrArg Prod.snd hEq⟩
      · exact congrArg Prod.fst hEq
      · exact Prod.ext rfl huv.2.symm
    · intro _ _; rfl
  rw [hbij]
  have hmarg : ∑ u ∈ Ωy.image X, finProb Ω w (fun n => (X n, Y n) = (u, y)) = py := by
    have heq : ∀ u, finProb Ω w (fun n => (X n, Y n) = (u, y)) =
        finProb Ωy w (fun n => X n = u) := by
      intro u
      unfold finProb
      congr 1; ext n
      simp only [Ωy, Finset.mem_filter, Prod.mk.injEq]
      tauto
    simp_rw [heq]
    rw [finProb_sum_image]
    rfl
  rw [Finset.mul_sum]
  have hfirst : py * Real.log (1 / py) =
      ∑ u ∈ Ωy.image X, finProb Ω w (fun n => (X n, Y n) = (u, y)) * Real.log (1 / py) := by
    rw [← Finset.sum_mul, hmarg]
  rw [hfirst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hpc : finProb Ωy (fun n => w n / py) (fun n => X n = u) =
      finProb Ω w (fun n => (X n, Y n) = (u, y)) / py := by
    unfold finProb
    rw [← Finset.sum_div]
    congr 1
    congr 1; ext n
    simp only [Ωy, Finset.mem_filter, Prod.mk.injEq]
    tauto
  rw [hpc]
  have hp_pos : 0 < finProb Ω w (fun n => (X n, Y n) = (u, y)) := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    simp only [Ωy, Finset.mem_filter] at hn
    exact finProb_pos_of_mem_image (X := fun n => (X n, Y n)) hw
      (by simp only [Finset.mem_image]; exact ⟨n, hn.1, by simp [hn.2]⟩)
  have hlog : Real.log (1 / finProb Ω w (fun n => (X n, Y n) = (u, y))) =
      Real.log (1 / py) + Real.log (1 / (finProb Ω w (fun n => (X n, Y n) = (u, y)) / py)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    have := hpy.ne'
    have := hp_pos.ne'
    field_simp
  rw [hlog]
  have := hpy.ne'
  field_simp

theorem finEntropy_le_pair_left {α β : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ}
    {X : ℕ → α} {Y : ℕ → β} (hw : ∀ n ∈ Ω, 0 < w n) :
    finEntropy Ω w X ≤ finEntropy Ω w (fun n => (X n, Y n)) := by
  have hswap : finEntropy Ω w (fun n => (X n, Y n)) = finEntropy Ω w (fun n => (Y n, X n)) := by
    symm
    have hfun : (fun n => (Y n, X n)) = Prod.swap ∘ (fun n => (X n, Y n)) := rfl
    rw [hfun]
    exact finEntropy_comp_eq Prod.swap (fun _ _ _ _ h => Prod.swap_injective h)
  rw [hswap, finEntropy_pair_eq_add_cond hw]
  have hnn : 0 ≤ ∑ x ∈ Ω.image X, finProb Ω w (fun n => X n = x) *
      finEntropy (Ω.filter (fun n => X n = x))
        (fun n => w n / finProb Ω w (fun n => X n = x)) Y := by
    refine Finset.sum_nonneg (fun x hx => ?_)
    have hpx := finProb_pos_of_mem_image hw hx
    refine mul_nonneg hpx.le (finEntropy_nonneg ?_ ?_)
    · intro n hn
      exact div_pos (hw n (Finset.mem_filter.mp hn).1) hpx
    · rw [← Finset.sum_div]
      exact div_self hpx.ne'
  linarith

theorem finCondEntropy_pair_le {α β γ : Type*} {Ω : Finset ℕ} {w : ℕ → ℝ}
    {X : ℕ → α} {Y : ℕ → β} {Z : ℕ → γ} (hw : ∀ n ∈ Ω, 0 < w n) :
    finEntropy Ω w (fun n => ((X n, Y n), Z n)) - finEntropy Ω w Z ≤
      (finEntropy Ω w (fun n => (X n, Z n)) - finEntropy Ω w Z) +
        (finEntropy Ω w (fun n => (Y n, Z n)) - finEntropy Ω w Z) := by
  rw [finEntropy_pair_eq_add_cond (X := fun n => (X n, Y n)) (Y := Z) hw,
      finEntropy_pair_eq_add_cond (X := X) (Y := Z) hw,
      finEntropy_pair_eq_add_cond (X := Y) (Y := Z) hw]
  simp only [add_sub_cancel_left]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun z hz => ?_)
  have hpz := finProb_pos_of_mem_image hw hz
  have hsub := finEntropy_pair_le (Ω := Ω.filter (fun n => Z n = z))
    (w := fun n => w n / finProb Ω w (fun n => Z n = z)) (X := X) (Y := Y)
    (fun n hn => div_pos (hw n (Finset.mem_filter.mp hn).1) hpz)
    (by rw [← Finset.sum_div]; exact div_self hpz.ne')
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hsub hpz.le

theorem logEntropy_eq_finEntropy {α : Type*} {x ω : ℝ} (hW : 0 < logWeight x ω) (X : ℕ → α) :
    logEntropy x ω X = finEntropy (logInterval x ω) (fun n => (1 / (n : ℝ)) / logWeight x ω) X := by
  unfold logEntropy finEntropy
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hpeq : logProb x ω (fun n => X n = u) =
      finProb (logInterval x ω) (fun n => (1 / (n : ℝ)) / logWeight x ω) (fun n => X n = u) := by
    unfold logProb finProb
    rw [Finset.sum_div]
  rw [hpeq]

theorem logWeight_weights_pos {x ω : ℝ} (hW : 0 < logWeight x ω) :
    ∀ n ∈ logInterval x ω, 0 < (1 / (n : ℝ)) / logWeight x ω := by
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  positivity

theorem logWeight_weights_sum {x ω : ℝ} (hW : 0 < logWeight x ω) :
    ∑ n ∈ logInterval x ω, (1 / (n : ℝ)) / logWeight x ω = 1 := by
  rw [← Finset.sum_div]
  exact div_self hW.ne'

theorem negMulLog_uniform_diff {α : Type*} {S : Finset α} {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p q : α → ℝ,
        (∀ u ∈ S, 0 ≤ p u ∧ p u ≤ 1 ∧ 0 ≤ q u ∧ q u ≤ 1) →
        (∀ u ∈ S, |p u - q u| ≤ δ) →
        |∑ u ∈ S, Real.negMulLog (p u) - ∑ u ∈ S, Real.negMulLog (q u)| ≤ τ := by
  by_cases hS : S.card = 0
  · refine ⟨1, zero_lt_one, fun p q _ _ => ?_⟩
    rw [Finset.card_eq_zero.mp hS]
    simp [hτ.le]
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (τ / (S.card : ℝ)) (div_pos hτ hScard_pos)
  refine ⟨δ / 2, by positivity, fun p q hbounds hclose => ?_⟩
  rw [← Finset.sum_sub_distrib]
  calc |∑ u ∈ S, (Real.negMulLog (p u) - Real.negMulLog (q u))|
      ≤ ∑ u ∈ S, |Real.negMulLog (p u) - Real.negMulLog (q u)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ S, (τ / (S.card : ℝ)) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hb := hbounds u hu
        have hc : dist (p u) (q u) < δ := by
          rw [Real.dist_eq]
          linarith [hclose u hu]
        have hres := hδ (p u) ⟨hb.1, hb.2.1⟩ (q u) ⟨hb.2.2.1, hb.2.2.2⟩ hc
        rw [Real.dist_eq] at hres
        exact hres.le
    _ = τ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hScard_pos.ne']

theorem negMulLog_uniform_diff_by_card (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {α : Type*} (S : Finset α), S.card ≤ N →
        ∀ p q : α → ℝ,
          (∀ u ∈ S, 0 ≤ p u ∧ p u ≤ 1 ∧ 0 ≤ q u ∧ q u ≤ 1) →
          (∀ u ∈ S, |p u - q u| ≤ δ) →
          |∑ u ∈ S, Real.negMulLog (p u) - ∑ u ∈ S, Real.negMulLog (q u)| ≤ τ := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (τ / ((N : ℝ) + 1)) (div_pos hτ hNpos)
  refine ⟨δ / 2, by positivity, fun S hSN p q hbounds hclose => ?_⟩
  rw [← Finset.sum_sub_distrib]
  calc |∑ u ∈ S, (Real.negMulLog (p u) - Real.negMulLog (q u))|
      ≤ ∑ u ∈ S, |Real.negMulLog (p u) - Real.negMulLog (q u)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ S, (τ / ((N : ℝ) + 1)) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hb := hbounds u hu
        have hc : dist (p u) (q u) < δ := by
          rw [Real.dist_eq]
          linarith [hclose u hu]
        have hres := hδ (p u) ⟨hb.1, hb.2.1⟩ (q u) ⟨hb.2.2.1, hb.2.2.2⟩ hc
        rw [Real.dist_eq] at hres
        exact hres.le
    _ = (S.card : ℝ) * (τ / ((N : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * (τ / ((N : ℝ) + 1)) := by
        have hle : (S.card : ℝ) ≤ (N : ℝ) + 1 := by
          have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSN
          linarith
        gcongr
    _ = τ := mul_div_cancel₀ _ hNpos.ne'

/-- Divergent sum lower bound via MVT on log(log(log t)). -/
theorem mvt_logloglog_step {t : ℝ} (ht : 30 ≤ t) :
    Real.log (Real.log (Real.log (t + 1))) - Real.log (Real.log (Real.log t)) ≤
      1 / (t * Real.log t * Real.log (Real.log t)) := by
  have hexp1_lt3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hexp3_lt30 : Real.exp 3 < 30 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    have hpos := Real.exp_pos 1
    nlinarith
  have hprops : ∀ c : ℝ, 30 ≤ c →
      0 < c ∧ 3 < Real.log c ∧ Real.exp 1 < Real.log c ∧ 1 < Real.log (Real.log c) := by
    intro c hc
    have hcpos : 0 < c := by linarith
    have hlogc : 3 < Real.log c := by
      have := Real.log_lt_log (Real.exp_pos 3) (lt_of_lt_of_le hexp3_lt30 hc)
      rwa [Real.log_exp] at this
    have hlogc_e : Real.exp 1 < Real.log c := lt_trans hexp1_lt3 hlogc
    have hlog2c : 1 < Real.log (Real.log c) := by
      have := Real.log_lt_log (Real.exp_pos 1) hlogc_e
      rwa [Real.log_exp] at this
    exact ⟨hcpos, hlogc, hlogc_e, hlog2c⟩
  have hderiv : ∀ c ∈ Set.Icc t (t + 1),
      HasDerivAt (fun s => Real.log (Real.log (Real.log s)))
        (1 / (c * Real.log c * Real.log (Real.log c))) c := by
    intro c hc
    obtain ⟨hcpos, hlogc, _, hlog2c⟩ := hprops c (le_trans ht hc.1)
    have h1 : HasDerivAt Real.log (c⁻¹) c := Real.hasDerivAt_log hcpos.ne'
    have h2 : HasDerivAt (fun s => Real.log (Real.log s)) (c⁻¹ / Real.log c) c :=
      h1.log (by linarith)
    have h3 : HasDerivAt (fun s => Real.log (Real.log (Real.log s)))
        ((c⁻¹ / Real.log c) / Real.log (Real.log c)) c :=
      h2.log (by linarith)
    convert h3 using 1
    field_simp
  have hcont : ContinuousOn (fun s => Real.log (Real.log (Real.log s))) (Set.Icc t (t + 1)) :=
    fun c hc => (hderiv c hc).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
    (fun s => Real.log (Real.log (Real.log s)))
    (fun s => 1 / (s * Real.log s * Real.log (Real.log s)))
    (by linarith : t < t + 1) hcont
    (fun s hs => hderiv s ⟨hs.1.le, hs.2.le⟩)
  have hslope : Real.log (Real.log (Real.log (t + 1))) - Real.log (Real.log (Real.log t)) =
      1 / (c * Real.log c * Real.log (Real.log c)) := by
    have hden : (t + 1 : ℝ) - t = 1 := by ring
    rw [hden, div_one] at hc_eq
    exact hc_eq.symm
  rw [hslope]
  obtain ⟨htpos, hlogt, _, hlog2t⟩ := hprops t ht
  obtain ⟨hcpos, hlogc, _, hlog2c⟩ := hprops c (le_trans ht hc_mem.1.le)
  have h1 : Real.log t ≤ Real.log c := Real.log_le_log htpos hc_mem.1.le
  have h2 : Real.log (Real.log t) ≤ Real.log (Real.log c) := Real.log_le_log (by linarith) h1
  have hprod : t * Real.log t * Real.log (Real.log t) ≤ c * Real.log c * Real.log (Real.log c) := by
    have h12 : t * Real.log t ≤ c * Real.log c :=
      mul_le_mul hc_mem.1.le h1 (by linarith) hcpos.le
    exact mul_le_mul h12 h2 (by linarith) (by positivity)
  exact one_div_le_one_div_of_le (by positivity) hprod

theorem sum_inv_logloglog_ge {J₀ J : ℕ} (hJ₀ : 30 ≤ J₀) (hJJ : J₀ ≤ J) :
    Real.log (Real.log (Real.log ((J : ℝ) + 2))) - Real.log (Real.log (Real.log ((J₀ : ℝ) + 2))) ≤
      ∑ j ∈ Finset.Ico J₀ J,
        1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) * Real.log (Real.log ((j : ℝ) + 2))) := by
  induction J, hJJ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hstep := mvt_logloglog_step (t := (k : ℝ) + 2) (by
      have : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hJ₀ hk)
      linarith)
    have hcast : ((k + 1 : ℕ) : ℝ) + 2 = ((k : ℝ) + 2) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- Recursive scale sequence for Lemma 3.2. -/
noncomputable def entScale (a H_minus C₀ : ℕ) : ℕ → ℕ
  | 0 => a * H_minus
  | j + 1 =>
    let H := entScale a H_minus C₀ j
    H * ⌊(C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))⌋₊

theorem entScale_props {a H_minus C₀ : ℕ} (ha : 1 ≤ a)
    (hHm : Real.exp (Real.exp (Real.exp 1)) ≤ (H_minus : ℝ)) (hC₀ : 2 ≤ C₀) :
    ∀ j : ℕ, H_minus ≤ entScale a H_minus C₀ j ∧ a ∣ entScale a H_minus C₀ j ∧
      Real.exp (Real.exp (Real.exp 1)) ≤ (entScale a H_minus C₀ j : ℝ) ∧
      entScale a H_minus C₀ j ≤ entScale a H_minus C₀ (j + 1) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
    have := Real.add_one_le_exp (Real.exp 1); linarith
  have hlog3_ge : ∀ H : ℕ, Real.exp (Real.exp (Real.exp 1)) ≤ (H : ℝ) →
      1 ≤ Real.log (Real.log (Real.log (H : ℝ))) ∧
      Real.exp 1 ≤ Real.log (Real.log (H : ℝ)) ∧
      Real.exp (Real.exp 1) ≤ Real.log (H : ℝ) := by
    intro H hH
    have h1 : Real.exp (Real.exp 1) ≤ Real.log (H : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hH
      rwa [Real.log_exp] at this
    have h2 : Real.exp 1 ≤ Real.log (Real.log (H : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 : 1 ≤ Real.log (Real.log (Real.log (H : ℝ))) := by
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    exact ⟨h3, h2, h1⟩
  have hk_ge2 : ∀ H : ℕ, Real.exp (Real.exp (Real.exp 1)) ≤ (H : ℝ) →
      2 ≤ ⌊(C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))⌋₊ := by
    intro H hH
    obtain ⟨h3, _, h1⟩ := hlog3_ge H hH
    have h3H : (3 : ℝ) ≤ Real.log (H : ℝ) := le_trans he2 h1
    have hC₀' : (2 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
    have hprod : (2 : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) := by
      have h12 : (2 : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) := by nlinarith
      nlinarith
    exact Nat.le_floor hprod
  intro j
  induction j with
  | zero =>
    have h0 : entScale a H_minus C₀ 0 = a * H_minus := rfl
    have hge : H_minus ≤ a * H_minus := Nat.le_mul_of_pos_left H_minus ha
    have hgeR : Real.exp (Real.exp (Real.exp 1)) ≤ ((a * H_minus : ℕ) : ℝ) :=
      le_trans hHm (by exact_mod_cast hge)
    have hk := hk_ge2 (a * H_minus) hgeR
    refine ⟨by rw [h0]; exact hge, by rw [h0]; exact dvd_mul_right a H_minus,
      by rw [h0]; exact hgeR, ?_⟩
    change a * H_minus ≤ (a * H_minus) *
      ⌊(C₀ : ℝ) * Real.log ((a * H_minus : ℕ) : ℝ) *
        Real.log (Real.log (Real.log ((a * H_minus : ℕ) : ℝ)))⌋₊
    exact Nat.le_mul_of_pos_right _ (by omega)
  | succ j ih =>
    rcases ih with ⟨hge, hdvd, hgeR, hmono⟩
    set H := entScale a H_minus C₀ j
    set k := ⌊(C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))⌋₊
    have hHnext : entScale a H_minus C₀ (j + 1) = H * k := rfl
    have hk2 : 2 ≤ k := hk_ge2 H hgeR
    have hH_le_Hk : H ≤ H * k := Nat.le_mul_of_pos_right H (by omega)
    have hHk_geR : Real.exp (Real.exp (Real.exp 1)) ≤ ((H * k : ℕ) : ℝ) :=
      le_trans hgeR (by exact_mod_cast hH_le_Hk)
    have hk_next : 2 ≤ ⌊(C₀ : ℝ) * Real.log ((H * k : ℕ) : ℝ) *
        Real.log (Real.log (Real.log ((H * k : ℕ) : ℝ)))⌋₊ := hk_ge2 (H * k) hHk_geR
    refine ⟨le_trans hge hH_le_Hk, dvd_mul_of_dvd_left hdvd k, hHk_geR, ?_⟩
    change H * k ≤ (H * k) *
      ⌊(C₀ : ℝ) * Real.log ((H * k : ℕ) : ℝ) *
        Real.log (Real.log (Real.log ((H * k : ℕ) : ℝ)))⌋₊
    exact Nat.le_mul_of_pos_right _ (by omega)

theorem entScale_log_upper {a H_minus C₀ : ℕ} (ha : 1 ≤ a)
    (hHm : Real.exp (Real.exp (Real.exp 1)) ≤ (H_minus : ℝ)) (hC₀ : 2 ≤ C₀) :
    ∃ B : ℝ, 10 ≤ B ∧
      ∀ j : ℕ, Real.log (entScale a H_minus C₀ j : ℝ) ≤ B * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 3) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
    have := Real.add_one_le_exp (Real.exp 1); linarith
  have hlog3_pos : 1 ≤ Real.log 3 := by
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  set L₀ : ℝ := Real.log ((a * H_minus : ℕ) : ℝ)
  set B : ℝ := max 10 (max L₀ (2 * (Real.log (C₀ : ℝ) + 12)))
  refine ⟨B, le_max_left _ _, ?_⟩
  have hB10 : 10 ≤ B := le_max_left _ _
  have hBL₀ : L₀ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBC₀ : 2 * (Real.log (C₀ : ℝ) + 12) ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one]
    change L₀ ≤ B * Real.log 3
    have hL₀_pos : 0 ≤ L₀ := Real.log_nonneg (by
      have : 1 ≤ a * H_minus := Nat.mul_pos ha (by
        have hpos : (1 : ℝ) ≤ (H_minus : ℝ) := by
          have := Real.add_one_le_exp (Real.exp (Real.exp 1)); linarith
        exact_mod_cast hpos)
      exact_mod_cast this)
    nlinarith
  | succ j ih =>
    obtain ⟨_, _, hHgeR, _⟩ := entScale_props ha hHm hC₀ j
    set H := entScale a H_minus C₀ j
    have hHlog_ge : 3 ≤ Real.log (H : ℝ) := by
      have h1 : Real.exp (Real.exp 1) ≤ Real.log (H : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hHgeR; rwa [Real.log_exp] at this
      linarith
    have hHpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hHgeR
    have hlog2H_ge : 1 ≤ Real.log (Real.log (H : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (H : ℝ) := by
        have h1 : Real.exp (Real.exp 1) ≤ Real.log (H : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) hHgeR; rwa [Real.log_exp] at this
        have := Real.add_one_le_exp (Real.exp 1)
        linarith
      have := Real.log_le_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at this
    have hlog3H_le : Real.log (Real.log (Real.log (H : ℝ))) ≤ Real.log (H : ℝ) := by
      have h1 : Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      have h2 : Real.log (Real.log (Real.log (H : ℝ))) ≤ Real.log (Real.log (H : ℝ)) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      linarith
    set k := ⌊(C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))⌋₊
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have h3 : 1 ≤ Real.log (Real.log (Real.log (H : ℝ))) := by
        have h1 : Real.exp (Real.exp 1) ≤ Real.log (H : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) hHgeR; rwa [Real.log_exp] at this
        have h2 : Real.exp 1 ≤ Real.log (Real.log (H : ℝ)) := by
          have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
        have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
      have hC₀' : (2 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
      have h12 : (1 : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) := by nlinarith
      have h123 : (1 : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) := by
        nlinarith
      have : 1 ≤ k := Nat.le_floor h123
      positivity
    have hk_le : (k : ℝ) ≤ (C₀ : ℝ) * (Real.log (H : ℝ)) ^ 2 := by
      have hfl : (k : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) :=
        Nat.floor_le (by
          have : 0 ≤ Real.log (Real.log (Real.log (H : ℝ))) := Real.log_nonneg hlog2H_ge
          positivity)
      have hC₀pos : (0 : ℝ) ≤ (C₀ : ℝ) := by positivity
      calc (k : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) := hfl
        _ ≤ (C₀ : ℝ) * Real.log (H : ℝ) * Real.log (H : ℝ) := by gcongr
        _ = (C₀ : ℝ) * (Real.log (H : ℝ)) ^ 2 := by ring
    have hlog_next : Real.log (entScale a H_minus C₀ (j + 1) : ℝ) ≤
        Real.log (H : ℝ) + Real.log (C₀ : ℝ) + 2 * Real.log (Real.log (H : ℝ)) := by
      change Real.log ((H * k : ℕ) : ℝ) ≤ _
      rw [Nat.cast_mul, Real.log_mul hHpos.ne' hk_pos.ne']
      have hlogk : Real.log (k : ℝ) ≤ Real.log ((C₀ : ℝ) * (Real.log (H : ℝ)) ^ 2) :=
        Real.log_le_log hk_pos hk_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlogk
      push_cast at hlogk
      linarith
    have hlogH_le : Real.log (H : ℝ) ≤ B * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 3) := ih
    have hlogj3_ge1 : 1 ≤ Real.log ((j : ℝ) + 3) :=
      le_trans hlog3_pos (Real.log_le_log (by norm_num) (by linarith))
    have hlog_logH : Real.log (Real.log (H : ℝ)) ≤
        Real.log B + 2 * Real.log ((j : ℝ) + 3) := by
      have h1 : Real.log (Real.log (H : ℝ)) ≤
          Real.log (B * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 3)) :=
        Real.log_le_log (by linarith) hlogH_le
      have h2 : Real.log (B * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 3)) =
          Real.log B + Real.log ((j : ℝ) + 1) + Real.log (Real.log ((j : ℝ) + 3)) := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by positivity)]
      have h3 : Real.log ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 3) :=
        Real.log_le_log (by positivity) (by linarith)
      have h4 : Real.log (Real.log ((j : ℝ) + 3)) ≤ Real.log ((j : ℝ) + 3) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      linarith
    have h2logB : 2 * Real.log B ≤ B / 2 + 4 := by
      have h1 : Real.log (B / 4) ≤ B / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log B = Real.log (B / 4) + Real.log 4 := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
      have h3 := real_log_four_le_two
      linarith
    have hlog_step : Real.log (C₀ : ℝ) + 2 * Real.log (Real.log (H : ℝ)) ≤
        B * Real.log ((j : ℝ) + 4) := by
      have hlog4_ge : Real.log ((j : ℝ) + 3) ≤ Real.log ((j : ℝ) + 4) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog4_ge1 : 1 ≤ Real.log ((j : ℝ) + 4) := le_trans hlogj3_ge1 hlog4_ge
      have hcoeff : Real.log (C₀ : ℝ) + 2 * Real.log B + 4 ≤ B := by linarith
      have hC₀_nn : 0 ≤ Real.log (C₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C₀ by omega))
      have hB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
      calc Real.log (C₀ : ℝ) + 2 * Real.log (Real.log (H : ℝ))
          ≤ Real.log (C₀ : ℝ) + 2 * Real.log B + 4 * Real.log ((j : ℝ) + 3) := by linarith
        _ ≤ (Real.log (C₀ : ℝ) + 2 * Real.log B + 4) * Real.log ((j : ℝ) + 4) := by nlinarith
        _ ≤ B * Real.log ((j : ℝ) + 4) := by nlinarith
    have hcast : (((j + 1 : ℕ) : ℝ) + 1) * Real.log (((j + 1 : ℕ) : ℝ) + 3) =
        ((j : ℝ) + 1) * Real.log ((j : ℝ) + 4) + Real.log ((j : ℝ) + 4) := by
      push_cast; ring
    rw [mul_assoc, hcast, mul_add, ← mul_assoc]
    have hlog_mono : B * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 3) ≤
        B * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 4) := by
      have : Real.log ((j : ℝ) + 3) ≤ Real.log ((j : ℝ) + 4) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
theorem prove_claim_2 : claim_2 := by
  intro a ha ε hε
  -- Choose H_minus₀ so that log(log(log H)) >= 1
  set H_minus₀ : ℕ := ⌈Real.exp (Real.exp (Real.exp 1))⌉₊ + 30
  refine ⟨H_minus₀, ?_⟩
  intro H_minus hHm
  have hHm_exp : Real.exp (Real.exp (Real.exp 1)) ≤ (H_minus : ℝ) := by
    have h1 : Real.exp (Real.exp (Real.exp 1)) ≤ (⌈Real.exp (Real.exp (Real.exp 1))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp (Real.exp 1))⌉₊ : ℝ) ≤ (H_minus : ℝ) := by
      exact_mod_cast (show ⌈Real.exp (Real.exp (Real.exp 1))⌉₊ ≤ H_minus by omega)
    linarith
  set C₀ : ℕ := ⌈4 * (Real.log 4 * ε ^ 2 + 1)⌉₊ + 2
  have hC₀_ge2 : 2 ≤ C₀ := by omega
  have hC₀_bound : 4 * (Real.log 4 * ε ^ 2 + 1) ≤ (C₀ : ℝ) := by
    have h1 : 4 * (Real.log 4 * ε ^ 2 + 1) ≤ (⌈4 * (Real.log 4 * ε ^ 2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * (Real.log 4 * ε ^ 2 + 1)⌉₊ : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast (show _ ≤ C₀ by omega)
    linarith
  obtain ⟨B, hB10, hB_bound⟩ := entScale_log_upper ha hHm_exp hC₀_ge2
  -- Entropy rate upper bound for X_H
  set M_ent : ℝ := 2 * Real.log ((latticeBox ε).card : ℝ)
  have hM_nn : 0 ≤ M_ent := by
    have h1 : 1 ≤ (latticeBox ε).card := (latticeBox_nonempty ε).card_pos
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast h1))
  -- Choose J₀ large enough so that B * (j+1) * log(j+3) <= (j+2)^3 and log(log(j+2)) >= 1
  set J₀ : ℕ := ⌈B⌉₊ + 30
  have hJ₀_ge30 : 30 ≤ J₀ := by omega
  -- Choose J large enough so that the divergent sum exceeds M_ent
  set target : ℝ := Real.log (Real.log (Real.log ((J₀ : ℝ) + 2))) + 12 * B * (M_ent + 1)
  set J : ℕ := ⌈Real.exp (Real.exp (Real.exp (max target 1)))⌉₊ + J₀ + 30
  have hJJ : J₀ ≤ J := by omega
  set H_plus₀ : ℕ := entScale a H_minus C₀ J
  refine ⟨H_plus₀, ?_⟩
  intro H_plus hHp
  -- Choose A₀ depending on a, ε, H_minus, H_plus
  -- Upper bound on cardinality of ambient space (Fin 2 × Fin H → latticeBox ε) × ZMod (primeProd ε H)
  -- for all H ≤ H_plus
  set P_max : ℕ := ∏ H ∈ Finset.Icc 0 H_plus, primeProd ε H
  set N_amb : ℕ := ((latticeBox ε).card ^ (2 * H_plus)) * (P_max + 1)
  have hHp_pos : 1 ≤ H_plus := by
    have h0 := (entScale_props ha hHm_exp hC₀_ge2 J).1
    have hHm1 : 1 ≤ H_minus := by omega
    omega
  set τ : ℝ := 1 / (4 * (H_plus : ℝ))
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := negMulLog_uniform_diff_by_card N_amb hτ_pos
  obtain ⟨A₁, hA₁, haff⟩ := affine_invariance_expect H_plus hHp_pos 1 zero_le_one δ_u hδ_u_pos
  refine ⟨max A₁ (Real.exp 4), le_trans hA₁ (le_max_left _ _), ?_⟩
  intro A hA x ω hAω hωx hxlog g g_round hg hgr
  have hexp4 : Real.exp 4 ≤ A := le_trans (le_max_right _ _) hA
  have hA_ge1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  obtain ⟨_, _, hW_ge2⟩ := logWeight_ge_half_log hexp4 hAω hωx hxlog
  have hW_pos : 0 < logWeight x ω := by linarith
  -- Suppose for contradiction that every H_j violates the desired mutual information bound
  by_contra hcontra
  push_neg at hcontra
  -- Helper: key entropy decrement inequality for any j < J
  have hdecr : ∀ j : ℕ, j < J →
      logEntropy x ω (XVec a (entScale a H_minus C₀ (j + 1)) g_round) /
        (entScale a H_minus C₀ (j + 1) : ℝ) ≤
      logEntropy x ω (XVec a (entScale a H_minus C₀ j) g_round) /
        (entScale a H_minus C₀ j : ℝ) -
      1 / (2 * Real.log (entScale a H_minus C₀ j : ℝ) *
        Real.log (Real.log (Real.log (entScale a H_minus C₀ j : ℝ)))) := by
    intro j hj
    set H := entScale a H_minus C₀ j
    set k := ⌊(C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))⌋₊
    have hHnext_eq : entScale a H_minus C₀ (j + 1) = H * k := rfl
    obtain ⟨hH_lo, ha_dvd_H, hH_exp, _⟩ := entScale_props ha hHm_exp hC₀_ge2 j
    have hmono_le : ∀ i₁ i₂ : ℕ, i₁ ≤ i₂ → entScale a H_minus C₀ i₁ ≤ entScale a H_minus C₀ i₂ := by
      intro i₁ i₂ hi
      induction i₂, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact le_trans ih (entScale_props ha hHm_exp hC₀_ge2 m).2.2.2
    have hHk_le_Hp : H * k ≤ H_plus :=
      le_trans (hmono_le (j + 1) J (by omega)) hHp
    have hH_le_Hp : H ≤ H_plus := le_trans (hmono_le j J (by omega)) hHp
    have hH_pos : 1 ≤ H := by
      have : 1 ≤ H_minus := by omega
      omega
    have hlogH_ge : Real.exp (Real.exp 1) ≤ Real.log (H : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hH_exp; rwa [Real.log_exp] at this
    have hlog2H_ge : Real.exp 1 ≤ Real.log (Real.log (H : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) hlogH_ge; rwa [Real.log_exp] at this
    have hlog3H_ge : 1 ≤ Real.log (Real.log (Real.log (H : ℝ))) := by
      have := Real.log_le_log (Real.exp_pos _) hlog2H_ge; rwa [Real.log_exp] at this
    have hlogH_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogH_ge
    have hlog3H_pos : 0 < Real.log (Real.log (Real.log (H : ℝ))) := by linarith
    have hk_ge2 : 2 ≤ k := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
        have := Real.add_one_le_exp (Real.exp 1); linarith
      have h3H : (3 : ℝ) ≤ Real.log (H : ℝ) := le_trans he2 hlogH_ge
      have hC₀' : (2 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_ge2
      have h12 : (2 : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) := by nlinarith
      have h123 : (2 : ℝ) ≤ (C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) := by
        nlinarith
      exact Nat.le_floor (by exact_mod_cast h123)
    have hk_ge_half : ((C₀ : ℝ) / 2) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) ≤ (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one
        ((C₀ : ℝ) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))))
      have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      linarith
    -- Approximate translation invariance for shifted block X_{mH, (m+1)H}
    have hshift : ∀ m : ℕ, m * H ≤ H_plus →
        logEntropy x ω (fun n => (XVec a H g_round (n + m * (H / a)), YMod ε H n)) ≤
          logEntropy x ω (fun n => (XVec a H g_round n, YMod ε H n)) + τ := by
      intro m hmH
      set s := m * (H / a)
      have hs_le : s ≤ H_plus := by
        have h1 : H / a ≤ H := Nat.div_le_self H a
        exact le_trans (Nat.mul_le_mul_left m h1) hmH
      -- Bijection (u, y) ↦ (u, y + s) shows entropy with YMod n equals entropy with YMod (n + s)
      set Ω := logInterval x ω
      set w : ℕ → ℝ := fun n => (1 / (n : ℝ)) / logWeight x ω
      have hw_pos := logWeight_weights_pos hW_pos
      have hw_sum := logWeight_weights_sum hW_pos
      rw [logEntropy_eq_finEntropy hW_pos, logEntropy_eq_finEntropy hW_pos]
      have hcomp :
          finEntropy Ω w (fun n => (XVec a H g_round (n + s), YMod ε H n)) =
          finEntropy Ω w (fun n => (XVec a H g_round (n + s), YMod ε H (n + s))) := by
        symm
        let f : (Fin 2 × Fin H → ℂ) × ZMod (primeProd ε H) →
            (Fin 2 × Fin H → ℂ) × ZMod (primeProd ε H) :=
          fun uy => (uy.1, uy.2 + (s : ZMod (primeProd ε H)))
        have hf_inj : Function.Injective f := by
          intro p₁ p₂ hp
          simp only [f, Prod.mk.injEq] at hp
          exact Prod.ext hp.1 (add_right_cancel hp.2)
        have hfun : (fun n => (XVec a H g_round (n + s), YMod ε H (n + s))) =
            f ∘ (fun n => (XVec a H g_round (n + s), YMod ε H n)) := by
          ext n : 1
          simp [f, YMod, Nat.cast_add]
        rw [hfun]
        exact finEntropy_comp_eq f (fun u₁ _ u₂ _ h => hf_inj h)
      rw [hcomp]
      -- Ambient finite set S = (Fin 2 × Fin H → latticeBox ε) × ZMod (primeProd ε H)
      set S_vec : Finset (Fin 2 × Fin H → ℂ) := Fintype.piFinset (fun _ : Fin 2 × Fin H => latticeBox ε)
      set S : Finset ((Fin 2 × Fin H → ℂ) × ZMod (primeProd ε H)) := S_vec ×ˢ Finset.univ
      have hsub1 : ∀ n ∈ Ω, (XVec a H g_round (n + s), YMod ε H (n + s)) ∈ S := by
        intro n _
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        rw [Fintype.mem_piFinset]
        intro ij
        have hpos_idx : 1 ≤ a * (n + s) + (ij.2.val + 1) := by omega
        exact nearestLattice_mem_box hε (hg ij.1 _ hpos_idx) (hgr ij.1 _ hpos_idx)
      have hsub2 : ∀ n ∈ Ω, (XVec a H g_round n, YMod ε H n) ∈ S := by
        intro n _
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        rw [Fintype.mem_piFinset]
        intro ij
        have hpos_idx : 1 ≤ a * n + (ij.2.val + 1) := by omega
        exact nearestLattice_mem_box hε (hg ij.1 _ hpos_idx) (hgr ij.1 _ hpos_idx)
      have hScard : S.card ≤ N_amb := by
        simp only [S, S_vec, N_amb, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
        have h1 : (latticeBox ε).card ^ (2 * H) ≤ (latticeBox ε).card ^ (2 * H_plus) :=
          Nat.pow_le_pow_right (latticeBox_nonempty ε).card_pos (by omega)
        have h2 : primeProd ε H ≤ P_max + 1 := by
          have hdvd : primeProd ε H ∣ P_max :=
            Finset.dvd_prod_of_mem (fun t => primeProd ε t)
              (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hH_le_Hp⟩)
          have hPmax_pos : 0 < P_max := Finset.prod_pos (fun t _ => primeProd_pos ε t)
          exact le_trans (Nat.le_of_dvd hPmax_pos hdvd) (Nat.le_succ _)
        exact Nat.mul_le_mul h1 h2
      rw [finEntropy_eq_sum_negMulLog hw_pos hsub1, finEntropy_eq_sum_negMulLog hw_pos hsub2]
      have hclose : ∀ uy ∈ S,
          |finProb Ω w (fun n => (XVec a H g_round (n + s), YMod ε H (n + s)) = uy) -
           finProb Ω w (fun n => (XVec a H g_round n, YMod ε H n) = uy)| ≤ δ_u := by
        intro uy _
        let X_uy : ℤ → ℂ := fun m =>
          if 0 ≤ m ∧ (XVec a H g_round m.toNat, YMod ε H m.toNat) = uy then (1 : ℂ) else 0
        have hX_uy : ∀ m : ℤ, ‖X_uy m‖ ≤ 1 := by
          intro m; simp only [X_uy]; split_ifs <;> simp
        have hE := haff A hA_ge1 x ω hAω hωx hxlog 1 le_rfl hHp_pos (s : ℤ)
          (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hs_le) X_uy hX_uy
        have hre_lhs :
            (logExpect x ω (fun n => if ((n : ℤ) ≡ (s : ℤ) [ZMOD (1 : ℤ)]) then X_uy (n : ℤ) else 0)).re =
            finProb Ω w (fun n => (XVec a H g_round n, YMod ε H n) = uy) := by
          unfold logExpect finProb
          rw [Complex.div_ofReal_re, Complex.re_sum, Finset.sum_div, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          have hmod : (n : ℤ) ≡ (s : ℤ) [ZMOD (1 : ℤ)] := Int.modEq_one
          simp only [hmod, if_true, X_uy, Nat.cast_nonneg, Int.toNat_natCast, true_and]
          by_cases h : (XVec a H g_round n, YMod ε H n) = uy
          · simp only [h, if_true, mul_one, w]
            have hof : (((1 : ℝ) / (n : ℝ)) : ℂ) = Complex.ofReal ((1 : ℝ) / (n : ℝ)) := by push_cast; rfl
            rw [hof, Complex.ofReal_re]
          · simp [h, w]
        have hre_rhs :
            ((1 / ((1 : ℕ) : ℂ)) * logExpect x ω (fun n => X_uy (((1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ)))).re =
            finProb Ω w (fun n => (XVec a H g_round (n + s), YMod ε H (n + s)) = uy) := by
          unfold logExpect finProb
          simp only [Nat.cast_one, div_one, one_mul]
          rw [Complex.div_ofReal_re, Complex.re_sum, Finset.sum_div, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          have hcast : ((n : ℤ) + (s : ℤ)) = ((n + s : ℕ) : ℤ) := by push_cast; rfl
          simp only [X_uy, hcast, Nat.cast_nonneg, Int.toNat_natCast, true_and]
          by_cases h : (XVec a H g_round (n + s), YMod ε H (n + s)) = uy
          · simp only [h, if_true, mul_one, w]
            have hof : (((1 : ℝ) / (n : ℝ)) : ℂ) = Complex.ofReal ((1 : ℝ) / (n : ℝ)) := by push_cast; rfl
            rw [hof, Complex.ofReal_re]
          · simp [h, w]
        have habs : |finProb Ω w (fun n => (XVec a H g_round (n + s), YMod ε H (n + s)) = uy) -
            finProb Ω w (fun n => (XVec a H g_round n, YMod ε H n) = uy)| =
            |(logExpect x ω (fun n => if ((n : ℤ) ≡ (s : ℤ) [ZMOD (1 : ℤ)]) then X_uy (n : ℤ) else 0) -
              (1 / ((1 : ℕ) : ℂ)) * logExpect x ω (fun n => X_uy (((1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ)))).re| := by
          rw [Complex.sub_re, hre_lhs, hre_rhs, abs_sub_comm]
        rw [habs]
        exact le_trans (Complex.abs_re_le_norm _) hE
      have hdiff := hδ_u S hScard
        (fun uy => finProb Ω w (fun n => (XVec a H g_round (n + s), YMod ε H (n + s)) = uy))
        (fun uy => finProb Ω w (fun n => (XVec a H g_round n, YMod ε H n) = uy))
        (fun uy _ => ⟨finProb_nonneg (fun n hn => (hw_pos n hn).le) _,
          finProb_le_one (fun n hn => (hw_pos n hn).le) hw_sum _,
          finProb_nonneg (fun n hn => (hw_pos n hn).le) _,
          finProb_le_one (fun n hn => (hw_pos n hn).le) hw_sum _⟩)
        hclose
      linarith [(abs_le.mp hdiff).2]
    -- Relative subadditivity induction over m = 1 .. k
    have hiter : ∀ m : ℕ, 1 ≤ m → m * H ≤ H_plus →
        logEntropy x ω (fun n => (XVec a (m * H) g_round n, YMod ε H n)) -
          logEntropy x ω (YMod ε H) ≤
        (m : ℝ) * (logEntropy x ω (fun n => (XVec a H g_round n, YMod ε H n)) -
          logEntropy x ω (YMod ε H)) + (m : ℝ) * τ := by
      intro m hm1
      induction m, hm1 using Nat.le_induction with
      | base =>
        intro _
        have h1eq : logEntropy x ω (fun n => (XVec a (1 * H) g_round n, YMod ε H n)) =
            logEntropy x ω (fun n => (XVec a H g_round n, YMod ε H n)) := by
          generalize h1H : 1 * H = H'
          have : H' = H := by omega
          subst this; rfl
        rw [h1eq]
        simp only [Nat.cast_one, one_mul]
        linarith
      | succ m hm1 ih =>
        intro hmH
        have hmH' : m * H ≤ H_plus := le_trans (Nat.mul_le_mul_right H (Nat.le_succ m)) hmH
        have ih' := ih hmH'
        -- Concatenation bijection: XVec a ((m+1)*H) ↔ (XVec a (m*H), XVec a H (· + m*(H/a)))
        set Ω := logInterval x ω
        set w : ℕ → ℝ := fun n => (1 / (n : ℝ)) / logWeight x ω
        have hw_pos := logWeight_weights_pos hW_pos
        have hconcat_eq :
            logEntropy x ω (fun n => (XVec a ((m + 1) * H) g_round n, YMod ε H n)) =
            logEntropy x ω (fun n => ((XVec a (m * H) g_round n,
              XVec a H g_round (n + m * (H / a))), YMod ε H n)) := by
          rw [logEntropy_eq_finEntropy hW_pos, logEntropy_eq_finEntropy hW_pos]
          let glue : ((Fin 2 × Fin (m * H) → ℂ) × (Fin 2 × Fin H → ℂ)) × ZMod (primeProd ε H) →
              (Fin 2 × Fin ((m + 1) * H) → ℂ) × ZMod (primeProd ε H) :=
            fun p =>
              (fun ij =>
                if hlt : ij.2.val < m * H then
                  p.1.1 (ij.1, ⟨ij.2.val, hlt⟩)
                else
                  p.1.2 (ij.1, ⟨ij.2.val - m * H, by
                    have h1 := ij.2.isLt
                    have h2 : (m + 1) * H = m * H + H := by ring
                    omega⟩),
              p.2)
          have hglue_inj : Function.Injective glue := by
            intro p₁ p₂ hp
            simp only [glue, Prod.mk.injEq] at hp
            rcases hp with ⟨hfun, hy⟩
            refine Prod.ext (Prod.ext ?_ ?_) hy
            · funext ij
              have hlt : ij.2.val < (m + 1) * H := by
                have h1 := ij.2.isLt
                have h2 : (m + 1) * H = m * H + H := by ring
                omega
              have hval := congrFun hfun (ij.1, ⟨ij.2.val, hlt⟩)
              simp only [ij.2.isLt, dite_true] at hval
              exact hval
            · funext ij
              have hlt : m * H + ij.2.val < (m + 1) * H := by
                have h1 := ij.2.isLt
                have h2 : (m + 1) * H = m * H + H := by ring
                omega
              have hval := congrFun hfun (ij.1, ⟨m * H + ij.2.val, hlt⟩)
              have hnot : ¬ (m * H + ij.2.val < m * H) := by omega
              simp only [hnot, dite_false] at hval
              have hsub : m * H + ij.2.val - m * H = ij.2.val := by omega
              convert hval using 2
              · exact Prod.ext rfl (Fin.ext hsub.symm)
              · exact Prod.ext rfl (Fin.ext hsub.symm)
          have hcomp_eq : (fun n => (XVec a ((m + 1) * H) g_round n, YMod ε H n)) =
              glue ∘ (fun n => ((XVec a (m * H) g_round n,
                XVec a H g_round (n + m * (H / a))), YMod ε H n)) := by
            ext n : 1
            simp only [Function.comp_apply, glue, Prod.mk.injEq, and_true]
            funext ij
            simp only [XVec]
            split_ifs with hlt
            · rfl
            · congr 1
              have hdiv : a * (H / a) = H := Nat.mul_div_cancel' ha_dvd_H
              have hmul : a * (n + m * (H / a)) = a * n + m * H := by
                rw [mul_add, ← mul_assoc, mul_comm a m, mul_assoc, hdiv]
              omega
          rw [hcomp_eq]
          exact finEntropy_comp_eq glue (fun _ _ _ _ h => hglue_inj h)
        have hrel :
            logEntropy x ω (fun n => ((XVec a (m * H) g_round n,
              XVec a H g_round (n + m * (H / a))), YMod ε H n)) -
              logEntropy x ω (YMod ε H) ≤
            (logEntropy x ω (fun n => (XVec a (m * H) g_round n, YMod ε H n)) -
              logEntropy x ω (YMod ε H)) +
            (logEntropy x ω (fun n => (XVec a H g_round (n + m * (H / a)), YMod ε H n)) -
              logEntropy x ω (YMod ε H)) := by
          rw [logEntropy_eq_finEntropy hW_pos, logEntropy_eq_finEntropy hW_pos,
              logEntropy_eq_finEntropy hW_pos, logEntropy_eq_finEntropy hW_pos]
          exact finCondEntropy_pair_le hw_pos
        have hsh := hshift m hmH'
        rw [hconcat_eq]
        push_cast
        linarith
    have hiter_k := hiter k (by omega) (by rw [mul_comm]; exact hHk_le_Hp)
    have hX_le_pair :
        logEntropy x ω (XVec a (k * H) g_round) ≤
          logEntropy x ω (fun n => (XVec a (k * H) g_round n, YMod ε H n)) := by
      rw [logEntropy_eq_finEntropy hW_pos, logEntropy_eq_finEntropy hW_pos]
      exact finEntropy_le_pair_left (logWeight_weights_pos hW_pos)
    have hHY_le : logEntropy x ω (YMod ε H) ≤ Real.log 4 * ε ^ 2 * (H : ℝ) := by
      rw [logEntropy_eq_finEntropy hW_pos]
      have h1 := finEntropy_le_log_card (X := YMod ε H) (logWeight_weights_pos hW_pos)
        (logWeight_weights_sum hW_pos) (S := (Finset.univ : Finset (ZMod (primeProd ε H))))
        (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
      rw [Finset.card_univ, ZMod.card] at h1
      exact le_trans h1 (log_primeProd_le ε H)
    have hcontra_j : (H : ℝ) / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))) <
        logMutualInfo x ω (XVec a H g_round) (YMod ε H) :=
      hcontra H hH_lo hH_le_Hp ha_dvd_H
    have hI_def : logEntropy x ω (fun n => (XVec a H g_round n, YMod ε H n)) -
        logEntropy x ω (YMod ε H) =
        logEntropy x ω (XVec a H g_round) - logMutualInfo x ω (XVec a H g_round) (YMod ε H) := by
      unfold logMutualInfo; ring
    have hktau : (k : ℝ) * τ ≤ (H : ℝ) := by
      have hk_le_Hp : (k : ℝ) ≤ (H_plus : ℝ) := by
        have : k ≤ H * k := Nat.le_mul_of_pos_left k hH_pos
        exact_mod_cast le_trans this hHk_le_Hp
      have h1 : (k : ℝ) * τ ≤ 1 / 4 := by
        simp only [τ]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
      linarith
    have hmain : logEntropy x ω (XVec a (k * H) g_round) ≤
        (k : ℝ) * (logEntropy x ω (XVec a H g_round) -
          (H : ℝ) / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))))) +
        (Real.log 4 * ε ^ 2 + 1) * (H : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have h1 : (k : ℝ) * (logEntropy x ω (XVec a H g_round) -
          logMutualInfo x ω (XVec a H g_round) (YMod ε H)) ≤
          (k : ℝ) * (logEntropy x ω (XVec a H g_round) -
            (H : ℝ) / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))))) := by
        nlinarith
      rw [hI_def] at hiter_k
      have hadd : (Real.log 4 * ε ^ 2 + 1) * (H : ℝ) = Real.log 4 * ε ^ 2 * (H : ℝ) + (H : ℝ) := by ring
      linarith
    have hkH_pos : (0 : ℝ) < ((k * H : ℕ) : ℝ) := by
      have : 0 < k * H := Nat.mul_pos (by omega) hH_pos
      positivity
    have hdiv : logEntropy x ω (XVec a (k * H) g_round) / ((k * H : ℕ) : ℝ) ≤
        logEntropy x ω (XVec a H g_round) / (H : ℝ) -
        1 / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))) +
        (Real.log 4 * ε ^ 2 + 1) / (k : ℝ) := by
      rw [div_le_iff₀ hkH_pos]
      push_cast
      have hHpos' : (0 : ℝ) < (H : ℝ) := by positivity
      have hkpos' : (0 : ℝ) < (k : ℝ) := by positivity
      have hrew : (logEntropy x ω (XVec a H g_round) / (H : ℝ) -
          1 / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))) +
          (Real.log 4 * ε ^ 2 + 1) / (k : ℝ)) * ((k : ℝ) * (H : ℝ)) =
          (k : ℝ) * (logEntropy x ω (XVec a H g_round) -
            (H : ℝ) / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))))) +
          (Real.log 4 * ε ^ 2 + 1) * (H : ℝ) := by
        field_simp
      linarith
    have herr : (Real.log 4 * ε ^ 2 + 1) / (k : ℝ) ≤
        1 / (2 * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))) := by
      have hden_pos : 0 < 2 * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) := by positivity
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have h1 : (Real.log 4 * ε ^ 2 + 1) * (2 * Real.log (H : ℝ) *
          Real.log (Real.log (Real.log (H : ℝ)))) ≤
          ((C₀ : ℝ) / 2) * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) := by
        nlinarith [hC₀_bound]
      linarith
    have hcomm : entScale a H_minus C₀ (j + 1) = k * H := by
      rw [hHnext_eq, mul_comm]
    rw [hcomm]
    have hhalf : 1 / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))) -
        1 / (2 * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))) =
        1 / (2 * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ)))) := by
      field_simp; ring
    linarith
  -- Telescope hdecr from j = J₀ to J
  have htelesc :
      ∑ j ∈ Finset.Ico J₀ J,
        1 / (2 * Real.log (entScale a H_minus C₀ j : ℝ) *
          Real.log (Real.log (Real.log (entScale a H_minus C₀ j : ℝ)))) ≤
      logEntropy x ω (XVec a (entScale a H_minus C₀ J₀) g_round) /
        (entScale a H_minus C₀ J₀ : ℝ) -
      logEntropy x ω (XVec a (entScale a H_minus C₀ J) g_round) /
        (entScale a H_minus C₀ J : ℝ) := by
    have hind : ∀ n : ℕ, J₀ ≤ n → n ≤ J →
        ∑ j ∈ Finset.Ico J₀ n,
          1 / (2 * Real.log (entScale a H_minus C₀ j : ℝ) *
            Real.log (Real.log (Real.log (entScale a H_minus C₀ j : ℝ)))) ≤
        logEntropy x ω (XVec a (entScale a H_minus C₀ J₀) g_round) /
          (entScale a H_minus C₀ J₀ : ℝ) -
        logEntropy x ω (XVec a (entScale a H_minus C₀ n) g_round) /
          (entScale a H_minus C₀ n : ℝ) := by
      intro n hn1
      induction n, hn1 using Nat.le_induction with
      | base => intro _; simp
      | succ m hm ih =>
        intro hmJ
        rw [Finset.sum_Ico_succ_top hm]
        have hstep := hdecr m (by omega)
        have ih' := ih (by omega)
        linarith
    exact hind J hJJ le_rfl
  -- Bound the RHS above by M_ent
  have hrhs_le :
      logEntropy x ω (XVec a (entScale a H_minus C₀ J₀) g_round) /
        (entScale a H_minus C₀ J₀ : ℝ) -
      logEntropy x ω (XVec a (entScale a H_minus C₀ J) g_round) /
        (entScale a H_minus C₀ J : ℝ) ≤ M_ent := by
    set H_J₀ := entScale a H_minus C₀ J₀
    set H_J := entScale a H_minus C₀ J
    have hH_J₀_pos : 0 < H_J₀ := by
      have := (entScale_props ha hHm_exp hC₀_ge2 J₀).1
      omega
    have hH_J_pos : 0 < H_J := by
      have := (entScale_props ha hHm_exp hC₀_ge2 J).1
      omega
    have hnn_J : 0 ≤ logEntropy x ω (XVec a H_J g_round) := by
      rw [logEntropy_eq_finEntropy hW_pos]
      exact finEntropy_nonneg (logWeight_weights_pos hW_pos) (logWeight_weights_sum hW_pos)
    have hnn_div : 0 ≤ logEntropy x ω (XVec a H_J g_round) / (H_J : ℝ) :=
      div_nonneg hnn_J (by positivity)
    have hup_J₀ : logEntropy x ω (XVec a H_J₀ g_round) ≤ (H_J₀ : ℝ) * M_ent := by
      rw [logEntropy_eq_finEntropy hW_pos]
      set S_vec : Finset (Fin 2 × Fin H_J₀ → ℂ) :=
        Fintype.piFinset (fun _ : Fin 2 × Fin H_J₀ => latticeBox ε)
      have hsub : ∀ n ∈ logInterval x ω, XVec a H_J₀ g_round n ∈ S_vec := by
        intro n _
        rw [Fintype.mem_piFinset]
        intro ij
        have hpos_idx : 1 ≤ a * n + (ij.2.val + 1) := by omega
        exact nearestLattice_mem_box hε (hg ij.1 _ hpos_idx) (hgr ij.1 _ hpos_idx)
      have hSne : S_vec.Nonempty := by
        obtain ⟨z, hz⟩ := latticeBox_nonempty ε
        exact ⟨fun _ => z, Fintype.mem_piFinset.mpr (fun _ => hz)⟩
      have hle := finEntropy_le_log_card (logWeight_weights_pos hW_pos)
        (logWeight_weights_sum hW_pos) hsub hSne
      simp only [S_vec, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hle
      simp only [M_ent]
      push_cast at hle
      linarith
    have hdiv_le : logEntropy x ω (XVec a H_J₀ g_round) / (H_J₀ : ℝ) ≤ M_ent := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Lower bound the LHS using B * (j+1) * log(j+3) and sum_inv_logloglog_ge
  have hlhs_ge :
      (1 / (12 * B)) * (Real.log (Real.log (Real.log ((J : ℝ) + 2))) -
        Real.log (Real.log (Real.log ((J₀ : ℝ) + 2)))) ≤
      ∑ j ∈ Finset.Ico J₀ J,
        1 / (2 * Real.log (entScale a H_minus C₀ j : ℝ) *
          Real.log (Real.log (Real.log (entScale a H_minus C₀ j : ℝ)))) := by
    have hsum_term : ∀ j ∈ Finset.Ico J₀ J,
        (1 / (12 * B)) *
          (1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) * Real.log (Real.log ((j : ℝ) + 2)))) ≤
        1 / (2 * Real.log (entScale a H_minus C₀ j : ℝ) *
          Real.log (Real.log (Real.log (entScale a H_minus C₀ j : ℝ)))) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj30 : (30 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans hJ₀_ge30 hj.1)
      have hjB : B ≤ (j : ℝ) := by
        have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
        have h2 : (⌈B⌉₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show ⌈B⌉₊ ≤ j by omega)
        linarith
      obtain ⟨_, _, hH_exp, _⟩ := entScale_props ha hHm_exp hC₀_ge2 j
      set H := entScale a H_minus C₀ j
      have hlogH_ge : Real.exp (Real.exp 1) ≤ Real.log (H : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hH_exp; rwa [Real.log_exp] at this
      have hlog2H_ge : Real.exp 1 ≤ Real.log (Real.log (H : ℝ)) := by
        have := Real.log_le_log (Real.exp_pos _) hlogH_ge; rwa [Real.log_exp] at this
      have hlog3H_ge : 1 ≤ Real.log (Real.log (Real.log (H : ℝ))) := by
        have := Real.log_le_log (Real.exp_pos _) hlog2H_ge; rwa [Real.log_exp] at this
      have hlogH_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogH_ge
      have hlog2H_pos : 0 < Real.log (Real.log (H : ℝ)) := lt_of_lt_of_le (Real.exp_pos _) hlog2H_ge
      have hlog3H_pos : 0 < Real.log (Real.log (Real.log (H : ℝ))) := by linarith
      have hlogH_le := hB_bound j
      -- Show log(j+3) <= 2 * log(j+2)
      have hlogj2_gt3 : 3 < Real.log ((j : ℝ) + 2) := by
        have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hexp3_lt30 : Real.exp 3 < 30 := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
          have := Real.exp_pos 1; nlinarith
        have := Real.log_lt_log (Real.exp_pos 3) (by linarith : Real.exp 3 < (j : ℝ) + 2)
        rwa [Real.log_exp] at this
      have hlog2j2_gt1 : 1 < Real.log (Real.log ((j : ℝ) + 2)) := by
        have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have := Real.log_lt_log (Real.exp_pos 1) (lt_trans hexp1_lt3 hlogj2_gt3)
        rwa [Real.log_exp] at this
      have hlogj3_le : Real.log ((j : ℝ) + 3) ≤ 2 * Real.log ((j : ℝ) + 2) := by
        have h1 : (j : ℝ) + 3 ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; exact h2
      have hlogH_le2 : Real.log (H : ℝ) ≤ 2 * B * ((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) := by
        have h1 : B * ((j : ℝ) + 1) ≤ B * ((j : ℝ) + 2) := by nlinarith
        have h2 : B * ((j : ℝ) + 1) * Real.log ((j : ℝ) + 3) ≤
            B * ((j : ℝ) + 2) * (2 * Real.log ((j : ℝ) + 2)) :=
          mul_le_mul h1 hlogj3_le (Real.log_nonneg (by linarith)) (by positivity)
        have h3 : B * ((j : ℝ) + 2) * (2 * Real.log ((j : ℝ) + 2)) =
            2 * B * ((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) := by ring
        linarith
      -- Show log(log(log H)) <= 3 * log(log(j+2))
      have hlogH_le_cube : Real.log (H : ℝ) ≤ ((j : ℝ) + 2) ^ 4 := by
        have hlog_le_self : Real.log ((j : ℝ) + 2) ≤ (j : ℝ) + 2 :=
          le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have h2B : 2 * B ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
        have h1 : 2 * B * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 * ((j : ℝ) + 2) := by nlinarith
        have h2 : 2 * B * ((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) ≤
            ((j : ℝ) + 2) ^ 2 * ((j : ℝ) + 2) * ((j : ℝ) + 2) :=
          mul_le_mul h1 hlog_le_self (by linarith) (by positivity)
        calc Real.log (H : ℝ) ≤ 2 * B * ((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) := hlogH_le2
          _ ≤ ((j : ℝ) + 2) ^ 2 * ((j : ℝ) + 2) * ((j : ℝ) + 2) := h2
          _ = ((j : ℝ) + 2) ^ 4 := by ring
      have hlog2H_le : Real.log (Real.log (H : ℝ)) ≤ 4 * Real.log ((j : ℝ) + 2) := by
        have h1 := Real.log_le_log hlogH_pos hlogH_le_cube
        rw [Real.log_pow] at h1; push_cast at h1; exact h1
      have hlog3H_le : Real.log (Real.log (Real.log (H : ℝ))) ≤
          3 * Real.log (Real.log ((j : ℝ) + 2)) := by
        have h1 := Real.log_le_log hlog2H_pos hlog2H_le
        rw [Real.log_mul (by positivity) (by linarith)] at h1
        have h4 := real_log_four_le_two
        linarith
      -- Multiply the two bounds
      have hprod_le :
          2 * Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))) ≤
          12 * B * (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) * Real.log (Real.log ((j : ℝ) + 2))) := by
        have h1 : 2 * Real.log (H : ℝ) ≤ 4 * B * ((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) := by linarith
        have h2 := mul_le_mul h1 hlog3H_le hlog3H_pos.le (by positivity)
        have hring : (4 * B * ((j : ℝ) + 2) * Real.log ((j : ℝ) + 2)) *
            (3 * Real.log (Real.log ((j : ℝ) + 2))) =
            12 * B * (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) *
              Real.log (Real.log ((j : ℝ) + 2))) := by ring
        linarith
      have hrew : (1 / (12 * B)) *
          (1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) * Real.log (Real.log ((j : ℝ) + 2)))) =
          1 / (12 * B * (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) *
            Real.log (Real.log ((j : ℝ) + 2)))) := by rw [one_div_mul_one_div]
      rw [hrew]
      exact one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) hlogH_pos) hlog3H_pos) hprod_le
    calc (1 / (12 * B)) * (Real.log (Real.log (Real.log ((J : ℝ) + 2))) -
            Real.log (Real.log (Real.log ((J₀ : ℝ) + 2))))
        ≤ (1 / (12 * B)) * ∑ j ∈ Finset.Ico J₀ J,
            1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) * Real.log (Real.log ((j : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (sum_inv_logloglog_ge hJ₀_ge30 hJJ) (by positivity)
      _ = ∑ j ∈ Finset.Ico J₀ J, (1 / (12 * B)) *
            (1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2) * Real.log (Real.log ((j : ℝ) + 2)))) := by
          rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hsum_term
  -- Finally show LHS > M_ent by choice of J
  have hfJ_ge : target ≤ Real.log (Real.log (Real.log ((J : ℝ) + 2))) := by
    have h1 : Real.exp (Real.exp (Real.exp (max target 1))) ≤ (J : ℝ) + 2 := by
      have hc : Real.exp (Real.exp (Real.exp (max target 1))) ≤
          (⌈Real.exp (Real.exp (Real.exp (max target 1)))⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈Real.exp (Real.exp (Real.exp (max target 1)))⌉₊ : ℝ) ≤ (J : ℝ) := by
        exact_mod_cast (show ⌈Real.exp (Real.exp (Real.exp (max target 1)))⌉₊ ≤ J by omega)
      linarith
    have h2 : Real.exp (Real.exp (max target 1)) ≤ Real.log ((J : ℝ) + 2) := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 : Real.exp (max target 1) ≤ Real.log (Real.log ((J : ℝ) + 2)) := by
      have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
    have h4 : max target 1 ≤ Real.log (Real.log (Real.log ((J : ℝ) + 2))) := by
      have := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at this
    exact le_trans (le_max_left _ _) h4
  have hgt : M_ent < (1 / (12 * B)) * (Real.log (Real.log (Real.log ((J : ℝ) + 2))) -
      Real.log (Real.log (Real.log ((J₀ : ℝ) + 2)))) := by
    have hdiff : 12 * B * (M_ent + 1) ≤ Real.log (Real.log (Real.log ((J : ℝ) + 2))) -
        Real.log (Real.log (Real.log ((J₀ : ℝ) + 2))) := by
      simp only [target] at hfJ_ge; linarith
    have hdiv : M_ent + 1 ≤ (1 / (12 * B)) * (Real.log (Real.log (Real.log ((J : ℝ) + 2))) -
        Real.log (Real.log (Real.log ((J₀ : ℝ) + 2)))) := by
      have h12B : (0 : ℝ) < 12 * B := by positivity
      calc M_ent + 1 = (1 / (12 * B)) * (12 * B * (M_ent + 1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by positivity)
    linarith
  linarith

set_option maxHeartbeats 600000 in
theorem prove_claim_3 : claim_3 := by
  intro a ha ε hε η hη_nn hη_tend δ hδ
  -- Choose H_minus₀ so that (2 * log 2) / (ε^7 * H / log H) <= δ/2 and η(H_minus) / ε^7 <= δ/2
  have hε7 : 0 < ε ^ 7 := by positivity
  have hη_ev : ∀ᶠ k in Filter.atTop, η k < (δ / 2) * ε ^ 7 := by
    have hball := Metric.tendsto_atTop.mp hη_tend ((δ / 2) * ε ^ 7) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop hball.choose] with k hk
    have hdist := hball.choose_spec k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn k)] at hdist
    exact hdist
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hη_ev
  set M_ratio : ℝ := (2 * Real.log 2) / ((δ / 2) * ε ^ 7)
  set H_minus₀ : ℕ := max N₁ (max 4 (⌈(2 * M_ratio + 2) ^ 2⌉₊ + 1))
  refine ⟨H_minus₀, ?_⟩
  intro H_minus hHm H_plus hHp
  -- Choose A₀ so that P(Y_H = y) <= 2 / P_H for all H ∈ [H_minus, H_plus] and all y ∈ ZMod P_H
  set P_max : ℕ := ∏ H ∈ Finset.Icc H_minus H_plus, primeProd ε H
  have hPmax_pos : 1 ≤ P_max := Finset.prod_pos (fun H _ => primeProd_pos ε H)
  obtain ⟨A₁, hA₁, haff⟩ := affine_invariance_expect P_max hPmax_pos 1 zero_le_one
    (1 / (P_max : ℝ)) (by positivity)
  refine ⟨max A₁ (Real.exp 4), le_trans hA₁ (le_max_left _ _), ?_⟩
  intro A hA x ω hAω hωx hxlog H hH_lo hH_hi g g_round _ _ u hu_pos hgood E hE
  have hexp4 : Real.exp 4 ≤ A := le_trans (le_max_right _ _) hA
  have hA_ge1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  obtain ⟨_, _, hW_ge2⟩ := logWeight_ge_half_log hexp4 hAω hωx hxlog
  have hW_pos : 0 < logWeight x ω := by linarith
  have hH_ge4 : 4 ≤ H := by omega
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  -- Step 1: Lower bound H(Y_H) >= log P_H - log 2 via Lemma 2.5
  have hPH_le : primeProd ε H ≤ P_max := by
    have hdvd : primeProd ε H ∣ P_max :=
      Finset.dvd_prod_of_mem (fun t => primeProd ε t) (Finset.mem_Icc.mpr ⟨hH_lo, hH_hi⟩)
    exact Nat.le_of_dvd hPmax_pos hdvd
  have hPY_le : ∀ y : ZMod (primeProd ε H),
      logProb x ω (fun n => YMod ε H n = y) ≤ 2 / (primeProd ε H : ℝ) := by
    intro y
    have hq_pos : 1 ≤ primeProd ε H := primeProd_pos ε H
    have hr_le : |(y.val : ℤ)| ≤ (P_max : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast le_trans (Nat.le_of_lt y.val_lt) hPH_le
    have hE_aff := haff A hA_ge1 x ω hAω hωx hxlog (primeProd ε H) hq_pos hPH_le
      (y.val : ℤ) hr_le (fun _ => (1 : ℂ)) (fun _ => by simp)
    have hre1 : (logExpect x ω (fun n =>
        if ((n : ℤ) ≡ (y.val : ℤ) [ZMOD (primeProd ε H : ℤ)]) then (1 : ℂ) else 0)).re =
        logProb x ω (fun n => YMod ε H n = y) := by
      unfold logExpect logProb
      rw [Complex.div_ofReal_re, Complex.re_sum, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hiff : ((n : ℤ) ≡ (y.val : ℤ) [ZMOD (primeProd ε H : ℤ)]) ↔ YMod ε H n = y := by
        rw [Int.modEq_iff_dvd]
        unfold YMod
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp [ZMod.natCast_zmod_val, eq_comm]
      by_cases h : YMod ε H n = y
      · simp only [hiff.mpr h, h, if_true, mul_one]
        have hof : (((1 : ℝ) / (n : ℝ)) : ℂ) = Complex.ofReal ((1 : ℝ) / (n : ℝ)) := by push_cast; rfl
        rw [hof, Complex.ofReal_re]
      · simp only [mt hiff.mp h, h, if_false, mul_zero, Complex.zero_re]
    have hre2 : ((1 / (primeProd ε H : ℂ)) * logExpect x ω (fun _ => (1 : ℂ))).re =
        1 / (primeProd ε H : ℝ) := by
      unfold logExpect
      have hsum1 : ∑ n ∈ logInterval x ω, (((1 : ℝ) / (n : ℝ)) : ℂ) * (1 : ℂ) = (logWeight x ω : ℂ) := by
        unfold logWeight; push_cast; simp
      rw [hsum1, div_self (by exact_mod_cast hW_pos.ne'), mul_one]
      have : (1 / (primeProd ε H : ℂ)) = Complex.ofReal (1 / (primeProd ε H : ℝ)) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have habs : |logProb x ω (fun n => YMod ε H n = y) - 1 / (primeProd ε H : ℝ)| ≤ 1 / (P_max : ℝ) := by
      have hsub : logProb x ω (fun n => YMod ε H n = y) - 1 / (primeProd ε H : ℝ) =
          (logExpect x ω (fun n =>
            if ((n : ℤ) ≡ (y.val : ℤ) [ZMOD (primeProd ε H : ℤ)]) then (1 : ℂ) else 0) -
           (1 / (primeProd ε H : ℂ)) * logExpect x ω (fun _ => (1 : ℂ))).re := by
        rw [Complex.sub_re, hre1, hre2]
      rw [hsub]
      exact le_trans (Complex.abs_re_le_norm _) hE_aff
    have hinv_le : 1 / (P_max : ℝ) ≤ 1 / (primeProd ε H : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hq_pos) (by exact_mod_cast hPH_le)
    have htwo : (1 : ℝ) / (primeProd ε H : ℝ) + 1 / (primeProd ε H : ℝ) = 2 / (primeProd ε H : ℝ) := by ring
    linarith [(abs_le.mp habs).2]
  have hHY_ge : Real.log (primeProd ε H : ℝ) - Real.log 2 ≤ logEntropy x ω (YMod ε H) := by
    rw [logEntropy_eq_finEntropy hW_pos]
    set Ω := logInterval x ω
    set w : ℕ → ℝ := fun n => (1 / (n : ℝ)) / logWeight x ω
    have hw_pos := logWeight_weights_pos hW_pos
    have hw_sum := logWeight_weights_sum hW_pos
    have hsum1 : ∑ y ∈ Ω.image (YMod ε H), finProb Ω w (fun n => YMod ε H n = y) = 1 := by
      have himg : Ω.image (YMod ε H) =
          @Finset.image ℕ (ZMod (primeProd ε H)) (Classical.decEq _) (YMod ε H) Ω := by
        ext y; simp
      rw [himg, finProb_sum_image, hw_sum]
    calc Real.log (primeProd ε H : ℝ) - Real.log 2
        = (∑ y ∈ Ω.image (YMod ε H), finProb Ω w (fun n => YMod ε H n = y)) *
            (Real.log (primeProd ε H : ℝ) - Real.log 2) := by rw [hsum1, one_mul]
      _ = ∑ y ∈ Ω.image (YMod ε H), finProb Ω w (fun n => YMod ε H n = y) *
            (Real.log (primeProd ε H : ℝ) - Real.log 2) := Finset.sum_mul _ _ _
      _ ≤ finEntropy Ω w (YMod ε H) := by
          unfold finEntropy
          have himg : Ω.image (YMod ε H) =
              @Finset.image ℕ (ZMod (primeProd ε H)) (Classical.decEq _) (YMod ε H) Ω := by
            ext y; simp
          rw [← himg]
          refine Finset.sum_le_sum (fun y hy => ?_)
          have hpy_pos := finProb_pos_of_mem_image hw_pos (by rwa [← himg])
          have hpy_le : finProb Ω w (fun n => YMod ε H n = y) ≤ 2 / (primeProd ε H : ℝ) := by
            have heq : finProb Ω w (fun n => YMod ε H n = y) =
                logProb x ω (fun n => YMod ε H n = y) := by
              unfold finProb logProb; rw [Finset.sum_div]
            rw [heq]; exact hPY_le y
          have hlog_ge : Real.log (primeProd ε H : ℝ) - Real.log 2 ≤
              Real.log (1 / finProb Ω w (fun n => YMod ε H n = y)) := by
            have h1 : (primeProd ε H : ℝ) / 2 ≤ 1 / finProb Ω w (fun n => YMod ε H n = y) := by
              rw [div_le_div_iff₀ (by positivity) hpy_pos]
              have hPH_pos : (0 : ℝ) < (primeProd ε H : ℝ) := by exact_mod_cast primeProd_pos ε H
              have hmul : finProb Ω w (fun n => YMod ε H n = y) * (primeProd ε H : ℝ) ≤ 2 := by
                rwa [le_div_iff₀ hPH_pos] at hpy_le
              linarith
            have h2 := Real.log_le_log (by
              have : (0 : ℝ) < (primeProd ε H : ℝ) := by exact_mod_cast primeProd_pos ε H
              positivity) h1
            rwa [Real.log_div (by exact_mod_cast (primeProd_pos ε H).ne') (by norm_num)] at h2
          exact mul_le_mul_of_nonneg_left hlog_ge hpy_pos.le
  -- Step 2: Conditioned space Ω_u = (logInterval x ω).filter (XVec = u)
  set Ωu := (logInterval x ω).filter (fun n => XVec a H g_round n = u)
  set pu := logProb x ω (fun n => XVec a H g_round n = u)
  set wu : ℕ → ℝ := fun n => ((1 / (n : ℝ)) / logWeight x ω) / pu
  have hwu_pos : ∀ n ∈ Ωu, 0 < wu n := fun n hn =>
    div_pos (logWeight_weights_pos hW_pos n (Finset.mem_filter.mp hn).1) hu_pos
  have hwu_sum : ∑ n ∈ Ωu, wu n = 1 := by
    simp only [wu, ← Finset.sum_div]
    have hnum : (∑ n ∈ Ωu, (1 : ℝ) / (n : ℝ)) / logWeight x ω = pu := by
      unfold pu logProb
      congr 2; ext n; simp [Ωu]
    rw [hnum]
    exact div_self hu_pos.ne'
  have hcond_ent_eq : logCondEntropyAt x ω (YMod ε H) (XVec a H g_round) u =
      finEntropy Ωu wu (YMod ε H) := by
    unfold logCondEntropyAt finEntropy
    refine Finset.sum_congr (by ext y; simp [Ωu]) (fun y _ => ?_)
    have hpeq : logCondProb x ω (fun n => YMod ε H n = y) (fun n => XVec a H g_round n = u) =
        finProb Ωu wu (fun n => YMod ε H n = y) := by
      unfold logCondProb finProb
      simp only [wu, ← Finset.sum_div]
      change logProb x ω (fun n => YMod ε H n = y ∧ XVec a H g_round n = u) / pu = _
      congr 1
      unfold logProb
      congr 1; congr 1; ext n
      simp only [Ωu, Finset.mem_filter]
      tauto
    rw [hpeq]
  set pE : ℝ := logCondProb x ω (fun n => YMod ε H n ∈ E) (fun n => XVec a H g_round n = u)
  have hpE_eq : pE = finProb Ωu wu (fun n => YMod ε H n ∈ E) := by
    unfold pE logCondProb finProb
    simp only [wu, ← Finset.sum_div]
    change logProb x ω (fun n => YMod ε H n ∈ E ∧ XVec a H g_round n = u) / pu = _
    congr 1
    unfold logProb
    congr 1; congr 1; ext n
    simp only [Ωu, Finset.mem_filter]; tauto
  -- Upper bound H_u(Y_H) via indicator Z = decide (Y_H ∈ E)
  let Z : ℕ → Bool := fun n => decide (YMod ε H n ∈ E)
  have hHu_le : finEntropy Ωu wu (YMod ε H) ≤
      Real.log 2 + Real.log (primeProd ε H : ℝ) - pE * (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) := by
    have h1 : finEntropy Ωu wu (YMod ε H) ≤ finEntropy Ωu wu (fun n => (YMod ε H n, Z n)) :=
      finEntropy_le_pair_left hwu_pos
    rw [finEntropy_pair_eq_add_cond hwu_pos] at h1
    have hHZ : finEntropy Ωu wu Z ≤ Real.log 2 := by
      have hle := finEntropy_le_log_card (X := Z) hwu_pos hwu_sum
        (S := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
      simpa using hle
    have himgZ : Ωu.image Z = @Finset.image ℕ Bool (Classical.decEq _) Z Ωu := by
      ext b; simp
    have hcond_sum :
        ∑ b ∈ @Finset.image ℕ Bool (Classical.decEq _) Z Ωu, finProb Ωu wu (fun n => Z n = b) *
          finEntropy (Ωu.filter (fun n => Z n = b))
            (fun n => wu n / finProb Ωu wu (fun n => Z n = b)) (YMod ε H) ≤
        Real.log (primeProd ε H : ℝ) - pE * (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) := by
      have hterm : ∀ b ∈ @Finset.image ℕ Bool (Classical.decEq _) Z Ωu,
          finProb Ωu wu (fun n => Z n = b) *
            finEntropy (Ωu.filter (fun n => Z n = b))
              (fun n => wu n / finProb Ωu wu (fun n => Z n = b)) (YMod ε H) ≤
          finProb Ωu wu (fun n => Z n = b) *
            (if b = true then Real.log (primeProd ε H : ℝ) - ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))
             else Real.log (primeProd ε H : ℝ)) := by
        intro b hb
        have hpb := finProb_pos_of_mem_image hwu_pos hb
        refine mul_le_mul_of_nonneg_left ?_ hpb.le
        have hwb_pos : ∀ n ∈ Ωu.filter (fun n => Z n = b),
            0 < wu n / finProb Ωu wu (fun n => Z n = b) := fun n hn =>
          div_pos (hwu_pos n (Finset.mem_filter.mp hn).1) hpb
        have hwb_sum : ∑ n ∈ Ωu.filter (fun n => Z n = b),
            wu n / finProb Ωu wu (fun n => Z n = b) = 1 := by
          rw [← Finset.sum_div]
          have hseq : ∑ n ∈ Ωu.filter (fun n => Z n = b), wu n = finProb Ωu wu (fun n => Z n = b) := by
            unfold finProb; congr 1; ext n; simp
          rw [hseq]
          exact div_self hpb.ne'
        cases b with
        | false =>
          simp only [Bool.false_eq_true, if_false]
          have hle := finEntropy_le_log_card (X := YMod ε H) hwb_pos hwb_sum
            (S := (Finset.univ : Finset (ZMod (primeProd ε H))))
            (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
          rwa [Finset.card_univ, ZMod.card] at hle
        | true =>
          simp only [if_true]
          have hsubE : ∀ n ∈ Ωu.filter (fun n => Z n = true), YMod ε H n ∈ E := by
            intro n hn
            have hz := (Finset.mem_filter.mp hn).2
            simpa [Z] using hz
          have hEne : E.Nonempty := by
            obtain ⟨n, hn, hzn⟩ := Finset.mem_image.mp (himgZ ▸ hb)
            exact ⟨YMod ε H n, by simpa [Z] using hzn⟩
          have hle := finEntropy_le_log_card hwb_pos hwb_sum hsubE hEne
          have hlogE : Real.log (E.card : ℝ) ≤
              Real.log (primeProd ε H : ℝ) - ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)) := by
            have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEne.card_pos
            have h1 := Real.log_le_log hEpos hE
            rw [Real.log_mul (Real.exp_pos _).ne' (by exact_mod_cast (primeProd_pos ε H).ne'),
                Real.log_exp] at h1
            linarith
          exact le_trans hle hlogE
      have hsum_le := Finset.sum_le_sum hterm
      have hsplit : ∑ b ∈ @Finset.image ℕ Bool (Classical.decEq _) Z Ωu,
          finProb Ωu wu (fun n => Z n = b) *
            (if b = true then Real.log (primeProd ε H : ℝ) - ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))
             else Real.log (primeProd ε H : ℝ)) =
          Real.log (primeProd ε H : ℝ) -
            finProb Ωu wu (fun n => Z n = true) * (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) := by
        have hsum1 : ∑ b ∈ @Finset.image ℕ Bool (Classical.decEq _) Z Ωu, finProb Ωu wu (fun n => Z n = b) = 1 := by
          rw [finProb_sum_image, hwu_sum]
        have hrew : ∀ b : Bool,
            finProb Ωu wu (fun n => Z n = b) *
              (if b = true then Real.log (primeProd ε H : ℝ) - ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))
               else Real.log (primeProd ε H : ℝ)) =
            finProb Ωu wu (fun n => Z n = b) * Real.log (primeProd ε H : ℝ) -
              (if b = true then finProb Ωu wu (fun n => Z n = true) *
                (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) else 0) := by
          intro b; cases b <;> simp [mul_sub]
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
        congr 1
        by_cases hmem : true ∈ @Finset.image ℕ Bool (Classical.decEq _) Z Ωu
        · rw [Finset.sum_ite_eq' _ true, if_pos hmem]
        · rw [Finset.sum_ite_eq' _ true, if_neg hmem]
          have h0 : finProb Ωu wu (fun n => Z n = true) = 0 := by
            unfold finProb
            apply Finset.sum_eq_zero
            intro n hn
            exfalso
            simp only [Finset.mem_filter] at hn
            exact hmem (himgZ ▸ Finset.mem_image.mpr ⟨n, hn.1, hn.2⟩)
          rw [h0, zero_mul]
      have hpZ : finProb Ωu wu (fun n => Z n = true) = pE := by
        rw [hpE_eq]
        unfold finProb
        congr 1; ext n; simp [Z]
      rw [hsplit, hpZ] at hsum_le
      exact hsum_le
    have hcond_eq :
        ∑ b ∈ @Finset.image ℕ Bool (Classical.decEq _) Z Ωu, finProb Ωu wu (fun n => Z n = b) *
          finEntropy (@Finset.filter ℕ (fun n => Z n = b) (fun _ => Classical.propDecidable _) Ωu)
            (fun n => wu n / finProb Ωu wu (fun n => Z n = b)) (YMod ε H) =
        ∑ b ∈ @Finset.image ℕ Bool (Classical.decEq _) Z Ωu, finProb Ωu wu (fun n => Z n = b) *
          finEntropy (Ωu.filter (fun n => Z n = b))
            (fun n => wu n / finProb Ωu wu (fun n => Z n = b)) (YMod ε H) := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      congr 1
      have hfilt : @Finset.filter ℕ (fun n => Z n = b) (fun _ => Classical.propDecidable _) Ωu =
          Ωu.filter (fun n => Z n = b) := by ext n; simp
      rw [hfilt]
    rw [hcond_eq] at h1
    linarith
  -- Step 3: Combine hHY_ge, hgood, hcond_ent_eq, hHu_le
  have hcomb : pE * (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) ≤
      2 * Real.log 2 + η H_minus * ((H : ℝ) / Real.log (H : ℝ)) := by
    rw [hcond_ent_eq] at hgood
    linarith
  have hH_div_pos : 0 < (H : ℝ) / Real.log (H : ℝ) := by positivity
  have hH_div_ge : M_ratio ≤ (H : ℝ) / Real.log (H : ℝ) := by
    have hsqrt_ge : 2 * M_ratio + 2 ≤ Real.sqrt (H : ℝ) := by
      have h1 : (2 * M_ratio + 2) ^ 2 ≤ (H : ℝ) := by
        have hc : (2 * M_ratio + 2) ^ 2 ≤ (⌈(2 * M_ratio + 2) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have hle : ⌈(2 * M_ratio + 2) ^ 2⌉₊ ≤ H := by omega
        have hleR : (⌈(2 * M_ratio + 2) ^ 2⌉₊ : ℝ) ≤ (H : ℝ) := by exact_mod_cast hle
        linarith
      have hnn : 0 ≤ 2 * M_ratio + 2 := by
        have hM_nn : 0 ≤ M_ratio := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          positivity
        linarith
      exact Real.le_sqrt_of_sq_le h1
    have hlog_le : Real.log (H : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
      have h1 : Real.log (Real.sqrt (H : ℝ)) ≤ Real.sqrt (H : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
      rw [Real.log_sqrt (by positivity)] at h1
      linarith
    have hdiv_ge : Real.sqrt (H : ℝ) / 2 ≤ (H : ℝ) / Real.log (H : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hlogH_pos]
      have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt (by positivity)
      nlinarith
    linarith
  have h1 : (2 * Real.log 2) / (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 2 * Real.log 2 = M_ratio * ((δ / 2) * ε ^ 7) := by
      simp only [M_ratio]; field_simp
    have hnn : 0 ≤ (δ / 2) * ε ^ 7 := by positivity
    nlinarith
  have h2 : η H_minus / ε ^ 7 ≤ δ / 2 := by
    rw [div_le_iff₀ hε7]
    exact (hN₁ H_minus (by omega)).le
  have hfinal : pE ≤ (2 * Real.log 2) / (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) + η H_minus / ε ^ 7 := by
    have hden_pos : 0 < ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)) := by positivity
    rw [← le_div_iff₀ hden_pos] at hcomb
    have hrew : (2 * Real.log 2 + η H_minus * ((H : ℝ) / Real.log (H : ℝ))) /
        (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) =
        (2 * Real.log 2) / (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) + η H_minus / ε ^ 7 := by
      field_simp
    linarith
  linarith


-- ============================================================================
-- Part 3: Finite CRT Hoeffding inequality and Proof of claim_4 (Lemma 3.5)
-- ============================================================================

theorem single_hoeffding {p : ℕ} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B)
    (g : ZMod p → ℝ) (hg_bd : ∀ z ∈ Finset.range p, |g (z : ZMod p)| ≤ B)
    (hg_sum : ∑ z ∈ Finset.range p, g (z : ZMod p) = 0) (t : ℝ) :
    (∑ z ∈ Finset.range p, Real.exp (t * g (z : ZMod p))) / (p : ℝ) ≤
      Real.exp (t ^ 2 * B ^ 2 / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hpoint : ∀ z ∈ Finset.range p,
      Real.exp (t * g (z : ZMod p)) ≤
        ((g (z : ZMod p) + B) / (2 * B)) * Real.exp (t * B) +
        ((B - g (z : ZMod p)) / (2 * B)) * Real.exp (-(t * B)) := by
    intro z hz
    have hbd := abs_le.mp (hg_bd z hz)
    have hα_nn : 0 ≤ (g (z : ZMod p) + B) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hβ_nn : 0 ≤ (B - g (z : ZMod p)) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hαβ : (g (z : ZMod p) + B) / (2 * B) + (B - g (z : ZMod p)) / (2 * B) = 1 := by
      field_simp; ring
    have hcomb : ((g (z : ZMod p) + B) / (2 * B)) * (t * B) +
        ((B - g (z : ZMod p)) / (2 * B)) * (-(t * B)) = t * g (z : ZMod p) := by
      field_simp; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (t * B)) (Set.mem_univ (-(t * B))) hα_nn hβ_nn hαβ
    simp only [smul_eq_mul] at hconv
    rwa [hcomb] at hconv
  have hsum : ∑ z ∈ Finset.range p, Real.exp (t * g (z : ZMod p)) ≤
      (p : ℝ) * Real.cosh (t * B) := by
    calc ∑ z ∈ Finset.range p, Real.exp (t * g (z : ZMod p))
        ≤ ∑ z ∈ Finset.range p,
            (((g (z : ZMod p) + B) / (2 * B)) * Real.exp (t * B) +
             ((B - g (z : ZMod p)) / (2 * B)) * Real.exp (-(t * B))) :=
          Finset.sum_le_sum hpoint
      _ = ((∑ z ∈ Finset.range p, (g (z : ZMod p) + B)) / (2 * B)) * Real.exp (t * B) +
          ((∑ z ∈ Finset.range p, (B - g (z : ZMod p))) / (2 * B)) * Real.exp (-(t * B)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
              ← Finset.sum_div, ← Finset.sum_div]
      _ = (p : ℝ) * Real.cosh (t * B) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hg_sum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, Real.cosh_eq]
          field_simp; ring
  have hdiv : (∑ z ∈ Finset.range p, Real.exp (t * g (z : ZMod p))) / (p : ℝ) ≤
      Real.cosh (t * B) := by
    rw [div_le_iff₀ hp_pos]; linarith
  have hcosh := Real.cosh_le_exp_half_sq (t * B)
  have hsq : (t * B) ^ 2 / 2 = t ^ 2 * B ^ 2 / 2 := by ring
  rw [hsq] at hcosh
  exact le_trans hdiv hcosh

theorem range_sum_eq_zmod_sum {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) :
    ∑ y ∈ Finset.range N, f (y : ZMod N) = ∑ y : ZMod N, f y := by
  refine Finset.sum_nbij (fun y => (y : ZMod N)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hy₁ hy₂
    have h1 := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hy₁, ZMod.val_natCast_of_lt hy₂] at h1
  · intro y _
    exact ⟨y.val, Finset.mem_coe.mpr (Finset.mem_range.mpr y.val_lt), ZMod.natCast_zmod_val y⟩
  · intro _ _; rfl

theorem crt_exp_avg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (g : ∀ p : ℕ, ZMod p → ℝ) (t : ℝ) :
    (∑ y ∈ Finset.range (∏ p ∈ S, p),
      Real.exp (t * ∑ p ∈ S, g p (y : ZMod p))) / ((∏ p ∈ S, p : ℕ) : ℝ) =
    ∏ p ∈ S, ((∑ z ∈ Finset.range p, Real.exp (t * g p (z : ZMod p))) / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set P' := ∏ q ∈ S, q
    have hP'_pos : 0 < P' := Finset.prod_pos (fun q hq => (hS' q hq).pos)
    have hcop : Nat.Coprime p P' := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq_prime := hS' q hq
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      exact (Nat.coprime_primes hp hq_prime).mpr hne
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero P' := ⟨hP'_pos.ne'⟩
    haveI : NeZero (p * P') := ⟨(Nat.mul_pos hp.pos hP'_pos).ne'⟩
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    change (∑ y ∈ Finset.range (p * P'),
      Real.exp (t * ∑ q ∈ insert p S, g q (y : ZMod q))) / ((p * P' : ℕ) : ℝ) = _
    have hsum_eq :
        ∑ y ∈ Finset.range (p * P'), Real.exp (t * ∑ q ∈ insert p S, g q (y : ZMod q)) =
        (∑ z₁ ∈ Finset.range p, Real.exp (t * g p (z₁ : ZMod p))) *
        (∑ z₂ ∈ Finset.range P', Real.exp (t * ∑ q ∈ S, g q (z₂ : ZMod q))) := by
      have hcast_eq : ∀ y ∈ Finset.range (p * P'),
          Real.exp (t * ∑ q ∈ insert p S, g q (y : ZMod q)) =
          Real.exp (t * g p ((ZMod.chineseRemainder hcop (y : ZMod (p * P'))).1)) *
          Real.exp (t * ∑ q ∈ S, g q (((ZMod.chineseRemainder hcop (y : ZMod (p * P'))).2.val : ℕ) : ZMod q)) := by
        intro y _
        rw [Finset.sum_insert hpS, mul_add, Real.exp_add]
        have hcast_prod : ∀ n : ℕ, (n : ZMod p × ZMod P') = ((n : ZMod p), (n : ZMod P')) := by
          intro n
          induction n with
          | zero => rw [Nat.cast_zero, Nat.cast_zero, Nat.cast_zero]; rfl
          | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, Nat.cast_succ, ih]; rfl
        have hcr : ZMod.chineseRemainder hcop (y : ZMod (p * P')) = ((y : ZMod p), (y : ZMod P')) := by
          rw [map_natCast, hcast_prod]
        rw [hcr]
        congr 3
        refine Finset.sum_congr rfl (fun q hq => ?_)
        congr 1
        have hdvd : q ∣ P' := Finset.dvd_prod_of_mem id hq
        have hhom : ZMod.castHom hdvd (ZMod q) (y : ZMod P') = (y : ZMod q) := by
          rw [map_natCast]
        rw [← hhom]
        conv_lhs => rw [← ZMod.natCast_zmod_val (y : ZMod P')]
        rw [map_natCast]
      rw [Finset.sum_congr rfl hcast_eq]
      rw [range_sum_eq_zmod_sum (N := p * P') (fun y =>
        Real.exp (t * g p ((ZMod.chineseRemainder hcop y).1)) *
        Real.exp (t * ∑ q ∈ S, g q (((ZMod.chineseRemainder hcop y).2.val : ℕ) : ZMod q)))]
      have hsum_cr :
          ∑ y : ZMod (p * P'),
            Real.exp (t * g p ((ZMod.chineseRemainder hcop y).1)) *
            Real.exp (t * ∑ q ∈ S, g q (((ZMod.chineseRemainder hcop y).2.val : ℕ) : ZMod q)) =
          ∑ ab : ZMod p × ZMod P',
            Real.exp (t * g p ab.1) *
            Real.exp (t * ∑ q ∈ S, g q ((ab.2.val : ℕ) : ZMod q)) :=
        Fintype.sum_equiv (ZMod.chineseRemainder hcop).toEquiv _ _ (fun _ => rfl)
      rw [hsum_cr, Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum]
      congr 1
      · rw [← range_sum_eq_zmod_sum]
      · rw [← range_sum_eq_zmod_sum (N := P') (fun z₂ =>
          Real.exp (t * ∑ q ∈ S, g q ((z₂.val : ℕ) : ZMod q)))]
        refine Finset.sum_congr rfl (fun z₂ hz₂ => ?_)
        rw [Finset.mem_range] at hz₂
        congr 2
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [ZMod.val_natCast_of_lt hz₂]
    rw [hsum_eq, Nat.cast_mul, mul_div_mul_comm, ih hS']

theorem crt_sum_avg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (g : ∀ p : ℕ, ZMod p → ℂ) :
    (∑ y ∈ Finset.range (∏ p ∈ S, p), ∑ p ∈ S, g p (y : ZMod p)) / ((∏ p ∈ S, p : ℕ) : ℂ) =
    ∑ p ∈ S, (∑ z ∈ Finset.range p, g p (z : ZMod p)) / (p : ℂ) := by
  set P := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp => (hS p hp).pos)
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp_prime := hS p hp
  have hdvd : p ∣ P := Finset.dvd_prod_of_mem id hp
  rcases hdvd with ⟨Q, hQ⟩
  have hQ_pos : 0 < Q := by
    by_contra h0
    have : Q = 0 := by omega
    rw [this, mul_zero] at hQ
    omega
  have hsum_fiber : ∑ y ∈ Finset.range P, g p (y : ZMod p) =
      (Q : ℂ) * ∑ z ∈ Finset.range p, g p (z : ZMod p) := by
    have hbij : ∑ y ∈ Finset.range P, g p (y : ZMod p) =
        ∑ rq ∈ Finset.range p ×ˢ Finset.range Q, g p ((rq.1 + p * rq.2 : ℕ) : ZMod p) := by
      symm
      refine Finset.sum_nbij (fun rq => rq.1 + p * rq.2) ?_ ?_ ?_ ?_
      · intro rq hrq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrq
        rw [Finset.mem_range, hQ]
        nlinarith
      · intro rq₁ hrq₁ rq₂ hrq₂ heq
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrq₁ hrq₂
        have h1 : (rq₁.1 + p * rq₁.2) % p = (rq₂.1 + p * rq₂.2) % p := congrArg (· % p) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hrq₁.1, Nat.mod_eq_of_lt hrq₂.1] at h1
        have h2 : rq₁.2 = rq₂.2 := by
          have : p * rq₁.2 = p * rq₂.2 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp_prime.pos this
        exact Prod.ext h1 h2
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_range, hQ] at hy
        refine ⟨(y % p, y / p), ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.mod_lt y hp_prime.pos, (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr (by linarith)⟩
        · have := Nat.mod_add_div y p; omega
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hinner : ∀ r ∈ Finset.range p,
        ∑ q ∈ Finset.range Q, g p ((r + p * q : ℕ) : ZMod p) =
        (Q : ℂ) * g p (r : ZMod p) := by
      intro r _
      have hcongr : ∀ q ∈ Finset.range Q, g p ((r + p * q : ℕ) : ZMod p) = g p (r : ZMod p) := by
        intro q _
        congr 1
        push_cast
        simp [ZMod.natCast_self]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum_fiber, hQ]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
  push_cast
  field_simp

theorem crt_hoeffding_tail (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hSne : S.Nonempty)
    {B : ℝ} (hB : 0 < B) (g : ∀ p : ℕ, ZMod p → ℝ)
    (hg_bd : ∀ p ∈ S, ∀ z ∈ Finset.range p, |g p (z : ZMod p)| ≤ B)
    (hg_sum : ∀ p ∈ S, ∑ z ∈ Finset.range p, g p (z : ZMod p) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (((Finset.range (∏ p ∈ S, p)).filter
      (fun y => lam ≤ ∑ p ∈ S, g p (y : ZMod p))).card : ℝ) ≤
    Real.exp (-(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2))) * ((∏ p ∈ S, p : ℕ) : ℝ) := by
  set P := ∏ p ∈ S, p
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  set t : ℝ := lam / ((S.card : ℝ) * B ^ 2)
  have ht_pos : 0 < t := by positivity
  set E := (Finset.range P).filter (fun y => lam ≤ ∑ p ∈ S, g p (y : ZMod p))
  have hmarkov : (E.card : ℝ) * Real.exp (t * lam) ≤
      ∑ y ∈ Finset.range P, Real.exp (t * ∑ p ∈ S, g p (y : ZMod p)) := by
    calc (E.card : ℝ) * Real.exp (t * lam)
        = ∑ _y ∈ E, Real.exp (t * lam) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ E, Real.exp (t * ∑ p ∈ S, g p (y : ZMod p)) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have hge : lam ≤ ∑ p ∈ S, g p (y : ZMod p) := (Finset.mem_filter.mp hy).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_pos.le)
      _ ≤ ∑ y ∈ Finset.range P, Real.exp (t * ∑ p ∈ S, g p (y : ZMod p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have havg := crt_exp_avg S hS g t
  have hprod_le :
      ∏ p ∈ S, ((∑ z ∈ Finset.range p, Real.exp (t * g p (z : ZMod p))) / (p : ℝ)) ≤
      Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2)) := by
    calc ∏ p ∈ S, ((∑ z ∈ Finset.range p, Real.exp (t * g p (z : ZMod p))) / (p : ℝ))
        ≤ ∏ _p ∈ S, Real.exp (t ^ 2 * B ^ 2 / 2) := by
          gcongr with p hp
          exact single_hoeffding (hS p hp).one_le hB (g p) (hg_bd p hp) (hg_sum p hp) t
      _ = (Real.exp (t ^ 2 * B ^ 2 / 2)) ^ S.card := Finset.prod_const _
      _ = Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
  have hsum_le : ∑ y ∈ Finset.range P, Real.exp (t * ∑ p ∈ S, g p (y : ZMod p)) ≤
      Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2)) * (P : ℝ) := by
    have h1 : (∑ y ∈ Finset.range P, Real.exp (t * ∑ p ∈ S, g p (y : ZMod p))) / (P : ℝ) ≤
        Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2)) := by
      rw [havg]; exact hprod_le
    rwa [div_le_iff₀ hP_pos] at h1
  have hE_le : (E.card : ℝ) ≤
      Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2) - t * lam) * (P : ℝ) := by
    have hcomb := le_trans hmarkov hsum_le
    have h1 : (E.card : ℝ) ≤
        (Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2)) * (P : ℝ)) / Real.exp (t * lam) := by
      rwa [le_div_iff₀ (Real.exp_pos _)]
    have hrew : (Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2)) * (P : ℝ)) / Real.exp (t * lam) =
        Real.exp ((S.card : ℝ) * (t ^ 2 * B ^ 2 / 2) - t * lam) * (P : ℝ) := by
      rw [Real.exp_sub]; ring
    linarith
  have hexp_eq : (S.card : ℝ) * (t ^ 2 * B ^ 2 / 2) - t * lam =
      -(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2)) := by
    simp only [t]
    field_simp
    ring
  rwa [hexp_eq] at hE_le

theorem prove_claim_4 : claim_4 := by
  intro a ha b h _
  refine ⟨1 / 18432, by norm_num, ?_⟩
  intro ε hε hε_le
  have hε_le1 : ε ≤ 1 := by linarith
  -- Choose H₀ so that H >= 4, H >= 4/ε^4, and ε^7 * H / log H >= log 4
  set M_H : ℝ := 4 / ε ^ 7
  set H₀ : ℕ := max 4 (max (⌈4 / ε ^ 4⌉₊ + 1) (⌈(2 * M_H + 2) ^ 2⌉₊ + 1))
  refine ⟨H₀, by omega, ?_⟩
  intro H hH c hc g g_round hg hgr n₀ hn₀
  dsimp only
  set S := primesInterval ε H
  set P := primeProd ε H
  set x := XVec a H g_round n₀
  set avg : ℂ := ((P : ℂ)⁻¹) * ∑ y' : ZMod P, F_sum a b h ε H c x y'
  set E : Finset (ZMod P) := Finset.univ.filter
    (fun y => ε ^ 2 * ((H : ℝ) / Real.log (H : ℝ)) ≤ ‖F_sum a b h ε H c x y - avg‖)
  have hH4 : 4 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hHε : 4 / ε ^ 4 ≤ (H : ℝ) := by
    have h1 : 4 / ε ^ 4 ≤ (⌈4 / ε ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / ε ^ 4⌉₊ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show ⌈4 / ε ^ 4⌉₊ ≤ H by omega)
    linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast primeProd_pos ε H
  -- Handle empty primesInterval trivially
  by_cases hSne : S.Nonempty
  · -- Nonempty S: define per-prime term F_p
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
    let Fp : ∀ p : ℕ, ZMod p → ℂ := fun p z =>
      c p * ∑ j ∈ Finset.Icc 1 H,
        if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
           ((a : ℤ) * (z.val : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        then lookupX x 0 (j : ℤ) * lookupX x 1 ((j : ℤ) + (p : ℤ) * h)
        else 0
    -- F_sum decomposes as sum over p ∈ S of Fp p (y.val : ZMod p)
    have hF_decomp : ∀ y : ZMod P,
        F_sum a b h ε H c x y = ∑ p ∈ S, Fp p (y.val : ZMod p) := by
      intro y
      unfold F_sum
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hp_prime := hS_prime p hp
      haveI : NeZero p := ⟨hp_prime.ne_zero⟩
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hmod_iff :
          ((a : ℤ) * (y.val : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ↔
          ((a : ℤ) * (((y.val : ZMod p).val : ℕ) : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) := by
        have hval : ((y.val : ZMod p).val : ℕ) = y.val % p := ZMod.val_natCast p y.val
        rw [hval]
        have hdiff : ((a : ℤ) * (y.val : ℤ) + (j : ℤ)) ≡
            ((a : ℤ) * ((y.val % p : ℕ) : ℤ) + (j : ℤ)) [ZMOD (a : ℤ) * (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have hdiv := Nat.div_add_mod y.val p
          refine ⟨-((y.val / p : ℕ) : ℤ), ?_⟩
          have hz : (y.val : ℤ) = (p : ℤ) * ((y.val / p : ℕ) : ℤ) + ((y.val % p : ℕ) : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hz]; ring
        exact ⟨fun h1 => hdiff.symm.trans h1, fun h1 => hdiff.trans h1⟩
      by_cases h1 : (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)
      · by_cases h2 : (a : ℤ) * (y.val : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]
        · simp only [h1.1, h1.2, h2, hmod_iff.mp h2, and_self, if_true]
        · simp only [h1.1, h1.2, h2, mt hmod_iff.mpr h2, and_false, if_false]
      · have hnot : ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
            ((a : ℤ) * (y.val : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])) :=
          fun hc => h1 ⟨hc.1, hc.2.1⟩
        have hnot2 : ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
            ((a : ℤ) * (((y.val : ZMod p).val : ℕ) : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])) :=
          fun hc => h1 ⟨hc.1, hc.2.1⟩
        simp only [hnot, hnot2, if_false]
    -- Bound ‖Fp p z‖ <= 12 / ε^2 for every p ∈ S and z : ZMod p
    have hFp_bd : ∀ p ∈ S, ∀ z : ZMod p, ‖Fp p z‖ ≤ 12 / ε ^ 2 := by
      intro p hp z
      have hp_prime := hS_prime p hp
      have hp_lo : ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
      simp only [Fp, norm_mul, hc p hp_prime, one_mul]
      set T : Finset ℕ := (Finset.Icc 1 H).filter (fun j : ℕ =>
        (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
        ((a : ℤ) * (z.val : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]))
      have hsum_T :
          ∑ j ∈ Finset.Icc 1 H,
            (if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
                ((a : ℤ) * (z.val : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
             then lookupX x 0 (j : ℤ) * lookupX x 1 ((j : ℤ) + (p : ℤ) * h)
             else 0) =
          ∑ j ∈ T, lookupX x 0 (j : ℤ) * lookupX x 1 ((j : ℤ) + (p : ℤ) * h) := by
        rw [← Finset.sum_filter]
      rw [hsum_T]
      have hterm_le : ∀ j ∈ T, ‖lookupX x 0 (j : ℤ) * lookupX x 1 ((j : ℤ) + (p : ℤ) * h)‖ ≤ 4 := by
        intro j hj
        have hx_bd : ∀ i : Fin 2, ∀ k : ℤ, ‖lookupX x i k‖ ≤ 2 := by
          intro i k
          unfold lookupX
          split_ifs with hk
          · simp only [x, XVec]
            have hidx : 1 ≤ a * n₀ + ((k - 1).toNat + 1) := by omega
            exact nearestLattice_norm_le_two (hg i _ hidx) (hgr i _ hidx)
          · simp
        rw [norm_mul]
        calc ‖lookupX x 0 (j : ℤ)‖ * ‖lookupX x 1 ((j : ℤ) + (p : ℤ) * h)‖
            ≤ 2 * 2 := mul_le_mul (hx_bd 0 _) (hx_bd 1 _) (norm_nonneg _) (by norm_num)
          _ = 4 := by norm_num
      have hTcard : (T.card : ℝ) ≤ 3 / ε ^ 2 := by
        -- Injection j ↦ (j - 1) / p into Finset.range (H / p + 1)
        have hinj : Set.InjOn (fun j : ℕ => (j - 1) / p) (T : Set ℕ) := by
          intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
          have h1 := hj₁.2.2.2
          have h2 := hj₂.2.2.2
          have hj₁1 := hj₁.1.1
          have hj₂1 := hj₂.1.1
          have hmod : (j₁ : ℤ) ≡ (j₂ : ℤ) [ZMOD (a : ℤ) * (p : ℤ)] := by
            have hsub := h1.trans h2.symm
            rw [Int.modEq_iff_dvd] at hsub ⊢
            convert hsub using 1; ring
          have hdvd_p : (p : ℤ) ∣ ((j₂ : ℤ) - (j₁ : ℤ)) :=
            dvd_trans (dvd_mul_left (p : ℤ) (a : ℤ)) (Int.modEq_iff_dvd.mp hmod)
          have hmod_nat : (j₁ - 1) % p = (j₂ - 1) % p := by
            have hdvd2 : (p : ℤ) ∣ (((j₂ - 1 : ℕ) : ℤ) - ((j₁ - 1 : ℕ) : ℤ)) := by
              have hc1 : ((j₁ - 1 : ℕ) : ℤ) = (j₁ : ℤ) - 1 := by omega
              have hc2 : ((j₂ - 1 : ℕ) : ℤ) = (j₂ : ℤ) - 1 := by omega
              rw [hc1, hc2]; convert hdvd_p using 1; ring
            have hm : ((j₁ - 1 : ℕ) : ℤ) ≡ ((j₂ - 1 : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
              Int.modEq_iff_dvd.mpr hdvd2
            exact_mod_cast (Int.natCast_modEq_iff.mp hm)
          have hq1 := Nat.div_add_mod (j₁ - 1) p
          have hq2 := Nat.div_add_mod (j₂ - 1) p
          dsimp only at heq
          rw [heq, hmod_nat] at hq1
          omega
        have hmaps : Set.MapsTo (fun j : ℕ => (j - 1) / p) (T : Set ℕ) (Finset.range (H / p + 1) : Set ℕ) := by
          intro j hj
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_Icc] at hj
          have hj2 := hj.1.2
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
        have hcard_nat : T.card ≤ H / p + 1 := by
          have := Finset.card_le_card_of_injOn (fun j => (j - 1) / p) hmaps hinj
          rwa [Finset.card_range] at this
        have hdiv_le : ((H / p : ℕ) : ℝ) ≤ 2 / ε ^ 2 := by
          have h1 : ((H / p : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) := Nat.cast_div_le
          have h2 : (H : ℝ) / (p : ℝ) ≤ (H : ℝ) / (ε ^ 2 / 2 * (H : ℝ)) :=
            div_le_div_of_nonneg_left hHpos.le (by positivity) hp_lo
          have h3 : (H : ℝ) / (ε ^ 2 / 2 * (H : ℝ)) = 2 / ε ^ 2 := by field_simp
          linarith
        have h1_le : (1 : ℝ) ≤ 1 / ε ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg ε]
        have hcardR : (T.card : ℝ) ≤ ((H / p : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
        have h3eq : (2 : ℝ) / ε ^ 2 + 1 / ε ^ 2 = 3 / ε ^ 2 := by ring
        linarith
      calc ‖∑ j ∈ T, lookupX x 0 (j : ℤ) * lookupX x 1 ((j : ℤ) + (p : ℤ) * h)‖
          ≤ ∑ j ∈ T, ‖lookupX x 0 (j : ℤ) * lookupX x 1 ((j : ℤ) + (p : ℤ) * h)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ T, (4 : ℝ) := Finset.sum_le_sum hterm_le
        _ = (T.card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 / ε ^ 2) * 4 := by gcongr
        _ = 12 / ε ^ 2 := by ring
    -- Center each Fp
    let meanP : ℕ → ℂ := fun p => (∑ z ∈ Finset.range p, Fp p (z : ZMod p)) / (p : ℂ)
    let Gp : ∀ p : ℕ, ZMod p → ℂ := fun p z => Fp p z - meanP p
    have havg_eq : avg = ∑ p ∈ S, meanP p := by
      simp only [avg]
      rw [← range_sum_eq_zmod_sum (N := P) (fun y => F_sum a b h ε H c x y)]
      have hcongr : ∀ y ∈ Finset.range P,
          F_sum a b h ε H c x (y : ZMod P) = ∑ p ∈ S, Fp p (y : ZMod p) := by
        intro y hy
        rw [hF_decomp (y : ZMod P)]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)]
      rw [Finset.sum_congr rfl hcongr, inv_mul_eq_div]
      exact crt_sum_avg S hS_prime Fp
    have hGp_sum : ∀ p ∈ S, ∑ z ∈ Finset.range p, Gp p (z : ZMod p) = 0 := by
      intro p hp
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hS_prime p hp).ne_zero
      simp only [Gp, meanP, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    have hGp_bd : ∀ p ∈ S, ∀ z : ZMod p, ‖Gp p z‖ ≤ 24 / ε ^ 2 := by
      intro p hp z
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS_prime p hp).pos
      have hmean_bd : ‖meanP p‖ ≤ 12 / ε ^ 2 := by
        simp only [meanP, norm_div, Complex.norm_natCast]
        rw [div_le_iff₀ hp_pos]
        calc ‖∑ w ∈ Finset.range p, Fp p (w : ZMod p)‖
            ≤ ∑ w ∈ Finset.range p, ‖Fp p (w : ZMod p)‖ := norm_sum_le _ _
          _ ≤ ∑ _w ∈ Finset.range p, (12 / ε ^ 2) := Finset.sum_le_sum (fun w _ => hFp_bd p hp _)
          _ = (p : ℝ) * (12 / ε ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (12 / ε ^ 2) * (p : ℝ) := mul_comm _ _
      calc ‖Gp p z‖ = ‖Fp p z - meanP p‖ := rfl
        _ ≤ ‖Fp p z‖ + ‖meanP p‖ := norm_sub_le _ _
        _ ≤ 12 / ε ^ 2 + 12 / ε ^ 2 := add_le_add (hFp_bd p hp z) hmean_bd
        _ = 24 / ε ^ 2 := by ring
    -- Apply crt_hoeffding_tail to +Re, -Re, +Im, -Im
    set L : ℝ := ε ^ 2 * ((H : ℝ) / Real.log (H : ℝ))
    set lam : ℝ := L / Real.sqrt 2
    have hL_pos : 0 < L := by positivity
    have hlam_pos : 0 < lam := by positivity
    set B : ℝ := 24 / ε ^ 2
    have hB_pos : 0 < B := by positivity
    have htail : ∀ (proj : ℂ → ℝ) (hproj_lin : ∀ z₁ z₂, proj (z₁ + z₂) = proj z₁ + proj z₂)
        (hproj_zero : proj 0 = 0) (hproj_bd : ∀ z, |proj z| ≤ ‖z‖),
        (((Finset.range P).filter
          (fun y => lam ≤ ∑ p ∈ S, proj (Gp p (y : ZMod p)))).card : ℝ) ≤
        Real.exp (-(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2))) * (P : ℝ) := by
      intro proj hlin h0 hbd
      have hproj_sum : ∀ p ∈ S, ∑ z ∈ Finset.range p, proj (Gp p (z : ZMod p)) = 0 := by
        intro p hp
        have hmap : ∀ (T : Finset ℕ) (f : ℕ → ℂ),
            ∑ z ∈ T, proj (f z) = proj (∑ z ∈ T, f z) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp [h0]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
        rw [hmap, hGp_sum p hp, h0]
      exact crt_hoeffding_tail S hS_prime hSne hB_pos (fun p z => proj (Gp p z))
        (fun p hp z _ => le_trans (hbd _) (hGp_bd p hp _)) hproj_sum hlam_pos
    have hE_card_range : (E.card : ℝ) ≤
        4 * Real.exp (-(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2))) * (P : ℝ) := by
      set E1 := (Finset.range P).filter (fun y => lam ≤ ∑ p ∈ S, (Gp p (y : ZMod p)).re)
      set E2 := (Finset.range P).filter (fun y => lam ≤ ∑ p ∈ S, -(Gp p (y : ZMod p)).re)
      set E3 := (Finset.range P).filter (fun y => lam ≤ ∑ p ∈ S, (Gp p (y : ZMod p)).im)
      set E4 := (Finset.range P).filter (fun y => lam ≤ ∑ p ∈ S, -(Gp p (y : ZMod p)).im)
      have hcard_le_union : E.card ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (fun y₁ _ y₂ _ h => ZMod.val_injective P h)
        intro y hy
        rw [Finset.mem_coe] at hy ⊢
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hval_lt : y.val ∈ Finset.range P := Finset.mem_range.mpr y.val_lt
        have hdiff_eq : F_sum a b h ε H c x y - avg = ∑ p ∈ S, Gp p (y.val : ZMod p) := by
          rw [hF_decomp y, havg_eq, ← Finset.sum_sub_distrib]
        rw [hdiff_eq] at hy
        set Z : ℂ := ∑ p ∈ S, Gp p (y.val : ZMod p)
        have hre_or_im : lam ≤ |Z.re| ∨ lam ≤ |Z.im| := by
          by_contra hnot
          push_neg at hnot
          have h1 : Z.re ^ 2 < lam ^ 2 := by nlinarith [abs_nonneg Z.re, sq_abs Z.re]
          have h2 : Z.im ^ 2 < lam ^ 2 := by nlinarith [abs_nonneg Z.im, sq_abs Z.im]
          have hnorm_sq : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hlam_sq : 2 * lam ^ 2 = L ^ 2 := by
            simp only [lam, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
            ring
          have hL_sq : L ^ 2 ≤ ‖Z‖ ^ 2 := by nlinarith
          linarith
        simp only [Finset.mem_union, E1, E2, E3, E4, Finset.mem_filter, hval_lt, true_and]
        have hre_sum : Z.re = ∑ p ∈ S, (Gp p (y.val : ZMod p)).re := Complex.re_sum _ _
        have him_sum : Z.im = ∑ p ∈ S, (Gp p (y.val : ZMod p)).im := Complex.im_sum _ _
        rcases hre_or_im with hre | him
        · rcases le_or_gt 0 Z.re with hnn | hneg
          · left; left; left; rwa [abs_of_nonneg hnn, hre_sum] at hre
          · left; left; right
            rw [abs_of_neg hneg] at hre
            rw [Finset.sum_neg_distrib, ← hre_sum]; exact hre
        · rcases le_or_gt 0 Z.im with hnn | hneg
          · left; right; rwa [abs_of_nonneg hnn, him_sum] at him
          · right
            rw [abs_of_neg hneg] at him
            rw [Finset.sum_neg_distrib, ← him_sum]; exact him
      have hunion : ((E1 ∪ E2 ∪ E3 ∪ E4).card : ℝ) ≤
          (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
        have h1 := Finset.card_union_le (E1 ∪ E2 ∪ E3) E4
        have h2 := Finset.card_union_le (E1 ∪ E2) E3
        have h3 := Finset.card_union_le E1 E2
        have htot : (E1 ∪ E2 ∪ E3 ∪ E4).card ≤ E1.card + E2.card + E3.card + E4.card := by omega
        exact_mod_cast htot
      have hE1 := htail Complex.re Complex.add_re Complex.zero_re Complex.abs_re_le_norm
      have hE2 := htail (fun z => -z.re) (fun z₁ z₂ => by simp; ring) (by simp)
        (fun z => by rw [abs_neg]; exact Complex.abs_re_le_norm z)
      have hE3 := htail Complex.im Complex.add_im Complex.zero_im Complex.abs_im_le_norm
      have hE4 := htail (fun z => -z.im) (fun z₁ z₂ => by simp; ring) (by simp)
        (fun z => by rw [abs_neg]; exact Complex.abs_im_le_norm z)
      have hle_R : (E.card : ℝ) ≤ ((E1 ∪ E2 ∪ E3 ∪ E4).card : ℝ) := by exact_mod_cast hcard_le_union
      linarith
    -- Compare exponent with 2 * ε^7 * (H / log H)
    have hScard_le : (S.card : ℝ) ≤ 4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) :=
      primesInterval_card_le hε hH4 hHε
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
    have hexp_ge : 2 * ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)) ≤
        lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2) := by
      have hlam_sq : lam ^ 2 = ε ^ 4 * ((H : ℝ) / Real.log (H : ℝ)) ^ 2 / 2 := by
        simp only [lam, L, div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        ring
      have hden_le : 2 * (S.card : ℝ) * B ^ 2 ≤
          (4608 / ε ^ 2) * ((H : ℝ) / Real.log (H : ℝ)) := by
        have hB2 : B ^ 2 = 576 / ε ^ 4 := by simp only [B]; ring
        rw [hB2]
        have h1 : 2 * (S.card : ℝ) * (576 / ε ^ 4) ≤
            2 * (4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) * (576 / ε ^ 4) := by gcongr
        have h2 : 2 * (4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) * (576 / ε ^ 4) =
            (4608 / ε ^ 2) * ((H : ℝ) / Real.log (H : ℝ)) := by field_simp; ring
        linarith
      have hstep : (ε ^ 6 / 9216) * ((H : ℝ) / Real.log (H : ℝ)) ≤
          lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2) := by
        rw [hlam_sq]
        calc (ε ^ 6 / 9216) * ((H : ℝ) / Real.log (H : ℝ))
            = (ε ^ 4 * ((H : ℝ) / Real.log (H : ℝ)) ^ 2 / 2) /
                ((4608 / ε ^ 2) * ((H : ℝ) / Real.log (H : ℝ))) := by field_simp; ring
          _ ≤ (ε ^ 4 * ((H : ℝ) / Real.log (H : ℝ)) ^ 2 / 2) /
                (2 * (S.card : ℝ) * B ^ 2) := by gcongr
      have hε_comp : 2 * ε ^ 7 ≤ ε ^ 6 / 9216 := by
        have hε6 : 0 < ε ^ 6 := by positivity
        have : 2 * ε ^ 7 = ε ^ 6 * (2 * ε) := by ring
        rw [this]
        have h2e : 2 * ε ≤ 1 / 9216 := by linarith
        nlinarith
      have hHlog_pos : 0 < (H : ℝ) / Real.log (H : ℝ) := by positivity
      calc 2 * ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))
          ≤ (ε ^ 6 / 9216) * ((H : ℝ) / Real.log (H : ℝ)) := by gcongr
        _ ≤ _ := hstep
    -- Show 4 * exp(-ε^7 * H / log H) <= 1
    have h4exp : 4 * Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) ≤ 1 := by
      have hH_div_ge : M_H ≤ (H : ℝ) / Real.log (H : ℝ) := by
        have hsqrt_ge : 2 * M_H + 2 ≤ Real.sqrt (H : ℝ) := by
          have h1 : (2 * M_H + 2) ^ 2 ≤ (H : ℝ) := by
            have hc : (2 * M_H + 2) ^ 2 ≤ (⌈(2 * M_H + 2) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
            have hle : ⌈(2 * M_H + 2) ^ 2⌉₊ ≤ H := by omega
            have hleR : (⌈(2 * M_H + 2) ^ 2⌉₊ : ℝ) ≤ (H : ℝ) := by exact_mod_cast hle
            linarith
          exact Real.le_sqrt_of_sq_le h1
        have hlog_le : Real.log (H : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
          have h1 : Real.log (Real.sqrt (H : ℝ)) ≤ Real.sqrt (H : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hHpos)
          rw [Real.log_sqrt hHpos.le] at h1
          linarith
        have hdiv_ge : Real.sqrt (H : ℝ) / 2 ≤ (H : ℝ) / Real.log (H : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hlogH_pos]
          have hsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
          nlinarith
        linarith
      have hge4 : 4 ≤ ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)) := by
        have h1 : ε ^ 7 * M_H = 4 := by simp only [M_H]; field_simp
        have h2 : ε ^ 7 * M_H ≤ ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)) := by gcongr
        linarith
      have hlog4 : Real.log 4 ≤ ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)) :=
        le_trans real_log_four_le_two (by linarith)
      have hexp_ge4 : (4 : ℝ) ≤ Real.exp (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) := by
        have := Real.exp_le_exp.mpr hlog4
        rwa [Real.exp_log (by norm_num)] at this
      rw [neg_mul, Real.exp_neg]
      have : 4 * (Real.exp (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))))⁻¹ =
          4 / Real.exp (ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ))) := by ring
      rw [this, div_le_one (Real.exp_pos _)]
      exact hexp_ge4
    have hexp_split : 4 * Real.exp (-(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2))) ≤
        Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) := by
      have h1 : Real.exp (-(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2))) ≤
          Real.exp (-(2 * ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(2 * ε ^ 7 * ((H : ℝ) / Real.log (H : ℝ)))) =
          Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) *
          Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpos := Real.exp_pos (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ)))
      calc 4 * Real.exp (-(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2)))
          ≤ 4 * (Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) *
              Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ)))) := by linarith
        _ = (4 * Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ)))) *
              Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) := by ring
        _ ≤ 1 * Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) := by gcongr
        _ = Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) := one_mul _
    calc (E.card : ℝ)
        ≤ 4 * Real.exp (-(lam ^ 2 / (2 * (S.card : ℝ) * B ^ 2))) * (P : ℝ) := hE_card_range
      _ ≤ Real.exp (-(ε ^ 7) * ((H : ℝ) / Real.log (H : ℝ))) * (P : ℝ) := by gcongr
  · -- Empty S: F_sum is identically 0, so E is empty
    rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hF0 : ∀ y : ZMod P, F_sum a b h ε H c x y = 0 := by
      intro y; unfold F_sum; change ∑ p ∈ S, _ = 0; rw [hSne, Finset.sum_empty]
    have havg0 : avg = 0 := by
      simp only [avg, hF0, Finset.sum_const_zero, mul_zero]
    have hE0 : E = ∅ := by
      ext y
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hF0, havg0, sub_zero,
        norm_zero, Finset.notMem_empty, iff_false, not_le]
      positivity
    rw [hE0, Finset.card_empty, Nat.cast_zero]
    positivity

-- ============================================================================
-- Part 4: Discrete Fourier Transform and Proof of claim_5 (Lemma 3.6)
-- ============================================================================

theorem eChar_zero : eChar 0 = 1 := by
  unfold eChar; simp

theorem eChar_add (α β : ℝ) : eChar (α + β) = eChar α * eChar β := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem eChar_neg (α : ℝ) : eChar (-α) = (eChar α)⁻¹ := by
  unfold eChar
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

theorem eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  rw [Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  push_cast; ring

theorem eChar_add_int (α : ℝ) (k : ℤ) : eChar (α + (k : ℝ)) = eChar α := by
  rw [eChar_add, eChar_int, mul_one]

theorem norm_eChar (α : ℝ) : ‖eChar α‖ = 1 := by
  unfold eChar
  have hrew : (2 * Real.pi * Complex.I * (α : ℂ)) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * α)

theorem star_eChar (α : ℝ) : starRingEnd ℂ (eChar α) = eChar (-α) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem eChar_pow_nat (α : ℝ) (j : ℕ) : eChar ((j : ℝ) * α) = (eChar α) ^ j := by
  unfold eChar
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem sum_eChar_range {M : ℕ} (hM : 1 ≤ M) (k : ℤ) :
    ∑ j ∈ Finset.range M, eChar ((j : ℝ) * (k : ℝ) / (M : ℝ)) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set ω : ℂ := eChar ((k : ℝ) / (M : ℝ))
  have hpow : ∀ j : ℕ, eChar ((j : ℝ) * (k : ℝ) / (M : ℝ)) = ω ^ j := by
    intro j
    rw [mul_div_assoc]
    exact eChar_pow_nat ((k : ℝ) / (M : ℝ)) j
  simp_rw [hpow]
  by_cases hdvd : (M : ℤ) ∣ k
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hω : ω = 1 := by
      simp only [ω]
      have hdiv : (((M : ℤ) * q : ℤ) : ℝ) / (M : ℝ) = (q : ℝ) := by
        push_cast; field_simp
      rw [hdiv]
      exact eChar_int q
    simp [hω]
  · rw [if_neg hdvd]
    have hω_ne : ω ≠ 1 := by
      intro h1
      apply hdvd
      simp only [ω, eChar, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hdiv : (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
        have hq' : (2 * (Real.pi : ℂ) * Complex.I) * (((k : ℝ) / (M : ℝ) : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
          linear_combination hq
        exact mul_left_cancel₀ hpi_ne hq'
      have hdivR : (k : ℝ) / (M : ℝ) = (q : ℝ) := by exact_mod_cast hdiv
      have hmulR : (k : ℝ) = (M : ℝ) * (q : ℝ) := by
        rwa [div_eq_iff hMpos.ne', mul_comm] at hdivR
      have hmulZ : k = (M : ℤ) * q := by exact_mod_cast hmulR
      exact ⟨q, hmulZ⟩
    rw [geom_sum_eq hω_ne]
    have hωM : ω ^ M = 1 := by
      rw [← eChar_pow_nat]
      have hdiv : (M : ℝ) * ((k : ℝ) / (M : ℝ)) = (k : ℝ) := mul_div_cancel₀ _ hMpos.ne'
      rw [hdiv]
      exact eChar_int k
    rw [hωM, sub_self, zero_div]

set_option maxHeartbeats 1000000 in
theorem prove_claim_5 : claim_5 := by
  intro a ha b h
  refine ⟨4 * |(h : ℝ)| + 8, by positivity, ?_⟩
  intro ε hε
  set H₀ : ℕ := max 4 (⌈4 / ε ^ 4⌉₊ + 1)
  refine ⟨H₀, by omega, ?_⟩
  intro H hH haH c hc x₁ x₂ hx
  have hH4 : 4 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hHε : 4 / ε ^ 4 ≤ (H : ℝ) := by
    have h1 : 4 / ε ^ 4 ≤ (⌈4 / ε ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / ε ^ 4⌉₊ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show ⌈4 / ε ^ 4⌉₊ ≤ H by omega)
    linarith
  set M := H / a
  have hH_eq : a * M = H := Nat.mul_div_cancel' haH
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have : M = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
    rw [this, mul_zero] at hH_eq
    omega
  -- Periodic extensions y₁, y₂ : ℤ → ℂ of period H
  let y₁ : ℤ → ℂ := fun k => x₁ (if k % (H : ℤ) = 0 then (H : ℤ) else k % (H : ℤ))
  let y₂ : ℤ → ℂ := fun k => x₂ (if k % (H : ℤ) = 0 then (H : ℤ) else k % (H : ℤ))
  have hy_eq : ∀ j : ℤ, 1 ≤ j → j ≤ (H : ℤ) → y₁ j = x₁ j ∧ y₂ j = x₂ j := by
    intro j hj1 hj2
    by_cases hjeq : j = (H : ℤ)
    · subst hjeq; simp [y₁, y₂]
    · have hlt : j < (H : ℤ) := lt_of_le_of_ne hj2 hjeq
      have hmod : j % (H : ℤ) = j := Int.emod_eq_of_lt (by omega) hlt
      have hne0 : j ≠ 0 := by omega
      simp only [y₁, y₂, hmod, if_neg hne0, and_self]
  have hy_bd : ∀ k : ℤ, ‖y₁ k‖ ≤ 1 ∧ ‖y₂ k‖ ≤ 1 := by
    intro k
    simp only [y₁, y₂]
    split_ifs with h0
    · exact hx (H : ℤ) (by omega) le_rfl
    · have hnn : 0 ≤ k % (H : ℤ) := Int.emod_nonneg k (by omega)
      have hlt : k % (H : ℤ) < (H : ℤ) := Int.emod_lt_of_pos k (by omega)
      exact hx (k % (H : ℤ)) (by omega) (by omega)
  have hy_per : ∀ k : ℤ, y₂ (k + (H : ℤ)) = y₂ k := by
    intro k; simp [y₂]
  -- Periodic bilinear sum G1_sum
  set LHS : ℂ := ∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) *
    ∑ j ∈ Finset.Icc 1 H,
      if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
         ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
      then x₁ (j : ℤ) * x₂ ((j : ℤ) + (p : ℤ) * h)
      else 0
  set G1_sum : ℂ := ∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) *
    ∑ j ∈ Finset.range H,
      if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
      then y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h)
      else 0
  -- Step 1: Boundary error ‖LHS - G1_sum‖ <= 4 * |h| * ε^2 * H / log H
  have hbd_err : ‖LHS - G1_sum‖ ≤ 4 * |(h : ℝ)| * ε ^ 2 * ((H : ℝ) / Real.log (H : ℝ)) := by
    -- Rewrite G1_sum inner sum over Icc 1 H instead of range H
    have hG1_Icc : ∀ p : ℕ,
        ∑ j ∈ Finset.range H,
          (if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h) else 0) =
        ∑ j ∈ Finset.Icc 1 H,
          (if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h) else 0) := by
      intro p
      have hr : Finset.range H = insert 0 (Finset.Icc 1 (H - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hi : Finset.Icc 1 H = insert H (Finset.Icc 1 (H - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hr, hi, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]
      congr 1
      have hmod_eq : ((0 : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) ↔ ((H : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) := by
        have hH0 : ((H : ℤ) ≡ (0 : ℤ) [ZMOD (a : ℤ)]) := by
          rw [Int.modEq_iff_dvd, zero_sub, dvd_neg]
          exact_mod_cast haH
        exact ⟨fun h1 => hH0.trans h1, fun h1 => hH0.symm.trans h1⟩
      have hy01 : y₁ 0 = y₁ (H : ℤ) := by simp [y₁]
      have hy02 : y₂ ((0 : ℤ) + (p : ℤ) * h) = y₂ ((H : ℤ) + (p : ℤ) * h) := by
        rw [zero_add, add_comm (H : ℤ), hy_per]
      by_cases h0 : (0 : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]
      · simp only [Nat.cast_zero, h0, hmod_eq.mp h0, if_true, hy01, hy02]
      · simp only [Nat.cast_zero, h0, mt hmod_eq.mpr h0, if_false]
    have hdiff_eq : LHS - G1_sum =
        ∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) *
          ∑ j ∈ Finset.Icc 1 H,
            if ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
               ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
            then -(y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h))
            else 0 := by
      simp only [LHS, G1_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hG1_Icc p, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjI := Finset.mem_Icc.mp hj
      by_cases h1 : (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)
      · have hye1 := (hy_eq (j : ℤ) (by omega) (by omega)).1
        have hye2 := (hy_eq ((j : ℤ) + (p : ℤ) * h) h1.1 h1.2).2
        by_cases h2 : (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]
        · simp [h1, h2, hye1, hye2]
        · simp [h1, h2]
      · by_cases h2 : (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)] <;> simp [h1, h2]
    rw [hdiff_eq]
    calc ‖∑ p ∈ primesInterval ε H, _‖
        ≤ ∑ p ∈ primesInterval ε H, ‖(c p / (p : ℂ)) *
            ∑ j ∈ Finset.Icc 1 H,
              if ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
                 ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
              then -(y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h))
              else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ primesInterval ε H, |(h : ℝ)| := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_prime := (Finset.mem_filter.mp hp).2.1
          rw [norm_mul, norm_div, hc p hp_prime, Complex.norm_natCast]
          set Bad : Finset ℕ := (Finset.Icc 1 H).filter (fun j =>
            ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)))
          have hbad_card : (Bad.card : ℝ) ≤ (p : ℝ) * |(h : ℝ)| := by
            by_cases hh0 : 0 ≤ h
            · have hsub : Bad ⊆ Finset.Icc (H + 1 - p * h.toNat) H := by
                intro j hj
                simp only [Bad, Finset.mem_filter, Finset.mem_Icc] at hj
                rw [Finset.mem_Icc]
                have hcast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh0
                have hph : (p : ℤ) * h = ((p * h.toNat : ℕ) : ℤ) := by rw [Nat.cast_mul, hcast]
                rw [hph] at hj
                omega
              have hle : Bad.card ≤ p * h.toNat := by
                have h1 := Finset.card_le_card hsub
                rw [Nat.card_Icc] at h1
                omega
              have hleR : (Bad.card : ℝ) ≤ (p : ℝ) * (h.toNat : ℝ) := by exact_mod_cast hle
              have hh_eq : (h.toNat : ℝ) = |(h : ℝ)| := by
                rw [abs_of_nonneg (by exact_mod_cast hh0)]
                exact_mod_cast Int.toNat_of_nonneg hh0
              rwa [hh_eq] at hleR
            · push_neg at hh0
              have hsub : Bad ⊆ Finset.Icc 1 (p * (-h).toNat) := by
                intro j hj
                simp only [Bad, Finset.mem_filter, Finset.mem_Icc] at hj
                rw [Finset.mem_Icc]
                have hcast : ((-h).toNat : ℤ) = -h := Int.toNat_of_nonneg (by omega)
                have hph : (p : ℤ) * h = -((p * (-h).toNat : ℕ) : ℤ) := by
                  rw [Nat.cast_mul, hcast]; ring
                rw [hph] at hj
                omega
              have hle : Bad.card ≤ p * (-h).toNat := by
                have h1 := Finset.card_le_card hsub
                rw [Nat.card_Icc] at h1
                omega
              have hleR : (Bad.card : ℝ) ≤ (p : ℝ) * ((-h).toNat : ℝ) := by exact_mod_cast hle
              have hh_eq : ((-h).toNat : ℝ) = |(h : ℝ)| := by
                rw [abs_of_neg (by exact_mod_cast hh0)]
                have : ((-h).toNat : ℤ) = -h := Int.toNat_of_nonneg (by omega)
                exact_mod_cast this
              rwa [hh_eq] at hleR
          have hinner_le : ‖∑ j ∈ Finset.Icc 1 H,
              if ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧
                 ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
              then -(y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h))
              else 0‖ ≤ (Bad.card : ℝ) := by
            calc ‖∑ j ∈ Finset.Icc 1 H, _‖
                ≤ ∑ j ∈ Finset.Icc 1 H, ‖if ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧
                      (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)) ∧ ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)])
                    then -(y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h)) else 0‖ := norm_sum_le _ _
              _ ≤ ∑ j ∈ Finset.Icc 1 H, (if j ∈ Bad then (1 : ℝ) else 0) := by
                  refine Finset.sum_le_sum (fun j hj => ?_)
                  by_cases hb : j ∈ Bad
                  · rw [if_pos hb]
                    split_ifs
                    · rw [norm_neg, norm_mul]
                      exact mul_le_one₀ (hy_bd _).1 (norm_nonneg _) (hy_bd _).2
                    · simp
                  · rw [if_neg hb]
                    have hok : (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) := by
                      by_contra hnot
                      exact hb (Finset.mem_filter.mpr ⟨hj, hnot⟩)
                    simp [hok]
              _ = (Bad.card : ℝ) := by
                  rw [← Finset.sum_filter]
                  have hfilt : (Finset.Icc 1 H).filter (fun j => j ∈ Bad) = Bad := by
                    ext j; simp [Bad]
                  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          calc (1 / (p : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, _‖
              ≤ (1 / (p : ℝ)) * (Bad.card : ℝ) := by gcongr
            _ ≤ (1 / (p : ℝ)) * ((p : ℝ) * |(h : ℝ)|) := by gcongr
            _ = |(h : ℝ)| := by field_simp
      _ = ((primesInterval ε H).card : ℝ) * |(h : ℝ)| := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) * |(h : ℝ)| := by
          have := primesInterval_card_le hε hH4 hHε; gcongr
      _ = 4 * |(h : ℝ)| * ε ^ 2 * ((H : ℝ) / Real.log (H : ℝ)) := by ring
  -- Step 2: Discrete Fourier Transform on Finset.range H
  let G₁ : ℕ → ℂ := fun ξ =>
    (1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y₁ (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))
  let G₂ : ℕ → ℂ := fun ζ =>
    (1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y₂ (j : ℤ) * eChar (-((j : ℝ) * (ζ : ℝ)) / (H : ℝ))
  have hFourier : ∀ (y : ℤ → ℂ) (hy_p : ∀ k : ℤ, y (k + (H : ℤ)) = y k) (k : ℤ),
      y k = ∑ ξ ∈ Finset.range H,
        ((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
          eChar (((k : ℝ) * (ξ : ℝ)) / (H : ℝ)) := by
    intro y hy_p k
    have hmod_y : y k = y (k % (H : ℤ)) := by
      have hdiv := Int.emod_add_mul_ediv k (H : ℤ)
      have hper_mul : ∀ m : ℤ, ∀ r : ℤ, y (r + (H : ℤ) * m) = y r := by
        intro m r
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have : r + (H : ℤ) * ((n : ℤ) + 1) = (r + (H : ℤ) * (n : ℤ)) + (H : ℤ) := by ring
          rw [this, hy_p, ih]
        | pred n ih =>
          have : r + (H : ℤ) * (-(n : ℤ) - 1) + (H : ℤ) = r + (H : ℤ) * (-(n : ℤ)) := by ring
          rw [← hy_p, this, ih]
      conv_lhs => rw [← hdiv]
      exact hper_mul (k / (H : ℤ)) (k % (H : ℤ))
    set r0 := (k % (H : ℤ)).toNat
    have hr0_lt : r0 < H := by
      have hlt : k % (H : ℤ) < (H : ℤ) := Int.emod_lt_of_pos k (by omega)
      have hnn : 0 ≤ k % (H : ℤ) := Int.emod_nonneg k (by omega)
      omega
    have hr0_eq : (r0 : ℤ) = k % (H : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hswap :
        ∑ ξ ∈ Finset.range H,
          ((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
            eChar (((k : ℝ) * (ξ : ℝ)) / (H : ℝ)) =
        (1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) *
          ∑ ξ ∈ Finset.range H, eChar (((ξ : ℝ) * ((k - (j : ℤ) : ℤ) : ℝ)) / (H : ℝ)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [mul_assoc, ← eChar_add]
      congr 2; push_cast; ring
    rw [hswap]
    have hinner : ∀ j ∈ Finset.range H,
        ∑ ξ ∈ Finset.range H, eChar (((ξ : ℝ) * ((k - (j : ℤ) : ℤ) : ℝ)) / (H : ℝ)) =
        if j = r0 then (H : ℂ) else 0 := by
      intro j hj
      rw [sum_eChar_range (by omega)]
      have hiff : ((H : ℤ) ∣ k - (j : ℤ)) ↔ j = r0 := by
        rw [Finset.mem_range] at hj
        constructor
        · intro hdvd
          have hm : (j : ℤ) ≡ k [ZMOD (H : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
          have h1 : (j : ℤ) % (H : ℤ) = k % (H : ℤ) := hm
          rw [Int.emod_eq_of_lt (by omega) (by omega), ← hr0_eq] at h1
          exact_mod_cast h1
        · rintro rfl
          rw [hr0_eq]
          have hdiv := Int.emod_add_mul_ediv k (H : ℤ)
          exact ⟨k / (H : ℤ), by linarith⟩
      by_cases h : j = r0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    have hsum_single : ∑ j ∈ Finset.range H, y (j : ℤ) *
        ∑ ξ ∈ Finset.range H, eChar (((ξ : ℝ) * ((k - (j : ℤ) : ℤ) : ℝ)) / (H : ℝ)) =
        y (r0 : ℤ) * (H : ℂ) := by
      have hcongr : ∀ j ∈ Finset.range H,
          y (j : ℤ) * ∑ ξ ∈ Finset.range H, eChar (((ξ : ℝ) * ((k - (j : ℤ) : ℤ) : ℝ)) / (H : ℝ)) =
          if j = r0 then y (r0 : ℤ) * (H : ℂ) else 0 := by
        intro j hj
        rw [hinner j hj]
        split_ifs with h
        · subst h; rfl
        · simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ r0, if_pos (Finset.mem_range.mpr hr0_lt)]
    rw [hsum_single, hr0_eq, ← hmod_y]
    have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
    field_simp
  -- Parseval: ∑ ξ < H, ‖G_i ξ‖^2 <= 1
  have hParseval : ∀ (y : ℤ → ℂ), (∀ k : ℤ, ‖y k‖ ≤ 1) →
      ∑ ξ ∈ Finset.range H,
        ‖(1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) *
          eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))‖ ^ 2 ≤ 1 := by
    intro y hy
    have hsumC :
        (∑ ξ ∈ Finset.range H,
          (((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) *
            eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
           starRingEnd ℂ ((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) *
            eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))))) =
        (1 / (H : ℂ)) * ∑ j ∈ Finset.range H, (y (j : ℤ) * starRingEnd ℂ (y (j : ℤ))) := by
      have hrew : ∀ ξ ∈ Finset.range H,
          ((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
          starRingEnd ℂ ((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))) =
          (1 / ((H : ℂ) * (H : ℂ))) *
            ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              y (j₁ : ℤ) * starRingEnd ℂ (y (j₂ : ℤ)) *
                eChar (((ξ : ℝ) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) / (H : ℝ)) := by
        intro ξ _
        simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, star_eChar]
        have h1 : (1 / (H : ℂ)) * (∑ j₁ ∈ Finset.range H, y (j₁ : ℤ) * eChar (-((j₁ : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
            ((1 / (H : ℂ)) * ∑ j₂ ∈ Finset.range H, starRingEnd ℂ (y (j₂ : ℤ)) * eChar (-(-((j₂ : ℝ) * (ξ : ℝ)) / (H : ℝ)))) =
            (1 / ((H : ℂ) * (H : ℂ))) *
              ((∑ j₁ ∈ Finset.range H, y (j₁ : ℤ) * eChar (-((j₁ : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
               (∑ j₂ ∈ Finset.range H, starRingEnd ℂ (y (j₂ : ℤ)) * eChar (-(-((j₂ : ℝ) * (ξ : ℝ)) / (H : ℝ))))) := by ring
        rw [h1, Finset.sum_mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))
        have he : eChar (-((j₁ : ℝ) * (ξ : ℝ)) / (H : ℝ)) * eChar (-(-((j₂ : ℝ) * (ξ : ℝ)) / (H : ℝ))) =
            eChar (((ξ : ℝ) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) / (H : ℝ)) := by
          rw [← eChar_add]; congr 1; push_cast; ring
        calc y (j₁ : ℤ) * eChar (-((j₁ : ℝ) * (ξ : ℝ)) / (H : ℝ)) *
              (starRingEnd ℂ (y (j₂ : ℤ)) * eChar (-(-((j₂ : ℝ) * (ξ : ℝ)) / (H : ℝ))))
            = y (j₁ : ℤ) * starRingEnd ℂ (y (j₂ : ℤ)) *
              (eChar (-((j₁ : ℝ) * (ξ : ℝ)) / (H : ℝ)) * eChar (-(-((j₂ : ℝ) * (ξ : ℝ)) / (H : ℝ)))) := by ring
          _ = _ := by rw [he]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_comm]
      have hswap2 : ∀ j₁ ∈ Finset.range H,
          ∑ ξ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            y (j₁ : ℤ) * starRingEnd ℂ (y (j₂ : ℤ)) *
              eChar (((ξ : ℝ) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) / (H : ℝ)) =
          y (j₁ : ℤ) * starRingEnd ℂ (y (j₁ : ℤ)) * (H : ℂ) := by
        intro j₁ hj₁
        rw [Finset.sum_comm]
        have hinner : ∀ j₂ ∈ Finset.range H,
            ∑ ξ ∈ Finset.range H, y (j₁ : ℤ) * starRingEnd ℂ (y (j₂ : ℤ)) *
              eChar (((ξ : ℝ) * (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ)) / (H : ℝ)) =
            if j₂ = j₁ then y (j₁ : ℤ) * starRingEnd ℂ (y (j₁ : ℤ)) * (H : ℂ) else 0 := by
          intro j₂ hj₂
          rw [← Finset.mul_sum, sum_eChar_range (by omega)]
          rw [Finset.mem_range] at hj₁ hj₂
          have hiff : ((H : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ)) ↔ j₂ = j₁ := by
            constructor
            · rintro ⟨q, hq⟩
              have hq0 : q = 0 := by nlinarith
              rw [hq0, mul_zero] at hq
              omega
            · rintro rfl; simp
          by_cases h : j₂ = j₁
          · rw [if_pos (hiff.mpr h), if_pos h, h]
          · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ j₁, if_pos hj₁]
      rw [Finset.sum_congr rfl hswap2, ← Finset.sum_mul]
      have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
      field_simp
    have hre := congrArg Complex.re hsumC
    have hnorm_sq : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
      intro z
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Complex.re_sum] at hre
    simp_rw [hnorm_sq] at hre
    have hrhs_re : (((1 / (H : ℂ)) * ∑ j ∈ Finset.range H, y (j : ℤ) * starRingEnd ℂ (y (j : ℤ)))).re =
        (1 / (H : ℝ)) * ∑ j ∈ Finset.range H, ‖y (j : ℤ)‖ ^ 2 := by
      have h1H : (1 / (H : ℂ)) = Complex.ofReal (1 / (H : ℝ)) := by push_cast; rfl
      rw [h1H, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => hnorm_sq (y (j : ℤ)))
    rw [hrhs_re] at hre
    rw [hre]
    calc (1 / (H : ℝ)) * ∑ j ∈ Finset.range H, ‖y (j : ℤ)‖ ^ 2
        ≤ (1 / (H : ℝ)) * ∑ _j ∈ Finset.range H, (1 : ℝ) := by
          gcongr with j _
          have h1 := hy (j : ℤ)
          nlinarith [norm_nonneg (y (j : ℤ))]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          field_simp
  -- Step 3: Fourier expansion of G1_sum
  have hG1_fourier :
      G1_sum = ((M : ℂ)) * ∑ η ∈ Finset.range a, ∑ ξ ∈ Finset.range H,
        G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
          S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) := by
    have hy1_per : ∀ k : ℤ, y₁ (k + (H : ℤ)) = y₁ k := fun k => by simp [y₁]
    -- Expand y₁(j) and y₂(j + p*h) for each p and j
    have hinner_p : ∀ p ∈ primesInterval ε H,
        ∑ j ∈ Finset.range H,
          (if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h) else 0) =
        (M : ℂ) * ∑ η ∈ Finset.range a, ∑ ξ ∈ Finset.range H,
          G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
            eChar ((-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) * (p : ℝ)) := by
      intro p _
      have hexp_j : ∀ j ∈ Finset.range H,
          (if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then y₁ (j : ℤ) * y₂ ((j : ℤ) + (p : ℤ) * h) else 0) =
          ∑ ξ ∈ Finset.range H, ∑ ζ ∈ Finset.range H,
            G₁ ξ * G₂ ζ *
              (if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then
                eChar (((j : ℝ) * (ξ : ℝ) + ((j : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ))
               else 0) := by
        intro j _
        by_cases hmod : (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]
        · simp only [hmod, if_true]
          conv_lhs => rw [hFourier y₁ hy1_per (j : ℤ), hFourier y₂ hy_per ((j : ℤ) + (p : ℤ) * h)]
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun ξ _ => Finset.sum_congr rfl (fun ζ _ => ?_))
          change (G₁ ξ * eChar (((j : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
            (G₂ ζ * eChar ((((j : ℤ) + (p : ℤ) * h : ℤ) : ℝ) * (ζ : ℝ) / (H : ℝ))) = _
          have he : eChar (((j : ℝ) * (ξ : ℝ)) / (H : ℝ)) *
              eChar ((((j : ℤ) + (p : ℤ) * h : ℤ) : ℝ) * (ζ : ℝ) / (H : ℝ)) =
              eChar (((j : ℝ) * (ξ : ℝ) + ((j : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ)) := by
            rw [← eChar_add]; congr 1; push_cast; ring
          calc (G₁ ξ * eChar (((j : ℝ) * (ξ : ℝ)) / (H : ℝ))) *
                (G₂ ζ * eChar ((((j : ℤ) + (p : ℤ) * h : ℤ) : ℝ) * (ζ : ℝ) / (H : ℝ)))
              = G₁ ξ * G₂ ζ * (eChar (((j : ℝ) * (ξ : ℝ)) / (H : ℝ)) *
                eChar ((((j : ℤ) + (p : ℤ) * h : ℤ) : ℝ) * (ζ : ℝ) / (H : ℝ))) := by ring
            _ = G₁ ξ * G₂ ζ *
                eChar (((j : ℝ) * (ξ : ℝ) + ((j : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ)) := by rw [he]
        · simp [hmod]
      rw [Finset.sum_congr rfl hexp_j, Finset.sum_comm]
      have hswap2 : ∀ ξ ∈ Finset.range H,
          ∑ j ∈ Finset.range H, ∑ ζ ∈ Finset.range H,
            G₁ ξ * G₂ ζ *
              (if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then
                eChar (((j : ℝ) * (ξ : ℝ) + ((j : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ))
               else 0) =
          ∑ ζ ∈ Finset.range H, G₁ ξ * G₂ ζ *
            ∑ j ∈ Finset.range H,
              if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then
                eChar (((j : ℝ) * (ξ : ℝ) + ((j : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ))
              else 0 := by
        intro ξ _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ζ _ => by rw [← Finset.mul_sum])
      rw [Finset.sum_congr rfl hswap2]
      -- Compute inner AP sum over j ≡ p*b [ZMOD a]
      set r0 : ℕ := (((p : ℤ) * b) % (a : ℤ)).toNat
      have hr0_lt : r0 < a := by
        have h1 : ((p : ℤ) * b) % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have h2 : 0 ≤ ((p : ℤ) * b) % (a : ℤ) := Int.emod_nonneg _ (by omega)
        omega
      have hr0_eq : (r0 : ℤ) = ((p : ℤ) * b) % (a : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hap_sum : ∀ ξ ζ : ℕ,
          ∑ j ∈ Finset.range H,
            (if ((j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) then
              eChar (((j : ℝ) * (ξ : ℝ) + ((j : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ))
             else 0) =
          if (M : ℤ) ∣ ((ξ : ℤ) + (ζ : ℤ)) then
            (M : ℂ) * eChar ((((r0 : ℝ) * ((ξ : ℝ) + (ζ : ℝ)) + (p : ℝ) * (h : ℝ) * (ζ : ℝ)) / (H : ℝ)))
          else 0 := by
        intro ξ ζ
        rw [← Finset.sum_filter]
        have hbij :
            ∑ j ∈ (Finset.range H).filter (fun j : ℕ => (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]),
              eChar (((j : ℝ) * (ξ : ℝ) + ((j : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ)) =
            ∑ m ∈ Finset.range M,
              eChar (((((r0 + a * m : ℕ) : ℝ) * (ξ : ℝ) +
                (((r0 + a * m : ℕ) : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ))) := by
          symm
          refine Finset.sum_nbij (fun m => r0 + a * m) ?_ ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_range] at hm
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by nlinarith, ?_⟩
            rw [Int.modEq_iff_dvd]
            have hdiv := Int.emod_add_mul_ediv ((p : ℤ) * b) (a : ℤ)
            refine ⟨(((p : ℤ) * b) / (a : ℤ)) - (m : ℤ), ?_⟩
            push_cast; rw [hr0_eq]; linarith
          · intro m₁ _ m₂ _ heq
            dsimp only at heq
            exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel heq)
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
            have hmod : (j : ℤ) % (a : ℤ) = (r0 : ℤ) := by
              rw [hr0_eq]; exact hj.2
            have hmodN : j % a = r0 := by exact_mod_cast hmod
            refine ⟨j / a, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), ?_⟩
            · have hlt : j < a * M := by linarith [hj.1]
              exact (Nat.div_lt_iff_lt_mul ha).mpr (by linarith)
            · dsimp only
              have hdm := Nat.div_add_mod j a
              rw [hmodN] at hdm
              omega
          · intro _ _; rfl
        rw [hbij]
        have hfac : ∀ m : ℕ,
            eChar (((((r0 + a * m : ℕ) : ℝ) * (ξ : ℝ) +
              (((r0 + a * m : ℕ) : ℝ) + (p : ℝ) * (h : ℝ)) * (ζ : ℝ)) / (H : ℝ))) =
            eChar ((((r0 : ℝ) * ((ξ : ℝ) + (ζ : ℝ)) + (p : ℝ) * (h : ℝ) * (ζ : ℝ)) / (H : ℝ))) *
              eChar (((m : ℝ) * (((ξ : ℤ) + (ζ : ℤ) : ℤ) : ℝ)) / (M : ℝ)) := by
          intro m
          rw [← eChar_add]
          congr 1
          have hH_R : (H : ℝ) = (a : ℝ) * (M : ℝ) := by exact_mod_cast hH_eq.symm
          have ha0 : (a : ℝ) ≠ 0 := by positivity
          have hM0 : (M : ℝ) ≠ 0 := by positivity
          rw [hH_R]; push_cast; field_simp; ring
        simp_rw [hfac, ← Finset.mul_sum, sum_eChar_range hM_pos]
        split_ifs <;> ring
      simp_rw [hap_sum]
      -- Collapse ζ to (2 * H - ξ - M * η) % H for η ∈ Finset.range a
      have hcollapse : ∀ ξ ∈ Finset.range H,
          ∑ ζ ∈ Finset.range H, G₁ ξ * G₂ ζ *
            (if (M : ℤ) ∣ ((ξ : ℤ) + (ζ : ℤ)) then
              (M : ℂ) * eChar ((((r0 : ℝ) * ((ξ : ℝ) + (ζ : ℝ)) + (p : ℝ) * (h : ℝ) * (ζ : ℝ)) / (H : ℝ)))
             else 0) =
          (M : ℂ) * ∑ η ∈ Finset.range a,
            G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
              eChar ((-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) * (p : ℝ)) := by
        intro ξ hξ
        rw [Finset.mem_range] at hξ
        have hfilt :
            ∑ ζ ∈ Finset.range H, G₁ ξ * G₂ ζ *
              (if (M : ℤ) ∣ ((ξ : ℤ) + (ζ : ℤ)) then
                (M : ℂ) * eChar ((((r0 : ℝ) * ((ξ : ℝ) + (ζ : ℝ)) + (p : ℝ) * (h : ℝ) * (ζ : ℝ)) / (H : ℝ)))
               else 0) =
            ∑ ζ ∈ (Finset.range H).filter (fun ζ : ℕ => (M : ℤ) ∣ ((ξ : ℤ) + (ζ : ℤ))),
              G₁ ξ * G₂ ζ * ((M : ℂ) * eChar ((((r0 : ℝ) * ((ξ : ℝ) + (ζ : ℝ)) + (p : ℝ) * (h : ℝ) * (ζ : ℝ)) / (H : ℝ)))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun ζ _ => by split_ifs <;> ring)
        rw [hfilt, Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun η => (2 * H - ξ - M * η) % H) ?_ ?_ ?_ ?_
        · intro η hη
          rw [Finset.mem_range] at hη
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨Nat.mod_lt _ (by omega), ?_⟩
          have hsub_le : ξ + M * η ≤ 2 * H := by nlinarith
          have hmod_z : (((2 * H - ξ - M * η) % H : ℕ) : ℤ) ≡ (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η : ℤ)) [ZMOD (H : ℤ)] := by
            have hnat : ((2 * H - ξ - M * η : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η : ℤ) := by omega
            rw [Int.natCast_emod, hnat]
            exact Int.mod_modEq _ _
          have hdvdH : (H : ℤ) ∣ ((((2 * H - ξ - M * η) % H : ℕ) : ℤ) - (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η : ℤ))) :=
            Int.modEq_iff_dvd.mp hmod_z.symm
          rcases hdvdH with ⟨q, hq⟩
          refine ⟨(a : ℤ) * q + 2 * (a : ℤ) - (η : ℤ), ?_⟩
          have hHM : (H : ℤ) = (a : ℤ) * (M : ℤ) := by exact_mod_cast hH_eq.symm
          rw [hHM] at hq
          linear_combination hq
        · intro η₁ hη₁ η₂ hη₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_range] at hη₁ hη₂
          have h1 : ξ + M * η₁ ≤ 2 * H := by nlinarith
          have h2 : ξ + M * η₂ ≤ 2 * H := by nlinarith
          have hmod : (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η₁ : ℤ)) ≡
              (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η₂ : ℤ)) [ZMOD (H : ℤ)] := by
            have hz1 : ((2 * H - ξ - M * η₁ : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η₁ : ℤ) := by omega
            have hz2 : ((2 * H - ξ - M * η₂ : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η₂ : ℤ) := by omega
            have hm1 : (((2 * H - ξ - M * η₁) % H : ℕ) : ℤ) ≡ (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η₁ : ℤ)) [ZMOD (H : ℤ)] := by
              rw [Int.natCast_emod, hz1]; exact Int.mod_modEq _ _
            have hm2 : (((2 * H - ξ - M * η₂) % H : ℕ) : ℤ) ≡ (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η₂ : ℤ)) [ZMOD (H : ℤ)] := by
              rw [Int.natCast_emod, hz2]; exact Int.mod_modEq _ _
            have hcast : (((2 * H - ξ - M * η₁) % H : ℕ) : ℤ) = (((2 * H - ξ - M * η₂) % H : ℕ) : ℤ) := by
              exact_mod_cast heq
            rw [hcast] at hm1
            exact hm1.symm.trans hm2
          have hdvd : (H : ℤ) ∣ ((M : ℤ) * ((η₁ : ℤ) - (η₂ : ℤ))) := by
            have h := Int.modEq_iff_dvd.mp hmod
            convert h using 1; ring
          have hHM : (H : ℤ) = (a : ℤ) * (M : ℤ) := by exact_mod_cast hH_eq.symm
          rw [hHM] at hdvd
          have hdvd_a : (a : ℤ) ∣ ((η₁ : ℤ) - (η₂ : ℤ)) := by
            rcases hdvd with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hM0 : (M : ℤ) ≠ 0 := by omega
            have : (M : ℤ) * ((η₁ : ℤ) - (η₂ : ℤ)) = (M : ℤ) * ((a : ℤ) * q) := by linarith
            exact mul_left_cancel₀ hM0 this
          rcases hdvd_a with ⟨q, hq⟩
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          omega
        · intro ζ hζ
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hζ
          rcases hζ.2 with ⟨t, ht⟩
          -- Solve ξ + ζ = M * t; pick η = (-t) % a
          set η_z : ℤ := (-(t : ℤ)) % (a : ℤ)
          have hη_nn : 0 ≤ η_z := Int.emod_nonneg _ (by omega)
          have hη_lt : η_z < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
          refine ⟨η_z.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          have hη_eq : (η_z.toNat : ℤ) = η_z := Int.toNat_of_nonneg hη_nn
          have hsub_le : ξ + M * η_z.toNat ≤ 2 * H := by nlinarith
          have hmod_H : ((2 * H - ξ - M * η_z.toNat : ℕ) : ℤ) ≡ (ζ : ℤ) [ZMOD (H : ℤ)] := by
            have hz : ((2 * H - ξ - M * η_z.toNat : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * η_z := by
              have hcast : ((2 * H - ξ - M * η_z.toNat : ℕ) : ℤ) =
                  ((2 * H : ℕ) : ℤ) - (ξ : ℤ) - ((M * η_z.toNat : ℕ) : ℤ) := by omega
              rw [hcast]; push_cast; rw [hη_eq]
            rw [hz, Int.modEq_iff_dvd]
            have hdiv := Int.emod_add_mul_ediv (-t) (a : ℤ)
            have hHM : (H : ℤ) = (a : ℤ) * (M : ℤ) := by exact_mod_cast hH_eq.symm
            refine ⟨-((-t) / (a : ℤ)) - 2, ?_⟩
            have : (ζ : ℤ) - (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * η_z) =
                (M : ℤ) * (t + η_z) - 2 * (H : ℤ) := by linarith
            rw [this, hHM]
            have : t + η_z = -((a : ℤ) * ((-t) / (a : ℤ))) := by
              change t + ((-t) % (a : ℤ)) = _; linarith
            rw [this]; ring
          have h1 : (((2 * H - ξ - M * η_z.toNat) % H : ℕ) : ℤ) = (ζ : ℤ) := by
            rw [Int.natCast_emod]
            have hm1 : ((2 * H - ξ - M * η_z.toNat : ℕ) : ℤ) % (H : ℤ) = (ζ : ℤ) % (H : ℤ) := hmod_H
            rw [Int.emod_eq_of_lt (a := (ζ : ℤ)) (by omega) (by omega)] at hm1
            exact hm1
          dsimp only
          exact_mod_cast h1
        · intro η hη
          rw [Finset.mem_range] at hη
          set ζ := (2 * H - ξ - M * η) % H
          have hsub_le : ξ + M * η ≤ 2 * H := by nlinarith
          have hζ_mod : (ζ : ℤ) ≡ (2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η : ℤ)) [ZMOD (H : ℤ)] := by
            have hz : ((2 * H - ξ - M * η : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η : ℤ) := by omega
            simp only [ζ]; rw [Int.natCast_emod, hz]; exact Int.mod_modEq _ _
          rcases Int.modEq_iff_dvd.mp hζ_mod.symm with ⟨q, hq⟩
          -- Prove the eChar phases match (their difference is an integer!)
          have hphase :
              eChar ((-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) * (p : ℝ)) =
              eChar ((((r0 : ℝ) * ((ξ : ℝ) + (ζ : ℝ)) + (p : ℝ) * (h : ℝ) * (ζ : ℝ)) / (H : ℝ))) := by
            set k_int : ℤ := ((r0 : ℤ) + (p : ℤ) * h) * (q + 2) + (((p : ℤ) * b) / (a : ℤ)) * (η : ℤ)
            have hdiff_int :
                (((r0 : ℝ) * ((ξ : ℝ) + (ζ : ℝ)) + (p : ℝ) * (h : ℝ) * (ζ : ℝ)) / (H : ℝ)) =
                ((-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) * (p : ℝ)) +
                  (k_int : ℝ) := by
              have hHM : (H : ℝ) = (a : ℝ) * (M : ℝ) := by exact_mod_cast hH_eq.symm
              have hζR : (ζ : ℝ) = (H : ℝ) * ((q : ℝ) + 2) - (ξ : ℝ) - (M : ℝ) * (η : ℝ) := by
                have hz : (ζ : ℤ) = (H : ℤ) * (q + 2) - (ξ : ℤ) - (M : ℤ) * (η : ℤ) := by linarith
                have h := congrArg (Int.cast (R := ℝ)) hz
                push_cast at h; exact h
              have hr0R : (r0 : ℝ) = (p : ℝ) * (b : ℝ) - (a : ℝ) * ((((p : ℤ) * b) / (a : ℤ) : ℤ) : ℝ) := by
                have hdiv := Int.emod_add_mul_ediv ((p : ℤ) * b) (a : ℤ)
                have hz : (r0 : ℤ) = (p : ℤ) * b - (a : ℤ) * (((p : ℤ) * b) / (a : ℤ)) := by
                  rw [hr0_eq]; linarith
                have h := congrArg (Int.cast (R := ℝ)) hz
                push_cast at h; exact h
              have ha0 : (a : ℝ) ≠ 0 := by positivity
              have hM0 : (M : ℝ) ≠ 0 := by positivity
              simp only [k_int]
              push_cast
              rw [hζR, hr0R, hHM]
              field_simp
              ring
            rw [hdiff_int, eChar_add_int]
          rw [hphase]
          ring
      rw [Finset.sum_congr rfl hcollapse, ← Finset.mul_sum, Finset.sum_comm]
    -- Sum hinner_p over p ∈ primesInterval ε H
    simp only [G1_sum]
    rw [Finset.sum_congr rfl (fun p hp => by rw [hinner_p p hp])]
    have hpull :
        ∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) * ((M : ℂ) *
          ∑ η ∈ Finset.range a, ∑ ξ ∈ Finset.range H,
            G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
              eChar ((-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) * (p : ℝ))) =
        (M : ℂ) * ∑ η ∈ Finset.range a, ∑ ξ ∈ Finset.range H,
          G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
            S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) := by
      simp_rw [← mul_assoc, mul_comm (c _ / (_ : ℂ)) (M : ℂ), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun η _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      unfold S_H
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    exact hpull
  -- Step 4: Split each η-sum into ξ ∉ Xi_H and ξ ∈ Xi_H
  have hG1_bound :
      ‖G1_sum‖ ≤ ((H : ℝ) / Real.log (H : ℝ)) *
        (ε ^ 2 + 8 * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) := by
    rw [hG1_fourier, norm_mul, Complex.norm_natCast]
    have hη_bound : ∀ η ∈ Finset.range a,
        ‖∑ ξ ∈ Finset.range H, G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
          S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖ ≤
        (ε ^ 2 / Real.log (H : ℝ)) + (8 / Real.log (H : ℝ)) * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖ := by
      intro η hη
      have hsplit : Finset.range H = Xi_H a b h ε H c ∪ (Finset.range H \ Xi_H a b h ε H c) := by
        ext ξ; simp only [Finset.mem_union, Finset.mem_sdiff, Xi_H, Finset.mem_filter]; tauto
      have hdisj : Disjoint (Xi_H a b h ε H c) (Finset.range H \ Xi_H a b h ε H c) :=
        Finset.disjoint_sdiff
      calc ‖∑ ξ ∈ Finset.range H, _‖
          ≤ ∑ ξ ∈ Finset.range H, ‖G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
              S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖ :=
            norm_sum_le _ _
        _ = (∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
              S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖) +
            (∑ ξ ∈ Finset.range H \ Xi_H a b h ε H c, ‖G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
              S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖) := by
            conv_lhs => rw [hsplit]
            exact Finset.sum_union hdisj
        _ ≤ (8 / Real.log (H : ℝ)) * (∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) +
            (ε ^ 2 / Real.log (H : ℝ)) := by
            refine add_le_add ?_ ?_
            · -- ξ ∈ Xi_H: ‖G₂‖ ≤ 1, ‖S_H‖ ≤ 8 / log H
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum (fun ξ _ => ?_)
              rw [norm_mul, norm_mul]
              have hG2_le1 : ‖G₂ ((2 * H - ξ - M * η) % H)‖ ≤ 1 := by
                simp only [G₂, norm_mul, one_div, norm_inv, Complex.norm_natCast]
                rw [inv_mul_le_iff₀ hHpos, mul_one]
                calc ‖∑ j ∈ Finset.range H, y₂ (j : ℤ) * _‖
                    ≤ ∑ j ∈ Finset.range H, ‖y₂ (j : ℤ) * eChar _‖ := norm_sum_le _ _
                  _ ≤ ∑ _j ∈ Finset.range H, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by
                      rw [norm_mul, norm_eChar, mul_one]; exact (hy_bd _).2)
                  _ = (H : ℝ) := by simp
              have hSH_le : ‖S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) -
                  ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖ ≤ 8 / Real.log (H : ℝ) := by
                unfold S_H
                calc ‖∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) * eChar _‖
                    ≤ ∑ p ∈ primesInterval ε H, ‖(c p / (p : ℂ)) * eChar _‖ := norm_sum_le _ _
                  _ = ∑ p ∈ primesInterval ε H, (1 : ℝ) / (p : ℝ) := by
                      refine Finset.sum_congr rfl (fun p hp => ?_)
                      rw [norm_mul, norm_eChar, mul_one, norm_div,
                          hc p (Finset.mem_filter.mp hp).2.1, Complex.norm_natCast]
                  _ ≤ 8 / Real.log (H : ℝ) := sum_inv_primesInterval_le hε hH4 hHε
              calc ‖G₁ ξ‖ * ‖G₂ ((2 * H - ξ - M * η) % H)‖ * ‖S_H ε H c _‖
                  ≤ ‖G₁ ξ‖ * 1 * (8 / Real.log (H : ℝ)) := by
                    have h1 : ‖G₁ ξ‖ * ‖G₂ ((2 * H - ξ - M * η) % H)‖ ≤ ‖G₁ ξ‖ * 1 := by gcongr
                    exact mul_le_mul h1 hSH_le (norm_nonneg _) (by positivity)
                _ = (8 / Real.log (H : ℝ)) * ‖G₁ ξ‖ := by ring
            · -- ξ ∉ Xi_H: ‖S_H‖ < ε^2 / log H, Cauchy-Schwarz + Parseval gives ∑ ‖G₁‖ ‖G₂‖ ≤ 1
              have hCS : ∑ ξ ∈ Finset.range H, ‖G₁ ξ‖ * ‖G₂ ((2 * H - ξ - M * η) % H)‖ ≤ 1 := by
                have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range H)
                  (fun ξ => ‖G₁ ξ‖) (fun ξ => ‖G₂ ((2 * H - ξ - M * η) % H)‖)
                have hP1 : ∑ ξ ∈ Finset.range H, ‖G₁ ξ‖ ^ 2 ≤ 1 :=
                  hParseval y₁ (fun k => (hy_bd k).1)
                have hP2_bij : ∑ ξ ∈ Finset.range H, ‖G₂ ((2 * H - ξ - M * η) % H)‖ ^ 2 =
                    ∑ ζ ∈ Finset.range H, ‖G₂ ζ‖ ^ 2 := by
                  refine Finset.sum_nbij (fun ξ => (2 * H - ξ - M * η) % H) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
                  · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
                    dsimp only at heq
                    rw [Finset.mem_coe, Finset.mem_range] at hξ₁ hξ₂
                    rw [Finset.mem_range] at hη
                    have h1 : ξ₁ + M * η ≤ 2 * H := by nlinarith
                    have h2 : ξ₂ + M * η ≤ 2 * H := by nlinarith
                    have hm : (2 * (H : ℤ) - (ξ₁ : ℤ) - (M : ℤ) * (η : ℤ)) ≡
                        (2 * (H : ℤ) - (ξ₂ : ℤ) - (M : ℤ) * (η : ℤ)) [ZMOD (H : ℤ)] := by
                      have hz1 : ((2 * H - ξ₁ - M * η : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ₁ : ℤ) - (M : ℤ) * (η : ℤ) := by omega
                      have hz2 : ((2 * H - ξ₂ - M * η : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ₂ : ℤ) - (M : ℤ) * (η : ℤ) := by omega
                      have hm1 : (((2 * H - ξ₁ - M * η) % H : ℕ) : ℤ) ≡ (2 * (H : ℤ) - (ξ₁ : ℤ) - (M : ℤ) * (η : ℤ)) [ZMOD (H : ℤ)] := by
                        rw [Int.natCast_emod, hz1]; exact Int.mod_modEq _ _
                      have hm2 : (((2 * H - ξ₂ - M * η) % H : ℕ) : ℤ) ≡ (2 * (H : ℤ) - (ξ₂ : ℤ) - (M : ℤ) * (η : ℤ)) [ZMOD (H : ℤ)] := by
                        rw [Int.natCast_emod, hz2]; exact Int.mod_modEq _ _
                      have hcast : (((2 * H - ξ₁ - M * η) % H : ℕ) : ℤ) = (((2 * H - ξ₂ - M * η) % H : ℕ) : ℤ) := by
                        exact_mod_cast heq
                      rw [hcast] at hm1; exact hm1.symm.trans hm2
                    have hdvd : (H : ℤ) ∣ ((ξ₁ : ℤ) - (ξ₂ : ℤ)) := by
                      have := Int.modEq_iff_dvd.mp hm; convert this using 1; ring
                    rcases hdvd with ⟨q, hq⟩
                    have hq0 : q = 0 := by nlinarith
                    rw [hq0, mul_zero] at hq
                    omega
                  · intro ζ hζ
                    rw [Finset.mem_coe, Finset.mem_range] at hζ
                    rw [Finset.mem_range] at hη
                    refine ⟨(2 * H - ζ - M * η) % H, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))), ?_⟩
                    set ξ := (2 * H - ζ - M * η) % H
                    have h1 : ζ + M * η ≤ 2 * H := by nlinarith
                    have h2 : ξ + M * η ≤ 2 * H := by
                      have : ξ < H := Nat.mod_lt _ (by omega); nlinarith
                    have hξ_mod : (ξ : ℤ) ≡ (2 * (H : ℤ) - (ζ : ℤ) - (M : ℤ) * (η : ℤ)) [ZMOD (H : ℤ)] := by
                      have hz : ((2 * H - ζ - M * η : ℕ) : ℤ) = 2 * (H : ℤ) - (ζ : ℤ) - (M : ℤ) * (η : ℤ) := by omega
                      simp only [ξ]; rw [Int.natCast_emod, hz]; exact Int.mod_modEq _ _
                    have hm : ((2 * H - ξ - M * η : ℕ) : ℤ) ≡ (ζ : ℤ) [ZMOD (H : ℤ)] := by
                      have hz : ((2 * H - ξ - M * η : ℕ) : ℤ) = 2 * (H : ℤ) - (ξ : ℤ) - (M : ℤ) * (η : ℤ) := by omega
                      rw [hz, Int.modEq_iff_dvd]
                      rcases Int.modEq_iff_dvd.mp hξ_mod with ⟨q, hq⟩
                      exact ⟨-q, by linarith⟩
                    have hval : (((2 * H - ξ - M * η) % H : ℕ) : ℤ) = (ζ : ℤ) := by
                      rw [Int.natCast_emod, hm, Int.emod_eq_of_lt (by omega) (by omega)]
                    dsimp only
                    exact_mod_cast hval
                  · intro _ _; rfl
                have hP2 : ∑ ξ ∈ Finset.range H, ‖G₂ ((2 * H - ξ - M * η) % H)‖ ^ 2 ≤ 1 := by
                  rw [hP2_bij]; exact hParseval y₂ (fun k => (hy_bd k).2)
                have hprod_le1 :
                    (∑ ξ ∈ Finset.range H, ‖G₁ ξ‖ ^ 2) *
                    (∑ ξ ∈ Finset.range H, ‖G₂ ((2 * H - ξ - M * η) % H)‖ ^ 2) ≤ 1 :=
                  mul_le_one₀ hP1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hP2
                have hsq_le1 : (∑ ξ ∈ Finset.range H, ‖G₁ ξ‖ * ‖G₂ ((2 * H - ξ - M * η) % H)‖) ^ 2 ≤ 1 :=
                  le_trans hsq hprod_le1
                nlinarith [Finset.sum_nonneg (s := Finset.range H)
                  (fun ξ _ => mul_nonneg (norm_nonneg (G₁ ξ)) (norm_nonneg (G₂ ((2 * H - ξ - M * η) % H))))]
              calc ∑ ξ ∈ Finset.range H \ Xi_H a b h ε H c,
                    ‖G₁ ξ * G₂ ((2 * H - ξ - M * η) % H) *
                      S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖
                  ≤ ∑ ξ ∈ Finset.range H \ Xi_H a b h ε H c,
                      (‖G₁ ξ‖ * ‖G₂ ((2 * H - ξ - M * η) % H)‖) * (ε ^ 2 / Real.log (H : ℝ)) := by
                    refine Finset.sum_le_sum (fun ξ hξ => ?_)
                    rw [norm_mul, norm_mul]
                    rw [Finset.mem_sdiff] at hξ
                    have hnot : ¬ (ε ^ 2 / Real.log (H : ℝ) ≤
                        ‖S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) -
                          ((h : ℝ) * (ξ : ℝ)) / (H : ℝ))‖) := by
                      intro hge
                      exact hξ.2 (Finset.mem_filter.mpr ⟨hξ.1, ⟨η, hη, hge⟩⟩)
                    push_neg at hnot
                    exact mul_le_mul_of_nonneg_left hnot.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ ≤ ∑ ξ ∈ Finset.range H,
                      (‖G₁ ξ‖ * ‖G₂ ((2 * H - ξ - M * η) % H)‖) * (ε ^ 2 / Real.log (H : ℝ)) :=
                    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
                _ = (∑ ξ ∈ Finset.range H, ‖G₁ ξ‖ * ‖G₂ ((2 * H - ξ - M * η) % H)‖) *
                      (ε ^ 2 / Real.log (H : ℝ)) := (Finset.sum_mul _ _ _).symm
                _ ≤ 1 * (ε ^ 2 / Real.log (H : ℝ)) := by gcongr
                _ = ε ^ 2 / Real.log (H : ℝ) := one_mul _
        _ = (ε ^ 2 / Real.log (H : ℝ)) + (8 / Real.log (H : ℝ)) * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖ := by ring
    calc (M : ℝ) * ‖∑ η ∈ Finset.range a, ∑ ξ ∈ Finset.range H, _‖
        ≤ (M : ℝ) * ∑ η ∈ Finset.range a, ‖∑ ξ ∈ Finset.range H, _‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (M : ℝ) * ∑ _η ∈ Finset.range a,
            ((ε ^ 2 / Real.log (H : ℝ)) + (8 / Real.log (H : ℝ)) * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) := by
          gcongr with η hη
          exact hη_bound η hη
      _ = ((a * M : ℕ) : ℝ) *
            ((ε ^ 2 / Real.log (H : ℝ)) + (8 / Real.log (H : ℝ)) * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
      _ = ((H : ℝ) / Real.log (H : ℝ)) * (ε ^ 2 + 8 * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) := by
          rw [hH_eq]; ring
  -- Step 5: Match ‖G₁ ξ‖ with (1 / H) * ‖∑ j ∈ Icc 1 H, x₁ j * eChar (-j * ξ / H)‖
  have hG1_norm_eq : ∀ ξ : ℕ,
      ‖G₁ ξ‖ = (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, x₁ (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))‖ := by
    intro ξ
    simp only [G₁, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    congr 1
    congr 1
    have hr : Finset.range H = insert 0 (Finset.Icc 1 (H - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hi : Finset.Icc 1 H = insert H (Finset.Icc 1 (H - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hr, hi, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]
    congr 1
    · have hy0 : y₁ 0 = x₁ (H : ℤ) := by simp [y₁]
      have he0 : eChar (-((0 : ℝ) * (ξ : ℝ)) / (H : ℝ)) = 1 := by simp [eChar_zero]
      have heH : eChar (-((H : ℝ) * (ξ : ℝ)) / (H : ℝ)) = 1 := by
        have hdiv : -((H : ℝ) * (ξ : ℝ)) / (H : ℝ) = ((-(ξ : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp
        rw [hdiv]; exact eChar_int (-(ξ : ℤ))
      simp only [Nat.cast_zero]
      rw [hy0, he0, heH]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjI := Finset.mem_Icc.mp hj
      rw [(hy_eq (j : ℤ) (by omega) (by omega)).1]
  -- Combine Step 1 and Step 4
  have hS_nn : 0 ≤ ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hLHS_le : ‖LHS‖ ≤ ‖LHS - G1_sum‖ + ‖G1_sum‖ := by
    calc ‖LHS‖ = ‖(LHS - G1_sum) + G1_sum‖ := by ring_nf
      _ ≤ ‖LHS - G1_sum‖ + ‖G1_sum‖ := norm_add_le _ _
  calc ‖LHS‖
      ≤ 4 * |(h : ℝ)| * ε ^ 2 * ((H : ℝ) / Real.log (H : ℝ)) +
          ((H : ℝ) / Real.log (H : ℝ)) * (ε ^ 2 + 8 * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) :=
        le_trans hLHS_le (add_le_add hbd_err hG1_bound)
    _ ≤ (4 * |(h : ℝ)| + 8) * ((H : ℝ) / Real.log (H : ℝ)) *
          (ε ^ 2 + ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) := by
        have hdiff_nn : 0 ≤ ((H : ℝ) / Real.log (H : ℝ)) *
            (7 * ε ^ 2 + 4 * |(h : ℝ)| * ∑ ξ ∈ Xi_H a b h ε H c, ‖G₁ ξ‖) := by positivity
        linarith
    _ = (4 * |(h : ℝ)| + 8) * ((H : ℝ) / Real.log (H : ℝ)) *
          (ε ^ 2 + ∑ ξ ∈ Xi_H a b h ε H c,
            (1 / (H : ℝ)) * ‖∑ j ∈ Finset.Icc 1 H, x₁ (j : ℤ) * eChar (-((j : ℝ) * (ξ : ℝ)) / (H : ℝ))‖) := by
        simp_rw [hG1_norm_eq]

end Audit.A2899
