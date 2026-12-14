import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478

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

-- ============================================================================

-- Additional Shared Definitions and Claims (claim_7..21)

-- ============================================================================

-- Claim 20: Asymptotic normalization of logarithmic weight (Section 2, lines 387-388)
def claim_20 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
        |logWeight x ω - Real.log ω| ≤ δ * Real.log ω

-- Claim 7: Proposition 2.6
def claim_7 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ b h : ℤ, h ≠ 0 → ∀ c₀ : ℝ, 0 < c₀ →
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ H_minus₀ : ℕ, 2 ≤ H_minus₀ ∧ ∀ H_minus : ℕ, H_minus₀ ≤ H_minus →
          ∀ H_plus : ℕ, H_minus ≤ H_plus →
            ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
              ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
                ∀ H : ℕ, H_minus ≤ H → H ≤ H_plus →
                  ∀ g₁ g₂ : ℕ → ℂ,
                    IsCompletelyMultiplicative g₁ → IsCompletelyMultiplicative g₂ →
                    (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) →
                    c₀ * ε ≤ ‖logExpect x ω (fun n =>
                      if ((n : ℤ) ≡ b [ZMOD (a : ℤ)])
                      then g₁ n * g₂ (Int.toNat ((n : ℤ) + h)) else 0)‖ →
                    c₁ * ε * ((H : ℝ) / Real.log (H : ℝ)) ≤
                      ‖logExpect x ω (fun n =>
                        ∑ p ∈ primesInterval ε H,
                          (star (g₁ p) * star (g₂ p)) *
                          ∑ j ∈ Finset.Icc 1 H,
                            if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧
                               (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
                               ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
                            then g₁ (a * n + j) *
                                 g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h))
                            else 0)‖

/-- Lemma 3.7 (Restriction theorem for the primes). -/
def claim_8 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ h : ℤ, h ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℤ, ∀ H : ℕ, 2 ≤ H →
      ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ = 1) →
        ((Xi_H a b h ε H c).card : ℝ) ≤ C

/-- Equation (3.15) (Fourth-moment restriction bound for prime exponential sums). -/
def claim_21 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H →
      ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ = 1) →
        ∑ k ∈ Finset.range (a * H),
          ‖S_H ε H c ((k : ℝ) / ((a * H : ℕ) : ℝ))‖ ^ 4 ≤
            C / (Real.log (H : ℝ)) ^ 4

def IsMultiplicative (g : ℕ → ℂ) : Prop :=
  g 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n

def IsRealMultiplicative (f : ℕ → ℝ) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n

def evalPos (g : ℕ → ℂ) (m : ℤ) : ℂ :=
  if 1 ≤ m then g m.toNat else 0

noncomputable def NonPretentiousAt (g : ℕ → ℂ) (x A : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ A →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ A * x →
      A ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (1 - (g p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)

def ElliottStmt (Extra : (ℕ → ℂ) → (ℕ → ℂ) → Prop) : Prop :=
  ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → 1 ≤ a₂ → ∀ b₁ b₂ : ℤ,
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∀ x ω : ℝ, A ≤ ω → ω ≤ x →
          ∀ g₁ g₂ : ℕ → ℂ,
            IsMultiplicative g₁ → IsMultiplicative g₂ →
            (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1 ∧ ‖g₂ n‖ ≤ 1) →
            Extra g₁ g₂ →
            NonPretentiousAt g₁ x A →
            ‖∑ n ∈ logInterval x ω,
              (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
                evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
              ε * Real.log ω

def claim_12 : Prop := ElliottStmt (fun _ _ => True)

def claim_9 : Prop :=
  ElliottStmt (fun g₁ _ => ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → claim_12

def claim_18 : Prop :=
  ElliottStmt (fun _ g₂ => ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) → claim_12

def claim_10 : Prop :=
  ElliottStmt (fun g₁ g₂ => (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧ IsCompletelyMultiplicative g₁) →
    claim_12

def claim_13 : Prop :=
  ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → 1 ≤ a₂ → ∀ b₁ b₂ : ℤ,
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
    ∀ g₁ g₂ : ℕ → ℂ,
      IsMultiplicative g₁ → IsMultiplicative g₂ →
      (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1 ∧ ‖g₂ n‖ ≤ 1) →
      (∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ A : ℝ, 1 ≤ A →
        ∀ M : ℝ, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ t : ℝ, |t| ≤ A * x →
          M ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
            (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)) →
      ∀ ω : ℝ → ℝ, (∀ x : ℝ, 1 ≤ x → 1 ≤ ω x ∧ ω x ≤ x) →
        Filter.Tendsto ω Filter.atTop Filter.atTop →
        ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          ‖∑ n ∈ logInterval x (ω x),
            (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) *
              evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
            ε * Real.log (ω x)

def claim_17 : Prop := claim_12 → claim_13
def claim_19 : Prop := claim_6 → claim_12

-- Check Liouville function: completely multiplicative with lambda(p) = -1
def liouvilleFn (n : ℕ) : ℝ :=
  if n = 0 then 0 else (-1 : ℝ) ^ (n.primeFactorsList.length)

def claim_11 : Prop :=
  ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → 1 ≤ a₂ → ∀ b₁ b₂ : ℤ,
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
    ∀ ω : ℝ → ℝ, (∀ x : ℝ, 1 ≤ x → 1 ≤ ω x ∧ ω x ≤ x) →
      Filter.Tendsto ω Filter.atTop Filter.atTop →
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
        |∑ n ∈ logInterval x (ω x),
          ((if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁
            then liouvilleFn ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) *
           (if (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂
            then liouvilleFn ((a₂ : ℤ) * (n : ℤ) + b₂).toNat else 0)) / (n : ℝ)| ≤
          ε * Real.log (ω x)

def claim_14 : Prop :=
  let c : ℝ := ∏' p : Nat.Primes, (1 - 2 / (((p : ℕ) : ℝ) ^ 2))
  let z2 : ℝ := (riemannZeta 2).re
  ∀ e₁ e₂ : ℤ, (e₁ = -1 ∨ e₁ = 0 ∨ e₁ = 1) → (e₂ = -1 ∨ e₂ = 0 ∨ e₂ = 1) →
    let target : ℝ :=
      if e₁ = 0 ∧ e₂ = 0 then 1 - 2 / z2 + c
      else if e₁ = 0 ∨ e₂ = 0 then (1 / 2) * (1 / z2 - c)
      else c / 4
    Filter.Tendsto
      (fun x : ℝ => (1 / Real.log x) *
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
          ArithmeticFunction.moebius n = e₁ ∧ ArithmeticFunction.moebius (n + 1) = e₂),
          (1 : ℝ) / (n : ℝ))
      Filter.atTop (nhds target)

def claim_15 : Prop :=
  ∀ f : ℕ → ℤ, (∀ m : ℕ, 1 ≤ m → f m = -1 ∨ f m = 1) →
    ∀ M : ℕ, ∃ d n : ℕ, 1 ≤ d ∧ 1 ≤ n ∧ (M : ℤ) < |∑ j ∈ Finset.Icc 1 n, f (j * d)|

def claim_16 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∃ H_minus₀ : ℕ, 3 ≤ H_minus₀ ∧
    ∀ H_minus : ℕ, H_minus₀ ≤ H_minus → ∀ H_plus : ℕ, H_minus ≤ H_plus →
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
          ∀ g₁ : ℕ → ℂ, IsCompletelyMultiplicative g₁ → (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) →
            NonPretentiousAt g₁ x A →
            ∀ H : ℕ, H_minus ≤ H → H ≤ H_plus → ∀ α : ℝ,
              ∑ n ∈ logInterval x ω,
                (1 / ((H : ℝ) * (n : ℝ))) *
                  ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * eChar ((j : ℝ) * α)‖ ≤
                C * (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ)) * Real.log ω) ∧
  (∀ δ : ℝ, 0 < δ → ∃ H_minus₀ : ℕ, 3 ≤ H_minus₀ ∧
    ∀ H_minus : ℕ, H_minus₀ ≤ H_minus → ∀ H_plus : ℕ, H_minus ≤ H_plus →
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
          ∀ g₁ : ℕ → ℂ, IsCompletelyMultiplicative g₁ → (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) →
            NonPretentiousAt g₁ x A →
            ∀ H : ℕ, H_minus ≤ H → H ≤ H_plus → ∀ α : ℝ,
              ∑ n ∈ logInterval x ω,
                (1 / ((H : ℝ) * (n : ℝ))) *
                  ‖∑ j ∈ Finset.Icc 1 H, g₁ (n + j) * eChar ((j : ℝ) * α)‖ ≤
                δ * Real.log ω)

-- ============================================================================

-- Part 6: Chebyshev Bounds, Dyadic Prime Reciprocal Lower Bound, and Mertens

-- ============================================================================

/-- Log factorial sum T(x) = sum_{n=1}^{floor x} log n. -/
noncomputable def logFactSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ)

theorem logFactSum_eq_sum_vonMangoldt (x : ℝ) :
    logFactSum x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt d * ((⌊x⌋₊ / d : ℕ) : ℝ) := by
  unfold logFactSum
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn2 : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
    rw [(ArithmeticFunction.vonMangoldt_sum (n := n)).symm, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdn, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hd2 : d ≤ n := Nat.le_of_dvd (by omega) hdn
      exact ⟨⟨hd1, le_trans hd2 hn2⟩, hdn⟩
    · rintro ⟨⟨_, _⟩, hdn⟩
      exact ⟨hdn, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hbij : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n)) =
      (Finset.Icc 1 (⌊x⌋₊ / d)).image (fun k => d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk; push Not at hk
        have hk0 : k = 0 := by omega
        subst hk0; simp at hn1
      · exact (Nat.le_div_iff_mul_le hd1).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hmul : d * k ≤ ⌊x⌋₊ := by
        have := (Nat.le_div_iff_mul_le hd1).mp hk2
        linarith
      exact ⟨⟨Nat.mul_pos hd1 hk1, hmul⟩, ⟨k, rfl⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hd1 hab)]
  simp

theorem floor_div_nat_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Nat.floor_eq_iff (div_nonneg hx hkpos.le)]
  constructor
  · rw [le_div_iff₀ hkpos]
    have h1 : (⌊x⌋₊ / k) * k ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ k
    have h2 : (((⌊x⌋₊ / k : ℕ) : ℝ)) * (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    exact le_trans h2 (Nat.floor_le hx)
  · rw [div_lt_iff₀ hkpos]
    have h1 : ⌊x⌋₊ < (⌊x⌋₊ / k + 1) * k := by
      have := Nat.div_add_mod ⌊x⌋₊ k
      have := Nat.mod_lt ⌊x⌋₊ hk
      nlinarith
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / k : ℕ) : ℝ) + 1) * (k : ℝ) := by
      have : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / k + 1) * k := by omega
      exact_mod_cast this
    exact lt_of_lt_of_le (Nat.lt_floor_add_one x) h2

theorem cheb_coeff_bounds_real (u : ℕ) :
    let f : ℝ := (u : ℝ) - ((u / 2 : ℕ) : ℝ) - ((u / 3 : ℕ) : ℝ) -
      ((u / 5 : ℕ) : ℝ) + ((u / 30 : ℕ) : ℝ)
    (0 ≤ f ∧ f ≤ 1) ∧ (1 ≤ u → u ≤ 5 → f = 1) := by
  dsimp only
  set fz : ℤ := (u : ℤ) - (u / 2 : ℕ) - (u / 3 : ℕ) - (u / 5 : ℕ) + (u / 30 : ℕ)
  have hcast : ((fz : ℤ) : ℝ) = (u : ℝ) - ((u / 2 : ℕ) : ℝ) - ((u / 3 : ℕ) : ℝ) -
      ((u / 5 : ℕ) : ℝ) + ((u / 30 : ℕ) : ℝ) := by
    simp only [fz, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  rw [← hcast]
  have hmod : u = 30 * (u / 30) + u % 30 := (Nat.div_add_mod u 30).symm
  have hlt : u % 30 < 30 := Nat.mod_lt u (by omega)
  have h2 : u / 2 = 15 * (u / 30) + (u % 30) / 2 := by omega
  have h3 : u / 3 = 10 * (u / 30) + (u % 30) / 3 := by omega
  have h5 : u / 5 = 6 * (u / 30) + (u % 30) / 5 := by omega
  set r := u % 30
  have heq : fz = (r : ℤ) - (r / 2 : ℕ) - (r / 3 : ℕ) - (r / 5 : ℕ) := by omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (0 : ℤ) ≤ fz := by omega
    exact_mod_cast this
  · have : fz ≤ 1 := by omega
    exact_mod_cast this
  · intro hu1 hu5
    have : fz = 1 := by omega
    exact_mod_cast this

theorem log_step_bounds (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) -
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) ≤ Real.log ((n + 1 : ℕ) : ℝ) ∧
    Real.log (n : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) -
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have h3 : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hn1pos.ne' hnpos.ne'] at h3
    have h4 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp; ring
    rw [h4] at h3
    have h5 : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 hnpos.le
    rw [mul_one_div_cancel hnpos.ne'] at h5
    push_cast at h5 ⊢; linarith
  · have h1 : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hnpos.ne' hn1pos.ne'] at h1
    have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [h2] at h1
    have h3 : ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * (-(1 / ((n + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 hn1pos.le
    have h4 : ((n + 1 : ℕ) : ℝ) * (-(1 / ((n + 1 : ℕ) : ℝ))) = -1 := by field_simp
    rw [h4] at h3
    push_cast at h3 ⊢; linarith

theorem logFactSum_nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ∧
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep := log_step_bounds k hk
    have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show k ≤ k + 1 by omega))
    constructor <;> linarith

theorem logFactSum_approx (x : ℝ) (hx : 0 ≤ x) :
    |logFactSum x - (x * Real.log (max x 1) - x)| ≤ 2 * Real.log (x + 2) + 3 := by
  by_cases hx1 : x < 1
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    have hT : logFactSum x = 0 := by unfold logFactSum; rw [hfl]; simp
    have hmax : max x 1 = 1 := max_eq_right hx1.le
    rw [hT, hmax, Real.log_one, mul_zero, zero_sub, zero_sub, neg_neg, abs_of_nonneg hx]
    have hlog0 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    linarith
  · push Not at hx1
    have hmax : max x 1 = x := max_eq_left hx1
    rw [hmax]
    have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
    have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hNgt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
    have hbd := logFactSum_nat_bounds ⌊x⌋₊ hN1
    change _ ≤ logFactSum x ∧ logFactSum x ≤ _ at hbd
    have hdiff : (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) ≤ x * Real.log x - x ∧
        x * Real.log x - x ≤ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) + Real.log x := by
      have hsub1 : Real.log ((⌊x⌋₊ : ℝ) / x) ≤ (⌊x⌋₊ : ℝ) / x - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hNpos.ne' (by linarith)] at hsub1
      have hmul1 : x * (Real.log (⌊x⌋₊ : ℝ) - Real.log x) ≤ x * ((⌊x⌋₊ : ℝ) / x - 1) :=
        mul_le_mul_of_nonneg_left hsub1 (by linarith)
      have hrhs1 : x * ((⌊x⌋₊ : ℝ) / x - 1) = (⌊x⌋₊ : ℝ) - x := by
        have hx0 : x ≠ 0 := by linarith
        field_simp
      rw [hrhs1] at hmul1
      have hsub2 : Real.log (x / (⌊x⌋₊ : ℝ)) ≤ x / (⌊x⌋₊ : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) hNpos.ne'] at hsub2
      have hmul2 : (⌊x⌋₊ : ℝ) * (Real.log x - Real.log (⌊x⌋₊ : ℝ)) ≤
          (⌊x⌋₊ : ℝ) * (x / (⌊x⌋₊ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hsub2 hNpos.le
      have hrhs2 : (⌊x⌋₊ : ℝ) * (x / (⌊x⌋₊ : ℝ) - 1) = x - (⌊x⌋₊ : ℝ) := by field_simp
      rw [hrhs2] at hmul2
      have hlog_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNle
      constructor <;> nlinarith
    have hlogx_le : Real.log x ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
    have hlogN_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log (x + 2) := Real.log_le_log hNpos (by linarith)
    have hlog_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    rw [abs_le]
    constructor <;> linarith

noncomputable def chebConst : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

theorem chebConst_gt : (9 / 10 : ℝ) < chebConst := by
  unfold chebConst
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  rw [h30]
  have hrew : Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 -
      (Real.log 2 + Real.log 3 + Real.log 5) / 30 =
      (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30 := by ring
  rw [hrew]
  have he : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have h27 : Real.exp 27 < (2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 := by
    have hpow : Real.exp 27 = (Real.exp 1) ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (Real.exp 1) ^ 27 < (2718281829 / 1000000000 : ℝ) ^ 27 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 := by norm_num
  have hlog : (27 : ℝ) < Real.log ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) := by
    rw [← Real.log_exp 27]
    exact Real.log_lt_log (Real.exp_pos 27) h27
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

noncomputable def chebB (x : ℝ) : ℝ :=
  logFactSum x - logFactSum (x / 2) - logFactSum (x / 3) - logFactSum (x / 5) + logFactSum (x / 30)

theorem logFactSum_div_eq_sum_vonMangoldt (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    logFactSum (x / (k : ℝ)) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt d * ((⌊x⌋₊ / d / k : ℕ) : ℝ) := by
  rw [logFactSum_eq_sum_vonMangoldt, floor_div_nat_eq x hx k hk]
  have hsub : Finset.Icc 1 (⌊x⌋₊ / k) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    congr 1
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
  · intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hgt : ⌊x⌋₊ / k < d := by omega
    have hdiv0 : ⌊x⌋₊ / k / d = 0 := Nat.div_eq_of_lt hgt
    rw [hdiv0, Nat.cast_zero, mul_zero]

theorem chebB_le_psi (x : ℝ) (hx : 0 ≤ x) : chebB x ≤ Chebyshev.psi x := by
  unfold chebB
  have h1 := logFactSum_eq_sum_vonMangoldt x
  have h2 := logFactSum_div_eq_sum_vonMangoldt x hx 2 (by norm_num); push_cast at h2
  have h3 := logFactSum_div_eq_sum_vonMangoldt x hx 3 (by norm_num); push_cast at h3
  have h5 := logFactSum_div_eq_sum_vonMangoldt x hx 5 (by norm_num); push_cast at h5
  have h30 := logFactSum_div_eq_sum_vonMangoldt x hx 30 (by norm_num); push_cast at h30
  rw [h1, h2, h3, h5, h30]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpsi : Chebyshev.psi x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d := by
    rw [Chebyshev.psi]; congr 1
  rw [hpsi]
  refine Finset.sum_le_sum (fun d _ => ?_)
  have hcb := (cheb_coeff_bounds_real (⌊x⌋₊ / d)).1.2
  have hvm : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

theorem psi_sub_psi_div6_le_chebB (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebB x := by
  unfold chebB
  have h1 := logFactSum_eq_sum_vonMangoldt x
  have h2 := logFactSum_div_eq_sum_vonMangoldt x hx 2 (by norm_num); push_cast at h2
  have h3 := logFactSum_div_eq_sum_vonMangoldt x hx 3 (by norm_num); push_cast at h3
  have h5 := logFactSum_div_eq_sum_vonMangoldt x hx 5 (by norm_num); push_cast at h5
  have h30 := logFactSum_div_eq_sum_vonMangoldt x hx 30 (by norm_num); push_cast at h30
  rw [h1, h2, h3, h5, h30]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpsi_diff : Chebyshev.psi x - Chebyshev.psi (x / 6) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        if ⌊x / 6⌋₊ < d then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [Chebyshev.psi, Chebyshev.psi]
    have hfl6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    have hsub : Finset.Ioc 0 ⌊x / 6⌋₊ ⊆ Finset.Ioc 0 ⌊x⌋₊ := Finset.Ioc_subset_Ioc_right hfl6
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d; simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hpsi_diff]
  refine Finset.sum_le_sum (fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd2 : d ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hd).2
  set u := ⌊x⌋₊ / d
  have hcb := cheb_coeff_bounds_real u
  have hvm : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  split_ifs with hgt
  · have hfl6 : ⌊x / 6⌋₊ = ⌊x⌋₊ / 6 := floor_div_nat_eq x hx 6 (by norm_num)
    rw [hfl6] at hgt
    have hu1 : 1 ≤ u := Nat.div_pos hd2 hd1
    have hu5 : u ≤ 5 := by
      by_contra h6; push Not at h6
      have h6le : 6 ≤ u := by omega
      have hmul : 6 * d ≤ ⌊x⌋₊ := le_trans (Nat.mul_le_mul_right d h6le) (Nat.div_mul_le_self ⌊x⌋₊ d)
      have hdiv : d ≤ ⌊x⌋₊ / 6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      omega
    have heq1 := hcb.2 hu1 hu5
    nlinarith
  · have hnn := hcb.1.1
    nlinarith

theorem chebB_approx (x : ℝ) (hx : 30 ≤ x) :
    |chebB x - chebConst * x| ≤ 10 * Real.log (x + 2) + 15 := by
  have h1 := logFactSum_approx x (by linarith)
  have h2 := logFactSum_approx (x / 2) (by linarith)
  have h3 := logFactSum_approx (x / 3) (by linarith)
  have h5 := logFactSum_approx (x / 5) (by linarith)
  have h30 := logFactSum_approx (x / 30) (by linarith)
  rw [max_eq_left (by linarith : (1 : ℝ) ≤ x)] at h1
  rw [max_eq_left (by linarith : (1 : ℝ) ≤ x / 2)] at h2
  rw [max_eq_left (by linarith : (1 : ℝ) ≤ x / 3)] at h3
  rw [max_eq_left (by linarith : (1 : ℝ) ≤ x / 5)] at h5
  rw [max_eq_left (by linarith : (1 : ℝ) ≤ x / 30)] at h30
  have hmain : (x * Real.log x - x) - ((x / 2) * Real.log (x / 2) - x / 2) -
      ((x / 3) * Real.log (x / 3) - x / 3) - ((x / 5) * Real.log (x / 5) - x / 5) +
      ((x / 30) * Real.log (x / 30) - x / 30) = chebConst * x := by
    rw [Real.log_div (by linarith) (by norm_num),
        Real.log_div (by linarith) (by norm_num),
        Real.log_div (by linarith) (by norm_num),
        Real.log_div (by linarith) (by norm_num)]
    unfold chebConst; ring
  have hl2 : Real.log (x / 2 + 2) ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3 + 2) ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log (x / 5 + 2) ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
  have hl30 : Real.log (x / 30 + 2) ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
  unfold chebB
  rw [abs_le] at h1 h2 h3 h5 h30 ⊢
  constructor <;> linarith

theorem psi_cheb_lower (x : ℝ) (hx : 30 ≤ x) :
    chebConst * x - (10 * Real.log (x + 2) + 15) ≤ Chebyshev.psi x := by
  linarith [chebB_le_psi x (by linarith), (abs_le.mp (chebB_approx x hx)).1]

theorem psi_cheb_upper (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (6 / 5) * chebConst * x +
      (10 * Real.log (x + 2) + 15) * (Real.log (x + 2) + 1) + 200 := by
  suffices hN : ∀ N : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ ≤ N →
      Chebyshev.psi y ≤ (6 / 5) * chebConst * y +
        (10 * Real.log (y + 2) + 15) * (Real.log (y + 2) + 1) + 200 by
    exact hN ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro y hy hyN
    by_cases hy30 : y < 30
    · have hfl30 : ⌊y⌋₊ < 30 := (Nat.floor_lt hy).mpr hy30
      have h2 : Chebyshev.psi y ≤ ∑ i ∈ Finset.range 31, ArithmeticFunction.vonMangoldt i := by
        rw [Chebyshev.psi]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
      have h3 := Chebyshev.sum_range_vonMangoldt_le 31
      have hlog4 : Real.log 4 ≤ 2 := by
        have := Real.exp_one_gt_d9
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; nlinarith
        have := Real.log_le_log (by norm_num) h4
        rwa [Real.log_exp] at this
      have hpsi200 : Chebyshev.psi y ≤ 200 := by
        have : ((31 : ℕ) : ℝ) = 31 := by norm_num
        rw [this] at h3
        nlinarith
      have hcheb_pos : 0 < chebConst := by linarith [chebConst_gt]
      have hlog_nn : 0 ≤ Real.log (y + 2) := Real.log_nonneg (by linarith)
      nlinarith
    · push Not at hy30
      have hstep := psi_sub_psi_div6_le_chebB y hy
      have hB := (abs_le.mp (chebB_approx y hy30)).2
      have hfl_lt : ⌊y / 6⌋₊ < N := by
        have h1 : ⌊y / 6⌋₊ = ⌊y⌋₊ / 6 := floor_div_nat_eq y hy 6 (by norm_num)
        have h2 : 30 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy30)
        omega
      have hih := ih ⌊y / 6⌋₊ hfl_lt (y / 6) (by linarith) le_rfl
      have hlog6 : Real.log (y / 6 + 2) + 1 ≤ Real.log (y + 2) := by
        have hrat : (y / 6 + 2) * Real.exp 1 ≤ y + 2 := by
          have he := Real.exp_one_lt_d9
          nlinarith
        have h1 := Real.log_le_log (by positivity) hrat
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h1
        linarith
      have hlog_mono : Real.log (y / 6 + 2) ≤ Real.log (y + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_nn : 0 ≤ Real.log (y / 6 + 2) := Real.log_nonneg (by linarith)
      have hlog_nn2 : 0 ≤ Real.log (y + 2) := Real.log_nonneg (by linarith)
      nlinarith

theorem log_le_four_rpow_quarter (u : ℝ) (hu : 0 < u) :
    Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by
  have hspos : 0 < Real.sqrt (Real.sqrt u) := by positivity
  have h1 : Real.log (Real.sqrt (Real.sqrt u)) ≤ Real.sqrt (Real.sqrt u) - 1 :=
    Real.log_le_sub_one_of_pos hspos
  have h2 : Real.log (Real.sqrt (Real.sqrt u)) = Real.log u / 4 := by
    rw [Real.log_sqrt (Real.sqrt_nonneg u), Real.log_sqrt hu.le]; ring
  linarith

theorem dyadic_prime_recip_lower :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      1 / (10 * Real.log X) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ X / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X),
          (1 : ℝ) / (p : ℝ) := by
  refine ⟨(10 : ℝ) ^ 12, by norm_num, ?_⟩
  intro X hX
  have hXpos : 0 < X := by linarith
  have hpsi_lo := psi_cheb_lower X (by linarith)
  have hpsi_hi := psi_cheb_upper (X / 2) (by linarith)
  have hsub_th := Chebyshev.psi_sub_theta_le (x := X) (by linarith)
  have hth_le_psi := Chebyshev.theta_le_psi (X / 2)
  have hlogX_le : Real.log (X + 2) ≤ 4 * Real.sqrt (Real.sqrt (X + 2)) :=
    log_le_four_rpow_quarter (X + 2) (by linarith)
  have hsq1 : Real.sqrt (Real.sqrt (X + 2)) ≤ Real.sqrt (Real.sqrt (2 * X)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
  have hlog2_le : Real.log (X + 2) ^ 2 ≤ 32 * Real.sqrt X := by
    have hlog_nn : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
    calc Real.log (X + 2) ^ 2
        ≤ (4 * Real.sqrt (Real.sqrt (2 * X))) ^ 2 := by gcongr; linarith
      _ = 16 * Real.sqrt (2 * X) := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
      _ ≤ 16 * (2 * Real.sqrt X) := by
          have : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
            rw [Real.sqrt_mul (by norm_num)]
            have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
            nlinarith [Real.sqrt_nonneg X]
          linarith
      _ = 32 * Real.sqrt X := by ring
  have hlogX_le2 : Real.log X ≤ Real.log (X + 2) := Real.log_le_log hXpos (by linarith)
  have hlog_half_le : Real.log (X / 2 + 2) ≤ Real.log (X + 2) := Real.log_le_log (by linarith) (by linarith)
  have hsqrtX_le : Real.sqrt X ≤ X / 1000000 := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hsqrt_log : Real.sqrt X * Real.log X ≤ X / 100 := by
    have h1 : Real.log X ≤ 4 * Real.sqrt (Real.sqrt X) := log_le_four_rpow_quarter X hXpos
    have hsq_sq : Real.sqrt (Real.sqrt X) ≤ Real.sqrt X / 1000 := by
      have hsq6 : (1000000 : ℝ) ≤ Real.sqrt X := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
      have hsq3 : (1000 : ℝ) ≤ Real.sqrt (Real.sqrt X) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg X)]; norm_num; linarith
      nlinarith [Real.mul_self_sqrt (Real.sqrt_nonneg X)]
    have hsq_mul : Real.sqrt X * Real.sqrt (Real.sqrt X) ≤ X / 1000 := by
      have : Real.sqrt X * Real.sqrt (Real.sqrt X) ≤ Real.sqrt X * (Real.sqrt X / 1000) := by gcongr
      rw [show Real.sqrt X * (Real.sqrt X / 1000) = (Real.sqrt X * Real.sqrt X) / 1000 by ring,
          Real.mul_self_sqrt hXpos.le] at this
      exact this
    nlinarith [Real.sqrt_nonneg X]
  have hlog_nn : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
  have hlog_le_sq : Real.log (X + 2) ≤ Real.log (X + 2) ^ 2 + 1 := by nlinarith
  have hth_diff : X / 10 ≤ Chebyshev.theta X - Chebyshev.theta (X / 2) := by
    have hcheb := chebConst_gt
    have h1 : Chebyshev.theta X - Chebyshev.theta (X / 2) ≥
        Chebyshev.psi X - Chebyshev.psi (X / 2) - 2 * Real.sqrt X * Real.log X := by linarith
    have h2 : (10 * Real.log (X / 2 + 2) + 15) * (Real.log (X / 2 + 2) + 1) ≤
        (10 * Real.log (X + 2) + 15) * (Real.log (X + 2) + 1) := by
      have : 0 ≤ Real.log (X / 2 + 2) := Real.log_nonneg (by linarith)
      gcongr
    have h3 : (10 * Real.log (X + 2) + 15) * (Real.log (X + 2) + 1) ≤
        35 * Real.log (X + 2) ^ 2 + 40 := by nlinarith
    nlinarith
  have hth_eq : Chebyshev.theta X - Chebyshev.theta (X / 2) =
      ∑ p ∈ (Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Chebyshev.theta]
    have hsub : (Finset.Ioc 0 ⌊X / 2⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono (by linarith)))
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hp2⟩, hpP⟩, hnot⟩
      refine ⟨⟨?_, hp2⟩, hpP⟩
      by_contra hle; push Not at hle
      exact hnot ⟨⟨hpP.pos, hle⟩, hpP⟩
    · rintro ⟨⟨hp1, hp2⟩, hpP⟩
      exact ⟨⟨⟨hpP.pos, hp2⟩, hpP⟩, fun h => by omega⟩
  have hsub_p : (Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter Nat.Prime ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ X / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨hp.2.one_le, hp.1.2⟩, hp.2, ?_, (Nat.le_floor_iff hXpos.le).mp hp.1.2⟩
    have : X / 2 < (p : ℝ) := (Nat.floor_lt (by linarith)).mp hp.1.1
    linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hbound : Chebyshev.theta X - Chebyshev.theta (X / 2) ≤
      (X * Real.log X) *
        ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ X / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X),
          (1 : ℝ) / (p : ℝ) := by
    rw [hth_eq, Finset.mul_sum]
    calc ∑ p ∈ (Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter Nat.Prime, (X * Real.log X) * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
          have hp_le : (p : ℝ) ≤ X := (Nat.le_floor_iff hXpos.le).mp hp.1.2
          have hlp : Real.log (p : ℝ) ≤ Real.log X := Real.log_le_log hp_pos hp_le
          rw [mul_one_div, le_div_iff₀ hp_pos]
          nlinarith
      _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ X / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X),
            (X * Real.log X) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_p (fun p _ _ => by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

-- ============================================================================
-- Mertens' First and Second Theorems (elementary from logFactSum + Chebyshev)
-- ============================================================================

theorem sum_vonMangoldt_div_approx (x : ℝ) (hx : 1 ≤ x) :
    |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) - Real.log x| ≤ 32 := by
  have hT1 := logFactSum_eq_sum_vonMangoldt x
  have hT2 := logFactSum_approx x (by linarith)
  rw [max_eq_left hx] at hT2
  have hdiff : |x * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      logFactSum x| ≤ 2 * Chebyshev.psi x := by
    rw [hT1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpsi : Chebyshev.psi x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d := by
      rw [Chebyshev.psi]; congr 1
    rw [hpsi, Finset.mul_sum]
    calc |∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
            (x * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
              ArithmeticFunction.vonMangoldt d * ((⌊x⌋₊ / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
            |x * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
              ArithmeticFunction.vonMangoldt d * ((⌊x⌋₊ / d : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, 2 * ArithmeticFunction.vonMangoldt d := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
          have hvm : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
          have hrew : x * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
              ArithmeticFunction.vonMangoldt d * ((⌊x⌋₊ / d : ℕ) : ℝ) =
              ArithmeticFunction.vonMangoldt d * (x / (d : ℝ) - ((⌊x⌋₊ / d : ℕ) : ℝ)) := by ring
          rw [hrew, abs_mul, abs_of_nonneg hvm]
          have hlow : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
            rw [le_div_iff₀ hdpos]
            have h1 : (⌊x⌋₊ / d) * d ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ d
            have h2 : ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
            exact le_trans h2 (Nat.floor_le (by linarith))
          have hhi : x / (d : ℝ) - ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ 2 := by
            have h1 : ⌊x⌋₊ < (⌊x⌋₊ / d + 1) * d := by
              have := Nat.div_add_mod ⌊x⌋₊ d
              have := Nat.mod_lt ⌊x⌋₊ hd1
              nlinarith
            have h2 : (⌊x⌋₊ : ℝ) < (((⌊x⌋₊ / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
            have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
            have h4 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
            nlinarith
          rw [abs_of_nonneg (by linarith)]
          nlinarith
  have hpsi_le : Chebyshev.psi x ≤ 12 * x := by
    have h1 := Chebyshev.sum_range_vonMangoldt_le (⌊x⌋₊ + 1)
    have h2 : Chebyshev.psi x ≤ ∑ i ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt i := by
      rw [Chebyshev.psi]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
    have hlog4 : Real.log 4 ≤ 2 := by
      have := Real.exp_one_gt_d9
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      have := Real.log_le_log (by norm_num) h4
      rwa [Real.log_exp] at this
    have hfl : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x := by
      push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ x by linarith)]
    nlinarith
  have hlog_le : Real.log (x + 2) ≤ x + 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x + 2 by linarith)
    linarith
  have hcomb : |x * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) - Real.log x)| ≤
      32 * x := by
    have hrew : x * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) - Real.log x) =
        (x * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) - logFactSum x) +
        (logFactSum x - (x * Real.log x - x)) - x := by ring
    rw [hrew]
    rw [abs_le] at hdiff hT2 ⊢
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < x)] at hcomb
  nlinarith

theorem telescope_inv_sqrt (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) ≤ 1 := by
  by_cases hN : N < 2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; simp
  · push Not at hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceSub, Nat.cast_one, Real.sqrt_one,
        div_one]
      have : 0 ≤ 1 / Real.sqrt (2 : ℝ) := by positivity
      linarith
    | succ k hk ih =>
      -- Actually prove exact formula = 1 - 1 / sqrt N!
      have hexact : ∀ M : ℕ, 2 ≤ M →
          ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
            1 - 1 / Real.sqrt (M : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ j hj ihj =>
          rw [Finset.sum_Icc_succ_top (by omega), ihj]
          have : j + 1 - 1 = j := by omega
          rw [this]; ring
      rw [hexact (k + 1) (by omega)]
      have : 0 ≤ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

theorem sum_prime_log_div_approx (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log x| ≤ 45 := by
  have h1 := sum_vonMangoldt_div_approx x hx
  have hsplit : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) -
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    have hp_eq : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    rw [hp_eq]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime
      (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ)))
    linarith
  have htail_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d => ¬ d.Prime),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
    Finset.sum_nonneg (fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
  have htail_le : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d => ¬ d.Prime),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 10 := by
    set N := ⌊x⌋₊
    set S := (Finset.Icc 1 N).filter (fun d => ¬ d.Prime ∧ IsPrimePow d)
    have hSe : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) =
        ∑ d ∈ S, Real.log (d.minFac : ℝ) / (d : ℝ) := by
      rw [← Finset.sum_filter_of_ne (p := fun d => IsPrimePow d)]
      · refine Finset.sum_congr ?_ (fun d hd => ?_)
        · ext d; simp only [S, Finset.mem_filter]; tauto
        · simp only [S, Finset.mem_filter] at hd
          rw [ArithmeticFunction.vonMangoldt_apply, if_pos hd.2.2]
      · intro d _ hne
        by_contra hnot
        have : ArithmeticFunction.vonMangoldt d = 0 := by
          rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot]
        exact hne (by rw [this, zero_div])
    rw [hSe]
    let f : ℕ → ℕ × ℕ := fun d => (d.minFac, d.factorization d.minFac)
    have hmap : ∀ d ∈ S, f d ∈ (Finset.Icc 2 N) ×ˢ (Finset.Icc 2 (N + 1)) ∧
        d = (f d).1 ^ (f d).2 ∧ (f d).1.Prime := by
      intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
      rcases (isPrimePow_nat_iff d).mp hd.2.2 with ⟨p, k, hp, hk, rfl⟩
      have hmin : (p ^ k).minFac = p := by
        have h1 : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
        have h2 : (p ^ k).minFac.Prime := Nat.minFac_prime (by
          have : 2 ^ 1 ≤ p ^ k := le_trans (Nat.pow_le_pow_left hp.two_le 1) (Nat.pow_le_pow_right hp.pos (by omega))
          omega)
        exact (Nat.prime_dvd_prime_iff_eq h2 hp).mp (h2.dvd_of_dvd_pow h1)
      have hfac : (p ^ k).factorization p = k := by
        rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp at hd; exact hd.2.1 hp
      have hp_le : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) hd.1.2
      have hk_le : k ≤ N + 1 := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        omega
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by simp only [f, hmin]; exact hp.two_le,
          by simp only [f, hmin]; exact hp_le⟩,
        Finset.mem_Icc.mpr ⟨by simp only [f, hmin, hfac]; exact hk2,
          by simp only [f, hmin, hfac]; exact hk_le⟩⟩, ?_, ?_⟩
      · simp only [f, hmin, hfac]
      · simp only [f, hmin]; exact hp
    have hinj : Set.InjOn f S := by
      intro d₁ hd₁ d₂ hd₂ heq
      rw [(hmap d₁ hd₁).2.1, (hmap d₂ hd₂).2.1, heq]
    calc ∑ d ∈ S, Real.log (d.minFac : ℝ) / (d : ℝ)
        = ∑ d ∈ S, Real.log ((f d).1 : ℝ) / ((f d).1 : ℝ) ^ (f d).2 := by
          refine Finset.sum_congr rfl (fun d hd => ?_)
          have hpow := (hmap d hd).2.1
          change Real.log ((f d).1 : ℝ) / (d : ℝ) = Real.log ((f d).1 : ℝ) / ((f d).1 : ℝ) ^ (f d).2
          congr 1
          exact_mod_cast hpow
      _ = ∑ pk ∈ S.image f, Real.log (pk.1 : ℝ) / (pk.1 : ℝ) ^ pk.2 := by
          rw [Finset.sum_image (f := fun pk : ℕ × ℕ => Real.log (pk.1 : ℝ) / (pk.1 : ℝ) ^ pk.2)
            (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ pk ∈ (Finset.Icc 2 N) ×ˢ (Finset.Icc 2 (N + 1)),
            Real.log (pk.1 : ℝ) / (pk.1 : ℝ) ^ pk.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun pk hpk _ => ?_)
          · intro pk hpk
            rcases Finset.mem_image.mp hpk with ⟨d, hd, rfl⟩
            exact (hmap d hd).1
          · rw [Finset.mem_product, Finset.mem_Icc] at hpk
            have : (1 : ℝ) ≤ (pk.1 : ℝ) := by exact_mod_cast (show 1 ≤ pk.1 by omega)
            exact div_nonneg (Real.log_nonneg this) (by positivity)
      _ = ∑ p ∈ Finset.Icc 2 N, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / (p : ℝ) ^ k := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ ∑ p ∈ Finset.Icc 2 N, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          have hgeom : ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
            have hsum_eq : ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / (p : ℝ) ^ k =
                ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
              · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
              · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
                exact ⟨j + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
              · intro k hk
                simp only [Finset.mem_Icc] at hk
                rw [one_div, ← inv_pow, ← pow_add]
                congr 1; omega
            rw [hsum_eq, geom_sum_eq hinv_lt.ne]
            have hden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
            have hle1 : ((p : ℝ)⁻¹ ^ N - 1) / ((p : ℝ)⁻¹ - 1) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
              have hrew : ((p : ℝ)⁻¹ ^ N - 1) / ((p : ℝ)⁻¹ - 1) = (1 - (p : ℝ)⁻¹ ^ N) / (1 - (p : ℝ)⁻¹) := by
                rw [show (p : ℝ)⁻¹ ^ N - 1 = -(1 - (p : ℝ)⁻¹ ^ N) by ring,
                    show (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) by ring, neg_div_neg_eq]
              rw [hrew]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hinv_nn N]) hden.le
            calc ((p : ℝ)⁻¹) ^ 2 * (((p : ℝ)⁻¹ ^ N - 1) / ((p : ℝ)⁻¹ - 1))
                ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) := by gcongr
              _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                  have hp0 : (p : ℝ) ≠ 0 := by linarith
                  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
                  field_simp
          calc Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / (p : ℝ) ^ k
              ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_left hgeom hlog_nn
            _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
      _ ≤ ∑ n ∈ Finset.Icc 2 N, 8 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have : (n - 1) + 1 = n := by omega
            have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
            linarith
          rw [hnm1]
          have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
            have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
            rw [Real.log_sqrt (by linarith)] at h1
            linarith
          have hs1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
          have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
          have hdiff_eq : 1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ) =
              1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
            have hsq : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n : ℝ) - 1) ^ 2 = 1 := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
            have hne : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≠ 0 := by positivity
            field_simp
            nlinarith
          rw [hdiff_eq]
          have hden_le : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤ 4 * ((n : ℝ) - 1) * Real.sqrt (n : ℝ) := by
            have hle1 : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
            have ha : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right hle1 hs2.le
            have hb : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
            have h1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤
                Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
              mul_le_mul ha hb (by linarith) (by positivity)
            rw [Real.mul_self_sqrt (by linarith)] at h1
            nlinarith
          have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          have hfrac : Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
              2 / (((n : ℝ) - 1) * Real.sqrt (n : ℝ)) := by
            rw [div_le_div_iff₀ (mul_pos (by linarith) hnm1_pos) (mul_pos hnm1_pos hs2)]
            have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
            have hmul : Real.log (n : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) := by nlinarith
            nlinarith
          have hfrac2 : 2 / (((n : ℝ) - 1) * Real.sqrt (n : ℝ)) ≤
              8 * (1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)))) := by
            rw [mul_one_div, div_le_div_iff₀ (mul_pos hnm1_pos hs2)
              (mul_pos (mul_pos hs1 hs2) (add_pos hs2 hs1))]
            linarith
          exact le_trans hfrac hfrac2
      _ = 8 * ∑ n ∈ Finset.Icc 2 N, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * 1 := by gcongr; exact telescope_inv_sqrt N
      _ ≤ 10 := by norm_num
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

theorem mertens_second (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log x)| ≤ 200 := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  let M : ℕ → ℝ := fun n => ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hM_approx : ∀ n : ℕ, 1 ≤ n → |M n - Real.log (n : ℝ)| ≤ 45 := by
    intro n hn
    have := sum_prime_log_div_approx (n : ℝ) (by exact_mod_cast hn)
    simpa only [M, Nat.floor_natCast] using this
  have hM1 : M 1 = 0 := by
    have hfilt : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hP⟩; have hk1 : k = 1 := by omega
      subst hk1; exact Nat.not_prime_one hP
    simp only [M, hfilt, Finset.sum_empty]
  have hM_step : ∀ n : ℕ, 2 ≤ n →
      M n - M (n - 1) = if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0 := by
    intro n hn
    have hsub : (Finset.Icc 1 (n - 1)).filter Nat.Prime ⊆ (Finset.Icc 1 n).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega))
    have hdiff : (Finset.Icc 1 n).filter Nat.Prime \ (Finset.Icc 1 (n - 1)).filter Nat.Prime =
        if n.Prime then {n} else ∅ := by
      ext k
      split_ifs with hnp
      · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨_, hk2⟩, hkP⟩, hnot⟩
          by_contra hne
          exact hnot ⟨⟨hkP.one_le, by omega⟩, hkP⟩
        · rintro rfl
          exact ⟨⟨⟨by omega, le_rfl⟩, hnp⟩, fun h => by omega⟩
      · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨hk1, hk2⟩, hkP⟩, hnot⟩
        have hne : k ≠ n := fun h => hnp (h ▸ hkP)
        exact hnot ⟨⟨hk1, by omega⟩, hkP⟩
    have hsum := Finset.sum_sdiff (s₁ := (Finset.Icc 1 (n - 1)).filter Nat.Prime)
      (s₂ := (Finset.Icc 1 n).filter Nat.Prime) (f := fun p => Real.log (p : ℝ) / (p : ℝ)) hsub
    have hM_eq : M n - M (n - 1) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime \ (Finset.Icc 1 (n - 1)).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ) := by
      dsimp only [M]; linarith
    rw [hM_eq, hdiff]
    split_ifs <;> simp
  have hS_eq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      M N / Real.log (N : ℝ) +
      ∑ n ∈ Finset.Icc 2 (N - 1), M n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ n ∈ Finset.Icc 2 N, (M n - M (n - 1)) / Real.log (n : ℝ) := by
      rw [Finset.sum_filter]
      have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1np : ¬ Nat.Prime 1 := Nat.not_prime_one
      rw [if_neg h1np, zero_add]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hM_step n hn2]
      split_ifs with hnp
      · have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        field_simp
      · simp
    rw [h1]
    -- Summation by parts on Icc 2 N
    have hab : ∀ K : ℕ, 2 ≤ K →
        ∑ n ∈ Finset.Icc 2 K, (M n - M (n - 1)) / Real.log (n : ℝ) =
          M K / Real.log (K : ℝ) +
          ∑ n ∈ Finset.Icc 2 (K - 1), M n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        simp [hM1]
      | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        have hsub1 : j + 1 - 1 = j := by omega
        rw [hsub1]
        have hIcc2 : Finset.Icc 2 j = insert j (Finset.Icc 2 (j - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc2, Finset.sum_insert (by simp; omega)]
        ring
    exact hab N hN2
  -- Approximate each term using |M n - log n| <= 40
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog_step_bound : ∀ n : ℕ, 2 ≤ n →
      |Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
      4 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hl1 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hl2 : Real.log (n : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_lt_log hnpos (by exact_mod_cast (show n < n + 1 by omega))
    have hl1_pos : 0 < Real.log (n : ℝ) := by linarith
    have hl2_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by linarith
    set a := Real.log (n : ℝ)
    set b := Real.log ((n + 1 : ℕ) : ℝ)
    -- Let d = b - a = log(1 + 1/n) ∈ [0, 1/n].
    -- First term: a * (1/a - 1/b) = (b - a) / b = d / b.
    -- Second term: log(b/a) = log(1 + d/a).
    -- Notice: d/b <= d/a and d/b >= d/(a+d) = (d/a) / (1 + d/a), while log(1+u) ∈ [u/(1+u), u] for u >= 0!
    -- OH!! log(1 + d/a) ∈ [d/b, d/a]!!
    -- SO |d/b - log(b/a)| <= d/a - d/b = d^2 / (a * b) <= (1/n)^2 / (1/4) = 4 / n^2 <= 4 * (1/(n-1) - 1/n)!!
    have hterm1 : a * (1 / a - 1 / b) = (b - a) / b := by field_simp
    have hterm2 : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hl2_pos.ne' hl1_pos.ne').symm
    have hlog_hi : Real.log (b / a) ≤ (b - a) / a := by
      have := Real.log_le_sub_one_of_pos (div_pos hl2_pos hl1_pos)
      have heq : b / a - 1 = (b - a) / a := by field_simp
      linarith
    have hlog_lo : (b - a) / b ≤ Real.log (b / a) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hl1_pos hl2_pos)
      rw [Real.log_div hl1_pos.ne' hl2_pos.ne'] at h1
      rw [Real.log_div hl2_pos.ne' hl1_pos.ne']
      have heq : a / b - 1 = -((b - a) / b) := by field_simp; ring
      linarith
    have hd_le : b - a ≤ 1 / (n : ℝ) := by
      have h1 : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hn1pos.ne' hnpos.ne'] at h1
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp; ring
      linarith
    have hd_nn : 0 ≤ b - a := by linarith
    have hgap : (b - a) / a - (b - a) / b = (b - a) ^ 2 / (a * b) := by field_simp
    have hgap_le : (b - a) ^ 2 / (a * b) ≤ 4 / ((n : ℝ) ^ 2) := by
      have hab_ge : (1 / 4 : ℝ) ≤ a * b := by nlinarith
      have hd2_le : (b - a) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 / (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 = 1 := by field_simp
      nlinarith
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : (n - 1) + 1 = n := by omega
      have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hnm1]
    have htel : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp; ring
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h4_le : 4 / (n : ℝ) ^ 2 ≤ 4 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      rw [htel, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hnpos) (mul_pos hnm1_pos hnpos)]
      nlinarith
    rw [hterm1, hterm2, abs_le]
    constructor <;> linarith
  -- Telescope main term and error terms!
  have htel_inv : ∑ n ∈ Finset.Icc 2 (N - 1), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) ≤ 1 := by
    by_cases hN3 : N < 3
    · have : Finset.Icc 2 (N - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this]; simp
    · push Not at hN3
      have hexact : ∀ K : ℕ, 2 ≤ K →
          ∑ n ∈ Finset.Icc 2 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (K : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ j hj ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          have : j + 1 - 1 = j := by omega
          rw [this]; ring
      rw [hexact (N - 1) (by omega)]
      have : 0 ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
      linarith
  have htel_loglog_all : ∀ K : ℕ, 2 ≤ K →
      ∑ n ∈ Finset.Icc 2 (K - 1),
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log (K : ℝ)) - Real.log (Real.log 2) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1]
      have hIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), ih]
      ring
  have htel_loglog := htel_loglog_all N hN2
  have htel_invlog_all : ∀ K : ℕ, 2 ≤ K →
      ∑ n ∈ Finset.Icc 2 (K - 1),
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
      1 / Real.log 2 - 1 / Real.log (K : ℝ) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1]
      have hIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), ih]
      ring
  have htel_invlog := htel_invlog_all N hN2
  have hsum_err : |∑ n ∈ Finset.Icc 2 (N - 1), M n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2))| ≤ 94 := by
    rw [← htel_loglog, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Icc 2 (N - 1), _|
        ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            |M n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            (45 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
             4 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have h1 := hM_approx n (by omega)
          have h2 := hlog_step_bound n hn2
          have hl1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          have hl2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ n + 1 by omega))
          have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
            have : 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) :=
              one_div_le_one_div_of_le hl1 hl2
            linarith
          have hrew : M n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
              (M n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
              (Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
                (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) := by ring
          rw [hrew]
          calc |_ + _|
              ≤ |(M n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| +
                |Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
                  (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
                abs_add_le _ _
            _ ≤ 45 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
                4 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
                rw [abs_mul, abs_of_nonneg hdiff_nn]
                gcongr
      _ = 45 * (1 / Real.log 2 - 1 / Real.log (N : ℝ)) +
          4 * ∑ n ∈ Finset.Icc 2 (N - 1), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel_invlog]
      _ ≤ 94 := by
          have hinv2 : 1 / Real.log 2 ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hinvN : 0 ≤ 1 / Real.log (N : ℝ) := by
            have : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
            positivity
          linarith
  have hMN : |M N / Real.log (N : ℝ) - 1| ≤ 45 / Real.log (N : ℝ) := by
    have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    rw [show M N / Real.log (N : ℝ) - 1 = (M N - Real.log (N : ℝ)) / Real.log (N : ℝ) by field_simp]
    rw [abs_div, abs_of_pos hlN]
    exact div_le_div_of_nonneg_right (hM_approx N (by omega)) hlN.le
  -- Bound |log log 2| <= 1 and |log log x - log log N| <= 2
  have hloglog2 : |Real.log (Real.log 2)| ≤ 1 := by
    have hlo : Real.exp (-1) ≤ Real.log 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      linarith
    have hhi : Real.log 2 ≤ Real.exp 1 := by
      have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos (-1)) hlo
      rwa [Real.log_exp] at this
    · have := Real.log_le_log (by linarith) hhi
      rwa [Real.log_exp] at this
  have hloglog_xN : |Real.log (Real.log x) - Real.log (Real.log (N : ℝ))| ≤ 2 := by
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_le : x ≤ 2 * (N : ℝ) := by
      have h1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hlN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlN_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hN_le
    have hlx_le : Real.log x ≤ 2 * Real.log (N : ℝ) := by
      calc Real.log x ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by linarith) hx_le
        _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ Real.log (N : ℝ) + Real.log (N : ℝ) := by
            gcongr; exact_mod_cast hN2
        _ = 2 * Real.log (N : ℝ) := by ring
    have hll_nn : 0 ≤ Real.log (Real.log x) - Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log hlN_pos hlN_le; linarith
    have hll_le : Real.log (Real.log x) - Real.log (Real.log (N : ℝ)) ≤ Real.log 2 := by
      rw [← Real.log_div (by linarith) hlN_pos.ne']
      exact Real.log_le_log (div_pos (by linarith) hlN_pos) ((div_le_iff₀ hlN_pos).mpr (by linarith))
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rw [abs_of_nonneg hll_nn]; linarith
  have hMN_le : |M N / Real.log (N : ℝ)| ≤ 91 := by
    have hlN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
      le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hN2))
    have h45 : 45 / Real.log (N : ℝ) ≤ 90 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [abs_le] at hMN ⊢
    constructor <;> linarith
  rw [hS_eq]
  rw [abs_le] at hsum_err hloglog2 hloglog_xN hMN_le ⊢
  constructor <;> linarith


-- ============================================================================

-- Part 7: Selberg Sieve, Goldbach Upper Bound, Eq. (3.15), and Lemma 3.7

-- ============================================================================

-- ============================================================================
-- Part A: General Selberg Optimal Weights Theorem on Mathlib's BoundingSieve
-- ============================================================================

theorem sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = if m = 1 then 1 else 0 := by
  have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
      (1 : ArithmeticFunction ℤ) m := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply] at h1
  have h2 : ∑ x ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    rw [Nat.sum_divisorsAntidiagonal (fun d e =>
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdiv_pos : m / d ≠ 0 := by
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd_dvd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      exact (Nat.div_pos hd_le hd_pos).ne'
    simp [ArithmeticFunction.zeta_apply, hdiv_pos]
  rw [h2, ArithmeticFunction.one_apply] at h1
  have hcast : ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hcast
  exact hcast

theorem selberg_optimal_bound (s : BoundingSieve) (D : ℕ) (hD : 1 ≤ D) :
    let G : ℝ := ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D), s.selbergTerms l
    0 < G ∧
    s.siftedSum ≤ s.totalMass / G +
      ∑ d1 ∈ s.prodPrimes.divisors.filter (fun d => d ≤ D),
        ∑ d2 ∈ s.prodPrimes.divisors.filter (fun d => d ≤ D),
          |s.rem (Nat.lcm d1 d2)| := by
  intro G
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have h1mem : 1 ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D) := by
    simp [Nat.mem_divisors, hP0, hD]
  have hG_pos : 0 < G := by
    have hpos : ∀ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D), 0 < s.selbergTerms l := by
      intro l hl
      exact s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)
    have hle : s.selbergTerms 1 ≤ G :=
      Finset.single_le_sum (fun l hl => (hpos l hl).le) h1mem
    exact lt_of_lt_of_le (hpos 1 h1mem) hle
  refine ⟨hG_pos, ?_⟩
  let y : ℕ → ℝ := fun l =>
    if l ∣ s.prodPrimes ∧ l ≤ D then (ArithmeticFunction.moebius l : ℝ) * s.selbergTerms l / G
    else 0
  let w : ℕ → ℝ := fun d =>
    if d ∣ s.prodPrimes ∧ d ≤ D then
      (s.nu d)⁻¹ * ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ D),
        (ArithmeticFunction.moebius (k / d) : ℝ) * y k
    else 0
  have hw_zero : ∀ d, ¬(d ∣ s.prodPrimes ∧ d ≤ D) → w d = 0 := by
    intro d hd; simp [w, hd]
  -- Step 1: w 1 = 1
  have hw1 : w 1 = 1 := by
    have h1cond : 1 ∣ s.prodPrimes ∧ 1 ≤ D := ⟨one_dvd _, hD⟩
    simp only [w, h1cond, and_self, ite_true, s.nu_mult.map_one, inv_one, one_mul, Nat.div_one]
    have hfilt : s.prodPrimes.divisors.filter (fun k => 1 ∣ k ∧ k ≤ D) =
        s.prodPrimes.divisors.filter (fun k => k ≤ D) := by
      ext k; simp
    rw [hfilt]
    have hsum : ∑ k ∈ s.prodPrimes.divisors.filter (fun k => k ≤ D),
        (ArithmeticFunction.moebius k : ℝ) * y k =
        (∑ k ∈ s.prodPrimes.divisors.filter (fun k => k ≤ D), s.selbergTerms k) / G := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk1 := Finset.mem_filter.mp hk
      have hkdvd : k ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hk1.1
      have hksq : Squarefree k := s.squarefree_of_dvd_prodPrimes hkdvd
      have hμsq : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := by
        have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hksq
        exact_mod_cast this
      simp only [y, hkdvd, hk1.2, and_self, ite_true]
      calc (ArithmeticFunction.moebius k : ℝ) * ((ArithmeticFunction.moebius k : ℝ) * s.selbergTerms k / G)
          = ((ArithmeticFunction.moebius k : ℝ) ^ 2) * s.selbergTerms k / G := by ring
        _ = s.selbergTerms k / G := by rw [hμsq, one_mul]
    rw [hsum]
    exact div_self hG_pos.ne'
  -- Step 2: Diagonal sum identity: for l | P, sum_{d | P, l | d} nu d * w d = y l
  have hdiag : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) = y l := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
    have hl_pos : 0 < l := Nat.pos_of_mem_divisors hl
    have hstep1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
        ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ≤ D),
          ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ D),
            (ArithmeticFunction.moebius (k / d) : ℝ) * y k := by
      rw [← Finset.sum_filter]
      have hsub_eq : ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ≤ D), s.nu d * w d =
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d), s.nu d * w d := by
        refine Finset.sum_subset (fun d hd => by
          simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩) ?_
        intro d hd hnot
        simp only [Finset.mem_filter] at hd hnot
        have hd_gt : ¬(d ≤ D) := fun hle => hnot ⟨hd.1, hd.2, hle⟩
        have hw_d : w d = 0 := hw_zero d (fun h => hd_gt h.2)
        rw [hw_d, mul_zero]
      rw [← hsub_eq]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_filter] at hd
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd.1
      have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hdP
      have hw_d : w d = (s.nu d)⁻¹ * ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ D),
          (ArithmeticFunction.moebius (k / d) : ℝ) * y k := by
        simp only [w]; rw [if_pos ⟨hdP, hd.2.2⟩]
      rw [hw_d, ← mul_assoc, mul_inv_cancel₀ hnu0, one_mul]
    rw [hstep1]
    have hstep2 :
        (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ≤ D),
          ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ D),
            (ArithmeticFunction.moebius (k / d) : ℝ) * y k) =
        ∑ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ D),
          y k * ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k),
            (ArithmeticFunction.moebius (k / d) : ℝ) := by
      calc (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ≤ D),
            ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ D),
              (ArithmeticFunction.moebius (k / d) : ℝ) * y k)
          = ∑ d ∈ s.prodPrimes.divisors, ∑ k ∈ s.prodPrimes.divisors,
              if (l ∣ d ∧ d ≤ D) ∧ (d ∣ k ∧ k ≤ D) then
                (ArithmeticFunction.moebius (k / d) : ℝ) * y k else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            by_cases h1 : l ∣ d ∧ d ≤ D
            · rw [if_pos h1, Finset.sum_filter]
              refine Finset.sum_congr rfl (fun k _ => by simp [h1])
            · rw [if_neg h1]
              symm
              exact Finset.sum_eq_zero (fun k _ => by simp [h1])
        _ = ∑ k ∈ s.prodPrimes.divisors, ∑ d ∈ s.prodPrimes.divisors,
              if (l ∣ d ∧ d ≤ D) ∧ (d ∣ k ∧ k ≤ D) then
                (ArithmeticFunction.moebius (k / d) : ℝ) * y k else 0 := Finset.sum_comm
        _ = ∑ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ D),
              y k * ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k),
                (ArithmeticFunction.moebius (k / d) : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
            by_cases hlk : l ∣ k ∧ k ≤ D
            · rw [if_pos hlk, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl (fun d _ => ?_)
              by_cases hdk : l ∣ d ∧ d ∣ k
              · have hdD : d ≤ D := le_trans (Nat.le_of_dvd hk_pos hdk.2) hlk.2
                rw [if_pos ⟨⟨hdk.1, hdD⟩, ⟨hdk.2, hlk.2⟩⟩, if_pos hdk, mul_comm]
              · rw [if_neg (fun h => hdk ⟨h.1.1, h.2.1⟩), if_neg hdk]
            · rw [if_neg hlk]
              exact Finset.sum_eq_zero (fun d _ =>
                if_neg (fun h => hlk ⟨dvd_trans h.1.1 h.2.1, h.2.2⟩))
    rw [hstep2]
    -- Evaluate inner sum over l | d | k as if k = l then 1 else 0
    have hinner : ∀ k ∈ s.prodPrimes.divisors.filter (fun k => l ∣ k ∧ k ≤ D),
        (∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k),
          (ArithmeticFunction.moebius (k / d) : ℝ)) = if k = l then 1 else 0 := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk.1
      have hkP : k ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hk.1
      set m := k / l
      have hml : l * m = k := Nat.mul_div_cancel' hk.2.1
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hk_pos hk.2.1) hl_pos
      have hbij : ∑ d ∈ s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ k),
            (ArithmeticFunction.moebius (k / d) : ℝ) =
          ∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℝ) := by
        refine Finset.sum_nbij (fun d => k / d) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
          rcases hd.2.1 with ⟨t, rfl⟩
          have ht_dvd : t ∣ m := by
            rcases hd.2.2 with ⟨r, hr⟩
            have : m = t * r := mul_left_cancel₀ hl_pos.ne' (by linarith)
            exact ⟨r, this⟩
          have hkdiv : k / (l * t) = m / t := by rw [← hml, Nat.mul_div_mul_left _ _ hl_pos]
          rw [hkdiv]
          exact ⟨Nat.div_dvd_of_dvd ht_dvd, by omega⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
          have h1 : d₁ * (k / d₁) = k := Nat.mul_div_cancel' hd₁.2.2
          have h2 : d₂ * (k / d₂) = k := Nat.mul_div_cancel' hd₂.2.2
          have hdiv_pos : 0 < k / d₁ := Nat.div_pos (Nat.le_of_dvd hk_pos hd₁.2.2) (Nat.pos_of_mem_divisors hd₁.1)
          rw [heq] at h1
          exact mul_right_cancel₀ (heq ▸ hdiv_pos.ne') (by linarith)
        · intro r hr
          simp only [Finset.mem_coe, Nat.mem_divisors] at hr
          have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr.1 (by omega)
          set d := l * (m / r)
          have hdr : d * r = k := by
            simp only [d, mul_assoc, Nat.div_mul_cancel hr.1, hml]
          refine ⟨d, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ⟨m / r, rfl⟩, ⟨r, hdr.symm⟩⟩), ?_⟩
          · exact Nat.mem_divisors.mpr ⟨dvd_trans ⟨r, hdr.symm⟩ hkP, hP0⟩
          · dsimp only
            rw [← hdr, Nat.mul_div_cancel_left _ (by
              have : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr.1) hr_pos
              exact Nat.mul_pos hl_pos this)]
        · intro _ _; rfl
      rw [hbij, sum_moebius_divisors m hm1]
      have hiff : m = 1 ↔ k = l := by
        constructor
        · intro hm; rw [← hml, hm, mul_one]
        · intro hkl; subst hkl; exact Nat.div_self hl_pos
      simp [hiff]
    rw [Finset.sum_congr rfl (fun k hk => by rw [hinner k hk])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter]
    by_cases hlD : l ≤ D
    · rw [if_pos ⟨hl, dvd_refl l, hlD⟩]
    · rw [if_neg (fun h => hlD h.2.2)]
      simp [y, hlD]
  -- Step 3: mainSum (lambdaSquared w) = 1 / G
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hrew : ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2 =
        ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * (y l) ^ 2 := by
      refine Finset.sum_congr rfl (fun l hl => by rw [hdiag l hl])
    rw [hrew]
    have hfilt : ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * (y l) ^ 2 =
        ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D), s.selbergTerms l / G ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      by_cases hlD : l ≤ D
      · simp only [y, hlP, hlD, and_self, ite_true]
        have hlsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
        have hμsq : (ArithmeticFunction.moebius l : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hlsq
        have hgpos : 0 < s.selbergTerms l := s.selbergTerms_pos hlP
        calc (s.selbergTerms l)⁻¹ * ((ArithmeticFunction.moebius l : ℝ) * s.selbergTerms l / G) ^ 2
            = (s.selbergTerms l)⁻¹ * ((ArithmeticFunction.moebius l : ℝ) ^ 2 * s.selbergTerms l ^ 2 / G ^ 2) := by ring
          _ = s.selbergTerms l / G ^ 2 := by rw [hμsq]; field_simp [hgpos.ne']
      · simp [y, hlD]
    rw [hfilt, ← Finset.sum_div]
    change G / G ^ 2 = 1 / G
    field_simp [hG_pos.ne']
  -- Step 4: |w d| <= 1 for all d
  have hw_le1 : ∀ d : ℕ, |w d| ≤ 1 := by
    intro d
    by_cases hd : d ∣ s.prodPrimes ∧ d ≤ D
    · rcases hd with ⟨hdP, hdD⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdP (Nat.pos_of_ne_zero hP0)
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hdsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
      -- Rewrite sum over k with d | k <= D as sum over r with r | (P/d) and r <= D/d
      set Q := s.prodPrimes / d
      have hdQ : d * Q = s.prodPrimes := Nat.mul_div_cancel' hdP
      have hcop_dQ : Nat.Coprime d Q := (Nat.squarefree_mul_iff.mp (hdQ.symm ▸ s.prodPrimes_squarefree)).1
      have hsum_r : ∑ k ∈ s.prodPrimes.divisors.filter (fun k => d ∣ k ∧ k ≤ D),
            (ArithmeticFunction.moebius (k / d) : ℝ) * y k =
          ((ArithmeticFunction.moebius d : ℝ) * s.selbergTerms d / G) *
            ∑ r ∈ Q.divisors.filter (fun r => r ≤ D / d), s.selbergTerms r := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun r => d * r) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Nat.mem_divisors] at hr ⊢
          have hdrP : d * r ∣ s.prodPrimes := by
            rw [← hdQ]; exact Nat.mul_dvd_mul_left d hr.1.1
          have hdrD : d * r ≤ D := by
            have := (Nat.le_div_iff_mul_le hd_pos).mp hr.2
            linarith
          exact ⟨⟨hdrP, hP0⟩, ⟨r, rfl⟩, hdrD⟩
        · intro r₁ _ r₂ _ heq
          exact mul_left_cancel₀ hd_pos.ne' heq
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hk
          rcases hk.2.1 with ⟨r, rfl⟩
          have hrQ : r ∣ Q := by
            have : d * r ∣ d * Q := hdQ.symm ▸ hk.1.1
            exact (mul_dvd_mul_iff_left hd_pos.ne').mp this
          have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hdQ; exact hP0 hdQ.symm
          have hrD : r ≤ D / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [hk.2.2])
          exact ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrQ, hQ0⟩, hrD⟩), rfl⟩
        · intro r hr
          simp only [Finset.mem_filter, Nat.mem_divisors] at hr
          have hdrP : d * r ∣ s.prodPrimes := hdQ ▸ Nat.mul_dvd_mul_left d hr.1.1
          have hdrD : d * r ≤ D := by
            have := (Nat.le_div_iff_mul_le hd_pos).mp hr.2; linarith
          have hcop : Nat.Coprime d r := Nat.Coprime.coprime_dvd_right hr.1.1 hcop_dQ
          have hrsq : Squarefree r :=
            s.squarefree_of_dvd_prodPrimes (dvd_trans hr.1.1 (Nat.div_dvd_of_dvd hdP))
          have hμ_mul : ArithmeticFunction.moebius (d * r) =
              ArithmeticFunction.moebius d * ArithmeticFunction.moebius r :=
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
          have hμr_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hrsq
          have hg_mul : s.selbergTerms (d * r) = s.selbergTerms d * s.selbergTerms r :=
            s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
          simp only [y, hdrP, hdrD, and_self, ite_true, Nat.mul_div_cancel_left r hd_pos,
            hμ_mul, hg_mul]
          push_cast
          calc (ArithmeticFunction.moebius d : ℝ) * s.selbergTerms d / G * s.selbergTerms r
              = (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius r : ℝ) ^ 2 *
                  s.selbergTerms d * s.selbergTerms r / G := by rw [hμr_sq]; ring
            _ = (ArithmeticFunction.moebius r : ℝ) *
                  ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                    (s.selbergTerms d * s.selbergTerms r) / G) := by ring
      have hw_eq : w d = (ArithmeticFunction.moebius d : ℝ) / G *
          (s.selbergTerms d * (s.nu d)⁻¹ *
            ∑ r ∈ Q.divisors.filter (fun r => r ≤ D / d), s.selbergTerms r) := by
        simp only [w, hdP, hdD, and_self, ite_true, hsum_r]
        ring
      rw [hw_eq, abs_mul, abs_div, abs_of_pos hG_pos]
      have hμ_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hprod_le_G : s.selbergTerms d * (s.nu d)⁻¹ *
          ∑ r ∈ Q.divisors.filter (fun r => r ≤ D / d), s.selbergTerms r ≤ G := by
        rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
        have hsum_d : (∑ l ∈ s.prodPrimes.divisors, if l ∣ d then s.selbergTerms l else 0) =
            ∑ t ∈ d.divisors, s.selbergTerms t := by
          rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 hdP]
        rw [hsum_d, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        -- Map (t, r) -> t * r injects into P.divisors.filter (<= D)!
        let S1 := d.divisors ×ˢ Q.divisors.filter (fun r => r ≤ D / d)
        have hmul_eq : ∑ p ∈ S1, s.selbergTerms p.1 * s.selbergTerms p.2 =
            ∑ p ∈ S1, s.selbergTerms (p.1 * p.2) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          have h1 : p.1 ∣ d := Nat.dvd_of_mem_divisors hp1
          have h2 : p.2 ∣ Q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp2).1
          have hcop : Nat.Coprime p.1 p.2 := (hcop_dQ.coprime_dvd_left h1).coprime_dvd_right h2
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
        rw [hmul_eq]
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) S1 := by
          intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          rcases Finset.mem_product.mp hp₁ with ⟨h11, h12⟩
          rcases Finset.mem_product.mp hp₂ with ⟨h21, h22⟩
          have hd1 : p₁.1 ∣ d := Nat.dvd_of_mem_divisors h11
          have hq1 : p₁.2 ∣ Q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h12).1
          have hd2 : p₂.1 ∣ d := Nat.dvd_of_mem_divisors h21
          have hq2 : p₂.2 ∣ Q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h22).1
          have hc12 : Nat.Coprime p₁.1 p₂.2 := (hcop_dQ.coprime_dvd_left hd1).coprime_dvd_right hq2
          have hc21 : Nat.Coprime p₂.1 p₁.2 := (hcop_dQ.coprime_dvd_left hd2).coprime_dvd_right hq1
          have hdiv1 : p₁.1 ∣ p₂.1 := hc12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2)
          have hdiv2 : p₂.1 ∣ p₁.1 := hc21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2)
          have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hdiv1 hdiv2
          have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors h11
          have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1_pos.ne' (heq1 ▸ heq)
          exact Prod.ext heq1 heq2
        rw [← Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l hl _ =>
          (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨⟨t, r⟩, htr, rfl⟩
        rcases Finset.mem_product.mp htr with ⟨ht, hr⟩
        have htd : t ∣ d := Nat.dvd_of_mem_divisors ht
        have hrQ : r ∣ Q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
        have hrD : r ≤ D / d := (Finset.mem_filter.mp hr).2
        have htrP : t * r ∣ s.prodPrimes := hdQ ▸ Nat.mul_dvd_mul htd hrQ
        have htle : t ≤ d := Nat.le_of_dvd hd_pos htd
        have htrD : t * r ≤ D := le_trans (Nat.mul_le_mul_right r htle)
          (by have := (Nat.le_div_iff_mul_le hd_pos).mp hrD; linarith)
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨htrP, hP0⟩, htrD⟩
      have hprod_nn : 0 ≤ s.selbergTerms d * (s.nu d)⁻¹ *
          ∑ r ∈ Q.divisors.filter (fun r => r ≤ D / d), s.selbergTerms r := by
        refine mul_nonneg (mul_nonneg (s.selbergTerms_pos hdP).le (inv_nonneg.mpr hnu_pos.le)) ?_
        exact Finset.sum_nonneg (fun r hr =>
          (s.selbergTerms_pos (dvd_trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)
            (Nat.div_dvd_of_dvd hdP))).le)
      rw [abs_of_nonneg hprod_nn]
      calc |(ArithmeticFunction.moebius d : ℝ)| / G *
              (s.selbergTerms d * (s.nu d)⁻¹ *
                ∑ r ∈ Q.divisors.filter (fun r => r ≤ D / d), s.selbergTerms r)
          ≤ (1 / G) * G := by gcongr
        _ = 1 := one_div_mul_cancel hG_pos.ne'
    · rw [hw_zero d hd, abs_zero]; norm_num
  -- Step 5: Bound errSum
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d1 ∈ s.prodPrimes.divisors.filter (fun d => d ≤ D),
        ∑ d2 ∈ s.prodPrimes.divisors.filter (fun d => d ≤ D),
          |s.rem (Nat.lcm d1 d2)| := by
    unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
    calc ∑ d ∈ s.prodPrimes.divisors,
          |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = d1.lcm d2 then w d1 * w d2 else 0| * |s.rem d|
        ≤ ∑ d ∈ s.prodPrimes.divisors,
            (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              if d = d1.lcm d2 then |w d1| * |w d2| else 0) * |s.rem d| := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          gcongr
          calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  if d = d1.lcm d2 then w d1 * w d2 else 0|
              ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
                  if d = d1.lcm d2 then w d1 * w d2 else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  |if d = d1.lcm d2 then w d1 * w d2 else 0| :=
                Finset.sum_le_sum (fun d1 _ => Finset.abs_sum_le_sum_abs _ _)
            _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  if d = d1.lcm d2 then |w d1| * |w d2| else 0 := by
                refine Finset.sum_congr rfl (fun d1 _ => Finset.sum_congr rfl (fun d2 _ => ?_))
                split_ifs <;> simp [abs_mul]
      _ ≤ ∑ d ∈ s.prodPrimes.divisors,
            (∑ d1 ∈ s.prodPrimes.divisors.filter (fun x => x ≤ D),
              ∑ d2 ∈ s.prodPrimes.divisors.filter (fun x => x ≤ D),
                if d = d1.lcm d2 then (1 : ℝ) else 0) * |s.rem d| := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
          gcongr
          have hsub_d : d.divisors ⊆ s.prodPrimes.divisors := Nat.divisors_subset_of_dvd hP0 hdP
          calc ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  (if d = d1.lcm d2 then |w d1| * |w d2| else 0)
              ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
                  (if d = d1.lcm d2 then |w d1| * |w d2| else 0) :=
                Finset.sum_le_sum (fun d1 _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun d2 _ _ => by split_ifs <;> positivity))
            _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
                  (if d = d1.lcm d2 then |w d1| * |w d2| else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun d1 _ _ =>
                  Finset.sum_nonneg (fun d2 _ => by split_ifs <;> positivity))
            _ ≤ ∑ d1 ∈ s.prodPrimes.divisors.filter (fun x => x ≤ D),
                  ∑ d2 ∈ s.prodPrimes.divisors.filter (fun x => x ≤ D),
                    (if d = d1.lcm d2 then (1 : ℝ) else 0) := by
                simp_rw [Finset.sum_filter]
                refine Finset.sum_le_sum (fun d1 hd1 => ?_)
                by_cases h1 : d1 ≤ D
                · rw [if_pos h1]
                  refine Finset.sum_le_sum (fun d2 hd2 => ?_)
                  by_cases h2 : d2 ≤ D
                  · rw [if_pos h2]
                    split_ifs
                    · exact mul_le_one₀ (hw_le1 d1) (abs_nonneg _) (hw_le1 d2)
                    · exact le_rfl
                  · rw [if_neg h2]
                    have h0 : w d2 = 0 := hw_zero d2 (fun h => h2 h.2)
                    simp [h0]
                · rw [if_neg h1]
                  have h0 : w d1 = 0 := hw_zero d1 (fun h => h1 h.2)
                  simp [h0]
      _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (fun x => x ≤ D),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (fun x => x ≤ D),
              |s.rem (Nat.lcm d1 d2)| := by
          simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d1 hd1 => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d2 hd2 => ?_)
          have hlcm : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors := by
            have h1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
            have h2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
            exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd h1 h2, hP0⟩
          rw [Finset.sum_ite_eq' s.prodPrimes.divisors (Nat.lcm d1 d2) (fun d => |s.rem d|),
            if_pos hlcm]
  -- Combine via siftedSum_le_mainSum_errSum_of_upperMoebius
  have hup := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  rw [hmain, mul_one_div] at hup
  linarith

-- ============================================================================
-- Part B: Goldbach Upper Bound via Selberg Sieve
-- ============================================================================

theorem card_zmod_quad_eq_zero_prime (p m : ℕ) (hp : p.Prime) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Finset.univ.filter (fun r : ZMod p => r * ((m : ZMod p) - r) = 0)).card =
      if p ∣ m then 1 else 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hset : Finset.univ.filter (fun r : ZMod p => r * ((m : ZMod p) - r) = 0) =
      ({0, (m : ZMod p)} : Finset (ZMod p)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [mul_eq_zero, sub_eq_zero]
    tauto
  rw [hset]
  by_cases hpm : p ∣ m
  · rw [if_pos hpm]
    have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
    rw [hm0]
    simp
  · rw [if_neg hpm]
    have hm0 : (m : ZMod p) ≠ 0 := by
      intro h; exact hpm ((ZMod.natCast_eq_zero_iff m p).mp h)
    rw [Finset.card_pair hm0.symm]

theorem card_zmod_quad_eq_zero_squarefree (d m : ℕ) (hd : Squarefree d) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    (Finset.univ.filter (fun r : ZMod d => r * ((m : ZMod d) - r) = 0)).card =
      ∏ p ∈ d.primeFactors, if p ∣ m then 1 else 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    haveI : NeZero d := ⟨hd.ne_zero⟩
    by_cases hd1 : d = 1
    · subst hd1
      have : (Finset.univ.filter (fun r : ZMod 1 => r * ((m : ZMod 1) - r) = 0)) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Subsingleton.elim (r * ((m : ZMod 1) - r)) 0
      rw [this, Finset.card_univ, ZMod.card, Nat.primeFactors_one, Finset.prod_empty]
    · have hd_gt1 : 1 < d := by have := Nat.pos_of_ne_zero hd.ne_zero; omega
      set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      set q := d / p
      have hpq : p * q = d := Nat.mul_div_cancel' hpd
      have hsq_pq : Squarefree (p * q) := hpq.symm ▸ hd
      have hcop : Nat.Coprime p q := (Nat.squarefree_mul_iff.mp hsq_pq).1
      have hsq_q : Squarefree q := (Nat.squarefree_mul_iff.mp hsq_pq).2.2
      have hq_lt : q < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd.ne_zero) hp.one_lt
      haveI : NeZero p := ⟨hp.ne_zero⟩
      haveI : NeZero q := ⟨hsq_q.ne_zero⟩
      haveI : NeZero (p * q) := ⟨hpq ▸ hd.ne_zero⟩
      -- CRT equivalence ZMod d ≃+* ZMod p × ZMod q
      let e := (ZMod.ringEquivCongr hpq.symm).trans (ZMod.chineseRemainder hcop)
      have hbij : (Finset.univ.filter (fun r : ZMod d => r * ((m : ZMod d) - r) = 0)).card =
          (Finset.univ.filter (fun r : ZMod p => r * ((m : ZMod p) - r) = 0)).card *
          (Finset.univ.filter (fun r : ZMod q => r * ((m : ZMod q) - r) = 0)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have he0 : e (r * ((m : ZMod d) - r)) = 0 := by rw [hr, map_zero]
          rw [map_mul, map_sub, map_natCast] at he0
          rw [Prod.ext_iff] at he0
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he0.1, he0.2⟩
        · intro r₁ _ r₂ _ heq; exact e.injective heq
        · intro ab hab
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab
          refine ⟨e.symm ab, ?_, e.apply_symm_apply ab⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply e.injective
          rw [map_mul, map_sub, map_natCast, map_zero, e.apply_symm_apply]
          exact Prod.ext hab.1 hab.2
      rw [hbij, card_zmod_quad_eq_zero_prime p m hp, ih q hq_lt hsq_q]
      have hpf : d.primeFactors = insert p q.primeFactors := by
        rw [← hpq, Nat.primeFactors_mul hp.ne_zero hsq_q.ne_zero, hp.primeFactors]
        ext x; simp
      have hp_not_q : p ∉ q.primeFactors := by
        intro hmem
        have hpq_dvd : p ∣ q := Nat.dvd_of_mem_primeFactors hmem
        have : p ∣ Nat.gcd p q := Nat.dvd_gcd dvd_rfl hpq_dvd
        rw [hcop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      rw [hpf, Finset.prod_insert hp_not_q]

theorem card_Icc_zmod_mem_approx {d : ℕ} [NeZero d] (S : Finset (ZMod d)) (M : ℕ) :
    |(((Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
      (S.card : ℝ) / (d : ℝ) * (M : ℝ)| ≤ (S.card : ℝ) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set Q := M / d
  set R := M % d
  have hM_eq : d * Q + R = M := Nat.div_add_mod M d
  have hR_lt : R < d := Nat.mod_lt M hd_pos
  have hpart : (Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod d) ∈ S) =
      ((Finset.Icc 1 (d * Q)).filter (fun n : ℕ => (n : ZMod d) ∈ S)) ∪
      ((Finset.Icc (d * Q + 1) M).filter (fun n : ℕ => (n : ZMod d) ∈ S)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hnS⟩
      by_cases hle : n ≤ d * Q
      · left; exact ⟨⟨hn1, hle⟩, hnS⟩
      · right; exact ⟨⟨by omega, hn2⟩, hnS⟩
    · rintro (⟨⟨hn1, hn2⟩, hnS⟩ | ⟨⟨hn1, hn2⟩, hnS⟩)
      · exact ⟨⟨hn1, by omega⟩, hnS⟩
      · exact ⟨⟨by omega, hn2⟩, hnS⟩
  have hdisj : Disjoint
      ((Finset.Icc 1 (d * Q)).filter (fun n : ℕ => (n : ZMod d) ∈ S))
      ((Finset.Icc (d * Q + 1) M).filter (fun n : ℕ => (n : ZMod d) ∈ S)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    omega
  have hfull : ((Finset.Icc 1 (d * Q)).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card = Q * S.card := by
    have hcard_rhs : Q * S.card = ((Finset.range Q) ×ˢ S).card := by simp
    rw [hcard_rhs]
    refine Finset.card_bij (fun n _ => ((n - 1) / d, (n : ZMod d))) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hn.2⟩
      exact Nat.div_lt_of_lt_mul (by omega)
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Prod.mk.injEq] at heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hmod : n₁ % d = n₂ % d := by
        have := congrArg ZMod.val heq.2
        simpa [ZMod.val_natCast] using this
      have hsub_mod : (n₁ - 1) % d = (n₂ - 1) % d := by
        have hm1 : (n₁ - 1) % d < d := Nat.mod_lt _ hd_pos
        have hm2 : (n₂ - 1) % d < d := Nat.mod_lt _ hd_pos
        have hr1 : n₁ % d = ((n₁ - 1) % d + 1) % d := by
          conv_lhs => rw [show n₁ = (n₁ - 1) + 1 by omega]
          rw [Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        have hr2 : n₂ % d = ((n₂ - 1) % d + 1) % d := by
          conv_lhs => rw [show n₂ = (n₂ - 1) + 1 by omega]
          rw [Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        rw [hr1, hr2] at hmod
        by_cases ha : (n₁ - 1) % d + 1 = d
        · rw [ha, Nat.mod_self] at hmod
          by_cases hb : (n₂ - 1) % d + 1 = d
          · omega
          · have hlt2 : (n₂ - 1) % d + 1 < d := by omega
            rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
        · have hlt1 : (n₁ - 1) % d + 1 < d := by omega
          rw [Nat.mod_eq_of_lt hlt1] at hmod
          by_cases hb : (n₂ - 1) % d + 1 = d
          · rw [hb, Nat.mod_self] at hmod; omega
          · have hlt2 : (n₂ - 1) % d + 1 < d := by omega
            rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
      have hd1 := Nat.div_add_mod (n₁ - 1) d
      have hd2 := Nat.div_add_mod (n₂ - 1) d
      rw [heq.1, hsub_mod] at hd1
      omega
    · intro ks hks
      rcases Finset.mem_product.mp hks with ⟨hk, hs⟩
      rw [Finset.mem_range] at hk
      set r := if ks.2.val = 0 then d else ks.2.val
      have hr1 : 1 ≤ r := by
        simp only [r]; split_ifs with h0
        · exact hd_pos
        · omega
      have hrd : r ≤ d := by
        simp only [r]; split_ifs
        · exact le_rfl
        · exact le_of_lt ks.2.val_lt
      set n := d * ks.1 + r
      have hn1 : 1 ≤ n := by omega
      have hn2 : n ≤ d * Q := by
        have h1 : ks.1 + 1 ≤ Q := hk
        have h2 : d * (ks.1 + 1) ≤ d * Q := Nat.mul_le_mul_left d h1
        have h3 : d * ks.1 + r ≤ d * (ks.1 + 1) := by nlinarith
        exact le_trans h3 h2
      have hncast : (n : ZMod d) = ks.2 := by
        simp only [n, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, r]
        split_ifs with h0
        · rw [ZMod.natCast_self]
          exact ZMod.val_injective d (by simp [h0])
        · exact ZMod.natCast_zmod_val ks.2
      have hdiv : (n - 1) / d = ks.1 := by
        have hrew : n - 1 = (r - 1) + d * ks.1 := by omega
        rw [hrew, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega), zero_add]
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn2⟩, hncast ▸ hs⟩,
        Prod.ext hdiv hncast⟩
  have hrem_le : ((Finset.Icc (d * Q + 1) M).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun n : ℕ => (n : ZMod d))
      (fun n hn => (Finset.mem_filter.mp hn).2) ?_
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hdiff : ((n₁ : ℤ) - (n₂ : ℤ)) % (d : ℤ) = 0 := by
      have : (n₁ : ZMod d) - (n₂ : ZMod d) = 0 := sub_eq_zero.mpr heq
      have hcast : (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod d) = 0 := by push_cast; exact this
      have hdvd : (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
      exact Int.emod_eq_zero_of_dvd hdvd
    have hlt1 : -(d : ℤ) < (n₁ : ℤ) - (n₂ : ℤ) := by omega
    have hlt2 : (n₁ : ℤ) - (n₂ : ℤ) < (d : ℤ) := by omega
    rcases Int.dvd_of_emod_eq_zero hdiff with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, hfull]
  push_cast
  have hMR : (M : ℝ) = (d : ℝ) * (Q : ℝ) + (R : ℝ) := by exact_mod_cast hM_eq.symm
  rw [hMR]
  have hrew : (S.card : ℝ) / (d : ℝ) * ((d : ℝ) * (Q : ℝ) + (R : ℝ)) =
      (Q : ℝ) * (S.card : ℝ) + (S.card : ℝ) * ((R : ℝ) / (d : ℝ)) := by
    field_simp
  rw [hrew]
  have hRd_nn : 0 ≤ (R : ℝ) / (d : ℝ) := by positivity
  have hRd_le : (R : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hdR_pos]; exact_mod_cast hR_lt.le
  have hremR_le : (((Finset.Icc (d * Q + 1) M).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hrem_le
  have hremR_nn : (0 : ℝ) ≤ (((Finset.Icc (d * Q + 1) M).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) :=
    Nat.cast_nonneg _
  have hSR_le : (S.card : ℝ) * ((R : ℝ) / (d : ℝ)) ≤ (S.card : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hSR_nn : 0 ≤ (S.card : ℝ) * ((R : ℝ) / (d : ℝ)) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (h : q ∣ ∏ p ∈ S, p) : ∃ p ∈ S, q ∣ p := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.mp h with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · rcases ih hqs with ⟨p, hp, hqp⟩
      exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩

theorem sum_div_totient_pow4_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 4 ≤ Real.exp 30 * (N : ℝ) := by
  let α : ℕ → ℝ := fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 - 1
  have hα_nn : ∀ p : ℕ, p.Prime → 0 ≤ α p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hge1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have hpow : (1 : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 := one_le_pow₀ hge1
    simp only [α]; linarith
  have hα_le : ∀ p : ℕ, p.Prime → α p ≤ 30 / (p : ℝ) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2; simp only [α]; norm_num
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hrew : ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 - 1 =
          (4 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 4 := by
        field_simp; ring
      simp only [α, hrew]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (2 / 3 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
      have h4 : ((2 / 3 : ℝ) * (p : ℝ)) ^ 4 ≤ ((p : ℝ) - 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have h4' : (16 / 81 : ℝ) * (p : ℝ) ^ 4 ≤ ((p : ℝ) - 1) ^ 4 := by
        calc (16 / 81 : ℝ) * (p : ℝ) ^ 4 = ((2 / 3 : ℝ) * (p : ℝ)) ^ 4 := by ring
          _ ≤ ((p : ℝ) - 1) ^ 4 := h4
      have hnum : (4 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) - 1) * (p : ℝ) ≤ 4 * (p : ℝ) ^ 4 := by
        have hsub : 4 * (p : ℝ) ^ 4 - (4 * (p : ℝ) ^ 3 - 6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) - 1) * (p : ℝ) =
            (p : ℝ) * (6 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 1) := by ring
        have hpos2 : 0 ≤ 6 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 1 := by nlinarith
        nlinarith
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (p : ℝ) by linarith) 4]
  let αf : ArithmeticFunction ℝ := ArithmeticFunction.prodPrimeFactors α
  have hαf_mult : αf.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors α
  have hterm : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) / (Nat.totient m : ℝ)) ^ 4 =
        ∑ d ∈ m.divisors.filter Squarefree, αf d := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hphi_eq : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have h1 := Nat.totient_eq_mul_prod_factors m
      -- Nat.totient_eq_mul_prod_factors is in ℚ! Cast to ℝ!
      have h2 : ((Nat.totient m : ℚ) : ℝ) = (((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      simpa only [one_div] using h2
    have hprod_ne : ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hrat : (m : ℝ) / (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [hphi_eq, div_mul_eq_div_div, div_self (by positivity : (m : ℝ) ≠ 0),
        one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hrat, ← Finset.prod_pow]
    have hprod_add : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 =
        ∏ p ∈ m.primeFactors, (1 + α p) := by
      refine Finset.prod_congr rfl (fun p _ => by simp only [α]; ring)
    rw [hprod_add, Finset.prod_one_add]
    refine Finset.sum_nbij (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hSq : Squarefree (∏ p ∈ S, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro q hq hq2
        have hqP : Prime q := Nat.prime_iff.mp hq
        have hq_mem : q ∈ S := by
          have : q ∣ ∏ p ∈ S, p := dvd_trans (dvd_mul_left q q) hq2
          rcases prime_dvd_finset_prod hq this with ⟨p, hpS, hqp⟩
          have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
          rwa [(Nat.prime_dvd_prime_iff_eq hq hpP).mp hqp]
        have hprod_eq : ∏ p ∈ S, p = q * ∏ p ∈ S.erase q, p := (Finset.mul_prod_erase S id hq_mem).symm
        rw [hprod_eq] at hq2
        have hqdvd : q ∣ ∏ p ∈ S.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
        rcases prime_dvd_finset_prod hq hqdvd with ⟨p, hpE, hqp⟩
        have hpS : p ∈ S := Finset.mem_of_mem_erase hpE
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
        have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpP).mp hqp
        exact (Finset.ne_of_mem_erase hpE) this.symm
      have hdvd : (∏ p ∈ S, p) ∣ m := by
        have h1 : (∏ p ∈ S, p) ∣ (∏ p ∈ m.primeFactors, p) :=
          Finset.prod_dvd_prod_of_subset S m.primeFactors id hS
        exact dvd_trans h1 (Nat.prod_primeFactors_dvd m)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hm0⟩, hSq⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
      have hpf_eq : ∀ S : Finset ℕ, S ⊆ m.primeFactors → (∏ p ∈ S, p).primeFactors = S := by
        intro S hS
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hqdvd, _⟩
          rcases prime_dvd_finset_prod hq hqdvd with ⟨p, hpS, hqp⟩
          have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
          rwa [(Nat.prime_dvd_prime_iff_eq hq hpP).mp hqp]
        · intro hqS
          have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hS hqS)
          refine ⟨hqP, Finset.dvd_prod_of_mem id hqS, ?_⟩
          exact (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (hS hp)).pos)).ne'
      rw [← hpf_eq S₁ hS₁, ← hpf_eq S₂ hS₂, heq]
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      have hsub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hd.1.1 hm0
      exact ⟨d.primeFactors, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub),
        Nat.prod_primeFactors_of_squarefree hd.2⟩
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hprod_ne : ∏ p ∈ S, p ≠ 0 :=
        (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (hS hp)).pos)).ne'
      have hpf : (∏ p ∈ S, p).primeFactors = S := by
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hqdvd, _⟩
          rcases prime_dvd_finset_prod hq hqdvd with ⟨p, hpS, hqp⟩
          have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
          rwa [(Nat.prime_dvd_prime_iff_eq hq hpP).mp hqp]
        · intro hqS
          exact ⟨Nat.prime_of_mem_primeFactors (hS hqS), Finset.dvd_prod_of_mem id hqS, hprod_ne⟩
      simp only [αf, ArithmeticFunction.prodPrimeFactors_apply hprod_ne, hpf]
  -- Swap sum over m and squarefree d <= N
  calc ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 4
      = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
          if d ∣ m then αf d else 0 := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        rw [hterm m hm1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hsq⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), le_trans (Nat.le_of_dvd (by omega) hdvd) hmN⟩, hsq⟩, hdvd⟩
        · rintro ⟨⟨⟨_, _⟩, hsq⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, hsq⟩
    _ = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
          αf d * (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, αf d * ((N : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        have hαd_nn : 0 ≤ αf d := by
          simp only [αf, ArithmeticFunction.prodPrimeFactors_apply (by omega : d ≠ 0)]
          exact Finset.prod_nonneg (fun p hp => hα_nn p (Nat.prime_of_mem_primeFactors hp))
        have hcard : ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card ≤ N / d := by
          have hsub : (Finset.Icc 1 N).filter (fun m => d ∣ m) ⊆
              (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hm ⊢
            rcases hm.2 with ⟨k, rfl⟩
            have hk1 : 1 ≤ k := by
              by_contra h0; push Not at h0
              have hk0 : k = 0 := by omega
              rw [hk0, mul_zero] at hm; omega
            exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd.1.1).mpr (by linarith)⟩, rfl⟩
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
        have hcardR : (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          have h1 : (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hcard
          have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd.1.1 : (0 : ℝ) < (d : ℝ))]
            exact_mod_cast Nat.div_mul_le_self N d
          exact le_trans h1 h2
        exact mul_le_mul_of_nonneg_left hcardR hαd_nn
    _ = (N : ℝ) * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, αf d / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => by ring)
    _ ≤ (N : ℝ) * ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 + α p / (p : ℝ)) := by
        gcongr
        rw [Finset.prod_one_add]
        -- Map squarefree d ∈ Icc 1 N to d.primeFactors ∈ powerset ((Icc 1 N).filter Nat.Prime)
        let P := (Finset.Icc 1 N).filter Nat.Prime
        have hmap : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
            d.primeFactors ∈ P.powerset ∧
            αf d / (d : ℝ) = ∏ p ∈ d.primeFactors, (α p / (p : ℝ)) := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          have hsub : d.primeFactors ⊆ P := by
            intro p hp
            have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, le_trans (Nat.le_of_dvd hd.1.1 hpd) hd.1.2⟩, hpP⟩
          refine ⟨Finset.mem_powerset.mpr hsub, ?_⟩
          have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
            rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd.2).symm
          simp only [αf, ArithmeticFunction.prodPrimeFactors_apply (by omega : d ≠ 0)]
          rw [hd_prod, Finset.prod_div_distrib]
        have hinj : Set.InjOn Nat.primeFactors ((Finset.Icc 1 N).filter Squarefree) := by
          intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
          rw [← Nat.prod_primeFactors_of_squarefree hd₁.2, ← Nat.prod_primeFactors_of_squarefree hd₂.2, heq]
        calc ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, αf d / (d : ℝ)
            = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, (α p / (p : ℝ)) :=
              Finset.sum_congr rfl (fun d hd => (hmap d hd).2)
          _ = ∑ S ∈ ((Finset.Icc 1 N).filter Squarefree).image Nat.primeFactors,
                ∏ p ∈ S, (α p / (p : ℝ)) := by
              rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
          _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (α p / (p : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S hS _ => ?_)
              · intro S hS
                rcases Finset.mem_image.mp hS with ⟨d, hd, rfl⟩
                exact (hmap d hd).1
              · rw [Finset.mem_powerset] at hS
                exact Finset.prod_nonneg (fun p hp => div_nonneg (hα_nn p (Finset.mem_filter.mp (hS hp)).2) (Nat.cast_nonneg p))
    _ ≤ (N : ℝ) * Real.exp 30 := by
        gcongr
        calc ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 + α p / (p : ℝ))
            ≤ ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.exp (α p / (p : ℝ)) := by
              have hprod_le : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
                  ∏ p ∈ T, (1 + α p / (p : ℝ)) ≤ ∏ p ∈ T, Real.exp (α p / (p : ℝ)) := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  have haP := hT a (Finset.mem_insert_self a s)
                  have ha_nn : 0 ≤ 1 + α a / (a : ℝ) := by
                    have := hα_nn a haP; positivity
                  have hs_nn : 0 ≤ ∏ p ∈ s, (1 + α p / (p : ℝ)) :=
                    Finset.prod_nonneg (fun p hp => by
                      have := hα_nn p (hT p (Finset.mem_insert_of_mem hp)); positivity)
                  exact mul_le_mul (by linarith [Real.add_one_le_exp (α a / (a : ℝ))])
                    (ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))) hs_nn (Real.exp_pos _).le
              exact hprod_le _ (fun p hp => (Finset.mem_filter.mp hp).2)
          _ = Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, α p / (p : ℝ)) :=
              (Real.exp_sum _ _).symm
          _ ≤ Real.exp 30 := by
              apply Real.exp_le_exp.mpr
              calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, α p / (p : ℝ)
                  ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 30 / ((p : ℝ) ^ 2) := by
                    refine Finset.sum_le_sum (fun p hp => ?_)
                    have hpP := (Finset.mem_filter.mp hp).2
                    have hle := hα_le p hpP
                    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
                    calc α p / (p : ℝ) ≤ (30 / (p : ℝ)) / (p : ℝ) :=
                          div_le_div_of_nonneg_right hle hp_pos.le
                      _ = 30 / (p : ℝ) ^ 2 := by ring
                _ ≤ ∑ n ∈ Finset.Icc 2 N, 30 / ((n : ℝ) ^ 2) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                    intro p hp
                    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
                    exact ⟨hp.2.two_le, hp.1.2⟩
                _ ≤ ∑ n ∈ Finset.Icc 2 N, 30 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
                    refine Finset.sum_le_sum (fun n hn => ?_)
                    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
                    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
                    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                      have : (n - 1) + 1 = n := by omega
                      have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
                      linarith
                    rw [hnm1]
                    have htel : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
                      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
                      field_simp; ring
                    rw [htel, mul_one_div, div_le_div_iff₀ (by positivity) (by
                      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
                      positivity)]
                    nlinarith
                _ = 30 * ∑ n ∈ Finset.Icc 2 N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
                    (Finset.mul_sum _ _ _).symm
                _ ≤ 30 * 1 := by
                    gcongr
                    by_cases hN2 : N < 2
                    · rw [Finset.Icc_eq_empty (by omega)]; simp
                    · push Not at hN2
                      have hexact : ∀ K : ℕ, 2 ≤ K →
                          ∑ n ∈ Finset.Icc 2 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (K : ℝ) := by
                        intro K hK
                        induction K, hK using Nat.le_induction with
                        | base => simp
                        | succ j hj ih =>
                          rw [Finset.sum_Icc_succ_top (by omega), ih]
                          have : j + 1 - 1 = j := by omega
                          rw [this]; ring
                      rw [hexact N hN2]
                      linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
                _ = 30 := mul_one _
    _ = Real.exp 30 * (N : ℝ) := mul_comm _ _

-- ============================================================================
-- Part C: Goldbach Upper Bound & Prime L^4 Restriction (Eq. 3.15 & Lemma 3.7)
-- ============================================================================

/-- Number of prime pairs (p1, p2) with p1, p2 <= X and p1 + p2 = m. -/
noncomputable def goldbachCount (X m : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p < m ∧ (m - p).Prime)).card

theorem goldbachCount_odd_le_two (X m : ℕ) (hodd : ¬ 2 ∣ m) :
    goldbachCount X m ≤ 2 := by
  unfold goldbachCount
  have hsub : (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p < m ∧ (m - p).Prime) ⊆ {2, m - 2} := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp.2 with ⟨hp1, hlt, hp2⟩
    by_cases h2p : p = 2
    · left; exact h2p
    · right
      have hp_odd : p % 2 = 1 := by
        rcases hp1.eq_two_or_odd with h | h
        · exact absurd h h2p
        · exact h
      have hq_even : (m - p) % 2 = 0 := by omega
      have h2q : 2 ∣ (m - p) := Nat.dvd_of_mod_eq_zero hq_even
      have hq2 : m - p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp2).mp h2q).symm
      omega
  exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

theorem prod_primes_squarefree (D : ℕ) :
    Squarefree (∏ p ∈ (Finset.Icc 1 D).filter Nat.Prime, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  set S := (Finset.Icc 1 D).filter Nat.Prime
  have hq_mem : q ∈ S := by
    have : q ∣ ∏ p ∈ S, p := dvd_trans (dvd_mul_left q q) hq2
    rcases prime_dvd_finset_prod hq this with ⟨p, hpS, hqp⟩
    have hpP : p.Prime := (Finset.mem_filter.mp hpS).2
    rwa [(Nat.prime_dvd_prime_iff_eq hq hpP).mp hqp]
  have hprod_eq : ∏ p ∈ S, p = q * ∏ p ∈ S.erase q, p := (Finset.mul_prod_erase S id hq_mem).symm
  rw [hprod_eq] at hq2
  have hqdvd : q ∣ ∏ p ∈ S.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
  rcases prime_dvd_finset_prod hq hqdvd with ⟨p, hpE, hqp⟩
  have hpP : p.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hpE)).2
  exact (Finset.ne_of_mem_erase hpE) ((Nat.prime_dvd_prime_iff_eq hq hpP).mp hqp).symm

/-- For every 1 <= n <= K and m >= 1, n factors uniquely as u * a with u.primeFactors ⊆ m.primeFactors and Coprime a m. -/
theorem smooth_coprime_decomp (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ u a : ℕ, 1 ≤ u ∧ 1 ≤ a ∧ n = u * a ∧ u.primeFactors ⊆ m.primeFactors ∧ Nat.Coprime a m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hcop : Nat.Coprime n m
    · exact ⟨1, n, le_rfl, hn, (one_mul n).symm, by simp, hcop⟩
    · have hg_gt1 : 1 < Nat.gcd n m := by
        have hpos : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left m hn
        have hne1 : Nat.gcd n m ≠ 1 := hcop
        omega
      set p := (Nat.gcd n m).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ Nat.gcd n m := Nat.minFac_dvd _
      have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left n m)
      have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_right n m)
      have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
      have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
      rcases ih (n / p) hlt hge1 with ⟨u, a, hu1, ha1, heq, hsub, hcop_a⟩
      refine ⟨p * u, a, Nat.mul_pos hp.pos hu1, ha1, ?_, ?_, hcop_a⟩
      · calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
          _ = p * (u * a) := by rw [heq]
          _ = (p * u) * a := (mul_assoc p u a).symm
      · rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        intro q hq
        rw [Finset.mem_union, Finset.mem_singleton] at hq
        rcases hq with rfl | hqu
        · exact Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
        · exact hsub hqu

/-- Harmonic sum of smooth numbers with primeFactors ⊆ P is bounded by ∏_{p ∈ P} (1 - 1/p)⁻¹. -/
theorem sum_inv_smooth_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (K : ℕ) :
    ∑ u ∈ (Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ P), (1 : ℝ) / (u : ℝ) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  -- Expand ∏_{p ∈ P} ∑_{e ∈ range (K + 1)} (1 / p^e) via Fintype.prod_sum
  have hgeom : ∀ p ∈ P, ∑ e ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ e ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hpP := hP p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have hsum : ∑ e ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ e =
        ∑ e ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ e := by
      refine Finset.sum_congr rfl (fun e _ => by rw [one_div, inv_pow])
    rw [hsum, geom_sum_eq hinv_lt.ne]
    have hrew : ((p : ℝ)⁻¹ ^ (K + 1) - 1) / ((p : ℝ)⁻¹ - 1) = (1 - (p : ℝ)⁻¹ ^ (K + 1)) / (1 - (p : ℝ)⁻¹) := by
      rw [show (p : ℝ)⁻¹ ^ (K + 1) - 1 = -(1 - (p : ℝ)⁻¹ ^ (K + 1)) by ring,
          show (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) by ring, neg_div_neg_eq]
    have h1 : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 / (1 - (p : ℝ)⁻¹) := by
      rw [one_div (p : ℝ), inv_eq_one_div]
    rw [hrew, h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity) (K + 1)])
      hden.le
  have hprod_le : ∏ p ∈ P, (∑ e ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ e) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        ∏ p ∈ T, (∑ e ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ e) ≤
        ∏ p ∈ T, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haP := hT a (Finset.mem_insert_self a s)
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haP.two_le
        have hinv_lt : (a : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hden : 0 < 1 - (a : ℝ)⁻¹ := by linarith
        have ha_inv_pos : 0 < (1 - (1 : ℝ) / (a : ℝ))⁻¹ := by
          rw [one_div, inv_pos]; exact hden
        have hstep : ∑ e ∈ Finset.range (K + 1), (1 : ℝ) / (a : ℝ) ^ e ≤ (1 - (1 : ℝ) / (a : ℝ))⁻¹ := by
          have hsum : ∑ e ∈ Finset.range (K + 1), (1 : ℝ) / (a : ℝ) ^ e =
              ∑ e ∈ Finset.range (K + 1), ((a : ℝ)⁻¹) ^ e := by
            refine Finset.sum_congr rfl (fun e _ => by rw [one_div, inv_pow])
          rw [hsum, geom_sum_eq hinv_lt.ne]
          have hrew : ((a : ℝ)⁻¹ ^ (K + 1) - 1) / ((a : ℝ)⁻¹ - 1) =
              (1 - (a : ℝ)⁻¹ ^ (K + 1)) / (1 - (a : ℝ)⁻¹) := by
            rw [show (a : ℝ)⁻¹ ^ (K + 1) - 1 = -(1 - (a : ℝ)⁻¹ ^ (K + 1)) by ring,
                show (a : ℝ)⁻¹ - 1 = -(1 - (a : ℝ)⁻¹) by ring, neg_div_neg_eq]
          have h1 : (1 - (1 : ℝ) / (a : ℝ))⁻¹ = 1 / (1 - (a : ℝ)⁻¹) := by
            rw [one_div (a : ℝ), inv_eq_one_div]
          rw [hrew, h1]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (show (0 : ℝ) ≤ (a : ℝ)⁻¹ by positivity) (K + 1)]) hden.le
        exact mul_le_mul hstep (ih (fun p hp => hT p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg (fun p _ => Finset.sum_nonneg (fun _ _ => by positivity))) ha_inv_pos.le
    exact haux P hP
  refine le_trans ?_ hprod_le
  -- Expand RHS as sum over f : P → Fin (K + 1) using Finset.prod_sum
  have hexp : ∏ p ∈ P, (∑ e ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ e) =
      ∑ f ∈ P.pi (fun _ => Finset.range (K + 1)),
        ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (f p.1 p.2)) := by
    exact Finset.prod_sum P (fun _ => Finset.range (K + 1)) (fun p e => (1 : ℝ) / (p : ℝ) ^ e)
  rw [hexp]
  -- Map each u ∈ smooth to f_u(p, _) = u.factorization p
  let φ : ℕ → ∀ p ∈ P, ℕ := fun u p _ => u.factorization p
  have hmem : ∀ u ∈ (Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ P),
      φ u ∈ P.pi (fun _ => Finset.range (K + 1)) ∧
      (1 : ℝ) / (u : ℝ) = ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (φ u p.1 p.2)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    have hu0 : u ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      have hpP := hP p hp
      have hpow_le : p ^ (u.factorization p) ≤ u := Nat.ordProj_le p hu0
      have h2_le : u.factorization p < 2 ^ (u.factorization p) := Nat.lt_two_pow_self
      have hpow2 : 2 ^ (u.factorization p) ≤ p ^ (u.factorization p) := Nat.pow_le_pow_left hpP.two_le _
      simp only [φ]; omega
    · have hu_fac : u = ∏ p ∈ P, p ^ (u.factorization p) := by
        have h1 : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = u := by
          have := Nat.prod_factorization_pow_eq_self hu0
          simpa only [Finsupp.prod, Nat.support_factorization] using this
        have h2 : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = ∏ p ∈ P, p ^ (u.factorization p) := by
          refine Finset.prod_subset hu.2 (fun p _ hp_not => ?_)
          have h0 : u.factorization p = 0 := by
            by_contra hne
            have : p ∈ u.factorization.support := Finsupp.mem_support_iff.mpr hne
            rw [Nat.support_factorization] at this
            exact hp_not this
          rw [h0, pow_zero]
        exact h1.symm.trans h2
      have huR : (u : ℝ) = ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (u.factorization p.1)) := by
        have h2 : (u : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (u.factorization p)) := by
          conv_lhs => rw [hu_fac]
          push_cast; rfl
        rw [h2]
        exact (Finset.prod_attach P (fun p => (p : ℝ) ^ (u.factorization p))).symm
      rw [huR, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p _ => by simp only [φ, one_div])
  have hinj : Set.InjOn φ ((Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ P)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu₁ hu₂
    have hfac : ∀ u, 1 ≤ u → u.primeFactors ⊆ P → u = ∏ p ∈ P, p ^ (u.factorization p) := by
      intro u hu1 hsub
      have hu0 : u ≠ 0 := by omega
      have h1 : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = u := by
        have := Nat.prod_factorization_pow_eq_self hu0
        simpa only [Finsupp.prod, Nat.support_factorization] using this
      have h2 : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = ∏ p ∈ P, p ^ (u.factorization p) := by
        refine Finset.prod_subset hsub (fun p _ hp_not => ?_)
        have h0 : u.factorization p = 0 := by
          by_contra hne
          have : p ∈ u.factorization.support := Finsupp.mem_support_iff.mpr hne
          rw [Nat.support_factorization] at this
          exact hp_not this
        rw [h0, pow_zero]
      exact h1.symm.trans h2
    rw [hfac u₁ hu₁.1.1 hu₁.2, hfac u₂ hu₂.1.1 hu₂.2]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hval : φ u₁ p hp = φ u₂ p hp := by rw [heq]
    simp only [φ] at hval
    rw [hval]
  calc ∑ u ∈ (Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ P), (1 : ℝ) / (u : ℝ)
      = ∑ u ∈ (Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ P),
          ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (φ u p.1 p.2)) :=
        Finset.sum_congr rfl (fun u hu => (hmem u hu).2)
    _ = ∑ f ∈ ((Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ P)).image φ,
          ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (f p.1 p.2)) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (K + 1)),
          ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (f p.1 p.2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨u, hu, rfl⟩
        exact (hmem u hu).1

/-- Sum of 1/(a*b) over 1 <= a, b <= K with radical(a*b) = l (squarefree) is bounded by prod_{p | l} (2p-1)/(p-1)^2. -/
theorem sum_inv_pairs_radical_le (l K : ℕ) (hl : Squarefree l) :
    ∑ ab ∈ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter
      (fun ab => (ab.1 * ab.2).primeFactors = l.primeFactors),
      (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤
      ∏ p ∈ l.primeFactors, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
  let S_exp := ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter (fun ij => 1 ≤ ij.1 + ij.2)
  have hsingle : ∀ p ∈ l.primeFactors,
      ∑ ij ∈ S_exp, (1 : ℝ) / ((p : ℝ) ^ (ij.1 + ij.2)) ≤
        (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    have h0mem : (0, 0) ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)) := by simp
    have hfull : ∑ ij ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)),
        (1 : ℝ) / ((p : ℝ) ^ (ij.1 + ij.2)) =
        1 + ∑ ij ∈ S_exp, (1 : ℝ) / ((p : ℝ) ^ (ij.1 + ij.2)) := by
      have hsplit : (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)) = insert (0, 0) S_exp := by
        ext ⟨i, j⟩
        simp only [S_exp, Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
        omega
      have hnot : (0, 0) ∉ S_exp := by simp [S_exp]
      rw [hsplit, Finset.sum_insert hnot]
      simp
    have hprod : ∑ ij ∈ (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1)),
        (1 : ℝ) / ((p : ℝ) ^ (ij.1 + ij.2)) =
        (∑ i ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [pow_add]; ring))
    have hgeom : ∑ i ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ i ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hsum : ∑ i ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ i =
          ∑ i ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ i := by
        refine Finset.sum_congr rfl (fun e _ => by rw [one_div, inv_pow])
      rw [hsum, geom_sum_eq hinv_lt.ne]
      have hrew : ((p : ℝ)⁻¹ ^ (K + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
          (1 - (p : ℝ)⁻¹ ^ (K + 1)) / (1 - (p : ℝ)⁻¹) := by
        rw [show (p : ℝ)⁻¹ ^ (K + 1) - 1 = -(1 - (p : ℝ)⁻¹ ^ (K + 1)) by ring,
            show (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) by ring, neg_div_neg_eq]
      rw [hrew]
      have hden : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        linarith
      calc (1 - (p : ℝ)⁻¹ ^ (K + 1)) / (1 - (p : ℝ)⁻¹)
          ≤ 1 / (1 - (p : ℝ)⁻¹) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg (show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity) (K + 1)]) hden.le
        _ = (p : ℝ) / ((p : ℝ) - 1) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp
    have hsq : (∑ i ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ i) ^ 2 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
      have hnn : 0 ≤ ∑ i ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ i := Finset.sum_nonneg (fun _ _ => by positivity)
      exact pow_le_pow_left₀ hnn hgeom 2
    have hsub : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hprod_le : ∏ p ∈ l.primeFactors, (∑ ij ∈ S_exp, (1 : ℝ) / ((p : ℝ) ^ (ij.1 + ij.2))) ≤
      ∏ p ∈ l.primeFactors, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ l.primeFactors) →
        ∏ p ∈ T, (∑ ij ∈ S_exp, (1 : ℝ) / ((p : ℝ) ^ (ij.1 + ij.2))) ≤
        ∏ p ∈ T, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haM := hT a (Finset.mem_insert_self a s)
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors haM).two_le
        have hstep := hsingle a haM
        have hrhs_nn : 0 ≤ (2 * (a : ℝ) - 1) / ((a : ℝ) - 1) ^ 2 :=
          div_nonneg (by linarith) (sq_nonneg _)
        exact mul_le_mul hstep (ih (fun p hp => hT p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) hrhs_nn
    exact haux l.primeFactors (fun _ h => h)
  refine le_trans ?_ hprod_le
  rw [Finset.prod_sum l.primeFactors (fun _ => S_exp) (fun p ij => (1 : ℝ) / ((p : ℝ) ^ (ij.1 + ij.2)))]
  let P := l.primeFactors
  let φ : ℕ × ℕ → ∀ p ∈ P, ℕ × ℕ := fun ab p _ => (ab.1.factorization p, ab.2.factorization p)
  set Dom := ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun ab => (ab.1 * ab.2).primeFactors = P)
  have hmem : ∀ ab ∈ Dom,
      φ ab ∈ P.pi (fun _ => S_exp) ∧
      (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
        ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((φ ab p.1 p.2).1 + (φ ab p.1 p.2).2)) := by
    intro ab hab
    simp only [Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    have ha0 : ab.1 ≠ 0 := by omega
    have hb0 : ab.2 ≠ 0 := by omega
    have hab0 : ab.1 * ab.2 ≠ 0 := mul_ne_zero ha0 hb0
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_pi]
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      simp only [S_exp, Finset.mem_filter, Finset.mem_product, Finset.mem_range, φ]
      have h1 : ab.1.factorization p < K + 1 := by
        have hpow_le : p ^ (ab.1.factorization p) ≤ ab.1 := Nat.ordProj_le p ha0
        have h2_le : ab.1.factorization p < 2 ^ (ab.1.factorization p) := Nat.lt_two_pow_self
        have hpow2 : 2 ^ (ab.1.factorization p) ≤ p ^ (ab.1.factorization p) := Nat.pow_le_pow_left hpP.two_le _
        omega
      have h2 : ab.2.factorization p < K + 1 := by
        have hpow_le : p ^ (ab.2.factorization p) ≤ ab.2 := Nat.ordProj_le p hb0
        have h2_le : ab.2.factorization p < 2 ^ (ab.2.factorization p) := Nat.lt_two_pow_self
        have hpow2 : 2 ^ (ab.2.factorization p) ≤ p ^ (ab.2.factorization p) := Nat.pow_le_pow_left hpP.two_le _
        omega
      have h3 : 1 ≤ ab.1.factorization p + ab.2.factorization p := by
        have hp_in : p ∈ (ab.1 * ab.2).primeFactors := hab.2.symm ▸ hp
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_mul ha0 hb0,
          Finsupp.add_apply] at hp_in
        omega
      exact ⟨⟨h1, h2⟩, h3⟩
    · have hab_fac : ab.1 * ab.2 = ∏ p ∈ P, p ^ (ab.1.factorization p + ab.2.factorization p) := by
        have h1 : ∏ p ∈ (ab.1 * ab.2).primeFactors, p ^ ((ab.1 * ab.2).factorization p) = ab.1 * ab.2 := by
          have := Nat.prod_factorization_pow_eq_self hab0
          simpa only [Finsupp.prod, Nat.support_factorization] using this
        rw [hab.2] at h1
        rw [← h1]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
      have habR : ((ab.1 : ℝ) * (ab.2 : ℝ)) =
          ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (ab.1.factorization p.1 + ab.2.factorization p.1)) := by
        have h2 : ((ab.1 * ab.2 : ℕ) : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (ab.1.factorization p + ab.2.factorization p)) := by
          conv_lhs => rw [hab_fac]
          push_cast; rfl
        rw [Nat.cast_mul] at h2
        rw [h2]
        exact (Finset.prod_attach P (fun p => (p : ℝ) ^ (ab.1.factorization p + ab.2.factorization p))).symm
      rw [habR, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p _ => by simp only [φ, one_div])
  have hinj : Set.InjOn φ Dom := by
    intro ab₁ hab₁ ab₂ hab₂ heq
    simp only [Finset.mem_coe, Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab₁ hab₂
    have hsub1a : ab₁.1.primeFactors ⊆ P := hab₁.2 ▸ Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero (by omega) (by omega))
    have hsub1b : ab₁.2.primeFactors ⊆ P := hab₁.2 ▸ Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero (by omega) (by omega))
    have hsub2a : ab₂.1.primeFactors ⊆ P := hab₂.2 ▸ Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero (by omega) (by omega))
    have hsub2b : ab₂.2.primeFactors ⊆ P := hab₂.2 ▸ Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero (by omega) (by omega))
    have hfac : ∀ u, 1 ≤ u → u.primeFactors ⊆ P → u = ∏ p ∈ P, p ^ (u.factorization p) := by
      intro u hu1 hsub
      have hu0 : u ≠ 0 := by omega
      have h1 : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = u := by
        have := Nat.prod_factorization_pow_eq_self hu0
        simpa only [Finsupp.prod, Nat.support_factorization] using this
      have h2 : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = ∏ p ∈ P, p ^ (u.factorization p) := by
        refine Finset.prod_subset hsub (fun p _ hp_not => ?_)
        have h0 : u.factorization p = 0 := by
          by_contra hne
          have : p ∈ u.factorization.support := Finsupp.mem_support_iff.mpr hne
          rw [Nat.support_factorization] at this
          exact hp_not this
        rw [h0, pow_zero]
      exact h1.symm.trans h2
    have ha_eq : ab₁.1 = ab₂.1 := by
      rw [hfac ab₁.1 hab₁.1.1.1 hsub1a, hfac ab₂.1 hab₂.1.1.1 hsub2a]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hval : (φ ab₁ p hp).1 = (φ ab₂ p hp).1 := by rw [heq]
      simp only [φ] at hval; rw [hval]
    have hb_eq : ab₁.2 = ab₂.2 := by
      rw [hfac ab₁.2 hab₁.1.2.1 hsub1b, hfac ab₂.2 hab₂.1.2.1 hsub2b]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hval : (φ ab₁ p hp).2 = (φ ab₂ p hp).2 := by rw [heq]
      simp only [φ] at hval; rw [hval]
    exact Prod.ext ha_eq hb_eq
  calc ∑ ab ∈ Dom, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))
      = ∑ ab ∈ Dom, ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((φ ab p.1 p.2).1 + (φ ab p.1 p.2).2)) :=
        Finset.sum_congr rfl (fun ab hab => (hmem ab hab).2)
    _ = ∑ f ∈ Dom.image φ, ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((f p.1 p.2).1 + (f p.1 p.2).2)) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    _ ≤ ∑ f ∈ P.pi (fun _ => S_exp),
          ∏ p ∈ P.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((f p.1 p.2).1 + (f p.1 p.2).2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨ab, hab, rfl⟩
        exact (hmem ab hab).1

theorem prod_goldbach_ratio_le (l m : ℕ) (heven : 2 ∣ m) (hcop : Nat.Coprime l m) :
    ∏ p ∈ l.primeFactors, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) ≤
      ∏ p ∈ l.primeFactors, ((2 : ℝ) / ((p : ℝ) - 2)) := by
  have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ l.primeFactors) →
      ∏ p ∈ S, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) ≤
      ∏ p ∈ S, ((2 : ℝ) / ((p : ℝ) - 2)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have haM := hS a (Finset.mem_insert_self a s)
      have haP : a.Prime := Nat.prime_of_mem_primeFactors haM
      have ha_not_m : ¬ a ∣ m := by
        intro ham
        have : a ∣ Nat.gcd l m := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors haM) ham
        rw [hcop.gcd_eq_one] at this
        exact haP.not_dvd_one this
      have ha3 : 3 ≤ a := by
        rcases haP.eq_two_or_odd with rfl | _
        · exact absurd heven ha_not_m
        · have := haP.two_le; omega
      have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      have hpt : (2 * (a : ℝ) - 1) / ((a : ℝ) - 1) ^ 2 ≤ 2 / ((a : ℝ) - 2) := by
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      have hs_nn : 0 ≤ ∏ p ∈ s, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) :=
        Finset.prod_nonneg (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (hS p (Finset.mem_insert_of_mem hp))).two_le
          exact div_nonneg (by linarith) (sq_nonneg _))
      exact mul_le_mul hpt (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))) hs_nn
        (div_nonneg (by norm_num) (by linarith))
  exact haux l.primeFactors (fun _ h => h)

theorem coprime_harmonic_lower (K m : ℕ) (hK1 : 1 ≤ K) (hm1 : 1 ≤ m) :
    Real.log ((K : ℝ) + 1) * ((Nat.totient m : ℝ) / (m : ℝ)) ≤
      ∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ) := by
  have hharm_le : Real.log ((K : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) := by
    induction K, hK1 using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 : ℝ) + 1 by norm_num)
      linarith
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hlog : Real.log (((k + 1 : ℕ) : ℝ) + 1) =
          Real.log ((k : ℝ) + 1) + Real.log ((((k : ℝ) + 1) + 1) / ((k : ℝ) + 1)) := by
        push_cast
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      have hstep : Real.log ((((k : ℝ) + 1) + 1) / ((k : ℝ) + 1)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) by positivity)
        have h2 : (((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith
  have hprod_ge : ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) ≤
      (∑ u ∈ (Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ m.primeFactors), (1 : ℝ) / (u : ℝ)) *
      (∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    set Sm := (Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ m.primeFactors)
    set Cp := (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m)
    let g : ℕ → ℕ × ℕ := fun n =>
      if hn : 1 ≤ n then
        let h := smooth_coprime_decomp n m hn hm1
        (h.choose, h.choose_spec.choose)
      else (1, 1)
    have hg_spec : ∀ n ∈ Finset.Icc 1 K, g n ∈ Sm ×ˢ Cp ∧ n = (g n).1 * (g n).2 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
      simp only [g, dif_pos hn1]
      set h := smooth_coprime_decomp n m hn1 hm1
      obtain ⟨hu1, ha1, heq, hsub, hcop⟩ := h.choose_spec.choose_spec
      have huK : h.choose ≤ K := le_trans (Nat.le_of_dvd hn1 ⟨h.choose_spec.choose, heq⟩) hnK
      have haK : h.choose_spec.choose ≤ K :=
        le_trans (Nat.le_of_dvd hn1 ⟨h.choose, by rw [mul_comm]; exact heq⟩) hnK
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huK⟩, hsub⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haK⟩, hcop⟩⟩, heq⟩
    have hinj : Set.InjOn g (Finset.Icc 1 K) := by
      intro n₁ hn₁ n₂ hn₂ heq
      rw [(hg_spec n₁ hn₁).2, (hg_spec n₂ hn₂).2, heq]
    calc ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / ((g n).1 : ℝ) * ((1 : ℝ) / ((g n).2 : ℝ)) := by
          refine Finset.sum_congr rfl (fun n hn => ?_)
          have heq := (hg_spec n hn).2
          conv_lhs => rw [heq]
          push_cast; ring
      _ = ∑ ua ∈ (Finset.Icc 1 K).image g, (1 : ℝ) / (ua.1 : ℝ) * ((1 : ℝ) / (ua.2 : ℝ)) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ ua ∈ Sm ×ˢ Cp, (1 : ℝ) / (ua.1 : ℝ) * ((1 : ℝ) / (ua.2 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro ua hua
          rcases Finset.mem_image.mp hua with ⟨n, hn, rfl⟩
          exact (hg_spec n hn).1
  have hsm_le : ∑ u ∈ (Finset.Icc 1 K).filter (fun u => u.primeFactors ⊆ m.primeFactors), (1 : ℝ) / (u : ℝ) ≤
      (m : ℝ) / (Nat.totient m : ℝ) := by
    have h1 := sum_inv_smooth_le m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) K
    have hphi_eq : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hq := Nat.totient_eq_mul_prod_factors m
      have h2 : ((Nat.totient m : ℚ) : ℝ) = (((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
        exact_mod_cast hq
      push_cast at h2; simpa only [one_div] using h2
    have hrat : (m : ℝ) / (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      rw [hphi_eq, div_mul_eq_div_div, div_self (by positivity : (m : ℝ) ≠ 0),
        one_div, Finset.prod_inv_distrib]
    exact hrat ▸ h1
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcop_nn : 0 ≤ ∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hmul : Real.log ((K : ℝ) + 1) ≤ ((m : ℝ) / (Nat.totient m : ℝ)) *
      ∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ) :=
    le_trans hharm_le (le_trans hprod_ge (mul_le_mul_of_nonneg_right hsm_le hcop_nn))
  calc Real.log ((K : ℝ) + 1) * ((Nat.totient m : ℝ) / (m : ℝ))
      ≤ (((m : ℝ) / (Nat.totient m : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ)) *
          ((Nat.totient m : ℝ) / (m : ℝ)) := by gcongr
    _ = ∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ) := by
        field_simp

set_option maxHeartbeats 800000 in
/-- Goldbach upper bound for even m >= 2 and X >= 10000 via Selberg sieve. -/
theorem goldbach_even_bound (X m : ℕ) (hX : 10000 ≤ X) (hm2 : 2 ≤ m) (heven : 2 ∣ m) :
    (goldbachCount X m : ℝ) ≤
      2000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
  set D := Nat.sqrt (Nat.sqrt (Nat.sqrt X))
  have hD_ge3 : 3 ≤ D := by
    have h1 : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    have h2 : 10 ≤ Nat.sqrt (Nat.sqrt X) := Nat.le_sqrt.mpr (by nlinarith)
    exact Nat.le_sqrt.mpr (by nlinarith)
  have hD8_le : D ^ 8 ≤ X := by
    have h1 : D ^ 2 ≤ Nat.sqrt (Nat.sqrt X) := by
      rw [sq]; exact Nat.sqrt_le _
    have h2 : D ^ 4 ≤ Nat.sqrt X := by
      have : (D ^ 2) ^ 2 ≤ (Nat.sqrt (Nat.sqrt X)) ^ 2 := Nat.pow_le_pow_left h1 2
      have hsq : (Nat.sqrt (Nat.sqrt X)) ^ 2 ≤ Nat.sqrt X := by rw [sq]; exact Nat.sqrt_le _
      linarith [show (D ^ 2) ^ 2 = D ^ 4 by ring]
    have h3 : (D ^ 4) ^ 2 ≤ (Nat.sqrt X) ^ 2 := Nat.pow_le_pow_left h2 2
    have hsq : (Nat.sqrt X) ^ 2 ≤ X := by rw [sq]; exact Nat.sqrt_le _
    linarith [show (D ^ 4) ^ 2 = D ^ 8 by ring]
  have hX_le_D8 : X ≤ (2 * D) ^ 8 := by
    have h1 : Nat.sqrt (Nat.sqrt X) < (D + 1) ^ 2 := by
      rw [sq]; exact Nat.lt_succ_sqrt _
    have h2 : Nat.sqrt X < ((D + 1) ^ 2) ^ 2 := by
      have ha : Nat.sqrt X < (Nat.sqrt (Nat.sqrt X) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
      have hb : Nat.sqrt (Nat.sqrt X) + 1 ≤ (D + 1) ^ 2 := h1
      exact lt_of_lt_of_le ha (Nat.pow_le_pow_left hb 2)
    have h3 : X < (((D + 1) ^ 2) ^ 2) ^ 2 := by
      have ha : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
      have hb : Nat.sqrt X + 1 ≤ ((D + 1) ^ 2) ^ 2 := h2
      exact lt_of_lt_of_le ha (Nat.pow_le_pow_left hb 2)
    have h4 : D + 1 ≤ 2 * D := by omega
    have h5 : (((D + 1) ^ 2) ^ 2) ^ 2 = (D + 1) ^ 8 := by ring
    rw [h5] at h3
    exact le_trans h3.le (Nat.pow_le_pow_left h4 8)
  set P := ∏ p ∈ (Finset.Icc 1 D).filter Nat.Prime, p
  have hP_sq : Squarefree P := prod_primes_squarefree D
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  set M := min X (m - 1)
  have hM_le_X : M ≤ X := min_le_left _ _
  have hM_lt_m : M < m := by omega
  -- Construct BoundingSieve s
  let nu_fn : ArithmeticFunction ℝ :=
    ArithmeticFunction.prodPrimeFactors (fun p => if p ∣ m then (1 : ℝ) / (p : ℝ) else (2 : ℝ) / (p : ℝ))
  let s : BoundingSieve := {
    support := (Finset.Icc 1 M).image (fun n => n * (m - n))
    prodPrimes := P
    prodPrimes_squarefree := hP_sq
    weights := fun k => (((Finset.Icc 1 M).filter (fun n => n * (m - n) = k)).card : ℝ)
    weights_nonneg := fun _ => Nat.cast_nonneg _
    totalMass := (M : ℝ)
    nu := nu_fn
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
    nu_pos_of_prime := fun p hp _ => by
      simp only [nu_fn, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
        Finset.prod_singleton]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      split_ifs <;> positivity
    nu_lt_one_of_prime := fun p hp _ => by
      simp only [nu_fn, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
        Finset.prod_singleton]
      by_cases hpm : p ∣ m
      · rw [if_pos hpm, div_lt_one (by exact_mod_cast hp.pos)]
        exact_mod_cast hp.one_lt
      · rw [if_neg hpm]
        have hp3 : 3 ≤ p := by
          rcases hp.eq_two_or_odd with rfl | _
          · exact absurd heven hpm
          · have := hp.two_le; omega
        rw [div_lt_one (by exact_mod_cast hp.pos)]
        exact_mod_cast (show 2 < p by omega)
  }
  -- Step 1: goldbachCount X m <= 2 * D + s.siftedSum
  have hgold_le : (goldbachCount X m : ℝ) ≤ 2 * (D : ℝ) + s.siftedSum := by
    set A := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p < m ∧ (m - p).Prime)
    set A1 := A.filter (fun p => p ≤ D ∨ m - p ≤ D)
    set A2 := A.filter (fun p => ¬(p ≤ D ∨ m - p ≤ D))
    have hA_card : goldbachCount X m = A1.card + A2.card := by
      unfold goldbachCount
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : A1 ∪ A2 = A := by
        ext p; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hA1_le : A1.card ≤ 2 * D := by
      have hsub : A1 ⊆ (Finset.Icc 1 D) ∪ (Finset.Icc 1 D).image (fun q => m - q) := by
        intro p hp
        simp only [A1, A, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image] at hp ⊢
        rcases hp.2 with h1 | h2
        · left; exact ⟨hp.1.1.1, h1⟩
        · right; exact ⟨m - p, ⟨hp.1.2.2.2.one_le, h2⟩, by omega⟩
      calc A1.card ≤ ((Finset.Icc 1 D) ∪ (Finset.Icc 1 D).image (fun q => m - q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 D).card + ((Finset.Icc 1 D).image (fun q => m - q)).card := Finset.card_union_le _ _
        _ ≤ D + D := add_le_add (by simp) (le_trans Finset.card_image_le (by simp))
        _ = 2 * D := by ring
    -- Show A2.card <= s.siftedSum
    have hA2_le : (A2.card : ℝ) ≤ s.siftedSum := by
      -- First rewrite s.siftedSum as sum over n ∈ Icc 1 M with Coprime P (n*(m-n))
      have hsift_eq : s.siftedSum =
          (((Finset.Icc 1 M).filter (fun n => Nat.Coprime P (n * (m - n)))).card : ℝ) := by
        unfold BoundingSieve.siftedSum
        change ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
            (if Nat.Coprime P k then (((Finset.Icc 1 M).filter (fun n => n * (m - n) = k)).card : ℝ) else 0) = _
        have h1 : ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
            (if Nat.Coprime P k then (((Finset.Icc 1 M).filter (fun n => n * (m - n) = k)).card : ℝ) else 0) =
            ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
              ∑ n ∈ Finset.Icc 1 M, if n * (m - n) = k ∧ Nat.Coprime P (n * (m - n)) then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hcop : Nat.Coprime P k
          · rw [if_pos hcop]
            have hfilt : ∑ n ∈ Finset.Icc 1 M, (if n * (m - n) = k ∧ Nat.Coprime P (n * (m - n)) then (1 : ℝ) else 0) =
                ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n * (m - n) = k), (1 : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun n _ => ?_)
              by_cases heq : n * (m - n) = k
              · simp [heq, hcop]
              · simp [heq]
            rw [hfilt]; simp
          · rw [if_neg hcop]
            symm
            refine Finset.sum_eq_zero (fun n _ => ?_)
            by_cases heq : n * (m - n) = k
            · simp [heq, hcop]
            · simp [heq]
        rw [h1, Finset.sum_comm]
        have h2 : ∑ n ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
            (if n * (m - n) = k ∧ Nat.Coprime P (n * (m - n)) then (1 : ℝ) else 0) =
            ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime P (n * (m - n))), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun n hn => ?_)
          by_cases hcop : Nat.Coprime P (n * (m - n))
          · rw [if_pos hcop]
            have hmem : n * (m - n) ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)) :=
              Finset.mem_image_of_mem _ hn
            have : ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
                (if n * (m - n) = k ∧ Nat.Coprime P (n * (m - n)) then (1 : ℝ) else 0) =
                ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
                  if n * (m - n) = k then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl (fun k _ => by rw [if_congr (and_iff_left hcop) rfl rfl])
            rw [this, Finset.sum_ite_eq, if_pos hmem]
          · rw [if_neg hcop]
            exact Finset.sum_eq_zero (fun k _ => by simp [hcop])
        rw [h2]; simp
      rw [hsift_eq]
      exact_mod_cast Finset.card_le_card (show A2 ⊆ (Finset.Icc 1 M).filter (fun n => Nat.Coprime P (n * (m - n))) by
        intro p hp
        simp only [A2, A, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨hp1, hpX⟩, hpP, hplt, hmpP⟩, hgt⟩
        push Not at hgt
        refine ⟨⟨hp1, le_min hpX (by omega)⟩, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        set q := (Nat.gcd P (p * (m - p))).minFac
        have hqP : q.Prime := Nat.minFac_prime hne1
        have hqg : q ∣ Nat.gcd P (p * (m - p)) := Nat.minFac_dvd _
        have hq_P : q ∣ P := dvd_trans hqg (Nat.gcd_dvd_left _ _)
        have hq_pm : q ∣ p * (m - p) := dvd_trans hqg (Nat.gcd_dvd_right _ _)
        rcases prime_dvd_finset_prod hqP hq_P with ⟨r, hr, hqr⟩
        have hrP := (Finset.mem_filter.mp hr).2
        have hrD : r ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        have hq_eq_r : q = r := (Nat.prime_dvd_prime_iff_eq hqP hrP).mp hqr
        rcases hqP.dvd_mul.mp hq_pm with hqp | hqmp
        · have : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
          omega
        · have : q = m - p := (Nat.prime_dvd_prime_iff_eq hqP hmpP).mp hqmp
          omega)
    have hA_R : (goldbachCount X m : ℝ) = (A1.card : ℝ) + (A2.card : ℝ) := by exact_mod_cast hA_card
    have hA1_R : (A1.card : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hA1_le
    linarith
  -- Step 2: Apply selberg_optimal_bound to s and D
  obtain ⟨hG_pos, hsift_bound⟩ := selberg_optimal_bound s D (by omega)
  set G : ℝ := ∑ l ∈ P.divisors.filter (fun l => l ≤ D), s.selbergTerms l
  -- Step 3: Bound |s.rem d| <= d for every squarefree d | P
  have hrem_le : ∀ d : ℕ, d ∣ P → |s.rem d| ≤ (d : ℝ) := by
    intro d hdP
    have hdsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    haveI : NeZero d := ⟨hdsq.ne_zero⟩
    -- Evaluate s.multSum d = ((Icc 1 M).filter (fun n => d ∣ n * (m - n))).card
    have hmult_eq : s.multSum d = (((Finset.Icc 1 M).filter (fun n => d ∣ n * (m - n))).card : ℝ) := by
      unfold BoundingSieve.multSum
      change ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
          (if d ∣ k then (((Finset.Icc 1 M).filter (fun n => n * (m - n) = k)).card : ℝ) else 0) = _
      have h1 : ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
          (if d ∣ k then (((Finset.Icc 1 M).filter (fun n => n * (m - n) = k)).card : ℝ) else 0) =
          ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
            ∑ n ∈ Finset.Icc 1 M, if n * (m - n) = k ∧ d ∣ n * (m - n) then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hdvd : d ∣ k
        · rw [if_pos hdvd]
          have hfilt : ∑ n ∈ Finset.Icc 1 M, (if n * (m - n) = k ∧ d ∣ n * (m - n) then (1 : ℝ) else 0) =
              ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n * (m - n) = k), (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun n _ => ?_)
            by_cases heq : n * (m - n) = k
            · simp [heq, hdvd]
            · simp [heq]
          rw [hfilt]; simp
        · rw [if_neg hdvd]
          symm
          refine Finset.sum_eq_zero (fun n _ => ?_)
          by_cases heq : n * (m - n) = k
          · simp [heq, hdvd]
          · simp [heq]
      rw [h1, Finset.sum_comm]
      have h2 : ∑ n ∈ Finset.Icc 1 M, ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
          (if n * (m - n) = k ∧ d ∣ n * (m - n) then (1 : ℝ) else 0) =
          ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n * (m - n)), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        by_cases hdvd : d ∣ n * (m - n)
        · rw [if_pos hdvd]
          have hmem : n * (m - n) ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)) :=
            Finset.mem_image_of_mem _ hn
          have : ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
              (if n * (m - n) = k ∧ d ∣ n * (m - n) then (1 : ℝ) else 0) =
              ∑ k ∈ (Finset.Icc 1 M).image (fun n => n * (m - n)),
                if n * (m - n) = k then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun k _ => by simp [hdvd])
          rw [this, Finset.sum_ite_eq, if_pos hmem]
        · rw [if_neg hdvd]
          exact Finset.sum_eq_zero (fun k _ => by simp [hdvd])
      rw [h2]; simp
    set S_d : Finset (ZMod d) := Finset.univ.filter (fun r : ZMod d => r * ((m : ZMod d) - r) = 0)
    have hfilt_eq : (Finset.Icc 1 M).filter (fun n => d ∣ n * (m - n)) =
        (Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod d) ∈ S_d) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, S_d, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨⟨hn1, hnM⟩, h⟩
      · refine ⟨⟨hn1, hnM⟩, ?_⟩
        have hcast0 : ((n * (m - n) : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr h
        rw [Nat.cast_mul, Nat.cast_sub (by omega : n ≤ m)] at hcast0
        exact hcast0
      · refine ⟨⟨hn1, hnM⟩, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub (by omega : n ≤ m)]
        exact h
    have hScard : S_d.card = ∏ p ∈ d.primeFactors, if p ∣ m then 1 else 2 :=
      card_zmod_quad_eq_zero_squarefree d m hdsq
    have hnu_eq : s.nu d = (S_d.card : ℝ) / (d : ℝ) := by
      change nu_fn d = _
      simp only [nu_fn, ArithmeticFunction.prodPrimeFactors_apply hdsq.ne_zero]
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hdsq).symm
      rw [hScard, hd_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p _ => by split_ifs <;> simp)
    have hrem_bd : |s.rem d| ≤ (S_d.card : ℝ) := by
      rw [BoundingSieve.rem, hmult_eq, hfilt_eq, hnu_eq]
      exact card_Icc_zmod_mem_approx S_d M
    have hScard_le : S_d.card ≤ d := by
      rw [hScard]
      calc ∏ p ∈ d.primeFactors, (if p ∣ m then 1 else 2)
          ≤ ∏ p ∈ d.primeFactors, p := by
            refine Finset.prod_le_prod' (fun p hp => ?_)
            have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
            split_ifs <;> omega
        _ = d := Nat.prod_primeFactors_of_squarefree hdsq
    exact le_trans hrem_bd (by exact_mod_cast hScard_le)
  -- Step 4: Bound error sum <= D^4 <= sqrt X
  have herr_le : ∑ d1 ∈ P.divisors.filter (fun d => d ≤ D),
      ∑ d2 ∈ P.divisors.filter (fun d => d ≤ D), |s.rem (Nat.lcm d1 d2)| ≤ Real.sqrt (X : ℝ) := by
    have h1 : ∑ d1 ∈ P.divisors.filter (fun d => d ≤ D),
        ∑ d2 ∈ P.divisors.filter (fun d => d ≤ D), |s.rem (Nat.lcm d1 d2)| ≤
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, ((d1 : ℝ) * (d2 : ℝ)) := by
      have hsub : P.divisors.filter (fun d => d ≤ D) ⊆ Finset.Icc 1 D := by
        intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
        exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 hP_pos, hd.2⟩
      calc ∑ d1 ∈ P.divisors.filter (fun d => d ≤ D),
              ∑ d2 ∈ P.divisors.filter (fun d => d ≤ D), |s.rem (Nat.lcm d1 d2)|
          ≤ ∑ d1 ∈ P.divisors.filter (fun d => d ≤ D),
              ∑ d2 ∈ P.divisors.filter (fun d => d ≤ D), ((d1 : ℝ) * (d2 : ℝ)) := by
            refine Finset.sum_le_sum (fun d1 hd1 => Finset.sum_le_sum (fun d2 hd2 => ?_))
            have h1P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
            have h2P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
            have hlcmP : Nat.lcm d1 d2 ∣ P := Nat.lcm_dvd h1P h2P
            have hlcm_le : Nat.lcm d1 d2 ≤ d1 * d2 := by
              have h1pos := Nat.pos_of_dvd_of_pos h1P hP_pos
              have h2pos := Nat.pos_of_dvd_of_pos h2P hP_pos
              exact Nat.le_of_dvd (Nat.mul_pos h1pos h2pos) (Nat.lcm_dvd_mul d1 d2)
            exact le_trans (hrem_le (Nat.lcm d1 d2) hlcmP) (by exact_mod_cast hlcm_le)
        _ ≤ ∑ d1 ∈ P.divisors.filter (fun d => d ≤ D), ∑ d2 ∈ Finset.Icc 1 D, ((d1 : ℝ) * (d2 : ℝ)) :=
            Finset.sum_le_sum (fun d1 _ => Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        _ ≤ ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, ((d1 : ℝ) * (d2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    have h2 : ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, ((d1 : ℝ) * (d2 : ℝ)) =
        (∑ d ∈ Finset.Icc 1 D, (d : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have h3 : ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ≤ (D : ℝ) ^ 2 := by
      calc ∑ d ∈ Finset.Icc 1 D, (d : ℝ) ≤ ∑ _d ∈ Finset.Icc 1 D, (D : ℝ) :=
            Finset.sum_le_sum (fun d hd => by exact_mod_cast (Finset.mem_Icc.mp hd).2)
        _ = (D : ℝ) * (D : ℝ) := by simp
        _ = (D : ℝ) ^ 2 := (sq _).symm
    have h4 : ((D : ℝ) ^ 2) ^ 2 ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : ((D : ℝ) ^ 2) ^ 2 ^ 2 = (D : ℝ) ^ 8 := by ring
      calc (((D : ℝ) ^ 2) ^ 2) ^ 2 = (D : ℝ) ^ 8 := by ring
        _ ≤ (X : ℝ) := by exact_mod_cast hD8_le
    calc _ ≤ (∑ d ∈ Finset.Icc 1 D, (d : ℝ)) ^ 2 := h2 ▸ h1
      _ ≤ ((D : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) h3 2
      _ ≤ Real.sqrt (X : ℝ) := h4
  -- Step 5: Lower bound G >= (log X / 32)^2 * (totient m / m)^2
  set K := Nat.sqrt D
  have hK1 : 1 ≤ K := Nat.le_sqrt.mpr (by omega)
  have hK2_le_D : K * K ≤ D := Nat.sqrt_le D
  have hG_lower : (∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ)) ^ 2 ≤ G := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    set T := ((Finset.Icc 1 K).filter (fun a => Nat.Coprime a m)) ×ˢ
             ((Finset.Icc 1 K).filter (fun a => Nat.Coprime a m))
    let rad : ℕ × ℕ → ℕ := fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p
    set L := P.divisors.filter (fun l => l ≤ D ∧ Nat.Coprime l m)
    have hrad_mem : ∀ ab ∈ T, rad ab ∈ L := by
      intro ab hab
      simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hab
      have hab_pos : 0 < ab.1 * ab.2 := Nat.mul_pos hab.1.1.1 hab.2.1.1
      have hab_le_D : ab.1 * ab.2 ≤ D := le_trans (Nat.mul_le_mul hab.1.1.2 hab.2.1.2) hK2_le_D
      have hrad_dvd_ab : rad ab ∣ ab.1 * ab.2 := Nat.prod_primeFactors_dvd _
      have hrad_le_D : rad ab ≤ D := le_trans (Nat.le_of_dvd hab_pos hrad_dvd_ab) hab_le_D
      have hrad_dvd_P : rad ab ∣ P := by
        refine Finset.prod_dvd_prod_of_subset _ _ id ?_
        intro p hp
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ ab.1 * ab.2 := Nat.dvd_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, le_trans (Nat.le_of_dvd hab_pos hpd) hab_le_D⟩, hpP⟩
      have hrad_cop : Nat.Coprime (rad ab) m :=
        (hab.1.2.mul_left hab.2.2).coprime_dvd_left hrad_dvd_ab
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, hP_pos.ne'⟩, hrad_le_D, hrad_cop⟩
    -- Fiber sum by rad ab ∈ L
    have hfiber : ∑ ab ∈ T, (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) =
        ∑ l ∈ L, ∑ ab ∈ T.filter (fun ab => rad ab = l), (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
      have hrew : ∑ ab ∈ T, (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) =
          ∑ ab ∈ T, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) :=
        Finset.sum_congr rfl (fun ab _ => by ring)
      rw [hrew, ← Finset.sum_fiberwise_of_maps_to hrad_mem]
    rw [hfiber]
    calc ∑ l ∈ L, ∑ ab ∈ T.filter (fun ab => rad ab = l), (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))
        ≤ ∑ l ∈ L, s.selbergTerms l := by
          refine Finset.sum_le_sum (fun l hl => ?_)
          simp only [L, Finset.mem_filter, Nat.mem_divisors] at hl
          have hlsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl.1.1
          have hsub : T.filter (fun ab => rad ab = l) ⊆
              ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun ab => (ab.1 * ab.2).primeFactors = l.primeFactors) := by
            intro ab hab
            simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab ⊢
            refine ⟨⟨hab.1.1.1, hab.1.2.1⟩, ?_⟩
            rw [← hab.2]
            symm
            ext q
            rw [Nat.mem_primeFactors]
            constructor
            · rintro ⟨hq, hqdvd, _⟩
              rcases prime_dvd_finset_prod hq hqdvd with ⟨p, hp, hqp⟩
              have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
              rwa [(Nat.prime_dvd_prime_iff_eq hq hpP).mp hqp]
            · intro hq
              have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
              refine ⟨hqP, Finset.dvd_prod_of_mem id hq, ?_⟩
              exact (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)).ne'
          have hstep1 : ∑ ab ∈ T.filter (fun ab => rad ab = l), (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤
              ∑ ab ∈ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun ab => (ab.1 * ab.2).primeFactors = l.primeFactors),
                (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ab _ _ => by positivity)
          have hstep2 := sum_inv_pairs_radical_le l K hlsq
          -- Compare prod_{p | l} (2p-1)/(p-1)^2 with s.selbergTerms l = prod_{p | l} (2/(p-2))
          have hselb_eq : s.selbergTerms l = ∏ p ∈ l.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
            rw [BoundingSieve.selbergTerms_apply]
            change nu_fn l * ∏ p ∈ l.primeFactors, (1 - nu_fn p)⁻¹ = _
            rw [ArithmeticFunction.prodPrimeFactors_apply hlsq.ne_zero, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun p hp => ?_)
            have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hpl : p ∣ l := Nat.dvd_of_mem_primeFactors hp
            have hp_not_m : ¬ p ∣ m := by
              intro hpm
              have : p ∣ Nat.gcd l m := Nat.dvd_gcd hpl hpm
              rw [hl.2.2.gcd_eq_one] at this
              exact hpP.not_dvd_one this
            have hp3 : 3 ≤ p := by
              rcases hpP.eq_two_or_odd with rfl | _
              · exact absurd heven hp_not_m
              · have := hpP.two_le; omega
            have hnu_p : nu_fn p = (2 : ℝ) / (p : ℝ) := by
              simp only [nu_fn, ArithmeticFunction.prodPrimeFactors_apply hpP.ne_zero, hpP.primeFactors,
                Finset.prod_singleton, if_neg hp_not_m]
            rw [if_neg hp_not_m, hnu_p]
            have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp2ne : (p : ℝ) - 2 ≠ 0 := by linarith
            field_simp
          rw [hselb_eq]
          exact le_trans hstep1 (le_trans hstep2 (prod_goldbach_ratio_le l m heven hl.2.2))
      _ ≤ G := Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl => by simp only [L, Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1⟩)
            (fun l hl _ => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
  have hcop_lower : Real.log ((K : ℝ) + 1) * ((Nat.totient m : ℝ) / (m : ℝ)) ≤
      ∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ) :=
    coprime_harmonic_lower K m hK1 (by omega)
  -- Compare log(K + 1) with log X / 32:
  have hlogK_ge : Real.log (X : ℝ) / 32 ≤ Real.log ((K : ℝ) + 1) := by
    have hD_lt : D < (K + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt D
    have hX_le : (X : ℝ) ≤ ((K : ℝ) + 1) ^ 32 := by
      have h2D_le : 2 * D ≤ (K + 1) ^ 4 := by
        have h1 : D ≤ (K + 1) ^ 2 := hD_lt.le
        have hK2 : 2 ≤ K + 1 := by omega
        have h2 : 2 * (K + 1) ^ 2 ≤ (K + 1) ^ 4 := by
          have hsq4 : 4 ≤ (K + 1) ^ 2 := by
            have := Nat.mul_le_mul hK2 hK2
            simpa [sq] using this
          calc 2 * (K + 1) ^ 2 ≤ (K + 1) ^ 2 * (K + 1) ^ 2 :=
                Nat.mul_le_mul_right _ (le_trans (by norm_num : 2 ≤ 4) hsq4)
            _ = (K + 1) ^ 4 := by ring
        omega
      have h3 : (2 * D) ^ 8 ≤ ((K + 1) ^ 4) ^ 8 := Nat.pow_le_pow_left h2D_le 8
      have h4 : ((K + 1) ^ 4) ^ 8 = (K + 1) ^ 32 := (pow_mul (K + 1) 4 8).symm
      have hnat : X ≤ (K + 1) ^ 32 := by rw [← h4]; exact le_trans hX_le_D8 h3
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ)) hX_le
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog]
  have hG_ge : (Real.log (X : ℝ) / 32 * ((Nat.totient m : ℝ) / (m : ℝ))) ^ 2 ≤ G := by
    have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have h1 : Real.log (X : ℝ) / 32 * ((Nat.totient m : ℝ) / (m : ℝ)) ≤
        ∑ a ∈ (Finset.Icc 1 K).filter (fun a => Nat.Coprime a m), (1 : ℝ) / (a : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hlogK_ge (by positivity)) hcop_lower
    exact le_trans (pow_le_pow_left₀ (by positivity) h1 2) hG_lower
  -- Step 7: Combine everything!
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmain_le : (M : ℝ) / G ≤ 1024 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
    have hG_ge_pos : 0 < (Real.log (X : ℝ) / 32 * ((Nat.totient m : ℝ) / (m : ℝ))) ^ 2 := by positivity
    calc (M : ℝ) / G
        ≤ (X : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hM_le_X) hG_pos.le
      _ ≤ (X : ℝ) / (Real.log (X : ℝ) / 32 * ((Nat.totient m : ℝ) / (m : ℝ))) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hG_ge_pos hG_ge
      _ = 1024 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
          field_simp; ring
  have hD_le_sqrt : (D : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hD2 : D ^ 2 ≤ D ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact_mod_cast le_trans hD2 hD8_le
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ 16 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hlog_q : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have hspos : 0 < Real.sqrt (Real.sqrt (X : ℝ)) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hspos
      have h2 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) = Real.log (X : ℝ) / 4 := by
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)]; ring
      linarith only [h1, h2]
    have hlog2 : (Real.log (X : ℝ)) ^ 2 ≤ 16 * Real.sqrt (X : ℝ) := by
      calc (Real.log (X : ℝ)) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt (X : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hlogX_pos.le hlog_q 2
        _ = 16 * Real.sqrt (X : ℝ) := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
    calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
        ≤ Real.sqrt (X : ℝ) * (16 * Real.sqrt (X : ℝ)) := by gcongr
      _ = 16 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      _ = 16 * (X : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]
  have hrat_ge1 : (1 : ℝ) ≤ ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
    have hphi_le : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
    have h1 : (1 : ℝ) ≤ (m : ℝ) / (Nat.totient m : ℝ) := (one_le_div hphi_pos).mpr hphi_le
    exact one_le_pow₀ h1
  have hterm_pos : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
  calc (goldbachCount X m : ℝ)
      ≤ 2 * (D : ℝ) + s.siftedSum := hgold_le
    _ ≤ 2 * Real.sqrt (X : ℝ) + ((M : ℝ) / G + Real.sqrt (X : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hD_le_sqrt (by norm_num))
          (le_trans hsift_bound (add_le_add le_rfl herr_le))
    _ = 3 * Real.sqrt (X : ℝ) + (M : ℝ) / G := by ring
    _ ≤ 48 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) +
          1024 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
        have h3 : 3 * Real.sqrt (X : ℝ) ≤ 48 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
          calc 3 * Real.sqrt (X : ℝ) ≤ 3 * (16 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
            _ = 48 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
        exact add_le_add h3 hmain_le
    _ ≤ 2000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
        have h48 : 48 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
            48 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hrat_ge1
        have hsum : 48 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 +
            1024 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 =
            1072 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by ring
        have h1072 : 1072 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 ≤
            2000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hterm_pos) (by positivity)
        exact le_trans (add_le_add h48 le_rfl) (hsum ▸ h1072)

/-- Sum of goldbachCount(X, m)^2 for 1 <= m <= 2*X is O(X^3 / (log X)^4). -/
theorem sum_goldbach_sq_le (X : ℕ) (hX : 10000 ≤ X) :
    ∑ m ∈ Finset.Icc 1 (2 * X), ((goldbachCount X m : ℝ)) ^ 2 ≤
      (8000000 * Real.exp 30 + 16) * ((X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog4_le : (Real.log (X : ℝ)) ^ 4 ≤ 256 * (X : ℝ) := by
    have hq : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have hspos : 0 < Real.sqrt (Real.sqrt (X : ℝ)) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hspos
      have h2 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) = Real.log (X : ℝ) / 4 := by
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hXpos.le]; ring
      linarith
    calc (Real.log (X : ℝ)) ^ 4 ≤ (4 * Real.sqrt (Real.sqrt (X : ℝ))) ^ 4 :=
          pow_le_pow_left₀ hlogX_pos.le hq 4
      _ = 256 * ((Real.sqrt (Real.sqrt (X : ℝ))) ^ 2) ^ 2 := by ring
      _ = 256 * (Real.sqrt (X : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = 256 * (X : ℝ) := by rw [Real.sq_sqrt hXpos.le]
  have hpart : ∑ m ∈ Finset.Icc 1 (2 * X), ((goldbachCount X m : ℝ)) ^ 2 =
      (∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => 2 ∣ m), ((goldbachCount X m : ℝ)) ^ 2) +
      (∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => ¬ 2 ∣ m), ((goldbachCount X m : ℝ)) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hpart]
  have heven_sum : ∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => 2 ∣ m), ((goldbachCount X m : ℝ)) ^ 2 ≤
      8000000 * Real.exp 30 * ((X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) := by
    calc ∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => 2 ∣ m), ((goldbachCount X m : ℝ)) ^ 2
        ≤ ∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => 2 ∣ m),
            (4000000 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 4 := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          have hm2 : 2 ≤ m := by
            rcases hm.2 with ⟨k, rfl⟩
            omega
          have hg := goldbach_even_bound X m hX hm2 hm.2
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hg 2
          calc ((goldbachCount X m : ℝ)) ^ 2
              ≤ (2000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2) ^ 2 := hsq
            _ = (4000000 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 4 := by ring
      _ ≤ ∑ m ∈ Finset.Icc 1 (2 * X),
            (4000000 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (4000000 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4)) *
            ∑ m ∈ Finset.Icc 1 (2 * X), ((m : ℝ) / (Nat.totient m : ℝ)) ^ 4 := (Finset.mul_sum _ _ _).symm
      _ ≤ (4000000 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4)) * (Real.exp 30 * ((2 * X : ℕ) : ℝ)) := by
          gcongr
          exact sum_div_totient_pow4_le (2 * X)
      _ = 8000000 * Real.exp 30 * ((X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) := by push_cast; ring
  have hodd_sum : ∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => ¬ 2 ∣ m), ((goldbachCount X m : ℝ)) ^ 2 ≤
      16 * ((X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) := by
    calc ∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => ¬ 2 ∣ m), ((goldbachCount X m : ℝ)) ^ 2
        ≤ ∑ m ∈ (Finset.Icc 1 (2 * X)).filter (fun m => ¬ 2 ∣ m), (4 : ℝ) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have h2 : (goldbachCount X m : ℝ) ≤ 2 := by
            exact_mod_cast goldbachCount_odd_le_two X m (Finset.mem_filter.mp hm).2
          nlinarith [Nat.cast_nonneg (α := ℝ) (goldbachCount X m)]
      _ ≤ ∑ _m ∈ Finset.Icc 1 (2 * X), (4 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
      _ = 8 * (X : ℝ) := by simp; ring
      _ ≤ 16 * ((X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) := by
          rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogX_pos 4)]
          have hX10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          nlinarith [sq_nonneg (X : ℝ)]
  linarith


set_option maxHeartbeats 800000 in
theorem eq315_proof :
    ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H →
        ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ = 1) →
          ∑ k ∈ Finset.range (a * H),
            ‖S_H ε H c ((k : ℝ) / ((a * H : ℕ) : ℝ))‖ ^ 4 ≤
              C / (Real.log (H : ℝ)) ^ 4 := by
  intro a ha ε hε
  set H₁ : ℕ := max 2 (max (Nat.ceil (10000 / ε ^ 2) + 2) (Nat.ceil (4 / ε ^ 4) + 2))
  set R_shift : ℕ := Nat.ceil (2 * ε ^ 2) + 2
  set C_big : ℝ := (16 * (a : ℝ) / ε ^ 8) * (2 * (R_shift : ℝ) + 1) *
      (8000000 * Real.exp 30 + 16) * (16 * ε ^ 6)
  set C_small : ℝ := (a : ℝ) * (H₁ : ℝ) * ((ε ^ 2 * (H₁ : ℝ)) ^ 4) * (Real.log (H₁ : ℝ)) ^ 4 + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_small) (le_max_right _ _), ?_⟩
  intro H hH2 c hc
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  by_cases hH_small : H < H₁
  · have hS_bd : ∀ k : ℕ, ‖S_H ε H c ((k : ℝ) / ((a * H : ℕ) : ℝ))‖ ≤ ε ^ 2 * (H₁ : ℝ) := by
      intro k
      unfold S_H
      calc ‖∑ p ∈ primesInterval ε H, (c p / (p : ℂ)) * eChar ((k : ℝ) / ((a * H : ℕ) : ℝ) * (p : ℝ))‖
          ≤ ∑ p ∈ primesInterval ε H, ‖(c p / (p : ℂ)) * eChar ((k : ℝ) / ((a * H : ℕ) : ℝ) * (p : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ p ∈ primesInterval ε H, (1 : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            have hpP := (Finset.mem_filter.mp hp).2.1
            have he1 : ‖eChar ((k : ℝ) / ((a * H : ℕ) : ℝ) * (p : ℝ))‖ = 1 := by
              unfold eChar
              rw [show (2 * Real.pi * Complex.I * (((k : ℝ) / ((a * H : ℕ) : ℝ) * (p : ℝ) : ℝ) : ℂ)) =
                ((2 * Real.pi * ((k : ℝ) / ((a * H : ℕ) : ℝ) * (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [norm_mul, norm_div, hc p hpP, he1, mul_one, Complex.norm_natCast]
        _ ≤ ∑ _p ∈ primesInterval ε H, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le
            exact div_le_one_of_le₀ hp1 (by positivity)
        _ = ((primesInterval ε H).card : ℝ) := by simp
        _ ≤ (⌊ε ^ 2 * (H : ℝ)⌋₊ : ℝ) := by
            have : (primesInterval ε H).card ≤ ⌊ε ^ 2 * (H : ℝ)⌋₊ :=
              le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
            exact_mod_cast this
        _ ≤ ε ^ 2 * (H : ℝ) := Nat.floor_le (by positivity)
        _ ≤ ε ^ 2 * (H₁ : ℝ) := by
            have : (H : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hH_small.le
            gcongr
    have hlog_le : Real.log (H : ℝ) ≤ Real.log (H₁ : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hH_small.le)
    calc ∑ k ∈ Finset.range (a * H), ‖S_H ε H c ((k : ℝ) / ((a * H : ℕ) : ℝ))‖ ^ 4
        ≤ ∑ _k ∈ Finset.range (a * H), (ε ^ 2 * (H₁ : ℝ)) ^ 4 :=
          Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hS_bd k) 4)
      _ = ((a * H : ℕ) : ℝ) * (ε ^ 2 * (H₁ : ℝ)) ^ 4 := by simp
      _ ≤ (a : ℝ) * (H₁ : ℝ) * (ε ^ 2 * (H₁ : ℝ)) ^ 4 := by
          push_cast
          have : (H : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hH_small.le
          gcongr
      _ ≤ C_small / (Real.log (H : ℝ)) ^ 4 := by
          rw [le_div_iff₀ (pow_pos hlogH_pos 4)]
          have hpow_le : (Real.log (H : ℝ)) ^ 4 ≤ (Real.log (H₁ : ℝ)) ^ 4 :=
            pow_le_pow_left₀ hlogH_pos.le hlog_le 4
          simp only [C_small]
          nlinarith [show (0 : ℝ) ≤ (a : ℝ) * (H₁ : ℝ) * (ε ^ 2 * (H₁ : ℝ)) ^ 4 by positivity]
      _ ≤ max C_big C_small / (Real.log (H : ℝ)) ^ 4 :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at hH_small
    -- Main case: H >= H₁
    set X : ℕ := ⌊ε ^ 2 * (H : ℝ)⌋₊
    have hX_ge : 10000 ≤ X := by
      have h1 : (10000 : ℝ) / ε ^ 2 ≤ (H : ℝ) := by
        have : Nat.ceil (10000 / ε ^ 2) ≤ H := by omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
      have h2 : (10000 : ℝ) ≤ ε ^ 2 * (H : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hε)).mp h1
        linarith
      exact Nat.le_floor h2
    have hX_le : (X : ℝ) ≤ ε ^ 2 * (H : ℝ) := Nat.floor_le (by positivity)
    have hlogX_ge : Real.log (H : ℝ) / 2 ≤ Real.log (X : ℝ) := by
      have hH4 : 4 / ε ^ 4 ≤ (H : ℝ) := by
        have : Nat.ceil (4 / ε ^ 4) ≤ H := by omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
      have hsq : Real.sqrt (H : ℝ) ≤ (X : ℝ) := by
        have h1 : 2 * Real.sqrt (H : ℝ) ≤ ε ^ 2 * (H : ℝ) := by
          have h2 : 4 ≤ ε ^ 4 * (H : ℝ) := by
            have := (div_le_iff₀ (pow_pos hε 4)).mp hH4; linarith
          have h3 : (2 * Real.sqrt (H : ℝ)) ^ 2 ≤ (ε ^ 2 * (H : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
            have : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
            rw [this]
            nlinarith [show (0 : ℝ) < (H : ℝ) by positivity]
          nlinarith [Real.sqrt_nonneg (H : ℝ)]
        have h2 : ε ^ 2 * (H : ℝ) - 1 < (X : ℝ) := Nat.sub_one_lt_floor _
        have h3 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast (show 1 ≤ H by omega)
        linarith
      have hlog := Real.log_le_log (by positivity : 0 < Real.sqrt (H : ℝ)) hsq
      rw [Real.log_sqrt (by positivity)] at hlog
      linarith
    -- Parseval expansion of sum_{k < aH} ‖S_H(k/(aH))‖^4
    set M := a * H
    have hM1 : 1 ≤ M := Nat.mul_pos ha (by omega)
    set PH := primesInterval ε H
    have hparseval : ((∑ k ∈ Finset.range M, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 : ℝ) : ℂ) =
        (M : ℂ) * ∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
          if (M : ℤ) ∣ ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ))
          then (c p1 / (p1 : ℂ)) * (c p2 / (p2 : ℂ)) * star (c p3 / (p3 : ℂ)) * star (c p4 / (p4 : ℂ))
          else 0 := by
      have hnorm4 : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * star z * star z := by
        intro z
        have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : ((‖z‖ ^ 4 : ℝ) : ℂ) = (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
        rw [h2, h1]; ring
      rw [Complex.ofReal_sum]
      have hterm : ∀ k ∈ Finset.range M,
          ((‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 : ℝ) : ℂ) =
          ∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
            ((c p1 / (p1 : ℂ)) * (c p2 / (p2 : ℂ)) * star (c p3 / (p3 : ℂ)) * star (c p4 / (p4 : ℂ))) *
            eChar ((k : ℝ) * (((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ) : ℤ) : ℝ) / (M : ℝ)) := by
        intro k _
        rw [hnorm4]
        unfold S_H
        rw [star_sum, mul_assoc, mul_assoc]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p1 _ => Finset.sum_congr rfl (fun p2 _ =>
          Finset.sum_congr rfl (fun p3 _ => Finset.sum_congr rfl (fun p4 _ => ?_))))
        have hstar_e : ∀ α : ℝ, star (eChar α) = eChar (-α) := by
          intro α
          unfold eChar
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        have he_mul : eChar ((k : ℝ) / (M : ℝ) * (p1 : ℝ)) * eChar ((k : ℝ) / (M : ℝ) * (p2 : ℝ)) *
            star (eChar ((k : ℝ) / (M : ℝ) * (p3 : ℝ))) * star (eChar ((k : ℝ) / (M : ℝ) * (p4 : ℝ))) =
            eChar ((k : ℝ) * (((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ) : ℤ) : ℝ) / (M : ℝ)) := by
          rw [hstar_e, hstar_e]
          unfold eChar
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        simp only [star_mul]
        rw [← he_mul]
        ring
      rw [Finset.sum_congr rfl hterm]
      -- Swap sum over k inside the 4 prime sums
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range M)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p1 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p2 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p3 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p4 _ => ?_)
      rw [← Finset.mul_sum, sum_eChar_range hM1]
      split_ifs <;> ring
    -- Take norms of hparseval
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hnorm_eq : ∑ k ∈ Finset.range M, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 =
        ‖((∑ k ∈ Finset.range M, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nn]
    rw [hnorm_eq, hparseval, norm_mul, Complex.norm_natCast]
    -- Bound 4-fold sum by (16 / (ε^8 * H^4)) * count of solutions
    have h4_bd : ‖∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
          if (M : ℤ) ∣ ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ))
          then (c p1 / (p1 : ℂ)) * (c p2 / (p2 : ℂ)) * star (c p3 / (p3 : ℂ)) * star (c p4 / (p4 : ℂ))
          else 0‖ ≤
        (16 / (ε ^ 8 * (H : ℝ) ^ 4)) *
          ∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
            if (M : ℤ) ∣ ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p1 hp1 => ?_))
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p2 hp2 => ?_))
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p3 hp3 => ?_))
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p4 hp4 => ?_))
      split_ifs
      · rw [mul_one, norm_mul, norm_mul, norm_mul, norm_star, norm_star,
          norm_div, norm_div, norm_div, norm_div,
          hc p1 (Finset.mem_filter.mp hp1).2.1, hc p2 (Finset.mem_filter.mp hp2).2.1,
          hc p3 (Finset.mem_filter.mp hp3).2.1, hc p4 (Finset.mem_filter.mp hp4).2.1,
          Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        have hp_lo : ∀ p ∈ PH, (1 : ℝ) / (p : ℝ) ≤ 2 / (ε ^ 2 * (H : ℝ)) := by
          intro p hp
          have hge : ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
          have hpos : (0 : ℝ) < ε ^ 2 / 2 * (H : ℝ) := by positivity
          rw [div_le_div_iff₀ (lt_of_lt_of_le hpos hge) (by positivity)]
          linarith
        have h1 := hp_lo p1 hp1; have h2 := hp_lo p2 hp2
        have h3 := hp_lo p3 hp3; have h4 := hp_lo p4 hp4
        calc (1 / (p1 : ℝ)) * (1 / (p2 : ℝ)) * (1 / (p3 : ℝ)) * (1 / (p4 : ℝ))
            ≤ (2 / (ε ^ 2 * (H : ℝ))) * (2 / (ε ^ 2 * (H : ℝ))) *
              (2 / (ε ^ 2 * (H : ℝ))) * (2 / (ε ^ 2 * (H : ℝ))) := by gcongr
          _ = 16 / (ε ^ 8 * (H : ℝ) ^ 4) := by ring
      · simp
    -- Bound count of solutions by (2 * R_shift + 1) * sum_{m=1}^{2X} goldbachCount(X, m)^2
    have hcount_bd : (∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
          if (M : ℤ) ∣ ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)) then (1 : ℝ) else 0) ≤
        (2 * (R_shift : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (2 * X), ((goldbachCount X m : ℝ)) ^ 2 := by
      -- For p1..p4 ∈ PH, |p1 + p2 - p3 - p4| <= 2 * X <= 2 * ε^2 * H <= R_shift * M
      have hdiv_sum : ∀ p1 ∈ PH, ∀ p2 ∈ PH, ∀ p3 ∈ PH, ∀ p4 ∈ PH,
          (if (M : ℤ) ∣ ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)) then (1 : ℝ) else 0) ≤
          ∑ r ∈ Finset.Icc (-(R_shift : ℤ)) (R_shift : ℤ),
            if (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0 := by
        intro p1 hp1 p2 hp2 p3 hp3 p4 hp4
        split_ifs with hdvd
        · rcases hdvd with ⟨r, hr⟩
          have hp_leX : ∀ p ∈ PH, p ≤ X := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have h1 := hp_leX p1 hp1; have h2 := hp_leX p2 hp2
          have h3 := hp_leX p3 hp3; have h4 := hp_leX p4 hp4
          have hXM : (2 * X : ℝ) ≤ (R_shift : ℝ) * (M : ℝ) := by
            have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
            have hR : 2 * ε ^ 2 ≤ (R_shift : ℝ) := by
              have : 2 * ε ^ 2 ≤ (Nat.ceil (2 * ε ^ 2) : ℝ) := Nat.le_ceil _
              have : (Nat.ceil (2 * ε ^ 2) : ℝ) ≤ (R_shift : ℝ) := by exact_mod_cast (show Nat.ceil (2 * ε ^ 2) ≤ R_shift by omega)
              linarith
            have hMR : (M : ℝ) = (a : ℝ) * (H : ℝ) := by simp only [M, Nat.cast_mul]
            rw [hMR]
            have : (2 * (X : ℝ)) ≤ 2 * ε ^ 2 * (H : ℝ) := by linarith
            nlinarith [show (0 : ℝ) < (H : ℝ) by positivity]
          have hr_abs : |r| ≤ (R_shift : ℤ) := by
            have hdiff_le : |(p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)| ≤ (2 * X : ℤ) := by
              rw [abs_le]; constructor <;> omega
            have hmul_le : |(M : ℤ) * r| ≤ (2 * X : ℤ) := hr ▸ hdiff_le
            rw [abs_mul, abs_of_pos (by exact_mod_cast hM1 : (0 : ℤ) < (M : ℤ))] at hmul_le
            have hR_real : (M : ℝ) * (|r| : ℝ) ≤ (R_shift : ℝ) * (M : ℝ) := by
              have h1 : (M : ℝ) * (|r| : ℝ) ≤ (2 * X : ℝ) := by exact_mod_cast hmul_le
              linarith
            have : (|r| : ℝ) ≤ (R_shift : ℝ) := by nlinarith [show (0 : ℝ) < (M : ℝ) by positivity]
            exact_mod_cast this
          have hrmem : r ∈ Finset.Icc (-(R_shift : ℤ)) (R_shift : ℤ) := by
            rw [Finset.mem_Icc]; exact abs_le.mp hr_abs
          have heq : (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) := by linarith
          have hsingle := Finset.single_le_sum
            (f := fun r : ℤ => if (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hrmem
          rwa [if_pos heq] at hsingle
        · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      -- For each fixed shift r, bound the 4-fold sum by sum_{m=1}^{2X} goldbachCount(X, m)^2
      have hfixed_r : ∀ r : ℤ,
          (∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
            if (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0) ≤
          ∑ m ∈ Finset.Icc 1 (2 * X), ((goldbachCount X m : ℝ)) ^ 2 := by
        intro r
        have hpair_le : ∀ m : ℕ,
            (∑ p1 ∈ PH, ∑ p2 ∈ PH, if p1 + p2 = m then (1 : ℝ) else 0) ≤ (goldbachCount X m : ℝ) := by
          intro m
          have h1 : (∑ p1 ∈ PH, ∑ p2 ∈ PH, if p1 + p2 = m then (1 : ℝ) else 0) ≤
              ∑ p1 ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p < m ∧ (m - p).Prime), (1 : ℝ) := by
            have h2 : ∀ p1 ∈ PH, (∑ p2 ∈ PH, if p1 + p2 = m then (1 : ℝ) else 0) ≤
                if p1.Prime ∧ p1 < m ∧ (m - p1).Prime then (1 : ℝ) else 0 := by
              intro p1 hp1
              have hp1P := (Finset.mem_filter.mp hp1).2.1
              have hp1_pos := hp1P.pos
              by_cases hcond : p1.Prime ∧ p1 < m ∧ (m - p1).Prime
              · rw [if_pos hcond]
                have heq : (∑ p2 ∈ PH, if p1 + p2 = m then (1 : ℝ) else 0) =
                    ∑ p2 ∈ PH, if p2 = m - p1 then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl (fun p2 _ => by
                    by_cases h : p1 + p2 = m
                    · rw [if_pos h, if_pos (by omega)]
                    · rw [if_neg h, if_neg (by omega)])
                rw [heq, Finset.sum_ite_eq']
                split_ifs <;> norm_num
              · rw [if_neg hcond]
                refine le_of_eq (Finset.sum_eq_zero (fun p2 hp2 => ?_))
                have hp2P := (Finset.mem_filter.mp hp2).2.1
                have hp2_pos := hp2P.pos
                rw [if_neg]
                intro hsum
                exact hcond ⟨hp1P, by omega, by rwa [show m - p1 = p2 by omega]⟩
            calc ∑ p1 ∈ PH, ∑ p2 ∈ PH, (if p1 + p2 = m then (1 : ℝ) else 0)
                ≤ ∑ p1 ∈ PH, (if p1.Prime ∧ p1 < m ∧ (m - p1).Prime then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum h2
              _ ≤ ∑ p1 ∈ Finset.Icc 1 X, (if p1.Prime ∧ p1 < m ∧ (m - p1).Prime then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by split_ifs <;> norm_num)
              _ = ∑ p1 ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p < m ∧ (m - p).Prime), (1 : ℝ) :=
                  (Finset.sum_filter _ _).symm
          simpa [goldbachCount] using h1
        -- Rewrite 4-fold sum as sum over m ∈ Icc 1 (2X) of R(m) * R(m - rM)
        set R : ℕ → ℝ := fun m => ∑ p1 ∈ PH, ∑ p2 ∈ PH, if p1 + p2 = m then (1 : ℝ) else 0
        have h4_eq : (∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
              if (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0) =
            ∑ m ∈ Finset.Icc 1 (2 * X),
              if 1 ≤ (m : ℤ) - r * (M : ℤ) ∧ (m : ℤ) - r * (M : ℤ) ≤ (2 * X : ℤ)
              then R m * R (((m : ℤ) - r * (M : ℤ)).toNat) else 0 := by
          -- Both equal sum over p1,p2,p3,p4 ∈ PH by collapsing m = p1 + p2!
          have hR_sum : ∀ m : ℕ,
              (if 1 ≤ (m : ℤ) - r * (M : ℤ) ∧ (m : ℤ) - r * (M : ℤ) ≤ (2 * X : ℤ)
               then R m * R (((m : ℤ) - r * (M : ℤ)).toNat) else 0) =
              ∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
                if p1 + p2 = m ∧ (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0 := by
            intro m
            by_cases hm : 1 ≤ (m : ℤ) - r * (M : ℤ) ∧ (m : ℤ) - r * (M : ℤ) ≤ (2 * X : ℤ)
            · rw [if_pos hm]
              dsimp only [R]
              simp_rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun p1 _ => Finset.sum_congr rfl (fun p2 _ =>
                Finset.sum_congr rfl (fun p3 _ => Finset.sum_congr rfl (fun p4 _ => ?_))))
              have htoNat : ((((m : ℤ) - r * (M : ℤ)).toNat : ℕ) : ℤ) = (m : ℤ) - r * (M : ℤ) :=
                Int.toNat_of_nonneg (by omega)
              by_cases h1 : p1 + p2 = m
              · by_cases h2 : p3 + p4 = ((m : ℤ) - r * (M : ℤ)).toNat
                · have h3 : (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) := by
                    have h2z : (p3 : ℤ) + (p4 : ℤ) = (m : ℤ) - r * (M : ℤ) := by
                      have : ((p3 + p4 : ℕ) : ℤ) = (((m : ℤ) - r * (M : ℤ)).toNat : ℤ) := by exact_mod_cast h2
                      rw [htoNat] at this; push_cast at this; exact this
                    omega
                  simp [h1, h2, h3]
                · have h3 : ¬((p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ)) := by
                    intro h3
                    apply h2
                    have : ((p3 + p4 : ℕ) : ℤ) = (((m : ℤ) - r * (M : ℤ)).toNat : ℤ) := by
                      rw [htoNat]; omega
                    exact_mod_cast this
                  simp [h1, h2, h3]
              · simp [h1]
            · rw [if_neg hm]
              symm
              refine Finset.sum_eq_zero (fun p1 hp1 => Finset.sum_eq_zero (fun p2 hp2 =>
                Finset.sum_eq_zero (fun p3 hp3 => Finset.sum_eq_zero (fun p4 hp4 => ?_))))
              rw [if_neg]
              rintro ⟨h1, h2⟩
              have hp3_1 : 1 ≤ p3 := (Finset.mem_filter.mp hp3).2.1.one_le
              have hp3_X : p3 ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp3).1).2
              have hp4_1 : 1 ≤ p4 := (Finset.mem_filter.mp hp4).2.1.one_le
              have hp4_X : p4 ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp4).1).2
              exact hm ⟨by omega, by omega⟩
          rw [Finset.sum_congr rfl (fun m _ => hR_sum m)]
          symm
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := Finset.Icc 1 (2 * X))]
          symm
          refine Finset.sum_congr rfl (fun p1 hp1 => Finset.sum_congr rfl (fun p2 hp2 =>
            Finset.sum_congr rfl (fun p3 _ => Finset.sum_congr rfl (fun p4 _ => ?_))))
          have hp1_1 : 1 ≤ p1 := (Finset.mem_filter.mp hp1).2.1.one_le
          have hp1_X : p1 ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
          have hp2_1 : 1 ≤ p2 := (Finset.mem_filter.mp hp2).2.1.one_le
          have hp2_X : p2 ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2
          have hmem : p1 + p2 ∈ Finset.Icc 1 (2 * X) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          by_cases hcond : (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ)
          · rw [if_pos hcond]
            have : ∑ m ∈ Finset.Icc 1 (2 * X),
                (if p1 + p2 = m ∧ (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0) =
                ∑ m ∈ Finset.Icc 1 (2 * X), if p1 + p2 = m then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl (fun m _ => by simp [hcond])
            rw [this, Finset.sum_ite_eq, if_pos hmem]
          · rw [if_neg hcond]
            symm
            exact Finset.sum_eq_zero (fun m _ => by simp [hcond])
        rw [h4_eq]
        -- Use a * b <= (a^2 + b^2) / 2!
        have hR_nn : ∀ m, 0 ≤ R m := fun _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        calc ∑ m ∈ Finset.Icc 1 (2 * X),
              (if 1 ≤ (m : ℤ) - r * (M : ℤ) ∧ (m : ℤ) - r * (M : ℤ) ≤ (2 * X : ℤ)
               then R m * R (((m : ℤ) - r * (M : ℤ)).toNat) else 0)
            ≤ ∑ m ∈ Finset.Icc 1 (2 * X),
                ((1 / 2) * (R m) ^ 2 +
                 if 1 ≤ (m : ℤ) - r * (M : ℤ) ∧ (m : ℤ) - r * (M : ℤ) ≤ (2 * X : ℤ)
                 then (1 / 2) * (R (((m : ℤ) - r * (M : ℤ)).toNat)) ^ 2 else 0) := by
              refine Finset.sum_le_sum (fun m _ => ?_)
              split_ifs
              · nlinarith [sq_nonneg (R m - R (((m : ℤ) - r * (M : ℤ)).toNat))]
              · positivity
          _ = (1 / 2) * (∑ m ∈ Finset.Icc 1 (2 * X), (R m) ^ 2) +
              (1 / 2) * (∑ m ∈ (Finset.Icc 1 (2 * X)).filter
                (fun m : ℕ => 1 ≤ (m : ℤ) - r * (M : ℤ) ∧ (m : ℤ) - r * (M : ℤ) ≤ (2 * X : ℤ)),
                (R (((m : ℤ) - r * (M : ℤ)).toNat)) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
          _ ≤ (1 / 2) * (∑ m ∈ Finset.Icc 1 (2 * X), (R m) ^ 2) +
              (1 / 2) * (∑ m ∈ Finset.Icc 1 (2 * X), (R m) ^ 2) := by
              gcongr
              -- Inject m -> ((m : ℤ) - r * M).toNat into Icc 1 (2 * X)
              set Dom := (Finset.Icc 1 (2 * X)).filter
                (fun m : ℕ => 1 ≤ (m : ℤ) - r * (M : ℤ) ∧ (m : ℤ) - r * (M : ℤ) ≤ (2 * X : ℤ))
              let f : ℕ → ℕ := fun m => ((m : ℤ) - r * (M : ℤ)).toNat
              have hinj : Set.InjOn f Dom := by
                intro m1 hm1 m2 hm2 heq
                simp only [Finset.mem_coe, Dom, Finset.mem_filter] at hm1 hm2
                dsimp only [f] at heq
                have h1 : ((m1 : ℤ) - r * (M : ℤ)) = ((m2 : ℤ) - r * (M : ℤ)) := by
                  have := congrArg (fun k : ℕ => (k : ℤ)) heq
                  rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
                omega
              calc ∑ m ∈ Dom, (R (f m)) ^ 2
                  = ∑ k ∈ Dom.image f, (R k) ^ 2 := by
                    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
                _ ≤ ∑ k ∈ Finset.Icc 1 (2 * X), (R k) ^ 2 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
                    intro k hk
                    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
                    simp only [Dom, Finset.mem_filter] at hm
                    simp only [f, Finset.mem_Icc]
                    omega
          _ = ∑ m ∈ Finset.Icc 1 (2 * X), (R m) ^ 2 := by ring
          _ ≤ ∑ m ∈ Finset.Icc 1 (2 * X), ((goldbachCount X m : ℝ)) ^ 2 :=
              Finset.sum_le_sum (fun m _ => pow_le_pow_left₀ (hR_nn m) (hpair_le m) 2)
      -- Sum hdiv_sum over p1..p4 and swap with r
      calc ∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
            (if (M : ℤ) ∣ ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ)) then (1 : ℝ) else 0)
          ≤ ∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
              ∑ r ∈ Finset.Icc (-(R_shift : ℤ)) (R_shift : ℤ),
                (if (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun p1 hp1 => Finset.sum_le_sum (fun p2 hp2 =>
              Finset.sum_le_sum (fun p3 hp3 => Finset.sum_le_sum (fun p4 hp4 =>
                hdiv_sum p1 hp1 p2 hp2 p3 hp3 p4 hp4))))
        _ = ∑ r ∈ Finset.Icc (-(R_shift : ℤ)) (R_shift : ℤ),
              ∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
                (if (p1 : ℤ) + (p2 : ℤ) = (p3 : ℤ) + (p4 : ℤ) + r * (M : ℤ) then (1 : ℝ) else 0) := by
            simp_rw [Finset.sum_comm (t := Finset.Icc (-(R_shift : ℤ)) (R_shift : ℤ))]
        _ ≤ ∑ _r ∈ Finset.Icc (-(R_shift : ℤ)) (R_shift : ℤ),
              ∑ m ∈ Finset.Icc 1 (2 * X), ((goldbachCount X m : ℝ)) ^ 2 :=
            Finset.sum_le_sum (fun r _ => hfixed_r r)
        _ = (2 * (R_shift : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (2 * X), ((goldbachCount X m : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
            have : ((R_shift : ℤ) + 1 - -(R_shift : ℤ)).toNat = 2 * R_shift + 1 := by omega
            rw [this]; push_cast; ring
    -- Combine h4_bd, hcount_bd, sum_goldbach_sq_le, hX_le, hlogX_ge!
    have hgold := sum_goldbach_sq_le X hX_ge
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    have hrat_X : (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4 ≤
        16 * ε ^ 6 * (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 4 := by
      have hnum : (X : ℝ) ^ 3 ≤ ε ^ 6 * (H : ℝ) ^ 3 := by
        calc (X : ℝ) ^ 3 ≤ (ε ^ 2 * (H : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg X) hX_le 3
          _ = ε ^ 6 * (H : ℝ) ^ 3 := by ring
      have hden : (Real.log (H : ℝ)) ^ 4 / 16 ≤ (Real.log (X : ℝ)) ^ 4 := by
        calc (Real.log (H : ℝ)) ^ 4 / 16 = (Real.log (H : ℝ) / 2) ^ 4 := by ring
          _ ≤ (Real.log (X : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hlogX_ge 4
      calc (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4
          ≤ (ε ^ 6 * (H : ℝ) ^ 3) / ((Real.log (H : ℝ)) ^ 4 / 16) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 16 * ε ^ 6 * (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 4 := by ring
    have hM_R : (M : ℝ) = (a : ℝ) * (H : ℝ) := by simp only [M, Nat.cast_mul]
    calc (M : ℝ) * ‖∑ p1 ∈ PH, ∑ p2 ∈ PH, ∑ p3 ∈ PH, ∑ p4 ∈ PH,
            if (M : ℤ) ∣ ((p1 : ℤ) + (p2 : ℤ) - (p3 : ℤ) - (p4 : ℤ))
            then (c p1 / (p1 : ℂ)) * (c p2 / (p2 : ℂ)) * star (c p3 / (p3 : ℂ)) * star (c p4 / (p4 : ℂ))
            else 0‖
        ≤ (M : ℝ) * ((16 / (ε ^ 8 * (H : ℝ) ^ 4)) *
            ((2 * (R_shift : ℝ) + 1) *
              ((8000000 * Real.exp 30 + 16) * (16 * ε ^ 6 * (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 4)))) := by
          gcongr
          exact le_trans h4_bd (mul_le_mul_of_nonneg_left
            (le_trans hcount_bd (mul_le_mul_of_nonneg_left (le_trans hgold (mul_le_mul_of_nonneg_left hrat_X (by positivity))) (by positivity)))
            (by positivity))
      _ = C_big / (Real.log (H : ℝ)) ^ 4 := by
          rw [hM_R]; simp only [C_big]
          have hH0 : (H : ℝ) ≠ 0 := by positivity
          have hε0 : ε ≠ 0 := hε.ne'
          field_simp
      _ ≤ max C_big C_small / (Real.log (H : ℝ)) ^ 4 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

theorem lemma37_proof :
    ∀ a : ℕ, 1 ≤ a → ∀ h : ℤ, h ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℤ, ∀ H : ℕ, 2 ≤ H →
        ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ = 1) →
          ((Xi_H a b h ε H c).card : ℝ) ≤ C := by
  intro a ha h hh ε hε
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eq315_proof a ha ε hε
  refine ⟨(a : ℝ) * (2 * (h.natAbs : ℝ) + 1) * (C₀ / ε ^ 8), by positivity, ?_⟩
  intro b H hH2 c hc
  set M := a * H
  have hM_pos : 0 < M := Nat.mul_pos ha (by omega)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  set K_bad : Finset ℕ := (Finset.range M).filter (fun k =>
    ε ^ 2 / Real.log (H : ℝ) ≤ ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖)
  -- Markov bound on K_bad.card
  have hKbad_le : (K_bad.card : ℝ) ≤ C₀ / ε ^ 8 := by
    have hmarkov : (K_bad.card : ℝ) * (ε ^ 2 / Real.log (H : ℝ)) ^ 4 ≤
        ∑ k ∈ Finset.range M, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 := by
      calc (K_bad.card : ℝ) * (ε ^ 2 / Real.log (H : ℝ)) ^ 4
          = ∑ _k ∈ K_bad, (ε ^ 2 / Real.log (H : ℝ)) ^ 4 := by simp
        _ ≤ ∑ k ∈ K_bad, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 :=
            Finset.sum_le_sum (fun k hk => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hk).2 4)
        _ ≤ ∑ k ∈ Finset.range M, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have hbd : ∑ k ∈ Finset.range M, ‖S_H ε H c ((k : ℝ) / (M : ℝ))‖ ^ 4 ≤ C₀ / (Real.log (H : ℝ)) ^ 4 :=
      hC₀ H hH2 c hc
    have h4 : (K_bad.card : ℝ) * (ε ^ 8 / (Real.log (H : ℝ)) ^ 4) ≤ C₀ / (Real.log (H : ℝ)) ^ 4 := by
      have hpow4 : (ε ^ 2 / Real.log (H : ℝ)) ^ 4 = ε ^ 8 / (Real.log (H : ℝ)) ^ 4 := by ring
      rw [hpow4] at hmarkov
      exact le_trans hmarkov hbd
    have h5 : (K_bad.card : ℝ) * ε ^ 8 ≤ C₀ := by
      have hpos := pow_pos hlogH_pos 4
      have hmul : ((K_bad.card : ℝ) * (ε ^ 8 / (Real.log (H : ℝ)) ^ 4)) * (Real.log (H : ℝ)) ^ 4 ≤
          (C₀ / (Real.log (H : ℝ)) ^ 4) * (Real.log (H : ℝ)) ^ 4 := by gcongr
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      have hrew : ((K_bad.card : ℝ) * (ε ^ 8 / (Real.log (H : ℝ)) ^ 4)) * (Real.log (H : ℝ)) ^ 4 =
          (K_bad.card : ℝ) * ε ^ 8 := by field_simp
      linarith
    exact (le_div_iff₀ (pow_pos hε 8)).mpr h5
  -- Map each ξ ∈ Xi_H to a fiber indexed by (η, k) ∈ range a ×ˢ K_bad
  have hS_periodic : ∀ α : ℝ, ∀ m : ℤ, S_H ε H c (α + (m : ℝ)) = S_H ε H c α := by
    intro α m
    unfold S_H
    refine Finset.sum_congr rfl (fun p _ => ?_)
    congr 1
    unfold eChar
    rw [show 2 * Real.pi * Complex.I * (((α + (m : ℝ)) * (p : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((α * (p : ℝ) : ℝ) : ℂ) +
        (((m * (p : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let idx : ℕ → ℕ → ℕ := fun η ξ =>
    (((-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ : ℤ))) % (M : ℤ))).toNat
  have hidx_props : ∀ η ξ : ℕ,
      idx η ξ ∈ Finset.range M ∧
      S_H ε H c (-(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ)) =
        S_H ε H c ((idx η ξ : ℝ) / (M : ℝ)) := by
    intro η ξ
    set num : ℤ := -((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ : ℤ))
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hmod_nn : 0 ≤ num % (M : ℤ) := Int.emod_nonneg num hM_z.ne'
    have hmod_lt : num % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos num hM_z
    have htoNat : ((idx η ξ : ℕ) : ℤ) = num % (M : ℤ) := Int.toNat_of_nonneg hmod_nn
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    set q : ℤ := num / (M : ℤ)
    have hdiv : num = (M : ℤ) * q + (idx η ξ : ℤ) := by
      have := Int.emod_add_mul_ediv num (M : ℤ)
      linarith
    have harg : -(((b + h : ℤ) : ℝ) * (η : ℝ)) / (a : ℝ) - ((h : ℝ) * (ξ : ℝ)) / (H : ℝ) =
        (idx η ξ : ℝ) / (M : ℝ) + (q : ℝ) := by
      have ha0 : (a : ℝ) ≠ 0 := by positivity
      have hH0 : (H : ℝ) ≠ 0 := by positivity
      have hM_eq : (M : ℝ) = (a : ℝ) * (H : ℝ) := by simp only [M, Nat.cast_mul]
      have hdivR : (num : ℝ) = (M : ℝ) * (q : ℝ) + (idx η ξ : ℝ) := by exact_mod_cast hdiv
      have hnumR : (num : ℝ) = -(((b + h : ℤ) : ℝ) * (η : ℝ) * (H : ℝ) + (a : ℝ) * (h : ℝ) * (ξ : ℝ)) := by
        simp only [num]; push_cast; ring
      rw [hM_eq] at hdivR ⊢
      field_simp
      linarith
    rw [harg, hS_periodic]
  -- Cover Xi_H by union over (η, k) ∈ range a ×ˢ K_bad of {ξ ∈ range H | idx η ξ = k}
  have hcover : Xi_H a b h ε H c ⊆
      ((Finset.range a) ×ˢ K_bad).biUnion (fun ηk =>
        (Finset.range H).filter (fun ξ => idx ηk.1 ξ = ηk.2)) := by
    intro ξ hξ
    simp only [Xi_H, Finset.mem_filter] at hξ
    rcases hξ.2 with ⟨η, hη, hge⟩
    rw [Finset.mem_biUnion]
    refine ⟨(η, idx η ξ), Finset.mem_product.mpr ⟨hη, ?_⟩, Finset.mem_filter.mpr ⟨hξ.1, rfl⟩⟩
    obtain ⟨hmem, heq⟩ := hidx_props η ξ
    exact Finset.mem_filter.mpr ⟨hmem, heq ▸ hge⟩
  -- Each fiber {ξ ∈ range H | idx η ξ = k} has card <= 2 * h.natAbs + 1
  have hfiber_card : ∀ η k : ℕ,
      ((Finset.range H).filter (fun ξ => idx η ξ = k)).card ≤ 2 * h.natAbs + 1 := by
    intro η k
    set F := (Finset.range H).filter (fun ξ => idx η ξ = k)
    by_cases hF : F.Nonempty
    · rcases hF with ⟨ξ₀, hξ₀⟩
      have hξ₀' := Finset.mem_filter.mp hξ₀
      have hξ₀_lt : ξ₀ < H := Finset.mem_range.mp hξ₀'.1
      -- Map ξ ∈ F to t = (h * (ξ - ξ₀)) / H ∈ Icc (-|h|) |h|
      let g : ℕ → ℤ := fun ξ => h * ((ξ : ℤ) - (ξ₀ : ℤ)) / (H : ℤ)
      have hg_exact : ∀ ξ ∈ F, h * ((ξ : ℤ) - (ξ₀ : ℤ)) = g ξ * (H : ℤ) ∧
          g ξ ∈ Finset.Icc (-(h.natAbs : ℤ)) (h.natAbs : ℤ) := by
        intro ξ hξ
        have hξ' := Finset.mem_filter.mp hξ
        have hξ_lt : ξ < H := Finset.mem_range.mp hξ'.1
        have hidx_eq : idx η ξ = idx η ξ₀ := by rw [hξ'.2, hξ₀'.2]
        have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
        have hmod_eq : (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ : ℤ))) % (M : ℤ) =
            (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ₀ : ℤ))) % (M : ℤ) := by
          have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ : ℤ))) hM_z.ne')
          have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ₀ : ℤ))) hM_z.ne')
          have h3 : ((idx η ξ : ℕ) : ℤ) = ((idx η ξ₀ : ℕ) : ℤ) := by exact_mod_cast hidx_eq
          linarith
        have hM_dvd : (M : ℤ) ∣ ((a : ℤ) * h * ((ξ : ℤ) - (ξ₀ : ℤ))) := by
          have hsub : ((-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ₀ : ℤ))) -
              (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ : ℤ)))) =
              (a : ℤ) * h * ((ξ : ℤ) - (ξ₀ : ℤ)) := by ring
          rw [← hsub]
          refine ⟨(-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ₀ : ℤ))) / (M : ℤ) -
                  (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ : ℤ))) / (M : ℤ), ?_⟩
          have h1 := Int.emod_add_mul_ediv (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ₀ : ℤ))) (M : ℤ)
          have h2 := Int.emod_add_mul_ediv (-((b + h) * (η : ℤ) * (H : ℤ) + (a : ℤ) * h * (ξ : ℤ))) (M : ℤ)
          linarith
        have hH_dvd : (H : ℤ) ∣ (h * ((ξ : ℤ) - (ξ₀ : ℤ))) := by
          rcases hM_dvd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have hM_cast : (M : ℤ) = (a : ℤ) * (H : ℤ) := by simp only [M, Nat.cast_mul]
          rw [hM_cast] at ht
          have ha0 : (a : ℤ) ≠ 0 := by omega
          exact mul_left_cancel₀ ha0 (by linarith)
        have hmul_eq : h * ((ξ : ℤ) - (ξ₀ : ℤ)) = g ξ * (H : ℤ) := by
          simp only [g]
          exact (Int.ediv_mul_cancel hH_dvd).symm
        refine ⟨hmul_eq, ?_⟩
        rw [Finset.mem_Icc]
        have habs_diff : |(ξ : ℤ) - (ξ₀ : ℤ)| ≤ (H : ℤ) := by rw [abs_le]; constructor <;> omega
        have habs_prod : |g ξ| * (H : ℤ) ≤ (h.natAbs : ℤ) * (H : ℤ) := by
          have h1 : |h * ((ξ : ℤ) - (ξ₀ : ℤ))| = |g ξ| * (H : ℤ) := by
            rw [hmul_eq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (H : ℤ))]
          rw [← h1, abs_mul]
          have hh_abs : |h| = (h.natAbs : ℤ) := Int.abs_eq_natAbs h
          rw [hh_abs]
          exact mul_le_mul_of_nonneg_left habs_diff (Nat.cast_nonneg _)
        have habs_g : |g ξ| ≤ (h.natAbs : ℤ) := by nlinarith [show (0 : ℤ) < (H : ℤ) by omega]
        exact abs_le.mp habs_g
      have hcard_le : F.card ≤ (Finset.Icc (-(h.natAbs : ℤ)) (h.natAbs : ℤ)).card := by
        refine Finset.card_le_card_of_injOn g (fun ξ hξ => (hg_exact ξ hξ).2) ?_
        intro ξ₁ hξ₁ ξ₂ hξ₂ heq
        have h1 := (hg_exact ξ₁ hξ₁).1
        have h2 := (hg_exact ξ₂ hξ₂).1
        rw [heq] at h1
        have h3 : h * ((ξ₁ : ℤ) - (ξ₀ : ℤ)) = h * ((ξ₂ : ℤ) - (ξ₀ : ℤ)) := h1.trans h2.symm
        have h4 : (ξ₁ : ℤ) - (ξ₀ : ℤ) = (ξ₂ : ℤ) - (ξ₀ : ℤ) := mul_left_cancel₀ hh h3
        omega
      have hIcc : (Finset.Icc (-(h.natAbs : ℤ)) (h.natAbs : ℤ)).card = 2 * h.natAbs + 1 := by
        rw [Int.card_Icc]; omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]; omega
  -- Combine hcover, hfiber_card, hKbad_le!
  have hcard_nat : (Xi_H a b h ε H c).card ≤ a * K_bad.card * (2 * h.natAbs + 1) := by
    calc (Xi_H a b h ε H c).card
        ≤ (((Finset.range a) ×ˢ K_bad).biUnion (fun ηk =>
            (Finset.range H).filter (fun ξ => idx ηk.1 ξ = ηk.2))).card := Finset.card_le_card hcover
      _ ≤ ∑ ηk ∈ (Finset.range a) ×ˢ K_bad,
            ((Finset.range H).filter (fun ξ => idx ηk.1 ξ = ηk.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ηk ∈ (Finset.range a) ×ˢ K_bad, (2 * h.natAbs + 1) :=
            Finset.sum_le_sum (fun ηk _ => hfiber_card ηk.1 ηk.2)
      _ = ((Finset.range a) ×ˢ K_bad).card * (2 * h.natAbs + 1) := by simp
      _ = a * K_bad.card * (2 * h.natAbs + 1) := by simp
  have hcard_R : ((Xi_H a b h ε H c).card : ℝ) ≤ (a : ℝ) * (K_bad.card : ℝ) * (2 * (h.natAbs : ℝ) + 1) := by
    exact_mod_cast hcard_nat
  calc ((Xi_H a b h ε H c).card : ℝ)
      ≤ (a : ℝ) * (K_bad.card : ℝ) * (2 * (h.natAbs : ℝ) + 1) := hcard_R
    _ = (a : ℝ) * (2 * (h.natAbs : ℝ) + 1) * (K_bad.card : ℝ) := by ring
    _ ≤ (a : ℝ) * (2 * (h.natAbs : ℝ) + 1) * (C₀ / ε ^ 8) := by gcongr

-- ============================================================================

-- Part 8: Weight Asymptotic (claim_20) and Proposition 2.6 (claim_7)

-- ============================================================================

theorem prove_claim_20_helper
    (harmonic_lower : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      Real.log (((b : ℝ) + 1) / (a : ℝ)) ≤ ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ))
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (x_omega_props : ∀ {A x ω : ℝ}, 1 ≤ A → A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
      1 < x ∧ 1 ≤ Real.log x ∧ Real.log x ≤ x / ω ∧
        Real.log A ≤ Real.log ω ∧ Real.log A ≤ Real.log x ∧ Real.log A ≤ x / ω)
    (logInterval_eq_Icc : ∀ {x ω : ℝ}, 1 ≤ x / ω → 0 ≤ x →
      logInterval x ω = Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊) :
    claim_20 := by
  intro δ hδ
  set B : ℝ := max 4 (2 / δ)
  refine ⟨Real.exp B, ?_, ?_⟩
  · have hB0 : 0 ≤ B := le_trans (by norm_num) (le_max_left _ _)
    have := Real.add_one_le_exp B
    linarith
  intro A hA x ω hAω hωx hxlog
  have hB4 : 4 ≤ B := le_max_left _ _
  have hBδ : 2 / δ ≤ B := le_max_right _ _
  have hA1 : 1 ≤ A := by
    have := Real.add_one_le_exp B
    linarith [Real.exp_le_exp.mpr hB4, show (0 : ℝ) ≤ B by linarith]
  obtain ⟨hx_gt1, hlogx_ge1, hxdiv, hlogA_ω, _, hlogA_xω⟩ := x_omega_props hA1 hAω hωx hxlog
  have hlogA_geB : B ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos B) hA
    rwa [Real.log_exp] at this
  have hlogω_geB : B ≤ Real.log ω := le_trans hlogA_geB hlogA_ω
  have hlogω_ge4 : 4 ≤ Real.log ω := le_trans hB4 hlogω_geB
  have hxω_ge4 : 4 ≤ x / ω := le_trans hB4 (le_trans hlogA_geB hlogA_xω)
  have hω_pos : 0 < ω := by linarith
  have hω_ge4 : 4 ≤ ω := by
    have := Real.add_one_le_exp (4 : ℝ)
    have h4 : Real.exp 4 ≤ A := le_trans (Real.exp_le_exp.mpr hB4) hA
    linarith
  have hle_Icc : ⌊x / ω⌋₊ + 1 ≤ ⌊x⌋₊ := by
    have hfl1 : (⌊x / ω⌋₊ : ℝ) ≤ x / ω := Nat.floor_le (by linarith)
    have hdiff : (⌊x / ω⌋₊ : ℝ) + 1 ≤ x := by
      have : x / ω ≤ x / 4 := by gcongr
      linarith
    exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hdiff)
  have hW_eq : logWeight x ω = ∑ n ∈ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight
    rw [logInterval_eq_Icc (by linarith) (by linarith)]
  rw [hW_eq]
  -- Lower bound: log ω - 1 <= logWeight x ω
  have hlow_final : Real.log ω - 1 ≤ ∑ n ∈ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := by
    have hlow := harmonic_lower (a := ⌊x / ω⌋₊ + 1) (b := ⌊x⌋₊) (by omega) hle_Icc
    have hnum : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hden : ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ x / ω + 1 := by
      push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ x / ω by linarith)]
    have hratio : x / (x / ω + 1) ≤ (((⌊x⌋₊ : ℝ) + 1) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ)) := by gcongr
    have hlog_step : Real.log ω - 1 ≤ Real.log (x / (x / ω + 1)) := by
      have hrew : x / (x / ω + 1) = ω / (1 + ω / x) := by
        have hx0 : x ≠ 0 := by linarith
        have hω0 : ω ≠ 0 := by linarith
        field_simp
      rw [hrew, Real.log_div (by positivity) (by positivity)]
      have hωx : ω / x ≤ 1 := (div_le_one (by linarith)).mpr (le_trans hωx hxlog)
      have h1log : Real.log (1 + ω / x) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ω / x by positivity)
        linarith
      linarith
    exact le_trans hlog_step (le_trans (Real.log_le_log (by positivity) hratio) hlow)
  -- Upper bound: logWeight x ω <= log ω + 1
  have hup_final : ∑ n ∈ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (n : ℝ) ≤ Real.log ω + 1 := by
    have hup := harmonic_upper (a := ⌊x / ω⌋₊ + 1) (b := ⌊x⌋₊) (by omega) hle_Icc
    have hnum : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hden : x / ω < ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (x / ω)
    have hratio : (⌊x⌋₊ : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ ω := by
      have h1 : (⌊x⌋₊ : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ x / (x / ω) := by gcongr
      have hx0 : x ≠ 0 := by linarith
      have hω0 : ω ≠ 0 := by linarith
      have h2 : x / (x / ω) = ω := by field_simp
      linarith
    have hlog_le : Real.log ((⌊x⌋₊ : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.log ω :=
      Real.log_le_log (by
        have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
          have : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by push_cast; linarith)
          exact_mod_cast this
        positivity) hratio
    have hinv_le : (1 : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ ⌊x / ω⌋₊ + 1 by omega)) (by positivity)
    linarith
  have h2_le : (2 : ℝ) ≤ δ * Real.log ω := by
    have h1 := (div_le_iff₀ hδ).mp (le_trans hBδ hlogω_geB)
    linarith
  rw [abs_le]
  constructor <;> linarith

-- Helpers for logExpect linearity and bounds
theorem logExpect_add (x ω : ℝ) (f g : ℕ → ℂ) :
    logExpect x ω (fun n => f n + g n) = logExpect x ω f + logExpect x ω g := by
  unfold logExpect
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl (fun n _ => by ring)

theorem logExpect_sub (x ω : ℝ) (f g : ℕ → ℂ) :
    logExpect x ω (fun n => f n - g n) = logExpect x ω f - logExpect x ω g := by
  unfold logExpect
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl (fun n _ => by ring)

theorem logExpect_const_mul (x ω : ℝ) (c : ℂ) (f : ℕ → ℂ) :
    logExpect x ω (fun n => c * f n) = c * logExpect x ω f := by
  unfold logExpect
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl (fun n _ => by ring)

theorem logExpect_finset_sum {ι : Type*} (x ω : ℝ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    logExpect x ω (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, logExpect x ω (f i) := by
  unfold logExpect
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem logExpect_congr (x ω : ℝ) {f g : ℕ → ℂ} (hfg : ∀ n ∈ logInterval x ω, f n = g n) :
    logExpect x ω f = logExpect x ω g := by
  unfold logExpect
  congr 1
  exact Finset.sum_congr rfl (fun n hn => by rw [hfg n hn])

theorem norm_logExpect_le_logProb (x ω : ℝ) (hW : 0 < logWeight x ω) (P : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n ∈ logInterval x ω, P n → ‖f n‖ ≤ 1) :
    ‖logExpect x ω (fun n => if P n then f n else 0)‖ ≤ logProb x ω P := by
  unfold logExpect logProb
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW]
  gcongr
  calc ‖∑ n ∈ logInterval x ω, (((1 : ℝ) / (n : ℝ)) : ℂ) * (if P n then f n else 0)‖
      ≤ ∑ n ∈ logInterval x ω, ‖(((1 : ℝ) / (n : ℝ)) : ℂ) * (if P n then f n else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ logInterval x ω, (if P n then (1 : ℝ) / (n : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          positivity
        split_ifs with hP
        · rw [norm_mul, norm_div]
          simp only [Complex.ofReal_one, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
          exact mul_le_of_le_one_right (by positivity) (hf n hn hP)
        · simp
    _ = ∑ n ∈ (logInterval x ω).filter (fun n => P n), (1 : ℝ) / (n : ℝ) :=
        (Finset.sum_filter _ _).symm

set_option maxHeartbeats 800000 in
theorem prove_claim_7_helper
    (x_omega_props : ∀ {A x ω : ℝ}, 1 ≤ A → A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
      1 < x ∧ 1 ≤ Real.log x ∧ Real.log x ≤ x / ω ∧
        Real.log A ≤ Real.log ω ∧ Real.log A ≤ Real.log x ∧ Real.log A ≤ x / ω)
    (logWeight_ge_half_log : ∀ {A x ω : ℝ}, Real.exp 4 ≤ A → A ≤ ω →
      ω ≤ x / Real.log x → x / Real.log x ≤ x →
      (1 / 2) * Real.log ω ≤ logWeight x ω ∧ (1 / 2) * Real.log A ≤ logWeight x ω ∧
        2 ≤ logWeight x ω)
    (affine_invariance_expect :
      ∀ H_plus : ℕ, 1 ≤ H_plus → ∀ M : ℝ, 0 ≤ M → ∀ δ : ℝ, 0 < δ →
        ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
          ∀ x ω : ℝ, A ≤ ω → ω ≤ x / Real.log x → x / Real.log x ≤ x →
            ∀ q : ℕ, 1 ≤ q → q ≤ H_plus →
              ∀ r : ℤ, |r| ≤ (H_plus : ℤ) →
                ∀ X : ℤ → ℂ, (∀ m : ℤ, ‖X m‖ ≤ M) →
                  ‖logExpect x ω (fun n => if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then X (n : ℤ) else 0) -
                    (1 / (q : ℂ)) * logExpect x ω (fun n => X ((q : ℤ) * (n : ℤ) + r))‖ ≤ δ)
    (primesInterval_card_le : ∀ {ε : ℝ} {H : ℕ}, 0 < ε → 4 ≤ H → 4 / ε ^ 4 ≤ (H : ℝ) →
      ((primesInterval ε H).card : ℝ) ≤ 4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ))
    (sum_inv_primesInterval_le : ∀ {ε : ℝ} {H : ℕ}, 0 < ε → 4 ≤ H → 4 / ε ^ 4 ≤ (H : ℝ) →
      ∑ p ∈ primesInterval ε H, (1 : ℝ) / (p : ℝ) ≤ 8 / Real.log (H : ℝ))
    (dyadic_prime_recip_lower : ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      1 / (10 * Real.log X) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p : ℕ => p.Prime ∧ X / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X),
          (1 : ℝ) / (p : ℝ)) :
    claim_7 := by
  obtain ⟨X₀, hX₀4, hdyadic⟩ := dyadic_prime_recip_lower
  intro a ha b h hh c₀ hc₀
  refine ⟨c₀ / 40, by positivity, min 1 (c₀ / (400 * ((h.natAbs : ℝ) + 1))), by positivity, ?_⟩
  intro ε hε hε_le
  have hε1 : ε ≤ 1 := le_trans hε_le (min_le_left _ _)
  have hεc : ε ≤ c₀ / (400 * ((h.natAbs : ℝ) + 1)) := le_trans hε_le (min_le_right _ _)
  -- Choose H_minus₀ large enough so that:
  -- 1) H >= 4, 4 / ε^4 <= H, X₀ / ε^2 <= H
  -- 2) ε^2 / 2 * H > a (so every p ∈ P_H satisfies p > a, hence Coprime a p)
  -- 3) 2 * a^2 <= (c₀ * ε / 4) * H (so Q(s) fluctuation error is <= (1/4) * main term)
  set H_minus₀ : ℕ :=
    max 4 (max (Nat.ceil (4 / ε ^ 4) + 1)
      (max (Nat.ceil (X₀ / ε ^ 2) + 1)
        (max (Nat.ceil (2 * ((a : ℝ) + 1) / ε ^ 2) + 1)
          (Nat.ceil (640 * (a : ℝ) ^ 2 / (c₀ * ε)) + 1))))
  refine ⟨H_minus₀, by omega, ?_⟩
  intro H_minus hHm H_plus hHmp
  have hHp_ge1 : 1 ≤ H_plus + a + 2 := by omega
  -- Error budget δ for affine_invariance_expect:
  -- We apply it at scale H_plus + a + 2 with bound M = H_plus + 1
  set δ : ℝ := (c₀ * ε) / (1000 * ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) ^ 3 * ((h.natAbs : ℝ) + 1) *
      (Real.log ((H_plus : ℝ) + 2) + 1))
  have hδ_pos : 0 < δ := by
    have : 0 ≤ Real.log ((H_plus : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (H_plus : ℝ) by positivity])
    positivity
  obtain ⟨A₁, hA₁1, haff⟩ := affine_invariance_expect (H_plus + a + 2) hHp_ge1 ((H_plus : ℝ) + 1) (by positivity) δ hδ_pos
  set B_pos : ℝ := max 4 ((2 : ℝ) * ((h.natAbs : ℝ) + 1) * ((H_plus : ℝ) + 2) + 2 * (a : ℝ) + 4)
  refine ⟨max A₁ (Real.exp B_pos), le_trans hA₁1 (le_max_left _ _), ?_⟩
  intro A hA x ω hAω hωx hxlog H hHmH hHHp g₁ g₂ hg₁ hg₂ hgnorm hX_lb
  have hA_A1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA_exp : Real.exp B_pos ≤ A := le_trans (le_max_right _ _) hA
  have hA1 : 1 ≤ A := le_trans hA₁1 hA_A1
  have hA_exp4 : Real.exp 4 ≤ A := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hA_exp
  obtain ⟨hx_gt1, hlogx_ge1, hxdiv, hlogA_ω, _, hlogA_xω⟩ := x_omega_props hA1 hAω hωx hxlog
  have hW_pos : 0 < logWeight x ω := by
    have := (logWeight_ge_half_log hA_exp4 hAω hωx hxlog).2.2
    linarith
  have hlogProb_mod_le : ∀ q : ℕ, 1 ≤ q → q ≤ H_plus + a + 2 → ∀ r : ℤ, |r| ≤ (H_plus + a + 2 : ℤ) →
      logProb x ω (fun n => ((n : ℤ) ≡ r [ZMOD (q : ℤ)])) ≤ 1 / (q : ℝ) + δ := by
    intro q hq1 hqH r hr
    have haff_q := haff A hA_A1 x ω hAω hωx hxlog q hq1 hqH r hr
      (fun _ => (1 : ℂ)) (fun _ => by simp)
    have hE1 : logExpect x ω (fun _ => (1 : ℂ)) = 1 := by
      unfold logExpect
      have hnum : (∑ n ∈ logInterval x ω, (((1 : ℝ) / (n : ℝ)) : ℂ) * (1 : ℂ)) = (logWeight x ω : ℂ) := by
        unfold logWeight; rw [Complex.ofReal_sum]; simp
      rw [hnum]
      exact div_self (Complex.ofReal_ne_zero.mpr hW_pos.ne')
    have hEq : logExpect x ω (fun n => if ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) then (1 : ℂ) else 0) =
        ((logProb x ω (fun n => ((n : ℤ) ≡ r [ZMOD (q : ℤ)])) : ℝ) : ℂ) := by
      unfold logExpect logProb
      rw [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl (fun n _ => by by_cases hmod : ((n : ℤ) ≡ r [ZMOD (q : ℤ)]) <;> simp [hmod])
    rw [hE1, mul_one, hEq] at haff_q
    have hnorm_sub : ‖(((logProb x ω (fun n => ((n : ℤ) ≡ r [ZMOD (q : ℤ)])) : ℝ) - 1 / (q : ℝ) : ℝ) : ℂ)‖ ≤ δ := by
      convert haff_q using 2; push_cast; ring
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm_sub
    linarith only [hnorm_sub.2]
  have hlogA_geB : B_pos ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos B_pos) hA_exp
    rwa [Real.log_exp] at this
  have hxω_geB : B_pos ≤ x / ω := le_trans hlogA_geB hlogA_xω
  -- Every n ∈ logInterval x ω is large enough that n + h >= 1, n + j + p*h >= 1, etc.
  have hn_large : ∀ n ∈ logInterval x ω,
      (2 : ℝ) * ((h.natAbs : ℝ) + 1) * ((H_plus : ℝ) + 2) + 2 * (a : ℝ) + 4 < (n : ℝ) := by
    intro n hn
    have hgt : x / ω < (n : ℝ) := (Finset.mem_filter.mp hn).2.1
    have hB2 : (2 : ℝ) * ((h.natAbs : ℝ) + 1) * ((H_plus : ℝ) + 2) + 2 * (a : ℝ) + 4 ≤ B_pos :=
      le_max_right _ _
    linarith only [hgt, hxω_geB, hB2]
  have hn_shift_pos : ∀ n ∈ logInterval x ω, ∀ p : ℕ, p ≤ H_plus → ∀ k : ℕ,
      (1 : ℤ) ≤ (n : ℤ) + (k : ℤ) + (p : ℤ) * h ∧
      (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + (k : ℤ) + (p : ℤ) * h := by
    intro n hn p hpH k
    have hnl := hn_large n hn
    have hph : |((p : ℤ) * h)| ≤ (H_plus : ℤ) * (h.natAbs : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p), Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpH) (Nat.cast_nonneg _)
    have hphR : -((H_plus : ℝ) * (h.natAbs : ℝ)) ≤ ((p : ℤ) * h : ℝ) := by
      exact_mod_cast (abs_le.mp hph).1
    have h1 : (0 : ℝ) ≤ (h.natAbs : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (H_plus : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hpos1R : (1 : ℝ) ≤ (n : ℝ) + (k : ℝ) + ((p : ℤ) * h : ℝ) := by
      nlinarith only [hnl, hphR, h1, h2, h3, h4]
    have hpos2R : (1 : ℝ) ≤ (a : ℝ) * (n : ℝ) + (k : ℝ) + ((p : ℤ) * h : ℝ) := by
      nlinarith only [hnl, hphR, h1, h2, h3, h4, ha1R, hn_nn]
    exact ⟨by exact_mod_cast hpos1R, by exact_mod_cast hpos2R⟩
  -- Basic facts about H and primesInterval ε H
  have hH4 : 4 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hH_4eps : 4 / ε ^ 4 ≤ (H : ℝ) := by
    have : Nat.ceil (4 / ε ^ 4) ≤ H := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hH_X0 : X₀ ≤ ε ^ 2 * (H : ℝ) := by
    have h1 : X₀ / ε ^ 2 ≤ (H : ℝ) := by
      have : Nat.ceil (X₀ / ε ^ 2) ≤ H := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have := (div_le_iff₀ (sq_pos_of_pos hε)).mp h1
    linarith
  have hH_a : 2 * ((a : ℝ) + 1) ≤ ε ^ 2 * (H : ℝ) := by
    have h1 : 2 * ((a : ℝ) + 1) / ε ^ 2 ≤ (H : ℝ) := by
      have : Nat.ceil (2 * ((a : ℝ) + 1) / ε ^ 2) ≤ H := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have := (div_le_iff₀ (sq_pos_of_pos hε)).mp h1
    linarith
  have hH_fluct : 640 * (a : ℝ) ^ 2 ≤ c₀ * ε * (H : ℝ) := by
    have h1 : 640 * (a : ℝ) ^ 2 / (c₀ * ε) ≤ (H : ℝ) := by
      have : Nat.ceil (640 * (a : ℝ) ^ 2 / (c₀ * ε)) ≤ H := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have := (div_le_iff₀ (by positivity : 0 < c₀ * ε)).mp h1
    linarith
  set PH := primesInterval ε H
  have hp_props : ∀ p ∈ PH, p.Prime ∧ a < p ∧ p ≤ H ∧ Nat.Coprime a p := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hpP := hmem.2.1
    have hp_lo := hmem.2.2.1
    have hp_hi := hmem.2.2.2
    have ha_lt_p : a < p := by
      have : (a : ℝ) + 1 ≤ (p : ℝ) := by linarith
      have : (a : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast this
    have hp_leH : p ≤ H := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have : (p : ℝ) ≤ (H : ℝ) := by nlinarith
      exact_mod_cast this
    have hcop : Nat.Coprime a p := (hpP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ha_lt_p)).symm
    exact ⟨hpP, ha_lt_p, hp_leH, hcop⟩
  -- Lower bound on sum_{p ∈ PH} 1/p >= 1 / (10 * log H)
  have hsum_inv_ge : 1 / (10 * Real.log (H : ℝ)) ≤ ∑ p ∈ PH, (1 : ℝ) / (p : ℝ) := by
    have hdy := hdyadic (ε ^ 2 * (H : ℝ)) hH_X0
    have hset_eq : (Finset.Icc 1 ⌊ε ^ 2 * (H : ℝ)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ ε ^ 2 * (H : ℝ) / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * (H : ℝ)) = PH := by
      ext p; simp only [PH, primesInterval, Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, by linarith, h4⟩
    rw [hset_eq] at hdy
    have hlog_le : Real.log (ε ^ 2 * (H : ℝ)) ≤ Real.log (H : ℝ) := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hlog_epsH_pos : 0 < Real.log (ε ^ 2 * (H : ℝ)) :=
      Real.log_pos (by linarith)
    calc 1 / (10 * Real.log (H : ℝ))
        ≤ 1 / (10 * Real.log (ε ^ 2 * (H : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ ∑ p ∈ PH, (1 : ℝ) / (p : ℝ) := hdy
  have hsum_inv_le : ∑ p ∈ PH, (1 : ℝ) / (p : ℝ) ≤ 8 / Real.log (H : ℝ) :=
    sum_inv_primesInterval_le hε hH4 hH_4eps
  have hPH_card_le : (PH.card : ℝ) ≤ 4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) :=
    primesInterval_card_le hε hH4 hH_4eps
  -- Let X_corr = E[1_{n ≡ b (a)} g₁(n) g₂(n+h)]
  set X_corr : ℂ := logExpect x ω (fun n =>
    if ((n : ℤ) ≡ b [ZMOD (a : ℤ)]) then g₁ n * g₂ (Int.toNat ((n : ℤ) + h)) else 0)
  set c : ℕ → ℂ := fun p => star (g₁ p) * star (g₂ p)
  have hc_norm : ∀ p ∈ PH, ‖c p‖ = 1 := by
    intro p hp
    have hp1 := (hp_props p hp).1.one_le
    simp only [c, norm_mul, norm_star, (hgnorm p hp1).1, (hgnorm p hp1).2, mul_one]
  -- Step 1: For each p ∈ PH and j ∈ Icc 1 H:
  -- ‖E[c p * 1_{n+j ≡ pb (ap)} g₁(n+j) g₂(n+j+ph)] - (1/p) * X_corr‖ <= δ
  have htoc : ∀ p ∈ PH, ∀ j ∈ Finset.Icc 1 H,
      ‖logExpect x ω (fun n =>
        if ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        then c p * g₁ (n + j) * g₂ (Int.toNat ((n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0) -
        (1 / (p : ℂ)) * X_corr‖ ≤ δ := by
    intro p hp j hj
    obtain ⟨hpP, ha_lt_p, hp_leH, hcop⟩ := hp_props p hp
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjH : j ≤ H := (Finset.mem_Icc.mp hj).2
    let Xj : ℤ → ℂ := fun m =>
      if (1 ≤ m + (j : ℤ) ∧ 1 ≤ m + (j : ℤ) + (p : ℤ) * h ∧
          (m + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]))
      then c p * g₁ (Int.toNat (m + (j : ℤ))) * g₂ (Int.toNat (m + (j : ℤ) + (p : ℤ) * h))
      else 0
    have hXj_bd : ∀ m : ℤ, ‖Xj m‖ ≤ (H_plus : ℝ) + 1 := by
      intro m
      dsimp only [Xj]
      split_ifs with hm
      · have h1 : 1 ≤ Int.toNat (m + (j : ℤ)) := by omega
        have h2 : 1 ≤ Int.toNat (m + (j : ℤ) + (p : ℤ) * h) := by omega
        rw [norm_mul, norm_mul, hc_norm p hp, (hgnorm _ h1).1, (hgnorm _ h2).2, mul_one, mul_one]
        linarith [show (0 : ℝ) ≤ (H_plus : ℝ) by positivity]
      · simp; positivity
    have haff1 := haff A hA_A1 x ω hAω hωx hxlog p hpP.one_le (by omega) (-(j : ℤ))
      (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]; exact_mod_cast (show j ≤ H_plus + a + 2 by omega))
      Xj hXj_bd
    -- Identify LHS of haff1 with E[1_{n+j ≡ pb (ap)} c p g₁(n+j) g₂(n+j+ph)]
    have hlhs_eq : logExpect x ω (fun n => if ((n : ℤ) ≡ -(j : ℤ) [ZMOD (p : ℤ)]) then Xj (n : ℤ) else 0) =
        logExpect x ω (fun n =>
          if ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
          then c p * g₁ (n + j) * g₂ (Int.toNat ((n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0) := by
      refine logExpect_congr x ω (fun n hn => ?_)
      have hnl := hn_large n hn
      have hpos1 : (1 : ℤ) ≤ (n : ℤ) + (j : ℤ) := by omega
      have hpos2 : (1 : ℤ) ≤ (n : ℤ) + (j : ℤ) + (p : ℤ) * h :=
        (hn_shift_pos n hn p (by omega) j).1
      have hmod_iff : ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ↔
          ((n : ℤ) ≡ -(j : ℤ) [ZMOD (p : ℤ)]) ∧ ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) := by
        simp only [Int.modEq_iff_dvd]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨⟨k * (a : ℤ) - b, by linarith only [hk]⟩, ⟨k * (p : ℤ), by linarith only [hk]⟩⟩
        · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
          have hd_p : (p : ℤ) ∣ ((p : ℤ) * b - ((n : ℤ) + (j : ℤ))) :=
            ⟨b + k1, by linarith only [hk1]⟩
          have hd_a : (a : ℤ) ∣ ((p : ℤ) * b - ((n : ℤ) + (j : ℤ))) := ⟨k2, hk2⟩
          have hcopZ : IsCoprime (a : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
          exact hcopZ.mul_dvd hd_a hd_p
      have htoNat1 : Int.toNat ((n : ℤ) + (j : ℤ)) = n + j := by omega
      dsimp only [Xj]
      by_cases hmod : ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
      · obtain ⟨hmp, hma⟩ := hmod_iff.mp hmod
        rw [if_pos hmod, if_pos hmp, if_pos ⟨hpos1, hpos2, hma⟩, htoNat1]
      · rw [if_neg hmod]
        by_cases hmp : ((n : ℤ) ≡ -(j : ℤ) [ZMOD (p : ℤ)])
        · rw [if_pos hmp, if_neg]
          rintro ⟨_, _, hma⟩
          exact hmod (hmod_iff.mpr ⟨hmp, hma⟩)
        · rw [if_neg hmp]
    -- Identify RHS of haff1 with (1 / p) * X_corr
    have hrhs_eq : logExpect x ω (fun n => Xj ((p : ℤ) * (n : ℤ) + -(j : ℤ))) = X_corr := by
      refine logExpect_congr x ω (fun n hn => ?_)
      have hnl := hn_large n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnh_pos : (1 : ℤ) ≤ (n : ℤ) + h := by
        have hh_le : -(h.natAbs : ℤ) ≤ h := (abs_le.mp (le_of_eq (Int.abs_eq_natAbs h))).1
        have hhR : -((h.natAbs : ℝ)) ≤ (h : ℝ) := by exact_mod_cast hh_le
        have : (1 : ℝ) ≤ (n : ℝ) + (h : ℝ) := by
          have h1 : (0 : ℝ) ≤ (h.natAbs : ℝ) := Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ (H_plus : ℝ) := Nat.cast_nonneg _
          have h3 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast this
      have hsimp : (p : ℤ) * (n : ℤ) + -(j : ℤ) + (j : ℤ) = (p : ℤ) * (n : ℤ) := by ring
      have hpos1 : (1 : ℤ) ≤ (p : ℤ) * (n : ℤ) := by nlinarith [show (1 : ℤ) ≤ (p : ℤ) by exact_mod_cast hpP.one_le]
      have hpos2 : (1 : ℤ) ≤ (p : ℤ) * (n : ℤ) + (p : ℤ) * h := by
        have : (p : ℤ) * (n : ℤ) + (p : ℤ) * h = (p : ℤ) * ((n : ℤ) + h) := by ring
        rw [this]; nlinarith [show (1 : ℤ) ≤ (p : ℤ) by exact_mod_cast hpP.one_le]
      have hmod_a : ((p : ℤ) * (n : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ)]) ↔ ((n : ℤ) ≡ b [ZMOD (a : ℤ)]) := by
        simp only [Int.modEq_iff_dvd]
        constructor
        · intro hdvd
          have : (a : ℤ) ∣ (p : ℤ) * (b - (n : ℤ)) := by
            have heq : (p : ℤ) * (b - (n : ℤ)) = (p : ℤ) * b - (p : ℤ) * (n : ℤ) := by ring
            rwa [heq]
          exact (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left this
        · rintro ⟨k, hk⟩
          exact ⟨(p : ℤ) * k, by linear_combination (p : ℤ) * hk⟩
      dsimp only [Xj]
      rw [hsimp]
      by_cases hmb : ((n : ℤ) ≡ b [ZMOD (a : ℤ)])
      · rw [if_pos hmb, if_pos ⟨hpos1, hpos2, hmod_a.mpr hmb⟩]
        have htoNat1 : Int.toNat ((p : ℤ) * (n : ℤ)) = p * n := by
          have : ((p * n : ℕ) : ℤ) = (p : ℤ) * (n : ℤ) := by push_cast; rfl
          rw [← this, Int.toNat_natCast]
        have htoNat2 : Int.toNat ((p : ℤ) * (n : ℤ) + (p : ℤ) * h) = p * Int.toNat ((n : ℤ) + h) := by
          have h1 : (p : ℤ) * (n : ℤ) + (p : ℤ) * h = (p : ℤ) * ((n : ℤ) + h) := by ring
          have h2 : (((p * Int.toNat ((n : ℤ) + h) : ℕ) : ℤ)) = (p : ℤ) * ((n : ℤ) + h) := by
            push_cast; rw [Int.toNat_of_nonneg (by omega)]
          rw [h1, ← h2, Int.toNat_natCast]
        rw [htoNat1, htoNat2, hg₁.2 p n hpP.one_le hn1, hg₂.2 p _ hpP.one_le (by omega)]
        have hunit : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := by
          intro z hz
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
          norm_num
        have hu1 := hunit (g₁ p) (hgnorm p hpP.one_le).1
        have hu2 := hunit (g₂ p) (hgnorm p hpP.one_le).2
        simp only [c]
        calc star (g₁ p) * star (g₂ p) * (g₁ p * g₁ n) * (g₂ p * g₂ (Int.toNat ((n : ℤ) + h)))
            = (star (g₁ p) * g₁ p) * (star (g₂ p) * g₂ p) * (g₁ n * g₂ (Int.toNat ((n : ℤ) + h))) := by ring
          _ = g₁ n * g₂ (Int.toNat ((n : ℤ) + h)) := by rw [hu1, hu2, one_mul, one_mul]
      · rw [if_neg hmb, if_neg]
        rintro ⟨_, _, hm⟩; exact hmb (hmod_a.mp hm)
    rwa [hlhs_eq, hrhs_eq] at haff1
  -- Step 2: For each p ∈ PH, bound ‖E[1_{n ≡ 0 (a)} ∑_{j=1}^H 1_{n+j ≡ pb (ap)} c_p g₁(n+j) g₂(n+j+ph)] - (H/(a*p)) X_corr‖
  let Q : ℕ → ℕ → ℂ := fun p s =>
    logExpect x ω (fun n =>
      if ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)]) then
        ∑ j ∈ Finset.Icc 1 H,
          if ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
          then c p * g₁ (n + j) * g₂ (Int.toNat ((n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0
      else 0)
  have hQ_step : ∀ p ∈ PH, ∀ s : ℕ, s < a →
      ‖Q p (s + 1) - Q p s‖ ≤ 2 / (p : ℝ) + 3 * δ := by
    intro p hp s hs
    obtain ⟨hpP, ha_lt_p, hp_leH, hcop⟩ := hp_props p hp
    -- Apply affine invariance (q = 1, r = 1) to Q p (s + 1)
    let Ys : ℤ → ℂ := fun m =>
      if ((m : ℤ) ≡ ((s + 1 : ℕ) : ℤ) [ZMOD (a : ℤ)]) then
        ∑ j ∈ Finset.Icc 1 H,
          if (1 ≤ m + (j : ℤ) ∧ 1 ≤ m + (j : ℤ) + (p : ℤ) * h ∧
              (m + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]))
          then c p * g₁ (Int.toNat (m + (j : ℤ))) * g₂ (Int.toNat (m + (j : ℤ) + (p : ℤ) * h)) else 0
      else 0
    have hYs_bd : ∀ m : ℤ, ‖Ys m‖ ≤ (H_plus : ℝ) + 1 := by
      intro m
      dsimp only [Ys]
      split_ifs
      · calc ‖∑ j ∈ Finset.Icc 1 H, _‖
            ≤ ∑ j ∈ Finset.Icc 1 H, ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.Icc 1 H, (1 : ℝ) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              split_ifs with hm
              · rw [norm_mul, norm_mul, hc_norm p hp, (hgnorm _ (by omega)).1, (hgnorm _ (by omega)).2, mul_one, mul_one]
              · simp
          _ = (H : ℝ) := by simp
          _ ≤ (H_plus : ℝ) + 1 := by linarith [show (H : ℝ) ≤ (H_plus : ℝ) by exact_mod_cast hHHp]
      · simp; positivity
    have haff_shift := haff A hA_A1 x ω hAω hωx hxlog 1 le_rfl (by omega) 1
      (by norm_num; exact_mod_cast hHp_ge1) Ys hYs_bd
    have hlhs_Q : logExpect x ω (fun n => if ((n : ℤ) ≡ 1 [ZMOD (1 : ℤ)]) then Ys (n : ℤ) else 0) = Q p (s + 1) := by
      refine logExpect_congr x ω (fun n hn => ?_)
      have hnl := hn_large n hn
      have hmod1 : ((n : ℤ) ≡ 1 [ZMOD (1 : ℤ)]) := Int.modEq_one
      rw [if_pos hmod1]
      dsimp only [Ys]
      split_ifs with hms
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hjH := (Finset.mem_Icc.mp hj).2
        have hpos1 : (1 : ℤ) ≤ (n : ℤ) + (j : ℤ) := by omega
        have hpos2 : (1 : ℤ) ≤ (n : ℤ) + (j : ℤ) + (p : ℤ) * h :=
          (hn_shift_pos n hn p (by omega) j).1
        have htoNat : Int.toNat ((n : ℤ) + (j : ℤ)) = n + j := by omega
        by_cases hmp : ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        · rw [if_pos ⟨hpos1, hpos2, hmp⟩, if_pos hmp, htoNat]
        · rw [if_neg (fun hc => hmp hc.2.2), if_neg hmp]
      · rfl
    -- Now compare (1/1) * E[Ys(n + 1)] with Q p s!
    have hdiff_bd : ‖logExpect x ω (fun n => Ys ((1 : ℤ) * (n : ℤ) + 1)) - Q p s‖ ≤ 2 / (p : ℝ) + 2 * δ := by
      rw [← logExpect_sub]
      -- On logInterval x ω, Ys(n + 1) - Q_integrand(n) is the difference of j = H + 1 and j = 1!
      let term1 : ℕ → ℂ := fun n =>
        if ((n : ℤ) + ((H + 1 : ℕ) : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
        then c p * g₁ (n + (H + 1)) * g₂ (Int.toNat ((n : ℤ) + ((H + 1 : ℕ) : ℤ) + (p : ℤ) * h)) else 0
      let term2 : ℕ → ℂ := fun n =>
        if ((n : ℤ) + 1 ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
        then c p * g₁ (n + 1) * g₂ (Int.toNat ((n : ℤ) + 1 + (p : ℤ) * h)) else 0
      have hcongr : logExpect x ω (fun n => Ys ((1 : ℤ) * (n : ℤ) + 1) -
          if ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)]) then
            ∑ j ∈ Finset.Icc 1 H,
              if ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
              then c p * g₁ (n + j) * g₂ (Int.toNat ((n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0
          else 0) = logExpect x ω term1 - logExpect x ω term2 := by
        rw [← logExpect_sub]
        refine logExpect_congr x ω (fun n hn => ?_)
        have hnl := hn_large n hn
        have hmod_iff : (((1 : ℤ) * (n : ℤ) + 1) ≡ ((s + 1 : ℕ) : ℤ) [ZMOD (a : ℤ)]) ↔
            ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)]) := by
          simp only [Int.modEq_iff_dvd]
          have : ((s + 1 : ℕ) : ℤ) - ((1 : ℤ) * (n : ℤ) + 1) = (s : ℤ) - (n : ℤ) := by push_cast; ring
          rw [this]
        dsimp only [Ys, term1, term2]
        by_cases hms : ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
        · rw [if_pos (hmod_iff.mpr hms), if_pos hms]
          -- Reindex j ∈ Icc 1 H -> k = j + 1 ∈ Icc 2 (H + 1)
          let f : ℕ → ℂ := fun k =>
            if ((n : ℤ) + (k : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
            then c p * g₁ (n + k) * g₂ (Int.toNat ((n : ℤ) + (k : ℤ) + (p : ℤ) * h)) else 0
          have hsum_shift : (∑ j ∈ Finset.Icc 1 H,
              if (1 ≤ (1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) ∧
                  1 ≤ (1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) + (p : ℤ) * h ∧
                  ((1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]))
              then c p * g₁ (Int.toNat ((1 : ℤ) * (n : ℤ) + 1 + (j : ℤ))) *
                g₂ (Int.toNat ((1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) + (p : ℤ) * h)) else 0) =
              ∑ k ∈ Finset.Icc 2 (H + 1), f k := by
            have h1 : ∀ j ∈ Finset.Icc 1 H,
                (if (1 ≤ (1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) ∧
                     1 ≤ (1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) + (p : ℤ) * h ∧
                     ((1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]))
                 then c p * g₁ (Int.toNat ((1 : ℤ) * (n : ℤ) + 1 + (j : ℤ))) *
                   g₂ (Int.toNat ((1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) + (p : ℤ) * h)) else 0) =
                f (j + 1) := by
              intro j hj
              have hrew : (1 : ℤ) * (n : ℤ) + 1 + (j : ℤ) = (n : ℤ) + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [hrew]
              have hpos1 : (1 : ℤ) ≤ (n : ℤ) + ((j + 1 : ℕ) : ℤ) := by omega
              have hpos2 : (1 : ℤ) ≤ (n : ℤ) + ((j + 1 : ℕ) : ℤ) + (p : ℤ) * h :=
                (hn_shift_pos n hn p (by omega) (j + 1)).1
              have htoNat : Int.toNat ((n : ℤ) + ((j + 1 : ℕ) : ℤ)) = n + (j + 1) := by omega
              dsimp only [f]
              by_cases hmp : ((n : ℤ) + ((j + 1 : ℕ) : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
              · rw [if_pos ⟨hpos1, hpos2, hmp⟩, if_pos hmp, htoNat]
              · rw [if_neg (fun hc => hmp hc.2.2), if_neg hmp]
            rw [Finset.sum_congr rfl h1]
            refine Finset.sum_bij (fun j _ => j + 1) (fun j hj => ?_) (fun _ _ _ _ heq => by omega)
              (fun k hk => ⟨k - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
                by have := (Finset.mem_Icc.mp hk).2; omega⟩, by have := (Finset.mem_Icc.mp hk).1; omega⟩)
              (fun _ _ => rfl)
            simp only [Finset.mem_Icc] at hj ⊢; omega
          rw [hsum_shift]
          have hIcc_split1 : ∑ k ∈ Finset.Icc 2 (H + 1), f k = (∑ k ∈ Finset.Icc 2 H, f k) + f (H + 1) :=
            Finset.sum_Icc_succ_top (by omega) f
          have hIcc_split2 : ∑ k ∈ Finset.Icc 1 H, f k = f 1 + ∑ k ∈ Finset.Icc 2 H, f k := by
            have hunion : Finset.Icc 1 H = insert 1 (Finset.Icc 2 H) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hunion, Finset.sum_insert (by simp)]
          change (∑ k ∈ Finset.Icc 2 (H + 1), f k) - (∑ k ∈ Finset.Icc 1 H, f k) = _
          rw [hIcc_split1, hIcc_split2]
          have hf1 : (if ((n : ℤ) + ((H + 1 : ℕ) : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
              then c p * g₁ (n + (H + 1)) * g₂ (Int.toNat ((n : ℤ) + ((H + 1 : ℕ) : ℤ) + (p : ℤ) * h)) else 0) = f (H + 1) := by
            dsimp only [f]; simp [hms]
          have hf2 : (if ((n : ℤ) + 1 ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
              then c p * g₁ (n + 1) * g₂ (Int.toNat ((n : ℤ) + 1 + (p : ℤ) * h)) else 0) = f 1 := by
            dsimp only [f]; simp [hms]
          rw [hf1, hf2]; ring
        · rw [if_neg (fun hm => hms (hmod_iff.mp hm)), if_neg hms,
              if_neg (fun hc => hms hc.2), if_neg (fun hc => hms hc.2)]
      rw [hcongr]
      -- Bound each of term1 (k = H + 1) and term2 (k = 1) by 1/p + δ!
      have hterm_bd : ∀ k : ℕ, 1 ≤ k → k ≤ H + 1 →
          ‖logExpect x ω (fun n =>
            if ((n : ℤ) + (k : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
            then c p * g₁ (n + k) * g₂ (Int.toNat ((n : ℤ) + (k : ℤ) + (p : ℤ) * h)) else 0)‖ ≤
          1 / (p : ℝ) + δ := by
        intro k hk1 hkH
        have h1 : ‖logExpect x ω (fun n =>
            if ((n : ℤ) + (k : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
            then c p * g₁ (n + k) * g₂ (Int.toNat ((n : ℤ) + (k : ℤ) + (p : ℤ) * h)) else 0)‖ ≤
            logProb x ω (fun n => ((n : ℤ) ≡ -(k : ℤ) [ZMOD (p : ℤ)])) := by
          have hsub : logProb x ω (fun n => ((n : ℤ) + (k : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧
              ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])) ≤
              logProb x ω (fun n => ((n : ℤ) ≡ -(k : ℤ) [ZMOD (p : ℤ)])) := by
            unfold logProb
            refine div_le_div_of_nonneg_right ?_ hW_pos.le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro n hn
            simp only [Finset.mem_filter] at hn ⊢
            refine ⟨hn.1, ?_⟩
            rw [Int.modEq_iff_dvd] at hn ⊢
            rcases hn.2.1 with ⟨t, ht⟩
            exact ⟨t * (a : ℤ) - b, by linarith only [ht]⟩
          have hle1 : ‖logExpect x ω (fun n =>
              if ((n : ℤ) + (k : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])
              then c p * g₁ (n + k) * g₂ (Int.toNat ((n : ℤ) + (k : ℤ) + (p : ℤ) * h)) else 0)‖ ≤
              logProb x ω (fun n => ((n : ℤ) + (k : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧
                ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)])) := by
            convert norm_logExpect_le_logProb x ω hW_pos
              (fun n => ((n : ℤ) + (k : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) ∧ ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)]))
              (fun n => c p * g₁ (n + k) * g₂ (Int.toNat ((n : ℤ) + (k : ℤ) + (p : ℤ) * h)))
              (fun n hn _ => by
                have hpos2 : (1 : ℤ) ≤ (n : ℤ) + (k : ℤ) + (p : ℤ) * h :=
                  (hn_shift_pos n hn p (by omega) k).1
                rw [norm_mul, norm_mul, hc_norm p hp, (hgnorm _ (by omega)).1, (hgnorm _ (by omega)).2, mul_one, mul_one])
          exact le_trans hle1 hsub
        exact le_trans h1 (hlogProb_mod_le p hpP.one_le (by omega) (-(k : ℤ))
          (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]; exact_mod_cast (show k ≤ H_plus + a + 2 by omega)))
      calc ‖logExpect x ω term1 - logExpect x ω term2‖
          ≤ ‖logExpect x ω term1‖ + ‖logExpect x ω term2‖ := norm_sub_le _ _
        _ ≤ (1 / (p : ℝ) + δ) + (1 / (p : ℝ) + δ) := add_le_add (hterm_bd (H + 1) (by omega) le_rfl) (by simpa [term2] using hterm_bd 1 le_rfl (by omega))
        _ = 2 / (p : ℝ) + 2 * δ := by ring
    simp only [Nat.cast_one] at haff_shift
    rw [hlhs_Q, div_one, one_mul] at haff_shift
    calc ‖Q p (s + 1) - Q p s‖
        = ‖(Q p (s + 1) - logExpect x ω (fun n => Ys ((1 : ℤ) * (n : ℤ) + 1))) +
            (logExpect x ω (fun n => Ys ((1 : ℤ) * (n : ℤ) + 1)) - Q p s)‖ := by ring_nf
      _ ≤ ‖Q p (s + 1) - logExpect x ω (fun n => Ys ((1 : ℤ) * (n : ℤ) + 1))‖ +
            ‖logExpect x ω (fun n => Ys ((1 : ℤ) * (n : ℤ) + 1)) - Q p s‖ := norm_add_le _ _
      _ ≤ δ + (2 / (p : ℝ) + 2 * δ) := add_le_add haff_shift hdiff_bd
      _ = 2 / (p : ℝ) + 3 * δ := by ring
  -- Step 3: Deduce ‖(a : ℂ) * Q p 0 - (H / p) * X_corr‖ <= H * δ + a^2 * (2 / p + 3 * δ)
  have hQ0_approx : ∀ p ∈ PH,
      ‖(a : ℂ) * Q p 0 - ((H : ℂ) / (p : ℂ)) * X_corr‖ ≤
        (H : ℝ) * δ + (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ) := by
    intro p hp
    have hsum_Q : ∑ s ∈ Finset.range a, Q p s =
        ∑ j ∈ Finset.Icc 1 H, logExpect x ω (fun n =>
          if ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
          then c p * g₁ (n + j) * g₂ (Int.toNat ((n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0) := by
      rw [← logExpect_finset_sum, ← logExpect_finset_sum]
      refine logExpect_congr x ω (fun n _ => ?_)
      have hrem_mem : n % a ∈ Finset.range a := Finset.mem_range.mpr (Nat.mod_lt n (by omega))
      have hsingle : ∀ s ∈ Finset.range a,
          ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)]) ↔ s = n % a := by
        intro s hs
        have hslt : s < a := Finset.mem_range.mp hs
        rw [Int.ModEq]
        have h1 : (n : ℤ) % (a : ℤ) = ((n % a : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod n a).symm
        have h2 : (s : ℤ) % (a : ℤ) = (s : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hslt)
        rw [h1, h2]
        exact ⟨fun h => (Nat.cast_inj.mp h).symm, fun h => by rw [h]⟩
      have heq : (∑ s ∈ Finset.range a,
          if ((n : ℤ) ≡ (s : ℤ) [ZMOD (a : ℤ)]) then
            ∑ j ∈ Finset.Icc 1 H,
              if ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
              then c p * g₁ (n + j) * g₂ (Int.toNat ((n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0
          else 0) =
          ∑ s ∈ Finset.range a,
            if s = n % a then
              ∑ j ∈ Finset.Icc 1 H,
                if ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
                then c p * g₁ (n + j) * g₂ (Int.toNat ((n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0
            else 0 :=
        Finset.sum_congr rfl (fun s hs => if_congr (hsingle s hs) rfl rfl)
      rw [heq, Finset.sum_ite_eq', if_pos hrem_mem]
    have hsum_approx : ‖(∑ s ∈ Finset.range a, Q p s) - ((H : ℂ) / (p : ℂ)) * X_corr‖ ≤ (H : ℝ) * δ := by
      rw [hsum_Q]
      have hH_sum : ((H : ℂ) / (p : ℂ)) * X_corr = ∑ _j ∈ Finset.Icc 1 H, (1 / (p : ℂ)) * X_corr := by
        simp [div_eq_mul_inv]; ring
      rw [hH_sum, ← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ Finset.Icc 1 H, _‖
          ≤ ∑ j ∈ Finset.Icc 1 H, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 H, δ := Finset.sum_le_sum (fun j hj => htoc p hp j hj)
        _ = (H : ℝ) * δ := by simp
    have htele : ∀ s : ℕ, s < a → ‖Q p s - Q p 0‖ ≤ (s : ℝ) * (2 / (p : ℝ) + 3 * δ) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hQ_step p hp k (by omega)
        calc ‖Q p (k + 1) - Q p 0‖
            = ‖(Q p (k + 1) - Q p k) + (Q p k - Q p 0)‖ := by ring_nf
          _ ≤ ‖Q p (k + 1) - Q p k‖ + ‖Q p k - Q p 0‖ := norm_add_le _ _
          _ ≤ (2 / (p : ℝ) + 3 * δ) + (k : ℝ) * (2 / (p : ℝ) + 3 * δ) := add_le_add h2 h1
          _ = ((k + 1 : ℕ) : ℝ) * (2 / (p : ℝ) + 3 * δ) := by push_cast; ring
    have haQ0_diff : ‖(a : ℂ) * Q p 0 - ∑ s ∈ Finset.range a, Q p s‖ ≤ (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ) := by
      have ha_sum : (a : ℂ) * Q p 0 = ∑ _s ∈ Finset.range a, Q p 0 := by simp
      rw [ha_sum, ← Finset.sum_sub_distrib]
      calc ‖∑ s ∈ Finset.range a, (Q p 0 - Q p s)‖
          ≤ ∑ s ∈ Finset.range a, ‖Q p 0 - Q p s‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.range a, (a : ℝ) * (2 / (p : ℝ) + 3 * δ) := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            rw [norm_sub_rev]
            have hslt := Finset.mem_range.mp hs
            exact le_trans (htele s hslt) (mul_le_mul_of_nonneg_right (by exact_mod_cast hslt.le) (by positivity))
        _ = (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ) := by simp [sq]; ring
    calc ‖(a : ℂ) * Q p 0 - ((H : ℂ) / (p : ℂ)) * X_corr‖
        = ‖((a : ℂ) * Q p 0 - ∑ s ∈ Finset.range a, Q p s) +
            ((∑ s ∈ Finset.range a, Q p s) - ((H : ℂ) / (p : ℂ)) * X_corr)‖ := by ring_nf
      _ ≤ ‖(a : ℂ) * Q p 0 - ∑ s ∈ Finset.range a, Q p s‖ +
            ‖(∑ s ∈ Finset.range a, Q p s) - ((H : ℂ) / (p : ℂ)) * X_corr‖ := norm_add_le _ _
      _ ≤ (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ) + (H : ℝ) * δ := add_le_add haQ0_diff hsum_approx
      _ = (H : ℝ) * δ + (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ) := by ring
  -- Step 4: Replace Q p 0 with (1 / a) * E[∑_{j=1}^H 1_{an+j ≡ pb (ap)} c_p g₁(an+j) g₂(an+j+ph)]
  let Full_p : ℕ → ℂ := fun p =>
    logExpect x ω (fun n =>
      c p * ∑ j ∈ Finset.Icc 1 H,
        if ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        then g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0)
  have hFull_approx : ∀ p ∈ PH,
      ‖Full_p p - ((H : ℂ) / (p : ℂ)) * X_corr‖ ≤
        (a : ℝ) * δ + (H : ℝ) * δ + (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ) := by
    intro p hp
    obtain ⟨hpP, ha_lt_p, hp_leH, hcop⟩ := hp_props p hp
    let Za : ℤ → ℂ := fun m =>
      ∑ j ∈ Finset.Icc 1 H,
        if (1 ≤ m + (j : ℤ) ∧ 1 ≤ m + (j : ℤ) + (p : ℤ) * h ∧
            (m + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]))
        then c p * g₁ (Int.toNat (m + (j : ℤ))) * g₂ (Int.toNat (m + (j : ℤ) + (p : ℤ) * h)) else 0
    have hZa_bd : ∀ m : ℤ, ‖Za m‖ ≤ (H_plus : ℝ) + 1 := by
      intro m
      dsimp only [Za]
      calc ‖∑ j ∈ Finset.Icc 1 H, _‖ ≤ ∑ j ∈ Finset.Icc 1 H, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 H, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            split_ifs with hm
            · rw [norm_mul, norm_mul, hc_norm p hp, (hgnorm _ (by omega)).1, (hgnorm _ (by omega)).2, mul_one, mul_one]
            · simp
        _ = (H : ℝ) := by simp
        _ ≤ (H_plus : ℝ) + 1 := by linarith [show (H : ℝ) ≤ (H_plus : ℝ) by exact_mod_cast hHHp]
    have haff_a := haff A hA_A1 x ω hAω hωx hxlog a ha (by omega) 0 (by simp; omega) Za hZa_bd
    have hlhs_a : logExpect x ω (fun n => if ((n : ℤ) ≡ 0 [ZMOD (a : ℤ)]) then Za (n : ℤ) else 0) = Q p 0 := by
      refine logExpect_congr x ω (fun n hn => ?_)
      have hnl := hn_large n hn
      simp only [Nat.cast_zero]
      split_ifs
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hpos1 : (1 : ℤ) ≤ (n : ℤ) + (j : ℤ) := by have := (Finset.mem_Icc.mp hj).1; omega
        have hpos2 : (1 : ℤ) ≤ (n : ℤ) + (j : ℤ) + (p : ℤ) * h :=
          (hn_shift_pos n hn p (by omega) j).1
        have htoNat : Int.toNat ((n : ℤ) + (j : ℤ)) = n + j := by omega
        by_cases hmp : ((n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        · rw [if_pos ⟨hpos1, hpos2, hmp⟩, if_pos hmp, htoNat]
        · rw [if_neg (fun hc => hmp hc.2.2), if_neg hmp]
      · rfl
    have hrhs_a : logExpect x ω (fun n => Za ((a : ℤ) * (n : ℤ) + 0)) = Full_p p := by
      refine logExpect_congr x ω (fun n hn => ?_)
      have hnl := hn_large n hn
      dsimp only [Za]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [add_zero]
      have hpos1 : (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + (j : ℤ) := by
        have := (Finset.mem_Icc.mp hj).1; nlinarith only [this, show (1 : ℤ) ≤ (a : ℤ) by exact_mod_cast ha, show (0 : ℤ) ≤ (n : ℤ) by omega]
      have hpos2 : (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h :=
        (hn_shift_pos n hn p (by omega) j).2
      have htoNat : Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ)) = a * n + j := by
        have : (((a * n + j : ℕ) : ℤ)) = (a : ℤ) * (n : ℤ) + (j : ℤ) := by push_cast; rfl
        rw [← this, Int.toNat_natCast]
      by_cases hmp : ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
      · rw [if_pos ⟨hpos1, hpos2, hmp⟩, if_pos hmp, htoNat]; ring
      · rw [if_neg (fun hc => hmp hc.2.2), if_neg hmp, mul_zero]
    rw [hlhs_a, hrhs_a] at haff_a
    have hmul_a : ‖(a : ℂ) * Q p 0 - Full_p p‖ ≤ (a : ℝ) * δ := by
      have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      have heq : (a : ℂ) * Q p 0 - Full_p p = (a : ℂ) * (Q p 0 - (1 / (a : ℂ)) * Full_p p) := by
        field_simp
      rw [heq, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left haff_a (Nat.cast_nonneg a)
    calc ‖Full_p p - ((H : ℂ) / (p : ℂ)) * X_corr‖
        = ‖(Full_p p - (a : ℂ) * Q p 0) + ((a : ℂ) * Q p 0 - ((H : ℂ) / (p : ℂ)) * X_corr)‖ := by ring_nf
      _ ≤ ‖Full_p p - (a : ℂ) * Q p 0‖ + ‖(a : ℂ) * Q p 0 - ((H : ℂ) / (p : ℂ)) * X_corr‖ := norm_add_le _ _
      _ = ‖(a : ℂ) * Q p 0 - Full_p p‖ + ‖(a : ℂ) * Q p 0 - ((H : ℂ) / (p : ℂ)) * X_corr‖ := by rw [norm_sub_rev]
      _ ≤ (a : ℝ) * δ + ((H : ℝ) * δ + (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ)) := add_le_add hmul_a (hQ0_approx p hp)
      _ = (a : ℝ) * δ + (H : ℝ) * δ + (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ) := by ring
  -- Step 5: Boundary error for j ∈ Icc 1 H with ¬(1 <= j + p*h ∧ j + p*h <= H)
  let Trunc_p : ℕ → ℂ := fun p =>
    logExpect x ω (fun n =>
      c p * ∑ j ∈ Finset.Icc 1 H,
        if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
           ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        then g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0)
  have hBdry_p : ∀ p ∈ PH, ‖Full_p p - Trunc_p p‖ ≤ 2 * (h.natAbs : ℝ) * (1 + (p : ℝ) * δ) := by
    intro p hp
    obtain ⟨hpP, ha_lt_p, hp_leH, hcop⟩ := hp_props p hp
    let B : Finset ℕ := (Finset.Icc 1 H).filter (fun j =>
      ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)))
    have hB_card : B.card ≤ 2 * p * h.natAbs := by
      have hsub : B ⊆ Finset.Icc 1 (p * h.natAbs) ∪ Finset.Icc (H + 1 - p * h.natAbs) H := by
        intro j hj
        simp only [B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hj ⊢
        rcases hj with ⟨⟨hj1, hjH⟩, hnot⟩
        have hph_abs : |((p : ℤ) * h)| = (p : ℤ) * (h.natAbs : ℤ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p), Int.abs_eq_natAbs]
        have hph_le := abs_le.mp (le_of_eq hph_abs)
        by_cases hlt : (j : ℤ) + (p : ℤ) * h < 1
        · left; omega
        · right; omega
      calc B.card ≤ (Finset.Icc 1 (p * h.natAbs) ∪ Finset.Icc (H + 1 - p * h.natAbs) H).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (p * h.natAbs)).card + (Finset.Icc (H + 1 - p * h.natAbs) H).card :=
            Finset.card_union_le _ _
        _ ≤ p * h.natAbs + p * h.natAbs := by simp; omega
        _ = 2 * p * h.natAbs := by ring
    have hdiff_eq : Full_p p - Trunc_p p =
        ∑ j ∈ B, logExpect x ω (fun n =>
          if ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
          then c p * g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0) := by
      dsimp only [Full_p, Trunc_p]
      rw [← logExpect_sub, ← logExpect_finset_sum]
      refine logExpect_congr x ω (fun n _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hcond : (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ)
      · rw [if_neg (not_not.mpr hcond)]
        by_cases hmod : ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        · rw [if_pos hmod, if_pos ⟨hcond.1, hcond.2, hmod⟩, sub_self]
        · rw [if_neg hmod, if_neg (fun hc => hmod hc.2.2), sub_self]
      · rw [if_pos hcond]
        have hnot3 : ¬((1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
            ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])) :=
          fun hc => hcond ⟨hc.1, hc.2.1⟩
        rw [if_neg hnot3, mul_zero, sub_zero]
        by_cases hmod : ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
        · rw [if_pos hmod, if_pos hmod]; ring
        · rw [if_neg hmod, if_neg hmod, mul_zero]
    rw [hdiff_eq]
    -- For each j ∈ B, find r_j ∈ range p with a*n + j ≡ 0 (p) ↔ n ≡ r_j (p), then bound by 1/p + δ!
    have hterm_j : ∀ j ∈ B,
        ‖logExpect x ω (fun n =>
          if ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
          then c p * g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0)‖ ≤
        1 / (p : ℝ) + δ := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      -- Exists r ∈ {0..p-1} such that a * r + j ≡ 0 (p)
      haveI : NeZero p := ⟨hpP.ne_zero⟩
      have ha_inv : IsUnit ((a : ZMod p)) := (ZMod.isUnit_iff_coprime a p).mpr hcop
      let rZ : ZMod p := -(((ha_inv.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (j : ZMod p))
      let r : ℕ := rZ.val
      have hr_lt : r < p := ZMod.val_lt rZ
      have hmod_equiv : ∀ n : ℕ,
          ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]) →
          ((n : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)]) := by
        intro n hmod
        have hpdvd : (p : ℤ) ∣ ((a : ℤ) * (n : ℤ) + (j : ℤ)) := by
          rw [Int.modEq_iff_dvd] at hmod
          rcases hmod with ⟨k, hk⟩
          exact ⟨b - k * (a : ℤ), by linarith⟩
        have hz0 : ((a : ZMod p) * (n : ZMod p) + (j : ZMod p)) = 0 := by
          have : (((a : ℤ) * (n : ℤ) + (j : ℤ) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpdvd
          simpa using this
        have hnr : (n : ZMod p) = rZ := by
          have h1 : (a : ZMod p) * (n : ZMod p) = -(j : ZMod p) := eq_neg_of_add_eq_zero_left hz0
          have h2 : ((ha_inv.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * ((a : ZMod p) * (n : ZMod p)) =
              ((ha_inv.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (-(j : ZMod p)) := congrArg _ h1
          have h3 : ((ha_inv.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p) = 1 := by
            have hinv : ha_inv.unit⁻¹ * ha_inv.unit = 1 := inv_mul_cancel ha_inv.unit
            have hval := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hinv
            simpa [ha_inv.unit_spec] using hval
          rw [← mul_assoc, h3, one_mul, mul_neg] at h2
          exact h2
        have hr_eq : (r : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast, hr_eq]
        exact hnr
      have hle_prob : ‖logExpect x ω (fun n =>
          if ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
          then c p * g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0)‖ ≤
          logProb x ω (fun n => ((n : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)])) := by
        have hsub : logProb x ω (fun n => ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])) ≤
            logProb x ω (fun n => ((n : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)])) := by
          unfold logProb
          refine div_le_div_of_nonneg_right ?_ hW_pos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro n hn
          simp only [Finset.mem_filter] at hn ⊢
          exact ⟨hn.1, hmod_equiv n hn.2⟩
        have hle1 : ‖logExpect x ω (fun n =>
            if ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
            then c p * g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0)‖ ≤
            logProb x ω (fun n => ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])) := by
          convert norm_logExpect_le_logProb x ω hW_pos
            (fun n => ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)]))
            (fun n => c p * g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)))
            (fun n hn _ => by
              have hpos2 : (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h :=
                (hn_shift_pos n hn p (by omega) j).2
              rw [norm_mul, norm_mul, hc_norm p hp, (hgnorm _ (by omega)).1, (hgnorm _ (by omega)).2, mul_one, mul_one])
        exact le_trans hle1 hsub
      exact le_trans hle_prob (hlogProb_mod_le p hpP.one_le (by omega) (r : ℤ)
        (by rw [abs_of_nonneg (Nat.cast_nonneg r)]; exact_mod_cast (show r ≤ H_plus + a + 2 by omega)))
    calc ‖∑ j ∈ B, _‖ ≤ ∑ j ∈ B, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ B, (1 / (p : ℝ) + δ) := Finset.sum_le_sum hterm_j
      _ = (B.card : ℝ) * (1 / (p : ℝ) + δ) := by simp; ring
      _ ≤ (2 * (p : ℝ) * (h.natAbs : ℝ)) * (1 / (p : ℝ) + δ) := by
          gcongr; exact_mod_cast hB_card
      _ = 2 * (h.natAbs : ℝ) * (1 + (p : ℝ) * δ) := by
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
          field_simp
  -- Step 6: Combine everything over p ∈ PH!
  have htarget_eq : logExpect x ω (fun n =>
      ∑ p ∈ PH,
        (star (g₁ p) * star (g₂ p)) *
        ∑ j ∈ Finset.Icc 1 H,
          if (1 : ℤ) ≤ (j : ℤ) + (p : ℤ) * h ∧
             (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
             ((a : ℤ) * (n : ℤ) + (j : ℤ) ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)])
          then g₁ (a * n + j) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + (j : ℤ) + (p : ℤ) * h)) else 0) =
      ∑ p ∈ PH, Trunc_p p := by
    rw [logExpect_finset_sum]
  rw [htarget_eq]
  set Main : ℂ := ((H : ℂ) * ((∑ p ∈ PH, (1 : ℝ) / (p : ℝ) : ℝ) : ℂ)) * X_corr
  have hMain_eq : ∑ p ∈ PH, ((H : ℂ) / (p : ℂ)) * X_corr = Main := by
    dsimp only [Main]
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => by push_cast; ring)
  have hMain_lb : (c₀ / 10) * ε * ((H : ℝ) / Real.log (H : ℝ)) ≤ ‖Main‖ := by
    have hsum_nn : 0 ≤ ∑ p ∈ PH, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp only [Main]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nn]
    calc (c₀ / 10) * ε * ((H : ℝ) / Real.log (H : ℝ))
        = (H : ℝ) * (1 / (10 * Real.log (H : ℝ))) * (c₀ * ε) := by ring
      _ ≤ (H : ℝ) * (∑ p ∈ PH, (1 : ℝ) / (p : ℝ)) * ‖X_corr‖ := by gcongr
  -- Bound ‖(∑ p ∈ PH, Trunc_p p) - Main‖
  have herr_total : ‖(∑ p ∈ PH, Trunc_p p) - Main‖ ≤
      (c₀ / 40 + c₀ / 50 + c₀ / 40) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by
    rw [← hMain_eq, ← Finset.sum_sub_distrib]
    have h1 : ‖∑ p ∈ PH, (Trunc_p p - ((H : ℂ) / (p : ℂ)) * X_corr)‖ ≤
        ∑ p ∈ PH, ((2 * (a : ℝ) ^ 2) / (p : ℝ) + 2 * (h.natAbs : ℝ) +
          ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) * δ) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p hp => ?_))
      have hpH : (p : ℝ) ≤ (H : ℝ) := by exact_mod_cast (hp_props p hp).2.2.1
      have htri : ‖Trunc_p p - ((H : ℂ) / (p : ℂ)) * X_corr‖ ≤
          ‖Full_p p - Trunc_p p‖ + ‖Full_p p - ((H : ℂ) / (p : ℂ)) * X_corr‖ := by
        have : Trunc_p p - ((H : ℂ) / (p : ℂ)) * X_corr =
            -(Full_p p - Trunc_p p) + (Full_p p - ((H : ℂ) / (p : ℂ)) * X_corr) := by ring
        rw [this]
        exact le_trans (norm_add_le _ _) (by rw [norm_neg])
      have hsum := add_le_add (hBdry_p p hp) (hFull_approx p hp)
      have hterm_le : 2 * (h.natAbs : ℝ) * (1 + (p : ℝ) * δ) +
          ((a : ℝ) * δ + (H : ℝ) * δ + (a : ℝ) ^ 2 * (2 / (p : ℝ) + 3 * δ)) ≤
          (2 * (a : ℝ) ^ 2) / (p : ℝ) + 2 * (h.natAbs : ℝ) +
          ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) * δ := by
        have h1 : 2 * (h.natAbs : ℝ) * (p : ℝ) * δ ≤ 2 * (h.natAbs : ℝ) * (H : ℝ) * δ := by gcongr
        have h2 : (a : ℝ) ^ 2 * (2 / (p : ℝ)) = (2 * (a : ℝ) ^ 2) / (p : ℝ) := by ring
        linarith only [h1, h2]
      exact le_trans htri (le_trans hsum hterm_le)
    -- Split the sum into 3 parts:
    have hsum_split : ∑ p ∈ PH, ((2 * (a : ℝ) ^ 2) / (p : ℝ) + 2 * (h.natAbs : ℝ) +
          ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) * δ) =
        (2 * (a : ℝ) ^ 2) * (∑ p ∈ PH, (1 : ℝ) / (p : ℝ)) +
        (2 * (h.natAbs : ℝ)) * (PH.card : ℝ) +
        (PH.card : ℝ) * ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) * δ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, ← Finset.mul_sum]
      ring
    have hpart1 : (2 * (a : ℝ) ^ 2) * (∑ p ∈ PH, (1 : ℝ) / (p : ℝ)) ≤
        (c₀ / 40) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by
      calc (2 * (a : ℝ) ^ 2) * (∑ p ∈ PH, (1 : ℝ) / (p : ℝ))
          ≤ (2 * (a : ℝ) ^ 2) * (8 / Real.log (H : ℝ)) := by gcongr
        _ = (16 * (a : ℝ) ^ 2) / Real.log (H : ℝ) := by ring
        _ ≤ (c₀ * ε * (H : ℝ) / 40) / Real.log (H : ℝ) := by
            gcongr; linarith only [hH_fluct]
        _ = (c₀ / 40) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by ring
    have hpart2 : (2 * (h.natAbs : ℝ)) * (PH.card : ℝ) ≤
        (c₀ / 50) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by
      have hε_h : 8 * (h.natAbs : ℝ) * ε ≤ c₀ / 50 := by
        have h1 : ε * (400 * ((h.natAbs : ℝ) + 1)) ≤ c₀ :=
          (le_div_iff₀ (by positivity)).mp hεc
        have h2 : 0 ≤ ε := hε.le
        have h3 : (0 : ℝ) ≤ (h.natAbs : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, h2, h3]
      calc (2 * (h.natAbs : ℝ)) * (PH.card : ℝ)
          ≤ (2 * (h.natAbs : ℝ)) * (4 * ε ^ 2 * (H : ℝ) / Real.log (H : ℝ)) := by gcongr
        _ = (8 * (h.natAbs : ℝ) * ε) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by ring
        _ ≤ (c₀ / 50) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by gcongr
    have hpart3 : (PH.card : ℝ) * ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) * δ ≤
        (c₀ / 40) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
      have hcard_leH : (PH.card : ℝ) ≤ (H : ℝ) := by
        have : PH.card ≤ H := by
          calc PH.card ≤ (Finset.Icc 1 ⌊ε ^ 2 * (H : ℝ)⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = ⌊ε ^ 2 * (H : ℝ)⌋₊ := by simp
            _ ≤ H := Nat.floor_le_of_le (by exact_mod_cast (show ε ^ 2 * (H : ℝ) ≤ (H : ℝ) by nlinarith only [hε2, hH_pos]))
        exact_mod_cast this
      have hH_le_Hp : (H : ℝ) ≤ (H_plus : ℝ) := by exact_mod_cast hHHp
      have hlog_le : Real.log (H : ℝ) ≤ Real.log ((H_plus : ℝ) + 2) + 1 := by
        have := Real.log_le_log hH_pos (show (H : ℝ) ≤ (H_plus : ℝ) + 2 by linarith only [hH_le_Hp])
        linarith only [this]
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
      have hHp_nn : (0 : ℝ) ≤ (H_plus : ℝ) := Nat.cast_nonneg _
      have hh_nn : (0 : ℝ) ≤ (h.natAbs : ℝ) := Nat.cast_nonneg _
      have ha2_le : (a : ℝ) ^ 2 ≤ ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) := by
        have h1 : (a : ℝ) ≤ (H_plus : ℝ) + 1 := by
          have : (a : ℝ) ≤ (H : ℝ) := by nlinarith only [hH_a, hε2, hH_pos, ha_nn]
          linarith only [this, hH_le_Hp]
        nlinarith only [h1, ha_nn, hHp_nn]
      have hfac : ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) ≤
          7 * ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1) := by
        have hprod1 : (1 : ℝ) ≤ ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1) := by nlinarith only [hHp_nn, hh_nn]
        have hprod2 : (1 : ℝ) ≤ ((a : ℝ) + 1) * ((h.natAbs : ℝ) + 1) := by nlinarith only [ha_nn, hh_nn]
        have h1 : (a : ℝ) ≤ ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1) := by
          calc (a : ℝ) ≤ ((a : ℝ) + 1) * 1 := by linarith only []
            _ ≤ ((a : ℝ) + 1) * (((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hprod1 (by positivity)
            _ = _ := by ring
        have h2 : (H : ℝ) ≤ ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1) := by
          calc (H : ℝ) ≤ ((H_plus : ℝ) + 1) * 1 := by linarith only [hH_le_Hp]
            _ ≤ ((H_plus : ℝ) + 1) * (((a : ℝ) + 1) * ((h.natAbs : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hprod2 (by positivity)
            _ = _ := by ring
        have h3 : (a : ℝ) ^ 2 ≤ ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1) := by
          nlinarith only [ha2_le, hh_nn]
        have h4 : (h.natAbs : ℝ) * (H : ℝ) ≤ ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1) := by
          calc (h.natAbs : ℝ) * (H : ℝ) ≤ ((h.natAbs : ℝ) + 1) * ((H_plus : ℝ) + 1) :=
                by nlinarith only [hH_le_Hp, hh_nn, hHp_nn]
            _ ≤ ((a : ℝ) + 1) * (((h.natAbs : ℝ) + 1) * ((H_plus : ℝ) + 1)) :=
                le_mul_of_one_le_left (by positivity) (by linarith only [ha_nn])
            _ = _ := by ring
        linarith only [h1, h2, h3, h4]
      have hlg_nn0 : 0 ≤ Real.log ((H_plus : ℝ) + 2) :=
        Real.log_nonneg (by linarith only [hHp_nn])
      calc (PH.card : ℝ) * ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) * δ
          ≤ (H : ℝ) * (7 * ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1)) * δ := by gcongr
        _ = (H : ℝ) * (7 * ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) * ((h.natAbs : ℝ) + 1)) *
            ((c₀ * ε) / (1000 * ((a : ℝ) + 1) * ((H_plus : ℝ) + 1) ^ 3 * ((h.natAbs : ℝ) + 1) *
              (Real.log ((H_plus : ℝ) + 2) + 1))) := rfl
        _ = (7 / 1000) * c₀ * ε * ((H : ℝ) / (((H_plus : ℝ) + 1) ^ 2 * (Real.log ((H_plus : ℝ) + 2) + 1))) := by
            have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
            have hHp1 : ((H_plus : ℝ) + 1) ≠ 0 := by positivity
            have hh1 : ((h.natAbs : ℝ) + 1) ≠ 0 := by positivity
            have hlg : (Real.log ((H_plus : ℝ) + 2) + 1) ≠ 0 := by linarith only [hlg_nn0]
            field_simp
        _ ≤ (c₀ / 40) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by
            have h1 : Real.log (H : ℝ) ≤ ((H_plus : ℝ) + 1) ^ 2 * (Real.log ((H_plus : ℝ) + 2) + 1) := by
              have hsq1 : (1 : ℝ) ≤ ((H_plus : ℝ) + 1) ^ 2 := by nlinarith only [hHp_nn]
              nlinarith only [hlog_le, hsq1, hlg_nn0]
            have hdiv : (H : ℝ) / (((H_plus : ℝ) + 1) ^ 2 * (Real.log ((H_plus : ℝ) + 2) + 1)) ≤
                (H : ℝ) / Real.log (H : ℝ) := div_le_div_of_nonneg_left hH_pos.le hlogH_pos h1
            have hcoeff : (7 / 1000 : ℝ) * c₀ * ε ≤ (c₀ / 40) * ε := by nlinarith only [hc₀, hε]
            exact mul_le_mul hcoeff hdiv (by positivity) (by positivity)
    calc ‖∑ p ∈ PH, (Trunc_p p - ((H : ℂ) / (p : ℂ)) * X_corr)‖
        ≤ (2 * (a : ℝ) ^ 2) * (∑ p ∈ PH, (1 : ℝ) / (p : ℝ)) +
          (2 * (h.natAbs : ℝ)) * (PH.card : ℝ) +
          (PH.card : ℝ) * ((a : ℝ) + (H : ℝ) + 3 * (a : ℝ) ^ 2 + 2 * (h.natAbs : ℝ) * (H : ℝ)) * δ := by
          rw [← hsum_split]; exact h1
      _ ≤ (c₀ / 40 + c₀ / 50 + c₀ / 40) * ε * ((H : ℝ) / Real.log (H : ℝ)) := by
          linarith only [hpart1, hpart2, hpart3]
  have hrev := norm_sub_norm_le Main (∑ p ∈ PH, Trunc_p p)
  rw [norm_sub_rev] at hrev
  have hpos_fac : 0 ≤ ε * ((H : ℝ) / Real.log (H : ℝ)) := by positivity
  nlinarith only [hrev, hMain_lb, herr_total, hc₀, hpos_fac]

-- ============================================================================

-- Part 9: Hall-Wirsing, Random Model, Unit g_2 Reduction, and Proposition 2.1

-- ============================================================================

-- ============================================================================
-- Part A: Prime-power factorization of multiplicative functions & phase
-- ============================================================================

theorem mult_eq_prod_primeFactors {R : Type*} [CommMonoid R] (f : ℕ → R)
    (hf1 : f 1 = 1) (hfm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n) :
    ∀ n : ℕ, 1 ≤ n → f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases h1 : n = 1
    · subst h1; simp [hf1]
    · set p := n.minFac
      have hpP : p.Prime := Nat.minFac_prime h1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      set k := n.factorization p
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hpP (by omega) hpdvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hpP.pos
      have hm_pos : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp h0
        rw [hm0, mul_zero] at hm_eq; omega
      have hp_not_m : ¬ p ∣ m := by
        intro hpm
        have : p ^ (k + 1) ∣ n := by
          rcases hpm with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [← hm_eq, ht, pow_succ]; ring
        have hle : k + 1 ≤ n.factorization p :=
          (hpP.pow_dvd_iff_le_factorization (by omega)).mp this
        omega
      have hcop : Nat.Coprime (p ^ k) m :=
        (hpP.coprime_iff_not_dvd.mpr hp_not_m).pow_left k
      have hm_lt : m < n := by
        have h2 : 2 ≤ p ^ k := le_trans hpP.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      rw [← hm_eq, hfm (p ^ k) m hpk_pos hm_pos hcop, ih m hm_lt hm_pos]
      have hpf_eq : (p ^ k * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_pow p (by omega),
          hpP.primeFactors, Finset.singleton_union]
      have hp_notin : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]; rintro ⟨_, hpm, _⟩; exact hp_not_m hpm
      rw [hpf_eq, Finset.prod_insert hp_notin]
      have hfac_p : (p ^ k * m).factorization p = k := by rw [hm_eq]
      rw [hfac_p]
      congr 1
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqp : q ≠ p := fun heq => hp_notin (heq ▸ hq)
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        hpP.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]

noncomputable def phaseAt (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem norm_phaseAt (z : ℂ) : ‖phaseAt z‖ = 1 := by
  unfold phaseAt
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem mul_phaseAt_eq (z : ℂ) : (‖z‖ : ℂ) * phaseAt z = z := by
  unfold phaseAt
  split_ifs with hz
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp

noncomputable def multPhase (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else ∏ p ∈ n.primeFactors, phaseAt (g (p ^ n.factorization p))

theorem norm_multPhase (g : ℕ → ℂ) (n : ℕ) : ‖multPhase g n‖ = 1 := by
  unfold multPhase
  split_ifs
  · simp
  · rw [norm_prod]
    exact Finset.prod_eq_one (fun p _ => norm_phaseAt _)

theorem isMult_multPhase (g : ℕ → ℂ) : IsMultiplicative (multPhase g) := by
  refine ⟨by simp [multPhase], ?_⟩
  intro m n hm hn hcop
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [multPhase, if_neg hmn, if_neg (show m ≠ 0 by omega), if_neg (show n ≠ 0 by omega)]
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpn : ¬ p ∣ n := fun hdn =>
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdn, by omega⟩)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpm : ¬ p ∣ m := fun hdm =>
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdm, by omega⟩)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]

theorem mult_eq_norm_mul_phase {g : ℕ → ℂ} (hg : IsMultiplicative g) {n : ℕ} (hn : 1 ≤ n) :
    g n = (‖g n‖ : ℂ) * multPhase g n := by
  have hg_prod := mult_eq_prod_primeFactors g hg.1 hg.2 n hn
  have hnorm_prod : (‖g n‖ : ℂ) = ∏ p ∈ n.primeFactors, (‖g (p ^ n.factorization p)‖ : ℂ) := by
    rw [hg_prod, norm_prod, Complex.ofReal_prod]
  rw [hnorm_prod, multPhase, if_neg (show n ≠ 0 by omega), ← Finset.prod_mul_distrib, hg_prod]
  refine Finset.prod_congr rfl (fun p _ => (mul_phaseAt_eq _).symm)

-- ============================================================================
-- Part B: Elementary Hall-Wirsing + Euler Product + Abel Summation
-- ============================================================================

theorem real_log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
      have he : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9
        linarith
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h2 := Real.log_le_log (Real.exp_pos (1 / 2)) h1
  rwa [Real.log_exp] at h2

theorem sum_primePow_log_le (z : ℝ) (hz : 1 ≤ z) :
    (∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 1 ⌊z⌋₊,
        if (p ^ k : ℕ) ≤ ⌊z⌋₊ then Real.log ((p ^ k : ℕ) : ℝ) else 0) ≤ 34 * z := by
  set N := ⌊z⌋₊
  have hN_le : (N : ℝ) ≤ z := Nat.floor_le (by linarith)
  -- Split k = 1 and k >= 2
  have hsplit : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      (∑ k ∈ Finset.Icc 1 N, if p ^ k ≤ N then Real.log ((p ^ k : ℕ) : ℝ) else 0) =
      Real.log (p : ℝ) +
        ∑ k ∈ Finset.Icc 2 N, if p ^ k ≤ N then Real.log ((p ^ k : ℕ) : ℝ) else 0 := by
    intro p hp
    have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hz)
    have hunion : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hunion, Finset.sum_insert (by simp), pow_one, if_pos hpN]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Part 1: sum_{p <= z} log p <= Chebyshev.theta z <= log 4 * z <= 2 * z
  have hpart1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * z := by
    have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ (Finset.Ioc 0 N).filter Nat.Prime := by
      intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hle_theta : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ Chebyshev.theta z := by
      unfold Chebyshev.theta
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    have htheta := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ z by linarith)
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have := Real.log_le_log (by positivity) h4
      rwa [Real.log_exp] at this
    nlinarith
  -- Part 2: k >= 2 implies p <= sqrt z and k <= 2 * log z, each term <= log z
  have hpart2 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 2 N, (if p ^ k ≤ N then Real.log ((p ^ k : ℕ) : ℝ) else 0) ≤ 32 * z := by
    have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz
    set Kmax := ⌊2 * Real.log z⌋₊
    set Pmax := ⌊Real.sqrt z⌋₊
    have hinner : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (∑ k ∈ Finset.Icc 2 N, if p ^ k ≤ N then Real.log ((p ^ k : ℕ) : ℝ) else 0) ≤
        if p ≤ Pmax then (Kmax : ℝ) * Real.log z else 0 := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).2
      by_cases hp_le : p ≤ Pmax
      · rw [if_pos hp_le]
        have hterm_le : ∀ k ∈ Finset.Icc 2 N,
            (if p ^ k ≤ N then Real.log ((p ^ k : ℕ) : ℝ) else 0) ≤
            if k ≤ Kmax then Real.log z else 0 := by
          intro k hk
          by_cases hpk : p ^ k ≤ N
          · rw [if_pos hpk]
            have hpk_le : ((p ^ k : ℕ) : ℝ) ≤ z := le_trans (by exact_mod_cast hpk) hN_le
            have h2k_le : (2 : ℝ) ^ k ≤ z := by
              have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpP.two_le k
              exact le_trans (by exact_mod_cast h1) hpk_le
            have hk_log : (k : ℝ) * Real.log 2 ≤ Real.log z := by
              have := Real.log_le_log (by positivity) h2k_le
              rwa [Real.log_pow] at this
            have hk_le : k ≤ Kmax := by
              refine Nat.le_floor ?_
              have hhalf := real_log_two_ge_half
              nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
            rw [if_pos hk_le]
            exact Real.log_le_log (by exact_mod_cast (Nat.pow_pos hpP.pos (n := k))) hpk_le
          · rw [if_neg hpk]; split_ifs <;> linarith
        calc ∑ k ∈ Finset.Icc 2 N, (if p ^ k ≤ N then Real.log ((p ^ k : ℕ) : ℝ) else 0)
            ≤ ∑ k ∈ Finset.Icc 2 N, (if k ≤ Kmax then Real.log z else 0) := Finset.sum_le_sum hterm_le
          _ = ∑ _k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ Kmax), Real.log z := (Finset.sum_filter _ _).symm
          _ = (((Finset.Icc 2 N).filter (fun k => k ≤ Kmax)).card : ℝ) * Real.log z := by simp
          _ ≤ (Kmax : ℝ) * Real.log z := by
              gcongr
              have hsub : (Finset.Icc 2 N).filter (fun k => k ≤ Kmax) ⊆ Finset.Icc 1 Kmax := by
                intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
              exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
      · rw [if_neg hp_le]
        refine le_of_eq (Finset.sum_eq_zero (fun k hk => ?_))
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [if_neg]
        intro hpk
        have hp2_le : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right hpP.pos hk2) hpk
        have hp2_R : (p : ℝ) ^ 2 ≤ z := le_trans (by exact_mod_cast hp2_le) hN_le
        have hp_sq : (p : ℝ) ≤ Real.sqrt z := by
          rw [Real.le_sqrt (Nat.cast_nonneg p) (by linarith)]; exact hp2_R
        exact hp_le (Nat.le_floor hp_sq)
    have hlog2_le : (Real.log z) ^ 2 ≤ 16 * Real.sqrt z := by
      have hq : Real.log z ≤ 4 * Real.sqrt (Real.sqrt z) := by
        have hs : 0 < Real.sqrt (Real.sqrt z) := by positivity
        have h1 := Real.log_le_sub_one_of_pos hs
        have h2 : Real.log (Real.sqrt (Real.sqrt z)) = Real.log z / 4 := by
          rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)]; ring
        linarith
      calc (Real.log z) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt z)) ^ 2 := pow_le_pow_left₀ hlogz_nn hq 2
        _ = 16 * Real.sqrt z := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 2 N, (if p ^ k ≤ N then Real.log ((p ^ k : ℕ) : ℝ) else 0)
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (if p ≤ Pmax then (Kmax : ℝ) * Real.log z else 0) :=
          Finset.sum_le_sum hinner
      _ = ((((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ Pmax)).card : ℝ) * ((Kmax : ℝ) * Real.log z) := by
          rw [← Finset.sum_filter]; simp
      _ ≤ (Pmax : ℝ) * ((Kmax : ℝ) * Real.log z) := by
          gcongr
          have hsub : ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ Pmax) ⊆ Finset.Icc 1 Pmax := by
            intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨hp.1.1.1, hp.2⟩
          exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
      _ ≤ Real.sqrt z * ((2 * Real.log z) * Real.log z) := by
          have hP : (Pmax : ℝ) ≤ Real.sqrt z := Nat.floor_le (Real.sqrt_nonneg _)
          have hK : (Kmax : ℝ) ≤ 2 * Real.log z := Nat.floor_le (by positivity)
          gcongr
      _ = 2 * Real.sqrt z * (Real.log z) ^ 2 := by ring
      _ ≤ 2 * Real.sqrt z * (16 * Real.sqrt z) := by gcongr
      _ = 32 * (Real.sqrt z * Real.sqrt z) := by ring
      _ = 32 * z := by rw [Real.mul_self_sqrt (by linarith)]
  linarith

theorem hall_wirsing_nonneg (f : ℕ → ℝ) (hf_mult : IsRealMultiplicative f)
    (hf_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (y : ℝ) (hy : 4 ≤ y) :
    (1 / y) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n ≤
      1 / Real.sqrt y + (68 / Real.log y) * ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, f m / (m : ℝ) := by
  set N := ⌊y⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hy_pos : 0 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  -- Step 1: Bound ∑_{n=1}^N f(n) * log n <= 34 * y * ∑_{m=1}^N f(m) / m
  have hlog_sum : ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) ≤
      34 * y * ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ) := by
    have hlog_decomp : ∀ n ∈ Finset.Icc 1 N,
        f n * Real.log (n : ℝ) =
        ∑ p ∈ n.primeFactors, f n * Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← Finset.mul_sum]
      congr 1
      have hprod := Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)
      have hprod' : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
        rw [← Nat.cast_prod]
        congr 1
        simpa only [Finsupp.prod, Nat.support_factorization] using hprod.symm
      rw [hprod', Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos).ne'
    -- Bound each term f(n) * log(p^k) <= f(n / p^k) * log(p^k) and regroup by m = n / p^k
    have hstep1 : ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 N, f m *
          ∑ p ∈ (Finset.Icc 1 ⌊y / (m : ℝ)⌋₊).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 1 ⌊y / (m : ℝ)⌋₊,
              if p ^ k ≤ ⌊y / (m : ℝ)⌋₊ then Real.log ((p ^ k : ℕ) : ℝ) else 0 := by
      -- Express LHS as sum over (n, p) with n ∈ Icc 1 N, p ∈ n.primeFactors, and inject into (m, p, k)
      have hLHS : ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            if p ∈ n.primeFactors then f (n / p ^ n.factorization p) * Real.log ((p ^ n.factorization p : ℕ) : ℝ) else 0 := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        rw [hlog_decomp n hn, ← Finset.sum_filter]
        have hsub : n.primeFactors = ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => p ∈ n.primeFactors) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro hp
            have hpP := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
            have hnN := (Finset.mem_Icc.mp hn).2
            exact ⟨⟨⟨hpP.one_le, le_trans (Nat.le_of_dvd hn_pos hpd) hnN⟩, hpP⟩, hp⟩
          · exact fun h => h.2
        rw [← hsub]
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hpP := Nat.prime_of_mem_primeFactors hp
        set k := n.factorization p
        set m := n / p ^ k
        have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
        have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hpP.pos
        have hm1 : 1 ≤ m := by
          by_contra h0; push Not at h0; have hm0 : m = 0 := Nat.lt_one_iff.mp h0
          rw [hm0, mul_zero] at hm_eq; omega
        have hp_not_m : ¬ p ∣ m := by
          intro hpm
          have : p ^ (k + 1) ∣ n := by
            rcases hpm with ⟨t, ht⟩; refine ⟨t, ?_⟩; rw [← hm_eq, ht, pow_succ]; ring
          have := (hpP.pow_dvd_iff_le_factorization (by omega)).mp this
          omega
        have hcop : Nat.Coprime (p ^ k) m := (hpP.coprime_iff_not_dvd.mpr hp_not_m).pow_left k
        have hfn : f n = f (p ^ k) * f m := by rw [← hm_eq, hf_mult.2 (p ^ k) m hpk1 hm1 hcop]
        have hlog_nn : 0 ≤ Real.log ((p ^ k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpk1)
        rw [hfn]
        have hle : f (p ^ k) * f m ≤ f m := mul_le_of_le_one_left (hf_bd m hm1).1 (hf_bd _ hpk1).2
        exact mul_le_mul_of_nonneg_right hle hlog_nn
      -- Now swap and map each (n, p) to (m = n / p^k, p, k = n.factorization p)!
      -- Even simpler: rewrite RHS as sum over triples in Finset, or insert indicator n = m * p^k!
      have hterm_id : ∀ n ∈ Finset.Icc 1 N, ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (if p ∈ n.primeFactors then f (n / p ^ n.factorization p) * Real.log ((p ^ n.factorization p : ℕ) : ℝ) else 0) ≤
          ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            if n = m * p ^ k ∧ p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
            then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0 := by
        intro n hn p hp
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hnN := (Finset.mem_Icc.mp hn).2
        have hpP := (Finset.mem_filter.mp hp).2
        by_cases hmem : p ∈ n.primeFactors
        · rw [if_pos hmem]
          set k := n.factorization p
          set m := n / p ^ k
          have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hpP (by omega) (Nat.dvd_of_mem_primeFactors hmem)
          have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
          have hm_eq : m * p ^ k = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hpk_dvd
          have hm1 : 1 ≤ m := by
            by_contra h0; push Not at h0; have hm0 : m = 0 := Nat.lt_one_iff.mp h0
            rw [hm0, zero_mul] at hm_eq; omega
          have hmN : m ≤ N := le_trans (Nat.div_le_self n _) hnN
          have hkN : k ≤ N := by
            have h1 : k < 2 ^ k := Nat.lt_two_pow_self
            have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpP.two_le k
            have h3 : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
            omega
          have hpk_le_ym : p ^ k ≤ ⌊y / (m : ℝ)⌋₊ := by
            refine Nat.le_floor ?_
            rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega) : (0 : ℝ) < (m : ℝ))]
            have h1 : ((p ^ k : ℕ) : ℝ) * (m : ℝ) = (n : ℝ) := by
              rw [mul_comm, ← Nat.cast_mul, hm_eq]
            rw [h1]
            exact le_trans (by exact_mod_cast hnN) (Nat.floor_le (by linarith))
          have hp_le_ym : p ≤ ⌊y / (m : ℝ)⌋₊ := le_trans (Nat.le_self_pow (by omega) p) hpk_le_ym
          have hcond : n = m * p ^ k ∧ p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊ :=
            ⟨hm_eq.symm, hpk_le_ym, hp_le_ym⟩
          have hnonneg : ∀ m' ∈ Finset.Icc 1 N, ∀ k' ∈ Finset.Icc 1 N,
              0 ≤ if n = m' * p ^ k' ∧ p ^ k' ≤ ⌊y / (m' : ℝ)⌋₊ ∧ p ≤ ⌊y / (m' : ℝ)⌋₊
                  then f m' * Real.log ((p ^ k' : ℕ) : ℝ) else 0 := by
            intro m' hm' k' hk'
            split_ifs
            · exact mul_nonneg (hf_bd m' (Finset.mem_Icc.mp hm').1).1
                (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k' p hpP.pos))
            · rfl
          have h1 := Finset.single_le_sum (fun k' hk' => hnonneg m (Finset.mem_Icc.mpr ⟨hm1, hmN⟩) k' hk')
            (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)
          have h2 := Finset.single_le_sum
            (fun m' hm' => Finset.sum_nonneg (fun k' hk' => hnonneg m' hm' k' hk'))
            (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)
          rw [if_pos hcond] at h1
          exact le_trans h1 h2
        · rw [if_neg hmem]
          refine Finset.sum_nonneg (fun m' hm' => Finset.sum_nonneg (fun k' _ => ?_))
          split_ifs
          · exact mul_nonneg (hf_bd m' (Finset.mem_Icc.mp hm').1).1
              (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k' p hpP.pos))
          · rfl
      have hsum2 : ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            (if p ∈ n.primeFactors then f (n / p ^ n.factorization p) * Real.log ((p ^ n.factorization p : ℕ) : ℝ) else 0) ≤
          ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 N,
            (if p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
             then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0) := by
        calc ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, _
            ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
                ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
                  if n = m * p ^ k ∧ p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
                  then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0 :=
              Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun p hp => hterm_id n hn p hp))
          _ = ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 N,
                ∑ n ∈ Finset.Icc 1 N,
                  if n = m * p ^ k ∧ p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
                  then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0 := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun p _ => ?_))
              rw [Finset.sum_comm]
          _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 N,
                if p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
                then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0 := by
              refine Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun k _ => ?_)))
              by_cases hcond : p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
              · rw [if_pos hcond]
                have heq : (∑ n ∈ Finset.Icc 1 N,
                    if n = m * p ^ k ∧ p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
                    then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0) =
                    ∑ n ∈ Finset.Icc 1 N, if n = m * p ^ k then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0 :=
                  Finset.sum_congr rfl (fun n _ => if_congr (and_iff_left hcond) rfl rfl)
                rw [heq, Finset.sum_ite_eq']
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (hf_bd m (Finset.mem_Icc.mp hm).1).1
                    (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k p (Finset.mem_filter.mp hp).2.pos))
              · rw [if_neg hcond]
                refine le_of_eq (Finset.sum_eq_zero (fun n _ => if_neg (fun hc => hcond hc.2)))
      refine le_trans (le_trans hLHS hsum2) (Finset.sum_le_sum (fun m hm => ?_))
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hfloor_le : ⌊y / (m : ℝ)⌋₊ ≤ N := Nat.floor_mono (div_le_self (by linarith) (by exact_mod_cast hm1))
      rw [Finset.mul_sum]
      have houter : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 1 N, (if p ^ k ≤ ⌊y / (m : ℝ)⌋₊ ∧ p ≤ ⌊y / (m : ℝ)⌋₊
              then f m * Real.log ((p ^ k : ℕ) : ℝ) else 0) ≤
          ∑ p ∈ (Finset.Icc 1 ⌊y / (m : ℝ)⌋₊).filter Nat.Prime,
            f m * ∑ k ∈ Finset.Icc 1 ⌊y / (m : ℝ)⌋₊,
              if p ^ k ≤ ⌊y / (m : ℝ)⌋₊ then Real.log ((p ^ k : ℕ) : ℝ) else 0 := by
        have hsubP : (Finset.Icc 1 ⌊y / (m : ℝ)⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1, le_trans hp.1.2 hfloor_le⟩, hp.2⟩
        rw [← Finset.sum_subset hsubP]
        · refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_le : p ≤ ⌊y / (m : ℝ)⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hpP := (Finset.mem_filter.mp hp).2
          rw [Finset.mul_sum]
          have hsubK : Finset.Icc 1 ⌊y / (m : ℝ)⌋₊ ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hfloor_le
          rw [← Finset.sum_subset hsubK]
          · refine Finset.sum_le_sum (fun k _ => ?_)
            by_cases hpk : p ^ k ≤ ⌊y / (m : ℝ)⌋₊
            · rw [if_pos ⟨hpk, hp_le⟩, if_pos hpk]
            · rw [if_neg (fun hc => hpk hc.1), if_neg hpk, mul_zero]
          · intro k hk hknot
            simp only [Finset.mem_Icc] at hk hknot
            have hk_gt : ⌊y / (m : ℝ)⌋₊ < k := by omega
            have hpk_gt : ⌊y / (m : ℝ)⌋₊ < p ^ k := lt_of_lt_of_le hk_gt (Nat.le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hpP.two_le k))
            rw [if_neg (fun hc => by omega)]
        · intro p hp hknot
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp hknot
          have hp_gt : ⌊y / (m : ℝ)⌋₊ < p := by
            by_contra hle; exact hknot ⟨⟨hp.1.1, by omega⟩, hp.2⟩
          exact Finset.sum_eq_zero (fun k _ => if_neg (fun hc => by omega))
      exact houter
    calc ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 N, f m *
            ∑ p ∈ (Finset.Icc 1 ⌊y / (m : ℝ)⌋₊).filter Nat.Prime,
              ∑ k ∈ Finset.Icc 1 ⌊y / (m : ℝ)⌋₊,
                if p ^ k ≤ ⌊y / (m : ℝ)⌋₊ then Real.log ((p ^ k : ℕ) : ℝ) else 0 := hstep1
      _ ≤ ∑ m ∈ Finset.Icc 1 N, f m * (34 * (y / (m : ℝ))) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hmN := (Finset.mem_Icc.mp hm).2
          have hym1 : 1 ≤ y / (m : ℝ) := by
            rw [one_le_div (by positivity)]
            exact le_trans (by exact_mod_cast hmN) (Nat.floor_le (by linarith))
          exact mul_le_mul_of_nonneg_left (sum_primePow_log_le (y / (m : ℝ)) hym1) (hf_bd m hm1).1
      _ = 34 * y * ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
  -- Step 2: Split n <= sqrt y and n > sqrt y
  have hsplit_sum : ∑ n ∈ Finset.Icc 1 N, f n ≤
      Real.sqrt y + (2 / Real.log y) * ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) := by
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        f n ≤ (if (n : ℝ) ≤ Real.sqrt y then (1 : ℝ) else 0) + (2 / Real.log y) * (f n * Real.log (n : ℝ)) := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hfn0 := (hf_bd n hn1).1
      have hfn1 := (hf_bd n hn1).2
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      by_cases hle : (n : ℝ) ≤ Real.sqrt y
      · rw [if_pos hle]
        have h2 : 0 ≤ (2 / Real.log y) * (f n * Real.log (n : ℝ)) := by positivity
        linarith
      · rw [if_neg hle, zero_add]
        push Not at hle
        have hlog_ge : Real.log y / 2 ≤ Real.log (n : ℝ) := by
          have := Real.log_le_log (Real.sqrt_pos.mpr hy_pos) hle.le
          rwa [Real.log_sqrt hy_pos.le] at this
        have h1 : 1 ≤ (2 / Real.log y) * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ 2 / Real.log y by positivity)
          have hsimp : 2 / Real.log y * (Real.log y / 2) = 1 := by field_simp
          linarith
        calc f n = 1 * f n := (one_mul _).symm
          _ ≤ ((2 / Real.log y) * Real.log (n : ℝ)) * f n := mul_le_mul_of_nonneg_right h1 hfn0
          _ = (2 / Real.log y) * (f n * Real.log (n : ℝ)) := by ring
    calc ∑ n ∈ Finset.Icc 1 N, f n
        ≤ ∑ n ∈ Finset.Icc 1 N,
            ((if (n : ℝ) ≤ Real.sqrt y then (1 : ℝ) else 0) + (2 / Real.log y) * (f n * Real.log (n : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ Real.sqrt y then (1 : ℝ) else 0) +
          (2 / Real.log y) * ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ Real.sqrt y + (2 / Real.log y) * ∑ n ∈ Finset.Icc 1 N, f n * Real.log (n : ℝ) := by
          gcongr
          rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt y) ⊆ Finset.Icc 1 ⌊Real.sqrt y⌋₊ := by
            intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨hn.1.1, Nat.le_floor hn.2⟩
          exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp))
            (Nat.floor_le (Real.sqrt_nonneg _))
  calc (1 / y) * ∑ n ∈ Finset.Icc 1 N, f n
      ≤ (1 / y) * (Real.sqrt y + (2 / Real.log y) * (34 * y * ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ))) := by
        gcongr; exact le_trans hsplit_sum (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_sum (by positivity)))
    _ = (Real.sqrt y / y) + (68 / Real.log y) * ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ) := by
        have hy0 : y ≠ 0 := hy_pos.ne'
        field_simp; ring
    _ = 1 / Real.sqrt y + (68 / Real.log y) * ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ) := by
        congr 1
        have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
        have hsp : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
        rw [div_eq_div_iff hy_pos.ne' hsp, one_mul, hsq]

-- Euler product bound for nonnegative multiplicative f <= 1
theorem sum_div_nonneg_mult_le (f : ℕ → ℝ) (hf_mult : IsRealMultiplicative f)
    (hf_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ) ≤
      Real.exp (1 + ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, f p / (p : ℝ)) := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  -- Each m ∈ Icc 1 N determines an exponent function e : P -> Fin (N + 1)
  let e_of (m : ℕ) : P → ℕ := fun p => m.factorization p.1
  have hm_prod : ∀ m ∈ Finset.Icc 1 N,
      f m / (m : ℝ) = ∏ p : P, (f (p.1 ^ e_of m p) / ((p.1 ^ e_of m p : ℕ) : ℝ)) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmN := (Finset.mem_Icc.mp hm).2
    have hfm : f m = ∏ p ∈ m.primeFactors, f (p ^ m.factorization p) :=
      mult_eq_prod_primeFactors f hf_mult.1 hf_mult.2 m hm1
    have hmn : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
      rw [← Nat.cast_prod]; congr 1
      simpa only [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)).symm
    rw [hfm, hmn, ← Finset.prod_div_distrib]
    symm
    have hsub : m.primeFactors ⊆ P := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le,
        le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hmN⟩, hpP⟩
    rw [Finset.prod_coe_sort P (fun p => f (p ^ m.factorization p) / ((p ^ m.factorization p : ℕ) : ℝ))]
    refine (Finset.prod_subset hsub (fun p hpP hpnot => ?_)).symm
    have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hpnot (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2, hd, by omega⟩))
    simp [h0, hf_mult.1]
  -- Bound ∑ m ∈ Icc 1 N by ∏ p ∈ P, ∑ k ∈ range (N + 1), f(p^k) / p^k using Fintype.prod_sum!
  have hprod_ge : ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ) ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
    rw [← Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range (N + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ))]
    -- Rewrite RHS using Fintype.prod_sum on (p : P) → Fin (N + 1)
    have hrhs : (∏ p : P, ∑ k : Fin (N + 1), f (p.1 ^ k.val) / ((p.1 ^ k.val : ℕ) : ℝ)) =
        ∏ p : P, ∑ k ∈ Finset.range (N + 1), f (p.1 ^ k) / ((p.1 ^ k : ℕ) : ℝ) :=
      Finset.prod_congr rfl (fun p _ => Fin.sum_univ_eq_sum_range (fun k => f (p.1 ^ k) / ((p.1 ^ k : ℕ) : ℝ)) (N + 1))
    rw [← hrhs, Fintype.prod_sum]
    let emb : ℕ → (P → Fin (N + 1)) := fun m p =>
      ⟨min (m.factorization p.1) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hinj : Set.InjOn emb (Finset.Icc 1 N) := by
      intro m1 hm1 m2 hm2 heq
      have h1_pos := (Finset.mem_Icc.mp hm1).1
      have h2_pos := (Finset.mem_Icc.mp hm2).1
      have h1N := (Finset.mem_Icc.mp hm1).2
      have h2N := (Finset.mem_Icc.mp hm2).2
      have hfac_eq : m1.factorization = m2.factorization := by
        ext p
        by_cases hp : p ∈ P
        · have hval := congrArg (fun g => (g ⟨p, hp⟩).val) heq
          dsimp only [emb] at hval
          have hl1 : m1.factorization p ≤ N := by
            by_cases hd : p ∣ m1
            · have hpP := (Finset.mem_filter.mp hp).2
              have h1 : m1.factorization p < 2 ^ m1.factorization p := Nat.lt_two_pow_self
              have h2 : 2 ^ m1.factorization p ≤ p ^ m1.factorization p := Nat.pow_le_pow_left hpP.two_le _
              have h3 : p ^ m1.factorization p ≤ m1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m1 p)
              omega
            · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
          have hl2 : m2.factorization p ≤ N := by
            by_cases hd : p ∣ m2
            · have hpP := (Finset.mem_filter.mp hp).2
              have h1 : m2.factorization p < 2 ^ m2.factorization p := Nat.lt_two_pow_self
              have h2 : 2 ^ m2.factorization p ≤ p ^ m2.factorization p := Nat.pow_le_pow_left hpP.two_le _
              have h3 : p ^ m2.factorization p ≤ m2 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m2 p)
              omega
            · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
          rw [min_eq_left hl1, min_eq_left hl2] at hval
          exact hval
        · have hnot1 : m1.factorization p = 0 := by
            by_contra hne
            have hmem_pf : p ∈ m1.primeFactors := by
              rw [← Nat.support_factorization m1, Finsupp.mem_support_iff]; exact hne
            have hpP : p.Prime := Nat.prime_of_mem_primeFactors hmem_pf
            have hpd := Nat.dvd_of_mem_primeFactors hmem_pf
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, le_trans (Nat.le_of_dvd (by omega) hpd) h1N⟩, hpP⟩)
          have hnot2 : m2.factorization p = 0 := by
            by_contra hne
            have hmem_pf : p ∈ m2.primeFactors := by
              rw [← Nat.support_factorization m2, Finsupp.mem_support_iff]; exact hne
            have hpP : p.Prime := Nat.prime_of_mem_primeFactors hmem_pf
            have hpd := Nat.dvd_of_mem_primeFactors hmem_pf
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, le_trans (Nat.le_of_dvd (by omega) hpd) h2N⟩, hpP⟩)
          rw [hnot1, hnot2]
      exact Nat.eq_of_factorization_eq (by omega) (by omega) (fun p => congrFun (congrArg DFunLike.coe hfac_eq) p)
    have hval_eq : ∀ m ∈ Finset.Icc 1 N,
        f m / (m : ℝ) = ∏ p : P, f (p.1 ^ (emb m p).val) / ((p.1 ^ (emb m p).val : ℕ) : ℝ) := by
      intro m hm
      rw [hm_prod m hm]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmN := (Finset.mem_Icc.mp hm).2
      have hle : m.factorization p.1 ≤ N := by
        by_cases hd : p.1 ∣ m
        · have hpP := (Finset.mem_filter.mp p.2).2
          have h1 : m.factorization p.1 < 2 ^ m.factorization p.1 := Nat.lt_two_pow_self
          have h2 : 2 ^ m.factorization p.1 ≤ p.1 ^ m.factorization p.1 := Nat.pow_le_pow_left hpP.two_le _
          have h3 : p.1 ^ m.factorization p.1 ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
      simp only [e_of, emb, min_eq_left hle]
    calc ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 N, ∏ p : P, f (p.1 ^ (emb m p).val) / ((p.1 ^ (emb m p).val : ℕ) : ℝ) :=
          Finset.sum_congr rfl hval_eq
      _ = ∑ g ∈ (Finset.Icc 1 N).image emb, ∏ p : P, f (p.1 ^ (g p).val) / ((p.1 ^ (g p).val : ℕ) : ℝ) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ g : P → Fin (N + 1), ∏ p : P, f (p.1 ^ (g p).val) / ((p.1 ^ (g p).val : ℕ) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun g => Finset.prod_nonneg (fun p _ =>
            div_nonneg (hf_bd _ (Nat.one_le_pow _ _ (Finset.mem_filter.mp p.2).2.pos)).1 (by positivity)))
  -- Bound each prime factor <= exp(f p / p + 1 / (p * (p - 1)))
  have hfactor : ∀ p ∈ P,
      ∑ k ∈ Finset.range (N + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
      Real.exp (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    have hsum_le : ∑ k ∈ Finset.range (N + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
        1 + f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      by_cases hN0 : N = 0
      · subst hN0
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, hf_mult.1, Nat.cast_one, div_one]
        have h1 : 0 ≤ f p / (p : ℝ) := div_nonneg (hf_bd p hpP.one_le).1 (by positivity)
        have h2 : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        linarith
      · have hsplit2 : ∑ k ∈ Finset.range (N + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) =
            1 + f p / (p : ℝ) + ∑ k ∈ Finset.Icc 2 N, f (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
          have h0 : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp [hf_mult.1]; ring
        rw [hsplit2]
        have htail : ∑ k ∈ Finset.Icc 2 N, f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have h1 : ∑ k ∈ Finset.Icc 2 N, f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
              ∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            rw [one_div_pow, Nat.cast_pow]
            exact div_le_div_of_nonneg_right (hf_bd _ (Nat.one_le_pow k p hpP.pos)).2 (by positivity)
          have hgeom : ∑ k ∈ Finset.Icc 2 N, (1 / (p : ℝ)) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hr : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
            have hsum_all : ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k ≤ 1 / (1 - 1 / (p : ℝ)) := by
              rw [geom_sum_eq hr1.ne]
              have hnum : (1 / (p : ℝ)) ^ (N + 1) - 1 ≥ -1 := by
                have : 0 ≤ (1 / (p : ℝ)) ^ (N + 1) := by positivity
                linarith
              have hden : 1 / (p : ℝ) - 1 < 0 := by linarith
              rw [show ((1 / (p : ℝ)) ^ (N + 1) - 1) / (1 / (p : ℝ) - 1) =
                  (1 - (1 / (p : ℝ)) ^ (N + 1)) / (1 - 1 / (p : ℝ)) by
                rw [show (1 / (p : ℝ)) ^ (N + 1) - 1 = -(1 - (1 / (p : ℝ)) ^ (N + 1)) by ring,
                    show 1 / (p : ℝ) - 1 = -(1 - 1 / (p : ℝ)) by ring, neg_div_neg_eq]]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr (N + 1)]) (by linarith)
            have h0 : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_zero, pow_one] at hsum_all
            have hval : 1 / (1 - 1 / (p : ℝ)) - 1 - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
              have h1p : 1 - 1 / (p : ℝ) ≠ 0 := by linarith
              field_simp; ring
            linarith
          exact le_trans h1 hgeom
        linarith
    exact le_trans hsum_le (by linarith [Real.add_one_le_exp (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))])
  have hprod_le_exp : ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
      Real.exp (∑ p ∈ P, (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    have hprod_ind : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ P) →
        ∏ p ∈ s, ∑ k ∈ Finset.range (N + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
        ∏ p ∈ s, Real.exp (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haP : a ∈ P := hs a (Finset.mem_insert_self a s)
        have h1 := hfactor a haP
        have h2 := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        have hnn1 : 0 ≤ ∑ k ∈ Finset.range (N + 1), f (a ^ k) / ((a ^ k : ℕ) : ℝ) :=
          Finset.sum_nonneg (fun k _ => div_nonneg (hf_bd _ (Nat.one_le_pow k a (Finset.mem_filter.mp haP).2.pos)).1 (by positivity))
        have hnn2 : 0 ≤ ∏ p ∈ s, Real.exp (f p / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
        exact mul_le_mul h1 h2 (Finset.prod_nonneg (fun p hp =>
          Finset.sum_nonneg (fun k _ => div_nonneg (hf_bd _ (Nat.one_le_pow k p (Finset.mem_filter.mp (hs p (Finset.mem_insert_of_mem hp))).2.pos)).1 (by positivity))))
          (Real.exp_pos _).le
    exact hprod_ind P (fun _ h => h)
  -- Telescope ∑_{p ∈ P} 1 / (p * (p - 1)) <= 1
  have htele : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : P ⊆ Finset.Icc 2 N := by
      intro p hp; simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, hp.1.2⟩
    calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            positivity)
      _ ≤ 1 := by
          clear hprod_ge hprod_le_exp hfactor hsub e_of hm_prod P hf_mult hf_bd f
          induction N with
          | zero => simp
          | succ k ih =>
            by_cases hk : k < 1
            · have : k = 0 := by omega
              subst this; simp
            · by_cases hk1 : k = 1
              · subst hk1; norm_num
              · have hk2 : 2 ≤ k := by omega
                rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
                have htele_exact : ∀ m : ℕ, 2 ≤ m →
                    ∑ n ∈ Finset.Icc 2 m, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (m : ℝ) := by
                  intro m hm
                  induction m, hm using Nat.le_induction with
                  | base => norm_num
                  | succ j hj ihj =>
                    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ j + 1), ihj]
                    have hj0 : (j : ℝ) ≠ 0 := by positivity
                    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                    have hsub1 : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
                    rw [hsub1]; field_simp; push_cast; ring
                have hfull := htele_exact (k + 1) (by omega)
                rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)] at hfull
                rw [hfull]
                have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
                linarith
  refine le_trans (le_trans hprod_ge hprod_le_exp) (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_add_distrib]
  linarith

-- Abel summation by parts for weighted harmonic sum
theorem abel_weighted_sum_le (f : ℕ → ℝ) (hf_nn : ∀ m : ℕ, 0 ≤ f m)
    (L R : ℕ) (hL : 1 ≤ L) (hLR : L ≤ R) (δ : ℝ) (hδ : 0 ≤ δ)
    (havg : ∀ k ∈ Finset.Icc L R, ∑ m ∈ Finset.Icc 1 k, f m ≤ δ * (k : ℝ)) :
    ∑ m ∈ Finset.Icc L R, f m / (m : ℝ) ≤ δ * (2 + Real.log ((R : ℝ) / (L : ℝ))) := by
  let S : ℕ → ℝ := fun k => ∑ m ∈ Finset.Icc 1 k, f m
  have hS_nn : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg (fun m _ => hf_nn m)
  -- Prove by induction on R >= L that:
  -- ∑_{m=L}^R f(m)/m = S(R)/R - S(L-1)/L + ∑_{k=L}^{R-1} S(k) * (1/k - 1/(k+1))
  have habel : ∑ m ∈ Finset.Icc L R, f m / (m : ℝ) =
      S R / (R : ℝ) - S (L - 1) / (L : ℝ) +
      ∑ k ∈ Finset.Ico L R, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    clear havg hδ δ hS_nn
    induction R, hLR using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
      have hSL : S L = S (L - 1) + f L := by
        dsimp only [S]
        have hEq : Finset.Icc 1 L = insert L (Finset.Icc 1 (L - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hEq, Finset.sum_insert (by simp; omega), add_comm]
      rw [hSL]; ring
    | succ r hr ih =>
      rw [Finset.sum_Icc_succ_top (by omega : L ≤ r + 1), ih, Finset.sum_Ico_succ_top hr]
      have hSr : S (r + 1) = S r + f (r + 1) := Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1) f
      rw [hSr]; push_cast; ring
  rw [habel]
  have h1 : S R / (R : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < R by omega))]
    exact havg R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩)
  have h2 : 0 ≤ S (L - 1) / (L : ℝ) := div_nonneg (hS_nn _) (by positivity)
  have h3 : ∑ k ∈ Finset.Ico L R, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      δ * ∑ k ∈ Finset.Ico L R, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hkL := (Finset.mem_Ico.mp hk).1
    have hkR := (Finset.mem_Ico.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [hdiff]
    have hSk := havg k (Finset.mem_Icc.mpr ⟨hkL, hkR.le⟩)
    calc S k * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))
        ≤ (δ * (k : ℝ)) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hSk (by positivity)
      _ = δ * (1 / ((k + 1 : ℕ) : ℝ)) := by field_simp
  have h4 : ∑ k ∈ Finset.Ico L R, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log ((R : ℝ) / (L : ℝ)) := by
    have hstep : ∀ k ∈ Finset.Ico L R, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans hL (Finset.mem_Ico.mp hk).1
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      have h2 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]; ring
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      linarith
    have htele_log : ∑ k ∈ Finset.Ico L R, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = Real.log ((R : ℝ) / (L : ℝ)) := by
      clear h3 hstep h1 h2 habel havg hS_nn S δ hδ f hf_nn
      induction R, hLR using Nat.le_induction with
      | base => simp [div_self (by exact_mod_cast (show L ≠ 0 by omega) : (L : ℝ) ≠ 0)]
      | succ r hr ih =>
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        rw [Finset.sum_Ico_succ_top hr, ih, ← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
    calc ∑ k ∈ Finset.Ico L R, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.Ico L R, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := Finset.sum_le_sum hstep
      _ = Real.log ((R : ℝ) / (L : ℝ)) := htele_log
      _ ≤ 1 + Real.log ((R : ℝ) / (L : ℝ)) := by linarith
  have h5 : ∑ k ∈ Finset.Ico L R, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      δ * (1 + Real.log ((R : ℝ) / (L : ℝ))) := le_trans h3 (mul_le_mul_of_nonneg_left h4 hδ)
  linarith

-- ============================================================================
-- Part C: Finite Product Random Multiplicative Model (no MeasureTheory!)
-- ============================================================================

noncomputable def probBool (u : ℝ) (b : Bool) : ℝ :=
  if b then (1 + u) / 2 else (1 - u) / 2

def valBool (b : Bool) : ℝ := if b then 1 else -1

theorem probBool_nonneg {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (b : Bool) : 0 ≤ probBool u b := by
  cases b <;> simp [probBool] <;> linarith

theorem sum_probBool (u : ℝ) : ∑ b : Bool, probBool u b = 1 := by
  simp [Fintype.sum_bool, probBool]; ring

theorem sum_probBool_mul_valBool (u : ℝ) : ∑ b : Bool, probBool u b * valBool b = u := by
  simp [Fintype.sum_bool, probBool, valBool]; ring

theorem abs_valBool (b : Bool) : |valBool b| = 1 := by
  cases b <;> simp [valBool]

/-- Finite product probability space modeling a [0,1]-valued multiplicative function by {-1, +1}-valued ones up to N. -/
theorem random_mult_model (N : ℕ) (f : ℕ → ℝ) (hf_mult : IsRealMultiplicative f)
    (hf_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (prob : Ω → ℝ) (rm : Ω → ℕ → ℝ),
      (∀ σ : Ω, 0 ≤ prob σ) ∧
      (∑ σ : Ω, prob σ = 1) ∧
      (∀ σ : Ω, IsRealMultiplicative (rm σ) ∧ ∀ n : ℕ, |rm σ n| = 1) ∧
      (∀ n ∈ Finset.Icc 1 N, ∑ σ : Ω, prob σ * rm σ n = f n) := by
  set Q : Finset (ℕ × ℕ) := ((Finset.Icc 1 N).filter Nat.Prime) ×ˢ (Finset.Icc 1 N)
  let Ω := {q // q ∈ Q} → Bool
  let prob : Ω → ℝ := fun σ => ∏ q : {q // q ∈ Q}, probBool (f (q.1.1 ^ q.1.2)) (σ q)
  let rm : Ω → ℕ → ℝ := fun σ n =>
    if n = 0 then 1
    else ∏ p ∈ n.primeFactors,
      if h : (p, n.factorization p) ∈ Q then valBool (σ ⟨(p, n.factorization p), h⟩) else 1
  refine ⟨Ω, inferInstance, prob, rm, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact Finset.prod_nonneg (fun q _ => by
      have hpP := (Finset.mem_filter.mp (Finset.mem_product.mp q.2).1).2
      have hbd := hf_bd _ (Nat.one_le_pow q.1.2 q.1.1 hpP.pos)
      exact probBool_nonneg (by linarith) hbd.2 (σ q))
  · dsimp only [prob]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun q _ => sum_probBool _)
  · intro σ
    refine ⟨⟨by simp [rm], ?_⟩, ?_⟩
    · intro m n hm hn hcop
      have hmn : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      simp only [rm, if_neg hmn, if_neg (show m ≠ 0 by omega), if_neg (show n ≠ 0 by omega)]
      rw [Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hcop.disjoint_primeFactors]
      congr 1
      · refine Finset.prod_congr rfl (fun p hp => ?_)
        have hpn : ¬ p ∣ n := fun hd =>
          Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, by omega⟩)
        have hfeq : (m * n).factorization p = m.factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
        simp only [hfeq]
      · refine Finset.prod_congr rfl (fun p hp => ?_)
        have hpm : ¬ p ∣ m := fun hd =>
          Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, by omega⟩)
        have hfeq : (m * n).factorization p = n.factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]
        simp only [hfeq]
    · intro n
      dsimp only [rm]
      split_ifs
      · simp
      · rw [Finset.abs_prod]
        exact Finset.prod_eq_one (fun p _ => by split_ifs; exact abs_valBool _; simp)
  · intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN := (Finset.mem_Icc.mp hn).2
    have hmemQ : ∀ p ∈ n.primeFactors, (p, n.factorization p) ∈ Q := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hk1 : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hpP (by omega) hpd
      have hkN : n.factorization p ≤ N := by
        have h1 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
        have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hpP.two_le _
        have h3 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, le_trans (Nat.le_of_dvd (by omega) hpd) hnN⟩, hpP⟩,
        Finset.mem_Icc.mpr ⟨hk1, hkN⟩⟩
    let S_n : Finset {q // q ∈ Q} :=
      Finset.univ.filter (fun q => q.1.1 ∈ n.primeFactors ∧ q.1.2 = n.factorization q.1.1)
    have hrm_eq : ∀ σ : Ω, rm σ n = ∏ q : {q // q ∈ Q}, if q ∈ S_n then valBool (σ q) else 1 := by
      intro σ
      simp only [rm, if_neg (show n ≠ 0 by omega)]
      rw [← Finset.prod_filter]
      have hfilt_eq : Finset.univ.filter (fun q : {q // q ∈ Q} => q ∈ S_n) = S_n := by
        ext q; simp
      rw [hfilt_eq]
      symm
      refine Finset.prod_bij (fun q _ => q.1.1) (fun q hq => (Finset.mem_filter.mp hq).2.1) ?_ ?_ ?_
      · intro q1 hq1 q2 hq2 heq
        have h1 := (Finset.mem_filter.mp hq1).2
        have h2 := (Finset.mem_filter.mp hq2).2
        apply Subtype.ext; apply Prod.ext
        · exact heq
        · rw [h1.2, h2.2, heq]
      · intro p hp
        refine ⟨⟨(p, n.factorization p), hmemQ p hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, rfl⟩, rfl⟩
      · intro q hq
        have h1 := (Finset.mem_filter.mp hq).2
        have hmem : (q.1.1, n.factorization q.1.1) ∈ Q := hmemQ q.1.1 h1.1
        rw [dif_pos hmem]
        congr 2
        apply Subtype.ext; apply Prod.ext; rfl; exact h1.2
    have hprod_comb : ∀ σ : Ω, prob σ * rm σ n =
        ∏ q : {q // q ∈ Q}, (probBool (f (q.1.1 ^ q.1.2)) (σ q) * (if q ∈ S_n then valBool (σ q) else 1)) := by
      intro σ; dsimp only [prob]; rw [hrm_eq σ, ← Finset.prod_mul_distrib]
    simp_rw [hprod_comb]
    have hps := (Fintype.prod_sum (fun (q : {q // q ∈ Q}) (b : Bool) =>
      probBool (f (q.1.1 ^ q.1.2)) b * (if q ∈ S_n then valBool b else 1))).symm
    dsimp only [Ω]
    rw [hps]
    have hfactor_eval : ∀ q : {q // q ∈ Q},
        (∑ b : Bool, probBool (f (q.1.1 ^ q.1.2)) b * (if q ∈ S_n then valBool b else 1)) =
        if q ∈ S_n then f (q.1.1 ^ q.1.2) else 1 := by
      intro q
      by_cases hq : q ∈ S_n
      · rw [if_pos hq]; simp_rw [if_pos hq]; exact sum_probBool_mul_valBool _
      · rw [if_neg hq]; simp_rw [if_neg hq, mul_one]; exact sum_probBool _
    simp_rw [hfactor_eval]
    rw [← Finset.prod_filter]
    have hfilt_eq : Finset.univ.filter (fun q : {q // q ∈ Q} => q ∈ S_n) = S_n := by ext q; simp
    rw [hfilt_eq, mult_eq_prod_primeFactors f hf_mult.1 hf_mult.2 n hn1]
    refine Finset.prod_bij (fun q _ => q.1.1) (fun q hq => (Finset.mem_filter.mp hq).2.1) ?_ ?_ ?_
    · intro q1 hq1 q2 hq2 heq
      have h1 := (Finset.mem_filter.mp hq1).2
      have h2 := (Finset.mem_filter.mp hq2).2
      apply Subtype.ext; apply Prod.ext; exact heq; rw [h1.2, h2.2, heq]
    · intro p hp
      exact ⟨⟨(p, n.factorization p), hmemQ p hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, rfl⟩, rfl⟩
    · intro q hq; rw [(Finset.mem_filter.mp hq).2.2]

-- ============================================================================
-- Part D: Unit g_2 reduction (claim_18 + reusable for Proposition 2.2)
-- ============================================================================

theorem reduce_unit_g2 (P : (ℕ → ℂ) → Prop)
    (H : ElliottStmt (fun g₁ g₂ => P g₁ ∧ ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1)) :
    ElliottStmt (fun g₁ _ => P g₁) := by
  intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  obtain ⟨A₀, hA₀1, hH⟩ := H a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  refine ⟨A₀, hA₀1, ?_⟩
  intro A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd hPg₁ hNP
  set N : ℕ := ⌊(a₂ : ℝ) * x⌋₊ + b₂.natAbs + 2
  have hf_mult : IsRealMultiplicative (fun n => ‖g₂ n‖) := by
    refine ⟨by simp [hg₂.1], fun m n hm hn hcop => by dsimp only; rw [hg₂.2 m n hm hn hcop, norm_mul]⟩
  have hf_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ ‖g₂ n‖ ∧ ‖g₂ n‖ ≤ 1 :=
    fun n hn => ⟨norm_nonneg _, (hbd n hn).2⟩
  obtain ⟨Ω, instF, prob, rm, hprob_nn, hprob_sum, hrm_props, hrm_exp⟩ :=
    random_mult_model N (fun n => ‖g₂ n‖) hf_mult hf_bd
  let g₂_of : Ω → ℕ → ℂ := fun σ n => (rm σ n : ℂ) * multPhase g₂ n
  have hg₂_props : ∀ σ : Ω, IsMultiplicative (g₂_of σ) ∧ ∀ n : ℕ, 1 ≤ n → ‖g₂_of σ n‖ = 1 := by
    intro σ
    refine ⟨⟨by simp [g₂_of, (hrm_props σ).1.1, (isMult_multPhase g₂).1], ?_⟩, ?_⟩
    · intro m n hm hn hcop
      dsimp only [g₂_of]
      rw [(hrm_props σ).1.2 m n hm hn hcop, (isMult_multPhase g₂).2 m n hm hn hcop]
      push_cast; ring
    · intro n _
      dsimp only [g₂_of]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, (hrm_props σ).2 n, norm_multPhase, mul_one]
  -- Pointwise expectation: for every n ∈ logInterval x ω, ∑ σ, prob σ * evalPos (g₂_of σ) (a₂*n + b₂) = evalPos g₂ (a₂*n + b₂)
  have hexp_pt : ∀ n ∈ logInterval x ω,
      evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) = ∑ σ : Ω, (prob σ : ℂ) * evalPos (g₂_of σ) ((a₂ : ℤ) * (n : ℤ) + b₂) := by
    intro n hn
    unfold evalPos
    by_cases hpos : (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂
    · rw [if_pos hpos]
      simp_rw [if_pos hpos]
      set m := ((a₂ : ℤ) * (n : ℤ) + b₂).toNat
      have hm1 : 1 ≤ m := by omega
      have hmN : m ≤ N := by
        have hnx : (n : ℝ) ≤ x := (Finset.mem_filter.mp hn).2.2
        have h1 : ((a₂ : ℤ) * (n : ℤ) + b₂ : ℝ) ≤ (a₂ : ℝ) * x + (b₂.natAbs : ℝ) := by
          have hb : (b₂ : ℝ) ≤ (b₂.natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
          have ha2_nn : (0 : ℝ) ≤ (a₂ : ℝ) := Nat.cast_nonneg _
          push_cast; nlinarith
        have h2 : (m : ℝ) ≤ (a₂ : ℝ) * x + (b₂.natAbs : ℝ) := by
          have : (m : ℤ) = (a₂ : ℤ) * (n : ℤ) + b₂ := Int.toNat_of_nonneg (by omega)
          have : (m : ℝ) = ((a₂ : ℤ) * (n : ℤ) + b₂ : ℝ) := by exact_mod_cast this
          linarith
        have h3 : (a₂ : ℝ) * x < (⌊(a₂ : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h4 : (m : ℝ) < (N : ℝ) := by simp only [N]; push_cast; linarith
        exact_mod_cast h4.le
      rw [mult_eq_norm_mul_phase hg₂ hm1, ← hrm_exp m (Finset.mem_Icc.mpr ⟨hm1, hmN⟩), Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun σ _ => by dsimp only [g₂_of]; push_cast; ring)
    · rw [if_neg hpos]; simp [hpos]
  -- Swap sums and apply H to each σ!
  have hsum_eq : ∑ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
      ∑ σ : Ω, (prob σ : ℂ) * ∑ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos (g₂_of σ) ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) := by
    have h1 : ∀ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
        ∑ σ : Ω, (prob σ : ℂ) * ((evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos (g₂_of σ) ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)) := by
      intro n hn
      rw [hexp_pt n hn, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun σ _ => by ring)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => by rw [Finset.mul_sum])
  rw [hsum_eq]
  calc ‖∑ σ : Ω, (prob σ : ℂ) * ∑ n ∈ logInterval x ω,
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos (g₂_of σ) ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖
      ≤ ∑ σ : Ω, ‖(prob σ : ℂ) * ∑ n ∈ logInterval x ω,
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos (g₂_of σ) ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ σ : Ω, prob σ * (ε * Real.log ω) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hprob_nn σ)]
        refine mul_le_mul_of_nonneg_left ?_ (hprob_nn σ)
        exact hH A hA x ω hAω hωx g₁ (g₂_of σ) hg₁ (hg₂_props σ).1
          (fun n hn => ⟨(hbd n hn).1, le_of_eq ((hg₂_props σ).2 n hn)⟩)
          ⟨hPg₁, (hg₂_props σ).2⟩ hNP
    _ = (∑ σ : Ω, prob σ) * (ε * Real.log ω) := (Finset.sum_mul _ _ _).symm
    _ = ε * Real.log ω := by rw [hprob_sum, one_mul]

theorem prove_claim_18_helper : claim_18 := by
  intro H
  have H' : ElliottStmt (fun g₁ g₂ => True ∧ ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) := by
    intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
    obtain ⟨A₀, hA₀1, hH⟩ := H a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
    exact ⟨A₀, hA₀1, fun A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd hE hNP =>
      hH A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd hE.2 hNP⟩
  exact reduce_unit_g2 (fun _ => True) H'

-- ============================================================================
-- Part E: Proof of Proposition 2.1 (claim_9)
-- ============================================================================

theorem dirichletChar_norm_le_one {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (z : ZMod q) :
    ‖χ z‖ ≤ 1 := by
  haveI : NeZero q := ⟨by omega⟩
  by_cases hu : IsUnit z
  · rcases hu with ⟨u, rfl⟩
    have hpow : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    have hχpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, hpow, map_one]
    have hn : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hχpow, norm_one]
    have hcard_pos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt hcard_pos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num

theorem norm_prime_cpow_neg_it {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ‖((p : ℂ) ^ (-(t : ℂ) * Complex.I))‖ = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) from rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  simp

theorem logWeight_le_two_log
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    {x ω : ℝ} (hω : Real.exp 1 ≤ ω) (hωx : ω ≤ x) :
    logWeight x ω ≤ 2 * Real.log ω := by
  have hω_pos : 0 < ω := lt_of_lt_of_le (Real.exp_pos 1) hω
  have hx_pos : 0 < x := lt_of_lt_of_le hω_pos hωx
  have hlogω_ge1 : 1 ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos 1) hω; rwa [Real.log_exp] at this
  unfold logWeight
  have hxω_nn : 0 ≤ x / ω := by positivity
  have hsub : logInterval x ω ⊆ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊ := by
    intro n hn
    simp only [logInterval, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hfl := (Nat.floor_lt hxω_nn).mpr hn.2.1
    exact ⟨by omega, hn.1.2⟩
  by_cases hle : ⌊x / ω⌋₊ + 1 ≤ ⌊x⌋₊
  · have h1 : ∑ n ∈ logInterval x ω, (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ Finset.Icc (⌊x / ω⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := harmonic_upper (a := ⌊x / ω⌋₊ + 1) (b := ⌊x⌋₊) (by omega) hle
    have hnum : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hden : x / ω < ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have hrat : (⌊x⌋₊ : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ ω := by
      have : (⌊x⌋₊ : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ x / (x / ω) := by gcongr
      have hsimp : x / (x / ω) = ω := by field_simp
      linarith
    have hx_ge1 : (1 : ℝ) ≤ x := by linarith only [hω, hωx, Real.add_one_le_exp (1 : ℝ)]
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
      have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx_ge1)
      exact_mod_cast this
    have hlog : Real.log ((⌊x⌋₊ : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.log ω :=
      Real.log_le_log (by positivity) hrat
    have hinv : (1 : ℝ) / ((⌊x / ω⌋₊ + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ ⌊x / ω⌋₊ + 1 by omega)) (by positivity)
    linarith only [h1, h2, hlog, hinv, hlogω_ge1]
  · have hempty : logInterval x ω = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn; have := Finset.mem_Icc.mp (hsub hn); omega
    rw [hempty, Finset.sum_empty]; linarith only [hlogω_ge1]

theorem prove_claim_9_case1
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (mertens_second : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log x)| ≤ 200)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) {b₁ b₂ : ℤ} {ε K₀ B_log x ω : ℝ}
    (hε : 0 < ε) (hK₀_2000 : 2000 ≤ K₀) (hK₀_eps : 16 / ε ≤ K₀)
    (hK₀_exp : 2 * Real.log (7200 * ((a₁ : ℝ) + 1) * Real.exp 201 / ε) + 2 ≤ K₀)
    (hB10 : 10 ≤ B_log)
    (hB_K : K₀ * max 10 (2 * Real.log (100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10) + 4) ≤ B_log)
    (hB_a : 20 * (2 + Real.log (4 * ((a₁ : ℝ) + 1))) ≤ B_log)
    (hω_ge_exp : Real.exp B_log ≤ ω) (hωx : ω ≤ x)
    {g₁ g₂ : ℕ → ℂ} (hg₁ : IsMultiplicative g₁)
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1 ∧ ‖g₂ n‖ ≤ 1)
    (hcase : K₀ ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - ‖g₁ p‖) / (p : ℝ)) :
    ‖∑ n ∈ logInterval x ω,
      (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
      ε * Real.log ω := by
  have hK₀_pos : 0 < K₀ := by linarith only [hK₀_2000]
  have hx_ge_exp : Real.exp B_log ≤ x := le_trans hω_ge_exp hωx
  have hlogω_geB : B_log ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos B_log) hω_ge_exp; rwa [Real.log_exp] at this
  have hlogx_geB : B_log ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos B_log) hx_ge_exp; rwa [Real.log_exp] at this
  have hlogω_pos : 0 < Real.log ω := by linarith only [hB10, hlogω_geB]
  have hlogx_pos : 0 < Real.log x := by linarith only [hB10, hlogx_geB]
  have hω_pos : 0 < ω := lt_of_lt_of_le (Real.exp_pos B_log) hω_ge_exp
  have hx_pos : 0 < x := lt_of_lt_of_le hω_pos hωx
  let g1' : ℕ → ℝ := fun n => ‖g₁ n‖
  have hg1'_mult : IsRealMultiplicative g1' :=
    ⟨by simp [g1', hg₁.1], fun m n hm hn hcop => by simp [g1', hg₁.2 m n hm hn hcop]⟩
  have hg1'_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ g1' n ∧ g1' n ≤ 1 :=
    fun n hn => ⟨norm_nonneg _, (hbd n hn).1⟩
  set P_x := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  set y₀ : ℝ := Real.exp (Real.log x / K₀)
  have hlogy₀ : Real.log y₀ = Real.log x / K₀ := Real.log_exp _
  have hlogy₀_ge : max 10 (2 * Real.log (100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10) + 4) ≤ Real.log y₀ := by
    rw [hlogy₀, le_div_iff₀ hK₀_pos]
    linarith only [hB_K, hlogx_geB]
  have hy₀_ge10 : Real.exp 10 ≤ y₀ := by
    have h10 : 10 ≤ Real.log x / K₀ := by rw [← hlogy₀]; exact le_trans (le_max_left _ _) hlogy₀_ge
    exact Real.exp_le_exp.mpr h10
  have hy₀_ge4 : 4 ≤ y₀ := by
    have := Real.add_one_le_exp (10 : ℝ); linarith only [this, hy₀_ge10]
  have hy₀_pos : 0 < y₀ := Real.exp_pos _
  have hy₀_le_x : y₀ ≤ x := by
    have : Real.log x / K₀ ≤ Real.log x := div_le_self hlogx_pos.le (by linarith only [hK₀_2000])
    calc y₀ = Real.exp (Real.log x / K₀) := rfl
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hx_pos
  have hsqrt_small : ∀ y : ℝ, y₀ / 2 ≤ y → 1 / Real.sqrt y ≤ ε / (100 * ((a₁ : ℝ) + 1)) := by
    intro y hy
    have hlogy : Real.log (100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10) + 1 ≤ Real.log y / 2 := by
      have h1 : 2 * Real.log (100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10) + 4 ≤ Real.log y₀ :=
        le_trans (le_max_right _ _) hlogy₀_ge
      have h2 : Real.log (y₀ / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy
      rw [Real.log_div hy₀_pos.ne' (by norm_num)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2e
        rwa [Real.log_exp] at hl
      linarith only [h1, h2, hlog2]
    have hsq_ge : 100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10 ≤ Real.sqrt y := by
      have h1 := Real.exp_le_exp.mpr (show Real.log (100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10) ≤ Real.log y / 2 by linarith only [hlogy])
      rw [Real.exp_log (by positivity)] at h1
      have h2 : Real.exp (Real.log y / 2) = Real.sqrt y := by
        rw [← Real.log_sqrt (by linarith only [hy, hy₀_pos]), Real.exp_log (Real.sqrt_pos.mpr (by linarith only [hy, hy₀_pos]))]
      linarith only [h1, h2]
    have hsq_ge1 : 100 * ((a₁ : ℝ) + 1) / ε ≤ Real.sqrt y := by linarith only [hsq_ge, show (0 : ℝ) ≤ (b₁.natAbs : ℝ) by positivity]
    rw [div_le_iff₀ hε] at hsq_ge1
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith only [hy, hy₀_pos])) (by positivity)]
    linarith only [hsq_ge1]
  have hprime_lb : ∀ y : ℝ, y₀ / 2 ≤ y → K₀ / 2 ≤ ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - g1' p) / (p : ℝ) := by
    intro y hy
    by_cases hyx : y ≤ x
    · have hsub : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ P_x := by
        intro p hp; simp only [P_x, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono hyx)⟩, hp.2⟩
      have hdiff : ∑ p ∈ P_x, (1 - g1' p) / (p : ℝ) -
          ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - g1' p) / (p : ℝ) ≤
          ∑ p ∈ P_x, (1 : ℝ) / (p : ℝ) - ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
        have h1 : ∀ s1 s2 : ℝ, (s1 + s2) - s2 = s1 := fun _ _ => by ring
        rw [h1, h1]
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpP := (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2
        exact div_le_div_of_nonneg_right (by linarith only [(hg1'_bd p hpP.one_le).1]) (by positivity)
      have hy2 : 2 ≤ y := by linarith only [hy, hy₀_ge4]
      have hx2 : 2 ≤ x := le_trans hy2 hyx
      have hm_x := (abs_le.mp (mertens_second x hx2)).2
      have hm_y := (abs_le.mp (mertens_second y hy2)).1
      have hlogy_ge : Real.log x / (2 * K₀) ≤ Real.log y := by
        have h1 : Real.log (y₀ / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy
        rw [Real.log_div hy₀_pos.ne' (by norm_num), hlogy₀] at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)])
          rwa [Real.log_exp] at this
        have h10 : 10 ≤ Real.log x / K₀ := le_trans (le_max_left _ _) (hlogy₀ ▸ hlogy₀_ge)
        have hrew : Real.log x / (2 * K₀) = (Real.log x / K₀) / 2 := by ring
        linarith only [h1, hlog2, h10, hrew]
      have hloglog : Real.log (Real.log x) - Real.log (Real.log y) ≤ Real.log (2 * K₀) := by
        have hlogy_pos : 0 < Real.log y := by linarith only [hlogy_ge, show 0 < Real.log x / (2 * K₀) by positivity]
        rw [← Real.log_div hlogx_pos.ne' hlogy_pos.ne']
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hlogy_pos]
        have := (div_le_iff₀ (show (0 : ℝ) < 2 * K₀ by positivity)).mp hlogy_ge
        linarith only [this]
      have hlog2K : Real.log (2 * K₀) ≤ K₀ / 4 := by
        have hdiv8 : Real.log (2 * K₀) = Real.log 16 + Real.log (K₀ / 8) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
        have hlog16 : Real.log 16 ≤ 4 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [h2]
          have h16 : (16 : ℝ) ≤ Real.exp 4 := by
            rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith only [h4]
          have := Real.log_le_log (by norm_num) h16; rwa [Real.log_exp] at this
        have hK8 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < K₀ / 8 by positivity)
        linarith only [hdiv8, hlog16, hK8, hK₀_2000]
      linarith only [hcase, hdiff, hm_x, hm_y, hloglog, hlog2K, hK₀_2000]
    · push Not at hyx
      have hsub : P_x ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
        intro p hp; simp only [P_x, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono hyx.le)⟩, hp.2⟩
      have hge : ∑ p ∈ P_x, (1 - g1' p) / (p : ℝ) ≤
          ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - g1' p) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
          div_nonneg (by linarith only [(hg1'_bd p (Finset.mem_filter.mp hp).2.one_le).2]) (Nat.cast_nonneg p))
      linarith only [hcase, hge, hK₀_pos]
  have hmean_le : ∀ y : ℝ, y₀ / 2 ≤ y →
      ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m ≤ (ε / (50 * ((a₁ : ℝ) + 1))) * y := by
    intro y hy
    have hy4 : 4 ≤ y := by linarith only [hy, hy₀_ge10, Real.add_one_le_exp (10 : ℝ)]
    have hy2 : 2 ≤ y := by linarith only [hy4]
    have hhw := hall_wirsing_nonneg g1' hg1'_mult hg1'_bd y hy4
    have heuler := sum_div_nonneg_mult_le g1' hg1'_mult hg1'_bd ⌊y⌋₊
    have hm_y := (abs_le.mp (mertens_second y hy2)).2
    have hprime := hprime_lb y hy
    have hsum_fp : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, g1' p / (p : ℝ) ≤
        Real.log (Real.log y) + 200 - K₀ / 2 := by
      have hrew : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - g1' p) / (p : ℝ) =
          ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, g1' p / (p : ℝ) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun p _ => by ring)
      linarith only [hrew, hm_y, hprime]
    have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith only [hy4])
    have heuler_bd : ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m / (m : ℝ) ≤
        Real.exp 201 * Real.log y * Real.exp (-(K₀ / 2)) := by
      calc ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m / (m : ℝ)
          ≤ Real.exp (1 + ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, g1' p / (p : ℝ)) := heuler
        _ ≤ Real.exp (1 + (Real.log (Real.log y) + 200 - K₀ / 2)) := Real.exp_le_exp.mpr (by linarith only [hsum_fp])
        _ = Real.exp 201 * Real.exp (Real.log (Real.log y)) * Real.exp (-(K₀ / 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = Real.exp 201 * Real.log y * Real.exp (-(K₀ / 2)) := by rw [Real.exp_log hlog_y_pos]
    have hexp_small : 68 * Real.exp 201 * Real.exp (-(K₀ / 2)) ≤ ε / (100 * ((a₁ : ℝ) + 1)) := by
      have h1 : Real.log (7200 * ((a₁ : ℝ) + 1) * Real.exp 201 / ε) ≤ K₀ / 2 := by linarith only [hK₀_exp]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity)] at h2
      have h3 : Real.exp (-(K₀ / 2)) ≤ ε / (7200 * ((a₁ : ℝ) + 1) * Real.exp 201) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have h4 := (div_le_iff₀ hε).mp h2
        linarith only [h4]
      calc 68 * Real.exp 201 * Real.exp (-(K₀ / 2))
          ≤ 68 * Real.exp 201 * (ε / (7200 * ((a₁ : ℝ) + 1) * Real.exp 201)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (68 / 7200) * (ε / ((a₁ : ℝ) + 1)) := by
            have he0 : Real.exp 201 ≠ 0 := (Real.exp_pos 201).ne'
            have ha0 : ((a₁ : ℝ) + 1) ≠ 0 := by positivity
            field_simp
        _ ≤ (1 / 100) * (ε / ((a₁ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ε / (100 * ((a₁ : ℝ) + 1)) := by
            have ha0 : ((a₁ : ℝ) + 1) ≠ 0 := by positivity
            field_simp
    have hdiv_le : (1 / y) * ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m ≤ ε / (50 * ((a₁ : ℝ) + 1)) := by
      have hterm2 : (68 / Real.log y) * ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m / (m : ℝ) ≤
          68 * Real.exp 201 * Real.exp (-(K₀ / 2)) := by
        calc (68 / Real.log y) * ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m / (m : ℝ)
            ≤ (68 / Real.log y) * (Real.exp 201 * Real.log y * Real.exp (-(K₀ / 2))) :=
              mul_le_mul_of_nonneg_left heuler_bd (by positivity)
          _ = 68 * Real.exp 201 * Real.exp (-(K₀ / 2)) := by field_simp
      have hadd : ε / (100 * ((a₁ : ℝ) + 1)) + ε / (100 * ((a₁ : ℝ) + 1)) = ε / (50 * ((a₁ : ℝ) + 1)) := by
        have ha0 : ((a₁ : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
      linarith only [hhw, hsqrt_small y hy, hterm2, hexp_small, hadd]
    have hy_pos' : 0 < y := by linarith only [hy4]
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hy_pos'.le
    have hcancel : (1 / y) * (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m) * y = ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, g1' m := by
      have hy0 : y ≠ 0 := hy_pos'.ne'
      field_simp
    linarith only [hmul, hcancel]
  have htri : ‖∑ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
      ∑ n ∈ logInterval x ω,
        (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
    rw [norm_div, norm_mul, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    unfold evalPos
    by_cases h1 : (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁
    · rw [if_pos h1, if_pos h1]
      have hg2_le : ‖if (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ then g₂ ((a₂ : ℤ) * (n : ℤ) + b₂).toNat else 0‖ ≤ 1 := by
        split_ifs with h2
        · exact (hbd _ (by omega)).2
        · simp
      exact mul_le_of_le_one_right (norm_nonneg _) hg2_le
    · rw [if_neg h1, if_neg h1]; simp
  set N_cut : ℕ := ⌊y₀⌋₊ + b₁.natAbs + 2
  have hsplit : ∑ n ∈ logInterval x ω,
        (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ) =
      (∑ n ∈ (logInterval x ω).filter (fun n => n ≤ N_cut),
        (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ)) +
      (∑ n ∈ (logInterval x ω).filter (fun n => ¬ n ≤ N_cut),
        (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hb1_le_y₀ : (b₁.natAbs : ℝ) + 2 ≤ y₀ / 2 := by
    have hl : Real.log (100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10) ≤ Real.log y₀ / 2 := by
      have := le_trans (le_max_right _ _) hlogy₀_ge; linarith only [this]
    have hexp := Real.exp_le_exp.mpr hl
    rw [Real.exp_log (by positivity), ← Real.log_sqrt hy₀_pos.le, Real.exp_log (Real.sqrt_pos.mpr hy₀_pos)] at hexp
    have h1 : (b₁.natAbs : ℝ) + 10 ≤ Real.sqrt y₀ := by
      linarith only [hexp, show (0 : ℝ) ≤ 100 * ((a₁ : ℝ) + 1) / ε by positivity]
    have hsq : Real.sqrt y₀ ≤ y₀ / 2 := by
      have h2 : (2 : ℝ) ≤ Real.sqrt y₀ := by rw [Real.le_sqrt (by norm_num) hy₀_pos.le]; linarith only [hy₀_ge4]
      nlinarith only [h2, Real.mul_self_sqrt hy₀_pos.le]
    linarith only [h1, hsq]
  have hsmall_bd : ∑ n ∈ (logInterval x ω).filter (fun n => n ≤ N_cut),
        (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ) ≤
      (ε / 4) * Real.log ω := by
    by_cases hempty : ((logInterval x ω).filter (fun n => n ≤ N_cut)).Nonempty
    · rcases hempty with ⟨n₀, hn₀⟩
      have hxω_lt : x / ω < (N_cut : ℝ) := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀).1).2.1
        have h2 : (n₀ : ℝ) ≤ (N_cut : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn₀).2
        linarith only [h1, h2]
      have hNcut_le : (N_cut : ℝ) ≤ 2 * y₀ := by
        have hfl : (⌊y₀⌋₊ : ℝ) ≤ y₀ := Nat.floor_le hy₀_pos.le
        simp only [N_cut]; push_cast; linarith only [hfl, hb1_le_y₀, hy₀_pos]
      have hlogω_half : Real.log x / 2 ≤ Real.log ω := by
        have hω_gt : x / (2 * y₀) < ω := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hω_pos).mp (lt_of_lt_of_le hxω_lt hNcut_le)
          linarith only [this]
        have h1 := Real.log_le_log (by positivity) hω_gt.le
        rw [Real.log_div hx_pos.ne' (by positivity), Real.log_mul (by norm_num) hy₀_pos.ne', hlogy₀] at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)])
          rwa [Real.log_exp] at this
        have hdiv_small : Real.log x / K₀ ≤ Real.log x / 4 :=
          div_le_div_of_nonneg_left hlogx_pos.le (by norm_num) (by linarith only [hK₀_2000])
        linarith only [h1, hlog2, hdiv_small, hlogx_geB, hB10]
      have hsum_le_harm : ∑ n ∈ (logInterval x ω).filter (fun n => n ≤ N_cut),
            (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 N_cut, (1 : ℝ) / (n : ℝ) := by
        calc ∑ n ∈ (logInterval x ω).filter (fun n => n ≤ N_cut), _
            ≤ ∑ n ∈ (logInterval x ω).filter (fun n => n ≤ N_cut), (1 : ℝ) / (n : ℝ) := by
              refine Finset.sum_le_sum (fun n _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
              split_ifs with h1; exact (hg1'_bd _ (by omega)).2; norm_num
          _ ≤ ∑ n ∈ Finset.Icc 1 N_cut, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun n hn =>
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1,
                  (Finset.mem_filter.mp hn).2⟩) (fun _ _ _ => by positivity)
      have hharm := harmonic_upper (a := 1) (b := N_cut) le_rfl (by omega)
      simp only [Nat.cast_one, div_one] at hharm
      have hlogN : Real.log (N_cut : ℝ) ≤ Real.log (2 * y₀) :=
        Real.log_le_log (by exact_mod_cast (show 0 < N_cut by omega)) hNcut_le
      rw [Real.log_mul (by norm_num) hy₀_pos.ne', hlogy₀] at hlogN
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)])
        rwa [Real.log_exp] at this
      have h2_le : (2 : ℝ) ≤ Real.log x / K₀ := by
        have := le_trans (le_max_left _ _) (hlogy₀ ▸ hlogy₀_ge); linarith only [this]
      have hsmall_x : ∑ n ∈ Finset.Icc 1 N_cut, (1 : ℝ) / (n : ℝ) ≤ 2 * (Real.log x / K₀) := by
        linarith only [hharm, hlogN, hlog2, h2_le]
      have hKε : 4 / K₀ ≤ ε / 4 := by
        have h1 := (div_le_iff₀ hε).mp hK₀_eps
        rw [div_le_div_iff₀ hK₀_pos (by norm_num)]
        linarith only [h1]
      calc ∑ n ∈ (logInterval x ω).filter (fun n => n ≤ N_cut), _
          ≤ 2 * (Real.log x / K₀) := le_trans hsum_le_harm hsmall_x
        _ = (2 / K₀) * Real.log x := by ring
        _ ≤ (2 / K₀) * (2 * Real.log ω) := by gcongr; linarith only [hlogω_half]
        _ = (4 / K₀) * Real.log ω := by ring
        _ ≤ (ε / 4) * Real.log ω := by gcongr
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
      positivity
  have hlarge_bd : ∑ n ∈ (logInterval x ω).filter (fun n => ¬ n ≤ N_cut),
        (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ) ≤
      (ε / 2) * Real.log ω := by
    set S_lg := (logInterval x ω).filter (fun n => ¬ n ≤ N_cut)
    by_cases hne : S_lg.Nonempty
    · let emb : ℕ → ℕ := fun n => ((a₁ : ℤ) * (n : ℤ) + b₁).toNat
      set L : ℕ := max (⌊y₀ / 2⌋₊ + 1) (⌊(x / ω) / 2⌋₊ + 1)
      set R : ℕ := ⌊((a₁ : ℝ) + 1) * x⌋₊ + 1
      have hL1 : 1 ≤ L := le_trans (by omega : 1 ≤ ⌊y₀ / 2⌋₊ + 1) (le_max_left _ _)
      have hL_ge_y0 : y₀ / 2 ≤ (L : ℝ) := by
        have h1 : y₀ / 2 < ((⌊y₀ / 2⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
        have h2 : ((⌊y₀ / 2⌋₊ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_left (⌊y₀ / 2⌋₊ + 1) _
        linarith only [h1, h2]
      have hL_ge_xω : (x / ω) / 2 ≤ (L : ℝ) := by
        have h1 : (x / ω) / 2 < ((⌊(x / ω) / 2⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
        have h2 : ((⌊(x / ω) / 2⌋₊ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right _ (⌊(x / ω) / 2⌋₊ + 1)
        linarith only [h1, h2]
      have hLR : L ≤ R := by
        have ha1R : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁
        have h1 : ⌊y₀ / 2⌋₊ ≤ ⌊((a₁ : ℝ) + 1) * x⌋₊ :=
          Nat.floor_mono (by nlinarith only [hy₀_le_x, hy₀_pos, ha1R])
        have h2 : ⌊(x / ω) / 2⌋₊ ≤ ⌊((a₁ : ℝ) + 1) * x⌋₊ := by
          have hω1 : 1 ≤ ω := by linarith only [hω_ge_exp, hB10, Real.add_one_le_exp B_log]
          have hxω_le_x : x / ω ≤ x := div_le_self hx_pos.le hω1
          exact Nat.floor_mono (by nlinarith only [hxω_le_x, hx_pos, ha1R])
        omega
      have hn_props : ∀ n ∈ S_lg,
          (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧
          emb n ∈ Finset.Icc L R ∧
          (1 : ℝ) / (n : ℝ) ≤ ((a₁ : ℝ) + 1) / (emb n : ℝ) := by
        intro n hn
        have hnI := (Finset.mem_filter.mp hn).1
        have hn_gt : N_cut < n := by
          have := (Finset.mem_filter.mp hn).2; omega
        have hnx_lo : x / ω < (n : ℝ) := (Finset.mem_filter.mp hnI).2.1
        have hnx_hi : (n : ℝ) ≤ x := (Finset.mem_filter.mp hnI).2.2
        have hy0_lt_n : y₀ + (b₁.natAbs : ℝ) + 1 < (n : ℝ) := by
          have h1 : y₀ < (⌊y₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y₀
          have h2 : (N_cut : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
          simp only [N_cut] at h2; push_cast at h2; linarith only [h1, h2]
        have hb1_abs : -(b₁.natAbs : ℤ) ≤ b₁ ∧ b₁ ≤ (b₁.natAbs : ℤ) :=
          abs_le.mp (le_of_eq (Int.abs_eq_natAbs b₁))
        have hpos_int : (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) - (b₁.natAbs : ℝ) := by linarith only [hy0_lt_n, hy₀_ge4]
          have h2 : (1 : ℤ) ≤ (n : ℤ) - (b₁.natAbs : ℤ) := by exact_mod_cast h1
          have ha1Z : (1 : ℤ) ≤ (a₁ : ℤ) := by exact_mod_cast ha₁
          have hnZ : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
          nlinarith only [h2, ha1Z, hb1_abs.1, hnZ]
        have hemb_eq : ((emb n : ℕ) : ℝ) = (a₁ : ℝ) * (n : ℝ) + (b₁ : ℝ) := by
          have : ((emb n : ℕ) : ℤ) = (a₁ : ℤ) * (n : ℤ) + b₁ := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hge_half_n : (n : ℝ) / 2 < (emb n : ℝ) := by
          have h1 : (b₁.natAbs : ℝ) < (n : ℝ) / 2 := by linarith only [hb1_le_y₀, hy0_lt_n]
          have hbR : -(b₁.natAbs : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb1_abs.1
          have ha1R : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith only [hemb_eq, h1, hbR, ha1R, hn_nn]
        have hemb_ge_L : L ≤ emb n := by
          have h1 : ⌊y₀ / 2⌋₊ + 1 ≤ emb n := by
            have hgt : y₀ / 2 < (emb n : ℝ) := by linarith only [hge_half_n, hy0_lt_n, show (0 : ℝ) ≤ (b₁.natAbs : ℝ) by positivity]
            have : ⌊y₀ / 2⌋₊ < emb n := (Nat.floor_lt (by positivity)).mpr hgt
            omega
          have h2 : ⌊(x / ω) / 2⌋₊ + 1 ≤ emb n := by
            have hgt : (x / ω) / 2 < (emb n : ℝ) := by linarith only [hge_half_n, hnx_lo]
            have : ⌊(x / ω) / 2⌋₊ < emb n := (Nat.floor_lt (by positivity)).mpr hgt
            omega
          omega
        have hemb_le_R : emb n ≤ R := by
          have hbR : (b₁ : ℝ) ≤ (b₁.natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
          have hb_le_x : (b₁.natAbs : ℝ) ≤ x := by linarith only [hb1_le_y₀, hy₀_le_x, hy₀_pos]
          have h1 : (emb n : ℝ) ≤ ((a₁ : ℝ) + 1) * x := by
            have ha1_nn : (0 : ℝ) ≤ (a₁ : ℝ) := Nat.cast_nonneg a₁
            nlinarith only [hemb_eq, hnx_hi, hbR, hb_le_x, ha1_nn]
          have h2 : emb n ≤ ⌊((a₁ : ℝ) + 1) * x⌋₊ := Nat.le_floor h1
          omega
        have hinv : (1 : ℝ) / (n : ℝ) ≤ ((a₁ : ℝ) + 1) / (emb n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hy0_lt_n, hy₀_pos, show (0 : ℝ) ≤ (b₁.natAbs : ℝ) by positivity]
          have hemb_pos : (0 : ℝ) < (emb n : ℝ) := by linarith only [hge_half_n, hn_pos]
          rw [div_le_div_iff₀ hn_pos hemb_pos]
          have hbR : (b₁ : ℝ) ≤ (b₁.natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
          linarith only [hemb_eq, hbR, hy0_lt_n, hy₀_pos]
        exact ⟨hpos_int, Finset.mem_Icc.mpr ⟨hemb_ge_L, hemb_le_R⟩, hinv⟩
      have hinj : Set.InjOn emb S_lg := by
        intro n1 hn1 n2 hn2 heq
        have hp1 := (hn_props n1 hn1).1
        have hp2 := (hn_props n2 hn2).1
        have hZ : (a₁ : ℤ) * (n1 : ℤ) + b₁ = (a₁ : ℤ) * (n2 : ℤ) + b₁ := by
          have h1 := congrArg (fun k : ℕ => (k : ℤ)) heq
          dsimp only [emb] at h1
          rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h1
        have : (a₁ : ℤ) * (n1 : ℤ) = (a₁ : ℤ) * (n2 : ℤ) := by linarith only [hZ]
        have ha0 : (a₁ : ℤ) ≠ 0 := by omega
        have : (n1 : ℤ) = (n2 : ℤ) := mul_left_cancel₀ ha0 this
        exact_mod_cast this
      have hstep_inj : ∑ n ∈ S_lg,
            (if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ then g1' ((a₁ : ℤ) * (n : ℤ) + b₁).toNat else 0) / (n : ℝ) ≤
          ((a₁ : ℝ) + 1) * ∑ m ∈ Finset.Icc L R, g1' m / (m : ℝ) := by
        calc ∑ n ∈ S_lg, _
            ≤ ∑ n ∈ S_lg, ((a₁ : ℝ) + 1) * (g1' (emb n) / (emb n : ℝ)) := by
              refine Finset.sum_le_sum (fun n hn => ?_)
              obtain ⟨hpos, hmem, hinv⟩ := hn_props n hn
              rw [if_pos hpos]
              have hgnn : 0 ≤ g1' (emb n) := norm_nonneg _
              calc g1' (emb n) / (n : ℝ) = g1' (emb n) * (1 / (n : ℝ)) := by ring
                _ ≤ g1' (emb n) * (((a₁ : ℝ) + 1) / (emb n : ℝ)) := mul_le_mul_of_nonneg_left hinv hgnn
                _ = ((a₁ : ℝ) + 1) * (g1' (emb n) / (emb n : ℝ)) := by ring
          _ = ((a₁ : ℝ) + 1) * ∑ n ∈ S_lg, g1' (emb n) / (emb n : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = ((a₁ : ℝ) + 1) * ∑ m ∈ S_lg.image emb, g1' m / (m : ℝ) := by
              rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
          _ ≤ ((a₁ : ℝ) + 1) * ∑ m ∈ Finset.Icc L R, g1' m / (m : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ =>
                div_nonneg (norm_nonneg _) (Nat.cast_nonneg m))
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
              exact (hn_props n hn).2.1
      have habel := abel_weighted_sum_le g1' (fun m => norm_nonneg _) L R hL1 hLR
        (ε / (50 * ((a₁ : ℝ) + 1))) (by positivity) (fun k hk => by
          have hkL : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hfl_k : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
          simpa [hfl_k] using hmean_le (k : ℝ) (le_trans hL_ge_y0 hkL))
      have hRL : (R : ℝ) / (L : ℝ) ≤ 4 * ((a₁ : ℝ) + 1) * ω := by
        have hR_le : (R : ℝ) ≤ 2 * ((a₁ : ℝ) + 1) * x := by
          have hfl : (⌊((a₁ : ℝ) + 1) * x⌋₊ : ℝ) ≤ ((a₁ : ℝ) + 1) * x := Nat.floor_le (by positivity)
          have hx1 : (1 : ℝ) ≤ ((a₁ : ℝ) + 1) * x := by
            have h1 : (1 : ℝ) ≤ x := by linarith only [hx_ge_exp, hB10, Real.add_one_le_exp B_log]
            nlinarith only [h1, show (0 : ℝ) ≤ (a₁ : ℝ) by positivity]
          simp only [R]; push_cast; linarith only [hfl, hx1]
        calc (R : ℝ) / (L : ℝ)
            ≤ (2 * ((a₁ : ℝ) + 1) * x) / ((x / ω) / 2) :=
              div_le_div₀ (by positivity) hR_le (by positivity) hL_ge_xω
          _ = 4 * ((a₁ : ℝ) + 1) * ω := by
              have hx0 : x ≠ 0 := hx_pos.ne'
              have hω0 : ω ≠ 0 := hω_pos.ne'
              field_simp; ring
      have hlogRL : 2 + Real.log ((R : ℝ) / (L : ℝ)) ≤ 2 * Real.log ω := by
        have h1 : Real.log ((R : ℝ) / (L : ℝ)) ≤ Real.log (4 * ((a₁ : ℝ) + 1) * ω) :=
          Real.log_le_log (by exact_mod_cast (show 0 < (R : ℝ) / (L : ℝ) by positivity)) hRL
        rw [Real.log_mul (by positivity) hω_pos.ne'] at h1
        linarith only [h1, hB_a, hlogω_geB, hB10]
      calc ∑ n ∈ S_lg, _
          ≤ ((a₁ : ℝ) + 1) * ((ε / (50 * ((a₁ : ℝ) + 1))) * (2 + Real.log ((R : ℝ) / (L : ℝ)))) :=
            le_trans hstep_inj (mul_le_mul_of_nonneg_left habel (by positivity))
        _ = (ε / 50) * (2 + Real.log ((R : ℝ) / (L : ℝ))) := by
            have ha0 : ((a₁ : ℝ) + 1) ≠ 0 := by positivity
            field_simp
        _ ≤ (ε / 50) * (2 * Real.log ω) := mul_le_mul_of_nonneg_left hlogRL (by positivity)
        _ ≤ (ε / 2) * Real.log ω := by nlinarith only [hε, hlogω_pos]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hsum_eps : (ε / 4) * Real.log ω + (ε / 2) * Real.log ω ≤ ε * Real.log ω := by
    nlinarith only [hε, hlogω_pos]
  linarith only [htri, hsplit, hsmall_bd, hlarge_bd, hsum_eps]

theorem prove_claim_9_helper
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (mertens_second : ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log x)| ≤ 200) :
    claim_9 := by
  intro H_unit a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  set K₀ : ℝ := max 2000 (max (16 / ε) (2 * Real.log (7200 * ((a₁ : ℝ) + 1) * Real.exp 201 / ε) + 2))
  have hK₀_2000 : 2000 ≤ K₀ := le_max_left _ _
  have hK₀_eps : 16 / ε ≤ K₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK₀_exp : 2 * Real.log (7200 * ((a₁ : ℝ) + 1) * Real.exp 201 / ε) + 2 ≤ K₀ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hK₀_pos : 0 < K₀ := by linarith only [hK₀_2000]
  obtain ⟨A_unit, hAu1, hHu⟩ := H_unit a₁ a₂ ha₁ ha₂ b₁ b₂ hdet (ε / 2) (by positivity)
  set B_log : ℝ := max 10 (max (K₀ * max 10 (2 * Real.log (100 * ((a₁ : ℝ) + 1) / ε + (b₁.natAbs : ℝ) + 10) + 4))
      (20 * (2 + Real.log (4 * ((a₁ : ℝ) + 1)))))
  set A₀ : ℝ := max (2 * A_unit) (max (2 * (K₀ ^ 2 + K₀) + 10) (max (Real.exp B_log) (4 * ((b₁.natAbs : ℝ) + 10))))
  have hA₀1 : 1 ≤ A₀ := le_trans (by linarith only [hAu1]) (le_max_left _ _)
  refine ⟨A₀, hA₀1, ?_⟩
  intro A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd _ hNP
  have hA_unit : 2 * A_unit ≤ A := le_trans (le_max_left _ _) hA
  have hA_K : 2 * (K₀ ^ 2 + K₀) + 10 ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hA_exp : Real.exp B_log ≤ A := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hA
  have hω_ge_exp : Real.exp B_log ≤ ω := le_trans hA_exp hAω
  have hx_ge_exp : Real.exp B_log ≤ x := le_trans hω_ge_exp hωx
  have hB10 : 10 ≤ B_log := le_max_left _ _
  have hlogω_geB : B_log ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos B_log) hω_ge_exp; rwa [Real.log_exp] at this
  have hlogω_pos : 0 < Real.log ω := by linarith only [hB10, hlogω_geB]
  have hω_pos : 0 < ω := lt_of_lt_of_le (Real.exp_pos B_log) hω_ge_exp
  have hx_pos : 0 < x := lt_of_lt_of_le hω_pos hωx
  let g1' : ℕ → ℝ := fun n => ‖g₁ n‖
  have hg1'_mult : IsRealMultiplicative g1' :=
    ⟨by simp [g1', hg₁.1], fun m n hm hn hcop => by simp [g1', hg₁.2 m n hm hn hcop]⟩
  have hg1'_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ g1' n ∧ g1' n ≤ 1 :=
    fun n hn => ⟨norm_nonneg _, (hbd n hn).1⟩
  set P_x := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  by_cases hcase : K₀ ≤ ∑ p ∈ P_x, (1 - g1' p) / (p : ℝ)
  · exact prove_claim_9_case1 harmonic_upper mertens_second ha₁ hε hK₀_2000 hK₀_eps hK₀_exp
      hB10 (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
      hω_ge_exp hωx hg₁ hbd hcase
  · -- CASE 2: ∑_{p <= x} (1 - |g₁(p)|) / p < K₀ -> random multiplicative model + Markov!
    push Not at hcase
    set N : ℕ := ⌊max ((a₁ : ℝ) * x + (b₁.natAbs : ℝ)) x⌋₊ + 2
    obtain ⟨Ω, instF, prob, rm, hprob_nn, hprob_sum, hrm_props, hrm_exp⟩ :=
      random_mult_model N g1' hg1'_mult hg1'_bd
    let g1_of : Ω → ℕ → ℂ := fun σ n => (rm σ n : ℂ) * multPhase g₁ n
    have hg1_props : ∀ σ : Ω, IsMultiplicative (g1_of σ) ∧ ∀ n : ℕ, 1 ≤ n → ‖g1_of σ n‖ = 1 := by
      intro σ
      refine ⟨⟨by simp [g1_of, (hrm_props σ).1.1, (isMult_multPhase g₁).1], ?_⟩, ?_⟩
      · intro m n hm hn hcop
        dsimp only [g1_of]
        rw [(hrm_props σ).1.2 m n hm hn hcop, (isMult_multPhase g₁).2 m n hm hn hcop]
        push_cast; ring
      · intro n _
        dsimp only [g1_of]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, (hrm_props σ).2 n, norm_multPhase, mul_one]
    let Z : Ω → ℝ := fun σ => ∑ p ∈ P_x, (1 - rm σ p) / (p : ℝ)
    have hZ_nn : ∀ σ : Ω, 0 ≤ Z σ := by
      intro σ
      refine Finset.sum_nonneg (fun p _ => div_nonneg ?_ (Nat.cast_nonneg p))
      have := (abs_le.mp (le_of_eq ((hrm_props σ).2 p))).2
      linarith only [this]
    have hZ_exp : ∑ σ : Ω, prob σ * Z σ < K₀ := by
      have heq : ∑ σ : Ω, prob σ * Z σ = ∑ p ∈ P_x, (1 - g1' p) / (p : ℝ) := by
        dsimp only [Z]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpN : p ≤ N := by
          have hp_fl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hx_le : ⌊x⌋₊ ≤ ⌊max ((a₁ : ℝ) * x + (b₁.natAbs : ℝ)) x⌋₊ := Nat.floor_mono (le_max_right _ _)
          omega
        have hrew : ∑ σ : Ω, prob σ * ((1 - rm σ p) / (p : ℝ)) =
            ((∑ σ : Ω, prob σ) - (∑ σ : Ω, prob σ * rm σ p)) / (p : ℝ) := by
          rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun σ _ => by ring)
        rw [hrew, hprob_sum, hrm_exp p (Finset.mem_Icc.mpr ⟨hp1, hpN⟩)]
      linarith only [heq, hcase]
    set Bad : Finset Ω := Finset.univ.filter (fun σ => K₀ ^ 2 ≤ Z σ)
    have hBad_prob : ∑ σ ∈ Bad, prob σ ≤ 1 / K₀ := by
      have hmarkov : (∑ σ ∈ Bad, prob σ) * K₀ ^ 2 ≤ ∑ σ : Ω, prob σ * Z σ := by
        rw [Finset.sum_mul]
        calc ∑ σ ∈ Bad, prob σ * K₀ ^ 2
            ≤ ∑ σ ∈ Bad, prob σ * Z σ := Finset.sum_le_sum (fun σ hσ =>
              mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 (hprob_nn σ))
          _ ≤ ∑ σ : Ω, prob σ * Z σ := Finset.sum_le_univ_sum_of_nonneg (fun σ => mul_nonneg (hprob_nn σ) (hZ_nn σ))
      have hleK : (∑ σ ∈ Bad, prob σ) * K₀ ^ 2 ≤ K₀ := le_trans hmarkov hZ_exp.le
      rw [le_div_iff₀ hK₀_pos]
      nlinarith only [hleK, hK₀_pos]
    have hGood_NP : ∀ σ : Ω, σ ∉ Bad → NonPretentiousAt (g1_of σ) x (A / 2) := by
      intro σ hgood q hq1 hqA χ t ht
      have hZ_lt : Z σ < K₀ ^ 2 := by
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hgood
        linarith only [hgood]
      have hA_pos : 0 < A := by linarith only [hA_K, hK₀_pos, sq_nonneg K₀]
      have hNP_orig := hNP q hq1 (by linarith only [hqA, hA_pos]) χ t (by
        have hhalf : (A / 2) * x ≤ A * x := by nlinarith only [hA_pos, hx_pos]
        linarith only [ht, hhalf])
      have hdiff : ∑ p ∈ P_x, (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) -
          ∑ p ∈ P_x, (1 - (g1_of σ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) ≤
          Z σ + ∑ p ∈ P_x, (1 - g1' p) / (p : ℝ) := by
        dsimp only [Z]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpP := (Finset.mem_filter.mp hp).2
        have hrew : (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) -
            (1 - (g1_of σ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) =
            ((g1_of σ p - g₁ p) * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re / (p : ℝ) := by
          have : ((g1_of σ p - g₁ p) * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re =
              (g1_of σ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re -
              (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re := by
            rw [sub_mul, sub_mul, Complex.sub_re]
          rw [this]; ring
        rw [hrew, show (1 - rm σ p) / (p : ℝ) + (1 - g1' p) / (p : ℝ) = ((1 - rm σ p) + (1 - g1' p)) / (p : ℝ) by ring]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
        have hre_le : ((g1_of σ p - g₁ p) * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤
            ‖(g1_of σ p - g₁ p) * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))‖ :=
          Complex.re_le_norm _
        have hnorm_le : ‖(g1_of σ p - g₁ p) * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤
            ‖g1_of σ p - g₁ p‖ := by
          rw [norm_mul, norm_mul, norm_star, norm_prime_cpow_neg_it hpP t, mul_one]
          exact mul_le_of_le_one_right (norm_nonneg _) (dirichletChar_norm_le_one hq1 χ _)
        have hg_diff : ‖g1_of σ p - g₁ p‖ ≤ (1 - rm σ p) + (1 - g1' p) := by
          dsimp only [g1_of]
          rw [mult_eq_norm_mul_phase hg₁ hpP.one_le, ← sub_mul, norm_mul, norm_multPhase, mul_one,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hrm_le : rm σ p ≤ 1 := (abs_le.mp (le_of_eq ((hrm_props σ).2 p))).2
          have hg1_le : g1' p ≤ 1 := (hg1'_bd p hpP.one_le).2
          have hg1_eq : g1' p = ‖g₁ p‖ := rfl
          rw [abs_le]
          constructor <;> linarith only [hrm_le, hg1_le, hg1_eq]
        exact le_trans hre_le (le_trans hnorm_le hg_diff)
      linarith only [hNP_orig, hdiff, hZ_lt, hcase, hA_K]
    have hexp_pt : ∀ n ∈ logInterval x ω,
        evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) = ∑ σ : Ω, (prob σ : ℂ) * evalPos (g1_of σ) ((a₁ : ℤ) * (n : ℤ) + b₁) := by
      intro n hn
      unfold evalPos
      by_cases hpos : (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁
      · rw [if_pos hpos]; simp_rw [if_pos hpos]
        set m := ((a₁ : ℤ) * (n : ℤ) + b₁).toNat
        have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by
          have hnx : (n : ℝ) ≤ x := (Finset.mem_filter.mp hn).2.2
          have hb : (b₁ : ℝ) ≤ (b₁.natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
          have h2 : (m : ℝ) ≤ (a₁ : ℝ) * x + (b₁.natAbs : ℝ) := by
            have : (m : ℤ) = (a₁ : ℤ) * (n : ℤ) + b₁ := Int.toNat_of_nonneg (by omega)
            have : (m : ℝ) = (a₁ : ℝ) * (n : ℝ) + (b₁ : ℝ) := by exact_mod_cast this
            nlinarith only [this, hnx, hb, show (0 : ℝ) ≤ (a₁ : ℝ) by positivity]
          have h3 : (m : ℝ) ≤ max ((a₁ : ℝ) * x + (b₁.natAbs : ℝ)) x := le_trans h2 (le_max_left _ _)
          have h4 := Nat.lt_floor_add_one (max ((a₁ : ℝ) * x + (b₁.natAbs : ℝ)) x)
          have h5 : (m : ℝ) < (N : ℝ) := by simp only [N]; push_cast; linarith only [h3, h4]
          exact_mod_cast h5.le
        rw [mult_eq_norm_mul_phase hg₁ hm1, show ‖g₁ m‖ = g1' m from rfl,
          ← hrm_exp m (Finset.mem_Icc.mpr ⟨hm1, hmN⟩), Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun σ _ => by dsimp only [g1_of]; push_cast; ring)
      · rw [if_neg hpos]; simp [hpos]
    have hlogW_le : logWeight x ω ≤ 2 * Real.log ω :=
      logWeight_le_two_log harmonic_upper (le_trans (Real.exp_le_exp.mpr (by linarith only [hB10])) hω_ge_exp) hωx
    have hsum_eq : ∑ n ∈ logInterval x ω,
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
        ∑ σ : Ω, (prob σ : ℂ) * ∑ n ∈ logInterval x ω,
          (evalPos (g1_of σ) ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) := by
      have h1 : ∀ n ∈ logInterval x ω,
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
          ∑ σ : Ω, (prob σ : ℂ) * ((evalPos (g1_of σ) ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)) := by
        intro n hn; rw [hexp_pt n hn, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl (fun σ _ => by ring)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun σ _ => by rw [Finset.mul_sum])
    rw [hsum_eq]
    have hnorm_triv : ∀ σ : Ω,
        ‖∑ n ∈ logInterval x ω,
          (evalPos (g1_of σ) ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
        2 * Real.log ω := by
      intro σ
      refine le_trans (le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))) hlogW_le
      rw [norm_div, norm_mul, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have h1 : ‖evalPos (g1_of σ) ((a₁ : ℤ) * (n : ℤ) + b₁)‖ ≤ 1 := by
        unfold evalPos; split_ifs with hp; exact le_of_eq ((hg1_props σ).2 _ (by omega)); simp
      have h2 : ‖evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)‖ ≤ 1 := by
        unfold evalPos; split_ifs with hp; exact (hbd _ (by omega)).2; simp
      exact mul_le_one₀ h1 (norm_nonneg _) h2
    calc ‖∑ σ : Ω, (prob σ : ℂ) * ∑ n ∈ logInterval x ω,
            (evalPos (g1_of σ) ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖
        ≤ ∑ σ : Ω, prob σ * ‖∑ n ∈ logInterval x ω,
            (evalPos (g1_of σ) ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun σ _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hprob_nn σ)]
      _ ≤ ∑ σ : Ω, prob σ * ((ε / 2) * Real.log ω + if σ ∈ Bad then 2 * Real.log ω else 0) := by
          refine Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left ?_ (hprob_nn σ))
          by_cases hbad : σ ∈ Bad
          · rw [if_pos hbad]; linarith only [hnorm_triv σ, show 0 ≤ (ε / 2) * Real.log ω by positivity]
          · rw [if_neg hbad, add_zero]
            exact hHu (A / 2) (by linarith only [hA_unit]) x ω (by linarith only [hAω, hA_K, hK₀_pos, sq_nonneg K₀]) hωx
              (g1_of σ) g₂ (hg1_props σ).1 hg₂
              (fun n hn => ⟨le_of_eq ((hg1_props σ).2 n hn), (hbd n hn).2⟩)
              (hg1_props σ).2 (hGood_NP σ hbad)
      _ = (∑ σ : Ω, prob σ) * ((ε / 2) * Real.log ω) + (∑ σ ∈ Bad, prob σ) * (2 * Real.log ω) := by
          have : ∀ σ : Ω, prob σ * ((ε / 2) * Real.log ω + if σ ∈ Bad then 2 * Real.log ω else 0) =
              prob σ * ((ε / 2) * Real.log ω) + (if σ ∈ Bad then prob σ * (2 * Real.log ω) else 0) := by
            intro σ; split_ifs <;> ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
          have : Finset.univ.filter (fun σ : Ω => σ ∈ Bad) = Bad := by ext σ; simp
          rw [this, ← Finset.sum_mul]
      _ ≤ 1 * ((ε / 2) * Real.log ω) + (1 / K₀) * (2 * Real.log ω) := by
          rw [hprob_sum]; gcongr
      _ ≤ ε * Real.log ω := by
          have h2K : 2 / K₀ ≤ ε / 2 := by
            have h1 := (div_le_iff₀ hε).mp hK₀_eps
            rw [div_le_div_iff₀ hK₀_pos (by norm_num)]
            linarith only [h1]
          have hrew : 1 * ((ε / 2) * Real.log ω) + (1 / K₀) * (2 * Real.log ω) = (ε / 2 + 2 / K₀) * Real.log ω := by ring
          nlinarith only [h2K, hlogω_pos, hrew]

-- ============================================================================

-- Part 10: Dirichlet Convolution, Proposition 2.2, Corollary 1.5, and Reduction

-- ============================================================================

-- ============================================================================
-- Part A: Dirichlet Convolution g = compMultOf g * dirConvDefect g
-- ============================================================================

noncomputable def compMultOf (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (g p) ^ (n.factorization p)

noncomputable def dirConvDefect (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (g (p ^ n.factorization p) - g p * g (p ^ (n.factorization p - 1)))

theorem compMultOf_prime (g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : compMultOf g p = g p := by
  simp [compMultOf, hp.ne_zero, hp.primeFactors, hp.factorization_self]

theorem compMultOf_isCompletelyMult (g : ℕ → ℂ) : IsCompletelyMultiplicative (compMultOf g) := by
  refine ⟨by simp [compMultOf], ?_⟩
  intro m n hm hn
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [compMultOf, if_neg hmn, if_neg (show m ≠ 0 by omega), if_neg (show n ≠ 0 by omega)]
  have hm_sub : m.primeFactors ⊆ (m * n).primeFactors := by
    rw [Nat.primeFactors_mul (by omega) (by omega)]; exact Finset.subset_union_left
  have hn_sub : n.primeFactors ⊆ (m * n).primeFactors := by
    rw [Nat.primeFactors_mul (by omega) (by omega)]; exact Finset.subset_union_right
  have h1 : ∏ p ∈ m.primeFactors, g p ^ m.factorization p =
      ∏ p ∈ (m * n).primeFactors, g p ^ m.factorization p :=
    Finset.prod_subset hm_sub (fun p _ hpnot => by
      have h0 : m.factorization p = 0 := by
        by_contra hne
        exact hpnot (by rw [← Nat.support_factorization m, Finsupp.mem_support_iff]; exact hne)
      simp [h0])
  have h2 : ∏ p ∈ n.primeFactors, g p ^ n.factorization p =
      ∏ p ∈ (m * n).primeFactors, g p ^ n.factorization p :=
    Finset.prod_subset hn_sub (fun p _ hpnot => by
      have h0 : n.factorization p = 0 := by
        by_contra hne
        exact hpnot (by rw [← Nat.support_factorization n, Finsupp.mem_support_iff]; exact hne)
      simp [h0])
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, pow_add]

theorem compMultOf_isMult (g : ℕ → ℂ) : IsMultiplicative (compMultOf g) :=
  let h := compMultOf_isCompletelyMult g
  ⟨h.1, fun m n hm hn _ => h.2 m n hm hn⟩

theorem norm_compMultOf (g : ℕ → ℂ) (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖compMultOf g n‖ = 1 := by
  simp only [compMultOf, if_neg (show n ≠ 0 by omega), norm_prod]
  exact Finset.prod_eq_one (fun p hp => by
    rw [norm_pow, hg p (Nat.prime_of_mem_primeFactors hp).one_le, one_pow])

theorem dirConvDefect_isMult (g : ℕ → ℂ) : IsMultiplicative (dirConvDefect g) := by
  refine ⟨by simp [dirConvDefect], ?_⟩
  intro m n hm hn hcop
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [dirConvDefect, if_neg hmn, if_neg (show m ≠ 0 by omega), if_neg (show n ≠ 0 by omega)]
  rw [Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpn : ¬ p ∣ n := fun hd =>
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, by omega⟩)
    have hfeq : (m * n).factorization p = m.factorization p := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
    rw [hfeq]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpm : ¬ p ∣ m := fun hd =>
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, by omega⟩)
    have hfeq : (m * n).factorization p = n.factorization p := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]
    rw [hfeq]

theorem dirConvDefect_prime {g : ℕ → ℂ} (hg1 : g 1 = 1) {p : ℕ} (hp : p.Prime) :
    dirConvDefect g p = 0 := by
  simp [dirConvDefect, hp.ne_zero, hp.primeFactors, hp.factorization_self, hg1]

theorem dirConvDefect_primePow {g : ℕ → ℂ} {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    dirConvDefect g (p ^ k) = g (p ^ k) - g p * g (p ^ (k - 1)) := by
  have hk0 : k ≠ 0 := by omega
  simp only [dirConvDefect, if_neg (Nat.pow_pos hp.pos (n := k)).ne',
    Nat.primeFactors_pow p hk0, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

theorem norm_dirConvDefect_primePow_le {g : ℕ → ℂ} (hbd : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ‖dirConvDefect g (p ^ k)‖ ≤ 2 := by
  rw [dirConvDefect_primePow hp hk]
  calc ‖g (p ^ k) - g p * g (p ^ (k - 1))‖
      ≤ ‖g (p ^ k)‖ + ‖g p * g (p ^ (k - 1))‖ := norm_sub_le _ _
    _ = ‖g (p ^ k)‖ + ‖g p‖ * ‖g (p ^ (k - 1))‖ := by rw [norm_mul]
    _ ≤ 1 + 1 * 1 := by
        have h1 := hbd (p ^ k) (Nat.one_le_pow k p hp.pos)
        have h2 := hbd p hp.one_le
        have h3 := hbd (p ^ (k - 1)) (Nat.one_le_pow (k - 1) p hp.pos)
        nlinarith [norm_nonneg (g p), norm_nonneg (g (p ^ (k - 1)))]
    _ = 2 := by norm_num

theorem norm_dirConvDefect_le_self {g : ℕ → ℂ} (hbd : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) : ‖dirConvDefect g d‖ ≤ (d : ℝ) := by
  simp only [dirConvDefect, if_neg (show d ≠ 0 by omega), norm_prod]
  have h1 : ∏ p ∈ d.primeFactors, ‖g (p ^ d.factorization p) - g p * g (p ^ (d.factorization p - 1))‖ ≤
      ∏ p ∈ d.primeFactors, (p : ℝ) := by
    have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ d.primeFactors) →
        ∏ p ∈ s, ‖g (p ^ d.factorization p) - g p * g (p ^ (d.factorization p - 1))‖ ≤
        ∏ p ∈ s, (p : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_pf := hs a (Finset.mem_insert_self a s)
        have haP := Nat.prime_of_mem_primeFactors ha_pf
        have hk1 : 1 ≤ d.factorization a :=
          Nat.Prime.factorization_pos_of_dvd haP (by omega) (Nat.dvd_of_mem_primeFactors ha_pf)
        have hterm : ‖g (a ^ d.factorization a) - g a * g (a ^ (d.factorization a - 1))‖ ≤ (a : ℝ) := by
          have := norm_dirConvDefect_primePow_le hbd haP hk1
          rw [dirConvDefect_primePow haP hk1] at this
          have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haP.two_le
          linarith
        exact mul_le_mul hterm (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg a)
    exact hprod_le d.primeFactors (fun _ h => h)
  have h2 : ∏ p ∈ d.primeFactors, (p : ℝ) ≤ (d : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)
  exact le_trans h1 h2

theorem dirConv_eq_self {g : ℕ → ℂ} (hg : IsMultiplicative g) :
    ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, dirConvDefect g d * compMultOf g (n / d) = g n := by
  -- First prove for prime powers p^k
  have hpp : ∀ p k : ℕ, p.Prime →
      ∑ d ∈ (p ^ k).divisors, dirConvDefect g d * compMultOf g (p ^ k / d) = g (p ^ k) := by
    intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hdiv : ∀ j ∈ Finset.range (k + 1),
        dirConvDefect g (p ^ j) * compMultOf g (p ^ k / p ^ j) =
        dirConvDefect g (p ^ j) * (g p) ^ (k - j) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_div : p ^ k / p ^ j = p ^ (k - j) := Nat.pow_div hjk hp.pos
      rw [hpow_div]
      congr 1
      by_cases hkj : k - j = 0
      · simp [hkj, (compMultOf_isCompletelyMult g).1]
      · simp [compMultOf, hp.ne_zero, Nat.primeFactors_pow p hkj, hp.primeFactors, hp.factorization_pow]
    rw [Finset.sum_congr rfl hdiv]
    clear hdiv
    induction k with
    | zero => simp [dirConvDefect, hg.1]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ x ∈ Finset.range (m + 1), dirConvDefect g (p ^ x) * g p ^ (m + 1 - x) =
          g p * ∑ x ∈ Finset.range (m + 1), dirConvDefect g (p ^ x) * g p ^ (m - x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hxm : x ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have : m + 1 - x = (m - x) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hsplit, ih, Nat.sub_self, pow_zero, mul_one, dirConvDefect_primePow hp (by omega)]
      simp only [Nat.add_sub_cancel]
      ring
  -- Second, prove multiplicativity of convolution by strong induction on n!
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases h1 : n = 1
    · subst h1; simp [dirConvDefect, compMultOf, hg.1]
    · set p := n.minFac
      have hpP : p.Prime := Nat.minFac_prime h1
      set k := n.factorization p
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hpP (by omega) (Nat.minFac_dvd n)
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hpP.pos
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0; have hm0 : m = 0 := Nat.lt_one_iff.mp h0
        rw [hm0, mul_zero] at hm_eq; omega
      have hp_not_m : ¬ p ∣ m := by
        intro hpm
        have : p ^ (k + 1) ∣ n := by
          rcases hpm with ⟨t, ht⟩; refine ⟨t, ?_⟩; rw [← hm_eq, ht, pow_succ]; ring
        have := (hpP.pow_dvd_iff_le_factorization (by omega)).mp this
        omega
      have hcop : Nat.Coprime (p ^ k) m := (hpP.coprime_iff_not_dvd.mpr hp_not_m).pow_left k
      have hm_lt : m < n := by
        have h2 : 2 ≤ p ^ k := le_trans hpP.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      rw [← hm_eq, hg.2 (p ^ k) m hpk1 hm1 hcop, ← hpp p k hpP, ← ih m hm_lt hm1, Finset.sum_mul_sum,
        ← Finset.sum_product']
      -- Biject (p^k).divisors ×ˢ m.divisors to (p^k * m).divisors via (d1, d2) ↦ d1 * d2
      symm
      refine Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨h1d, h2d⟩
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1d) (Nat.dvd_of_mem_divisors h2d),
          Nat.mul_ne_zero (by omega) (by omega)⟩
      · intro ab1 hab1 ab2 hab2 heq
        rcases Finset.mem_product.mp hab1 with ⟨h1a, h1b⟩
        rcases Finset.mem_product.mp hab2 with ⟨h2a, h2b⟩
        have hd1a := Nat.dvd_of_mem_divisors h1a
        have hd1b := Nat.dvd_of_mem_divisors h1b
        have hd2a := Nat.dvd_of_mem_divisors h2a
        have hd2b := Nat.dvd_of_mem_divisors h2b
        have hcop12 : Nat.Coprime ab1.1 ab2.2 := (hcop.coprime_dvd_left hd1a).coprime_dvd_right hd2b
        have hcop21 : Nat.Coprime ab2.1 ab1.2 := (hcop.coprime_dvd_left hd2a).coprime_dvd_right hd1b
        have ha_eq : ab1.1 = ab2.1 := Nat.dvd_antisymm
          (hcop12.dvd_of_dvd_mul_right ⟨ab1.2, by linarith⟩)
          (hcop21.dvd_of_dvd_mul_right ⟨ab2.2, by linarith⟩)
        have ha_pos : 0 < ab1.1 := Nat.pos_of_dvd_of_pos hd1a (by omega)
        have hb_eq : ab1.2 = ab2.2 := Nat.eq_of_mul_eq_mul_left ha_pos (ha_eq ▸ heq)
        exact Prod.ext ha_eq hb_eq
      · intro d hd
        have hddvd := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hddvd (Nat.mul_pos (by omega) (by omega))
        refine ⟨(Nat.gcd d (p ^ k), Nat.gcd d m), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (by omega)⟩,
           Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (by omega)⟩⟩, ?_⟩
        have hcop_g : Nat.Coprime (Nat.gcd d (p ^ k)) (Nat.gcd d m) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d (p ^ k))).coprime_dvd_right (Nat.gcd_dvd_right d m)
        have h1 : Nat.gcd d (p ^ k) * Nat.gcd d m ∣ d :=
          hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d (p ^ k)) (Nat.gcd_dvd_left d m)
        have h2 : d ∣ Nat.gcd d (p ^ k) * Nat.gcd d m := by
          set g1 := Nat.gcd d (p ^ k)
          have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left (p ^ k) hd_pos
          have hq_dvd_d : d / g1 ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d (p ^ k))
          have hcop_q : Nat.Coprime (d / g1) (p ^ k / g1) := Nat.coprime_div_gcd_div_gcd hg1_pos
          have hq_dvd_prod : d / g1 ∣ (p ^ k / g1) * m := by
            rcases hddvd with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            have h1' : g1 * (d / g1) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d (p ^ k))
            have h2' : g1 * (p ^ k / g1) = p ^ k := Nat.mul_div_cancel' (Nat.gcd_dvd_right d (p ^ k))
            have : g1 * ((p ^ k / g1) * m) = g1 * ((d / g1) * t) := by
              calc g1 * ((p ^ k / g1) * m) = (g1 * (p ^ k / g1)) * m := by ring
                _ = p ^ k * m := by rw [h2']
                _ = d * t := ht
                _ = (g1 * (d / g1)) * t := by rw [h1']
                _ = g1 * ((d / g1) * t) := by ring
            exact Nat.eq_of_mul_eq_mul_left hg1_pos this
          have hq_dvd_m : d / g1 ∣ m := hcop_q.dvd_of_dvd_mul_left hq_dvd_prod
          have hq_dvd_g2 : d / g1 ∣ Nat.gcd d m := Nat.dvd_gcd hq_dvd_d hq_dvd_m
          have hd_eq : d = g1 * (d / g1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d (p ^ k))).symm
          conv_lhs => rw [hd_eq]
          exact mul_dvd_mul_left g1 hq_dvd_g2
        exact Nat.dvd_antisymm h1 h2
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨h1d, h2d⟩
        have hd1 := Nat.dvd_of_mem_divisors h1d
        have hd2 := Nat.dvd_of_mem_divisors h2d
        have ha_pos : 1 ≤ ab.1 := Nat.pos_of_dvd_of_pos hd1 (by omega)
        have hb_pos : 1 ≤ ab.2 := Nat.pos_of_dvd_of_pos hd2 (by omega)
        have hcop_ab : Nat.Coprime ab.1 ab.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
        have hq1_pos : 1 ≤ p ^ k / ab.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) ha_pos
        have hq2_pos : 1 ≤ m / ab.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hb_pos
        have hdiv_eq : p ^ k * m / (ab.1 * ab.2) = (p ^ k / ab.1) * (m / ab.2) := by
          rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩
          rw [hq1, hq2, Nat.mul_div_cancel_left _ ha_pos, Nat.mul_div_cancel_left _ hb_pos]
          have : ab.1 * q1 * (ab.2 * q2) = (ab.1 * ab.2) * (q1 * q2) := by ring
          rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos ha_pos hb_pos)]
        rw [(dirConvDefect_isMult g).2 ab.1 ab.2 ha_pos hb_pos hcop_ab, hdiv_eq,
          (compMultOf_isCompletelyMult g).2 _ _ hq1_pos hq2_pos]
        ring

-- Euler product bound for ∑ |h(d)| / (sqrt d * sqrt(sqrt d)) <= exp 12!
theorem sum_dirConvDefect_rpow_le {g : ℕ → ℂ} (hg : IsMultiplicative g)
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ‖dirConvDefect g d‖ / (Real.sqrt (d : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) ≤
      Real.exp 12 := by
  let w : ℕ → ℝ := fun n => ‖dirConvDefect g n‖ / (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => div_nonneg (norm_nonneg _) (by positivity)
  have hw_mult : IsRealMultiplicative w := by
    refine ⟨by simp [w, dirConvDefect], ?_⟩
    intro m n hm hn hcop
    dsimp only [w]
    rw [(dirConvDefect_isMult g).2 m n hm hn hcop, norm_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_mul (Real.sqrt_nonneg _)]
    ring
  set P := (Finset.Icc 1 M).filter Nat.Prime
  -- Step 1: Bound ∑_{d=1}^M w(d) <= ∏_{p ∈ P} ∑_{k=0}^M w(p^k) via Fintype.prod_sum
  have hprod_ge : ∑ d ∈ Finset.Icc 1 M, w d ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), w (p ^ k) := by
    have hd_prod : ∀ d ∈ Finset.Icc 1 M,
        w d = ∏ p : P, w (p.1 ^ d.factorization p.1) := by
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hdM := (Finset.mem_Icc.mp hd).2
      have hsub : d.primeFactors ⊆ P := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le,
          le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hdM⟩, hpP⟩
      have hwd : w d = ∏ p ∈ d.primeFactors, w (p ^ d.factorization p) := by
        -- Prove directly from factorization of dirConvDefect and sqrt!
        dsimp only [w]
        have hd_pf : (d : ℝ) = ∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℝ) := by
          rw [← Nat.cast_prod]; congr 1
          simpa only [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)).symm
        have hsqrt_prod : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ, (∀ x ∈ s, 0 ≤ f x) →
            Real.sqrt (∏ x ∈ s, f x) = ∏ x ∈ s, Real.sqrt (f x) := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
              ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
        have hsq1 : Real.sqrt (d : ℝ) = ∏ p ∈ d.primeFactors, Real.sqrt ((p ^ d.factorization p : ℕ) : ℝ) := by
          rw [hd_pf, hsqrt_prod _ _ (fun _ _ => Nat.cast_nonneg _)]
        have hsq2 : Real.sqrt (Real.sqrt (d : ℝ)) = ∏ p ∈ d.primeFactors, Real.sqrt (Real.sqrt ((p ^ d.factorization p : ℕ) : ℝ)) := by
          rw [hsq1, hsqrt_prod _ _ (fun _ _ => Real.sqrt_nonneg _)]
        have hnum : ‖dirConvDefect g d‖ = ∏ p ∈ d.primeFactors, ‖dirConvDefect g (p ^ d.factorization p)‖ := by
          simp only [dirConvDefect, if_neg (show d ≠ 0 by omega), norm_prod]
          refine Finset.prod_congr rfl (fun p hp => ?_)
          have hpP := Nat.prime_of_mem_primeFactors hp
          have hk1 : 1 ≤ d.factorization p :=
            Nat.Prime.factorization_pos_of_dvd hpP (by omega) (Nat.dvd_of_mem_primeFactors hp)
          rw [if_neg (Nat.pow_pos hpP.pos (n := d.factorization p)).ne',
            Nat.primeFactors_pow p (by omega), hpP.primeFactors, Finset.prod_singleton,
            hpP.factorization_pow, Finsupp.single_eq_same]
        rw [hnum, hsq2, hsq1, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      rw [hwd, Finset.prod_coe_sort P (fun p => w (p ^ d.factorization p))]
      refine Finset.prod_subset hsub (fun p hpP hpnot => ?_)
      have h0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hdv =>
        hpnot (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2, hdv, by omega⟩))
      simp [h0, hw_mult.1]
    rw [← Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range (M + 1), w (p ^ k))]
    have hrhs : (∏ p : P, ∑ k : Fin (M + 1), w (p.1 ^ k.val)) =
        ∏ p : P, ∑ k ∈ Finset.range (M + 1), w (p.1 ^ k) :=
      Finset.prod_congr rfl (fun p _ => Fin.sum_univ_eq_sum_range (fun k => w (p.1 ^ k)) (M + 1))
    rw [← hrhs, Fintype.prod_sum]
    let emb : ℕ → (P → Fin (M + 1)) := fun d p =>
      ⟨min (d.factorization p.1) M, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hinj : Set.InjOn emb (Finset.Icc 1 M) := by
      intro d1 hd1 d2 hd2 heq
      have h1_pos := (Finset.mem_Icc.mp hd1).1; have h1M := (Finset.mem_Icc.mp hd1).2
      have h2_pos := (Finset.mem_Icc.mp hd2).1; have h2M := (Finset.mem_Icc.mp hd2).2
      have hfac : d1.factorization = d2.factorization := by
        ext p
        by_cases hp : p ∈ P
        · have hval := congrArg (fun fn => (fn ⟨p, hp⟩).val) heq
          dsimp only [emb] at hval
          have hl1 : d1.factorization p ≤ M := by
            by_cases hd : p ∣ d1
            · have hpP := (Finset.mem_filter.mp hp).2
              have h1 : d1.factorization p < 2 ^ d1.factorization p := Nat.lt_two_pow_self
              have h2 : 2 ^ d1.factorization p ≤ p ^ d1.factorization p := Nat.pow_le_pow_left hpP.two_le _
              have h3 : p ^ d1.factorization p ≤ d1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d1 p)
              omega
            · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
          have hl2 : d2.factorization p ≤ M := by
            by_cases hd : p ∣ d2
            · have hpP := (Finset.mem_filter.mp hp).2
              have h1 : d2.factorization p < 2 ^ d2.factorization p := Nat.lt_two_pow_self
              have h2 : 2 ^ d2.factorization p ≤ p ^ d2.factorization p := Nat.pow_le_pow_left hpP.two_le _
              have h3 : p ^ d2.factorization p ≤ d2 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d2 p)
              omega
            · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
          rw [min_eq_left hl1, min_eq_left hl2] at hval; exact hval
        · have hn1 : d1.factorization p = 0 := by
            by_contra hne
            have hpf : p ∈ d1.primeFactors := by rw [← Nat.support_factorization d1, Finsupp.mem_support_iff]; exact hne
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le,
              le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpf)) h1M⟩, Nat.prime_of_mem_primeFactors hpf⟩)
          have hn2 : d2.factorization p = 0 := by
            by_contra hne
            have hpf : p ∈ d2.primeFactors := by rw [← Nat.support_factorization d2, Finsupp.mem_support_iff]; exact hne
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le,
              le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpf)) h2M⟩, Nat.prime_of_mem_primeFactors hpf⟩)
          rw [hn1, hn2]
      exact Nat.eq_of_factorization_eq (by omega) (by omega) (fun p => congrFun (congrArg DFunLike.coe hfac) p)
    have hval_eq : ∀ d ∈ Finset.Icc 1 M, w d = ∏ p : P, w (p.1 ^ (emb d p).val) := by
      intro d hd; rw [hd_prod d hd]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      have hd1 := (Finset.mem_Icc.mp hd).1; have hdM := (Finset.mem_Icc.mp hd).2
      have hle : d.factorization p.1 ≤ M := by
        by_cases hdv : p.1 ∣ d
        · have hpP := (Finset.mem_filter.mp p.2).2
          have h1 : d.factorization p.1 < 2 ^ d.factorization p.1 := Nat.lt_two_pow_self
          have h2 : 2 ^ d.factorization p.1 ≤ p.1 ^ d.factorization p.1 := Nat.pow_le_pow_left hpP.two_le _
          have h3 : p.1 ^ d.factorization p.1 ≤ d := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p.1)
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hdv]; omega
      simp only [emb, min_eq_left hle]
    calc ∑ d ∈ Finset.Icc 1 M, w d
        = ∑ d ∈ Finset.Icc 1 M, ∏ p : P, w (p.1 ^ (emb d p).val) := Finset.sum_congr rfl hval_eq
      _ = ∑ fn ∈ (Finset.Icc 1 M).image emb, ∏ p : P, w (p.1 ^ (fn p).val) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ fn : P → Fin (M + 1), ∏ p : P, w (p.1 ^ (fn p).val) :=
          Finset.sum_le_univ_sum_of_nonneg (fun fn => Finset.prod_nonneg (fun p _ => hw_nn _))
  -- Step 2: Bound each prime factor <= exp(6 / (p * sqrt p))
  have hfactor : ∀ p ∈ P, ∑ k ∈ Finset.range (M + 1), w (p ^ k) ≤
      Real.exp (6 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    set q : ℝ := Real.sqrt (p : ℝ) * Real.sqrt (Real.sqrt (p : ℝ))
    have hq_pos : 0 < q := by positivity
    have hq4 : q ^ 4 = (p : ℝ) ^ 3 := by
      have h1 : (Real.sqrt (Real.sqrt (p : ℝ))) ^ 4 = (p : ℝ) := by
        calc (Real.sqrt (Real.sqrt (p : ℝ))) ^ 4
            = ((Real.sqrt (Real.sqrt (p : ℝ))) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (p : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = (p : ℝ) := Real.sq_sqrt (by linarith)
      have h2 : (Real.sqrt (p : ℝ)) ^ 4 = (p : ℝ) ^ 2 := by
        calc (Real.sqrt (p : ℝ)) ^ 4 = ((Real.sqrt (p : ℝ)) ^ 2) ^ 2 := by ring
          _ = (p : ℝ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]
      calc q ^ 4 = (Real.sqrt (p : ℝ)) ^ 4 * (Real.sqrt (Real.sqrt (p : ℝ))) ^ 4 := by dsimp only [q]; ring
        _ = (p : ℝ) ^ 2 * (p : ℝ) := by rw [h2, h1]
        _ = (p : ℝ) ^ 3 := by ring
    have hq2 : q ^ 2 = (p : ℝ) * Real.sqrt (p : ℝ) := by
      dsimp only [q]
      calc (Real.sqrt (p : ℝ) * Real.sqrt (Real.sqrt (p : ℝ))) ^ 2
          = (Real.sqrt (p : ℝ)) ^ 2 * (Real.sqrt (Real.sqrt (p : ℝ))) ^ 2 := by ring
        _ = (p : ℝ) * Real.sqrt (p : ℝ) := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hq_ge : (3 / 2 : ℝ) ≤ q := by
      have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have h1 : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
        linarith
      have h4 : (3 / 2 : ℝ) ^ 4 ≤ q ^ 4 := by rw [hq4]; norm_num; linarith
      by_contra hlt; push Not at hlt
      have : q ^ 4 < (3 / 2 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hq_pos.le (by norm_num)
      linarith
    have hwk_pow : ∀ k : ℕ, Real.sqrt ((p ^ k : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p ^ k : ℕ) : ℝ)) = q ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.sqrt_nonneg _), pow_succ]
        have : Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt (p : ℝ) *
            (Real.sqrt (Real.sqrt ((p ^ j : ℕ) : ℝ)) * Real.sqrt (Real.sqrt (p : ℝ))) =
            (Real.sqrt ((p ^ j : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p ^ j : ℕ) : ℝ))) * q := by dsimp only [q]; ring
        rw [this, ih]
    have hsum_le : ∑ k ∈ Finset.range (M + 1), w (p ^ k) ≤ 1 + 6 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      by_cases hM0 : M = 0
      · subst hM0
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, hw_mult.1]
        have : (0 : ℝ) ≤ 6 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by positivity
        linarith
      · have h0 : Finset.range (M + 1) = insert 0 (insert 1 (Finset.Icc 2 M)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_zero, pow_one, hw_mult.1]
        have hw1 : w p = 0 := by simp [w, dirConvDefect_prime hg.1 hpP]
        rw [hw1, zero_add]
        have htail : ∑ k ∈ Finset.Icc 2 M, w (p ^ k) ≤ 6 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have h1 : ∑ k ∈ Finset.Icc 2 M, w (p ^ k) ≤ 2 * ∑ k ∈ Finset.Icc 2 M, (1 / q) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            dsimp only [w]
            rw [hwk_pow k, one_div_pow]
            calc ‖dirConvDefect g (p ^ k)‖ / q ^ k
                ≤ 2 / q ^ k := div_le_div_of_nonneg_right (norm_dirConvDefect_primePow_le hbd hpP (by omega)) (by positivity)
              _ = 2 * (1 / q ^ k) := by ring
          have hgeom : ∑ k ∈ Finset.Icc 2 M, (1 / q) ^ k ≤ 1 / (q * (q - 1)) := by
            have hr1 : 1 / q < 1 := by rw [div_lt_one hq_pos]; linarith
            have hall : ∑ k ∈ Finset.range (M + 1), (1 / q) ^ k ≤ 1 / (1 - 1 / q) := by
              rw [geom_sum_eq hr1.ne,
                show ((1 / q) ^ (M + 1) - 1) / (1 / q - 1) = (1 - (1 / q) ^ (M + 1)) / (1 - 1 / q) by
                  rw [show (1 / q) ^ (M + 1) - 1 = -(1 - (1 / q) ^ (M + 1)) by ring,
                      show 1 / q - 1 = -(1 - 1 / q) by ring, neg_div_neg_eq]]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / q by positivity) (M + 1)]) (by linarith)
            rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_zero, pow_one] at hall
            have hval : 1 / (1 - 1 / q) - 1 - 1 / q = 1 / (q * (q - 1)) := by
              have hq1 : q - 1 ≠ 0 := by linarith
              have h1q : 1 - 1 / q ≠ 0 := by linarith
              field_simp; ring
            linarith
          have hbound : 2 * (1 / (q * (q - 1))) ≤ 6 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            rw [← hq2]
            have hq3 : q / 3 ≤ q - 1 := by linarith
            have hden : q ^ 2 / 3 ≤ q * (q - 1) := by nlinarith
            have hpos1 : 0 < q ^ 2 / 3 := by positivity
            calc 2 * (1 / (q * (q - 1)))
                ≤ 2 * (1 / (q ^ 2 / 3)) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos1 hden) (by norm_num)
              _ = 6 / q ^ 2 := by ring
          exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hgeom (by norm_num)) hbound)
        linarith
    exact le_trans hsum_le (by linarith [Real.add_one_le_exp (6 / ((p : ℝ) * Real.sqrt (p : ℝ)))])
  -- Step 3: Multiply prime factors and telescope ∑_{n=2}^M 1 / (n * sqrt n) <= 2!
  have hprod_exp : ∏ p ∈ P, ∑ k ∈ Finset.range (M + 1), w (p ^ k) ≤
      Real.exp (∑ p ∈ P, 6 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
    rw [Real.exp_sum]
    have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ P) →
        ∏ p ∈ s, ∑ k ∈ Finset.range (M + 1), w (p ^ k) ≤
        ∏ p ∈ s, Real.exp (6 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfactor a (hs a (Finset.mem_insert_self a s)))
          (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hw_nn _)))
          (Real.exp_pos _).le
    exact hind P (fun _ h => h)
  have hsum_12 : ∑ p ∈ P, 6 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 12 := by
    have hsub : P ⊆ Finset.Icc 2 M := fun p hp => by
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨hp.2.two_le, hp.1.2⟩
    have hstep : ∀ n ∈ Finset.Icc 2 M,
        6 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        12 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hsq_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show n - 1 ≤ n by omega))
      have hsq_diff : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : (Real.sqrt (n : ℝ)) ^ 2 - (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le]
          have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          linarith
        linarith
      have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
      have hrec : 1 / (2 * Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnn : 0 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) := by linarith
        nlinarith
      have hprod_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
            ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hdiff_eq : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
          (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
        have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
        have h2 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp
      rw [hdiff_eq]
      calc 6 / ((n : ℝ) * Real.sqrt (n : ℝ))
          = 12 * ((1 / (2 * Real.sqrt (n : ℝ))) / (n : ℝ)) := by ring
        _ ≤ 12 * ((Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
            gcongr
    have htele : ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) ≤ 1 := by
      clear hstep hsub hprod_exp hfactor hprod_ge P hw_mult hw_nn w hbd hg g
      by_cases hM2 : M < 2
      · rw [Finset.Icc_eq_empty (by omega)]; simp
      · push Not at hM2
        have hexact : ∀ k : ℕ, 2 ≤ k →
            ∑ n ∈ Finset.Icc 2 k, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
            1 - 1 / Real.sqrt (k : ℝ) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ j hj ih =>
            rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ j + 1), ih]
            simp only [Nat.add_sub_cancel]; ring
        rw [hexact M hM2]
        have : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
        linarith
    calc ∑ p ∈ P, 6 / ((p : ℝ) * Real.sqrt (p : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 M, 6 / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 2 M, 12 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 12 * ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 12 * 1 := mul_le_mul_of_nonneg_left htele (by norm_num)
      _ = 12 := mul_one 12
  exact le_trans (le_trans hprod_ge hprod_exp) (Real.exp_le_exp.mpr hsum_12)

theorem sum_dirConvDefect_tail_le {g : ℕ → ℂ} (hg : IsMultiplicative g)
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ 1) (K M : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ (Finset.Icc 1 M).filter (fun d => K < d), ‖dirConvDefect g d‖ / (d : ℝ) ≤
      Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ)) := by
  have hKpos : (0 : ℝ) < Real.sqrt (Real.sqrt (K : ℝ)) := by positivity
  calc ∑ d ∈ (Finset.Icc 1 M).filter (fun d => K < d), ‖dirConvDefect g d‖ / (d : ℝ)
      ≤ ∑ d ∈ (Finset.Icc 1 M).filter (fun d => K < d),
          (1 / Real.sqrt (Real.sqrt (K : ℝ))) *
          (‖dirConvDefect g d‖ / (Real.sqrt (d : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)))) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hdK : K < d := (Finset.mem_filter.mp hd).2
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have hd_eq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)) * Real.sqrt (Real.sqrt (d : ℝ)) := by
          rw [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt hd_pos.le]
        have hq_le : Real.sqrt (Real.sqrt (K : ℝ)) ≤ Real.sqrt (Real.sqrt (d : ℝ)) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hdK.le))
        conv_lhs => rw [hd_eq]
        rw [show (1 / Real.sqrt (Real.sqrt (K : ℝ))) * (‖dirConvDefect g d‖ / (Real.sqrt (d : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)))) =
            ‖dirConvDefect g d‖ / (Real.sqrt (d : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)) * Real.sqrt (Real.sqrt (K : ℝ))) by ring]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hq_le (by positivity))
    _ = (1 / Real.sqrt (Real.sqrt (K : ℝ))) *
        ∑ d ∈ (Finset.Icc 1 M).filter (fun d => K < d),
          ‖dirConvDefect g d‖ / (Real.sqrt (d : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / Real.sqrt (Real.sqrt (K : ℝ))) *
        ∑ d ∈ Finset.Icc 1 M, ‖dirConvDefect g d‖ / (Real.sqrt (d : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => div_nonneg (norm_nonneg _) (by positivity))) (by positivity)
    _ ≤ (1 / Real.sqrt (Real.sqrt (K : ℝ))) * Real.exp 12 :=
        mul_le_mul_of_nonneg_left (sum_dirConvDefect_rpow_le hg hbd M) (by positivity)
    _ = Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ)) := by ring

-- ============================================================================
-- Part B: Tail Harmonic Bound + Small-d Change of Variables
-- ============================================================================

theorem tail_div_harmonic_le
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    {a : ℕ} (ha : 1 ≤ a) {b : ℤ} {x ω : ℝ} (hω : Real.exp 4 ≤ ω) (hωx : ω ≤ x)
    (hx_b : (b.natAbs : ℝ) ≤ x) {d : ℕ} (hd : 2 * b.natAbs + 2 < d) :
    ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ ((a : ℤ) * (n : ℤ) + b)),
      (1 : ℝ) / (n : ℝ) ≤ (6 * (a : ℝ)) * Real.log ω / (d : ℝ) := by
  have hω_ge4 : 4 ≤ ω := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hω_pos : 0 < ω := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogω_ge4 : 4 ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos 4) hω; rwa [Real.log_exp] at this
  have hd_pos : 0 < d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hb_abs : -(b.natAbs : ℤ) ≤ b ∧ b ≤ (b.natAbs : ℤ) := by
    have h1 : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    have h2 : -b ≤ (b.natAbs : ℤ) := by
      have := Int.le_natAbs (a := -b); rwa [Int.natAbs_neg] at this
    exact ⟨by omega, h1⟩
  have hbR : -((b.natAbs : ℝ)) ≤ (b : ℝ) ∧ (b : ℝ) ≤ (b.natAbs : ℝ) :=
    ⟨by rw [← Int.cast_natCast, ← Int.cast_neg]; exact Int.cast_le.mpr hb_abs.1,
     by rw [← Int.cast_natCast]; exact Int.cast_le.mpr hb_abs.2⟩
  set S : Finset ℕ := (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + b ∧ (d : ℤ) ∣ ((a : ℤ) * (n : ℤ) + b))
  let kOf : ℕ → ℕ := fun n => (((a : ℤ) * (n : ℤ) + b) / (d : ℤ)).toNat
  have hk_props : ∀ n ∈ S,
      (kOf n : ℤ) * (d : ℤ) = (a : ℤ) * (n : ℤ) + b ∧
      1 ≤ kOf n ∧
      (1 : ℝ) / (n : ℝ) ≤ (2 * (a : ℝ) / (d : ℝ)) * (1 / (kOf n : ℝ)) := by
    intro n hn
    have hfilt := Finset.mem_filter.mp hn
    have hpos : (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + b := hfilt.2.1
    have hdvd : (d : ℤ) ∣ ((a : ℤ) * (n : ℤ) + b) := hfilt.2.2
    have hq_pos : (1 : ℤ) ≤ ((a : ℤ) * (n : ℤ) + b) / (d : ℤ) := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left q (by omega : (d : ℤ) ≠ 0)]
      by_contra hle; push Not at hle
      have : (d : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have htoNat : (kOf n : ℤ) = ((a : ℤ) * (n : ℤ) + b) / (d : ℤ) := Int.toNat_of_nonneg (by omega)
    have hkd : (kOf n : ℤ) * (d : ℤ) = (a : ℤ) * (n : ℤ) + b := by
      rw [htoNat]; exact Int.ediv_mul_cancel hdvd
    have hk1 : 1 ≤ kOf n := by omega
    have hinv : (1 : ℝ) / (n : ℝ) ≤ (2 * (a : ℝ) / (d : ℝ)) * (1 / (kOf n : ℝ)) := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hfilt.1).1).1
      have hkdR : (kOf n : ℝ) * (d : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by exact_mod_cast hkd
      have hb_half : (b.natAbs : ℝ) ≤ (kOf n : ℝ) * (d : ℝ) / 2 := by
        have h1 : (2 * b.natAbs : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * b.natAbs ≤ d by omega)
        have h2 : (1 : ℝ) ≤ (kOf n : ℝ) := by exact_mod_cast hk1
        nlinarith
      have han_ge : (kOf n : ℝ) * (d : ℝ) / 2 ≤ (a : ℝ) * (n : ℝ) := by linarith
      have hkn_pos : (0 : ℝ) < (kOf n : ℝ) := by exact_mod_cast (show 0 < kOf n by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [show (2 * (a : ℝ) / (d : ℝ)) * (1 / (kOf n : ℝ)) = (2 * (a : ℝ)) / ((kOf n : ℝ) * (d : ℝ)) by ring,
        div_le_div_iff₀ hn_pos (by positivity)]
      linarith
    exact ⟨hkd, hk1, hinv⟩
  have hinj : Set.InjOn kOf S := by
    intro n1 hn1 n2 hn2 heq
    have h1 := (hk_props n1 hn1).1
    have h2 := (hk_props n2 hn2).1
    have ha0 : (a : ℤ) ≠ 0 := by omega
    have : (a : ℤ) * (n1 : ℤ) = (a : ℤ) * (n2 : ℤ) := by
      have hkZ : (kOf n1 : ℤ) = (kOf n2 : ℤ) := by exact_mod_cast heq
      rw [hkZ] at h1; linarith
    have : (n1 : ℤ) = (n2 : ℤ) := mul_left_cancel₀ ha0 this
    exact_mod_cast this
  -- Upper bound on kOf n for n ∈ S: kOf n <= R := ⌊((a + 1) * x) / d⌋₊
  have hk_upper : ∀ n ∈ S, (kOf n : ℝ) ≤ ((a : ℝ) + 1) * x / (d : ℝ) := by
    intro n hn
    have hkdR : (kOf n : ℝ) * (d : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by exact_mod_cast (hk_props n hn).1
    have hnx : (n : ℝ) ≤ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
    rw [le_div_iff₀ hdR_pos]
    nlinarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]
  -- Case split on (a : ℝ) * (x / ω) <= 2 * d vs > 2 * d!
  have hsum_k : ∑ k ∈ S.image kOf, (1 : ℝ) / (k : ℝ) ≤ 3 * Real.log ω := by
    by_cases hcase : (a : ℝ) * (x / ω) ≤ 2 * (d : ℝ)
    · -- Case 1: every k ∈ S.image kOf is in Icc 1 ⌊4 * ω⌋₊!
      have hsub : S.image kOf ⊆ Finset.Icc 1 ⌊4 * ω⌋₊ := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        have hk1 := (hk_props n hn).2.1
        have hkle : (kOf n : ℝ) ≤ 4 * ω := by
          have h1 := hk_upper n hn
          have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          have hax : (a : ℝ) * x ≤ 2 * (d : ℝ) * ω := by
            have := mul_le_mul_of_nonneg_right hcase hω_pos.le
            have hsimp : (a : ℝ) * (x / ω) * ω = (a : ℝ) * x := by field_simp
            linarith
          have ha1x : ((a : ℝ) + 1) * x ≤ 4 * (d : ℝ) * ω := by nlinarith
          have : ((a : ℝ) + 1) * x / (d : ℝ) ≤ 4 * ω := (div_le_iff₀ hdR_pos).mpr (by linarith)
          linarith
        exact Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hkle⟩
      have hfl1 : 1 ≤ ⌊4 * ω⌋₊ := Nat.le_floor (by push_cast; linarith)
      have hharm := harmonic_upper le_rfl hfl1
      simp only [Nat.cast_one, div_one] at hharm
      have hlog4 : Real.log 4 ≤ 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
      have hlog_le : Real.log (⌊4 * ω⌋₊ : ℝ) ≤ Real.log (4 * ω) :=
        Real.log_le_log (by exact_mod_cast (show 0 < ⌊4 * ω⌋₊ by omega)) (Nat.floor_le (by positivity))
      rw [Real.log_mul (by norm_num) hω_pos.ne'] at hlog_le
      calc ∑ k ∈ S.image kOf, (1 : ℝ) / (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 ⌊4 * ω⌋₊, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log (⌊4 * ω⌋₊ : ℝ) := hharm
        _ ≤ 1 + (Real.log 4 + Real.log ω) := by linarith
        _ ≤ 3 * Real.log ω := by linarith
    · -- Case 2: 2 * d < a * (x / ω) -> k lies in Icc L R with R / L <= 4 * ω!
      push Not at hcase
      set L : ℕ := max 1 ⌊(3 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ)⌋₊
      set R : ℕ := max L ⌊((a : ℝ) + 1) * x / (d : ℝ)⌋₊
      have hL1 : 1 ≤ L := le_max_left _ _
      have hLR : L ≤ R := le_max_left _ _
      have hsub : S.image kOf ⊆ Finset.Icc L R := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        have hk1 := (hk_props n hn).2.1
        have hkdR : (kOf n : ℝ) * (d : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by exact_mod_cast (hk_props n hn).1
        have hnx_lo : x / ω < (n : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
        have hb_small : (b.natAbs : ℝ) ≤ (1 / 4 : ℝ) * (a : ℝ) * (x / ω) := by
          have h1 : (b.natAbs : ℝ) ≤ (d : ℝ) / 2 := by
            have : (2 * b.natAbs : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * b.natAbs ≤ d by omega)
            linarith
          linarith
        have hkd_lo : (3 / 4 : ℝ) * (a : ℝ) * (x / ω) ≤ (kOf n : ℝ) * (d : ℝ) := by
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
          nlinarith
        have hk_lo : (3 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ) ≤ (kOf n : ℝ) :=
          (div_le_iff₀ hdR_pos).mpr hkd_lo
        have hL_le : L ≤ kOf n := max_le hk1 (Nat.floor_le_of_le (by exact_mod_cast hk_lo))
        have hR_ge : kOf n ≤ R := le_trans (Nat.le_floor (hk_upper n hn)) (le_max_right _ _)
        exact Finset.mem_Icc.mpr ⟨hL_le, hR_ge⟩
      have hharm := harmonic_upper hL1 hLR
      have hRL : (R : ℝ) / (L : ℝ) ≤ 8 * ω := by
        have h1 : (3 / 2 : ℝ) < (3 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ) := by
          rw [lt_div_iff₀ hdR_pos]; linarith
        have hfl_ge1 : (1 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ) ≤ (L : ℝ) := by
          have hfl_lt := Nat.sub_one_lt_floor ((3 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ))
          have hfl_leL : (⌊(3 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ)⌋₊ : ℝ) ≤ (L : ℝ) :=
            by exact_mod_cast le_max_right 1 _
          have hrew : (3 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ) = 3 * ((1 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ)) := by ring
          linarith
        have hR_le : (R : ℝ) ≤ ((a : ℝ) + 1) * x / (d : ℝ) := by
          have hle1 : (L : ℝ) ≤ ((a : ℝ) + 1) * x / (d : ℝ) := by
            by_cases hL_eq : L = 1
            · rw [hL_eq, Nat.cast_one, le_div_iff₀ hdR_pos]
              have : (a : ℝ) * (x / ω) ≤ (a : ℝ) * x :=
                mul_le_mul_of_nonneg_left (div_le_self hx_pos.le (by linarith)) (by positivity)
              nlinarith
            · have hLfl : L = ⌊(3 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ)⌋₊ := by omega
              rw [hLfl]
              refine le_trans (Nat.floor_le (by positivity)) ?_
              have : x / ω ≤ x := div_le_self hx_pos.le (by linarith)
              exact div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (a : ℝ) by positivity]) hdR_pos.le
          have hle2 : (⌊((a : ℝ) + 1) * x / (d : ℝ)⌋₊ : ℝ) ≤ ((a : ℝ) + 1) * x / (d : ℝ) := Nat.floor_le (by positivity)
          have hmax : (R : ℝ) = max (L : ℝ) (⌊((a : ℝ) + 1) * x / (d : ℝ)⌋₊ : ℝ) := by
            simp only [R, Nat.cast_max]
          rw [hmax]; exact max_le hle1 hle2
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        calc (R : ℝ) / (L : ℝ)
            ≤ (((a : ℝ) + 1) * x / (d : ℝ)) / ((1 / 4 : ℝ) * (a : ℝ) * (x / ω) / (d : ℝ)) :=
              div_le_div₀ (by positivity) hR_le (by positivity) hfl_ge1
          _ = 4 * (((a : ℝ) + 1) / (a : ℝ)) * ω := by
              have ha0 : (a : ℝ) ≠ 0 := by positivity
              have hx0 : x ≠ 0 := hx_pos.ne'
              have hω0 : ω ≠ 0 := hω_pos.ne'
              have hd0 : (d : ℝ) ≠ 0 := hdR_pos.ne'
              field_simp
          _ ≤ 4 * 2 * ω := by
              have : ((a : ℝ) + 1) / (a : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
              nlinarith
          _ = 8 * ω := by ring
      have hlog8 : Real.log 8 ≤ 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h8 : (8 : ℝ) ≤ Real.exp 3 := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith
        have := Real.log_le_log (by norm_num) h8; rwa [Real.log_exp] at this
      have hlog_le : Real.log ((R : ℝ) / (L : ℝ)) ≤ Real.log 8 + Real.log ω := by
        rw [← Real.log_mul (by norm_num) hω_pos.ne']
        exact Real.log_le_log (by exact_mod_cast (show 0 < (R : ℝ) / (L : ℝ) by positivity)) hRL
      have hinvL : (1 : ℝ) / (L : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hL1) (by positivity)
      calc ∑ k ∈ S.image kOf, (1 : ℝ) / (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc L R, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 / (L : ℝ) + Real.log ((R : ℝ) / (L : ℝ)) := hharm
        _ ≤ 1 + (3 + Real.log ω) := by linarith
        _ ≤ 3 * Real.log ω := by linarith
  calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ S, (2 * (a : ℝ) / (d : ℝ)) * (1 / (kOf n : ℝ)) :=
        Finset.sum_le_sum (fun n hn => (hk_props n hn).2.2)
    _ = (2 * (a : ℝ) / (d : ℝ)) * ∑ n ∈ S, (1 : ℝ) / (kOf n : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = (2 * (a : ℝ) / (d : ℝ)) * ∑ k ∈ S.image kOf, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    _ ≤ (2 * (a : ℝ) / (d : ℝ)) * (3 * Real.log ω) :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
    _ = (6 * (a : ℝ)) * Real.log ω / (d : ℝ) := by ring

theorem sum_inv_sq_le_two (N : ℕ) : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2N : ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 := by
      calc ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) ^ 2)
          ≤ ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        _ ≤ 1 := by
            by_cases hN2 : N < 2
            · rw [Finset.Icc_eq_empty (by omega)]; simp
            · push Not at hN2
              have hexact : ∀ k : ℕ, 2 ≤ k →
                  ∑ m ∈ Finset.Icc 2 k, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (k : ℝ) := by
                intro k hk
                induction k, hk using Nat.le_induction with
                | base => norm_num
                | succ j hj ih =>
                  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ j + 1), ih]
                  have hj0 : (j : ℝ) ≠ 0 := by positivity
                  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                  have hsub : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
                  rw [hsub]; field_simp; push_cast; ring
              rw [hexact N hN2]
              linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    simp only [Nat.cast_one, one_pow, div_one]; linarith

-- Small-d residue-class change of variables:
-- Compares sum_{n ∈ logInterval x ω, n % d = r} f(n / d) / n with (1/d) * sum_{m ∈ logInterval (x/d) (min ω (x/d))} f(m) / m
set_option maxHeartbeats 400000 in
theorem residue_class_change_vars {x ω : ℝ} (hω : 1 ≤ ω) (hωx : ω ≤ x)
    {d r : ℕ} (hd : 1 ≤ d) (hr : r < d) (hx_d : 2 * (d : ℝ) ≤ x)
    (F : ℕ → ℂ) (hF : ∀ m : ℕ, ‖F m‖ ≤ 1) :
    ‖(∑ n ∈ (logInterval x ω).filter (fun n => n % d = r), F (n / d) / (n : ℂ)) -
      (1 / (d : ℂ)) * (∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ))‖ ≤ 10 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set S_n := (logInterval x ω).filter (fun n => n % d = r)
  set x' : ℝ := x / (d : ℝ)
  set ω' : ℝ := min ω x'
  set S_m := logInterval x' ω'
  have hx'2 : 2 ≤ x' := by rw [le_div_iff₀ hd_pos]; linarith
  have hω'1 : 1 ≤ ω' := le_min hω (by linarith)
  have hdiv_ω' : x' / ω' = max (x / ((d : ℝ) * ω)) 1 := by
    dsimp only [ω']
    by_cases h : ω ≤ x'
    · rw [min_eq_left h]
      have h1 : 1 ≤ x' / ω := (one_le_div (by linarith)).mpr h
      have h2 : x' / ω = x / ((d : ℝ) * ω) := by dsimp only [x']; field_simp
      rw [h2] at h1 ⊢; exact (max_eq_left h1).symm
    · push Not at h
      rw [min_eq_right h.le, div_self (by linarith : x' ≠ 0)]
      have h1 : x / ((d : ℝ) * ω) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := (div_lt_iff₀ hd_pos).mp h; linarith
      exact (max_eq_right h1).symm
  -- Split S_n into m = 0 (n = r) and m >= 1 (n = d * m + r)
  set S_n1 := S_n.filter (fun n => 1 ≤ n / d)
  set S_n0 := S_n.filter (fun n => ¬ 1 ≤ n / d)
  have hS0_le : ‖∑ n ∈ S_n0, F (n / d) / (n : ℂ)‖ ≤ 1 := by
    have hsub : S_n0 ⊆ {r} := by
      intro n hn
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have h2 : n / d = 0 := by
        have hlt := (Finset.mem_filter.mp hn).2; push Not at hlt; exact Nat.lt_one_iff.mp hlt
      have h3 := Nat.div_add_mod n d
      rw [h2, mul_zero, zero_add, h1] at h3
      exact Finset.mem_singleton.mpr h3.symm
    calc ‖∑ n ∈ S_n0, F (n / d) / (n : ℂ)‖
        ≤ ∑ n ∈ S_n0, ‖F (n / d) / (n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S_n0, (1 : ℝ) := Finset.sum_le_sum (fun n hn => by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1).1
          rw [norm_div, Complex.norm_natCast]
          exact div_le_one_of_le₀ (le_trans (hF _) (by exact_mod_cast hn1)) (Nat.cast_nonneg n))
      _ = (S_n0.card : ℝ) := by simp
      _ ≤ (({r} : Finset ℕ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = 1 := by simp
  -- Map S_n1 bijectively via q = n / d onto T_m := S_n1.image (· / d)
  set T_m := S_n1.image (· / d)
  have hinj : Set.InjOn (· / d) S_n1 := by
    intro n1 hn1 n2 hn2 heq
    dsimp only at heq
    have hr1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).2
    have hr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).2
    have h1 := Nat.div_add_mod n1 d
    have h2 := Nat.div_add_mod n2 d
    rw [heq, hr1] at h1; rw [hr2] at h2; omega
  have hS1_rew : ∑ n ∈ S_n1, F (n / d) / (n : ℂ) =
      ∑ m ∈ T_m, F m / (((d * m + r : ℕ) : ℂ)) := by
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hrn := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    have hdiv := Nat.div_add_mod n d
    rw [hrn] at hdiv
    rw [hdiv]
  -- Compare F m / (d*m + r) with F m / (d*m) on T_m: error <= ∑_{m >= 1} 1 / (d * m^2) <= 2!
  have hweight_diff : ‖(∑ m ∈ T_m, F m / (((d * m + r : ℕ) : ℂ))) -
      (1 / (d : ℂ)) * (∑ m ∈ T_m, F m / (m : ℂ))‖ ≤ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ m ∈ T_m, ‖F m / (((d * m + r : ℕ) : ℂ)) - (1 / (d : ℂ)) * (F m / (m : ℂ))‖ ≤
        1 / ((m : ℝ) ^ 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hm1 : 1 ≤ n / d := (Finset.mem_filter.mp hn).2
      set q := n / d
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have hdmr0 : (((d * q + r : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show d * q + r ≠ 0 by nlinarith)
      have hdmr0' : (d : ℂ) * (q : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast hdmr0
      have heq : F q / (((d * q + r : ℕ) : ℂ)) - (1 / (d : ℂ)) * (F q / (q : ℂ)) =
          -(F q * (r : ℂ)) / ((d : ℂ) * (q : ℂ) * (((d * q + r : ℕ) : ℂ))) := by
        rw [Nat.cast_add, Nat.cast_mul]; field_simp; ring
      rw [heq, norm_div, norm_neg, norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
      have hnum : ‖F q‖ * (r : ℝ) ≤ (d : ℝ) := by
        have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr.le
        exact le_trans (mul_le_of_le_one_left (Nat.cast_nonneg r) (hF q)) hr_le
      have hden : (d : ℝ) * (q : ℝ) ^ 2 ≤ (d : ℝ) * (q : ℝ) * ((d * q + r : ℕ) : ℝ) := by
        have h1 : (q : ℝ) ≤ ((d * q + r : ℕ) : ℝ) := by
          have : q ≤ d * q + r := by nlinarith
          exact_mod_cast this
        have h2 : (0 : ℝ) ≤ (d : ℝ) * (q : ℝ) := by positivity
        calc (d : ℝ) * (q : ℝ) ^ 2 = ((d : ℝ) * (q : ℝ)) * (q : ℝ) := by ring
          _ ≤ ((d : ℝ) * (q : ℝ)) * ((d * q + r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 h2
      calc ‖F q‖ * (r : ℝ) / ((d : ℝ) * (q : ℝ) * ((d * q + r : ℕ) : ℝ))
          ≤ (d : ℝ) / ((d : ℝ) * (q : ℝ) ^ 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 1 / ((q : ℝ) ^ 2) := by field_simp
    have hT_sub : T_m ⊆ Finset.Icc 1 (⌊x⌋₊ + 1) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hm1 : 1 ≤ n / d := (Finset.mem_filter.mp hn).2
      have hn_fl : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1).2
      exact Finset.mem_Icc.mpr ⟨hm1, le_trans (Nat.div_le_self n d) (by omega)⟩
    calc ‖∑ m ∈ T_m, (F m / (((d * m + r : ℕ) : ℂ)) - (1 / (d : ℂ)) * (F m / (m : ℂ)))‖
        ≤ ∑ m ∈ T_m, ‖F m / (((d * m + r : ℕ) : ℂ)) - (1 / (d : ℂ)) * (F m / (m : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ T_m, (1 : ℝ) / ((m : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ ≤ ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ + 1), (1 : ℝ) / ((m : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ => by positivity)
      _ ≤ 2 := sum_inv_sq_le_two (⌊x⌋₊ + 1)
  -- Compare ∑_{m ∈ T_m} F m / m with ∑_{m ∈ S_m} F m / m: symmetric difference has <= 4 elements!
  have hsymm_card : (T_m \ S_m).card ≤ 3 ∧ (S_m \ T_m).card ≤ 3 := by
    have hTm_iff : ∀ m : ℕ, m ∈ T_m ↔
        1 ≤ m ∧ x / ((d : ℝ) * ω) - (r : ℝ) / (d : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ x' - (r : ℝ) / (d : ℝ) := by
      intro m
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hm1 : 1 ≤ n / d := (Finset.mem_filter.mp hn).2
        have hnS := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
        have hlo := (Finset.mem_filter.mp hnS.1).2.1
        have hhi := (Finset.mem_filter.mp hnS.1).2.2
        have hdiv : n = d * (n / d) + r := by rw [← hnS.2]; exact (Nat.div_add_mod n d).symm
        have hdivR : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
        refine ⟨hm1, ?_, ?_⟩
        · rw [sub_lt_iff_lt_add]
          have h1 : x / ω < (d : ℝ) * ((n / d : ℕ) : ℝ) + (r : ℝ) := by linarith only [hlo, hdivR]
          have h2 : (x / ω) / (d : ℝ) < ((d : ℝ) * ((n / d : ℕ) : ℝ) + (r : ℝ)) / (d : ℝ) :=
            div_lt_div_of_pos_right h1 hd_pos
          have h3 : (x / ω) / (d : ℝ) = x / ((d : ℝ) * ω) := by
            have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
            have hω0 : ω ≠ 0 := by linarith only [hω]
            field_simp
          have h4 : ((d : ℝ) * ((n / d : ℕ) : ℝ) + (r : ℝ)) / (d : ℝ) = ((n / d : ℕ) : ℝ) + (r : ℝ) / (d : ℝ) := by
            have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
            field_simp
          linarith only [h2, h3, h4]
        · rw [le_sub_iff_add_le]
          have h1 : (d : ℝ) * ((n / d : ℕ) : ℝ) + (r : ℝ) ≤ x := by linarith only [hhi, hdivR]
          have h2 : ((d : ℝ) * ((n / d : ℕ) : ℝ) + (r : ℝ)) / (d : ℝ) ≤ x / (d : ℝ) :=
            div_le_div_of_nonneg_right h1 hd_pos.le
          have h4 : ((d : ℝ) * ((n / d : ℕ) : ℝ) + (r : ℝ)) / (d : ℝ) = ((n / d : ℕ) : ℝ) + (r : ℝ) / (d : ℝ) := by
            have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
            field_simp
          linarith only [h2, h4]
      · rintro ⟨hm1, hlo, hhi⟩
        set n := d * m + r
        have hndiv : n / d = m := by
          simp only [n]; rw [Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hr, add_zero]
        have hnmod : n % d = r := by
          simp only [n]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        have hnR : (n : ℝ) = (d : ℝ) * (m : ℝ) + (r : ℝ) := by simp only [n]; push_cast; ring
        have hlo_n : x / ω < (n : ℝ) := by
          rw [sub_lt_iff_lt_add] at hlo
          have h1 : (x / ((d : ℝ) * ω)) * (d : ℝ) < ((m : ℝ) + (r : ℝ) / (d : ℝ)) * (d : ℝ) :=
            mul_lt_mul_of_pos_right hlo hd_pos
          have h2 : (x / ((d : ℝ) * ω)) * (d : ℝ) = x / ω := by
            have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
            have hω0 : ω ≠ 0 := by linarith only [hω]
            field_simp
          have h3 : ((m : ℝ) + (r : ℝ) / (d : ℝ)) * (d : ℝ) = (d : ℝ) * (m : ℝ) + (r : ℝ) := by
            have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
            field_simp
          linarith only [h1, h2, h3, hnR]
        have hhi_n : (n : ℝ) ≤ x := by
          dsimp only [x'] at hhi
          rw [le_sub_iff_add_le] at hhi
          have h1 : ((m : ℝ) + (r : ℝ) / (d : ℝ)) * (d : ℝ) ≤ (x / (d : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hhi hd_pos.le
          have h2 : ((m : ℝ) + (r : ℝ) / (d : ℝ)) * (d : ℝ) = (d : ℝ) * (m : ℝ) + (r : ℝ) := by
            have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
            field_simp
          have h3 : (x / (d : ℝ)) * (d : ℝ) = x := div_mul_cancel₀ x hd_pos.ne'
          linarith only [h1, h2, h3, hnR]
        have hn1 : 1 ≤ n := by simp only [n]; nlinarith only [hd, hm1]
        have hn_fl : n ≤ ⌊x⌋₊ := Nat.le_floor hhi_n
        exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_fl⟩, hlo_n, hhi_n⟩, hnmod⟩,
            by omega⟩, hndiv⟩
    have hSm_iff : ∀ m : ℕ, m ∈ S_m ↔ 1 ≤ m ∧ max (x / ((d : ℝ) * ω)) 1 < (m : ℝ) ∧ (m : ℝ) ≤ x' := by
      intro m
      simp only [S_m, logInterval, Finset.mem_filter, Finset.mem_Icc, hdiv_ω']
      constructor
      · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, Nat.le_floor h3⟩, h2, h3⟩
    have hrd_lt1 : (r : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hr)
    have hrd_nn : 0 ≤ (r : ℝ) / (d : ℝ) := by positivity
    constructor
    · -- T_m \ S_m: m <= max(x/(d*ω), 1) and m > x/(d*ω) - 1 -> at most 3 integers!
      set B_lo := ⌊max (x / ((d : ℝ) * ω)) 1⌋₊
      have hsub : T_m \ S_m ⊆ Finset.Icc (B_lo - 1) B_lo ∪ {1} := by
        intro m hm
        have hT := (hTm_iff m).mp (Finset.mem_sdiff.mp hm).1
        have hnotS := (Finset.mem_sdiff.mp hm).2
        have hle_max : (m : ℝ) ≤ max (x / ((d : ℝ) * ω)) 1 := by
          by_contra hgt; push Not at hgt
          exact hnotS ((hSm_iff m).mpr ⟨hT.1, hgt, by linarith⟩)
        have hm_le_B : m ≤ B_lo := Nat.le_floor hle_max
        by_cases h1 : m = 1
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h1)
        · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨?_, hm_le_B⟩)
          by_cases hmx : x / ((d : ℝ) * ω) ≤ 1
          · have : B_lo = 1 := by dsimp only [B_lo]; rw [max_eq_right hmx]; norm_num
            omega
          · push Not at hmx
            have hB_lt : x / ((d : ℝ) * ω) < (B_lo : ℝ) + 1 := by
              dsimp only [B_lo]; rw [max_eq_left hmx.le]; exact Nat.lt_floor_add_one _
            have hm_gt : (B_lo : ℝ) - 1 < (m : ℝ) := by
              have : (B_lo : ℝ) ≤ x / ((d : ℝ) * ω) := by
                dsimp only [B_lo]; rw [max_eq_left hmx.le]; exact Nat.floor_le (by positivity)
              linarith
            have : B_lo < m + 1 := by exact_mod_cast (show (B_lo : ℝ) < (m : ℝ) + 1 by linarith)
            omega
      calc (T_m \ S_m).card ≤ (Finset.Icc (B_lo - 1) B_lo ∪ {1}).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc (B_lo - 1) B_lo).card + ({1} : Finset ℕ).card := Finset.card_union_le _ _
        _ ≤ 2 + 1 := by simp; omega
        _ = 3 := by norm_num
    · -- S_m \ T_m: m > x' - r/d and m <= x' -> m = ⌊x'⌋₊!
      have hsub : S_m \ T_m ⊆ {⌊x'⌋₊} := by
        intro m hm
        have hS := (hSm_iff m).mp (Finset.mem_sdiff.mp hm).1
        have hnotT := (Finset.mem_sdiff.mp hm).2
        have hgt : x' - (r : ℝ) / (d : ℝ) < (m : ℝ) := by
          by_contra hle; push Not at hle
          have hlo : x / ((d : ℝ) * ω) - (r : ℝ) / (d : ℝ) < (m : ℝ) :=
            lt_of_le_of_lt (by linarith [le_max_left (x / ((d : ℝ) * ω)) 1]) hS.2.1
          exact hnotT ((hTm_iff m).mpr ⟨hS.1, hlo, hle⟩)
        have hm_le : m ≤ ⌊x'⌋₊ := Nat.le_floor hS.2.2
        have hm_ge : ⌊x'⌋₊ ≤ m := by
          have : (⌊x'⌋₊ : ℝ) ≤ x' := Nat.floor_le (by linarith)
          have : (⌊x'⌋₊ : ℝ) < (m : ℝ) + 1 := by linarith
          have : ⌊x'⌋₊ < m + 1 := by exact_mod_cast this
          omega
        exact Finset.mem_singleton.mpr (by omega)
      exact le_trans (Finset.card_le_card hsub) (by simp)
  have hsymm_diff : ‖(1 / (d : ℂ)) * (∑ m ∈ T_m, F m / (m : ℂ)) -
      (1 / (d : ℂ)) * (∑ m ∈ S_m, F m / (m : ℂ))‖ ≤ 6 := by
    rw [← mul_sub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have h1d : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) h1d) ?_
    have hsplit : (∑ m ∈ T_m, F m / (m : ℂ)) - (∑ m ∈ S_m, F m / (m : ℂ)) =
        (∑ m ∈ T_m \ S_m, F m / (m : ℂ)) - (∑ m ∈ S_m \ T_m, F m / (m : ℂ)) := by
      have h1 : ∑ m ∈ T_m, F m / (m : ℂ) = (∑ m ∈ T_m \ S_m, F m / (m : ℂ)) + (∑ m ∈ T_m ∩ S_m, F m / (m : ℂ)) := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun m hm1 hm2 => (Finset.mem_sdiff.mp hm1).2 (Finset.mem_inter.mp hm2).2)),
          Finset.sdiff_union_inter]
      have h2 : ∑ m ∈ S_m, F m / (m : ℂ) = (∑ m ∈ S_m \ T_m, F m / (m : ℂ)) + (∑ m ∈ S_m ∩ T_m, F m / (m : ℂ)) := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun m hm1 hm2 => (Finset.mem_sdiff.mp hm1).2 (Finset.mem_inter.mp hm2).2)),
          Finset.sdiff_union_inter]
      rw [h1, h2, Finset.inter_comm S_m T_m]
      exact add_sub_add_right_eq_sub _ _ _
    rw [hsplit]
    have hbd_set : ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) → ‖∑ m ∈ A, F m / (m : ℂ)‖ ≤ (A.card : ℝ) := by
      intro A hA
      calc ‖∑ m ∈ A, F m / (m : ℂ)‖
          ≤ ∑ m ∈ A, ‖F m / (m : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun m hm => by
            rw [norm_div, Complex.norm_natCast]
            exact div_le_one_of_le₀ (le_trans (hF m) (by exact_mod_cast hA m hm)) (Nat.cast_nonneg m))
        _ = (A.card : ℝ) := by simp
    have h1 := hbd_set (T_m \ S_m) (fun m hm => by
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hm).1 with ⟨n, hn, rfl⟩
      exact (Finset.mem_filter.mp hn).2)
    have h2 := hbd_set (S_m \ T_m) (fun m hm =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1).1)
    have hc1 : ((T_m \ S_m).card : ℝ) ≤ 3 := by exact_mod_cast hsymm_card.1
    have hc2 : ((S_m \ T_m).card : ℝ) ≤ 3 := by exact_mod_cast hsymm_card.2
    calc ‖(∑ m ∈ T_m \ S_m, F m / (m : ℂ)) - (∑ m ∈ S_m \ T_m, F m / (m : ℂ))‖
        ≤ ‖∑ m ∈ T_m \ S_m, F m / (m : ℂ)‖ + ‖∑ m ∈ S_m \ T_m, F m / (m : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 + 3 := add_le_add (le_trans h1 hc1) (le_trans h2 hc2)
      _ = 6 := by norm_num
  have hSn_split : ∑ n ∈ S_n, F (n / d) / (n : ℂ) =
      (∑ n ∈ S_n0, F (n / d) / (n : ℂ)) + (∑ n ∈ S_n1, F (n / d) / (n : ℂ)) := by
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h4norm : ∀ a b c e : ℂ, ‖a + b - e‖ ≤ ‖a‖ + ‖b - c‖ + ‖c - e‖ := by
    intro a b c e
    have hEq : a + b - e = a + (b - c) + (c - e) := by ring
    rw [hEq]
    linarith only [norm_add_le (a + (b - c)) (c - e), norm_add_le a (b - c)]
  change ‖(∑ n ∈ S_n, F (n / d) / (n : ℂ)) - (1 / (d : ℂ)) * (∑ m ∈ S_m, F m / (m : ℂ))‖ ≤ 10
  rw [hSn_split, hS1_rew]
  calc ‖(∑ n ∈ S_n0, F (n / d) / (n : ℂ)) + (∑ m ∈ T_m, F m / (((d * m + r : ℕ) : ℂ))) -
          (1 / (d : ℂ)) * (∑ m ∈ S_m, F m / (m : ℂ))‖
      ≤ ‖∑ n ∈ S_n0, F (n / d) / (n : ℂ)‖ +
        ‖(∑ m ∈ T_m, F m / (((d * m + r : ℕ) : ℂ))) - (1 / (d : ℂ)) * (∑ m ∈ T_m, F m / (m : ℂ))‖ +
        ‖(1 / (d : ℂ)) * (∑ m ∈ T_m, F m / (m : ℂ)) - (1 / (d : ℂ)) * (∑ m ∈ S_m, F m / (m : ℂ))‖ :=
          h4norm _ _ _ _
    _ ≤ 1 + 2 + 6 := add_le_add (add_le_add hS0_le hweight_diff) hsymm_diff
    _ ≤ 10 := by norm_num

-- NonPretentiousAt transfer from x to x / d for gt1 = compMultOf g₁
theorem nonPretentious_div_d
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    {g₁ : ℕ → ℂ} (hbd : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1)
    {x A A' : ℝ} {d : ℕ} (hd : 1 ≤ d) (hx : 2 * (d : ℝ) ≤ x)
    (hA'1 : 1 ≤ A') (hA' : A' ≤ A / (2 * (d : ℝ)))
    (hA_big : 4 * (2 + Real.log (2 * (d : ℝ))) ≤ A)
    (hNP : NonPretentiousAt g₁ x A) :
    NonPretentiousAt (compMultOf g₁) (x / (d : ℝ)) A' := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hx_pos : 0 < x := by linarith
  have hA_pos : 0 < A := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (d : ℝ) by linarith)]
  have hA'A : A' ≤ A / 2 := le_trans hA' (div_le_div_of_nonneg_left hA_pos.le (by norm_num) (by linarith))
  intro q hq1 hqA' χ t ht
  have hqA : (q : ℝ) ≤ A := by linarith
  have htA : |t| ≤ A * x := by
    have h1 : A' * (x / (d : ℝ)) ≤ (A / (2 * (d : ℝ))) * (x / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hA' (by positivity)
    have h2 : (A / (2 * (d : ℝ))) * (x / (d : ℝ)) ≤ A * x := by
      have : (A / (2 * (d : ℝ))) * (x / (d : ℝ)) = (A * x) / (2 * (d : ℝ) ^ 2) := by ring
      rw [this]
      exact div_le_self (by positivity) (by nlinarith)
    linarith
  have hNP_x := hNP q hq1 hqA χ t htA
  set Px := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  set Pxd := (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter Nat.Prime
  have hsub : Pxd ⊆ Px := by
    intro p hp; simp only [Pxd, Px, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono (div_le_self (by linarith) hd1R))⟩, hp.2⟩
  have hagree : ∑ p ∈ Pxd, (1 - (compMultOf g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) =
      ∑ p ∈ Pxd, (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) :=
    Finset.sum_congr rfl (fun p hp => by rw [compMultOf_prime g₁ (Finset.mem_filter.mp hp).2])
  rw [hagree]
  have hdiff : ∑ p ∈ Px, (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) -
      ∑ p ∈ Pxd, (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) ≤
      2 * (2 + Real.log (2 * (d : ℝ))) := by
    rw [← Finset.sum_sdiff hsub]
    have hsimp : ∀ a b : ℝ, a + b - b = a := fun _ _ => by ring
    rw [hsimp]
    have hpt : ∀ p ∈ Px \ Pxd,
        (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) ≤ 2 / (p : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
      have hre : -(g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤
          ‖g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))‖ :=
        le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
      have hχ : ‖χ (p : ZMod q)‖ ≤ 1 := by
        haveI : NeZero q := ⟨by omega⟩
        by_cases hu : IsUnit (p : ZMod q)
        · rcases hu with ⟨u, hu⟩
          have hpow : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
            rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
          have hχp : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← map_pow, hpow, map_one]
          have hn : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← norm_pow, hχp, norm_one]
          rw [← hu]; by_contra hgt; push Not at hgt
          have := one_lt_pow₀ hgt (Fintype.card_pos (α := (ZMod q)ˣ)).ne'
          linarith
        · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
      have hcpow : ‖((p : ℂ) ^ (-(t : ℂ) * Complex.I))‖ = 1 := by
        have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
        rw [show (p : ℂ) = ((p : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hpp]; simp
      have hnorm : ‖g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [norm_mul, norm_mul, norm_star, hcpow, mul_one]
        exact mul_le_one₀ (hbd p hpP.one_le) (norm_nonneg _) hχ
      linarith
    have hsdiff_sub : Px \ Pxd ⊆ Finset.Icc (⌊x / (d : ℝ)⌋₊ + 1) ⌊x⌋₊ := by
      intro p hp
      have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
      have h2 := (Finset.mem_sdiff.mp hp).2
      simp only [Pxd, Finset.mem_filter, Finset.mem_Icc] at h2
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp h1.1).1
      have hgt : ⌊x / (d : ℝ)⌋₊ < p := by by_contra hle; exact h2 ⟨⟨hp1, by omega⟩, h1.2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp h1.1).2⟩
    by_cases hle : ⌊x / (d : ℝ)⌋₊ + 1 ≤ ⌊x⌋₊
    · have hharm := harmonic_upper (a := ⌊x / (d : ℝ)⌋₊ + 1) (b := ⌊x⌋₊) (by omega) hle
      have hnum : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hden : x / (d : ℝ) < ((⌊x / (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
      have hrat : (⌊x⌋₊ : ℝ) / ((⌊x / (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        have hxd_pos : 0 < x / (d : ℝ) := div_pos hx_pos hd_pos
        have : (⌊x⌋₊ : ℝ) / ((⌊x / (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ x / (x / (d : ℝ)) := by gcongr
        have hx0 : x ≠ 0 := hx_pos.ne'
        have hsimp : x / (x / (d : ℝ)) = (d : ℝ) := by field_simp
        linarith
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
        have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith); exact_mod_cast this
      have hlog : Real.log ((⌊x⌋₊ : ℝ) / ((⌊x / (d : ℝ)⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.log (2 * (d : ℝ)) :=
        Real.log_le_log (by positivity) hrat
      have hinv : (1 : ℝ) / ((⌊x / (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ ⌊x / (d : ℝ)⌋₊ + 1 by omega)) (by positivity)
      calc ∑ p ∈ Px \ Pxd, (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)
          ≤ ∑ p ∈ Px \ Pxd, 2 / (p : ℝ) := Finset.sum_le_sum hpt
        _ = 2 * ∑ p ∈ Px \ Pxd, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ 2 * ∑ n ∈ Finset.Icc (⌊x / (d : ℝ)⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (n : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun _ _ _ => by positivity)) (by norm_num)
        _ ≤ 2 * (2 + Real.log (2 * (d : ℝ))) := by linarith
    · have hempty : Px \ Pxd = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; have := Finset.mem_Icc.mp (hsdiff_sub hp); omega
      rw [hempty, Finset.sum_empty]
      have : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by linarith)
      linarith
  linarith

-- ============================================================================
-- Part C: General Convolution Reduction (1st factor & 2nd factor) + Prop 2.2
-- ============================================================================

set_option maxHeartbeats 800000 in
theorem conv_reduce_first
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (Q : (ℕ → ℂ) → Prop)
    (H : ElliottStmt (fun g₁ g₂ => (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧
      IsCompletelyMultiplicative g₁ ∧ Q g₂)) :
    ElliottStmt (fun g₁ g₂ => (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧ Q g₂) := by
  intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  -- Choose K large enough so (6 * a₁) * exp 12 / (K^{1/4}) <= ε / 2 AND K > 2 * |b₁| + 2
  set R_val : ℝ := (12 * (a₁ : ℝ) * Real.exp 12 / ε) ^ 4 + 2 * (b₁.natAbs : ℝ) + 4
  set K : ℕ := ⌊R_val⌋₊ + 1
  have hK1 : 1 ≤ K := by omega
  have hK_b1 : 2 * b₁.natAbs + 2 < K := by
    have h1 : 2 * (b₁.natAbs : ℝ) + 4 ≤ R_val := by
      have : 0 ≤ (12 * (a₁ : ℝ) * Real.exp 12 / ε) ^ 4 := by positivity
      linarith
    have h2 : R_val < (K : ℝ) := by simp only [K]; push_cast; exact Nat.lt_floor_add_one R_val
    have h3 : (2 * b₁.natAbs + 2 : ℝ) < (K : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hK_tail : (6 * (a₁ : ℝ)) * (Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ))) ≤ ε / 2 := by
    have h1 : (12 * (a₁ : ℝ) * Real.exp 12 / ε) ^ 4 ≤ (K : ℝ) := by
      have hle1 : (12 * (a₁ : ℝ) * Real.exp 12 / ε) ^ 4 ≤ R_val := by
        have : (0 : ℝ) ≤ 2 * (b₁.natAbs : ℝ) + 4 := by positivity
        linarith
      have hle2 : R_val < (K : ℝ) := by simp only [K]; push_cast; exact Nat.lt_floor_add_one R_val
      linarith
    have hq_ge : 12 * (a₁ : ℝ) * Real.exp 12 / ε ≤ Real.sqrt (Real.sqrt (K : ℝ)) := by
      have hsq1 : (12 * (a₁ : ℝ) * Real.exp 12 / ε) ^ 2 ≤ Real.sqrt (K : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg K)]
        calc ((12 * (a₁ : ℝ) * Real.exp 12 / ε) ^ 2) ^ 2 = (12 * (a₁ : ℝ) * Real.exp 12 / ε) ^ 4 := by ring
          _ ≤ (K : ℝ) := h1
      rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)]
      exact hsq1
    have hq_pos : 0 < Real.sqrt (Real.sqrt (K : ℝ)) := by positivity
    rw [div_le_iff₀ hε] at hq_ge
    rw [mul_div_assoc', div_le_iff₀ hq_pos]
    linarith
  -- For each valid pair (d, r) with d ∈ Icc 1 K, r < d, d ∣ a₁*r + b₁, get threshold from H
  set Pairs := ((Finset.Icc 1 K) ×ˢ (Finset.range K)).filter (fun dr => dr.2 < dr.1 ∧ ((dr.1 : ℤ) ∣ ((a₁ : ℤ) * (dr.2 : ℤ) + b₁)))
  have hA_dr : ∀ dr : ℕ × ℕ, ∃ A_dr : ℝ, 1 ≤ A_dr ∧
      (dr ∈ Pairs → ∀ A' : ℝ, A_dr ≤ A' → ∀ x' ω' : ℝ, A' ≤ ω' → ω' ≤ x' →
        ∀ g₁ g₂ : ℕ → ℂ, IsMultiplicative g₁ → IsMultiplicative g₂ →
        (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1 ∧ ‖g₂ n‖ ≤ 1) →
        ((∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧ IsCompletelyMultiplicative g₁ ∧ Q g₂) →
        NonPretentiousAt g₁ x' A' →
        ‖∑ m ∈ logInterval x' ω',
          (evalPos g₁ ((a₁ : ℤ) * (m : ℤ) + (((a₁ : ℤ) * (dr.2 : ℤ) + b₁) / (dr.1 : ℤ))) *
            evalPos g₂ (((a₂ * dr.1 : ℕ) : ℤ) * (m : ℤ) + ((a₂ : ℤ) * (dr.2 : ℤ) + b₂))) / (m : ℂ)‖ ≤
          (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω') := by
    intro dr
    by_cases hmem : dr ∈ Pairs
    · have hfilt := Finset.mem_filter.mp hmem
      have hd1 : 1 ≤ dr.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hfilt.1).1).1
      have hdvd : (dr.1 : ℤ) ∣ ((a₁ : ℤ) * (dr.2 : ℤ) + b₁) := hfilt.2.2
      have hdet' : (a₁ : ℤ) * ((a₂ : ℤ) * (dr.2 : ℤ) + b₂) -
          (((a₂ * dr.1 : ℕ) : ℤ)) * (((a₁ : ℤ) * (dr.2 : ℤ) + b₁) / (dr.1 : ℤ)) ≠ 0 := by
        have hmul : (dr.1 : ℤ) * (((a₁ : ℤ) * (dr.2 : ℤ) + b₁) / (dr.1 : ℤ)) = (a₁ : ℤ) * (dr.2 : ℤ) + b₁ :=
          Int.mul_ediv_cancel' hdvd
        have heq : (a₁ : ℤ) * ((a₂ : ℤ) * (dr.2 : ℤ) + b₂) -
            (((a₂ * dr.1 : ℕ) : ℤ)) * (((a₁ : ℤ) * (dr.2 : ℤ) + b₁) / (dr.1 : ℤ)) =
            (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ := by
          push_cast; linear_combination -(a₂ : ℤ) * hmul
        rwa [heq]
      obtain ⟨A_dr, hA_dr1, hH⟩ := H a₁ (a₂ * dr.1) ha₁ (Nat.mul_pos ha₂ (by omega))
        (((a₁ : ℤ) * (dr.2 : ℤ) + b₁) / (dr.1 : ℤ)) ((a₂ : ℤ) * (dr.2 : ℤ) + b₂) hdet'
        (ε / (4 * (K : ℝ) ^ 3)) (by positivity)
      exact ⟨A_dr, hA_dr1, fun _ => hH⟩
    · exact ⟨1, le_rfl, fun h => absurd h hmem⟩
  choose A_dr hA_dr1 hH_dr using hA_dr
  set A_max : ℝ := 1 + ∑ dr ∈ Pairs, A_dr dr
  have hA_max_ge : ∀ dr ∈ Pairs, A_dr dr ≤ A_max := by
    intro dr hdr
    have h1 := Finset.single_le_sum (f := A_dr) (fun p _ => by linarith [hA_dr1 p]) hdr
    linarith
  set A₀ : ℝ := max (2 * (K : ℝ) * A_max) (max (Real.exp (max 4 (40 * (K : ℝ) ^ 3 / ε)))
      (max (4 * (2 + Real.log (2 * (K : ℝ)))) (2 * (K : ℝ) + (b₁.natAbs : ℝ) + 4)))
  have hA₀1 : 1 ≤ A₀ := by
    have : (1 : ℝ) ≤ 2 * (K : ℝ) * A_max := by
      have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hAm1 : 1 ≤ A_max := by
        have : 0 ≤ ∑ dr ∈ Pairs, A_dr dr := Finset.sum_nonneg (fun p _ => by linarith [hA_dr1 p])
        linarith
      nlinarith
    exact le_trans this (le_max_left _ _)
  refine ⟨A₀, hA₀1, ?_⟩
  intro A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd hExtra hNP
  obtain ⟨hunit, hQg₂⟩ := hExtra
  have hA_Km : 2 * (K : ℝ) * A_max ≤ A := le_trans (le_max_left _ _) hA
  have hA_exp : Real.exp (max 4 (40 * (K : ℝ) ^ 3 / ε)) ≤ A :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hA_log : 4 * (2 + Real.log (2 * (K : ℝ))) ≤ A :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hA
  have hA_kb : 2 * (K : ℝ) + (b₁.natAbs : ℝ) + 4 ≤ A :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hA
  have hω_exp4 : Real.exp 4 ≤ ω := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) (le_trans hA_exp hAω)
  have hω_pos : 0 < ω := lt_of_lt_of_le (Real.exp_pos 4) hω_exp4
  have hx_pos : 0 < x := lt_of_lt_of_le hω_pos hωx
  have hlogω_ge : max 4 (40 * (K : ℝ) ^ 3 / ε) ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos _) (le_trans hA_exp hAω)
    rwa [Real.log_exp] at this
  have hlogω_pos : 0 < Real.log ω := by linarith [le_max_left 4 (40 * (K : ℝ) ^ 3 / ε)]
  set gt1 := compMultOf g₁
  set h := dirConvDefect g₁
  set M_max : ℕ := ⌊(a₁ : ℝ) * x⌋₊ + b₁.natAbs + 2
  -- Rewrite the sum using Dirichlet convolution g₁ = h * gt1!
  have hconv_sum : ∑ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
      ∑ d ∈ Finset.Icc 1 M_max, h d *
        ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
          (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) := by
    have hpt : ∀ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
        ∑ d ∈ Finset.Icc 1 M_max,
          if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)
          then h d * ((evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ))
          else 0 := by
      intro n hn
      by_cases hpos : (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁
      · set m := ((a₁ : ℤ) * (n : ℤ) + b₁).toNat
        have hm1 : 1 ≤ m := by omega
        have hmZ : (m : ℤ) = (a₁ : ℤ) * (n : ℤ) + b₁ := Int.toNat_of_nonneg (by omega)
        have hmM : m ≤ M_max := by
          have hnx : (n : ℝ) ≤ x := (Finset.mem_filter.mp hn).2.2
          have hbR : (b₁ : ℝ) ≤ (b₁.natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
          have hmR : (m : ℝ) ≤ (a₁ : ℝ) * x + (b₁.natAbs : ℝ) := by
            have : (m : ℝ) = (a₁ : ℝ) * (n : ℝ) + (b₁ : ℝ) := by exact_mod_cast hmZ
            nlinarith [show (0 : ℝ) ≤ (a₁ : ℝ) by positivity]
          have hfl := Nat.lt_floor_add_one ((a₁ : ℝ) * x)
          have : (m : ℝ) < (M_max : ℝ) := by simp only [M_max]; push_cast; linarith
          exact_mod_cast this.le
        have heval1 : evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) = ∑ d ∈ m.divisors, h d * gt1 (m / d) := by
          simp only [evalPos, if_pos hpos]; exact (dirConv_eq_self hg₁ m hm1).symm
        rw [heval1, Finset.sum_mul, Finset.sum_div]
        have hsub : m.divisors ⊆ Finset.Icc 1 M_max := by
          intro d hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega),
            le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hmM⟩
        rw [← Finset.sum_subset hsub (fun d _ hdnot => by
          rw [if_neg]; rintro ⟨_, hdvd⟩; apply hdnot
          rw [← hmZ] at hdvd
          exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp hdvd, by omega⟩)]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hddvd : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hdvdZ : (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁) := by rw [← hmZ]; exact Int.ofNat_dvd.mpr hddvd
        rw [if_pos ⟨hpos, hdvdZ⟩]
        have hq_eq : ((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ) = ((m / d : ℕ) : ℤ) := by
          rw [← hmZ]; exact (Int.natCast_ediv m d).symm
        have hq1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) (Nat.pos_of_dvd_of_pos hddvd (by omega))
        have heval_q : evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) = gt1 (m / d) := by
          rw [hq_eq, evalPos, if_pos (by exact_mod_cast hq1), Int.toNat_natCast]
        rw [heval_q]; ring
      · simp only [evalPos, if_neg hpos, zero_mul, zero_div]
        symm; exact Finset.sum_eq_zero (fun d _ => if_neg (fun hc => hpos hc.1))
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hconv_sum]
  -- Split d <= K and d > K
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M_max) (fun d => d ≤ K)]
  -- Tail d > K: bounded by (ε / 2) * log ω!
  have htail_bd : ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => ¬ d ≤ K), h d *
        ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
          (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
      (ε / 2) * Real.log ω := by
    have hfilt_eq : (Finset.Icc 1 M_max).filter (fun d => ¬ d ≤ K) = (Finset.Icc 1 M_max).filter (fun d => K < d) := by
      ext d; simp only [Finset.mem_filter, not_le]
    rw [hfilt_eq]
    calc ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d), _‖
        ≤ ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d),
            ‖h d‖ * ‖∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
              (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun d _ => by rw [norm_mul]))
      _ ≤ ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d),
            ‖h d‖ * ((6 * (a₁ : ℝ)) * Real.log ω / (d : ℝ)) := by
          refine Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          have hdK : K < d := (Finset.mem_filter.mp hd).2
          have hinner_le : ‖∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
              (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
              ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
                (1 : ℝ) / (n : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
            rw [norm_div, norm_mul, Complex.norm_natCast]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
            have h1 : ‖evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ))‖ ≤ 1 := by
              unfold evalPos; split_ifs with hp
              · exact le_of_eq (norm_compMultOf g₁ (fun m hm => (hunit m hm).1) (by omega))
              · simp
            have h2 : ‖evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)‖ ≤ 1 := by
              unfold evalPos; split_ifs with hp; exact (hbd _ (by omega)).2; simp
            exact mul_le_one₀ h1 (norm_nonneg _) h2
          exact le_trans hinner_le (tail_div_harmonic_le harmonic_upper ha₁ hω_exp4 hωx (by linarith) (by omega))
      _ = ((6 * (a₁ : ℝ)) * Real.log ω) *
          ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d), ‖h d‖ / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => by ring)
      _ ≤ ((6 * (a₁ : ℝ)) * Real.log ω) * (Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_dirConvDefect_tail_le hg₁ (fun n hn => (hbd n hn).1) K M_max hK1) (by positivity)
      _ = ((6 * (a₁ : ℝ)) * (Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ)))) * Real.log ω := by ring
      _ ≤ (ε / 2) * Real.log ω := mul_le_mul_of_nonneg_right hK_tail hlogω_pos.le
  -- Small d <= K: bounded by (ε / 2) * log ω!
  have hsmall_bd : ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K), h d *
        ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
          (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
      (ε / 2) * Real.log ω := by
    have hper_d : ∀ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K),
        ‖h d * ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
          (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
        (K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdK : d ≤ K := (Finset.mem_filter.mp hd).2
      have hhd_le : ‖h d‖ ≤ (K : ℝ) :=
        le_trans (norm_dirConvDefect_le_self (fun n hn => (hbd n hn).1) hd1) (by exact_mod_cast hdK)
      rw [norm_mul]
      refine mul_le_mul hhd_le ?_ (norm_nonneg _) (Nat.cast_nonneg K)
      -- Split inner sum over residue classes r ∈ range d with d ∣ a₁*r + b₁
      let R_d : Finset ℕ := (Finset.range d).filter (fun r : ℕ => (d : ℤ) ∣ ((a₁ : ℤ) * (r : ℤ) + b₁))
      have hsplit_r : ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
            (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
          ∑ r ∈ R_d, ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
            (evalPos gt1 ((a₁ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ))) *
              evalPos g₂ (((a₂ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂))) / (n : ℂ) := by
        -- Fiberwise decomposition by n % d!
        have hfib : ∀ n ∈ logInterval x ω,
            ((d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)) ↔ n % d ∈ R_d := by
          intro n _
          simp only [R_d, Finset.mem_filter, Finset.mem_range, Nat.mod_lt n (by omega : 0 < d), true_and]
          have hdiv := Nat.div_add_mod n d
          have hEq : (a₁ : ℤ) * (n : ℤ) + b₁ = (d : ℤ) * ((a₁ : ℤ) * ((n / d : ℕ) : ℤ)) + ((a₁ : ℤ) * ((n % d : ℕ) : ℤ) + b₁) := by
            have : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) + ((n % d : ℕ) : ℤ) := by exact_mod_cast hdiv.symm
            rw [this]; ring
          rw [hEq, dvd_add_right ⟨_, rfl⟩]
        have hcongr_in : ∀ r ∈ R_d, ∀ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
            (evalPos gt1 ((a₁ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ))) *
              evalPos g₂ (((a₂ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂))) / (n : ℂ) =
            if (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁
            then (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)
            else 0 := by
          intro r hr n hn
          have hrn : n % d = r := (Finset.mem_filter.mp hn).2
          have hdvd_r : (d : ℤ) ∣ ((a₁ : ℤ) * (r : ℤ) + b₁) := (Finset.mem_filter.mp hr).2
          have hdiv : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) + (r : ℤ) := by
            rw [← hrn]; exact_mod_cast (Nat.div_add_mod n d).symm
          have harg1 : ((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ) =
              (a₁ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ)) := by
            have h1 : (a₁ : ℤ) * (n : ℤ) + b₁ = (d : ℤ) * ((a₁ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ))) := by
              rw [hdiv, mul_add, mul_add, Int.mul_ediv_cancel' hdvd_r]; ring
            rw [h1, Int.mul_ediv_cancel_left _ (by omega : (d : ℤ) ≠ 0)]
          have harg2 : (a₂ : ℤ) * (n : ℤ) + b₂ = ((a₂ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂) := by
            rw [hdiv]; push_cast; ring
          rw [← harg1, ← harg2]
          by_cases hpos : (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁
          · rw [if_pos hpos]
          · rw [if_neg hpos]
            have hq_le0 : ((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ) ≤ 0 := by
              have hmul := Int.emod_add_mul_ediv ((a₁ : ℤ) * (n : ℤ) + b₁) (d : ℤ)
              have hmod := Int.emod_nonneg ((a₁ : ℤ) * (n : ℤ) + b₁) (by omega : (d : ℤ) ≠ 0)
              have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith only [hmul, hmod, hdZ, hpos]
            simp only [evalPos, if_neg (show ¬ (1 : ℤ) ≤ ((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ) by omega), zero_mul, zero_div]
        -- Now prove equality via sum_fiberwise!
        have hrhs : ∑ r ∈ R_d, ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
              (evalPos gt1 ((a₁ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ))) *
                evalPos g₂ (((a₂ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂))) / (n : ℂ) =
            ∑ r ∈ R_d, ∑ n ∈ ((logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁))).filter (fun n : ℕ => n % d = r),
              (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [Finset.sum_congr rfl (hcongr_in r hr), ← Finset.sum_filter]
          congr 1; ext n
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hnI, hrn⟩, hpos⟩; exact ⟨⟨hnI, hpos, (hfib n hnI).mpr (hrn.symm ▸ hr)⟩, hrn⟩
          · rintro ⟨⟨hnI, hpos, _⟩, hrn⟩; exact ⟨⟨hnI, hrn⟩, hpos⟩
        rw [hrhs]
        have hmaps : ∀ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ ∧ (d : ℤ) ∣ ((a₁ : ℤ) * (n : ℤ) + b₁)),
            n % d ∈ R_d := fun n hn => (hfib n (Finset.mem_filter.mp hn).1).mp (Finset.mem_filter.mp hn).2.2
        exact (Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => n % d) hmaps
          (fun n => (evalPos gt1 (((a₁ : ℤ) * (n : ℤ) + b₁) / (d : ℤ)) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ))).symm
      rw [hsplit_r]
      -- Bound each r ∈ R_d by 10 + (ε / (4 * K^3)) * log ω using residue_class_change_vars + hH_dr!
      have hper_r : ∀ r ∈ R_d,
          ‖∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
            (evalPos gt1 ((a₁ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ))) *
              evalPos g₂ (((a₂ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂))) / (n : ℂ)‖ ≤
          10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω := by
        intro r hr
        have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hdvd_r : (d : ℤ) ∣ ((a₁ : ℤ) * (r : ℤ) + b₁) := (Finset.mem_filter.mp hr).2
        have hdr_mem : (d, r) ∈ Pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdK⟩, Finset.mem_range.mpr (by omega)⟩, hr_lt, hdvd_r⟩
        let F : ℕ → ℂ := fun m =>
          evalPos gt1 ((a₁ : ℤ) * (m : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ))) *
          evalPos g₂ (((a₂ * d : ℕ) : ℤ) * (m : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂))
        have hF_bd : ∀ m : ℕ, ‖F m‖ ≤ 1 := by
          intro m; dsimp only [F]; rw [norm_mul]
          have h1 : ‖evalPos gt1 ((a₁ : ℤ) * (m : ℤ) + (((a₁ : ℤ) * (r : ℤ) + b₁) / (d : ℤ)))‖ ≤ 1 := by
            unfold evalPos; split_ifs with hp
            · exact le_of_eq (norm_compMultOf g₁ (fun k hk => (hunit k hk).1) (by omega))
            · simp
          have h2 : ‖evalPos g₂ (((a₂ * d : ℕ) : ℤ) * (m : ℤ) + ((a₂ : ℤ) * (r : ℤ) + b₂))‖ ≤ 1 := by
            unfold evalPos; split_ifs with hp; exact (hbd _ (by omega)).2; simp
          exact mul_le_one₀ h1 (norm_nonneg _) h2
        have hch := residue_class_change_vars (x := x) (ω := ω) (by linarith [Real.add_one_le_exp (4 : ℝ)]) hωx hd1 hr_lt
          (by have : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
              linarith [show (0 : ℝ) ≤ (b₁.natAbs : ℝ) by positivity]) F hF_bd
        set A' := A / (2 * (K : ℝ))
        have hA'_ge : A_dr (d, r) ≤ A' := by
          have h1 := hA_max_ge (d, r) hdr_mem
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
          nlinarith
        have hA'1 : 1 ≤ A' := le_trans (hA_dr1 (d, r)) hA'_ge
        have hω'_ge : A' ≤ min ω (x / (d : ℝ)) := by
          refine le_min ?_ ?_
          · have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
            have : A / (2 * (K : ℝ)) ≤ A := div_le_self (by linarith) (by linarith)
            linarith
          · have hdK_R : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
            calc A / (2 * (K : ℝ)) ≤ A / (d : ℝ) :=
                  div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
              _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hNP' : NonPretentiousAt gt1 (x / (d : ℝ)) A' := by
          have hdK_R : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
          refine nonPretentious_div_d harmonic_upper (fun n hn => (hbd n hn).1) hd1
            (by linarith [show (0 : ℝ) ≤ (b₁.natAbs : ℝ) by positivity]) hA'1
            (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)) ?_ hNP
          have hlog_le : Real.log (2 * (d : ℝ)) ≤ Real.log (2 * (K : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith
        have hH_app := hH_dr (d, r) hdr_mem A' hA'_ge (x / (d : ℝ)) (min ω (x / (d : ℝ)))
          hω'_ge (min_le_right _ _) gt1 g₂ (compMultOf_isMult g₁) hg₂
          (fun m hm => ⟨le_of_eq (norm_compMultOf g₁ (fun k hk => (hunit k hk).1) hm), (hbd m hm).2⟩)
          ⟨fun m hm => ⟨norm_compMultOf g₁ (fun k hk => (hunit k hk).1) hm, (hunit m hm).2⟩,
            compMultOf_isCompletelyMult g₁, hQg₂⟩ hNP'
        have hlog_min : Real.log (min ω (x / (d : ℝ))) ≤ Real.log ω :=
          Real.log_le_log (by linarith) (min_le_left _ _)
        have hmain_le : ‖(1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ)‖ ≤
            (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have h1d : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd1) (by positivity)
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) h1d)
            (le_trans hH_app (mul_le_mul_of_nonneg_left hlog_min (by positivity)))
        have htri : ‖∑ n ∈ (logInterval x ω).filter (fun n => n % d = r), F (n / d) / (n : ℂ)‖ ≤
            ‖(∑ n ∈ (logInterval x ω).filter (fun n => n % d = r), F (n / d) / (n : ℂ)) -
              (1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ)‖ +
            ‖(1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ)‖ := by
          have := norm_add_le
            ((∑ n ∈ (logInterval x ω).filter (fun n => n % d = r), F (n / d) / (n : ℂ)) -
              (1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ))
            ((1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ))
          simpa using this
        exact le_trans htri (add_le_add hch hmain_le)
      calc ‖∑ r ∈ R_d, _‖
          ≤ ∑ r ∈ R_d, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ R_d, (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω) := Finset.sum_le_sum hper_r
        _ = (R_d.card : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω) := by
            gcongr
            have : R_d.card ≤ d := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
            exact_mod_cast le_trans this hdK
    have hcard_leK : (((Finset.Icc 1 M_max).filter (fun d => d ≤ K)).card : ℝ) ≤ (K : ℝ) := by
      have hsub : (Finset.Icc 1 M_max).filter (fun d => d ≤ K) ⊆ Finset.Icc 1 K := by
        intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; exact ⟨hd.1.1, hd.2⟩
      exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
    calc ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K), _‖
        ≤ ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K), ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K),
            (K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω)) := Finset.sum_le_sum hper_d
      _ = (((Finset.Icc 1 M_max).filter (fun d => d ≤ K)).card : ℝ) *
            ((K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω))) := by simp
      _ ≤ (K : ℝ) * ((K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω))) := by gcongr
      _ = 10 * (K : ℝ) ^ 3 + (ε / 4) * Real.log ω := by
          have hK0 : (K : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (ε / 4) * Real.log ω + (ε / 4) * Real.log ω := by
          have h1 : 40 * (K : ℝ) ^ 3 / ε ≤ Real.log ω := le_trans (le_max_right _ _) hlogω_ge
          have h2 : 40 * (K : ℝ) ^ 3 ≤ Real.log ω * ε := (div_le_iff₀ hε).mp h1
          linarith only [h2]
      _ = (ε / 2) * Real.log ω := by ring
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (ε / 2) * Real.log ω + (ε / 2) * Real.log ω := add_le_add hsmall_bd htail_bd
    _ = ε * Real.log ω := by ring

-- Proof of Proposition 2.2 (claim_10) from claim_9, reduce_unit_g2, and conv_reduce_first!
theorem prove_claim_10_helper
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (hprop21 : ElliottStmt (fun g₁ _ => ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) → claim_12)
    (hred_g2 : ∀ P : (ℕ → ℂ) → Prop,
      ElliottStmt (fun g₁ g₂ => P g₁ ∧ ∀ n : ℕ, 1 ≤ n → ‖g₂ n‖ = 1) → ElliottStmt (fun g₁ _ => P g₁)) :
    claim_10 := by
  intro H
  have H_both_unit : ElliottStmt (fun g₁ g₂ => (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧ True) := by
    refine conv_reduce_first harmonic_upper (fun _ => True) ?_
    intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
    obtain ⟨A₀, hA₀1, hH⟩ := H a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
    exact ⟨A₀, hA₀1, fun A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd hE hNP =>
      hH A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd ⟨hE.1, hE.2.1⟩ hNP⟩
  have H_unit1 : ElliottStmt (fun g₁ _ => ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) := by
    refine hred_g2 (fun g₁ => ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1) ?_
    intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
    obtain ⟨A₀, hA₀1, hH⟩ := H_both_unit a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
    exact ⟨A₀, hA₀1, fun A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd hE hNP =>
      hH A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd ⟨fun n hn => ⟨hE.1 n hn, hE.2 n hn⟩, trivial⟩ hNP⟩
  exact hprop21 H_unit1

-- ============================================================================
-- Part D: Proof of claim_17 (claim_12 → claim_13, Corollary 1.5)
-- ============================================================================

theorem finite_dirichletChar (q : ℕ) (hq : 1 ≤ q) : Finite (DirichletCharacter ℂ q) := by
  haveI : NeZero q := ⟨by omega⟩
  set k := Fintype.card (ZMod q)ˣ
  have hk_pos : 0 < k := Fintype.card_pos
  have hpoly_ne : (Polynomial.X ^ k - 1 : Polynomial ℂ) ≠ 0 := by
    intro h0
    have hdeg : (Polynomial.X ^ k - 1 : Polynomial ℂ).natDegree = k := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow k
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hk_pos
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  let S : Finset ℂ := insert 0 (Polynomial.X ^ k - 1 : Polynomial ℂ).roots.toFinset
  let f : DirichletCharacter ℂ q → (ZMod q → {z : ℂ // z ∈ S}) := fun χ x =>
    ⟨χ x, by
      by_cases hu : IsUnit x
      · rcases hu with ⟨u, rfl⟩
        apply Finset.mem_insert_of_mem
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hpow : (u : ZMod q) ^ k = 1 := by rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
        rw [← map_pow, hpow, map_one, sub_self]
      · rw [MulChar.map_nonunit χ hu]; exact Finset.mem_insert_self _ _⟩
  have hinj : Function.Injective f := by
    intro χ₁ χ₂ heq
    ext x
    have := congrArg (fun g => (g x).1) heq
    exact this
  exact Finite.of_injective f hinj

theorem prove_claim_17_helper : claim_17 := by
  intro H12 a₁ a₂ ha₁ ha₂ b₁ b₂ hdet g₁ g₂ hg₁ hg₂ hbd hNP_asymp ω hω_bd hω_tend ε hε
  obtain ⟨A₀, hA₀1, hH12⟩ := H12 a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  -- For each q ∈ Icc 1 ⌊A₀⌋₊, since DirichletCharacter ℂ q is finite, get uniform X_q!
  have hX_q : ∀ q ∈ Finset.Icc 1 ⌊A₀⌋₊, ∃ Xq : ℝ, ∀ x : ℝ, Xq ≤ x →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ A₀ * x →
        A₀ ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (1 - (g₁ p * star (χ (p : ZMod q)) * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    haveI : Finite (DirichletCharacter ℂ q) := finite_dirichletChar q hq1
    haveI : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
    choose Xχ hXχ using fun χ : DirichletCharacter ℂ q => hNP_asymp q hq1 χ A₀ hA₀1 A₀
    refine ⟨∑ χ : DirichletCharacter ℂ q, max (Xχ χ) 0, fun x hx χ t ht => ?_⟩
    have hle : Xχ χ ≤ ∑ χ' : DirichletCharacter ℂ q, max (Xχ χ') 0 :=
      le_trans (le_max_left _ _) (Finset.single_le_sum (fun χ' _ => le_max_right (Xχ χ') 0) (Finset.mem_univ χ))
    exact hXχ χ x (le_trans hle hx) t ht
  choose Xq hXq using hX_q
  set X_NP : ℝ := ∑ q ∈ (Finset.Icc 1 ⌊A₀⌋₊).attach, max (Xq q.1 q.2) 0
  have hX_ω : ∃ Xω : ℝ, ∀ x : ℝ, Xω ≤ x → A₀ ≤ ω x := by
    rw [Filter.tendsto_atTop_atTop] at hω_tend
    exact hω_tend A₀
  obtain ⟨Xω, hXω⟩ := hX_ω
  refine ⟨max 1 (max X_NP Xω), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_NP : X_NP ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx_ω : Xω ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hNP_at : NonPretentiousAt g₁ x A₀ := by
    intro q hq1 hqA χ t ht
    have hq_mem : q ∈ Finset.Icc 1 ⌊A₀⌋₊ := Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqA⟩
    have hle : Xq q hq_mem ≤ X_NP :=
      le_trans (le_max_left _ _)
        (Finset.single_le_sum (f := fun q' : {q // q ∈ Finset.Icc 1 ⌊A₀⌋₊} => max (Xq q'.1 q'.2) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_attach _ ⟨q, hq_mem⟩))
    exact hXq q hq_mem x (le_trans hle hx_NP) χ t ht
  exact hH12 A₀ le_rfl x (ω x) (hXω x hx_ω) (hω_bd x hx1).2 g₁ g₂ hg₁ hg₂ hbd trivial hNP_at

-- ============================================================================
-- Part E: Reduction of Theorem 1.3 to Theorem 2.3 (claim_19: claim_6 -> claim_12)
-- ============================================================================

theorem nonPretentious_div_d_self
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    {g₁ : ℕ → ℂ} (hbd : ∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1)
    {x A A' : ℝ} {d : ℕ} (hd : 1 ≤ d) (hx : 2 * (d : ℝ) ≤ x)
    (hA'1 : 1 ≤ A') (hA' : A' ≤ A / (2 * (d : ℝ)))
    (hA_big : 4 * (2 + Real.log (2 * (d : ℝ))) ≤ A)
    (hNP : NonPretentiousAt g₁ x A) :
    NonPretentiousAt g₁ (x / (d : ℝ)) A' := by
  have h1 := nonPretentious_div_d harmonic_upper hbd hd hx hA'1 hA' hA_big hNP
  intro q hq1 hqA' χ t ht
  have h2 := h1 q hq1 hqA' χ t ht
  refine le_trans h2 (le_of_eq (Finset.sum_congr rfl (fun p hp => ?_)))
  rw [compMultOf_prime g₁ (Finset.mem_filter.mp hp).2]

-- Symmetric convolution reduction on g₂ (keeping g₁ unit & completely multiplicative)
set_option maxHeartbeats 800000 in
theorem conv_reduce_second
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (H : ElliottStmt (fun g₁ g₂ =>
      (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧
      IsCompletelyMultiplicative g₁ ∧ IsCompletelyMultiplicative g₂)) :
    ElliottStmt (fun g₁ g₂ =>
      (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧
      IsCompletelyMultiplicative g₁) := by
  intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  set R_val : ℝ := ((12 * (a₂ : ℝ) * Real.exp 12 / ε) ^ 4) + 2 * (b₂.natAbs : ℝ) + 4
  set K : ℕ := ⌊R_val⌋₊ + 1
  have hK1 : 1 ≤ K := by omega
  have hK_b2 : 2 * b₂.natAbs + 2 < K := by
    have h1 : 2 * (b₂.natAbs : ℝ) + 4 ≤ R_val := by
      simp only [R_val]; linarith [show (0 : ℝ) ≤ (12 * (a₂ : ℝ) * Real.exp 12 / ε) ^ 4 by positivity]
    have h2 : R_val < (K : ℝ) := by simp only [K]; push_cast; exact Nat.lt_floor_add_one R_val
    have h3 : (2 * b₂.natAbs + 2 : ℝ) < (K : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hK_tail : (6 * (a₂ : ℝ)) * (Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ))) ≤ ε / 2 := by
    have h1 : (12 * (a₂ : ℝ) * Real.exp 12 / ε) ^ 4 ≤ (K : ℝ) := by
      have hlt : R_val < (K : ℝ) := by simp only [K]; push_cast; exact Nat.lt_floor_add_one R_val
      have hle : (12 * (a₂ : ℝ) * Real.exp 12 / ε) ^ 4 ≤ R_val := by
        simp only [R_val]; linarith [show (0 : ℝ) ≤ 2 * (b₂.natAbs : ℝ) by positivity]
      linarith
    have hsq1 : (12 * (a₂ : ℝ) * Real.exp 12 / ε) ^ 2 ≤ Real.sqrt (K : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg K)]
      calc ((12 * (a₂ : ℝ) * Real.exp 12 / ε) ^ 2) ^ 2 = (12 * (a₂ : ℝ) * Real.exp 12 / ε) ^ 4 := by ring
        _ ≤ (K : ℝ) := h1
    have hsq2 : 12 * (a₂ : ℝ) * Real.exp 12 / ε ≤ Real.sqrt (Real.sqrt (K : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)]; exact hsq1
    have hq_pos : 0 < Real.sqrt (Real.sqrt (K : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < K by omega)))
    have hmul := (div_le_iff₀ hε).mp hsq2
    calc (6 * (a₂ : ℝ)) * (Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ)))
        = (6 * (a₂ : ℝ) * Real.exp 12) / Real.sqrt (Real.sqrt (K : ℝ)) := by ring
      _ ≤ ε / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
  set Pairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 K) ×ˢ (Finset.range K)).filter (fun dr => dr.2 < dr.1 ∧ (dr.1 : ℤ) ∣ ((a₂ : ℤ) * (dr.2 : ℤ) + b₂))
  have hPair_ex : ∀ dr : ℕ × ℕ, ∃ A_dr : ℝ, 1 ≤ A_dr ∧
      (dr ∈ Pairs → ∀ A' : ℝ, A_dr ≤ A' → ∀ x' ω' : ℝ, A' ≤ ω' → ω' ≤ x' →
        ∀ g₁ g₂ : ℕ → ℂ, IsMultiplicative g₁ → IsMultiplicative g₂ →
          (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ ≤ 1 ∧ ‖g₂ n‖ ≤ 1) →
          ((∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧
            IsCompletelyMultiplicative g₁ ∧ IsCompletelyMultiplicative g₂) →
          NonPretentiousAt g₁ x' A' →
          ‖∑ m ∈ logInterval x' ω',
            (evalPos g₁ (((a₁ * dr.1 : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (dr.2 : ℤ) + b₁)) *
              evalPos g₂ ((a₂ : ℤ) * (m : ℤ) + (((a₂ : ℤ) * (dr.2 : ℤ) + b₂) / (dr.1 : ℤ)))) / (m : ℂ)‖ ≤
            (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω') := by
    intro dr
    by_cases hmem : dr ∈ Pairs
    · have hd1 : 1 ≤ dr.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1).1
      have hdvd : (dr.1 : ℤ) ∣ ((a₂ : ℤ) * (dr.2 : ℤ) + b₂) := (Finset.mem_filter.mp hmem).2.2
      have ha1d : 1 ≤ a₁ * dr.1 := by nlinarith
      have hdet' : ((a₁ * dr.1 : ℕ) : ℤ) * (((a₂ : ℤ) * (dr.2 : ℤ) + b₂) / (dr.1 : ℤ)) -
          (a₂ : ℤ) * ((a₁ : ℤ) * (dr.2 : ℤ) + b₁) ≠ 0 := by
        have h1 : ((a₁ * dr.1 : ℕ) : ℤ) * (((a₂ : ℤ) * (dr.2 : ℤ) + b₂) / (dr.1 : ℤ)) =
            (a₁ : ℤ) * ((a₂ : ℤ) * (dr.2 : ℤ) + b₂) := by
          push_cast; rw [mul_assoc, Int.mul_ediv_cancel' hdvd]
        rw [h1]
        have h2 : (a₁ : ℤ) * ((a₂ : ℤ) * (dr.2 : ℤ) + b₂) - (a₂ : ℤ) * ((a₁ : ℤ) * (dr.2 : ℤ) + b₁) =
            (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ := by ring
        rw [h2]; exact hdet
      obtain ⟨A_dr, hA1, hH⟩ := H (a₁ * dr.1) a₂ ha1d ha₂
        ((a₁ : ℤ) * (dr.2 : ℤ) + b₁) (((a₂ : ℤ) * (dr.2 : ℤ) + b₂) / (dr.1 : ℤ))
        hdet' (ε / (4 * (K : ℝ) ^ 3)) (by positivity)
      exact ⟨A_dr, hA1, fun _ => hH⟩
    · exact ⟨1, le_rfl, fun hm => absurd hm hmem⟩
  choose A_dr hA_dr1 hH_dr using hPair_ex
  set A_max : ℝ := 1 + ∑ dr ∈ Pairs, A_dr dr
  have hA_max_ge : ∀ dr ∈ Pairs, A_dr dr ≤ A_max := by
    intro dr hdr
    have hnn : ∀ p ∈ Pairs, 0 ≤ A_dr p := fun p _ => by linarith [hA_dr1 p]
    have hsingle := Finset.single_le_sum hnn hdr
    linarith
  set A₀ : ℝ := max (2 * (K : ℝ) * A_max)
    (max (Real.exp (max 4 (40 * (K : ℝ) ^ 3 / ε)))
      (max (4 * (2 + Real.log (2 * (K : ℝ)))) (2 * (K : ℝ) + (b₂.natAbs : ℝ) + 4)))
  have hA₀1 : 1 ≤ A₀ := by
    have h1 : 1 ≤ A_max := by
      have : 0 ≤ ∑ dr ∈ Pairs, A_dr dr := Finset.sum_nonneg (fun p _ => by linarith [hA_dr1 p])
      linarith
    have h2 : 1 ≤ 2 * (K : ℝ) * A_max := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      nlinarith
    exact le_trans h2 (le_max_left _ _)
  refine ⟨A₀, hA₀1, ?_⟩
  intro A hA x ω hAω hωx g₁ g₂ hg₁ hg₂ hbd ⟨hunit, hcm1⟩ hNP
  have hA_Km : 2 * (K : ℝ) * A_max ≤ A := le_trans (le_max_left _ _) hA
  have hA_exp : Real.exp (max 4 (40 * (K : ℝ) ^ 3 / ε)) ≤ A :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hA_log : 4 * (2 + Real.log (2 * (K : ℝ))) ≤ A :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hA
  have hA_kb : 2 * (K : ℝ) + (b₂.natAbs : ℝ) + 4 ≤ A :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hA
  have hω_exp4 : Real.exp 4 ≤ ω := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) (le_trans hA_exp hAω)
  have hω_pos : 0 < ω := lt_of_lt_of_le (Real.exp_pos 4) hω_exp4
  have hx_pos : 0 < x := lt_of_lt_of_le hω_pos hωx
  have hlogω_ge : max 4 (40 * (K : ℝ) ^ 3 / ε) ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos _) (le_trans hA_exp hAω); rwa [Real.log_exp] at this
  have hlogω_pos : 0 < Real.log ω := by linarith [le_max_left (4 : ℝ) (40 * (K : ℝ) ^ 3 / ε)]
  let gt2 : ℕ → ℂ := compMultOf g₂
  let h : ℕ → ℂ := dirConvDefect g₂
  set M_max : ℕ := ⌊(a₂ : ℝ) * x⌋₊ + b₂.natAbs + 2
  have hconv_sum : ∑ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
      ∑ d ∈ Finset.Icc 1 M_max, h d *
        ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ) := by
    have hpt : ∀ n ∈ logInterval x ω,
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
        ∑ d ∈ Finset.Icc 1 M_max,
          if (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)
          then h d * ((evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ))
          else 0 := by
      intro n hn
      by_cases hpos : (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂
      · set m := ((a₂ : ℤ) * (n : ℤ) + b₂).toNat
        have hm1 : 1 ≤ m := by omega
        have hmZ : (m : ℤ) = (a₂ : ℤ) * (n : ℤ) + b₂ := Int.toNat_of_nonneg (by omega)
        have hmM : m ≤ M_max := by
          have hnx : (n : ℝ) ≤ x := (Finset.mem_filter.mp hn).2.2
          have hbR : (b₂ : ℝ) ≤ (b₂.natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
          have hmR : (m : ℝ) ≤ (a₂ : ℝ) * x + (b₂.natAbs : ℝ) := by
            have : (m : ℝ) = (a₂ : ℝ) * (n : ℝ) + (b₂ : ℝ) := by exact_mod_cast hmZ
            nlinarith [show (0 : ℝ) ≤ (a₂ : ℝ) by positivity]
          have hfl := Nat.lt_floor_add_one ((a₂ : ℝ) * x)
          have : (m : ℝ) < (M_max : ℝ) := by simp only [M_max]; push_cast; linarith
          exact_mod_cast this.le
        have heval2 : evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂) = ∑ d ∈ m.divisors, h d * gt2 (m / d) := by
          simp only [evalPos, if_pos hpos]; exact (dirConv_eq_self hg₂ m hm1).symm
        rw [heval2, Finset.mul_sum, Finset.sum_div]
        have hsub : m.divisors ⊆ Finset.Icc 1 M_max := by
          intro d hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega),
            le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hmM⟩
        rw [← Finset.sum_subset hsub (fun d _ hdnot => by
          rw [if_neg]; rintro ⟨_, hdvd⟩; apply hdnot
          rw [← hmZ] at hdvd
          exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp hdvd, by omega⟩)]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hddvd : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hdvdZ : (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂) := by rw [← hmZ]; exact Int.ofNat_dvd.mpr hddvd
        rw [if_pos ⟨hpos, hdvdZ⟩]
        have hq_eq : ((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ) = ((m / d : ℕ) : ℤ) := by
          rw [← hmZ]; exact (Int.natCast_ediv m d).symm
        have hq1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) (Nat.pos_of_dvd_of_pos hddvd (by omega))
        have heval_q : evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ)) = gt2 (m / d) := by
          rw [hq_eq, evalPos, if_pos (by exact_mod_cast hq1), Int.toNat_natCast]
        rw [heval_q]; ring
      · simp only [evalPos, if_neg hpos, mul_zero, zero_div]
        symm; exact Finset.sum_eq_zero (fun d _ => if_neg (fun hc => hpos hc.1))
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hconv_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M_max) (fun d => d ≤ K)]
  have htail_bd : ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => ¬ d ≤ K), h d *
        ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ)‖ ≤
      (ε / 2) * Real.log ω := by
    have hfilt_eq : (Finset.Icc 1 M_max).filter (fun d => ¬ d ≤ K) = (Finset.Icc 1 M_max).filter (fun d => K < d) := by
      ext d; simp only [Finset.mem_filter, not_le]
    rw [hfilt_eq]
    calc ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d), _‖
        ≤ ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d),
            ‖h d‖ * ‖∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
              (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ)‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun d _ => by rw [norm_mul]))
      _ ≤ ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d),
            ‖h d‖ * ((6 * (a₂ : ℝ)) * Real.log ω / (d : ℝ)) := by
          refine Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          have hdK : K < d := (Finset.mem_filter.mp hd).2
          have hinner_le : ‖∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
              (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ)‖ ≤
              ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
                (1 : ℝ) / (n : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
            rw [norm_div, norm_mul, Complex.norm_natCast]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
            have h1 : ‖evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁)‖ ≤ 1 := by
              unfold evalPos; split_ifs with hp; exact (hbd _ (by omega)).1; simp
            have h2 : ‖evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))‖ ≤ 1 := by
              unfold evalPos; split_ifs with hp
              · exact le_of_eq (norm_compMultOf g₂ (fun m hm => (hunit m hm).2) (by omega))
              · simp
            exact mul_le_one₀ h1 (norm_nonneg _) h2
          exact le_trans hinner_le (tail_div_harmonic_le harmonic_upper ha₂ hω_exp4 hωx (by linarith) (by omega))
      _ = ((6 * (a₂ : ℝ)) * Real.log ω) *
          ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => K < d), ‖h d‖ / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => by ring)
      _ ≤ ((6 * (a₂ : ℝ)) * Real.log ω) * (Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_dirConvDefect_tail_le hg₂ (fun n hn => (hbd n hn).2) K M_max hK1) (by positivity)
      _ = ((6 * (a₂ : ℝ)) * (Real.exp 12 / Real.sqrt (Real.sqrt (K : ℝ)))) * Real.log ω := by ring
      _ ≤ (ε / 2) * Real.log ω := mul_le_mul_of_nonneg_right hK_tail hlogω_pos.le
  have hsmall_bd : ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K), h d *
        ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ)‖ ≤
      (ε / 2) * Real.log ω := by
    have hper_d : ∀ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K),
        ‖h d * ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ)‖ ≤
        (K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdK : d ≤ K := (Finset.mem_filter.mp hd).2
      have hhd_le : ‖h d‖ ≤ (K : ℝ) :=
        le_trans (norm_dirConvDefect_le_self (fun n hn => (hbd n hn).2) hd1) (by exact_mod_cast hdK)
      rw [norm_mul]
      refine mul_le_mul hhd_le ?_ (norm_nonneg _) (Nat.cast_nonneg K)
      let R_d : Finset ℕ := (Finset.range d).filter (fun r : ℕ => (d : ℤ) ∣ ((a₂ : ℤ) * (r : ℤ) + b₂))
      have hsplit_r : ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
            (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ) =
          ∑ r ∈ R_d, ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
            (evalPos g₁ (((a₁ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
              evalPos gt2 ((a₂ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ)))) / (n : ℂ) := by
        have hfib : ∀ n ∈ logInterval x ω,
            ((d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)) ↔ n % d ∈ R_d := by
          intro n _
          simp only [R_d, Finset.mem_filter, Finset.mem_range, Nat.mod_lt n (by omega : 0 < d), true_and]
          have hdiv := Nat.div_add_mod n d
          have hEq : (a₂ : ℤ) * (n : ℤ) + b₂ = (d : ℤ) * ((a₂ : ℤ) * ((n / d : ℕ) : ℤ)) + ((a₂ : ℤ) * ((n % d : ℕ) : ℤ) + b₂) := by
            have : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) + ((n % d : ℕ) : ℤ) := by exact_mod_cast hdiv.symm
            rw [this]; ring
          rw [hEq, dvd_add_right ⟨_, rfl⟩]
        have hcongr_in : ∀ r ∈ R_d, ∀ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
            (evalPos g₁ (((a₁ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
              evalPos gt2 ((a₂ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ)))) / (n : ℂ) =
            if (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂
            then (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ)
            else 0 := by
          intro r hr n hn
          have hrn : n % d = r := (Finset.mem_filter.mp hn).2
          have hdvd_r : (d : ℤ) ∣ ((a₂ : ℤ) * (r : ℤ) + b₂) := (Finset.mem_filter.mp hr).2
          have hdiv : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) + (r : ℤ) := by
            rw [← hrn]; exact_mod_cast (Nat.div_add_mod n d).symm
          have harg1 : (a₁ : ℤ) * (n : ℤ) + b₁ = ((a₁ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁) := by
            rw [hdiv]; push_cast; ring
          have harg2 : ((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ) =
              (a₂ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ)) := by
            have h1 : (a₂ : ℤ) * (n : ℤ) + b₂ = (d : ℤ) * ((a₂ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ))) := by
              rw [hdiv, mul_add, mul_add, Int.mul_ediv_cancel' hdvd_r]; ring
            rw [h1, Int.mul_ediv_cancel_left _ (by omega : (d : ℤ) ≠ 0)]
          rw [← harg1, ← harg2]
          by_cases hpos : (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂
          · rw [if_pos hpos]
          · rw [if_neg hpos]
            have hq_le0 : ((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ) ≤ 0 := by
              have hmul := Int.emod_add_mul_ediv ((a₂ : ℤ) * (n : ℤ) + b₂) (d : ℤ)
              have hmod := Int.emod_nonneg ((a₂ : ℤ) * (n : ℤ) + b₂) (by omega : (d : ℤ) ≠ 0)
              have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith only [hmul, hmod, hdZ, hpos]
            simp only [evalPos, if_neg (show ¬ (1 : ℤ) ≤ ((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ) by omega), mul_zero, zero_div]
        have hrhs : ∑ r ∈ R_d, ∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
              (evalPos g₁ (((a₁ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
                evalPos gt2 ((a₂ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ)))) / (n : ℂ) =
            ∑ r ∈ R_d, ∑ n ∈ ((logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂))).filter (fun n : ℕ => n % d = r),
              (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ) := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [Finset.sum_congr rfl (hcongr_in r hr), ← Finset.sum_filter]
          congr 1; ext n
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hnI, hrn⟩, hpos⟩; exact ⟨⟨hnI, hpos, (hfib n hnI).mpr (hrn.symm ▸ hr)⟩, hrn⟩
          · rintro ⟨⟨hnI, hpos, _⟩, hrn⟩; exact ⟨⟨hnI, hrn⟩, hpos⟩
        rw [hrhs]
        have hmaps : ∀ n ∈ (logInterval x ω).filter (fun n : ℕ => (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ ∧ (d : ℤ) ∣ ((a₂ : ℤ) * (n : ℤ) + b₂)),
            n % d ∈ R_d := fun n hn => (hfib n (Finset.mem_filter.mp hn).1).mp (Finset.mem_filter.mp hn).2.2
        exact (Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => n % d) hmaps
          (fun n => (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos gt2 (((a₂ : ℤ) * (n : ℤ) + b₂) / (d : ℤ))) / (n : ℂ))).symm
      rw [hsplit_r]
      have hper_r : ∀ r ∈ R_d,
          ‖∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r),
            (evalPos g₁ (((a₁ * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
              evalPos gt2 ((a₂ : ℤ) * ((n / d : ℕ) : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ)))) / (n : ℂ)‖ ≤
          10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω := by
        intro r hr
        have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hdvd_r : (d : ℤ) ∣ ((a₂ : ℤ) * (r : ℤ) + b₂) := (Finset.mem_filter.mp hr).2
        have hdr_mem : (d, r) ∈ Pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdK⟩, Finset.mem_range.mpr (by omega)⟩, hr_lt, hdvd_r⟩
        let F : ℕ → ℂ := fun m =>
          evalPos g₁ (((a₁ * d : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁)) *
          evalPos gt2 ((a₂ : ℤ) * (m : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ)))
        have hF_bd : ∀ m : ℕ, ‖F m‖ ≤ 1 := by
          intro m; dsimp only [F]; rw [norm_mul]
          have h1 : ‖evalPos g₁ (((a₁ * d : ℕ) : ℤ) * (m : ℤ) + ((a₁ : ℤ) * (r : ℤ) + b₁))‖ ≤ 1 := by
            unfold evalPos; split_ifs with hp; exact (hbd _ (by omega)).1; simp
          have h2 : ‖evalPos gt2 ((a₂ : ℤ) * (m : ℤ) + (((a₂ : ℤ) * (r : ℤ) + b₂) / (d : ℤ)))‖ ≤ 1 := by
            unfold evalPos; split_ifs with hp
            · exact le_of_eq (norm_compMultOf g₂ (fun k hk => (hunit k hk).2) (by omega))
            · simp
          exact mul_le_one₀ h1 (norm_nonneg _) h2
        have hch := residue_class_change_vars (x := x) (ω := ω) (by linarith [Real.add_one_le_exp (4 : ℝ)]) hωx hd1 hr_lt
          (by have : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
              linarith [show (0 : ℝ) ≤ (b₂.natAbs : ℝ) by positivity]) F hF_bd
        set A' := A / (2 * (K : ℝ))
        have hA'_ge : A_dr (d, r) ≤ A' := by
          have h1 := hA_max_ge (d, r) hdr_mem
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
          nlinarith
        have hA'1 : 1 ≤ A' := le_trans (hA_dr1 (d, r)) hA'_ge
        have hω'_ge : A' ≤ min ω (x / (d : ℝ)) := by
          refine le_min ?_ ?_
          · have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
            have : A / (2 * (K : ℝ)) ≤ A := div_le_self (by linarith) (by linarith)
            linarith
          · have hdK_R : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
            calc A / (2 * (K : ℝ)) ≤ A / (d : ℝ) :=
                  div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
              _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hNP' : NonPretentiousAt g₁ (x / (d : ℝ)) A' := by
          have hdK_R : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
          refine nonPretentious_div_d_self harmonic_upper (fun n hn => (hbd n hn).1) hd1
            (by linarith [show (0 : ℝ) ≤ (b₂.natAbs : ℝ) by positivity]) hA'1
            (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)) ?_ hNP
          have hlog_le : Real.log (2 * (d : ℝ)) ≤ Real.log (2 * (K : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith
        have hH_app := hH_dr (d, r) hdr_mem A' hA'_ge (x / (d : ℝ)) (min ω (x / (d : ℝ)))
          hω'_ge (min_le_right _ _) g₁ gt2 hg₁ (compMultOf_isMult g₂)
          (fun m hm => ⟨(hbd m hm).1, le_of_eq (norm_compMultOf g₂ (fun k hk => (hunit k hk).2) hm)⟩)
          ⟨fun m hm => ⟨(hunit m hm).1, norm_compMultOf g₂ (fun k hk => (hunit k hk).2) hm⟩,
            hcm1, compMultOf_isCompletelyMult g₂⟩ hNP'
        have hlog_min : Real.log (min ω (x / (d : ℝ))) ≤ Real.log ω :=
          Real.log_le_log (by linarith) (min_le_left _ _)
        have hmain_le : ‖(1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ)‖ ≤
            (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have h1d : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd1) (by positivity)
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) h1d)
            (le_trans hH_app (mul_le_mul_of_nonneg_left hlog_min (by positivity)))
        have htri : ‖∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r), F (n / d) / (n : ℂ)‖ ≤
            ‖(∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r), F (n / d) / (n : ℂ)) -
              (1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ)‖ +
            ‖(1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ)‖ := by
          have := norm_add_le
            ((∑ n ∈ (logInterval x ω).filter (fun n : ℕ => n % d = r), F (n / d) / (n : ℂ)) -
              (1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ))
            ((1 / (d : ℂ)) * ∑ m ∈ logInterval (x / (d : ℝ)) (min ω (x / (d : ℝ))), F m / (m : ℂ))
          simpa using this
        exact le_trans htri (add_le_add hch hmain_le)
      calc ‖∑ r ∈ R_d, _‖
          ≤ ∑ r ∈ R_d, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ R_d, (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω) := Finset.sum_le_sum hper_r
        _ = (R_d.card : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω) := by
            gcongr
            have : R_d.card ≤ d := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
            exact_mod_cast le_trans this hdK
    have hcard_leK : (((Finset.Icc 1 M_max).filter (fun d => d ≤ K)).card : ℝ) ≤ (K : ℝ) := by
      have hsub : (Finset.Icc 1 M_max).filter (fun d => d ≤ K) ⊆ Finset.Icc 1 K := by
        intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; exact ⟨hd.1.1, hd.2⟩
      exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
    calc ‖∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K), _‖
        ≤ ∑ d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K), ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ (Finset.Icc 1 M_max).filter (fun d => d ≤ K),
            (K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω)) := Finset.sum_le_sum hper_d
      _ = (((Finset.Icc 1 M_max).filter (fun d => d ≤ K)).card : ℝ) *
            ((K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((K : ℝ) * ((K : ℝ) * (10 + (ε / (4 * (K : ℝ) ^ 3)) * Real.log ω))) := by gcongr
      _ = 10 * (K : ℝ) ^ 3 + (ε / 4) * Real.log ω := by
          have hK0 : (K : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (ε / 4) * Real.log ω + (ε / 4) * Real.log ω := by
          have h1 : 40 * (K : ℝ) ^ 3 / ε ≤ Real.log ω := le_trans (le_max_right _ _) hlogω_ge
          have h2 : 40 * (K : ℝ) ^ 3 ≤ Real.log ω * ε := (div_le_iff₀ hε).mp h1
          linarith only [h2]
      _ = (ε / 2) * Real.log ω := by ring
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (ε / 2) * Real.log ω + (ε / 2) * Real.log ω := add_le_add hsmall_bd htail_bd
    _ = ε * Real.log ω := by ring

-- Elementary inequality: log x <= sqrt x for x >= exp 16
theorem log_le_sqrt_of_exp16 {x : ℝ} (hx : Real.exp 16 ≤ x) : Real.log x ≤ Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  set u := Real.sqrt (Real.sqrt x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hu2 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu4 : u ^ 4 = x := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hu2]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_x : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlog_ge : 16 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at this
  have hlogu_ge4 : 4 ≤ Real.log u := by linarith only [hlog_x, hlog_ge]
  have hu_ge4 : 4 ≤ u := by
    have h1 := Real.exp_le_exp.mpr hlogu_ge4
    rw [Real.exp_log hu_pos] at h1
    linarith only [h1, Real.add_one_le_exp (4 : ℝ)]
  have hlogu_le : Real.log u ≤ u := by linarith only [Real.log_le_sub_one_of_pos hu_pos]
  rw [hlog_x, ← hu2]
  nlinarith only [hu_ge4, hlogu_le, hu_pos]

-- Step 1+2 of claim_19: claim_6 -> ElliottStmt (unit & completely multiplicative g1, g2)
theorem claim_6_to_unit_cm
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (H6 : claim_6) :
    ElliottStmt (fun g₁ g₂ =>
      (∀ n : ℕ, 1 ≤ n → ‖g₁ n‖ = 1 ∧ ‖g₂ n‖ = 1) ∧
      IsCompletelyMultiplicative g₁ ∧ IsCompletelyMultiplicative g₂) := by
  intro a₁ a₂ ha₁ ha₂ b₁ b₂ hdet ε hε
  set a : ℕ := a₁ * a₂
  set b : ℤ := (a₂ : ℤ) * b₁
  set h : ℤ := (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁
  have ha1 : 1 ≤ a := by simp only [a]; nlinarith
  obtain ⟨A₁, hA₁1, hH6⟩ := H6 a ha1 b h hdet (ε / 2) (by positivity)
  set B_log : ℝ := max 16 (max (64 / ε ^ 2) ((b₁.natAbs : ℝ) + (b₂.natAbs : ℝ) + 10))
  set A₀ : ℝ := max (A₁ ^ 2) (Real.exp B_log)
  have hA₀1 : 1 ≤ A₀ := le_trans (by nlinarith only [hA₁1]) (le_max_left _ _)
  refine ⟨A₀, hA₀1, ?_⟩
  intro A hA x ω hAω hωx g₁ g₂ _ _ _ ⟨hunit, hcm1, hcm2⟩ hNP
  have hA_sq : A₁ ^ 2 ≤ A := le_trans (le_max_left _ _) hA
  have hA_exp : Real.exp B_log ≤ A := le_trans (le_max_right _ _) hA
  have hB16 : 16 ≤ B_log := le_max_left _ _
  have hBε : 64 / ε ^ 2 ≤ B_log := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBb : (b₁.natAbs : ℝ) + (b₂.natAbs : ℝ) + 10 ≤ B_log := le_trans (le_max_right _ _) (le_max_right _ _)
  have hω_exp : Real.exp B_log ≤ ω := le_trans hA_exp hAω
  have hx_exp : Real.exp B_log ≤ x := le_trans hω_exp hωx
  have hω_pos : 0 < ω := lt_of_lt_of_le (Real.exp_pos B_log) hω_exp
  have hx_pos : 0 < x := lt_of_lt_of_le hω_pos hωx
  have hlogω_geB : B_log ≤ Real.log ω := by
    have := Real.log_le_log (Real.exp_pos B_log) hω_exp; rwa [Real.log_exp] at this
  have hlogx_geB : B_log ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos B_log) hx_exp; rwa [Real.log_exp] at this
  have hlogx_ge16 : 16 ≤ Real.log x := le_trans hB16 hlogx_geB
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge16]
  have hlogω_pos : 0 < Real.log ω := by linarith only [hB16, hlogω_geB]
  have hxlog_le_x : x / Real.log x ≤ x := div_le_self hx_pos.le (by linarith only [hlogx_ge16])
  -- Helper: on any logInterval x ω' with ω' <= x / log x and A' >= A₁, the sum has norm <= (ε / 2) * log ω'!
  have hsub_bd : ∀ A' ω' : ℝ, A₁ ≤ A' → A' ≤ ω' → ω' ≤ x / Real.log x → NonPretentiousAt g₁ x A' →
      ‖∑ n ∈ logInterval x ω',
        (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
      (ε / 2) * Real.log ω' := by
    intro A' ω' hA'1 hA'ω' hω'log hNP'
    have hω'_pos : 0 < ω' := by linarith only [hA₁1, hA'1, hA'ω']
    have hscale : ‖g₁ a₂ * g₂ a₁‖ = 1 := by
      rw [norm_mul, (hunit a₂ ha₂).1, (hunit a₁ ha₁).2, mul_one]
    have hmul_eq : (g₁ a₂ * g₂ a₁) * ∑ n ∈ logInterval x ω',
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
        ∑ n ∈ logInterval x ω',
          (g₁ (Int.toNat ((a : ℤ) * (n : ℤ) + b)) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + b + h))) / (n : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn_lo : x / ω' < (n : ℝ) := (Finset.mem_filter.mp hn).2.1
      have hxω'_ge : Real.log x ≤ x / ω' := by
        rw [le_div_iff₀ hω'_pos]
        have := (le_div_iff₀ hlogx_pos).mp hω'log
        linarith only [this]
      have hn_big : (b₁.natAbs : ℝ) + (b₂.natAbs : ℝ) + 10 < (n : ℝ) := by
        linarith only [hn_lo, hxω'_ge, hlogx_geB, hBb]
      have hn_bigN : b₁.natAbs + b₂.natAbs + 10 ≤ n := by
        have : ((b₁.natAbs + b₂.natAbs + 10 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith only [hn_big]
        exact_mod_cast this.le
      have hb1_lo : -(b₁.natAbs : ℤ) ≤ b₁ := by
        have := Int.le_natAbs (a := -b₁); rw [Int.natAbs_neg] at this; omega
      have hb2_lo : -(b₂.natAbs : ℤ) ≤ b₂ := by
        have := Int.le_natAbs (a := -b₂); rw [Int.natAbs_neg] at this; omega
      have hn_bigZ : (b₁.natAbs : ℤ) + (b₂.natAbs : ℤ) + 10 ≤ (n : ℤ) := by
        exact_mod_cast hn_bigN
      have hpos1 : (1 : ℤ) ≤ (a₁ : ℤ) * (n : ℤ) + b₁ := by
        have : (1 : ℤ) ≤ (a₁ : ℤ) := by exact_mod_cast ha₁
        nlinarith only [this, hb1_lo, hn_bigZ]
      have hpos2 : (1 : ℤ) ≤ (a₂ : ℤ) * (n : ℤ) + b₂ := by
        have : (1 : ℤ) ≤ (a₂ : ℤ) := by exact_mod_cast ha₂
        nlinarith only [this, hb2_lo, hn_bigZ]
      have harg1 : a₂ * ((a₁ : ℤ) * (n : ℤ) + b₁).toNat = ((a : ℤ) * (n : ℤ) + b).toNat := by
        have hZ : ((a₂ * ((a₁ : ℤ) * (n : ℤ) + b₁).toNat : ℕ) : ℤ) =
            ((((a : ℤ) * (n : ℤ) + b).toNat : ℕ) : ℤ) := by
          have ha2_pos : (1 : ℤ) ≤ (a₂ : ℤ) := by exact_mod_cast ha₂
          have hprod_pos : (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + b := by
            have : (a : ℤ) * (n : ℤ) + b = (a₂ : ℤ) * ((a₁ : ℤ) * (n : ℤ) + b₁) := by simp only [a, b]; push_cast; ring
            rw [this]; nlinarith only [ha2_pos, hpos1]
          rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          simp only [a, b]; push_cast; ring
        exact_mod_cast hZ
      have harg2 : a₁ * ((a₂ : ℤ) * (n : ℤ) + b₂).toNat = ((a : ℤ) * (n : ℤ) + b + h).toNat := by
        have hZ : ((a₁ * ((a₂ : ℤ) * (n : ℤ) + b₂).toNat : ℕ) : ℤ) =
            ((((a : ℤ) * (n : ℤ) + b + h).toNat : ℕ) : ℤ) := by
          have ha1_pos : (1 : ℤ) ≤ (a₁ : ℤ) := by exact_mod_cast ha₁
          have hprod_pos : (1 : ℤ) ≤ (a : ℤ) * (n : ℤ) + b + h := by
            have : (a : ℤ) * (n : ℤ) + b + h = (a₁ : ℤ) * ((a₂ : ℤ) * (n : ℤ) + b₂) := by simp only [a, b, h]; push_cast; ring
            rw [this]; nlinarith only [ha1_pos, hpos2]
          rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          simp only [a, b, h]; push_cast; ring
        exact_mod_cast hZ
      simp only [evalPos, if_pos hpos1, if_pos hpos2]
      rw [← harg1, ← harg2, hcm1.2 a₂ _ ha₂ (by omega), hcm2.2 a₁ _ ha₁ (by omega)]
      ring
    have hnorm_eq : ‖∑ n ∈ logInterval x ω',
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ =
        ‖∑ n ∈ logInterval x ω',
          (g₁ (Int.toNat ((a : ℤ) * (n : ℤ) + b)) * g₂ (Int.toNat ((a : ℤ) * (n : ℤ) + b + h))) / (n : ℂ)‖ := by
      rw [← hmul_eq, norm_mul, hscale, one_mul]
    rw [hnorm_eq]
    exact hH6 A' hA'1 x ω' hA'ω' hω'log hxlog_le_x g₁ g₂ hcm1 hcm2 hunit hNP'
  by_cases hω_le : ω ≤ x / Real.log x
  · have hA1A : A₁ ≤ A := by nlinarith only [hA_sq, hA₁1]
    exact le_trans (hsub_bd A ω hA1A hAω hω_le hNP) (by nlinarith only [hε, hlogω_pos])
  · push Not at hω_le
    set ω' : ℝ := x / Real.log x
    set A' : ℝ := Real.sqrt A
    have hA_pos : 0 < A := lt_of_lt_of_le (Real.exp_pos B_log) hA_exp
    have hA1_le_A' : A₁ ≤ A' := by
      rw [Real.le_sqrt (by linarith only [hA₁1]) hA_pos.le]; exact hA_sq
    have hA'_le_A : A' ≤ A := by
      have hA1 : 1 ≤ A := by nlinarith only [hA_sq, hA₁1]
      have hsq := Real.mul_self_sqrt hA_pos.le
      nlinarith only [hsq, hA1, Real.sqrt_nonneg A]
    have hlogx_le_sqx : Real.log x ≤ Real.sqrt x :=
      log_le_sqrt_of_exp16 (le_trans (Real.exp_le_exp.mpr hB16) hx_exp)
    have hsqx_le_ω' : Real.sqrt x ≤ ω' := by
      dsimp only [ω']
      rw [le_div_iff₀ hlogx_pos]
      calc Real.sqrt x * Real.log x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_left hlogx_le_sqx (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx_pos.le
    have hA'_le_ω' : A' ≤ ω' :=
      le_trans (Real.sqrt_le_sqrt (le_trans hAω hωx)) hsqx_le_ω'
    have hNP' : NonPretentiousAt g₁ x A' := by
      intro q hq1 hqA' χ t ht
      have h1 := hNP q hq1 (le_trans hqA' hA'_le_A) χ t (le_trans ht (mul_le_mul_of_nonneg_right hA'_le_A hx_pos.le))
      linarith only [h1, hA'_le_A]
    have hsub_I : logInterval x ω' ⊆ logInterval x ω := by
      intro n hn
      simp only [logInterval, Finset.mem_filter] at hn ⊢
      have hdiv_le : x / ω ≤ x / ω' :=
        div_le_div_of_nonneg_left hx_pos.le (by positivity) hω_le.le
      exact ⟨hn.1, lt_of_le_of_lt hdiv_le hn.2.1, hn.2.2⟩
    have hsplit : ∑ n ∈ logInterval x ω,
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ) =
        (∑ n ∈ logInterval x ω \ logInterval x ω',
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)) +
        (∑ n ∈ logInterval x ω',
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)) :=
      (Finset.sum_sdiff hsub_I).symm
    rw [hsplit]
    have hmain : ‖∑ n ∈ logInterval x ω',
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
        (ε / 2) * Real.log ω := by
      have h1 := hsub_bd A' ω' hA1_le_A' hA'_le_ω' le_rfl hNP'
      have hlog_le : Real.log ω' ≤ Real.log ω := Real.log_le_log (by positivity) hω_le.le
      exact le_trans h1 (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hsmall : ‖∑ n ∈ logInterval x ω \ logInterval x ω',
          (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖ ≤
        (ε / 2) * Real.log ω := by
      have hsub_small : logInterval x ω \ logInterval x ω' ⊆ Finset.Icc 1 ⌊Real.log x⌋₊ := by
        intro n hn
        have hn1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1
        have hnot := (Finset.mem_sdiff.mp hn).2
        have hn_le_logx : (n : ℝ) ≤ Real.log x := by
          by_contra hgt; push Not at hgt
          have hrew : x / ω' = Real.log x := by dsimp only [ω']; field_simp
          apply hnot
          exact Finset.mem_filter.mpr ⟨hn1.1, by rw [hrew]; exact hgt, hn1.2.2⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn1.1).1, Nat.le_floor hn_le_logx⟩
      have hfl1 : 1 ≤ ⌊Real.log x⌋₊ := Nat.le_floor (by push_cast; linarith only [hlogx_ge16])
      have hharm := harmonic_upper (a := 1) (b := ⌊Real.log x⌋₊) le_rfl hfl1
      simp only [Nat.cast_one, div_one] at hharm
      have hlog_fl : Real.log (⌊Real.log x⌋₊ : ℝ) ≤ Real.log (Real.log x) :=
        Real.log_le_log (by exact_mod_cast (show 0 < ⌊Real.log x⌋₊ by omega)) (Nat.floor_le hlogx_pos.le)
      have hlogω_half : Real.log x / 2 ≤ Real.log ω := by
        have h1 : Real.log (Real.sqrt x) ≤ Real.log ω :=
          Real.log_le_log (Real.sqrt_pos.mpr hx_pos) (le_trans hsqx_le_ω' hω_le.le)
        rw [Real.log_sqrt hx_pos.le] at h1; exact h1
      have hloglog_le : 1 + Real.log (Real.log x) ≤ (ε / 4) * Real.log x := by
        have h1 : Real.log (Real.log x) = Real.log ((ε / 8) * Real.log x) + Real.log (8 / ε) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp
        have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (ε / 8) * Real.log x by positivity)
        have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / ε by positivity)
        have h4 : 8 / ε ≤ (ε / 8) * Real.log x := by
          have hL : 64 / ε ^ 2 ≤ Real.log x := le_trans hBε hlogx_geB
          have hL' : 64 ≤ Real.log x * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hL
          rw [div_le_iff₀ hε]
          nlinarith only [hL']
        linarith only [h1, h2, h3, h4]
      calc ‖∑ n ∈ logInterval x ω \ logInterval x ω',
              (evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁) * evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℂ)‖
          ≤ ∑ n ∈ logInterval x ω \ logInterval x ω', (1 : ℝ) / (n : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
            rw [norm_div, norm_mul, Complex.norm_natCast]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
            have h1 : ‖evalPos g₁ ((a₁ : ℤ) * (n : ℤ) + b₁)‖ ≤ 1 := by
              unfold evalPos; split_ifs with hp; exact le_of_eq (hunit _ (by omega)).1; simp
            have h2 : ‖evalPos g₂ ((a₂ : ℤ) * (n : ℤ) + b₂)‖ ≤ 1 := by
              unfold evalPos; split_ifs with hp; exact le_of_eq (hunit _ (by omega)).2; simp
            exact mul_le_one₀ h1 (norm_nonneg _) h2
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.log x⌋₊, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_small (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log (Real.log x) := by linarith only [hharm, hlog_fl]
        _ ≤ (ε / 4) * Real.log x := hloglog_le
        _ ≤ (ε / 2) * Real.log ω := by nlinarith only [hlogω_half, hε]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (ε / 2) * Real.log ω + (ε / 2) * Real.log ω := add_le_add hsmall hmain
      _ = ε * Real.log ω := by ring

theorem prove_claim_19_helper
    (harmonic_upper : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)))
    (hprop22 : claim_10) :
    claim_19 := by
  intro H6
  exact hprop22 (conv_reduce_second harmonic_upper (claim_6_to_unit_cm harmonic_upper H6))

-- ============================================================================
-- Final Attached Proof Theorems (prove_claim_7..10, prove_claim_17..21)
-- ============================================================================

theorem prove_claim_7 : claim_7 :=
  prove_claim_7_helper x_omega_props logWeight_ge_half_log affine_invariance_expect
    primesInterval_card_le sum_inv_primesInterval_le dyadic_prime_recip_lower

theorem prove_claim_8 : claim_8 := lemma37_proof

theorem prove_claim_9 : claim_9 :=
  prove_claim_9_helper harmonic_upper mertens_second

theorem prove_claim_10 : claim_10 :=
  prove_claim_10_helper harmonic_upper prove_claim_9 reduce_unit_g2

theorem prove_claim_17 : claim_17 := prove_claim_17_helper

theorem prove_claim_18 : claim_18 := prove_claim_18_helper

theorem prove_claim_19 : claim_19 :=
  prove_claim_19_helper harmonic_upper prove_claim_10

theorem prove_claim_20 : claim_20 :=
  prove_claim_20_helper harmonic_lower harmonic_upper x_omega_props logInterval_eq_Icc

theorem prove_claim_21 : claim_21 := eq315_proof

end Audit.A3478
