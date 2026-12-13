import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Audit.A2826

open Classical

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

def posPart (t : ℝ) : ℝ := max 0 t

def subdiff {d : ℕ} (X : Set (Euc d)) (g : Euc d → ℝ) (x : Euc d) : Set (Euc d) :=
  { ζ | x ∈ X ∧ ∀ y ∈ X, g x + inner ℝ ζ (y - x) ≤ g y }

def normalCone {d : ℕ} (X : Set (Euc d)) (x : Euc d) : Set (Euc d) :=
  { ζ | x ∈ X ∧ ∀ y ∈ X, inner ℝ ζ (y - x) ≤ 0 }

def IsLSmooth {d : ℕ} (h : Euc d → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ h ∧
    ∀ x y : Euc d, h x ≤ h y + inner ℝ (gradient h y) (x - y) + (L / 2) * ‖y - x‖ ^ 2

def IsWeaklyConvex {d : ℕ} (h : Euc d → ℝ) (ρ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x : Euc d => h x + (ρ / 2) * ‖x‖ ^ 2)

noncomputable def phiSub {d m n : ℕ}
    (f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (γ β : ℝ) (xbar x : Euc d) : ℝ :=
  f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2 +
    (β / 2) * ((∑ j : Fin n, (c j x) ^ 2) + (∑ i : Fin m, (posPart (f i x)) ^ 2))

noncomputable def statVal {d m n : ℕ}
    (f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (X : Set (Euc d)) (g : Euc d → ℝ) (β : ℝ) (x : Euc d) : ℝ :=
  Metric.infDist
    (gradient f₀ x +
      (∑ i : Fin m, (β * posPart (f i x)) • gradient (f i) x) +
      (∑ j : Fin n, (β * c j x) • gradient (c j) x))
    (Neg.neg '' subdiff X g x)

noncomputable def feasVal {d m n : ℕ}
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ) (x : Euc d) : ℝ :=
  Real.sqrt ((∑ j : Fin n, (c j x) ^ 2) + (∑ i : Fin m, (posPart (f i x)) ^ 2))

noncomputable def compVal {d m : ℕ}
    (f : Fin m → Euc d → ℝ) (β : ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin m, |(β * posPart (f i x)) * f i x|

noncomputable def affineC {d n : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Euc n) (j : Fin n) (x : Euc d) : ℝ :=
  A.mulVec x.ofLp j - b.ofLp j

private lemma mul_transpose_isHermitian {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    (A * A.transpose).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

noncomputable def lambdaMinAAT {n d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩ : Fin n)⟩)
    (mul_transpose_isHermitian A).eigenvalues

noncomputable def lambdaMaxAAT {n d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩ : Fin n)⟩)
    (mul_transpose_isHermitian A).eigenvalues

def claim_1 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (B_f0 G : ℝ) (γ β epsHat : ℕ → ℝ) (xbar : ℕ → Euc d),
    IsCompact X →
    Differentiable ℝ f₀ →
    (∀ i, Differentiable ℝ (f i)) →
    (∀ j, Differentiable ℝ (c j)) →
    (∀ x ∈ X, |f₀ x| ≤ B_f0) →
    (∀ x ∈ X, |g x| ≤ G) →
    (∀ k, 0 < γ k) →
    (∀ k, 0 < β k) →
    (∀ k, 0 ≤ epsHat k) →
    (∀ k, xbar k ∈ X) →
    (∀ k, ConvexOn ℝ Set.univ (phiSub f₀ f c (γ k) (β k) (xbar k))) →
    (∀ k, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1)) + ξ‖ ≤ epsHat k) →
    (∀ k, ∀ x ∈ X,
      phiSub f₀ f c (γ k) (β k) (xbar k) (xbar (k + 1)) + g (xbar (k + 1)) -
        phiSub f₀ f c (γ k) (β k) (xbar k) x - g x ≤ epsHat k * Metric.diam X) ∧
    (∀ K : ℕ, 1 ≤ K →
      (∑ k ∈ Finset.range K, (γ k / 2) * ‖xbar (k + 1) - xbar k‖ ^ 2) +
        (β (K - 1) / 2) *
          ((∑ j : Fin n, (c j (xbar K)) ^ 2) + (∑ i : Fin m, (posPart (f i (xbar K))) ^ 2)) ≤
      2 * B_f0 + 2 * G +
        (β 0 / 2) *
          ((∑ j : Fin n, (c j (xbar 0)) ^ 2) + (∑ i : Fin m, (posPart (f i (xbar 0))) ^ 2)) +
        (1 / 2) * (∑ k ∈ Finset.Ico 1 K, (β k - β (k - 1)) *
          ((∑ j : Fin n, (c j (xbar k)) ^ 2) + (∑ i : Fin m, (posPart (f i (xbar k))) ^ 2))) +
        (∑ k ∈ Finset.range K, epsHat k) * Metric.diam X)

def claim_2 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (γ β epsHat : ℕ → ℝ) (xbar : ℕ → Euc d),
    Differentiable ℝ f₀ →
    (∀ i, Differentiable ℝ (f i)) →
    (∀ j, Differentiable ℝ (c j)) →
    (∀ k, 0 < γ k) →
    (∀ k, 0 < β k) →
    (∀ k, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1)) + ξ‖ ≤ epsHat k) →
    ∀ K : ℕ, 1 ≤ K →
      (1 / (K : ℝ)) * (∑ k ∈ Finset.range K, statVal f₀ f c X g (β k) (xbar (k + 1))) ≤
      (1 / (K : ℝ)) * (∑ k ∈ Finset.range K, epsHat k) +
      (1 / (K : ℝ)) * (∑ k ∈ Finset.range K, γ k * ‖xbar (k + 1) - xbar k‖)

def claim_3 : Prop :=
  ∀ (d m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (X : Set (Euc d)) (g f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Euc n)
    (B_f0 M : ℝ) (B_f : Fin m → ℝ) (x_feas : Euc d)
    (γ_k : ℝ) (xbar xhat ζhat : Euc d) (yhat : Euc n) (lamhat : Euc m),
    IsCompact X →
    Convex ℝ X →
    (∀ y : Fin n → ℝ, A.transpose.mulVec y = 0 → y = 0) →
    Differentiable ℝ f₀ →
    (∀ i, Differentiable ℝ (f i)) →
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ x ∈ X, max |f₀ x| ‖gradient f₀ x‖ ≤ B_f0) →
    (∀ i, ∀ x ∈ X, max |f i x| ‖gradient (f i) x‖ ≤ B_f i) →
    0 ≤ M →
    (∀ x ∈ X, ∀ ζ ∈ subdiff X g x,
      ∃ ζ₁ ∈ normalCone X x, ∃ ζ₂ : Euc d, ‖ζ₂‖ ≤ M ∧ ζ = ζ₁ + ζ₂) →
    x_feas ∈ interior X →
    WithLp.toLp 2 (A.mulVec x_feas.ofLp) = b →
    (∀ i, f i x_feas < 0) →
    0 < γ_k →
    xbar ∈ X →
    xhat ∈ X →
    ζhat ∈ subdiff X g xhat →
    gradient f₀ xhat + ζhat + γ_k • (xhat - xbar) +
      WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp) +
      (∑ i : Fin m, (lamhat.ofLp i) • gradient (f i) xhat) = 0 →
    (∀ i, 0 ≤ lamhat.ofLp i) →
    WithLp.toLp 2 (A.mulVec xhat.ofLp) = b →
    (∀ i, f i xhat ≤ 0) →
    (∀ i, lamhat.ofLp i * f i xhat = 0) →
    let D := Metric.diam X
    let Q_k := D * (B_f0 + γ_k * D + M)
    let minF := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) (fun i => |f i x_feas|)
    let maxB := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) B_f
    let lmin := lambdaMinAAT hn A
    let lmax := lambdaMaxAAT hn A
    let r := Metric.infDist x_feas (frontier X)
    ‖lamhat‖ ≤ Q_k / minF ∧
    ‖yhat‖ ≤ (Q_k * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF)

def claim_4 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Euc n)
    (ρ₀ γ_k β_k epsHat_k : ℝ) (xbar xbar_next xhat ζhat : Euc d) (yhat : Euc n) (lamhat : Euc m),
    IsCompact X →
    Differentiable ℝ f₀ →
    (∀ i, Differentiable ℝ (f i)) →
    0 ≤ ρ₀ →
    IsWeaklyConvex f₀ ρ₀ →
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    ρ₀ < γ_k →
    0 < β_k →
    0 ≤ epsHat_k →
    xbar ∈ X →
    xbar_next ∈ X →
    xhat ∈ X →
    (∃ ξ ∈ subdiff X g xbar_next,
      ‖gradient (phiSub f₀ f (affineC A b) γ_k β_k xbar) xbar_next + ξ‖ ≤ epsHat_k) →
    ζhat ∈ subdiff X g xhat →
    gradient f₀ xhat + ζhat + γ_k • (xhat - xbar) +
      WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp) +
      (∑ i : Fin m, (lamhat.ofLp i) • gradient (f i) xhat) = 0 →
    (∀ i, 0 ≤ lamhat.ofLp i) →
    WithLp.toLp 2 (A.mulVec xhat.ofLp) = b →
    (∀ i, f i xhat ≤ 0) →
    (∀ i, lamhat.ofLp i * f i xhat = 0) →
    ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 +
      (∑ i : Fin m, (posPart (f i xbar_next)) ^ 2) ≤
      4 * epsHat_k * Metric.diam X / β_k +
      4 * ‖yhat‖ ^ 2 / β_k ^ 2 +
      4 * ‖lamhat‖ ^ 2 / β_k ^ 2

def claim_5 : Prop :=
  ∀ (d m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (X : Set (Euc d)) (g f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Euc n)
    (L_f0 : ℝ) (L_f : Fin m → ℝ) (B_f0 G M ρ₀ : ℝ) (B_f : Fin m → ℝ)
    (x_feas : Euc d) (γ β : ℝ) (xbar : ℕ → Euc d) (R : ℕ → ℕ),
    IsCompact X →
    Convex ℝ X →
    ConvexOn ℝ X g →
    LowerSemicontinuousOn g X →
    (∀ y : Fin n → ℝ, A.transpose.mulVec y = 0 → y = 0) →
    0 ≤ L_f0 → IsLSmooth f₀ L_f0 →
    (∀ i, 0 ≤ L_f i ∧ IsLSmooth (f i) (L_f i)) →
    0 ≤ ρ₀ → IsWeaklyConvex f₀ ρ₀ →
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ x ∈ X, max |f₀ x| ‖gradient f₀ x‖ ≤ B_f0) →
    (∀ i, ∀ x ∈ X, max |f i x| ‖gradient (f i) x‖ ≤ B_f i) →
    (∀ x ∈ X, |g x| ≤ G) →
    0 ≤ M →
    (∀ x ∈ X, (subdiff X g x).Nonempty) →
    (∀ x ∈ X, ∀ ζ ∈ subdiff X g x,
      ∃ ζ₁ ∈ normalCone X x, ∃ ζ₂ : Euc d, ‖ζ₂‖ ≤ M ∧ ζ = ζ₁ + ζ₂) →
    x_feas ∈ interior X →
    WithLp.toLp 2 (A.mulVec x_feas.ofLp) = b →
    (∀ i, f i x_feas < 0) →
    ρ₀ < γ →
    0 < β →
    (∀ k, xbar k ∈ X) →
    (∀ k, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f (affineC A b) γ (β * Real.sqrt ((k : ℝ) + 1)) (xbar k)) (xbar (k + 1)) + ξ‖ ≤
        1 / ((β * Real.sqrt ((k : ℝ) + 1)) * ((k : ℝ) + 1))) →
    (∀ K : ℕ, 1 ≤ K →
      1 ≤ R K ∧ R K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (R K : ℝ)) (xbar (R K)))
          (max (feasVal f (affineC A b) (xbar (R K)))
               (compVal f (β * Real.sqrt (R K : ℝ)) (xbar (R K)))) ≤
        max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (l : ℝ)) (xbar l))
          (max (feasVal f (affineC A b) (xbar l))
               (compVal f (β * Real.sqrt (l : ℝ)) (xbar l)))) →
    let D := Metric.diam X
    let Q := D * (B_f0 + γ * D + M)
    let minF := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) (fun i => |f i x_feas|)
    let maxB := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) B_f
    let lmin := lambdaMinAAT hn A
    let lmax := lambdaMaxAAT hn A
    let r := Metric.infDist x_feas (frontier X)
    let M_lam := Q / minF
    let M_y := (Q * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF)
    let C₁ := 2 * B_f0 + 2 * G +
      (β / 2) * ‖WithLp.toLp 2 (A.mulVec (xbar 0).ofLp) - b‖ ^ 2 +
      (β / 2) * (∑ i : Fin m, (posPart (f i (xbar 0))) ^ 2) +
      (3 / β) * (2 * D + M_y ^ 2 + M_lam ^ 2)
    ∀ K : ℕ, 1 ≤ K →
      max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (R K : ℝ)) (xbar (R K)))
        (max (feasVal f (affineC A b) (xbar (R K)))
             (compVal f (β * Real.sqrt (R K : ℝ)) (xbar (R K)))) ≤
      3 / (β * (K : ℝ)) +
      Real.sqrt (2 * γ * C₁ / (K : ℝ)) +
      4 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K : ℝ)) +
      8 * (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K : ℝ))

def claim_6 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (L_f0 : ℝ) (L_f : Fin m → ℝ) (L_c : Fin n → ℝ)
    (B_f0 G M : ℝ) (B_f : Fin m → ℝ) (B_c : Fin n → ℝ)
    (ρ₀ : ℝ) (ρ : Fin m → ℝ) (σ : Fin n → ℝ) (β : ℝ),
    X.Nonempty →
    IsCompact X →
    Convex ℝ X →
    ConvexOn ℝ X g →
    LowerSemicontinuousOn g X →
    ContDiff ℝ 1 f₀ →
    (∀ i, ContDiff ℝ 1 (f i)) →
    (∀ j, ContDiff ℝ 1 (c j)) →
    0 ≤ L_f0 → IsLSmooth f₀ L_f0 →
    (∀ i, 0 ≤ L_f i ∧ IsLSmooth (f i) (L_f i)) →
    (∀ j, 0 ≤ L_c j ∧ IsLSmooth (c j) (L_c j)) →
    (∀ x ∈ X, max |f₀ x| ‖gradient f₀ x‖ ≤ B_f0) →
    (∀ i, ∀ x ∈ X, max |f i x| ‖gradient (f i) x‖ ≤ B_f i) →
    (∀ j, ∀ x ∈ X, max |c j x| ‖gradient (c j) x‖ ≤ B_c j) →
    (∀ x ∈ X, |g x| ≤ G) →
    0 ≤ M →
    (∀ x ∈ X, (subdiff X g x).Nonempty) →
    (∀ x ∈ X, ∀ ζ ∈ subdiff X g x,
      ∃ ζ₁ ∈ normalCone X x, ∃ ζ₂ : Euc d, ‖ζ₂‖ ≤ M ∧ ζ = ζ₁ + ζ₂) →
    0 ≤ ρ₀ → IsWeaklyConvex f₀ ρ₀ →
    (∀ i, 0 ≤ ρ i ∧ IsWeaklyConvex (f i) (ρ i)) →
    (∀ j, 0 ≤ σ j ∧ IsWeaklyConvex (c j) (σ j)) →
    0 < β →
    (∀ i : Fin m,
      IsWeaklyConvex (fun x => (β / 2) * (posPart (f i x)) ^ 2) (β * ρ i * B_f i)) ∧
    (∀ j : Fin n,
      IsWeaklyConvex (fun x => (β / 2) * (c j x) ^ 2) (β * σ j * B_c j))

private lemma hasDerivAt_sq_posPart (t : ℝ) :
    HasDerivAt (fun s : ℝ => (posPart s) ^ 2 / 2) (posPart t) t := by
  by_cases ht : 0 < t
  · have hEq : (fun s : ℝ => (posPart s) ^ 2 / 2) =ᶠ[nhds t] (fun s => s ^ 2 / 2) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [posPart, max_eq_right hs.le]
    have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h1 := (hasDerivAt_pow 2 t).div_const 2
      simpa [mul_div_cancel_left₀] using h1
    have hpos : posPart t = t := max_eq_right ht.le
    rw [hpos]
    exact hd.congr_of_eventuallyEq hEq
  · push_neg at ht
    by_cases ht0 : t < 0
    · have hEq : (fun s : ℝ => (posPart s) ^ 2 / 2) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds ht0] with s hs
        simp [posPart, max_eq_left hs.le]
      have hpos : posPart t = 0 := max_eq_left ht0.le
      rw [hpos]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
    · have ht_eq : t = 0 := le_antisymm ht (not_lt.mp ht0)
      subst ht_eq
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hpos0 : posPart 0 = 0 := by simp [posPart]
      rw [hpos0]
      simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, smul_eq_mul,
        mul_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < 2 * c by linarith)] with s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hle : (posPart s) ^ 2 / 2 ≤ s ^ 2 / 2 := by
        have hp : 0 ≤ posPart s := le_max_left 0 s
        have hpa : posPart s ≤ |s| := by
          simp only [posPart]
          exact max_le (abs_nonneg s) (le_abs_self s)
        have hsq : (posPart s) ^ 2 ≤ |s| ^ 2 := by nlinarith
        rw [sq_abs] at hsq
        linarith
      have hnn : 0 ≤ (posPart s) ^ 2 / 2 := by positivity
      rw [abs_of_nonneg hnn]
      have habs : |s| < 2 * c := by simpa [Real.norm_eq_abs] using hs
      have hsq' : s ^ 2 = |s| * |s| := by rw [← sq, sq_abs]
      nlinarith [abs_nonneg s]

private lemma hasGradientAt_norm_sq_sub {d : ℕ} (xbar x : Euc d) :
    HasGradientAt (fun y : Euc d => (1 / 2 : ℝ) * ‖y - xbar‖ ^ 2) (x - xbar) x := by
  have h1 : HasFDerivAt (fun y : Euc d => y - xbar) (ContinuousLinearMap.id ℝ (Euc d)) x :=
    (hasFDerivAt_id x).sub_const xbar
  have h2 := h1.norm_sq
  have h3 := h2.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h3 using 1
  ext v
  simp [innerSL_apply_apply]

private lemma hasGradientAt_phiSub {d m n : ℕ}
    (f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (γ β : ℝ) (xbar x : Euc d)
    (hf₀ : DifferentiableAt ℝ f₀ x)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x)
    (hc : ∀ j, DifferentiableAt ℝ (c j) x) :
    HasGradientAt (phiSub f₀ f c γ β xbar)
      (gradient f₀ x + γ • (x - xbar) +
        (∑ j : Fin n, (β * c j x) • gradient (c j) x) +
        (∑ i : Fin m, (β * posPart (f i x)) • gradient (f i) x)) x := by
  have h_f0 : HasFDerivAt f₀ (InnerProductSpace.toDual ℝ (Euc d) (gradient f₀ x)) x :=
    hf₀.hasGradientAt.hasFDerivAt
  have h_prox : HasFDerivAt (fun y : Euc d => (γ / 2) * ‖y - xbar‖ ^ 2)
      (InnerProductSpace.toDual ℝ (Euc d) (γ • (x - xbar))) x := by
    have h := (hasGradientAt_norm_sq_sub xbar x).hasFDerivAt.const_mul γ
    have hfun : (fun y : Euc d => γ * ((1 / 2 : ℝ) * ‖y - xbar‖ ^ 2)) =
        (fun y : Euc d => (γ / 2) * ‖y - xbar‖ ^ 2) := by
      ext y; ring
    rw [hfun] at h
    convert h using 1
    ext v
    simp
  have h_c : ∀ j : Fin n,
      HasFDerivAt (fun y : Euc d => (β / 2) * (c j y) ^ 2)
        (InnerProductSpace.toDual ℝ (Euc d) ((β * c j x) • gradient (c j) x)) x := by
    intro j
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (c j x) (c j x) := by
      have h1 := (hasDerivAt_pow 2 (c j x)).div_const 2
      simpa [mul_div_cancel_left₀] using h1
    have hcomp := (hsq.comp_hasFDerivAt x (hc j).hasGradientAt.hasFDerivAt).const_mul β
    have hfun : (fun y : Euc d => β * ((fun t : ℝ => t ^ 2 / 2) ∘ c j) y) =
        (fun y : Euc d => (β / 2) * (c j y) ^ 2) := by
      ext y; simp; ring
    rw [hfun] at hcomp
    convert hcomp using 1
    ext v
    simp [inner_smul_left, mul_assoc]
  have h_f : ∀ i : Fin m,
      HasFDerivAt (fun y : Euc d => (β / 2) * (posPart (f i y)) ^ 2)
        (InnerProductSpace.toDual ℝ (Euc d) ((β * posPart (f i x)) • gradient (f i) x)) x := by
    intro i
    have hsq := hasDerivAt_sq_posPart (f i x)
    have hcomp := (hsq.comp_hasFDerivAt x (hf i).hasGradientAt.hasFDerivAt).const_mul β
    have hfun : (fun y : Euc d => β * ((fun s : ℝ => (posPart s) ^ 2 / 2) ∘ f i) y) =
        (fun y : Euc d => (β / 2) * (posPart (f i y)) ^ 2) := by
      ext y; simp; ring
    rw [hfun] at hcomp
    convert hcomp using 1
    ext v
    simp [inner_smul_left, mul_assoc]
  have hsum_c : HasFDerivAt (fun y : Euc d => ∑ j : Fin n, (β / 2) * (c j y) ^ 2)
      (∑ j : Fin n, InnerProductSpace.toDual ℝ (Euc d) ((β * c j x) • gradient (c j) x)) x :=
    HasFDerivAt.fun_sum fun j _ => h_c j
  have hsum_f : HasFDerivAt (fun y : Euc d => ∑ i : Fin m, (β / 2) * (posPart (f i y)) ^ 2)
      (∑ i : Fin m, InnerProductSpace.toDual ℝ (Euc d) ((β * posPart (f i x)) • gradient (f i) x)) x :=
    HasFDerivAt.fun_sum fun i _ => h_f i
  have htot := ((h_f0.fun_add h_prox).fun_add hsum_c).fun_add hsum_f
  have hfun : (fun y : Euc d =>
      f₀ y + (γ / 2) * ‖y - xbar‖ ^ 2 +
        (∑ j : Fin n, (β / 2) * (c j y) ^ 2) +
        (∑ i : Fin m, (β / 2) * (posPart (f i y)) ^ 2)) =
      phiSub f₀ f c γ β xbar := by
    ext y
    simp only [phiSub, ← Finset.mul_sum]
    ring
  rw [hfun] at htot
  rw [hasGradientAt_iff_hasFDerivAt]
  convert htot using 1
  ext v
  simp [inner_add_left, sum_inner]

private lemma convex_first_order {d : ℕ} {h : Euc d → ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hdiff : Differentiable ℝ h) (x y : Euc d) :
    h x + inner ℝ (gradient h x) (y - x) ≤ h y := by
  let φ : ℝ → ℝ := fun t => h (x + t • (y - x))
  have hφ_deriv : HasDerivAt φ (inner ℝ (gradient h x) (y - x)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) (0 : ℝ) := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
      simpa using h1.const_add x
    have hf' : HasFDerivAt h ((InnerProductSpace.toDual ℝ (Euc d)) (gradient h x))
        (x + (0 : ℝ) • (y - x)) := by
      simpa using (hdiff x).hasGradientAt.hasFDerivAt
    have hcomp := hf'.comp_hasDerivAt (0 : ℝ) hline
    simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hsec : ∀ t : ℝ, 0 < t → t ≤ 1 → (φ t - φ 0) / t ≤ h y - h x := by
    intro t ht ht1
    have hcomb := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t) ht.le
      (by ring : (1 - t) + t = 1)
    have heq : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq] at hcomb
    have h0 : φ 0 = h x := by simp [φ]
    rw [h0, div_le_iff₀ ht]
    change h (x + t • (y - x)) - h x ≤ (h y - h x) * t
    simp only [smul_eq_mul] at hcomb
    linarith
  have htend : Filter.Tendsto (fun t : ℝ => (φ t - φ 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (inner ℝ (gradient h x) (y - x))) := by
    have h1 := hφ_deriv.tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using h1
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (φ t - φ 0) / t ≤ h y - h x := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hmem] with t ht
    exact hsec t ht.1 ht.2.le
  have hlim : inner ℝ (gradient h x) (y - x) ≤ h y - h x :=
    le_of_tendsto htend hev
  linarith

theorem prove_claim_1 : claim_1 := by
  intro d m n X g f₀ f c B_f0 G γ β epsHat xbar hX hf₀ hf hc hBf0 hG hγ hβ heps hxbar hconv hstop
  have h1 : ∀ k, ∀ x ∈ X,
      phiSub f₀ f c (γ k) (β k) (xbar k) (xbar (k + 1)) + g (xbar (k + 1)) -
        phiSub f₀ f c (γ k) (β k) (xbar k) x - g x ≤ epsHat k * Metric.diam X := by
    intro k x hx
    rcases hstop k with ⟨ξ, hξ, hnorm⟩
    have hphi_diff : Differentiable ℝ (phiSub f₀ f c (γ k) (β k) (xbar k)) := fun y =>
      (hasGradientAt_phiSub f₀ f c (γ k) (β k) (xbar k) y (hf₀ y) (fun i => hf i y)
        (fun j => hc j y)).differentiableAt
    have hphi_ineq := convex_first_order (hconv k) hphi_diff (xbar (k + 1)) x
    have hg_ineq := hξ.2 x hx
    have hcomb : phiSub f₀ f c (γ k) (β k) (xbar k) (xbar (k + 1)) + g (xbar (k + 1)) -
        phiSub f₀ f c (γ k) (β k) (xbar k) x - g x ≤
        inner ℝ (gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1)) + ξ)
          (xbar (k + 1) - x) := by
      have hlin : inner ℝ (gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1)) + ξ)
            (xbar (k + 1) - x) =
          -(inner ℝ (gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1))) (x - xbar (k + 1)) +
            inner ℝ ξ (x - xbar (k + 1))) := by
        rw [inner_add_left, ← neg_sub x (xbar (k + 1)), inner_neg_right, inner_neg_right]
        ring
      linarith
    have hcs : inner ℝ (gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1)) + ξ)
          (xbar (k + 1) - x) ≤
        ‖gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1)) + ξ‖ * ‖xbar (k + 1) - x‖ :=
      real_inner_le_norm _ _
    have hdist : ‖xbar (k + 1) - x‖ ≤ Metric.diam X := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hX.isBounded (hxbar (k + 1)) hx
    have hmul : ‖gradient (phiSub f₀ f c (γ k) (β k) (xbar k)) (xbar (k + 1)) + ξ‖ *
          ‖xbar (k + 1) - x‖ ≤ epsHat k * Metric.diam X :=
      mul_le_mul hnorm hdist (norm_nonneg _) (heps k)
    linarith
  refine ⟨h1, ?_⟩
  intro K hK
  let V : ℕ → ℝ := fun k =>
    (∑ j : Fin n, (c j (xbar k)) ^ 2) + (∑ i : Fin m, (posPart (f i (xbar k))) ^ 2)
  have hstep : ∀ k : ℕ,
      (γ k / 2) * ‖xbar (k + 1) - xbar k‖ ^ 2 +
        (f₀ (xbar (k + 1)) + g (xbar (k + 1)) - (f₀ (xbar k) + g (xbar k))) +
        ((β k / 2) * V (k + 1) - (β k / 2) * V k) ≤ epsHat k * Metric.diam X := by
    intro k
    have hk := h1 k (xbar k) (hxbar k)
    simp only [phiSub, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      add_zero] at hk
    change (γ k / 2) * ‖xbar (k + 1) - xbar k‖ ^ 2 +
        (f₀ (xbar (k + 1)) + g (xbar (k + 1)) - (f₀ (xbar k) + g (xbar k))) +
        ((β k / 2) * V (k + 1) - (β k / 2) * V k) ≤ epsHat k * Metric.diam X
    dsimp only [V]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range K) (fun k _ => hstep k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have htele1 : ∑ k ∈ Finset.range K,
      (f₀ (xbar (k + 1)) + g (xbar (k + 1)) - (f₀ (xbar k) + g (xbar k))) =
      (f₀ (xbar K) + g (xbar K)) - (f₀ (xbar 0) + g (xbar 0)) :=
    Finset.sum_range_sub (fun k => f₀ (xbar k) + g (xbar k)) K
  have htele2 : ∑ k ∈ Finset.range K, ((β k / 2) * V (k + 1) - (β k / 2) * V k) =
      (β (K - 1) / 2) * V K - (β 0 / 2) * V 0 -
        (1 / 2) * ∑ k ∈ Finset.Ico 1 K, (β k - β (k - 1)) * V k := by
    clear hsum hstep h1 htele1
    induction K, hK using Nat.le_induction with
    | base =>
      simp
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih]
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hk_not : k ∉ Finset.Ico 1 k := by simp
      rw [hIco, Finset.sum_insert hk_not]
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1]
      ring
  rw [htele1, htele2] at hsum
  have hbd0 : -(2 * B_f0 + 2 * G) ≤ (f₀ (xbar K) + g (xbar K)) - (f₀ (xbar 0) + g (xbar 0)) := by
    have h1a := abs_le.mp (hBf0 (xbar K) (hxbar K))
    have h1b := abs_le.mp (hBf0 (xbar 0) (hxbar 0))
    have h2a := abs_le.mp (hG (xbar K) (hxbar K))
    have h2b := abs_le.mp (hG (xbar 0) (hxbar 0))
    linarith
  change (∑ k ∈ Finset.range K, (γ k / 2) * ‖xbar (k + 1) - xbar k‖ ^ 2) +
      (β (K - 1) / 2) * V K ≤
    2 * B_f0 + 2 * G + (β 0 / 2) * V 0 +
      (1 / 2) * ∑ k ∈ Finset.Ico 1 K, (β k - β (k - 1)) * V k +
      (∑ k ∈ Finset.range K, epsHat k) * Metric.diam X
  linarith

theorem prove_claim_2 : claim_2 := by
  intro d m n X g f₀ f c γ β epsHat xbar hf₀ hf hc hγ hβ hstop K hK
  have hstep : ∀ k : ℕ,
      statVal f₀ f c X g (β k) (xbar (k + 1)) ≤ epsHat k + γ k * ‖xbar (k + 1) - xbar k‖ := by
    intro k
    rcases hstop k with ⟨ξ, hξ, hnorm⟩
    have hgrad := (hasGradientAt_phiSub f₀ f c (γ k) (β k) (xbar k) (xbar (k + 1))
      (hf₀ _) (fun i => hf i _) (fun j => hc j _)).gradient
    rw [hgrad] at hnorm
    let v : Euc d := gradient f₀ (xbar (k + 1)) +
      (∑ i : Fin m, (β k * posPart (f i (xbar (k + 1)))) • gradient (f i) (xbar (k + 1))) +
      (∑ j : Fin n, (β k * c j (xbar (k + 1))) • gradient (c j) (xbar (k + 1)))
    have hneg_mem : -ξ ∈ Neg.neg '' subdiff X g (xbar (k + 1)) := ⟨ξ, hξ, rfl⟩
    have hinf : statVal f₀ f c X g (β k) (xbar (k + 1)) ≤ dist v (-ξ) :=
      Metric.infDist_le_dist_of_mem hneg_mem
    have hdist_eq : dist v (-ξ) = ‖v + ξ‖ := by
      rw [dist_eq_norm, sub_neg_eq_add]
    have hsplit : v + ξ =
        (gradient f₀ (xbar (k + 1)) + γ k • (xbar (k + 1) - xbar k) +
          (∑ j : Fin n, (β k * c j (xbar (k + 1))) • gradient (c j) (xbar (k + 1))) +
          (∑ i : Fin m, (β k * posPart (f i (xbar (k + 1)))) • gradient (f i) (xbar (k + 1))) + ξ) -
        γ k • (xbar (k + 1) - xbar k) := by
      dsimp only [v]
      abel
    have htri : ‖v + ξ‖ ≤
        ‖gradient f₀ (xbar (k + 1)) + γ k • (xbar (k + 1) - xbar k) +
          (∑ j : Fin n, (β k * c j (xbar (k + 1))) • gradient (c j) (xbar (k + 1))) +
          (∑ i : Fin m, (β k * posPart (f i (xbar (k + 1)))) • gradient (f i) (xbar (k + 1))) + ξ‖ +
        ‖γ k • (xbar (k + 1) - xbar k)‖ := by
      rw [hsplit]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (hγ k).le] at htri
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range K) (fun k _ => hstep k)
  rw [Finset.sum_add_distrib] at hsum
  have hKpos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hKpos
  linarith

private lemma closedBall_infDist_frontier_subset {d : ℕ} {X : Set (Euc d)} {x₀ : Euc d}
    (hX_closed : IsClosed X) (hx₀ : x₀ ∈ interior X) :
    Metric.closedBall x₀ (Metric.infDist x₀ (frontier X)) ⊆ X := by
  set r := Metric.infDist x₀ (frontier X)
  have hball : Metric.ball x₀ r ⊆ X := by
    intro y hy
    by_contra hyX
    let S : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | x₀ + t • (y - x₀) ∈ X }
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_refl 0, zero_le_one⟩, by simpa using interior_subset hx₀⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
    set tstar := sSup S
    have htstar_mem_Icc : tstar ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2⟩
    have hcont : Continuous (fun t : ℝ => x₀ + t • (y - x₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (hX_closed.preimage hcont)
    have htstar_S : tstar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have htstar_lt1 : tstar < 1 := by
      apply lt_of_le_of_ne htstar_mem_Icc.2
      intro heq
      have h1X : x₀ + (1 : ℝ) • (y - x₀) ∈ X := heq ▸ htstar_S.2
      simp only [one_smul, add_sub_cancel] at h1X
      exact hyX h1X
    let p := x₀ + tstar • (y - x₀)
    have hp_X : p ∈ X := htstar_S.2
    have hp_front : p ∈ frontier X := by
      refine ⟨subset_closure hp_X, ?_⟩
      intro hp_int
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int) with ⟨ε, hε, hεball⟩
      have hy_ne : y - x₀ ≠ 0 := by
        intro h0
        have : y = x₀ := sub_eq_zero.mp h0
        exact hyX (this ▸ interior_subset hx₀)
      have hnorm_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr hy_ne
      let δ := min ((1 - tstar) / 2) (ε / (2 * ‖y - x₀‖))
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      have ht_le1 : tstar + δ ≤ 1 := by
        have : δ ≤ (1 - tstar) / 2 := min_le_left _ _
        linarith
      have ht_mem : tstar + δ ∈ S := by
        refine ⟨⟨by linarith [htstar_mem_Icc.1], ht_le1⟩, ?_⟩
        apply hεball
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : x₀ + (tstar + δ) • (y - x₀) - p = δ • (y - x₀) := by
          dsimp only [p]
          rw [add_smul]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
        have hδ2 : δ ≤ ε / (2 * ‖y - x₀‖) := min_le_right _ _
        have hmul : δ * ‖y - x₀‖ ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_right hδ2 hnorm_pos.le
          have hcalc : ε / (2 * ‖y - x₀‖) * ‖y - x₀‖ = ε / 2 := by field_simp
          linarith
        linarith
      have hle := le_csSup hS_bdd ht_mem
      linarith
    have hr_le : r ≤ dist x₀ p := Metric.infDist_le_dist_of_mem hp_front
    have hdist_p : dist x₀ p = tstar * dist x₀ y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : x₀ - p = (-tstar) • (y - x₀) := by
        dsimp only [p]
        rw [neg_smul]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg htstar_mem_Icc.1,
        norm_sub_rev]
    rw [Metric.mem_ball, dist_comm] at hy
    have hr_pos : 0 ≤ dist x₀ y := dist_nonneg
    nlinarith
  have hcl : closure (Metric.ball x₀ r) ⊆ X :=
    closure_minimal hball hX_closed
  by_cases hr0 : r = 0
  · intro y hy
    rw [hr0, Metric.mem_closedBall, dist_le_zero] at hy
    exact hy ▸ interior_subset hx₀
  · have hr_pos : 0 < r := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hr0)
    rw [← closure_ball x₀ hr_pos.ne']
    exact hcl

private lemma frontier_nonempty_of_compact_pos_dim {d : ℕ} (hd : 0 < d) {X : Set (Euc d)}
    (hX : IsCompact X) (hXne : X.Nonempty) : (frontier X).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hXopen : IsOpen X := by
    rw [← interior_eq_iff_isOpen]
    refine Set.Subset.antisymm interior_subset fun x hx => ?_
    by_contra hni
    have hf : x ∈ frontier X := ⟨subset_closure hx, hni⟩
    rw [h] at hf
    exact hf
  have hclopen : IsClopen X := ⟨hX.isClosed, hXopen⟩
  have hXuniv : X = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hXne.ne_empty
  have hbdd : Bornology.IsBounded (Set.univ : Set (Euc d)) := hXuniv ▸ hX.isBounded
  rcases hbdd.subset_closedBall (0 : Euc d) with ⟨R, hR⟩
  let e : Euc d := WithLp.toLp 2 (fun i : Fin d => if i = ⟨0, hd⟩ then (max R 0 + 1) else 0)
  have he : e ∈ Metric.closedBall (0 : Euc d) R := hR (Set.mem_univ e)
  rw [Metric.mem_closedBall, dist_zero_right] at he
  have hnorm : ‖e‖ = max R 0 + 1 := by
    have hsq : ‖e‖ ^ 2 = (max R 0 + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [e, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro b _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hpos : 0 ≤ max R 0 + 1 := by positivity
    nlinarith [norm_nonneg e]
  linarith [le_max_left R 0]

private lemma infDist_frontier_pos {d : ℕ} (hd : 0 < d) {X : Set (Euc d)} {x₀ : Euc d}
    (hX : IsCompact X) (hx₀ : x₀ ∈ interior X) :
    0 < Metric.infDist x₀ (frontier X) := by
  have hne := frontier_nonempty_of_compact_pos_dim hd hX ⟨x₀, interior_subset hx₀⟩
  rw [← isClosed_frontier.notMem_iff_infDist_pos hne]
  intro hf
  exact hf.2 hx₀

private lemma diam_pos_of_interior {d : ℕ} (hd : 0 < d) {X : Set (Euc d)} {x₀ : Euc d}
    (hX : IsCompact X) (hx₀ : x₀ ∈ interior X) :
    0 < Metric.diam X := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀) with ⟨ε, hε, hball⟩
  let v : Euc d := WithLp.toLp 2 (fun i : Fin d => if i = ⟨0, hd⟩ then ε / 2 else 0)
  have hv_norm : ‖v‖ = ε / 2 := by
    have hsq : ‖v‖ ^ 2 = (ε / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro b _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    nlinarith [norm_nonneg v]
  have hx1 : x₀ + v ∈ X := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [hv_norm] using half_lt_self hε
  have hx0 : x₀ ∈ X := hball (Metric.mem_ball_self hε)
  have hle : dist (x₀ + v) x₀ ≤ Metric.diam X :=
    Metric.dist_le_diam_of_mem hX.isBounded hx1 hx0
  rw [dist_eq_norm, add_sub_cancel_left, hv_norm] at hle
  linarith

private lemma dim_pos_of_full_row_rank {n d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin d) ℝ)
    (hA : ∀ y : Fin n → ℝ, A.transpose.mulVec y = 0 → y = 0) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  subst hd0
  have h0 : A.transpose.mulVec (fun _ => (1 : ℝ)) = 0 := by
    ext i
    exact Fin.elim0 i
  have h1 := congrFun (hA _ h0) ⟨0, hn⟩
  norm_num at h1

private lemma lmin_mul_norm_sq_le {n d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin d) ℝ)
    (hA : ∀ y : Fin n → ℝ, A.transpose.mulVec y = 0 → y = 0) :
    0 < lambdaMinAAT hn A ∧
    lambdaMinAAT hn A ≤ lambdaMaxAAT hn A ∧
    ∀ y : Euc n, lambdaMinAAT hn A * ‖y‖ ^ 2 ≤ ‖WithLp.toLp 2 (A.transpose.mulVec y.ofLp)‖ ^ 2 := by
  let hH := mul_transpose_isHermitian A
  let b := hH.eigenvectorBasis
  have hquad : ∀ u : Euc n,
      dotProduct u.ofLp ((A * A.transpose).mulVec u.ofLp) = ‖WithLp.toLp 2 (A.transpose.mulVec u.ofLp)‖ ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]
  have heig_pos : ∀ i : Fin n, 0 < hH.eigenvalues i := by
    intro i
    have heq := hH.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at heq
    have hnorm : hH.eigenvalues i = ‖WithLp.toLp 2 (A.transpose.mulVec (b i).ofLp)‖ ^ 2 := by
      rw [heq, ← hquad (b i)]
    rw [hnorm]
    have hne : WithLp.toLp 2 (A.transpose.mulVec (b i).ofLp) ≠ 0 := by
      intro hz
      have hvec : A.transpose.mulVec (b i).ofLp = 0 := by
        ext j
        have := congrArg (fun z : Euc d => z.ofLp j) hz
        simpa using this
      have hb0 : (b i).ofLp = 0 := hA _ hvec
      have hbi0 : b i = 0 := by
        ext j
        exact congrFun hb0 j
      have hnorm1 : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [hbi0, norm_zero] at hnorm1
      norm_num at hnorm1
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hlmin_pos : 0 < lambdaMinAAT hn A := by
    dsimp only [lambdaMinAAT]
    rw [Finset.lt_inf'_iff]
    intro i _
    exact heig_pos i
  have hlmin_le_lmax : lambdaMinAAT hn A ≤ lambdaMaxAAT hn A := by
    dsimp only [lambdaMinAAT, lambdaMaxAAT]
    have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    exact le_trans (Finset.inf'_le _ h0) (Finset.le_sup' _ h0)
  refine ⟨hlmin_pos, hlmin_le_lmax, ?_⟩
  intro y
  rw [← hquad y]
  have hy_rep : y = ∑ i : Fin n, inner ℝ (b i) y • b i := (b.sum_repr' y).symm
  have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin n, (inner ℝ (b i) y) ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right y
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hAy : (A * A.transpose).mulVec y.ofLp =
      (∑ i : Fin n, (hH.eigenvalues i * inner ℝ (b i) y) • b i).ofLp := by
    have hy_of : y.ofLp = ∑ i : Fin n, inner ℝ (b i) y • (b i).ofLp := by
      conv_lhs => rw [hy_rep]
      simp
    rw [hy_of, Matrix.mulVec_sum]
    have hterm : ∀ i : Fin n, (A * A.transpose).mulVec (inner ℝ (b i) y • (b i).ofLp) =
        (hH.eigenvalues i * inner ℝ (b i) y) • (b i).ofLp := by
      intro i
      rw [Matrix.mulVec_smul]
      have heig := hH.mulVec_eigenvectorBasis i
      change inner ℝ (b i) y • ((A * A.transpose).mulVec (b i).ofLp) = _
      rw [heig]
      simp only [smul_smul, mul_comm]
      rfl
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp
  have hdot : dotProduct y.ofLp ((A * A.transpose).mulVec y.ofLp) =
      ∑ i : Fin n, hH.eigenvalues i * (inner ℝ (b i) y) ^ 2 := by
    rw [hAy, dotProduct_comm]
    have hinner : dotProduct (∑ i : Fin n, (hH.eigenvalues i * inner ℝ (b i) y) • b i).ofLp y.ofLp =
        inner ℝ y (∑ i : Fin n, (hH.eigenvalues i * inner ℝ (b i) y) • b i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial]
    rw [hinner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm y (b i)]
    ring
  rw [hdot, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : lambdaMinAAT hn A ≤ hH.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma norm_le_sum_abs_euc {m : ℕ} (v : Euc m) :
    ‖v‖ ≤ ∑ i : Fin m, |v.ofLp i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin m, |v.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin m, ‖v.ofLp i‖ ^ 2 = ∑ i : Fin m, |v.ofLp i| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs]
    rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  have hnn : 0 ≤ ∑ i : Fin m, |v.ofLp i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  nlinarith [norm_nonneg v]

theorem prove_claim_3 : claim_3 := by
  intro d m n hm hn X g f₀ f A b B_f0 M B_f x_feas γ_k xbar xhat ζhat yhat lamhat
    hX hXconv hA_rank hf₀ hf hf_conv hBf0 hBf hM hsubg hxfeas_int hxfeas_A hxfeas_f
    hγ hxbar hxhat hζ hkkt1 hkkt2_lam hkkt2_A hkkt2_f hkkt3
  dsimp only
  set D := Metric.diam X
  set Q_k := D * (B_f0 + γ_k * D + M)
  set minF := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) (fun i => |f i x_feas|)
  set maxB := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) B_f
  set lmin := lambdaMinAAT hn A
  set lmax := lambdaMaxAAT hn A
  set r := Metric.infDist x_feas (frontier X)
  have hd : 0 < d := dim_pos_of_full_row_rank hn A hA_rank
  have hr_pos : 0 < r := infDist_frontier_pos hd hX hxfeas_int
  have hD_pos : 0 < D := diam_pos_of_interior hd hX hxfeas_int
  have hminF_pos : 0 < minF := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact abs_pos.mpr (ne_of_lt (hxfeas_f i))
  have hxfeas_X : x_feas ∈ X := interior_subset hxfeas_int
  rcases hsubg xhat hxhat ζhat hζ with ⟨ζ₁, hζ₁_nc, ζ₂, hζ₂_norm, hζ_eq⟩
  have hball_sub : Metric.closedBall x_feas r ⊆ X :=
    closedBall_infDist_frontier_subset hX.isClosed hxfeas_int
  have hnc_bound : r * ‖ζ₁‖ ≤ inner ℝ ζ₁ (xhat - x_feas) := by
    by_cases h0 : ζ₁ = 0
    · simp [h0]
    · have hnorm_pos : 0 < ‖ζ₁‖ := norm_pos_iff.mpr h0
      let y := x_feas + (r / ‖ζ₁‖) • ζ₁
      have hyX : y ∈ X := by
        apply hball_sub
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : y - x_feas = (r / ‖ζ₁‖) • ζ₁ := by simp [y]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
        rfl
      have hnc := hζ₁_nc.2 y hyX
      have hdecomp : y - xhat = (x_feas - xhat) + (r / ‖ζ₁‖) • ζ₁ := by
        dsimp only [y]
        abel
      rw [hdecomp, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hnc
      have hsimp : r / ‖ζ₁‖ * ‖ζ₁‖ ^ 2 = r * ‖ζ₁‖ := by field_simp
      rw [hsimp] at hnc
      have hneg : inner ℝ ζ₁ (x_feas - xhat) = -inner ℝ ζ₁ (xhat - x_feas) := by
        rw [← neg_sub xhat x_feas, inner_neg_right]
      linarith
  have hsum_f : ∑ i : Fin m, lamhat.ofLp i * f i x_feas ≥
      ∑ i : Fin m, lamhat.ofLp i * (f i xhat + inner ℝ (gradient (f i) xhat) (x_feas - xhat)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (convex_first_order (hf_conv i) (hf i) xhat x_feas) (hkkt2_lam i)
  have hsum_eq : ∑ i : Fin m, lamhat.ofLp i * (f i xhat + inner ℝ (gradient (f i) xhat) (x_feas - xhat)) =
      inner ℝ (∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat) (x_feas - xhat) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, hkkt3 i, zero_add, inner_smul_left]
    simp
  have hsum_grad : ∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat =
      -(gradient f₀ xhat + ζhat + γ_k • (xhat - xbar) + WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)) := by
    exact eq_neg_of_add_eq_zero_right hkkt1
  have hA_orth : inner ℝ (WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)) (x_feas - xhat) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdiff : A.mulVec x_feas.ofLp - A.mulVec xhat.ofLp = 0 := by
      have heq : A.mulVec x_feas.ofLp = A.mulVec xhat.ofLp := by
        have := hxfeas_A.trans hkkt2_A.symm
        ext j
        exact congrArg (fun z : Euc n => z.ofLp j) this
      rw [heq, sub_self]
    have hof : (x_feas - xhat).ofLp = x_feas.ofLp - xhat.ofLp := rfl
    change dotProduct (A.mulVec (x_feas - xhat).ofLp) yhat.ofLp = 0
    rw [hof, Matrix.mulVec_sub, hdiff, zero_dotProduct]
  have hdist1 : ‖x_feas - xhat‖ ≤ D := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hX.isBounded hxfeas_X hxhat
  have hdist2 : ‖xhat - xbar‖ ≤ D := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hX.isBounded hxhat hxbar
  have hBf0_nn : 0 ≤ B_f0 := le_trans (abs_nonneg _) ((le_max_left _ _).trans (hBf0 xhat hxhat))
  have hgradf0_le : ‖gradient f₀ xhat‖ ≤ B_f0 := (le_max_right _ _).trans (hBf0 xhat hxhat)
  have hmain_ineq :
      (∑ i : Fin m, lamhat.ofLp i * |f i x_feas|) + r * ‖ζ₁‖ ≤ Q_k := by
    have hneg_sum : -(∑ i : Fin m, lamhat.ofLp i * f i x_feas) = ∑ i : Fin m, lamhat.ofLp i * |f i x_feas| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_of_neg (hxfeas_f i)]
      ring
    have h1 : inner ℝ (gradient f₀ xhat) (x_feas - xhat) ≤ B_f0 * D :=
      le_trans (real_inner_le_norm _ _) (mul_le_mul hgradf0_le hdist1 (norm_nonneg _) hBf0_nn)
    have h2 : inner ℝ (γ_k • (xhat - xbar)) (x_feas - xhat) ≤ γ_k * D ^ 2 := by
      rw [inner_smul_left]
      simp only [conj_trivial]
      have hcs := real_inner_le_norm (xhat - xbar) (x_feas - xhat)
      have hmul : ‖xhat - xbar‖ * ‖x_feas - xhat‖ ≤ D * D :=
        mul_le_mul hdist2 hdist1 (norm_nonneg _) hD_pos.le
      have : γ_k * inner ℝ (xhat - xbar) (x_feas - xhat) ≤ γ_k * (D * D) :=
        mul_le_mul_of_nonneg_left (le_trans hcs hmul) hγ.le
      simpa [sq] using this
    have h3 : inner ℝ ζ₂ (x_feas - xhat) ≤ M * D :=
      le_trans (real_inner_le_norm _ _) (mul_le_mul hζ₂_norm hdist1 (norm_nonneg _) hM)
    have h4 : inner ℝ ζhat (x_feas - xhat) = -inner ℝ ζ₁ (xhat - x_feas) + inner ℝ ζ₂ (x_feas - xhat) := by
      rw [hζ_eq, inner_add_left, ← neg_sub xhat x_feas, inner_neg_right]
    have h5 : inner ℝ (∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat) (x_feas - xhat) =
        -(inner ℝ (gradient f₀ xhat) (x_feas - xhat) +
          inner ℝ ζhat (x_feas - xhat) +
          inner ℝ (γ_k • (xhat - xbar)) (x_feas - xhat) +
          inner ℝ (WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)) (x_feas - xhat)) := by
      rw [hsum_grad, inner_neg_left, inner_add_left, inner_add_left, inner_add_left]
    have hQ_eq : Q_k = B_f0 * D + γ_k * D ^ 2 + M * D := by dsimp only [Q_k]; ring
    linarith
  have hlam_l1 : ∑ i : Fin m, |lamhat.ofLp i| ≤ Q_k / minF := by
    rw [le_div_iff₀ hminF_pos]
    have h1 : (∑ i : Fin m, |lamhat.ofLp i|) * minF ≤ ∑ i : Fin m, lamhat.ofLp i * |f i x_feas| := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_of_nonneg (hkkt2_lam i)]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hkkt2_lam i)
    have hr_nn : 0 ≤ r * ‖ζ₁‖ := by positivity
    linarith
  have hlam_bd : ‖lamhat‖ ≤ Q_k / minF := le_trans (norm_le_sum_abs_euc lamhat) hlam_l1
  have hζ_bd : ‖ζhat‖ ≤ Q_k / r + M := by
    have hsum_nn : 0 ≤ ∑ i : Fin m, lamhat.ofLp i * |f i x_feas| :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hkkt2_lam i) (abs_nonneg _)
    have hζ1_le : ‖ζ₁‖ ≤ Q_k / r := by
      rw [le_div_iff₀ hr_pos]
      linarith
    calc ‖ζhat‖ = ‖ζ₁ + ζ₂‖ := by rw [hζ_eq]
      _ ≤ ‖ζ₁‖ + ‖ζ₂‖ := norm_add_le _ _
      _ ≤ Q_k / r + M := by linarith
  have hAy_eq : WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp) =
      -(gradient f₀ xhat + ζhat + γ_k • (xhat - xbar) +
        ∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat) := by
    have h0 : gradient f₀ xhat + ζhat + γ_k • (xhat - xbar) +
        (∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat) +
        WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp) = 0 := by
      have := hkkt1
      abel_nf at this ⊢
      exact this
    exact eq_neg_of_add_eq_zero_right h0
  have hJf_bd : ‖∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat‖ ≤
      (∑ i : Fin m, |lamhat.ofLp i|) * maxB := by
    calc ‖∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat‖
        ≤ ∑ i : Fin m, ‖lamhat.ofLp i • gradient (f i) xhat‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, |lamhat.ofLp i| * ‖gradient (f i) xhat‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, |lamhat.ofLp i| * maxB := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hgi : ‖gradient (f i) xhat‖ ≤ B_f i := (le_max_right _ _).trans (hBf i xhat hxhat)
            have hBi : B_f i ≤ maxB := Finset.le_sup' B_f (Finset.mem_univ i)
            exact mul_le_mul_of_nonneg_left (le_trans hgi hBi) (abs_nonneg _)
      _ = (∑ i : Fin m, |lamhat.ofLp i|) * maxB := by rw [Finset.sum_mul]
  have hmaxB_nn : 0 ≤ maxB := by
    have h0 : (0 : ℝ) ≤ B_f ⟨0, hm⟩ :=
      le_trans (abs_nonneg _) ((le_max_left _ _).trans (hBf ⟨0, hm⟩ xhat hxhat))
    exact le_trans h0 (Finset.le_sup' B_f (Finset.mem_univ ⟨0, hm⟩))
  have hAy_bd : ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ ≤
      Q_k * (1 / D + 1 / r + maxB / minF) := by
    have h1 : ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ ≤
        ‖gradient f₀ xhat‖ + ‖ζhat‖ + ‖γ_k • (xhat - xbar)‖ +
        ‖∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat‖ := by
      rw [hAy_eq, norm_neg]
      calc ‖gradient f₀ xhat + ζhat + γ_k • (xhat - xbar) +
              ∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat‖
          ≤ ‖gradient f₀ xhat + ζhat + γ_k • (xhat - xbar)‖ +
            ‖∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat‖ := norm_add_le _ _
        _ ≤ ‖gradient f₀ xhat + ζhat‖ + ‖γ_k • (xhat - xbar)‖ +
            ‖∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat‖ := by linarith [norm_add_le (gradient f₀ xhat + ζhat) (γ_k • (xhat - xbar))]
        _ ≤ ‖gradient f₀ xhat‖ + ‖ζhat‖ + ‖γ_k • (xhat - xbar)‖ +
            ‖∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat‖ := by linarith [norm_add_le (gradient f₀ xhat) ζhat]
    have hprox : ‖γ_k • (xhat - xbar)‖ ≤ γ_k * D := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le]
      exact mul_le_mul_of_nonneg_left hdist2 hγ.le
    have hterm3 : (∑ i : Fin m, |lamhat.ofLp i|) * maxB ≤ (Q_k / minF) * maxB :=
      mul_le_mul_of_nonneg_right hlam_l1 hmaxB_nn
    have hQD : B_f0 + γ_k * D + M = Q_k * (1 / D) := by
      dsimp only [Q_k]
      field_simp
    have hRHS : Q_k * (1 / D) + Q_k / r + (Q_k / minF) * maxB =
        Q_k * (1 / D + 1 / r + maxB / minF) := by ring
    linarith
  rcases lmin_mul_norm_sq_le hn A hA_rank with ⟨hlmin_pos, hlmin_le_lmax, hquad_le⟩
  have hy_bd : ‖yhat‖ ≤ (Q_k * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF) := by
    have hsq := hquad_le yhat
    have hroot : Real.sqrt lmin * ‖yhat‖ ≤ ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ := by
      have h1 : (Real.sqrt lmin * ‖yhat‖) ^ 2 ≤ ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlmin_pos.le]
        exact hsq
      nlinarith [Real.sqrt_nonneg lmin, norm_nonneg yhat,
        norm_nonneg (WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp))]
    have hsqrt_le : Real.sqrt lmin ≤ Real.sqrt lmax := Real.sqrt_le_sqrt hlmin_le_lmax
    have hinv_le : 1 / Real.sqrt lmin ≤ Real.sqrt lmax / lmin := by
      have hspos : 0 < Real.sqrt lmin := Real.sqrt_pos.mpr hlmin_pos
      rw [div_le_div_iff₀ hspos hlmin_pos, one_mul]
      calc lmin = Real.sqrt lmin * Real.sqrt lmin := (Real.mul_self_sqrt hlmin_pos.le).symm
        _ ≤ Real.sqrt lmax * Real.sqrt lmin := mul_le_mul_of_nonneg_right hsqrt_le hspos.le
    have hy1 : ‖yhat‖ ≤ (1 / Real.sqrt lmin) * ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ := by
      have hspos : 0 < Real.sqrt lmin := Real.sqrt_pos.mpr hlmin_pos
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hspos]
      exact hroot
    have hRHS_nn : 0 ≤ Q_k * (1 / D + 1 / r + maxB / minF) :=
      le_trans (norm_nonneg _) hAy_bd
    have hinv_nn : 0 ≤ 1 / Real.sqrt lmin := by positivity
    calc ‖yhat‖ ≤ (1 / Real.sqrt lmin) * ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ := hy1
      _ ≤ (1 / Real.sqrt lmin) * (Q_k * (1 / D + 1 / r + maxB / minF)) :=
            mul_le_mul_of_nonneg_left hAy_bd hinv_nn
      _ ≤ (Real.sqrt lmax / lmin) * (Q_k * (1 / D + 1 / r + maxB / minF)) :=
            mul_le_mul_of_nonneg_right hinv_le hRHS_nn
      _ = (Q_k * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF) := by ring
  exact ⟨hlam_bd, hy_bd⟩

private lemma convexOn_phiSub_of_convex_constraints {d m n : ℕ}
    (f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Euc n)
    (ρ₀ γ β : ℝ) (xbar : Euc d)
    (hf₀_wc : IsWeaklyConvex f₀ ρ₀)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hγ : ρ₀ ≤ γ) (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (phiSub f₀ f (affineC A b) γ β xbar) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : Euc d => f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2) := by
    have heq : (fun x : Euc d => f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2) =
        (fun x : Euc d =>
          (f₀ x + (ρ₀ / 2) * ‖x‖ ^ 2) +
          ((γ - ρ₀) / 2) * ‖x‖ ^ 2 +
          ((-γ) * inner ℝ x xbar + (γ / 2) * ‖xbar‖ ^ 2)) := by
      ext x
      rw [norm_sub_sq_real]
      ring
    rw [heq]
    have hnormsq : ConvexOn ℝ Set.univ (fun x : Euc d => ‖x‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
          _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
        nlinarith [norm_nonneg (a • x + b • y), norm_nonneg x, norm_nonneg y]
      have hcs : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
            a * b * (‖x‖ - ‖y‖) ^ 2 := by
          have ha1 : a - a ^ 2 = a * b := by nlinarith
          have hb1 : b - b ^ 2 = a * b := by nlinarith
          nlinarith
        have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
        linarith
      linarith
    have hlin : ConvexOn ℝ Set.univ (fun x : Euc d => (-γ) * inner ℝ x xbar + (γ / 2) * ‖xbar‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial]
      have h1 : a * (γ / 2 * ‖xbar‖ ^ 2) + b * (γ / 2 * ‖xbar‖ ^ 2) = γ / 2 * ‖xbar‖ ^ 2 := by
        calc a * (γ / 2 * ‖xbar‖ ^ 2) + b * (γ / 2 * ‖xbar‖ ^ 2)
            = (a + b) * (γ / 2 * ‖xbar‖ ^ 2) := by ring
          _ = γ / 2 * ‖xbar‖ ^ 2 := by rw [hab, one_mul]
      linarith
    exact (hf₀_wc.add (hnormsq.smul (by linarith : 0 ≤ (γ - ρ₀) / 2))).add hlin
  have hconvex_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → Euc d → ℝ),
      (∀ k ∈ s, ConvexOn ℝ Set.univ (F k)) → ConvexOn ℝ Set.univ (fun x => ∑ k ∈ s, F k x) := by
    intro ι s F hF
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    simpa only [smul_eq_mul] using (hF k hk).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 : ConvexOn ℝ Set.univ (fun x : Euc d => ∑ j : Fin n, (affineC A b j x) ^ 2) := by
    refine hconvex_sum (Finset.univ : Finset (Fin n)) (fun j x => (affineC A b j x) ^ 2) fun j _ => ?_
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab => ?_⟩
    simp only [smul_eq_mul, affineC]
    have haff : A.mulVec (a • x + b' • y).ofLp j - b.ofLp j =
        a * (A.mulVec x.ofLp j - b.ofLp j) + b' * (A.mulVec y.ofLp j - b.ofLp j) := by
      have hof : (a • x + b' • y).ofLp = a • x.ofLp + b' • y.ofLp := rfl
      rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : a * b.ofLp j + b' * b.ofLp j = b.ofLp j := by
        calc a * b.ofLp j + b' * b.ofLp j = (a + b') * b.ofLp j := by ring
          _ = b.ofLp j := by rw [hab, one_mul]
      linarith
    rw [haff]
    have hdiff : a * (A.mulVec x.ofLp j - b.ofLp j) ^ 2 + b' * (A.mulVec y.ofLp j - b.ofLp j) ^ 2 -
        (a * (A.mulVec x.ofLp j - b.ofLp j) + b' * (A.mulVec y.ofLp j - b.ofLp j)) ^ 2 =
        a * b' * ((A.mulVec x.ofLp j - b.ofLp j) - (A.mulVec y.ofLp j - b.ofLp j)) ^ 2 := by
      have ha1 : a - a ^ 2 = a * b' := by nlinarith
      have hb1 : b' - b' ^ 2 = a * b' := by nlinarith
      nlinarith
    have hnn : 0 ≤ a * b' * ((A.mulVec x.ofLp j - b.ofLp j) - (A.mulVec y.ofLp j - b.ofLp j)) ^ 2 := by
      positivity
    linarith
  have h3 : ConvexOn ℝ Set.univ (fun x : Euc d => ∑ i : Fin m, (posPart (f i x)) ^ 2) := by
    refine hconvex_sum (Finset.univ : Finset (Fin m)) (fun i x => (posPart (f i x)) ^ 2) fun i _ => ?_
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hfi := (hf_conv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hfi
    have hp : posPart (f i (a • x + b • y)) ≤ a * posPart (f i x) + b * posPart (f i y) := by
      dsimp only [posPart]
      refine max_le (by positivity) ?_
      have hx : f i x ≤ max 0 (f i x) := le_max_right _ _
      have hy : f i y ≤ max 0 (f i y) := le_max_right _ _
      nlinarith
    have hsq1 : (posPart (f i (a • x + b • y))) ^ 2 ≤ (a * posPart (f i x) + b * posPart (f i y)) ^ 2 := by
      have hnn : 0 ≤ posPart (f i (a • x + b • y)) := le_max_left _ _
      have hnn2 : 0 ≤ a * posPart (f i x) + b * posPart (f i y) := by
        have h1 : 0 ≤ posPart (f i x) := le_max_left _ _
        have h2 : 0 ≤ posPart (f i y) := le_max_left _ _
        positivity
      nlinarith
    have hsq2 : (a * posPart (f i x) + b * posPart (f i y)) ^ 2 ≤
        a * (posPart (f i x)) ^ 2 + b * (posPart (f i y)) ^ 2 := by
      have hdiff : a * (posPart (f i x)) ^ 2 + b * (posPart (f i y)) ^ 2 -
          (a * posPart (f i x) + b * posPart (f i y)) ^ 2 =
          a * b * (posPart (f i x) - posPart (f i y)) ^ 2 := by
        have ha1 : a - a ^ 2 = a * b := by nlinarith
        have hb1 : b - b ^ 2 = a * b := by nlinarith
        nlinarith
      have hnn : 0 ≤ a * b * (posPart (f i x) - posPart (f i y)) ^ 2 := by positivity
      linarith
    linarith
  have hpen : ConvexOn ℝ Set.univ (fun x : Euc d =>
      (β / 2) * ((∑ j : Fin n, (affineC A b j x) ^ 2) + (∑ i : Fin m, (posPart (f i x)) ^ 2))) :=
    (h2.add h3).smul (by linarith : 0 ≤ β / 2)
  exact h1.add hpen

private lemma affineC_diff {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Euc n) (j : Fin n) :
    Differentiable ℝ (affineC A b j) := by
  let L : Euc d →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc d) (WithLp.toLp 2 (fun l => A j l))
  have heq : affineC A b j = fun x : Euc d => L x - b.ofLp j := by
    ext x
    simp only [affineC, L, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, mul_comm]
  rw [heq]
  exact L.differentiable.sub_const _

private lemma feas_sq_from_saddle {d m n : ℕ}
    {X : Set (Euc d)} {g f₀ : Euc d → ℝ} {f : Fin m → Euc d → ℝ}
    {A : Matrix (Fin n) (Fin d) ℝ} {b : Euc n}
    {ρ₀ γ_k β_k epsHat_k : ℝ} {xbar xbar_next xhat : Euc d} {yhat : Euc n} {lamhat : Euc m}
    (hX : IsCompact X)
    (hf₀ : Differentiable ℝ f₀)
    (hf : ∀ i, Differentiable ℝ (f i))
    (hf₀_wc : IsWeaklyConvex f₀ ρ₀)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hγ : ρ₀ < γ_k) (hβ : 0 < β_k) (heps : 0 ≤ epsHat_k)
    (hxbar_next : xbar_next ∈ X) (hxhat : xhat ∈ X)
    (hstop : ∃ ξ ∈ subdiff X g xbar_next,
      ‖gradient (phiSub f₀ f (affineC A b) γ_k β_k xbar) xbar_next + ξ‖ ≤ epsHat_k)
    (hlam_nn : ∀ i, 0 ≤ lamhat.ofLp i)
    (hxhat_A : WithLp.toLp 2 (A.mulVec xhat.ofLp) = b)
    (hxhat_f : ∀ i, f i xhat ≤ 0)
    (hsaddle :
      f₀ xhat + g xhat + (γ_k / 2) * ‖xhat - xbar‖ ^ 2 ≤
      f₀ xbar_next + g xbar_next + (γ_k / 2) * ‖xbar_next - xbar‖ ^ 2 +
        inner ℝ yhat (WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b) +
        ∑ i : Fin m, lamhat.ofLp i * f i xbar_next) :
    ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 +
      (∑ i : Fin m, (posPart (f i xbar_next)) ^ 2) ≤
      4 * epsHat_k * Metric.diam X / β_k +
      4 * ‖yhat‖ ^ 2 / β_k ^ 2 +
      4 * ‖lamhat‖ ^ 2 / β_k ^ 2 := by
  have hphi_conv := convexOn_phiSub_of_convex_constraints f₀ f A b ρ₀ γ_k β_k xbar
    hf₀_wc hf_conv hγ.le hβ.le
  have hphi_diff : Differentiable ℝ (phiSub f₀ f (affineC A b) γ_k β_k xbar) := fun y =>
    (hasGradientAt_phiSub f₀ f (affineC A b) γ_k β_k xbar y (hf₀ y) (fun i => hf i y)
      (fun j => affineC_diff A b j y)).differentiableAt
  rcases hstop with ⟨ξ, hξ, hnorm⟩
  have hphi_ineq := convex_first_order hphi_conv hphi_diff xbar_next xhat
  have hg_ineq := hξ.2 xhat hxhat
  have hdist : ‖xbar_next - xhat‖ ≤ Metric.diam X := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hX.isBounded hxbar_next hxhat
  have h16 : phiSub f₀ f (affineC A b) γ_k β_k xbar xbar_next + g xbar_next -
      phiSub f₀ f (affineC A b) γ_k β_k xbar xhat - g xhat ≤ epsHat_k * Metric.diam X := by
    have hlin : inner ℝ (gradient (phiSub f₀ f (affineC A b) γ_k β_k xbar) xbar_next + ξ)
          (xbar_next - xhat) =
        -(inner ℝ (gradient (phiSub f₀ f (affineC A b) γ_k β_k xbar) xbar_next) (xhat - xbar_next) +
          inner ℝ ξ (xhat - xbar_next)) := by
      rw [inner_add_left, ← neg_sub xhat xbar_next, inner_neg_right, inner_neg_right]
      ring
    have hcs := real_inner_le_norm
      (gradient (phiSub f₀ f (affineC A b) γ_k β_k xbar) xbar_next + ξ) (xbar_next - xhat)
    have hmul := mul_le_mul hnorm hdist (norm_nonneg _) heps
    linarith
  have hxhat_pen : (∑ j : Fin n, (affineC A b j xhat) ^ 2) +
      (∑ i : Fin m, (posPart (f i xhat)) ^ 2) = 0 := by
    have h1 : ∑ j : Fin n, (affineC A b j xhat) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : A.mulVec xhat.ofLp j = b.ofLp j := by
        simpa using congrArg (fun z : Euc n => z.ofLp j) hxhat_A
      simp [affineC, hj]
    have h2 : ∑ i : Fin m, (posPart (f i xhat)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [posPart, max_eq_left (hxhat_f i)]
    linarith
  have hnorm_Ab : ∑ j : Fin n, (affineC A b j xbar_next) ^ 2 =
      ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [affineC, Real.norm_eq_abs]
  have hineq1 : (β_k / 2) * (‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 +
      ∑ i : Fin m, (posPart (f i xbar_next)) ^ 2) -
      inner ℝ yhat (WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b) -
      ∑ i : Fin m, lamhat.ofLp i * f i xbar_next ≤ epsHat_k * Metric.diam X := by
    simp only [phiSub, hxhat_pen, mul_zero, add_zero, hnorm_Ab] at h16
    linarith
  have hyoung1 : -inner ℝ yhat (WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b) ≥
      -(‖yhat‖ ^ 2 / β_k) - (β_k / 4) * ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 := by
    have hcs := real_inner_le_norm yhat (WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b)
    have hsq : 0 ≤ (‖yhat‖ / Real.sqrt β_k - (Real.sqrt β_k / 2) *
        ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖) ^ 2 := sq_nonneg _
    have hsb : Real.sqrt β_k ^ 2 = β_k := Real.sq_sqrt hβ.le
    have hsb_ne : Real.sqrt β_k ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hexp : (‖yhat‖ / Real.sqrt β_k - (Real.sqrt β_k / 2) *
        ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖) ^ 2 =
        ‖yhat‖ ^ 2 / β_k + (β_k / 4) * ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 -
        ‖yhat‖ * ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ := by
      field_simp [hsb_ne]
      rw [hsb]
      ring
    linarith
  have hyoung2 : -(∑ i : Fin m, lamhat.ofLp i * f i xbar_next) ≥
      -(‖lamhat‖ ^ 2 / β_k) - (β_k / 4) * ∑ i : Fin m, (posPart (f i xbar_next)) ^ 2 := by
    have hnorm_lam : ‖lamhat‖ ^ 2 = ∑ i : Fin m, (lamhat.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
    rw [hnorm_lam, Finset.sum_div, Finset.mul_sum]
    have hterm : ∀ i : Fin m,
        lamhat.ofLp i * f i xbar_next ≤
          (lamhat.ofLp i) ^ 2 / β_k + (β_k / 4) * (posPart (f i xbar_next)) ^ 2 := by
      intro i
      have h1 : lamhat.ofLp i * f i xbar_next ≤ lamhat.ofLp i * posPart (f i xbar_next) :=
        mul_le_mul_of_nonneg_left (le_max_right 0 (f i xbar_next)) (hlam_nn i)
      have hsq : 0 ≤ (lamhat.ofLp i / Real.sqrt β_k -
          (Real.sqrt β_k / 2) * posPart (f i xbar_next)) ^ 2 := sq_nonneg _
      have hsb : Real.sqrt β_k ^ 2 = β_k := Real.sq_sqrt hβ.le
      have hsb_ne : Real.sqrt β_k ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
      have hexp : (lamhat.ofLp i / Real.sqrt β_k -
          (Real.sqrt β_k / 2) * posPart (f i xbar_next)) ^ 2 =
          (lamhat.ofLp i) ^ 2 / β_k + (β_k / 4) * (posPart (f i xbar_next)) ^ 2 -
          lamhat.ofLp i * posPart (f i xbar_next) := by
        field_simp [hsb_ne]
        rw [hsb]
        ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    rw [Finset.sum_add_distrib] at hsum
    linarith
  have hcomb : (β_k / 4) * (‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 +
      ∑ i : Fin m, (posPart (f i xbar_next)) ^ 2) ≤
      epsHat_k * Metric.diam X + ‖yhat‖ ^ 2 / β_k + ‖lamhat‖ ^ 2 / β_k := by
    linarith
  have hmul4 : ‖WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b‖ ^ 2 +
      ∑ i : Fin m, (posPart (f i xbar_next)) ^ 2 ≤
      (4 / β_k) * (epsHat_k * Metric.diam X + ‖yhat‖ ^ 2 / β_k + ‖lamhat‖ ^ 2 / β_k) := by
    have h4b : 0 < 4 / β_k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb h4b.le
    have hcancel : 4 / β_k * (β_k / 4) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have hrhs : (4 / β_k) * (epsHat_k * Metric.diam X + ‖yhat‖ ^ 2 / β_k + ‖lamhat‖ ^ 2 / β_k) =
      4 * epsHat_k * Metric.diam X / β_k + 4 * ‖yhat‖ ^ 2 / β_k ^ 2 + 4 * ‖lamhat‖ ^ 2 / β_k ^ 2 := by
    field_simp
  linarith

theorem prove_claim_4 : claim_4 := by
  intro d m n X g f₀ f A b ρ₀ γ_k β_k epsHat_k xbar xbar_next xhat ζhat yhat lamhat
    hX hf₀ hf hρ₀ hf₀_wc hf_conv hγ hβ heps hxbar hxbar_next hxhat hstop hζ
    hkkt1 hkkt2_lam hkkt2_A hkkt2_f hkkt3
  have hsaddle :
      f₀ xhat + g xhat + (γ_k / 2) * ‖xhat - xbar‖ ^ 2 ≤
      f₀ xbar_next + g xbar_next + (γ_k / 2) * ‖xbar_next - xbar‖ ^ 2 +
        inner ℝ yhat (WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b) +
        ∑ i : Fin m, lamhat.ofLp i * f i xbar_next := by
    let ψ : Euc d → ℝ := fun x => f₀ x + (γ_k / 2) * ‖x - xbar‖ ^ 2
    have hψ_eq : phiSub f₀ f (affineC A b) γ_k 0 xbar = ψ := by
      ext x; simp [phiSub, ψ]
    have hψ_conv : ConvexOn ℝ Set.univ ψ := by
      have h0 := convexOn_phiSub_of_convex_constraints f₀ f A b ρ₀ γ_k 0 xbar
        hf₀_wc hf_conv hγ.le (le_refl 0)
      rwa [hψ_eq] at h0
    have hψ_grad : HasGradientAt ψ (gradient f₀ xhat + γ_k • (xhat - xbar)) xhat := by
      have h0 := hasGradientAt_phiSub f₀ f (affineC A b) γ_k 0 xbar xhat
        (hf₀ xhat) (fun i => hf i xhat) (fun j => affineC_diff A b j xhat)
      rw [hψ_eq] at h0
      simpa using h0
    have hψ_diff : Differentiable ℝ ψ := fun y => by
      have h0 := (hasGradientAt_phiSub f₀ f (affineC A b) γ_k 0 xbar y
        (hf₀ y) (fun i => hf i y) (fun j => affineC_diff A b j y)).differentiableAt
      rwa [hψ_eq] at h0
    have h1 := convex_first_order hψ_conv hψ_diff xhat xbar_next
    rw [hψ_grad.gradient, inner_add_left] at h1
    have h2 := hζ.2 xbar_next hxbar_next
    have h3 : ∑ i : Fin m, lamhat.ofLp i * (f i xhat + inner ℝ (gradient (f i) xhat) (xbar_next - xhat)) ≤
        ∑ i : Fin m, lamhat.ofLp i * f i xbar_next := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (convex_first_order (hf_conv i) (hf i) xhat xbar_next) (hkkt2_lam i)
    have h4 : ∑ i : Fin m, lamhat.ofLp i * (f i xhat + inner ℝ (gradient (f i) xhat) (xbar_next - xhat)) =
        inner ℝ (∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat) (xbar_next - xhat) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add, hkkt3 i, zero_add, inner_smul_left]
      simp
    have h5 : inner ℝ (WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)) (xbar_next - xhat) =
        inner ℝ yhat (WithLp.toLp 2 (A.mulVec xbar_next.ofLp) - b) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, WithLp.ofLp_toLp]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hof : (xbar_next - xhat).ofLp = xbar_next.ofLp - xhat.ofLp := rfl
      rw [hof, Matrix.mulVec_sub]
      have hxhat_eq : A.mulVec xhat.ofLp = b.ofLp := by
        ext j; exact congrArg (fun z : Euc n => z.ofLp j) hkkt2_A
      rw [hxhat_eq]
      rfl
    have hzero : inner ℝ (gradient f₀ xhat + ζhat + γ_k • (xhat - xbar) +
        WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp) +
        ∑ i : Fin m, lamhat.ofLp i • gradient (f i) xhat) (xbar_next - xhat) = 0 := by
      rw [hkkt1, inner_zero_left]
    simp only [inner_add_left] at hzero
    dsimp only [ψ] at h1
    linarith
  exact feas_sq_from_saddle hX hf₀ hf hf₀_wc hf_conv hγ hβ heps hxbar_next hxhat hstop
    hkkt2_lam hkkt2_A hkkt2_f hsaddle

private lemma mvt_bound_on_convex {d : ℕ} {X : Set (Euc d)} {h : Euc d → ℝ} {B : ℝ}
    (hXconv : Convex ℝ X) (hdiff : Differentiable ℝ h)
    (hgrad : ∀ x ∈ X, ‖gradient h x‖ ≤ B) (hB : 0 ≤ B)
    {x y : Euc d} (hx : x ∈ X) (hy : y ∈ X) :
    h y - h x ≤ B * ‖y - x‖ := by
  let φ : ℝ → ℝ := fun t => h (x + t • (y - x))
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (inner ℝ (gradient h (x + t • (y - x))) (y - x)) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      have h1 := (hasDerivAt_id t).smul_const (y - x)
      simpa using h1.const_add x
    have hf := (hdiff (x + t • (y - x))).hasGradientAt.hasFDerivAt
    exact hf.comp_hasDerivAt t hline
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht =>
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hderiv_on : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (inner ℝ (gradient h (x + t • (y - x))) (y - x)) t :=
    fun t ht => hφ_deriv t (Set.Ioo_subset_Icc_self ht)
  rcases exists_hasDerivAt_eq_slope φ (fun t => inner ℝ (gradient h (x + t • (y - x))) (y - x))
      (by norm_num : (0 : ℝ) < 1) hcont hderiv_on with ⟨c, hc, hslope⟩
  have h0 : φ 0 = h x := by simp [φ]
  have h1 : φ 1 = h y := by simp [φ]
  rw [h1, h0, sub_zero, div_one] at hslope
  have hcX : x + c • (y - x) ∈ X := by
    have heq : x + c • (y - x) = (1 - c) • x + c • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    exact hXconv hx hy (by linarith [hc.2]) hc.1.le (by ring)
  rw [← hslope]
  exact le_trans (real_inner_le_norm _ _)
    (mul_le_mul_of_nonneg_right (hgrad _ hcX) (norm_nonneg _))

set_option maxHeartbeats 800000 in
private lemma slater_saddle_exists {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {X : Set (Euc d)} {g f₀ : Euc d → ℝ} {f : Fin m → Euc d → ℝ}
    {A : Matrix (Fin n) (Fin d) ℝ} {b : Euc n}
    {B_f0 M ρ₀ γ : ℝ} {B_f : Fin m → ℝ} {x_feas xbar : Euc d}
    (hX : IsCompact X) (hXconv : Convex ℝ X)
    (hg_conv : ConvexOn ℝ X g) (hg_lsc : LowerSemicontinuousOn g X)
    (hA_rank : ∀ y : Fin n → ℝ, A.transpose.mulVec y = 0 → y = 0)
    (hf₀ : Differentiable ℝ f₀) (hf : ∀ i, Differentiable ℝ (f i))
    (hf₀_wc : IsWeaklyConvex f₀ ρ₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hBf0 : ∀ x ∈ X, max |f₀ x| ‖gradient f₀ x‖ ≤ B_f0)
    (hBf : ∀ i, ∀ x ∈ X, max |f i x| ‖gradient (f i) x‖ ≤ B_f i)
    (hM : 0 ≤ M)
    (hsubg_ne : ∀ x ∈ X, (subdiff X g x).Nonempty)
    (hsubg : ∀ x ∈ X, ∀ ζ ∈ subdiff X g x,
      ∃ ζ₁ ∈ normalCone X x, ∃ ζ₂ : Euc d, ‖ζ₂‖ ≤ M ∧ ζ = ζ₁ + ζ₂)
    (hxfeas_int : x_feas ∈ interior X)
    (hxfeas_A : WithLp.toLp 2 (A.mulVec x_feas.ofLp) = b)
    (hxfeas_f : ∀ i, f i x_feas < 0)
    (hρ₀ : 0 ≤ ρ₀) (hγ : ρ₀ < γ) (hxbar : xbar ∈ X) :
    let D := Metric.diam X
    let Q := D * (B_f0 + γ * D + M)
    let minF := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) (fun i => |f i x_feas|)
    let maxB := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) B_f
    let lmin := lambdaMinAAT hn A
    let lmax := lambdaMaxAAT hn A
    let r := Metric.infDist x_feas (frontier X)
    ∃ (xhat : Euc d) (yhat : Euc n) (lamhat : Euc m),
      xhat ∈ X ∧
      WithLp.toLp 2 (A.mulVec xhat.ofLp) = b ∧
      (∀ i, f i xhat ≤ 0) ∧
      (∀ i, 0 ≤ lamhat.ofLp i) ∧
      ‖lamhat‖ ≤ Q / minF ∧
      ‖yhat‖ ≤ (Q * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF) ∧
      ∀ x ∈ X,
        f₀ xhat + g xhat + (γ / 2) * ‖xhat - xbar‖ ^ 2 ≤
        f₀ x + g x + (γ / 2) * ‖x - xbar‖ ^ 2 +
          inner ℝ yhat (WithLp.toLp 2 (A.mulVec x.ofLp) - b) +
          ∑ i : Fin m, lamhat.ofLp i * f i x := by
  dsimp only
  set D := Metric.diam X
  set Q := D * (B_f0 + γ * D + M)
  set minF := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) (fun i => |f i x_feas|)
  set maxB := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) B_f
  set lmin := lambdaMinAAT hn A
  set lmax := lambdaMaxAAT hn A
  set r := Metric.infDist x_feas (frontier X)
  have hd : 0 < d := dim_pos_of_full_row_rank hn A hA_rank
  have hr_pos : 0 < r := infDist_frontier_pos hd hX hxfeas_int
  have hD_pos : 0 < D := diam_pos_of_interior hd hX hxfeas_int
  have hminF_pos : 0 < minF := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact abs_pos.mpr (ne_of_lt (hxfeas_f i))
  have hxfeas_X : x_feas ∈ X := interior_subset hxfeas_int
  have hBf0_nn : 0 ≤ B_f0 := le_trans (abs_nonneg _) ((le_max_left _ _).trans (hBf0 x_feas hxfeas_X))
  have hmaxB_nn : 0 ≤ maxB := by
    have h0 : (0 : ℝ) ≤ B_f ⟨0, hm⟩ :=
      le_trans (abs_nonneg _) ((le_max_left _ _).trans (hBf ⟨0, hm⟩ x_feas hxfeas_X))
    exact le_trans h0 (Finset.le_sup' B_f (Finset.mem_univ ⟨0, hm⟩))
  let h : Euc d → ℝ := fun x => f₀ x + g x + (γ / 2) * ‖x - xbar‖ ^ 2
  let Xfeas : Set (Euc d) := { x ∈ X | WithLp.toLp 2 (A.mulVec x.ofLp) = b ∧ ∀ i, f i x ≤ 0 }
  have hA_cont : Continuous (fun x : Euc d => WithLp.toLp 2 (A.mulVec x.ofLp)) := by
    apply Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
    rw [continuous_pi_iff]
    intro j
    have h1 : Continuous (fun x : Euc d => affineC A b j x + b.ofLp j) :=
      (affineC_diff A b j).continuous.add continuous_const
    simpa [affineC] using h1
  have hXfeas_closed : IsClosed Xfeas := by
    have h1 : IsClosed { x : Euc d | WithLp.toLp 2 (A.mulVec x.ofLp) = b } :=
      isClosed_eq hA_cont continuous_const
    have h2 : IsClosed { x : Euc d | ∀ i : Fin m, f i x ≤ 0 } := by
      have heq : { x : Euc d | ∀ i : Fin m, f i x ≤ 0 } =
          ⋂ i : Fin m, { x : Euc d | f i x ≤ 0 } := by ext x; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le (hf i).continuous continuous_const
    exact hX.isClosed.inter (h1.inter h2)
  have hXfeas_compact : IsCompact Xfeas := hX.of_isClosed_subset hXfeas_closed (fun _ hx => hx.1)
  have hXfeas_ne : Xfeas.Nonempty := ⟨x_feas, hxfeas_X, hxfeas_A, fun i => (hxfeas_f i).le⟩
  have hh_lsc : LowerSemicontinuousOn h Xfeas := by
    have h1 : LowerSemicontinuousOn (fun x => f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2) Xfeas :=
      (hf₀.continuous.add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).continuousOn.lowerSemicontinuousOn
    have h2 : LowerSemicontinuousOn g Xfeas := hg_lsc.mono (fun _ hx => hx.1)
    have hsum := h1.add h2
    have heq : (fun x => f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2 + g x) = h := by
      ext x; dsimp only [h]; ring
    rwa [heq] at hsum
  rcases LowerSemicontinuousOn.exists_isMinOn hXfeas_ne hXfeas_compact hh_lsc with ⟨xhat, hxhat_feas, hxhat_min⟩
  have hh_conv : ConvexOn ℝ X h := by
    have hpsi_eq : phiSub f₀ f (affineC A b) γ 0 xbar = fun x => f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2 := by
      ext x; simp [phiSub]
    have hpsi : ConvexOn ℝ Set.univ (fun x => f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2) := by
      have h0 := convexOn_phiSub_of_convex_constraints f₀ f A b ρ₀ γ 0 xbar
        hf₀_wc hf_conv hγ.le (le_refl 0)
      rwa [hpsi_eq] at h0
    have hsum := (hpsi.subset (Set.subset_univ X) hXconv).add hg_conv
    have heq : ((fun x => f₀ x + (γ / 2) * ‖x - xbar‖ ^ 2) + g) = h := by
      ext x; simp [h]; ring
    rwa [heq] at hsum
  let C : Set (ℝ × Euc n × Euc m) :=
    { p | ∃ x ∈ X, h x - h xhat < p.1 ∧
      WithLp.toLp 2 (A.mulVec x.ofLp) - b = p.2.1 ∧
      ∀ i : Fin m, f i x ≤ p.2.2.ofLp i }
  have hC_conv : Convex ℝ C := by
    rintro ⟨t₁, u₁, v₁⟩ ⟨x₁, hx₁, ht₁, hu₁, hv₁⟩ ⟨t₂, u₂, v₂⟩ ⟨x₂, hx₂, ht₂, hu₂, hv₂⟩ a b' ha hb' hab
    refine ⟨a • x₁ + b' • x₂, hXconv hx₁ hx₂ ha hb' hab, ?_, ?_, ?_⟩
    · have hh_ineq := hh_conv.2 hx₁ hx₂ ha hb' hab
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hh_ineq ⊢
      by_cases ha0 : a = 0
      · have hb1 : b' = 1 := by linarith
        subst ha0; subst hb1
        simp only [zero_mul, one_mul, zero_add] at hh_ineq ⊢
        linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * (h x₁ - h xhat) < a * t₁ := mul_lt_mul_of_pos_left ht₁ hap
        have h2 : b' * (h x₂ - h xhat) ≤ b' * t₂ := mul_le_mul_of_nonneg_left ht₂.le hb'
        have hhat : a * h xhat + b' * h xhat = h xhat := by
          calc a * h xhat + b' * h xhat = (a + b') * h xhat := by ring
            _ = h xhat := by rw [hab, one_mul]
        linarith
    · ext j
      have hof : (a • x₁ + b' • x₂).ofLp = a • x₁.ofLp + b' • x₂.ofLp := rfl
      have h1j : A.mulVec x₁.ofLp j - b.ofLp j = u₁.ofLp j := by
        simpa [PiLp.sub_apply] using congrArg (fun z : Euc n => z.ofLp j) hu₁
      have h2j : A.mulVec x₂.ofLp j - b.ofLp j = u₂.ofLp j := by
        simpa [PiLp.sub_apply] using congrArg (fun z : Euc n => z.ofLp j) hu₂
      change A.mulVec (a • x₁ + b' • x₂).ofLp j - b.ofLp j = a * u₁.ofLp j + b' * u₂.ofLp j
      rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hbj : a * b.ofLp j + b' * b.ofLp j = b.ofLp j := by
        calc a * b.ofLp j + b' * b.ofLp j = (a + b') * b.ofLp j := by ring
          _ = b.ofLp j := by rw [hab, one_mul]
      have hu1' : a * (A.mulVec x₁.ofLp j - b.ofLp j) = a * u₁.ofLp j := congrArg (a * ·) h1j
      have hu2' : b' * (A.mulVec x₂.ofLp j - b.ofLp j) = b' * u₂.ofLp j := congrArg (b' * ·) h2j
      linarith
    · intro i
      have hfi := (hf_conv i).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb' hab
      simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply] at hfi ⊢
      have h1 := mul_le_mul_of_nonneg_left (hv₁ i) ha
      have h2 := mul_le_mul_of_nonneg_left (hv₂ i) hb'
      linarith
  have h0_notC : (0 : ℝ × Euc n × Euc m) ∉ C := by
    rintro ⟨x, hxX, ht, hu, hv⟩
    have hx_feas : x ∈ Xfeas := ⟨hxX, sub_eq_zero.mp hu, hv⟩
    have hmin : h xhat ≤ h x := hxhat_min hx_feas
    have ht0 : h x - h xhat < 0 := ht
    linarith
  have hintC_ne : (interior C).Nonempty := by
    have hAAt_pos : (A * A.transpose).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨mul_transpose_isHermitian A, ?_⟩
      intro u hu
      rcases lmin_mul_norm_sq_le hn A hA_rank with ⟨hlmin_pos, _, hquad_le⟩
      have hu_ne : (WithLp.toLp 2 u : Euc n) ≠ 0 := by
        intro hz
        apply hu
        ext j
        exact congrArg (fun z : Euc n => z.ofLp j) hz
      have hnorm_pos : 0 < ‖(WithLp.toLp 2 u : Euc n)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      have h1 := hquad_le (WithLp.toLp 2 u)
      have hquad : dotProduct (star u) ((A * A.transpose).mulVec u) =
          ‖WithLp.toLp 2 (A.transpose.mulVec u)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [star_trivial, Real.norm_eq_abs, sq_abs]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp [dotProduct, sq]
      rw [hquad]
      have : 0 < lmin * ‖(WithLp.toLp 2 u : Euc n)‖ ^ 2 := mul_pos hlmin_pos hnorm_pos
      linarith
    have hAAt_unit : IsUnit (A * A.transpose).det := isUnit_iff_ne_zero.mpr hAAt_pos.det_pos.ne'
    let B : Matrix (Fin d) (Fin n) ℝ := A.transpose * (A * A.transpose)⁻¹
    have hAB : A * B = 1 := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAAt_unit]
    let lift : Euc n → Euc d := fun u => x_feas + WithLp.toLp 2 (B.mulVec u.ofLp)
    have hlift_cont : Continuous lift := by
      refine continuous_const.add ?_
      apply Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
      rw [continuous_pi_iff]
      intro l
      simp only [Matrix.mulVec, dotProduct]
      have hsum_cont : ∀ (s : Finset (Fin n)), Continuous (fun u : Euc n => ∑ j ∈ s, B l j * u.ofLp j) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using (continuous_const : Continuous (fun _ : Euc n => (0 : ℝ)))
        | cons a s ha ih =>
          have hterm : Continuous (fun u : Euc n => B l a * u.ofLp a) :=
            continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a)
          have heq : (fun u : Euc n => ∑ j ∈ Finset.cons a s ha, B l j * u.ofLp j) =
              (fun u : Euc n => B l a * u.ofLp a + ∑ j ∈ s, B l j * u.ofLp j) := by
            ext u; exact Finset.sum_cons ha
          rw [heq]
          exact hterm.add ih
      exact hsum_cont Finset.univ
    have hlift_0 : lift 0 = x_feas := by
      ext l
      simp [lift]
    have hlift_A : ∀ u : Euc n, WithLp.toLp 2 (A.mulVec (lift u).ofLp) - b = u := by
      intro u
      ext j
      have hof : (lift u).ofLp = x_feas.ofLp + B.mulVec u.ofLp := rfl
      have h0j := congrArg (fun z : Euc n => z.ofLp j) hxfeas_A
      simp only [PiLp.sub_apply] at h0j ⊢
      rw [hof, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, h0j]
      ring
    have hopen_u : { u : Euc n | lift u ∈ interior X ∧ ∀ i, f i (lift u) < 0 } ∈ nhds (0 : Euc n) := by
      have h1 : { u : Euc n | lift u ∈ interior X } ∈ nhds (0 : Euc n) :=
        hlift_cont.continuousAt.preimage_mem_nhds (by rw [hlift_0]; exact isOpen_interior.mem_nhds hxfeas_int)
      have h2 : { u : Euc n | ∀ i : Fin m, f i (lift u) < 0 } ∈ nhds (0 : Euc n) := by
        have heq : { u : Euc n | ∀ i : Fin m, f i (lift u) < 0 } =
            ⋂ i ∈ (Finset.univ : Finset (Fin m)), { u : Euc n | f i (lift u) < 0 } := by
          ext u; simp
        rw [heq]
        exact (Filter.biInter_finset_mem Finset.univ).mpr fun i _ =>
          ((hf i).continuous.comp hlift_cont).continuousAt.preimage_mem_nhds
            (isOpen_Iio.mem_nhds (by show f i (lift 0) < 0; rw [hlift_0]; exact hxfeas_f i))
      exact Filter.inter_mem h1 h2
    rcases Metric.mem_nhds_iff.mp hopen_u with ⟨δ, hδ, hδ_sub⟩
    have hM_val : ∃ T : ℝ, ∀ u ∈ Metric.ball (0 : Euc n) (δ / 2), h (lift u) - h xhat < T := by
      have hbd_f0 : ∀ x ∈ X, f₀ x ≤ B_f0 := fun x hx => (le_abs_self _).trans ((le_max_left _ _).trans (hBf0 x hx))
      have hbd_g : ∃ Mg : ℝ, ∀ u ∈ Metric.ball (0 : Euc n) (δ / 2), g (lift u) ≤ Mg := by
        rcases hsubg_ne x_feas hxfeas_X with ⟨ζ₀, hζ₀⟩
        refine ⟨g x_feas + ‖ζ₀‖ * D + M * D + 1, fun u hu => ?_⟩
        have huX : lift u ∈ interior X := (hδ_sub (Metric.ball_subset_ball (by linarith) hu)).1
        rcases hsubg_ne (lift u) (interior_subset huX) with ⟨ζu, hζu⟩
        rcases hsubg (lift u) (interior_subset huX) ζu hζu with ⟨ζ₁, hζ₁, ζ₂, hζ₂, hζ_eq⟩
        have hζ₁_zero : ζ₁ = 0 := by
          by_contra hne
          rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp huX) with ⟨ε, hε, hεb⟩
          let y := lift u + (ε / (2 * ‖ζ₁‖)) • ζ₁
          have hyX : y ∈ X := by
            apply hεb
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : y - lift u = (ε / (2 * ‖ζ₁‖)) • ζ₁ := by simp [y]
            rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
            have hnp : 0 < ‖ζ₁‖ := norm_pos_iff.mpr hne
            have : ε / (2 * ‖ζ₁‖) * ‖ζ₁‖ = ε / 2 := by field_simp
            linarith
          have hnc := hζ₁.2 y hyX
          have hdiff : y - lift u = (ε / (2 * ‖ζ₁‖)) • ζ₁ := by simp [y]
          rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq] at hnc
          have hnp : 0 < ‖ζ₁‖ := norm_pos_iff.mpr hne
          have hpos : 0 < ε / (2 * ‖ζ₁‖) * ‖ζ₁‖ ^ 2 := by positivity
          linarith
        have hζu_bd : ‖ζu‖ ≤ M := by simpa [hζ_eq, hζ₁_zero] using hζ₂
        have hg_ineq := hζu.2 x_feas hxfeas_X
        have hcs : inner ℝ ζu (lift u - x_feas) ≤ M * D := by
          have hd1 : ‖lift u - x_feas‖ ≤ D := by
            rw [← dist_eq_norm]
            exact Metric.dist_le_diam_of_mem hX.isBounded (interior_subset huX) hxfeas_X
          exact le_trans (real_inner_le_norm _ _) (mul_le_mul hζu_bd hd1 (norm_nonneg _) hM)
        have hneg : inner ℝ ζu (x_feas - lift u) = -inner ℝ ζu (lift u - x_feas) := by
          rw [← neg_sub (lift u) x_feas, inner_neg_right]
        have hnn : 0 ≤ ‖ζ₀‖ * D := by positivity
        linarith
      rcases hbd_g with ⟨Mg, hMg⟩
      refine ⟨B_f0 + Mg + (γ / 2) * D ^ 2 - h xhat + 1, fun u hu => ?_⟩
      have huX : lift u ∈ X := interior_subset (hδ_sub (Metric.ball_subset_ball (by linarith) hu)).1
      have hd1 : ‖lift u - xbar‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hX.isBounded huX hxbar
      have hsq : ‖lift u - xbar‖ ^ 2 ≤ D ^ 2 := by nlinarith [norm_nonneg (lift u - xbar)]
      have h1 := hbd_f0 (lift u) huX
      have h2 := hMg u hu
      have hγ_pos : 0 < γ := lt_of_le_of_lt hρ₀ hγ
      dsimp only [h]
      nlinarith
    rcases hM_val with ⟨T, hT⟩
    let U : Set (ℝ × Euc n × Euc m) :=
      Set.Ioi T ×ˢ (Metric.ball (0 : Euc n) (δ / 2) ×ˢ { v : Euc m | ∀ i, 0 < v.ofLp i })
    have hU_open : IsOpen U := by
      refine isOpen_Ioi.prod (Metric.isOpen_ball.prod ?_)
      have heq : { v : Euc m | ∀ i : Fin m, 0 < v.ofLp i } =
          ⋂ i : Fin m, { v : Euc m | 0 < v.ofLp i } := by ext v; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    have hU_sub : U ⊆ C := by
      rintro ⟨t, u, v⟩ ⟨ht, hu, hv⟩
      have hu' := hδ_sub (Metric.ball_subset_ball (by linarith) hu)
      refine ⟨lift u, interior_subset hu'.1, lt_trans (hT u hu) ht, hlift_A u, fun i => ?_⟩
      linarith [hu'.2 i, hv i]
    have hU_ne : U.Nonempty :=
      ⟨(T + 1, 0, WithLp.toLp 2 (fun _ => (1 : ℝ))),
        by simp [U, Metric.mem_ball_self (by linarith : 0 < δ / 2)]⟩
    rcases hU_ne with ⟨p₀, hp₀⟩
    exact ⟨p₀, interior_maximal hU_sub hU_open hp₀⟩
  have h0_not_intC : (0 : ℝ × Euc n × Euc m) ∉ interior C := fun hmem => h0_notC (interior_subset hmem)
  rcases geometric_hahn_banach_point_open hC_conv.interior isOpen_interior h0_not_intC with ⟨L, hL⟩
  have hL_ge : ∀ p ∈ C, 0 ≤ L p := by
    intro p hp
    have hcl : p ∈ closure (interior C) := by
      rw [hC_conv.closure_interior_eq_closure_of_nonempty_interior hintC_ne]
      exact subset_closure hp
    have hL0 : L 0 = 0 := map_zero L
    have hgt : interior C ⊆ { q | (0 : ℝ) ≤ L q } := fun q hq => by
      change (0 : ℝ) ≤ L q
      linarith [hL q hq]
    have hclosed : IsClosed { q | (0 : ℝ) ≤ L q } := isClosed_le continuous_const L.continuous
    exact closure_minimal hgt hclosed hcl
  have hL_ne : L ≠ 0 := by
    intro h0
    rcases hintC_ne with ⟨p₀, hp₀⟩
    have hlt := hL p₀ hp₀
    simp [h0] at hlt
  let α : ℝ := L (1, 0, 0)
  let L_u : Euc n →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.inr ℝ ℝ (Euc n × Euc m)).comp
    (ContinuousLinearMap.inl ℝ (Euc n) (Euc m)))
  let L_v : Euc m →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.inr ℝ ℝ (Euc n × Euc m)).comp
    (ContinuousLinearMap.inr ℝ (Euc n) (Euc m)))
  let y_raw : Euc n := (InnerProductSpace.toDual ℝ (Euc n)).symm L_u
  let lam_raw : Euc m := (InnerProductSpace.toDual ℝ (Euc m)).symm L_v
  have hL_eval : ∀ (t : ℝ) (u : Euc n) (v : Euc m),
      L (t, u, v) = α * t + inner ℝ y_raw u + inner ℝ lam_raw v := by
    intro t u v
    have hdecomp : (t, u, v) = t • ((1 : ℝ), (0 : Euc n), (0 : Euc m)) +
        (0, u, 0) + (0, 0, v) := by
      ext <;> simp
    rw [hdecomp, map_add, map_add, map_smul, smul_eq_mul, mul_comm t α]
    have hu : L (0, u, 0) = inner ℝ y_raw u := by
      change L_u u = inner ℝ ((InnerProductSpace.toDual ℝ (Euc n)).symm L_u) u
      rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    have hv : L (0, 0, v) = inner ℝ lam_raw v := by
      change L_v v = inner ℝ ((InnerProductSpace.toDual ℝ (Euc m)).symm L_v) v
      rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hu, hv]
  have hα_nn : 0 ≤ α := by
    by_contra hneg
    push_neg at hneg
    have hmem : ∀ s : ℝ, 0 < s → (s, (0 : Euc n), (0 : Euc m)) ∈ C := fun s hs =>
      ⟨xhat, hxhat_feas.1, by linarith, sub_eq_zero.mpr hxhat_feas.2.1, hxhat_feas.2.2⟩
    have h1 := hL_ge _ (hmem 1 zero_lt_one)
    rw [hL_eval, inner_zero_right, inner_zero_right] at h1
    linarith
  have hlam_raw_nn : ∀ i : Fin m, 0 ≤ lam_raw.ofLp i := by
    intro i
    by_contra hneg
    push_neg at hneg
    let e_i : Euc m := WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)
    have he_in : inner ℝ lam_raw e_i = lam_raw.ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, e_i, WithLp.ofLp_toLp, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    let s : ℝ := (α + 1) / (-lam_raw.ofLp i)
    have hneg_pos : 0 < -lam_raw.ofLp i := by linarith
    have hs_pos : 0 < s := div_pos (by linarith) hneg_pos
    have hmem : (1, (0 : Euc n), s • e_i) ∈ C := by
      refine ⟨xhat, hxhat_feas.1, by norm_num, sub_eq_zero.mpr hxhat_feas.2.1, fun j => ?_⟩
      have hfj := hxhat_feas.2.2 j
      simp only [PiLp.smul_apply, e_i, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; simp only [ite_true, mul_one]; linarith
      · simp only [hj, ite_false, mul_zero]; exact hfj
    have h1 := hL_ge _ hmem
    rw [hL_eval, inner_zero_right, inner_smul_right, he_in] at h1
    have hcalc : s * lam_raw.ofLp i = -(α + 1) := by
      dsimp only [s]
      field_simp [hneg.ne]
    linarith
  have hsep_all : ∀ x ∈ X,
      0 ≤ α * (h x - h xhat) + inner ℝ y_raw (WithLp.toLp 2 (A.mulVec x.ofLp) - b) +
        ∑ i : Fin m, lam_raw.ofLp i * f i x := by
    intro x hx
    have hfor : ∀ ε : ℝ, 0 < ε →
        0 ≤ α * (h x - h xhat + ε) + inner ℝ y_raw (WithLp.toLp 2 (A.mulVec x.ofLp) - b) +
          ∑ i : Fin m, lam_raw.ofLp i * f i x := by
      intro ε hε
      let fv : Euc m := WithLp.toLp 2 (fun i => f i x)
      have hmem : (h x - h xhat + ε, WithLp.toLp 2 (A.mulVec x.ofLp) - b, fv) ∈ C :=
        ⟨x, hx, by linarith, rfl, fun i => le_refl _⟩
      have h1 := hL_ge _ hmem
      rw [hL_eval] at h1
      have hfv : inner ℝ lam_raw fv = ∑ i : Fin m, lam_raw.ofLp i * f i x := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [fv, dotProduct, mul_comm]
      rwa [hfv] at h1
    by_contra hneg
    push_neg at hneg
    set val := α * (h x - h xhat) + inner ℝ y_raw (WithLp.toLp 2 (A.mulVec x.ofLp) - b) +
      ∑ i : Fin m, lam_raw.ofLp i * f i x
    have h1 := hfor ((-val) / (2 * (α + 1))) (div_pos (by linarith) (by linarith))
    have hcalc : α * ((-val) / (2 * (α + 1))) ≤ (-val) / 2 := by
      have hα1 : 0 < α + 1 := by linarith
      have : α / (α + 1) ≤ 1 := (div_le_one hα1).mpr (by linarith)
      have hpos : 0 ≤ (-val) / 2 := by linarith
      have heq : α * ((-val) / (2 * (α + 1))) = (α / (α + 1)) * ((-val) / 2) := by
        field_simp [hα1.ne']
      rw [heq]
      nlinarith
    linarith
  have hα_pos : 0 < α := by
    apply lt_of_le_of_ne hα_nn
    intro hα0
    have hα0' : α = 0 := hα0.symm
    have hlam0 : lam_raw = 0 := by
      have h1 := hsep_all x_feas hxfeas_X
      rw [hα0', zero_mul, zero_add, hxfeas_A, sub_self, inner_zero_right, zero_add] at h1
      ext i
      have hterm_le : ∀ j : Fin m, lam_raw.ofLp j * f j x_feas ≤ 0 := fun j =>
        mul_nonpos_of_nonneg_of_nonpos (hlam_raw_nn j) (hxfeas_f j).le
      have hi0 : lam_raw.ofLp i * f i x_feas = 0 := by
        have hsum_le : ∑ j ∈ Finset.univ.erase i, lam_raw.ofLp j * f j x_feas ≤ 0 :=
          Finset.sum_nonpos fun j _ => hterm_le j
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => lam_raw.ofLp j * f j x_feas)
          (Finset.mem_univ i)
        linarith [hterm_le i]
      exact (mul_eq_zero.mp hi0).resolve_right (ne_of_lt (hxfeas_f i))
    have hy0 : y_raw = 0 := by
      have hAT0 : A.transpose.mulVec y_raw.ofLp = 0 := by
        by_contra hne
        let v : Euc d := WithLp.toLp 2 (A.transpose.mulVec y_raw.ofLp)
        have hv_ne : v ≠ 0 := by
          intro hz
          apply hne
          ext l
          exact congrArg (fun z : Euc d => z.ofLp l) hz
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxfeas_int) with ⟨ε, hε, hεb⟩
        let x := x_feas - (ε / (2 * ‖v‖)) • v
        have hxX : x ∈ X := by
          apply hεb
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x - x_feas = -(ε / (2 * ‖v‖)) • v := by simp [x]
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
          have : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
          linarith
        have h1 := hsep_all x hxX
        rw [hα0', zero_mul, zero_add, hlam0] at h1
        simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
        have hinner : inner ℝ y_raw (WithLp.toLp 2 (A.mulVec x.ofLp) - b) =
            -(ε / (2 * ‖v‖)) * ‖v‖ ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, WithLp.ofLp_toLp]
          have hof : x.ofLp = x_feas.ofLp - (ε / (2 * ‖v‖)) • v.ofLp := rfl
          have hAx0 : A.mulVec x_feas.ofLp = b.ofLp := by
            ext j; exact congrArg (fun z : Euc n => z.ofLp j) hxfeas_A
          have hdiff : (WithLp.toLp 2 (A.mulVec x.ofLp) - b).ofLp =
              -(ε / (2 * ‖v‖)) • (A.mulVec v.ofLp) := by
            ext j
            simp only [PiLp.sub_apply, WithLp.ofLp_toLp, hof, Matrix.mulVec_sub,
              Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hAx0, neg_smul,
              Pi.neg_apply]
            ring
          rw [hdiff, smul_dotProduct, smul_eq_mul, dotProduct_comm, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose]
          have hvv : dotProduct (A.transpose.mulVec y_raw.ofLp) v.ofLp = ‖v‖ ^ 2 := by
            have hv_eq : A.transpose.mulVec y_raw.ofLp = v.ofLp := rfl
            rw [hv_eq, EuclideanSpace.norm_sq_eq]
            simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hvv]
        rw [hinner] at h1
        have hpos : 0 < ε / (2 * ‖v‖) * ‖v‖ ^ 2 := by positivity
        linarith
      have hvec := hA_rank y_raw.ofLp hAT0
      ext j
      exact congrFun hvec j
    apply hL_ne
    apply ContinuousLinearMap.ext
    rintro ⟨t, u, v⟩
    rw [hL_eval, hα0', hy0, hlam0]
    simp
  let yhat : Euc n := α⁻¹ • y_raw
  let lamhat : Euc m := α⁻¹ • lam_raw
  have hlam_nn : ∀ i, 0 ≤ lamhat.ofLp i := fun i => mul_nonneg (inv_nonneg.mpr hα_pos.le) (hlam_raw_nn i)
  have hsaddle : ∀ x ∈ X,
      h xhat ≤ h x + inner ℝ yhat (WithLp.toLp 2 (A.mulVec x.ofLp) - b) +
        ∑ i : Fin m, lamhat.ofLp i * f i x := by
    intro x hx
    have h1 := hsep_all x hx
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
    rw [mul_zero, mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul,
      Finset.mul_sum] at hmul
    have hy_eq : α⁻¹ * inner ℝ y_raw (WithLp.toLp 2 (A.mulVec x.ofLp) - b) =
        inner ℝ yhat (WithLp.toLp 2 (A.mulVec x.ofLp) - b) := by
      simp [yhat, inner_smul_left]
    have hlam_eq : ∑ i : Fin m, α⁻¹ * (lam_raw.ofLp i * f i x) =
        ∑ i : Fin m, lamhat.ofLp i * f i x := by
      refine Finset.sum_congr rfl fun i _ => by simp [lamhat, mul_assoc]
    rw [hy_eq, hlam_eq] at hmul
    linarith
  have hh_diff_bd : ∀ x ∈ interior X, h x - h xhat ≤ Q := by
    intro x hx_int
    have hxX : x ∈ X := interior_subset hx_int
    have hd1 : ‖x - xhat‖ ≤ D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hX.isBounded hxX hxhat_feas.1
    have hd2 : ‖x - xbar‖ ≤ D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hX.isBounded hxX hxbar
    have hd3 : ‖xhat - xbar‖ ≤ D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hX.isBounded hxhat_feas.1 hxbar
    have hf0_bd : f₀ x - f₀ xhat ≤ B_f0 * D := by
      have h1 := mvt_bound_on_convex hXconv hf₀ (fun z hz => (le_max_right _ _).trans (hBf0 z hz))
        hBf0_nn hxhat_feas.1 hxX
      exact le_trans h1 (mul_le_mul_of_nonneg_left hd1 hBf0_nn)
    have hprox_bd : (γ / 2) * ‖x - xbar‖ ^ 2 - (γ / 2) * ‖xhat - xbar‖ ^ 2 ≤ γ * D ^ 2 := by
      have hdiff_sq : ‖x - xbar‖ ^ 2 - ‖xhat - xbar‖ ^ 2 =
          (‖x - xbar‖ - ‖xhat - xbar‖) * (‖x - xbar‖ + ‖xhat - xbar‖) := by ring
      have htri : ‖x - xbar‖ - ‖xhat - xbar‖ ≤ ‖x - xhat‖ := by
        have := norm_sub_norm_le (x - xbar) (xhat - xbar)
        simpa [sub_sub_sub_cancel_right] using this
      have hsum_le : ‖x - xbar‖ + ‖xhat - xbar‖ ≤ 2 * D := by linarith
      have hnn : 0 ≤ ‖x - xbar‖ + ‖xhat - xbar‖ := by positivity
      have hprod : (‖x - xbar‖ - ‖xhat - xbar‖) * (‖x - xbar‖ + ‖xhat - xbar‖) ≤ D * (2 * D) := by
        calc (‖x - xbar‖ - ‖xhat - xbar‖) * (‖x - xbar‖ + ‖xhat - xbar‖)
            ≤ ‖x - xhat‖ * (‖x - xbar‖ + ‖xhat - xbar‖) := mul_le_mul_of_nonneg_right htri hnn
          _ ≤ D * (2 * D) := mul_le_mul hd1 hsum_le hnn hD_pos.le
      have hγ_pos : 0 < γ := lt_of_le_of_lt hρ₀ hγ
      nlinarith
    have hg_bd : g x - g xhat ≤ M * D := by
      rcases hsubg_ne x hxX with ⟨ζ, hζ⟩
      rcases hsubg x hxX ζ hζ with ⟨ζ₁, hζ₁, ζ₂, hζ₂, hζ_eq⟩
      have hζ₁_zero : ζ₁ = 0 := by
        by_contra hne
        rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int) with ⟨ε, hε, hεb⟩
        let y := x + (ε / (2 * ‖ζ₁‖)) • ζ₁
        have hyX : y ∈ X := by
          apply hεb
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : y - x = (ε / (2 * ‖ζ₁‖)) • ζ₁ := by simp [y]
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hnp : 0 < ‖ζ₁‖ := norm_pos_iff.mpr hne
          have : ε / (2 * ‖ζ₁‖) * ‖ζ₁‖ = ε / 2 := by field_simp
          linarith
        have hnc := hζ₁.2 y hyX
        have hdiff : y - x = (ε / (2 * ‖ζ₁‖)) • ζ₁ := by simp [y]
        rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq] at hnc
        have hnp : 0 < ‖ζ₁‖ := norm_pos_iff.mpr hne
        have hpos : 0 < ε / (2 * ‖ζ₁‖) * ‖ζ₁‖ ^ 2 := by positivity
        linarith
      have hζ_norm : ‖ζ‖ ≤ M := by simpa [hζ_eq, hζ₁_zero] using hζ₂
      have hsub := hζ.2 xhat hxhat_feas.1
      have hneg : inner ℝ ζ (xhat - x) = -inner ℝ ζ (x - xhat) := by
        rw [← neg_sub x xhat, inner_neg_right]
      have hcs : inner ℝ ζ (x - xhat) ≤ M * D :=
        le_trans (real_inner_le_norm _ _) (mul_le_mul hζ_norm hd1 (norm_nonneg _) hM)
      linarith
    have hQ_eq : Q = B_f0 * D + γ * D ^ 2 + M * D := by dsimp only [Q]; ring
    dsimp only [h]
    linarith
  have hlam_l1 : ∑ i : Fin m, |lamhat.ofLp i| ≤ Q / minF := by
    have h1 := hsaddle x_feas hxfeas_X
    rw [hxfeas_A, sub_self, inner_zero_right, add_zero] at h1
    have h2 := hh_diff_bd x_feas hxfeas_int
    have hsum_abs : ∑ i : Fin m, lamhat.ofLp i * |f i x_feas| = -(∑ i : Fin m, lamhat.ofLp i * f i x_feas) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [abs_of_neg (hxfeas_f i)]; ring
    rw [le_div_iff₀ hminF_pos]
    have hmin_le : (∑ i : Fin m, |lamhat.ofLp i|) * minF ≤ ∑ i : Fin m, lamhat.ofLp i * |f i x_feas| := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_of_nonneg (hlam_nn i)]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hlam_nn i)
    linarith
  have hlam_bd : ‖lamhat‖ ≤ Q / minF := le_trans (norm_le_sum_abs_euc lamhat) hlam_l1
  have hAy_bd : ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ ≤ Q * (1 / D + 1 / r + maxB / minF) := by
    let v : Euc d := WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)
    have hQ_nn : 0 ≤ Q := by
      have hγ_pos : 0 < γ := lt_of_le_of_lt hρ₀ hγ
      dsimp only [Q]
      positivity
    by_cases hv0 : v = 0
    · change ‖v‖ ≤ Q * (1 / D + 1 / r + maxB / minF)
      rw [hv0, norm_zero]
      positivity
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hball_int : Metric.ball x_feas r ⊆ interior X :=
        interior_maximal (Metric.ball_subset_closedBall.trans
          (closedBall_infDist_frontier_subset hX.isClosed hxfeas_int)) Metric.isOpen_ball
      have hfor_t : ∀ t : ℝ, 0 < t → t < r →
          t * ‖v‖ ≤ Q + t * ((Q / minF) * maxB) := by
        intro t ht htr
        let x := x_feas - (t / ‖v‖) • v
        have hx_int : x ∈ interior X := by
          apply hball_int
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x - x_feas = -(t / ‖v‖) • v := by simp [x]
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
          have : t / ‖v‖ * ‖v‖ = t := by field_simp
          linarith
        have h1 := hsaddle x (interior_subset hx_int)
        have h2 := hh_diff_bd x hx_int
        have hinner : inner ℝ yhat (WithLp.toLp 2 (A.mulVec x.ofLp) - b) = -(t * ‖v‖) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial]
          have hof : x.ofLp = x_feas.ofLp - (t / ‖v‖) • v.ofLp := rfl
          have hAx0 : A.mulVec x_feas.ofLp = b.ofLp := by
            ext j; exact congrArg (fun z : Euc n => z.ofLp j) hxfeas_A
          have hdiff : (WithLp.toLp 2 (A.mulVec x.ofLp) - b).ofLp =
              (-(t / ‖v‖)) • (A.mulVec v.ofLp) := by
            ext j
            simp only [PiLp.sub_apply, hof, Matrix.mulVec_sub,
              Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hAx0]
            ring
          rw [hdiff, smul_dotProduct, smul_eq_mul, dotProduct_comm, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose]
          have hvv : dotProduct (A.transpose.mulVec yhat.ofLp) v.ofLp = ‖v‖ ^ 2 := by
            have hv_eq : A.transpose.mulVec yhat.ofLp = v.ofLp := rfl
            rw [hv_eq, EuclideanSpace.norm_sq_eq]
            simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hvv]
          field_simp [hvn.ne']
        have hf_bd : ∑ i : Fin m, lamhat.ofLp i * f i x ≤ t * ((Q / minF) * maxB) := by
          have hdist_xf : ‖x - x_feas‖ = t := by
            have hdiff : x - x_feas = -(t / ‖v‖) • v := by simp [x]
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
            field_simp [hvn.ne']
          have hterm : ∀ i : Fin m, lamhat.ofLp i * f i x ≤ |lamhat.ofLp i| * (maxB * t) := by
            intro i
            have hBi_nn : 0 ≤ B_f i :=
              le_trans (abs_nonneg _) ((le_max_left _ _).trans (hBf i x_feas hxfeas_X))
            have hmvt := mvt_bound_on_convex hXconv (hf i)
              (fun z hz => (le_max_right _ _).trans (hBf i z hz)) hBi_nn hxfeas_X (interior_subset hx_int)
            rw [hdist_xf] at hmvt
            have hfi_le : f i x ≤ maxB * t := by
              have hBi_le : B_f i ≤ maxB := Finset.le_sup' B_f (Finset.mem_univ i)
              have := mul_le_mul_of_nonneg_right hBi_le ht.le
              linarith [hxfeas_f i]
            rw [abs_of_nonneg (hlam_nn i)]
            exact mul_le_mul_of_nonneg_left hfi_le (hlam_nn i)
          calc ∑ i : Fin m, lamhat.ofLp i * f i x
              ≤ ∑ i : Fin m, |lamhat.ofLp i| * (maxB * t) := Finset.sum_le_sum fun i _ => hterm i
            _ = (∑ i : Fin m, |lamhat.ofLp i|) * (maxB * t) := by rw [Finset.sum_mul]
            _ ≤ (Q / minF) * (maxB * t) := mul_le_mul_of_nonneg_right hlam_l1 (by positivity)
            _ = t * ((Q / minF) * maxB) := by ring
        linarith
      have hle_r : r * ‖v‖ ≤ Q + r * ((Q / minF) * maxB) := by
        by_contra hgt
        push Not at hgt
        set gap := r * ‖v‖ - (Q + r * ((Q / minF) * maxB))
        have hgap_pos : 0 < gap := sub_pos.mpr hgt
        have hden_pos : 0 < 2 * (‖v‖ + 1) := by linarith
        let ε := min (r / 2) (gap / (2 * (‖v‖ + 1)))
        have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hgap_pos hden_pos)
        have hε_lt : r - ε < r := by linarith
        have hε_gt : 0 < r - ε := by
          have : ε ≤ r / 2 := min_le_left _ _
          linarith
        have hstep := hfor_t (r - ε) hε_gt hε_lt
        have hε_bd : ε * ‖v‖ ≤ gap / 2 := by
          have h1 : ε ≤ gap / (2 * (‖v‖ + 1)) := min_le_right _ _
          have h2 : ε * ‖v‖ ≤ gap / (2 * (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right h1 hvn.le
          have hv1 : 0 < ‖v‖ + 1 := by linarith
          have h3 : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one hv1).mpr (by linarith)
          have h4 : gap / (2 * (‖v‖ + 1)) * ‖v‖ = (gap / 2) * (‖v‖ / (‖v‖ + 1)) := by
            field_simp [hv1.ne']
          have h5 : (gap / 2) * (‖v‖ / (‖v‖ + 1)) ≤ (gap / 2) * 1 :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
          linarith
        have hcoef_nn : 0 ≤ (Q / minF) * maxB := mul_nonneg (div_nonneg hQ_nn hminF_pos.le) hmaxB_nn
        have hnn : 0 ≤ ε * ((Q / minF) * maxB) := mul_nonneg hε_pos.le hcoef_nn
        have hlin : (r - ε) * ‖v‖ = r * ‖v‖ - ε * ‖v‖ := by ring
        have hlin2 : (r - ε) * ((Q / minF) * maxB) = r * ((Q / minF) * maxB) - ε * ((Q / minF) * maxB) := by ring
        linarith
      have hdiv : ‖v‖ ≤ Q / r + (Q / minF) * maxB := by
        rw [← mul_le_mul_iff_right₀ hr_pos]
        have hrhs : (Q / r + Q / minF * maxB) * r = Q + r * ((Q / minF) * maxB) := by
          field_simp [hr_pos.ne']
        linarith
      have hQD_nn : 0 ≤ Q / D := by positivity
      have hrhs_eq : Q * (1 / D + 1 / r + maxB / minF) = Q / D + Q / r + (Q / minF) * maxB := by
        ring
      linarith
  rcases lmin_mul_norm_sq_le hn A hA_rank with ⟨hlmin_pos, hlmin_le_lmax, hquad_le⟩
  have hy_bd : ‖yhat‖ ≤ (Q * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF) := by
    have hsq := hquad_le yhat
    have hroot : Real.sqrt lmin * ‖yhat‖ ≤ ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ := by
      have h1 : (Real.sqrt lmin * ‖yhat‖) ^ 2 ≤ ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlmin_pos.le]
        exact hsq
      nlinarith [Real.sqrt_nonneg lmin, norm_nonneg yhat,
        norm_nonneg (WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp))]
    have hsqrt_le : Real.sqrt lmin ≤ Real.sqrt lmax := Real.sqrt_le_sqrt hlmin_le_lmax
    have hinv_le : 1 / Real.sqrt lmin ≤ Real.sqrt lmax / lmin := by
      have hspos : 0 < Real.sqrt lmin := Real.sqrt_pos.mpr hlmin_pos
      rw [div_le_div_iff₀ hspos hlmin_pos, one_mul]
      calc lmin = Real.sqrt lmin * Real.sqrt lmin := (Real.mul_self_sqrt hlmin_pos.le).symm
        _ ≤ Real.sqrt lmax * Real.sqrt lmin := mul_le_mul_of_nonneg_right hsqrt_le hspos.le
    have hy1 : ‖yhat‖ ≤ (1 / Real.sqrt lmin) * ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ := by
      have hspos : 0 < Real.sqrt lmin := Real.sqrt_pos.mpr hlmin_pos
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hspos]
      exact hroot
    have hRHS_nn : 0 ≤ Q * (1 / D + 1 / r + maxB / minF) := le_trans (norm_nonneg _) hAy_bd
    have hinv_nn : 0 ≤ 1 / Real.sqrt lmin := by positivity
    calc ‖yhat‖ ≤ (1 / Real.sqrt lmin) * ‖WithLp.toLp 2 (A.transpose.mulVec yhat.ofLp)‖ := hy1
      _ ≤ (1 / Real.sqrt lmin) * (Q * (1 / D + 1 / r + maxB / minF)) :=
            mul_le_mul_of_nonneg_left hAy_bd hinv_nn
      _ ≤ (Real.sqrt lmax / lmin) * (Q * (1 / D + 1 / r + maxB / minF)) :=
            mul_le_mul_of_nonneg_right hinv_le hRHS_nn
      _ = (Q * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF) := by ring
  exact ⟨xhat, yhat, lamhat, hxhat_feas.1, hxhat_feas.2.1, hxhat_feas.2.2, hlam_nn, hlam_bd, hy_bd, hsaddle⟩

private lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt (k : ℝ) := by
      have hkp : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hk_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        nlinarith
      have hsum_le : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        linarith
      rw [div_le_iff₀ hkp]
      have hpos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by linarith
      nlinarith
    push_cast
    linarith

private lemma sum_inv_three_halves_le (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / (Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) + 1)) ≤ 3 := by
  cases K with
  | zero => norm_num
  | succ m =>
    have hmain : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1), 1 / (Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) + 1)) ≤
          3 - 2 / Real.sqrt ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : 1 / (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1)) ≤
            2 / Real.sqrt ((k : ℝ) + 1) - 2 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by
          set a := Real.sqrt ((k : ℝ) + 1)
          set b := Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
          have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
          have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
          have ha2 : a ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
          have hb2 : b ^ 2 = (k : ℝ) + 2 := by
            dsimp only [b]; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
          have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
          have hdiff : b ^ 2 - a ^ 2 = 1 := by linarith
          have hdenom : 2 * b - 2 * a = 2 / (b + a) := by
            have hba : 0 < b + a := by linarith
            field_simp [hba.ne']
            nlinarith
          have htarget : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
            have hba : 0 < b + a := by linarith
            field_simp [ha.ne', hb.ne', hba.ne']
            nlinarith
          have hle_denom : a * b * (b + a) ≤ 2 * (b * b ^ 2) := by
            have h1 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb.le
            have h2 : b + a ≤ 2 * b := by linarith
            nlinarith
          have hLHS_eq : 1 / (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1)) =
              1 / (b * b ^ 2) := by
            dsimp only [b]; rw [hb2]; push_cast; ring
          rw [hLHS_eq, htarget]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
    have hnn : 0 ≤ 2 / Real.sqrt ((m : ℝ) + 1) := by positivity
    linarith [hmain m]

set_option maxHeartbeats 800000 in
theorem prove_claim_5 : claim_5 := by
  intro d m n hm hn X g f₀ f A b L_f0 L_f B_f0 G M ρ₀ B_f x_feas γ β xbar R
    hX hXconv hg_conv hg_lsc hA_rank hLf0_nn hLf0 hLf hρ₀ hf₀_wc hf_conv hBf0 hBf hG hM
    hsubg_ne hsubg hxfeas_int hxfeas_A hxfeas_f hγ hβ hxbar hstop hR
  dsimp only
  set D := Metric.diam X
  set Q := D * (B_f0 + γ * D + M)
  set minF := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) (fun i => |f i x_feas|)
  set maxB := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) B_f
  set lmin := lambdaMinAAT hn A
  set lmax := lambdaMaxAAT hn A
  set r := Metric.infDist x_feas (frontier X)
  set M_lam := Q / minF
  set M_y := (Q * Real.sqrt lmax / lmin) * (1 / D + 1 / r + maxB / minF)
  set C₁ := 2 * B_f0 + 2 * G +
    (β / 2) * ‖WithLp.toLp 2 (A.mulVec (xbar 0).ofLp) - b‖ ^ 2 +
    (β / 2) * (∑ i : Fin m, (posPart (f i (xbar 0))) ^ 2) +
    (3 / β) * (2 * D + M_y ^ 2 + M_lam ^ 2)
  let β_seq : ℕ → ℝ := fun k => β * Real.sqrt ((k : ℝ) + 1)
  let epsHat : ℕ → ℝ := fun k => 1 / (β_seq k * ((k : ℝ) + 1))
  let γ_seq : ℕ → ℝ := fun _ => γ
  have hγ_pos : 0 < γ := lt_of_le_of_lt hρ₀ hγ
  have hβ_seq_pos : ∀ k, 0 < β_seq k := fun k => mul_pos hβ (Real.sqrt_pos.mpr (by positivity))
  have heps_nn : ∀ k, 0 ≤ epsHat k := fun k => by dsimp only [epsHat]; positivity
  have hfeas_k : ∀ k : ℕ,
      ‖WithLp.toLp 2 (A.mulVec (xbar (k + 1)).ofLp) - b‖ ^ 2 +
        (∑ i : Fin m, (posPart (f i (xbar (k + 1)))) ^ 2) ≤
        4 * (D + M_y ^ 2 + M_lam ^ 2) / (β_seq k) ^ 2 := by
    intro k
    rcases slater_saddle_exists hm hn hX hXconv hg_conv hg_lsc hA_rank
        hLf0.1 (fun i => (hLf i).2.1) hf₀_wc hf_conv hBf0 hBf hM hsubg_ne hsubg
        hxfeas_int hxfeas_A hxfeas_f hρ₀ hγ (hxbar k) with
      ⟨xhat, yhat, lamhat, hxhat_X, hxhat_A, hxhat_f, hlam_nn, hlam_bd, hy_bd, hsaddle⟩
    have h4 := feas_sq_from_saddle hX hLf0.1 (fun i => (hLf i).2.1) hf₀_wc hf_conv
      hγ (hβ_seq_pos k) (heps_nn k) (hxbar (k + 1)) hxhat_X (hstop k)
      hlam_nn hxhat_A hxhat_f (hsaddle (xbar (k + 1)) (hxbar (k + 1)))
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    have hterm1 : 4 * epsHat k * D / β_seq k ≤ 4 * D / (β_seq k) ^ 2 := by
      have h1 : epsHat k ≤ 1 / β_seq k := by
        dsimp only [epsHat]
        rw [div_le_div_iff₀ (mul_pos (hβ_seq_pos k) (by positivity)) (hβ_seq_pos k)]
        nlinarith [hβ_seq_pos k]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)) hD_nn
      have h3 := div_le_div_of_nonneg_right h2 (hβ_seq_pos k).le
      have heq : 4 * (1 / β_seq k) * D / β_seq k = 4 * D / (β_seq k) ^ 2 := by
        field_simp [(hβ_seq_pos k).ne']
      linarith
    have hy_sq : ‖yhat‖ ^ 2 ≤ M_y ^ 2 := by nlinarith [norm_nonneg yhat]
    have hlam_sq : ‖lamhat‖ ^ 2 ≤ M_lam ^ 2 := by nlinarith [norm_nonneg lamhat]
    have hterm2 : 4 * ‖yhat‖ ^ 2 / (β_seq k) ^ 2 ≤ 4 * M_y ^ 2 / (β_seq k) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hterm3 : 4 * ‖lamhat‖ ^ 2 / (β_seq k) ^ 2 ≤ 4 * M_lam ^ 2 / (β_seq k) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hrhs : 4 * D / (β_seq k) ^ 2 + 4 * M_y ^ 2 / (β_seq k) ^ 2 + 4 * M_lam ^ 2 / (β_seq k) ^ 2 =
        4 * (D + M_y ^ 2 + M_lam ^ 2) / (β_seq k) ^ 2 := by ring
    linarith
  intro K hK
  have hsum_eps : ∑ k ∈ Finset.range K, epsHat k ≤ 3 / β := by
    have heq : ∑ k ∈ Finset.range K, epsHat k =
        (1 / β) * ∑ k ∈ Finset.range K, 1 / (Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [epsHat, β_seq]
      field_simp [hβ.ne']
    rw [heq]
    have h3 := sum_inv_three_halves_le K
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / β)
    have hrhs : 1 / β * 3 = 3 / β := by ring
    linarith
  have hsum_beta : ∑ k ∈ Finset.Ico 1 K, (β_seq k - β_seq (k - 1)) *
      ((∑ j : Fin n, (affineC A b j (xbar k)) ^ 2) + (∑ i : Fin m, (posPart (f i (xbar k))) ^ 2)) ≤
      (6 / β) * (D + M_y ^ 2 + M_lam ^ 2) := by
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    have hconst_nn : 0 ≤ D + M_y ^ 2 + M_lam ^ 2 := by positivity
    have hterm : ∀ k ∈ Finset.Ico 1 K,
        (β_seq k - β_seq (k - 1)) *
          ((∑ j : Fin n, (affineC A b j (xbar k)) ^ 2) + (∑ i : Fin m, (posPart (f i (xbar k))) ^ 2)) ≤
        (2 / β) * (D + M_y ^ 2 + M_lam ^ 2) *
          (1 / (Real.sqrt (((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 1))) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk1 : 1 ≤ k := hk.1
      have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      have hVeq : (∑ j : Fin n, (affineC A b j (xbar k)) ^ 2) +
          (∑ i : Fin m, (posPart (f i (xbar k))) ^ 2) =
          ‖WithLp.toLp 2 (A.mulVec (xbar (k - 1 + 1)).ofLp) - b‖ ^ 2 +
          (∑ i : Fin m, (posPart (f i (xbar (k - 1 + 1)))) ^ 2) := by
        rw [hkm1, EuclideanSpace.norm_sq_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by simp [affineC, Real.norm_eq_abs]
      rw [hVeq]
      have hfk := hfeas_k (k - 1)
      have hβ_diff_nn : 0 ≤ β_seq k - β_seq (k - 1) := by
        dsimp only [β_seq]
        have : Real.sqrt (((k - 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by
            have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
            linarith)
        nlinarith
      have hβ_diff_le : β_seq k - β_seq (k - 1) ≤ β / (2 * Real.sqrt (k : ℝ)) := by
        dsimp only [β_seq]
        have hkm1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hkm1
        rw [hkm1_cast]
        have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
        have hsk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg k)]
          ring
        have hle : Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) ≤ 1 / (2 * Real.sqrt (k : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hge : 2 * Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by
            have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
            linarith
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hle hβ.le
        have hEq1 : β * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) =
            β * Real.sqrt ((k : ℝ) + 1) - β * Real.sqrt (k : ℝ) := by ring
        have hEq2 : β * (1 / (2 * Real.sqrt (k : ℝ))) = β / (2 * Real.sqrt (k : ℝ)) := by ring
        linarith
      have hβ_sq : (β_seq (k - 1)) ^ 2 = β ^ 2 * (k : ℝ) := by
        dsimp only [β_seq]
        have hkm1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hkm1
        rw [hkm1_cast, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      have h1 := mul_le_mul_of_nonneg_left hfk hβ_diff_nn
      have h2 := mul_le_mul_of_nonneg_right hβ_diff_le (by positivity : 0 ≤ 4 * (D + M_y ^ 2 + M_lam ^ 2) / (β_seq (k - 1)) ^ 2)
      have hkm1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hkm1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hcalc : β / (2 * Real.sqrt (k : ℝ)) * (4 * (D + M_y ^ 2 + M_lam ^ 2) / (β_seq (k - 1)) ^ 2) =
          (2 / β) * (D + M_y ^ 2 + M_lam ^ 2) *
            (1 / (Real.sqrt (((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 1))) := by
        rw [hβ_sq, hkm1_cast]
        field_simp [hβ.ne', hk_pos.ne', hsk_pos.ne']
        ring
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hshift : ∑ k ∈ Finset.Ico 1 K,
        1 / (Real.sqrt (((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 1)) =
        ∑ k ∈ Finset.range (K - 1), 1 / (Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) + 1)) := by
      refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro a ha b' hb' heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb'
        dsimp only at heq
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hshift] at hsum1
    have h3 := sum_inv_three_halves_le (K - 1)
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 / β) * (D + M_y ^ 2 + M_lam ^ 2))
    have hEq : (2 / β) * (D + M_y ^ 2 + M_lam ^ 2) * 3 = (6 / β) * (D + M_y ^ 2 + M_lam ^ 2) := by ring
    linarith
  have hclaim1 := prove_claim_1
  unfold claim_1 at hclaim1
  have hlem1 := (hclaim1 d m n X g f₀ f (affineC A b) B_f0 G γ_seq β_seq epsHat xbar
    hX hLf0.1 (fun i => (hLf i).2.1) (fun j => affineC_diff A b j)
    (fun x hx => (le_max_left _ _).trans (hBf0 x hx)) hG (fun _ => hγ_pos) hβ_seq_pos heps_nn
    hxbar (fun k => convexOn_phiSub_of_convex_constraints f₀ f A b ρ₀ γ (β_seq k) (xbar k)
      hf₀_wc hf_conv hγ.le (hβ_seq_pos k).le) hstop).2 K hK
  have hprox_sum : ∑ k ∈ Finset.range K, (γ / 2) * ‖xbar (k + 1) - xbar k‖ ^ 2 ≤ C₁ := by
    have hV_nn : 0 ≤ (β_seq (K - 1) / 2) *
        ((∑ j : Fin n, (affineC A b j (xbar K)) ^ 2) + (∑ i : Fin m, (posPart (f i (xbar K))) ^ 2)) := by
      have h1 : 0 ≤ ∑ j : Fin n, (affineC A b j (xbar K)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ i : Fin m, (posPart (f i (xbar K))) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 : 0 < β_seq (K - 1) := hβ_seq_pos (K - 1)
      positivity
    have hβ0 : β_seq 0 = β := by simp [β_seq]
    have hAb0 : ∑ j : Fin n, (affineC A b j (xbar 0)) ^ 2 =
        ‖WithLp.toLp 2 (A.mulVec (xbar 0).ofLp) - b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => by simp [affineC, Real.norm_eq_abs]
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    have hepsD : (∑ k ∈ Finset.range K, epsHat k) * D ≤ (3 / β) * D :=
      mul_le_mul_of_nonneg_right hsum_eps hD_nn
    have hC₁_eq : 2 * B_f0 + 2 * G +
        (β / 2) * (‖WithLp.toLp 2 (A.mulVec (xbar 0).ofLp) - b‖ ^ 2 +
          ∑ i : Fin m, (posPart (f i (xbar 0))) ^ 2) +
        (1 / 2) * ((6 / β) * (D + M_y ^ 2 + M_lam ^ 2)) + (3 / β) * D = C₁ := by
      dsimp only [C₁]
      ring
    rw [hβ0, hAb0] at hlem1
    dsimp only [γ_seq, D] at hlem1 ⊢
    linarith
  have hC₁_nn : 0 ≤ C₁ := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range K, (γ / 2) * ‖xbar (k + 1) - xbar k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have havg_dx : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, γ * ‖xbar (k + 1) - xbar k‖ ≤
      Real.sqrt (2 * γ * C₁ / (K : ℝ)) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range K)
      (f := fun k => γ * ‖xbar (k + 1) - xbar k‖)
    simp only [Finset.card_range] at hcs
    have hsq_sum : ∑ k ∈ Finset.range K, (γ * ‖xbar (k + 1) - xbar k‖) ^ 2 ≤ 2 * γ * C₁ := by
      have heq : ∑ k ∈ Finset.range K, (γ * ‖xbar (k + 1) - xbar k‖) ^ 2 =
          2 * γ * ∑ k ∈ Finset.range K, (γ / 2) * ‖xbar (k + 1) - xbar k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hprox_sum (by positivity)
    have hsq_le : ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K, γ * ‖xbar (k + 1) - xbar k‖) ^ 2 ≤
        2 * γ * C₁ / (K : ℝ) := by
      rw [mul_pow, one_div, inv_pow]
      have h1 : (∑ k ∈ Finset.range K, γ * ‖xbar (k + 1) - xbar k‖) ^ 2 ≤
          (K : ℝ) * (2 * γ * C₁) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hsq_sum hK_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((K : ℝ) ^ 2)⁻¹)
      have hrhs : ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * (2 * γ * C₁)) = 2 * γ * C₁ / (K : ℝ) := by
        field_simp [hK_pos.ne']
      linarith
    have hnn : 0 ≤ (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, γ * ‖xbar (k + 1) - xbar k‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq_le
  have hS_avg : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      statVal f₀ f (affineC A b) X g (β_seq k) (xbar (k + 1)) ≤
      3 / (β * (K : ℝ)) + Real.sqrt (2 * γ * C₁ / (K : ℝ)) := by
    have hclaim2 := prove_claim_2
    unfold claim_2 at hclaim2
    have hlem2 := hclaim2 d m n X g f₀ f (affineC A b) γ_seq β_seq epsHat xbar
      hLf0.1 (fun i => (hLf i).2.1) (fun j => affineC_diff A b j)
      (fun _ => hγ_pos) hβ_seq_pos hstop K hK
    have heps_avg : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, epsHat k ≤ 3 / (β * (K : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_eps (by positivity : 0 ≤ 1 / (K : ℝ))
      have heq : 1 / (K : ℝ) * (3 / β) = 3 / (β * (K : ℝ)) := by ring
      linarith
    dsimp only [γ_seq] at hlem2
    linarith
  have hinv_beta_avg : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, 1 / β_seq k ≤
      2 / (β * Real.sqrt (K : ℝ)) := by
    have heq : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, 1 / β_seq k =
        (1 / (β * (K : ℝ))) * ∑ k ∈ Finset.range K, 1 / Real.sqrt ((k : ℝ) + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [β_seq]
      field_simp [hβ.ne', hK_pos.ne']
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le K) (by positivity : 0 ≤ 1 / (β * (K : ℝ)))
    have hrhs : 1 / (β * (K : ℝ)) * (2 * Real.sqrt (K : ℝ)) = 2 / (β * Real.sqrt (K : ℝ)) := by
      have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
      have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
      field_simp [hβ.ne', hK_pos.ne', hsK.ne']
      linarith
    linarith
  have hF_avg : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      feasVal f (affineC A b) (xbar (k + 1)) ≤
      4 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K : ℝ)) := by
    have hFk : ∀ k : ℕ, feasVal f (affineC A b) (xbar (k + 1)) ≤
        2 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) * (1 / β_seq k) := by
      intro k
      dsimp only [feasVal]
      have hAb : ∑ j : Fin n, (affineC A b j (xbar (k + 1))) ^ 2 =
          ‖WithLp.toLp 2 (A.mulVec (xbar (k + 1)).ofLp) - b‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by simp [affineC, Real.norm_eq_abs]
      rw [hAb]
      have h1 := Real.sqrt_le_sqrt (hfeas_k k)
      have hD_nn : 0 ≤ D := Metric.diam_nonneg
      have hconst_nn : 0 ≤ D + M_y ^ 2 + M_lam ^ 2 := by positivity
      have hrhs : Real.sqrt (4 * (D + M_y ^ 2 + M_lam ^ 2) / (β_seq k) ^ 2) =
          2 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) * (1 / β_seq k) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (hβ_seq_pos k).le]
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
        ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.range K) fun k _ => hFk k
    rw [← Finset.mul_sum] at hsum
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))
    have h2 : (1 / (K : ℝ)) * (2 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) *
        ∑ k ∈ Finset.range K, 1 / β_seq k) =
        2 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) *
          ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K, 1 / β_seq k) := by ring
    have h3 := mul_le_mul_of_nonneg_left hinv_beta_avg
      (by positivity : 0 ≤ 2 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2))
    have h4 : 2 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) * (2 / (β * Real.sqrt (K : ℝ))) =
        4 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K : ℝ)) := by ring
    linarith
  have hC_avg : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      compVal f (β_seq k) (xbar (k + 1)) ≤
      8 * (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K : ℝ)) := by
    have hCk : ∀ k : ℕ, compVal f (β_seq k) (xbar (k + 1)) ≤
        4 * (D + M_y ^ 2 + M_lam ^ 2) * (1 / β_seq k) := by
      intro k
      have heq : compVal f (β_seq k) (xbar (k + 1)) =
          β_seq k * ∑ i : Fin m, (posPart (f i (xbar (k + 1)))) ^ 2 := by
        dsimp only [compVal]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [posPart]
        by_cases hfi : 0 ≤ f i (xbar (k + 1))
        · rw [max_eq_right hfi, abs_of_nonneg (by positivity)]
          ring
        · push_neg at hfi
          rw [max_eq_left hfi.le]
          simp
      rw [heq]
      have hle : ∑ i : Fin m, (posPart (f i (xbar (k + 1)))) ^ 2 ≤
          4 * (D + M_y ^ 2 + M_lam ^ 2) / (β_seq k) ^ 2 := by
        have hnn : 0 ≤ ‖WithLp.toLp 2 (A.mulVec (xbar (k + 1)).ofLp) - b‖ ^ 2 := sq_nonneg _
        linarith [hfeas_k k]
      have hmul := mul_le_mul_of_nonneg_left hle (hβ_seq_pos k).le
      have hrhs : β_seq k * (4 * (D + M_y ^ 2 + M_lam ^ 2) / (β_seq k) ^ 2) =
          4 * (D + M_y ^ 2 + M_lam ^ 2) * (1 / β_seq k) := by
        field_simp [(hβ_seq_pos k).ne']
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.range K) fun k _ => hCk k
    rw [← Finset.mul_sum] at hsum
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    have h2 : (1 / (K : ℝ)) * (4 * (D + M_y ^ 2 + M_lam ^ 2) *
        ∑ k ∈ Finset.range K, 1 / β_seq k) =
        4 * (D + M_y ^ 2 + M_lam ^ 2) *
          ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K, 1 / β_seq k) := by ring
    have h3 := mul_le_mul_of_nonneg_left hinv_beta_avg
      (by positivity : 0 ≤ 4 * (D + M_y ^ 2 + M_lam ^ 2))
    have h4 : 4 * (D + M_y ^ 2 + M_lam ^ 2) * (2 / (β * Real.sqrt (K : ℝ))) =
        8 * (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K : ℝ)) := by ring
    linarith
  have hmin_avg :
      max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (R K : ℝ)) (xbar (R K)))
        (max (feasVal f (affineC A b) (xbar (R K)))
             (compVal f (β * Real.sqrt (R K : ℝ)) (xbar (R K)))) ≤
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        (statVal f₀ f (affineC A b) X g (β_seq k) (xbar (k + 1)) +
         feasVal f (affineC A b) (xbar (k + 1)) +
         compVal f (β_seq k) (xbar (k + 1))) := by
    have heach : ∀ k ∈ Finset.range K,
        max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (R K : ℝ)) (xbar (R K)))
          (max (feasVal f (affineC A b) (xbar (R K)))
               (compVal f (β * Real.sqrt (R K : ℝ)) (xbar (R K)))) ≤
        statVal f₀ f (affineC A b) X g (β_seq k) (xbar (k + 1)) +
        feasVal f (affineC A b) (xbar (k + 1)) +
        compVal f (β_seq k) (xbar (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hl := (hR K hK).2.2 (k + 1) (by omega) (by omega)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hl
      have hS_nn : 0 ≤ statVal f₀ f (affineC A b) X g (β_seq k) (xbar (k + 1)) :=
        Metric.infDist_nonneg
      have hF_nn : 0 ≤ feasVal f (affineC A b) (xbar (k + 1)) := Real.sqrt_nonneg _
      have hC_nn : 0 ≤ compVal f (β_seq k) (xbar (k + 1)) :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hmax_le : max (statVal f₀ f (affineC A b) X g (β_seq k) (xbar (k + 1)))
          (max (feasVal f (affineC A b) (xbar (k + 1)))
               (compVal f (β_seq k) (xbar (k + 1)))) ≤
          statVal f₀ f (affineC A b) X g (β_seq k) (xbar (k + 1)) +
          feasVal f (affineC A b) (xbar (k + 1)) +
          compVal f (β_seq k) (xbar (k + 1)) := by
        apply max_le (by linarith)
        apply max_le (by linarith) (by linarith)
      exact le_trans hl hmax_le
    have hsum := Finset.sum_le_sum heach
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))
    have hcancel : 1 / (K : ℝ) * ((K : ℝ) *
        max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (R K : ℝ)) (xbar (R K)))
          (max (feasVal f (affineC A b) (xbar (R K)))
               (compVal f (β * Real.sqrt (R K : ℝ)) (xbar (R K))))) =
        max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (R K : ℝ)) (xbar (R K)))
          (max (feasVal f (affineC A b) (xbar (R K)))
               (compVal f (β * Real.sqrt (R K : ℝ)) (xbar (R K)))) := by
      field_simp [hK_pos.ne']
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add] at hmin_avg
  linarith

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  let X : Set (Euc 1) := Metric.closedBall 0 1
  let g : Euc 1 → ℝ := fun _ => 0
  let f₀ : Euc 1 → ℝ := fun _ => 0
  let f : Fin 1 → Euc 1 → ℝ := fun _ _ => 0
  let c : Fin 1 → Euc 1 → ℝ := fun _ x => (x.ofLp 0) ^ 2 - 1
  have hcoord_cd : ContDiff ℝ 1 (fun x : Euc 1 => x.ofLp 0) := by
    let L : Euc 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toContinuousLinearMap
    exact L.contDiff
  have hc_cd : ∀ j : Fin 1, ContDiff ℝ 1 (c j) := fun _ =>
    (hcoord_cd.pow 2).sub contDiff_const
  have hc_grad : ∀ (j : Fin 1) (x : Euc 1),
      HasGradientAt (c j) (WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)) x := by
    intro j x
    let L : Euc 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toContinuousLinearMap
    have hL : HasFDerivAt (fun y : Euc 1 => y.ofLp 0) L x := L.hasFDerivAt
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x.ofLp 0) (x.ofLp 0) := by
      simpa using (hasDerivAt_pow 2 (x.ofLp 0)).sub_const 1
    have hcomp : HasFDerivAt (c j) ((2 * x.ofLp 0) • L) x := by
      simpa only [c, Function.comp_def] using hsq.comp_hasFDerivAt x hL
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    ext v
    simp [L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hc_smooth : ∀ j : Fin 1, IsLSmooth (c j) 2 := by
    intro j
    refine ⟨fun x => (hc_grad j x).differentiableAt, fun x y => ?_⟩
    rw [(hc_grad j y).gradient]
    have hinner : inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 => 2 * y.ofLp 0)) (x - y) =
        2 * y.ofLp 0 * (x.ofLp 0 - y.ofLp 0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hnorm : ‖y - x‖ ^ 2 = (y.ofLp 0 - x.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    rw [hinner, hnorm]
    dsimp only [c]
    linarith
  have hc_bound : ∀ (j : Fin 1) (x : Euc 1), x ∈ X → max |c j x| ‖gradient (c j) x‖ ≤ 2 := by
    intro j x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx0 : |x.ofLp 0| ≤ 1 := by
      have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      have h1 : (x.ofLp 0) ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [← sq_abs] at h1
      nlinarith [abs_nonneg (x.ofLp 0)]
    rw [(hc_grad j x).gradient]
    have hgnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)‖ = 2 * |x.ofLp 0| := by
      have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)‖ ^ 2 = (2 * |x.ofLp 0|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)), abs_nonneg (x.ofLp 0)]
    rw [hgnorm]
    apply max_le
    · dsimp only [c]
      have hsq : (x.ofLp 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.ofLp 0)]
      have hnn : 0 ≤ (x.ofLp 0) ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    · linarith
  have hc_wc : ∀ j : Fin 1, IsWeaklyConvex (c j) 0 := by
    intro j
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, zero_div, zero_mul, add_zero, c, PiLp.add_apply, PiLp.smul_apply]
    have hdiff : a * (x.ofLp 0 ^ 2 - 1) + b * (y.ofLp 0 ^ 2 - 1) -
        ((a * x.ofLp 0 + b * y.ofLp 0) ^ 2 - 1) = a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      have ha1 : a - a ^ 2 = a * b := by nlinarith
      have hb1 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    have hnn : 0 ≤ a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by positivity
    linarith
  have hzero_grad : ∀ x : Euc 1, gradient (fun _ : Euc 1 => (0 : ℝ)) x = 0 := fun x => by
    have h1 : HasGradientAt (fun _ : Euc 1 => (0 : ℝ)) (0 : Euc 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using hasFDerivAt_const (0 : ℝ) x
    exact h1.gradient
  have hzero_smooth : IsLSmooth (fun _ : Euc 1 => (0 : ℝ)) 0 := by
    refine ⟨differentiable_const 0, fun x y => ?_⟩
    simp [hzero_grad]
  have hzero_wc : IsWeaklyConvex (fun _ : Euc 1 => (0 : ℝ)) 0 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp
  have hres := h 1 1 1 X g f₀ f c 0 (fun _ => 0) (fun _ => 2) 0 0 0 (fun _ => 0) (fun _ => 2)
    0 (fun _ => 0) (fun _ => 0) 1
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall 0 1)
    (convex_closedBall 0 1)
    (convexOn_const 0 (convex_closedBall 0 1))
    continuousOn_const.lowerSemicontinuousOn
    contDiff_const
    (fun _ => contDiff_const)
    hc_cd
    (le_refl 0) hzero_smooth
    (fun _ => ⟨le_refl 0, hzero_smooth⟩)
    (fun j => ⟨by norm_num, hc_smooth j⟩)
    (fun x _ => by simp [f₀, hzero_grad])
    (fun _ x _ => by simp [f, hzero_grad])
    hc_bound
    (fun _ _ => by simp [g])
    (le_refl 0)
    (fun x hx => ⟨0, hx, fun y _ => by simp [g]⟩)
    (fun x _ ζ hζ => ⟨ζ, ⟨hζ.1, fun y hy => by
        have := hζ.2 y hy
        simp only [g, zero_add] at this
        have h0 : inner ℝ ζ (y - x) ≤ 0 := by
          have : inner ℝ ζ (y - x) = -inner ℝ ζ (x - y) := by rw [← neg_sub x y, inner_neg_right]
          linarith
        exact h0⟩, 0, by simp, by simp⟩)
    (le_refl 0) hzero_wc
    (fun _ => ⟨le_refl 0, hzero_wc⟩)
    (fun j => ⟨le_refl 0, hc_wc j⟩)
    zero_lt_one
  have hconv := hres.2 0
  let x₁ : Euc 1 := WithLp.toLp 2 (fun _ => (-1 / 2 : ℝ))
  let x₂ : Euc 1 := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂).ofLp 0 = 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x₁, x₂]
    norm_num
  simp only [smul_eq_mul, mul_zero, zero_mul, zero_div, add_zero, c, hmid, x₁, x₂] at hineq
  norm_num at hineq

end Audit.A2826
