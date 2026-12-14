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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558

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

def claim_7 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (L_f0 : ℝ) (L_f : Fin m → ℝ) (L_c : Fin n → ℝ)
    (B_f0 G M : ℝ) (B_f : Fin m → ℝ) (B_c : Fin n → ℝ)
    (ρ₀ : ℝ) (ρ : Fin m → ℝ) (σ : Fin n → ℝ) (ν β : ℝ)
    (xbar : ℕ → Euc d) (R : ℕ → ℕ),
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
    0 < ν →
    (∀ x ∈ X, ν * feasVal f c x ≤
      Metric.infDist
        ((∑ j : Fin n, (c j x) • gradient (c j) x) +
         (∑ i : Fin m, (posPart (f i x)) • gradient (f i) x))
        (Neg.neg '' normalCone X x)) →
    0 < β →
    let ρ_c := (∑ i : Fin m, ρ i * B_f i) + (∑ j : Fin n, σ j * B_c j)
    let β_k : ℕ → ℝ := fun k => β * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)
    let Γ_k : ℕ → ℝ := fun k => ρ₀ + β_k k * ρ_c
    let γ_k : ℕ → ℝ := fun k => 2 * Γ_k k
    let epsHat_k : ℕ → ℝ := fun k => 1 / (β * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3))
    (∀ k, xbar k ∈ X) →
    (∀ k, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c (γ_k k) (β_k k) (xbar k)) (xbar (k + 1)) + ξ‖ ≤ epsHat_k k) →
    (∀ K : ℕ, 1 ≤ K →
      1 ≤ R K ∧ R K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g (β * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))
          (max (feasVal f c (xbar (R K)))
               (compVal f (β * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))) ≤
        max (statVal f₀ f c X g (β * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l))
          (max (feasVal f c (xbar l))
               (compVal f (β * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l)))) →
    let D := Metric.diam X
    let K' : ℕ := Nat.ceil
      (max ((32 * ρ₀ / (3 * ν ^ 2 * β)) ^ ((3 : ℝ) / 4)) (32 * ρ_c / (3 * ν ^ 2))) - 1
    let C₂ :=
      4 * (2 * B_f0 + 2 * G +
        (β / 2) * (∑ j : Fin n, (c j (xbar 0)) ^ 2) +
        (β / 2) * (∑ i : Fin m, (posPart (f i (xbar 0))) ^ 2) +
        (8 / (3 * ν ^ 2 * β)) * (1 / β + B_f0 + M) ^ 2 +
        4 * D / β) +
      ∑ k ∈ Finset.range K',
        8 * (γ_k k) ^ 2 * D ^ 2 / (3 * ν ^ 2 * β * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3))
    ∀ K : ℕ, 1 ≤ K →
      max (statVal f₀ f c X g (β * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))
        (max (feasVal f c (xbar (R K)))
             (compVal f (β * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))) ≤
      (1 / (K : ℝ)) *
        (4 / β + 4 / (ν * β ^ 2) + 9 / (2 * ν ^ 2 * β ^ 3) +
          6 * C₂ * (ρ₀ / β + ρ_c) / ν ^ 2) +
      (Real.sqrt (2 * ρ₀ * C₂) / Real.sqrt (K : ℝ)) * (1 + 1 / (ν * β)) +
      (1 / ((K : ℝ) ^ ((1 : ℝ) / 3))) *
        ((1 + 1 / (ν * β)) * Real.sqrt (2 * β * ρ_c * C₂) +
          (3 * B_f0 + 3 * M) / (2 * ν * β) +
          9 * (B_f0 + M) ^ 2 / (2 * ν ^ 2 * β))

def claim_8 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (L_f0 : ℝ) (L_f : Fin m → ℝ) (L_c : Fin n → ℝ)
    (B_f0 G M : ℝ) (B_f : Fin m → ℝ) (B_c : Fin n → ℝ)
    (ρ₀ : ℝ) (ρ : Fin m → ℝ) (σ : Fin n → ℝ) (β : ℝ)
    (xbar : ℕ → Euc d) (R : ℕ → ℕ),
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
    (∀ i, f i (xbar 0) ≤ 0) →
    (∀ j, c j (xbar 0) = 0) →
    0 < β →
    let ρ_c := (∑ i : Fin m, ρ i * B_f i) + (∑ j : Fin n, σ j * B_c j)
    let γ := 2 * (ρ₀ + β * ρ_c)
    (∀ k, xbar k ∈ X) →
    (∀ k, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c γ β (xbar k)) (xbar (k + 1)) + ξ‖ ≤
        1 / ((k : ℝ) + 1) ^ 2) →
    (∀ K : ℕ, 1 ≤ K →
      1 ≤ R K ∧ R K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g β (xbar (R K))) (feasVal f c (xbar (R K))) ≤
        max (statVal f₀ f c X g β (xbar l)) (feasVal f c (xbar l))) →
    let D := Metric.diam X
    let C₃ := (2 * ρ₀ + 2 * β * ρ_c) * (4 * (B_f0 + G) + Real.pi ^ 2 * D / 3)
    ∀ K : ℕ, 1 ≤ K →
      max (statVal f₀ f c X g β (xbar (R K))) (feasVal f c (xbar (R K))) ≤
      Real.pi ^ 2 / (6 * (K : ℝ)) +
      Real.sqrt C₃ / Real.sqrt (K : ℝ) +
      Real.sqrt ((4 * (B_f0 + G) + Real.pi ^ 2 * D / 3) / β)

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

private lemma euc2_coord_cd (i : Fin 2) : ContDiff ℝ 1 (fun z : Euc 2 => z.ofLp i) := by
  let L : Euc 2 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  exact L.contDiff

private lemma euc2_coord_fderiv (i : Fin 2) (z : Euc 2) :
    HasFDerivAt (fun w : Euc 2 => w.ofLp i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap) z :=
  ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap).hasFDerivAt

private lemma real_convex_first_order {u : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ u)
    {u' : ℝ → ℝ} (hderiv : ∀ t, HasDerivAt u (u' t) t) (a b : ℝ) :
    u b + u' b * (a - b) ≤ u a := by
  let U : Euc 1 → ℝ := fun x => u (x.ofLp 0)
  have hU_conv : ConvexOn ℝ Set.univ U := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simpa only [U, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      hconv.2 (Set.mem_univ (x.ofLp 0)) (Set.mem_univ (y.ofLp 0)) hs ht hst
  have hU_grad : ∀ x : Euc 1, HasGradientAt U (WithLp.toLp 2 (fun _ : Fin 1 => u' (x.ofLp 0))) x := by
    intro x
    let L : Euc 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toContinuousLinearMap
    have hL : HasFDerivAt (fun y : Euc 1 => y.ofLp 0) L x := L.hasFDerivAt
    have hcomp : HasFDerivAt U (u' (x.ofLp 0) • L) x := by
      simpa only [U, Function.comp_def] using (hderiv (x.ofLp 0)).comp_hasFDerivAt x hL
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    ext v
    simp [L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hfo := convex_first_order hU_conv (fun x => (hU_grad x).differentiableAt)
    (WithLp.toLp 2 (fun _ : Fin 1 => b)) (WithLp.toLp 2 (fun _ : Fin 1 => a))
  rw [(hU_grad _).gradient, EuclideanSpace.inner_eq_star_dotProduct] at hfo
  simpa only [U, dotProduct, Fin.sum_univ_one, star_trivial, PiLp.sub_apply, mul_comm] using hfo

private lemma c7_1d_convex (s : ℝ) (hs : |s| ≤ 1 / 2) :
    ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2 + s * Real.sin t) := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 + s * Real.sin x) (2 * t + s * Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => s * Real.sin x) (s * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul s
    exact h1.fun_add h2
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 2 * x + s * Real.cos x) (2 - s * Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      convert (hasDerivAt_id' t).const_mul (2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => s * Real.cos x) (-(s * Real.sin t)) t := by
      convert (Real.hasDerivAt_cos t).const_mul s using 1; ring
    simpa only [sub_eq_add_neg] using h1.fun_add h2
  have hdiff1 : Differentiable ℝ (fun x : ℝ => x ^ 2 + s * Real.sin x) :=
    fun t => (hd1 t).differentiableAt
  have hder : deriv (fun x : ℝ => x ^ 2 + s * Real.sin x) = fun x => 2 * x + s * Real.cos x := by
    ext x; exact (hd1 x).deriv
  apply convexOn_of_deriv2_nonneg convex_univ
  · exact hdiff1.continuous.continuousOn
  · exact fun t _ => (hd1 t).differentiableAt.differentiableWithinAt
  · intro t _
    rw [hder]
    exact (hd2 t).differentiableAt.differentiableWithinAt
  · intro t _
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hder, (hd2 t).deriv]
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hmul : |s * Real.sin t| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (Real.sin t)]
    linarith [(abs_le.mp hmul).2]

private lemma c7_1d_smooth (s : ℝ) (hs : |s| ≤ 1 / 2) (a b : ℝ) :
    (a ^ 2 + s * Real.sin a) ≤
      (b ^ 2 + s * Real.sin b) + (2 * b + s * Real.cos b) * (a - b) + (3 / 2 : ℝ) * (a - b) ^ 2 := by
  let v : ℝ → ℝ := fun t => (1 / 2 : ℝ) * t ^ 2 - s * Real.sin t
  have hv1 : ∀ t : ℝ, HasDerivAt v (t - s * Real.cos t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => s * Real.sin x) (s * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul s
    exact h1.fun_sub h2
  have hv2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x - s * Real.cos x) (1 + s * Real.sin t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => s * Real.cos x) (-(s * Real.sin t)) t := by
      convert (Real.hasDerivAt_cos t).const_mul s using 1; ring
    simpa only [sub_neg_eq_add] using h1.fun_sub h2
  have hdiffv : Differentiable ℝ v := fun t => (hv1 t).differentiableAt
  have hder : deriv v = fun x => x - s * Real.cos x := by ext x; exact (hv1 x).deriv
  have hv_conv : ConvexOn ℝ Set.univ v := by
    apply convexOn_of_deriv2_nonneg convex_univ
    · exact hdiffv.continuous.continuousOn
    · exact fun t _ => (hv1 t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [hder]
      exact (hv2 t).differentiableAt.differentiableWithinAt
    · intro t _
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [hder, (hv2 t).deriv]
      have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
      have hmul : |s * Real.sin t| ≤ 1 / 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (Real.sin t)]
      linarith [(abs_le.mp hmul).1]
  have hfo := real_convex_first_order hv_conv hv1 a b
  dsimp only [v] at hfo
  nlinarith

private def c7X : Set (Euc 2) :=
  { z | -(5 / 2 : ℝ) ≤ z.ofLp 0 ∧ z.ofLp 0 ≤ 5 / 2 ∧ -(1 / 10 : ℝ) ≤ z.ofLp 1 ∧ z.ofLp 1 ≤ 2 }

private noncomputable def c7c0 : Euc 2 → ℝ := fun z =>
  (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 + (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.cos (z.ofLp 0) - 3

private noncomputable def c7gradC0 : Euc 2 → Euc 2 := fun z =>
  WithLp.toLp 2 ![2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0),
                  2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)]

private lemma c7_X_compact : IsCompact c7X := by
  have hX_eq : c7X = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm ''
      Set.pi Set.univ (fun i : Fin 2 => if i = 0 then Set.Icc (-(5 / 2 : ℝ)) (5 / 2)
                                        else Set.Icc (-(1 / 10 : ℝ)) 2) := by
    ext z
    constructor
    · intro hz
      refine ⟨z.ofLp, ?_, rfl⟩
      intro i _
      fin_cases i
      · exact ⟨hz.1, hz.2.1⟩
      · exact ⟨hz.2.2.1, hz.2.2.2⟩
    · rintro ⟨w, hw, rfl⟩
      have h0 := hw 0 (Set.mem_univ 0)
      have h1 := hw 1 (Set.mem_univ 1)
      simp only [ite_true] at h0
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false] at h1
      exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  rw [hX_eq]
  apply IsCompact.image
  · exact isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc
  · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous

private lemma c7_X_convex : Convex ℝ c7X := by
  intro x hx y hy a b ha hb hab
  simp only [c7X, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma c7_X_ne : c7X.Nonempty :=
  ⟨0, by simp only [c7X, Set.mem_setOf_eq, PiLp.zero_apply]; norm_num⟩

private lemma c7_c0_cd : ContDiff ℝ 1 c7c0 := by
  have hx := euc2_coord_cd 0
  have hy := euc2_coord_cd 1
  exact (((hx.pow 2).add (hy.pow 2)).add
    ((contDiff_const.mul (Real.contDiff_sin.comp hy)).mul (Real.contDiff_cos.comp hx))).sub contDiff_const

private lemma c7_c0_grad (z : Euc 2) : HasGradientAt c7c0 (c7gradC0 z) z := by
  let L0 : Euc 2 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let L1 : Euc 2 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  have hL0 : HasFDerivAt (fun w : Euc 2 => w.ofLp 0) L0 z := euc2_coord_fderiv 0 z
  have hL1 : HasFDerivAt (fun w : Euc 2 => w.ofLp 1) L1 z := euc2_coord_fderiv 1 z
  have hx2 : HasFDerivAt (fun w : Euc 2 => (w.ofLp 0) ^ 2) ((2 * z.ofLp 0) • L0) z := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (z.ofLp 0)).comp_hasFDerivAt z hL0
  have hy2 : HasFDerivAt (fun w : Euc 2 => (w.ofLp 1) ^ 2) ((2 * z.ofLp 1) • L1) z := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (z.ofLp 1)).comp_hasFDerivAt z hL1
  have hsin : HasFDerivAt (fun w : Euc 2 => Real.sin (w.ofLp 1)) (Real.cos (z.ofLp 1) • L1) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (z.ofLp 1)).comp_hasFDerivAt z hL1
  have hcos : HasFDerivAt (fun w : Euc 2 => Real.cos (w.ofLp 0)) (-(Real.sin (z.ofLp 0) • L0)) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (z.ofLp 0)).comp_hasFDerivAt z hL0
  have hprod := (hsin.const_mul (1 / 2 : ℝ)).fun_mul hcos
  have htot := ((hx2.fun_add hy2).fun_add hprod).fun_sub (hasFDerivAt_const (3 : ℝ) z)
  rw [hasGradientAt_iff_hasFDerivAt]
  unfold c7c0
  convert htot using 1
  ext v
  simp [L0, L1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, c7gradC0]
  ring

private lemma c7_c0_decomp (z : Euc 2) :
    c7c0 z = (1 / 2 : ℝ) * ((z.ofLp 0 + z.ofLp 1) ^ 2 + (1 / 2 : ℝ) * Real.sin (z.ofLp 0 + z.ofLp 1)) +
             (1 / 2 : ℝ) * ((z.ofLp 0 - z.ofLp 1) ^ 2 + (-(1 / 2 : ℝ)) * Real.sin (z.ofLp 0 - z.ofLp 1)) - 3 := by
  dsimp only [c7c0]
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma c7_c0_smooth : IsLSmooth c7c0 3 := by
  refine ⟨fun z => (c7_c0_grad z).differentiableAt, fun z₁ z₂ => ?_⟩
  rw [(c7_c0_grad z₂).gradient, c7_c0_decomp z₁, c7_c0_decomp z₂]
  have hp := c7_1d_smooth (1 / 2 : ℝ) (by norm_num) (z₁.ofLp 0 + z₁.ofLp 1) (z₂.ofLp 0 + z₂.ofLp 1)
  have hm := c7_1d_smooth (-(1 / 2 : ℝ)) (by norm_num) (z₁.ofLp 0 - z₁.ofLp 1) (z₂.ofLp 0 - z₂.ofLp 1)
  rw [Real.cos_add] at hp
  rw [Real.cos_sub] at hm
  have hinner : inner ℝ (c7gradC0 z₂) (z₁ - z₂) =
      (2 * z₂.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z₂.ofLp 1) * Real.sin (z₂.ofLp 0)) * (z₁.ofLp 0 - z₂.ofLp 0) +
      (2 * z₂.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z₂.ofLp 1) * Real.cos (z₂.ofLp 0)) * (z₁.ofLp 1 - z₂.ofLp 1) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, c7gradC0, mul_comm]
  have hnorm : ‖z₂ - z₁‖ ^ 2 = (z₂.ofLp 0 - z₁.ofLp 0) ^ 2 + (z₂.ofLp 1 - z₁.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  rw [hinner, hnorm]
  linarith

private lemma c7_c0_wc (σ₁ : ℝ) (hσ₁ : 0 ≤ σ₁) : IsWeaklyConvex c7c0 σ₁ := by
  have hc0_convex : ConvexOn ℝ Set.univ c7c0 := by
    have hcp := c7_1d_convex (1 / 2 : ℝ) (by norm_num)
    have hcm := c7_1d_convex (-(1 / 2 : ℝ)) (by norm_num)
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, c7_c0_decomp]
    have h1 := hcp.2 (Set.mem_univ (z₁.ofLp 0 + z₁.ofLp 1)) (Set.mem_univ (z₂.ofLp 0 + z₂.ofLp 1)) ha hb hab
    have h2 := hcm.2 (Set.mem_univ (z₁.ofLp 0 - z₁.ofLp 1)) (Set.mem_univ (z₂.ofLp 0 - z₂.ofLp 1)) ha hb hab
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at h1 h2 ⊢
    have heq1 : a * z₁.ofLp 0 + b * z₂.ofLp 0 + (a * z₁.ofLp 1 + b * z₂.ofLp 1) =
        a * (z₁.ofLp 0 + z₁.ofLp 1) + b * (z₂.ofLp 0 + z₂.ofLp 1) := by ring
    have heq2 : a * z₁.ofLp 0 + b * z₂.ofLp 0 - (a * z₁.ofLp 1 + b * z₂.ofLp 1) =
        a * (z₁.ofLp 0 - z₁.ofLp 1) + b * (z₂.ofLp 0 - z₂.ofLp 1) := by ring
    rw [heq1, heq2]
    linarith
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
  have h1 := hc0_convex.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  have h2 : ‖a • z₁ + b • z₂‖ ^ 2 ≤ a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 := by
    have htri := norm_add_le (a • z₁) (b • z₂)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    have hsq1 : ‖a • z₁ + b • z₂‖ ^ 2 ≤ (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 := by
      nlinarith [norm_nonneg (a • z₁ + b • z₂), norm_nonneg z₁, norm_nonneg z₂]
    have hsq2 : a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
        a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by
      have ha1 : a - a ^ 2 = a * b := by nlinarith
      have hb1 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), mul_nonneg ha hb]
  simp only [smul_eq_mul] at h1 ⊢
  nlinarith

private lemma c7_c0_bound (z : Euc 2) (hz : z ∈ c7X) : max |c7c0 z| ‖gradient c7c0 z‖ ≤ 20 := by
  rw [(c7_c0_grad z).gradient]
  have hx1 := hz.1; have hx2 := hz.2.1; have hy1 := hz.2.2.1; have hy2 := hz.2.2.2
  have hsin0 : |Real.sin (z.ofLp 0)| ≤ 1 := Real.abs_sin_le_one _
  have hsin1 : |Real.sin (z.ofLp 1)| ≤ 1 := Real.abs_sin_le_one _
  have hcos0 : |Real.cos (z.ofLp 0)| ≤ 1 := Real.abs_cos_le_one _
  have hcos1 : |Real.cos (z.ofLp 1)| ≤ 1 := Real.abs_cos_le_one _
  have hsc : |Real.sin (z.ofLp 1) * Real.cos (z.ofLp 0)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.sin (z.ofLp 1)), abs_nonneg (Real.cos (z.ofLp 0))]
  have hss : |Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.sin (z.ofLp 1)), abs_nonneg (Real.sin (z.ofLp 0))]
  have hcc : |Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.cos (z.ofLp 1)), abs_nonneg (Real.cos (z.ofLp 0))]
  apply max_le
  · rw [abs_le]
    dsimp only [c7c0]
    constructor <;> nlinarith [(abs_le.mp hsc).1, (abs_le.mp hsc).2]
  · have hnorm_sq : ‖c7gradC0 z‖ ^ 2 =
        (2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)) ^ 2 +
        (2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, c7gradC0, Real.norm_eq_abs]
    have hsq_le : ‖c7gradC0 z‖ ^ 2 ≤ 20 ^ 2 := by
      rw [hnorm_sq]
      have hsq_of_abs : ∀ u M : ℝ, |u| ≤ M → u ^ 2 ≤ M ^ 2 := fun u M hu => by
        rw [← sq_abs]; nlinarith [abs_nonneg u]
      have h1 : |2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)| ≤ 6 := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hss).1, (abs_le.mp hss).2]
      have h2 : |2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)| ≤ 5 := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hcc).1, (abs_le.mp hcc).2]
      have h1s := hsq_of_abs _ 6 h1
      have h2s := hsq_of_abs _ 5 h2
      linarith
    nlinarith [norm_nonneg (c7gradC0 z)]

private lemma c7X_mk {a b : ℝ} (ha1 : -(5 / 2 : ℝ) ≤ a) (ha2 : a ≤ 5 / 2)
    (hb1 : -(1 / 10 : ℝ) ≤ b) (hb2 : b ≤ 2) : WithLp.toLp 2 ![a, b] ∈ c7X :=
  ⟨ha1, ha2, hb1, hb2⟩

private lemma c7_nonsing (z : Euc 2) (hz : z ∈ c7X) :
    (1 / 10 : ℝ) * feasVal (fun _ : Fin 1 => fun _ : Euc 2 => (0 : ℝ)) (fun _ : Fin 1 => c7c0) z ≤
    Metric.infDist
      ((∑ j : Fin 1, (c7c0 z) • gradient c7c0 z) +
       (∑ _ : Fin 1, (posPart (0 : ℝ)) • gradient (fun _ : Euc 2 => (0 : ℝ)) z))
      (Neg.neg '' normalCone c7X z) := by
  have hne : (Neg.neg '' normalCone c7X z).Nonempty :=
    ⟨(0 : Euc 2), (0 : Euc 2), ⟨hz, fun _ _ => by simp⟩, by simp⟩
  rw [Metric.le_infDist hne]
  rintro w ⟨ζ, hζ, rfl⟩
  have hsum_f : (∑ _ : Fin 1, (posPart (0 : ℝ)) • gradient (fun _ : Euc 2 => (0 : ℝ)) z) = 0 := by
    rw [Fin.sum_univ_one]
    have h0 : posPart (0 : ℝ) = 0 := by simp [posPart]
    rw [h0, zero_smul]
  rw [hsum_f, add_zero, Fin.sum_univ_one, dist_eq_norm, sub_neg_eq_add, (c7_c0_grad z).gradient]
  have hfeas : feasVal (fun _ : Fin 1 => fun _ : Euc 2 => (0 : ℝ)) (fun _ : Fin 1 => c7c0) z = |c7c0 z| := by
    simp only [feasVal, Fin.sum_univ_one, posPart, max_self, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs]
  rw [hfeas]
  have hx1 := hz.1; have hx2 := hz.2.1; have hy1 := hz.2.2.1; have hy2 := hz.2.2.2
  have hζ0_le : z.ofLp 0 < 5 / 2 → ζ.ofLp 0 ≤ 0 := by
    intro hlt
    let y : Euc 2 := WithLp.toLp 2 ![5 / 2, z.ofLp 1]
    have hyX : y ∈ c7X := c7X_mk (by norm_num) (by norm_num) hy1 hy2
    have hdot := hζ.2 y hyX
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hdot
    simp [dotProduct, Fin.sum_univ_two, y] at hdot
    nlinarith
  have hζ0_ge : -(5 / 2 : ℝ) < z.ofLp 0 → 0 ≤ ζ.ofLp 0 := by
    intro hlt
    let y : Euc 2 := WithLp.toLp 2 ![-(5 / 2 : ℝ), z.ofLp 1]
    have hyX : y ∈ c7X := c7X_mk (by norm_num) (by norm_num) hy1 hy2
    have hdot := hζ.2 y hyX
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hdot
    simp [dotProduct, Fin.sum_univ_two, y] at hdot
    nlinarith
  have hζ1_le : z.ofLp 1 < 2 → ζ.ofLp 1 ≤ 0 := by
    intro hlt
    let y : Euc 2 := WithLp.toLp 2 ![z.ofLp 0, 2]
    have hyX : y ∈ c7X := c7X_mk hx1 hx2 (by norm_num) (by norm_num)
    have hdot := hζ.2 y hyX
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hdot
    simp [dotProduct, Fin.sum_univ_two, y] at hdot
    nlinarith
  have hζ1_ge : -(1 / 10 : ℝ) < z.ofLp 1 → 0 ≤ ζ.ofLp 1 := by
    intro hlt
    let y : Euc 2 := WithLp.toLp 2 ![z.ofLp 0, -(1 / 10 : ℝ)]
    have hyX : y ∈ c7X := c7X_mk hx1 hx2 (by norm_num) (by norm_num)
    have hdot := hζ.2 y hyX
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hdot
    simp [dotProduct, Fin.sum_univ_two, y] at hdot
    nlinarith
  have hnorm0 : ∀ v : Euc 2, |v.ofLp 0| ≤ ‖v‖ := fun v => by
    have hsq : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have hle : |v.ofLp 0| ^ 2 ≤ ‖v‖ ^ 2 := by rw [sq_abs, hsq]; linarith [sq_nonneg (v.ofLp 1)]
    nlinarith [abs_nonneg (v.ofLp 0), norm_nonneg v]
  have hnorm1 : ∀ v : Euc 2, |v.ofLp 1| ≤ ‖v‖ := fun v => by
    have hsq : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have hle : |v.ofLp 1| ^ 2 ≤ ‖v‖ ^ 2 := by rw [sq_abs, hsq]; linarith [sq_nonneg (v.ofLp 0)]
    nlinarith [abs_nonneg (v.ofLp 1), norm_nonneg v]
  have hsc : |Real.sin (z.ofLp 1) * Real.cos (z.ofLp 0)| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one (z.ofLp 1), Real.abs_cos_le_one (z.ofLp 0),
      abs_nonneg (Real.sin (z.ofLp 1)), abs_nonneg (Real.cos (z.ofLp 0))]
  have hss : |Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one (z.ofLp 1), Real.abs_sin_le_one (z.ofLp 0),
      abs_nonneg (Real.sin (z.ofLp 1)), abs_nonneg (Real.sin (z.ofLp 0))]
  have hcc : |Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one (z.ofLp 1), Real.abs_cos_le_one (z.ofLp 0),
      abs_nonneg (Real.cos (z.ofLp 1)), abs_nonneg (Real.cos (z.ofLp 0))]
  set v : Euc 2 := c7c0 z • c7gradC0 z + ζ
  have hv0 : v.ofLp 0 = c7c0 z * (2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)) + ζ.ofLp 0 := by
    simp [v, c7gradC0]
  have hv1 : v.ofLp 1 = c7c0 z * (2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)) + ζ.ofLp 1 := by
    simp [v, c7gradC0]
  by_cases hxr : z.ofLp 0 = 5 / 2
  · have hcz : 0 < c7c0 z := by
      have hsq : (z.ofLp 0) ^ 2 = 25 / 4 := by rw [hxr]; norm_num
      unfold c7c0; linarith [(abs_le.mp hsc).1, sq_nonneg (z.ofLp 1), hsq]
    have hζ0 : 0 ≤ ζ.ofLp 0 := hζ0_ge (by linarith)
    have hgx : 1 / 10 ≤ 2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0) := by
      linarith [(abs_le.mp hss).2, hxr]
    have hle : (1 / 10 : ℝ) * |c7c0 z| ≤ v.ofLp 0 := by
      rw [abs_of_pos hcz, hv0]
      have hmul : (1 / 10 : ℝ) * c7c0 z ≤ c7c0 z * (2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)) := by
        nlinarith [hcz, hgx]
      linarith
    exact le_trans hle (le_trans (le_abs_self _) (hnorm0 v))
  · by_cases hxl : z.ofLp 0 = -(5 / 2 : ℝ)
    · have hcz : 0 < c7c0 z := by
        have hsq : (z.ofLp 0) ^ 2 = 25 / 4 := by rw [hxl]; norm_num
        unfold c7c0; linarith [(abs_le.mp hsc).1, sq_nonneg (z.ofLp 1), hsq]
      have hζ0 : ζ.ofLp 0 ≤ 0 := hζ0_le (by linarith)
      have hgx : 2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0) ≤ -(1 / 10 : ℝ) := by
        linarith [(abs_le.mp hss).1, hxl]
      have hle : (1 / 10 : ℝ) * |c7c0 z| ≤ -v.ofLp 0 := by
        rw [abs_of_pos hcz, hv0]
        have hmul : c7c0 z * (2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)) ≤ -((1 / 10 : ℝ) * c7c0 z) := by
          nlinarith [hcz, hgx]
        linarith
      exact le_trans hle (le_trans (neg_le_abs _) (hnorm0 v))
    · have hζ0_eq : ζ.ofLp 0 = 0 :=
        le_antisymm (hζ0_le (lt_of_le_of_ne hx2 hxr)) (hζ0_ge (lt_of_le_of_ne hx1 (Ne.symm hxl)))
      by_cases hxmid : 1 / 2 ≤ |z.ofLp 0|
      · have hgx_abs : 1 / 2 ≤ |2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0)| := by
          rcases le_or_gt 0 (z.ofLp 0) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hxmid
            have hpos : 1 / 2 ≤ 2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0) := by
              linarith [(abs_le.mp hss).2]
            exact le_trans hpos (le_abs_self _)
          · rw [abs_of_neg hneg] at hxmid
            have hneg2 : 2 * z.ofLp 0 - (1 / 2 : ℝ) * Real.sin (z.ofLp 1) * Real.sin (z.ofLp 0) ≤ -(1 / 2 : ℝ) := by
              linarith [(abs_le.mp hss).1]
            exact le_trans (by linarith) (neg_le_abs _)
        have hle : (1 / 10 : ℝ) * |c7c0 z| ≤ |v.ofLp 0| := by
          rw [hv0, hζ0_eq, add_zero, abs_mul]
          have h1 : (1 / 10 : ℝ) * |c7c0 z| ≤ |c7c0 z| * (1 / 2) := by linarith [abs_nonneg (c7c0 z)]
          exact le_trans h1 (mul_le_mul_of_nonneg_left hgx_abs (abs_nonneg _))
        exact le_trans hle (hnorm0 v)
      · push_neg at hxmid
        by_cases hyt : z.ofLp 1 = 2
        · have hcz : 0 < c7c0 z := by
            have hsq : (z.ofLp 1) ^ 2 = 4 := by rw [hyt]; norm_num
            unfold c7c0; linarith [(abs_le.mp hsc).1, sq_nonneg (z.ofLp 0), hsq]
          have hζ1 : 0 ≤ ζ.ofLp 1 := hζ1_ge (by linarith)
          have hgy : 1 / 10 ≤ 2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0) := by
            linarith [(abs_le.mp hcc).1, hyt]
          have hle : (1 / 10 : ℝ) * |c7c0 z| ≤ v.ofLp 1 := by
            rw [abs_of_pos hcz, hv1]
            have hmul : (1 / 10 : ℝ) * c7c0 z ≤ c7c0 z * (2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)) := by
              nlinarith [hcz, hgy]
            linarith
          exact le_trans hle (le_trans (le_abs_self _) (hnorm1 v))
        · by_cases hyhi : 1 / 2 ≤ z.ofLp 1
          · have hζ1_eq : ζ.ofLp 1 = 0 :=
              le_antisymm (hζ1_le (lt_of_le_of_ne hy2 hyt)) (hζ1_ge (by linarith))
            have hgy : 1 / 2 ≤ 2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0) := by
              linarith [(abs_le.mp hcc).1]
            have hle : (1 / 10 : ℝ) * |c7c0 z| ≤ |v.ofLp 1| := by
              rw [hv1, hζ1_eq, add_zero, abs_mul,
                abs_of_nonneg (show 0 ≤ 2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0) by linarith)]
              have h1 : (1 / 10 : ℝ) * |c7c0 z| ≤ |c7c0 z| * (1 / 2) := by linarith [abs_nonneg (c7c0 z)]
              exact le_trans h1 (mul_le_mul_of_nonneg_left hgy (abs_nonneg _))
            exact le_trans hle (hnorm1 v)
          · push_neg at hyhi
            have hζ1_le0 : ζ.ofLp 1 ≤ 0 := hζ1_le (lt_of_le_of_ne hy2 hyt)
            have hx_sq : (z.ofLp 0) ^ 2 ≤ 1 / 4 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (z.ofLp 0), hxmid]
            have hy_sq : (z.ofLp 1) ^ 2 ≤ 1 / 4 := by
              have hyabs : |z.ofLp 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
              rw [← sq_abs]; nlinarith [abs_nonneg (z.ofLp 1), hyabs]
            have hcz : c7c0 z < 0 := by
              unfold c7c0; linarith [(abs_le.mp hsc).2, hx_sq, hy_sq]
            have hcos_x : 7 / 8 ≤ Real.cos (z.ofLp 0) := by
              have h1 := Real.one_sub_sq_div_two_le_cos (x := z.ofLp 0)
              linarith
            have hcos_y : 7 / 8 ≤ Real.cos (z.ofLp 1) := by
              have h1 := Real.one_sub_sq_div_two_le_cos (x := z.ofLp 1)
              linarith
            have hcos_prod : 49 / 64 ≤ Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0) := by
              have hmul := mul_le_mul hcos_y hcos_x (by norm_num) (by linarith)
              linarith
            have hgy : 1 / 10 ≤ 2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0) := by
              linarith [hy1, hcos_prod]
            have hle : (1 / 10 : ℝ) * |c7c0 z| ≤ -v.ofLp 1 := by
              rw [abs_of_neg hcz, hv1]
              have hmul : c7c0 z * (2 * z.ofLp 1 + (1 / 2 : ℝ) * Real.cos (z.ofLp 1) * Real.cos (z.ofLp 0)) ≤ (1 / 10 : ℝ) * c7c0 z := by
                nlinarith [hcz, hgy]
              linarith
            exact le_trans hle (le_trans (neg_le_abs _) (hnorm1 v))

private lemma c7_subdiff_int (z : Euc 2)
    (hx1 : -(5 / 2 : ℝ) < z.ofLp 0) (hx2 : z.ofLp 0 < 5 / 2)
    (hy1 : -(1 / 10 : ℝ) < z.ofLp 1) (hy2 : z.ofLp 1 < 2) :
    subdiff c7X (fun _ : Euc 2 => (0 : ℝ)) z = {0} := by
  ext ζ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hζ
    have hζ0 : ζ.ofLp 0 = 0 := by
      have h1 : ζ.ofLp 0 ≤ 0 := by
        let y : Euc 2 := WithLp.toLp 2 ![5 / 2, z.ofLp 1]
        have hyX : y ∈ c7X := c7X_mk (by norm_num) (by norm_num) hy1.le hy2.le
        have hd := hζ.2 y hyX
        simp only [zero_add] at hd
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hd
        simp [dotProduct, Fin.sum_univ_two, y] at hd
        nlinarith
      have h2 : 0 ≤ ζ.ofLp 0 := by
        let y : Euc 2 := WithLp.toLp 2 ![-(5 / 2 : ℝ), z.ofLp 1]
        have hyX : y ∈ c7X := c7X_mk (by norm_num) (by norm_num) hy1.le hy2.le
        have hd := hζ.2 y hyX
        simp only [zero_add] at hd
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hd
        simp [dotProduct, Fin.sum_univ_two, y] at hd
        nlinarith
      linarith
    have hζ1 : ζ.ofLp 1 = 0 := by
      have h1 : ζ.ofLp 1 ≤ 0 := by
        let y : Euc 2 := WithLp.toLp 2 ![z.ofLp 0, 2]
        have hyX : y ∈ c7X := c7X_mk hx1.le hx2.le (by norm_num) (by norm_num)
        have hd := hζ.2 y hyX
        simp only [zero_add] at hd
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hd
        simp [dotProduct, Fin.sum_univ_two, y] at hd
        nlinarith
      have h2 : 0 ≤ ζ.ofLp 1 := by
        let y : Euc 2 := WithLp.toLp 2 ![z.ofLp 0, -(1 / 10 : ℝ)]
        have hyX : y ∈ c7X := c7X_mk hx1.le hx2.le (by norm_num) (by norm_num)
        have hd := hζ.2 y hyX
        simp only [zero_add] at hd
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hd
        simp [dotProduct, Fin.sum_univ_two, y] at hd
        nlinarith
      linarith
    ext i; fin_cases i <;> [exact hζ0; exact hζ1]
  · rintro rfl
    exact ⟨⟨hx1.le, hx2.le, hy1.le, hy2.le⟩, fun _ _ => by simp⟩

private lemma c7_contradiction {α A B₁ B₂ C : ℝ} (hα : 1 / 2 < α)
    (h : ∀ K : ℕ, 1 ≤ K →
      α ≤ (1 / (K : ℝ)) * A + (B₁ / Real.sqrt (K : ℝ)) * B₂ + (1 / ((K : ℝ) ^ ((1 : ℝ) / 3))) * C) :
    False := by
  let B : ℝ := B₁ * B₂
  let M : ℕ := Nat.ceil (4 * (|A| + |B| + |C| + 1)) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hM_gt : 4 * (|A| + |B| + |C| + 1) < (M : ℝ) := by
    have h1 := Nat.le_ceil (4 * (|A| + |B| + |C| + 1))
    have h2 : (M : ℝ) = (Nat.ceil (4 * (|A| + |B| + |C| + 1)) : ℝ) + 1 := by
      dsimp only [M]; push_cast; rfl
    linarith
  let K : ℕ := M ^ 3
  have hK_ge1 : 1 ≤ K := one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le _))
  have hineq := h K hK_ge1
  have hK_rpow : ((K : ℝ) ^ ((1 : ℝ) / 3)) = (M : ℝ) := by
    have hKcast : (K : ℝ) = (M : ℝ) ^ (3 : ℕ) := by dsimp only [K]; push_cast; rfl
    rw [hKcast, ← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hM_pos.le]
    norm_num
  have hK_ge_M : (M : ℝ) ≤ (K : ℝ) := by
    have hKcast : (K : ℝ) = (M : ℝ) ^ (3 : ℕ) := by dsimp only [K]; push_cast; rfl
    have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hM3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith [sq_nonneg (M : ℝ)]
    rw [hKcast]; linarith
  have hsqrtK_ge_M : (M : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [Real.le_sqrt hM_pos.le (by positivity)]
    have hKcast : (K : ℝ) = (M : ℝ) ^ (3 : ℕ) := by dsimp only [K]; push_cast; rfl
    rw [hKcast]; nlinarith
  have hterm1 : (1 / (K : ℝ)) * A ≤ |A| / (M : ℝ) := by
    calc (1 / (K : ℝ)) * A = A / (K : ℝ) := by ring
      _ ≤ |A| / (K : ℝ) := div_le_div_of_nonneg_right (le_abs_self A) (by positivity)
      _ ≤ |A| / (M : ℝ) := div_le_div_of_nonneg_left (abs_nonneg A) hM_pos hK_ge_M
  have hterm2 : (B₁ / Real.sqrt (K : ℝ)) * B₂ ≤ |B| / (M : ℝ) := by
    have heq : (B₁ / Real.sqrt (K : ℝ)) * B₂ = B / Real.sqrt (K : ℝ) := by dsimp only [B]; ring
    rw [heq]
    calc B / Real.sqrt (K : ℝ) ≤ |B| / Real.sqrt (K : ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _)
      _ ≤ |B| / (M : ℝ) := div_le_div_of_nonneg_left (abs_nonneg B) hM_pos hsqrtK_ge_M
  have hterm3 : (1 / ((K : ℝ) ^ ((1 : ℝ) / 3))) * C ≤ |C| / (M : ℝ) := by
    rw [hK_rpow]
    calc (1 / (M : ℝ)) * C = C / (M : ℝ) := by ring
      _ ≤ |C| / (M : ℝ) := div_le_div_of_nonneg_right (le_abs_self C) hM_pos.le
  have hsum_le : (|A| + |B| + |C|) / (M : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ hM_pos]; linarith
  have hadd : |A| / (M : ℝ) + |B| / (M : ℝ) + |C| / (M : ℝ) = (|A| + |B| + |C|) / (M : ℝ) := by ring
  linarith

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  let X : Set (Euc 2) := c7X
  let g : Euc 2 → ℝ := fun _ => 0
  let f₀ : Euc 2 → ℝ := fun _ => 0
  let f : Fin 1 → Euc 2 → ℝ := fun _ _ => 0
  let c0 : Euc 2 → ℝ := c7c0
  let c : Fin 1 → Euc 2 → ℝ := fun _ => c7c0
  let gradC0 : Euc 2 → Euc 2 := c7gradC0
  have hX_compact : IsCompact X := c7_X_compact
  have hX_convex : Convex ℝ X := c7_X_convex
  have hX_ne : X.Nonempty := c7_X_ne
  have hc0_cd : ContDiff ℝ 1 c0 := c7_c0_cd
  have hc0_grad : ∀ z : Euc 2, HasGradientAt c0 (gradC0 z) z := c7_c0_grad
  have hc0_smooth : IsLSmooth c0 3 := c7_c0_smooth
  have hc0_wc : ∀ σ₁ : ℝ, 0 ≤ σ₁ → IsWeaklyConvex c0 σ₁ := c7_c0_wc
  have hc0_bound : ∀ z ∈ X, max |c0 z| ‖gradient c0 z‖ ≤ 20 := c7_c0_bound
  have hzero_grad2 : ∀ z : Euc 2, gradient (fun _ : Euc 2 => (0 : ℝ)) z = 0 := fun z => by
    have h1 : HasGradientAt (fun _ : Euc 2 => (0 : ℝ)) (0 : Euc 2) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using hasFDerivAt_const (0 : ℝ) z
    exact h1.gradient
  have hzero_smooth2 : IsLSmooth (fun _ : Euc 2 => (0 : ℝ)) 0 := by
    refine ⟨differentiable_const 0, fun x y => ?_⟩
    simp [hzero_grad2]
  have hzero_wc2 : IsWeaklyConvex (fun _ : Euc 2 => (0 : ℝ)) 0 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp
  have hnonsing : ∀ z ∈ X, (1 / 10 : ℝ) * feasVal f c z ≤
      Metric.infDist
        ((∑ j : Fin 1, (c j z) • gradient (c j) z) +
         (∑ i : Fin 1, (posPart (f i z)) • gradient (f i) z))
        (Neg.neg '' normalCone X z) := c7_nonsing
  let pPt : Euc 2 := WithLp.toLp 2 ![-(Real.pi / 2), 0]
  let qPt : Euc 2 := WithLp.toLp 2 ![Real.pi / 2, 0]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi315 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let α : ℝ := 3 - (Real.pi / 2) ^ 2
  have hα_pos : 1 / 2 < α := by dsimp only [α]; nlinarith
  have hpX : pPt ∈ X := c7X_mk (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hqX : qPt ∈ X := c7X_mk (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hcp : c7c0 pPt = -α := by
    simp only [c7c0, pPt, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Real.sin_zero]
    ring
  have hcq : c7c0 qPt = -α := by
    simp only [c7c0, qPt, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Real.sin_zero]
    ring
  have hgrad_p : c7gradC0 pPt = WithLp.toLp 2 ![-Real.pi, 0] := by
    ext i; fin_cases i <;>
      (simp [c7gradC0, pPt, Real.sin_zero, Real.cos_neg, Real.cos_pi_div_two]; try ring)
  have hgrad_q : c7gradC0 qPt = WithLp.toLp 2 ![Real.pi, 0] := by
    ext i; fin_cases i <;>
      (simp [c7gradC0, qPt, Real.sin_zero, Real.cos_pi_div_two]; try ring)
  let σ₁ : ℝ := α / 40
  have hσ₁_nn : 0 ≤ σ₁ := by dsimp only [σ₁]; linarith
  let xbar : ℕ → Euc 2 := fun k => if Even k then pPt else qPt
  let R : ℕ → ℕ := fun _ => 1
  have hxbar_mem : ∀ k, xbar k ∈ X := fun k => by
    dsimp only [xbar]; split_ifs <;> assumption
  have hsubdiff_int : ∀ z : Euc 2,
      -(5 / 2 : ℝ) < z.ofLp 0 → z.ofLp 0 < 5 / 2 → -(1 / 10 : ℝ) < z.ofLp 1 → z.ofLp 1 < 2 →
      subdiff X g z = {0} := c7_subdiff_int
  have hsub_p : subdiff X g pPt = {0} :=
    hsubdiff_int pPt
      (by simp only [pPt, Matrix.cons_val_zero]; linarith)
      (by simp only [pPt, Matrix.cons_val_zero]; linarith)
      (by simp only [pPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
      (by simp only [pPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
  have hsub_q : subdiff X g qPt = {0} :=
    hsubdiff_int qPt
      (by simp only [qPt, Matrix.cons_val_zero]; linarith)
      (by simp only [qPt, Matrix.cons_val_zero]; linarith)
      (by simp only [qPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
      (by simp only [qPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
  have hρc : (∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, σ₁ * 20) = α / 2 := by
    simp [σ₁]; ring
  have hstop : ∀ k : ℕ, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c (2 * (0 + (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) *
          ((∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, σ₁ * 20))))
        (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) (xbar k)) (xbar (k + 1)) + ξ‖ ≤
      1 / (1 * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3)) := by
    intro k
    refine ⟨0, ⟨hxbar_mem (k + 1), fun _ _ => by simp [g]⟩, ?_⟩
    have hgr := (hasGradientAt_phiSub f₀ f c
      (2 * (0 + (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) *
        ((∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, σ₁ * 20))))
      (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) (xbar k) (xbar (k + 1))
      (differentiable_const 0 _) (fun _ => differentiable_const 0 _)
      (fun _ => (hc0_grad _).differentiableAt)).gradient
    rw [hgr, hρc]
    have hgrad_zero : gradient f₀ (xbar (k + 1)) +
        (2 * (0 + 1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * (α / 2))) • (xbar (k + 1) - xbar k) +
        (∑ j : Fin 1, (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * c j (xbar (k + 1))) • gradient (c j) (xbar (k + 1))) +
        (∑ i : Fin 1, (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * posPart (f i (xbar (k + 1)))) •
          gradient (f i) (xbar (k + 1))) + 0 = 0 := by
      have hgf0 : gradient f₀ (xbar (k + 1)) = 0 := hzero_grad2 (xbar (k + 1))
      have hsum_f : (∑ i : Fin 1, (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * posPart (f i (xbar (k + 1)))) •
          gradient (f i) (xbar (k + 1))) = 0 := by
        rw [Fin.sum_univ_one]
        have h0 : posPart (f 0 (xbar (k + 1))) = 0 := by simp [f, posPart]
        rw [h0, mul_zero, zero_smul]
      rw [hgf0, zero_add, hsum_f, add_zero, add_zero, Fin.sum_univ_one]
      change (2 * (0 + 1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * (α / 2))) • (xbar (k + 1) - xbar k) +
        (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * c7c0 (xbar (k + 1))) • gradient c7c0 (xbar (k + 1)) = 0
      rw [(c7_c0_grad (xbar (k + 1))).gradient]
      by_cases hev : Even k
      · have hodd : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hev
        simp only [xbar, if_pos hev, if_neg hodd, hcq, hgrad_q]
        ext i; fin_cases i <;> simp [pPt, qPt] <;> ring
      · have hev1 : Even (k + 1) := by
          rw [Nat.even_add_one]; exact hev
        simp only [xbar, if_neg hev, if_pos hev1, hcp, hgrad_p]
        ext i; fin_cases i <;> simp [pPt, qPt] <;> ring
    rw [hgrad_zero, norm_zero]
    positivity
  have hfeas_eq : ∀ l : ℕ, feasVal f c (xbar l) = α := fun l => by
    have hcval : c7c0 (xbar l) = -α := by
      dsimp only [xbar]; split_ifs <;> [exact hcp; exact hcq]
    simp only [feasVal, Fin.sum_univ_one, f, posPart, max_self, zero_pow two_ne_zero, add_zero, c,
      hcval, neg_sq, Real.sqrt_sq (by linarith : 0 ≤ α)]
  have hcomp_eq : ∀ l : ℕ, ∀ b : ℝ, compVal f b (xbar l) = 0 := fun l b => by
    simp [compVal, f, posPart]
  have hstat_eq : ∀ l : ℕ, ∀ b : ℝ, 0 ≤ b → statVal f₀ f c X g b (xbar l) = b * α * Real.pi := by
    intro l b hb
    have hsub : subdiff X g (xbar l) = {0} := by
      dsimp only [xbar]; split_ifs <;> [exact hsub_p; exact hsub_q]
    have hneg : Neg.neg '' ({0} : Set (Euc 2)) = {0} := by simp
    dsimp only [statVal]
    have hgf0 : gradient f₀ (xbar l) = 0 := hzero_grad2 (xbar l)
    have hsum_f : (∑ i : Fin 1, (b * posPart (f i (xbar l))) • gradient (f i) (xbar l)) = 0 := by
      rw [Fin.sum_univ_one]
      have h0 : posPart (f 0 (xbar l)) = 0 := by simp [f, posPart]
      rw [h0, mul_zero, zero_smul]
    rw [hgf0, zero_add, hsum_f, zero_add, Fin.sum_univ_one, hsub, hneg,
      Metric.infDist_singleton, dist_zero_right]
    change ‖(b * c7c0 (xbar l)) • gradient c7c0 (xbar l)‖ = b * α * Real.pi
    rw [(c7_c0_grad (xbar l)).gradient]
    have hnorm : ‖(b * c7c0 (xbar l)) • c7gradC0 (xbar l)‖ = b * α * Real.pi := by
      rw [norm_smul, Real.norm_eq_abs]
      have hcval : c7c0 (xbar l) = -α := by
        dsimp only [xbar]; split_ifs <;> [exact hcp; exact hcq]
      have hgn : ‖c7gradC0 (xbar l)‖ = Real.pi := by
        have hsq : ‖c7gradC0 (xbar l)‖ ^ 2 = Real.pi ^ 2 := by
          dsimp only [xbar]; split_ifs
          · rw [hgrad_p, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
          · rw [hgrad_q, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
        nlinarith [norm_nonneg (c7gradC0 (xbar l)), hpi3]
      rw [hcval, hgn, mul_neg, abs_neg, abs_of_nonneg (by nlinarith : 0 ≤ b * α)]
    exact hnorm
  have hopt : ∀ K : ℕ, 1 ≤ K →
      1 ≤ R K ∧ R K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g (1 * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))
          (max (feasVal f c (xbar (R K)))
               (compVal f (1 * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))) ≤
        max (statVal f₀ f c X g (1 * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l))
          (max (feasVal f c (xbar l))
               (compVal f (1 * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l))) := by
    intro K hK
    refine ⟨le_refl 1, hK, fun l hl _ => ?_⟩
    dsimp only [R]
    rw [hfeas_eq 1, hfeas_eq l, hcomp_eq, hcomp_eq,
      hstat_eq 1 _ (by positivity), hstat_eq l _ (by positivity)]
    have h1l : ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (l : ℝ) ^ ((1 : ℝ) / 3) := by
      apply Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hl) (by norm_num)
    apply max_le_max _ (le_refl _)
    have hαpi : 0 ≤ α * Real.pi := mul_nonneg (by linarith) (by linarith)
    calc 1 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * α * Real.pi
        = ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (α * Real.pi) := by ring
      _ ≤ (l : ℝ) ^ ((1 : ℝ) / 3) * (α * Real.pi) := mul_le_mul_of_nonneg_right h1l hαpi
      _ = 1 * (l : ℝ) ^ ((1 : ℝ) / 3) * α * Real.pi := by ring
  have hres := h 2 1 1 X g f₀ f c 0 (fun _ => 0) (fun _ => 3) 0 0 0 (fun _ => 0) (fun _ => 20)
    0 (fun _ => 0) (fun _ => σ₁) (1 / 10) 1 xbar R
    hX_ne hX_compact hX_convex
    (convexOn_const 0 hX_convex) continuousOn_const.lowerSemicontinuousOn
    contDiff_const (fun _ => contDiff_const) (fun _ => hc0_cd)
    (le_refl 0) hzero_smooth2 (fun _ => ⟨le_refl 0, hzero_smooth2⟩)
    (fun _ => ⟨by norm_num, hc0_smooth⟩)
    (fun _ _ => by simp [f₀, hzero_grad2])
    (fun _ _ _ => by simp [f, hzero_grad2])
    (fun _ z hz => hc0_bound z hz)
    (fun _ _ => by simp [g]) (le_refl 0)
    (fun z hz => ⟨0, hz, fun _ _ => by simp [g]⟩)
    (fun z _ ζ hζ => ⟨ζ, ⟨hζ.1, fun y hy => by
        have := hζ.2 y hy
        simp only [g, zero_add] at this
        exact this⟩, 0, by simp, by simp⟩)
    (le_refl 0) hzero_wc2 (fun _ => ⟨le_refl 0, hzero_wc2⟩)
    (fun _ => ⟨hσ₁_nn, hc0_wc σ₁ hσ₁_nn⟩)
    (by norm_num) hnonsing zero_lt_one hxbar_mem hstop hopt
  have hfeas_le : ∀ K : ℕ, α ≤ max (statVal f₀ f c X g (1 * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))
      (max (feasVal f c (xbar (R K)))
           (compVal f (1 * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))) := fun K => by
    rw [← hfeas_eq (R K)]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  exact c7_contradiction hα_pos (fun K hK => le_trans (hfeas_le K) (hres K hK))

theorem refute_claim_8 : ¬ claim_8 := by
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
  have hx_abs : ∀ x : Euc 1, x ∈ X → |x.ofLp 0| ≤ 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have h1 : (x.ofLp 0) ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg (x.ofLp 0)]
  have hc_bound : ∀ (j : Fin 1) (x : Euc 1), x ∈ X → max |c j x| ‖gradient (c j) x‖ ≤ 2 := by
    intro j x hx
    have hx0 := hx_abs x hx
    rw [(hc_grad j x).gradient]
    have hgnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)‖ = 2 * |x.ofLp 0| := by
      have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)‖ ^ 2 = (2 * |x.ofLp 0|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)), abs_nonneg (x.ofLp 0)]
    rw [hgnorm]
    apply max_le
    · dsimp only [c]
      have hsq : (x.ofLp 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.ofLp 0)]
      rw [abs_le]; constructor <;> linarith [sq_nonneg (x.ofLp 0)]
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
  have hzero_wc0 : IsWeaklyConvex (fun _ : Euc 1 => (0 : ℝ)) 0 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp
  have hzero_wc1 : IsWeaklyConvex (fun _ : Euc 1 => (0 : ℝ)) 1 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, zero_add]
    have htri := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
      nlinarith [norm_nonneg (a • x + b • y), norm_nonneg x, norm_nonneg y]
    have hsq2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have ha1 : a - a ^ 2 = a * b := by nlinarith
      have hb1 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  -- Existence of stationary point in [-1/2, 1/2] for each previous iterate in [-1, 1]
  have hstep_ex : ∀ t : ℝ, |t| ≤ 1 →
      ∃ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 2 * (s - t) + 2000 * s * (s ^ 2 - 1) = 0 := by
    intro t ht
    let ψ : ℝ → ℝ := fun s => 2 * (s - t) + 2000 * s * (s ^ 2 - 1)
    have hcont : ContinuousOn ψ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
    have hle : ψ (1 / 2) ≤ 0 := by
      dsimp only [ψ]; nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    have hge : 0 ≤ ψ (-(1 / 2 : ℝ)) := by
      dsimp only [ψ]; nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    have hmem : (0 : ℝ) ∈ Set.Icc (ψ (1 / 2)) (ψ (-(1 / 2 : ℝ))) := ⟨hle, hge⟩
    exact intermediate_value_Icc' (by norm_num) hcont hmem
  let nextT : ℝ → ℝ := fun t =>
    if ht : |t| ≤ 1 then (hstep_ex t ht).choose else 0
  have hnextT_spec : ∀ t : ℝ, |t| ≤ 1 →
      |nextT t| ≤ 1 / 2 ∧ 2 * (nextT t - t) + 2000 * nextT t * ((nextT t) ^ 2 - 1) = 0 := by
    intro t ht
    dsimp only [nextT]
    rw [dif_pos ht]
    have hspec := (hstep_ex t ht).choose_spec
    exact ⟨abs_le.mpr hspec.1, hspec.2⟩
  let xSeq : ℕ → ℝ := Nat.rec 1 (fun _ prev => nextT prev)
  have hxSeq_le1 : ∀ k, |xSeq k| ≤ 1 := by
    intro k
    induction k with
    | zero => simp [xSeq]
    | succ k ih =>
      have h1 := (hnextT_spec (xSeq k) ih).1
      change |nextT (xSeq k)| ≤ 1
      linarith
  have hxSeq_succ : ∀ k, |xSeq (k + 1)| ≤ 1 / 2 ∧
      2 * (xSeq (k + 1) - xSeq k) + 2000 * xSeq (k + 1) * ((xSeq (k + 1)) ^ 2 - 1) = 0 := fun k =>
    hnextT_spec (xSeq k) (hxSeq_le1 k)
  let xbar : ℕ → Euc 1 := fun k => WithLp.toLp 2 (fun _ => xSeq k)
  have hxbar_mem : ∀ k, xbar k ∈ X := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖xbar k‖ ^ 2 = (xSeq k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [xbar, Real.norm_eq_abs]
    have h1 : (xSeq k) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hxSeq_le1 k, abs_nonneg (xSeq k)]
    nlinarith [norm_nonneg (xbar k)]
  have hstop : ∀ k : ℕ, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c (2 * (1 + 1000 * ((∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, (0 : ℝ) * 2))))
        1000 (xbar k)) (xbar (k + 1)) + ξ‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    refine ⟨0, ⟨hxbar_mem (k + 1), fun _ _ => by simp [g]⟩, ?_⟩
    have hgr := (hasGradientAt_phiSub f₀ f c
      (2 * (1 + 1000 * ((∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, (0 : ℝ) * 2))))
      1000 (xbar k) (xbar (k + 1))
      (differentiable_const 0 _) (fun _ => differentiable_const 0 _)
      (fun j => (hc_grad j _).differentiableAt)).gradient
    rw [hgr]
    have hzero_vec : gradient f₀ (xbar (k + 1)) +
        (2 * (1 + 1000 * (∑ _ : Fin 1, (0 : ℝ) * 0 + ∑ _ : Fin 1, (0 : ℝ) * 2))) • (xbar (k + 1) - xbar k) +
        (∑ j : Fin 1, (1000 * c j (xbar (k + 1))) • gradient (c j) (xbar (k + 1))) +
        (∑ i : Fin 1, (1000 * posPart (f i (xbar (k + 1)))) • gradient (f i) (xbar (k + 1))) + 0 = 0 := by
      simp only [Fin.sum_univ_one, (hc_grad 0 _).gradient, f₀, f, posPart, max_self, mul_zero,
        zero_smul, add_zero, hzero_grad, zero_add, c]
      ext i; fin_cases i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        WithLp.ofLp_toLp, xbar]
      have heq := (hxSeq_succ k).2
      linear_combination heq
    rw [hzero_vec, norm_zero]
    positivity
  let obj : ℕ → ℝ := fun l => max (statVal f₀ f c X g 1000 (xbar l)) (feasVal f c (xbar l))
  have hmin_ex : ∀ K : ℕ, 1 ≤ K → ∃ l ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc 1 K, obj l ≤ obj j :=
    fun K hK => Finset.exists_min_image (Finset.Icc 1 K) obj ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hK⟩⟩
  let R : ℕ → ℕ := fun K => if hK : 1 ≤ K then (hmin_ex K hK).choose else 1
  have hopt : ∀ K : ℕ, 1 ≤ K →
      1 ≤ R K ∧ R K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g 1000 (xbar (R K))) (feasVal f c (xbar (R K))) ≤
        max (statVal f₀ f c X g 1000 (xbar l)) (feasVal f c (xbar l)) := by
    intro K hK
    dsimp only [R]
    rw [dif_pos hK]
    have hsp := (hmin_ex K hK).choose_spec
    have hmem := Finset.mem_Icc.mp hsp.1
    exact ⟨hmem.1, hmem.2, fun l hl1 hlK => hsp.2 l (Finset.mem_Icc.mpr ⟨hl1, hlK⟩)⟩
  have hres := h 1 1 1 X g f₀ f c 0 (fun _ => 0) (fun _ => 2) 0 0 0 (fun _ => 0) (fun _ => 2)
    1 (fun _ => 0) (fun _ => 0) 1000 xbar R
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (convexOn_const 0 (convex_closedBall 0 1)) continuousOn_const.lowerSemicontinuousOn
    contDiff_const (fun _ => contDiff_const) hc_cd
    (le_refl 0) hzero_smooth (fun _ => ⟨le_refl 0, hzero_smooth⟩)
    (fun j => ⟨by norm_num, hc_smooth j⟩)
    (fun _ _ => by simp [f₀, hzero_grad])
    (fun _ _ _ => by simp [f, hzero_grad])
    hc_bound (fun _ _ => by simp [g]) (le_refl 0)
    (fun x hx => ⟨0, hx, fun _ _ => by simp [g]⟩)
    (fun x _ ζ hζ => ⟨ζ, ⟨hζ.1, fun y hy => by
        have := hζ.2 y hy
        simp only [g, zero_add] at this
        exact this⟩, 0, by simp, by simp⟩)
    zero_le_one hzero_wc1 (fun _ => ⟨le_refl 0, hzero_wc0⟩)
    (fun j => ⟨le_refl 0, hc_wc j⟩)
    (fun _ => by simp [f])
    (fun _ => by simp [c, xbar, xSeq])
    (by norm_num) hxbar_mem hstop hopt
  dsimp only at hres
  have hD_le : Metric.diam X ≤ 2 := by
    apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
      _ ≤ 2 := by linarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hD_nn : 0 ≤ Metric.diam X := Metric.diam_nonneg
  have hconst_lt : Real.sqrt ((4 * (0 + 0) + Real.pi ^ 2 * Metric.diam X / 3) / 1000) < 1 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpisq : Real.pi ^ 2 < 16 := by nlinarith
    nlinarith
  set C₃ := (2 * 1 + 2 * 1000 * (∑ i : Fin 1, (0 : ℝ) * 0 + ∑ j : Fin 1, (0 : ℝ) * 2)) *
      (4 * (0 + 0) + Real.pi ^ 2 * Metric.diam X / 3)
  let M : ℕ := Nat.ceil (4 * (Real.pi ^ 2 / 6 + Real.sqrt C₃ + 1)) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hM_gt : 4 * (Real.pi ^ 2 / 6 + Real.sqrt C₃ + 1) < (M : ℝ) := by
    have h1 := Nat.le_ceil (4 * (Real.pi ^ 2 / 6 + Real.sqrt C₃ + 1))
    have h2 : (M : ℝ) = (Nat.ceil (4 * (Real.pi ^ 2 / 6 + Real.sqrt C₃ + 1)) : ℝ) + 1 := by
      dsimp only [M]; push_cast; rfl
    linarith
  let K : ℕ := M ^ 2
  have hK_ge1 : 1 ≤ K := one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le _))
  have hineq := hres K hK_ge1
  have hRK_pos : 1 ≤ R K := (hopt K hK_ge1).1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R K ≠ 0)
  have hfeas_ge : 3 / 4 ≤ feasVal f c (xbar (R K)) := by
    rw [hk]
    have hxs := (hxSeq_succ k).1
    have hsq : (xSeq (k + 1)) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (xSeq (k + 1))]
    simp only [feasVal, Fin.sum_univ_one, f, posPart, max_self, zero_pow two_ne_zero, add_zero, c,
      xbar, Real.sqrt_sq_eq_abs]
    have hneg : (xSeq (k + 1)) ^ 2 - 1 ≤ -(3 / 4 : ℝ) := by linarith
    exact le_trans (by linarith) (neg_le_abs _)
  have hsqrtK : Real.sqrt (K : ℝ) = (M : ℝ) := by
    have hKcast : (K : ℝ) = (M : ℝ) ^ 2 := by dsimp only [K]; push_cast; rfl
    rw [hKcast, Real.sqrt_sq hM_pos.le]
  have hK_ge_M : (M : ℝ) ≤ (K : ℝ) := by
    have hKcast : (K : ℝ) = (M : ℝ) ^ 2 := by dsimp only [K]; push_cast; rfl
    rw [hKcast]; nlinarith
  have ht1 : Real.pi ^ 2 / (6 * (K : ℝ)) ≤ (Real.pi ^ 2 / 6) / (M : ℝ) := by
    have heq : Real.pi ^ 2 / (6 * (K : ℝ)) = (Real.pi ^ 2 / 6) / (K : ℝ) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hM_pos hK_ge_M
  have ht2 : Real.sqrt C₃ / Real.sqrt (K : ℝ) = Real.sqrt C₃ / (M : ℝ) := by rw [hsqrtK]
  have hsum_lt : (Real.pi ^ 2 / 6 + Real.sqrt C₃) / (M : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ hM_pos]; linarith
  have hle_max : feasVal f c (xbar (R K)) ≤
      max (statVal f₀ f c X g 1000 (xbar (R K))) (feasVal f c (xbar (R K))) := le_max_right _ _
  have hadd : (Real.pi ^ 2 / 6) / (M : ℝ) + Real.sqrt C₃ / (M : ℝ) =
      (Real.pi ^ 2 / 6 + Real.sqrt C₃) / (M : ℝ) := by ring
  linarith

/- ===================== COROLLARIES 1, 2, 3 (CLAIMS 9, 10, 11) ===================== -/

/-- Definition 1: eps-stationary point of problem (1) (or (21) when c = affineC A b). -/
def IsEpsStationary {d m n : ℕ}
    (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (ε : ℝ) (xbar : Euc d) : Prop :=
  ∃ (ξ : Euc d) (lam : Fin m → ℝ) (y : Fin n → ℝ),
    ξ ∈ subdiff X g xbar ∧
    (∀ i, 0 ≤ lam i) ∧
    (∀ i, f i xbar < 0 → lam i = 0) ∧
    ‖gradient f₀ xbar +
      (∑ i : Fin m, (lam i) • gradient (f i) xbar) +
      (∑ j : Fin n, (y j) • gradient (c j) xbar) + ξ‖ ≤ ε ∧
    feasVal f c xbar ≤ ε ∧
    (∑ i : Fin m, |lam i * f i xbar|) ≤ ε

/-- Definition 1: weak eps-stationary point (equations (3a) and (3b) without complementarity (3c)). -/
def IsWeakEpsStationary {d m n : ℕ}
    (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (ε : ℝ) (xbar : Euc d) : Prop :=
  ∃ (ξ : Euc d) (lam : Fin m → ℝ) (y : Fin n → ℝ),
    ξ ∈ subdiff X g xbar ∧
    (∀ i, 0 ≤ lam i) ∧
    (∀ i, f i xbar < 0 → lam i = 0) ∧
    ‖gradient f₀ xbar +
      (∑ i : Fin m, (lam i) • gradient (f i) xbar) +
      (∑ j : Fin n, (y j) • gradient (c j) xbar) + ξ‖ ≤ ε ∧
    feasVal f c xbar ≤ ε

/-- Theorem 1 (eq. 16): proximal gradient step upper bound for AdapAPG (Algorithm 3). -/
noncomputable def adapAPGStepBound
    (L_phi mu_phi epsHat L_min mu_0 theta_sc gamma_inc gamma_sc p_ini : ℝ) : ℝ :=
  ((Nat.ceil (Real.log ((1 + L_phi / L_min) * (p_ini / epsHat)) / Real.log (1 / theta_sc)) : ℝ) +
   (Nat.ceil (Real.log (mu_0 / mu_phi) / Real.log gamma_sc) : ℝ)) *
  Real.sqrt (L_phi * gamma_inc * gamma_sc / mu_phi) *
  Real.log (8 * (L_phi * gamma_inc * gamma_sc / (mu_phi * theta_sc)) ^ 2 *
    (1 + L_phi / L_min) ^ 2)

/-- Corollary 1: Complexity result under convex constraints (assumptions of Theorem 2 + Theorem 1). -/
def claim_9 : Prop :=
  ∀ (d m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (X : Set (Euc d)) (g f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Euc n)
    (L_f0 : ℝ) (L_f : Fin m → ℝ) (B_f0 G M ρ₀ : ℝ) (B_f : Fin m → ℝ)
    (x_feas : Euc d) (γ β : ℝ) (xbar : ℕ → Euc d) (R : ℕ → ℕ)
    (θ_sc γ_inc γ_sc L_min μ₀ M_ini : ℝ) (p_ini T : ℕ → ℝ),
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
    let L_phi : ℕ → ℝ := fun k =>
      L_f0 + γ + (β * Real.sqrt ((k : ℝ) + 1)) * (lmax + ∑ i : Fin m, B_f i * (B_f i + L_f i))
    let mu_phi : ℝ := γ - ρ₀
    let epsHat : ℕ → ℝ := fun k => 1 / ((β * Real.sqrt ((k : ℝ) + 1)) * ((k : ℝ) + 1))
    0 < θ_sc → θ_sc < 1 → 1 < γ_inc → 1 < γ_sc →
    mu_phi ≤ μ₀ → μ₀ ≤ L_min → 0 < M_ini →
    (∀ k, 0 < p_ini k ∧ p_ini k ≤ max 1 (max M_ini (γ_inc * L_phi k) * D)) →
    (∀ k, 0 ≤ T k ∧
      T k ≤ adapAPGStepBound (L_phi k) mu_phi (epsHat k) L_min μ₀ θ_sc γ_inc γ_sc (p_ini k)) →
    let B_term := Real.sqrt (2 * γ * C₁) +
      4 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) / β +
      8 * (D + M_y ^ 2 + M_lam ^ 2) / β
    let K_eps : ℝ → ℕ := fun ε =>
      Nat.ceil (max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2))
    (∀ ε : ℝ, 0 < ε →
      IsEpsStationary X g f₀ f (affineC A b) ε (xbar (R (K_eps ε)))) ∧
    (∃ C_K : ℝ, 0 < C_K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (K_eps ε : ℝ) ≤ C_K / ε ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∑ k ∈ Finset.range (K_eps ε), T k) ≤
        C * (1 / ε ^ ((5 : ℝ) / 2)) * (1 + |Real.log (1 / ε)|) ^ p)

/-- Corollary 2: Complexity result under non-convex constraints with non-singularity (Theorem 3 + Theorem 1). -/
def claim_10 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (L_f0 : ℝ) (L_f : Fin m → ℝ) (L_c : Fin n → ℝ)
    (B_f0 G M : ℝ) (B_f : Fin m → ℝ) (B_c : Fin n → ℝ)
    (ρ₀ : ℝ) (ρ : Fin m → ℝ) (σ : Fin n → ℝ) (ν β : ℝ)
    (xbar : ℕ → Euc d) (R : ℕ → ℕ)
    (θ_sc γ_inc γ_sc M_ini c_μ : ℝ) (μ₀ L_min p_ini T : ℕ → ℝ),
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
    0 < ν →
    (∀ x ∈ X, ν * feasVal f c x ≤
      Metric.infDist
        ((∑ j : Fin n, (c j x) • gradient (c j) x) +
         (∑ i : Fin m, (posPart (f i x)) • gradient (f i) x))
        (Neg.neg '' normalCone X x)) →
    0 < β →
    let ρ_c := (∑ i : Fin m, ρ i * B_f i) + (∑ j : Fin n, σ j * B_c j)
    let β_k : ℕ → ℝ := fun k => β * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)
    let Γ_k : ℕ → ℝ := fun k => ρ₀ + β_k k * ρ_c
    let γ_k : ℕ → ℝ := fun k => 2 * Γ_k k
    let epsHat_k : ℕ → ℝ := fun k => 1 / (β * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3))
    (∀ k, xbar k ∈ X) →
    (∀ k, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c (γ_k k) (β_k k) (xbar k)) (xbar (k + 1)) + ξ‖ ≤ epsHat_k k) →
    (∀ K : ℕ, 1 ≤ K →
      1 ≤ R K ∧ R K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g (β * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))
          (max (feasVal f c (xbar (R K)))
               (compVal f (β * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))) ≤
        max (statVal f₀ f c X g (β * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l))
          (max (feasVal f c (xbar l))
               (compVal f (β * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l)))) →
    let D := Metric.diam X
    let K' : ℕ := Nat.ceil
      (max ((32 * ρ₀ / (3 * ν ^ 2 * β)) ^ ((3 : ℝ) / 4)) (32 * ρ_c / (3 * ν ^ 2))) - 1
    let C₂ :=
      4 * (2 * B_f0 + 2 * G +
        (β / 2) * (∑ j : Fin n, (c j (xbar 0)) ^ 2) +
        (β / 2) * (∑ i : Fin m, (posPart (f i (xbar 0))) ^ 2) +
        (8 / (3 * ν ^ 2 * β)) * (1 / β + B_f0 + M) ^ 2 +
        4 * D / β) +
      ∑ k ∈ Finset.range K',
        8 * (γ_k k) ^ 2 * D ^ 2 / (3 * ν ^ 2 * β * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3))
    let L_phi : ℕ → ℝ := fun k =>
      L_f0 + γ_k k + β_k k *
        ((∑ i : Fin m, B_f i * (B_f i + L_f i)) + (∑ j : Fin n, B_c j * (B_c j + L_c j)))
    0 < θ_sc → θ_sc < 1 → 1 < γ_inc → 1 < γ_sc → 0 < M_ini → 1 ≤ c_μ →
    (∀ k, 0 < Γ_k k ∧ Γ_k k ≤ μ₀ k ∧ μ₀ k ≤ c_μ * Γ_k k ∧ μ₀ k ≤ L_min k) →
    (∀ k, 0 < p_ini k ∧ p_ini k ≤ max 1 (max M_ini (γ_inc * L_phi k) * D)) →
    (∀ k, 0 ≤ T k ∧
      T k ≤ adapAPGStepBound (L_phi k) (Γ_k k) (epsHat_k k) (L_min k) (μ₀ k) θ_sc γ_inc γ_sc (p_ini k)) →
    let K₃ : ℝ → ℝ := fun ε =>
      (3 / ε) * (4 / β + 4 / (ν * β ^ 2) + 9 / (2 * ν ^ 2 * β ^ 3) +
        6 * C₂ * (ρ₀ / β + ρ_c) / ν ^ 2)
    let K₄ : ℝ → ℝ := fun ε =>
      (18 * ρ₀ * C₂ / ε ^ 2) * (1 + 1 / (ν * β)) ^ 2
    let K₅ : ℝ → ℝ := fun ε =>
      (27 / ε ^ 3) * ((1 + 1 / (ν * β)) * Real.sqrt (2 * β * ρ_c * C₂) +
        (3 * B_f0 + 3 * M) / (2 * ν * β) + 9 * (B_f0 + M) ^ 2 / (2 * ν ^ 2 * β)) ^ 3
    let K_eps : ℝ → ℕ := fun ε =>
      Nat.ceil (max (K₃ ε) (max (K₄ ε) (K₅ ε)))
    (∀ ε : ℝ, 0 < ε →
      IsEpsStationary X g f₀ f c ε (xbar (R (K_eps ε)))) ∧
    (∃ C_K : ℝ, 0 < C_K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (K_eps ε : ℝ) ≤ C_K / ε ^ 3) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∑ k ∈ Finset.range (K_eps ε), T k) ≤
        C * (1 / ε ^ 3) * (1 + |Real.log (1 / ε)|) ^ p)

/-- Corollary 3: Complexity result under non-convex constraints with initial feasibility (Theorem 4 + Theorem 1). -/
def claim_11 : Prop :=
  ∀ (d m n : ℕ) (X : Set (Euc d)) (g f₀ : Euc d → ℝ)
    (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (L_f0 : ℝ) (L_f : Fin m → ℝ) (L_c : Fin n → ℝ)
    (B_f0 G M : ℝ) (B_f : Fin m → ℝ) (B_c : Fin n → ℝ)
    (ρ₀ : ℝ) (ρ : Fin m → ℝ) (σ : Fin n → ℝ) (x₀ : Euc d)
    (xbar : ℝ → ℕ → Euc d) (R : ℝ → ℕ → ℕ)
    (θ_sc γ_inc γ_sc M_ini c_μ : ℝ) (μ₀ L_min : ℝ → ℝ) (p_ini T : ℝ → ℕ → ℝ),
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
    x₀ ∈ X →
    (∀ i, f i x₀ ≤ 0) →
    (∀ j, c j x₀ = 0) →
    let D := Metric.diam X
    let ρ_c := (∑ i : Fin m, ρ i * B_f i) + (∑ j : Fin n, σ j * B_c j)
    let β_eps : ℝ → ℝ := fun ε => (36 * (B_f0 + G) + 3 * Real.pi ^ 2 * D) / ε ^ 2
    let γ_eps : ℝ → ℝ := fun ε => 2 * (ρ₀ + β_eps ε * ρ_c)
    let mu_phi : ℝ → ℝ := fun ε => ρ₀ + β_eps ε * ρ_c
    let L_phi : ℝ → ℝ := fun ε =>
      L_f0 + γ_eps ε + β_eps ε *
        ((∑ i : Fin m, B_f i * (B_f i + L_f i)) + (∑ j : Fin n, B_c j * (B_c j + L_c j)))
    let C₃_eps : ℝ → ℝ := fun ε =>
      (2 * ρ₀ + 2 * β_eps ε * ρ_c) * (4 * (B_f0 + G) + Real.pi ^ 2 * D / 3)
    let K_eps : ℝ → ℕ := fun ε =>
      Nat.ceil (max (9 * C₃_eps ε / ε ^ 2) (Real.pi ^ 2 / (2 * ε)))
    0 < 36 * (B_f0 + G) + 3 * Real.pi ^ 2 * D →
    (∀ ε : ℝ, 0 < ε → xbar ε 0 = x₀) →
    (∀ ε : ℝ, 0 < ε → ∀ k, xbar ε k ∈ X) →
    (∀ ε : ℝ, 0 < ε → ∀ k, ∃ ξ ∈ subdiff X g (xbar ε (k + 1)),
      ‖gradient (phiSub f₀ f c (γ_eps ε) (β_eps ε) (xbar ε k)) (xbar ε (k + 1)) + ξ‖ ≤
        1 / ((k : ℝ) + 1) ^ 2) →
    (∀ ε : ℝ, 0 < ε → ∀ K : ℕ, 1 ≤ K →
      1 ≤ R ε K ∧ R ε K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g (β_eps ε) (xbar ε (R ε K))) (feasVal f c (xbar ε (R ε K))) ≤
        max (statVal f₀ f c X g (β_eps ε) (xbar ε l)) (feasVal f c (xbar ε l))) →
    0 < θ_sc → θ_sc < 1 → 1 < γ_inc → 1 < γ_sc → 0 < M_ini → 1 ≤ c_μ →
    (∀ ε : ℝ, 0 < ε → 0 < mu_phi ε ∧ mu_phi ε ≤ μ₀ ε ∧ μ₀ ε ≤ c_μ * mu_phi ε ∧ μ₀ ε ≤ L_min ε) →
    (∀ ε : ℝ, 0 < ε → ∀ k, 0 < p_ini ε k ∧ p_ini ε k ≤ max 1 (max M_ini (γ_inc * L_phi ε) * D)) →
    (∀ ε : ℝ, 0 < ε → ∀ k, 0 ≤ T ε k ∧
      T ε k ≤ adapAPGStepBound (L_phi ε) (mu_phi ε) (1 / ((k : ℝ) + 1) ^ 2)
        (L_min ε) (μ₀ ε) θ_sc γ_inc γ_sc (p_ini ε k)) →
    (∀ ε : ℝ, 0 < ε →
      IsWeakEpsStationary X g f₀ f c ε (xbar ε (R ε (K_eps ε)))) ∧
    (∃ C_K : ℝ, 0 < C_K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (K_eps ε : ℝ) ≤ C_K / ε ^ 4) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∑ k ∈ Finset.range (K_eps ε), T ε k) ≤
        C * (1 / ε ^ 4) * (1 + |Real.log (1 / ε)|) ^ p)

private lemma isClosed_subdiff {d : ℕ} (X : Set (Euc d)) (g : Euc d → ℝ) (x : Euc d) (hx : x ∈ X) :
    IsClosed (subdiff X g x) := by
  have hEq : subdiff X g x = ⋂ y ∈ X, { ζ : Euc d | g x + inner ℝ ζ (y - x) ≤ g y } := by
    ext ζ
    simp [subdiff, hx]
  rw [hEq]
  refine isClosed_biInter fun y _ => ?_
  exact isClosed_le (continuous_const.add (continuous_id.inner continuous_const)) continuous_const

private lemma exists_subdiff_norm_le_of_statVal_le {d m n : ℕ}
    (f₀ : Euc d → ℝ) (f : Fin m → Euc d → ℝ) (c : Fin n → Euc d → ℝ)
    (X : Set (Euc d)) (g : Euc d → ℝ) (β ε : ℝ) (x : Euc d)
    (hx : x ∈ X) (hne : (subdiff X g x).Nonempty)
    (hstat : statVal f₀ f c X g β x ≤ ε) :
    ∃ ξ ∈ subdiff X g x,
      ‖gradient f₀ x +
        (∑ i : Fin m, (β * posPart (f i x)) • gradient (f i) x) +
        (∑ j : Fin n, (β * c j x) • gradient (c j) x) + ξ‖ ≤ ε := by
  let v : Euc d :=
    gradient f₀ x +
      (∑ i : Fin m, (β * posPart (f i x)) • gradient (f i) x) +
      (∑ j : Fin n, (β * c j x) • gradient (c j) x)
  have hS_closed : IsClosed (Neg.neg '' subdiff X g x) := by
    have hpre : (Neg.neg '' subdiff X g x) = (fun z : Euc d => -z) ⁻¹' subdiff X g x := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨-z, hz, neg_neg z⟩
    rw [hpre]
    exact (isClosed_subdiff X g x hx).preimage continuous_neg
  have hS_ne : (Neg.neg '' subdiff X g x).Nonempty := hne.image _
  obtain ⟨w, hw, hdist⟩ := hS_closed.exists_infDist_eq_dist hS_ne v
  rcases hw with ⟨ξ, hξ, rfl⟩
  refine ⟨ξ, hξ, ?_⟩
  have hnorm : ‖v + ξ‖ = dist v (-ξ) := by
    rw [dist_eq_norm, sub_neg_eq_add]
  rw [hnorm, ← hdist]
  exact hstat

private lemma adapAPGStepBound_nonneg
    {L_phi mu_phi epsHat L_min mu_0 theta_sc gamma_inc gamma_sc p_ini : ℝ}
    (hmu_pos : 0 < mu_phi) (hmu_le : mu_phi ≤ L_phi) (hLmin_pos : 0 < L_min)
    (hth_pos : 0 < theta_sc) (hth_lt : theta_sc < 1)
    (hginc : 1 < gamma_inc) (hgsc : 1 < gamma_sc) :
    0 ≤ adapAPGStepBound L_phi mu_phi epsHat L_min mu_0 theta_sc gamma_inc gamma_sc p_ini := by
  unfold adapAPGStepBound
  have h1 : 0 ≤ (Nat.ceil (Real.log ((1 + L_phi / L_min) * (p_ini / epsHat)) / Real.log (1 / theta_sc)) : ℝ) +
      (Nat.ceil (Real.log (mu_0 / mu_phi) / Real.log gamma_sc) : ℝ) := by positivity
  have h2 : 0 ≤ Real.sqrt (L_phi * gamma_inc * gamma_sc / mu_phi) := Real.sqrt_nonneg _
  have hratio : 1 ≤ L_phi * gamma_inc * gamma_sc / (mu_phi * theta_sc) := by
    rw [le_div_iff₀ (mul_pos hmu_pos hth_pos)]
    have hprod : 1 ≤ gamma_inc * gamma_sc := by nlinarith
    have hL : mu_phi * theta_sc ≤ L_phi := by nlinarith
    nlinarith
  have hLphi_pos : 0 < L_phi := lt_of_lt_of_le hmu_pos hmu_le
  have h1L : 1 ≤ 1 + L_phi / L_min := by
    have : 0 ≤ L_phi / L_min := div_nonneg hLphi_pos.le hLmin_pos.le
    linarith
  have harg : 1 ≤ 8 * (L_phi * gamma_inc * gamma_sc / (mu_phi * theta_sc)) ^ 2 *
      (1 + L_phi / L_min) ^ 2 := by
    have hsq1 : 1 ≤ (L_phi * gamma_inc * gamma_sc / (mu_phi * theta_sc)) ^ 2 := by nlinarith
    have hsq2 : 1 ≤ (1 + L_phi / L_min) ^ 2 := by nlinarith
    nlinarith
  have h3 : 0 ≤ Real.log (8 * (L_phi * gamma_inc * gamma_sc / (mu_phi * theta_sc)) ^ 2 *
      (1 + L_phi / L_min) ^ 2) := Real.log_nonneg harg
  exact mul_nonneg (mul_nonneg h1 h2) h3

private lemma c9_K_le {β B_term ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Nat.ceil (max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2)) : ℝ) ≤
      max 1 (6 / β + 4 * B_term ^ 2 + 1) / ε ^ 2 := by
  have h1 : 6 / (β * ε) ≤ (6 / β) / ε ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hβ hε) (sq_pos_of_pos hε)]
    have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
    have hmul : (6 / β) * (β * ε) = 6 * ε := by field_simp
    nlinarith only [hsq, hmul]
  have h2 : (4 / ε ^ 2) * B_term ^ 2 = (4 * B_term ^ 2) / ε ^ 2 := by ring
  have h6β_nn : 0 ≤ 6 / β := by positivity
  have h4B_nn : 0 ≤ 4 * B_term ^ 2 := by positivity
  have hmax_le : max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2) ≤ (6 / β + 4 * B_term ^ 2) / ε ^ 2 := by
    apply max_le
    · calc 6 / (β * ε) ≤ (6 / β) / ε ^ 2 := h1
        _ ≤ (6 / β + 4 * B_term ^ 2) / ε ^ 2 :=
          div_le_div_of_nonneg_right (by linarith only [h4B_nn]) (sq_nonneg ε)
    · rw [h2]
      exact div_le_div_of_nonneg_right (by linarith only [h6β_nn]) (sq_nonneg ε)
  have hnn : 0 ≤ max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2) :=
    le_trans (by positivity : 0 ≤ 6 / (β * ε)) (le_max_left _ _)
  have hceil_lt := Nat.ceil_lt_add_one hnn
  have h1_le : (1 : ℝ) ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith only [hε, hε1]
  calc (Nat.ceil (max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2)) : ℝ)
      ≤ max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2) + 1 := hceil_lt.le
    _ ≤ (6 / β + 4 * B_term ^ 2) / ε ^ 2 + 1 / ε ^ 2 := by linarith only [hmax_le, h1_le]
    _ = (6 / β + 4 * B_term ^ 2 + 1) / ε ^ 2 := by ring
    _ ≤ max 1 (6 / β + 4 * B_term ^ 2 + 1) / ε ^ 2 :=
      div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg ε)

private lemma c9_K_bound {β B_term : ℝ} (hβ : 0 < β) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (Nat.ceil (max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2)) : ℝ) ≤ C_K / ε ^ 2 :=
  ⟨max 1 (6 / β + 4 * B_term ^ 2 + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
   fun _ hε hε1 => c9_K_le hβ hε hε1⟩

private lemma c9_complexity_bound
    {L_f0 γ ρ₀ β S_const D B_term θ_sc γ_inc γ_sc L_min μ₀ M_ini : ℝ}
    {p_ini T : ℕ → ℝ}
    (hLf0_nn : 0 ≤ L_f0) (hρ₀_nn : 0 ≤ ρ₀) (hγ_gt : ρ₀ < γ) (hβ_pos : 0 < β)
    (hS_pos : 0 < S_const) (hD_nn : 0 ≤ D)
    (hθ_pos : 0 < θ_sc) (hθ_lt : θ_sc < 1) (hγinc : 1 < γ_inc) (hγsc : 1 < γ_sc)
    (hμ₀_ge : γ - ρ₀ ≤ μ₀) (hLmin_ge : μ₀ ≤ L_min) (hMini_pos : 0 < M_ini)
    (hp_ini : ∀ k, 0 < p_ini k ∧
      p_ini k ≤ max 1 (max M_ini (γ_inc * (L_f0 + γ + (β * Real.sqrt ((k : ℝ) + 1)) * S_const)) * D))
    (hT : ∀ k, 0 ≤ T k ∧
      T k ≤ adapAPGStepBound (L_f0 + γ + (β * Real.sqrt ((k : ℝ) + 1)) * S_const)
        (γ - ρ₀) (1 / ((β * Real.sqrt ((k : ℝ) + 1)) * ((k : ℝ) + 1)))
        L_min μ₀ θ_sc γ_inc γ_sc (p_ini k)) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∑ k ∈ Finset.range (Nat.ceil (max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2))), T k) ≤
        C * (1 / ε ^ ((5 : ℝ) / 2)) * (1 + |Real.log (1 / ε)|) ^ p := by
  let L_phi : ℕ → ℝ := fun k => L_f0 + γ + (β * Real.sqrt ((k : ℝ) + 1)) * S_const
  let mu_phi : ℝ := γ - ρ₀
  let epsHat : ℕ → ℝ := fun k => 1 / ((β * Real.sqrt ((k : ℝ) + 1)) * ((k : ℝ) + 1))
  let K_eps : ℝ → ℕ := fun ε => Nat.ceil (max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2))
  have hγ_pos : 0 < γ := lt_of_le_of_lt hρ₀_nn hγ_gt
  have hmu_pos : 0 < mu_phi := sub_pos.mpr hγ_gt
  have hLmin_pos : 0 < L_min := lt_of_lt_of_le hmu_pos (le_trans hμ₀_ge hLmin_ge)
  set A_L : ℝ := L_f0 + γ + β * S_const
  have hAL_pos : 0 < A_L := by positivity
  set A_p : ℝ := 1 + M_ini * D + γ_inc * A_L * D
  have hAp_ge1 : 1 ≤ A_p := by
    have hnn : 0 ≤ M_ini * D + γ_inc * A_L * D := by positivity
    dsimp only [A_p]; linarith only [hnn]
  set A_1 : ℝ := max 1 ((1 + A_L / L_min) * A_p * β)
  have hA1_ge1 : 1 ≤ A_1 := le_max_left _ _
  set A_2 : ℝ := max 1 (8 * (A_L * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * (1 + A_L / L_min) ^ 2)
  have hA2_ge1 : 1 ≤ A_2 := le_max_left _ _
  have hlogθ_pos : 0 < Real.log (1 / θ_sc) := Real.log_pos ((one_lt_div hθ_pos).mpr hθ_lt)
  set C_1 : ℝ := (Real.log A_1 + 3) / Real.log (1 / θ_sc) + 1 +
    (Nat.ceil (Real.log (μ₀ / mu_phi) / Real.log γ_sc) : ℝ) + 1
  have hC1_pos : 0 < C_1 := by
    have hlogA1_nn : 0 ≤ Real.log A_1 := Real.log_nonneg hA1_ge1
    positivity
  set C_2 : ℝ := Real.sqrt (A_L * γ_inc * γ_sc / mu_phi)
  have hC2_pos : 0 < C_2 := Real.sqrt_pos.mpr (by positivity)
  set C_3 : ℝ := Real.log A_2 + 2
  have hC3_pos : 0 < C_3 := by
    have hlogA2_nn : 0 ≤ Real.log A_2 := Real.log_nonneg hA2_ge1
    linarith only [hlogA2_nn]
  set C_K : ℝ := max 1 (6 / β + 4 * B_term ^ 2 + 1)
  have hCK_ge1 : 1 ≤ C_K := le_max_left _ _
  have hCK_pos : 0 < C_K := lt_of_lt_of_le zero_lt_one hCK_ge1
  set C_log : ℝ := 1 + Real.log C_K + 2
  have hClog_pos : 0 < C_log := by
    have hlogCK_nn : 0 ≤ Real.log C_K := Real.log_nonneg hCK_ge1
    linarith only [hlogCK_nn]
  have hTk_bound : ∀ k : ℕ,
      T k ≤ (C_1 * C_2 * C_3) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 + Real.log ((k : ℝ) + 1)) ^ 2 := by
    intro k
    set t : ℝ := (k : ℝ) + 1
    have ht_ge1 : 1 ≤ t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hsqrt_ge1 : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht_ge1
    have hsqrt_pos : 0 < Real.sqrt t := lt_of_lt_of_le zero_lt_one hsqrt_ge1
    have hLphi_le : L_phi k ≤ A_L * Real.sqrt t := by
      have hfg : L_f0 + γ ≤ (L_f0 + γ) * Real.sqrt t :=
        le_mul_of_one_le_right (add_nonneg hLf0_nn hγ_pos.le) hsqrt_ge1
      have heq : A_L * Real.sqrt t = (L_f0 + γ) * Real.sqrt t + (β * Real.sqrt t) * S_const := by
        dsimp only [A_L]; ring
      rw [heq]
      dsimp only [L_phi]
      linarith only [hfg]
    have hLphi_ge : mu_phi ≤ L_phi k := by
      have h1 : 0 ≤ (β * Real.sqrt t) * S_const := by positivity
      dsimp only [L_phi, mu_phi]
      linarith only [hLf0_nn, hρ₀_nn, h1]
    have hLphi_pos : 0 < L_phi k := lt_of_lt_of_le hmu_pos hLphi_ge
    have hp_le : p_ini k ≤ A_p * Real.sqrt t := by
      have h1 := (hp_ini k).2
      have h2 : max M_ini (γ_inc * L_phi k) * D ≤ (M_ini * D + γ_inc * A_L * D) * Real.sqrt t := by
        have hm1 : M_ini ≤ M_ini * Real.sqrt t := le_mul_of_one_le_right hMini_pos.le hsqrt_ge1
        have hm2 : γ_inc * L_phi k ≤ γ_inc * A_L * Real.sqrt t := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLphi_le (by linarith only [hγinc])
        have hγAL_nn : 0 ≤ γ_inc * A_L := mul_nonneg (by linarith only [hγinc]) hAL_pos.le
        have hmax : max M_ini (γ_inc * L_phi k) ≤ (M_ini + γ_inc * A_L) * Real.sqrt t := by
          apply max_le
          · exact le_trans hm1 (mul_le_mul_of_nonneg_right (by linarith only [hγAL_nn]) hsqrt_pos.le)
          · exact le_trans hm2 (mul_le_mul_of_nonneg_right (by linarith only [hMini_pos]) hsqrt_pos.le)
        calc max M_ini (γ_inc * L_phi k) * D
            ≤ (M_ini + γ_inc * A_L) * Real.sqrt t * D := mul_le_mul_of_nonneg_right hmax hD_nn
          _ = (M_ini * D + γ_inc * A_L * D) * Real.sqrt t := by ring
      have hmax2 : max 1 (max M_ini (γ_inc * L_phi k) * D) ≤ A_p * Real.sqrt t := by
        apply max_le
        · exact one_le_mul_of_one_le_of_one_le hAp_ge1 hsqrt_ge1
        · exact le_trans h2 (mul_le_mul_of_nonneg_right (by dsimp only [A_p]; linarith only) hsqrt_pos.le)
      exact le_trans h1 hmax2
    have h1L_le : 1 + L_phi k / L_min ≤ (1 + A_L / L_min) * Real.sqrt t := by
      have hdiv : L_phi k / L_min ≤ (A_L / L_min) * Real.sqrt t := by
        rw [show (A_L / L_min) * Real.sqrt t = (A_L * Real.sqrt t) / L_min by ring]
        exact div_le_div_of_nonneg_right hLphi_le hLmin_pos.le
      rw [add_mul, one_mul]
      linarith only [hsqrt_ge1, hdiv]
    have hprod_le : (1 + L_phi k / L_min) * (p_ini k / epsHat k) ≤ A_1 * t ^ 3 := by
      have hp_pos : 0 < p_ini k := (hp_ini k).1
      have heps : p_ini k / epsHat k = p_ini k * (β * Real.sqrt t * t) := by
        dsimp only [epsHat]
        change p_ini k / (1 / ((β * Real.sqrt t) * t)) = p_ini k * (β * Real.sqrt t * t)
        rw [one_div, div_inv_eq_mul]
      rw [heps]
      have hmul1 : (1 + L_phi k / L_min) * (p_ini k * (β * Real.sqrt t * t)) ≤
          ((1 + A_L / L_min) * Real.sqrt t) * ((A_p * Real.sqrt t) * (β * Real.sqrt t * t)) := by
        refine mul_le_mul h1L_le ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hp_le (by positivity)
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      have hcube : Real.sqrt t * (Real.sqrt t * (Real.sqrt t * t)) ≤ t ^ 3 := by
        have hr : Real.sqrt t ≤ t := by
          have : Real.sqrt t * Real.sqrt t ≤ t * t := by nlinarith only [hsq, ht_ge1]
          nlinarith only [this, hsqrt_pos, ht_pos]
        calc Real.sqrt t * (Real.sqrt t * (Real.sqrt t * t))
            = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t * t) := by ring
          _ = t * (Real.sqrt t * t) := by rw [hsq]
          _ ≤ t * (t * t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr ht_pos.le) ht_pos.le
          _ = t ^ 3 := by ring
      have hA1 : (1 + A_L / L_min) * A_p * β ≤ A_1 := le_max_right _ _
      calc (1 + L_phi k / L_min) * (p_ini k * (β * Real.sqrt t * t))
          ≤ ((1 + A_L / L_min) * Real.sqrt t) * ((A_p * Real.sqrt t) * (β * Real.sqrt t * t)) := hmul1
        _ = ((1 + A_L / L_min) * A_p * β) * (Real.sqrt t * (Real.sqrt t * (Real.sqrt t * t))) := by ring
        _ ≤ ((1 + A_L / L_min) * A_p * β) * t ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
        _ ≤ A_1 * t ^ 3 := mul_le_mul_of_nonneg_right hA1 (by positivity)
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_ge1
    have hfac1 : (Nat.ceil (Real.log ((1 + L_phi k / L_min) * (p_ini k / epsHat k)) /
        Real.log (1 / θ_sc)) : ℝ) +
        (Nat.ceil (Real.log (μ₀ / mu_phi) / Real.log γ_sc) : ℝ) ≤ C_1 * (1 + Real.log t) := by
      have harg_pos : 0 < (1 + L_phi k / L_min) * (p_ini k / epsHat k) := by
        have hp_pos := (hp_ini k).1
        have heps_pos : 0 < epsHat k := by dsimp only [epsHat]; positivity
        positivity
      have hlog1 : Real.log ((1 + L_phi k / L_min) * (p_ini k / epsHat k)) ≤
          Real.log A_1 + 3 * Real.log t := by
        calc Real.log ((1 + L_phi k / L_min) * (p_ini k / epsHat k))
            ≤ Real.log (A_1 * t ^ 3) := Real.log_le_log harg_pos hprod_le
          _ = Real.log A_1 + Real.log (t ^ 3) := Real.log_mul (by linarith only [hA1_ge1]) (by positivity)
          _ = Real.log A_1 + 3 * Real.log t := by rw [Real.log_pow]; norm_num
      have hlogA1_nn : 0 ≤ Real.log A_1 := Real.log_nonneg hA1_ge1
      have hquot_le : Real.log ((1 + L_phi k / L_min) * (p_ini k / epsHat k)) / Real.log (1 / θ_sc) ≤
          ((Real.log A_1 + 3) / Real.log (1 / θ_sc)) * (1 + Real.log t) := by
        rw [show ((Real.log A_1 + 3) / Real.log (1 / θ_sc)) * (1 + Real.log t) =
            ((Real.log A_1 + 3) * (1 + Real.log t)) / Real.log (1 / θ_sc) by ring]
        refine div_le_div_of_nonneg_right ?_ hlogθ_pos.le
        nlinarith only [hlog1, hlogA1_nn, hlogt_nn]
      have hceil_le : (Nat.ceil (Real.log ((1 + L_phi k / L_min) * (p_ini k / epsHat k)) /
          Real.log (1 / θ_sc)) : ℝ) ≤
          ((Real.log A_1 + 3) / Real.log (1 / θ_sc)) * (1 + Real.log t) + 1 := by
        by_cases hpos : 0 ≤ Real.log ((1 + L_phi k / L_min) * (p_ini k / epsHat k)) / Real.log (1 / θ_sc)
        · exact le_trans (Nat.ceil_lt_add_one hpos).le (by linarith only [hquot_le])
        · push_neg at hpos
          have hz : Nat.ceil (Real.log ((1 + L_phi k / L_min) * (p_ini k / epsHat k)) /
              Real.log (1 / θ_sc)) = 0 := Nat.ceil_eq_zero.mpr hpos.le
          rw [hz, Nat.cast_zero]
          have hnn : 0 ≤ ((Real.log A_1 + 3) / Real.log (1 / θ_sc)) * (1 + Real.log t) := by positivity
          linarith only [hnn]
      have hceil2_nn : (0 : ℝ) ≤ (Nat.ceil (Real.log (μ₀ / mu_phi) / Real.log γ_sc) : ℝ) := by positivity
      dsimp only [C_1]
      nlinarith only [hceil_le, hceil2_nn, hlogt_nn]
    have hfac2 : Real.sqrt (L_phi k * γ_inc * γ_sc / mu_phi) ≤ C_2 * t ^ ((1 : ℝ) / 4) := by
      have hrt_eq : Real.sqrt (Real.sqrt t) = t ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]
        norm_num
      rw [← hrt_eq, ← Real.sqrt_mul (by positivity : 0 ≤ A_L * γ_inc * γ_sc / mu_phi)]
      apply Real.sqrt_le_sqrt
      rw [show A_L * γ_inc * γ_sc / mu_phi * Real.sqrt t =
          (A_L * Real.sqrt t) * γ_inc * γ_sc / mu_phi by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLphi_le (by linarith only [hγinc]))
          (by linarith only [hγsc]))
        hmu_pos.le
    have hfac3 : Real.log (8 * (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 *
        (1 + L_phi k / L_min) ^ 2) ≤ C_3 * (1 + Real.log t) := by
      have harg_pos : 0 < 8 * (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 *
          (1 + L_phi k / L_min) ^ 2 := by positivity
      have harg_le : 8 * (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 *
          (1 + L_phi k / L_min) ^ 2 ≤ A_2 * t ^ 2 := by
        have hs1 : (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 ≤
            (A_L * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * t := by
          have hlin : L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc) ≤
              (A_L * γ_inc * γ_sc / (mu_phi * θ_sc)) * Real.sqrt t := by
            rw [show (A_L * γ_inc * γ_sc / (mu_phi * θ_sc)) * Real.sqrt t =
                (A_L * Real.sqrt t) * γ_inc * γ_sc / (mu_phi * θ_sc) by ring]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLphi_le (by linarith only [hγinc]))
                (by linarith only [hγsc]))
              (mul_pos hmu_pos hθ_pos).le
          have hnn1 : 0 ≤ L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc) := by positivity
          have hsq := sq_le_sq' (by linarith only [hnn1, hlin]) hlin
          rw [mul_pow, Real.sq_sqrt ht_pos.le] at hsq
          exact hsq
        have hs2 : (1 + L_phi k / L_min) ^ 2 ≤ (1 + A_L / L_min) ^ 2 * t := by
          have hnn2 : 0 ≤ 1 + L_phi k / L_min := by positivity
          have hsq := sq_le_sq' (by linarith only [hnn2, h1L_le]) h1L_le
          rw [mul_pow, Real.sq_sqrt ht_pos.le] at hsq
          exact hsq
        have hA2 : 8 * (A_L * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * (1 + A_L / L_min) ^ 2 ≤ A_2 :=
          le_max_right _ _
        have hmul := mul_le_mul hs1 hs2 (by positivity) (by positivity)
        calc 8 * (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * (1 + L_phi k / L_min) ^ 2
            = 8 * ((L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * (1 + L_phi k / L_min) ^ 2) := by ring
          _ ≤ 8 * (((A_L * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * t) * ((1 + A_L / L_min) ^ 2 * t)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = (8 * (A_L * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * (1 + A_L / L_min) ^ 2) * t ^ 2 := by ring
          _ ≤ A_2 * t ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg t)
      have hlogA2_nn : 0 ≤ Real.log A_2 := Real.log_nonneg hA2_ge1
      calc Real.log (8 * (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 * (1 + L_phi k / L_min) ^ 2)
          ≤ Real.log (A_2 * t ^ 2) := Real.log_le_log harg_pos harg_le
        _ = Real.log A_2 + Real.log (t ^ 2) := Real.log_mul (by linarith only [hA2_ge1]) (by positivity)
        _ = Real.log A_2 + 2 * Real.log t := by rw [Real.log_pow]; norm_num
        _ ≤ (Real.log A_2 + 2) * (1 + Real.log t) := by nlinarith only [hlogA2_nn, hlogt_nn]
    have hfac2_nn : 0 ≤ Real.sqrt (L_phi k * γ_inc * γ_sc / mu_phi) := Real.sqrt_nonneg _
    have hfac3_nn : 0 ≤ Real.log (8 * (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 *
        (1 + L_phi k / L_min) ^ 2) := by
      apply Real.log_nonneg
      have hratio : 1 ≤ L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc) := by
        rw [le_div_iff₀ (mul_pos hmu_pos hθ_pos)]
        have hprod : 1 ≤ γ_inc * γ_sc := by nlinarith only [hγinc, hγsc]
        have hLth : mu_phi * θ_sc ≤ L_phi k := by nlinarith only [hLphi_ge, hmu_pos, hθ_lt]
        nlinarith only [hprod, hLth, hLphi_pos]
      have h1L : 1 ≤ 1 + L_phi k / L_min := by
        have hnn : 0 ≤ L_phi k / L_min := div_nonneg hLphi_pos.le hLmin_pos.le
        linarith only [hnn]
      have hsq1 : 1 ≤ (L_phi k * γ_inc * γ_sc / (mu_phi * θ_sc)) ^ 2 := by nlinarith only [hratio]
      have hsq2 : 1 ≤ (1 + L_phi k / L_min) ^ 2 := by nlinarith only [h1L]
      nlinarith only [hsq1, hsq2]
    calc T k ≤ adapAPGStepBound (L_phi k) mu_phi (epsHat k) L_min μ₀ θ_sc γ_inc γ_sc (p_ini k) := (hT k).2
      _ ≤ (C_1 * (1 + Real.log t)) * (C_2 * t ^ ((1 : ℝ) / 4)) * (C_3 * (1 + Real.log t)) := by
        unfold adapAPGStepBound
        exact mul_le_mul (mul_le_mul hfac1 hfac2 hfac2_nn (by positivity)) hfac3 hfac3_nn (by positivity)
      _ = (C_1 * C_2 * C_3) * t ^ ((1 : ℝ) / 4) * (1 + Real.log t) ^ 2 := by ring
  refine ⟨C_1 * C_2 * C_3 * C_K ^ ((5 : ℝ) / 4) * C_log ^ 2, by positivity, 2, fun ε hε hε1 => ?_⟩
  have hK_le : (K_eps ε : ℝ) ≤ C_K / ε ^ 2 := c9_K_le hβ_pos hε hε1
  have hK_pos_real : (0 : ℝ) < (K_eps ε : ℝ) := by
    have h1 : 0 < 6 / (β * ε) := by positivity
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (Nat.le_ceil _))
  have hK_ge1 : (1 : ℝ) ≤ (K_eps ε : ℝ) := by
    have hne : K_eps ε ≠ 0 := by
      intro hz; rw [hz, Nat.cast_zero] at hK_pos_real; exact lt_irrefl _ hK_pos_real
    exact_mod_cast (by omega : 1 ≤ K_eps ε)
  have hlogK_nn : 0 ≤ Real.log (K_eps ε : ℝ) := Real.log_nonneg hK_ge1
  have hsum_le : ∑ k ∈ Finset.range (K_eps ε), T k ≤
      (K_eps ε : ℝ) * ((C_1 * C_2 * C_3) * (K_eps ε : ℝ) ^ ((1 : ℝ) / 4) *
        (1 + Real.log (K_eps ε : ℝ)) ^ 2) := by
    calc ∑ k ∈ Finset.range (K_eps ε), T k
        ≤ ∑ _k ∈ Finset.range (K_eps ε),
            ((C_1 * C_2 * C_3) * (K_eps ε : ℝ) ^ ((1 : ℝ) / 4) *
              (1 + Real.log (K_eps ε : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < K_eps ε := Finset.mem_range.mp hk
          have hk1_le : (k : ℝ) + 1 ≤ (K_eps ε : ℝ) := by exact_mod_cast hk_lt
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hrp : ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ (K_eps ε : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hk1_pos.le hk1_le (by norm_num)
          have hlg : 1 + Real.log ((k : ℝ) + 1) ≤ 1 + Real.log (K_eps ε : ℝ) := by
            linarith only [Real.log_le_log hk1_pos hk1_le]
          have hlg_nn : 0 ≤ 1 + Real.log ((k : ℝ) + 1) := by
            have h1 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith only [h1]
          have hsq : (1 + Real.log ((k : ℝ) + 1)) ^ 2 ≤ (1 + Real.log (K_eps ε : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith only [hlg_nn, hlg]) hlg
          calc T k ≤ (C_1 * C_2 * C_3) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 + Real.log ((k : ℝ) + 1)) ^ 2 :=
                hTk_bound k
            _ ≤ (C_1 * C_2 * C_3) * (K_eps ε : ℝ) ^ ((1 : ℝ) / 4) * (1 + Real.log (K_eps ε : ℝ)) ^ 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hsq (sq_nonneg _) (by positivity)
      _ = (K_eps ε : ℝ) * ((C_1 * C_2 * C_3) * (K_eps ε : ℝ) ^ ((1 : ℝ) / 4) *
            (1 + Real.log (K_eps ε : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK54 : (K_eps ε : ℝ) * (K_eps ε : ℝ) ^ ((1 : ℝ) / 4) = (K_eps ε : ℝ) ^ ((5 : ℝ) / 4) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (K_eps ε : ℝ)]
    rw [← Real.rpow_add hK_pos_real]
    norm_num
  have hK54_le : (K_eps ε : ℝ) ^ ((5 : ℝ) / 4) ≤ C_K ^ ((5 : ℝ) / 4) * (1 / ε ^ ((5 : ℝ) / 2)) := by
    have h1 : (K_eps ε : ℝ) ^ ((5 : ℝ) / 4) ≤ (C_K / ε ^ 2) ^ ((5 : ℝ) / 4) :=
      Real.rpow_le_rpow hK_pos_real.le hK_le (by norm_num)
    have h2 : (C_K / ε ^ 2) ^ ((5 : ℝ) / 4) = C_K ^ ((5 : ℝ) / 4) * (1 / ε ^ ((5 : ℝ) / 2)) := by
      rw [Real.div_rpow hCK_pos.le (sq_nonneg ε), div_eq_mul_one_div]
      congr 1
      rw [show (ε ^ 2) ^ ((5 : ℝ) / 4) = ε ^ ((5 : ℝ) / 2) by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; norm_num]
    rw [← h2]; exact h1
  have hlogK_le : 1 + Real.log (K_eps ε : ℝ) ≤ C_log * (1 + |Real.log (1 / ε)|) := by
    have h1 : Real.log (K_eps ε : ℝ) ≤ Real.log (C_K / ε ^ 2) :=
      Real.log_le_log hK_pos_real hK_le
    have h2 : Real.log (C_K / ε ^ 2) = Real.log C_K + 2 * Real.log (1 / ε) := by
      rw [Real.log_div hCK_pos.ne' (sq_pos_of_pos hε).ne', Real.log_pow, Real.log_div one_ne_zero hε.ne',
        Real.log_one]
      ring
    have h3 : Real.log (1 / ε) ≤ |Real.log (1 / ε)| := le_abs_self _
    have hlogCK_nn : 0 ≤ Real.log C_K := Real.log_nonneg hCK_ge1
    have habs_nn : 0 ≤ |Real.log (1 / ε)| := abs_nonneg _
    dsimp only [C_log]
    nlinarith only [h1, h2, h3, hlogCK_nn, habs_nn]
  have hlogK_sq : (1 + Real.log (K_eps ε : ℝ)) ^ 2 ≤ C_log ^ 2 * (1 + |Real.log (1 / ε)|) ^ 2 := by
    rw [← mul_pow]
    have hnn : 0 ≤ C_log * (1 + |Real.log (1 / ε)|) := by positivity
    exact sq_le_sq' (by linarith only [hlogK_nn, hnn]) hlogK_le
  calc ∑ k ∈ Finset.range (K_eps ε), T k
      ≤ (C_1 * C_2 * C_3) * ((K_eps ε : ℝ) * (K_eps ε : ℝ) ^ ((1 : ℝ) / 4)) *
          (1 + Real.log (K_eps ε : ℝ)) ^ 2 := by linarith only [hsum_le]
    _ = (C_1 * C_2 * C_3) * (K_eps ε : ℝ) ^ ((5 : ℝ) / 4) *
          (1 + Real.log (K_eps ε : ℝ)) ^ 2 := by rw [hK54]
    _ ≤ (C_1 * C_2 * C_3) * (C_K ^ ((5 : ℝ) / 4) * (1 / ε ^ ((5 : ℝ) / 2))) *
          (C_log ^ 2 * (1 + |Real.log (1 / ε)|) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hK54_le (by positivity)) hlogK_sq (sq_nonneg _) (by positivity)
    _ = C_1 * C_2 * C_3 * C_K ^ ((5 : ℝ) / 4) * C_log ^ 2 *
          (1 / ε ^ ((5 : ℝ) / 2)) * (1 + |Real.log (1 / ε)|) ^ 2 := by ring

theorem prove_claim_9 : claim_9 := by
  intro d m n hm hn X g f₀ f A b L_f0 L_f B_f0 G M ρ₀ B_f x_feas γ β xbar R
    θ_sc γ_inc γ_sc L_min μ₀ M_ini p_ini T
    hX_comp hX_conv hg_conv hg_lsc hA hLf0_nn hLf0 hLf hρ₀_nn hρ₀ hf_conv
    hBf0 hBf hG hM_nn hsub_ne hsub_bd hx_int hx_eq hx_lt hγ_gt hβ_pos
    hxbar_mem hstop hopt
  dsimp only
  intro hθ_pos hθ_lt hγinc hγsc hμ₀_ge hLmin_ge hMini_pos hp_ini hT
  have hthm2 := prove_claim_5 d m n hm hn X g f₀ f A b L_f0 L_f B_f0 G M ρ₀ B_f x_feas γ β xbar R
    hX_comp hX_conv hg_conv hg_lsc hA hLf0_nn hLf0 hLf hρ₀_nn hρ₀ hf_conv
    hBf0 hBf hG hM_nn hsub_ne hsub_bd hx_int hx_eq hx_lt hγ_gt hβ_pos
    hxbar_mem hstop hopt
  dsimp only at hthm2 ⊢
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
  set B_term := Real.sqrt (2 * γ * C₁) +
    4 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) / β +
    8 * (D + M_y ^ 2 + M_lam ^ 2) / β
  set K_eps : ℝ → ℕ := fun ε =>
    Nat.ceil (max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2))
  have hx_mem : x_feas ∈ X := interior_subset hx_int
  have hBf0_nn : 0 ≤ B_f0 := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (hBf0 x_feas hx_mem))
  have hG_nn : 0 ≤ G := le_trans (abs_nonneg _) (hG x_feas hx_mem)
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hγ_pos : 0 < γ := lt_of_le_of_lt hρ₀_nn hγ_gt
  have hC₁_nn : 0 ≤ C₁ := by
    have hsum_nn : 0 ≤ ∑ i : Fin m, (posPart (f i (xbar 0))) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hBterm_nn : 0 ≤ B_term := by positivity
  have hlmax_pos : 0 < lmax := by
    have hl := lmin_mul_norm_sq_le hn A hA
    exact lt_of_lt_of_le hl.1 hl.2.1
  have hBf_nn : ∀ i : Fin m, 0 ≤ B_f i := fun i =>
    le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (hBf i x_feas hx_mem))
  have hsumB_nn : 0 ≤ ∑ i : Fin m, B_f i * (B_f i + L_f i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hBf_nn i) (add_nonneg (hBf_nn i) (hLf i).1)
  have hS_pos : 0 < lmax + ∑ i : Fin m, B_f i * (B_f i + L_f i) := by linarith
  refine ⟨?_, c9_K_bound hβ_pos,
    c9_complexity_bound hLf0_nn hρ₀_nn hγ_gt hβ_pos hS_pos hD_nn
      hθ_pos hθ_lt hγinc hγsc hμ₀_ge hLmin_ge hMini_pos hp_ini hT⟩
  -- Part 1: IsEpsStationary for every ε > 0
  intro ε hε
  have hK_pos_real : (0 : ℝ) < (K_eps ε : ℝ) := by
    have h1 : 0 < 6 / (β * ε) := by positivity
    have h2 : 6 / (β * ε) ≤ max (6 / (β * ε)) ((4 / ε ^ 2) * B_term ^ 2) := le_max_left _ _
    exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_ceil _))
  have hK_ge1 : 1 ≤ K_eps ε := by
    have hne : K_eps ε ≠ 0 := by
      intro hz; rw [hz, Nat.cast_zero] at hK_pos_real; exact lt_irrefl _ hK_pos_real
    omega
  have hbound := hthm2 (K_eps ε) hK_ge1
  have hsqrt_div : Real.sqrt (2 * γ * C₁ / (K_eps ε : ℝ)) =
      Real.sqrt (2 * γ * C₁) / Real.sqrt (K_eps ε : ℝ) :=
    Real.sqrt_div (by positivity) (K_eps ε : ℝ)
  have hK_ge_t1 : 6 / (β * ε) ≤ (K_eps ε : ℝ) :=
    le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hK_ge_t2 : (4 / ε ^ 2) * B_term ^ 2 ≤ (K_eps ε : ℝ) :=
    le_trans (le_max_right _ _) (Nat.le_ceil _)
  have ht1 : 3 / (β * (K_eps ε : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hβ_pos hK_pos_real)]
    have hmul : 6 ≤ β * ε * (K_eps ε : ℝ) := by
      have := (div_le_iff₀ (mul_pos hβ_pos hε)).mp hK_ge_t1
      nlinarith
    linarith
  have hsqrtK_pos : 0 < Real.sqrt (K_eps ε : ℝ) := Real.sqrt_pos.mpr hK_pos_real
  have ht2 : B_term / Real.sqrt (K_eps ε : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hsqrtK_pos]
    have hsq : (2 * B_term / ε) ^ 2 ≤ (K_eps ε : ℝ) := by
      have heq : (2 * B_term / ε) ^ 2 = (4 / ε ^ 2) * B_term ^ 2 := by ring
      rw [heq]; exact hK_ge_t2
    have hrt : 2 * B_term / ε ≤ Real.sqrt (K_eps ε : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * B_term / ε)]
      exact Real.sqrt_le_sqrt hsq
    have hmul := (div_le_iff₀ hε).mp hrt
    linarith
  have hmax_le : max (statVal f₀ f (affineC A b) X g (β * Real.sqrt (R (K_eps ε) : ℝ)) (xbar (R (K_eps ε))))
      (max (feasVal f (affineC A b) (xbar (R (K_eps ε))))
           (compVal f (β * Real.sqrt (R (K_eps ε) : ℝ)) (xbar (R (K_eps ε))))) ≤ ε := by
    have hrhs : 3 / (β * (K_eps ε : ℝ)) +
        Real.sqrt (2 * γ * C₁ / (K_eps ε : ℝ)) +
        4 * Real.sqrt (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K_eps ε : ℝ)) +
        8 * (D + M_y ^ 2 + M_lam ^ 2) / (β * Real.sqrt (K_eps ε : ℝ)) =
        3 / (β * (K_eps ε : ℝ)) + B_term / Real.sqrt (K_eps ε : ℝ) := by
      rw [hsqrt_div]; dsimp only [B_term]; ring
    linarith
  have hstat_le : statVal f₀ f (affineC A b) X g (β * Real.sqrt (R (K_eps ε) : ℝ)) (xbar (R (K_eps ε))) ≤ ε :=
    le_trans (le_max_left _ _) hmax_le
  have hfeas_le : feasVal f (affineC A b) (xbar (R (K_eps ε))) ≤ ε :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmax_le)
  have hcomp_le : compVal f (β * Real.sqrt (R (K_eps ε) : ℝ)) (xbar (R (K_eps ε))) ≤ ε :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmax_le)
  let x := xbar (R (K_eps ε))
  let β_R := β * Real.sqrt (R (K_eps ε) : ℝ)
  have hxX : x ∈ X := hxbar_mem (R (K_eps ε))
  obtain ⟨ξ, hξ_mem, hξ_norm⟩ :=
    exists_subdiff_norm_le_of_statVal_le f₀ f (affineC A b) X g β_R ε x hxX (hsub_ne x hxX) hstat_le
  refine ⟨ξ, fun i => β_R * posPart (f i x), fun j => β_R * affineC A b j x,
    hξ_mem, fun i => mul_nonneg (by positivity) (le_max_left 0 _), fun i hfi => ?_, hξ_norm, hfeas_le, hcomp_le⟩
  dsimp only
  have hpos0 : posPart (f i x) = 0 := max_eq_left hfi.le
  rw [hpos0, mul_zero]

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  let X : Set (Euc 2) := c7X
  let g : Euc 2 → ℝ := fun _ => 0
  let f₀ : Euc 2 → ℝ := fun _ => 0
  let f : Fin 1 → Euc 2 → ℝ := fun _ _ => 0
  let c : Fin 1 → Euc 2 → ℝ := fun _ => c7c0
  have hzero_grad2 : ∀ z : Euc 2, gradient (fun _ : Euc 2 => (0 : ℝ)) z = 0 := fun z => by
    have h1 : HasGradientAt (fun _ : Euc 2 => (0 : ℝ)) (0 : Euc 2) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using hasFDerivAt_const (0 : ℝ) z
    exact h1.gradient
  have hzero_smooth2 : IsLSmooth (fun _ : Euc 2 => (0 : ℝ)) 0 := by
    refine ⟨differentiable_const 0, fun x y => ?_⟩
    simp [hzero_grad2]
  have hzero_wc2 : IsWeaklyConvex (fun _ : Euc 2 => (0 : ℝ)) 0 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp
  let pPt : Euc 2 := WithLp.toLp 2 ![-(Real.pi / 2), 0]
  let qPt : Euc 2 := WithLp.toLp 2 ![Real.pi / 2, 0]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi315 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let α : ℝ := 3 - (Real.pi / 2) ^ 2
  have hα_pos : 1 / 2 < α := by dsimp only [α]; nlinarith
  have hpX : pPt ∈ X := c7X_mk (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hqX : qPt ∈ X := c7X_mk (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hcp : c7c0 pPt = -α := by
    simp only [c7c0, pPt, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Real.sin_zero]
    ring
  have hcq : c7c0 qPt = -α := by
    simp only [c7c0, qPt, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Real.sin_zero]
    ring
  have hgrad_p : c7gradC0 pPt = WithLp.toLp 2 ![-Real.pi, 0] := by
    ext i; fin_cases i <;>
      (simp [c7gradC0, pPt, Real.sin_zero, Real.cos_neg, Real.cos_pi_div_two]; try ring)
  have hgrad_q : c7gradC0 qPt = WithLp.toLp 2 ![Real.pi, 0] := by
    ext i; fin_cases i <;>
      (simp [c7gradC0, qPt, Real.sin_zero, Real.cos_pi_div_two]; try ring)
  let σ₁ : ℝ := α / 40
  have hσ₁_nn : 0 ≤ σ₁ := by dsimp only [σ₁]; linarith
  let xbar : ℕ → Euc 2 := fun k => if Even k then pPt else qPt
  let R : ℕ → ℕ := fun _ => 1
  have hxbar_mem : ∀ k, xbar k ∈ X := fun k => by
    dsimp only [xbar]; split_ifs <;> assumption
  have hsub_p : subdiff X g pPt = {0} :=
    c7_subdiff_int pPt
      (by simp only [pPt, Matrix.cons_val_zero]; linarith)
      (by simp only [pPt, Matrix.cons_val_zero]; linarith)
      (by simp only [pPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
      (by simp only [pPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
  have hsub_q : subdiff X g qPt = {0} :=
    c7_subdiff_int qPt
      (by simp only [qPt, Matrix.cons_val_zero]; linarith)
      (by simp only [qPt, Matrix.cons_val_zero]; linarith)
      (by simp only [qPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
      (by simp only [qPt, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
  have hρc : (∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, σ₁ * 20) = α / 2 := by
    simp [σ₁]; ring
  let Γ_k : ℕ → ℝ := fun k => 0 + (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) * ((∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, σ₁ * 20))
  have hΓ_pos : ∀ k, 0 < Γ_k k := fun k => by
    dsimp only [Γ_k]; rw [hρc]; positivity
  have hstop : ∀ k : ℕ, ∃ ξ ∈ subdiff X g (xbar (k + 1)),
      ‖gradient (phiSub f₀ f c (2 * Γ_k k)
        (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) (xbar k)) (xbar (k + 1)) + ξ‖ ≤
      1 / (1 * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3)) := by
    intro k
    refine ⟨0, ⟨hxbar_mem (k + 1), fun _ _ => by simp [g]⟩, ?_⟩
    have hgr := (hasGradientAt_phiSub f₀ f c (2 * Γ_k k)
      (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) (xbar k) (xbar (k + 1))
      (differentiable_const 0 _) (fun _ => differentiable_const 0 _)
      (fun _ => (c7_c0_grad _).differentiableAt)).gradient
    rw [hgr]
    dsimp only [Γ_k]
    rw [hρc]
    have hgrad_zero : gradient f₀ (xbar (k + 1)) +
        (2 * (0 + 1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * (α / 2))) • (xbar (k + 1) - xbar k) +
        (∑ j : Fin 1, (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * c j (xbar (k + 1))) • gradient (c j) (xbar (k + 1))) +
        (∑ i : Fin 1, (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * posPart (f i (xbar (k + 1)))) •
          gradient (f i) (xbar (k + 1))) + 0 = 0 := by
      have hgf0 : gradient f₀ (xbar (k + 1)) = 0 := hzero_grad2 (xbar (k + 1))
      have hsum_f : (∑ i : Fin 1, (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * posPart (f i (xbar (k + 1)))) •
          gradient (f i) (xbar (k + 1))) = 0 := by
        rw [Fin.sum_univ_one]
        have h0 : posPart (f 0 (xbar (k + 1))) = 0 := by simp [f, posPart]
        rw [h0, mul_zero, zero_smul]
      rw [hgf0, zero_add, hsum_f, add_zero, add_zero, Fin.sum_univ_one]
      change (2 * (0 + 1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * (α / 2))) • (xbar (k + 1) - xbar k) +
        (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3) * c7c0 (xbar (k + 1))) • gradient c7c0 (xbar (k + 1)) = 0
      rw [(c7_c0_grad (xbar (k + 1))).gradient]
      by_cases hev : Even k
      · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
        simp only [xbar, if_pos hev, if_neg hodd, hcq, hgrad_q]
        ext i; fin_cases i <;> simp [pPt, qPt] <;> ring
      · have hev1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hev
        simp only [xbar, if_neg hev, if_pos hev1, hcp, hgrad_p]
        ext i; fin_cases i <;> simp [pPt, qPt] <;> ring
    rw [hgrad_zero, norm_zero]
    positivity
  have hfeas_eq : ∀ l : ℕ, feasVal f c (xbar l) = α := fun l => by
    have hcval : c7c0 (xbar l) = -α := by
      dsimp only [xbar]; split_ifs <;> [exact hcp; exact hcq]
    simp only [feasVal, Fin.sum_univ_one, f, posPart, max_self, zero_pow two_ne_zero, add_zero, c,
      hcval, neg_sq, Real.sqrt_sq (by linarith : 0 ≤ α)]
  have hcomp_eq : ∀ l : ℕ, ∀ b : ℝ, compVal f b (xbar l) = 0 := fun l b => by
    simp [compVal, f, posPart]
  have hstat_eq : ∀ l : ℕ, ∀ b : ℝ, 0 ≤ b → statVal f₀ f c X g b (xbar l) = b * α * Real.pi := by
    intro l b hb
    have hsub : subdiff X g (xbar l) = {0} := by
      dsimp only [xbar]; split_ifs <;> [exact hsub_p; exact hsub_q]
    have hneg : Neg.neg '' ({0} : Set (Euc 2)) = {0} := by simp
    dsimp only [statVal]
    have hgf0 : gradient f₀ (xbar l) = 0 := hzero_grad2 (xbar l)
    have hsum_f : (∑ i : Fin 1, (b * posPart (f i (xbar l))) • gradient (f i) (xbar l)) = 0 := by
      rw [Fin.sum_univ_one]
      have h0 : posPart (f 0 (xbar l)) = 0 := by simp [f, posPart]
      rw [h0, mul_zero, zero_smul]
    rw [hgf0, zero_add, hsum_f, zero_add, Fin.sum_univ_one, hsub, hneg,
      Metric.infDist_singleton, dist_zero_right]
    change ‖(b * c7c0 (xbar l)) • gradient c7c0 (xbar l)‖ = b * α * Real.pi
    rw [(c7_c0_grad (xbar l)).gradient, norm_smul, Real.norm_eq_abs]
    have hcval : c7c0 (xbar l) = -α := by
      dsimp only [xbar]; split_ifs <;> [exact hcp; exact hcq]
    have hgn : ‖c7gradC0 (xbar l)‖ = Real.pi := by
      have hsq : ‖c7gradC0 (xbar l)‖ ^ 2 = Real.pi ^ 2 := by
        dsimp only [xbar]; split_ifs
        · rw [hgrad_p, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
        · rw [hgrad_q, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
      nlinarith [norm_nonneg (c7gradC0 (xbar l)), hpi3]
    rw [hcval, hgn, mul_neg, abs_neg, abs_of_nonneg (by nlinarith : 0 ≤ b * α)]
  have hopt : ∀ K : ℕ, 1 ≤ K →
      1 ≤ R K ∧ R K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g (1 * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))
          (max (feasVal f c (xbar (R K)))
               (compVal f (1 * (R K : ℝ) ^ ((1 : ℝ) / 3)) (xbar (R K)))) ≤
        max (statVal f₀ f c X g (1 * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l))
          (max (feasVal f c (xbar l))
               (compVal f (1 * (l : ℝ) ^ ((1 : ℝ) / 3)) (xbar l))) := by
    intro K hK
    refine ⟨le_refl 1, hK, fun l hl _ => ?_⟩
    dsimp only [R]
    rw [hfeas_eq 1, hfeas_eq l, hcomp_eq, hcomp_eq,
      hstat_eq 1 _ (by positivity), hstat_eq l _ (by positivity)]
    have h1l : ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (l : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hl) (by norm_num)
    apply max_le_max _ (le_refl _)
    have hαpi : 0 ≤ α * Real.pi := mul_nonneg (by linarith) (by linarith)
    calc 1 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * α * Real.pi
        = ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (α * Real.pi) := by ring
      _ ≤ (l : ℝ) ^ ((1 : ℝ) / 3) * (α * Real.pi) := mul_le_mul_of_nonneg_right h1l hαpi
      _ = 1 * (l : ℝ) ^ ((1 : ℝ) / 3) * α * Real.pi := by ring
  have hres := h 2 1 1 X g f₀ f c 0 (fun _ => 0) (fun _ => 3) 0 0 0 (fun _ => 0) (fun _ => 20)
    0 (fun _ => 0) (fun _ => σ₁) (1 / 10) 1 xbar R
    (1 / 2) 2 2 1 1 Γ_k Γ_k (fun _ => 1) (fun _ => 0)
    c7_X_ne c7_X_compact c7_X_convex
    (convexOn_const 0 c7_X_convex) continuousOn_const.lowerSemicontinuousOn
    contDiff_const (fun _ => contDiff_const) (fun _ => c7_c0_cd)
    (le_refl 0) hzero_smooth2 (fun _ => ⟨le_refl 0, hzero_smooth2⟩)
    (fun _ => ⟨by norm_num, c7_c0_smooth⟩)
    (fun _ _ => by simp [f₀, hzero_grad2])
    (fun _ _ _ => by simp [f, hzero_grad2])
    (fun _ z hz => c7_c0_bound z hz)
    (fun _ _ => by simp [g]) (le_refl 0)
    (fun z hz => ⟨0, hz, fun _ _ => by simp [g]⟩)
    (fun z _ ζ hζ => ⟨ζ, ⟨hζ.1, fun y hy => by
        have := hζ.2 y hy
        simp only [g, zero_add] at this
        exact this⟩, 0, by simp, by simp⟩)
    (le_refl 0) hzero_wc2 (fun _ => ⟨le_refl 0, hzero_wc2⟩)
    (fun _ => ⟨hσ₁_nn, c7_c0_wc σ₁ hσ₁_nn⟩)
    (by norm_num) c7_nonsing zero_lt_one hxbar_mem hstop hopt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl 1)
    (fun k => ⟨hΓ_pos k, le_refl _, by rw [one_mul], le_refl _⟩)
    (fun _ => ⟨zero_lt_one, le_max_left _ _⟩)
    (fun k => ⟨le_refl 0, adapAPGStepBound_nonneg (hΓ_pos k) (by
      have h1 : 0 ≤ (1 * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)) *
          ((∑ _ : Fin 1, (0 : ℝ) * (0 + 0)) + (∑ _ : Fin 1, (20 : ℝ) * (20 + 3))) := by
        simp; positivity
      have h2 := hΓ_pos k
      dsimp only [Γ_k] at h2 ⊢
      linarith) (hΓ_pos k) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩)
  have hstat_eps := hres.1 (1 / 4) (by norm_num)
  rcases hstat_eps with ⟨_, _, _, _, _, _, _, hfeas, _⟩
  rw [hfeas_eq] at hfeas
  linarith

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  let X : Set (Euc 1) := Metric.closedBall 0 1
  let g : Euc 1 → ℝ := fun _ => 0
  let f₀ : Euc 1 → ℝ := fun _ => 0
  let f : Fin 1 → Euc 1 → ℝ := fun _ _ => 0
  let c : Fin 1 → Euc 1 → ℝ := fun _ x => (x.ofLp 0) ^ 2 - 1
  have hcoord_cd : ContDiff ℝ 1 (fun x : Euc 1 => x.ofLp 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ => ℝ) 0 |>.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toContinuousLinearMap).contDiff
  have hc_cd : ∀ j : Fin 1, ContDiff ℝ 1 (c j) := fun _ =>
    (hcoord_cd.pow 2).sub contDiff_const
  have hc_grad : ∀ (j : Fin 1) (x : Euc 1),
      HasGradientAt (c j) (WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)) x := by
    intro j x
    let L : Euc 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ => ℝ) 0).comp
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
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    have hnorm : ‖y - x‖ ^ 2 = (y.ofLp 0 - x.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [hinner, hnorm]; dsimp only [c]; linarith
  have hx_abs : ∀ x : Euc 1, x ∈ X → |x.ofLp 0| ≤ 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have h1 : (x.ofLp 0) ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg (x.ofLp 0)]
  have hc_bound : ∀ (j : Fin 1) (x : Euc 1), x ∈ X → max |c j x| ‖gradient (c j) x‖ ≤ 2 := by
    intro j x hx
    have hx0 := hx_abs x hx
    rw [(hc_grad j x).gradient]
    have hgnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)‖ = 2 * |x.ofLp 0| := by
      have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)‖ ^ 2 = (2 * |x.ofLp 0|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => 2 * x.ofLp 0)), abs_nonneg (x.ofLp 0)]
    rw [hgnorm]
    apply max_le
    · dsimp only [c]
      have hsq : (x.ofLp 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.ofLp 0)]
      rw [abs_le]; constructor <;> linarith [sq_nonneg (x.ofLp 0)]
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
  have hzero_wc0 : IsWeaklyConvex (fun _ : Euc 1 => (0 : ℝ)) 0 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp
  have hzero_wc1 : IsWeaklyConvex (fun _ : Euc 1 => (0 : ℝ)) 1 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, zero_add]
    have htri := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
      nlinarith [norm_nonneg (a • x + b • y), norm_nonneg x, norm_nonneg y]
    have hsq2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have ha1 : a - a ^ 2 = a * b := by nlinarith
      have hb1 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  -- Diameter of X = closedBall 0 1 in Euc 1 equals 2
  have hD_eq : Metric.diam X = 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (by norm_num)
      intro x hx y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ 2 := by linarith
    · let e1 : Euc 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
      let em1 : Euc 1 := WithLp.toLp 2 (fun _ => (-1 : ℝ))
      have he1 : e1 ∈ X := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖e1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1]
        nlinarith [norm_nonneg e1]
      have hem1 : em1 ∈ X := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖em1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [em1]
        nlinarith [norm_nonneg em1]
      have hdist : dist e1 em1 = 2 := by
        rw [dist_eq_norm]
        have hsq : ‖e1 - em1‖ ^ 2 = 4 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [e1, em1]; norm_num
        nlinarith [norm_nonneg (e1 - em1)]
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem (isCompact_closedBall 0 1).isBounded he1 hem1
  -- Root existence in [-1/2, 1/2] when β > 4, and in [-1, 1] for any β > 0
  have hstep_small : ∀ (β_val t : ℝ), 4 < β_val → |t| ≤ 1 →
      ∃ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 2 * (s - t) + 2 * β_val * s * (s ^ 2 - 1) = 0 := by
    intro β_val t hβ ht
    let ψ : ℝ → ℝ := fun s => 2 * (s - t) + 2 * β_val * s * (s ^ 2 - 1)
    have hcont : ContinuousOn ψ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by fun_prop
    have hle : ψ (1 / 2) ≤ 0 := by
      dsimp only [ψ]; nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    have hge : 0 ≤ ψ (-(1 / 2 : ℝ)) := by
      dsimp only [ψ]; nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    exact intermediate_value_Icc' (by norm_num) hcont ⟨hle, hge⟩
  have hstep_any : ∀ (β_val t : ℝ), |t| ≤ 1 →
      ∃ s ∈ Set.Icc (-1 : ℝ) 1, 2 * (s - t) + 2 * β_val * s * (s ^ 2 - 1) = 0 := by
    intro β_val t ht
    let ψ : ℝ → ℝ := fun s => 2 * (s - t) + 2 * β_val * s * (s ^ 2 - 1)
    have hcont : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) := by fun_prop
    have hle : ψ (-1) ≤ 0 := by
      dsimp only [ψ]; nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    have hge : 0 ≤ ψ 1 := by
      dsimp only [ψ]; nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
    exact intermediate_value_Icc (by norm_num) hcont ⟨hle, hge⟩
  let nextT : ℝ → ℝ → ℝ := fun β_val t =>
    if h1 : 4 < β_val ∧ |t| ≤ 1 then (hstep_small β_val t h1.1 h1.2).choose
    else if h2 : |t| ≤ 1 then (hstep_any β_val t h2).choose
    else 0
  have hnextT_spec : ∀ (β_val t : ℝ), |t| ≤ 1 →
      |nextT β_val t| ≤ 1 ∧
      2 * (nextT β_val t - t) + 2 * β_val * nextT β_val t * ((nextT β_val t) ^ 2 - 1) = 0 ∧
      (4 < β_val → |nextT β_val t| ≤ 1 / 2) := by
    intro β_val t ht
    dsimp only [nextT]
    by_cases hβ : 4 < β_val
    · rw [dif_pos ⟨hβ, ht⟩]
      have hsp := (hstep_small β_val t hβ ht).choose_spec
      have habs : |(hstep_small β_val t hβ ht).choose| ≤ 1 / 2 := abs_le.mpr hsp.1
      exact ⟨by linarith, hsp.2, fun _ => habs⟩
    · rw [dif_neg (fun h1 => hβ h1.1), dif_pos ht]
      have hsp := (hstep_any β_val t ht).choose_spec
      exact ⟨abs_le.mpr hsp.1, hsp.2, fun hc => absurd hc hβ⟩
  let β_eps : ℝ → ℝ := fun ε => (36 * ((0 : ℝ) + 0) + 3 * Real.pi ^ 2 * Metric.diam X) / ε ^ 2
  let xSeq : ℝ → ℕ → ℝ := fun ε => Nat.rec 1 (fun _ prev => nextT (β_eps ε) prev)
  have hxSeq_le1 : ∀ ε k, |xSeq ε k| ≤ 1 := by
    intro ε k
    induction k with
    | zero => simp [xSeq]
    | succ k ih => exact (hnextT_spec (β_eps ε) (xSeq ε k) ih).1
  have hxSeq_succ : ∀ ε k,
      2 * (xSeq ε (k + 1) - xSeq ε k) + 2 * β_eps ε * xSeq ε (k + 1) * ((xSeq ε (k + 1)) ^ 2 - 1) = 0 ∧
      (4 < β_eps ε → |xSeq ε (k + 1)| ≤ 1 / 2) := fun ε k =>
    ⟨(hnextT_spec (β_eps ε) (xSeq ε k) (hxSeq_le1 ε k)).2.1,
     (hnextT_spec (β_eps ε) (xSeq ε k) (hxSeq_le1 ε k)).2.2⟩
  let x₀ : Euc 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let xbar : ℝ → ℕ → Euc 1 := fun ε k => WithLp.toLp 2 (fun _ => xSeq ε k)
  have hxbar_mem : ∀ ε k, xbar ε k ∈ X := fun ε k => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖xbar ε k‖ ^ 2 = (xSeq ε k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [xbar, Real.norm_eq_abs]
    have h1 : (xSeq ε k) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hxSeq_le1 ε k, abs_nonneg (xSeq ε k)]
    nlinarith [norm_nonneg (xbar ε k)]
  have hstop : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ ξ ∈ subdiff X g (xbar ε (k + 1)),
      ‖gradient (phiSub f₀ f c
        (2 * (1 + β_eps ε * ((∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, (0 : ℝ) * 2))))
        (β_eps ε) (xbar ε k)) (xbar ε (k + 1)) + ξ‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro ε _ k
    refine ⟨0, ⟨hxbar_mem ε (k + 1), fun _ _ => by simp [g]⟩, ?_⟩
    have hgr := (hasGradientAt_phiSub f₀ f c
      (2 * (1 + β_eps ε * ((∑ _ : Fin 1, (0 : ℝ) * 0) + (∑ _ : Fin 1, (0 : ℝ) * 2))))
      (β_eps ε) (xbar ε k) (xbar ε (k + 1))
      (differentiable_const 0 _) (fun _ => differentiable_const 0 _)
      (fun j => (hc_grad j _).differentiableAt)).gradient
    rw [hgr]
    have hzero_vec : gradient f₀ (xbar ε (k + 1)) +
        (2 * (1 + β_eps ε * (∑ _ : Fin 1, (0 : ℝ) * 0 + ∑ _ : Fin 1, (0 : ℝ) * 2))) • (xbar ε (k + 1) - xbar ε k) +
        (∑ j : Fin 1, (β_eps ε * c j (xbar ε (k + 1))) • gradient (c j) (xbar ε (k + 1))) +
        (∑ i : Fin 1, (β_eps ε * posPart (f i (xbar ε (k + 1)))) • gradient (f i) (xbar ε (k + 1))) + 0 = 0 := by
      simp only [Fin.sum_univ_one, (hc_grad 0 _).gradient, f₀, f, posPart, max_self, mul_zero,
        zero_smul, add_zero, hzero_grad, zero_add, c]
      ext i; fin_cases i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        WithLp.ofLp_toLp, xbar]
      have heq := (hxSeq_succ ε k).1
      linear_combination heq
    rw [hzero_vec, norm_zero]
    positivity
  let obj : ℝ → ℕ → ℝ := fun ε l => max (statVal f₀ f c X g (β_eps ε) (xbar ε l)) (feasVal f c (xbar ε l))
  have hmin_ex : ∀ (ε : ℝ) (K : ℕ), 1 ≤ K →
      ∃ l ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc 1 K, obj ε l ≤ obj ε j :=
    fun ε K hK => Finset.exists_min_image (Finset.Icc 1 K) (obj ε) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hK⟩⟩
  let R : ℝ → ℕ → ℕ := fun ε K => if hK : 1 ≤ K then (hmin_ex ε K hK).choose else 1
  have hopt : ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, 1 ≤ K →
      1 ≤ R ε K ∧ R ε K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        max (statVal f₀ f c X g (β_eps ε) (xbar ε (R ε K))) (feasVal f c (xbar ε (R ε K))) ≤
        max (statVal f₀ f c X g (β_eps ε) (xbar ε l)) (feasVal f c (xbar ε l)) := by
    intro ε _ K hK
    dsimp only [R]
    rw [dif_pos hK]
    have hsp := (hmin_ex ε K hK).choose_spec
    have hmem := Finset.mem_Icc.mp hsp.1
    exact ⟨hmem.1, hmem.2, fun l hl1 hlK => hsp.2 l (Finset.mem_Icc.mpr ⟨hl1, hlK⟩)⟩
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hres := h 1 1 1 X g f₀ f c 0 (fun _ => 0) (fun _ => 2) 0 0 0 (fun _ => 0) (fun _ => 2)
    1 (fun _ => 0) (fun _ => 0) x₀ xbar R
    (1 / 2) 2 2 1 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 0)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (convexOn_const 0 (convex_closedBall 0 1)) continuousOn_const.lowerSemicontinuousOn
    contDiff_const (fun _ => contDiff_const) hc_cd
    (le_refl 0) hzero_smooth (fun _ => ⟨le_refl 0, hzero_smooth⟩)
    (fun j => ⟨by norm_num, hc_smooth j⟩)
    (fun _ _ => by simp [f₀, hzero_grad])
    (fun _ _ _ => by simp [f, hzero_grad])
    hc_bound (fun _ _ => by simp [g]) (le_refl 0)
    (fun x hx => ⟨0, hx, fun _ _ => by simp [g]⟩)
    (fun x _ ζ hζ => ⟨ζ, ⟨hζ.1, fun y hy => by
        have := hζ.2 y hy
        simp only [g, zero_add] at this
        exact this⟩, 0, by simp, by simp⟩)
    zero_le_one hzero_wc1 (fun _ => ⟨le_refl 0, hzero_wc0⟩)
    (fun j => ⟨le_refl 0, hc_wc j⟩)
    (hxbar_mem 1 0) (fun _ => by simp [f]) (fun _ => by simp [c, x₀])
    (by rw [hD_eq]; nlinarith)
    (fun ε _ => rfl) (fun ε _ k => hxbar_mem ε k) hstop hopt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl 1)
    (fun ε _ => by simp)
    (fun ε _ _ => ⟨zero_lt_one, le_max_left _ _⟩)
    (fun ε hε k => ⟨le_refl 0, by
      have hβ_pos : 0 < β_eps ε := by
        dsimp only [β_eps]; rw [hD_eq]; positivity
      have hmu_pos : 0 < 1 + β_eps ε * (∑ _ : Fin 1, (0 : ℝ) * 0 + ∑ _ : Fin 1, (0 : ℝ) * 2) := by
        simp
      have hLge : 1 + β_eps ε * (∑ _ : Fin 1, (0 : ℝ) * 0 + ∑ _ : Fin 1, (0 : ℝ) * 2) ≤
          0 + 2 * (1 + β_eps ε * (∑ _ : Fin 1, (0 : ℝ) * 0 + ∑ _ : Fin 1, (0 : ℝ) * 2)) +
          β_eps ε * ((∑ _ : Fin 1, (0 : ℝ) * (0 + 0)) + (∑ _ : Fin 1, (2 : ℝ) * (2 + 2))) := by
        simp; linarith
      exact adapAPGStepBound_nonneg hmu_pos hLge zero_lt_one (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩)
  -- Specialize at ε = 1/4
  have hweak := hres.1 (1 / 4) (by norm_num)
  rcases hweak with ⟨_, _, _, _, _, _, _, hfeas⟩
  set K₄ := Nat.ceil (max (9 * ((2 * (1 : ℝ) + 2 * β_eps (1 / 4) *
      (∑ _ : Fin 1, (0 : ℝ) * 0 + ∑ _ : Fin 1, (0 : ℝ) * 2)) *
      (4 * ((0 : ℝ) + 0) + Real.pi ^ 2 * Metric.diam X / 3)) / (1 / 4 : ℝ) ^ 2)
    (Real.pi ^ 2 / (2 * (1 / 4 : ℝ))))
  have hK4_ge1 : 1 ≤ K₄ := by
    have hpos : (0 : ℝ) < Real.pi ^ 2 / (2 * (1 / 4 : ℝ)) := by positivity
    have hceil_pos : (0 : ℝ) < (K₄ : ℝ) := lt_of_lt_of_le hpos (le_trans (le_max_right _ _) (Nat.le_ceil _))
    have hne : K₄ ≠ 0 := by intro hz; rw [hz, Nat.cast_zero] at hceil_pos; exact lt_irrefl _ hceil_pos
    omega
  have hRK_ge1 : 1 ≤ R (1 / 4) K₄ := (hopt (1 / 4) (by norm_num) K₄ hK4_ge1).1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R (1 / 4) K₄ ≠ 0)
  have hβ4 : 4 < β_eps (1 / 4) := by
    dsimp only [β_eps]; rw [hD_eq]; ring_nf; nlinarith [Real.pi_gt_three]
  have hxs : |xSeq (1 / 4) (k + 1)| ≤ 1 / 2 := (hxSeq_succ (1 / 4) k).2 hβ4
  have hsq : (xSeq (1 / 4) (k + 1)) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (xSeq (1 / 4) (k + 1))]
  have hfeas_ge : 3 / 4 ≤ feasVal f c (xbar (1 / 4) (R (1 / 4) K₄)) := by
    rw [hk]
    simp only [feasVal, Fin.sum_univ_one, f, posPart, max_self, zero_pow two_ne_zero, add_zero, c,
      xbar, Real.sqrt_sq_eq_abs]
    have hneg : (xSeq (1 / 4) (k + 1)) ^ 2 - 1 ≤ -(3 / 4 : ℝ) := by linarith
    exact le_trans (by linarith) (neg_le_abs _)
  change feasVal f c (xbar (1 / 4) (R (1 / 4) K₄)) ≤ 1 / 4 at hfeas
  linarith

end Audit.A3558
