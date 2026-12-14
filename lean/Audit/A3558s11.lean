import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s11

def WeakConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : ℝ) (h : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x => h x + ρ / 2 * ‖x‖ ^ 2)
def SmoothHyp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ) (h : E → ℝ) : Prop :=
  Differentiable ℝ h ∧ ∀ x y, h x ≤ h y + (fderiv ℝ h y) (x - y) + L / 2 * ‖y - x‖ ^ 2
def TildeBound (steps : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (steps : ℝ) ≤ C * (1 / ε ^ 4) * (1 + |Real.log ε|)
def claim_1 : Prop :=
  ∀ (d m n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Lf Lc ρi σj Bf Bc : ℕ → ℝ) (G M D ρ0 β ρc ε : ℝ)
    (x0 feas : EuclideanSpace ℝ (Fin d))
    (xbar : ℕ → EuclideanSpace ℝ (Fin d)) (S Fseq Cseq : ℕ → ℝ) (R : ℕ → ℕ)
    (γk βk εhatk : ℕ → ℝ) (steps : ℕ),
    (∀ i, i ∈ Finset.Icc 0 m → 0 ≤ Lf i ∧ SmoothHyp (Lf i) (f i)) →
    (∀ j, j ∈ Finset.Icc 1 n → 0 ≤ Lc j ∧ SmoothHyp (Lc j) (c j)) →
    IsCompact X →
    (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) →
    (∀ x ∈ X, |g x| ≤ G ∧ ∃ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ M) →
    (∀ i, i ∈ Finset.Icc 0 m → ∀ x ∈ X, |f i x| ≤ Bf i ∧ ‖fderiv ℝ (f i) x‖ ≤ Bf i) →
    (∀ j, j ∈ Finset.Icc 1 n → ∀ x ∈ X, |c j x| ≤ Bc j ∧ ‖fderiv ℝ (c j) x‖ ≤ Bc j) →
    (∀ i, i ∈ Finset.Icc 0 m → 0 ≤ ρi i ∧ WeakConv (ρi i) (f i)) →
    (∀ j, j ∈ Finset.Icc 1 n → 0 ≤ σj j ∧ WeakConv (σj j) (c j)) →
    ρ0 = ρi 0 →
    ρc = (∑ i ∈ Finset.Icc 1 m, ρi i * Bf i) + (∑ j ∈ Finset.Icc 1 n, σj j * Bc j) →
    (∀ i, i ∈ Finset.Icc 1 m → f i x0 ≤ 0) →
    (∀ j, j ∈ Finset.Icc 1 n → c j x0 = 0) →
    x0 ∈ X →
    (∀ k, βk k = β) →
    (∀ k, γk k = 2 * (ρ0 + β * ρc)) →
    (∀ k, εhatk k = 1 / (k + 1) ^ 2) →
    0 < β →
    0 < ε →
    β = (36 * (Bf 0 + G) + 3 * Real.pi ^ 2 * D) / ε ^ 2 →
    let C3 : ℝ := (2 * ρ0 + 2 * β * ρc) * (4 * (Bf 0 + G) + Real.pi ^ 2 * D / 3)
    let K : ℕ := ⌈max (9 * C3 / ε ^ 2) (Real.pi ^ 2 / (2 * ε))⌉₊
    (∀ y, y ∈ Finset.Icc 1 K → ∃ x, xbar (R K) = x) →
    S (R K) ≤ ε ∧ Fseq (R K) ≤ ε ∧ TildeBound steps ε ∧
      ∃ C : ℝ, 0 ≤ C ∧ (K : ℝ) ≤ C * (1 / ε ^ 4)

end Audit.A3558s11
