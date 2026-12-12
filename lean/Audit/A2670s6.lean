import Mathlib

set_option autoImplicit false

namespace Audit.A2670s6

noncomputable def objN {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β μ : ℝ) (Γ D N : E) : ℝ :=
  β * ‖N‖ ^ 2 + @inner ℝ E _ Γ (D - N) + (μ / 2) * ‖D - N‖ ^ 2

noncomputable def centerPoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β μ : ℝ) (D C : E) : E :=
  (μ + 2 * β)⁻¹ • (μ • D + C)

noncomputable def completedObj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β μ : ℝ) (Γ D N : E) : ℝ :=
  (β + μ / 2) * ‖N - centerPoint β μ D Γ‖ ^ 2

noncomputable def constTerm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β μ : ℝ) (Γ D : E) : ℝ :=
  @inner ℝ E _ Γ D + (μ / 2) * ‖D‖ ^ 2
    - (β + μ / 2) * ‖centerPoint β μ D Γ‖ ^ 2

def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (Ys : E) (Xseq Sseq Gseq Mseq : ℕ → E) (β μ : ℝ),
    0 < μ → 0 ≤ β →
    (∀ N : E,
      objN β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N =
        completedObj β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N
          + constTerm β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1))) ∧
    (∀ N : E,
      (∀ N' : E,
        objN β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N ≤
          objN β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N') ↔
      (∀ N' : E,
        completedObj β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N ≤
          completedObj β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N')) ∧
    (∀ N' : E,
      objN β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1))
          (centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k)) ≤
        objN β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N') ∧
    (∀ N : E,
      (∀ N' : E,
        objN β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N ≤
          objN β μ (Gseq k) (Ys - Xseq (k + 1) - Sseq (k + 1)) N') →
      N = centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Gseq k)) ∧
    (∃ Nupd : E,
      Nupd = centerPoint β μ (Ys - Xseq (k + 1) - Sseq (k + 1)) (Mseq k))

end Audit.A2670s6
