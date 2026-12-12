import Mathlib

set_option autoImplicit false

namespace Audit.A2670s2

noncomputable def zwObjective {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (Dw : E →ₗ[ℝ] G) (μ : ℝ) (xNext : E) (gamma2 : E) (gamma3 : G)
    (f : G) (z : E) : ℝ :=
  @inner ℝ E _ gamma2 (xNext - z) + @inner ℝ G _ gamma3 (Dw z - f) +
    (μ / 2) * (‖xNext - z‖ ^ 2 + ‖Dw z - f‖ ^ 2)

def claim_1 : Prop :=
  ∀ (E G : Type) [NormedAddCommGroup E],
    ∀ [InnerProductSpace ℝ E],
    ∀ [FiniteDimensional ℝ E],
    ∀ [NormedAddCommGroup G],
    ∀ [InnerProductSpace ℝ G],
    ∀ [FiniteDimensional ℝ G],
    ∀ (Dw : E →ₗ[ℝ] G) (DwStar : G →ₗ[ℝ] E),
    (∀ x : E, ∀ y : G, @inner ℝ G _ (Dw x) y = @inner ℝ E _ x (DwStar y)) →
    ∀ (μ : ℝ) (k : ℕ) (Xseq : ℕ → E) (Gamma2seq : ℕ → E)
        (Gamma3seq : ℕ → G) (Fseq : ℕ → G) (Znext : E),
      0 < μ →
      (∀ z : E,
        zwObjective Dw μ (Xseq (k + 1)) (Gamma2seq k) (Gamma3seq k)
          (Fseq k) Znext ≤
        zwObjective Dw μ (Xseq (k + 1)) (Gamma2seq k) (Gamma3seq k)
          (Fseq k) z) →
      μ • Znext + μ • DwStar (Dw Znext) =
        μ • Xseq (k + 1) + μ • DwStar (Fseq k) + Gamma2seq k -
          DwStar (Gamma3seq k)

end Audit.A2670s2
