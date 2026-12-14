import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s24

noncomputable def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N K i k r : ℕ) (β μ δ σ η : ℝ)
    (fi : ℕ → E → ℝ) (fglob : E → ℝ)
    (gradFi : ℕ → E → E) (gradF : E → E)
    (hessFi : ℕ → E → (E →L[ℝ] E)) (hessF : E → (E →L[ℝ] E))
    (Evar : ℕ → E → ℝ) (Eg : ℕ → E → E)
    (Ai : ℕ → (E →L[ℝ] E)) (Aop : E →L[ℝ] E)
    (xiStar : ℕ → E) (xStar : E) (xPrevRound : E)
    (yPrev : E) (EyPrev : E) (EyCur : E)
    (EfCur EfPrev EnCur EnPrev EnGradPrev : ℝ)
    (nonconvex generalConvex : Prop),
    (∀ (j : ℕ) (x y : E), ‖gradFi j x - gradFi j y‖ ≤ β * ‖x - y‖) →
    (∀ (j : ℕ) (x : E), Evar j x ≤ σ ^ 2) →
    (∀ (j : ℕ) (x : E), Eg j x = gradFi j x) →
    (∀ (j : ℕ) (x : E), ‖hessFi j x - hessF x‖ ≤ δ) →
    (∀ (j : ℕ) (x v : E), -δ * ‖v‖ ^ 2 ≤ @inner ℝ E _ v (hessFi j x v)) →
    (∀ (j : ℕ) (x : E), fi j x - fi j (xiStar j) =
      (1 / 2 : ℝ) * @inner ℝ E _ (x - xiStar j) (Ai j (x - xiStar j))) →
    (∀ x : E, fglob x - fglob xStar =
      (1 / 2 : ℝ) * @inner ℝ E _ (x - xStar) (Aop (x - xStar))) →
    EyCur = yPrev - η • (Aop (yPrev - xStar)) - η • ((Ai i - Aop) (yPrev - xPrevRound)) →
    ((nonconvex ∨ generalConvex) → μ = 0) →
    η ≤ min (1 / (10 * β)) (min (1 / (22 * δ * (K : ℝ))) (1 / (μ * (K : ℝ)))) →
    ((EfCur - fglob xStar + δ * (1 + 1 / (K : ℝ)) ^ (K - k) * EnCur) ≤
      (1 - μ * η / 6) * (EfPrev - fglob xStar + δ * (1 + 1 / (K : ℝ)) ^ (K - (k - 1)) * EnPrev)
        - (η / 6) * EnGradPrev + 7 * β * η ^ 2 * σ ^ 2) ∧
    ((fglob EyCur - fglob xStar + δ * (1 + 1 / (K : ℝ)) ^ (K - k) * ‖EyCur - xPrevRound‖ ^ 2) ≤
      (1 - μ * η / 6) * (fglob EyPrev - fglob xStar + δ * (1 + 1 / (K : ℝ)) ^ (K - (k - 1)) * ‖EyPrev - xPrevRound‖ ^ 2)
        - (η / 6) * ‖gradF EyPrev‖ ^ 2)

end Audit.A3673s24
