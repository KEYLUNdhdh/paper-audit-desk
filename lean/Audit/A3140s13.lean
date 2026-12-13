import Mathlib

set_option autoImplicit false

namespace Audit.A3140s13

noncomputable def trFm (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] (x : K) : ZMod p :=
  Algebra.trace (ZMod p) K x

noncomputable def isQuadraticBent (p m : ℕ) (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (f : K → ZMod p) : Prop :=
  (∃ B : K →ₗ[ZMod p] K →ₗ[ZMod p] ZMod p, ∀ x : K, f x = B x x) ∧
  ∀ lam : K,
    ‖∑ x : K,
        (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^
          (f x - trFm p K (lam * x)).val‖ =
      Real.sqrt ((p ^ m : ℕ) : ℝ)

noncomputable def hgFun (p l : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K]
    (u : ℕ → K) (x : K) : ZMod p :=
  trFm p K
    (∑ i ∈ Finset.range (l + 1), u i * x ^ ((p ^ (2 * i) + 1) / 2))

def claim_1 : Prop :=
  ∀ (p l s : ℕ),
    Nat.Prime p →
    Odd p →
    1 ≤ s →
    s ≤ 2 * l →
    Nat.Coprime s (2 * l + 1) →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
      Fintype.card K = p ^ (2 * l + 1) →
      ∀ (b : ZMod (2 * l + 1) → ℤ) (u : ℕ → K),
        b 0 = 1 →
        (∀ i : ℕ, i < 2 * l + 1 →
          b (((i * s : ℕ) : ZMod (2 * l + 1))) = (-1 : ℤ) ^ i) →
        (∀ i : ℕ, 1 ≤ i → i ≤ l →
          b ((i : ZMod (2 * l + 1))) = b (-(i : ZMod (2 * l + 1)))) →
        u 0 = (((p + 1) / 2 : ℕ) : K) →
        (∀ i : ℕ, 1 ≤ i → i ≤ l →
          u i = (b (((2 * i : ℕ) : ZMod (2 * l + 1))) : K)) →
        isQuadraticBent p (2 * l + 1) K (fun x : K => hgFun p l K u (x ^ 2))

end Audit.A3140s13
