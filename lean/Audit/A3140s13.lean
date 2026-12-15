import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s13

noncomputable def trG (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] (x : K) : ZMod p :=
  Algebra.trace (ZMod p) K x

noncomputable def omegaP (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))

noncomputable def hgFunction (p ℓ : ℕ) [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (u : ℕ → K) (x : K) : ZMod p :=
  trG p (∑ i ∈ Finset.range (ℓ + 1), u i * x ^ ((p ^ (2 * i) + 1) / 2))

def isQuadraticBent (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (Q : K → ZMod p) : Prop :=
  (∀ x y z : K,
    Q (x + y + z) - Q (x + z) - Q (y + z) + Q z =
      Q (x + y) - Q x - Q y + Q 0) ∧
  (∀ (c : ZMod p) (x : K),
    Q (algebraMap (ZMod p) K c * x) = c ^ 2 * Q x) ∧
  (∀ lam : K,
    Complex.normSq (∑ x : K,
      omegaP p ^ (Q x - trG p (lam * x)).val) = (Fintype.card K : ℝ))

def claim_1 : Prop :=
  ∀ (p ℓ s : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (b : ℕ → ℤ) (u : ℕ → K),
    p.Prime → Odd p → 0 < 2 * ℓ + 1 → 1 ≤ s → s ≤ 2 * ℓ →
    Nat.Coprime s (2 * ℓ + 1) →
    Fintype.card K = p ^ (2 * ℓ + 1) →
    b 0 = 1 →
    (∀ i : ℕ, b ((i * s) % (2 * ℓ + 1)) = (-1) ^ i) →
    (∀ i : ℕ, 1 ≤ i → i ≤ ℓ → b i = b (2 * ℓ + 1 - i)) →
    u 0 = algebraMap (ZMod p) K (((p : ZMod p) + 1) / 2) →
    (∀ i : ℕ, 1 ≤ i → i ≤ ℓ →
      u i = algebraMap (ZMod p) K ((b (2 * i) : ℤ) : ZMod p)) →
    isQuadraticBent p (fun x : K => hgFunction p ℓ u (x ^ 2))

end Audit.A3140s13
