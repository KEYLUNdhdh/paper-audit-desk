import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s4

noncomputable def alphaTerm (l : ℕ) (a b : ℤ) : ℂ :=
  ((a : ℂ) + (b : ℂ) * Complex.sqrt (-(l : ℂ))) / 2

noncomputable def powTerm (p s f h l k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (s - 1) *
    (p : ℂ) ^ ((((s : ℤ) * ((f : ℤ) - (h : ℤ) * (l : ℤ) ^ k)) / 2) : ℤ)

noncomputable def decompTerm (l : ℕ) (a b : ℤ) (n : ℕ) : ℂ :=
  (((alphaTerm l a b) ^ n).re : ℂ) +
    ((((alphaTerm l a b) ^ n).im / Real.sqrt (l : ℝ) : ℝ) : ℂ) *
      Complex.sqrt (-(l : ℂ))

noncomputable def gaussSumK (p : ℕ) {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] (ψ : Kˣ →* ℂ) (k : ℕ) : ℂ := by
  letI : Finite Kˣ :=
    Finite.of_injective (fun u : Kˣ => (u : K)) (fun a b h => Units.ext h)
  letI : Fintype Kˣ := Fintype.ofFinite _
  exact ∑ c : Kˣ, (ψ c) ^ k *
    (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^
      ((Algebra.trace (ZMod p) K (c : K)).val)

def claim_1 : Prop :=
  ∀ (p l lam s f : ℕ) [Fact (Nat.Prime p)] [NeZero p],
    Nat.Prime p → Nat.Prime l → l ≠ 3 → l % 4 = 3 → 0 < lam → 0 < s →
    f = Nat.totient (l ^ lam) / 2 →
    (∀ j : ℕ, ((p : ZMod (l ^ lam)) ^ j = 1 ↔ f ∣ j)) →
    ∀ (K : Type*) [Field K] [Finite K] [Algebra (ZMod p) K],
      Nat.card K = p ^ (f * s) →
      ∀ ψ : Kˣ →* ℂ,
        (∀ c, (ψ c) ^ (l ^ lam) = 1) →
        (∀ d : ℕ, (∀ c, (ψ c) ^ d = 1) → l ^ lam ∣ d) →
        ∃ h : ℕ, ∃ a b : ℤ,
          a ^ 2 + (l : ℤ) * b ^ 2 = 4 * (p : ℤ) ^ h ∧
          a ≡ -2 * (p : ℤ) ^ ((l - 1 + 2 * h) / 4) [ZMOD (l : ℤ)] ∧
          ∀ t : ℕ, 1 ≤ t → t ≤ lam →
            gaussSumK p ψ (lam - t) =
              powTerm p s f h l (lam - t) *
                (alphaTerm l a b) ^ (s * l ^ (lam - t)) ∧
            gaussSumK p ψ (lam - t) =
              powTerm p s f h l (lam - t) *
                decompTerm l a b (s * l ^ (lam - t))

end Audit.A3443s4
