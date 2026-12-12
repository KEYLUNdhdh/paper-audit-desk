import Mathlib

set_option autoImplicit false

namespace Audit.A2601s11

noncomputable def zeroSet (B : ℝ) : Set ℚ :=
  {θ | ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
    θ = (a : ℚ) / (b : ℚ) ∧ (Nat.totient b : ℝ) ≤ B}

noncomputable def primeLengthsLCM (B : ℝ) : ℕ :=
  sInf {m : ℕ | ∀ b : ℕ, 0 < b → (Nat.totient b : ℝ) ≤ B →
    ∀ p : ℕ, p.Prime → p ∣ b → p - 1 ∣ m}

noncomputable def period (r : ℚ) (B : ℝ) : ℕ :=
  2 * r.den * primeLengthsLCM B

noncomputable def lcmUpTo (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

def natExponent (q : ℚ) : ℕ :=
  q.num.toNat

def arithmeticFactor (r : ℚ) (n : ℕ) (F : Finset ℚ) : ℚ :=
  (Finset.prod F (fun θ => (θ.den : ℚ) ^
    natExponent ((2 * r + 1) * (n : ℚ)))) *
  (Finset.prod F (fun θ =>
    Finset.prod (Finset.range (θ.den + 1)) (fun p =>
      if p.Prime ∧ p ∣ θ.den then
        (p : ℚ) ^ natExponent
          (((2 * r + 1) * (n : ℚ)) / ((p - 1 : ℕ) : ℚ))
      else 1)))

noncomputable def auxiliaryFunction (r : ℚ) (s n : ℕ) (F : Finset ℚ) : RatFunc ℚ :=
  RatFunc.C (arithmeticFactor r n F *
    ((Nat.factorial n : ℚ) ^ (s + 1) /
      ((Nat.factorial (n / r.den) : ℚ) ^
        (r.den * natExponent (2 * r + 1) * F.card)))) *
  (RatFunc.X - RatFunc.C (natExponent (r * (n : ℚ)) : ℚ)) *
  (Finset.prod F (fun θ =>
    Finset.prod (Finset.range (natExponent ((2 * r + 1) * (n : ℚ))))
      (fun j =>
        RatFunc.X - RatFunc.C (natExponent (r * (n : ℚ)) : ℚ) +
          RatFunc.C (j : ℚ) + RatFunc.C θ))) /
  (Finset.prod (Finset.range (n + 1)) (fun j =>
    (RatFunc.X + RatFunc.C (j : ℚ)) ^ (s + 1)))

def rhoZero (s n : ℕ) (a : ℕ → ℕ → ℚ) (θ : ℚ) : ℚ :=
  -∑ k ∈ Finset.range (n + 1),
    ∑ ℓ ∈ Finset.range (k + 1),
      ∑ i ∈ Finset.Icc 1 s, a i k / ((ℓ : ℚ) + θ) ^ (i : ℕ)

def hasPartialFractions (r : ℚ) (s n : ℕ) (F : Finset ℚ)
    (a : ℕ → ℕ → ℚ) : Prop :=
  auxiliaryFunction r s n F =
    ∑ i ∈ Finset.Icc 1 s,
      ∑ k ∈ Finset.range (n + 1),
        RatFunc.C (a i k) /
          (RatFunc.X + RatFunc.C (k : ℚ)) ^ (i : ℕ)

def claim_1 : Prop :=
  ∃ C : ℝ,
    ∀ (r : ℚ) (s : ℕ) (B : ℝ) (n : ℕ) (F : Finset ℚ)
      (a : ℕ → ℕ → ℚ),
      0 < r →
      0 < s →
      Odd s →
      0 < B →
      C < (s : ℝ) →
      C < B →
      (10 * (2 * (r : ℝ) + 1)) * B ^ 2 ≤ (s : ℝ) →
      (∀ θ : ℚ, θ ∈ F ↔ θ ∈ zeroSet B) →
      hasPartialFractions r s n F a →
      0 < n →
      period r B ∣ n →
      ∀ θ : ℚ, θ ∈ zeroSet B →
        ∃ z : ℤ,
          (lcmUpTo (n + 1) : ℚ) ^ (s + 1) * rhoZero s n a θ = (z : ℚ)

end Audit.A2601s11
