import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s2

def inD0 {K : Type} [Field K] (ω : Kˣ) (l : ℕ) (y : K) : Prop :=
  ∃ k : ℕ, ((ω ^ (l * k) : Kˣ) : K) = y

def cycloF (K : Type) [Field K] (q l : ℕ) (u x : K) : K :=
  x * ((∑ i ∈ Finset.Icc 1 (l - 1), x ^ (((q - 1) / l) * i)) + u)

def claim_1 : Prop :=
  ∀ (p m l : ℕ), p.Prime → 1 < l → l ∣ (p ^ m - 1) →
    ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
      Fintype.card K = p ^ m →
      ∀ (ω : Kˣ), (∀ z : Kˣ, ∃ k : ℕ, ω ^ k = z) →
        ∀ (u : K), u ≠ 1 → u ≠ (1 - (l : K)) →
          ∀ (c : K), c ≠ 1 →
            ((inD0 ω l (1 - (l : K) / ((1 - c) * (u + (l : K) - 1))) ∧
              inD0 ω l (1 + (l : K) / ((1 - c) * (u - 1)))) ∨
             (inD0 ω l (1 + c * (l : K) / ((1 - c) * (u + (l : K) - 1))) ∧
              inD0 ω l (1 - c * (l : K) / ((1 - c) * (u - 1))))) →
            ∀ (a b : K),
              Nat.card {x : K // cycloF K (p ^ m) l u (x + a) - c * cycloF K (p ^ m) l u x = b} ≤ 2

end Audit.A3475s2
