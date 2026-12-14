import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s19

def isDirichletMod (n : ℕ) (χ : ℤ → ℂ) : Prop :=
  (∀ a : ℤ, ¬ Nat.Coprime a.natAbs n → χ a = 0) ∧
  (∀ a b : ℤ, a ≡ b [ZMOD (n : ℤ)] → χ a = χ b) ∧
  (∀ a b : ℤ, χ (a * b) = χ a * χ b)
def isPrimitiveMod (n d : ℕ) (χ : ℤ → ℂ) : Prop :=
  isDirichletMod n χ ∧ d = n
def charSum (n e : ℕ) (s : ℤ) (χ : ℤ → ℂ) : ℂ :=
  ∑ a ∈ Finset.filter (fun a : ℕ => (a : ℤ) ≡ s [ZMOD (e : ℤ)])
    (Finset.Icc 1 n), χ (a : ℤ)
def claim_1 : Prop :=
  ∀ (n d e : ℕ) (χ χstar : ℤ → ℂ) (s : ℤ),
    0 < n → d ∣ n → e ∣ n → isDirichletMod n χ →
    isPrimitiveMod d d χstar →
    (∀ a : ℤ, χ a =
      if Nat.Coprime a.natAbs n then χstar a else 0) →
    (charSum n e s χ =
      ∑ a ∈ Finset.filter
        (fun a : ℕ => Nat.Coprime a n ∧ (a : ℤ) ≡ s [ZMOD (e : ℤ)])
        (Finset.Icc 1 n), χstar (a : ℤ)) ∧
    (charSum n e s χ =
      ∑ r ∈ Finset.Icc 1 d, χstar (r : ℤ) *
        ∑ a ∈ Finset.filter
          (fun a : ℕ => Nat.Coprime a n ∧
            (a : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] ∧
            (a : ℤ) ≡ s [ZMOD (e : ℤ)])
          (Finset.Icc 1 n), (1 : ℂ)) ∧
    ((Nat.Coprime s.natAbs e ∧ d ∣ e) →
      (∑ r ∈ Finset.filter
          (fun r : ℕ => Nat.Coprime r d ∧
            (r : ℤ) ≡ s [ZMOD ((Nat.gcd d e : ℕ) : ℤ)])
          (Finset.Icc 1 d), χstar (r : ℤ) *
            ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) *
              (Nat.gcd d e : ℂ)) =
        ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) *
          (Nat.gcd d e : ℂ)) *
          ∑ r ∈ Finset.filter
            (fun r : ℕ => Nat.Coprime r d ∧
              (r : ℤ) ≡ s [ZMOD ((Nat.gcd d e : ℕ) : ℤ)])
            (Finset.Icc 1 d), χstar (r : ℤ)) ∧
      (((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) *
          (Nat.gcd d e : ℂ)) *
          ∑ r ∈ Finset.filter
            (fun r : ℕ => Nat.Coprime r d ∧
              (r : ℤ) ≡ s [ZMOD ((Nat.gcd d e : ℕ) : ℤ)])
            (Finset.Icc 1 d), χstar (r : ℤ) =
        ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) *
          (Nat.gcd d e : ℂ)) * χstar s) ∧
      (charSum n e s χ =
        ((Nat.totient n : ℂ) / (Nat.totient (d * e) : ℂ) *
          (d : ℂ)) * χstar s) ∧
      (charSum n e s χ =
        ((Nat.totient n : ℂ) / (Nat.totient e : ℂ)) * χstar s)) ∧
    (¬ d ∣ e → charSum n e s χ = 0)

end Audit.A3485s19
