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
    0 < n → 0 < e → d ∣ n → e ∣ n → isDirichletMod n χ →
    isPrimitiveMod d d χstar →
    (∀ a : ℤ, χ a =
      if Nat.Coprime a.natAbs n then χstar a else 0) →
    charSum n e s χ =
      if d ∣ e ∧ Nat.Coprime s.natAbs e then
        ((Nat.totient n : ℂ) / (Nat.totient e : ℂ)) * χstar s
      else 0

end Audit.A3485s19
