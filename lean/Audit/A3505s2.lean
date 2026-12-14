import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3505s2

noncomputable def hammingWeightQ2 {F : Type} [Field F] (n : ℕ) (c : F)
    (x : Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) : ℕ :=
  ((Quotient.out x : Polynomial F) %ₘ (Polynomial.X ^ n - Polynomial.C c)).support.card

def isIsometryMap2 {F : Type} [Field F] (n : ℕ) (c d : F)
    (f : (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) →
      (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C d})) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, f (x * y) = f x * f y) ∧
  (∀ r : F, f (algebraMap F _ r) = algebraMap F _ r) ∧ Function.Bijective f ∧
  ∀ x y, hammingWeightQ2 n d (f x - f y) = hammingWeightQ2 n c (x - y)

noncomputable def substMap2 {F : Type} [Field F] (n : ℕ) (a c d : F)
    (x : Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) :
    Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C d} :=
  Ideal.Quotient.mk _ ((Quotient.out x : Polynomial F).comp (Polynomial.C a * Polynomial.X))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : Fˣ) (n : ℕ),
    orderOf ξ = Fintype.card F - 1 → 0 < n →
    ∀ lam mu : Fˣ,
      Subgroup.closure ({lam, ξ ^ n} : Set Fˣ) = Subgroup.closure ({mu, ξ ^ n} : Set Fˣ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.gcd k n = 1 ∧ ∃ a : Fˣ,
        a ^ n * lam = mu ^ k ∧
        isIsometryMap2 n ((mu : F) ^ k) (lam : F) (substMap2 n (a : F) ((mu : F) ^ k) (lam : F))

end Audit.A3505s2
