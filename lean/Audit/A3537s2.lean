import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s2

noncomputable def hammingWeightQ1 {F : Type} [Field F] (n : ℕ) (c : F)
    (x : Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) : ℕ :=
  ((Quotient.out x : Polynomial F) %ₘ (Polynomial.X ^ n - Polynomial.C c)).support.card

def isIsometryMap1 {F : Type} [Field F] (n : ℕ) (c d : F)
    (f : (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) →
      (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C d})) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, f (x * y) = f x * f y) ∧
  (∀ r : F, f (algebraMap F _ r) = algebraMap F _ r) ∧ Function.Bijective f ∧
  ∀ x y, hammingWeightQ1 n d (f x - f y) = hammingWeightQ1 n c (x - y)

def nIsometric1 {F : Type} [Field F] (n : ℕ) (lam mu : Fˣ) : Prop :=
  ∃ f : (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C (mu : F)}) ≃ₐ[F]
      (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C (lam : F)}),
    ∀ x y, hammingWeightQ1 n (lam : F) (f x - f y) = hammingWeightQ1 n (mu : F) (x - y)

noncomputable def substMap1 {F : Type} [Field F] (n : ℕ) (a c d : F)
    (x : Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) :
    Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C d} :=
  Ideal.Quotient.mk _ ((Quotient.out x : Polynomial F).comp (Polynomial.C a * Polynomial.X))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : Fˣ) (n : ℕ),
    orderOf ξ = Fintype.card F - 1 → 0 < n →
    (∀ lam mu : Fˣ,
      (nIsometric1 n lam mu ↔
        Subgroup.closure ({lam, ξ ^ n} : Set Fˣ) = Subgroup.closure ({mu, ξ ^ n} : Set Fˣ)) ∧
      (nIsometric1 n lam mu ↔
        ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.gcd k n = 1 ∧ ∃ a : Fˣ,
          a ^ n * lam = mu ^ k ∧
          isIsometryMap1 n ((mu : F) ^ k) (lam : F) (substMap1 n (a : F) ((mu : F) ^ k) (lam : F)))) ∧
    Nat.card {c : Set Fˣ // ∃ lam : Fˣ, c = {mu : Fˣ | nIsometric1 n lam mu}} =
      (Nat.gcd n (Fintype.card F - 1)).divisors.card

end Audit.A3537s2
