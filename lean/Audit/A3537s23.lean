import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s23

noncomputable def hammingWeightQ3 {F : Type} [Field F] (n : ℕ) (c : F)
    (x : Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) : ℕ :=
  ((Quotient.out x : Polynomial F) %ₘ (Polynomial.X ^ n - Polynomial.C c)).support.card

def nIsometric3 {F : Type} [Field F] (n : ℕ) (lam mu : Fˣ) : Prop :=
  ∃ f : (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C (mu : F)}) ≃ₐ[F]
      (Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C (lam : F)}),
    ∀ x y, hammingWeightQ3 n (lam : F) (f x - f y) = hammingWeightQ3 n (mu : F) (x - y)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ 4 →
    Nat.card {c : Set Fˣ // ∃ lam : Fˣ, c = {mu : Fˣ | nIsometric3 20 lam mu}} = 3

end Audit.A3537s23
