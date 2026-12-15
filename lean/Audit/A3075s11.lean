import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s11

def Hcode {F : Type*} [Field F] (q k s h : ℕ) (η : F) : Set (F → F) :=
  {f | ∃ a : ℕ → F, f = fun x => (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) + η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}
def CodeEquivalent {F : Type*} [Field F] (C D : Set (F → F)) : Prop :=
  ∃ L1 L2 : F → F, Function.Bijective L1 ∧ Function.Bijective L2 ∧ ∃ ρ : F ≃+* F, D = (fun f => fun x => L1 (ρ (f (ρ.symm (L2 x))))) '' C
def claim_1 : Prop :=
  ∀ (q k s t g h : ℕ),
    (∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ q = p ^ m) →
    0 < k → 0 < s → 0 < t → 0 < g → 0 < h →
    Nat.gcd 5 s = 1 → Nat.gcd 5 t = 1 →
    (k = 2 ∨ k = 3) →
    ∀ {F : Type*} [Field F] [Fintype F], Fintype.card F = q ^ 5 →
    ∀ η θ : F, η ≠ 0 → θ ≠ 0 →
      η ^ (∑ i ∈ Finset.range 5, (q ^ s) ^ i) ≠ (-1 : F) ^ (5 * k) →
      θ ^ (∑ i ∈ Finset.range 5, (q ^ t) ^ i) ≠ (-1 : F) ^ (5 * k) →
      ¬ ((s : ℤ) ≡ (t : ℤ) [ZMOD (5 : ℤ)] ∨ (s : ℤ) ≡ -(t : ℤ) [ZMOD (5 : ℤ)]) →
      ¬ CodeEquivalent (Hcode q k s g η) (Hcode q k t h θ)

end Audit.A3075s11
