import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s10

def Hcode {F : Type*} [Field F] (q k s h : ℕ) (η : F) : Set (F → F) :=
  {f | ∃ a : ℕ → F, f = fun x => (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) + η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}
def CodeEquivalent {F : Type*} [Field F] (C D : Set (F → F)) : Prop :=
  ∃ L1 L2 : F → F, Function.Bijective L1 ∧ Function.Bijective L2 ∧ ∃ ρ : F ≃+* F, D = (fun f => fun x => L1 (ρ (f (ρ.symm (L2 x))))) '' C
def claim_1 : Prop :=
  ∀ (q n k s t g h : ℕ),
    (∃ p m : ℕ, Nat.Prime p ∧ 0 < m ∧ q = p ^ m) →
    0 < n → 0 < k → 0 < s → 0 < t → 0 < g → 0 < h →
    Nat.gcd n s = 1 → Nat.gcd n t = 1 →
    (k = 2 ∨ k = n - 2) →
    ∀ {F : Type*} [Field F] [Fintype F], Fintype.card F = q ^ n →
    ∀ η θ : F,
      η ^ (∑ i ∈ Finset.range n, (q ^ s) ^ i) ≠ (-1 : F) ^ (n * k) →
      θ ^ (∑ i ∈ Finset.range n, (q ^ t) ^ i) ≠ (-1 : F) ^ (n * k) →
      ¬ ((s : ℤ) ≡ (t : ℤ) [ZMOD (n : ℤ)] ∨ (s : ℤ) ≡ -(t : ℤ) [ZMOD (n : ℤ)]) →
      ((η = 0 ∨ θ = 0) ∨ (n ≠ 5 ∧ η ≠ 0 ∧ θ ≠ 0)) →
      ¬ CodeEquivalent (Hcode q k s g η) (Hcode q k t h θ)

end Audit.A3075s10
