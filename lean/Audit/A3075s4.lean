import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s4

def Hcode (q s k h : ℕ) (Fn : Type) [Field Fn] (η : Fn) : Set (Fn → Fn) :=
  { f | ∃ a : ℕ → Fn,
      f = fun x => (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) +
        η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k)) }

def DualHcode (q s k h n : ℕ) (Fn : Type) [Field Fn] (η : Fn) : Set (Fn → Fn) :=
  { f | ∃ b : ℕ → Fn,
      f = fun x => b 0 * x - η⁻¹ * (b 0) ^ (q ^ h) * x ^ (q ^ (s * k)) +
        ∑ i ∈ Finset.Ico (k + 1) n, b i * x ^ (q ^ (s * i)) }

def CodeEquiv (Fq Fn : Type) [Field Fq] [Field Fn]
    (C₁ C₂ : Set (Fn → Fn)) : Prop :=
  ∃ L₁ L₂ : Fn → Fn, Function.Bijective L₁ ∧ Function.Bijective L₂ ∧
    ∃ ρ : Fq ≃+* Fq, C₂ = (fun f => L₁ ∘ f ∘ L₂) '' C₁

def claim_1 : Prop :=
  ∀ (q n k s h : ℕ) (Fq Fn Fqs Fsn : Type)
    [Field Fq] [Field Fn] [Field Fqs] [Field Fsn]
    [Fintype Fq] [Fintype Fn] [Fintype Fqs] [Fintype Fsn]
    [Algebra Fq Fn] [Algebra Fqs Fsn] [Algebra Fn Fsn] [Algebra Fq Fsn]
    [IsScalarTower Fq Fn Fsn],
    IsPrimePow q → 0 < n → 0 < k → 0 < s → 0 < h →
    Nat.gcd n s = 1 → k < n →
    Fintype.card Fq = q → Fintype.card Fqs = q ^ s →
    Fintype.card Fn = q ^ n → Fintype.card Fsn = q ^ (s * n) →
    ∀ η : Fn, η ≠ 0 →
      η ^ (∑ i ∈ Finset.range n, (q ^ s) ^ i) ≠ (-1) ^ (n * k) →
      (-η) ^ (∑ i ∈ Finset.range n, (q ^ s) ^ i) ≠ (-1) ^ (n * (n - k)) →
      CodeEquiv Fq Fn (DualHcode q s k h n Fn η) (Hcode q s (n - k) (n - h) Fn (-η))

end Audit.A3075s4
