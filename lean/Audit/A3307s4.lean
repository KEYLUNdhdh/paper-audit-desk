import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s4

def ultraSumNat (p q : Ultrafilter ℕ) (A : Set ℕ) : Prop :=
  {n : ℕ | {m : ℕ | n + m ∈ A} ∈ q} ∈ p

def nonPrincipal (p : Ultrafilter ℕ) : Prop :=
  ∀ n : ℕ, p ≠ pure n

def sumsetContains {G : Type*} [Add G] (B C A : Set G) : Prop :=
  ∀ b ∈ B, ∀ c ∈ C, b + c ∈ A

def infiniteSet (B : Set ℕ) : Prop :=
  ¬ B.Finite

def claim_1 : Prop :=
  ∀ A : Set ℕ,
  (∃ p q : Ultrafilter ℕ, nonPrincipal p ∧ nonPrincipal q ∧
    ultraSumNat p q A ∧ ultraSumNat q p A) ↔
  (∃ B C : Set ℕ, infiniteSet B ∧ infiniteSet C ∧ sumsetContains B C A)

end Audit.A3307s4
