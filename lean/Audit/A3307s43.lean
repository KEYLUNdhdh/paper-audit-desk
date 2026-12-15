import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s43

def leftUltraSum {G : Type*} [Group G] (p q : Ultrafilter G) (A : Set G) : Prop :=
  {g : G | {h : G | h * g ∈ A} ∈ q} ∈ p

def rightUltraSum {G : Type*} [Group G] (p q : Ultrafilter G) (A : Set G) : Prop :=
  {g : G | {h : G | g * h ∈ A} ∈ p} ∈ q

def nonPrincipalG {G : Type*} (p : Ultrafilter G) : Prop :=
  ∀ g : G, p ≠ pure g

def prodContains {G : Type*} [Mul G] (B C A : Set G) : Prop :=
  ∀ b ∈ B, ∀ c ∈ C, b * c ∈ A

def infiniteSetG {G : Type*} (B : Set G) : Prop :=
  ¬ B.Finite

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Countable G] (A : Set G),
  (∃ p q : Ultrafilter G, nonPrincipalG p ∧ nonPrincipalG q ∧
    leftUltraSum p q A ∧ rightUltraSum p q A) ↔
  (∃ B C : Set G, infiniteSetG B ∧ infiniteSetG C ∧ prodContains B C A)

end Audit.A3307s43
