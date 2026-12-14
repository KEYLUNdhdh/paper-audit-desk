import Mathlib

set_option autoImplicit false

namespace Audit.A3307s4

open Filter Topology
def setSub (A : Set ℕ) (n : ℕ) : Set ℕ :=
  {m : ℕ | m + n ∈ A}
def ultraSub (A : Set ℕ) (p : Ultrafilter ℕ) : Set ℕ :=
  {n : ℕ | setSub A n ∈ p}
def ultraAddMem (p q : Ultrafilter ℕ) (A : Set ℕ) : Prop :=
  ultraSub A q ∈ p
def IsPrincipal (p : Ultrafilter ℕ) (n : ℕ) : Prop :=
  ∀ A : Set ℕ, A ∈ p ↔ n ∈ A
def IsNonprincipal (p : Ultrafilter ℕ) : Prop :=
  ∀ n : ℕ, ¬ IsPrincipal p n
def sumSet (B C : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ b ∈ B, ∃ c ∈ C, b + c = x}
def claim_1 : Prop :=
  ∀ A : Set ℕ, (∃ p q : Ultrafilter ℕ, IsNonprincipal p ∧ IsNonprincipal q ∧ ultraAddMem p q A ∧ ultraAddMem q p A) ↔
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ sumSet B C ⊆ A

end Audit.A3307s4
