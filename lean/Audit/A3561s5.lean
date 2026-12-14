import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s5

def colonIdeal {R : Type*} [CommRing R] (J : Ideal R) (c : R) : Ideal R where
  carrier := {r | r * c ∈ J}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [add_mul]
    exact J.add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq, zero_mul]
    exact J.zero_mem
  smul_mem' := by
    intro r a ha
    simp only [Set.mem_setOf_eq, smul_eq_mul] at ha ⊢
    rw [mul_assoc]
    exact J.mul_mem_left r ha
def AssSet {R : Type*} [CommRing R] (I : Ideal R) (t : ℕ) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ c : R, p = colonIdeal (I ^ t) c}
def AssQuotient {R : Type*} [CommRing R] (I : Ideal R) (t : ℕ) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ c : R, c ∈ I ^ (t - 1) ∧ p = colonIdeal (I ^ t) c}
def claim_1 : Prop :=
  ∀ {R : Type*} [CommRing R] (Mono : Ideal R → Prop) (I : Ideal R),
    Mono I → ∀ t : ℕ, 1 ≤ t → AssQuotient I t = AssSet I t

end Audit.A3561s5
