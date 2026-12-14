import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s10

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
def claim_1 : Prop :=
  ∀ {R S1 S2 : Type*} [CommRing R] [CommRing S1] [CommRing S2]
    (f1 : S1 →+* R) (f2 : S2 →+* R)
    (SqMono : Ideal R → Prop) (I : Ideal R) (I1 : Ideal S1) (I2 : Ideal S2),
    SqMono I → I = I1.map f1 + I2.map f2 → ∀ (t : ℕ) (p : Ideal R),
      p ∈ AssSet I t ↔ ∃ (t1 t2 : ℕ) (p1 : Ideal S1) (p2 : Ideal S2),
        (t1 - 1) + (t2 - 1) = t - 1 ∧ p1 ∈ AssSet I1 t1 ∧ p2 ∈ AssSet I2 t2 ∧
          p = p1.map f1 + p2.map f2

end Audit.A3561s10
