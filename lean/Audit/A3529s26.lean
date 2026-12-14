import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3529s26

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
def NormallyTorsionFree {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  (∀ i : ℕ, 1 ≤ i → AssSet I i ⊆ AssSet I 1) ∧ I ≠ ⊤
def claim_1 : Prop :=
  ∀ {R : Type*} [CommRing R]
    (SqMono : Ideal R → Prop) (ProperMinorNTF : Ideal R → Prop)
    (Packing : Ideal R → Prop) (Unmixed : Ideal R → Prop)
    (I m : Ideal R) (β1 : ℕ),
    SqMono I → ProperMinorNTF I → m.IsMaximal →
    ((∀ t : ℕ, t ≤ β1 → m ∉ AssSet I t) ∧
      (¬ Packing I → m ∈ AssSet I (β1 + 1)) ∧
      (Unmixed I ∧ Packing I → NormallyTorsionFree I))

end Audit.A3529s26
