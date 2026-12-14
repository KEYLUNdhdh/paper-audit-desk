import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s11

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
  ∀ {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V] [Nonempty V]
    (CoversIdeal : Ideal R → Prop) (CritChromatic : Ideal R → ℕ → Prop)
    (PerfectGraph : SimpleGraph V → Prop) (InducedClique : Ideal R → ℕ → Prop)
    (I : Ideal R) (p : Ideal R) (d : ℕ) (G : SimpleGraph V),
    CoversIdeal I → CritChromatic p (d + 1) →
      ((p ∈ AssSet I d ∧ ∀ t : ℕ, t ≤ d - 1 → p ∉ AssSet I t) ∧
        (PerfectGraph G → ∀ (q : Ideal R) (t : ℕ),
          q ∈ AssSet I t ↔ ∃ s : ℕ, s ≤ t + 1 ∧ InducedClique q s))

end Audit.A3561s11
