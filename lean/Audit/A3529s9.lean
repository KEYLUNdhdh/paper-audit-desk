import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3529s9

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
def MinSet {R : Type*} [CommRing R] (I : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ p ∈ I.minimalPrimes}
def claim_1 : Prop :=
  ∀ {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V] [Nonempty V]
    (EdgeIdealOf : Ideal R → SimpleGraph V → Prop) (Leaf : V → Prop)
    (MonoDeg : R → ℕ → Prop)
    (G : SimpleGraph V) (I m : Ideal R) (k : ℕ) (Cyc : Set V),
    EdgeIdealOf I G → G.Connected → m.IsMaximal →
    Set.ncard Cyc = 2 * k + 1 → (∀ v : V, v ∈ Cyc → v ∈ Cyc) →
    (∀ v : V, v ∉ Cyc → Leaf v) →
    ∀ t : ℕ, k + 1 ≤ t →
      AssSet I t = MinSet I ∪ {m} ∧
        ∃ c : R, MonoDeg c (2 * t - 1) ∧ m = colonIdeal (I ^ t) c

end Audit.A3529s9
