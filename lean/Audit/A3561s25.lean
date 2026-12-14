import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s25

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
def ResultsHold {R : Type*} [CommRing R] (I : Ideal R)
    (AssStar : ℕ → Set (Ideal R)) (N n s k : ℕ) (Unique : Prop) : Prop :=
  (AssSet I N = MinSet I ∪ AssStar N) ∧
    ((N : ℤ) ≤ (n : ℤ) - (k : ℤ) - (s : ℤ)) ∧
    (Unique → (∀ t : ℕ, AssSet I t = MinSet I ∪ AssStar t) ∧
      ∀ t : ℕ, AssSet I t ⊆ AssSet I (t + 1)) ∧
    (∀ (p : Ideal R), p ∈ AssSet I N → ∀ N0 : ℕ, 0 < N0 → p ∈ AssStar N0 →
      (∀ m : ℕ, 0 < m → m < N0 → p ∉ AssStar m) →
      ∀ t : ℕ, N0 ≤ t → p ∈ AssSet I t)
def claim_1 : Prop :=
  ∀ {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V] [Nonempty V]
    (PurePowerIdeal : Ideal R → Prop) (EdgeIdealOf : Ideal R → SimpleGraph V → Prop)
    (ProducedFromCor : Ideal R → (ℕ → Set (Ideal R)) → Prop)
    (G : SimpleGraph V) (I I1 I2 : Ideal R) (AssStar : ℕ → Set (Ideal R))
    (N n s k : ℕ) (Unique : Prop),
    I = I1 + I2 → EdgeIdealOf I2 G → PurePowerIdeal I1 →
    ProducedFromCor I AssStar →
    (∀ t : ℕ, N ≤ t → AssSet I t = AssSet I N) →
    (∀ m : ℕ, m < N → ¬ ∀ t : ℕ, m ≤ t → AssSet I t = AssSet I m) →
    ResultsHold I AssStar N n s k Unique

end Audit.A3561s25
