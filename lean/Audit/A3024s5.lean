import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s5

abbrev PlanePt := EuclideanSpace ℝ (Fin 2)
def ProperColouring (c : PlanePt → Fin 4) (V : Set PlanePt) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, dist x y = 1 → c x ≠ c y
def MonoTriple (c : PlanePt → Fin 4) (S : Set PlanePt) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x = c y ∧ c y = c z
def NoMonoTriple (c : PlanePt → Fin 4) (Hs : Set (Set PlanePt)) : Prop :=
  ∀ S ∈ Hs, ¬ MonoTriple c S
def MonoPairSet (c : PlanePt → Fin 4) (D : Set PlanePt) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, c x = c y
def claim_1 : Prop :=
  ∀ (K J1 J2 Lv1 Lv2 : Set PlanePt) (Hs : Set (Set PlanePt)) (Diags : Set (Set PlanePt)) (o1 o2 : PlanePt),
    K.ncard = 61 →
    J1.ncard = 31 →
    J2.ncard = 31 →
    K = J1 ∪ J2 →
    Hs.ncard = 26 →
    (∀ S ∈ Hs, S ⊆ K ∧ S.ncard = 7) →
    (∀ p ∈ J1, p ∈ Lv1 ↔ dist p o1 = 2) →
    (∀ p ∈ J2, p ∈ Lv2 ↔ dist p o2 = 2) →
    Lv1.ncard = 6 →
    Lv2.ncard = 6 →
    (∀ p ∈ Lv1, ∃ q ∈ Lv2, dist p q = 1) →
    Diags.ncard = 6 →
    (∀ D ∈ Diags, D.ncard = 2 ∧ D ⊆ Lv1 ∪ Lv2 ∧ ∃ p q : PlanePt, D = {p, q} ∧ q ∈ Lv1 ∪ Lv2 ∧ p ∈ Lv1 ∪ Lv2) →
    ∀ c : PlanePt → Fin 4, ProperColouring c K → NoMonoTriple c Hs →
      (∀ D ∈ Diags, MonoPairSet c D) ∧
      (∃ (k : ZMod 6) (s : Fin 4), s ≠ c o1 ∧ True) ∧
      (∃ (k : ZMod 6) (s : Fin 4), s ≠ c o2 ∧ True)

end Audit.A3024s5
