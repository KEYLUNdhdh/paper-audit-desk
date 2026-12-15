import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s4

abbrev PlanePt := EuclideanSpace ℝ (Fin 2)
def ProperColouring (c : PlanePt → Fin 4) (V : Set PlanePt) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, dist x y = 1 → c x ≠ c y
def MonoTriple (c : PlanePt → Fin 4) (S : Set PlanePt) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x = c y ∧ c y = c z
def NoMonoTriple (c : PlanePt → Fin 4) (Hs : Set (Set PlanePt)) : Prop :=
  ∀ S ∈ Hs, ¬ MonoTriple c S
def claim_1 : Prop :=
  ∀ (J : Set PlanePt) (Hs : Set (Set PlanePt)) (o : PlanePt) (Lv : Set PlanePt) (f : ZMod 6 → PlanePt),
    J.ncard = 31 →
    Hs.ncard = 13 →
    o ∈ J →
    (∀ p ∈ J, p ∈ Lv ↔ dist p o = 2) →
    Lv.ncard = 6 →
    (∀ i, f i ∈ Lv) →
    (∀ p ∈ Lv, ∃ i, f i = p) →
    Function.Injective f →
    (∀ S ∈ Hs, S ⊆ J ∧ S.ncard = 7) →
    ∀ c : PlanePt → Fin 4, ProperColouring c J → NoMonoTriple c Hs →
      (∀ i, c (f i) = c o) ∨
      (∃ (k : ZMod 6) (s : Fin 4), s ≠ c o ∧
        (∀ i, (i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3) → c (f i) = c o) ∧
        (∀ i, ¬ (i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3) → c (f i) = s)) ∨
      (∃ (k : ZMod 6) (s : Fin 4), s ≠ c o ∧
        (∀ i, (i = k ∨ i = k + 3) → c (f i) = c o) ∧
        (∀ i, ¬ (i = k ∨ i = k + 3) → c (f i) = s))

end Audit.A3024s4
