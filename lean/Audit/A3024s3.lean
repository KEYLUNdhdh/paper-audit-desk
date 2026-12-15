import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s3

abbrev PlanePt := EuclideanSpace ℝ (Fin 2)
def ProperColouring (c : PlanePt → Fin 4) (V : Set PlanePt) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, dist x y = 1 → c x ≠ c y
def MonoTriple (c : PlanePt → Fin 4) (S : Set PlanePt) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x = c y ∧ c y = c z
def NoMonoTriple (c : PlanePt → Fin 4) (Hs : Set (Set PlanePt)) : Prop :=
  ∀ S ∈ Hs, ¬ MonoTriple c S
def EquivOutsideBlack (c d : PlanePt → Fin 4) (Black : Set PlanePt) : Prop :=
  ∃ e : Fin 4 ≃ Fin 4, ∀ x, x ∉ Black → d x = e (c x)
def claim_1 : Prop :=
  ∀ (J : Set PlanePt) (Hs : Set (Set PlanePt)) (Black : Set PlanePt),
    J.ncard = 31 →
    Hs.ncard = 13 →
    Black ⊆ J →
    (∀ S ∈ Hs, S ⊆ J ∧ S.ncard = 7) →
    ∃ c1 c2 c3 c4 c5 c6 : PlanePt → Fin 4,
      (∀ c ∈ ({c1, c2, c3, c4, c5, c6} : Set (PlanePt → Fin 4)), ProperColouring c J ∧ NoMonoTriple c Hs) ∧
      ¬ EquivOutsideBlack c1 c2 Black ∧ ¬ EquivOutsideBlack c1 c3 Black ∧
      ¬ EquivOutsideBlack c1 c4 Black ∧ ¬ EquivOutsideBlack c1 c5 Black ∧
      ¬ EquivOutsideBlack c1 c6 Black ∧ ¬ EquivOutsideBlack c2 c3 Black ∧
      ¬ EquivOutsideBlack c2 c4 Black ∧ ¬ EquivOutsideBlack c2 c5 Black ∧
      ¬ EquivOutsideBlack c2 c6 Black ∧ ¬ EquivOutsideBlack c3 c4 Black ∧
      ¬ EquivOutsideBlack c3 c5 Black ∧ ¬ EquivOutsideBlack c3 c6 Black ∧
      ¬ EquivOutsideBlack c4 c5 Black ∧ ¬ EquivOutsideBlack c4 c6 Black ∧
      ¬ EquivOutsideBlack c5 c6 Black ∧
      ∀ c : PlanePt → Fin 4, ProperColouring c J → NoMonoTriple c Hs →
        EquivOutsideBlack c c1 Black ∨ EquivOutsideBlack c c2 Black ∨
        EquivOutsideBlack c c3 Black ∨ EquivOutsideBlack c c4 Black ∨
        EquivOutsideBlack c c5 Black ∨ EquivOutsideBlack c c6 Black

end Audit.A3024s3
