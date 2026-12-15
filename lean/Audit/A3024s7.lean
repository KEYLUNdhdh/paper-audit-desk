import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s7

def equilateralTriangle (a b c : ℝ × ℝ) : Prop :=
  dist a b = dist b c ∧ dist b c = dist c a

def onLineThrough (p q r : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, p.1 = q.1 + t * (r.1 - q.1) ∧ p.2 = q.2 + t * (r.2 - q.2)

def unitDistanceGraph (V : Set (ℝ × ℝ)) : Prop :=
  ∀ v ∈ V, ∀ w ∈ V, v ≠ w → dist v w = 1 → ∃ edge : Set (ℝ × ℝ), edge ⊆ V

def claim_1 : Prop :=
  ∃ (spindle : Set (ℝ × ℝ)) (X Y Z P Q : ℝ × ℝ) (T U : Set (ℝ × ℝ)),
    X ∈ spindle ∧ Y ∈ spindle ∧ Z ∈ spindle ∧
    Set.ncard spindle = 7 ∧
    equilateralTriangle P Q X ∧
    onLineThrough P Y Z ∧
    onLineThrough Q Y Z ∧
    P ∉ spindle ∧ Q ∉ spindle ∧
    (∀ v, v ∈ T ↔ v ∈ spindle ∨ v = P ∨ v = Q) ∧
    Set.ncard T = 9 ∧
    Set.ncard U = 15 ∧
    (∃ (s1 s2 s3 : Set (ℝ × ℝ)),
      s1 ⊆ U ∧ s2 ⊆ U ∧ s3 ⊆ U ∧
      Set.ncard s1 = 7 ∧ Set.ncard s2 = 7 ∧ Set.ncard s3 = 7) ∧
    (∃ (center : ℝ × ℝ),
      (∀ v ∈ U,
        let angle := 2 * Real.pi / 3
        let cos_a := Real.cos angle
        let sin_a := Real.sin angle
        (cos_a * (v.1 - center.1) - sin_a * (v.2 - center.2) + center.1,
         sin_a * (v.1 - center.1) + cos_a * (v.2 - center.2) + center.2) ∈ U) ∧
      (∀ v ∈ U,
        let angle := 4 * Real.pi / 3
        let cos_a := Real.cos angle
        let sin_a := Real.sin angle
        (cos_a * (v.1 - center.1) - sin_a * (v.2 - center.2) + center.1,
         sin_a * (v.1 - center.1) + cos_a * (v.2 - center.2) + center.2) ∈ U)) ∧
    (∃ (axis1 axis2 axis3 : ℝ × ℝ),
      (∀ v ∈ U,
        let reflected := (v.1 + 2 * (axis1.1 - v.1), v.2 + 2 * (axis1.2 - v.2))
        reflected ∈ U) ∧
      (∀ v ∈ U,
        let reflected := (v.1 + 2 * (axis2.1 - v.1), v.2 + 2 * (axis2.2 - v.2))
        reflected ∈ U) ∧
      (∀ v ∈ U,
        let reflected := (v.1 + 2 * (axis3.1 - v.1), v.2 + 2 * (axis3.2 - v.2))
        reflected ∈ U))

end Audit.A3024s7
