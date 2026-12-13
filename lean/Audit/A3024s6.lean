import Mathlib

set_option autoImplicit false

namespace Audit.A3024s6

noncomputable def distPt (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

noncomputable def rotAroundPt (a : ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 + Real.cos t * (p.1 - a.1) - Real.sin t * (p.2 - a.2),
   a.2 + Real.sin t * (p.1 - a.1) + Real.cos t * (p.2 - a.2))

noncomputable def hPt (v : Fin 7) : ℝ × ℝ :=
  if v = 0 then (0, 0)
  else if v = 1 then (1, 0)
  else if v = 2 then (1 / 2, Real.sqrt 3 / 2)
  else if v = 3 then (-1 / 2, Real.sqrt 3 / 2)
  else if v = 4 then (-1, 0)
  else if v = 5 then (-1 / 2, -Real.sqrt 3 / 2)
  else (1 / 2, -Real.sqrt 3 / 2)

def claim_1 : Prop :=
  ∃ pts : Fin 121 → ℝ × ℝ, Function.Injective pts ∧
  ∃ copies : Fin 52 → Fin 7 → Fin 121,
    (∀ k : Fin 52, Function.Injective (copies k)) ∧
    (∀ k : Fin 52, ∀ u v : Fin 7,
      distPt (pts (copies k u)) (pts (copies k v)) = distPt (hPt u) (hPt v)) ∧
    ∃ a b b' : Fin 121,
      pts b' = rotAroundPt (pts a) (2 * Real.arcsin (1 / 8)) (pts b) ∧
      distPt (pts b) (pts b') = 1 ∧
      ∀ c : Fin 121 → Fin 4,
        (∀ x y : Fin 121, distPt (pts x) (pts y) = 1 → c x ≠ c y) →
        ∃ k : Fin 52, ∃ u v w : Fin 7, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
          c (copies k u) = c (copies k v) ∧ c (copies k v) = c (copies k w)

end Audit.A3024s6
