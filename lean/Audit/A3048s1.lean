import Mathlib

set_option autoImplicit false

namespace Audit.A3048s1

def hypPoly (a b c d u : ℝ) : ℝ :=
  2 * a ^ 2 * c - 2 * a ^ 2 * u + 4 * a * b * d - 2 * b ^ 2 * c - 2 * b ^ 2 * u - c ^ 2 * u - d ^ 2 * u + u ^ 3

def hypSetH : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  { p | hypPoly p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = 0 }

def toepMat (a b c d u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(u : ℂ), (a : ℂ) - Complex.I * (b : ℂ), (c : ℂ) - Complex.I * (d : ℂ);
     (a : ℂ) + Complex.I * (b : ℂ), (u : ℂ), (a : ℂ) - Complex.I * (b : ℂ);
     (c : ℂ) + Complex.I * (d : ℂ), (a : ℂ) + Complex.I * (b : ℂ), (u : ℂ)]

def coneOplus : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  { p | (toepMat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).IsHermitian ∧
      ∀ v : Fin 3 → ℂ,
        0 ≤ (∑ i, ∑ j, (starRingEnd ℂ (v i)) *
          toepMat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 i j * v j).re }

def claim_1 : Prop :=
  coneOplus = closure (connectedComponentIn hypSetHᶜ (0, 0, 0, 0, 1))

end Audit.A3048s1
