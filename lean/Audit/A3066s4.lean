import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s4

structure Group where
  baseRate : ℝ
  baseRate_pos : 0 < baseRate
  baseRate_lt_one : baseRate < 1

structure Classifier where
  falsePositive : ℝ
  falseNegative : ℝ

def PerfectlyCalibrated (G : Group) (h : Classifier) : Prop :=
  h.falseNegative * G.baseRate = (1 - G.baseRate) * h.falsePositive

def claim_1 : Prop :=
  ∀ (groups : Fin 2 → Group) (t : Fin 2),
    let G := groups t
    ∀ (hStar : Classifier) (h : Classifier),
      PerfectlyCalibrated G hStar →
        hStar.falseNegative = ((1 - G.baseRate) / G.baseRate) * h.falsePositive

end Audit.A3066s4
