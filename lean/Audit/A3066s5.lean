import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s5

structure Group where
  baseRate : ℝ
  baseRate_pos : 0 < baseRate
  baseRate_lt_one : baseRate < 1

structure Classifier where
  falsePositive : ℝ
  falseNegative : ℝ

structure CostFunction where
  falsePositiveWeight : ℝ
  falseNegativeWeight : ℝ
  falsePositiveWeight_nonnegative : 0 ≤ falsePositiveWeight
  falseNegativeWeight_nonnegative : 0 ≤ falseNegativeWeight
  some_weight_positive : falsePositiveWeight ≠ 0 ∨ falseNegativeWeight ≠ 0

def cost (c : CostFunction) (h : Classifier) : ℝ :=
  c.falsePositiveWeight * h.falsePositive +
    c.falseNegativeWeight * h.falseNegative

def trivialClassifier (μ : ℝ) : Classifier :=
  { falsePositive := μ, falseNegative := 1 - μ }

def PerfectlyCalibrated (G : Group) (h : Classifier) : Prop :=
  h.falseNegative * G.baseRate = (1 - G.baseRate) * h.falsePositive

def claim_1 : Prop :=
  ∀ (groups : Fin 2 → Group) (costs : Fin 2 → CostFunction) (t : Fin 2),
    let G := groups t
    let c := costs t
    let hTriv := trivialClassifier G.baseRate
    PerfectlyCalibrated G hTriv ∧
      ∀ (h : Classifier),
        PerfectlyCalibrated G h →
          cost c h ≤ cost c hTriv

end Audit.A3066s5
