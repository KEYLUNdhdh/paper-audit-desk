import Mathlib

set_option autoImplicit false

namespace Audit.A2573s12

inductive Heuristic where
| ptn : Heuristic
| rnd : Heuristic
| binCount : Heuristic
| varCount : Heuristic
deriving DecidableEq

inductive Phase where
| cube : Phase
| conquer : Phase
| total : Phase
| pureCdcl : Phase
deriving DecidableEq

def rowTimes (t : ℕ → Heuristic → Phase → ℚ) (c : ℕ) (pcube pconquer ptotal rcube rconquer rtotal bcube bconquer btotal vcube vconquer vtotal pureTime : ℚ) : Prop :=
  t c Heuristic.ptn Phase.cube = pcube ∧
  t c Heuristic.ptn Phase.conquer = pconquer ∧
  t c Heuristic.ptn Phase.total = ptotal ∧
  t c Heuristic.rnd Phase.cube = rcube ∧
  t c Heuristic.rnd Phase.conquer = rconquer ∧
  t c Heuristic.rnd Phase.total = rtotal ∧
  t c Heuristic.binCount Phase.cube = bcube ∧
  t c Heuristic.binCount Phase.conquer = bconquer ∧
  t c Heuristic.binCount Phase.total = btotal ∧
  t c Heuristic.varCount Phase.cube = vcube ∧
  t c Heuristic.varCount Phase.conquer = vconquer ∧
  t c Heuristic.varCount Phase.total = vtotal ∧
  (∀ h : Heuristic, t c h Phase.pureCdcl = pureTime) ∧
  t c Heuristic.ptn Phase.total = t c Heuristic.ptn Phase.cube + t c Heuristic.ptn Phase.conquer ∧
  t c Heuristic.rnd Phase.total = t c Heuristic.rnd Phase.cube + t c Heuristic.rnd Phase.conquer ∧
  t c Heuristic.binCount Phase.total = t c Heuristic.binCount Phase.cube + t c Heuristic.binCount Phase.conquer ∧
  t c Heuristic.varCount Phase.total = t c Heuristic.varCount Phase.cube + t c Heuristic.varCount Phase.conquer

def claim_1 : Prop :=
  ∃ t : ℕ → Heuristic → Phase → ℚ,
    rowTimes t 104302 152.98 75.50 228.48 608.46 174.94 783.40 263.23 150.71 413.94 789.43 263.79 1053.22 1372.87 ∧
    rowTimes t 268551 74.03 33.83 107.86 92.09 48.82 140.91 98.93 55.83 154.76 487.45 220.27 707.72 150.06 ∧
    rowTimes t 934589 136.94 74.44 211.38 206.28 121.99 328.27 156.78 107.16 263.94 529.21 235.70 764.91 631.91 ∧
    rowTimes t 950025 143.69 74.09 217.78 152.49 99.67 252.16 203.18 138.09 341.27 550.47 226.99 777.46 330.61 ∧
    rowTimes t 980757 112.22 30.41 142.63 170.34 53.90 224.24 181.14 60.53 241.67 685.04 160.93 845.97 155.57

end Audit.A2573s12
