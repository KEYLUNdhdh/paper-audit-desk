import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s3

structure CodeData where
  len : ℕ
  dim : ℕ
  dist : ℕ

def tildeCcode (q m : ℕ) : CodeData :=
  { len := q ^ m - 1, dim := 0, dist := 0 }

def Ccode (q m : ℕ) : CodeData :=
  { len := q ^ m - 1, dim := 0, dist := 0 }

def griesmerSum (q d k : ℕ) : ℕ :=
  (Finset.range k).sum fun i => (d + q ^ i - 1) / q ^ i

def MeetsGriesmer (q n k d : ℕ) : Prop :=
  griesmerSum q d k = n

def claim_1 : Prop :=
  ∀ p q m e : ℕ, Nat.Prime p → q = p ^ e → 1 < m →
    (tildeCcode q m).len = q ^ m - 1 ∧
    (tildeCcode q m).dim = m ∧
    (tildeCcode q m).dist = ((q - 1) * q ^ (m - 1) - 1) + 1 ∧
    MeetsGriesmer q (q ^ m - 1) m (((q - 1) * q ^ (m - 1) - 1) + 1) ∧
    (Ccode q m).len = q ^ m - 1 ∧
    (Ccode q m).dim = m + 1 ∧
    (Ccode q m).dist = (q - 1) * q ^ (m - 1) - 1 ∧
    MeetsGriesmer q (q ^ m - 1) (m + 1) ((q - 1) * q ^ (m - 1) - 1)

end Audit.A3424s3
