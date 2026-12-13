import Mathlib

set_option autoImplicit false

namespace Audit.A2693s6

def S0set : Finset (Fin 4 -> ℤ) :=
  {![0, 0, 0, 0], ![0, 0, 1, 2], ![0, 2, 1, 3], ![0, 2, 3, 0],
   ![0, 3, 3, 2], ![1, 0, 2, 0], ![2, 1, 0, 0], ![2, 1, 1, 2],
   ![2, 2, 2, 0], ![2, 3, 0, 1], ![2, 3, 2, 2], ![3, 1, 3, 2]}

def S2set : Finset (Fin 4 -> ℤ) :=
  {![0, 2, 1, 1], ![1, 1, 3, 2], ![2, 3, 0, 3], ![3, 0, 2, 0]}

def Ttilde : Finset (Fin 4 -> ℤ) :=
  S0set ∪ S2set

def CondA (m m' : Fin 4 -> ℤ) : Prop :=
  ∃ i : Fin 4, |m i - m' i| = 2

def CondB (m m' : Fin 4 -> ℤ) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ m i ≠ m' i ∧ m j ≠ m' j

def AdjG (m m' : Fin 4 -> ℤ) : Prop :=
  CondA m m'

def AdjGstar (m m' : Fin 4 -> ℤ) : Prop :=
  CondA m m' ∧ CondB m m'

def OmittedPair (x y : Fin 4 -> ℤ) : Prop :=
  (x = ![0, 2, 1, 3] ∧ y = ![0, 2, 1, 1]) ∨
  (x = ![0, 2, 1, 1] ∧ y = ![0, 2, 1, 3]) ∨
  (x = ![3, 1, 3, 2] ∧ y = ![1, 1, 3, 2]) ∨
  (x = ![1, 1, 3, 2] ∧ y = ![3, 1, 3, 2]) ∨
  (x = ![2, 3, 0, 1] ∧ y = ![2, 3, 0, 3]) ∨
  (x = ![2, 3, 0, 3] ∧ y = ![2, 3, 0, 1]) ∨
  (x = ![1, 0, 2, 0] ∧ y = ![3, 0, 2, 0]) ∨
  (x = ![3, 0, 2, 0] ∧ y = ![1, 0, 2, 0])

def claim_1 : Prop :=
  Ttilde.card = 2 ^ 4 ∧
  (∀ x ∈ Ttilde, ∀ y ∈ Ttilde, x ≠ y → AdjG x y) ∧
  (∀ x ∈ Ttilde, ∀ y ∈ Ttilde, x ≠ y → AdjGstar x y ∨ OmittedPair x y) ∧
  ¬ AdjGstar ![0, 2, 1, 3] ![0, 2, 1, 1] ∧
  ¬ AdjGstar ![0, 2, 1, 1] ![0, 2, 1, 3] ∧
  ¬ AdjGstar ![3, 1, 3, 2] ![1, 1, 3, 2] ∧
  ¬ AdjGstar ![1, 1, 3, 2] ![3, 1, 3, 2] ∧
  ¬ AdjGstar ![2, 3, 0, 1] ![2, 3, 0, 3] ∧
  ¬ AdjGstar ![2, 3, 0, 3] ![2, 3, 0, 1] ∧
  ¬ AdjGstar ![1, 0, 2, 0] ![3, 0, 2, 0] ∧
  ¬ AdjGstar ![3, 0, 2, 0] ![1, 0, 2, 0] ∧
  ![0, 2, 1, 3] ∈ Ttilde ∧ ![0, 2, 1, 1] ∈ Ttilde ∧
  ![3, 1, 3, 2] ∈ Ttilde ∧ ![1, 1, 3, 2] ∈ Ttilde ∧
  ![2, 3, 0, 1] ∈ Ttilde ∧ ![2, 3, 0, 3] ∈ Ttilde ∧
  ![1, 0, 2, 0] ∈ Ttilde ∧ ![3, 0, 2, 0] ∈ Ttilde

end Audit.A2693s6
