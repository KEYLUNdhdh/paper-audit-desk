import Mathlib

set_option autoImplicit false

namespace Audit.A2861s5

noncomputable def tensorPi {k : Nat} (U : ∀ s : Fin k, Ultrafilter Nat) : Ultrafilter (∀ s : Fin k, Nat) := Ultrafilter.of (Filter.pi fun s => (U s : Filter Nat))
def sumFin {k : Nat} (x : ∀ s : Fin k, Nat) : Nat := ∑ s : Fin k, x s
noncomputable def pseudoSumPi {k : Nat} (U : ∀ s : Fin k, Ultrafilter Nat) : Ultrafilter Nat := Ultrafilter.map sumFin (tensorPi U)
def claim_1 : Prop := ∀ (k : Nat) (U : ∀ s : Fin k, Ultrafilter Nat), pseudoSumPi U = Ultrafilter.map sumFin (tensorPi U)

end Audit.A2861s5
