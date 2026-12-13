import Mathlib

set_option autoImplicit false

namespace Audit.A2861s2

noncomputable def tensorPi {k : Nat} {I : Fin k → Type} (U : ∀ s, Ultrafilter (I s)) : Ultrafilter (∀ s, I s) := Ultrafilter.of (Filter.pi fun s => (U s : Filter (I s)))
def claim_1 : Prop := ∀ (k : Nat) (I J : Fin k → Type) (U : ∀ s, Ultrafilter (I s)) (f : ∀ s, I s → J s), tensorPi (fun s => Ultrafilter.map (f s) (U s)) = Ultrafilter.map (fun x s => f s (x s)) (tensorPi U)

end Audit.A2861s2
