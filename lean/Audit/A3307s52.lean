import Mathlib

set_option autoImplicit false

namespace Audit.A3307s52

open Filter Topology
def clSet (A : Set ℕ) : Set (Ultrafilter ℕ) := {p | A ∈ (p : Filter ℕ)}
def claim_1 : Prop :=
  (∀ A B : Set ℕ, clSet A ∩ clSet B = clSet (A ∩ B)) ∧
  TopologicalSpace.IsTopologicalBasis {s : Set (Ultrafilter ℕ) | ∃ A : Set ℕ, s = clSet A} ∧
  CompactSpace (Ultrafilter ℕ) ∧ T2Space (Ultrafilter ℕ) ∧
  DenseRange (fun n : ℕ => (pure n : Ultrafilter ℕ))

end Audit.A3307s52
