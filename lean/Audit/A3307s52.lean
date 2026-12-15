import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s52

noncomputable def betaCl (A : Set ℕ) : Set (Ultrafilter ℕ) := {p | A ∈ p.toFilter}
def claim_1 : Prop :=
  (∀ A B : Set ℕ, betaCl (A ∩ B) = betaCl A ∩ betaCl B) ∧
  TopologicalSpace.IsTopologicalBasis {U : Set (Ultrafilter ℕ) | ∃ A : Set ℕ, U = betaCl A} ∧
  CompactSpace (Ultrafilter ℕ) ∧ T2Space (Ultrafilter ℕ) ∧
  DenseRange (fun n : ℕ => (pure n : Ultrafilter ℕ)) ∧
  (∀ (n : ℕ) (A : Set ℕ), A ∈ (pure n : Ultrafilter ℕ).toFilter ↔ n ∈ A)

end Audit.A3307s52
