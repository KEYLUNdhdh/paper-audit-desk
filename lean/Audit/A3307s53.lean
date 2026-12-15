import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s53

def principalUltrafilter (n : ℕ) : Ultrafilter ℕ :=
  pure n

instance betaNatTopologicalSpace : TopologicalSpace (Ultrafilter ℕ) :=
  TopologicalSpace.generateFrom {s : Set (Ultrafilter ℕ) | ∃ A : Set ℕ, s = {p | A ∈ p}}

def claim_1 : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : ℕ → K),
    (∃! g : Ultrafilter ℕ → K,
      Continuous g ∧ ∀ n : ℕ, g (principalUltrafilter n) = f n) ∧
    ∀ g : Ultrafilter ℕ → K, Continuous g →
      (∀ n : ℕ, g (principalUltrafilter n) = f n) →
      ∀ (p : Ultrafilter ℕ) (x : K),
        ((∀ U : Set K, U ∈ nhds x → {n : ℕ | f n ∈ U} ∈ p) ↔ x = g p)

end Audit.A3307s53
