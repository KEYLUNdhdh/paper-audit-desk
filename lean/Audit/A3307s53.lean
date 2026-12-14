import Mathlib

set_option autoImplicit false

namespace Audit.A3307s53

def claim_1 : Prop := ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : ℕ → K), (∃! g : Ultrafilter ℕ → K, Continuous g ∧ ∀ n : ℕ, g (pure n : Ultrafilter ℕ) = f n) ∧ ∀ (p : Ultrafilter ℕ) (g : Ultrafilter ℕ → K), Continuous g → (∀ n : ℕ, g (pure n : Ultrafilter ℕ) = f n) → ∀ x : K, x = g p ↔ ∀ U : Set K, U ∈ nhds x → f ⁻¹' U ∈ (p : Filter ℕ)

end Audit.A3307s53
