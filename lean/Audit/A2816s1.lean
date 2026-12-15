import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s1

def IsProperlyConvexOpenCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Ω : Set V) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧ Convex ℝ (closure Ω) ∧ Ω.Nonempty ∧ 0 ∉ Ω ∧
  (∀ v ∈ Ω, ∀ t : ℝ, 0 < t → t • v ∈ Ω) ∧ (∀ v ∈ Ω, -v ∉ Ω)
def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    2 ≤ n → Module.finrank ℝ V = n →
    ∀ (ΓHat : Type*) [Group ΓHat] [TopologicalSpace ΓHat] [DiscreteTopology ΓHat]
      (act : ΓHat → (V ≃ₗ[ℝ] V)),
      (∀ g h : ΓHat, ∀ v : V, act (g * h) v = act g (act h v)) →
      ∀ Ω : Set V, IsProperlyConvexOpenCone Ω →
        (∀ g : ΓHat, ∀ v : V, act g v ∈ Ω ↔ v ∈ Ω) →
        ∀ (γseq : ℕ → ΓHat), Function.Injective γseq →
          (∀ v : V, v ∈ Ω → v ≠ 0 →
            Filter.Tendsto (fun m => ‖act (γseq m) v‖) Filter.atTop Filter.atTop) ∧
          (∀ K : Set V, IsCompact K → K ⊆ Ω → ∀ C : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
            ∀ v ∈ K, C ≤ ‖act (γseq m) v‖)

end Audit.A2816s1
