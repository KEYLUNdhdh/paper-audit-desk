import Mathlib

set_option autoImplicit false

namespace Audit.A3307s3

open Classical Filter
open scoped Topology
noncomputable def upDensGrp {G : Type*} (Φ : ℕ → Finset G) (A : Set G) : ℝ :=
  Filter.limsup (fun N => ((Φ N).filter (fun x => x ∈ A)).card / (Φ N).card) Filter.atTop
def folnerGrp {G : Type*} [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ g : G,
    Tendsto (fun N => ((((Φ N).image (fun x => x * g)) \ (Φ N)) ∪ ((Φ N) \ ((Φ N).image (fun x => x * g)))).card / (Φ N).card) atTop (𝓝 0) ∧
    Tendsto (fun N => ((((Φ N).image (fun x => g * x)) \ (Φ N)) ∪ ((Φ N) \ ((Φ N).image (fun x => g * x)))).card / (Φ N).card) atTop (𝓝 0)
def claim_1 : Prop :=
  ∀ (G : Type*) [Countable G] [Group G], ∀ (Φ : ℕ → Finset G), folnerGrp Φ →
    ∀ A : Set G, 0 < upDensGrp Φ A →
    ∃ B C : Set G, B.Infinite ∧ C.Infinite ∧ ∀ b ∈ B, ∀ c ∈ C, b * c ∈ A

end Audit.A3307s3
