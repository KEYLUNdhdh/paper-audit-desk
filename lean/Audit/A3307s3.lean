import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s3

noncomputable def upperDensG {G : Type*} (Φ : ℕ → Finset G) (A : Set G) : ℝ :=
  Filter.limsup
    (fun N : ℕ => (((Φ N : Set G) ∩ A).ncard : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop

noncomputable def rightTrans {G : Type*} [Group G] (Φ : ℕ → Finset G) (N : ℕ) (g : G) : Set G :=
  {x : G | ∃ y : G, y ∈ Φ N ∧ x = y * g}

noncomputable def leftTrans {G : Type*} [Group G] (Φ : ℕ → Finset G) (N : ℕ) (g : G) : Set G :=
  {x : G | ∃ y : G, y ∈ Φ N ∧ x = g * y}

noncomputable def symmDiffCard {G : Type*} (s t : Set G) : ℝ :=
  (((s \ t) ∪ (t \ s)).ncard : ℝ)

def isTwoSidedFolner {G : Type*} [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ g : G,
    Filter.Tendsto
      (fun N : ℕ => symmDiffCard (rightTrans Φ N g) (Φ N : Set G) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun N : ℕ => symmDiffCard (Φ N : Set G) (leftTrans Φ N g) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (Φ : ℕ → Finset G) (A : Set G),
    isTwoSidedFolner Φ →
    0 < upperDensG Φ A →
    ∃ B C : Set G, B.Infinite ∧ C.Infinite ∧ ∀ b : G, b ∈ B → ∀ c : G, c ∈ C → b * c ∈ A

end Audit.A3307s3
