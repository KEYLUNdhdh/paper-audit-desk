import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s44

abbrev TwoSidedFolnerSeq (G : Type*) [Group G] (Φ : ℕ → Set G) : Prop :=
  (∀ N, (Φ N).Finite ∧ (Φ N).Nonempty) ∧
  ∀ g : G,
    Filter.Tendsto
      (fun N => ((((fun x => x * g) '' Φ N) \ Φ N ∪ (Φ N \ (fun x => x * g) '' Φ N)).ncard : ℝ) / ((Φ N).ncard : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun N => (((Φ N \ (fun x => g * x) '' Φ N) ∪ (((fun x => g * x) '' Φ N) \ Φ N)).ncard : ℝ) / ((Φ N).ncard : ℝ))
      Filter.atTop (nhds 0)

abbrev DensExists (G : Type*) (Φ : ℕ → Set G) (S : Set G) : Prop :=
  ∃ x : ℝ, Filter.Tendsto (fun N => ((S ∩ Φ N).ncard : ℝ) / ((Φ N).ncard : ℝ)) Filter.atTop (nhds x)

noncomputable def densVal (G : Type*) (Φ : ℕ → Set G) (S : Set G) : ℝ := by
  classical
  exact if h : DensExists G Φ S then Classical.choose h else 0

def rightShift (G : Type*) [Group G] (A : Set G) (g : G) : Set G :=
  {h | h * g ∈ A}

def ultraInvShift (G : Type*) [Group G] (A : Set G) (p : Ultrafilter G) : Set G :=
  {g | {h | g * h ∈ A} ∈ (p : Filter G)}

def AmenableGroup (G : Type*) [Group G] : Prop :=
  ∃ Φ : ℕ → Set G, TwoSidedFolnerSeq G Φ

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Countable G] (A : Set G), AmenableGroup G →
    (∃ (Φ : ℕ → Set G) (p : Ultrafilter G),
      TwoSidedFolnerSeq G Φ ∧
      (∀ g : G, (p : Filter G) ≠ pure g) ∧
      (∀ g : G, DensExists G Φ (rightShift G A g ∩ ultraInvShift G A p)) ∧
      ∃ L : ℝ, 0 < L ∧
        Filter.Tendsto
          (fun g => densVal G Φ (rightShift G A g ∩ ultraInvShift G A p))
          (p : Filter G) (nhds L)) →
    ∃ B C : Set G, B.Infinite ∧ C.Infinite ∧ ∀ b ∈ B, ∀ c ∈ C, b * c ∈ A

end Audit.A3307s44
