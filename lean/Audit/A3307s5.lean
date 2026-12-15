import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s5

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N : ℕ => ((((Φ N).image (fun x : ℕ => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x : ℕ => x + m))).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def densRatio (Φ : ℕ → Finset ℕ) (S : Set ℕ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, S.indicator 1 n) / ((Φ N).card : ℝ)

def densExists (Φ : ℕ → Finset ℕ) (S : Set ℕ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => densRatio Φ S N) Filter.atTop (nhds L)

noncomputable def densVal (Φ : ℕ → Finset ℕ) (S : Set ℕ) : ℝ :=
  Classical.epsilon (fun L : ℝ => Filter.Tendsto (fun N : ℕ => densRatio Φ S N) Filter.atTop (nhds L))

def setMinusNat (A : Set ℕ) (n : ℕ) : Set ℕ :=
  {k : ℕ | k + n ∈ A}

def setMinusUlt (A : Set ℕ) (p : Ultrafilter ℕ) : Set ℕ :=
  {n : ℕ | setMinusNat A n ∈ (p : Filter ℕ)}

def claim_1 : Prop :=
  ∀ A : Set ℕ,
    (∃ Φ : ℕ → Finset ℕ, FolnerSeq Φ ∧
      ∃ p : Ultrafilter ℕ,
        (∀ n : ℕ, p ≠ (pure n : Ultrafilter ℕ)) ∧
        (∀ n : ℕ, densExists Φ (setMinusNat A n ∩ setMinusUlt A p)) ∧
        ∃ L : ℝ, 0 < L ∧
          Filter.Tendsto (fun n : ℕ => densVal Φ (setMinusNat A n ∩ setMinusUlt A p)) (p : Filter ℕ) (nhds L)) →
    ∃ B : Set ℕ, ∃ C : Set ℕ, B.Infinite ∧ C.Infinite ∧ ∀ b : ℕ, b ∈ B → ∀ c : ℕ, c ∈ C → b + c ∈ A

end Audit.A3307s5
