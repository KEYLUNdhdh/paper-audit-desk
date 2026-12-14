import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s44

noncomputable def limVal {α : Type*} (f : Filter α) (u : α → ℝ) : ℝ :=
  @Classical.epsilon ℝ _ (fun x : ℝ => Filter.Tendsto u f (nhds x))

def symmDiffSet {α : Type*} (a b : Set α) : Set α :=
  (a \ b) ∪ (b \ a)

def IsTwoSidedFolner {G : Type*} [Group G] (Φ : ℕ → Set G) : Prop :=
  (∀ N : ℕ, (Φ N).Finite ∧ (Φ N).Nonempty) ∧
  ∀ g : G,
    Filter.Tendsto
      (fun N : ℕ =>
        ((symmDiffSet ((fun x : G => x * g) '' Φ N) (Φ N)).ncard : ℝ) /
          ((Φ N).ncard : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        ((symmDiffSet (Φ N) ((fun x : G => g * x) '' Φ N)).ncard : ℝ) /
          ((Φ N).ncard : ℝ))
      Filter.atTop (nhds 0)

def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ Φ : ℕ → Set G, IsTwoSidedFolner Φ

noncomputable def densRatio {G : Type*} (Φ : ℕ → Set G) (S : Set G) (N : ℕ) : ℝ :=
  ((S ∩ Φ N).ncard : ℝ) / ((Φ N).ncard : ℝ)

def densExists {G : Type*} (Φ : ℕ → Set G) (S : Set G) : Prop :=
  ∃ x : ℝ, Filter.Tendsto (densRatio Φ S) Filter.atTop (nhds x)

noncomputable def densLim {G : Type*} (Φ : ℕ → Set G) (S : Set G) : ℝ :=
  limVal Filter.atTop (densRatio Φ S)

def rightTranslateInv {G : Type*} [Group G] (A : Set G) (g : G) : Set G :=
  {h : G | h * g ∈ A}

def leftTranslateInv {G : Type*} [Group G] (A : Set G) (g : G) : Set G :=
  {h : G | g * h ∈ A}

def ultraTranslateInv {G : Type*} [Group G] (A : Set G) (p : Ultrafilter G) : Set G :=
  {g : G | leftTranslateInv A g ∈ (p : Filter G)}

def IsNonprincipal {G : Type*} (p : Ultrafilter G) : Prop :=
  ∀ g : G, {g} ∉ (p : Filter G)

noncomputable def ultraLimDens {G : Type*} [Group G] (Φ : ℕ → Set G) (A : Set G)
    (p : Ultrafilter G) : ℝ :=
  limVal (p : Filter G)
    (fun g : G => densLim Φ (rightTranslateInv A g ∩ ultraTranslateInv A p))

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Countable G], IsAmenable G →
    ∀ A : Set G,
      (∃ (Φ : ℕ → Set G) (p : Ultrafilter G),
        IsTwoSidedFolner Φ ∧ IsNonprincipal p ∧
        (∀ g : G, densExists Φ (rightTranslateInv A g ∩ ultraTranslateInv A p)) ∧
        0 < ultraLimDens Φ A p) →
      ∃ B C : Set G, B.Infinite ∧ C.Infinite ∧
        ∀ b : G, b ∈ B → ∀ c : G, c ∈ C → b * c ∈ A

end Audit.A3307s44
