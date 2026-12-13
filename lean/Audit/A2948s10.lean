import Mathlib

set_option autoImplicit false

namespace Audit.A2948s10

def WordBallA (G : Type) [AddCommGroup G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ (L.length : ℝ) ≤ R ∧ L.sum = g}

def SetSum (G : Type) [AddCommGroup G] (A B : Set G) : Set G :=
  {z | ∃ a ∈ A, ∃ b ∈ B, a + b = z}

def AKRSubgroup (G : Type) [AddCommGroup G] (S : Set G) (H : AddSubgroup G)
    (S' : Set G) (K R : ℝ) : Prop :=
  0 < K ∧ 0 < R ∧ (∀ s ∈ S', s ∈ WordBallA G S R) ∧
    WordBallA G S (K + 1) ⊆ SetSum G (WordBallA G S K) (WordBallA G S' K)

def MTorsionFree (G : Type) [AddCommGroup G] {D' : ℕ} (f : Fin D' → G)
    (M : ℝ) : Prop :=
  ∀ n m : Fin D' → ℤ,
    (∑ i : Fin D', (n i).natAbs : ℝ) ≤ M →
    (∑ i : Fin D', (m i).natAbs : ℝ) ≤ M →
    (∑ i : Fin D', n i • f i) = (∑ i : Fin D', m i • f i) → n = m

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (D : ℕ) (e : Fin D → G),
    1 ≤ D →
    (∀ g : G, ∃ L : List G,
      (∀ s ∈ L, s ∈ (Set.range e ∪ (fun i => - e i) '' Set.univ)) ∧ L.sum = g) →
    ∀ (F : ℝ → ℝ), (∀ x : ℝ, 0 < x → 0 < F x) →
      ∃ (M : ℕ) (C : ℝ), 1 ≤ M ∧ (M : ℝ) ≤ C * 1 ∧
        ∃ (G' : AddSubgroup G) (D' : ℕ) (f : Fin D' → G),
          1 ≤ D' ∧ D' ≤ D ∧
          AKRSubgroup G (Set.range e ∪ (fun i => - e i) '' Set.univ) G'
            (Set.range f ∪ (fun i => - f i) '' Set.univ) (M : ℝ) 1 ∧
          MTorsionFree G f (F (M : ℝ))

end Audit.A2948s10
