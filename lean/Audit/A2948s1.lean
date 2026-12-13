import Mathlib

set_option autoImplicit false

namespace Audit.A2948s1

def WordBall (G : Type) [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ (L.length : ℝ) ≤ R ∧ L.prod = g}

def IsFinitelyGenerated (G : Type) [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ L.prod = g

def SetProd (G : Type) [Group G] (A B : Set G) : Set G :=
  {z | ∃ a ∈ A, ∃ b ∈ B, a * b = z}

def KRSubgroup (G : Type) [Group G] (S : Set G) (H : Subgroup G)
    (S' : Set G) (K R : ℝ) : Prop :=
  0 < K ∧ 0 < R ∧ (∀ s ∈ S', s ∈ WordBall G S R) ∧
    WordBall G S (K + 1) ⊆ SetProd G (WordBall G S K) (WordBall G S' K)

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), IsFinitelyGenerated G S →
    ∀ (G' : Subgroup G) (S' : Set G), IsFinitelyGenerated G S' →
      ∀ (K R : ℝ), KRSubgroup G S G' S' K R →
        ∀ (G'' : Subgroup G') (S'' : Set G'),
          IsFinitelyGenerated G' S'' →
            ∀ (K' R' : ℝ),
              KRSubgroup G' {x : G' | (x : G) ∈ S'} G'' S'' K' R' →
                KRSubgroup G S (G''.map G'.subtype)
                  ((fun x : G' => (x : G)) '' S'')
                  (K * K' * (K + R * K' + 1)) (R * R')

end Audit.A2948s1
