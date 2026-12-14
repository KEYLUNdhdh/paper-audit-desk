import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s2

def BipartiteOn {V : Type*} (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃u v⦄, u ∈ W → v ∈ W → G.Adj u v → c u ≠ c v

def IndependentSet {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ ⦃u v⦄, u ∈ A → v ∈ A → ¬ G.Adj u v

def IndependentFrom {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃u v⦄, u ∈ A → v ∈ B → ¬ G.Adj u v

def IndependentSets {V : Type*} (G : SimpleGraph V) : Set (Set V) :=
  {A | IndependentSet G A}

def K {V : Type*} (G : SimpleGraph V) : Set (Set V × Set V) :=
  {p | BipartiteOn G (p.1 ∪ p.2)}

def J {V : Type*} (G : SimpleGraph V) : Set (Set V × Set V) :=
  {p | IndependentFrom G p.1 p.2 ∧ BipartiteOn G (p.1 ∪ p.2)}

def ChosenBipartitions {V : Type*} (G : SimpleGraph V)
    (h : Set V → Set V × Set V) : Prop :=
  ∀ W, BipartiteOn G W →
    Disjoint (h W).1 (h W).2 ∧
    (h W).1 ∪ (h W).2 = W ∧
    IndependentSet G (h W).1 ∧
    IndependentSet G (h W).2

def Involution {V : Type*} (G : SimpleGraph V) (h : Set V → Set V × Set V)
    (p : Set V × Set V) : Set V × Set V :=
  let W := p.1 ∪ p.2
  let W₁ := (h W).1
  let W₂ := (h W).2
  ((p.1 ∩ W₁) ∪ (p.2 ∩ W₂),
   (p.1 ∩ W₂) ∪ (p.2 ∩ W₁))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ h : Set V → Set V × Set V,
      ChosenBipartitions G h ∧
      ∀ p : Set V × Set V,
        p ∈ K G →
          Involution G h p ∈ K G ∧
          Involution G h (Involution G h p) = p ∧
          Set.ncard p.1 + Set.ncard p.2 =
            Set.ncard (Involution G h p).1 + Set.ncard (Involution G h p).2 ∧
          (p.1 ∈ IndependentSets G ∧ p.2 ∈ IndependentSets G →
            Involution G h p ∈ J G) ∧
          (p ∈ J G →
            (Involution G h p).1 ∈ IndependentSets G ∧
            (Involution G h p).2 ∈ IndependentSets G)

end Audit.A3613s2
