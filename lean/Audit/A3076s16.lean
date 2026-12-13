import Mathlib

set_option autoImplicit false

namespace Audit.A3076s16

def Marg {V VG : Type} [Fintype V] [DecidableEq V] [Fintype VG] [DecidableEq VG]
    (μ : (V → VG) → ℝ) (A : Finset V) (x : V → VG) : ℝ :=
  ∑ f : V → VG, if ∀ v ∈ A, f v = x v then μ f else 0

def IsProbDist {V VG : Type} [Fintype V] [DecidableEq V] [Fintype VG] [DecidableEq VG]
    (μ : (V → VG) → ℝ) : Prop :=
  (∀ f, 0 ≤ μ f) ∧ ∑ f, μ f = 1

def TwoReducible {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (B : Finset (Finset V × Finset V)) : Prop :=
  Finset.univ ∈ E ∧
    ∀ T ∈ E, 2 < T.card →
      ∃ A₁ ∈ E, ∃ A₂ ∈ E, T = A₁ ∪ A₂ ∧ max A₁.card A₂.card < T.card ∧ (A₁, A₂) ∈ B

def CondIndepAll {V VG : Type} [Fintype V] [DecidableEq V] [Fintype VG] [DecidableEq VG]
    (μ : (V → VG) → ℝ) (E : Finset (Finset V)) (B : Finset (Finset V × Finset V)) : Prop :=
  ∀ ⦃A₁ : Finset V⦄, A₁ ∈ E →
    ∀ ⦃A₂ : Finset V⦄, A₂ ∈ E → (A₁, A₂) ∈ B →
      ∀ x : V → VG,
        Marg μ (A₁ ∪ A₂) x * Marg μ (A₁ ∩ A₂) x = Marg μ A₁ x * Marg μ A₂ x

def HomOn {VG : Type} (G : SimpleGraph VG) {V : Type} (A : Finset V) (x : V → VG) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj (x u) (x v)

def UniformEdges {V VG : Type} [Fintype V] [DecidableEq V] [Fintype VG] [DecidableEq VG]
    (G : SimpleGraph VG) (μ : (V → VG) → ℝ) (E : Finset (Finset V)) : Prop :=
  ∀ ⦃A : Finset V⦄, A ∈ E → A.card = 2 →
    (∀ x : V → VG, ¬ HomOn G A x → Marg μ A x = 0) ∧
    (∀ x y : V → VG, HomOn G A x → HomOn G A y → Marg μ A x = Marg μ A y)

def claim_1 : Prop :=
  ∀ (V VG : Type) [Fintype V] [DecidableEq V] [Fintype VG] [DecidableEq VG]
    (G : SimpleGraph VG) (E : Finset (Finset V)) (B : Finset (Finset V × Finset V)),
    (∀ A₁ A₂ : Finset V, (A₁, A₂) ∈ B → (A₂, A₁) ∈ B) →
    TwoReducible E B →
    (∃ u v : VG, G.Adj u v) →
    ∀ μ ν : (V → VG) → ℝ,
      IsProbDist μ → CondIndepAll μ E B → UniformEdges G μ E →
      IsProbDist ν → CondIndepAll ν E B → UniformEdges G ν E →
      μ = ν

end Audit.A3076s16
