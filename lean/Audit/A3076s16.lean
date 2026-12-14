import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s16

def marginalProb {V VG : Type} [Fintype V] [Fintype VG] [DecidableEq V] [DecidableEq VG]
    (μ : (V → VG) → ℝ) (A : Finset V) (f : V → VG) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : V → VG => ∀ v ∈ A, g v = f v), μ g

def IsProbDist {V VG : Type} [Fintype V] [Fintype VG] [DecidableEq V] [DecidableEq VG]
    (μ : (V → VG) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1

def IsTwoReducible {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (B : Finset V → Finset V → Prop) : Prop :=
  Finset.univ ∈ E ∧
    ∀ T ∈ E, 2 < T.card →
      ∃ A₁ ∈ E, ∃ A₂ ∈ E,
        T = A₁ ∪ A₂ ∧ (A₁.card < T.card ∧ A₂.card < T.card) ∧ B A₁ A₂

def SatisfiesUmeasure {V VG : Type} [Fintype V] [Fintype VG] [DecidableEq V] [DecidableEq VG]
    (G : SimpleGraph VG) [DecidableRel G.Adj]
    (E : Finset (Finset V)) (B : Finset V → Finset V → Prop)
    (μ : (V → VG) → ℝ) : Prop :=
  IsProbDist μ ∧
    (∀ A₁ ∈ E, ∀ A₂ ∈ E, B A₁ A₂ →
      ∀ f : V → VG,
        marginalProb μ (A₁ ∪ A₂) f * marginalProb μ (A₁ ∩ A₂) f =
          marginalProb μ A₁ f * marginalProb μ A₂ f) ∧
    (∀ A ∈ E, A.card = 2 →
      ∀ f : V → VG,
        ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
          marginalProb μ A f =
            if G.Adj (f a) (f b) then
              ((Finset.univ.filter (fun p : VG × VG => G.Adj p.1 p.2)).card : ℝ)⁻¹
            else 0)

def claim_1 : Prop :=
  ∀ (V : Type) (VG : Type) [Fintype V] [Fintype VG] [DecidableEq V] [DecidableEq VG],
    ∀ (G : SimpleGraph VG) [DecidableRel G.Adj],
    ∀ (E : Finset (Finset V)) (B : Finset V → Finset V → Prop),
      IsTwoReducible E B →
      G.edgeFinset.Nonempty →
      ∀ μ ν : (V → VG) → ℝ,
        SatisfiesUmeasure G E B μ →
        SatisfiesUmeasure G E B ν →
        μ = ν

end Audit.A3076s16
