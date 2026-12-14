import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s12

def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [Nonempty V]
    (q : V) (d : ℤ)
    (Reduced : (V → ℤ) → Prop)
    (SpanningTree : Set E → Prop)
    (T_of_D : (V → ℤ) → Set E)
    (D_of_T : Set E → (V → ℤ))
    (R_of_D : (V → ℤ) → Set E)
    (R_of_T : Set E → Set E)
    (ExternallyActive : Set E → E → Prop)
    (ExternallyPassive : Set E → E → Prop)
    (ex : Set E → ℕ),
    (∀ D : V → ℤ, Reduced D → (∑ v, D v) = d → SpanningTree (T_of_D D)) ∧
    (∀ T : Set E, SpanningTree T → Reduced (D_of_T T) ∧ (∑ v, (D_of_T T) v) = d) ∧
    ((∀ D : V → ℤ, Reduced D → (∑ v, D v) = d → D_of_T (T_of_D D) = D) ∧
      (∀ T : Set E, SpanningTree T → T_of_D (D_of_T T) = T)) ∧
    ((∀ D : V → ℤ, Reduced D → (∑ v, D v) = d → R_of_D D = R_of_T (T_of_D D)) ∧
      (∀ T : Set E, SpanningTree T → R_of_T T = R_of_D (D_of_T T))) ∧
    (∀ T : Set E, SpanningTree T →
      {e : E | ExternallyActive T e} = Set.univ \ R_of_T T ∧
      {e : E | ExternallyPassive T e} = R_of_T T \ T) ∧
    (∀ T : Set E, SpanningTree T →
      (∑ v ∈ Finset.univ \ {q}, (D_of_T T) v) =
        ((Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1) - (ex T : ℤ) ∧
      (D_of_T T) q =
        d - ((Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1) + (ex T : ℤ))

end Audit.A3560s12
