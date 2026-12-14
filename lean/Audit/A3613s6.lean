import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s6

def crossAdj {d : Nat} : (Fin d ⊕ Fin d) -> (Fin d ⊕ Fin d) -> Bool
  | Sum.inl _, Sum.inr _ => true
  | Sum.inr _, Sum.inl _ => true
  | _, _ => false

def claim_1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (AdjG : V -> V -> Prop) (AdjH : W -> W -> Prop)
    [∀ a b, Decidable (AdjG a b)] [∀ a b, Decidable (AdjH a b)]
    (d : Nat) (Λ : W -> Real),
    (∀ a b, AdjG a b -> AdjG b a) ->
    (∀ a, ¬ AdjG a a) ->
    (∀ a b, AdjH a b -> AdjH b a) ->
    (∀ v, Fintype.card {w // AdjG v w} = d) ->
    (∃ c : V -> Bool, ∀ a b, AdjG a b -> c a ≠ c b) ->
    (∀ w, 0 < Λ w) ->
    (∑ f : {f : V -> W // ∀ u v, AdjG u v -> AdjH (f u) (f v)},
      ∏ v, Λ (f.1 v))
    ≤ (∑ f : {f : (Fin d ⊕ Fin d) -> W //
        ∀ u v, crossAdj u v = true -> AdjH (f u) (f v)},
        ∏ v, Λ (f.1 v))
      ^ ((Fintype.card V : Real) / (2 * (d : Real)))

end Audit.A3613s6
