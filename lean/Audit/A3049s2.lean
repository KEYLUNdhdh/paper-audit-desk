import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3049s2

def claim_1 : Prop :=
  ∀ (t : ∀ X : Type, X → X)
    (c : ∀ X Y : Type, (X × Y) → (Y × X)),
    (∀ X, Function.Bijective (t X)) →
    (∀ X Y, Function.Bijective (c X Y)) →
    (∀ {X Y : Type} (f : X → Y) (x : X), t Y (f x) = f (t X x)) →
    (∀ M N : Type, ∀ p : M × N,
      t (M × N) p =
        Prod.map (t M) id (c N M (Prod.map (t N) id (c M N p)))) →
    ∀ M N : Type, ∀ p : M × N,
      Prod.map (t M) id (c N M (Prod.map (t N) id (c M N p))) =
        c N M (Prod.map (t N) id (c M N (Prod.map (t M) id p)))

end Audit.A3049s2
