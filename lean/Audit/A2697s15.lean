import Mathlib

set_option autoImplicit false

namespace Audit.A2697s15

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (B : Type) [AddCommGroup B] (f : Module.End ℤ B) (a : B),
      (∑ k ∈ Finset.range p, (f ^ k) a) =
        p • a +
          (∑ i ∈ Finset.Ico 2 p, (Nat.choose p i) • ((f - 1) ^ (i - 1)) a) +
          ((f - 1) ^ (p - 1)) a

end Audit.A2697s15
