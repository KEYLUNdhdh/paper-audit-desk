import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2789s5

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [UniformSpace R] [CompleteSpace R]
    [IsLocalRing R] [IsNoetherianRing R]
    (I J : ℕ → Ideal R),
    (∀ N : ℕ, I (N + 1) ≤ I N) →
    (∀ N : ℕ, J (N + 1) ≤ J N) →
    let Iinf : Ideal R := ⨅ N : ℕ, ⨅ _ : 1 ≤ N, I N
    let Jinf : Ideal R := ⨅ N : ℕ, ⨅ _ : 1 ≤ N, J N
    (Iinf * Jinf = ⨅ N : ℕ, ⨅ _ : 1 ≤ N, I N * J N) ∧
    (∀ I' : Ideal R,
      (⨅ N : ℕ, ⨅ _ : 1 ≤ N, (I' ⊔ I N)) = I' ⊔ Iinf)

end Audit.A2789s5
