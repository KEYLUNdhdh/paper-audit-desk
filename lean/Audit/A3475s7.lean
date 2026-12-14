import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s7

def PCN (E : Type*) [Field E] [Fintype E] (c : E) (f : E → E) : Prop :=
  ∀ a : E, Function.Bijective (fun x => f (x + a) - c * f x)

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (m n : ℕ) (hm : 0 < m) (hn : 0 < n),
  let q := p ^ m
  ∀ (K : Type*) [Field K] [Fintype K] [CharP K p] [Fact (Nat.card K = q)]
    (E : Type*) [Field E] [Fintype E] [CharP E p] [Algebra K E]
    [Fact (Nat.card E = q ^ n)]
    (tr : E →ₗ[K] K)
    (Lpoly : E →ₗ[K] E)
    (hLperm : Function.Bijective Lpoly)
    (γ : E) (hγ : γ ≠ 0) (htrγ : tr γ = 0)
    (c : E) (hc : c ≠ 1) (hc2 : tr (Lpoly γ / (1 - c)) = 0),
    PCN E c (fun x => (Lpoly x) + (Lpoly γ) * ((algebraMap K E (tr x)) ^ (q - 1)))

end Audit.A3475s7
