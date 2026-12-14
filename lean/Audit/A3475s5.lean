import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s5

noncomputable def IsPCN {K : Type} [Field K] (c : K) (F : K → K) : Prop :=
  (∀ a b : K, Nat.card {x // F (x + a) - c * F x = b} ≤ 1) ∧
  ∃ a b : K, Nat.card {x // F (x + a) - c * F x = b} = 1
noncomputable def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [CharP K p] [Algebra (ZMod p) K] (m : ℕ),
    Nat.card K = p ^ m →
    ∀ (c : K), c ≠ 1 →
    ∀ (G : K → K), IsPCN c G →
    ∀ (f : K → ZMod p) (γ : K) (tr : K → ZMod p)
      (H : K → K → K) (invG : K → K → K),
    (∀ a x : K, algebraMap (ZMod p) K (tr (H a x)) =
      algebraMap (ZMod p) K (f (x + a)) - c * algebraMap (ZMod p) K (f x)) →
    (∀ a : K, (∀ y : K, G (invG a y + a) - c * G (invG a y) = y) ∧
      ∀ x : K, invG a (G (x + a) - c * G x) = x) →
    ∀ (ζ : ℂ), ζ ^ p = 1 → ζ ≠ 1 →
    (IsPCN c (fun x => G x + γ * algebraMap (ZMod p) K (f x)) ↔
      ((p = 2 → ∀ a y : K, tr (H a (invG a (y + γ))) = tr (H a (invG a y))) ∧
       (Odd p → ∀ (a lam : K) (β : ZMod p), β ≠ 0 → tr (γ * lam) = β →
         (∑ y : ZMod p, ζ ^ ZMod.val (tr (algebraMap (ZMod p) K β *
           H a (invG a (algebraMap (ZMod p) K y)) + lam * algebraMap (ZMod p) K y))) = 0)))

end Audit.A3475s5
