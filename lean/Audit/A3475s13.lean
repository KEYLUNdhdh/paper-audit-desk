import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s13

noncomputable def IsPCN {K : Type} [Field K] (c : K) (F : K → K) : Prop :=
  (∀ a b : K, Nat.card {x // F (x + a) - c * F x = b} ≤ 1) ∧
  ∃ a b : K, Nat.card {x // F (x + a) - c * F x = b} = 1
noncomputable def F4 (B K : Type) [Field B] [Field K] [Algebra B K] [Fintype B]
    (u : B) (φ : K →ₗ[B] K) (g : Polynomial K) (x : K) : K :=
  algebraMap B K u * φ x +
    (g.eval (algebraMap B K (Algebra.trace B K x))) ^ (Nat.card B) -
    g.eval (algebraMap B K (Algebra.trace B K x))
noncomputable def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B K : Type) [Field B] [Field K] [Fintype B] [Fintype K]
    [DecidableEq B] [DecidableEq K] [Algebra B K] [CharP B p] [CharP K p]
    [Algebra (ZMod p) K] (m n : ℕ),
    Nat.card B = p ^ m → Nat.card K = (Nat.card B) ^ n →
    ∀ (φ : K →ₗ[B] K),
    (∃ a : ZMod p, a ≠ 0 ∧ algebraMap (ZMod p) K a = φ 1) →
    ∀ (g : Polynomial K) (u : B) (c : B), u ≠ 0 → c ≠ 1 →
    (IsPCN (algebraMap B K c) (F4 B K u φ g) ↔
      ∀ x : K, φ x = 0 → Algebra.trace B K x = 0 → x = 0)

end Audit.A3475s13
