import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s2

def IsQsPoly {G : Type} [Field G] (Q N : ℕ) (f : Polynomial G) : Prop :=
  ∃ a : ℕ → G, f = ∑ i ∈ Finset.range N, Polynomial.C (a i) * Polynomial.X ^ (Q ^ i)

def IsQPolySub {F G : Type} [Field F] [Field G] [Algebra F G] (q n : ℕ) (f : Polynomial G) : Prop :=
  ∃ a : ℕ → F, f = ∑ i ∈ Finset.range n, Polynomial.C (algebraMap F G (a i)) * Polynomial.X ^ (q ^ i)

def IsMRDCode (B G : Type) [Field B] [Field G] [Algebra B G] (t d : ℕ) (C : Set (Polynomial G)) : Prop :=
  (∃ S : Submodule B (Polynomial G), ↑S = C ∧ Module.finrank B S = d) ∧
    ∀ f ∈ C, f ≠ 0 → Nat.card {x : G // Polynomial.eval x f = 0} ≤ Nat.card B ^ t

def claim_1 : Prop :=
  ∀ (q s n k p e : ℕ) (Fq Fqs Fqn Fqsn : Type)
    [Field Fq] [Field Fqs] [Field Fqn] [Field Fqsn]
    [Fintype Fq] [Fintype Fqs] [Fintype Fqn] [Fintype Fqsn]
    [Algebra Fq Fqn] [Algebra Fq Fqs] [Algebra Fqs Fqsn] [Algebra Fqn Fqsn] [Algebra Fq Fqsn],
    Nat.Prime p → 0 < e → q = p ^ e → 0 < s → 0 < n → Nat.gcd n s = 1 → k < n →
    Nat.card Fq = q → Nat.card Fqs = q ^ s → Nat.card Fqn = q ^ n → Nat.card Fqsn = q ^ (s * n) →
    ∀ M : Set (Polynomial Fqsn),
      (∀ f ∈ M, IsQsPoly (q ^ s) n f) →
      IsMRDCode Fqs Fqsn (k - 1) k M →
      let Mt : Set (Polynomial Fqsn) := M ∩ {f | IsQPolySub (F := Fqn) (G := Fqsn) q n f}
      IsMRDCode Fq Fqsn (k - 1) (n * k) Mt ↔ Nat.card Mt = q ^ (n * k)

end Audit.A3075s2
