import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2489s7

def claim_1 : Prop :=
  ∀ (k : ℕ) (hk : k > 0) (q : ℕ) (p : ℕ) (n : ℕ) (hp : Nat.Prime p) (hn : n > 0) (hq : q = p^n)
    (h3 : q % 3 ≠ 0) (m : ℕ) (hm : m > 0) (hm' : Even m) (F : Type*)
    [Field F] [Fintype F] (hcard : Fintype.card F = q^m),
    Function.Bijective (fun x : F =>
      x + x^(k * q^(m/2) - (k - 1)) + x^((k + 1) - k * q^(m/2))) ↔
    (m % 4 = 0 ∨ q % 3 = 1 ∨ (m % 4 = 2 ∧ q % 3 = 2 ∧
      Nat.factorization k 3 ≥ Nat.factorization (q^(m/2) + 1) 3))

end Audit.A2489s7
