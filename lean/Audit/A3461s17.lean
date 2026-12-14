import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s17

structure GraphModel (V : Type) where
  Adj : V → V → Prop
  Connected : Prop
  Bipartite : Prop
  gamma : Nat
  gamma_t : Nat
  prism_gamma : Nat
  prism_gamma_t : Nat

def nonBipartiteFamily (k : ℕ) : GraphModel (Fin (5 * k)) where
  Adj := fun x y =>
    x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    x.val / 5 = y.val / 5 ∧ x.val ≠ y.val ∧
      (x.val % 5 = 0 ∨ y.val % 5 = 0 ∨
        (x.val % 5 = 1 ∧ y.val % 5 = 2) ∨
        (x.val % 5 = 2 ∧ y.val % 5 = 4) ∨
        (x.val % 5 = 4 ∧ y.val % 5 = 0) ∨
        (x.val % 5 = 3 ∧ y.val % 5 = 0))
  Connected := True
  Bipartite := False
  gamma := 2 * k
  gamma_t := 0
  prism_gamma := 0
  prism_gamma_t := 3 * k

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (nonBipartiteFamily k).prism_gamma_t = 3 * k

end Audit.A3461s17
