import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3830s2

def LPNF (N K Zx Zy : ℕ) (f : ZMod N → ZMod K) : Prop :=
  ∀ (a : ZMod N) (b : ZMod K),
    a ≠ 0 →
    (a.val < Zx ∨ a.val > N - Zx) →
    (b.val < Zy ∨ b.val > K - Zy) →
    ∀ x y : ZMod N, f (x + a) - f x = b → f (y + a) - f y = b → x = y

def claim_1 : Prop :=
  ∀ (s : ℕ) (p : Fin s → ℕ) (e : Fin s → ℕ) (K N R Zx : ℕ) (α : (ZMod K)ˣ),
    s ≥ 1 →
    (∀ i, Nat.Prime (p i) ∧ Odd (p i) ∧ e i ≥ 1) →
    (∀ i j, i ≠ j → p i ≠ p j) →
    K = ∏ i : Fin s, (p i) ^ (e i) →
    let E := (Finset.univ : Finset (Fin s)).lcm (fun i => Nat.totient ((p i) ^ (e i)))
    N ≥ 2 →
    E = N * R →
    orderOf α = N →
    (∀ i : Fin s, Zx ≤ (p i - 1) / Nat.gcd (p i - 1) R) →
    (∃ i : Fin s, (p i - 1) / Nat.gcd (p i - 1) R ≤ Zx) →
    let f : ZMod N → ZMod K := fun x => (α ^ (x.val : ℕ) : ZMod K)
    LPNF N K Zx K f

end Audit.A3830s2
