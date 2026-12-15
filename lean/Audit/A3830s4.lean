import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3830s4

def IsMinVal (s : Nat) (g : Fin s → Nat) (z : Nat) : Prop :=
  (∀ i : Fin s, z ≤ g i) ∧ ∃ i : Fin s, z = g i

def IsLPNF (N K Zx Zy : Nat) (f : ZMod N → ZMod K) : Prop :=
  ∀ a b : Int,
    -(Zx : Int) < a → a < (Zx : Int) → a ≠ 0 →
    -(Zy : Int) < b → b < (Zy : Int) →
    ∀ x y : ZMod N,
      f (x + (a : ZMod N)) - f x = (b : ZMod K) →
      f (y + (a : ZMod N)) - f y = (b : ZMod K) →
      x = y

def claim_1 : Prop :=
  ∀ (s : Nat) (hs : 1 ≤ s) (p e : Fin s → Nat) (N R K K1 : Nat),
    (∀ i : Fin s, Nat.Prime (p i) ∧ Odd (p i)) →
    (∀ i j : Fin s, i ≠ j → p i ≠ p j) →
    (∀ i : Fin s, 1 ≤ e i) →
    K = ∏ i : Fin s, p i ^ e i →
    3 ≤ K →
    Finset.lcm Finset.univ (fun i : Fin s => Nat.totient (p i ^ e i)) = N * R →
    2 ≤ N →
    K ≤ K1 →
    ∀ (α : (ZMod K)ˣ), orderOf α = N →
    ∀ Zx : Nat,
      IsMinVal s (fun i : Fin s => (p i - 1) / Nat.gcd (p i - 1) R) Zx →
      IsLPNF N K1 Zx (K1 - K + 2)
        (fun x : ZMod N => ((((α : ZMod K) ^ x.val).val : Nat) : ZMod K1))

end Audit.A3830s4
