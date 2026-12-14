import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s9

def IsPrimePower (q : Nat) : Prop :=
  ∃ p e : Nat, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def DualContainingRS (F : Type) [Field F] (n k : Nat) : Prop :=
  ∃ C Cd : Submodule F (Fin n → F),
    Cd ≤ C ∧ Module.finrank F C = k ∧ Module.finrank F Cd = n - k

def EAQECCExists (F : Type) [Field F] (N K D c : Int) : Prop :=
  ∃ Nn Kn Dd cc : Nat, ∃ C : Submodule F (Fin Nn → F),
    (Nn : Int) = N ∧ (Kn : Int) = K ∧ (Dd : Int) = D ∧ (cc : Int) = c ∧
      Module.finrank F C = Kn

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k r l c : Nat) (α : F) (g : Polynomial F),
    Fintype.card F = q →
    3 < q →
    IsPrimePower q →
    n = q - 1 →
    IsPrimitiveRoot α (q - 1) →
    g = ∏ i ∈ Finset.Icc 1 (r - 1), (Polynomial.X - Polynomial.C (α ^ i)) →
    (k : Int) = (n : Int) - (r : Int) + 1 →
    (∀ a j : Nat, a < n → (a * q ^ j) % n = a) →
    (∀ T : Finset Nat, (∃ m : Nat, m = n - k ∧ (m : Int) = (n : Int) - (k : Int)) → True) →
    (l : Int) = (k : Int) - ((n : Int) - (k : Int)) →
    (n < 2 * k → (r : Rat) < ((n : Rat) + 1) / 2 ∧ DualContainingRS F n k) →
    Finset.Icc 1 r = Finset.Icc 1 r →
    (∃ Td : Finset Nat, Td = Finset.Icc 1 (r - l)) →
    c ≤ l →
    ∃ d' : Int, (n : Int) - (k : Int) + 1 ≤ d' ∧
      EAQECCExists F ((q : Int) + (c : Int) - 1) (2 * (k : Int) + 1 - (q : Int)) d' (c : Int)

end Audit.A2889s9
