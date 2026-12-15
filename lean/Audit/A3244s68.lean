import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s68

def nextVal (L : List Int) : Int :=
  - ∑ k ∈ Finset.range L.length, (Nat.choose (3 * L.length) (3 * k) : Int) * L.getD k 0
def buildList : Nat → List Int
  | 0 => [1]
  | (n + 1) => let L := buildList n; L ++ [nextVal L]
def Aval (n : Nat) : Int := (buildList n).getD n 0
noncomputable def Wleh (n : Nat) : ℂ := if 3 ∣ n then (Aval (n / 3) : ℂ) else 0
noncomputable def om : ℂ := (-1 + Complex.sqrt (-3)) / 2
def claim_1 : Prop :=
  ∀ (n α : Nat), 0 < α → Wleh n =
    ∑ k ∈ Finset.range (n + 1), (-1 / 3 : ℂ) ^ k *
      (Nat.choose (α + n) (n - k) : ℂ) *
      (Nat.choose (α + k - 1) k : ℂ) *
      ∑ i1 ∈ Finset.range (k + 1),
        ∑ i2 ∈ Finset.range (k + 1 - i1),
          ((Nat.factorial k : ℂ) /
            ((Nat.factorial i1 : ℂ) * (Nat.factorial i2 : ℂ) *
              (Nat.factorial (k - i1 - i2) : ℂ))) *
          ((i1 : ℂ) + (i2 : ℂ) * om + ((k - i1 - i2 : Nat) : ℂ) * om ^ 2) ^ n

end Audit.A3244s68
