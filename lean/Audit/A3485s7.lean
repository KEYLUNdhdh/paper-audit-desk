import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s7

def gcdList : List ℤ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd (Int.natAbs x) (gcdList xs)
def IsDirCharMod (χ : ℤ → ℂ) (n d : ℕ) : Prop :=
  (∀ a : ℤ, χ (a + (n : ℤ)) = χ a)
    ∧ (∀ a b : ℤ, χ (a * b) = χ a * χ b)
    ∧ (∀ a : ℤ, ¬ Nat.Coprime (Int.natAbs a) n → χ a = 0)
    ∧ (∃ χstar : ℤ → ℂ,
        (∀ a : ℤ, χstar (a + (d : ℤ)) = χstar a)
          ∧ (∀ a : ℤ, Nat.Coprime (Int.natAbs a) n → χ a = χstar a)
          ∧ (∀ a : ℤ, ¬ Nat.Coprime (Int.natAbs a) d → χstar a = 0))
def claim_1 : Prop :=
  ∀ (n m k : ℕ) (F : ℕ → ℂ) (s : Fin m → ℤ) (w : Fin k → ℤ)
      (χ : Fin m → ℤ → ℂ) (d : Fin m → ℕ),
    (∀ j : Fin m, d j ∣ n)
      → (∀ j : Fin m, IsDirCharMod (χ j) n (d j))
      → (∃ j : Fin m, 1 < Nat.gcd (Int.natAbs (s j)) (d j))
      → (∑ a ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 n),
          ∑ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
            F (gcdList (((List.finRange m).map (fun j => (a j : ℤ) - s j))
              ++ ((List.finRange k).map (fun l => (b l : ℤ)))
              ++ [(n : ℤ)]))
              * (∏ j : Fin m, χ j (a j))
              * (∏ l : Fin k,
                  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (b l : ℂ)) / (n : ℂ))))
        = 0

end Audit.A3485s7
