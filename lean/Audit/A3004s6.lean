import Mathlib

set_option autoImplicit false

namespace Audit.A3004s6

def permutedMonomial (k : ℕ) (π : Equiv.Perm (Fin k)) :
    (Fin k → ℝ) → ℝ :=
  fun x => ∏ i : Fin k, x (π i) ^ i.val

def vandermondeProduct (k : ℕ) : (Fin k → ℝ) → ℝ :=
  fun x =>
    ∏ i : Fin k,
      (Finset.univ.filter (fun j => i < j)).prod
        (fun j => x j - x i)

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ x : Fin k → ℝ,
      (∑ π : Equiv.Perm (Fin k),
        (π.sign : ℝ) * permutedMonomial k π x) =
      vandermondeProduct k x

end Audit.A3004s6
