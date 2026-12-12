import Mathlib

set_option autoImplicit false

namespace Audit.A2678s34

noncomputable def mixedCharValue {d m : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin d),
    (if Equiv.Perm.sign σ = 1 then (1 : ℂ) else -1) *
      ∑ f : Fin d → Option (Fin m),
        (if ∀ i : Fin m, ∀ j1 j2 : Fin d,
              f j1 = Option.some i → f j2 = Option.some i → j1 = j2 then
            ∏ j : Fin d, match f j with
              | none => if j = σ j then x else 0
              | some i => A i j (σ j)
          else 0) *
          (-1 : ℂ) ^ (Finset.univ.filter (fun j => (f j).isSome = true)).card

noncomputable def laguerreValue (d m : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℂ) ^ k *
    (Nat.choose m (d - k) : ℂ) * y ^ k / (Nat.factorial k : ℂ)

def claim_1 : Prop :=
  ∀ d m : ℕ, ∀ A : Fin m → Matrix (Fin d) (Fin d) ℂ,
    0 < d → 0 < m →
    (∑ i, A i) = 1 →
    (∀ i, (A i).IsHermitian ∧
      ∀ v : Fin d → ℂ, 0 ≤ (∑ j, star (v j) * ((A i).mulVec v) j).re) →
    (∀ i, Matrix.trace (A i) = (d : ℂ) / (m : ℂ)) →
    (∀ i, A i = (1 / (m : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : ℂ,
      mixedCharValue A x = c * laguerreValue d m ((m : ℂ) * x)

end Audit.A2678s34
