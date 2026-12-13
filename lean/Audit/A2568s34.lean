import Mathlib

set_option autoImplicit false

namespace Audit.A2568s34

noncomputable def assocLaguerreFun (d m : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    ((-1 : ℂ) ^ k) * (Nat.choose m (d - k) : ℂ) * y ^ k /
      (Nat.factorial k : ℂ)

noncomputable def mixedCharFun (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : ℂ :=
  ∑ c : Fin d → Option (Fin m),
    ((-1 : ℂ) ^ (Finset.univ.filter (fun j => c j ≠ Option.none)).card) *
    (∏ j1 : Fin d, ∏ j2 : Fin d,
      if j1 = j2 then (1 : ℂ)
      else if c j1 = c j2 ∧ c j1 ≠ Option.none then 0 else 1) *
    Matrix.det (fun i j =>
      match c j with
      | Option.none => if i = j then x else 0
      | Option.some k => A k i j)

def claim_1 : Prop :=
  ∀ d m : ℕ, 0 < d → 0 < m →
    ∀ A : Fin m → Matrix (Fin d) (Fin d) ℂ,
      (∀ p q : Fin d, ∑ i : Fin m, A i p q = if p = q then (1 : ℂ) else 0) →
      (∀ i : Fin m, ∑ p : Fin d, A i p p = (d : ℂ) / (m : ℂ)) →
      (∀ i : Fin m, ∀ p q : Fin d,
        A i p q = if p = q then (1 / (m : ℂ)) else 0) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x : ℂ,
        mixedCharFun d m A x = c * assocLaguerreFun d m ((m : ℂ) * x)

end Audit.A2568s34
