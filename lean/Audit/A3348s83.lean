import Mathlib

set_option autoImplicit false

namespace Audit.A3348s83

noncomputable def interpPoly (p : ℕ) [Fact p.Prime] (u : {x : ZMod p // x ≠ 0} → ZMod p) : Polynomial (ZMod p) :=
  Lagrange.interpolate Finset.univ (fun x => x.1) u
def IsDeepHole (p k : ℕ) [Fact p.Prime] (u : {x : ZMod p // x ≠ 0} → ZMod p) : Prop :=
  (∃ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 ∧ (interpPoly p u - f).degree = ((p - 1 - k : ℕ) : WithBot ℕ)) ∧
  ∀ f : Polynomial (ZMod p), f.natDegree ≤ k - 1 → ((p - 1 - k : ℕ) : WithBot ℕ) ≤ (interpPoly p u - f).degree
def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → k ≤ p - 1 →
    ∀ u : {x : ZMod p // x ≠ 0} → ZMod p,
      ((interpPoly p u).degree = (k : WithBot ℕ) ↔ IsDeepHole p k u)

end Audit.A3348s83
