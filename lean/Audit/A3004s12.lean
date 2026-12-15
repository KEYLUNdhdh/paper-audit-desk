import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s12

noncomputable def deltaK (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  (∏ i : Fin k, (1 - 2 * MvPolynomial.X i)) * (∏ p ∈ Finset.filter (fun p : Fin k × Fin k => p.1 < p.2) Finset.univ, (MvPolynomial.X p.2 - MvPolynomial.X p.1) * (MvPolynomial.X p.2 + MvPolynomial.X p.1 - 1))
noncomputable def numeratorFk (k : ℕ) (a : Fin k → ℕ) : MvPolynomial (Fin k) ℚ :=
  (∏ i : Fin k, (MvPolynomial.X i) ^ (k + i.val + 1 - a i)) * deltaK k
noncomputable def denominatorFk (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ i : Fin k, ((MvPolynomial.X i) ^ (2 * k) * (1 - MvPolynomial.X i) ^ (2 * k))
noncomputable def signedAct (k : ℕ) (g : Equiv.Perm (Fin k) × (Fin k → Bool)) (p : MvPolynomial (Fin k) ℚ) : MvPolynomial (Fin k) ℚ :=
  MvPolynomial.aeval (fun i => if g.2 i then 1 - MvPolynomial.X (g.1 i) else MvPolynomial.X (g.1 i)) p
def claim_1 : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ),
    (∀ i j : Fin k, i ≤ j → a j ≤ a i) →
    (∀ i : Fin k, 2 ≤ a i) →
    (∀ i : Fin k, a i ≤ k) →
    (∑ g : Equiv.Perm (Fin k) × (Fin k → Bool), signedAct k g (numeratorFk k a) * ∏ h ∈ Finset.filter (fun h => h ≠ g) Finset.univ, signedAct k h (denominatorFk k)) = 0

end Audit.A3004s12
