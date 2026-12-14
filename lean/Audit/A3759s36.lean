import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s36

def claim_1 : Prop :=
  ∀ (k r d : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    0 < r → 0 < k → 2 ≤ d →
    ∃ (n : ℕ) (C : Fin n → (Fin k → F)),
      n - k = (k + r - 1) / r + d - 2 ∧
      (∃ e : Fin k → Fin n, Function.Injective e ∧
        ∀ i : Fin k, C (e i) = Pi.single i 1) ∧
      (∃ I : Finset (Fin n), I.card = k ∧
        LinearIndependent F (fun i : (↑I : Type) => C i.val) ∧
        ∀ i ∈ I, ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
          C i ∈ Submodule.span F (C '' (R : Set (Fin n)))) ∧
      (∀ S : Finset (Fin n),
        ¬LinearIndependent F (fun i : (↑S : Type) => C i.val) →
        S.card ≤ n - d)

end Audit.A3759s36
