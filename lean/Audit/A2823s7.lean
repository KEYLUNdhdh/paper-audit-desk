import Mathlib

set_option autoImplicit false

namespace Audit.A2823s7

def MatU {K : Type} [Field K] {k : ℕ} (m : ℕ) (U : Submodule K (Fin k → K)) : Submodule K (Matrix (Fin k) (Fin m) K) where
  carrier := {M | ∀ j, (fun i => M i j) ∈ U}
  add_mem' := by
    intro M N hM hN j
    have h := U.add_mem (hM j) (hN j)
    have heq : (fun i => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := by
      funext i
      simp [Pi.add_apply]
    rw [heq]
    exact h
  zero_mem' := by
    intro j
    have heq : (fun i => (0 : Matrix (Fin k) (Fin m) K) i j) = 0 := by
      funext i
      simp
    rw [heq]
    exact U.zero_mem
  smul_mem' := by
    intro c M hM j
    have h := U.smul_mem c (hM j)
    have heq : (fun i => (c • M) i j) = c • (fun i => M i j) := by
      funext i
      simp [Pi.smul_apply]
    rw [heq]
    exact h

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k m : ℕ),
    (∃ p n : ℕ, p.Prime ∧ 0 < n ∧ Fintype.card K = p ^ n) →
    0 < k → 0 < m →
    ∀ U : Submodule K (Fin k → K),
      Module.finrank K (MatU m U) = m * Module.finrank K U

end Audit.A2823s7
