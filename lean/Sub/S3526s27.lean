import Mathlib
import Audit.A3526
import Audit.A3526s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s27

theorem solution : Audit.A3526.claim_27 ↔ Audit.A3526s27.claim_1 := by
  have hmatch : ∀ F : Finset (Finset ℕ),
      Audit.A3526.matchNum F = Audit.A3526s27.matchingNumber F := by
    intro F
    rfl
  have hemc : ∀ n k s : ℕ,
      Audit.A3526.emcMax n k s = Audit.A3526s27.emcMax n k s := by
    intro n k s
    unfold Audit.A3526.emcMax Audit.A3526s27.emcMax
    unfold Audit.A3526.kSubsets Audit.A3526s27.groundSet
    apply congrArg (fun T : Finset (Finset (Finset ℕ)) => T.sup Finset.card)
    apply Finset.ext
    intro F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    have hpred : Audit.A3526.matchNum F < s + 1 ↔
        Audit.A3526s27.matchingNumber F ≤ s := by
      rw [hmatch F]
      omega
    constructor
    · intro h
      exact ⟨h.1, hpred.mp h.2⟩
    · intro h
      exact ⟨h.1, hpred.mpr h.2⟩
  constructor
  · intro h n k s hn hk hs hprod
    have hprod' : k * (s + 1) ≤ n := by
      rw [Nat.mul_comm k (s + 1)]
      exact hprod
    have h' := h n k s hk hs hprod'
    rw [hemc n k s, hemc (n - 1) k s, hemc (n - 1) (k - 1) s] at h'
    exact h'
  · intro h n k s hk hs hprod
    have hpos : 0 < k * (s + 1) := Nat.mul_pos hk (by omega)
    have hn : 0 < n := by omega
    have hprod' : (s + 1) * k ≤ n := by
      rw [Nat.mul_comm (s + 1) k]
      exact hprod
    have h' := h n k s hn hk hs hprod'
    rw [← hemc n k s, ← hemc (n - 1) k s, ← hemc (n - 1) (k - 1) s] at h'
    exact h'

end Sub.S3526s27
