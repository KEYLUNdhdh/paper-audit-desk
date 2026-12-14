import Mathlib
import Audit.A3489
import Audit.A3489s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s10

lemma corr_eq_CkLABS {N : ℕ} (s : Fin N → Bool) (s' : ℕ → ℤ) (k : ℕ)
    (hs : ∀ i : Fin N, Audit.A3489.spinVal (s i) = s' (i.1 + 1)) :
    Audit.A3489.corr s k = Audit.A3489s10.CkLABS N s' k := by
  unfold Audit.A3489.corr Audit.A3489s10.CkLABS
  refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    ext
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i _
    have h1 : Audit.A3489.spinVal (s ⟨i.1, by omega⟩) = s' (i.1 + 1) := hs ⟨i.1, by omega⟩
    have h2 : Audit.A3489.spinVal (s ⟨i.1 + k, by omega⟩) = s' (i.1 + 1 + k) := by
      rw [Nat.add_right_comm]
      exact hs ⟨i.1 + k, by omega⟩
    rw [h1, h2]

theorem solution : Audit.A3489.claim_10 ↔ Audit.A3489s10.claim_1 := by
  constructor
  · intro h N k s' hk1 hkN hs'
    let s : Fin N → Bool := fun i => decide (s' (i.1 + 1) = 1)
    have hs : ∀ i : Fin N, Audit.A3489.spinVal (s i) = s' (i.1 + 1) := by
      intro i
      rcases hs' (i.1 + 1) (by omega) (by omega) with h1 | h1 <;>
        simp [s, Audit.A3489.spinVal, h1]
    rw [← corr_eq_CkLABS s s' k hs, ← corr_eq_CkLABS s s' (N - k) hs]
    exact h N s k (by omega) hk1 hkN
  · intro h N s k _ hk1 hkN
    let s' : ℕ → ℤ := fun i =>
      if hi : 1 ≤ i ∧ i ≤ N then Audit.A3489.spinVal (s ⟨i - 1, by omega⟩) else 1
    have hs' : ∀ i : ℕ, 1 ≤ i → i ≤ N → s' i = 1 ∨ s' i = -1 := by
      intro i hi1 hiN
      simp only [s', hi1, hiN, and_self, ↓reduceDIte, Audit.A3489.spinVal]
      cases s ⟨i - 1, by omega⟩ <;> simp
    have hs : ∀ i : Fin N, Audit.A3489.spinVal (s i) = s' (i.1 + 1) := by
      intro i
      have hi1 : 1 ≤ i.1 + 1 := by omega
      have hiN : i.1 + 1 ≤ N := by omega
      simp only [s', hi1, hiN, and_self, ↓reduceDIte, Nat.add_sub_cancel]
    rw [corr_eq_CkLABS s s' k hs, corr_eq_CkLABS s s' (N - k) hs]
    exact h N k s' hk1 hkN hs'

end Sub.S3489s10
