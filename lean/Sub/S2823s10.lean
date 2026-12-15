import Mathlib
import Audit.A2823
import Audit.A2823s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s10

theorem solution : Audit.A2823.claim_10 ↔ Audit.A2823s10.claim_1 := by
  have hqb : ∀ (q : ℕ) (s t : ℤ),
      Audit.A2823.qBinom q s t = Audit.A2823s10.gauss (q : ℚ) s t := by
    intro q s t
    unfold Audit.A2823.qBinom Audit.A2823s10.gauss
    by_cases h : s < 0 ∨ t < 0 ∨ t > s
    · simp only [if_pos h]
    · simp only [if_neg h]
      have hs : 0 ≤ s := by omega
      have ht : 0 ≤ t := by omega
      have hts : t ≤ s := by omega
      by_cases h0 : t = 0
      · simp only [if_pos h0]
      · simp only [if_neg h0]
        refine Finset.prod_bij' (fun (i : ℕ) _ => (i : ℤ)) (fun (j : ℤ) _ => j.toNat) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢
          omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj ⊢
          omega
        · intro i hi
          exact Int.toNat_natCast i
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact Int.toNat_of_nonneg (by omega)
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          have hexp : s - (i : ℤ) + 1 = ((s.toNat - i + 1 : ℕ) : ℤ) := by omega
          rw [hexp, zpow_natCast, zpow_natCast]
  constructor
  · intro h10 F _ _ _ _ k m hk _ t s _ htk _ hsk X hX
    have h := h10 F k hk t s htk hsk X hX
    rw [h, hqb]
  · intro h1 F _ _ k hk t s htk hsk X hX
    haveI : DecidableEq F := Classical.decEq F
    have hpp : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
    have h := h1 F hpp k 1 hk Nat.one_pos t s (Nat.zero_le t) htk (Nat.zero_le s) hsk X hX
    rw [h, hqb]

end Sub.S2823s10
