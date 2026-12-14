import Mathlib
import Audit.A3470
import Audit.A3470s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3470s1

theorem solution : Audit.A3470.claim_1 ↔ Audit.A3470s1.claim_1 := by
  have hA_point : ∀ a b : ZMod 4,
      Audit.A3470.hc (Audit.A3470.gyBeta a) (Audit.A3470.gyBeta b) +
        Audit.A3470.hc (Audit.A3470.gyGamma a) (Audit.A3470.gyGamma b) =
        Audit.A3470.leeWt (a - b) := by
    decide
  have hB_point : ∀ a b : ZMod 4,
      (if Audit.A3470s1.betaMap a ≠ Audit.A3470s1.betaMap b then 1 else 0) +
        (if Audit.A3470s1.gammaMap a ≠ Audit.A3470s1.gammaMap b then 1 else 0) =
        Audit.A3470s1.leeWeight (a - b) := by
    decide
  have hA : Audit.A3470.claim_1 := by
    intro n a b
    unfold Audit.A3470.hamPair Audit.A3470.grayPair Audit.A3470.leeDist
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hA_point (a i) (b i)
  have hB : Audit.A3470s1.claim_1 := by
    intro n a b
    have hcast_eq : n + n = 2 * n := by ring
    have key : Audit.A3470s1.hamDist (Audit.A3470s1.grayMap a) (Audit.A3470s1.grayMap b) =
        (∑ i : Fin n, if Audit.A3470s1.betaMap (a i) ≠ Audit.A3470s1.betaMap (b i) then 1 else 0) +
          (∑ i : Fin n, if Audit.A3470s1.gammaMap (a i) ≠ Audit.A3470s1.gammaMap (b i) then 1 else 0) := by
      unfold Audit.A3470s1.hamDist
      rw [← Equiv.sum_comp (finCongr hcast_eq)
        (fun i => if Audit.A3470s1.grayMap a i ≠ Audit.A3470s1.grayMap b i then (1 : Nat) else 0)]
      rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        have hi : i.val < n := i.isLt
        have hval : (finCongr hcast_eq (Fin.castAdd n i)).val = i.val := rfl
        simp [Audit.A3470s1.grayMap, hval, hi]
      · apply Finset.sum_congr rfl
        intro i _
        have hi : ¬ n + i.val < n := by omega
        have hval : (finCongr hcast_eq (Fin.natAdd n i)).val = n + i.val := rfl
        simp [Audit.A3470s1.grayMap, hval, hi]
    rw [key, ← Finset.sum_add_distrib]
    unfold Audit.A3470s1.leeDist
    exact Finset.sum_congr rfl fun i _ => hB_point (a i) (b i)
  exact ⟨fun _ => hB, fun _ => hA⟩

end Sub.S3470s1
