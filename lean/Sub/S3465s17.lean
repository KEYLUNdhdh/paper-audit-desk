import Mathlib
import Audit.A3465
import Audit.A3465s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s17

theorem solution : Audit.A3465.claim_17 ↔ Audit.A3465s17.claim_1 := by
  have hnot17 : ¬ Audit.A3465.claim_17 := by
    intro h
    set m := Nat.ceil ((1 / 200000000 : ℝ)⁻¹) with hm
    have hmpos : 0 < m := by
      rw [hm]
      exact Nat.ceil_pos.mpr (by positivity)
    have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    haveI : DecidableRel ((⊤ : SimpleGraph (Fin m)).Adj) :=
      fun a b => inferInstanceAs (Decidable (a ≠ b))
    have hfilter :
        (Finset.univ.offDiag.filter
          fun p => ¬ (⊤ : SimpleGraph (Fin m)).Adj p.1 p.2) = ∅ := by
      ext p
      simp [SimpleGraph.top_adj]
    have hnon :
        (((Finset.univ : Finset (Fin m)).offDiag.filter
          fun p => ¬ (⊤ : SimpleGraph (Fin m)).Adj p.1 p.2).card : ℝ)
          ≤ (1 / 200000000 : ℝ) * (m : ℝ) ^ 2 := by
      rw [hfilter]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    have key := h 3 (by norm_num) (1 / 20) (1 / 200000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      m (by rw [hm]) ⊤ hnon
    have hdeg : ∀ v : Fin m, (⊤ : SimpleGraph (Fin m)).degree v ≤ m - 1 := by
      intro v
      have hsub : (⊤ : SimpleGraph (Fin m)).neighborFinset v ⊆ Finset.univ.erase v := by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have hx' : (⊤ : SimpleGraph (Fin m)).Adj v x := by
          simpa using hx
        simp only [SimpleGraph.top_adj] at hx'
        exact Ne.symm hx'
      calc (⊤ : SimpleGraph (Fin m)).degree v
          = ((⊤ : SimpleGraph (Fin m)).neighborFinset v).card := rfl
        _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
        _ = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
              Fintype.card_fin]
    have hsum : ∑ v : Fin m, (⊤ : SimpleGraph (Fin m)).degree v ≤ m * (m - 1) := by
      calc ∑ v : Fin m, (⊤ : SimpleGraph (Fin m)).degree v
          ≤ ∑ _v : Fin m, (m - 1) := Finset.sum_le_sum fun v _ => hdeg v
        _ = m * (m - 1) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hE2nat : 2 * (⊤ : SimpleGraph (Fin m)).edgeFinset.card ≤ m * (m - 1) := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact hsum
    have hcast : ((2 * (⊤ : SimpleGraph (Fin m)).edgeFinset.card : ℕ) : ℝ)
        ≤ ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hE2nat
    have hm1 : 1 ≤ m := hmpos
    have hE2 : (2 : ℝ) * ((⊤ : SimpleGraph (Fin m)).edgeFinset.card : ℝ)
        ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      push_cast [Nat.cast_sub hm1] at hcast
      exact hcast
    have hposprod : 0 < (1 / 2 - 1 / 200000000 : ℝ) * (m : ℝ) ^ 2 :=
      mul_pos (by norm_num) (pow_pos hmreal 2)
    have hm2le : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith [hmreal]
    have hle1 : (2 : ℝ) * ((1 - 1 / 200000000 : ℝ) * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
      calc (2 : ℝ) * ((1 - 1 / 200000000 : ℝ) * (m : ℝ) ^ 2)
          ≤ (2 : ℝ) * ((⊤ : SimpleGraph (Fin m)).edgeFinset.card : ℝ) :=
            mul_le_mul_of_nonneg_left key (by norm_num)
        _ ≤ (m : ℝ) * ((m : ℝ) - 1) := hE2
        _ ≤ (m : ℝ) ^ 2 := hm2le
    have hpos2 : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hmreal 2
    nlinarith [key, hle1, hposprod, hpos2]
  have hnot1 : ¬ Audit.A3465s17.claim_1 := by
    intro h
    have key := h 3 (1 / 20) 2 1 0 100
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num⟩
    simp only [Audit.A3465s17.RightHandSide] at key
    norm_num at key
  exact ⟨fun hh => absurd hh hnot17, fun hh => absurd hh hnot1⟩

end Sub.S3465s17
