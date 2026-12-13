import Mathlib
import Audit.A3041
import Audit.A3041s3

set_option autoImplicit false

namespace Sub.S3041s3

theorem solution : Audit.A3041.claim_3 ↔ Audit.A3041s3.claim_1 := by
  classical
  apply iff_of_false Audit.A3041.refute_claim_3
  intro hclaim
  have heval0 : ∀ t (w : Audit.A3041s3.Word 0 t), Audit.A3041s3.evalWord w = 1 := by
    intro t w
    cases t with
    | zero => rfl
    | succ t =>
        rcases w 0 with i | i
        · exact Fin.elim0 i
        · exact Fin.elim0 i
  have h1 : ∀ k t (w : Audit.A3041s3.Word k t),
      (if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) =
        ⨅ J : Subgroup (FreeGroup (Fin k)),
          ⨅ _ : Audit.A3041s3.evalWord w ∈ J,
            ⨅ _ : ¬False, (if J = ⊥ then (0 : ℕ∞) else 1) := by
    intro k t w
    by_cases hu : Audit.A3041s3.evalWord w = 1
    · rw [if_pos hu]
      apply le_antisymm bot_le
      have hmem : Audit.A3041s3.evalWord w ∈ (⊥ : Subgroup (FreeGroup (Fin k))) :=
        Subgroup.mem_bot.2 hu
      exact le_trans (iInf_le _ ⊥)
        (le_trans (iInf_le _ hmem)
          (le_trans (iInf_le _ (show ¬False from fun h => h)) (by simp)))
    · rw [if_neg hu]
      apply le_antisymm
      · refine le_iInf fun J => le_iInf fun hJ => le_iInf fun _ => ?_
        have hJne : J ≠ ⊥ := by
          intro he
          apply hu
          rw [he] at hJ
          exact Subgroup.mem_bot.1 hJ
        rw [if_neg hJne]
      · have htopne : (⊤ : Subgroup (FreeGroup (Fin k))) ≠ ⊥ := by
          intro he
          apply hu
          have hmem : Audit.A3041s3.evalWord w ∈ (⊥ : Subgroup (FreeGroup (Fin k))) := by
            rw [← he]
            exact Subgroup.mem_top _
          exact Subgroup.mem_bot.1 hmem
        exact le_trans (iInf_le _ ⊤)
          (le_trans (iInf_le _ (Subgroup.mem_top _))
            (le_trans (iInf_le _ (fun h => h)) (le_of_eq (if_neg htopne))))
  have h2 : ∀ k t (w : Audit.A3041s3.Word k t),
      (if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) = 0 ↔
        Audit.A3041s3.evalWord w = 1 := by
    intro k t w
    by_cases hu : Audit.A3041s3.evalWord w = 1
    · rw [if_pos hu]
      exact ⟨fun _ => hu, fun _ => rfl⟩
    · rw [if_neg hu]
      exact ⟨fun h => absurd h one_ne_zero, fun h => (hu h).elim⟩
  have h3 : ∀ k t (w : Audit.A3041s3.Word k t),
      (if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) ≠ ⊤ →
        (if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) ≤ (k : ℕ∞) := by
    intro k t w _
    by_cases hu : Audit.A3041s3.evalWord w = 1
    · rw [if_pos hu]
      exact bot_le
    · by_cases hk : k = 0
      · subst hk
        exact (hu (heval0 t w)).elim
      · rw [if_neg hu]
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast hk1
  obtain ⟨-, -, htopclaim⟩ := hclaim
    (fun k t w => if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1)
    (fun k J => if J = ⊥ then (0 : ℕ∞) else 1)
    (fun k J u => False) h1 h2 h3 2 le_rfl
  have hempty : ∀ t : ℕ, IsEmpty {w : Audit.A3041s3.Word 2 t //
      (if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) = ⊤} := by
    intro t
    refine ⟨fun ⟨w, hw⟩ => ?_⟩
    by_cases hu : Audit.A3041s3.evalWord w = 1
    · rw [if_pos hu] at hw
      exact absurd hw (by decide)
    · rw [if_neg hu] at hw
      exact absurd hw (by decide)
  have hb : ∀ t : ℕ, Audit.A3041s3.bCount
      (fun k t w => if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) 2 ⊤ t = 0 := by
    intro t
    unfold Audit.A3041s3.bCount
    exact Nat.card_eq_zero.mpr (Or.inl (hempty t))
  have htend0 : Filter.Tendsto
      (fun t : ℕ => ((Audit.A3041s3.bCount
        (fun k t w => if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) 2 ⊤ t : ℝ) ^
        ((t : ℝ)⁻¹))) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have htne : ((t : ℝ)⁻¹) ≠ 0 := by
      have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      positivity
    rw [hb t]
    simp [Real.zero_rpow htne]
  have hlim4 : Filter.Tendsto
      (fun t : ℕ => ((Audit.A3041s3.bCount
        (fun k t w => if Audit.A3041s3.evalWord w = 1 then (0 : ℕ∞) else 1) 2 ⊤ t : ℝ) ^
        ((t : ℝ)⁻¹))) Filter.atTop (nhds 4) := by
    have h := htopclaim
    norm_num at h ⊢
    exact h
  have h04 : (0 : ℝ) = 4 := tendsto_nhds_unique htend0 hlim4
  norm_num at h04

end Sub.S3041s3
