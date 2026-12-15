import Audit.A4011
import Audit.A4011s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4043

open Audit.A4011 Audit.A4011s3
open scoped Classical Topology
open Filter Finset

open Polynomial

theorem series_id (a b n : ℕ) (z : ℂ) :
    (∑' k : ℕ, padeSeries a b n k * (z⁻¹)^k) = nikishinApproximation a b n z := by
  unfold nikishinApproximation
  refine tsum_congr fun k => ?_
  unfold padeSeries
  rw [show Icc 1 n = Ico 1 (n+1) by ext; simp,prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp [add_comm,add_assoc]

theorem transfer_pade (h : Audit.A4011s3.claim_1) : Audit.A4011.claim_3 := by
  intro a b n hb hba
  obtain ⟨Q,hq,hs,H,hH,hE⟩ := h a b n hb hba
  have hf (z : ℂ) : nikishinLinearForm a Q z = padeForm a Q z := by
    simp only [nikishinLinearForm,padeForm,one_div,nikL,rivoalPolylogComplex]
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i hi
    have hh := (mem_Icc.mp hi)
    exact natDegree_le_of_degree_le (by simpa only [ite_eq_left hh] using hq i (hh.2.trans hba))
  · intro i hi hne
    have hd := hq i hi
    rw [ite_eq_right (by omega : ¬(1 ≤ i ∧ i ≤ b)),degree_lt_iff_coeff_zero] at hd
    split
    · rename_i hn
      subst n
      ext t
      rw [hd _ (by omega),coeff_zero]
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => hd m (by omega))
  · intro z hz
    rw [hf, ← series_id, (hs z hz).tsum_eq]
  · have hc : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < ‖H 0‖+1 :=
      hH.continuousAt.norm.eventually (gt_mem_nhds (by simp))
    obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp (hc.and (eventually_nhdsWithin_iff.mp hE))
    refine ⟨‖H 0‖+1,δ⁻¹+2,by positivity,by have := inv_pos.mpr hδ; linarith,?_⟩
    intro z hz
    have hl : δ⁻¹ < ‖z‖ := by linarith
    have hn : z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hδ).trans hl)
    have hd : dist z⁻¹ 0 < δ := by
      rw [dist_zero_right,norm_inv]
      exact (inv_lt_comm₀ (norm_pos_iff.mpr hn) hδ).mpr hl
    obtain ⟨h₁,h₂⟩ := hp hd
    specialize h₂ (show z⁻¹ ≠ 0 from inv_ne_zero hn)
    rw [inv_inv] at h₂
    rw [hf,h₂,norm_mul,norm_pow,norm_inv,inv_pow,
      show 1 - (a:ℤ)*n-b = -((a*n+b-1:ℕ):ℤ) by
        rw [Nat.cast_sub (by omega : 1 ≤ a*n+b)]
        push_cast
        ring,zpow_neg,zpow_natCast,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁.le (by positivity)

theorem solution : Audit.A4011.claim_3 ↔ Audit.A4011s3.claim_1 := by
  exact ⟨fun h => False.elim (refute_claim_3 h),transfer_pade⟩

end Sub.S4043
