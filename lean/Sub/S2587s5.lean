import Mathlib
import Audit.A2587
import Audit.A2587s5

set_option autoImplicit false

namespace Sub.S2587s5

open Filter Topology

theorem solution : Audit.A2587.claim_5 ↔ Audit.A2587s5.claim_1 := by
  have htgen := Audit.A2587.tHalf_gen
  unfold Audit.A2587.GenPseudoHomog at htgen
  obtain ⟨htA, hfmap, hhom⟩ := htgen
  unfold Audit.A2587.IsTNorm at htA
  obtain ⟨hmap, hcomm, hassoc, hmono, hid⟩ := htA
  have htNorm : Audit.A2587s5.tNormProp Audit.A2587.tHalf := by
    unfold Audit.A2587s5.tNormProp
    exact ⟨hmap, hcomm, hassoc, hmono, hid⟩
  have hex : ∃ F : ℝ → ℝ → ℝ, Audit.A2587s5.genPseudoHomogProp Audit.A2587.tHalf F := by
    refine ⟨Audit.A2587.fHalf, ?_⟩
    unfold Audit.A2587s5.genPseudoHomogProp
    exact ⟨hfmap, hhom⟩
  have hleft : Audit.A2587s5.leftContDiagProp Audit.A2587.tHalf := by
    intro x0 hx0
    obtain ⟨hx00, hx01⟩ := hx0
    by_cases hle : x0 ≤ 1 / 2
    · have e0 : Audit.A2587.tHalf x0 x0 = 0 :=
        Audit.A2587.tHalf_diag_zero hx00 hx01 hle
      show Filter.Tendsto (fun x : ℝ => Audit.A2587.tHalf x x)
        (𝓝[Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0] x0) (𝓝 (Audit.A2587.tHalf x0 x0))
      rw [e0]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨hxI, hxlt⟩ := hx
      have hxlt2 : x < x0 := hxlt
      obtain ⟨hx0p, hx1p⟩ := hxI
      exact (Audit.A2587.tHalf_diag_zero hx0p hx1p (le_trans hxlt2.le hle)).symm
    · have hgt : (1 / 2 : ℝ) < x0 := lt_of_not_ge hle
      have e1 : Audit.A2587.tHalf x0 x0 = x0 :=
        Audit.A2587.tHalf_diag_self hx00 hx01 hgt
      show Filter.Tendsto (fun x : ℝ => Audit.A2587.tHalf x x)
        (𝓝[Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x0] x0) (𝓝 (Audit.A2587.tHalf x0 x0))
      rw [e1]
      refine Filter.Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with x hx hxgtm
      have hxgt2 : (1 / 2 : ℝ) < x := hxgtm
      obtain ⟨hxI, hxlt⟩ := hx
      obtain ⟨hx0p, hx1p⟩ := hxI
      exact (Audit.A2587.tHalf_diag_self hx0p hx1p hxgt2).symm
  have hnot : ¬ Audit.A2587s5.claim_1 := by
    intro hclaim
    have heqiv := hclaim Audit.A2587.tHalf htNorm hex
    have hcont : ContinuousOn (Audit.A2587s5.diagT Audit.A2587.tHalf)
        (Set.Ioo (0 : ℝ) 1) := heqiv.mp hleft
    have hc := hcont.continuousAt (Ioo_mem_nhds
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))
    have hc2 : Filter.Tendsto (fun x : ℝ => Audit.A2587.tHalf x x)
        (𝓝 (1 / 2 : ℝ)) (𝓝 (Audit.A2587.tHalf (1 / 2) (1 / 2))) := hc
    rw [Audit.A2587.tHalf_diag_zero (by norm_num) (by norm_num) (le_refl _)] at hc2
    have hlim0 : Filter.Tendsto (fun x : ℝ => Audit.A2587.tHalf x x)
        (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := hc2.mono_left nhdsWithin_le_nhds
    have hlim1 : Filter.Tendsto (fun x : ℝ => Audit.A2587.tHalf x x)
        (𝓝[>] (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      refine Filter.Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with x hxgt hxlt
      have hxgt2 : (1 / 2 : ℝ) < x := hxgt
      have hxlt2 : x < 1 := hxlt
      exact (Audit.A2587.tHalf_diag_self (by linarith) hxlt2 hxgt2).symm
    have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim0
    norm_num at heq
  constructor
  · intro h
    exact False.elim (Audit.A2587.refute_claim_5 h)
  · intro h
    exact False.elim (hnot h)

end Sub.S2587s5
