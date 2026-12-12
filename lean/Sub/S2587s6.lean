import Mathlib
import Audit.A2587
import Audit.A2587s6

set_option autoImplicit false

namespace Sub.S2587s6

open Filter Topology

theorem solution : Audit.A2587.claim_6 ↔ Audit.A2587s6.claim_1 := by
  have hnot1 : ¬ Audit.A2587.claim_6 := Audit.A2587.refute_claim_6
  have hnot2 : ¬ Audit.A2587s6.claim_1 := by
    intro h
    have htmap : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        0 ≤ Audit.A2587.tHalf x y ∧ Audit.A2587.tHalf x y ≤ 1 := by
      intro x y hx0 hx1 hy0 hy1
      exact Set.mem_Icc.mp (Audit.A2587.tHalf_mem_Icc
        (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨hy0, hy1⟩))
    have hfmap : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        0 ≤ Audit.A2587.fHalf x y ∧ Audit.A2587.fHalf x y ≤ 1 := by
      intro x y hx0 hx1 hy0 hy1
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨hx0, hx1⟩
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨hy0, hy1⟩
      have hxy : x * y ∈ Set.Icc (0 : ℝ) 1 := Audit.A2587.icc01_mul_mem hx hy
      show 0 ≤ Audit.A2587.tHalf x (x * y) ∧ Audit.A2587.tHalf x (x * y) ≤ 1
      exact Set.mem_Icc.mp (Audit.A2587.tHalf_mem_Icc hx hxy)
    have hcomm : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        Audit.A2587.tHalf x y = Audit.A2587.tHalf y x := by
      intro x y _ _ _ _
      exact Audit.A2587.tHalf_comm x y
    have hassoc : ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
        Audit.A2587.tHalf x (Audit.A2587.tHalf y z) =
          Audit.A2587.tHalf (Audit.A2587.tHalf x y) z := by
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      exact Audit.A2587.tHalf_assoc (Set.mem_Icc.mpr ⟨hx0, hx1⟩)
        (Set.mem_Icc.mpr ⟨hy0, hy1⟩) (Set.mem_Icc.mpr ⟨hz0, hz1⟩)
    have hmono : ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
        y ≤ z → Audit.A2587.tHalf x y ≤ Audit.A2587.tHalf x z := by
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1 hyz
      rw [Audit.A2587.tHalf_comm x y, Audit.A2587.tHalf_comm x z]
      exact Audit.A2587.tHalf_mono (Set.mem_Icc.mpr ⟨hy0, hy1⟩)
        (Set.mem_Icc.mpr ⟨hz0, hz1⟩) (Set.mem_Icc.mpr ⟨hx0, hx1⟩) hyz
    have hid1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Audit.A2587.tHalf x 1 = x := by
      intro x hx0 hx1
      exact Audit.A2587.tHalf_one_right (Set.mem_Icc.mpr ⟨hx0, hx1⟩)
    have hhomog : ∀ x y lam : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        0 ≤ lam → lam ≤ 1 →
        Audit.A2587.tHalf (lam * x) (lam * y) =
          Audit.A2587.fHalf lam (Audit.A2587.tHalf x y) := by
      intro x y lam hx0 hx1 hy0 hy1 hl0 hl1
      exact Audit.A2587.tHalf_homog x y lam (Set.mem_Icc.mpr ⟨hx0, hx1⟩)
        (Set.mem_Icc.mpr ⟨hy0, hy1⟩) (Set.mem_Icc.mpr ⟨hl0, hl1⟩)
    have hlim : Tendsto (fun x => Audit.A2587.tHalf x x)
        (nhdsWithin (3 / 4 : ℝ) (Set.Ioi (3 / 4 : ℝ) ∩ Set.Icc (0 : ℝ) 1))
        (nhds (3 / 4 : ℝ)) := by
      refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (show (1 / 2 : ℝ) < 3 / 4 by norm_num)),
        mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))]
        with x _ hxgt hxlt
      have hxgt' : (1 / 2 : ℝ) < x := hxgt
      have hxlt' : x < 1 := hxlt
      exact (Audit.A2587.tHalf_diag_self (by linarith) hxlt' hxgt').symm
    obtain ⟨-, -, hiii⟩ := h Audit.A2587.tHalf Audit.A2587.fHalf (3 / 4 : ℝ)
      htmap hfmap hcomm hassoc hmono hid1 hhomog
      ⟨by norm_num, by norm_num⟩ hlim
    rcases hiii with hmin | ⟨-, c, hc0, hc1, hform⟩
    · have hcontra := hmin (1 / 4 : ℝ) (1 / 4 : ℝ)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Audit.A2587.tHalf_diag_zero (by norm_num) (by norm_num)
        (by norm_num), min_self] at hcontra
      norm_num at hcontra
    · by_cases hc2 : c ≤ 1 / 2
      · have hcontra := (hform (1 / 2 : ℝ) (1 / 2 : ℝ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
          (fun hcon => hcon.2 ⟨⟨hc2, by norm_num⟩, ⟨hc2, by norm_num⟩⟩)
        rw [Audit.A2587.tHalf_diag_zero (by norm_num) (by norm_num)
          (le_refl _), min_self] at hcontra
        norm_num at hcontra
      · have hcgt : (1 / 2 : ℝ) < c := lt_of_not_ge hc2
        set a : ℝ := (1 / 2 + c) / 2 with ha
        have ha0 : (0 : ℝ) < a := by rw [ha]; linarith
        have ha1 : a < 1 := by rw [ha]; linarith
        have hagt : (1 / 2 : ℝ) < a := by rw [ha]; linarith
        have haltc : a < c := by rw [ha]; linarith
        have hcontra := (hform a a ha0.le ha1.le ha0.le ha1.le).1
          ⟨⟨⟨ha0, ha1⟩, ⟨ha0, ha1⟩⟩, fun hb => (not_le.mpr haltc) hb.1.1⟩
        rw [Audit.A2587.tHalf_diag_self ha0 ha1 hagt] at hcontra
        linarith
  exact ⟨fun hh => absurd hh hnot1, fun hh => absurd hh hnot2⟩

end Sub.S2587s6
