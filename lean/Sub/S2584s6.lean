import Mathlib
import Audit.A2584
import Audit.A2584s6

set_option autoImplicit false

namespace Sub.S2584s6

open Filter

theorem solution : Audit.A2584.claim_6 ↔ Audit.A2584s6.claim_1 := by
  have hA : ¬ Audit.A2584.claim_6 := Audit.A2584.refute_claim_6
  have hTnorm : ∀ T : ℝ → ℝ → ℝ, Audit.A2584.IsTNorm T → Audit.A2584s6.IsTNorm T := by
    intro T h
    unfold Audit.A2584.IsTNorm at h
    unfold Audit.A2584s6.IsTNorm
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact h1 x y hx hy
    · intro x hx y hy
      exact h2 x y hx hy
    · intro x hx y hy z hz
      exact h3 x y z hx hy hz
    · intro x hx y hy z hz hyz
      exact h4 x y z hx hy hz hyz
    · intro x hx
      exact h5 x hx
  have hGenHalf : Audit.A2584s6.IsGeneralPseudoHomogeneous Audit.A2584.tHalf Audit.A2584.fHalf := by
    have h := Audit.A2584.tHalf_gen
    unfold Audit.A2584.GenPseudoHomog at h
    unfold Audit.A2584s6.IsGeneralPseudoHomogeneous
    obtain ⟨hT, hF, hHom⟩ := h
    refine ⟨hTnorm _ hT, ?_, ?_⟩
    · intro x hx y hy
      exact hF x y hx hy
    · intro x hx y hy lam hlam
      exact hHom x y lam hx hy hlam
  have hS : ¬ Audit.A2584s6.claim_1 := by
    intro h
    have hmem34 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩
    have hlim : Filter.Tendsto (fun x : ℝ => Audit.A2584s6.deltaT Audit.A2584.tHalf x) (nhdsWithin (3 / 4 : ℝ) (Set.Ioc (3 / 4 : ℝ) 1)) (nhds (3 / 4 : ℝ)) := by
      refine Filter.Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))] with x hxself hxlt
      have hxlt' : x < (1 : ℝ) := hxlt
      have hxgt : (1 / 2 : ℝ) < x := lt_trans (by norm_num) (Set.mem_Ioc.mp hxself).1
      exact (Audit.A2584.tHalf_diag_self (by linarith) hxlt' hxgt).symm
    obtain ⟨-, -, hiii⟩ := h Audit.A2584.tHalf Audit.A2584.fHalf (3 / 4) hGenHalf hmem34 hlim
    have h14 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    rcases hiii with hmin | ⟨-, c, hc0, hc1, hform⟩
    · have hcontra := hmin (1 / 4) h14 (1 / 4) h14
      rw [Audit.A2584.tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num), min_self] at hcontra
      norm_num at hcontra
    · by_cases hc2 : c ≤ 1 / 2
      · have hcontra := (hform (1 / 2) h12 (1 / 2) h12).2 (by
          rintro ⟨-, -, -, -, hnotQ⟩
          exact hnotQ ⟨hc2, by norm_num, hc2, by norm_num⟩)
        rw [Audit.A2584.tHalf_diag_zero (by norm_num) (by norm_num) (le_refl _), min_self] at hcontra
        norm_num at hcontra
      · have hcgt : (1 / 2 : ℝ) < c := lt_of_not_ge hc2
        set a : ℝ := (1 / 2 + c) / 2 with ha
        have ha0 : (0 : ℝ) < a := by rw [ha]; linarith
        have ha1 : a < 1 := by rw [ha]; linarith
        have hagt : (1 / 2 : ℝ) < a := by rw [ha]; linarith
        have haltc : a < c := by rw [ha]; linarith
        have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨ha0.le, ha1.le⟩
        have hcontra := (hform a haIcc a haIcc).1 ⟨ha0, ha1, ha0, ha1, by
          rintro ⟨h1, -, -, -⟩
          linarith⟩
        rw [Audit.A2584.tHalf_diag_self ha0 ha1 hagt] at hcontra
        linarith
  exact ⟨fun h => absurd h hA, fun h => absurd h hS⟩

end Sub.S2584s6
