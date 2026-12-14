import Mathlib
import Audit.A3308
import Audit.A3308s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s15

theorem solution : Audit.A3308.claim_15 ↔ Audit.A3308s15.claim_1 := by
  have hnot15 : ¬ Audit.A3308.claim_15 := by
    intro hc
    obtain ⟨hmono, hconvex, himage⟩ :=
      hc (1 : ℕ) (1 : ℕ) ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) (by simp [Audit.A3308.positiveGrid])
    have hf : ∀ t : ℝ, 0 < t → Audit.A3308.fR ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) 2 t = 1 := by
      intro t ht
      have hGpos : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos (by linarith)
      have hGne : Real.Gamma (1 + t) ≠ 0 := ne_of_gt hGpos
      have h1 : (∏ i : Fin 1, Real.Gamma (1 + Audit.A3308.rowMass ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i * t)) =
          Real.Gamma (1 + t) := by
        simp [Audit.A3308.rowMass]
      have h2 : (∏ j : Fin 1, Real.Gamma (1 + Audit.A3308.colMass ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) j * t)) =
          Real.Gamma (1 + t) := by
        simp [Audit.A3308.colMass]
      have h3 : (∏ i : Fin 1, ∏ j : Fin 1, Real.Gamma (1 + ((fun _ _ => (1 : ℝ)) : Fin 1 → Fin 1 → ℝ) i j * t)) =
          Real.Gamma (1 + t) := by
        simp
      simp only [Audit.A3308.fR, Audit.A3308.productR]
      rw [h1, h2, h3, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_two]
      exact div_self (mul_ne_zero hGne hGne)
    have h2mem : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
    rw [← himage] at h2mem
    obtain ⟨t, ht0, htEq⟩ := h2mem
    have htpos : 0 < t := ht0
    have hft := hf t htpos
    rw [hft] at htEq
    norm_num at htEq
  have hnot1 : ¬ Audit.A3308s15.claim_1 := by
    intro hc
    obtain ⟨f, hderiv, hgt, hineq, hsurj⟩ :=
      hc (0 : ℕ) (0 : ℕ) ((fun _ => (0 : ℝ)) : Fin 0 → ℝ) ((fun _ => (0 : ℝ)) : Fin 0 → ℝ) ((fun _ _ => (0 : ℝ)) : Fin 0 → Fin 0 → ℝ)
        (fun i => Fin.elim0 i) (fun j => Fin.elim0 j) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) (fun j => Fin.elim0 j)
    have hfpos : ∀ x : ℝ, 0 < x → 0 < f x := by
      intro x hx
      exact lt_trans zero_lt_one (hgt x hx)
    have hlogineq : ∀ X Y Z : ℝ, 0 < X → 0 < Y → 0 < Z →
        Real.log (f (X + Z)) ≤
          (Z / (Y + Z)) * Real.log (f X) + (Y / (Y + Z)) * Real.log (f Y) := by
      intro X Y Z hX hY hZ
      have hle := hineq X Y Z hX hY hZ
      have hposXZ : 0 < f (X + Z) := hfpos _ (by linarith)
      have hlogle := Real.log_le_log hposXZ hle
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (hfpos X hX) _))
        (ne_of_gt (Real.rpow_pos_of_pos (hfpos Y hY) _)),
        Real.log_rpow (hfpos X hX), Real.log_rpow (hfpos Y hY)] at hlogle
      exact hlogle
    have hdec : ∀ a b : ℝ, 0 < a → a < b → Real.log (f b) ≤ Real.log (f a) := by
      intro a b ha hab
      have h := hlogineq a b (b - a) ha (lt_trans ha hab) (sub_pos.mpr hab)
      have hXZ : a + (b - a) = b := by ring
      rw [hXZ] at h
      have hden : 0 < b + (b - a) := by linarith
      have hrhs : (b - a) / (b + (b - a)) * Real.log (f a) +
            b / (b + (b - a)) * Real.log (f b) =
          ((b - a) * Real.log (f a) + b * Real.log (f b)) / (b + (b - a)) := by
        field_simp
      rw [hrhs] at h
      have hmul := (le_div_iff₀ hden).mp h
      have hsub : (b - a) * Real.log (f b) ≤ (b - a) * Real.log (f a) := by linarith
      exact le_of_mul_le_mul_left hsub (sub_pos.mpr hab)
    have hkey : ∀ v y : ℝ, 0 < v → v < y →
        Real.log (f y) = Real.log (f v) := by
      intro v y hv hvy
      have hle : Real.log (f y) ≤ Real.log (f v) := hdec v y hv hvy
      by_contra hne
      have hlt : Real.log (f y) < Real.log (f v) := lt_of_le_of_ne hle hne
      have hδ : 0 < Real.log (f v) - Real.log (f y) := by linarith
      set u : ℝ := v / 2 with hu_def
      have hu : 0 < u := by linarith
      have huv : u < v := by linarith
      have hZ : 0 < v - u := by linarith
      obtain ⟨w, hw⟩ := exists_gt
        (max y (((v - u) * (Real.log (f u) - Real.log (f v))) /
          (Real.log (f v) - Real.log (f y))))
      have hwy : y < w := lt_of_le_of_lt (le_max_left _ _) hw
      have hwB : ((v - u) * (Real.log (f u) - Real.log (f v))) /
            (Real.log (f v) - Real.log (f y)) < w :=
        lt_of_le_of_lt (le_max_right _ _) hw
      have hwpos : 0 < w := lt_trans hv (lt_trans hvy hwy)
      have h := hlogineq u w (v - u) hu hwpos hZ
      have huZ : u + (v - u) = v := by ring
      rw [huZ] at h
      have hden : 0 < w + (v - u) := by linarith
      have hrhs : (v - u) / (w + (v - u)) * Real.log (f u) +
            w / (w + (v - u)) * Real.log (f w) =
          ((v - u) * Real.log (f u) + w * Real.log (f w)) / (w + (v - u)) := by
        field_simp
      rw [hrhs] at h
      have hmul := (le_div_iff₀ hden).mp h
      have hbound : w * (Real.log (f v) - Real.log (f w)) ≤
          (v - u) * (Real.log (f u) - Real.log (f v)) := by linarith
      have hdec_yw : Real.log (f w) ≤ Real.log (f y) :=
        hdec y w (lt_trans hv hvy) hwy
      have hstep : w * (Real.log (f v) - Real.log (f y)) ≤
          w * (Real.log (f v) - Real.log (f w)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hwpos)
        linarith
      have hwδ : (v - u) * (Real.log (f u) - Real.log (f v)) <
          w * (Real.log (f v) - Real.log (f y)) := by
        have := (div_lt_iff₀ hδ).mp hwB
        linarith
      linarith
    have hconst_log : ∀ a b : ℝ, 0 < a → 0 < b →
        Real.log (f a) = Real.log (f b) := by
      intro a b ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact (hkey a b ha h).symm
      · rw [h]
      · exact hkey b a hb h
    have hfconst : ∀ a b : ℝ, 0 < a → 0 < b → f a = f b := by
      intro a b ha hb
      have hlog := hconst_log a b ha hb
      calc f a = Real.exp (Real.log (f a)) := (Real.exp_log (hfpos a ha)).symm
        _ = Real.exp (Real.log (f b)) := by rw [hlog]
        _ = f b := Real.exp_log (hfpos b hb)
    obtain ⟨x, hxpos, hfx⟩ := hsurj 2 (by norm_num)
    obtain ⟨z, hzpos, hfz⟩ := hsurj 3 (by norm_num)
    have hxz := hfconst x z hxpos hzpos
    rw [hfx, hfz] at hxz
    norm_num at hxz
  constructor
  · intro hc
    exact absurd hc hnot15
  · intro hc
    exact absurd hc hnot1

end Sub.S3308s15
