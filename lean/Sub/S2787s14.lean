import Mathlib
import Audit.A2787
import Audit.A2787s14

set_option autoImplicit false

namespace Sub.S2787s14

theorem solution : Audit.A2787.claim_14 ↔ Audit.A2787s14.claim_1 := by
  have hden : ∀ n : ℕ, Audit.A2787.den 7 [5] n = Audit.A2787s14.denum 7 5 n := by
    intro n
    have h1 : Audit.A2787.den 7 [5] n =
        ((Finset.range (n / 5 + 1)).filter (fun j => 7 ∣ n - 5 * j)).card := by
      rw [Finset.card_filter]
      simp [Audit.A2787.den]
    have hset : (Finset.filter (fun xy : ℕ × ℕ => xy.1 * 7 + xy.2 * 5 = n)
          (Finset.range (n + 1) ×ˢ Finset.range (n + 1))) =
        ((Finset.range (n / 5 + 1)).filter (fun j => 7 ∣ n - 5 * j)).image
          (fun j => ((n - 5 * j) / 7, j)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hx
        obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
        refine ⟨x.2, ⟨by omega, ⟨x.1, by omega⟩⟩, ?_⟩
        apply Prod.ext
        · show (n - 5 * x.2) / 7 = x.1
          have he : n - 5 * x.2 = 7 * x.1 := by omega
          rw [he]
          exact Nat.mul_div_cancel_left x.1 (by norm_num)
        · rfl
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        have hle : 5 * j ≤ n := by omega
        have hx : ((n - 5 * j) / 7) * 7 = n - 5 * j := Nat.div_mul_cancel hj2
        refine ⟨⟨by omega, by omega⟩, by omega⟩
    have h2 : ((Finset.range (n / 5 + 1)).filter (fun j => 7 ∣ n - 5 * j)).card =
        (Finset.filter (fun xy : ℕ × ℕ => xy.1 * 7 + xy.2 * 5 = n)
          (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).card := by
      rw [hset, Finset.card_image_of_injOn]
      intro x _ y _ e
      exact congrArg Prod.snd e
    exact h1.trans h2
  obtain ⟨m, hap, key⟩ := Audit.A2787.pairData (a := 7) (b := 5)
    (by norm_num) (by norm_num) (by norm_num) 2
  have hm_bound : ∀ i < 7, m i ≤ 100 := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := Audit.A2787.pairSur (a := 7) (b := 5)
      (by norm_num) (by norm_num) i hi
    rw [← hji, key j hj]
    omega
  have hsupp : ∀ n : ℕ, Audit.A2787.den 7 [5] n ≤ 2 → n < 100 := by
    intro n hn
    have hlt := (hap.2 n).mp hn
    exact lt_of_lt_of_le hlt (hm_bound _ (Nat.mod_lt _ (by norm_num)))
  have hEq : ∀ z : ℂ, Audit.A2787s14.weighted z 2 7 5 =
      Audit.A2787.weight 7 [5] 2 z := by
    intro z
    have hterm : ∀ n : ℕ,
        (if Audit.A2787s14.denum 7 5 n ≤ 2 then z ^ n * (n : ℂ) else 0) =
        (if Audit.A2787.den 7 [5] n ≤ 2 then (n : ℂ) * z ^ n else 0) := by
      intro n
      rw [← hden n]
      split_ifs with h
      · ring
      · rfl
    have hzero : ∀ n : ℕ, n ∉ Finset.range 100 →
        (if Audit.A2787.den 7 [5] n ≤ 2 then (n : ℂ) * z ^ n else 0) = 0 := by
      intro n hn
      have hge : 100 ≤ n := by
        simp only [Finset.mem_range, not_lt] at hn
        exact hn
      have hgt : ¬ Audit.A2787.den 7 [5] n ≤ 2 := by
        intro hle
        have hlt := hsupp n hle
        omega
      exact if_neg hgt
    unfold Audit.A2787s14.weighted Audit.A2787.weight Audit.A2787.gaps
    rw [tsum_congr hterm]
    have ht : (∑' n : ℕ, if Audit.A2787.den 7 [5] n ≤ 2 then (n : ℂ) * z ^ n else 0) =
        ∑ n ∈ Finset.range 100,
          if Audit.A2787.den 7 [5] n ≤ 2 then (n : ℂ) * z ^ n else 0 :=
      tsum_eq_sum hzero
    have hf : (∑ᶠ n : ℕ, if Audit.A2787.den 7 [5] n ≤ 2 then (n : ℂ) * z ^ n else 0) =
        ∑ n ∈ Finset.range 100,
          if Audit.A2787.den 7 [5] n ≤ 2 then (n : ℂ) * z ^ n else 0 := by
      apply finsum_eq_sum_of_support_subset
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hnotin
      exact hn (hzero n hnotin)
    rw [ht, hf]
  constructor
  · intro h z hz
    rw [hEq z]
    exact h z hz
  · intro h z hz
    rw [← hEq z]
    exact h z hz

end Sub.S2787s14
