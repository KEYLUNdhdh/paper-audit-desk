import Mathlib
import Audit.A2582
import Audit.A2582s18

set_option autoImplicit false

namespace Sub.S2582s18

theorem lemInterEven {a b : ℕ → ℤ} (j : ℕ) :
    Audit.A2582s18.InterleaveSeq a b (2 * j) = a j := by
  unfold Audit.A2582s18.InterleaveSeq
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  rw [if_pos h1, h2]

theorem lemInterOdd {a b : ℕ → ℤ} (j : ℕ) :
    Audit.A2582s18.InterleaveSeq a b (2 * j + 1) = b j := by
  unfold Audit.A2582s18.InterleaveSeq
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [if_neg h1, h2]

theorem lemRseqSplit (q L : ℕ) (a b c d : ℕ → ℤ) (u : ℤ) :
    Audit.A2582s18.Rseq q (2 * L) (Audit.A2582s18.InterleaveSeq a b)
        (Audit.A2582s18.InterleaveSeq c d) (2 * u)
      = Audit.A2582s18.Rseq q L a c u + Audit.A2582s18.Rseq q L b d u := by
  have hc : (((2 * L : ℕ) : ℤ)) = 2 * (L : ℤ) := by push_cast; ring
  by_cases hpos : 0 ≤ u ∧ u ≤ (L : ℤ) - 1
  · have hpos2 : 0 ≤ 2 * u ∧ 2 * u ≤ (((2 * L : ℕ) : ℤ)) - 1 := by
      have h1 := hpos.1
      have h2 := hpos.2
      rw [hc]
      constructor <;> omega
    have ht : (2 * u).toNat = 2 * u.toNat := by
      have h1 := Audit.A2582.aux_toNat_eq_natAbs_of_nonneg (show (0 : ℤ) ≤ 2 * u by omega)
      have h2 := Audit.A2582.aux_toNat_eq_natAbs_of_nonneg hpos.1
      rw [h1, h2, Int.natAbs_mul]; rfl
    have hr : 2 * L - 2 * u.toNat = 2 * (L - u.toNat) := by omega
    unfold Audit.A2582s18.Rseq
    rw [if_pos hpos2, if_pos hpos, if_pos hpos, ht, hr, Audit.A2582.aux_sum_range_two_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have e1 : 2 * j + 2 * u.toNat = 2 * (j + u.toNat) := by ring
      rw [e1, lemInterEven, lemInterEven]
    · apply Finset.sum_congr rfl
      intro j _
      have e1 : (2 * j + 1) + 2 * u.toNat = 2 * (j + u.toNat) + 1 := by ring
      rw [e1, lemInterOdd, lemInterOdd]
  · by_cases hneg : 1 - (L : ℤ) ≤ u ∧ u ≤ -1
    · have hneg2 : 1 - (((2 * L : ℕ) : ℤ)) ≤ 2 * u ∧ 2 * u ≤ -1 := by
        have h1 := hneg.1
        have h2 := hneg.2
        rw [hc]
        constructor <;> omega
      have hpos2False : ¬ (0 ≤ 2 * u ∧ 2 * u ≤ (((2 * L : ℕ) : ℤ)) - 1) := by
        intro h
        have h1 := h.1
        have h2 := hneg.2
        omega
      have ht : (-(2 * u)).toNat = 2 * (-u).toNat := by
        have h1 := Audit.A2582.aux_toNat_eq_natAbs_of_nonneg (show (0 : ℤ) ≤ 2 * (-u) by omega)
        have h2 := Audit.A2582.aux_toNat_eq_natAbs_of_nonneg (show (0 : ℤ) ≤ -u by omega)
        have he : -(2 * u) = 2 * (-u) := by ring
        rw [he, h1, h2, Int.natAbs_mul]; rfl
      have hr : 2 * L - 2 * (-u).toNat = 2 * (L - (-u).toNat) := by omega
      unfold Audit.A2582s18.Rseq
      rw [if_neg hpos2False, if_pos hneg2, if_neg hpos, if_pos hneg, if_neg hpos, if_pos hneg, ht, hr, Audit.A2582.aux_sum_range_two_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        have e1 : 2 * j + 2 * (-u).toNat = 2 * (j + (-u).toNat) := by ring
        rw [e1, lemInterEven, lemInterEven]
      · apply Finset.sum_congr rfl
        intro j _
        have e1 : (2 * j + 1) + 2 * (-u).toNat = 2 * (j + (-u).toNat) + 1 := by ring
        rw [e1, lemInterOdd, lemInterOdd]
    · have hpos2False : ¬ (0 ≤ 2 * u ∧ 2 * u ≤ (((2 * L : ℕ) : ℤ)) - 1) := by
        intro h
        have h1 := h.1
        have h2 := h.2
        apply hpos
        constructor <;> omega
      have hneg2False : ¬ (1 - (((2 * L : ℕ) : ℤ)) ≤ 2 * u ∧ 2 * u ≤ -1) := by
        intro h
        have h1 := h.1
        have h2 := h.2
        apply hneg
        constructor <;> omega
      unfold Audit.A2582s18.Rseq
      rw [if_neg hpos2False, if_neg hneg2False, if_neg hpos, if_neg hneg, if_neg hpos, if_neg hneg, add_zero]

theorem lemRsetSplit (q M L m : ℕ) (S : ℕ → ℕ → ℕ → ℤ) (hM : Even M) (u : ℤ) :
    Audit.A2582s18.Rset q (M / 2) (2 * L) (Audit.A2582s18.InterleavedSet S m)
        (Audit.A2582s18.InterleavedSet S m) (2 * u)
      = Audit.A2582s18.Rset q M L (S m) (S m) u := by
  obtain ⟨n, hn⟩ := hM
  subst hn
  have hdiv : (n + n) / 2 = n := by omega
  have h2n : n + n = 2 * n := by ring
  unfold Audit.A2582s18.Rset
  rw [hdiv, h2n, Audit.A2582.aux_sum_range_two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold Audit.A2582s18.InterleavedSet
  exact lemRseqSplit q L (S m (2 * k)) (S m (2 * k + 1)) (S m (2 * k)) (S m (2 * k + 1)) u

theorem lemSecondClaim : Audit.A2582s18.claim_1 := by
  intro q M L S hM hccc _hcss m hm
  unfold Audit.A2582s18.IsCCC at hccc
  obtain ⟨hqq, _hcross, haut, _hzero⟩ := hccc
  obtain ⟨n, hn⟩ := hM
  subst hn
  have hdiv : (n + n) / 2 = n := by omega
  unfold Audit.A2582s18.IsESCSS
  rw [hdiv]
  refine ⟨?_, ?_⟩
  · intro k hk i hi
    unfold Audit.A2582s18.InterleavedSet Audit.A2582s18.InterleaveSeq
    by_cases hpar : i % 2 = 0
    · rw [if_pos hpar]
      have h1 := hqq m hm
      unfold Audit.A2582s18.IsQarySet at h1
      exact h1 (2 * k) (by omega) (i / 2) (by omega)
    · rw [if_neg hpar]
      have h1 := hqq m hm
      unfold Audit.A2582s18.IsQarySet at h1
      exact h1 (2 * k + 1) (by omega) (i / 2) (by omega)
  · intro τ hEv hgt hle
    obtain ⟨u, hu⟩ := hEv
    have hτ2 : τ = 2 * u := by rw [hu]; ring
    have hsplit := lemRsetSplit q (n + n) L m S ⟨n, rfl⟩ u
    rw [hdiv] at hsplit
    rw [hτ2, hsplit]
    have hc : (((2 * L : ℕ) : ℤ)) = 2 * (L : ℤ) := by push_cast; ring
    have h2abs : |(2 : ℤ)| = 2 := by norm_num
    have hau : |τ| = 2 * |u| := by rw [hτ2, abs_mul, h2abs]
    have hgt2 : 1 < 2 * |u| := by
      rw [← hau]
      exact hgt
    have hle2 : 2 * |u| ≤ 2 * (L : ℤ) - 1 := by
      have hh := hle
      rw [hau, hc] at hh
      exact hh
    refine haut m hm u ?_ ?_ <;> omega

theorem solution : Audit.A2582.claim_18 ↔ Audit.A2582s18.claim_1 := by
  exact ⟨fun _ => lemSecondClaim, fun _ => Audit.A2582.prove_claim_18⟩

end Sub.S2582s18
