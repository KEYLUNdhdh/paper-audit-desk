import Mathlib
import Audit.A2580
import Audit.A2580s10

set_option autoImplicit false

namespace Sub.S2580s10

theorem solution : Audit.A2580.claim_10 ↔ Audit.A2580s10.claim_1 := by
  constructor
  · intro _
    intro k f hk hdeg hrtd hleadcoeff hcommon
    obtain ⟨g, hg⟩ := hcommon
    have hg' : ∀ i : Fin k, ∃ (n : ℕ) (b0 a0 : ℝ) (b a : ℕ → ℝ),
        0 < n ∧ b0 ≠ 0 ∧ a0 ≠ 0 ∧
        f i = Polynomial.C b0 * ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (b j)) ∧
        g = Polynomial.C a0 * ∏ j ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (a j)) ∧
        Audit.A2580s10.IsRealRooted g ∧ Audit.A2580s10.IsRealRooted (f i) ∧
        ∀ j : ℕ, j < n - 1 → b j ≤ a j ∧ a j ≤ b (j + 1) := hg
    choose n b0 a0 b a hdata using hg'
    have hn : ∀ i, 0 < n i := fun i => (hdata i).1
    have hb0 : ∀ i, b0 i ≠ 0 := fun i => (hdata i).2.1
    have ha0 : ∀ i, a0 i ≠ 0 := fun i => (hdata i).2.2.1
    have hfacf := fun i => (hdata i).2.2.2.1
    have hfacg := fun i => (hdata i).2.2.2.2.1
    have hinter := fun i => (hdata i).2.2.2.2.2.2.2
    have hmonic_prod : ∀ (i : Fin k) (s : Finset ℕ),
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (b i j))).Monic := by
      intro i s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj]
        exact (Polynomial.monic_X_sub_C (b i j)).mul ih
    have hb0pos : ∀ i, 0 < b0 i := by
      intro i
      have hlead_i : (f i).leadingCoeff = b0 i := by
        rw [hfacf i, Polynomial.leadingCoeff_mul,
          (hmonic_prod i (Finset.range (n i))).leadingCoeff]
        simp
      have hpos := hleadcoeff i
      rwa [hlead_i] at hpos
    have heval_prod : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ),
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (c j))).eval x = ∏ j ∈ s, (x - c j) := by
      intro s c x
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, Polynomial.eval_mul, ih,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hevalf : ∀ (i : Fin k) (x : ℝ),
        (f i).eval x = b0 i * ∏ j ∈ Finset.range (n i), (x - b i j) := by
      intro i x
      rw [hfacf i, Polynomial.eval_mul, Polynomial.eval_C, heval_prod]
    have hevalg : ∀ (i : Fin k) (x : ℝ),
        g.eval x = a0 i * ∏ j ∈ Finset.range (n i - 1), (x - a i j) := by
      intro i x
      rw [hfacg i, Polynomial.eval_mul, Polynomial.eval_C, heval_prod]
    have hb_le_succ : ∀ (i : Fin k) (j : ℕ), j < n i - 1 → b i j ≤ b i (j + 1) := by
      intro i j hj
      exact (hinter i j hj).1.trans (hinter i j hj).2
    have hb_step : ∀ (i : Fin k) (d j : ℕ), j + d < n i → b i j ≤ b i (j + d) := by
      intro i d
      induction d with
      | zero =>
        intro j _
        simp
      | succ d ih =>
        intro j hj
        show b i j ≤ b i ((j + d) + 1)
        exact (ih j (by omega)).trans (hb_le_succ i (j + d) (by omega))
    have hb_mono : ∀ (i : Fin k) {j l : ℕ}, j ≤ l → l < n i → b i j ≤ b i l := by
      intro i j l hjl hl
      have h := hb_step i (l - j) j (by omega)
      rwa [show j + (l - j) = l by omega] at h
    let i0 : Fin k := ⟨0, hk⟩
    have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
    obtain ⟨u, _, humin⟩ := Finset.exists_min_image Finset.univ
      (fun i => b i (n i - 1)) huniv
    obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => b i (n i - 1)) huniv
    have hgRle : ∀ {x : ℝ}, g.eval x = 0 → x ≤ b u (n u - 1) := by
      intro x hx
      rw [hevalg u x] at hx
      have hprod0 : (∏ j ∈ Finset.range (n u - 1), (x - a u j)) = 0 := by
        rcases mul_eq_zero.mp hx with h | h
        · exact absurd h (ha0 u)
        · exact h
      obtain ⟨j, hjmem, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hjlt : j < n u - 1 := Finset.mem_range.mp hjmem
      have hnu : 0 < n u := hn u
      have hxeq : x = a u j := sub_eq_zero.mp hj0
      rw [hxeq]
      exact (hinter u j hjlt).2.trans (hb_mono u (by omega) (by omega))
    have hg_a_root : ∀ (i : Fin k) (j : ℕ), j < n i - 1 → g.eval (a i j) = 0 := by
      intro i j hj
      rw [hevalg i (a i j)]
      have hz : (∏ t ∈ Finset.range (n i - 1), (a i j - a i t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)
      rw [hz, mul_zero]
    have hbj_le : ∀ (i : Fin k) (j : ℕ), j < n i - 1 → b i j ≤ b u (n u - 1) := by
      intro i j hj
      exact (hinter i j hj).1.trans (hgRle (hg_a_root i j hj))
    have hneg : (∑ i, (f i).eval (b u (n u - 1))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      rw [hevalf i (b u (n u - 1))]
      have hni : 0 < n i := hn i
      have hsplit : (∏ j ∈ Finset.range (n i), (b u (n u - 1) - b i j))
          = (∏ j ∈ Finset.range (n i - 1), (b u (n u - 1) - b i j))
            * (b u (n u - 1) - b i (n i - 1)) := by
        conv_lhs => rw [show n i = (n i - 1) + 1 by omega]
        rw [Finset.prod_range_succ]
      rw [hsplit]
      apply mul_nonpos_of_nonneg_of_nonpos (hb0pos i).le
      apply mul_nonpos_of_nonneg_of_nonpos
      · apply Finset.prod_nonneg
        intro j hjmem
        have hjlt : j < n i - 1 := Finset.mem_range.mp hjmem
        exact sub_nonneg.mpr (hbj_le i j hjlt)
      · have hle : b u (n u - 1) ≤ b i (n i - 1) := humin i (Finset.mem_univ i)
        exact sub_nonpos.mpr hle
    have hlarge : ∀ x : ℝ, b v (n v - 1) < x → 0 < ∑ i, (f i).eval x := by
      intro x hx
      apply Finset.sum_pos _ huniv
      intro i _
      rw [hevalf i x]
      apply mul_pos (hb0pos i)
      apply Finset.prod_pos
      intro j hjmem
      have hjt : j < n i := Finset.mem_range.mp hjmem
      have hni : 0 < n i := hn i
      have h1 : b i j ≤ b i (n i - 1) := hb_mono i (by omega) (by omega)
      have h2 : b i (n i - 1) ≤ b v (n v - 1) := hvmax i (Finset.mem_univ i)
      exact sub_pos.mpr (lt_of_le_of_lt (h1.trans h2) hx)
    have hcont : Continuous (fun x : ℝ => ∑ i, (f i).eval x) := by
      apply continuous_finsetSum
      intro i _
      exact (f i).continuous
    have hru_rv : b u (n u - 1) ≤ b v (n v - 1) := humin v (Finset.mem_univ v)
    have ht_pos : 0 < ∑ i, (f i).eval (b v (n v - 1) + 1) :=
      hlarge _ (lt_add_one _)
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc
      (show b u (n u - 1) ≤ b v (n v - 1) + 1 by linarith) hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (∑ i, (f i).eval (b u (n u - 1)))
        (∑ i, (f i).eval (b v (n v - 1) + 1)) from ⟨hneg, ht_pos.le⟩)
    let Z : Set ℝ := Set.Icc (b u (n u - 1)) (b v (n v - 1) + 1)
      ∩ (fun x : ℝ => ∑ i, (f i).eval x) ⁻¹' {0}
    have hcompact : IsCompact Z :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
    obtain ⟨y, hy, hymax⟩ := hcompact.exists_isMaxOn
      (show Z.Nonempty from ⟨w, hw, hw0⟩) continuousOn_id
    have hevalsum : ∀ x : ℝ, (∑ i, f i).eval x = ∑ i, (f i).eval x := by
      intro x
      rw [Polynomial.eval_finsetSum]
    have hy0 : (∑ i, f i).eval y = 0 := by
      rw [hevalsum y]
      exact hy.2
    have hsleY : ∀ {s : ℝ}, (∑ i, f i).eval s = 0 → s ≤ y := by
      intro s hsraw
      have hs0 : (∑ i, (f i).eval s) = 0 := by
        rw [← hevalsum s]
        exact hsraw
      by_cases hsr : s < b u (n u - 1)
      · exact hsr.le.trans hy.1.1
      have hst : s ≤ b v (n v - 1) + 1 :=
        le_of_not_gt (fun hgt => (hlarge s (by linarith)).ne' hs0)
      exact hymax (show s ∈ Z from ⟨⟨le_of_not_gt hsr, hst⟩, hs0⟩)
    have hfu0 : (f u).eval (b u (n u - 1)) = 0 := by
      rw [hevalf u (b u (n u - 1))]
      have hnu : 0 < n u := hn u
      have hz : (∏ j ∈ Finset.range (n u), (b u (n u - 1) - b u j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (show n u - 1 < n u by omega)) (sub_self _)
      rw [hz, mul_zero]
    have hsup_f : sSup {x : ℝ | (f u).IsRoot x} ≤ b u (n u - 1) := by
      apply csSup_le
      · exact ⟨b u (n u - 1), hfu0⟩
      · intro s hs
        have hs0 : (f u).eval s = 0 := hs
        rw [hevalf u s] at hs0
        obtain ⟨j, hjmem, hj0⟩ := Finset.prod_eq_zero_iff.mp
          ((mul_eq_zero.mp hs0).resolve_left (hb0pos u).ne')
        have hjt : j < n u := Finset.mem_range.mp hjmem
        have hnu : 0 < n u := hn u
        have hseq : s = b u j := sub_eq_zero.mp hj0
        rw [hseq]
        exact hb_mono u (by omega) (by omega)
    refine ⟨u, ?_⟩
    unfold Audit.A2580s10.LargestRootLE
    have hle_sup : y ≤ sSup {x : ℝ | (∑ i, f i).IsRoot x} := by
      apply le_csSup
      · refine ⟨y, ?_⟩
        intro s hs
        exact hsleY hs
      · exact hy0
    exact (hsup_f.trans hy.1.1).trans hle_sup
  · intro _
    exact Audit.A2580.prove_claim_10

end Sub.S2580s10
