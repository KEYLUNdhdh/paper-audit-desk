import Mathlib
import Audit.A3008
import Audit.A3008s2

set_option autoImplicit false

namespace Sub.S3008s2

theorem solution : Audit.A3008.claim_2 ↔ Audit.A3008s2.claim_1 := by
  have hVnEq : ∀ n : ℕ, 1 ≤ n → Audit.A3008.Vn Audit.A3008.inPprinted n = 1 := by
    intro n hn
    have hlower : ∀ r ∈ Audit.A3008.ratioSet Audit.A3008.inPprinted n, 1 ≤ r := by
      intro r hr
      obtain ⟨a, ha, rfl⟩ := hr
      obtain ⟨han, ha01⟩ := ha
      have ha0nn : 0 ≤ a 0 := han 0 (by omega)
      have ha1nn : 0 ≤ a 1 := han 1 hn
      have hsqrtlt : Real.sqrt (a 0) < Real.sqrt (a 1) := Real.sqrt_lt_sqrt ha0nn ha01
      have hdenpos : 0 < (Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2 := pow_pos (sub_pos.mpr hsqrtlt) 2
      have htrig : Audit.A3008.trigPoly n a 0 = ∑ k ∈ Finset.range (n + 1), a k := by
        simp [Audit.A3008.trigPoly]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]
        rcases hx with rfl | rfl <;> omega
      have hsumge : a 0 + a 1 ≤ ∑ k ∈ Finset.range (n + 1), a k := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := a) (by
          intro x hx _
          simp only [Finset.mem_range] at hx
          exact han x (by omega))
        simpa using h
      have hnumge : a 1 ≤ Audit.A3008.trigPoly n a 0 - a 0 := by
        rw [htrig]
        linarith
      have hdenle : (Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2 ≤ a 1 := by
        have h1 : 0 ≤ Real.sqrt (a 1) - Real.sqrt (a 0) := le_of_lt (sub_pos.mpr hsqrtlt)
        have h2 : Real.sqrt (a 1) - Real.sqrt (a 0) ≤ Real.sqrt (a 1) :=
          sub_le_self _ (Real.sqrt_nonneg _)
        have hprod : 0 ≤ (Real.sqrt (a 1) - (Real.sqrt (a 1) - Real.sqrt (a 0))) *
            (Real.sqrt (a 1) + (Real.sqrt (a 1) - Real.sqrt (a 0))) :=
          mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (Real.sqrt_nonneg _) h1)
        have hsq : (Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2 ≤ (Real.sqrt (a 1)) ^ 2 := by
          nlinarith [hprod]
        rwa [Real.sq_sqrt ha1nn] at hsq
      rw [Audit.A3008.landauRatio, le_div_iff₀ hdenpos]
      linarith
    have hratio : Audit.A3008.landauRatio n (fun k => if k = 1 then (1 : ℝ) else 0) = 1 := by
      have h1lt : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      simp [Audit.A3008.landauRatio, Audit.A3008.trigPoly, Finset.sum_ite_eq', h1lt]
    have hmem : (1 : ℝ) ∈ Audit.A3008.ratioSet Audit.A3008.inPprinted n := by
      refine ⟨fun k => if k = 1 then (1 : ℝ) else 0, ⟨?_, ?_⟩, hratio.symm⟩
      · intro k _
        by_cases hk : k = 1 <;> simp [hk]
      · simp
    have hbdd : BddBelow (Audit.A3008.ratioSet Audit.A3008.inPprinted n) := ⟨1, hlower⟩
    unfold Audit.A3008.Vn
    apply le_antisymm
    · exact csInf_le hbdd hmem
    · exact le_csInf ⟨1, hmem⟩ hlower
  have hnot2 : ¬ Audit.A3008.claim_2 := by
    intro h
    obtain ⟨V, hTend, h1, h2⟩ := h
    have hconst : ∀ k : ℕ, Audit.A3008.Vn Audit.A3008.inPprinted (k + 1) = 1 := by
      intro k
      exact hVnEq (k + 1) (by omega)
    have hfun : (fun k => Audit.A3008.Vn Audit.A3008.inPprinted (k + 1)) = fun _ => (1 : ℝ) :=
      funext hconst
    rw [hfun] at hTend
    have hV1 : V = 1 := tendsto_nhds_unique hTend tendsto_const_nhds
    linarith
  have hnot1 : ¬ Audit.A3008s2.claim_1 := by
    intro h
    obtain ⟨h1, h2⟩ := h
    have hpobj : Audit.A3008s2.objective (⟨fun _ => 0⟩ : Audit.A3008s2.TrigPoly 0) = 0 := by
      simp [Audit.A3008s2.objective, Audit.A3008s2.TrigPoly.value, Audit.A3008s2.TrigPoly.a0,
        Audit.A3008s2.TrigPoly.a1]
    have hVn0 : Audit.A3008s2.Vn 0 ≤ 0 := by
      unfold Audit.A3008s2.Vn
      by_cases hb : BddBelow (Set.range (Audit.A3008s2.objective : Audit.A3008s2.TrigPoly 0 → ℝ))
      · have hmem0 : (0 : ℝ) ∈ Set.range (Audit.A3008s2.objective : Audit.A3008s2.TrigPoly 0 → ℝ) :=
          ⟨(⟨fun _ => 0⟩ : Audit.A3008s2.TrigPoly 0), hpobj⟩
        have hle := csInf_le hb hmem0
        simpa [hpobj] using hle
      · rw [Real.sInf_of_not_bddBelow hb]
    have hVle : Audit.A3008s2.V ≤ 0 := by
      unfold Audit.A3008s2.V
      by_cases hb : BddBelow (Set.range Audit.A3008s2.Vn)
      · have hle := csInf_le hb (Set.mem_range_self 0)
        linarith
      · rw [Real.sInf_of_not_bddBelow hb]
    linarith
  exact iff_of_false hnot2 hnot1

end Sub.S3008s2
