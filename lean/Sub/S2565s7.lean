import Mathlib
import Audit.A2565
import Audit.A2565s7

set_option autoImplicit false

namespace Sub.S2565s7

open Audit.A2565s7

theorem solution : Audit.A2565.claim_7 ↔ Audit.A2565s7.claim_1 := by
  have sat_iff : ∀ (σ : ℕ → Bool) (t : ℕ × ℕ × ℕ), SatTriple σ t ↔ ¬ (σ t.1 = σ t.2.1 ∧ σ t.2.1 = σ t.2.2) := by
    intro σ t
    cases h1 : σ t.1 <;> cases h2 : σ t.2.1 <;> cases h3 : σ t.2.2 <;> simp [SatTriple, h1, h2, h3]
  have occ_erase : ∀ {S : Finset (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} {w : ℕ}, t ∈ S → (w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) → occ (S.erase t) w + 1 = occ S w := by
    intro S t w ht hv
    have hmem : t ∈ S.filter (fun x => x.1 = w ∨ x.2.1 = w ∨ x.2.2 = w) := by
      refine Finset.mem_filter.mpr ⟨ht, ?_⟩
      rcases hv with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    have hfilter : (S.erase t).filter (fun x => x.1 = w ∨ x.2.1 = w ∨ x.2.2 = w) = (S.filter (fun x => x.1 = w ∨ x.2.1 = w ∨ x.2.2 = w)).erase t := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    have hcard := Finset.card_erase_of_mem hmem
    have hpos : 0 < (S.filter (fun x => x.1 = w ∨ x.2.1 = w ∨ x.2.2 = w)).card := Finset.card_pos.mpr ⟨t, hmem⟩
    unfold occ
    rw [hfilter]
    omega
  have repair : ∀ {U : Finset (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} {i : ℕ} {σ : ℕ → Bool}, t ∈ U → occ U i = 1 → (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) → (t.1 ≠ t.2.1 ∨ t.2.1 ≠ t.2.2) → SatFormula (U.erase t) σ → ∃ f, SatFormula U f := by
    intro U t i σ htU hocc hi hne hσ
    have hexj : ∃ j, (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2) ∧ j ≠ i := by
      rcases hi with hi1 | hi1 | hi1
      · by_cases h12 : t.1 = t.2.1
        · have h23 : t.2.1 ≠ t.2.2 := hne.resolve_left (fun hn => hn h12)
          exact ⟨t.2.2, Or.inr (Or.inr rfl), fun h => h23 ((h12.symm.trans hi1.symm).trans h.symm)⟩
        · exact ⟨t.2.1, Or.inr (Or.inl rfl), fun h => h12 (hi1.symm.trans h.symm)⟩
      · by_cases h12 : t.1 = t.2.1
        · have h23 : t.2.1 ≠ t.2.2 := hne.resolve_left (fun hn => hn h12)
          exact ⟨t.2.2, Or.inr (Or.inr rfl), fun h => h23 (hi1.symm.trans h.symm)⟩
        · exact ⟨t.1, Or.inl rfl, fun h => h12 (h.trans hi1)⟩
      · by_cases h23 : t.2.1 = t.2.2
        · have h12 : t.1 ≠ t.2.1 := hne.resolve_right (fun hn => hn h23)
          exact ⟨t.1, Or.inl rfl, fun h => h12 ((h.trans hi1).trans h23.symm)⟩
        · exact ⟨t.2.1, Or.inr (Or.inl rfl), fun h => h23 (h.trans hi1)⟩
    obtain ⟨j, hj, hji⟩ := hexj
    have ht_pred : t.1 = i ∨ t.2.1 = i ∨ t.2.2 = i := by
      rcases hi with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    have lone : ∀ u ∈ U, u ≠ t → ¬ (u.1 = i ∨ u.2.1 = i ∨ u.2.2 = i) := by
      intro u huU hut hmem
      have hsub : {t, u} ⊆ U.filter (fun x => x.1 = i ∨ x.2.1 = i ∨ x.2.2 = i) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨htU, ht_pred⟩
        · exact Finset.mem_filter.mpr ⟨huU, hmem⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (show t ≠ u from fun h => hut h.symm)] at hcard
      unfold occ at hocc
      omega
    set f : ℕ → Bool := fun k => if k = i then !σ j else σ k with hfdef
    refine ⟨f, ?_⟩
    intro u huU
    by_cases hut : u = t
    · rw [hut]
      rw [sat_iff f t]
      rintro ⟨h1, h2⟩
      have hcomp : ∀ k, (k = t.1 ∨ k = t.2.1 ∨ k = t.2.2) → f k = f t.1 := by
        intro k hk
        rcases hk with hk | hk | hk
        · rw [hk]
        · rw [hk]
          exact h1.symm
        · rw [hk]
          exact (h1.trans h2).symm
      have hif : f i = f j := (hcomp i hi).trans (hcomp j hj).symm
      have hfi : f i = !σ j := by simp [hfdef]
      have hfj : f j = σ j := by simp [hfdef, hji]
      have hcontra : (!σ j) = σ j := hfi.symm.trans (hif.trans hfj)
      cases hσj : σ j <;> simp [hσj] at hcontra
    · have hσu := hσ u (Finset.mem_erase.mpr ⟨hut, huU⟩)
      have hf1 : f u.1 = σ u.1 := by
        have hne1 : u.1 ≠ i := fun h => lone u huU hut (Or.inl h)
        simp [hfdef, hne1]
      have hf2 : f u.2.1 = σ u.2.1 := by
        have hne2 : u.2.1 ≠ i := fun h => lone u huU hut (Or.inr (Or.inl h))
        simp [hfdef, hne2]
      have hf3 : f u.2.2 = σ u.2.2 := by
        have hne3 : u.2.2 ≠ i := fun h => lone u huU hut (Or.inr (Or.inr h))
        simp [hfdef, hne3]
      obtain ⟨hT, hF⟩ := hσu
      refine ⟨?_, ?_⟩
      · rcases hT with h | h | h
        · exact Or.inl (hf1.trans h)
        · exact Or.inr (Or.inl (hf2.trans h))
        · exact Or.inr (Or.inr (hf3.trans h))
      · rcases hF with h | h | h
        · exact Or.inl (hf1.trans h)
        · exact Or.inr (Or.inl (hf2.trans h))
        · exact Or.inr (Or.inr (hf3.trans h))
  have reach_trans : ∀ {A B C : Finset (ℕ × ℕ × ℕ)}, BCEReach A B → BCEReach B C → BCEReach A C := by
    intro A B C hAB hBC
    revert hAB
    induction hBC with
    | refl => exact fun h => h
    | remove hr hrem ih => exact fun h => BCEReach.remove (ih h) hrem
  have reach_subset : ∀ {S S' : Finset (ℕ × ℕ × ℕ)}, BCEReach S S' → S' ⊆ S := by
    intro S S' h
    induction h with
    | refl => exact Finset.Subset.refl _
    | remove hr hrem ih => exact (Finset.erase_subset _ _).trans ih
  have fix_exists : ∀ S : Finset (ℕ × ℕ × ℕ), ∃ S', BCEReach S S' ∧ BCEFix S' := by
    have key : ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ × ℕ), S.card ≤ k → ∃ S', BCEReach S S' ∧ BCEFix S' := by
      intro k
      induction k with
      | zero =>
        intro S hcard
        have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hS
        exact ⟨∅, BCEReach.refl ∅, by intro t ht; simp at ht⟩
      | succ k ih =>
        intro S hcard
        by_cases hfix : BCEFix S
        · exact ⟨S, BCEReach.refl S, hfix⟩
        · have hex : ∃ t ∈ S, occ S t.1 = 1 ∨ occ S t.2.1 = 1 ∨ occ S t.2.2 = 1 := by
            by_contra hcon
            apply hfix
            intro t ht
            refine ⟨fun h => hcon ⟨t, ht, Or.inl h⟩, fun h => hcon ⟨t, ht, Or.inr (Or.inl h)⟩, fun h => hcon ⟨t, ht, Or.inr (Or.inr h)⟩⟩
          obtain ⟨t, ht, hocc⟩ := hex
          have hrem : Removable S t := ⟨ht, hocc⟩
          have hce := Finset.card_erase_of_mem ht
          have hcard_erase : (S.erase t).card ≤ k := by omega
          obtain ⟨S', hr', hf'⟩ := ih (S.erase t) hcard_erase
          exact ⟨S', reach_trans (BCEReach.remove (BCEReach.refl S) hrem) hr', hf'⟩
    intro S
    exact key S.card S le_rfl
  have extend : ∀ {S S' : Finset (ℕ × ℕ × ℕ)}, BCEReach S S' → (∀ t ∈ S, t.2.1 ≠ t.2.2) → ∀ σ, SatFormula S' σ → ∃ τ, SatFormula S τ := by
    intro S S' hreach
    induction hreach with
    | refl =>
      intro hcond σ hσ
      exact ⟨σ, hσ⟩
    | remove hr hrem ih =>
      intro hcond σ hσ
      obtain ⟨htU, hoccases⟩ := hrem
      have htS := reach_subset hr htU
      rcases hoccases with hocc | hocc | hocc
      · obtain ⟨f, hf⟩ := repair htU hocc (Or.inl rfl) (Or.inr (hcond _ htS)) hσ
        exact ih hcond f hf
      · obtain ⟨f, hf⟩ := repair htU hocc (Or.inr (Or.inl rfl)) (Or.inr (hcond _ htS)) hσ
        exact ih hcond f hf
      · obtain ⟨f, hf⟩ := repair htU hocc (Or.inr (Or.inr rfl)) (Or.inr (hcond _ htS)) hσ
        exact ih hcond f hf
  have pt_ne : ∀ (n : ℕ) (t : ℕ × ℕ × ℕ), t ∈ PT n → t.2.1 ≠ t.2.2 := by
    intro n t ht
    obtain ⟨hprod, hab, hsq⟩ := Finset.mem_filter.mp ht
    obtain ⟨haM, hbcM⟩ := Finset.mem_product.mp hprod
    obtain ⟨hbM, hcM⟩ := Finset.mem_product.mp hbcM
    have ha1 : 1 ≤ t.1 := (Finset.mem_Icc.mp haM).1
    intro hbc
    rw [← hbc] at hsq
    have ha0 : t.1 ^ 2 = 0 := by omega
    have hpos : 0 < t.1 ^ 2 := pow_pos (by omega) 2
    omega
  have claim1 : Audit.A2565s7.claim_1 := by
    refine ⟨?_, ?_⟩
    · intro n hn
      obtain ⟨S', hr, hf⟩ := fix_exists (PT n)
      refine ⟨⟨S', hr, hf⟩, ?_⟩
      intro S' hr hf σ hσ
      exact extend hr (pt_ne n) σ hσ
    · intro S t hrem h1
      obtain ⟨ht, hocc⟩ := hrem
      refine ⟨occ_erase ht (Or.inr (Or.inl rfl)), occ_erase ht (Or.inr (Or.inr rfl)), ?_, ?_⟩
      · intro h2
        have h := occ_erase ht (Or.inr (Or.inl rfl))
        omega
      · intro h2
        have h := occ_erase ht (Or.inr (Or.inr rfl))
        omega
  exact ⟨fun _ => claim1, fun _ => Audit.A2565.prove_claim_7⟩

end Sub.S2565s7
