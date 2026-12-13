import Mathlib
import Audit.A2596
import Audit.A2596s1

set_option autoImplicit false

namespace Sub.S2596s1

theorem solution : Audit.A2596.claim_1 ↔ Audit.A2596s1.claim_1 := by
  constructor
  · intro hC1 n k f hprem
    obtain ⟨⟨W0, hW0⟩, Lfam, hLfam⟩ := hprem
    classical
    by_cases hn0 : n = 0
    · subst hn0
      have hzint : Audit.A2596s1.IsWeighingInt (0 ^ 2) (k ^ 2)
          (0 : Matrix (Fin (0 ^ 2)) (Fin (0 ^ 2)) ℤ) := by
        refine ⟨?_, ?_⟩
        · intro p q
          have hp := p.isLt
          norm_num at hp
        · ext p q
          have hp := p.isLt
          norm_num at hp
      have hzreal : Audit.A2596s1.IsWeighingReal (0 ^ 2) (k ^ 2)
          ((1 / Real.sqrt (((k ^ 2 : ℕ) : ℝ))) •
            (Audit.A2596s1.realOfIntMat (0 ^ 2) (0 : Matrix (Fin (0 ^ 2)) (Fin (0 ^ 2)) ℤ) *
              (Audit.A2596s1.realOfIntMat (0 ^ 2) (0 : Matrix (Fin (0 ^ 2)) (Fin (0 ^ 2)) ℤ)).transpose)) := by
        refine ⟨?_, ?_⟩
        · intro p q
          have hp := p.isLt
          norm_num at hp
        · ext p q
          have hp := p.isLt
          norm_num at hp
      exact ⟨fun _ => 0, fun _ => hzint, fun _ _ _ => ⟨hzint, hzint, hzreal⟩⟩
    · by_cases hk0eq : k = 0
      · subst hk0eq
        have hzint : Audit.A2596s1.IsWeighingInt (n ^ 2) ((0 : ℕ) ^ 2)
            (0 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℤ) := by
          refine ⟨?_, ?_⟩
          · intro p q
            simp
          · ext p q
            simp
        have hzreal : Audit.A2596s1.IsWeighingReal (n ^ 2) ((0 : ℕ) ^ 2)
            ((1 / Real.sqrt ((((0 : ℕ) ^ 2 : ℕ) : ℝ))) •
              (Audit.A2596s1.realOfIntMat (n ^ 2) (0 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℤ) *
                (Audit.A2596s1.realOfIntMat (n ^ 2) (0 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℤ)).transpose)) := by
          refine ⟨?_, ?_⟩
          · intro p q
            simp [Audit.A2596s1.realOfIntMat]
          · ext p q
            simp [Audit.A2596s1.realOfIntMat]
        exact ⟨fun _ => 0, fun _ => hzint, fun _ _ _ => ⟨hzint, hzint, hzreal⟩⟩
      · by_cases hn1 : n = 1
        · subst hn1
          have hW0A : Audit.A2596.weighIs (Fin 1) k W0 := by
            refine ⟨fun i j => ?_, hW0.2⟩
            rcases hW0.1 i j with h | h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          have hkpos : 0 < k := by omega
          have hk1 : k = 1 := Audit.A2596.a16_order1_k hW0A hkpos
          subst hk1
          show ∃ W : Fin (f + 1) → Matrix (Fin 1) (Fin 1) ℤ,
            Audit.A2596s1.IsMutuallyUnbiasedWeighing (f + 1) 1 1 W
          have hweigh1 : Audit.A2596s1.IsWeighingInt 1 1
              (!![(1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ) := by
            refine ⟨?_, by decide⟩
            intro p q
            fin_cases p <;> fin_cases q <;> simp
          have hreal1 : Audit.A2596s1.IsWeighingReal 1 1
              ((1 / Real.sqrt (((1 : ℕ) : ℝ))) •
                (Audit.A2596s1.realOfIntMat 1 (!![(1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ) *
                  (Audit.A2596s1.realOfIntMat 1 (!![(1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ)).transpose)) := by
            refine ⟨?_, ?_⟩
            · intro p q
              fin_cases p <;> fin_cases q <;>
                simp [Audit.A2596s1.realOfIntMat, Matrix.mul_apply, Fin.sum_univ_one]
            · ext p q
              fin_cases p <;> fin_cases q <;>
                simp [Audit.A2596s1.realOfIntMat, Matrix.mul_apply, Fin.sum_univ_one]
          exact ⟨fun _ => !![(1 : ℤ)], fun _ => hweigh1,
            fun _ _ _ => ⟨hweigh1, hweigh1, hreal1⟩⟩
        · have hn2 : 2 ≤ n := by omega
          have hnpos : 0 < n := by omega
          have hkpos : 0 < k := by omega
          have hW0A : Audit.A2596.weighIs (Fin n) k W0 := by
            refine ⟨fun i j => ?_, hW0.2⟩
            rcases hW0.1 i j with h | h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          have hLatA : ∀ t, Audit.A2596.isLatin n (Lfam t) := by
            intro t
            obtain ⟨hrow, hcol⟩ := hLfam.1 t
            refine ⟨fun i => ?_, fun j => ?_⟩
            · refine ⟨fun a b hab => ?_, fun a => ?_⟩
              · obtain ⟨u, hu, huniq⟩ := hrow i (Lfam t i a)
                have ea : a = u := huniq a rfl
                have eb : b = u := huniq b hab.symm
                exact ea.trans eb.symm
              · obtain ⟨u, hu, -⟩ := hrow i a
                exact ⟨u, hu⟩
            · refine ⟨fun a b hab => ?_, fun a => ?_⟩
              · obtain ⟨u, hu, huniq⟩ := hcol j (Lfam t a j)
                have ea : a = u := huniq a rfl
                have eb : b = u := huniq b hab.symm
                exact ea.trans eb.symm
              · obtain ⟨u, hu, -⟩ := hcol j a
                exact ⟨u, hu⟩
          have hLinj : Function.Injective Lfam := by
            intro s t hst
            by_contra hne
            obtain ⟨i0, hi0⟩ : ∃ i : Fin n, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
            obtain ⟨j0, hj0⟩ : ∃ j : Fin n, j.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
            obtain ⟨j1, hj1⟩ : ∃ j : Fin n, j.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
            have hne01 : j0 ≠ j1 := by
              intro hh
              have hv := congrArg Fin.val hh
              omega
            obtain ⟨a, -, huniq⟩ := hLfam.2 s t hne i0 i0
            have e0 : j0 = a := huniq j0 (by rw [hst])
            have e1 : j1 = a := huniq j1 (by rw [hst])
            exact hne01 (e0.trans e1.symm)
          have hScard : (Finset.univ.image Lfam).card = f := by
            rw [Finset.card_image_of_injective Finset.univ hLinj, Finset.card_univ,
              Fintype.card_fin]
          have hLatS : ∀ L ∈ Finset.univ.image Lfam, Audit.A2596.isLatin n L := by
            intro L hL
            obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hL
            exact hLatA t
          have hSuitS : Audit.A2596.mutSuit n (Finset.univ.image Lfam) := by
            intro L1 h1 L2 h2 hne
            obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h2
            have hst : s ≠ t := by
              intro hh
              subst hh
              exact hne rfl
            exact hLfam.2 s t hst
          obtain ⟨S', hS'card, hmut⟩ := hC1 n k f W0 _ hnpos hkpos hW0A hLatS hSuitS hScard
          have hcardtype : Fintype.card ↥S' = f + 1 := by
            rw [Fintype.card_coe, hS'card]
          let e0 := Fintype.equivFinOfCardEq hcardtype
          set enum : Fin (f + 1) → Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
            fun i => (e0.symm i).1 with henumdef
          have henum_mem : ∀ i, enum i ∈ S' := fun i => (e0.symm i).2
          have henum_inj : Function.Injective enum := by
            intro i j hij
            have hsub : e0.symm i = e0.symm j := Subtype.ext hij
            exact e0.symm.injective hsub
          have henum_ne : ∀ i j, i ≠ j → enum i ≠ enum j := by
            intro i j hij heq
            exact hij (henum_inj heq)
          set er : (Fin n × Fin n) ≃ Fin (n ^ 2) :=
            finProdFinEquiv.trans (finCongr (pow_two n).symm) with herdef
          have hreweigh : ∀ M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ,
              Audit.A2596.weighIs (Fin n × Fin n) (k * k) M →
              Audit.A2596s1.IsWeighingInt (n ^ 2) (k ^ 2)
                (Matrix.of fun p q => M (er.symm p) (er.symm q)) := by
            intro M hM
            refine ⟨?_, ?_⟩
            · intro p q
              simp only [Matrix.of_apply]
              rcases hM.1 (er.symm p) (er.symm q) with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl h
            · ext p q
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
                Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
              rw [Equiv.sum_comp er.symm
                (fun s => M (er.symm p) s * M (er.symm q) s)]
              have hentry := congrFun (congrFun hM.2 (er.symm p)) (er.symm q)
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
                smul_eq_mul, Matrix.one_apply] at hentry
              rw [hentry]
              by_cases hpq : p = q
              · subst hpq
                rw [if_pos rfl, if_pos rfl]
                push_cast
                ring
              · have hab : er.symm p ≠ er.symm q :=
                  fun hh => hpq (er.symm.injective hh)
                simp [hpq, hab]
          have hreweighReal : ∀ M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ,
              Audit.A2596.weighIs (Fin n × Fin n) (k * k) M →
              Audit.A2596s1.IsWeighingReal (n ^ 2) (k ^ 2)
                (Audit.A2596s1.realOfIntMat (n ^ 2)
                  (Matrix.of fun p q => M (er.symm p) (er.symm q))) := by
            intro M hM
            refine ⟨?_, ?_⟩
            · intro p q
              simp only [Audit.A2596s1.realOfIntMat, Matrix.map_apply, Matrix.of_apply]
              rcases hM.1 (er.symm p) (er.symm q) with h | h | h
              · rw [h]
                exact Or.inr (Or.inl (by norm_num))
              · rw [h]
                exact Or.inr (Or.inr (by norm_num))
              · rw [h]
                exact Or.inl (by norm_num)
            · ext p q
              simp only [Audit.A2596s1.realOfIntMat, Matrix.mul_apply, Matrix.transpose_apply,
                Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
                Matrix.one_apply, ← Int.cast_mul, ← Int.cast_sum]
              rw [Equiv.sum_comp er.symm
                (fun s => M (er.symm p) s * M (er.symm q) s)]
              have hentry := congrFun (congrFun hM.2 (er.symm p)) (er.symm q)
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
                smul_eq_mul, Matrix.one_apply] at hentry
              rw [hentry]
              by_cases hpq : p = q
              · subst hpq
                rw [if_pos rfl, if_pos rfl]
                push_cast
                ring
              · have hab : er.symm p ≠ er.symm q :=
                  fun hh => hpq (er.symm.injective hh)
                simp [hpq, hab]
          refine ⟨fun i => Matrix.of fun p q => enum i (er.symm p) (er.symm q),
            fun i => hreweigh (enum i) (hmut.1 (enum i) (henum_mem i)), ?_⟩
          intro i j hij
          have hmem_i := henum_mem i
          have hmem_j := henum_mem j
          obtain ⟨m0, U, hkm, hUweigh, hprod⟩ :=
            hmut.2 (enum i) hmem_i (enum j) hmem_j (henum_ne i j hij)
          have hm0k : m0 = k := by
            have hsq : (m0 : ℤ) ^ 2 = (k : ℤ) ^ 2 := by
              have hh : (m0 : ℤ) * (m0 : ℤ) = (k : ℤ) * (k : ℤ) := by
                exact_mod_cast hkm.symm
              rw [pow_two, pow_two]
              exact hh
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hh | hh
            · exact_mod_cast hh
            · exfalso
              have h1 : (0 : ℤ) ≤ (m0 : ℤ) := by positivity
              have h2 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hkpos
              linarith
          rw [hm0k] at hprod
          refine ⟨hreweigh (enum i) (hmut.1 (enum i) hmem_i),
            hreweigh (enum j) (hmut.1 (enum j) hmem_j), ?_⟩
          have hVeq : ((1 / Real.sqrt (((k ^ 2 : ℕ) : ℝ))) •
                (Audit.A2596s1.realOfIntMat (n ^ 2)
                    (Matrix.of fun p q => enum i (er.symm p) (er.symm q)) *
                  (Audit.A2596s1.realOfIntMat (n ^ 2)
                    (Matrix.of fun p q => enum j (er.symm p) (er.symm q))).transpose)) =
              Audit.A2596s1.realOfIntMat (n ^ 2)
                (Matrix.of fun p q => U (er.symm p) (er.symm q)) := by
            ext p q
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
              Matrix.transpose_apply, Audit.A2596s1.realOfIntMat, Matrix.map_apply,
              Matrix.of_apply]
            simp only [← Int.cast_mul, ← Int.cast_sum]
            rw [Equiv.sum_comp er.symm
              (fun s => enum i (er.symm p) s * enum j (er.symm q) s)]
            have hentry := congrFun (congrFun hprod (er.symm p)) (er.symm q)
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              smul_eq_mul] at hentry
            rw [hentry]
            have hsqrt : Real.sqrt (((k ^ 2 : ℕ) : ℝ)) = (k : ℝ) := by
              have hcast : (((k ^ 2 : ℕ) : ℝ)) = (k : ℝ) ^ 2 := by
                push_cast
                ring
              rw [hcast, Real.sqrt_sq (Nat.cast_nonneg k)]
            have hkR : ((k : ℝ) ≠ 0) := by exact_mod_cast (ne_of_gt hkpos)
            rw [hsqrt, one_div]
            push_cast
            rw [← mul_assoc, inv_mul_cancel₀ hkR, one_mul]
          rw [hVeq]
          exact hreweighReal U hUweigh
  · intro _
    exact Audit.A2596.prove_claim_1

end Sub.S2596s1
