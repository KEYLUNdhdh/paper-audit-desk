import Mathlib
import Audit.A2586
import Audit.A2586s5

set_option autoImplicit false

namespace Sub.S2586s5

theorem solC : ∀ s : Fin 5, Audit.A2586s5.CfamilyEx (s.val + 1) =
    Audit.A2586.colBlock Audit.A2586.exW s := by
  intro s
  obtain ⟨_, _, _, _, hCol, _, _, _⟩ := Audit.A2586.prove_claim_5
  rw [hCol s]
  fin_cases s <;> decide

theorem solB1val : ∀ i j : Fin 5, Audit.A2586s5.B1matEx i j =
    (Audit.A2586.exL1 i j).val + 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem solB2val : ∀ i j : Fin 5, Audit.A2586s5.B2matEx i j =
    (Audit.A2586.exL2 i j).val + 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem solEq1 : Audit.A2586s5.Wtilde1Ex =
    Audit.A2586.blockMat Audit.A2586.exW Audit.A2586.exL1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  show Audit.A2586s5.CfamilyEx (Audit.A2586s5.B1matEx i j) a b =
    Audit.A2586.colBlock Audit.A2586.exW (Audit.A2586.exL1 i j) a b
  rw [solB1val i j, solC (Audit.A2586.exL1 i j)]

theorem solEq2 : Audit.A2586s5.Wtilde2Ex =
    Audit.A2586.blockMat Audit.A2586.exW Audit.A2586.exL2 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  show Audit.A2586s5.CfamilyEx (Audit.A2586s5.B2matEx i j) a b =
    Audit.A2586.colBlock Audit.A2586.exW (Audit.A2586.exL2 i j) a b
  rw [solB2val i j, solC (Audit.A2586.exL2 i j)]

theorem solCol1 : Audit.A2586s5.colOuterEx Audit.A2586s5.WmatEx 0 =
    Audit.A2586s5.C1matEx := by
  decide

theorem solCol2 : Audit.A2586s5.colOuterEx Audit.A2586s5.WmatEx 1 =
    Audit.A2586s5.C2matEx := by
  decide

theorem solCol3 : Audit.A2586s5.colOuterEx Audit.A2586s5.WmatEx 2 =
    Audit.A2586s5.C3matEx := by
  decide

theorem solCol4 : Audit.A2586s5.colOuterEx Audit.A2586s5.WmatEx 3 =
    Audit.A2586s5.C4matEx := by
  decide

theorem solLat1Bounds : ∀ i j : Fin 5, 1 ≤ Audit.A2586s5.L1matEx i j ∧
    Audit.A2586s5.L1matEx i j ≤ 5 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem solLat1Row : ∀ i : Fin 5, ∀ a : ℕ, 1 ≤ a → a ≤ 5 →
    ∃! j : Fin 5, Audit.A2586s5.L1matEx i j = a := by
  intro i a h1 h2
  unfold ExistsUnique
  interval_cases a <;> fin_cases i <;> decide

theorem solLat1Col : ∀ j : Fin 5, ∀ a : ℕ, 1 ≤ a → a ≤ 5 →
    ∃! i : Fin 5, Audit.A2586s5.L1matEx i j = a := by
  intro j a h1 h2
  unfold ExistsUnique
  interval_cases a <;> fin_cases j <;> decide

theorem solLatin1 : Audit.A2586s5.IsLatinSquareMat Audit.A2586s5.L1matEx := by
  exact ⟨solLat1Bounds, solLat1Row, solLat1Col⟩

theorem solLat2Bounds : ∀ i j : Fin 5, 1 ≤ Audit.A2586s5.L2matEx i j ∧
    Audit.A2586s5.L2matEx i j ≤ 5 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem solLat2Row : ∀ i : Fin 5, ∀ a : ℕ, 1 ≤ a → a ≤ 5 →
    ∃! j : Fin 5, Audit.A2586s5.L2matEx i j = a := by
  intro i a h1 h2
  unfold ExistsUnique
  interval_cases a <;> fin_cases i <;> decide

theorem solLat2Col : ∀ j : Fin 5, ∀ a : ℕ, 1 ≤ a → a ≤ 5 →
    ∃! i : Fin 5, Audit.A2586s5.L2matEx i j = a := by
  intro j a h1 h2
  unfold ExistsUnique
  interval_cases a <;> fin_cases j <;> decide

theorem solLatin2 : Audit.A2586s5.IsLatinSquareMat Audit.A2586s5.L2matEx := by
  exact ⟨solLat2Bounds, solLat2Row, solLat2Col⟩

theorem solSuit : Audit.A2586s5.IsSuitableMat Audit.A2586s5.L1matEx
    Audit.A2586s5.L2matEx := by
  intro r s
  unfold ExistsUnique
  fin_cases r <;> fin_cases s <;> decide

theorem solBlock1 : ∀ p q : Fin 5,
    Audit.A2586s5.blockOfEx Audit.A2586s5.Wtilde1Ex p q =
      Audit.A2586s5.CfamilyEx (Audit.A2586s5.B1matEx p q) := by
  intro p q
  ext a b
  rfl

theorem solBlock2 : ∀ p q : Fin 5,
    Audit.A2586s5.blockOfEx Audit.A2586s5.Wtilde2Ex p q =
      Audit.A2586s5.CfamilyEx (Audit.A2586s5.B2matEx p q) := by
  intro p q
  ext a b
  rfl

theorem solWeighW : Audit.A2586s5.IsWeighingMat Audit.A2586s5.WmatEx 3 := by
  obtain ⟨hW, _, _, _, _, _, _, _⟩ := Audit.A2586.prove_claim_5
  have hEqW : Audit.A2586s5.WmatEx = Audit.A2586.exW := rfl
  rw [hEqW]
  refine ⟨?_, ?_⟩
  · intro i j
    rcases hW.1 i j with hh | hh | hh <;> simp [hh]
  · simpa using hW.2

theorem solWeigh1 : Audit.A2586s5.IsWeighingMat Audit.A2586s5.Wtilde1Ex 9 := by
  obtain ⟨_, _, _, _, _, hB1, _, _⟩ := Audit.A2586.prove_claim_5
  rw [solEq1]
  refine ⟨?_, ?_⟩
  · intro p q
    rcases hB1.1 p q with hh | hh | hh <;> simp [hh]
  · simpa using hB1.2

theorem solWeigh2 : Audit.A2586s5.IsWeighingMat Audit.A2586s5.Wtilde2Ex 9 := by
  obtain ⟨_, _, _, _, _, _, hB2, _⟩ := Audit.A2586.prove_claim_5
  rw [solEq2]
  refine ⟨?_, ?_⟩
  · intro p q
    rcases hB2.1 p q with hh | hh | hh <;> simp [hh]
  · simpa using hB2.2

theorem solUnb : Audit.A2586s5.IsUnbiasedMat Audit.A2586s5.Wtilde1Ex
    Audit.A2586s5.Wtilde2Ex := by
  obtain ⟨_, _, _, _, _, _, _, hUnb⟩ := Audit.A2586.prove_claim_5
  obtain ⟨m, U, hm, hU, hprod⟩ := hUnb
  have hm_le : m ≤ 3 := by
    rcases lt_or_ge m 4 with hlt | hge
    · omega
    · exfalso
      have h44 : 4 * 4 ≤ m * m := Nat.mul_le_mul hge hge
      rw [← hm] at h44
      norm_num at h44
  have hm_ge : 3 ≤ m := by
    rcases lt_or_ge m 3 with hlt | hge
    · exfalso
      have h22 : m * m ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
      rw [← hm] at h22
      norm_num at h22
    · exact hge
  have hm3 : m = 3 := by omega
  subst hm3
  rw [solEq1, solEq2]
  refine ⟨U, ?_, ?_, ?_⟩
  · simpa using hprod
  · intro p q
    rcases hU.1 p q with hh | hh | hh <;> simp [hh]
  · simpa using hU.2

theorem solClaim1 : Audit.A2586s5.claim_1 := by
  refine ⟨solWeighW, solLatin1, solLatin2, solSuit, solCol1, solCol2, solCol3,
    solCol4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, solBlock1, solBlock2,
    solWeigh1, solWeigh2, solUnb⟩

theorem solution : Audit.A2586.claim_5 ↔ Audit.A2586s5.claim_1 :=
  ⟨fun _ => solClaim1, fun _ => Audit.A2586.prove_claim_5⟩

end Sub.S2586s5
