import Mathlib
import Audit.A1746
import Audit.A1746s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4006

open scoped BigOperators Matrix

theorem solution : Audit.A1746.claim_2 ↔ Audit.A1746s2.claim_1 := by
  classical
  -- C4 = 完全二部图 K_{2,2}
  let adj4 : Fin 4 → Fin 4 → Bool := fun i j => i.val / 2 != j.val / 2
  have sym4 : (∀ i j : Fin 4, adj4 i j = adj4 j i) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have loopless4 : (∀ i : Fin 4, adj4 i i = false) := by
    intro i
    fin_cases i <;> decide
  have bip4 : (∃ c : Fin 4 → Bool, ∀ i j, adj4 i j = true → c i ≠ c j) := by
    refine ⟨fun i => decide (i.val < 2), ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [adj4]
  have hadj : ∀ k : Fin 4, adj4 0 k = adj4 1 k := by
    intro k
    fin_cases k <;> decide
  -- 第二版 det(xI-S) 在 x=0 为 0
  have hrow : (fun k => ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746s2.somborMatrix adj4) 0 k) =
      (fun k => ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746s2.somborMatrix adj4) 1 k) := by
    funext k
    simp [Audit.A1746s2.somborMatrix, Audit.A1746s2.somborEdgeSO, Audit.A1746s2.somborDeg, hadj]
  have hdet : ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746s2.somborMatrix adj4).det = 0 := by
    exact Matrix.det_zero_of_row_eq (by decide) hrow
  -- 四个顶点度都是 2
  have d0 : Audit.A1746s2.somborDeg adj4 0 = 2 := by decide
  have d1 : Audit.A1746s2.somborDeg adj4 1 = 2 := by decide
  have d2 : Audit.A1746s2.somborDeg adj4 2 = 2 := by decide
  have d3 : Audit.A1746s2.somborDeg adj4 3 = 2 := by decide
  -- 具体 2-匹配 beta0 = {(0,2),(1,3)}
  let beta0 : Finset (Fin 4 × Fin 4) := {((0 : Fin 4), (2 : Fin 4)), ((1 : Fin 4), (3 : Fin 4))}
  have beta0_mem : beta0 ∈ (Finset.univ.filter (fun β : Finset (Fin 4 × Fin 4) =>
      Audit.A1746s2.somborIsMatching adj4 β ∧ β.card = 2)) := by
    simp [beta0, Audit.A1746s2.somborIsMatching, Audit.A1746s2.somborEdges,
      Audit.A1746s2.somborEdgeDisj, adj4]
    constructor <;> decide
  have matchSO_nonneg : ∀ β : Finset (Fin 4 × Fin 4), 0 ≤ Audit.A1746s2.somborMatchSO adj4 β := by
    intro β
    unfold Audit.A1746s2.somborMatchSO
    exact Finset.prod_nonneg (by intro e he; unfold Audit.A1746s2.somborEdgeSO; positivity)
  have beta0_SO : Audit.A1746s2.somborMatchSO adj4 beta0 = 64 := by
    norm_num [Audit.A1746s2.somborMatchSO, beta0, Audit.A1746s2.somborEdgeSO, d0, d1, d2, d3]
  have hb2_pos : 0 < Audit.A1746s2.somborB adj4 2 := by
    unfold Audit.A1746s2.somborB
    simp only [if_neg (by decide : (2 : ℕ) ≠ 0)]
    have hle : Audit.A1746s2.somborMatchSO adj4 beta0 ≤
        (Finset.univ.filter (fun β : Finset (Fin 4 × Fin 4) =>
          Audit.A1746s2.somborIsMatching adj4 β ∧ β.card = 2)).sum
          (fun β => Audit.A1746s2.somborMatchSO adj4 β) := by
      apply Finset.single_le_sum
      · intro b hb
        exact matchSO_nonneg b
      · exact beta0_mem
    rw [beta0_SO] at hle
    nlinarith
  have sum_at_zero : (Finset.range (4 / 2 + 1)).sum
      (fun k => (-1 : ℝ)^k * Audit.A1746s2.somborB adj4 k * (0 : ℝ)^(4 - 2*k)) =
      Audit.A1746s2.somborB adj4 2 := by
    norm_num [Finset.sum_range_succ]
  have not_second : ¬ Audit.A1746s2.claim_1 := by
    intro h
    have hspec := h 4 adj4 sym4 loopless4 bip4 0
    rw [sum_at_zero, hdet] at hspec
    nlinarith [hb2_pos]
  -- 原版同样被 C4 证伪
  have not_orig : ¬ Audit.A1746.claim_2 := by
    intro h
    have hsimple : Audit.A1746.simpleAdj adj4 := by
      refine ⟨loopless4, sym4⟩
    have hbip' : Audit.A1746.isBipartite adj4 := by
      refine ⟨fun i => decide (i.val < 2), ?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [adj4]
    have hdeg' : Audit.A1746.vertexDegree adj4 0 = Audit.A1746.vertexDegree adj4 1 := by decide
    have hrow' : (fun k => ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746.somborMat adj4) 0 k) =
        (fun k => ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746.somborMat adj4) 1 k) := by
      funext k
      simp [Audit.A1746.somborMat, Audit.A1746.somborSquare, hadj, hdeg']
    have hdet' : ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Audit.A1746.somborMat adj4).det = 0 := by
      exact Matrix.det_zero_of_row_eq (by decide) hrow'
    have hm2' : Audit.A1746.matchingWeight adj4 (Audit.A1746.somborSquare adj4) 2 = 128 := by decide
    have hrange' : List.range (4 / 2 + 1) = [0, 1, 2] := by decide
    have hrhs' : Audit.A1746.matchingPolynomial adj4 (Audit.A1746.somborSquare adj4) 0 = 128 := by
      simp [Audit.A1746.matchingPolynomial, hrange', hm2']
    have hspec := h 4 adj4 hsimple hbip' 0
    rw [hdet', hrhs'] at hspec
    norm_num at hspec
  constructor
  · intro h
    exact (not_orig h).elim
  · intro h
    exact (not_second h).elim

end Sub.S4006
