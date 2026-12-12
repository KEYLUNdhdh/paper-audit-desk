import Mathlib
import Audit.A1682
import Audit.A1682s3

set_option autoImplicit false

namespace Sub.S1682s3

theorem solution : Audit.A1682.claim_3 ↔ Audit.A1682s3.claim_1 := by
  have hAdjEq : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Audit.A1682s3.adjMat G = G.adjMatrix ℝ := by
    intro n G inst
    funext i j
    by_cases h : G.Adj i j <;> simp [Audit.A1682s3.adjMat, SimpleGraph.adjMatrix, h]
  have hCharEq : ∀ (n : ℕ) (S : Finset (Fin n)),
      Audit.A1682s3.charVec (S : Set (Fin n)) = Audit.A1682.charVec S := by
    intro n S
    funext i
    by_cases hi : i ∈ S <;> simp [Audit.A1682s3.charVec, Audit.A1682.charVec, hi]
  have hperm : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ),
      IsUnit (Audit.A1682s3.walkMat A z) ↔ (Audit.A1682.walkMat A z).det ≠ 0 := by
    intro n A z
    let e : Fin n ≃ Fin n := (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))
    have he : ∀ j : Fin n, (e j).val = (Fintype.equivFin (Fin n) j).val := fun j => rfl
    let P : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = e j then 1 else 0
    let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => if j = e i then 1 else 0
    have hP : ∀ i j, P i j = if i = e j then (1 : ℝ) else 0 := fun i j => rfl
    have hQ : ∀ i j, Q i j = if j = e i then (1 : ℝ) else 0 := fun i j => rfl
    have hPQ : P * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij
        have hsum : (∑ k : Fin n, P i k * Q k i) = P i (e.symm i) * Q (e.symm i) i := by
          apply Finset.sum_eq_single (e.symm i)
          · intro k _ hk
            have hik : i ≠ e k := by
              intro hie
              apply hk
              rw [hie]
              exact (e.symm_apply_apply k).symm
            simp [hP, hik]
          · simp
        rw [hsum]
        simp [hP, hQ]
      · have hsum : (∑ k : Fin n, P i k * Q k j) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hik : i = e k
          · have hjk : j ≠ e k := by
              intro hj
              apply hij
              rw [hik, hj]
            simp [hQ, hjk]
          · simp [hP, hik]
        rw [hsum]
        simp [hij]
    have hQP : Q * P = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij
        have hsum : (∑ k : Fin n, Q i k * P k i) = Q i (e i) * P (e i) i := by
          apply Finset.sum_eq_single (e i)
          · intro k _ hk
            simp [hQ, hk]
          · simp
        rw [hsum]
        simp [hP, hQ]
      · have hsum : (∑ k : Fin n, Q i k * P k j) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k = e i
          · subst hk
            have hne : e i ≠ e j := by
              intro hEq
              apply hij
              exact e.injective hEq
            simp [hP, hne]
          · simp [hQ, hk]
        rw [hsum]
        simp [hij]
    have hW : Audit.A1682.walkMat A z = Audit.A1682s3.walkMat A z * P := by
      ext i j
      rw [Matrix.mul_apply]
      have hsum : (∑ k : Fin n, Audit.A1682s3.walkMat A z i k * P k j)
          = Audit.A1682s3.walkMat A z i (e j) * P (e j) j := by
        apply Finset.sum_eq_single (e j)
        · intro k _ hk
          simp [hP, hk]
        · simp
      rw [hsum]
      simp [hP, Audit.A1682.walkMat, Audit.A1682s3.walkMat, he]
    have hPunit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
    have hQunit : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
    have hiff : IsUnit (Audit.A1682s3.walkMat A z) ↔ IsUnit (Audit.A1682.walkMat A z) := by
      constructor
      · intro h
        rw [hW]
        exact h.mul hPunit
      · intro h
        rw [hW] at h
        have h' := h.mul hQunit
        rw [Matrix.mul_assoc, hPQ, mul_one] at h'
        exact h'
    rw [hiff, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero
  constructor
  · intro hA v G Sset
    by_cases hv : 1 ≤ v
    · letI : DecidableRel G.Adj := Classical.decRel G.Adj
      letI := (Set.toFinite Sset).fintype
      have h := hA v hv G Sset.toFinset
      dsimp only at h
      have hChar : Audit.A1682.charVec Sset.toFinset = Audit.A1682s3.charVec Sset := by
        funext i
        by_cases hi : i ∈ Sset <;> simp [Audit.A1682.charVec, Audit.A1682s3.charVec, hi]
      have hAdj : Audit.A1682s3.adjMat G = G.adjMatrix ℝ := hAdjEq v G
      rw [hAdj, ← hChar]
      obtain ⟨h1, h2⟩ := h
      simp only [Audit.A1682.isControllablePair, Audit.A1682.isControllableMat] at h1
      constructor
      · exact (hperm v (G.adjMatrix ℝ) (Audit.A1682.charVec Sset.toFinset)).trans h1
      · exact h2
    · have hv0 : v = 0 := by omega
      subst hv0
      have hzero : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M = 0 := by
        intro M
        funext i
        exact absurd i.2 (Nat.not_lt_zero _)
      have htopadj : Algebra.adjoin ℝ ({Audit.A1682s3.adjMat G,
          Audit.A1682s3.outerMat (Audit.A1682s3.charVec Sset)} :
          Set (Matrix (Fin 0) (Fin 0) ℝ)) = ⊤ := by
        apply eq_top_iff.mpr
        intro M _
        rw [hzero M]
        exact zero_mem _
      have hunit : IsUnit (Audit.A1682s3.walkMat (Audit.A1682s3.adjMat G)
          (Audit.A1682s3.charVec Sset)) := by
        have h1 : Audit.A1682s3.walkMat (Audit.A1682s3.adjMat G)
            (Audit.A1682s3.charVec Sset) = 1 := (hzero _).trans (hzero 1).symm
        rw [h1]
        exact isUnit_one
      have hli : LinearIndependent ℝ (Audit.A1682s3.famMat (Audit.A1682s3.adjMat G)
          (Audit.A1682s3.charVec Sset)) := by
        rw [linearIndependent_iff']
        intro s g hg i hi
        exact absurd i.1.2 (Nat.not_lt_zero _)
      have htopspan : Submodule.span ℝ (Set.range (Audit.A1682s3.famMat
          (Audit.A1682s3.adjMat G) (Audit.A1682s3.charVec Sset))) = ⊤ := by
        apply eq_top_iff.mpr
        intro M _
        rw [hzero M]
        exact Submodule.zero_mem _
      constructor
      · exact iff_of_true hunit htopadj
      · exact iff_of_true htopadj ⟨hli, htopspan⟩
  · intro hS n hn X inst Sfin
    dsimp only
    obtain ⟨h1, h2⟩ := hS n X (Sfin : Set (Fin n))
    rw [hAdjEq n X, hCharEq n Sfin] at h1 h2
    constructor
    · simp only [Audit.A1682.isControllablePair, Audit.A1682.isControllableMat]
      exact (hperm n (X.adjMatrix ℝ) (Audit.A1682.charVec Sfin)).symm.trans h1
    · exact h2

end Sub.S1682s3
