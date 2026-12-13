import Mathlib
import Audit.A3046
import Audit.A3046s7

set_option autoImplicit false

namespace Sub.S3046s7

theorem solution : Audit.A3046.claim_7 ↔ Audit.A3046s7.claim_1 := by
  classical
  have hvertex : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W),
      Audit.A3046s7.vertexDeg H v = H.degree v := by
    intro W _ _ H _ v
    unfold Audit.A3046s7.vertexDeg
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Audit.A3046.degIn_univ]
    rfl
  have hcross : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) (T : Finset W),
      Audit.A3046s7.crossDeg H v T = Audit.A3046.degIn H v T := by
    intro W _ _ H _ v T
    unfold Audit.A3046s7.crossDeg Audit.A3046.degIn
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp
  have heq : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (S T : Finset W),
      Audit.A3046s7.eBetween H S T = Audit.A3046.crossEdges H S T := by
    intro W _ _ H _ S T
    unfold Audit.A3046s7.eBetween Audit.A3046.crossEdges
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext p
    simp [and_assoc]
  constructor
  · intro _ n G hn hdeg A' B' hdisj huniv hA hB
    have hreg7 : G.IsRegularOfDegree (Fintype.card (Fin n) / 2 - 1) := by
      intro v
      rw [← hvertex]
      simpa using hdeg v
    obtain ⟨h1, h2, h3⟩ := Audit.A3046.prove_claim_7 (Fin n) G (by simpa using hn) hreg7 A' B' hdisj huniv (by simpa using hA) (by simpa using hB)
    refine ⟨fun X hX => by
      rw [heq, heq]
      exact h1 X hX, fun v hv => by
      rw [hcross, heq]
      have hq : ((2 * Audit.A3046.degIn G v B' : ℕ) : ℚ) ≤ (Audit.A3046.crossEdges G A' B' : ℚ) := by
        exact_mod_cast h2 v hv
      push_cast at hq
      linarith, fun v hv => by
      rw [hcross, heq]
      have hq : ((2 * Audit.A3046.degIn G v A' : ℕ) : ℚ) ≤ (Audit.A3046.crossEdges G A' B' : ℚ) := by
        exact_mod_cast h3 v hv
      push_cast at hq
      linarith⟩
  · intro hclaim V _ _ G _ hmod hreg A' B' hdisj huniv hAcard hBcard
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hmem : ∀ (S : Finset V) (i : Fin (Fintype.card V)),
        i ∈ S.map e.toEmbedding ↔ e.symm i ∈ S := by
      intro S i
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, hxi⟩
        rw [← hxi]
        simpa using hx
      · intro hi
        exact ⟨e.symm i, hi, by simp⟩
    have htransE : ∀ (S T : Finset V),
        Audit.A3046s7.eBetween (G.comap (⇑e.symm)) (S.map e.toEmbedding) (T.map e.toEmbedding) =
          Audit.A3046.crossEdges G S T := by
      intro S T
      rw [← heq]
      unfold Audit.A3046s7.eBetween
      apply Nat.card_congr
      refine Equiv.subtypeEquiv (Equiv.prodCongr e.symm e.symm) ?_
      rintro ⟨a, b⟩
      simp [SimpleGraph.comap_adj, hmem]
    have htransC : ∀ (T : Finset V) (i : Fin (Fintype.card V)),
        Audit.A3046s7.crossDeg (G.comap (⇑e.symm)) i (T.map e.toEmbedding) =
          Audit.A3046s7.crossDeg G (e.symm i) T := by
      intro T i
      unfold Audit.A3046s7.crossDeg
      apply Nat.card_congr
      refine Equiv.subtypeEquiv e.symm ?_
      intro w
      simp [SimpleGraph.comap_adj, hmem]
    have htransV : ∀ (i : Fin (Fintype.card V)),
        Audit.A3046s7.vertexDeg (G.comap (⇑e.symm)) i =
          Audit.A3046s7.vertexDeg G (e.symm i) := by
      intro i
      unfold Audit.A3046s7.vertexDeg
      apply Nat.card_congr
      refine Equiv.subtypeEquiv e.symm ?_
      intro w
      simp [SimpleGraph.comap_adj]
    have hdisj2 : Disjoint (A'.map e.toEmbedding) (B'.map e.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      rw [hmem] at hi hj
      exact Finset.disjoint_left.mp hdisj hi hj
    have hunion2 : (A'.map e.toEmbedding) ∪ (B'.map e.toEmbedding) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, hmem]
      have hmemv : e.symm i ∈ A' ∪ B' := by rw [huniv]; simp
      simpa using hmemv
    have hreg2 : ∀ i : Fin (Fintype.card V),
        Audit.A3046s7.vertexDeg (G.comap (⇑e.symm)) i = Fintype.card V / 2 - 1 := by
      intro i
      rw [htransV, hvertex]
      exact hreg (e.symm i)
    obtain ⟨h1, h2, h3⟩ := hclaim (Fintype.card V) (G.comap (⇑e.symm)) hmod hreg2
      (A'.map e.toEmbedding) (B'.map e.toEmbedding) hdisj2 hunion2
      (by simp [Finset.card_map, hAcard]) (by simp [Finset.card_map, hBcard])
    have hmap_sdiff : ∀ (S T : Finset V),
        (S \ T).map e.toEmbedding = (S.map e.toEmbedding) \ (T.map e.toEmbedding) := by
      intro S T
      ext i
      simp [hmem]
    refine ⟨fun X hX => by
      have hsub : X.map e.toEmbedding ⊆ A'.map e.toEmbedding := by
        intro i hi
        rw [hmem] at hi ⊢
        exact hX hi
      have hineq := h1 (X.map e.toEmbedding) hsub
      rw [← hmap_sdiff, htransE, htransE] at hineq
      simp only [Finset.card_map] at hineq
      exact hineq, ?_, ?_⟩
    · intro v hv
      have hAi := h2 (e v) (by rw [hmem]; simpa using hv)
      rw [htransC, htransE] at hAi
      simp only [Equiv.symm_apply_apply] at hAi
      rw [hcross] at hAi
      have hq : ((2 * Audit.A3046.degIn G v B' : ℕ) : ℚ) ≤ (Audit.A3046.crossEdges G A' B' : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    · intro v hv
      have hBi := h3 (e v) (by rw [hmem]; simpa using hv)
      rw [htransC, htransE] at hBi
      simp only [Equiv.symm_apply_apply] at hBi
      rw [hcross] at hBi
      have hq : ((2 * Audit.A3046.degIn G v A' : ℕ) : ℚ) ≤ (Audit.A3046.crossEdges G A' B' : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq

end Sub.S3046s7
