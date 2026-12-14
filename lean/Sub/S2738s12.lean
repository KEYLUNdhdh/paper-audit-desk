import Mathlib
import Audit.A2738
import Audit.A2738s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2738s12

private lemma colorable_comap_equiv {V W : Type*} {G : SimpleGraph V} (e : V ≃ W) (k : ℕ) :
    (G.comap e.symm).Colorable k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c⟩
    exact ⟨⟨fun v => c (e v), fun h => c.valid (by simpa using h)⟩⟩
  · rintro ⟨c⟩
    exact ⟨⟨fun w => c (e.symm w), fun h => c.valid h⟩⟩

private lemma chromB_eq_sInf (L : Audit.A2738s12.BGraph) :
    Audit.A2738s12.chromB L = sInf {k : ℕ | L.graph.Colorable k} := rfl

private lemma colorable_of_le_chromB {L : Audit.A2738s12.BGraph} {k : ℕ}
    (h : L.graph.Colorable k) : Audit.A2738s12.chromB L ≤ k :=
  Nat.sInf_le h

private lemma chromB_colorable (L : Audit.A2738s12.BGraph) :
    L.graph.Colorable (Audit.A2738s12.chromB L) := by
  haveI := L.instFintype
  have hne : {k : ℕ | Nonempty (L.graph.Coloring (Fin k))}.Nonempty := by
    refine ⟨Fintype.card L.V, ⟨⟨Fintype.equivFin L.V, fun h => ?_⟩⟩⟩
    intro heq
    exact h.ne ((Fintype.equivFin L.V).injective heq)
  exact Nat.sInf_mem hne

private lemma llFree_iff_embed (LL : Set Audit.A2738s12.BGraph) (n : ℕ) (G : SimpleGraph (Fin n)) :
    Audit.A2738s12.llFree LL n G ↔
      ∀ L ∈ LL, ¬ Nonempty (L.graph ↪g G) := by
  constructor
  · intro h L hL ⟨f⟩
    exact h L hL ⟨f, f.injective, fun x y => f.map_rel_iff.symm⟩
  · intro h L hL ⟨f, hinj, hadj⟩
    exact h L hL ⟨⟨⟨f, hinj⟩, fun {x y} => (hadj x y).symm⟩⟩

private lemma embed_comap_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {U : Type*} (e : V ≃ U) :
    Nonempty ((G.comap e.symm) ↪g H) ↔ Nonempty (G ↪g H) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨⟨f ∘ e, f.injective.comp e.injective⟩, fun {x y} => by
      simpa using f.map_rel_iff (a := e x) (b := e y)⟩⟩
  · rintro ⟨f⟩
    exact ⟨⟨⟨f ∘ e.symm, f.injective.comp e.symm.injective⟩, fun {x y} => f.map_rel_iff⟩⟩

theorem solution : Audit.A2738.claim_12 ↔ Audit.A2738s12.claim_1 := by
  constructor
  · intro h12 LL p hp hinf
    have hne : {k : ℕ | ∃ L : Audit.A2738s12.BGraph, L ∈ LL ∧ Audit.A2738s12.chromB L = k}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Nat.sInf_empty] at hinf
      omega
    have hmem : p + 1 ∈ {k : ℕ | ∃ L : Audit.A2738s12.BGraph, L ∈ LL ∧ Audit.A2738s12.chromB L = k} := by
      rw [hinf]
      exact Nat.sInf_mem hne
    rcases hmem with ⟨L0, hL0, hchrom0⟩
    let L' : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
      {F | ∃ L ∈ LL, ∃ e : L.V ≃ Fin F.1, F.2 = L.graph.comap e.symm}
    have hnoP : ∀ F ∈ L', ¬ F.2.Colorable p := by
      rintro ⟨m, G⟩ ⟨L, hL, e, heq⟩ hcol
      dsimp only at heq hcol
      rw [heq, colorable_comap_equiv] at hcol
      have hle : Audit.A2738s12.chromB L ≤ p := colorable_of_le_chromB hcol
      have hge : p + 1 ≤ Audit.A2738s12.chromB L := by
        rw [hinf]
        exact Nat.sInf_le ⟨L, hL, rfl⟩
      omega
    have hexP1 : ∃ F ∈ L', F.2.Colorable (p + 1) := by
      haveI := L0.instFintype
      let e0 := Fintype.equivFin L0.V
      refine ⟨⟨Fintype.card L0.V, L0.graph.comap e0.symm⟩, ⟨L0, hL0, e0, rfl⟩, ?_⟩
      rw [colorable_comap_equiv, ← hchrom0]
      exact chromB_colorable L0
    have hlittle := h12 L' p hp hnoP hexP1
    have hex_eq : ∀ n, Audit.A2738s12.exNum LL n = Audit.A2738.exVal L' n := by
      intro n
      unfold Audit.A2738s12.exNum Audit.A2738.exVal Audit.A2738.ecount
      congr 1
      ext k
      simp only [Set.mem_setOf_eq, Set.ncard_def]
      constructor
      · rintro ⟨G, hfree, hcard⟩
        refine ⟨G, ?_, hcard⟩
        rintro ⟨m, F⟩ ⟨L, hL, e, heq⟩ hnem
        dsimp only at heq hnem
        rw [heq, embed_comap_iff] at hnem
        exact (llFree_iff_embed LL n G).mp hfree L hL hnem
      · rintro ⟨G, hfree, hcard⟩
        refine ⟨G, ?_, hcard⟩
        rw [llFree_iff_embed]
        intro L hL hnem
        haveI := L.instFintype
        let e := Fintype.equivFin L.V
        apply hfree ⟨Fintype.card L.V, L.graph.comap e.symm⟩ ⟨L, hL, e, rfl⟩
        rwa [embed_comap_iff]
    refine ⟨fun n => (Audit.A2738s12.exNum LL n : ℝ) - (1 - 1 / (p : ℝ)) * (Nat.choose n 2 : ℝ),
      fun n => by ring, ?_⟩
    simpa [hex_eq] using hlittle
  · intro h1 L p hp hnoP hexP1
    let LL : Set Audit.A2738s12.BGraph :=
      {B | ∃ F ∈ L, ∃ e : B.V ≃ Fin F.1, B.graph = F.2.comap e}
    have hinf : p + 1 = sInf {k : ℕ | ∃ B : Audit.A2738s12.BGraph, B ∈ LL ∧ Audit.A2738s12.chromB B = k} := by
      apply le_antisymm
      · apply le_csInf
        · rcases hexP1 with ⟨F, hF, hcol⟩
          let B : Audit.A2738s12.BGraph := ⟨Fin F.1, F.2⟩
          exact ⟨Audit.A2738s12.chromB B, B, ⟨F, hF, Equiv.refl _, rfl⟩, rfl⟩
        · rintro k ⟨B, ⟨F, hF, e, heq⟩, rfl⟩
          by_contra hlt
          have hle : Audit.A2738s12.chromB B ≤ p := by omega
          have hcolB : B.graph.Colorable p := by
            rcases chromB_colorable B with ⟨c⟩
            exact ⟨⟨fun v => Fin.castLE hle (c v), fun h => by
              intro heq'
              exact c.valid h (Fin.ext (by simpa using congrArg Fin.val heq'))⟩⟩
          have hcolF : F.2.Colorable p := by
            rw [heq] at hcolB
            rcases hcolB with ⟨c⟩
            exact ⟨⟨fun v => c (e.symm v), fun h => c.valid (by simpa using h)⟩⟩
          exact hnoP F hF hcolF
      · rcases hexP1 with ⟨F, hF, hcol⟩
        let B : Audit.A2738s12.BGraph := ⟨Fin F.1, F.2⟩
        have hmem : Audit.A2738s12.chromB B ∈
            {k : ℕ | ∃ B : Audit.A2738s12.BGraph, B ∈ LL ∧ Audit.A2738s12.chromB B = k} :=
          ⟨B, ⟨F, hF, Equiv.refl _, rfl⟩, rfl⟩
        exact le_trans (Nat.sInf_le hmem) (colorable_of_le_chromB hcol)
    rcases h1 LL p hp hinf with ⟨e, he_eq, hlittle⟩
    have hex_eq : ∀ n, Audit.A2738.exVal L n = Audit.A2738s12.exNum LL n := by
      intro n
      unfold Audit.A2738.exVal Audit.A2738s12.exNum Audit.A2738.ecount
      congr 1
      ext k
      simp only [Set.mem_setOf_eq, Set.ncard_def]
      constructor
      · rintro ⟨G, hfree, hcard⟩
        refine ⟨G, ?_, hcard⟩
        rw [llFree_iff_embed]
        rintro B ⟨F, hF, eB, heq⟩ ⟨f⟩
        apply hfree F hF
        rw [heq] at f
        exact ⟨⟨⟨f ∘ eB.symm, f.injective.comp eB.symm.injective⟩, fun {x y} => by
          simpa using f.map_rel_iff (a := eB.symm x) (b := eB.symm y)⟩⟩
      · rintro ⟨G, hfree, hcard⟩
        refine ⟨G, ?_, hcard⟩
        intro F hF hnem
        rw [llFree_iff_embed] at hfree
        exact hfree ⟨Fin F.1, F.2⟩ ⟨F, hF, Equiv.refl _, rfl⟩ hnem
    have hsub : (fun n : ℕ => (Audit.A2738.exVal L n : ℝ) -
        (1 - 1 / (p : ℝ)) * ((n.choose 2 : ℕ) : ℝ)) = e := by
      ext n
      rw [hex_eq n, he_eq n]
      ring
    rwa [hsub]

end Sub.S2738s12
