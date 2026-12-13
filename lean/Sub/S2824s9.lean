import Mathlib
import Audit.A2824
import Audit.A2824s9

set_option autoImplicit false

namespace Sub.S2824s9

theorem solution : Audit.A2824.claim_9 ↔ Audit.A2824s9.claim_1 := by
  have iso_iff : ∀ {α β : Type} [MetricSpace α] [MetricSpace β] (f : α → β),
      Isometry f ↔ Audit.A2824s9.IsEmbeddingMap f := by
    intro α β _ _ f
    exact isometry_iff_dist_eq
  have ess_iff : ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (i : X → Y),
      Audit.A2824.IsEssentialEmbedding i ↔ Isometry i ∧ Audit.A2824s9.IsEssential i := by
    intro X Y _ _ i
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro Z _ hh hhlip hem
      exact (iso_iff hh).mp (h.2 Z hh hhlip ((iso_iff (hh ∘ i)).mpr hem))
    · intro h
      refine ⟨h.1, ?_⟩
      intro Z _ hh hhlip hiso
      exact (iso_iff hh).mpr (h.2 Z hh hhlip ((iso_iff (hh ∘ i)).mp hiso))
  constructor
  · intro h9 X Y _ _ i hiEmb
    have hiIso : Isometry i := (iso_iff i).mpr hiEmb
    obtain ⟨a1, a2, a3⟩ := h9 X Y i hiIso
    have ess_eq : Audit.A2824.IsEssentialEmbedding i ↔ Audit.A2824s9.IsEssential i := by
      rw [ess_iff i]
      exact ⟨fun h => h.2, fun h => ⟨hiIso, h⟩⟩
    have hull_eq : Audit.A2824.IsInjectiveHull i ↔ Audit.A2824s9.IsInjectiveHull i := by
      unfold Audit.A2824.IsInjectiveHull Audit.A2824s9.IsInjectiveHull
      exact and_congr ess_eq Iff.rfl
    have max_eq : (Audit.A2824.IsEssentialEmbedding i ∧
        ∀ (Z : Type) [MetricSpace Z] (j : Y → Z),
          Audit.A2824.IsEssentialEmbedding j → Function.Surjective j) ↔
        Audit.A2824s9.IsMaximalEssential i := by
      constructor
      · intro h
        refine ⟨ess_eq.mp h.1, ?_⟩
        intro Z _ j hemb hess
        exact h.2 Z j ((ess_iff j).mpr ⟨(iso_iff j).mpr hemb, hess⟩)
      · intro h
        refine ⟨ess_eq.mpr h.1, ?_⟩
        intro Z _ j hj
        exact h.2 Z j ((iso_iff j).mp hj.1) ((ess_iff j).mp hj).2
    have minimal_eq : (Audit.A2824.IsInjectiveMetric Y ∧
        ∀ S : Set Y, Set.range i ⊆ S → Audit.A2824.IsInjectiveMetric S → S = Set.univ) ↔
        Audit.A2824s9.IsMinimalInjective i := by
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        intro s hs hne hinj
        exact hne (h.2 s hs hinj)
      · intro h
        refine ⟨h.1, ?_⟩
        intro s hs hinj
        by_contra hne
        exact h.2 s hs hne hinj
    have smallest_eq : (Audit.A2824.IsInjectiveMetric Y ∧
        ∀ (Z : Type) [MetricSpace Z] (j : X → Z), Audit.A2824.IsInjectiveMetric Z →
          Isometry j → ∃ h : Y → Z, Isometry h ∧ h ∘ i = j) ↔
        Audit.A2824s9.IsSmallestInjective i := by
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        intro Z _ j hemb hinj
        obtain ⟨k, hkiso, hk⟩ := h.2 Z j hinj ((iso_iff j).mpr hemb)
        refine ⟨k, (iso_iff k).mp hkiso, ?_⟩
        intro x
        exact congrFun hk x
      · intro h
        refine ⟨h.1, ?_⟩
        intro Z _ j hinj hiso
        obtain ⟨k, hkemb, hk⟩ := h.2 Z j ((iso_iff j).mp hiso) hinj
        refine ⟨k, (iso_iff k).mpr hkemb, ?_⟩
        funext x
        exact hk x
    exact ⟨hull_eq.symm.trans (a1.trans max_eq),
      max_eq.symm.trans (a2.trans minimal_eq),
      minimal_eq.symm.trans (a3.trans smallest_eq)⟩
  · intro h1 X Y _ _ i hiIso
    have hiEmb : Audit.A2824s9.IsEmbeddingMap i := (iso_iff i).mp hiIso
    obtain ⟨b1, b2, b3⟩ := h1 X Y i hiEmb
    have ess_eq : Audit.A2824.IsEssentialEmbedding i ↔ Audit.A2824s9.IsEssential i := by
      rw [ess_iff i]
      exact ⟨fun h => h.2, fun h => ⟨hiIso, h⟩⟩
    have hull_eq : Audit.A2824.IsInjectiveHull i ↔ Audit.A2824s9.IsInjectiveHull i := by
      unfold Audit.A2824.IsInjectiveHull Audit.A2824s9.IsInjectiveHull
      exact and_congr ess_eq Iff.rfl
    have max_eq : (Audit.A2824.IsEssentialEmbedding i ∧
        ∀ (Z : Type) [MetricSpace Z] (j : Y → Z),
          Audit.A2824.IsEssentialEmbedding j → Function.Surjective j) ↔
        Audit.A2824s9.IsMaximalEssential i := by
      constructor
      · intro h
        refine ⟨ess_eq.mp h.1, ?_⟩
        intro Z _ j hemb hess
        exact h.2 Z j ((ess_iff j).mpr ⟨(iso_iff j).mpr hemb, hess⟩)
      · intro h
        refine ⟨ess_eq.mpr h.1, ?_⟩
        intro Z _ j hj
        exact h.2 Z j ((iso_iff j).mp hj.1) ((ess_iff j).mp hj).2
    have minimal_eq : (Audit.A2824.IsInjectiveMetric Y ∧
        ∀ S : Set Y, Set.range i ⊆ S → Audit.A2824.IsInjectiveMetric S → S = Set.univ) ↔
        Audit.A2824s9.IsMinimalInjective i := by
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        intro s hs hne hinj
        exact hne (h.2 s hs hinj)
      · intro h
        refine ⟨h.1, ?_⟩
        intro s hs hinj
        by_contra hne
        exact h.2 s hs hne hinj
    have smallest_eq : (Audit.A2824.IsInjectiveMetric Y ∧
        ∀ (Z : Type) [MetricSpace Z] (j : X → Z), Audit.A2824.IsInjectiveMetric Z →
          Isometry j → ∃ h : Y → Z, Isometry h ∧ h ∘ i = j) ↔
        Audit.A2824s9.IsSmallestInjective i := by
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        intro Z _ j hemb hinj
        obtain ⟨k, hkiso, hk⟩ := h.2 Z j hinj ((iso_iff j).mpr hemb)
        refine ⟨k, (iso_iff k).mp hkiso, ?_⟩
        intro x
        exact congrFun hk x
      · intro h
        refine ⟨h.1, ?_⟩
        intro Z _ j hinj hiso
        obtain ⟨k, hkemb, hk⟩ := h.2 Z j ((iso_iff j).mp hiso) hinj
        refine ⟨k, (iso_iff k).mpr hkemb, ?_⟩
        funext x
        exact hk x
    exact ⟨hull_eq.trans (b1.trans max_eq.symm),
      max_eq.trans (b2.trans minimal_eq.symm),
      minimal_eq.trans (b3.trans smallest_eq.symm)⟩

end Sub.S2824s9
