import Mathlib
import Audit.A2573
import Audit.A2573s19

set_option autoImplicit false

namespace Sub.S2573s19

open Audit.A2573s19

theorem aux_bool_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b
  · rfl
  · exact (h rfl).elim

theorem aux_litEval_neg {α : Type} (τ : α → Bool) (l : Lit α) :
    litEval τ (negLit l) = !litEval τ l := by
  obtain ⟨a, b⟩ := l
  cases b <;> simp [litEval, negLit]

theorem aux_litEval_update_self {α : Type} [DecidableEq α] (τ : α → Bool) (x : Lit α) :
    litEval (Function.update τ x.1 x.2) x = true := by
  obtain ⟨a, b⟩ := x
  cases b <;> simp [litEval]

theorem aux_litEval_update_of_ne {α : Type} [DecidableEq α] {τ : α → Bool} {l x : Lit α}
    (h : litEval τ l = true) (hne : l ≠ negLit x) :
    litEval (Function.update τ x.1 x.2) l = true := by
  obtain ⟨i, b⟩ := l
  obtain ⟨j, c⟩ := x
  by_cases hij : i = j
  · subst hij
    cases b <;> cases c <;> simp_all [litEval, negLit]
  · have hupd : Function.update τ j c i = τ i := by simp [Function.update, hij]
    simpa [litEval, hupd] using h

theorem aux_satStep {α : Type} [DecidableEq α] {F G : Set (ClauseOf α)}
    (hstep : UpStep F G) (hsat : Satisfiable F) : Satisfiable G := by
  obtain ⟨l, hunit, rfl⟩ := hstep
  obtain ⟨τ, hτ⟩ := hsat
  refine ⟨τ, ?_⟩
  intro D hD
  obtain ⟨E, hE, hlE, rfl⟩ := hD
  obtain ⟨m, hmE, hmt⟩ := hτ E hE
  have hlt : litEval τ l = true := by
    obtain ⟨m2, hm2, hmt2⟩ := hτ _ hunit
    have hm2eq : m2 = l := by simpa using hm2
    rw [hm2eq] at hmt2
    exact hmt2
  have hmne : m ≠ negLit l := by
    intro he
    rw [he] at hmt
    rw [aux_litEval_neg, hlt] at hmt
    simp at hmt
  refine ⟨m, ?_, hmt⟩
  exact Finset.mem_sdiff.mpr ⟨hmE, by simpa using hmne⟩

theorem aux_satReach {α : Type} [DecidableEq α] {F G : Set (ClauseOf α)}
    (h : Relation.ReflTransGen (fun F G : Set (ClauseOf α) => UpStep F G) F G)
    (hsat : Satisfiable F) : Satisfiable G := by
  induction h with
  | refl => exact hsat
  | tail _ hstep ih => exact aux_satStep hstep ih

theorem aux_monoReach {α : Type} [DecidableEq α] {F G F' : Set (ClauseOf α)}
    (hsub : F ⊆ F')
    (h : Relation.ReflTransGen (fun F G : Set (ClauseOf α) => UpStep F G) F G) :
    ∃ G', Relation.ReflTransGen (fun F G : Set (ClauseOf α) => UpStep F G) F' G' ∧ G ⊆ G' := by
  induction h with
  | refl => exact ⟨F', Relation.ReflTransGen.refl, hsub⟩
  | tail _ hstep ih =>
    obtain ⟨G', hreach', hsub'⟩ := ih
    obtain ⟨l, hunit, rfl⟩ := hstep
    refine ⟨{D | ∃ E ∈ G', l ∉ E ∧ D = E \ {negLit l}},
      Relation.ReflTransGen.tail hreach' ⟨l, hsub' hunit, rfl⟩, ?_⟩
    intro D hD
    obtain ⟨E, hE, hlE, rfl⟩ := hD
    exact ⟨E, hsub' hE, hlE, rfl⟩

theorem aux_upConflictMono {α : Type} [DecidableEq α] {F F' : Set (ClauseOf α)}
    (hsub : F ⊆ F') (h : UpConflict F) : UpConflict F' := by
  obtain ⟨G, hreach, hconf⟩ := h
  obtain ⟨G', hreach', hsub'⟩ := aux_monoReach hsub hreach
  refine ⟨G', hreach', ?_⟩
  rcases hconf with hconf | hconf
  · exact Or.inl (hsub' hconf)
  · obtain ⟨l, h1, h2⟩ := hconf
    exact Or.inr ⟨l, hsub' h1, hsub' h2⟩

theorem aux_upConflictNotSat {α : Type} [DecidableEq α] {F : Set (ClauseOf α)}
    (h : UpConflict F) : ¬ Satisfiable F := by
  obtain ⟨G, hreach, hconf⟩ := h
  intro hsat
  have hsatG := aux_satReach hreach hsat
  obtain ⟨τ, hτ⟩ := hsatG
  rcases hconf with hempty | hconf
  · obtain ⟨l, hl, _⟩ := hτ _ hempty
    simp at hl
  · obtain ⟨l, h1, h2⟩ := hconf
    obtain ⟨m, hm, hmt⟩ := hτ _ h1
    obtain ⟨m2, hm2, hmt2⟩ := hτ _ h2
    have e1 : m = l := by simpa using hm
    have e2 : m2 = negLit l := by simpa using hm2
    rw [e1] at hmt
    rw [e2, aux_litEval_neg, hmt] at hmt2
    simp at hmt2

theorem aux_rat_sound {α : Type} [DecidableEq α] {F : Set (ClauseOf α)} {C : ClauseOf α}
    {x : Lit α} (hR : HasRAT F C x) : Satisfiable F → Satisfiable (insert C F) := by
  obtain ⟨hxC, hres⟩ := hR
  rintro ⟨τ, hτ⟩
  by_cases hC : SatisfiesClause τ C
  · refine ⟨τ, ?_⟩
    intro D hD
    rcases Set.mem_insert_iff.mp hD with rfl | hDF
    · exact hC
    · exact hτ D hDF
  · refine ⟨Function.update τ x.1 x.2, ?_⟩
    intro D hD
    rcases Set.mem_insert_iff.mp hD with rfl | hDF
    · exact ⟨x, hxC, aux_litEval_update_self τ x⟩
    · by_cases hneg : negLit x ∈ D
      · have hconf := hres D hDF hneg
        have hsatR : SatisfiesClause τ (C ∪ (D \ {negLit x})) := by
          by_contra hcon
          apply aux_upConflictNotSat hconf
          refine ⟨τ, ?_⟩
          intro E hE
          have hcases : E ∈ F ∨ E ∈ NegClauseUnits (C ∪ (D \ {negLit x})) := by
            simpa using hE
          rcases hcases with hEF | hEN
          · exact hτ E hEF
          · obtain ⟨l, hlR, rfl⟩ := hEN
            have hltne : litEval τ l ≠ true := fun hh => hcon ⟨l, hlR, hh⟩
            have hlf : litEval τ l = false := aux_bool_false_of_ne_true hltne
            refine ⟨negLit l, Finset.mem_singleton_self _, ?_⟩
            simp [aux_litEval_neg, hlf]
        obtain ⟨m, hm, hmt⟩ := hsatR
        rcases Finset.mem_union.mp hm with hmC | hmD
        · exact (hC ⟨m, hmC, hmt⟩).elim
        · obtain ⟨hmD', hmnot⟩ := Finset.mem_sdiff.mp hmD
          have hmne : m ≠ negLit x := by
            intro he
            apply hmnot
            rw [he]
            exact Finset.mem_singleton_self _
          exact ⟨m, hmD', aux_litEval_update_of_ne hmt hmne⟩
      · obtain ⟨m, hmD, hmt⟩ := hτ D hDF
        have hmne : m ≠ negLit x := fun he => hneg (he ▸ hmD)
        exact ⟨m, hmD, aux_litEval_update_of_ne hmt hmne⟩

theorem solution : Audit.A2573.claim_19 ↔ Audit.A2573s19.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2573s19.claim_1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α inst F C x hxC
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨hxC, h⟩
    · intro α inst F C x hxC hR
      by_cases hsatF : Satisfiable F
      · exact Or.inr ⟨hsatF, aux_rat_sound hR hsatF⟩
      · exact Or.inl hsatF
    · intro α inst F C x hne hasym hxC
      refine ⟨hxC, ?_⟩
      intro D hDF hneg
      refine aux_upConflictMono ?_ hasym
      intro E hE
      have hcases : E ∈ F ∨ E ∈ NegClauseUnits C := by simpa using hE
      rcases hcases with hEF | hEN
      · exact Or.inl hEF
      · obtain ⟨l, hlC, rfl⟩ := hEN
        exact Or.inr ⟨l, Finset.mem_union_left _ hlC, rfl⟩
    · intro α inst F v a b hfresh ha hb
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [ExtClause1]
      · intro D hDF hneg
        have hne := hfresh D hDF _ hneg
        simp [negLit] at hne
      · simp [ExtClause2]
      · intro D hDF hneg
        have hne := hfresh D hDF _ hneg
        simp [negLit] at hne
      · simp [ExtClause3]
      · intro D hDF hneg
        have hne := hfresh D hDF _ hneg
        simp [negLit] at hne
  · intro _
    exact Audit.A2573.prove_claim_19

end Sub.S2573s19
