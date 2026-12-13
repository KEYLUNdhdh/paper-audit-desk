import Mathlib
import Audit.A2541
import Audit.A2541s20

set_option autoImplicit false

namespace Sub.S2541s20

open Audit.A2541s20

lemma auxNotBoth {α : Type} (τ : α → Option Bool) (l : BoolLit α)
    (h1 : litValue τ l = some true) :
    litValue τ (complLit l) ≠ some true := by
  intro h2
  rcases l with ⟨a, b⟩
  cases b <;> cases hτ : τ a <;> simp_all [litValue, complLit, hτ]

lemma auxLitExtend {α : Type} (τ : α → Option Bool) (l : BoolLit α)
    (h : litValue τ l = some true) :
    litValue (fun a => some ((τ a).getD true)) l = some true := by
  rcases l with ⟨a, b⟩
  cases b <;> cases hτ : τ a <;> simp_all [litValue, hτ]

lemma auxExtend {α : Type} (τ : α → Option Bool) (F : BoolFormula α)
    (h : SatisfiesFormula τ F) :
    SatisfiesFormula (fun a => some ((τ a).getD true)) F := by
  intro C hC
  obtain ⟨l, hl, hv⟩ := h C hC
  exact ⟨l, hl, auxLitExtend τ l hv⟩

lemma auxLitTotal {α : Type} (f : α → Bool) (l : BoolLit α) :
    litValue (fun a => some (f a)) l = some true ↔ f l.1 = l.2 := by
  rcases l with ⟨a, b⟩
  cases b <;> cases hf : f a <;> simp [litValue, hf]

lemma auxComplVal {α : Type} {f : α → Bool} {l : BoolLit α}
    (h : f l.1 ≠ l.2) :
    litValue (fun a => some (f a)) (complLit l) = some true := by
  rcases l with ⟨a, b⟩
  cases hf : f a <;> cases b <;> simp_all [litValue, complLit, hf]

lemma auxEqP {α : Type} {m p : BoolLit α} (h1 : m.1 = p.1)
    (hne : m ≠ complLit p) : m = p := by
  rcases m with ⟨a, b⟩
  rcases p with ⟨c, d⟩
  change a = c at h1
  subst h1
  cases b <;> cases d <;> simp [complLit] at hne ⊢

lemma auxUpSound {α : Type} [DecidableEq α] {F : BoolFormula α}
    (h : UpDerivesEmpty F) : ¬ SatisfiableF F := by
  induction h with
  | empty_mem hmem =>
      rintro ⟨τ, hτ⟩
      obtain ⟨l, hl, hv0⟩ := hτ ∅ hmem
      simp at hl
  | step hmem _ ih =>
      rintro ⟨τ, hτ⟩
      apply ih
      refine ⟨τ, ?_⟩
      intro D hD
      unfold propagateFormula at hD
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨hCF, hlC⟩ := Finset.mem_filter.mp hC
      obtain ⟨m, hmC, hmval⟩ := hτ C hCF
      obtain ⟨u, hu, huval⟩ := hτ _ hmem
      rw [Finset.mem_singleton] at hu
      subst hu
      refine ⟨m, Finset.mem_erase.mpr ⟨?_, hmC⟩, hmval⟩
      intro e
      rw [e] at hmval
      exact auxNotBoth τ _ huval hmval

lemma auxRatSound {α : Type} [DecidableEq α] {F : BoolFormula α} {C : BoolClause α}
    {p : BoolLit α} (hp : p ∈ C) (hR : HasRAT F C p)
    (hsat : SatisfiableF F) : SatisfiableF (insert C F) := by
  obtain ⟨τ, hτ⟩ := hsat
  have hfSat := auxExtend τ F hτ
  by_cases hC : SatisfiesClause (fun a => some ((τ a).getD true)) C
  · refine ⟨fun a => some ((τ a).getD true), ?_⟩
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hDF
    · exact hC
    · exact hfSat D hDF
  · refine ⟨fun a => some (if a = p.1 then p.2 else (τ a).getD true), ?_⟩
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hDF
    · refine ⟨p, hp, ?_⟩
      apply (auxLitTotal (fun a => if a = p.1 then p.2 else (τ a).getD true) p).mpr
      simp
    · by_cases hex : ∃ m ∈ D, m ≠ complLit p ∧
          litValue (fun a => some ((τ a).getD true)) m = some true
      · obtain ⟨m, hmD, hmne, hmval⟩ := hex
        refine ⟨m, hmD, ?_⟩
        have hmval2 : (τ m.1).getD true = m.2 :=
          (auxLitTotal (fun a => (τ a).getD true) m).mp hmval
        apply (auxLitTotal (fun a => if a = p.1 then p.2 else (τ a).getD true) m).mpr
        show (if m.1 = p.1 then p.2 else (τ m.1).getD true) = m.2
        by_cases h1 : m.1 = p.1
        · have hmp : m = p := auxEqP h1 hmne
          subst hmp
          simp
        · simp [h1, hmval2]
      · exfalso
        have hcompl : complLit p ∈ D := by
          by_contra hnot
          apply hex
          obtain ⟨m, hmD, hmval⟩ := hfSat D hDF
          refine ⟨m, hmD, ?_, hmval⟩
          intro e
          apply hnot
          rw [← e]
          exact hmD
        have hUp := hR D hDF hcompl
        have hUnsat := auxUpSound hUp
        apply hUnsat
        refine ⟨fun a => some ((τ a).getD true), ?_⟩
        intro E hE
        rcases Finset.mem_union.mp hE with hEF | hEN
        · exact hfSat E hEF
        · unfold negUnits at hEN
          obtain ⟨l, hlR, rfl⟩ := Finset.mem_image.mp hEN
          refine ⟨complLit l, by simp, ?_⟩
          apply auxComplVal
          intro heq
          have hlit : litValue (fun a => some ((τ a).getD true)) l = some true :=
            (auxLitTotal (fun a => (τ a).getD true) l).mpr heq
          rcases Finset.mem_union.mp hlR with hlC | hlD
          · exact hC ⟨l, hlC, hlit⟩
          · obtain ⟨hlne, hlD⟩ := Finset.mem_erase.mp hlD
            exact hex ⟨l, hlD, hlne, hlit⟩

lemma auxSubsetPres {α : Type} {F G : BoolFormula α} (h : G ⊆ F) :
    SatPreservingTransition F G := by
  by_cases hsat : SatisfiableF F
  · unfold SatPreservingTransition
    apply Or.inr
    refine ⟨hsat, ?_⟩
    obtain ⟨τ, hτ⟩ := hsat
    exact ⟨τ, fun D hD => hτ D (h hD)⟩
  · unfold SatPreservingTransition
    apply Or.inl
    exact hsat

lemma auxStepPres {α : Type} [DecidableEq α] {F G : BoolFormula α}
    (h : DRATStep F G) : SatPreservingTransition F G := by
  cases h with
  | deleteStep hsub => exact auxSubsetPres hsub
  | addRatStep hp hR =>
      by_cases hsat : SatisfiableF F
      · unfold SatPreservingTransition
        apply Or.inr
        exact ⟨hsat, auxRatSound hp hR hsat⟩
      · unfold SatPreservingTransition
        apply Or.inl
        exact hsat
  | addEmptyStep hup =>
      unfold SatPreservingTransition
      apply Or.inl
      exact auxUpSound hup

lemma auxReachChain {α : Type} [DecidableEq α] {F G : BoolFormula α}
    (h : DRATReachable F G) : SatChain F G := by
  induction h with
  | refl => exact SatChain.refl
  | step hs _ ih => exact SatChain.step (auxStepPres hs) ih

lemma auxChainSat {α : Type} {F G : BoolFormula α} (h : SatChain F G) :
    SatisfiableF F → SatisfiableF G := by
  induction h with
  | refl =>
      intro hsat
      exact hsat
  | step hs _ ih =>
      intro hsat
      apply ih
      unfold SatPreservingTransition at hs
      rcases hs with hunsat | ⟨h1, hsatG⟩
      · exact (hunsat hsat).elim
      · exact hsatG

lemma auxClaim1 : Audit.A2541s20.claim_1 := by
  intro α _ F G hRef
  obtain ⟨hReach, hEmpty⟩ := hRef
  have hChain : SatChain F G := auxReachChain hReach
  have hUnsat : UnsatisfiableF F := by
    intro hsatF
    have hsatG := auxChainSat hChain hsatF
    obtain ⟨τ, hτ⟩ := hsatG
    obtain ⟨l, hl, hv0⟩ := hτ ∅ hEmpty
    simp at hl
  refine ⟨⟨hChain, hEmpty⟩, hUnsat, ?_, ?_⟩
  · intro F' G' hsub
    exact auxSubsetPres hsub
  · intro F' G' hs
    exact auxStepPres hs

theorem solution : Audit.A2541.claim_20 ↔ Audit.A2541s20.claim_1 := by
  constructor
  · intro _
    exact auxClaim1
  · intro _
    exact Audit.A2541.prove_claim_20

end Sub.S2541s20
