import Mathlib
import Audit.A2565
import Audit.A2565s19

set_option autoImplicit false

namespace Sub.S2565s19

open Audit.A2565s19

def myTruthVal (l : Lit) : Bool :=
  match l with
  | .pos _ => true
  | .neg _ => false

def mySetLitTrue (t : PAssign) (x : Lit) : PAssign :=
  fun v => if v = varOf x then some (myTruthVal x) else t v

def myTotAssign (t : PAssign) : PAssign :=
  fun v => match t v with
  | some b => some b
  | none => some false

lemma my_negLit_negLit (l : Lit) : negLit (negLit l) = l := by
  cases l <;> rfl

lemma my_varOf_negLit (l : Lit) : varOf (negLit l) = varOf l := by
  cases l <;> rfl

lemma my_varOf_pos (v : Nat) : varOf (Lit.pos v) = v := rfl

lemma my_varOf_eq_cases {l x : Lit} (h : varOf l = varOf x) :
    l = x ∨ l = negLit x := by
  cases l with
  | pos v =>
    cases x with
    | pos w =>
      have hv : v = w := h
      subst hv
      exact Or.inl rfl
    | neg w =>
      have hv : v = w := h
      subst hv
      exact Or.inr rfl
  | neg v =>
    cases x with
    | pos w =>
      have hv : v = w := h
      subst hv
      exact Or.inr rfl
    | neg w =>
      have hv : v = w := h
      subst hv
      exact Or.inl rfl

lemma my_litTrue_not_both {t : PAssign} {l : Lit} (h1 : litTrue t l)
    (h2 : litTrue t (negLit l)) : False := by
  cases l with
  | pos v =>
    have e1 : t v = some true := h1
    have e2 : t v = some false := h2
    rw [e1] at e2
    simp at e2
  | neg v =>
    have e1 : t v = some false := h1
    have e2 : t v = some true := h2
    rw [e1] at e2
    simp at e2

lemma my_litTrue_or_neg_of_total {t : PAssign}
    (htot : ∀ v, ∃ b, t v = some b) (l : Lit) :
    litTrue t l ∨ litTrue t (negLit l) := by
  cases l with
  | pos v =>
    obtain ⟨b, hb⟩ := htot v
    cases b with
    | false => exact Or.inr hb
    | true => exact Or.inl hb
  | neg v =>
    obtain ⟨b, hb⟩ := htot v
    cases b with
    | false => exact Or.inl hb
    | true => exact Or.inr hb

lemma my_forces_mono {F G : Formula} (hFG : ∀ C, C ∈ F → C ∈ G)
    {l : Lit} (h : Forces F l) : Forces G l := by
  induction h with
  | @unit l hmem => exact Forces.unit (hFG _ hmem)
  | @step D l hD hl hall ih => exact Forces.step (hFG _ hD) hl ih

lemma my_up_mono {F G : Formula} (hFG : ∀ C, C ∈ F → C ∈ G)
    (h : UpConflicts F) : UpConflicts G := by
  rcases h with ⟨D, hD, hall⟩ | ⟨l, h1, h2⟩
  · exact Or.inl ⟨D, hFG D hD, fun m hm => my_forces_mono hFG (hall m hm)⟩
  · exact Or.inr ⟨l, my_forces_mono hFG h1, my_forces_mono hFG h2⟩

lemma my_forces_sound {F : Formula} {t : PAssign} (ht : formulaSat t F)
    {l : Lit} (h : Forces F l) : litTrue t l := by
  induction h with
  | @unit l hmem =>
    obtain ⟨m, hm, htrue⟩ := ht _ hmem
    have hml : m = l := Finset.mem_singleton.mp hm
    subst hml
    exact htrue
  | @step D l hD hl hall ih =>
    obtain ⟨m, hm, htrue⟩ := ht _ hD
    by_cases hml : m = l
    · subst hml
      exact htrue
    · exact (my_litTrue_not_both htrue (ih m hm hml)).elim

lemma my_up_sound {F : Formula} {t : PAssign} (ht : formulaSat t F)
    (h : UpConflicts F) : False := by
  rcases h with ⟨D, hD, hall⟩ | ⟨l, h1, h2⟩
  · obtain ⟨m, hm, htrue⟩ := ht D hD
    exact my_litTrue_not_both htrue (my_forces_sound ht (hall m hm))
  · exact my_litTrue_not_both (my_forces_sound ht h1) (my_forces_sound ht h2)

lemma my_up_entails {F : Formula} {R : Clause} {t : PAssign}
    (h : UpConflicts (F ∪ negUnits R)) (htF : formulaSat t F)
    (htot : ∀ v, ∃ b, t v = some b) : ∃ l ∈ R, litTrue t l := by
  by_cases hex : ∃ l ∈ R, litTrue t l
  · exact hex
  · exfalso
    have hnot : ∀ l ∈ R, ¬ litTrue t l := by
      intro l hl htrue
      exact hex ⟨l, hl, htrue⟩
    have htall : formulaSat t (F ∪ negUnits R) := by
      intro C hC
      rcases Finset.mem_union.mp hC with hCF | hCneg
      · exact htF C hCF
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hCneg
        refine ⟨negLit l, Finset.mem_singleton_self (negLit l), ?_⟩
        rcases my_litTrue_or_neg_of_total htot l with htrue | hnegtrue
        · exact (hnot l hl htrue).elim
        · exact hnegtrue
    exact my_up_sound htall h

lemma my_litTrue_totAssign {t : PAssign} {l : Lit} (h : litTrue t l) :
    litTrue (myTotAssign t) l := by
  cases l with
  | pos v =>
    have e : t v = some true := h
    show myTotAssign t v = some true
    simp [myTotAssign, e]
  | neg v =>
    have e : t v = some false := h
    show myTotAssign t v = some false
    simp [myTotAssign, e]

lemma my_formulaSat_totAssign {F : Formula} {t : PAssign}
    (h : formulaSat t F) : formulaSat (myTotAssign t) F := by
  intro C hC
  obtain ⟨l, hl, htrue⟩ := h C hC
  exact ⟨l, hl, my_litTrue_totAssign htrue⟩

lemma my_litTrue_setLitTrue_self (t : PAssign) (x : Lit) :
    litTrue (mySetLitTrue t x) x := by
  cases x with
  | pos v => simp [litTrue, mySetLitTrue, varOf, myTruthVal]
  | neg v => simp [litTrue, mySetLitTrue, varOf, myTruthVal]

lemma my_litTrue_setLitTrue_of_var_ne {t : PAssign} {x l : Lit}
    (h : varOf l ≠ varOf x) (hl : litTrue t l) :
    litTrue (mySetLitTrue t x) l := by
  cases l with
  | pos v =>
    have hne : v ≠ varOf x := h
    show mySetLitTrue t x v = some true
    unfold mySetLitTrue
    rw [if_neg hne]
    exact hl
  | neg v =>
    have hne : v ≠ varOf x := h
    show mySetLitTrue t x v = some false
    unfold mySetLitTrue
    rw [if_neg hne]
    exact hl

lemma my_sat_insert_of_hasRAT_total {F : Formula} {C : Clause} {x : Lit}
    (h : HasRAT F C x) {t : PAssign}
    (htot : ∀ v, ∃ b, t v = some b) (htF : formulaSat t F)
    (htC : ¬ clauseSat t C) :
    ∃ t', formulaSat t' (insert C F) := by
  obtain ⟨hxC, hres⟩ := h
  refine ⟨mySetLitTrue t x, ?_⟩
  have hx_true : litTrue (mySetLitTrue t x) x := my_litTrue_setLitTrue_self t x
  intro D hD
  rcases Finset.mem_insert.mp hD with rfl | hDF
  · exact ⟨x, hxC, hx_true⟩
  · by_cases hnegx : negLit x ∈ D
    · obtain ⟨l, hlR, hltrue⟩ := my_up_entails (hres D hDF hnegx) htF htot
      rcases Finset.mem_union.mp hlR with hlC | hlErase
      · exact (htC ⟨l, hlC, hltrue⟩).elim
      · obtain ⟨hlneNeg, hlD⟩ := Finset.mem_erase.mp hlErase
        have hvarne : varOf l ≠ varOf x := by
          intro hv
          rcases my_varOf_eq_cases hv with heq | heq
          · exact htC ⟨x, hxC, heq ▸ hltrue⟩
          · exact hlneNeg heq
        exact ⟨l, hlD, my_litTrue_setLitTrue_of_var_ne hvarne hltrue⟩
    · obtain ⟨l, hlD, hltrue⟩ := htF D hDF
      have hvarne : varOf l ≠ varOf x := by
        intro hv
        rcases my_varOf_eq_cases hv with heq | heq
        · exact htC ⟨x, hxC, heq ▸ hltrue⟩
        · exact hnegx (heq ▸ hlD)
      exact ⟨l, hlD, my_litTrue_setLitTrue_of_var_ne hvarne hltrue⟩

lemma my_satPreserving_of_hasRAT {F : Formula} {C : Clause} {x : Lit}
    (h : HasRAT F C x) : SatPreserving F (insert C F) := by
  by_cases hsat : Satisfiable F
  · refine Or.inr ⟨hsat, ?_⟩
    obtain ⟨t0, ht0⟩ := hsat
    have htF : formulaSat (myTotAssign t0) F := my_formulaSat_totAssign ht0
    have htot : ∀ v, ∃ b, myTotAssign t0 v = some b := by
      intro v
      cases htv : t0 v with
      | some b => exact ⟨b, by simp [myTotAssign, htv]⟩
      | none => exact ⟨false, by simp [myTotAssign, htv]⟩
    by_cases hC : clauseSat (myTotAssign t0) C
    · refine ⟨myTotAssign t0, ?_⟩
      intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hDF
      · exact hC
      · exact htF D hDF
    · obtain ⟨t', ht'⟩ := my_sat_insert_of_hasRAT_total h htot htF hC
      exact ⟨t', ht'⟩
  · exact Or.inl hsat

lemma my_hasRAT_of_asym {F : Formula} {C : Clause} (h : AsymTaut F C)
    {x : Lit} (hx : x ∈ C) : HasRAT F C x := by
  refine ⟨hx, ?_⟩
  intro D hD _
  refine my_up_mono ?_ h
  intro E hE
  rcases Finset.mem_union.mp hE with hEF | hEneg
  · exact Finset.mem_union_left _ hEF
  · refine Finset.mem_union_right _ ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hEneg
    exact Finset.mem_image.mpr ⟨l, Finset.mem_union_left _ hl, rfl⟩

lemma my_up_of_opposite {G : Formula} {R : Clause} {l : Lit}
    (h1 : l ∈ R) (h2 : negLit l ∈ R) : UpConflicts (G ∪ negUnits R) := by
  refine Or.inr ⟨l, ?_, ?_⟩
  · refine Forces.unit (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨negLit l, h2, by rw [my_negLit_negLit]⟩
  · refine Forces.unit (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨l, h1, rfl⟩

lemma my_mem_ext1_pos (v : Nat) (a b : Lit) :
    Lit.pos v ∈ extClause1 v a b :=
  Finset.mem_insert_self _ _

lemma my_mem_ext1_neg_a (v : Nat) (a b : Lit) :
    negLit a ∈ extClause1 v a b :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma my_mem_ext1_neg_b (v : Nat) (a b : Lit) :
    negLit b ∈ extClause1 v a b :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

lemma my_mem_ext2_neg (v : Nat) (a : Lit) :
    Lit.neg v ∈ extClause2 v a :=
  Finset.mem_insert_self _ _

lemma my_mem_ext2_a (v : Nat) (a : Lit) :
    a ∈ extClause2 v a :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma my_mem_ext3_neg (v : Nat) (b : Lit) :
    Lit.neg v ∈ extClause3 v b :=
  Finset.mem_insert_self _ _

lemma my_mem_ext3_b (v : Nat) (b : Lit) :
    b ∈ extClause3 v b :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma my_hasRAT_ext {F : Formula} {a b : Lit} {v : Nat}
    (ha : occursLit F a) (hb : occursLit F b)
    (hno : ¬ varOccurs F v) :
    HasRAT F (extClause1 v a b) (Lit.pos v) ∧
    HasRAT (insert (extClause1 v a b) F) (extClause2 v a) (Lit.neg v) ∧
    HasRAT (insert (extClause2 v a) (insert (extClause1 v a b) F))
      (extClause3 v b) (Lit.neg v) := by
  have hvarne_of_mem : ∀ {C : Clause} {l : Lit},
      C ∈ F → l ∈ C → varOf l ≠ v := by
    intro C l hC hl hEq
    exact hno ⟨C, hC, l, hl, hEq⟩
  have ha_var : varOf a ≠ v := by
    obtain ⟨C, hC, hl⟩ := ha
    exact hvarne_of_mem hC hl
  have hb_var : varOf b ≠ v := by
    obtain ⟨C, hC, hl⟩ := hb
    exact hvarne_of_mem hC hl
  have ha_neg_ne : negLit a ≠ Lit.pos v := by
    intro hEq
    apply ha_var
    have h2 := congrArg varOf hEq
    rw [my_varOf_negLit, my_varOf_pos] at h2
    exact h2
  have hb_neg_ne : negLit b ≠ Lit.pos v := by
    intro hEq
    apply hb_var
    have h2 := congrArg varOf hEq
    rw [my_varOf_negLit, my_varOf_pos] at h2
    exact h2
  have ha_ne_pos : a ≠ Lit.pos v := by
    intro hEq
    apply ha_var
    exact congrArg varOf hEq
  have part1 : HasRAT F (extClause1 v a b) (Lit.pos v) := by
    refine ⟨my_mem_ext1_pos v a b, ?_⟩
    intro D hD hneg
    have hv : varOf (negLit (Lit.pos v)) = v := rfl
    exact (hvarne_of_mem hD hneg hv).elim
  have part2 : HasRAT (insert (extClause1 v a b) F) (extClause2 v a)
      (Lit.neg v) := by
    refine ⟨my_mem_ext2_neg v a, ?_⟩
    intro D hD hneg
    rcases Finset.mem_insert.mp hD with rfl | hDF
    · refine my_up_of_opposite (l := a) ?_ ?_
      · exact Finset.mem_union_left _ (my_mem_ext2_a v a)
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨ha_neg_ne, my_mem_ext1_neg_a v a b⟩)
    · have hv : varOf (negLit (Lit.neg v)) = v := rfl
      exact (hvarne_of_mem hDF hneg hv).elim
  have part3 : HasRAT
      (insert (extClause2 v a) (insert (extClause1 v a b) F))
      (extClause3 v b) (Lit.neg v) := by
    refine ⟨my_mem_ext3_neg v b, ?_⟩
    intro D hD hneg
    rcases Finset.mem_insert.mp hD with rfl | hD2
    · have h2 : Lit.pos v ∈ extClause2 v a := hneg
      have h3 : Lit.pos v ∈ ({Lit.neg v, a} : Clause) := h2
      rcases Finset.mem_insert.mp h3 with heq | hmem
      · cases heq
      · have heq2 : Lit.pos v = a := Finset.mem_singleton.mp hmem
        exact (ha_ne_pos heq2.symm).elim
    · rcases Finset.mem_insert.mp hD2 with rfl | hDF
      · refine my_up_of_opposite (l := b) ?_ ?_
        · exact Finset.mem_union_left _ (my_mem_ext3_b v b)
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hb_neg_ne, my_mem_ext1_neg_b v a b⟩)
      · have hv : varOf (negLit (Lit.neg v)) = v := rfl
        exact (hvarne_of_mem hDF hneg hv).elim
  exact ⟨part1, part2, part3⟩

theorem my_aux_claim_1 : claim_1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro F C x h
    exact my_satPreserving_of_hasRAT h
  · intro F C _hNonempty hAsym x hx
    exact my_hasRAT_of_asym hAsym hx
  · intro F a b v ha hb hno
    exact my_hasRAT_ext ha hb hno

theorem solution : Audit.A2565.claim_19 ↔ Audit.A2565s19.claim_1 :=
  ⟨fun _ => my_aux_claim_1, fun _ => Audit.A2565.prove_claim_19⟩

end Sub.S2565s19
