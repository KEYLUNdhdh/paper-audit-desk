import Mathlib
import Audit.A2573
import Audit.A2573s17

set_option autoImplicit false

namespace Sub.S2573s17

theorem existsSomeBool {o : Option Bool} (h : o ≠ none) : ∃ b, o = some b := by
  cases o with
  | none => exact (h rfl).elim
  | some b => exact ⟨b, rfl⟩

def auxUpd {V : Type} [DecidableEq V] (t : Audit.A2573s17.Assignment V) (y : V) (v : Bool) :
    Audit.A2573s17.Assignment V :=
  fun l => if l.1 = y then some (if l.2 then v else !v) else t l

theorem auxUpd_of_ne {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    {y : V} {v : Bool} {l : Audit.A2573s17.Literal V} (h : l.1 ≠ y) :
    auxUpd t y v l = t l := by
  simp [auxUpd, h]

theorem auxUpd_pos {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    {y : V} {v : Bool} :
    auxUpd t y v (Audit.A2573s17.posLit y) = some v := by
  simp [auxUpd, Audit.A2573s17.posLit]

theorem auxUpd_neg {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    {y : V} {v : Bool} :
    auxUpd t y v (Audit.A2573s17.negLit y) = some (!v) := by
  simp [auxUpd, Audit.A2573s17.negLit]

theorem auxIsAssign_upd {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    (ht : Audit.A2573s17.IsAssignment t) (y : V) (v : Bool) :
    Audit.A2573s17.IsAssignment (auxUpd t y v) := by
  obtain ⟨⟨S, hS⟩, hcomp⟩ := ht
  refine ⟨⟨insert (Audit.A2573s17.posLit y) (insert (Audit.A2573s17.negLit y) S), ?_⟩, ?_⟩
  · intro l hl
    rcases l with ⟨x, b⟩
    by_cases hx : x = y
    · subst hx
      cases b with
      | false => simp [Audit.A2573s17.negLit]
      | true => simp [Audit.A2573s17.posLit]
    · have htl : t (x, b) ≠ none := by
        simpa [auxUpd, hx] using hl
      have hmem := hS (x, b) htl
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hmem)))
  · intro x u
    by_cases hx : x = y
    · subst hx
      rw [auxUpd_pos, auxUpd_neg]
      cases v <;> cases u <;> simp
    · have hp : auxUpd t y v (Audit.A2573s17.posLit x) = t (Audit.A2573s17.posLit x) := by
        apply auxUpd_of_ne
        simp [Audit.A2573s17.posLit, hx]
      have hn : auxUpd t y v (Audit.A2573s17.negLit x) = t (Audit.A2573s17.negLit x) := by
        apply auxUpd_of_ne
        simp [Audit.A2573s17.negLit, hx]
      rw [hp, hn]
      exact hcomp x u

def auxComp {V : Type} [DecidableEq V] (t : Audit.A2573s17.Assignment V) (y : V) :
    Audit.A2573s17.Assignment V :=
  if t (Audit.A2573s17.posLit y) = none then auxUpd t y false else t

theorem auxIsAssign_comp {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    (ht : Audit.A2573s17.IsAssignment t) (y : V) :
    Audit.A2573s17.IsAssignment (auxComp t y) := by
  by_cases h : t (Audit.A2573s17.posLit y) = none
  · simpa [auxComp, h] using auxIsAssign_upd ht y false
  · simpa [auxComp, h] using ht

theorem auxComp_preserves_true {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    (ht : Audit.A2573s17.IsAssignment t) (y : V) {l : Audit.A2573s17.Literal V}
    (hl : t l = some true) : auxComp t y l = some true := by
  by_cases h : t (Audit.A2573s17.posLit y) = none
  · have hne : l.1 ≠ y := by
      intro he
      rcases l with ⟨x, b⟩
      simp at he
      cases b with
      | false =>
        have hneg : t (Audit.A2573s17.negLit y) = some true := by
          rw [← he]
          simpa [Audit.A2573s17.negLit] using hl
        have hpos : t (Audit.A2573s17.posLit y) = some false :=
          (ht.2 y false).mpr (by simpa using hneg)
        rw [hpos] at h
        simp at h
      | true =>
        have hpos : t (Audit.A2573s17.posLit y) = some true := by
          rw [← he]
          simpa [Audit.A2573s17.posLit] using hl
        rw [hpos] at h
        simp at h
    have e : auxComp t y l = t l := by simp [auxComp, h, auxUpd, hne]
    rw [e, hl]
  · simpa [auxComp, h] using hl

theorem auxComp_preserves_ne_none {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    (ht : Audit.A2573s17.IsAssignment t) (y : V) {l : Audit.A2573s17.Literal V}
    (hl : t l ≠ none) : auxComp t y l ≠ none := by
  by_cases h : t (Audit.A2573s17.posLit y) = none
  · by_cases hy : l.1 = y
    · simp [auxComp, h, auxUpd, hy]
    · simpa [auxComp, h, auxUpd, hy] using hl
  · simpa [auxComp, h] using hl

theorem auxComp_pos_ne_none {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    (ht : Audit.A2573s17.IsAssignment t) (y : V) :
    auxComp t y (Audit.A2573s17.posLit y) ≠ none := by
  by_cases h : t (Audit.A2573s17.posLit y) = none
  · have e : auxComp t y (Audit.A2573s17.posLit y) = some false := by
      simp [auxComp, h, auxUpd_pos]
    rw [e]
    simp
  · simpa [auxComp, h] using h

theorem auxLit_ne_none {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    (ht : Audit.A2573s17.IsAssignment t) {y : V}
    (h : t (Audit.A2573s17.posLit y) ≠ none) {l : Audit.A2573s17.Literal V}
    (hl : l.1 = y) : t l ≠ none := by
  obtain ⟨w, hw⟩ := existsSomeBool h
  rcases l with ⟨x, b⟩
  simp at hl
  cases b with
  | false =>
    have hneg : t (Audit.A2573s17.negLit y) = some (!w) := (ht.2 y w).mp hw
    have e : t (x, false) = some (!w) := by
      rw [hl]
      simpa [Audit.A2573s17.negLit] using hneg
    rw [e]
    simp
  | true =>
    have e : t (x, true) = some w := by
      rw [hl]
      simpa [Audit.A2573s17.posLit] using hw
    rw [e]
    simp

theorem auxCompl_some {V : Type} [DecidableEq V] {t : Audit.A2573s17.Assignment V}
    (ht : Audit.A2573s17.IsAssignment t) {l : Audit.A2573s17.Literal V} {w : Bool}
    (h : t l = some w) : t (Audit.A2573s17.complLit l) = some (!w) := by
  rcases l with ⟨y, b⟩
  cases b with
  | false =>
    have e1 : t (Audit.A2573s17.negLit y) = some w := by
      simpa [Audit.A2573s17.negLit] using h
    have e2 : t (Audit.A2573s17.posLit y) = some (!w) :=
      (ht.2 y (!w)).mpr (by simpa using e1)
    simpa [Audit.A2573s17.complLit, Audit.A2573s17.posLit] using e2
  | true =>
    have e1 : t (Audit.A2573s17.posLit y) = some w := by
      simpa [Audit.A2573s17.posLit] using h
    have e2 : t (Audit.A2573s17.negLit y) = some (!w) := (ht.2 y w).mp e1
    simpa [Audit.A2573s17.complLit, Audit.A2573s17.negLit] using e2

theorem auxBool_eq_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

theorem auxSatEq_iff {V : Type} [DecidableEq V] {F G : Audit.A2573s17.Formula V} :
    Audit.A2573s17.SatisfiabilityEquivalent F G ↔
      (Audit.A2573s17.SatisfiableFormula F ↔ Audit.A2573s17.SatisfiableFormula G) := by
  unfold Audit.A2573s17.SatisfiabilityEquivalent
  by_cases h : Audit.A2573s17.SatisfiableFormula F
  · simp [h]
  · simp [h]

theorem auxSatEq_trans {V : Type} [DecidableEq V]
    {F G H : Audit.A2573s17.Formula V}
    (h1 : Audit.A2573s17.SatisfiabilityEquivalent F G)
    (h2 : Audit.A2573s17.SatisfiabilityEquivalent G H) :
    Audit.A2573s17.SatisfiabilityEquivalent F H := by
  rw [auxSatEq_iff] at h1 h2
  rw [auxSatEq_iff]
  exact h1.trans h2

theorem auxSatEq_refl {V : Type} [DecidableEq V] {F : Audit.A2573s17.Formula V} :
    Audit.A2573s17.SatisfiabilityEquivalent F F := by
  unfold Audit.A2573s17.SatisfiabilityEquivalent
  by_cases h : Audit.A2573s17.SatisfiableFormula F
  · exact Or.inl ⟨h, h⟩
  · exact Or.inr ⟨h, h⟩

theorem auxSingle_step {V : Type} [DecidableEq V] (F : Audit.A2573s17.Formula V)
    (x : V) (a b : Audit.A2573s17.Literal V)
    (hfresh : Audit.A2573s17.NewVariable F x)
    (ha : Audit.A2573s17.LiteralInFormula F a)
    (hb : Audit.A2573s17.LiteralInFormula F b) :
    Audit.A2573s17.SatisfiabilityEquivalent F (Audit.A2573s17.ExtendedFormula F x a b) := by
  have hax : a.1 ≠ x := by
    obtain ⟨C, hC, haC⟩ := ha
    exact hfresh C hC a haC
  have hbx : b.1 ≠ x := by
    obtain ⟨C, hC, hbC⟩ := hb
    exact hfresh C hC b hbC
  by_cases hsat : Audit.A2573s17.SatisfiableFormula F
  · have hsatCopy : Audit.A2573s17.SatisfiableFormula F := hsat
    obtain ⟨t0, ht0, hF0⟩ := hsat
    set t1 := auxComp t0 a.1 with ht1def
    set t2 := auxComp t1 b.1 with ht2def
    have ht1 : Audit.A2573s17.IsAssignment t1 := auxIsAssign_comp ht0 a.1
    have ht2 : Audit.A2573s17.IsAssignment t2 := auxIsAssign_comp ht1 b.1
    have hpres : ∀ l : Audit.A2573s17.Literal V, t0 l = some true → t2 l = some true := by
      intro l hl
      exact auxComp_preserves_true ht1 b.1 (auxComp_preserves_true ht0 a.1 hl)
    have ht1posa : t1 (Audit.A2573s17.posLit a.1) ≠ none := auxComp_pos_ne_none ht0 a.1
    have ht2posa : t2 (Audit.A2573s17.posLit a.1) ≠ none :=
      auxComp_preserves_ne_none ht1 b.1 ht1posa
    have ht2posb : t2 (Audit.A2573s17.posLit b.1) ≠ none := auxComp_pos_ne_none ht1 b.1
    have haassigned : t2 a ≠ none := auxLit_ne_none ht2 ht2posa rfl
    have hbassigned : t2 b ≠ none := auxLit_ne_none ht2 ht2posb rfl
    obtain ⟨wa, hwa⟩ := existsSomeBool haassigned
    obtain ⟨wb, hwb⟩ := existsSomeBool hbassigned
    have hca : t2 (Audit.A2573s17.complLit a) = some (!wa) := auxCompl_some ht2 hwa
    have hcb : t2 (Audit.A2573s17.complLit b) = some (!wb) := auxCompl_some ht2 hwb
    have hF2 : Audit.A2573s17.FormulaSatisfied t2 F := by
      intro C hC
      obtain ⟨l, hl, hlt⟩ := hF0 C hC
      exact ⟨l, hl, hpres l hlt⟩
    set xv := wa && wb with hxvdef
    set t3 := auxUpd t2 x xv with ht3def
    have ht3 : Audit.A2573s17.IsAssignment t3 := auxIsAssign_upd ht2 x xv
    have ha3 : t3 a = some wa := by
      have e : t3 a = t2 a := auxUpd_of_ne hax
      rw [e, hwa]
    have hb3 : t3 b = some wb := by
      have e : t3 b = t2 b := auxUpd_of_ne hbx
      rw [e, hwb]
    have hca3 : t3 (Audit.A2573s17.complLit a) = some (!wa) := by
      have e : t3 (Audit.A2573s17.complLit a) = t2 (Audit.A2573s17.complLit a) :=
        auxUpd_of_ne (by simpa [Audit.A2573s17.complLit] using hax)
      rw [e, hca]
    have hcb3 : t3 (Audit.A2573s17.complLit b) = some (!wb) := by
      have e : t3 (Audit.A2573s17.complLit b) = t2 (Audit.A2573s17.complLit b) :=
        auxUpd_of_ne (by simpa [Audit.A2573s17.complLit] using hbx)
      rw [e, hcb]
    have hxpos : t3 (Audit.A2573s17.posLit x) = some xv := auxUpd_pos
    have hxneg : t3 (Audit.A2573s17.negLit x) = some (!xv) := auxUpd_neg
    have hclausePos : Audit.A2573s17.ClauseSatisfied t3
        {Audit.A2573s17.posLit x, Audit.A2573s17.complLit a, Audit.A2573s17.complLit b} := by
      by_cases hx : xv = true
      · exact ⟨Audit.A2573s17.posLit x, by simp, by rw [hxpos, hx]⟩
      · have hxf : xv = false := auxBool_eq_false_of_not_true hx
        have hor : wa = false ∨ wb = false := by
          by_cases hwaT : wa = true
          · by_cases hwbT : wb = true
            · have hxt : xv = true := by simp [hxvdef, hwaT, hwbT]
              rw [hxt] at hxf
              simp at hxf
            · exact Or.inr (auxBool_eq_false_of_not_true hwbT)
          · exact Or.inl (auxBool_eq_false_of_not_true hwaT)
        rcases hor with hwaf | hwbf
        · refine ⟨Audit.A2573s17.complLit a, by simp, ?_⟩
          rw [hca3, hwaf]
          simp
        · refine ⟨Audit.A2573s17.complLit b, by simp, ?_⟩
          rw [hcb3, hwbf]
          simp
    have hclauseA : Audit.A2573s17.ClauseSatisfied t3
        {Audit.A2573s17.negLit x, a} := by
      by_cases hwaT : wa = true
      · exact ⟨a, by simp, by rw [ha3, hwaT]⟩
      · have hwaf : wa = false := auxBool_eq_false_of_not_true hwaT
        have hxf : xv = false := by simp [hxvdef, hwaf]
        refine ⟨Audit.A2573s17.negLit x, by simp, ?_⟩
        rw [hxneg, hxf]
        simp
    have hclauseB : Audit.A2573s17.ClauseSatisfied t3
        {Audit.A2573s17.negLit x, b} := by
      by_cases hwbT : wb = true
      · exact ⟨b, by simp, by rw [hb3, hwbT]⟩
      · have hwbf : wb = false := auxBool_eq_false_of_not_true hwbT
        have hxf : xv = false := by simp [hxvdef, hwbf]
        refine ⟨Audit.A2573s17.negLit x, by simp, ?_⟩
        rw [hxneg, hxf]
        simp
    have hExtSat : Audit.A2573s17.FormulaSatisfied t3
        (Audit.A2573s17.ExtendedFormula F x a b) := by
      intro C hC
      simp only [Audit.A2573s17.ExtendedFormula, Finset.mem_union] at hC
      rcases hC with hCF | hCnew
      · obtain ⟨l, hl, hlt⟩ := hF2 C hCF
        have hlx : l.1 ≠ x := hfresh C hCF l hl
        have ht3l : t3 l = some true := by
          have e : t3 l = t2 l := auxUpd_of_ne hlx
          rw [e]
          exact hlt
        exact ⟨l, hl, ht3l⟩
      · simp only [Audit.A2573s17.ExtendedResolutionClauses, Finset.mem_insert,
          Finset.mem_singleton] at hCnew
        rcases hCnew with rfl | rfl | rfl
        · exact hclausePos
        · exact hclauseA
        · exact hclauseB
    exact Or.inl ⟨hsatCopy, ⟨t3, ht3, hExtSat⟩⟩
  · refine Or.inr ⟨hsat, ?_⟩
    rintro ⟨t, ht, htext⟩
    apply hsat
    refine ⟨t, ht, ?_⟩
    intro C hC
    apply htext
    simp only [Audit.A2573s17.ExtendedFormula, Finset.mem_union]
    exact Or.inl hC

theorem auxIterated_satEq {V : Type} [DecidableEq V] {F G : Audit.A2573s17.Formula V}
    (h : Audit.A2573s17.IteratedExtension F G) :
    Audit.A2573s17.SatisfiabilityEquivalent F G := by
  induction h with
  | refl => exact auxSatEq_refl
  | step G0 y c d hFG hx hc hd ih =>
    exact auxSatEq_trans ih (auxSingle_step G0 y c d hx hc hd)

theorem auxClaim1_direct : Audit.A2573s17.claim_1 := by
  intro V inst F x a b hf ha hb
  refine ⟨auxSingle_step F x a b hf ha hb, ?_⟩
  intro G hG
  exact auxIterated_satEq hG

def auxToFinClause (C : Audit.A2573.Cl) : Finset Audit.A2573.Lit :=
  C.toFinset

def auxToFinForm (F : Audit.A2573.Form) : Audit.A2573s17.Formula ℕ :=
  F.toFinset.image auxToFinClause

def auxListVars (F : Audit.A2573.Form) : Finset ℕ :=
  F.toFinset.biUnion (fun C => C.toFinset.image Prod.fst)

def auxAssignOfVal (F : Audit.A2573.Form) (s : Audit.A2573.Val) :
    Audit.A2573s17.Assignment ℕ :=
  fun l => if l.1 ∈ auxListVars F then some (if l.2 then s l.1 else !s l.1) else none

def auxValOfAssign (t : Audit.A2573s17.Assignment ℕ) : Audit.A2573.Val :=
  fun y => (t (Audit.A2573s17.posLit y)).getD false

theorem auxMem_toFinForm {F : Audit.A2573.Form} {C : Finset Audit.A2573.Lit} :
    C ∈ auxToFinForm F ↔ ∃ D ∈ F, auxToFinClause D = C := by
  simp [auxToFinForm]

theorem auxMem_listVars {F : Audit.A2573.Form} {C : Audit.A2573.Cl}
    {l : Audit.A2573.Lit} (hC : C ∈ F) (hl : l ∈ C) : l.1 ∈ auxListVars F := by
  simp only [auxListVars]
  refine Finset.mem_biUnion.mpr ⟨C, ?_, ?_⟩
  · exact List.mem_toFinset.mpr hC
  · exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩

theorem auxIsAssign_assignOfVal {F : Audit.A2573.Form} {s : Audit.A2573.Val} :
    Audit.A2573s17.IsAssignment (auxAssignOfVal F s) := by
  refine ⟨⟨(auxListVars F).image Audit.A2573s17.posLit ∪
    (auxListVars F).image Audit.A2573s17.negLit, ?_⟩, ?_⟩
  · intro l hl
    rcases l with ⟨x, b⟩
    by_cases hx : x ∈ auxListVars F
    · cases b with
      | false =>
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨x, hx, by simp [Audit.A2573s17.negLit]⟩))
      | true =>
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨x, hx, by simp [Audit.A2573s17.posLit]⟩))
    · simp [auxAssignOfVal, hx] at hl
  · intro y v
    by_cases hy : y ∈ auxListVars F
    · have hp : auxAssignOfVal F s (Audit.A2573s17.posLit y) = some (s y) := by
        simp [auxAssignOfVal, Audit.A2573s17.posLit, hy]
      have hn : auxAssignOfVal F s (Audit.A2573s17.negLit y) = some (!s y) := by
        simp [auxAssignOfVal, Audit.A2573s17.negLit, hy]
      rw [hp, hn]
      cases hsy : s y <;> cases v <;> simp [hsy]
    · have hp : auxAssignOfVal F s (Audit.A2573s17.posLit y) = none := by
        simp [auxAssignOfVal, Audit.A2573s17.posLit, hy]
      have hn : auxAssignOfVal F s (Audit.A2573s17.negLit y) = none := by
        simp [auxAssignOfVal, Audit.A2573s17.negLit, hy]
      rw [hp, hn]
      simp

theorem auxSatList_iff {F : Audit.A2573.Form} :
    Audit.A2573.sat F ↔ Audit.A2573s17.SatisfiableFormula (auxToFinForm F) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨auxAssignOfVal F s, auxIsAssign_assignOfVal, ?_⟩
    intro C hC
    obtain ⟨D, hD, rfl⟩ := auxMem_toFinForm.mp hC
    obtain ⟨l, hlD, hlhit⟩ := hs D hD
    rcases l with ⟨y, b⟩
    have hl1 : y ∈ auxListVars F := auxMem_listVars hD hlD
    refine ⟨(y, b), by simp [auxToFinClause, hlD], ?_⟩
    cases b with
    | false =>
      have hsyb : s y = false := hlhit
      simp [auxAssignOfVal, hl1, hsyb]
    | true =>
      have hsyb : s y = true := hlhit
      simp [auxAssignOfVal, hl1, hsyb]
  · rintro ⟨t, ht, hsatF⟩
    refine ⟨auxValOfAssign t, ?_⟩
    intro C hC
    have hCfin : auxToFinClause C ∈ auxToFinForm F :=
      auxMem_toFinForm.mpr ⟨C, hC, rfl⟩
    obtain ⟨l, hl, hlt⟩ := hsatF (auxToFinClause C) hCfin
    have hlC : l ∈ C := by simpa [auxToFinClause] using hl
    refine ⟨l, hlC, ?_⟩
    rcases l with ⟨y, b⟩
    cases b with
    | false =>
      have hpos : t (Audit.A2573s17.posLit y) = some false :=
        (ht.2 y false).mpr (by simpa [Audit.A2573s17.negLit] using hlt)
      simp [Audit.A2573.hits, auxValOfAssign, hpos]
    | true =>
      have hpos : t (Audit.A2573s17.posLit y) = some true := by
        simpa [Audit.A2573s17.posLit] using hlt
      simp [Audit.A2573.hits, auxValOfAssign, hpos]

theorem auxToFin_ext1 (i : ℕ) (a b : Audit.A2573.Lit) :
    auxToFinClause (Audit.A2573.ext1 i a b) =
      {Audit.A2573s17.posLit i, Audit.A2573s17.complLit a, Audit.A2573s17.complLit b} := by
  ext l
  simp [auxToFinClause, Audit.A2573.ext1, Audit.A2573.pos, Audit.A2573.neg,
    Audit.A2573s17.posLit, Audit.A2573s17.complLit]

theorem auxToFin_ext2 (i : ℕ) (a : Audit.A2573.Lit) :
    auxToFinClause (Audit.A2573.ext2 i a) = {Audit.A2573s17.negLit i, a} := by
  ext l
  simp [auxToFinClause, Audit.A2573.ext2, Audit.A2573.pos, Audit.A2573.neg,
    Audit.A2573s17.negLit]

theorem auxToFinForm_cons {C : Audit.A2573.Cl} {F : Audit.A2573.Form} :
    auxToFinForm (C :: F) = insert (auxToFinClause C) (auxToFinForm F) := by
  simp [auxToFinForm]

theorem auxToFin_extF {F : Audit.A2573.Form} {i : ℕ} {a b : Audit.A2573.Lit} :
    auxToFinForm (Audit.A2573.extF F i a b) =
      Audit.A2573s17.ExtendedFormula (auxToFinForm F) i a b := by
  ext C
  simp only [Audit.A2573.extF, auxToFinForm_cons, auxToFin_ext1, auxToFin_ext2,
    Audit.A2573s17.ExtendedFormula, Audit.A2573s17.ExtendedResolutionClauses,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  tauto

theorem auxClaim17_of_claim1 (h1 : Audit.A2573s17.claim_1) :
    Audit.A2573.claim_17 := by
  intro F i a b hf ha hb
  have hfresh2 : Audit.A2573s17.NewVariable (auxToFinForm F) i := by
    intro C hC l hl
    obtain ⟨D, hD, rfl⟩ := auxMem_toFinForm.mp hC
    have hlD : l ∈ D := by simpa [auxToFinClause] using hl
    exact hf D hD l hlD
  have ha2 : Audit.A2573s17.LiteralInFormula (auxToFinForm F) a := by
    obtain ⟨C, hC, haC⟩ := ha
    exact ⟨auxToFinClause C, auxMem_toFinForm.mpr ⟨C, hC, rfl⟩,
      by simp [auxToFinClause, haC]⟩
  have hb2 : Audit.A2573s17.LiteralInFormula (auxToFinForm F) b := by
    obtain ⟨C, hC, hbC⟩ := hb
    exact ⟨auxToFinClause C, auxMem_toFinForm.mpr ⟨C, hC, rfl⟩,
      by simp [auxToFinClause, hbC]⟩
  obtain ⟨hEq, _ih⟩ := h1 ℕ (auxToFinForm F) i a b hfresh2 ha2 hb2
  rw [← auxToFin_extF] at hEq
  rw [auxSatEq_iff] at hEq
  exact Iff.trans auxSatList_iff (Iff.trans hEq auxSatList_iff.symm)

theorem solution : Audit.A2573.claim_17 ↔ Audit.A2573s17.claim_1 := by
  exact ⟨fun _ => auxClaim1_direct, auxClaim17_of_claim1⟩

end Sub.S2573s17
