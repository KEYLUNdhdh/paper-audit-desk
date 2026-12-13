import Mathlib
import Audit.A2541
import Audit.A2541s17

set_option autoImplicit false

namespace Sub.S2541s17

def litTruth {V : Type} (s : V → Bool) : Audit.A2541s17.Lit V → Bool
  | Audit.A2541s17.Lit.pos v => s v
  | Audit.A2541s17.Lit.neg v => !s v

def tauOf {V : Type} (s : V → Bool) : Audit.A2541s17.Lit V → Option Bool
  | Audit.A2541s17.Lit.pos v => some (s v)
  | Audit.A2541s17.Lit.neg v => some (!s v)

theorem auxBoolFalse {t : Bool} (h : ¬ t = true) : t = false := by
  cases t with
  | false => rfl
  | true => exact absurd rfl h

theorem tauOfConsistent {V : Type} (s : V → Bool) :
    Audit.A2541s17.ConsistentAssignment (tauOf s) := by
  intro v val
  cases hs : s v <;> cases val <;> simp [tauOf, hs]

theorem satTotal {V : Type} [DecidableEq V] (F : Audit.A2541s17.Formula V) :
    Audit.A2541s17.SatisfiableFormula F ↔
      ∃ s : V → Bool, ∀ C ∈ F, ∃ l ∈ C, litTruth s l = true := by
  constructor
  · rintro ⟨τ, hcons, hsat⟩
    refine ⟨fun v => (τ (Audit.A2541s17.Lit.pos v)).getD false, ?_⟩
    intro C hC
    obtain ⟨l, hlC, hl⟩ := hsat C hC
    refine ⟨l, hlC, ?_⟩
    cases l with
    | pos v =>
        simp [litTruth, hl]
    | neg v =>
        have hpos : τ (Audit.A2541s17.Lit.pos v) = some false := by
          apply (hcons v false).mpr
          simpa using hl
        simp [litTruth, hpos]
  · rintro ⟨s, hs⟩
    refine ⟨tauOf s, tauOfConsistent s, ?_⟩
    intro C hC
    obtain ⟨l, hlC, hl⟩ := hs C hC
    refine ⟨l, hlC, ?_⟩
    cases l with
    | pos v =>
        simp [litTruth] at hl
        simp [tauOf, hl]
    | neg v =>
        simp [litTruth] at hl
        simp [tauOf, hl]

theorem claim1_proof : Audit.A2541s17.claim_1 := by
  intro V inst F x a b hf ha hb
  have hva : Audit.A2541s17.varOf a ≠ x := by
    obtain ⟨C, hC, hmem⟩ := ha
    exact hf C hC a hmem
  have hvb : Audit.A2541s17.varOf b ≠ x := by
    obtain ⟨C, hC, hmem⟩ := hb
    exact hf C hC b hmem
  have hiff : Audit.A2541s17.SatisfiableFormula F ↔
      Audit.A2541s17.SatisfiableFormula (Audit.A2541s17.extendedFormula F x a b) := by
    rw [satTotal F, satTotal (Audit.A2541s17.extendedFormula F x a b)]
    constructor
    · rintro ⟨s, hs⟩
      set sp := fun v => if v = x then (litTruth s a && litTruth s b) else s v with hsd
      have hpres : ∀ l : Audit.A2541s17.Lit V, Audit.A2541s17.varOf l ≠ x →
          litTruth sp l = litTruth s l := by
        intro l hl
        cases l with
        | pos v =>
            have hv : v ≠ x := hl
            simp [litTruth, hsd, hv]
        | neg v =>
            have hv : v ≠ x := hl
            simp [litTruth, hsd, hv]
      have hneg : ∀ l : Audit.A2541s17.Lit V, Audit.A2541s17.varOf l ≠ x →
          litTruth sp (Audit.A2541s17.negLit l) = !(litTruth s l) := by
        intro l hl
        cases l with
        | pos v =>
            have hv : v ≠ x := hl
            simp [Audit.A2541s17.negLit, litTruth, hsd, hv]
        | neg v =>
            have hv : v ≠ x := hl
            simp [Audit.A2541s17.negLit, litTruth, hsd, hv]
      have hpa := hpres a hva
      have hpb := hpres b hvb
      have hna := hneg a hva
      have hnb := hneg b hvb
      have hxpos : litTruth sp (Audit.A2541s17.Lit.pos x) =
          (litTruth s a && litTruth s b) := by
        simp [litTruth, hsd]
      have hxneg : litTruth sp (Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x)) =
          !(litTruth s a && litTruth s b) := by
        simp [Audit.A2541s17.negLit, litTruth, hsd]
      have mem1p : Audit.A2541s17.Lit.pos x ∈
          ({Audit.A2541s17.Lit.pos x, Audit.A2541s17.negLit a, Audit.A2541s17.negLit b} : Audit.A2541s17.Clause V) :=
        Finset.mem_insert_self _ _
      have mem1na : Audit.A2541s17.negLit a ∈
          ({Audit.A2541s17.Lit.pos x, Audit.A2541s17.negLit a, Audit.A2541s17.negLit b} : Audit.A2541s17.Clause V) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have mem1nb : Audit.A2541s17.negLit b ∈
          ({Audit.A2541s17.Lit.pos x, Audit.A2541s17.negLit a, Audit.A2541s17.negLit b} : Audit.A2541s17.Clause V) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
      have mem2n : Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x) ∈
          ({Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x), a} : Audit.A2541s17.Clause V) :=
        Finset.mem_insert_self _ _
      have mem2a : a ∈
          ({Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x), a} : Audit.A2541s17.Clause V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
      have mem3n : Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x) ∈
          ({Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x), b} : Audit.A2541s17.Clause V) :=
        Finset.mem_insert_self _ _
      have mem3b : b ∈
          ({Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x), b} : Audit.A2541s17.Clause V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
      refine ⟨sp, ?_⟩
      intro C hC
      unfold Audit.A2541s17.extendedFormula at hC
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with hC | rfl | rfl | rfl
      · obtain ⟨l, hlC, hl⟩ := hs C hC
        refine ⟨l, hlC, ?_⟩
        rw [hpres l (hf C hC l hlC)]
        exact hl
      · by_cases hA : litTruth s a = true
        · by_cases hB : litTruth s b = true
          · refine ⟨Audit.A2541s17.Lit.pos x, mem1p, ?_⟩
            simp [hxpos, hA, hB]
          · refine ⟨Audit.A2541s17.negLit b, mem1nb, ?_⟩
            simp [hnb, auxBoolFalse hB]
        · refine ⟨Audit.A2541s17.negLit a, mem1na, ?_⟩
          simp [hna, auxBoolFalse hA]
      · by_cases hA : litTruth s a = true
        · refine ⟨a, mem2a, ?_⟩
          simp [hpa, hA]
        · refine ⟨Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x), mem2n, ?_⟩
          simp [hxneg, auxBoolFalse hA]
      · by_cases hB : litTruth s b = true
        · refine ⟨b, mem3b, ?_⟩
          simp [hpb, hB]
        · refine ⟨Audit.A2541s17.negLit (Audit.A2541s17.Lit.pos x), mem3n, ?_⟩
          simp [hxneg, auxBoolFalse hB]
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      intro C hC
      have hmem : C ∈ Audit.A2541s17.extendedFormula F x a b := by
        unfold Audit.A2541s17.extendedFormula
        exact Finset.mem_union.mpr (Or.inl hC)
      exact hs C hmem
  unfold Audit.A2541s17.SatisfiabilityEquivalent
  refine ⟨?_, ?_⟩
  · by_cases hF : Audit.A2541s17.SatisfiableFormula F
    · exact Or.inr ⟨hF, hiff.mp hF⟩
    · exact Or.inl hF
  · by_cases hF : Audit.A2541s17.SatisfiableFormula F
    · exact Or.inl hF
    · exact Or.inr ⟨hF, fun hExt => hF (hiff.mpr hExt)⟩

theorem solution : Audit.A2541.claim_17 ↔ Audit.A2541s17.claim_1 :=
  ⟨fun _ => claim1_proof, fun _ => Audit.A2541.prove_claim_17⟩

end Sub.S2541s17
