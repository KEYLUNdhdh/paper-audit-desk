import Mathlib
import Audit.A2565
import Audit.A2565s20

set_option autoImplicit false

namespace Sub.S2565s20

open Audit.A2565s20

def dratHit (v : ℕ → Bool) (l : Lit) : Bool :=
  match l with
  | .pos n => v n
  | .neg n => !v n

def dratUpd (v : ℕ → Bool) (n : ℕ) (b : Bool) : ℕ → Bool :=
  fun i => if i = n then b else v i

def dratForce (v : ℕ → Bool) (x : Lit) : ℕ → Bool :=
  match x with
  | .pos n => dratUpd v n true
  | .neg n => dratUpd v n false

def dratTotal (S : Finset Lit) : ℕ → Bool :=
  fun n => if Lit.pos n ∈ S then true else false

theorem dratHit_notboth (v : ℕ → Bool) (l : Lit)
    (a : dratHit v l = true) (b : dratHit v (negLit l) = true) : False := by
  cases l <;> simp_all [dratHit, negLit]

theorem dratHit_neg_of_not (v : ℕ → Bool) (l : Lit) (h : dratHit v l ≠ true) :
    dratHit v (negLit l) = true := by
  cases l <;> simp_all [dratHit, negLit]

theorem dratHit_force_self (v : ℕ → Bool) (x : Lit) :
    dratHit (dratForce v x) x = true := by
  cases x <;> simp [dratForce, dratHit, dratUpd]

theorem dratHit_force_of_ne (v : ℕ → Bool) (x l : Lit) (hne : l ≠ negLit x)
    (h : dratHit v l = true) : dratHit (dratForce v x) l = true := by
  rcases x with n | n <;> rcases l with m | m <;> by_cases hm : m = n <;>
    simp_all [dratForce, dratHit, dratUpd, negLit]

theorem dratForced_sound {F : Formula} {v : ℕ → Bool}
    (hv : ∀ C ∈ F, ∃ l ∈ C, dratHit v l = true) {l : Lit} (h : Forced F l) :
    dratHit v l = true := by
  induction h with
  | @step D l hD hl hf ih =>
    obtain ⟨m, hmD, hm⟩ := hv _ hD
    by_cases hml : m = l
    · subst hml
      exact hm
    · exact (dratHit_notboth v m hm (ih m hmD hml)).elim

theorem dratUpFalse {F : Formula} {v : ℕ → Bool} (h : UPConflict F)
    (hv : ∀ C ∈ F, ∃ l ∈ C, dratHit v l = true) : False := by
  unfold UPConflict at h
  rcases h with hEmpty | ⟨l, hl, hneg⟩
  · obtain ⟨m, hm, _⟩ := hv ∅ hEmpty
    simp at hm
  · exact dratHit_notboth v l (dratForced_sound hv hl) (dratForced_sound hv hneg)

theorem dratAsym_hits {F : Formula} {R : Clause} {v : ℕ → Bool}
    (h : AsymTaut F R) (hv : ∀ C ∈ F, ∃ l ∈ C, dratHit v l = true) :
    ∃ r ∈ R, dratHit v r = true := by
  unfold AsymTaut at h
  rcases Classical.em (∃ r ∈ R, dratHit v r = true) with hex | hex
  · exact hex
  · exfalso
    have hnot : ∀ r ∈ R, dratHit v r ≠ true := by
      intro r hr hhit
      exact hex ⟨r, hr, hhit⟩
    have hv' : ∀ C ∈ F ∪ negUnits R, ∃ l ∈ C, dratHit v l = true := by
      intro C hC
      rcases Finset.mem_union.mp hC with hCF | hCN
      · exact hv C hCF
      · have hCN2 : C ∈ R.image (fun l => {negLit l}) := hCN
        obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp hCN2
        exact ⟨negLit r, by simp, dratHit_neg_of_not v r (hnot r hrR)⟩
    exact dratUpFalse h hv'

theorem dratExistsTotal {S : Finset Lit} {F : Formula} (h : SatisfiesFormula S F) :
    ∃ v, (∀ l ∈ S, dratHit v l = true) ∧ ∀ C ∈ F, ∃ l ∈ C, dratHit v l = true := by
  have hvS : ∀ l ∈ S, dratHit (dratTotal S) l = true := by
    intro l hl
    cases l with
    | pos n => simp [dratHit, dratTotal, hl]
    | neg n =>
      have hpos : Lit.pos n ∉ S := h.1 (Lit.neg n) hl
      simp [dratHit, dratTotal, hpos]
  refine ⟨dratTotal S, hvS, ?_⟩
  intro C hC
  obtain ⟨l, hlC, hlS⟩ := h.2 C hC
  exact ⟨l, hlC, hvS l hlS⟩

theorem dratExistsPartial {G : Formula} {v : ℕ → Bool}
    (hv : ∀ C ∈ G, ∃ l ∈ C, dratHit v l = true) : Satisfiable G := by
  refine ⟨(G.biUnion fun C => C).filter (fun l => dratHit v l = true), ⟨?_, ?_⟩⟩
  · intro l hl hneg
    exact dratHit_notboth v l (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hneg).2
  · intro C hC
    obtain ⟨l, hlC, hlHit⟩ := hv C hC
    refine ⟨l, hlC, Finset.mem_filter.mpr ⟨?_, hlHit⟩⟩
    exact Finset.mem_biUnion.mpr ⟨C, hC, hlC⟩

theorem dratTotalMove {F : Formula} {C : Clause} {x : Lit} {v : ℕ → Bool}
    (hx : x ∈ C)
    (hres : ∀ D ∈ F, negLit x ∈ D → ∃ r ∈ C ∪ D.erase (negLit x), dratHit v r = true)
    (hv : ∀ D ∈ F, ∃ l ∈ D, dratHit v l = true) :
    ∃ v', ∀ D ∈ insert C F, ∃ l ∈ D, dratHit v' l = true := by
  rcases Classical.em (∃ l ∈ C, dratHit v l = true) with hC | hC
  · refine ⟨v, ?_⟩
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hDF
    · exact hC
    · exact hv D hDF
  · refine ⟨dratForce v x, ?_⟩
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hDF
    · exact ⟨x, hx, dratHit_force_self v x⟩
    · obtain ⟨m, hmD, hm⟩ := hv D hDF
      rcases Classical.em (m = negLit x) with hmx | hmx
      · have hnegD : negLit x ∈ D := by
          rw [← hmx]
          exact hmD
        obtain ⟨r, hrR, hrHit⟩ := hres D hDF hnegD
        rcases Finset.mem_union.mp hrR with hrC | hrD
        · exact (hC ⟨r, hrC, hrHit⟩).elim
        · obtain ⟨hrNe, hrDin⟩ := Finset.mem_erase.mp hrD
          exact ⟨r, hrDin, dratHit_force_of_ne v x r hrNe hrHit⟩
      · exact ⟨m, hmD, dratHit_force_of_ne v x m hmx hm⟩

theorem dratSatPresGen {F : Formula} {C : Clause} {x : Lit} (hx : x ∈ C)
    (hGen : GenRATCondition F C x) : SatPreserving F (insert C F) := by
  unfold SatPreserving
  rcases Classical.em (Satisfiable F) with hSat | hSat
  · obtain ⟨S, hS⟩ := hSat
    obtain ⟨v, hvS, hv⟩ := dratExistsTotal hS
    have hres : ∀ D ∈ F, negLit x ∈ D →
        ∃ r ∈ C ∪ D.erase (negLit x), dratHit v r = true := by
      intro D hD hnegD
      have hLit : LitInFormula F (negLit x) := ⟨D, hD, hnegD⟩
      obtain ⟨r, hrR, hrS⟩ := hGen D hD hLit S hS
      exact ⟨r, hrR, hvS r hrS⟩
    obtain ⟨v', hv'⟩ := dratTotalMove hx hres hv
    exact Or.inr ⟨⟨S, hS⟩, dratExistsPartial hv'⟩
  · exact Or.inl hSat

theorem dratSatPresHas {F : Formula} {C : Clause} {x : Lit} (h : HasRAT F C x) :
    SatPreserving F (insert C F) := by
  unfold SatPreserving
  rcases Classical.em (Satisfiable F) with hSat | hSat
  · obtain ⟨S, hS⟩ := hSat
    obtain ⟨v, _, hv⟩ := dratExistsTotal hS
    have hres : ∀ D ∈ F, negLit x ∈ D →
        ∃ r ∈ C ∪ D.erase (negLit x), dratHit v r = true := by
      intro D hD hnegD
      exact dratAsym_hits (h.2 D hD hnegD) hv
    obtain ⟨v', hv'⟩ := dratTotalMove h.1 hres hv
    exact Or.inr ⟨⟨S, hS⟩, dratExistsPartial hv'⟩
  · exact Or.inl hSat

theorem dratSatPresErase (F : Formula) (C : Clause) :
    SatPreserving F (F.erase C) := by
  unfold SatPreserving
  rcases Classical.em (Satisfiable F) with hSat | hSat
  · obtain ⟨S, hS⟩ := hSat
    refine Or.inr ⟨⟨S, hS⟩, ⟨S, ⟨hS.1, ?_⟩⟩⟩
    intro D hD
    exact hS.2 D (Finset.mem_erase.mp hD).2
  · exact Or.inl hSat

theorem dratSatPresEmpty {F : Formula} (hUp : UPConflict F) :
    SatPreserving F (insert (∅ : Clause) F) := by
  unfold SatPreserving
  refine Or.inl ?_
  rintro ⟨S, hS⟩
  obtain ⟨v, _, hv⟩ := dratExistsTotal hS
  exact dratUpFalse hUp hv

theorem dratReach_of_steps {F : Formula} {seq : List Step} {G : Formula}
    (h : DRATSteps F seq G) : SatPresReach F G := by
  induction h with
  | nil => exact SatPresReach.refl
  | add hcond _ ih =>
    refine SatPresReach.step ?_ ih
    rcases hcond with ⟨x, _, hR⟩ | ⟨rfl, hUp⟩
    · exact dratSatPresHas hR
    · exact dratSatPresEmpty hUp
  | del _ ih =>
    refine SatPresReach.step ?_ ih
    exact dratSatPresErase _ _

theorem dratClaim1_proved : claim_1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro F C x hx hGen
    exact dratSatPresGen hx hGen
  · intro F C
    exact dratSatPresErase F C
  · intro F seq href
    obtain ⟨G, hsteps, hEmpty⟩ := href
    exact ⟨G, hEmpty, dratReach_of_steps hsteps⟩

theorem solution : Audit.A2565.claim_20 ↔ Audit.A2565s20.claim_1 := by
  constructor
  · intro _
    exact dratClaim1_proved
  · intro _
    exact Audit.A2565.prove_claim_20

end Sub.S2565s20
