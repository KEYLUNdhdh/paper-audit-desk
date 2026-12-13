import Mathlib
import Audit.A2541
import Audit.A2541s18

set_option autoImplicit false

namespace Sub.S2541s18

open Audit.A2541s18

def auxLitVar {α : Type} : Lit α → α
  | Lit.pos x => x
  | Lit.neg x => x

def auxLitB {α : Type} : Lit α → Bool
  | Lit.pos _ => true
  | Lit.neg _ => false

theorem auxLitTrueIff {α : Type} {tau : α → Option Bool} {l : Lit α} :
    litTrue tau l ↔ tau (auxLitVar l) = some (auxLitB l) := by
  cases l <;> simp [litTrue, auxLitVar, auxLitB]

theorem auxNotBoth {α : Type} {tau : α → Option Bool} {l : Lit α}
    (h1 : litTrue tau l) (h2 : litTrue tau (negLit l)) : False := by
  rw [auxLitTrueIff] at h1 h2
  cases l <;> simp only [negLit, auxLitVar, auxLitB] at h1 h2 <;> rw [h1] at h2 <;> cases h2

theorem auxVarEq {α : Type} {m l : Lit α} (h : auxLitVar m = auxLitVar l) :
    m = l ∨ m = negLit l := by
  cases m <;> cases l <;> simp_all [auxLitVar, negLit]

theorem auxStepSat {α : Type} {F G : Formula α} (hstep : upStep F G) :
    satisfiable F ↔ satisfiable G := by
  obtain ⟨l, hlF, hG⟩ := hstep
  constructor
  · rintro ⟨tau, htau⟩
    refine ⟨tau, ?_⟩
    intro D hD
    obtain ⟨C, hCF, hlC, hDchar⟩ := (hG D).mp hD
    obtain ⟨m, hmC, hmtrue⟩ := htau C hCF
    by_cases hmneg : m = negLit l
    · subst hmneg
      have hltrue : litTrue tau l := by
        obtain ⟨u, hu, hut⟩ := htau _ hlF
        rw [Finset.mem_singleton] at hu
        subst hu
        exact hut
      exact (auxNotBoth hltrue hmtrue).elim
    · exact ⟨m, (hDchar m).mpr ⟨hmC, hmneg⟩, hmtrue⟩
  · rintro ⟨tau, htau⟩
    classical
    let tau2 : α → Option Bool := fun y => if y = auxLitVar l then some (auxLitB l) else tau y
    have htau2 : ∀ y, tau2 y = if y = auxLitVar l then some (auxLitB l) else tau y := fun y => rfl
    refine ⟨tau2, ?_⟩
    intro C hCF
    by_cases hlC : l ∈ C
    · refine ⟨l, hlC, ?_⟩
      rw [auxLitTrueIff, htau2 (auxLitVar l), if_pos rfl]
    · have hDG : C.filter (fun m => m ≠ negLit l) ∈ G := by
        apply (hG _).mpr
        refine ⟨C, hCF, hlC, ?_⟩
        intro m
        exact Finset.mem_filter
      obtain ⟨m, hmD, hmtrue⟩ := htau _ hDG
      rw [Finset.mem_filter] at hmD
      have hvar : auxLitVar m ≠ auxLitVar l := by
        intro hv
        rcases auxVarEq hv with hml | hml
        · subst hml
          exact hlC hmD.1
        · subst hml
          exact hmD.2 rfl
      refine ⟨m, hmD.1, ?_⟩
      rw [auxLitTrueIff] at hmtrue ⊢
      rw [htau2 (auxLitVar m), if_neg hvar]
      exact hmtrue

theorem auxReachableSat {α : Type} {F G : Formula α} (h : upReachable F G) :
    satisfiable F ↔ satisfiable G := by
  induction h with
  | refl => exact Iff.rfl
  | step _ hstep ih => exact ih.trans (auxStepSat hstep)

theorem auxReachableTrans {α : Type} {F G H : Formula α}
    (h1 : upReachable F G) (h2 : upReachable G H) : upReachable F H := by
  revert h1
  induction h2 with
  | refl =>
      intro h1
      exact h1
  | step _ hstep ih =>
      intro h1
      exact upReachable.step (ih h1) hstep

theorem auxExistsFix {α : Type} (F : Formula α) :
    ∃ G : Formula α, upReachable F G ∧ isUpFixpoint G := by
  have key : ∀ n : ℕ, ∀ F : Formula α, F.card ≤ n →
      ∃ G : Formula α, upReachable F G ∧ isUpFixpoint G := by
    intro n
    induction n with
    | zero =>
        intro F hcard
        refine ⟨F, upReachable.refl F, ?_⟩
        intro l hl
        have hpos : 0 < F.card := Finset.card_pos.mpr ⟨_, hl⟩
        omega
    | succ n ih =>
        intro F hcard
        classical
        by_cases hunit : ∃ l : Lit α, ({l} : Clause α) ∈ F
        · obtain ⟨l, hlF⟩ := hunit
          let G1 : Formula α := (F.filter (fun C => l ∉ C)).image
            (fun C => C.filter (fun m => m ≠ negLit l))
          have hstep : upStep F G1 := by
            refine ⟨l, hlF, ?_⟩
            intro D
            constructor
            · intro hD
              have hD2 : D ∈ (F.filter (fun C => l ∉ C)).image
                  (fun C => C.filter (fun m => m ≠ negLit l)) := hD
              obtain ⟨C, hCfilter, hCeq⟩ := Finset.mem_image.mp hD2
              obtain ⟨hCF, hlC⟩ := Finset.mem_filter.mp hCfilter
              refine ⟨C, hCF, hlC, ?_⟩
              intro m
              have hDeq : D = C.filter (fun m => m ≠ negLit l) := hCeq.symm
              rw [hDeq]
              exact Finset.mem_filter
            · rintro ⟨C, hCF, hlC, hDchar⟩
              show D ∈ (F.filter (fun C => l ∉ C)).image
                (fun C => C.filter (fun m => m ≠ negLit l))
              apply Finset.mem_image.mpr
              refine ⟨C, Finset.mem_filter.mpr ⟨hCF, hlC⟩, ?_⟩
              ext m
              simp only [Finset.mem_filter]
              exact (hDchar m).symm
          have hcardG1le : G1.card ≤ (F.filter (fun C => l ∉ C)).card := by
            have hsub : G1 ⊆ (F.filter (fun C => l ∉ C)).image
                (fun C => C.filter (fun m => m ≠ negLit l)) := fun D hD => hD
            exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
          have hfilterlt : (F.filter (fun C => l ∉ C)).card < F.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro C hC
              exact (Finset.mem_filter.mp hC).1
            · intro heq
              have hmem : ({l} : Clause α) ∈ F.filter (fun C => l ∉ C) := by
                rw [heq]
                exact hlF
              obtain ⟨-, hnot⟩ := Finset.mem_filter.mp hmem
              exact hnot (Finset.mem_singleton_self l)
          have hcardG1lt : G1.card < F.card := lt_of_le_of_lt hcardG1le hfilterlt
          obtain ⟨G, hreach1, hfix⟩ := ih G1 (by omega)
          exact ⟨G, auxReachableTrans (upReachable.step (upReachable.refl F) hstep) hreach1, hfix⟩
        · refine ⟨F, upReachable.refl F, ?_⟩
          intro l hl
          exact hunit ⟨l, hl⟩
  exact key F.card F le_rfl

theorem auxClaim1 : claim_1 := by
  intro α F
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hreach, hfix⟩ := auxExistsFix F
    show ∃ G : Formula α, upReachable F G ∧ isUpFixpoint G
    exact ⟨G, hreach, hfix⟩
  · intro G hreach
    have hreach' : upReachable F G ∧ isUpFixpoint G := hreach
    have hiff : satisfiable F ↔ satisfiable G := auxReachableSat hreach'.1
    show (satisfiable F ∧ satisfiable G) ∨ (¬ satisfiable F ∧ ¬ satisfiable G)
    by_cases hsat : satisfiable F
    · exact Or.inl ⟨hsat, hiff.mp hsat⟩
    · exact Or.inr ⟨hsat, fun hG => hsat (hiff.mpr hG)⟩

theorem solution : Audit.A2541.claim_18 ↔ Audit.A2541s18.claim_1 :=
  ⟨fun _ => auxClaim1, fun _ => Audit.A2541.prove_claim_18⟩

end Sub.S2541s18
