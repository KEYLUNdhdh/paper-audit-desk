import Mathlib
import Audit.A2573
import Audit.A2573s18

set_option autoImplicit false

namespace Sub.S2573s18

def updAssign {V : Type} [DecidableEq V]
    (a : Audit.A2573s18.Lit V → Option Bool) (l : Audit.A2573s18.Lit V) :
    Audit.A2573s18.Lit V → Option Bool :=
  fun x => if x = l then some true else
    if x = Audit.A2573s18.negLit l then some false else a x

theorem negLit_ne_self {V : Type} (l : Audit.A2573s18.Lit V) :
    Audit.A2573s18.negLit l ≠ l := by
  cases l <;> simp [Audit.A2573s18.negLit]

theorem negLit_negLit {V : Type} (l : Audit.A2573s18.Lit V) :
    Audit.A2573s18.negLit (Audit.A2573s18.negLit l) = l := by
  cases l <;> rfl

theorem updAssign_admissible {V : Type} [DecidableEq V]
    {a : Audit.A2573s18.Lit V → Option Bool} {l : Audit.A2573s18.Lit V}
    (h : Audit.A2573s18.IsAdmissibleAssign a) :
    Audit.A2573s18.IsAdmissibleAssign (updAssign a l) := by
  obtain ⟨hadm, S, hS⟩ := h
  refine ⟨?_, insert l (insert (Audit.A2573s18.negLit l) S), ?_⟩
  · intro x
    by_cases h1 : x = l
    · have hne : Audit.A2573s18.negLit l ≠ l := negLit_ne_self l
      subst h1
      simp [updAssign, hne]
    · by_cases h2 : x = Audit.A2573s18.negLit l
      · have hne1 : l ≠ Audit.A2573s18.negLit l :=
          fun e => negLit_ne_self l e.symm
        have hne2 : Audit.A2573s18.negLit l ≠ l := negLit_ne_self l
        have hnn : Audit.A2573s18.negLit (Audit.A2573s18.negLit l) = l :=
          negLit_negLit l
        subst h2
        simp [updAssign, hne1, hne2, hnn]
      · have hn1 : Audit.A2573s18.negLit x ≠ l := by
          intro e
          apply h2
          have e2 := congrArg Audit.A2573s18.negLit e
          rw [negLit_negLit] at e2
          exact e2
        have hn2 : Audit.A2573s18.negLit x ≠ Audit.A2573s18.negLit l := by
          intro e
          apply h1
          have e2 := congrArg Audit.A2573s18.negLit e
          simp only [negLit_negLit] at e2
          exact e2
        simp [updAssign, h1, h2, hn1, hn2, hadm x]
  · intro x hx
    by_cases h1 : x = l
    · subst h1
      simp
    · by_cases h2 : x = Audit.A2573s18.negLit l
      · subst h2
        simp
      · have hax : a x ≠ none := by
          intro e
          apply hx
          simp [updAssign, h1, h2, e]
        have hxS : x ∈ S := hS x hax
        simp [hxS]

theorem satEquiv_iff_aux {V : Type}
    (F G : Audit.A2573s18.Formula V) :
    Audit.A2573s18.SatEquivalent F G ↔
      (Audit.A2573s18.Satisfiable F ↔ Audit.A2573s18.Satisfiable G) := by
  constructor
  · rintro (h | h)
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · exact ⟨fun u => (h.1 u).elim, fun u => (h.2 u).elim⟩
  · intro h
    by_cases hh : Audit.A2573s18.Satisfiable F
    · exact Or.inl ⟨hh, h.mp hh⟩
    · exact Or.inr ⟨hh, fun u => hh (h.mpr u)⟩

theorem oneStep_aux {V : Type} [DecidableEq V]
    (F : Audit.A2573s18.Formula V) (l : Audit.A2573s18.Lit V)
    (hl : ({l} : Audit.A2573s18.Clause V) ∈ F) :
    Audit.A2573s18.Satisfiable F ↔
      Audit.A2573s18.Satisfiable (Audit.A2573s18.UnitStepOnce F l) := by
  constructor
  · rintro ⟨a, hadm, hsat⟩
    have hlt : a l = some true := by
      obtain ⟨k, kh, hak⟩ := hsat {l} hl
      have hkl : k = l := Finset.mem_singleton.mp kh
      subst hkl
      exact hak
    refine ⟨a, hadm, ?_⟩
    intro C hC
    simp only [Audit.A2573s18.UnitStepOnce, Finset.mem_image,
      Finset.mem_filter] at hC
    obtain ⟨D, hD, rfl⟩ := hC
    obtain ⟨hDF, _hlD⟩ := hD
    obtain ⟨k, hkD, hak⟩ := hsat D hDF
    have hkne : k ≠ Audit.A2573s18.negLit l := by
      intro e
      subst e
      have h1 := hadm.1 l
      rw [hlt] at h1
      simp at h1
      rw [hak] at h1
      simp at h1
    exact ⟨k, Finset.mem_erase.mpr ⟨hkne, hkD⟩, hak⟩
  · rintro ⟨a, hadm, hsat⟩
    refine ⟨updAssign a l, updAssign_admissible hadm, ?_⟩
    intro C hC
    by_cases hlC : l ∈ C
    · exact ⟨l, hlC, by simp [updAssign]⟩
    · have hmem : C.erase (Audit.A2573s18.negLit l) ∈
          Audit.A2573s18.UnitStepOnce F l := by
        simp only [Audit.A2573s18.UnitStepOnce, Finset.mem_image,
          Finset.mem_filter]
        exact ⟨C, ⟨hC, hlC⟩, rfl⟩
      obtain ⟨k, hk, hak⟩ := hsat _ hmem
      obtain ⟨hkne, hkC⟩ := Finset.mem_erase.mp hk
      have hkl : k ≠ l := by
        intro e
        subst e
        exact hlC hkC
      exact ⟨k, hkC, by simp [updAssign, hkl, hkne, hak]⟩

theorem exists_result_aux {V : Type} [DecidableEq V] :
    ∀ (n : ℕ) (F : Audit.A2573s18.Formula V), F.card ≤ n →
      ∃ G : Audit.A2573s18.Formula V,
        Audit.A2573s18.IsUnitPropagationResult F G ∧
          Audit.A2573s18.SatEquivalent F G := by
  intro n
  induction n with
  | zero =>
    intro F hF
    have hFe : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    subst hFe
    refine ⟨∅, ⟨Relation.ReflTransGen.refl, ?_⟩,
      (satEquiv_iff_aux ∅ ∅).mpr Iff.rfl⟩
    intro l hl
    simp at hl
  | succ n ih =>
    intro F hF
    by_cases hex : ∃ l : Audit.A2573s18.Lit V,
        ({l} : Audit.A2573s18.Clause V) ∈ F
    · obtain ⟨l, hl⟩ := hex
      have hss : F.filter (fun C => l ∉ C) ⊂ F := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have hm : ({l} : Audit.A2573s18.Clause V) ∈
            F.filter (fun C => l ∉ C) := by
          rw [heq]
          exact hl
        obtain ⟨_hmF, hnot⟩ := Finset.mem_filter.mp hm
        exact hnot (Finset.mem_singleton_self l)
      have hltcard : (F.filter (fun C => l ∉ C)).card < F.card :=
        Finset.card_lt_card hss
      have hle : (Audit.A2573s18.UnitStepOnce F l).card ≤ n := by
        have h1 : (Audit.A2573s18.UnitStepOnce F l).card ≤
            (F.filter (fun C => l ∉ C)).card := Finset.card_image_le
        omega
      obtain ⟨G, hG, heqG⟩ := ih (Audit.A2573s18.UnitStepOnce F l) hle
      refine ⟨G, ⟨?_, hG.2⟩, ?_⟩
      · exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨l, hl, rfl⟩) hG.1
      · apply (satEquiv_iff_aux F G).mpr
        exact (oneStep_aux F l hl).trans ((satEquiv_iff_aux _ _).mp heqG)
    · refine ⟨F, ⟨Relation.ReflTransGen.refl, ?_⟩,
        (satEquiv_iff_aux F F).mpr Iff.rfl⟩
      intro l hl
      exact hex ⟨l, hl⟩

theorem claim1_aux : Audit.A2573s18.claim_1 := by
  intro V _ F
  exact exists_result_aux F.card F le_rfl

theorem solution : Audit.A2573.claim_18 ↔ Audit.A2573s18.claim_1 := by
  exact ⟨fun _ => claim1_aux, fun _ => Audit.A2573.prove_claim_18⟩

end Sub.S2573s18
