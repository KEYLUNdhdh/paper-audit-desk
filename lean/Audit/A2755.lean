import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation
import Mathlib.Tactic.Push

set_option autoImplicit false

namespace Audit.A2755

noncomputable def PlexNonNeighboursIn {α : Type} (E : α → α → Prop) (S : Finset α)
    (v : α) : Finset α :=
  @Finset.filter α (fun u => ¬ E v u) (fun _ => Classical.propDecidable _) S

noncomputable def PlexMissing {α : Type} [DecidableEq α] (E : α → α → Prop)
    (P : Finset α) (v : α) : Finset α :=
  PlexNonNeighboursIn E P v

noncomputable def PlexCommon {α : Type} [DecidableEq α] (E : α → α → Prop)
    (P : Finset α) (u v : α) : Finset α :=
  @Finset.filter α (fun w => E u w ∧ E v w) (fun _ => Classical.propDecidable _) P

noncomputable def PlexSucc1 {α : Type} [DecidableEq α] (E : α → α → Prop)
    (Prec : α → α → Prop) (V : Finset α) (v : α) : Finset α :=
  @Finset.filter α (fun u => Prec v u ∧ E v u) (fun _ => Classical.propDecidable _) V

noncomputable def PlexSucc2 {α : Type} [DecidableEq α] (E : α → α → Prop)
    (Prec : α → α → Prop) (V : Finset α) (v : α) : Finset α :=
  @Finset.filter α
    (fun u => Prec v u ∧ u ≠ v ∧ ¬ E v u ∧ ∃ w ∈ V, E v w ∧ E w u)
    (fun _ => Classical.propDecidable _) V

def IsKPlex {α : Type} [DecidableEq α] (E : α → α → Prop) (k : ℕ)
    (P : Finset α) : Prop :=
  ∀ v ∈ P, (PlexMissing E P v).card ≤ k

def PlexDiam2 {α : Type} (E : α → α → Prop) (P : Finset α) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, u = v ∨ E u v ∨ ∃ w ∈ P, E u w ∧ E w v

def PlexConnected {α : Type} (E : α → α → Prop) (P : Finset α) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P,
    Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ E a b) u v

def IsLeaded {α : Type} (Prec : α → α → Prop) (vi : α) (P : Finset α) : Prop :=
  vi ∈ P ∧ ∀ u ∈ P, u ≠ vi → Prec vi u

theorem auxPlexCommonNeighbor {α : Type} [DecidableEq α] {E : α → α → Prop}
    (hsym : ∀ a b, E a b → E b a) (hirr : ∀ a, ¬ E a a)
    {k : ℕ} {P : Finset α} (hplex : IsKPlex E k P) {u v : α}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) (hnon : ¬ E u v)
    (hk : 0 < k) (hsize : 2 * k - 1 ≤ P.card) :
    ∃ w ∈ P, E u w ∧ E w v := by
  classical
  by_contra hcon
  push Not at hcon
  have hnonvu : ¬ E v u := fun h => hnon (hsym v u h)
  have hsub : P ⊆ PlexMissing E P u ∪ PlexMissing E P v := by
    intro w hw
    simp only [PlexMissing, PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_union]
    by_cases huw : E u w
    · right
      exact ⟨hw, fun hvw => hcon w hw huw (hsym v w hvw)⟩
    · left
      exact ⟨hw, huw⟩
  have hpair : ({u, v} : Finset α) ⊆
      PlexMissing E P u ∩ PlexMissing E P v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp only [Finset.mem_inter, PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      exact ⟨⟨hu, hirr _⟩, ⟨hu, hnonvu⟩⟩
    · simp only [Finset.mem_inter, PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      exact ⟨⟨hv, hnon⟩, ⟨hv, hirr _⟩⟩
  have h2le : 2 ≤ (PlexMissing E P u ∩ PlexMissing E P v).card := by
    have h := Finset.card_le_card hpair
    rwa [Finset.card_pair hne] at h
  have hunion := Finset.card_union_add_card_inter (PlexMissing E P u) (PlexMissing E P v)
  have hPle := Finset.card_le_card hsub
  have hMu := hplex u hu
  have hMv := hplex v hv
  omega

theorem auxPlexDiam2OfLarge {α : Type} [DecidableEq α] {E : α → α → Prop}
    (hsym : ∀ a b, E a b → E b a) (hirr : ∀ a, ¬ E a a)
    {k : ℕ} (hk : 0 < k) {P : Finset α} (hplex : IsKPlex E k P)
    (hsize : 2 * k - 1 ≤ P.card) : PlexDiam2 E P := by
  intro u hu v hv
  by_cases heq : u = v
  · exact Or.inl heq
  · by_cases hadj : E u v
    · exact Or.inr (Or.inl hadj)
    · right
      right
      exact auxPlexCommonNeighbor hsym hirr hplex hu hv heq hadj hk hsize

theorem auxPlexConnectedOfDiam2 {α : Type} {E : α → α → Prop} {P : Finset α}
    (hdiam : PlexDiam2 E P) : PlexConnected E P := by
  intro u hu v hv
  rcases hdiam u hu v hv with rfl | hadj | ⟨w, hw, huw, hwv⟩
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hu, hv, hadj⟩
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨hu, hw, huw⟩)
      (Relation.ReflTransGen.single ⟨hw, hv, hwv⟩)

theorem auxPlexCommonLower {α : Type} [DecidableEq α] {E : α → α → Prop}
    (hsym : ∀ a b, E a b → E b a) (hirr : ∀ a, ¬ E a a)
    {k l : ℕ} {P : Finset α} {u v : α}
    (hplex : IsKPlex E k P) (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v)
    (hl : l ≤ P.card) :
    (E u v → (l : ℤ) - 2 * (k : ℤ) ≤ (PlexCommon E P u v).card) ∧
    (¬ E u v → (l : ℤ) - 2 * (k : ℤ) + 2 ≤ (PlexCommon E P u v).card) := by
  classical
  have huM : u ∈ PlexMissing E P u := by
    simp [PlexMissing, PlexNonNeighboursIn, hirr _, hu]
  have hvM : v ∈ PlexMissing E P v := by
    simp [PlexMissing, PlexNonNeighboursIn, hirr _, hv]
  have hpairP : ({u, v} : Finset α) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  have hOcard : (P \ {u, v}).card + 2 = P.card := by
    have h := Finset.card_sdiff_of_subset hpairP
    rw [Finset.card_pair hne] at h
    have hle := Finset.card_le_card hpairP
    rw [Finset.card_pair hne] at hle
    omega
  have hAuAdj : E u v →
      (PlexNonNeighboursIn E (P \ {u, v}) u).card + 1 ≤ k := by
    intro _
    have hsub : PlexNonNeighboursIn E (P \ {u, v}) u ⊆ (PlexMissing E P u).erase u := by
      intro w hw
      simp only [PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_sdiff] at hw
      obtain ⟨⟨hwP, hwNotPair⟩, hwNon⟩ := hw
      have hwNe : w ≠ u := by
        intro h
        apply hwNotPair
        simp [h]
      simp only [Finset.mem_erase, PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      exact ⟨hwNe, hwP, hwNon⟩
    have hcard := Finset.card_le_card hsub
    have herase := Finset.card_erase_add_one huM
    have hMu := hplex u hu
    omega
  have hAvAdj : E u v →
      (PlexNonNeighboursIn E (P \ {u, v}) v).card + 1 ≤ k := by
    intro _
    have hsub : PlexNonNeighboursIn E (P \ {u, v}) v ⊆ (PlexMissing E P v).erase v := by
      intro w hw
      simp only [PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_sdiff] at hw
      obtain ⟨⟨hwP, hwNotPair⟩, hwNon⟩ := hw
      have hwNe : w ≠ v := by
        intro h
        apply hwNotPair
        simp [h]
      simp only [Finset.mem_erase, PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      exact ⟨hwNe, hwP, hwNon⟩
    have hcard := Finset.card_le_card hsub
    have herase := Finset.card_erase_add_one hvM
    have hMv := hplex v hv
    omega
  have hAuNon : ¬ E u v →
      (PlexNonNeighboursIn E (P \ {u, v}) u).card + 2 ≤ k := by
    intro hnon
    have hpairM : ({u, v} : Finset α) ⊆ PlexMissing E P u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨hu, hirr _⟩
      · exact ⟨hv, hnon⟩
    have hsub : PlexNonNeighboursIn E (P \ {u, v}) u ⊆
        PlexMissing E P u \ {u, v} := by
      intro w hw
      simp only [PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_sdiff] at hw
      simp only [Finset.mem_sdiff, PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      exact ⟨⟨hw.1.1, hw.2⟩, hw.1.2⟩
    have hcard := Finset.card_le_card hsub
    have hdiff := Finset.card_sdiff_of_subset hpairM
    rw [Finset.card_pair hne] at hdiff
    have hle := Finset.card_le_card hpairM
    rw [Finset.card_pair hne] at hle
    have hMu := hplex u hu
    omega
  have hAvNon : ¬ E u v →
      (PlexNonNeighboursIn E (P \ {u, v}) v).card + 2 ≤ k := by
    intro hnon
    have hnonvu : ¬ E v u := fun h => hnon (hsym v u h)
    have hpairM : ({u, v} : Finset α) ⊆ PlexMissing E P v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨hu, hnonvu⟩
      · exact ⟨hv, hirr _⟩
    have hsub : PlexNonNeighboursIn E (P \ {u, v}) v ⊆
        PlexMissing E P v \ {u, v} := by
      intro w hw
      simp only [PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_sdiff] at hw
      simp only [Finset.mem_sdiff, PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      exact ⟨⟨hw.1.1, hw.2⟩, hw.1.2⟩
    have hcard := Finset.card_le_card hsub
    have hdiff := Finset.card_sdiff_of_subset hpairM
    rw [Finset.card_pair hne] at hdiff
    have hle := Finset.card_le_card hpairM
    rw [Finset.card_pair hne] at hle
    have hMv := hplex v hv
    omega
  have hCommonEq : PlexCommon E P u v =
      (P \ {u, v}) \
        (PlexNonNeighboursIn E (P \ {u, v}) u ∪
          PlexNonNeighboursIn E (P \ {u, v}) v) := by
    ext w
    simp only [PlexCommon, PlexNonNeighboursIn, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_union]
    constructor
    · rintro ⟨hw, huw, hvw⟩
      have hneU : w ≠ u := by
        rintro rfl
        exact hirr _ huw
      have hneV : w ≠ v := by
        rintro rfl
        exact hirr _ hvw
      refine ⟨⟨hw, by simp [hneU, hneV]⟩, ?_⟩
      rintro (h | h)
      · exact h.2 huw
      · exact h.2 hvw
    · rintro ⟨⟨hw, hwNotPair⟩, hnot⟩
      have huw : E u w := by
        by_contra hc
        apply hnot
        left
        exact ⟨⟨hw, hwNotPair⟩, hc⟩
      have hvw : E v w := by
        by_contra hc
        apply hnot
        right
        exact ⟨⟨hw, hwNotPair⟩, hc⟩
      exact ⟨hw, huw, hvw⟩
  have hunionSub : PlexNonNeighboursIn E (P \ {u, v}) u ∪
      PlexNonNeighboursIn E (P \ {u, v}) v ⊆ P \ {u, v} := by
    apply Finset.union_subset
    · intro w hw
      simp only [PlexNonNeighboursIn, Finset.mem_filter] at hw
      exact hw.1
    · intro w hw
      simp only [PlexNonNeighboursIn, Finset.mem_filter] at hw
      exact hw.1
  have hcommonInt : ((PlexCommon E P u v).card : ℤ) =
      ((P \ {u, v}).card : ℤ) -
        ((PlexNonNeighboursIn E (P \ {u, v}) u ∪
          PlexNonNeighboursIn E (P \ {u, v}) v).card : ℤ) := by
    have hEqNat : (PlexCommon E P u v).card =
        (P \ {u, v}).card -
          (PlexNonNeighboursIn E (P \ {u, v}) u ∪
            PlexNonNeighboursIn E (P \ {u, v}) v).card := by
      rw [hCommonEq]
      exact Finset.card_sdiff_of_subset hunionSub
    have hleNat := Finset.card_le_card hunionSub
    omega
  have hunionLe := Finset.card_union_le (PlexNonNeighboursIn E (P \ {u, v}) u)
    (PlexNonNeighboursIn E (P \ {u, v}) v)
  have hOInt : ((P \ {u, v}).card : ℤ) + 2 = (P.card : ℤ) := by
    exact_mod_cast hOcard
  have hlInt : (l : ℤ) ≤ (P.card : ℤ) := by
    exact_mod_cast hl
  constructor
  · intro hadj
    have hAu : ((PlexNonNeighboursIn E (P \ {u, v}) u).card : ℤ) + 1 ≤ (k : ℤ) := by
      exact_mod_cast hAuAdj hadj
    have hAv : ((PlexNonNeighboursIn E (P \ {u, v}) v).card : ℤ) + 1 ≤ (k : ℤ) := by
      exact_mod_cast hAvAdj hadj
    have hunionInt :
        ((PlexNonNeighboursIn E (P \ {u, v}) u ∪
          PlexNonNeighboursIn E (P \ {u, v}) v).card : ℤ) ≤
          ((PlexNonNeighboursIn E (P \ {u, v}) u).card : ℤ) +
            ((PlexNonNeighboursIn E (P \ {u, v}) v).card : ℤ) := by
      exact_mod_cast hunionLe
    omega
  · intro hnon
    have hAu : ((PlexNonNeighboursIn E (P \ {u, v}) u).card : ℤ) + 2 ≤ (k : ℤ) := by
      exact_mod_cast hAuNon hnon
    have hAv : ((PlexNonNeighboursIn E (P \ {u, v}) v).card : ℤ) + 2 ≤ (k : ℤ) := by
      exact_mod_cast hAvNon hnon
    have hunionInt :
        ((PlexNonNeighboursIn E (P \ {u, v}) u ∪
          PlexNonNeighboursIn E (P \ {u, v}) v).card : ℤ) ≤
          ((PlexNonNeighboursIn E (P \ {u, v}) u).card : ℤ) +
            ((PlexNonNeighboursIn E (P \ {u, v}) v).card : ℤ) := by
      exact_mod_cast hunionLe
    omega

def claim_1 : Prop :=
  ∀ {α : Type} [DecidableEq α] (E : α → α → Prop) (k : ℕ) (P Q : Finset α),
    (∀ a b, E a b → E b a) → (∀ a, ¬ E a a) → 0 < k →
    P ⊆ Q → IsKPlex E k Q → IsKPlex E k P

def claim_2 : Prop :=
  (∀ {α : Type} [DecidableEq α] (E : α → α → Prop),
    (∀ a b, E a b → E b a) → (∀ a, ¬ E a a) →
    ∀ (k : ℕ), 0 < k → ∀ (P : Finset α),
      IsKPlex E k P → 2 * k - 1 ≤ P.card →
      PlexDiam2 E P ∧ PlexConnected E P) ∧
  (∀ (k : ℕ), 2 ≤ k →
    ∃ E : (Bool × Fin (k - 1)) → (Bool × Fin (k - 1)) → Prop,
    ∃ P : Finset (Bool × Fin (k - 1)),
      (∀ a b, E a b → E b a) ∧ (∀ a, ¬ E a a) ∧
      P.card = 2 * k - 2 ∧ IsKPlex E k P ∧ ¬ PlexConnected E P)

def claim_3 : Prop :=
  ∀ {α : Type} [DecidableEq α] (E Prec : α → α → Prop)
    (V P : Finset α) (vi : α) (k : ℕ),
    (∀ a b, E a b → E b a) → (∀ a, ¬ E a a) →
    (∀ a, ¬ Prec a a) →
    (∀ a b c, Prec a b → Prec b c → Prec a c) →
    (∀ a b, a ≠ b → Prec a b ∨ Prec b a) →
    P ⊆ V → IsKPlex E k P → 0 < k → 2 * k - 1 ≤ P.card →
    IsLeaded Prec vi P →
    P ⊆ insert vi (PlexSucc1 E Prec V vi ∪ PlexSucc2 E Prec V vi) ∧
    (P ∩ PlexSucc2 E Prec V vi).card ≤ k - 1

def claim_4 : Prop :=
  ∀ {α : Type} [DecidableEq α] (E : α → α → Prop) (k l : ℕ) (P : Finset α)
    (u v : α),
    (∀ a b, E a b → E b a) → (∀ a, ¬ E a a) →
    0 < k → IsKPlex E k P → u ∈ P → v ∈ P → u ≠ v → l ≤ P.card →
    (E u v → (l : ℤ) - 2 * (k : ℤ) ≤ (PlexCommon E P u v).card) ∧
    (¬ E u v → (l : ℤ) - 2 * (k : ℤ) + 2 ≤ (PlexCommon E P u v).card)

def claim_5 : Prop :=
  ∀ {α : Type} [DecidableEq α] (E Prec : α → α → Prop)
    (V : Finset α) (vi u : α) (k l : ℕ),
    (∀ a b, E a b → E b a) → (∀ a, ¬ E a a) →
    (∀ a, ¬ Prec a a) → (∀ a b c, Prec a b → Prec b c → Prec a c) →
    (∀ a b, a ≠ b → Prec a b ∨ Prec b a) → vi ∈ V → 0 < k →
    ((u ∈ PlexSucc1 E Prec V vi ∧
      ((PlexCommon E (insert vi (PlexSucc1 E Prec V vi ∪ PlexSucc2 E Prec V vi))
        u vi).card : ℤ) < (l : ℤ) - 2 * (k : ℤ)) ∨
     (u ∈ PlexSucc2 E Prec V vi ∧
      ((PlexCommon E (insert vi (PlexSucc1 E Prec V vi ∪ PlexSucc2 E Prec V vi))
        u vi).card : ℤ) < (l : ℤ) - 2 * (k : ℤ) + 2)) →
    ∀ (P : Finset α),
      P ⊆ insert vi (PlexSucc1 E Prec V vi ∪ PlexSucc2 E Prec V vi) →
      vi ∈ P → IsKPlex E k P → l ≤ P.card → u ∉ P

def claim_6 : Prop :=
  ∀ {α : Type} [DecidableEq α] (E Prec : α → α → Prop)
    (V : Finset α) (vi : α) (S : Finset α) (k l : ℕ),
    (∀ a b, E a b → E b a) → (∀ a, ¬ E a a) →
    (∀ a, ¬ Prec a a) →
    (∀ a b c, Prec a b → Prec b c → Prec a c) →
    (∀ a b, a ≠ b → Prec a b ∨ Prec b a) →
    vi ∈ V → 0 < k →
    S ⊆ PlexSucc2 E Prec V vi → S.card ≤ k - 1 →
    ∀ (u v : α), u ∈ S → v ∈ S → u ≠ v →
    ((E u v ∧ ((PlexCommon E (PlexSucc1 E Prec V vi) u v).card : ℤ) <
      (l : ℤ) - 2 * (k : ℤ) - max ((k : ℤ) - 3) 0) ∨
     (¬ E u v ∧ ((PlexCommon E (PlexSucc1 E Prec V vi) u v).card : ℤ) <
      (l : ℤ) - 2 * (k : ℤ) + 2 - max ((k : ℤ) - 3) 0)) →
    ∀ (P : Finset α),
      P ⊆ V →
      IsKPlex E k P →
      IsLeaded Prec vi P →
      (∀ Q : Finset α, P ⊆ Q → Q ⊆ V →
        (∀ x ∈ Q, x = vi ∨ Prec vi x) → IsKPlex E k Q → Q ⊆ P) →
      insert vi S ⊆ P →
      l ≤ P.card → False

theorem prove_claim_1 : claim_1 := by
  intro α _ E k P Q _ _ _ hPQ hQ v hv
  have hvQ : v ∈ Q := hPQ hv
  have hsub : PlexMissing E P v ⊆ PlexMissing E Q v := by
    intro x hx
    simp only [PlexMissing, PlexNonNeighboursIn, Finset.mem_filter] at hx ⊢
    exact ⟨hPQ hx.1, hx.2⟩
  exact le_trans (Finset.card_le_card hsub) (hQ v hvQ)

theorem prove_claim_2 : claim_2 := by
  classical
  refine ⟨?_, ?_⟩
  · intro α _ E hsym hirr k hk P hplex hsize
    have hdiam := auxPlexDiam2OfLarge hsym hirr hk hplex hsize
    exact ⟨hdiam, auxPlexConnectedOfDiam2 hdiam⟩
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨fun a b => a.1 = b.1 ∧ a.2 ≠ b.2, Finset.univ, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b h
      exact ⟨h.1.symm, fun h2 => h.2 h2.symm⟩
    · intro a h
      exact h.2 rfl
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega
    · intro a _
      have hNbEq : PlexCommon (fun x y : Bool × Fin (m + 2 - 1) => x.1 = y.1 ∧ x.2 ≠ y.2)
          Finset.univ a a =
          {a.1} ×ˢ (Finset.univ.erase a.2) := by
        ext b
        simp only [PlexCommon, Finset.mem_filter, Finset.mem_univ, true_and, and_self,
          Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
        simp only [and_true, eq_comm, ne_comm]
      have hNbCard : (PlexCommon (fun x y : Bool × Fin (m + 2 - 1) => x.1 = y.1 ∧ x.2 ≠ y.2)
          Finset.univ a a).card = m := by
        rw [hNbEq, Finset.card_product, Finset.card_singleton,
          Finset.card_erase_of_mem (Finset.mem_univ a.2), Finset.card_univ, Fintype.card_fin]
        omega
      have htotal : (Finset.univ : Finset (Bool × Fin (m + 2 - 1))).card = 2 * (m + 1) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        omega
      have hMissEq : PlexMissing (fun x y : Bool × Fin (m + 2 - 1) => x.1 = y.1 ∧ x.2 ≠ y.2)
          Finset.univ a =
          Finset.univ \ PlexCommon (fun x y : Bool × Fin (m + 2 - 1) => x.1 = y.1 ∧ x.2 ≠ y.2)
            Finset.univ a a := by
        ext b
        simp only [PlexMissing, PlexNonNeighboursIn, PlexCommon, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hmisscard : (PlexMissing (fun x y : Bool × Fin (m + 2 - 1) => x.1 = y.1 ∧ x.2 ≠ y.2)
          Finset.univ a).card = m + 2 := by
        rw [hMissEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), htotal, hNbCard]
        omega
      omega
    · intro hconn
      have hpath := hconn (false, ⟨0, by omega⟩) (Finset.mem_univ _)
        (true, ⟨0, by omega⟩) (Finset.mem_univ _)
      have hpres : ∀ {a b : Bool × Fin (m + 2 - 1)},
          Relation.ReflTransGen
            (fun x y => x ∈ Finset.univ ∧ y ∈ Finset.univ ∧ (x.1 = y.1 ∧ x.2 ≠ y.2)) a b →
          a.1 = b.1 := by
        intro a b h
        induction h with
        | refl => rfl
        | tail _ hbc ih => exact ih.trans hbc.2.2.1
      have hEq := hpres hpath
      simp at hEq

theorem prove_claim_3 : claim_3 := by
  classical
  intro α _ E Prec V P vi k hsym hirr _ _ _ hPV hplex hk hsize hlead
  have hviP : vi ∈ P := hlead.1
  constructor
  · intro x hxP
    have hxV : x ∈ V := hPV hxP
    by_cases hxeq : x = vi
    · subst hxeq
      simp
    · have hleadx : Prec vi x := hlead.2 x hxP hxeq
      by_cases hadj : E vi x
      · have hx1 : x ∈ PlexSucc1 E Prec V vi := by
          simp [PlexSucc1, hxV, hleadx, hadj]
        simp only [Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl hx1)
      · obtain ⟨w, hwP, huw, hwv⟩ :=
          auxPlexCommonNeighbor hsym hirr hplex hviP hxP (fun h => hxeq h.symm) hadj hk hsize
        have hx2 : x ∈ PlexSucc2 E Prec V vi := by
          simp only [PlexSucc2, Finset.mem_filter]
          exact ⟨hxV, hleadx, hxeq, hadj, ⟨w, hPV hwP, huw, hwv⟩⟩
        simp only [Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr hx2)
  · have hviM : vi ∈ PlexMissing E P vi := by
      simp [PlexMissing, PlexNonNeighboursIn, hirr _, hviP]
    have hsub : P ∩ PlexSucc2 E Prec V vi ⊆ (PlexMissing E P vi).erase vi := by
      intro x hx
      simp only [Finset.mem_inter] at hx
      obtain ⟨hxP, hx2⟩ := hx
      simp only [PlexSucc2, Finset.mem_filter] at hx2
      obtain ⟨_, _, hxne, hxnon, _⟩ := hx2
      simp only [Finset.mem_erase, PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
      exact ⟨hxne, hxP, hxnon⟩
    have hcard := Finset.card_le_card hsub
    have herase := Finset.card_erase_add_one hviM
    have hM := hplex vi hviP
    omega

theorem prove_claim_4 : claim_4 := by
  intro α _ E k l P u v hsym hirr _ hplex hu hv hne hl
  exact auxPlexCommonLower hsym hirr hplex hu hv hne hl

theorem prove_claim_5 : claim_5 := by
  classical
  intro α _ E Prec V vi u k l hsym hirr _ _ _ _ _ hcase P hPVi hviP hplex hl huP
  have hsubCommon : PlexCommon E P u vi ⊆
      PlexCommon E (insert vi (PlexSucc1 E Prec V vi ∪ PlexSucc2 E Prec V vi)) u vi := by
    intro w hw
    simp only [PlexCommon, Finset.mem_filter] at hw ⊢
    exact ⟨hPVi hw.1, hw.2⟩
  have hcardInt : ((PlexCommon E P u vi).card : ℤ) ≤
      ((PlexCommon E (insert vi (PlexSucc1 E Prec V vi ∪ PlexSucc2 E Prec V vi))
        u vi).card : ℤ) := by
    exact_mod_cast Finset.card_le_card hsubCommon
  rcases hcase with ⟨huS, hlt⟩ | ⟨huS, hlt⟩
  · have hEviU : E vi u := by
      simp only [PlexSucc1, Finset.mem_filter] at huS
      exact huS.2.2
    have hne : u ≠ vi := by
      intro h
      subst h
      exact hirr _ hEviU
    have hEuvi : E u vi := hsym vi u hEviU
    have hlow := (auxPlexCommonLower hsym hirr hplex huP hviP hne hl).1 hEuvi
    omega
  · have hu2 := huS
    simp only [PlexSucc2, Finset.mem_filter] at hu2
    obtain ⟨_, _, hne, hnonviu, _⟩ := hu2
    have hnonuvi : ¬ E u vi := fun h => hnonviu (hsym u vi h)
    have hlow := (auxPlexCommonLower hsym hirr hplex huP hviP hne hl).2 hnonuvi
    omega

theorem prove_claim_6 : claim_6 := by
  classical
  intro α _ E Prec V vi S k l hsym hirr _ _ _ _hviV _hk hSsub _hScard
    u v huS hvS hne hcase P hPV hplex hlead _hmax hseedP hl
  have hviP : vi ∈ P := hlead.1
  have huP : u ∈ P := hseedP (Finset.mem_insert_of_mem huS)
  have hvP : v ∈ P := hseedP (Finset.mem_insert_of_mem hvS)
  have hu2mem := hSsub huS
  have hv2mem := hSsub hvS
  simp only [PlexSucc2, Finset.mem_filter] at hu2mem hv2mem
  obtain ⟨_, _, huNeVi, huNonViU, _⟩ := hu2mem
  obtain ⟨_, _, hvNeVi, hvNonViU, _⟩ := hv2mem
  have hviNeU : vi ≠ u := fun h => huNeVi h.symm
  have hviNeV : vi ≠ v := fun h => hvNeVi h.symm
  have huNonUVi : ¬ E u vi := fun h => huNonViU (hsym u vi h)
  have htripleSub : ({vi, u, v} : Finset α) ⊆ PlexMissing E P vi := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨hviP, hirr _⟩
    · exact ⟨huP, huNonViU⟩
    · exact ⟨hvP, hvNonViU⟩
  have hviNotPair : vi ∉ ({u, v} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hviNeU, hviNeV⟩
  have hcardInsert := Finset.card_insert_of_notMem hviNotPair
  rw [Finset.card_pair hne] at hcardInsert
  have htripleCard : ({vi, u, v} : Finset α).card = 3 := by omega
  have hdiffNat :
      (PlexMissing E P vi \ {vi, u, v}).card + 3 = (PlexMissing E P vi).card := by
    have h := Finset.card_sdiff_of_subset htripleSub
    rw [htripleCard] at h
    have hle := Finset.card_le_card htripleSub
    rw [htripleCard] at hle
    omega
  have hCommonSub : PlexCommon E P u v ⊆
      (PlexMissing E P vi \ {vi, u, v}) ∪
        PlexCommon E (PlexSucc1 E Prec V vi) u v := by
    intro w hw
    simp only [PlexCommon, Finset.mem_filter] at hw
    obtain ⟨hwP, huw, hvw⟩ := hw
    simp only [Finset.mem_union]
    by_cases hviw : E vi w
    · right
      have hwNeVi : w ≠ vi := by
        rintro rfl
        exact hirr _ hviw
      have hwSucc1 : w ∈ PlexSucc1 E Prec V vi := by
        simp only [PlexSucc1, Finset.mem_filter]
        exact ⟨hPV hwP, hlead.2 w hwP hwNeVi, hviw⟩
      simp only [PlexCommon, Finset.mem_filter]
      exact ⟨hwSucc1, huw, hvw⟩
    · left
      have hwNeVi : w ≠ vi := by
        rintro rfl
        exact huNonUVi huw
      have hwNeU : w ≠ u := by
        rintro rfl
        exact hirr _ huw
      have hwNeV : w ≠ v := by
        rintro rfl
        exact hirr _ hvw
      simp only [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · simp only [PlexMissing, PlexNonNeighboursIn, Finset.mem_filter]
        exact ⟨hwP, hviw⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hwNeVi, hwNeU, hwNeV⟩
  have hupperNat : (PlexCommon E P u v).card ≤
      (PlexMissing E P vi \ {vi, u, v}).card +
        (PlexCommon E (PlexSucc1 E Prec V vi) u v).card :=
    le_trans (Finset.card_le_card hCommonSub) (Finset.card_union_le _ _)
  have hupperInt : ((PlexCommon E P u v).card : ℤ) ≤
      ((PlexMissing E P vi \ {vi, u, v}).card : ℤ) +
        ((PlexCommon E (PlexSucc1 E Prec V vi) u v).card : ℤ) := by
    exact_mod_cast hupperNat
  have hdiffInt : ((PlexMissing E P vi \ {vi, u, v}).card : ℤ) + 3 =
      ((PlexMissing E P vi).card : ℤ) := by
    exact_mod_cast hdiffNat
  have hMInt : ((PlexMissing E P vi).card : ℤ) ≤ (k : ℤ) := by
    exact_mod_cast hplex vi hviP
  have hlowPair := auxPlexCommonLower hsym hirr hplex huP hvP hne hl
  rcases hcase with ⟨hadj, hlt⟩ | ⟨hnon, hlt⟩
  · have hlow := hlowPair.1 hadj
    omega
  · have hlow := hlowPair.2 hnon
    omega

end Audit.A2755
