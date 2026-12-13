import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3322

open SimpleGraph Finset

/-! Core definitions for 1602.00291v1 -/

noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (v : V) : ℕ :=
  Sym2.lift ⟨fun u w => min (G.dist u v) (G.dist w v), fun _ _ => min_comm _ _⟩ e

@[simp]
lemma edgeDist_mk {V : Type*} (G : SimpleGraph V) (u w v : V) :
    edgeDist G s(u, w) v = min (G.dist u v) (G.dist w v) := rfl

def IsMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ x y : V, x ≠ y → ∃ w ∈ S, G.dist w x ≠ G.dist w y

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDist G e₁ w ≠ edgeDist G e₂ w

noncomputable def metricDim {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G S}

noncomputable def edgeMetricDim {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def IsEdgeMetricBasis {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsEdgeMetricGenerator G S ∧ S.card = edgeMetricDim G

/-! Standard graph families used in the paper -/

def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj u v := match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (cycleGraph n).Adj i j
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

instance (n : ℕ) : DecidableRel (wheelGraph n).Adj := fun u v => by
  cases u <;> cases v <;> unfold wheelGraph <;> dsimp <;> infer_instance

def fanGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj u v := match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (pathGraph n).Adj i j
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

instance (n : ℕ) : DecidableRel (fanGraph n).Adj := fun u v => by
  cases u <;> cases v <;> unfold fanGraph <;> dsimp <;> infer_instance

def hypercubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card = 1
  symm := ⟨fun u v h => by
    convert h using 2
    ext i
    simp [ne_comm]⟩
  loopless := ⟨fun u => by simp⟩

/-! General helper lemmas for metricDim and edgeMetricDim -/

lemma edgeDist_eq_zero_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {e : Sym2 V} {v : V} : edgeDist G e v = 0 ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ u w =>
    simp only [edgeDist_mk, Sym2.mem_iff]
    constructor
    · intro h
      by_cases hu : G.dist u v = 0
      · exact Or.inl ((hG.dist_eq_zero_iff).mp hu).symm
      · have hw : G.dist w v = 0 := by omega
        exact Or.inr ((hG.dist_eq_zero_iff).mp hw).symm
    · rintro (rfl | rfl) <;> simp

lemma edgeDist_le_dist_left {V : Type*} (G : SimpleGraph V) (u w v : V) :
    edgeDist G s(u, w) v ≤ G.dist u v := min_le_left _ _

lemma edgeDist_le_dist_right {V : Type*} (G : SimpleGraph V) (u w v : V) :
    edgeDist G s(u, w) v ≤ G.dist w v := min_le_right _ _

lemma edgeDist_incident_vals {V : Type*} {G : SimpleGraph V} (_hG : G.Connected)
    {u w : V} (hadj : G.Adj u w) (v : V) :
    edgeDist G s(u, w) v = G.dist u v ∨ edgeDist G s(u, w) v = G.dist u v - 1 := by
  have hdiff := hadj.diff_dist_adj (u := v)
  rw [G.dist_comm (u := v) (v := w), G.dist_comm (u := v) (v := u)] at hdiff
  simp only [edgeDist_mk]
  rcases hdiff with h | h | h <;> omega

lemma univ_isMetricGenerator {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : IsMetricGenerator G Finset.univ := by
  haveI : Nonempty V := hG.nonempty
  refine ⟨Finset.univ_nonempty, fun x y hxy => ⟨x, Finset.mem_univ x, ?_⟩⟩
  rw [G.dist_self]
  exact (hG.pos_dist_of_ne hxy).ne

lemma univ_isEdgeMetricGenerator {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : IsEdgeMetricGenerator G Finset.univ := by
  haveI : Nonempty V := hG.nonempty
  refine ⟨Finset.univ_nonempty, fun e₁ he₁ e₂ _ hne => ?_⟩
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have h1ne : u₁ ≠ v₁ := G.ne_of_adj he₁
      by_cases hu : u₁ ∈ s(u₂, v₂)
      · have hv : v₁ ∉ s(u₂, v₂) := by
          intro hv
          apply hne
          rw [Sym2.mem_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact False.elim (h1ne rfl)
          · rfl
          · exact Sym2.eq_swap
          · exact False.elim (h1ne rfl)
        refine ⟨v₁, Finset.mem_univ _, ?_⟩
        have hz : edgeDist G s(u₁, v₁) v₁ = 0 := (edgeDist_eq_zero_iff hG).mpr (by simp)
        rw [hz]
        intro h0
        exact hv ((edgeDist_eq_zero_iff hG).mp h0.symm)
      · refine ⟨u₁, Finset.mem_univ _, ?_⟩
        have hz : edgeDist G s(u₁, v₁) u₁ = 0 := (edgeDist_eq_zero_iff hG).mpr (by simp)
        rw [hz]
        intro h0
        exact hu ((edgeDist_eq_zero_iff hG).mp h0.symm)

lemma metricDim_le {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsMetricGenerator G S) : metricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

lemma edgeMetricDim_le {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsEdgeMetricGenerator G S) : edgeMetricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

lemma exists_metricBasis {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ S : Finset V, S.card = metricDim G ∧ IsMetricGenerator G S := by
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G S}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, rfl, univ_isMetricGenerator hG⟩
  exact Nat.sInf_mem hne

lemma exists_edgeMetricBasis {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ S : Finset V, IsEdgeMetricBasis G S := by
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, rfl, univ_isEdgeMetricGenerator hG⟩
  obtain ⟨S, hcard, hgen⟩ := Nat.sInf_mem hne
  exact ⟨S, hgen, hcard⟩

lemma le_metricDim {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hk : ∀ S : Finset V, IsMetricGenerator G S → k ≤ S.card) : k ≤ metricDim G := by
  obtain ⟨S, hcard, hgen⟩ := exists_metricBasis hG
  rw [← hcard]
  exact hk S hgen

lemma le_edgeMetricDim {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hk : ∀ S : Finset V, IsEdgeMetricGenerator G S → k ≤ S.card) : k ≤ edgeMetricDim G := by
  obtain ⟨S, hgen, hcard⟩ := exists_edgeMetricBasis hG
  rw [← hcard]
  exact hk S hgen

lemma one_le_metricDim {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ metricDim G :=
  le_metricDim hG fun _ hS => Finset.Nonempty.card_pos hS.1

lemma one_le_edgeMetricDim {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ edgeMetricDim G :=
  le_edgeMetricDim hG fun _ hS => Finset.Nonempty.card_pos hS.1

lemma erase_isEdgeMetricGenerator {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    IsEdgeMetricGenerator G (Finset.univ.erase v) := by
  refine ⟨?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hc : (Finset.univ.erase v).card = 0 := by rw [h]; rfl
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hc
    omega
  · induction e₁ using Sym2.ind with
    | _ u₁ w₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ w₂ =>
        have h1ne : u₁ ≠ w₁ := G.ne_of_adj he₁
        have h2ne : u₂ ≠ w₂ := G.ne_of_adj he₂
        by_cases h1 : u₁ ≠ v ∧ u₁ ∉ s(u₂, w₂)
        · refine ⟨u₁, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ _⟩, ?_⟩
          have hz : edgeDist G s(u₁, w₁) u₁ = 0 := (edgeDist_eq_zero_iff hG).mpr (by simp)
          rw [hz]
          intro h0; exact h1.2 ((edgeDist_eq_zero_iff hG).mp h0.symm)
        · by_cases h2 : w₁ ≠ v ∧ w₁ ∉ s(u₂, w₂)
          · refine ⟨w₁, Finset.mem_erase.mpr ⟨h2.1, Finset.mem_univ _⟩, ?_⟩
            have hz : edgeDist G s(u₁, w₁) w₁ = 0 := (edgeDist_eq_zero_iff hG).mpr (by simp)
            rw [hz]
            intro h0; exact h2.2 ((edgeDist_eq_zero_iff hG).mp h0.symm)
          · by_cases h3 : u₂ ≠ v ∧ u₂ ∉ s(u₁, w₁)
            · refine ⟨u₂, Finset.mem_erase.mpr ⟨h3.1, Finset.mem_univ _⟩, ?_⟩
              have hz : edgeDist G s(u₂, w₂) u₂ = 0 := (edgeDist_eq_zero_iff hG).mpr (by simp)
              rw [hz]
              intro h0; exact h3.2 ((edgeDist_eq_zero_iff hG).mp h0)
            · by_cases h4 : w₂ ≠ v ∧ w₂ ∉ s(u₁, w₁)
              · refine ⟨w₂, Finset.mem_erase.mpr ⟨h4.1, Finset.mem_univ _⟩, ?_⟩
                have hz : edgeDist G s(u₂, w₂) w₂ = 0 := (edgeDist_eq_zero_iff hG).mpr (by simp)
                rw [hz]
                intro h0; exact h4.2 ((edgeDist_eq_zero_iff hG).mp h0)
              · exfalso
                simp only [not_and, not_not, Sym2.mem_iff] at h1 h2 h3 h4
                apply hne
                by_cases hu1 : u₁ = v
                · subst hu1
                  have hw1 : w₁ = u₂ ∨ w₁ = w₂ := h2 h1ne.symm
                  rcases hw1 with rfl | rfl
                  · have : w₂ = u₁ ∨ w₂ = w₁ := by
                      by_cases h : w₂ = u₁
                      · exact Or.inl h
                      · exact h4 h
                    rcases this with rfl | h
                    · exact Sym2.eq_swap
                    · exact False.elim (h2ne h.symm)
                  · have : u₂ = u₁ ∨ u₂ = w₁ := by
                      by_cases h : u₂ = u₁
                      · exact Or.inl h
                      · exact h3 h
                    rcases this with rfl | h
                    · rfl
                    · exact False.elim (h2ne h)
                · have hu1' := h1 hu1
                  by_cases hw1 : w₁ = v
                  · subst hw1
                    rcases hu1' with rfl | rfl
                    · have : w₂ = u₁ ∨ w₂ = w₁ := by
                        by_cases h : w₂ = w₁
                        · exact Or.inr h
                        · exact h4 h
                      rcases this with h | rfl
                      · exact False.elim (h2ne h.symm)
                      · rfl
                    · have : u₂ = u₁ ∨ u₂ = w₁ := by
                        by_cases h : u₂ = w₁
                        · exact Or.inr h
                        · exact h3 h
                      rcases this with h | rfl
                      · exact False.elim (h2ne h)
                      · exact Sym2.eq_swap
                  · have hw1' := h2 hw1
                    rcases hu1' with rfl | rfl <;> rcases hw1' with rfl | rfl
                    · exact False.elim (h1ne rfl)
                    · rfl
                    · exact Sym2.eq_swap
                    · exact False.elim (h1ne rfl)

lemma edgeMetricDim_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    edgeMetricDim G ≤ Fintype.card V - 1 := by
  obtain ⟨v⟩ := hG.nonempty
  have h := edgeMetricDim_le (erase_isEdgeMetricGenerator hG hcard v)
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h
  exact h

lemma iso_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u v : V) : H.dist (f u) (f v) = G.dist u v := by
  have h1 : H.edist (f u) (f v) ≤ G.edist u v := by
    rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact sInf_le ⟨w.map f.toHom, by simp⟩
  have h2 : G.edist u v ≤ H.edist (f u) (f v) := by
    rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    let hmap : G.Walk u v := (w.map f.symm.toHom).copy (f.symm_apply_apply u) (f.symm_apply_apply v)
    exact sInf_le ⟨hmap, by simp [hmap]⟩
  have heq : H.edist (f u) (f v) = G.edist u v := le_antisymm h1 h2
  simp [SimpleGraph.dist, heq]

lemma iso_edgeDist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (e : Sym2 V) (v : V) :
    edgeDist H (Sym2.map f e) (f v) = edgeDist G e v := by
  induction e using Sym2.ind with
  | _ u w => simp [edgeDist_mk, iso_dist f]

lemma iso_edgeMetricDim {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    edgeMetricDim G = edgeMetricDim H := by
  have hset : {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S} =
              {k : ℕ | ∃ S : Finset W, S.card = k ∧ IsEdgeMetricGenerator H S} := by
    ext k
    constructor
    · rintro ⟨S, rfl, hne, hgen⟩
      refine ⟨S.image f, Finset.card_image_of_injective S f.injective, hne.image f, ?_⟩
      intro e₁ he₁ e₂ he₂ hne'
      let e₁' := Sym2.map f.symm e₁
      let e₂' := Sym2.map f.symm e₂
      have he₁' : e₁' ∈ G.edgeSet := by
        induction e₁ using Sym2.ind with
        | _ a b => exact (f.symm.map_rel_iff).mpr he₁
      have he₂' : e₂' ∈ G.edgeSet := by
        induction e₂ using Sym2.ind with
        | _ a b => exact (f.symm.map_rel_iff).mpr he₂
      have hne'' : e₁' ≠ e₂' := by
        intro heq
        apply hne'
        have := congrArg (Sym2.map f) heq
        simp only [e₁', e₂', Sym2.map_map, Function.comp_def, RelIso.apply_symm_apply,
          Sym2.map_id'] at this
        exact this
      obtain ⟨w, hw, hdw⟩ := hgen e₁' he₁' e₂' he₂' hne''
      refine ⟨f w, Finset.mem_image_of_mem f hw, ?_⟩
      have h1 : Sym2.map f e₁' = e₁ := by
        simp [e₁', Sym2.map_map, Function.comp_def]
      have h2 : Sym2.map f e₂' = e₂ := by
        simp [e₂', Sym2.map_map, Function.comp_def]
      rw [← h1, ← h2, iso_edgeDist f, iso_edgeDist f]
      exact hdw
    · rintro ⟨S, rfl, hne, hgen⟩
      refine ⟨S.image f.symm, Finset.card_image_of_injective S f.symm.injective, hne.image f.symm, ?_⟩
      intro e₁ he₁ e₂ he₂ hne'
      let e₁' := Sym2.map f e₁
      let e₂' := Sym2.map f e₂
      have he₁' : e₁' ∈ H.edgeSet := by
        induction e₁ using Sym2.ind with
        | _ a b => exact f.map_rel_iff.mpr he₁
      have he₂' : e₂' ∈ H.edgeSet := by
        induction e₂ using Sym2.ind with
        | _ a b => exact f.map_rel_iff.mpr he₂
      have hne'' : e₁' ≠ e₂' := by
        intro heq
        apply hne'
        have := congrArg (Sym2.map f.symm) heq
        simp only [e₁', e₂', Sym2.map_map, Function.comp_def, RelIso.symm_apply_apply,
          Sym2.map_id'] at this
        exact this
      obtain ⟨w, hw, hdw⟩ := hgen e₁' he₁' e₂' he₂' hne''
      refine ⟨f.symm w, Finset.mem_image_of_mem f.symm hw, ?_⟩
      have h1 : Sym2.map f.symm e₁' = e₁ := by
        simp [e₁', Sym2.map_map, Function.comp_def]
      have h2 : Sym2.map f.symm e₂' = e₂ := by
        simp [e₂', Sym2.map_map, Function.comp_def]
      rw [← h1, ← h2, iso_edgeDist f.symm, iso_edgeDist f.symm]
      exact hdw
  simp [edgeMetricDim, hset]

/-! Key counting lemma for Propositions 23 and 24 -/

lemma degree_le_two_pow_of_edgeMetricGenerator {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : Finset V} (hS : IsEdgeMetricGenerator G S) (u : V) :
    G.degree u ≤ 2 ^ (S.erase u).card := by
  let f : G.neighborFinset u → ((S.erase u) → Bool) :=
    fun w v => decide (edgeDist G s(u, w.1) v.1 = G.dist u v.1)
  have hinj : Function.Injective f := by
    intro w₁ w₂ hfeq
    by_contra hne
    have hne' : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
    have hadj₁ : G.Adj u w₁.1 := (G.mem_neighborFinset u w₁.1).mp w₁.2
    have hadj₂ : G.Adj u w₂.1 := (G.mem_neighborFinset u w₂.1).mp w₂.2
    have he₁ : s(u, w₁.1) ∈ G.edgeSet := hadj₁
    have he₂ : s(u, w₂.1) ∈ G.edgeSet := hadj₂
    have hne_e : s(u, w₁.1) ≠ s(u, w₂.1) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne' h
      · exact (G.ne_of_adj hadj₂) h
    obtain ⟨v, hvS, hdv⟩ := hS.2 _ he₁ _ he₂ hne_e
    have hvu : v ≠ u := by
      intro rfl
      simp [edgeDist_mk] at hdv
    have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hvu, hvS⟩
    have hbv : f w₁ ⟨v, hv'⟩ = f w₂ ⟨v, hv'⟩ := congrFun hfeq ⟨v, hv'⟩
    simp only [f, decide_eq_decide] at hbv
    have h1 := edgeDist_incident_vals hG hadj₁ v
    have h2 := edgeDist_incident_vals hG hadj₂ v
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hdv (h1.trans h2.symm)
    · have : edgeDist G s(u, w₂.1) v = G.dist u v := hbv.mp h1
      exact hdv (h1.trans this.symm)
    · have : edgeDist G s(u, w₁.1) v = G.dist u v := hbv.mpr h2
      exact hdv (this.trans h2.symm)
    · exact hdv (h1.trans h2.symm)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at hcard
  exact hcard

/-! Section 4 Claims: Propositions 20, 21, 22, 23, 24, 25 and Theorem 26 -/

/-- Proposition 20 (as printed) -/
def claim_17 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → edgeMetricDim G = Fintype.card V - 1 →
    ∀ u v : V, u ≠ v → (G.neighborSet u ∩ G.neighborSet v).Nonempty

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    SimpleGraph.connected_top
  have hed : edgeMetricDim (⊤ : SimpleGraph (Fin 2)) = 1 := by
    apply le_antisymm
    · exact edgeMetricDim_le_card_sub_one hconn (by simp)
    · exact one_le_edgeMetricDim hconn
  have hne : ((⊤ : SimpleGraph (Fin 2)).neighborSet 0 ∩
              (⊤ : SimpleGraph (Fin 2)).neighborSet 1).Nonempty :=
    h (Fin 2) ⊤ hconn (by simpa using hed) 0 1 (by decide)
  obtain ⟨w, hw0, hw1⟩ := hne
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.top_adj] at hw0 hw1
  fin_cases w <;> simp_all

lemma adj_all_of_degree_eq_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hv : G.degree v = Fintype.card V - 1) {w : V} (hw : w ≠ v) : G.Adj v w := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro x hx
    rw [Finset.mem_erase]
    exact ⟨((G.mem_neighborFinset v x).mp hx).ne', Finset.mem_univ x⟩
  have hcard_eq : (G.neighborFinset v).card = (Finset.univ.erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    exact hv
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hwmem : w ∈ G.neighborFinset v := by
    rw [heq]; exact Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
  exact (G.mem_neighborFinset v w).mp hwmem

/-- Proposition 21 -/
def claim_18 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ Fintype.card V → G.Connected →
    (∃ v : V, G.degree v = Fintype.card V - 1) →
    edgeMetricDim G = Fintype.card V - 1 ∨ edgeMetricDim G = Fintype.card V - 2

theorem prove_claim_18 : claim_18 := by
  intro V _ _ G _ hcard hconn ⟨v, hv⟩
  have hupper : edgeMetricDim G ≤ Fintype.card V - 1 :=
    edgeMetricDim_le_card_sub_one hconn hcard
  have hlower : Fintype.card V - 2 ≤ edgeMetricDim G := by
    refine le_edgeMetricDim hconn fun S hS => ?_
    by_contra hlt
    push Not at hlt
    have hcard_compl : 2 ≤ ((Finset.univ.erase v) \ S).card := by
      have h1 : ((Finset.univ.erase v) \ S).card ≥ (Finset.univ.erase v).card - S.card :=
        Finset.le_card_sdiff S (Finset.univ.erase v)
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ.erase v) \ S).card)
    rw [Finset.mem_sdiff, Finset.mem_erase] at hx hy
    have hxv : G.Adj x v := (adj_all_of_degree_eq_card_sub_one hv hx.1.1).symm
    have hyv : G.Adj y v := (adj_all_of_degree_eq_card_sub_one hv hy.1.1).symm
    have hene : s(x, v) ≠ s(y, v) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact hxy rfl
      · exact hy.1.1 h.symm
    obtain ⟨z, hzS, hdz⟩ := hS.2 _ hxv _ hyv hene
    apply hdz
    by_cases hzv : z = v
    · subst hzv; simp [edgeDist_mk]
    · have hzx : z ≠ x := fun h => hx.2 (h ▸ hzS)
      have hzy : z ≠ y := fun h => hy.2 (h ▸ hzS)
      have hdzv : G.dist v z = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (adj_all_of_degree_eq_card_sub_one hv hzv)
      have hdzx : 1 ≤ G.dist x z := hconn.pos_dist_of_ne hzx.symm
      have hdzy : 1 ≤ G.dist y z := hconn.pos_dist_of_ne hzy.symm
      simp only [edgeDist_mk, hdzv]
      omega
  omega

/-- Proposition 22 -/
def claim_19 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    (∃ u v : V, u ≠ v ∧ G.degree u = Fintype.card V - 1 ∧ G.degree v = Fintype.card V - 1) →
    edgeMetricDim G = Fintype.card V - 1

theorem prove_claim_19 : claim_19 := by
  intro V _ _ G _ hconn ⟨u, v, huv, hu, hv⟩
  have hcard : 2 ≤ Fintype.card V := by
    have : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair huv] at this; exact this
  apply le_antisymm (edgeMetricDim_le_card_sub_one hconn hcard)
  refine le_edgeMetricDim hconn fun S hS => ?_
  by_contra hlt
  push Not at hlt
  by_cases huv_in : u ∈ S ∨ v ∈ S
  · have hcase : ∀ w : V, w ∈ S → G.degree w = Fintype.card V - 1 → False := by
      intro w hwS hdegw
      have hcompl : 2 ≤ ((Finset.univ.erase w) \ S).card := by
        have h1 : (Finset.univ \ S).card = Fintype.card V - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        have h2 : (Finset.univ.erase w) \ S = Finset.univ \ S := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => h (heq.symm ▸ hwS), h⟩⟩
        rw [h2, h1]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ.erase w) \ S).card)
      rw [Finset.mem_sdiff, Finset.mem_erase] at hx hy
      have hwx : G.Adj w x := adj_all_of_degree_eq_card_sub_one hdegw hx.1.1
      have hwy : G.Adj w y := adj_all_of_degree_eq_card_sub_one hdegw hy.1.1
      have hene : s(w, x) ≠ s(w, y) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hxy rfl
        · exact hy.1.1 h.symm
      obtain ⟨z, hzS, hdz⟩ := hS.2 _ hwx _ hwy hene
      apply hdz
      by_cases hzw : z = w
      · subst hzw; simp [edgeDist_mk]
      · have hzx : z ≠ x := fun h => hx.2 (h ▸ hzS)
        have hzy : z ≠ y := fun h => hy.2 (h ▸ hzS)
        have hdzw : G.dist w z = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (adj_all_of_degree_eq_card_sub_one hdegw hzw)
        have hdzx : 1 ≤ G.dist x z := hconn.pos_dist_of_ne hzx.symm
        have hdzy : 1 ≤ G.dist y z := hconn.pos_dist_of_ne hzy.symm
        simp only [edgeDist_mk, hdzw]
        omega
    rcases huv_in with huS | hvS
    · exact hcase u huS hu
    · exact hcase v hvS hv
  · push Not at huv_in
    obtain ⟨x, hxS⟩ := hS.1
    have hxu : x ≠ u := fun h => huv_in.1 (h ▸ hxS)
    have hxv : x ≠ v := fun h => huv_in.2 (h ▸ hxS)
    have hadju : G.Adj x u := (adj_all_of_degree_eq_card_sub_one hu hxu).symm
    have hadjv : G.Adj x v := (adj_all_of_degree_eq_card_sub_one hv hxv).symm
    have hene : s(x, u) ≠ s(x, v) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact huv h
      · exact hxv h
    obtain ⟨z, hzS, hdz⟩ := hS.2 _ hadju _ hadjv hene
    apply hdz
    by_cases hzx : z = x
    · subst hzx; simp [edgeDist_mk]
    · have hzu : z ≠ u := fun h => huv_in.1 (h ▸ hzS)
      have hzv : z ≠ v := fun h => huv_in.2 (h ▸ hzS)
      have hduz : G.dist u z = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (adj_all_of_degree_eq_card_sub_one hu hzu)
      have hdvz : G.dist v z = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (adj_all_of_degree_eq_card_sub_one hv hzv)
      simp only [edgeDist_mk, hduz, hdvz]

/-- Proposition 23 -/
def claim_20 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ Fintype.card V → G.Connected →
    ⌈Real.logb 2 (G.maxDegree : ℝ)⌉ ≤ (edgeMetricDim G : ℤ)

theorem prove_claim_20 : claim_20 := by
  intro V _ _ G _ hcard hconn
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  obtain ⟨S, hSgen, hScard⟩ := exists_edgeMetricBasis hconn
  have hpow : G.maxDegree ≤ 2 ^ edgeMetricDim G := by
    rw [hu, ← hScard]
    calc G.degree u ≤ 2 ^ (S.erase u).card :=
          degree_le_two_pow_of_edgeMetricGenerator hconn hSgen u
      _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by omega) (Finset.card_erase_le)
  have hmaxpos : 1 ≤ G.maxDegree := by
    have ⟨v, hv⟩ : ∃ v : V, v ≠ u := by
      by_contra hall; push Not at hall
      have : Fintype.card V ≤ 1 := by
        calc Fintype.card V = (Finset.univ : Finset V).card := rfl
          _ ≤ ({u} : Finset V).card := Finset.card_le_card (fun x _ => by simp [hall x])
          _ = 1 := Finset.card_singleton u
      omega
    obtain ⟨p⟩ := hconn u v
    have ⟨w, hadj⟩ : ∃ w, G.Adj u w := by
      cases p with
      | nil => exact False.elim (hv rfl)
      | cons hadj _ => exact ⟨_, hadj⟩
    have hdegpos : 1 ≤ G.degree u := by
      rw [← Finset.card_singleton w]
      exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u w).mpr hadj))
    omega
  rw [Int.ceil_le]
  have hlog : Real.logb 2 (G.maxDegree : ℝ) ≤ (edgeMetricDim G : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  exact_mod_cast hlog

/-- Proposition 24 -/
def claim_21 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V),
    G.Connected → IsEdgeMetricBasis G S →
    ∀ v ∈ S, G.degree v ≤ 2 ^ (S.card - 1)

theorem prove_claim_21 : claim_21 := by
  intro V _ _ G _ S hconn hbasis v hv
  have h := degree_le_two_pow_of_edgeMetricGenerator hconn hbasis.1 v
  rw [Finset.card_erase_of_mem hv] at h
  exact h

/-- Proposition 25 -/
def claim_22 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    G.edgeFinset.card ≤ (G.diam + 1) ^ (edgeMetricDim G)

theorem prove_claim_22 : claim_22 := by
  intro V _ _ G _ hconn
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨S, hSgen, hScard⟩ := exists_edgeMetricBasis hconn
  have hediam : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  let f : G.edgeFinset → (S → Fin (G.diam + 1)) :=
    fun e v => ⟨edgeDist G e.1 v.1, by
      induction e.1 using Sym2.ind with
      | _ u w =>
        have h1 : G.dist u v.1 ≤ G.diam := SimpleGraph.dist_le_diam hediam
        simp only [edgeDist_mk]
        omega⟩
  have hinj : Function.Injective f := by
    intro e₁ e₂ hfeq
    by_contra hne
    have hne' : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    have he₁ : e₁.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e₁.2
    have he₂ : e₂.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e₂.2
    obtain ⟨v, hvS, hdv⟩ := hSgen.2 _ he₁ _ he₂ hne'
    have hval := congrArg Fin.val (congrFun hfeq ⟨v, hvS⟩)
    exact hdv hval
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hle
  rw [hScard] at hle
  exact hle

/-! Theorem 26: Hypercube graph Q_n -/

lemma hypercube_dist_eq_hamming (n : ℕ) (u v : Fin n → Bool) :
    (hypercubeGraph n).dist u v = (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card := by
  set d := fun a b : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).card
  have hle : d u v ≤ (hypercubeGraph n).dist u v := by
    have hwalk : ∀ (a b : Fin n → Bool) (p : (hypercubeGraph n).Walk a b), d a b ≤ p.length := by
      intro a b p
      induction p with
      | nil => simp [d]
      | @cons x y z hadj q ih =>
        have hstep : d x z ≤ d x y + d y z := by
          have hsub : Finset.univ.filter (fun i : Fin n => x i ≠ z i) ⊆
              Finset.univ.filter (fun i : Fin n => x i ≠ y i) ∪
              Finset.univ.filter (fun i : Fin n => y i ≠ z i) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
            by_cases h : x i = y i
            · exact Or.inr (h ▸ hi)
            · exact Or.inl h
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hxy : d x y = 1 := hadj
        simp only [Walk.length_cons]
        omega
    have hconn_aux : (hypercubeGraph n).Reachable u v := by
      suffices ∀ k : ℕ, ∀ a b : Fin n → Bool, d a b = k → (hypercubeGraph n).Reachable a b from
        this (d u v) u v rfl
      intro k
      induction k with
      | zero =>
        intro a b hk
        have hab : a = b := by
          funext i
          by_contra hne
          have : i ∈ Finset.univ.filter (fun j : Fin n => a j ≠ b j) := by simp [hne]
          have hpos : 0 < d a b := Finset.card_pos.mpr ⟨i, this⟩
          omega
        subst hab; exact Reachable.refl _
      | succ k ih =>
        intro a b hk
        have hpos : 0 < d a b := by omega
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        let a' : Fin n → Bool := Function.update a i₀ (b i₀)
        have hadj : (hypercubeGraph n).Adj a a' := by
          change (Finset.univ.filter (fun i : Fin n => a i ≠ a' i)).card = 1
          have : Finset.univ.filter (fun i : Fin n => a i ≠ a' i) = {i₀} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, a']
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · simp [hi]
          rw [this, Finset.card_singleton]
        have hd' : d a' b = k := by
          have : Finset.univ.filter (fun i : Fin n => a' i ≠ b i) =
              (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).erase i₀ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, a']
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi]
          change (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).card = k + 1 at hk
          change (Finset.univ.filter (fun i : Fin n => a' i ≠ b i)).card = k
          rw [this, Finset.card_erase_of_mem (by simp [hi₀])]
          omega
        exact hadj.reachable.trans (ih a' b hd')
    obtain ⟨p, hp⟩ := hconn_aux.exists_walk_length_eq_dist
    rw [← hp]
    exact hwalk u v p
  have hge : (hypercubeGraph n).dist u v ≤ d u v := by
    suffices ∀ k : ℕ, ∀ a b : Fin n → Bool, d a b = k → (hypercubeGraph n).dist a b ≤ k from
      this (d u v) u v rfl
    intro k
    induction k with
    | zero =>
      intro a b hk
      have hab : a = b := by
        funext i
        by_contra hne
        have : i ∈ Finset.univ.filter (fun j : Fin n => a j ≠ b j) := by simp [hne]
        have hpos : 0 < d a b := Finset.card_pos.mpr ⟨i, this⟩
        omega
      subst hab; simp
    | succ k ih =>
      intro a b hk
      have hpos : 0 < d a b := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
      let a' : Fin n → Bool := Function.update a i₀ (b i₀)
      have hadj : (hypercubeGraph n).Adj a a' := by
        change (Finset.univ.filter (fun i : Fin n => a i ≠ a' i)).card = 1
        have : Finset.univ.filter (fun i : Fin n => a i ≠ a' i) = {i₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, a']
          by_cases hi : i = i₀
          · subst hi; simp [hi₀]
          · simp [hi]
        rw [this, Finset.card_singleton]
      have hd' : d a' b = k := by
        have : Finset.univ.filter (fun i : Fin n => a' i ≠ b i) =
            (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).erase i₀ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, a']
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        change (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).card = k + 1 at hk
        change (Finset.univ.filter (fun i : Fin n => a' i ≠ b i)).card = k
        rw [this, Finset.card_erase_of_mem (by simp [hi₀])]
        omega
      have htri := hadj.reachable.dist_triangle_left b
      have hd1 : (hypercubeGraph n).dist a a' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h2 := ih a' b hd'
      omega
  exact le_antisymm hge hle

/-- Theorem 26 -/
def claim_23 : Prop :=
  ∀ n : ℕ, 1 ≤ n → edgeMetricDim (hypercubeGraph n) ≤ n

theorem prove_claim_23 : claim_23 := by
  intro n hn
  let z0 : Fin n → Bool := fun _ => true
  let zm : Fin (n - 1) → (Fin n → Bool) :=
    fun m i => decide (i.val ≠ m.val)
  let S : Finset (Fin n → Bool) := insert z0 (Finset.univ.image zm)
  have hScard : S.card ≤ n := by
    calc S.card ≤ (Finset.univ.image zm).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin (n - 1))).card + 1 := by
        gcongr; exact Finset.card_image_le
      _ = (n - 1) + 1 := by simp
      _ = n := by omega
  have hEdgeDist : ∀ (u v z : Fin n → Bool) (i₀ : Fin n),
      (Finset.univ.filter (fun i : Fin n => u i ≠ v i) = {i₀}) →
      edgeDist (hypercubeGraph n) s(u, v) z =
        (Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ z i)).card := by
    intro u v z i₀ hdiff
    have hu_eq : ∀ i : Fin n, i ≠ i₀ → u i = v i := by
      intro i hi
      by_contra hne
      have : i ∈ Finset.univ.filter (fun j : Fin n => u j ≠ v j) := by simp [hne]
      rw [hdiff, Finset.mem_singleton] at this
      exact hi this
    have hui0 : u i₀ ≠ v i₀ := by
      have : i₀ ∈ Finset.univ.filter (fun j : Fin n => u j ≠ v j) := by rw [hdiff]; simp
      simp at this; exact this
    have hsplit : ∀ w : Fin n → Bool, (∀ i ≠ i₀, w i = u i) →
        (Finset.univ.filter (fun i : Fin n => w i ≠ z i)).card =
          (Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ z i)).card +
          (if w i₀ ≠ z i₀ then 1 else 0) := by
      intro w hw
      by_cases hwi : w i₀ = z i₀
      · simp only [hwi, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i = i₀
        · subst hi; simp [hwi]
        · simp [hi, hw i hi]
      · simp only [ne_eq, hwi, not_false_eq_true, ↓reduceIte]
        have : Finset.univ.filter (fun i : Fin n => w i ≠ z i) =
            insert i₀ (Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ z i)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hi : i = i₀
          · subst hi; simp [hwi]
          · simp [hi, hw i hi]
        rw [this, Finset.card_insert_of_notMem (by simp)]
    rw [edgeDist_mk, hypercube_dist_eq_hamming, hypercube_dist_eq_hamming]
    rw [hsplit u (fun _ _ => rfl), hsplit v (fun i hi => (hu_eq i hi).symm)]
    cases hu0 : u i₀ <;> cases hv0 : v i₀ <;> cases hz0 : z i₀ <;> simp_all
  have hSgen : IsEdgeMetricGenerator (hypercubeGraph n) S := by
    refine ⟨Finset.insert_nonempty _ _, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    by_contra hsame
    push Not at hsame
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp he₁
        obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp he₂
        have hu1v1 : ∀ i ≠ i₁, u₁ i = v₁ i := by
          intro i hi; by_contra h
          have : i ∈ Finset.univ.filter (fun j => u₁ j ≠ v₁ j) := by simp [h]
          rw [hi₁, Finset.mem_singleton] at this; exact hi this
        have hu2v2 : ∀ i ≠ i₂, u₂ i = v₂ i := by
          intro i hi; by_contra h
          have : i ∈ Finset.univ.filter (fun j => u₂ j ≠ v₂ j) := by simp [h]
          rw [hi₂, Finset.mem_singleton] at this; exact hi this
        have hstep : ∀ (u v : Fin n → Bool) (i₀ : Fin n)
            (hd : Finset.univ.filter (fun i : Fin n => u i ≠ v i) = {i₀}) (m : Fin (n - 1)),
            edgeDist (hypercubeGraph n) s(u, v) (zm m) =
              if (⟨m.val, by omega⟩ : Fin n) = i₀ then edgeDist (hypercubeGraph n) s(u, v) z0
              else if u ⟨m.val, by omega⟩ = true then edgeDist (hypercubeGraph n) s(u, v) z0 + 1
              else edgeDist (hypercubeGraph n) s(u, v) z0 - 1 := by
          intro u v i₀ hd m
          set jm : Fin n := ⟨m.val, by omega⟩
          rw [hEdgeDist u v (zm m) i₀ hd, hEdgeDist u v z0 i₀ hd]
          by_cases hjm : jm = i₀
          · simp only [hjm, ↓reduceIte]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine and_congr_right fun hi => ?_
            have him : i.val ≠ m.val := by
              intro h; apply hi; rw [← hjm]; exact Fin.ext h
            simp [zm, z0, him]
          · simp only [hjm, ↓reduceIte]
            cases huj : u jm
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hmem : jm ∈ Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ z0 i) := by
                simp [hjm, huj, z0]
              have heq : Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ zm m i) =
                  (Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ z0 i)).erase jm := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                by_cases hi : i = jm
                · subst hi; simp [zm, jm, huj]
                · have him : i.val ≠ m.val := fun h => hi (Fin.ext h)
                  simp [hi, zm, z0, him]
              rw [heq, Finset.card_erase_of_mem hmem]
            · simp only [↓reduceIte]
              have hnot : jm ∉ Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ z0 i) := by
                simp [huj, z0]
              have heq : Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ zm m i) =
                  insert jm (Finset.univ.filter (fun i : Fin n => i ≠ i₀ ∧ u i ≠ z0 i)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hi : i = jm
                · subst hi; simp [hjm, zm, jm, huj]
                · have him : i.val ≠ m.val := fun h => hi (Fin.ext h)
                  simp [hi, zm, z0, him]
              rw [heq, Finset.card_insert_of_notMem hnot]
        have hz0 : edgeDist (hypercubeGraph n) s(u₁, v₁) z0 =
            edgeDist (hypercubeGraph n) s(u₂, v₂) z0 :=
          hsame z0 (Finset.mem_insert_self _ _)
        have hzm : ∀ m : Fin (n - 1),
            edgeDist (hypercubeGraph n) s(u₁, v₁) (zm m) =
            edgeDist (hypercubeGraph n) s(u₂, v₂) (zm m) :=
          fun m => hsame (zm m) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        have hi_eq : i₁ = i₂ := by
          have hiff : ∀ m : Fin (n - 1),
              (⟨m.val, by omega⟩ : Fin n) = i₁ ↔ (⟨m.val, by omega⟩ : Fin n) = i₂ := by
            intro m
            have hm := hzm m
            rw [hstep u₁ v₁ i₁ hi₁ m, hstep u₂ v₂ i₂ hi₂ m, hz0] at hm
            have hpos1 : (⟨m.val, by omega⟩ : Fin n) ≠ i₁ → u₁ ⟨m.val, by omega⟩ = false →
                1 ≤ edgeDist (hypercubeGraph n) s(u₁, v₁) z0 := by
              intro hne' hf
              rw [hEdgeDist u₁ v₁ z0 i₁ hi₁]
              exact Finset.card_pos.mpr ⟨⟨m.val, by omega⟩, by simp [hne', hf, z0]⟩
            have hpos2 : (⟨m.val, by omega⟩ : Fin n) ≠ i₂ → u₂ ⟨m.val, by omega⟩ = false →
                1 ≤ edgeDist (hypercubeGraph n) s(u₂, v₂) z0 := by
              intro hne' hf
              rw [hEdgeDist u₂ v₂ z0 i₂ hi₂]
              exact Finset.card_pos.mpr ⟨⟨m.val, by omega⟩, by simp [hne', hf, z0]⟩
            by_cases h1 : (⟨m.val, by omega⟩ : Fin n) = i₁ <;>
            by_cases h2 : (⟨m.val, by omega⟩ : Fin n) = i₂
            · exact iff_of_true h1 h2
            · rw [if_pos h1, if_neg h2] at hm
              cases hu2 : u₂ ⟨m.val, by omega⟩
              · rw [hu2] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
                have := hpos2 h2 hu2; omega
              · rw [hu2] at hm; simp only [↓reduceIte] at hm; omega
            · rw [if_neg h1, if_pos h2] at hm
              cases hu1 : u₁ ⟨m.val, by omega⟩
              · rw [hu1] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
                have := hpos1 h1 hu1; omega
              · rw [hu1] at hm; simp only [↓reduceIte] at hm; omega
            · exact iff_of_false h1 h2
          by_cases h1 : i₁.val < n - 1
          · have := (hiff ⟨i₁.val, h1⟩).mp (Fin.ext rfl)
            exact Fin.ext (congrArg Fin.val this)
          · by_cases h2 : i₂.val < n - 1
            · have := (hiff ⟨i₂.val, h2⟩).mpr (Fin.ext rfl)
              exact (Fin.ext (congrArg Fin.val this)).symm
            · exact Fin.ext (by omega)
        subst hi_eq
        have hu_init : ∀ i : Fin n, i ≠ i₁ → i.val < n - 1 → u₁ i = u₂ i := by
          intro i hi hlt
          let m : Fin (n - 1) := ⟨i.val, hlt⟩
          have hm := hzm m
          have hjm : (⟨m.val, by omega⟩ : Fin n) = i := Fin.ext rfl
          rw [hstep u₁ v₁ i₁ hi₁ m, hstep u₂ v₂ i₁ hi₂ m, hz0, hjm] at hm
          rw [if_neg hi, if_neg hi] at hm
          have hpos1 : u₁ i = false → 1 ≤ edgeDist (hypercubeGraph n) s(u₁, v₁) z0 := by
            intro hf; rw [hEdgeDist u₁ v₁ z0 i₁ hi₁]
            exact Finset.card_pos.mpr ⟨i, by simp [hi, hf, z0]⟩
          have hpos2 : u₂ i = false → 1 ≤ edgeDist (hypercubeGraph n) s(u₂, v₂) z0 := by
            intro hf; rw [hEdgeDist u₂ v₂ z0 i₁ hi₂]
            exact Finset.card_pos.mpr ⟨i, by simp [hi, hf, z0]⟩
          cases h1 : u₁ i <;> cases h2 : u₂ i
          · rfl
          · rw [h1, h2] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
            have := hpos1 h1; omega
          · rw [h1, h2] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
            have := hpos2 h2; omega
          · rfl
        have hu_all : ∀ i : Fin n, i ≠ i₁ → u₁ i = u₂ i := by
          intro i hi
          by_cases hlt : i.val < n - 1
          · exact hu_init i hi hlt
          · let ilast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
            have hilast : i = ilast := Fin.ext (by simp [ilast]; omega)
            rw [hilast] at hi ⊢
            rw [hEdgeDist u₁ v₁ z0 i₁ hi₁, hEdgeDist u₂ v₂ z0 i₁ hi₂] at hz0
            have hdecomp : ∀ u : Fin n → Bool,
                (Finset.univ.filter (fun j : Fin n => j ≠ i₁ ∧ u j ≠ z0 j)).card =
                (Finset.univ.filter (fun j : Fin n => j ≠ i₁ ∧ j.val < n - 1 ∧ u j ≠ z0 j)).card +
                (if u ilast = false then 1 else 0) := by
              intro u
              by_cases hu : u ilast = false
              · simp only [hu, ↓reduceIte]
                have heq : Finset.univ.filter (fun j : Fin n => j ≠ i₁ ∧ u j ≠ z0 j) =
                    insert ilast (Finset.univ.filter (fun j : Fin n => j ≠ i₁ ∧ j.val < n - 1 ∧ u j ≠ z0 j)) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  by_cases hj : j = ilast
                  · subst hj; simp [hi, hu, z0]
                  · have hjlt : j.val < n - 1 := by
                      have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
                      omega
                    simp [hj, hjlt]
                rw [heq, Finset.card_insert_of_notMem (by simp [ilast])]
              · rw [if_neg hu, add_zero]
                congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hj : j = ilast
                · subst hj; simp [z0]; cases hu' : u ilast <;> simp_all
                · have hjlt : j.val < n - 1 := by
                    have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
                    omega
                  simp [hjlt]
            rw [hdecomp u₁, hdecomp u₂] at hz0
            have hsame_lt : Finset.univ.filter (fun j : Fin n => j ≠ i₁ ∧ j.val < n - 1 ∧ u₁ j ≠ z0 j) =
                Finset.univ.filter (fun j : Fin n => j ≠ i₁ ∧ j.val < n - 1 ∧ u₂ j ≠ z0 j) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine and_congr_right fun hj => and_congr_right fun hlt => ?_
              rw [hu_init j hj hlt]
            rw [hsame_lt] at hz0
            cases h1 : u₁ ilast <;> cases h2 : u₂ ilast <;> simp_all
        have hui1 : u₁ i₁ ≠ v₁ i₁ := by
          have : i₁ ∈ Finset.univ.filter (fun j => u₁ j ≠ v₁ j) := by rw [hi₁]; simp
          simp at this; exact this
        have hui2 : u₂ i₁ ≠ v₂ i₁ := by
          have : i₁ ∈ Finset.univ.filter (fun j => u₂ j ≠ v₂ j) := by rw [hi₂]; simp
          simp at this; exact this
        apply hne
        have hbool : ∀ a b c d : Bool, a ≠ b → c ≠ d →
            (a = c → b = d) ∧ (a ≠ c → a = d ∧ b = c) := by decide
        have hb := hbool (u₁ i₁) (v₁ i₁) (u₂ i₁) (v₂ i₁) hui1 hui2
        by_cases h0 : u₁ i₁ = u₂ i₁
        · have hu_eq : u₁ = u₂ := funext fun i => if hi : i = i₁ then hi ▸ h0 else hu_all i hi
          have hv_eq : v₁ = v₂ := funext fun i => by
            by_cases hi : i = i₁
            · rw [hi]; exact hb.1 h0
            · rw [← hu1v1 i hi, ← hu2v2 i hi, hu_all i hi]
          rw [hu_eq, hv_eq]
        · have hu_eq : u₁ = v₂ := funext fun i => by
            by_cases hi : i = i₁
            · rw [hi]; exact (hb.2 h0).1
            · rw [← hu2v2 i hi, hu_all i hi]
          have hv_eq : v₁ = u₂ := funext fun i => by
            by_cases hi : i = i₁
            · rw [hi]; exact (hb.2 h0).2
            · rw [← hu1v1 i hi, hu_all i hi]
          rw [hu_eq, hv_eq, Sym2.eq_swap]
  exact (edgeMetricDim_le hSgen).trans hScard

/-! Distances in pathGraph, cycleGraph, completeGraph, completeBipartiteGraph, boxProd -/

lemma pathGraph_dist (n : ℕ) (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  have hle : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ (pathGraph n).dist u v := by
    have hwalk : ∀ (a b : Fin n) (p : (pathGraph n).Walk a b),
        Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ p.length := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z hadj q ih =>
        rw [pathGraph_adj] at hadj
        simp only [Walk.length_cons]
        omega
    obtain ⟨p, hp⟩ := (preconnected_pathGraph n u v).exists_walk_length_eq_dist
    rw [← hp]; exact hwalk u v p
  have hge : (pathGraph n).dist u v ≤ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
    suffices ∀ k : ℕ, ∀ a b : Fin n, a.val + k = b.val → (pathGraph n).dist a b ≤ k by
      by_cases h : u.val ≤ v.val
      · have h1 := this (v.val - u.val) u v (by omega)
        have h2 : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = v.val - u.val := by omega
        omega
      · rw [SimpleGraph.dist_comm]
        have h1 := this (u.val - v.val) v u (by omega)
        have h2 : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = u.val - v.val := by omega
        omega
    intro k
    induction k with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ k ih =>
      intro a b hab
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj a a' := by rw [pathGraph_adj]; left; rfl
      have htri := hadj.reachable.dist_triangle_left b
      have hd1 : (pathGraph n).dist a a' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h2 := ih a' b (by simp [a']; omega)
      omega
  exact le_antisymm hge hle

def cycleDistVal (n : ℕ) (u v : Fin n) : ℕ :=
  let d := Int.natAbs ((u.val : ℤ) - (v.val : ℤ))
  min d (n - d)

lemma cycleGraph_connected (n : ℕ) (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := preconnected_pathGraph n u v
  exact ⟨p.mapLe pathGraph_le_cycleGraph⟩

lemma cycleGraph_dist (n : ℕ) (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = cycleDistVal n u v := by
  have hle : cycleDistVal n u v ≤ (cycleGraph n).dist u v := by
    have hwalk : ∀ (a b : Fin n) (p : (cycleGraph n).Walk a b),
        cycleDistVal n a b ≤ p.length := by
      intro a b p
      induction p with
      | nil => simp [cycleDistVal]
      | @cons x y z hadj q ih =>
        rw [cycleGraph_adj'] at hadj
        have hxy : (x.val + 1 = y.val ∨ y.val + 1 = x.val) ∨
                   (x.val = 0 ∧ y.val = n - 1) ∨ (y.val = 0 ∧ x.val = n - 1) := by
          rcases hadj with h | h
          · rw [Fin.val_sub] at h
            by_cases hlt : y.val ≤ x.val
            · have : (n - y.val + x.val) % n = x.val - y.val := by
                rw [show n - y.val + x.val = (x.val - y.val) + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
              omega
            · have : (n - y.val + x.val) % n = n - y.val + x.val :=
                Nat.mod_eq_of_lt (by omega)
              omega
          · rw [Fin.val_sub] at h
            by_cases hlt : x.val ≤ y.val
            · have : (n - x.val + y.val) % n = y.val - x.val := by
                rw [show n - x.val + y.val = (y.val - x.val) + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
              omega
            · have : (n - x.val + y.val) % n = n - x.val + y.val :=
                Nat.mod_eq_of_lt (by omega)
              omega
        simp only [cycleDistVal, Walk.length_cons] at ih ⊢
        omega
    obtain ⟨p, hp⟩ := (cycleGraph_connected n hn u v).exists_walk_length_eq_dist
    rw [← hp]; exact hwalk u v p
  have hge : (cycleGraph n).dist u v ≤ cycleDistVal n u v := by
    have h1 : (cycleGraph n).dist u v ≤ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
      rw [← pathGraph_dist n u v]
      obtain ⟨p, hp⟩ := (preconnected_pathGraph n u v).exists_walk_length_eq_dist
      rw [← hp]
      have hmap := SimpleGraph.dist_le (p.mapLe (pathGraph_le_cycleGraph (n := n)))
      simpa using hmap
    have h2 : (cycleGraph n).dist u v ≤ n - Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
      have hadj0 : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
        rw [cycleGraph_adj']; left
        rw [Fin.val_sub]; dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hd0 : (cycleGraph n).dist ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj0
      have hconn := cycleGraph_connected n hn
      have hpath_le : ∀ a b : Fin n, (cycleGraph n).dist a b ≤ Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by
        intro a b
        rw [← pathGraph_dist n a b]
        obtain ⟨p, hp⟩ := (preconnected_pathGraph n a b).exists_walk_length_eq_dist
        rw [← hp]
        simpa using SimpleGraph.dist_le (p.mapLe (pathGraph_le_cycleGraph (n := n)))
      by_cases huv : u.val ≤ v.val
      · have h_u0 : (cycleGraph n).dist u ⟨0, by omega⟩ ≤ u.val := by
          have := hpath_le u ⟨0, by omega⟩; simp only [Fin.val_mk] at this; omega
        have h_nv : (cycleGraph n).dist ⟨n - 1, by omega⟩ v ≤ n - 1 - v.val := by
          have := hpath_le ⟨n - 1, by omega⟩ v; simp only [Fin.val_mk] at this; omega
        have ht1 := hconn.dist_triangle (u := u) (v := ⟨0, by omega⟩) (w := v)
        have ht2 := hconn.dist_triangle (u := ⟨0, by omega⟩) (v := ⟨n - 1, by omega⟩) (w := v)
        omega
      · rw [SimpleGraph.dist_comm]
        have h_v0 : (cycleGraph n).dist v ⟨0, by omega⟩ ≤ v.val := by
          have := hpath_le v ⟨0, by omega⟩; simp only [Fin.val_mk] at this; omega
        have h_nu : (cycleGraph n).dist ⟨n - 1, by omega⟩ u ≤ n - 1 - u.val := by
          have := hpath_le ⟨n - 1, by omega⟩ u; simp only [Fin.val_mk] at this; omega
        have ht1 := hconn.dist_triangle (u := v) (v := ⟨0, by omega⟩) (w := u)
        have ht2 := hconn.dist_triangle (u := ⟨0, by omega⟩) (v := ⟨n - 1, by omega⟩) (w := u)
        omega
    exact le_min h1 h2
  exact le_antisymm hge hle

lemma dist_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have h1 : G.edist x.1 y.1 ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr (hG x.1 y.1)
  have h2 : H.edist x.2 y.2 ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr (hH x.2 y.2)
  rw [SimpleGraph.dist, SimpleGraph.edist_boxProd, ENat.toNat_add h1 h2]
  rfl

/-! Remark 1 -/

lemma metricDim_pathGraph (n : ℕ) (hn : 2 ≤ n) : metricDim (pathGraph n) = 1 := by
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  apply le_antisymm ?_ (one_le_metricDim hconn)
  have hgen : IsMetricGenerator (pathGraph n) {⟨0, by omega⟩} := by
    refine ⟨Finset.singleton_nonempty _, fun x y hxy => ⟨⟨0, by omega⟩, Finset.mem_singleton_self _, ?_⟩⟩
    rw [pathGraph_dist, pathGraph_dist]
    intro heq; simp only [Fin.val_mk] at heq
    apply hxy; exact Fin.ext (by omega)
  simpa using metricDim_le hgen

lemma edgeMetricDim_pathGraph (n : ℕ) (hn : 2 ≤ n) : edgeMetricDim (pathGraph n) = 1 := by
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  apply le_antisymm ?_ (one_le_edgeMetricDim hconn)
  have hgen : IsEdgeMetricGenerator (pathGraph n) {⟨0, by omega⟩} := by
    refine ⟨Finset.singleton_nonempty _, fun e₁ he₁ e₂ he₂ hne => ⟨⟨0, by omega⟩, Finset.mem_singleton_self _, ?_⟩⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [SimpleGraph.mem_edgeSet, pathGraph_adj] at he₁ he₂
        simp only [edgeDist_mk, pathGraph_dist, Fin.val_mk]
        intro heq
        apply hne
        rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
        · have hu : u₁ = u₂ := Fin.ext (by omega)
          have hv : v₁ = v₂ := Fin.ext (by omega)
          rw [hu, hv]
        · have hu : u₁ = v₂ := Fin.ext (by omega)
          have hv : v₁ = u₂ := Fin.ext (by omega)
          rw [hu, hv, Sym2.eq_swap]
        · have hu : v₁ = u₂ := Fin.ext (by omega)
          have hv : u₁ = v₂ := Fin.ext (by omega)
          rw [hu, hv, Sym2.eq_swap]
        · have hu : v₁ = v₂ := Fin.ext (by omega)
          have hv : u₁ = u₂ := Fin.ext (by omega)
          rw [hu, hv]
  simpa using edgeMetricDim_le hgen

lemma metricDim_cycleGraph (n : ℕ) (hn : 3 ≤ n) : metricDim (cycleGraph n) = 2 := by
  have hconn := cycleGraph_connected n hn
  apply le_antisymm
  · let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hgen : IsMetricGenerator (cycleGraph n) S := by
      refine ⟨by simp [S], fun x y hxy => ?_⟩
      by_contra hsame; push Not at hsame
      have h0 := hsame ⟨0, by omega⟩ (by simp [S])
      have h1 := hsame ⟨1, by omega⟩ (by simp [S])
      rw [cycleGraph_dist n hn, cycleGraph_dist n hn] at h0 h1
      simp only [cycleDistVal, Fin.val_mk] at h0 h1
      exact hxy (Fin.ext (by omega))
    have hle := metricDim_le hgen
    have hcard : S.card = 2 := Finset.card_pair (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)
    omega
  · refine le_metricDim hconn fun S hS => ?_
    by_contra hlt; push Not at hlt
    have hc1 : S.card = 1 := by have := Finset.Nonempty.card_pos hS.1; omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
    let a : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let b : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hab : a ≠ b := by
      intro h; have := congrArg Fin.val h; simp only [a, b, Fin.val_mk] at this
      have h1 : (v.val + 1) % n = if v.val + 1 < n then v.val + 1 else 0 := by
        split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt; (rw [show v.val + 1 = n by omega, Nat.mod_self])]
      have h2 : (v.val + n - 1) % n = if v.val = 0 then n - 1 else v.val - 1 := by
        split_ifs with h0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show v.val + n - 1 = (v.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at this; split_ifs at this <;> omega
    obtain ⟨w, hw, hdw⟩ := hS.2 a b hab
    rw [Finset.mem_singleton] at hw; rw [hw] at hdw
    apply hdw
    rw [cycleGraph_dist n hn, cycleGraph_dist n hn]
    have h1 : (v.val + 1) % n = if v.val + 1 < n then v.val + 1 else 0 := by
      split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt; (rw [show v.val + 1 = n by omega, Nat.mod_self])]
    have h2 : (v.val + n - 1) % n = if v.val = 0 then n - 1 else v.val - 1 := by
      split_ifs with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show v.val + n - 1 = (v.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [cycleDistVal, a, b, Fin.val_mk, h1, h2]
    split_ifs <;> omega

lemma cycleGraph_degree (n : ℕ) (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

lemma edgeMetricDim_cycleGraph (n : ℕ) (hn : 3 ≤ n) : edgeMetricDim (cycleGraph n) = 2 := by
  have hconn := cycleGraph_connected n hn
  apply le_antisymm
  · let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hedge_form : ∀ e ∈ (cycleGraph n).edgeSet,
        ∃ i : Fin n, e = s(i, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, cycleGraph_adj'] at he
        rcases he with h | h
        · rw [Fin.val_sub] at h
          by_cases hlt : b.val ≤ a.val
          · have hmod : (n - b.val + a.val) % n = a.val - b.val := by
              rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at h
            refine ⟨b, ?_⟩
            have ha : a = ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [ha, Sym2.eq_swap]
          · have hmod : (n - b.val + a.val) % n = n - b.val + a.val := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at h
            refine ⟨b, ?_⟩
            have ha : a = ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only; rw [show b.val + 1 = n by omega, Nat.mod_self]; omega
            rw [ha, Sym2.eq_swap]
        · rw [Fin.val_sub] at h
          by_cases hlt : a.val ≤ b.val
          · have hmod : (n - a.val + b.val) % n = b.val - a.val := by
              rw [show n - a.val + b.val = (b.val - a.val) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at h
            refine ⟨a, ?_⟩
            have hb : b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hb]
          · have hmod : (n - a.val + b.val) % n = n - a.val + b.val := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at h
            refine ⟨a, ?_⟩
            have hb : b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp only; rw [show a.val + 1 = n by omega, Nat.mod_self]; omega
            rw [hb]
    have hd0 : ∀ i : Fin n,
        edgeDist (cycleGraph n) s(i, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ =
          if i.val + 1 < n then min i.val (n - 1 - i.val) else 0 := by
      intro i
      simp only [edgeDist_mk, cycleGraph_dist n hn, cycleDistVal, Fin.val_mk]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show i.val + 1 = n by omega, Nat.mod_self]; omega
    have hd1 : ∀ i : Fin n,
        edgeDist (cycleGraph n) s(i, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) ⟨1, by omega⟩ =
          if i.val = 0 then 0 else if i.val + 1 < n then min (i.val - 1) (n - i.val) else 1 := by
      intro i
      simp only [edgeDist_mk, cycleGraph_dist n hn, cycleDistVal, Fin.val_mk]
      split_ifs with h0 hlt
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show i.val + 1 = n by omega, Nat.mod_self]; omega
    have hgen : IsEdgeMetricGenerator (cycleGraph n) S := by
      refine ⟨by simp [S], fun e₁ he₁ e₂ he₂ hne => ?_⟩
      by_contra hsame; push Not at hsame
      have h0 := hsame ⟨0, by omega⟩ (by simp [S])
      have h1 := hsame ⟨1, by omega⟩ (by simp [S])
      obtain ⟨i₁, rfl⟩ := hedge_form e₁ he₁
      obtain ⟨i₂, rfl⟩ := hedge_form e₂ he₂
      rw [hd0, hd0] at h0
      rw [hd1, hd1] at h1
      apply hne
      have hi_eq : i₁ = i₂ := Fin.ext (by split_ifs at h0 h1 <;> omega)
      subst hi_eq; rfl
    have hle := edgeMetricDim_le hgen
    have hcard : S.card = 2 := Finset.card_pair (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)
    omega
  · obtain ⟨S, hbasis⟩ := exists_edgeMetricBasis hconn
    obtain ⟨v, hvS⟩ := hbasis.1.1
    have hdeg : (cycleGraph n).degree v = 2 := cycleGraph_degree n hn v
    have h2 := prove_claim_21 (Fin n) (cycleGraph n) S hconn hbasis v hvS
    rw [hdeg, hbasis.2] at h2
    by_contra hlt; push Not at hlt
    have h1 := one_le_edgeMetricDim hconn
    have : edgeMetricDim (cycleGraph n) = 1 := by omega
    rw [this] at h2; norm_num at h2

lemma metricDim_completeGraph (n : ℕ) (hn : 2 ≤ n) : metricDim (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  apply le_antisymm
  · let S : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
    have hgen : IsMetricGenerator (⊤ : SimpleGraph (Fin n)) S := by
      refine ⟨?_, fun x y hxy => ?_⟩
      · rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · by_cases hx : x ∈ S
        · refine ⟨x, hx, ?_⟩
          rw [SimpleGraph.dist_self]
          exact (hconn.pos_dist_of_ne hxy).ne
        · have hy : y ∈ S := by
            simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hx ⊢
            exact fun h => hxy (hx.trans h.symm)
          refine ⟨y, hy, ?_⟩
          rw [SimpleGraph.dist_self]
          exact (hconn.pos_dist_of_ne hxy.symm).ne'
    have hle := metricDim_le hgen
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  · refine le_metricDim hconn fun S hS => ?_
    by_contra hlt; push Not at hlt
    have hcompl : 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    rw [Finset.mem_sdiff] at hx hy
    obtain ⟨w, hw, hdw⟩ := hS.2 x y hxy
    have hwx : w ≠ x := fun h => hx.2 (h ▸ hw)
    have hwy : w ≠ y := fun h => hy.2 (h ▸ hw)
    have d1 : (⊤ : SimpleGraph (Fin n)).dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx
    have d2 : (⊤ : SimpleGraph (Fin n)).dist w y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwy
    exact hdw (d1.trans d2.symm)

lemma edgeMetricDim_completeGraph (n : ℕ) (hn : 2 ≤ n) :
    edgeMetricDim (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
    intro v
    have hnf : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext x; simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have := prove_claim_19 (Fin n) (⊤ : SimpleGraph (Fin n)) hconn
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega,
     by simpa using hdeg ⟨0, by omega⟩, by simpa using hdeg ⟨1, by omega⟩⟩
  simpa using this

lemma path_of_edgeMetricDim_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hed : edgeMetricDim G = 1) : Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  obtain ⟨S, hbasis⟩ := exists_edgeMetricBasis hconn
  have hScard : S.card = 1 := hbasis.2.trans hed
  obtain ⟨v0, rfl⟩ := Finset.card_eq_one.mp hScard
  have hdist_unique : ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet,
      edgeDist G e₁ v0 = edgeDist G e₂ v0 → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    obtain ⟨w, hw, hdw⟩ := hbasis.1.2 e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_singleton] at hw; subst hw
    exact hdw heq
  have hprev_step : ∀ u : V, 0 < G.dist v0 u → ∃ a : V, G.Adj a u ∧ G.dist v0 a + 1 = G.dist v0 u := by
    intro u hpos
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v0 u
    have hrev_len : p.reverse.length = G.dist v0 u := by rw [Walk.length_reverse, hp]
    generalize hpr : p.reverse = pr at hrev_len
    cases pr with
    | nil => simp at hpos
    | cons hadj q =>
      rename_i a
      refine ⟨a, hadj.symm, ?_⟩
      simp only [Walk.length_cons] at hrev_len
      have h1 : G.dist v0 a ≤ q.length := by
        rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q
      have h2 : G.dist v0 u ≤ G.dist v0 a + 1 := by
        have := hconn.dist_triangle (u := v0) (v := a) (w := u)
        have hax : G.dist a u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        omega
      omega
  have hv_inj : Function.Injective (fun x : V => G.dist v0 x) := by
    intro x y hxy
    dsimp only at hxy
    by_contra hne
    have hd_pos : 0 < G.dist v0 x := by
      by_contra h0; push Not at h0
      have hx0 : x = v0 := ((hconn.dist_eq_zero_iff).mp (Nat.eq_zero_of_le_zero h0)).symm
      have hy0 : y = v0 := ((hconn.dist_eq_zero_iff).mp (by omega)).symm
      exact hne (hx0.trans hy0.symm)
    obtain ⟨a, hax, hda⟩ := hprev_step x hd_pos
    obtain ⟨b, hby, hdb⟩ := hprev_step y (by omega)
    have hsame : edgeDist G s(a, x) v0 = edgeDist G s(b, y) v0 := by
      simp only [edgeDist_mk]
      rw [G.dist_comm (u := a) (v := v0), G.dist_comm (u := x) (v := v0),
          G.dist_comm (u := b) (v := v0), G.dist_comm (u := y) (v := v0)]
      omega
    have heq := hdist_unique s(a, x) hax s(b, y) hby hsame
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · omega
  have hlt_card : ∀ x : V, G.dist v0 x < Fintype.card V := by
    intro x
    obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist v0 x
    have hnd := hp.support_nodup
    have hle : p.support.length ≤ Fintype.card V := by
      have := hnd.length_le_card
      simpa using this
    rw [Walk.length_support] at hle
    omega
  let toFin : V → Fin (Fintype.card V) := fun x => ⟨G.dist v0 x, hlt_card x⟩
  have htoFin_inj : Function.Injective toFin := fun x y h =>
    hv_inj (congrArg Fin.val h)
  have htoFin_bij : Function.Bijective toFin :=
    (Fintype.bijective_iff_injective_and_card toFin).mpr ⟨htoFin_inj, by simp⟩
  let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective toFin htoFin_bij
  refine ⟨⟨e, fun {x y} => ?_⟩⟩
  constructor
  · intro hadj
    change (pathGraph (Fintype.card V)).Adj (toFin x) (toFin y) at hadj
    rw [pathGraph_adj] at hadj
    simp only [toFin, Fin.val_mk] at hadj
    suffices ∀ a b : V, G.dist v0 a + 1 = G.dist v0 b → G.Adj a b by
      rcases hadj with h | h
      · exact this x y h
      · exact (this y x h).symm
    intro a b hab
    obtain ⟨c, hcb, hdc⟩ := hprev_step b (by omega)
    have hca : c = a := hv_inj (show G.dist v0 c = G.dist v0 a by omega)
    rw [← hca]
    exact hcb
  · intro hadj
    change (pathGraph (Fintype.card V)).Adj (toFin x) (toFin y)
    rw [pathGraph_adj]
    simp only [toFin, Fin.val_mk]
    have hdiff := hadj.diff_dist_adj (u := v0)
    have hne : G.dist v0 x ≠ G.dist v0 y := fun h => G.ne_of_adj hadj (hv_inj h)
    omega

/-- Remark 1 -/
def claim_1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → edgeMetricDim (pathGraph n) = 1 ∧ metricDim (pathGraph n) = 1) ∧
  (∀ n : ℕ, 3 ≤ n → edgeMetricDim (cycleGraph n) = 2 ∧ metricDim (cycleGraph n) = 2) ∧
  (∀ n : ℕ, 2 ≤ n → edgeMetricDim (⊤ : SimpleGraph (Fin n)) = n - 1 ∧
    metricDim (⊤ : SimpleGraph (Fin n)) = n - 1) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected →
    (edgeMetricDim G = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V))))

theorem prove_claim_1 : claim_1 := by
  refine ⟨fun n hn => ⟨edgeMetricDim_pathGraph n hn, metricDim_pathGraph n hn⟩,
          fun n hn => ⟨edgeMetricDim_cycleGraph n hn, metricDim_cycleGraph n hn⟩,
          fun n hn => ⟨edgeMetricDim_completeGraph n hn, metricDim_completeGraph n hn⟩,
          fun V _ _ G hconn => ⟨path_of_edgeMetricDim_eq_one hconn, ?_⟩⟩
  rintro ⟨f⟩
  rw [iso_edgeMetricDim f]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  by_cases h1 : Fintype.card V = 1
  · rw [h1]
    have hc1 : (pathGraph 1).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
    apply le_antisymm ?_ (one_le_edgeMetricDim hc1)
    simpa using edgeMetricDim_le (univ_isEdgeMetricGenerator hc1)
  · exact edgeMetricDim_pathGraph (Fintype.card V) (by omega)

/-! Remark 2: Complete bipartite graph K_{r,t} -/

lemma completeBipartite_connected (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin r) (Fin t)).Connected := by
  haveI : Nonempty (Fin r ⊕ Fin t) := ⟨Sum.inl ⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have h1 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inl a) (Sum.inr ⟨0, by omega⟩) := by simp
      have h2 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inr ⟨0, by omega⟩) (Sum.inl b) := by simp
      exact h1.reachable.trans h2.reachable
    | inr b =>
      exact (show (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inl a) (Sum.inr b) by simp).reachable
  | inr a =>
    cases v with
    | inl b =>
      exact (show (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inr a) (Sum.inl b) by simp).reachable
    | inr b =>
      have h1 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inr a) (Sum.inl ⟨0, by omega⟩) := by simp
      have h2 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr b) := by simp
      exact h1.reachable.trans h2.reachable

lemma completeBipartite_dist (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (u v : Fin r ⊕ Fin t) :
    (completeBipartiteGraph (Fin r) (Fin t)).dist u v =
      if u = v then 0
      else if u.isLeft ≠ v.isLeft then 1
      else 2 := by
  have hconn := completeBipartite_connected r t hr ht
  have hadj_iff : (completeBipartiteGraph (Fin r) (Fin t)).Adj u v ↔ u.isLeft ≠ v.isLeft := by
    cases u <;> cases v <;> simp
  split_ifs with heq hlr
  · subst heq; simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (hadj_iff.mpr hlr)
  · apply le_antisymm
    · cases u with
      | inl a =>
        cases v with
        | inl b =>
          have h1 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inl a) (Sum.inr ⟨0, by omega⟩) := by simp
          have h2 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inr ⟨0, by omega⟩) (Sum.inl b) := by simp
          have := SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
          simpa using this
        | inr b => simp at hlr
      | inr a =>
        cases v with
        | inl b => simp at hlr
        | inr b =>
          have h1 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inr a) (Sum.inl ⟨0, by omega⟩) := by simp
          have h2 : (completeBipartiteGraph (Fin r) (Fin t)).Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr b) := by simp
          have := SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
          simpa using this
    · exact hconn.one_lt_dist_of_ne_of_not_adj heq (mt hadj_iff.mp hlr)

/-- Remark 2 -/
def claim_2 : Prop :=
  ∀ r t : ℕ, 1 ≤ r → 1 ≤ t → ¬ (r = 1 ∧ t = 1) →
    edgeMetricDim (completeBipartiteGraph (Fin r) (Fin t)) = r + t - 2 ∧
    metricDim (completeBipartiteGraph (Fin r) (Fin t)) = r + t - 2

theorem prove_claim_2 : claim_2 := by
  intro r t hr ht hne11
  set G := completeBipartiteGraph (Fin r) (Fin t)
  have hconn := completeBipartite_connected r t hr ht
  let v0 : Fin r ⊕ Fin t := Sum.inl ⟨0, by omega⟩
  let u0 : Fin r ⊕ Fin t := Sum.inr ⟨0, by omega⟩
  let S0 : Finset (Fin r ⊕ Fin t) := (Finset.univ.erase v0).erase u0
  have hS0card : S0.card = r + t - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by simp [u0, v0], Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
    omega
  have hS0ne : S0.Nonempty := by rw [← Finset.card_pos, hS0card]; omega
  constructor
  · apply le_antisymm
    · rw [← hS0card]
      refine edgeMetricDim_le ⟨hS0ne, fun e₁ he₁ e₂ he₂ hne => ?_⟩
      by_contra hsame; push Not at hsame
      have hzero : ∀ w ∈ S0, w ∈ e₁ ↔ w ∈ e₂ := fun w hw => by
        rw [← edgeDist_eq_zero_iff hconn, ← edgeDist_eq_zero_iff hconn, hsame w hw]
      have hmemS0 : ∀ w : Fin r ⊕ Fin t, w ∈ S0 ↔ w ≠ v0 ∧ w ≠ u0 := by
        intro w; simp [S0, and_comm]
      have hdecomp : ∀ e ∈ G.edgeSet, ∃ (a : Fin r) (b : Fin t), e = s(Sum.inl a, Sum.inr b) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          cases x with
          | inl a => cases y with | inl _ => simp [G] at he | inr b => exact ⟨a, b, rfl⟩
          | inr b => cases y with | inl a => exact ⟨a, b, Sym2.eq_swap⟩ | inr _ => simp [G] at he
      obtain ⟨a₁, b₁, rfl⟩ := hdecomp e₁ he₁
      obtain ⟨a₂, b₂, rfl⟩ := hdecomp e₂ he₂
      have ha : a₁ = a₂ := by
        by_cases h1 : (Sum.inl a₁ : Fin r ⊕ Fin t) ∈ S0
        · have := (hzero _ h1).mp (by simp)
          simp at this; exact this
        · by_cases h2 : (Sum.inl a₂ : Fin r ⊕ Fin t) ∈ S0
          · have := (hzero _ h2).mpr (by simp)
            simp at this; exact this.symm
          · rw [hmemS0] at h1 h2
            have ha1 : a₁ = ⟨0, by omega⟩ := by
              have : (Sum.inl a₁ : Fin r ⊕ Fin t) = v0 := by
                by_contra hne'; exact h1 ⟨hne', by simp [u0]⟩
              injection this
            have ha2 : a₂ = ⟨0, by omega⟩ := by
              have : (Sum.inl a₂ : Fin r ⊕ Fin t) = v0 := by
                by_contra hne'; exact h2 ⟨hne', by simp [u0]⟩
              injection this
            exact ha1.trans ha2.symm
      have hb : b₁ = b₂ := by
        by_cases h1 : (Sum.inr b₁ : Fin r ⊕ Fin t) ∈ S0
        · have := (hzero _ h1).mp (by simp)
          simp at this; exact this
        · by_cases h2 : (Sum.inr b₂ : Fin r ⊕ Fin t) ∈ S0
          · have := (hzero _ h2).mpr (by simp)
            simp at this; exact this.symm
          · rw [hmemS0] at h1 h2
            have hb1 : b₁ = ⟨0, by omega⟩ := by
              have : (Sum.inr b₁ : Fin r ⊕ Fin t) = u0 := by
                by_contra hne'; exact h1 ⟨by simp [v0], hne'⟩
              injection this
            have hb2 : b₂ = ⟨0, by omega⟩ := by
              have : (Sum.inr b₂ : Fin r ⊕ Fin t) = u0 := by
                by_contra hne'; exact h2 ⟨by simp [v0], hne'⟩
              injection this
            exact hb1.trans hb2.symm
      exact hne (by rw [ha, hb])
    · refine le_edgeMetricDim hconn fun S hS => ?_
      have hleft : (Finset.univ.filter (fun a : Fin r => Sum.inl a ∉ S)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        let b0 : Fin t := ⟨0, by omega⟩
        have he1 : s(Sum.inl a₁, Sum.inr b0) ∈ G.edgeSet := by simp [G]
        have he2 : s(Sum.inl a₂, Sum.inr b0) ∈ G.edgeSet := by simp [G]
        have hene : s(Sum.inl a₁, Sum.inr b0) ≠ s(Sum.inl a₂, Sum.inr b0) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hne (Sum.inl.inj h)
          · exact absurd h (by simp)
        obtain ⟨w, hwS, hdw⟩ := hS.2 _ he1 _ he2 hene
        apply hdw
        simp only [edgeDist_mk, completeBipartite_dist r t hr ht]
        cases w with
        | inl c =>
          have h1 : (Sum.inl a₁ : Fin r ⊕ Fin t) ≠ Sum.inl c := fun h => ha₁ (h ▸ hwS)
          have h2 : (Sum.inl a₂ : Fin r ⊕ Fin t) ≠ Sum.inl c := fun h => ha₂ (h ▸ hwS)
          simp [G, h1, h2]
        | inr c =>
          by_cases hc : b0 = c
          · subst hc; simp [G]
          · simp [G, hc]
      have hright : (Finset.univ.filter (fun b : Fin t => Sum.inr b ∉ S)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        let a0 : Fin r := ⟨0, by omega⟩
        have he1 : s(Sum.inl a0, Sum.inr b₁) ∈ G.edgeSet := by simp [G]
        have he2 : s(Sum.inl a0, Sum.inr b₂) ∈ G.edgeSet := by simp [G]
        have hene : s(Sum.inl a0, Sum.inr b₁) ≠ s(Sum.inl a0, Sum.inr b₂) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne (Sum.inr.inj h)
          · exact absurd h (by simp)
        obtain ⟨w, hwS, hdw⟩ := hS.2 _ he1 _ he2 hene
        apply hdw
        simp only [edgeDist_mk, completeBipartite_dist r t hr ht]
        cases w with
        | inl c =>
          by_cases hc : a0 = c
          · subst hc; simp [G]
          · simp [G, hc]
        | inr c =>
          have h1 : (Sum.inr b₁ : Fin r ⊕ Fin t) ≠ Sum.inr c := fun h => hb₁ (h ▸ hwS)
          have h2 : (Sum.inr b₂ : Fin r ⊕ Fin t) ≠ Sum.inr c := fun h => hb₂ (h ▸ hwS)
          simp [G, h1, h2]
      have hcompl : (Finset.univ \ S).card ≤ 2 := by
        have hsub : Finset.univ \ S ⊆
            (Finset.univ.filter (fun a : Fin r => Sum.inl a ∉ S)).image Sum.inl ∪
            (Finset.univ.filter (fun b : Fin t => Sum.inr b ∉ S)).image Sum.inr := by
          intro w hw
          rw [Finset.mem_sdiff] at hw
          rw [Finset.mem_union]
          cases w with
          | inl a => exact Or.inl (Finset.mem_image_of_mem _ (by simp [hw.2]))
          | inr b => exact Or.inr (Finset.mem_image_of_mem _ (by simp [hw.2]))
        calc (Finset.univ \ S).card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (Finset.univ.filter (fun a : Fin r => Sum.inl a ∉ S)).card +
              (Finset.univ.filter (fun b : Fin t => Sum.inr b ∉ S)).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ 2 := by omega
      have hsum : S.card + (Finset.univ \ S).card = r + t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_fin]
        have : S.card ≤ r + t := by
          have := Finset.card_le_univ S
          simpa [Fintype.card_sum, Fintype.card_fin] using this
        omega
      omega
  · apply le_antisymm
    · rw [← hS0card]
      refine metricDim_le ⟨hS0ne, fun x y hxy => ?_⟩
      by_cases hx : x ∈ S0
      · exact ⟨x, hx, by rw [G.dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
      · by_cases hy : y ∈ S0
        · exact ⟨y, hy, by rw [G.dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne'⟩
        · have hmemS0 : ∀ w : Fin r ⊕ Fin t, w ∈ S0 ↔ w ≠ v0 ∧ w ≠ u0 := by
            intro w; simp [S0, and_comm]
          rw [hmemS0] at hx hy
          have hxy_uv : (x = v0 ∧ y = u0) ∨ (x = u0 ∧ y = v0) := by
            have hx' : x = v0 ∨ x = u0 := by by_cases h : x = v0; exact Or.inl h; exact Or.inr (by tauto)
            have hy' : y = v0 ∨ y = u0 := by by_cases h : y = v0; exact Or.inl h; exact Or.inr (by tauto)
            rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
            · exact False.elim (hxy rfl)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact False.elim (hxy rfl)
          obtain ⟨w, hwS0⟩ := hS0ne
          refine ⟨w, hwS0, ?_⟩
          have hwne := (hmemS0 w).mp hwS0
          rcases hxy_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [completeBipartite_dist r t hr ht, completeBipartite_dist r t hr ht,
                if_neg hwne.1, if_neg hwne.2]
            cases w <;> simp [v0, u0]
          · rw [completeBipartite_dist r t hr ht, completeBipartite_dist r t hr ht,
                if_neg hwne.2, if_neg hwne.1]
            cases w <;> simp [v0, u0]
    · refine le_metricDim hconn fun S hS => ?_
      have hleft : (Finset.univ.filter (fun a : Fin r => Sum.inl a ∉ S)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        obtain ⟨w, hwS, hdw⟩ := hS.2 (Sum.inl a₁) (Sum.inl a₂) (fun h => hne (Sum.inl.inj h))
        apply hdw
        simp only [completeBipartite_dist r t hr ht]
        cases w with
        | inl c =>
          have h1 : (Sum.inl c : Fin r ⊕ Fin t) ≠ Sum.inl a₁ := fun h => ha₁ (h ▸ hwS)
          have h2 : (Sum.inl c : Fin r ⊕ Fin t) ≠ Sum.inl a₂ := fun h => ha₂ (h ▸ hwS)
          simp [G, h1, h2]
        | inr c => simp [G]
      have hright : (Finset.univ.filter (fun b : Fin t => Sum.inr b ∉ S)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        obtain ⟨w, hwS, hdw⟩ := hS.2 (Sum.inr b₁) (Sum.inr b₂) (fun h => hne (Sum.inr.inj h))
        apply hdw
        simp only [completeBipartite_dist r t hr ht]
        cases w with
        | inl c => simp [G]
        | inr c =>
          have h1 : (Sum.inr c : Fin r ⊕ Fin t) ≠ Sum.inr b₁ := fun h => hb₁ (h ▸ hwS)
          have h2 : (Sum.inr c : Fin r ⊕ Fin t) ≠ Sum.inr b₂ := fun h => hb₂ (h ▸ hwS)
          simp [G, h1, h2]
      have hcompl : (Finset.univ \ S).card ≤ 2 := by
        have hsub : Finset.univ \ S ⊆
            (Finset.univ.filter (fun a : Fin r => Sum.inl a ∉ S)).image Sum.inl ∪
            (Finset.univ.filter (fun b : Fin t => Sum.inr b ∉ S)).image Sum.inr := by
          intro w hw
          rw [Finset.mem_sdiff] at hw
          rw [Finset.mem_union]
          cases w with
          | inl a => exact Or.inl (Finset.mem_image_of_mem _ (by simp [hw.2]))
          | inr b => exact Or.inr (Finset.mem_image_of_mem _ (by simp [hw.2]))
        calc (Finset.univ \ S).card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (Finset.univ.filter (fun a : Fin r => Sum.inl a ∉ S)).card +
              (Finset.univ.filter (fun b : Fin t => Sum.inr b ∉ S)).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ 2 := by omega
      have hsum : S.card + (Finset.univ \ S).card = r + t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_fin]
        have : S.card ≤ r + t := by
          have := Finset.card_le_univ S
          simpa [Fintype.card_sum, Fintype.card_fin] using this
        omega
      omega

/-! Proposition 4: Grid graph P_r □ P_t -/

/-- Proposition 4 -/
def claim_4 : Prop :=
  ∀ r t : ℕ, 2 ≤ t → t ≤ r →
    edgeMetricDim (pathGraph r □ pathGraph t) = 2 ∧
    metricDim (pathGraph r □ pathGraph t) = 2

theorem prove_claim_4 : claim_4 := by
  classical
  intro r t ht htr
  set G := pathGraph r □ pathGraph t
  have hcr : (pathGraph r).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hct : (pathGraph t).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  have hconn : G.Connected := hcr.boxProd hct
  let a : Fin r × Fin t := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let b : Fin r × Fin t := (⟨r - 1, by omega⟩, ⟨0, by omega⟩)
  let S : Finset (Fin r × Fin t) := {a, b}
  have hab : a ≠ b := by
    intro h; have := congrArg (fun p => p.1.val) h; simp [a, b] at this; omega
  have hScard : S.card = 2 := Finset.card_pair hab
  constructor
  · apply le_antisymm
    · rw [← hScard]
      refine edgeMetricDim_le ⟨by simp [S], fun e₁ he₁ e₂ he₂ hne => ?_⟩
      by_contra hsame; push Not at hsame
      have ha := hsame a (by simp [S])
      have hb := hsame b (by simp [S])
      have hedge_form : ∀ e ∈ G.edgeSet,
          ∃ u v : Fin r × Fin t, e = s(u, v) ∧
            ((u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨ (u.2.val + 1 = v.2.val ∧ u.1 = v.1)) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          simp only [G, boxProd_adj, pathGraph_adj] at he
          rcases he with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
          · exact ⟨x, y, rfl, Or.inl ⟨h1, h2⟩⟩
          · exact ⟨y, x, Sym2.eq_swap, Or.inl ⟨h1, h2.symm⟩⟩
          · exact ⟨x, y, rfl, Or.inr ⟨h1, h2⟩⟩
          · exact ⟨y, x, Sym2.eq_swap, Or.inr ⟨h1, h2.symm⟩⟩
      obtain ⟨u₁, v₁, rfl, h1⟩ := hedge_form e₁ he₁
      obtain ⟨u₂, v₂, rfl, h2⟩ := hedge_form e₂ he₂
      simp only [edgeDist_mk, G, dist_boxProd hcr hct, pathGraph_dist, a, b, Fin.val_mk] at ha hb
      apply hne
      rcases h1 with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩ <;> rcases h2 with ⟨h2x, h2y⟩ | ⟨h2y, h2x⟩
      · have := congrArg Fin.val h1y; have := congrArg Fin.val h2y
        rw [show u₁ = u₂ from Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),
            show v₁ = v₂ from Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))]
      · have := congrArg Fin.val h1y; have := congrArg Fin.val h2x; omega
      · have := congrArg Fin.val h1x; have := congrArg Fin.val h2y; omega
      · have := congrArg Fin.val h1x; have := congrArg Fin.val h2x
        rw [show u₁ = u₂ from Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),
            show v₁ = v₂ from Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))]
    · refine le_edgeMetricDim hconn fun S' hS' => ?_
      by_contra hlt; push Not at hlt
      have h1 := one_le_edgeMetricDim hconn
      have hc1 : S'.card = 1 := by have := Finset.Nonempty.card_pos hS'.1; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      have hdeg : 2 ≤ G.degree v := by
        rw [SimpleGraph.degree_boxProd]
        have hd1 : 1 ≤ (pathGraph r).degree v.1 := by
          by_cases h0 : v.1.val = 0
          · have hadj : (pathGraph r).Adj v.1 ⟨1, by omega⟩ := by rw [pathGraph_adj]; left; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨1, by omega⟩ : Fin r)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
          · have hadj : (pathGraph r).Adj v.1 ⟨v.1.val - 1, by omega⟩ := by rw [pathGraph_adj]; right; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨v.1.val - 1, by omega⟩ : Fin r)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
        have hd2 : 1 ≤ (pathGraph t).degree v.2 := by
          by_cases h0 : v.2.val = 0
          · have hadj : (pathGraph t).Adj v.2 ⟨1, by omega⟩ := by rw [pathGraph_adj]; left; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨1, by omega⟩ : Fin t)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
          · have hadj : (pathGraph t).Adj v.2 ⟨v.2.val - 1, by omega⟩ := by rw [pathGraph_adj]; right; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨v.2.val - 1, by omega⟩ : Fin t)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
        omega
      have hpow := degree_le_two_pow_of_edgeMetricGenerator hconn hS' v
      simp only [Finset.erase_singleton, Finset.card_empty, pow_zero] at hpow
      have hpow' : (pathGraph r).degree v.1 + (pathGraph t).degree v.2 ≤ 1 := by
        rw [← SimpleGraph.degree_boxProd (G := pathGraph r) (H := pathGraph t) v]
        convert hpow
      rw [SimpleGraph.degree_boxProd] at hdeg
      omega
  · apply le_antisymm
    · rw [← hScard]
      refine metricDim_le ⟨by simp [S], fun x y hxy => ?_⟩
      by_contra hsame; push Not at hsame
      have ha := hsame a (by simp [S])
      have hb := hsame b (by simp [S])
      simp only [G, dist_boxProd hcr hct, pathGraph_dist, a, b, Fin.val_mk] at ha hb
      exact hxy (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · refine le_metricDim hconn fun S' hS' => ?_
      by_contra hlt; push Not at hlt
      have hc1 : S'.card = 1 := by have := Finset.Nonempty.card_pos hS'.1; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      have hdeg : 2 ≤ G.degree v := by
        rw [SimpleGraph.degree_boxProd]
        have hd1 : 1 ≤ (pathGraph r).degree v.1 := by
          by_cases h0 : v.1.val = 0
          · have hadj : (pathGraph r).Adj v.1 ⟨1, by omega⟩ := by rw [pathGraph_adj]; left; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨1, by omega⟩ : Fin r)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
          · have hadj : (pathGraph r).Adj v.1 ⟨v.1.val - 1, by omega⟩ := by rw [pathGraph_adj]; right; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨v.1.val - 1, by omega⟩ : Fin r)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
        have hd2 : 1 ≤ (pathGraph t).degree v.2 := by
          by_cases h0 : v.2.val = 0
          · have hadj : (pathGraph t).Adj v.2 ⟨1, by omega⟩ := by rw [pathGraph_adj]; left; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨1, by omega⟩ : Fin t)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
          · have hadj : (pathGraph t).Adj v.2 ⟨v.2.val - 1, by omega⟩ := by rw [pathGraph_adj]; right; simp only [Fin.val_mk]; omega
            rw [← Finset.card_singleton (⟨v.2.val - 1, by omega⟩ : Fin t)]
            exact Finset.card_le_card (Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj))
        omega
      rw [SimpleGraph.degree] at hdeg
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v).card)
      obtain ⟨w, hw, hdw⟩ := hS'.2 x y hxy
      rw [Finset.mem_singleton] at hw; rw [hw] at hdw
      have d1 : G.dist v x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v x).mp hx)
      have d2 : G.dist v y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v y).mp hy)
      exact hdw (d1.trans d2.symm)

/-! Propositions 5, 6, Example 10, Proposition 11: Wheel and Fan graphs -/

lemma wheelGraph_connected (n : ℕ) : (wheelGraph n).Connected := by
  refine ⟨fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some j => exact (show (wheelGraph n).Adj none (some j) by trivial).reachable
  | some i =>
    cases v with
    | none => exact (show (wheelGraph n).Adj (some i) none by trivial).reachable
    | some j =>
      exact (show (wheelGraph n).Adj (some i) none by trivial).reachable.trans
        (show (wheelGraph n).Adj none (some j) by trivial).reachable

lemma wheelGraph_dist (n : ℕ) (u v : Option (Fin n)) :
    (wheelGraph n).dist u v =
      if u = v then 0 else if (wheelGraph n).Adj u v then 1 else 2 := by
  have hconn := wheelGraph_connected n
  split_ifs with heq hadj
  · subst heq; simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · apply le_antisymm
    · cases u with
      | none => cases v with | none => exact False.elim (heq rfl) | some j => exact False.elim (hadj trivial)
      | some i =>
        cases v with
        | none => exact False.elim (hadj trivial)
        | some j =>
          have h1 : (wheelGraph n).Adj (some i) none := trivial
          have h2 : (wheelGraph n).Adj none (some j) := trivial
          simpa using SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    · exact hconn.one_lt_dist_of_ne_of_not_adj heq hadj

lemma fanGraph_connected (n : ℕ) : (fanGraph n).Connected := by
  refine ⟨fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some j => exact (show (fanGraph n).Adj none (some j) by trivial).reachable
  | some i =>
    cases v with
    | none => exact (show (fanGraph n).Adj (some i) none by trivial).reachable
    | some j =>
      exact (show (fanGraph n).Adj (some i) none by trivial).reachable.trans
        (show (fanGraph n).Adj none (some j) by trivial).reachable

lemma fanGraph_dist (n : ℕ) (u v : Option (Fin n)) :
    (fanGraph n).dist u v =
      if u = v then 0 else if (fanGraph n).Adj u v then 1 else 2 := by
  have hconn := fanGraph_connected n
  split_ifs with heq hadj
  · subst heq; simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · apply le_antisymm
    · cases u with
      | none => cases v with | none => exact False.elim (heq rfl) | some j => exact False.elim (hadj trivial)
      | some i =>
        cases v with
        | none => exact False.elim (hadj trivial)
        | some j =>
          have h1 : (fanGraph n).Adj (some i) none := trivial
          have h2 : (fanGraph n).Adj none (some j) := trivial
          simpa using SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    · exact hconn.one_lt_dist_of_ne_of_not_adj heq hadj

/-- Proposition 5 -/
def claim_5 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    edgeMetricDim (wheelGraph n) = if n = 3 ∨ n = 4 then n else n - 1

theorem prove_claim_5 : claim_5 := by
  intro n hn
  have hconn := wheelGraph_connected n
  have hcard : Fintype.card (Option (Fin n)) = n + 1 := by simp
  have hdeg0 : ∀ [DecidableRel (wheelGraph n).Adj], (wheelGraph n).degree none = n := by
    intro _
    have : (wheelGraph n).neighborFinset none = Finset.univ.image some := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
      cases x <;> simp [wheelGraph]
    rw [SimpleGraph.degree, this, Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.card_univ, Fintype.card_fin]
  have hbound : edgeMetricDim (wheelGraph n) = n ∨ edgeMetricDim (wheelGraph n) = n - 1 := by
    classical
    have h := prove_claim_18 (Option (Fin n)) (wheelGraph n) (by simp; omega) hconn
      ⟨none, by rw [hdeg0, hcard]; omega⟩
    rw [hcard] at h
    simpa using h
  split_ifs with h34
  · rcases h34 with rfl | rfl
    · have htop : wheelGraph 3 = ⊤ := by
        ext u v
        cases u <;> cases v <;> simp [wheelGraph, cycleGraph_three_eq_top]
      rw [htop]
      have f : (⊤ : SimpleGraph (Option (Fin 3))) ≃g (⊤ : SimpleGraph (Fin 4)) :=
        ⟨Fintype.equivFinOfCardEq (by simp), by simp⟩
      rw [iso_edgeMetricDim f]
      exact edgeMetricDim_completeGraph 4 (by omega)
    · rcases hbound with h4 | h3
      · exact h4
      · exfalso
        obtain ⟨S, hSgen, hScard⟩ := exists_edgeMetricBasis hconn
        rw [h3] at hScard
        have hmiss : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∉ S)).card ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          have hene : s((none : Option (Fin 4)), some i) ≠ s(none, some j) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h⟩ | ⟨h, _⟩
            · exact hij (Option.some.inj h)
            · exact absurd h (by simp)
          obtain ⟨w, hwS, hdw⟩ := hSgen.2 _ (by trivial) _ (by trivial) hene
          apply hdw
          simp only [edgeDist_mk]
          cases w with
          | none => simp
          | some k =>
            have hki : some i ≠ some k := fun h => hi (h ▸ hwS)
            have hkj : some j ≠ some k := fun h => hj (h ▸ hwS)
            have h1 : (wheelGraph 4).dist none (some k) = 1 :=
              SimpleGraph.dist_eq_one_iff_adj.mpr trivial
            have h2 : 1 ≤ (wheelGraph 4).dist (some i) (some k) := hconn.pos_dist_of_ne hki
            have h3 : 1 ≤ (wheelGraph 4).dist (some j) (some k) := hconn.pos_dist_of_ne hkj
            omega
        have hnone_not : (none : Option (Fin 4)) ∉ S := by
          intro hnone
          have hsub : S.erase none ⊆ (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).image some := by
            intro x hx
            rw [Finset.mem_erase] at hx
            cases x with
            | none => exact False.elim (hx.1 rfl)
            | some i => exact Finset.mem_image_of_mem _ (by simp [hx.2])
          have h1 : (S.erase none).card = 2 := by rw [Finset.card_erase_of_mem hnone, hScard]
          have h2 : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).card ≥ 2 := by
            have := (Finset.card_le_card hsub).trans Finset.card_image_le
            omega
          have h3' : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).card +
                     (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∉ S)).card = 4 := by
            simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
              (p := fun i => (some i : Option (Fin 4)) ∈ S)
          have h4' : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).card ≤ 2 := by
            have hsub2 : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).image some ⊆ S.erase none := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_erase.mpr ⟨by simp, hi⟩
            rw [← Finset.card_image_of_injective _ (Option.some_injective _)]
            exact (Finset.card_le_card hsub2).trans (by omega)
          omega
        have hmiss1 : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∉ S)).card = 1 := by
          have hsub : S ⊆ (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).image some := by
            intro x hx
            cases x with
            | none => exact False.elim (hnone_not hx)
            | some i => exact Finset.mem_image_of_mem _ (by simp [hx])
          have h2 : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).card := by
            have := (Finset.card_le_card hsub).trans Finset.card_image_le
            omega
          have h2u : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).card ≤ 3 := by
            have hsub2 : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).image some ⊆ S := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
            rw [← Finset.card_image_of_injective _ (Option.some_injective _)]
            exact (Finset.card_le_card hsub2).trans (by omega)
          have h3' : (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∈ S)).card +
                     (Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∉ S)).card = 4 := by
            simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
              (p := fun i => (some i : Option (Fin 4)) ∈ S)
          omega
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hmiss1
        have hi0_not : (some i0 : Option (Fin 4)) ∉ S := by
          have : i0 ∈ Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∉ S) := by rw [hi0]; simp
          simp at this; exact this
        have hall_other : ∀ j : Fin 4, j ≠ i0 → (some j : Option (Fin 4)) ∈ S := by
          intro j hj; by_contra hnot
          have : j ∈ Finset.univ.filter (fun i : Fin 4 => (some i : Option (Fin 4)) ∉ S) := by simp [hnot]
          rw [hi0, Finset.mem_singleton] at this; exact hj this
        let j0 : Fin 4 := i0 + 1
        have he1 : s((none : Option (Fin 4)), some j0) ∈ (wheelGraph 4).edgeSet := trivial
        have he2 : s((some i0 : Option (Fin 4)), some j0) ∈ (wheelGraph 4).edgeSet := by
          change (cycleGraph 4).Adj i0 j0; rw [cycleGraph_adj]; right; simp [j0]
        have hene : s((none : Option (Fin 4)), some j0) ≠ s(some i0, some j0) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by simp)
        obtain ⟨w, hwS, hdw⟩ := hSgen.2 _ he1 _ he2 hene
        apply hdw
        cases w with
        | none => exact False.elim (hnone_not hwS)
        | some k =>
          have hki0 : k ≠ i0 := fun h => hi0_not (h ▸ hwS)
          simp only [edgeDist_mk, wheelGraph_dist]
          have hdec : ∀ a b : Fin 4, b ≠ a →
              min (if (none : Option (Fin 4)) = some b then 0 else if (wheelGraph 4).Adj none (some b) then 1 else 2)
                  (if (some (a + 1) : Option (Fin 4)) = some b then 0 else if (wheelGraph 4).Adj (some (a + 1)) (some b) then 1 else 2) =
              min (if (some a : Option (Fin 4)) = some b then 0 else if (wheelGraph 4).Adj (some a) (some b) then 1 else 2)
                  (if (some (a + 1) : Option (Fin 4)) = some b then 0 else if (wheelGraph 4).Adj (some (a + 1)) (some b) then 1 else 2) := by
            decide
          exact hdec i0 k hki0
  · have hn5 : 5 ≤ n := by omega
    apply le_antisymm ?_ (by omega)
    let ilast : Fin n := ⟨n - 1, by omega⟩
    let S : Finset (Option (Fin n)) := (Finset.univ.erase ilast).image some
    have hScard : S.card = n - 1 := by
      rw [Finset.card_image_of_injective _ (Option.some_injective _),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hScard]
    refine edgeMetricDim_le ⟨by rw [← Finset.card_pos, hScard]; omega, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    by_contra hsame; push Not at hsame
    have hzero : ∀ i : Fin n, i ≠ ilast → ((some i : Option (Fin n)) ∈ e₁ ↔ some i ∈ e₂) := by
      intro i hi
      rw [← edgeDist_eq_zero_iff hconn, ← edgeDist_eq_zero_iff hconn,
          hsame (some i) (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))]
    have hmem_S : ∀ i : Fin n, i ≠ ilast → (some i : Option (Fin n)) ∈ S :=
      fun i hi => Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    have h_not_two : ∀ (e : Sym2 (Option (Fin n))),
        (∃ a : Fin n, e = s(none, some a)) →
        ∀ (b c : Fin n), b ≠ ilast → c ≠ ilast → b ≠ c → ¬ (some b ∈ e ∧ some c ∈ e) := by
      rintro _ ⟨a, rfl⟩ b c _ _ hbc ⟨hb, hc⟩
      simp at hb hc; exact hbc (hb.trans hc.symm)
    have h_spoke_dist : ∀ (a : Fin n) (k : Fin n), k ≠ ilast →
        edgeDist (wheelGraph n) s(none, some a) (some k) = if a = k then 0 else 1 := by
      intro a k _
      simp only [edgeDist_mk, wheelGraph_dist]
      have hnone : (wheelGraph n).Adj none (some k) := trivial
      by_cases h : a = k
      · subst h; simp [hnone]
      · have hne : (some a : Option (Fin n)) ≠ some k := fun heq => h (Option.some.inj heq)
        by_cases hadj : (wheelGraph n).Adj (some a) (some k) <;> simp [h, hne, hnone, hadj]
    have h_rim_has_two : ∀ (a : Fin n), a ≠ ilast → (wheelGraph n).Adj (some a) (some ilast) →
        ∃ k : Fin n, k ≠ ilast ∧ edgeDist (wheelGraph n) s(some a, some ilast) (some k) = 2 := by
      intro a ha hadj
      change (cycleGraph n).Adj a ilast at hadj
      rw [cycleGraph_adj'] at hadj
      have ha_cases : a.val = 0 ∨ a.val = n - 2 := by
        rcases hadj with h | h
        · rw [Fin.val_sub] at h
          have : (n - (n - 1) + a.val) % n = (a.val + 1) % n := by congr 1; omega
          rw [this] at h
          have ha_lt : a.val < n - 1 := by
            have : a.val ≠ n - 1 := fun hv => ha (Fin.ext hv)
            omega
          rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [Fin.val_sub] at h
          have ha_lt : a.val < n - 1 := by
            have : a.val ≠ n - 1 := fun hv => ha (Fin.ext hv)
            omega
          have : (n - a.val + (n - 1)) % n = n - 1 - a.val := by
            rw [show n - a.val + (n - 1) = (n - 1 - a.val) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [this] at h; omega
      rcases ha_cases with ha0 | han2
      · let k : Fin n := ⟨2, by omega⟩
        refine ⟨k, by intro h; have := congrArg Fin.val h; simp [k, ilast] at this; omega, ?_⟩
        simp only [edgeDist_mk, wheelGraph_dist]
        have h1 : ¬ (wheelGraph n).Adj (some a) (some k) := by
          change ¬ (cycleGraph n).Adj a k; rw [cycleGraph_adj']
          intro h; rcases h with h | h
          · rw [Fin.val_sub] at h; dsimp only [k] at h; rw [ha0] at h
            rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Fin.val_sub] at h; dsimp only [k] at h; rw [ha0] at h
            rw [show n - 0 + 2 = 2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
        have h2 : ¬ (wheelGraph n).Adj (some ilast) (some k) := by
          change ¬ (cycleGraph n).Adj ilast k; rw [cycleGraph_adj']
          intro h; rcases h with h | h
          · rw [Fin.val_sub] at h; dsimp only [ilast, k] at h
            rw [show n - 2 + (n - 1) = (n - 3) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Fin.val_sub] at h; dsimp only [ilast, k] at h
            rw [show n - (n - 1) + 2 = 3 by omega, Nat.mod_eq_of_lt (by omega)] at h; omega
        have hne1 : (some a : Option (Fin n)) ≠ some k := by
          intro h; have := congrArg Fin.val (Option.some.inj h); simp [k] at this; omega
        have hne2 : (some ilast : Option (Fin n)) ≠ some k := by
          intro h; have := congrArg Fin.val (Option.some.inj h); simp [ilast, k] at this; omega
        simp [hne1, hne2, h1, h2]
      · let k : Fin n := ⟨1, by omega⟩
        refine ⟨k, by intro h; have := congrArg Fin.val h; simp [k, ilast] at this; omega, ?_⟩
        simp only [edgeDist_mk, wheelGraph_dist]
        have h1 : ¬ (wheelGraph n).Adj (some a) (some k) := by
          change ¬ (cycleGraph n).Adj a k; rw [cycleGraph_adj']
          intro h; rcases h with h | h
          · rw [Fin.val_sub] at h; dsimp only [k] at h; rw [han2] at h
            rw [show n - 1 + (n - 2) = (n - 3) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Fin.val_sub] at h; dsimp only [k] at h; rw [han2] at h
            rw [show n - (n - 2) + 1 = 3 by omega, Nat.mod_eq_of_lt (by omega)] at h; omega
        have h2 : ¬ (wheelGraph n).Adj (some ilast) (some k) := by
          change ¬ (cycleGraph n).Adj ilast k; rw [cycleGraph_adj']
          intro h; rcases h with h | h
          · rw [Fin.val_sub] at h; dsimp only [ilast, k] at h
            rw [show n - 1 + (n - 1) = (n - 2) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Fin.val_sub] at h; dsimp only [ilast, k] at h
            rw [show n - (n - 1) + 1 = 2 by omega, Nat.mod_eq_of_lt (by omega)] at h; omega
        have hne1 : (some a : Option (Fin n)) ≠ some k := by
          intro h; have := congrArg Fin.val (Option.some.inj h); simp [k] at this; omega
        have hne2 : (some ilast : Option (Fin n)) ≠ some k := by
          intro h; have := congrArg Fin.val (Option.some.inj h); simp [ilast, k] at this; omega
        simp [hne1, hne2, h1, h2]
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [SimpleGraph.mem_edgeSet] at he₁ he₂
        cases u₁ with
        | none =>
          cases v₁ with
          | none => exact False.elim (by exact (wheelGraph n).loopless.irrefl none he₁)
          | some a₁ =>
            cases u₂ with
            | none =>
              cases v₂ with
              | none => exact False.elim ((wheelGraph n).loopless.irrefl none he₂)
              | some a₂ =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2]
                  · have := (hzero a₂ h2).mpr (by simp)
                    simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp)
                  simp at this; rw [this]
            | some a₂ =>
              cases v₂ with
              | none =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2, Sym2.eq_swap]
                  · have := (hzero a₂ h2).mpr (by simp)
                    simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp)
                  simp at this; rw [this, Sym2.eq_swap]
              | some b₂ =>
                have hne2 : a₂ ≠ b₂ := fun h => (wheelGraph n).ne_of_adj he₂ (congrArg some h)
                by_cases ha2 : a₂ = ilast
                · subst ha2
                  have hb2 : b₂ ≠ ilast := hne2.symm
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₂ hb2 he₂.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [h_spoke_dist a₁ k hk, Sym2.eq_swap, hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb2 : b₂ = ilast
                  · subst hb2
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₂ ha2 he₂
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [h_spoke_dist a₁ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₁) ⟨a₁, rfl⟩ a₂ b₂ ha2 hb2 hne2
                      ⟨(hzero a₂ ha2).mpr (by simp), (hzero b₂ hb2).mpr (by simp)⟩
        | some a₁ =>
          cases v₁ with
          | none =>
            cases u₂ with
            | none =>
              cases v₂ with
              | none => exact False.elim ((wheelGraph n).loopless.irrefl none he₂)
              | some a₂ =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2, Sym2.eq_swap]
                  · have := (hzero a₂ h2).mpr (by simp)
                    simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp)
                  simp at this; rw [this, Sym2.eq_swap]
            | some a₂ =>
              cases v₂ with
              | none =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2]
                  · have := (hzero a₂ h2).mpr (by simp)
                    simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp)
                  simp at this; rw [this]
              | some b₂ =>
                have hne2 : a₂ ≠ b₂ := fun h => (wheelGraph n).ne_of_adj he₂ (congrArg some h)
                by_cases ha2 : a₂ = ilast
                · subst ha2
                  have hb2 : b₂ ≠ ilast := hne2.symm
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₂ hb2 he₂.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [Sym2.eq_swap (a := some a₁), h_spoke_dist a₁ k hk, Sym2.eq_swap, hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb2 : b₂ = ilast
                  · subst hb2
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₂ ha2 he₂
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [Sym2.eq_swap (a := some a₁), h_spoke_dist a₁ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₁) ⟨a₁, rfl⟩ a₂ b₂ ha2 hb2 hne2
                      ⟨by rw [Sym2.eq_swap]; exact (hzero a₂ ha2).mpr (by simp),
                       by rw [Sym2.eq_swap]; exact (hzero b₂ hb2).mpr (by simp)⟩
          | some b₁ =>
            have hne1 : a₁ ≠ b₁ := fun h => (wheelGraph n).ne_of_adj he₁ (congrArg some h)
            cases u₂ with
            | none =>
              cases v₂ with
              | none => exact False.elim ((wheelGraph n).loopless.irrefl none he₂)
              | some a₂ =>
                by_cases ha1 : a₁ = ilast
                · subst ha1
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₁ hne1.symm he₁.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [h_spoke_dist a₂ k hk, Sym2.eq_swap (a := some ilast), hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb1 : b₁ = ilast
                  · subst hb1
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₁ ha1 he₁
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [h_spoke_dist a₂ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₂) ⟨a₂, rfl⟩ a₁ b₁ ha1 hb1 hne1
                      ⟨(hzero a₁ ha1).mp (by simp), (hzero b₁ hb1).mp (by simp)⟩
            | some a₂ =>
              cases v₂ with
              | none =>
                by_cases ha1 : a₁ = ilast
                · subst ha1
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₁ hne1.symm he₁.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [Sym2.eq_swap (a := some a₂), h_spoke_dist a₂ k hk, Sym2.eq_swap (a := some ilast), hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb1 : b₁ = ilast
                  · subst hb1
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₁ ha1 he₁
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [Sym2.eq_swap (a := some a₂), h_spoke_dist a₂ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₂) ⟨a₂, rfl⟩ a₁ b₁ ha1 hb1 hne1
                      ⟨by rw [Sym2.eq_swap]; exact (hzero a₁ ha1).mp (by simp),
                       by rw [Sym2.eq_swap]; exact (hzero b₁ hb1).mp (by simp)⟩
              | some b₂ =>
                have hne2 : a₂ ≠ b₂ := fun h => (wheelGraph n).ne_of_adj he₂ (congrArg some h)
                apply hne
                by_cases ha1 : a₁ = ilast
                · subst ha1
                  have hb1_in : some b₁ ∈ s(some a₂, some b₂) := (hzero b₁ hne1.symm).mp (by simp)
                  simp only [Sym2.mem_iff, Option.some.injEq] at hb1_in
                  rcases hb1_in with rfl | rfl
                  · by_cases hb2 : b₂ = ilast
                    · rw [hb2, Sym2.eq_swap]
                    · have := (hzero b₂ hb2).mpr (by simp)
                      simp only [Sym2.mem_iff, Option.some.injEq] at this
                      rcases this with h | h
                      · exact False.elim (hb2 h)
                      · exact False.elim (hne2 h.symm)
                  · by_cases ha2 : a₂ = ilast
                    · rw [ha2]
                    · have := (hzero a₂ ha2).mpr (by simp)
                      simp only [Sym2.mem_iff, Option.some.injEq] at this
                      rcases this with h | h
                      · exact False.elim (ha2 h)
                      · exact False.elim (hne2 h)
                · by_cases hb1 : b₁ = ilast
                  · subst hb1
                    have ha1_in : some a₁ ∈ s(some a₂, some b₂) := (hzero a₁ ha1).mp (by simp)
                    simp only [Sym2.mem_iff, Option.some.injEq] at ha1_in
                    rcases ha1_in with rfl | rfl
                    · by_cases hb2 : b₂ = ilast
                      · rw [hb2]
                      · have := (hzero b₂ hb2).mpr (by simp)
                        simp only [Sym2.mem_iff, Option.some.injEq] at this
                        rcases this with h | h
                        · exact False.elim (hne2 h.symm)
                        · exact False.elim (hb2 h)
                    · by_cases ha2 : a₂ = ilast
                      · rw [ha2, Sym2.eq_swap]
                      · have := (hzero a₂ ha2).mpr (by simp)
                        simp only [Sym2.mem_iff, Option.some.injEq] at this
                        rcases this with h | h
                        · exact False.elim (hne2 h)
                        · exact False.elim (ha2 h)
                  · have ha1_in := (hzero a₁ ha1).mp (by simp)
                    have hb1_in := (hzero b₁ hb1).mp (by simp)
                    simp only [Sym2.mem_iff, Option.some.injEq] at ha1_in hb1_in
                    rcases ha1_in with rfl | rfl <;> rcases hb1_in with rfl | rfl
                    · exact False.elim (hne1 rfl)
                    · rfl
                    · exact Sym2.eq_swap
                    · exact False.elim (hne1 rfl)

/-- Proposition 6 -/
def claim_6 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    edgeMetricDim (fanGraph n) = if n ≤ 3 then n else n - 1

theorem prove_claim_6 : claim_6 := by
  intro n hn
  have hconn := fanGraph_connected n
  have hcard : Fintype.card (Option (Fin n)) = n + 1 := by simp
  have hdeg0 : ∀ [DecidableRel (fanGraph n).Adj], (fanGraph n).degree none = n := by
    intro _
    have : (fanGraph n).neighborFinset none = Finset.univ.image some := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
      cases x <;> simp [fanGraph]
    rw [SimpleGraph.degree, this, Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.card_univ, Fintype.card_fin]
  have hbound : edgeMetricDim (fanGraph n) = n ∨ edgeMetricDim (fanGraph n) = n - 1 := by
    classical
    have h := prove_claim_18 (Option (Fin n)) (fanGraph n) (by simp; omega) hconn
      ⟨none, by rw [hdeg0, hcard]; omega⟩
    rw [hcard] at h
    simpa using h
  split_ifs with hle3
  · interval_cases n
    · apply le_antisymm
      · exact edgeMetricDim_le_card_sub_one hconn (by simp)
      · exact one_le_edgeMetricDim hconn
    · have htop : fanGraph 2 = ⊤ := by
        ext u v; cases u with | none => cases v <;> simp [fanGraph] | some a => cases v with
          | none => simp [fanGraph]
          | some b => fin_cases a <;> fin_cases b <;> simp [fanGraph, pathGraph_adj]
      rw [htop]
      have f : (⊤ : SimpleGraph (Option (Fin 2))) ≃g (⊤ : SimpleGraph (Fin 3)) :=
        ⟨Fintype.equivFinOfCardEq (by simp), by simp⟩
      rw [iso_edgeMetricDim f]
      exact edgeMetricDim_completeGraph 3 (by omega)
    · rcases hbound with h3 | h2
      · exact h3
      · exfalso
        obtain ⟨S, hSgen, hScard⟩ := exists_edgeMetricBasis hconn
        rw [h2] at hScard
        have hmiss : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∉ S)).card ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          have hene : s((none : Option (Fin 3)), some i) ≠ s(none, some j) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h⟩ | ⟨h, _⟩
            · exact hij (Option.some.inj h)
            · exact absurd h (by simp)
          obtain ⟨w, hwS, hdw⟩ := hSgen.2 _ (by trivial) _ (by trivial) hene
          apply hdw
          simp only [edgeDist_mk, fanGraph_dist]
          cases w with
          | none => simp
          | some k =>
            have hki : some i ≠ some k := fun h => hi (h ▸ hwS)
            have hkj : some j ≠ some k := fun h => hj (h ▸ hwS)
            simp only [fanGraph, hki, hkj, reduceCtorEq, ↓reduceIte]
            split_ifs <;> omega
        have hnone_not : (none : Option (Fin 3)) ∉ S := by
          intro hnone
          have hsub : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).image some ⊆ S.erase none := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_erase.mpr ⟨by simp, hi⟩
          have h4' : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).card ≤ 1 := by
            rw [← Finset.card_image_of_injective _ (Option.some_injective _)]
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hnone, hScard])
          have h3' : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).card +
                     (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∉ S)).card = 3 := by
            simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
              (p := fun i => (some i : Option (Fin 3)) ∈ S)
          omega
        have hmiss1 : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∉ S)).card = 1 := by
          have hsub : S ⊆ (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).image some := by
            intro x hx
            cases x with
            | none => exact False.elim (hnone_not hx)
            | some i => exact Finset.mem_image_of_mem _ (by simp [hx])
          have h2' : 2 ≤ (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).card := by
            have := (Finset.card_le_card hsub).trans Finset.card_image_le; omega
          have h2u : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).card ≤ 2 := by
            have hsub2 : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).image some ⊆ S := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
            rw [← Finset.card_image_of_injective _ (Option.some_injective _)]
            exact (Finset.card_le_card hsub2).trans (by omega)
          have h3' : (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∈ S)).card +
                     (Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∉ S)).card = 3 := by
            simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
              (p := fun i => (some i : Option (Fin 3)) ∈ S)
          omega
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hmiss1
        have hi0_not : (some i0 : Option (Fin 3)) ∉ S := by
          have : i0 ∈ Finset.univ.filter (fun i : Fin 3 => (some i : Option (Fin 3)) ∉ S) := by rw [hi0]; simp
          simp at this; exact this
        have hcheck : ∀ e₁ e₂ : Sym2 (Option (Fin 3)),
            e₁ ∈ (fanGraph 3).edgeSet → e₂ ∈ (fanGraph 3).edgeSet → e₁ ≠ e₂ →
            (∀ k : Fin 3, k ≠ i0 → edgeDist (fanGraph 3) e₁ (some k) = edgeDist (fanGraph 3) e₂ (some k)) → False := by
          intro e₁ e₂ he₁ he₂ hne hall
          obtain ⟨w, hwS, hdw⟩ := hSgen.2 _ he₁ _ he₂ hne
          cases w with
          | none => exact hnone_not hwS
          | some k => exact hdw (hall k (fun h => hi0_not (h ▸ hwS)))
        fin_cases i0
        · exact hcheck s(none, some 1) s(some 0, some 1) (by trivial) (by simp [fanGraph, pathGraph_adj])
            (by decide) (fun k hk => by
              simp only [edgeDist_mk, fanGraph_dist]
              revert k hk; decide)
        · exact hcheck s(none, some 0) s(some 0, some 1) (by trivial) (by simp [fanGraph, pathGraph_adj])
            (by decide) (fun k hk => by
              simp only [edgeDist_mk, fanGraph_dist]
              revert k hk; decide)
        · exact hcheck s(none, some 1) s(some 1, some 2) (by trivial) (by simp [fanGraph, pathGraph_adj])
            (by decide) (fun k hk => by
              simp only [edgeDist_mk, fanGraph_dist]
              revert k hk; decide)
  · have hn4 : 4 ≤ n := by omega
    apply le_antisymm ?_ (by omega)
    let ilast : Fin n := ⟨n - 1, by omega⟩
    let S : Finset (Option (Fin n)) := (Finset.univ.erase ilast).image some
    have hScard : S.card = n - 1 := by
      rw [Finset.card_image_of_injective _ (Option.some_injective _),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hScard]
    refine edgeMetricDim_le ⟨by rw [← Finset.card_pos, hScard]; omega, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    by_contra hsame; push Not at hsame
    have hzero : ∀ i : Fin n, i ≠ ilast → ((some i : Option (Fin n)) ∈ e₁ ↔ some i ∈ e₂) := by
      intro i hi
      rw [← edgeDist_eq_zero_iff hconn, ← edgeDist_eq_zero_iff hconn,
          hsame (some i) (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))]
    have hmem_S : ∀ i : Fin n, i ≠ ilast → (some i : Option (Fin n)) ∈ S :=
      fun i hi => Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    have h_not_two : ∀ (e : Sym2 (Option (Fin n))),
        (∃ a : Fin n, e = s(none, some a)) →
        ∀ (b c : Fin n), b ≠ ilast → c ≠ ilast → b ≠ c → ¬ (some b ∈ e ∧ some c ∈ e) := by
      rintro _ ⟨a, rfl⟩ b c _ _ hbc ⟨hb, hc⟩
      simp at hb hc; exact hbc (hb.trans hc.symm)
    have h_spoke_dist : ∀ (a k : Fin n), k ≠ ilast →
        edgeDist (fanGraph n) s(none, some a) (some k) = if a = k then 0 else 1 := by
      intro a k _
      simp only [edgeDist_mk, fanGraph_dist]
      have hnone : (fanGraph n).Adj none (some k) := trivial
      by_cases h : a = k
      · subst h; simp [hnone]
      · have hne : (some a : Option (Fin n)) ≠ some k := fun heq => h (Option.some.inj heq)
        by_cases hadj : (fanGraph n).Adj (some a) (some k) <;> simp [h, hne, hnone, hadj]
    have h_rim_has_two : ∀ (a : Fin n), a ≠ ilast → (fanGraph n).Adj (some a) (some ilast) →
        ∃ k : Fin n, k ≠ ilast ∧ edgeDist (fanGraph n) s(some a, some ilast) (some k) = 2 := by
      intro a ha hadj
      change (pathGraph n).Adj a ilast at hadj
      rw [pathGraph_adj] at hadj
      have ha_eq : a.val = n - 2 := by simp [ilast] at hadj; omega
      let k : Fin n := ⟨0, by omega⟩
      refine ⟨k, by intro h; have := congrArg Fin.val h; simp [k, ilast] at this; omega, ?_⟩
      simp only [edgeDist_mk, fanGraph_dist]
      have h1 : ¬ (fanGraph n).Adj (some a) (some k) := by
        change ¬ (pathGraph n).Adj a k; rw [pathGraph_adj]; simp [k]; omega
      have h2 : ¬ (fanGraph n).Adj (some ilast) (some k) := by
        change ¬ (pathGraph n).Adj ilast k; rw [pathGraph_adj]; simp [ilast, k]; omega
      have hne1 : (some a : Option (Fin n)) ≠ some k := by
        intro h; have := congrArg Fin.val (Option.some.inj h); simp [k] at this; omega
      have hne2 : (some ilast : Option (Fin n)) ≠ some k := by
        intro h; have := congrArg Fin.val (Option.some.inj h); simp [ilast, k] at this; omega
      simp [hne1, hne2, h1, h2]
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [SimpleGraph.mem_edgeSet] at he₁ he₂
        cases u₁ with
        | none =>
          cases v₁ with
          | none => exact False.elim ((fanGraph n).loopless.irrefl none he₁)
          | some a₁ =>
            cases u₂ with
            | none =>
              cases v₂ with
              | none => exact False.elim ((fanGraph n).loopless.irrefl none he₂)
              | some a₂ =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2]
                  · have := (hzero a₂ h2).mpr (by simp); simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp); simp at this; rw [this]
            | some a₂ =>
              cases v₂ with
              | none =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2, Sym2.eq_swap]
                  · have := (hzero a₂ h2).mpr (by simp); simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp); simp at this; rw [this, Sym2.eq_swap]
              | some b₂ =>
                have hne2 : a₂ ≠ b₂ := fun h => (fanGraph n).ne_of_adj he₂ (congrArg some h)
                by_cases ha2 : a₂ = ilast
                · subst ha2
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₂ hne2.symm he₂.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [h_spoke_dist a₁ k hk, Sym2.eq_swap, hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb2 : b₂ = ilast
                  · subst hb2
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₂ ha2 he₂
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [h_spoke_dist a₁ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₁) ⟨a₁, rfl⟩ a₂ b₂ ha2 hb2 hne2
                      ⟨(hzero a₂ ha2).mpr (by simp), (hzero b₂ hb2).mpr (by simp)⟩
        | some a₁ =>
          cases v₁ with
          | none =>
            cases u₂ with
            | none =>
              cases v₂ with
              | none => exact False.elim ((fanGraph n).loopless.irrefl none he₂)
              | some a₂ =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2, Sym2.eq_swap]
                  · have := (hzero a₂ h2).mpr (by simp); simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp); simp at this; rw [this, Sym2.eq_swap]
            | some a₂ =>
              cases v₂ with
              | none =>
                apply hne
                by_cases h1 : a₁ = ilast
                · subst h1
                  by_cases h2 : a₂ = ilast
                  · rw [h2]
                  · have := (hzero a₂ h2).mpr (by simp); simp at this; exact False.elim (h2 this)
                · have := (hzero a₁ h1).mp (by simp); simp at this; rw [this]
              | some b₂ =>
                have hne2 : a₂ ≠ b₂ := fun h => (fanGraph n).ne_of_adj he₂ (congrArg some h)
                by_cases ha2 : a₂ = ilast
                · subst ha2
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₂ hne2.symm he₂.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [Sym2.eq_swap (a := some a₁), h_spoke_dist a₁ k hk, Sym2.eq_swap, hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb2 : b₂ = ilast
                  · subst hb2
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₂ ha2 he₂
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [Sym2.eq_swap (a := some a₁), h_spoke_dist a₁ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₁) ⟨a₁, rfl⟩ a₂ b₂ ha2 hb2 hne2
                      ⟨by rw [Sym2.eq_swap]; exact (hzero a₂ ha2).mpr (by simp),
                       by rw [Sym2.eq_swap]; exact (hzero b₂ hb2).mpr (by simp)⟩
          | some b₁ =>
            have hne1 : a₁ ≠ b₁ := fun h => (fanGraph n).ne_of_adj he₁ (congrArg some h)
            cases u₂ with
            | none =>
              cases v₂ with
              | none => exact False.elim ((fanGraph n).loopless.irrefl none he₂)
              | some a₂ =>
                by_cases ha1 : a₁ = ilast
                · subst ha1
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₁ hne1.symm he₁.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [h_spoke_dist a₂ k hk, Sym2.eq_swap (a := some ilast), hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb1 : b₁ = ilast
                  · subst hb1
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₁ ha1 he₁
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [h_spoke_dist a₂ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₂) ⟨a₂, rfl⟩ a₁ b₁ ha1 hb1 hne1
                      ⟨(hzero a₁ ha1).mp (by simp), (hzero b₁ hb1).mp (by simp)⟩
            | some a₂ =>
              cases v₂ with
              | none =>
                by_cases ha1 : a₁ = ilast
                · subst ha1
                  obtain ⟨k, hk, hdk⟩ := h_rim_has_two b₁ hne1.symm he₁.symm
                  have hk_eq := hsame (some k) (hmem_S k hk)
                  rw [Sym2.eq_swap (a := some a₂), h_spoke_dist a₂ k hk, Sym2.eq_swap (a := some ilast), hdk] at hk_eq
                  split_ifs at hk_eq <;> omega
                · by_cases hb1 : b₁ = ilast
                  · subst hb1
                    obtain ⟨k, hk, hdk⟩ := h_rim_has_two a₁ ha1 he₁
                    have hk_eq := hsame (some k) (hmem_S k hk)
                    rw [Sym2.eq_swap (a := some a₂), h_spoke_dist a₂ k hk, hdk] at hk_eq
                    split_ifs at hk_eq <;> omega
                  · exact h_not_two s(none, some a₂) ⟨a₂, rfl⟩ a₁ b₁ ha1 hb1 hne1
                      ⟨by rw [Sym2.eq_swap]; exact (hzero a₁ ha1).mp (by simp),
                       by rw [Sym2.eq_swap]; exact (hzero b₁ hb1).mp (by simp)⟩
              | some b₂ =>
                have hne2 : a₂ ≠ b₂ := fun h => (fanGraph n).ne_of_adj he₂ (congrArg some h)
                apply hne
                by_cases ha1 : a₁ = ilast
                · subst ha1
                  have hb1_in := (hzero b₁ hne1.symm).mp (by simp)
                  simp only [Sym2.mem_iff, Option.some.injEq] at hb1_in
                  rcases hb1_in with rfl | rfl
                  · by_cases hb2 : b₂ = ilast
                    · rw [hb2, Sym2.eq_swap]
                    · have := (hzero b₂ hb2).mpr (by simp); simp only [Sym2.mem_iff, Option.some.injEq] at this
                      rcases this with h | h <;> [exact False.elim (hb2 h); exact False.elim (hne2 h.symm)]
                  · by_cases ha2 : a₂ = ilast
                    · rw [ha2]
                    · have := (hzero a₂ ha2).mpr (by simp); simp only [Sym2.mem_iff, Option.some.injEq] at this
                      rcases this with h | h <;> [exact False.elim (ha2 h); exact False.elim (hne2 h)]
                · by_cases hb1 : b₁ = ilast
                  · subst hb1
                    have ha1_in := (hzero a₁ ha1).mp (by simp)
                    simp only [Sym2.mem_iff, Option.some.injEq] at ha1_in
                    rcases ha1_in with rfl | rfl
                    · by_cases hb2 : b₂ = ilast
                      · rw [hb2]
                      · have := (hzero b₂ hb2).mpr (by simp); simp only [Sym2.mem_iff, Option.some.injEq] at this
                        rcases this with h | h <;> [exact False.elim (hne2 h.symm); exact False.elim (hb2 h)]
                    · by_cases ha2 : a₂ = ilast
                      · rw [ha2, Sym2.eq_swap]
                      · have := (hzero a₂ ha2).mpr (by simp); simp only [Sym2.mem_iff, Option.some.injEq] at this
                        rcases this with h | h <;> [exact False.elim (hne2 h); exact False.elim (ha2 h)]
                  · have ha1_in := (hzero a₁ ha1).mp (by simp)
                    have hb1_in := (hzero b₁ hb1).mp (by simp)
                    simp only [Sym2.mem_iff, Option.some.injEq] at ha1_in hb1_in
                    rcases ha1_in with rfl | rfl <;> rcases hb1_in with rfl | rfl
                    · exact False.elim (hne1 rfl)
                    · rfl
                    · exact Sym2.eq_swap
                    · exact False.elim (hne1 rfl)

/-- Example 10 (as printed: claims dim(W_{1,6}) = 2 and edim(W_{1,6}) > 2 dim(W_{1,6})) -/
def claim_10 : Prop :=
  edgeMetricDim (wheelGraph 6) = 5 ∧ metricDim (wheelGraph 6) = 2 ∧
  edgeMetricDim (wheelGraph 6) > 2 * metricDim (wheelGraph 6)

theorem refute_claim_10 : ¬ claim_10 := by
  rintro ⟨_, hdim, _⟩
  have hconn := wheelGraph_connected 6
  obtain ⟨S, hScard, hSgen⟩ := exists_metricBasis hconn
  rw [hdim] at hScard
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hScard
  have hfail : ∃ u v : Option (Fin 6), u ≠ v ∧
      (wheelGraph 6).dist x u = (wheelGraph 6).dist x v ∧
      (wheelGraph 6).dist y u = (wheelGraph 6).dist y v := by
    let dist6 : Option (Fin 6) → Option (Fin 6) → ℕ :=
      fun a b => match a, b with
        | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some i, some j => if i = j then 0 else if i - j = 1 ∨ j - i = 1 then 1 else 2
    have hdist_eq : ∀ a b : Option (Fin 6), (wheelGraph 6).dist a b = dist6 a b := by
      intro a b
      rw [wheelGraph_dist]
      cases a <;> cases b <;> simp [dist6, wheelGraph, cycleGraph_adj]
    have hdec : ∀ a b : Option (Fin 6), a ≠ b →
        ∃ u ∈ (Finset.univ : Finset (Option (Fin 6))),
        ∃ v ∈ (Finset.univ : Finset (Option (Fin 6))),
          u ≠ v ∧ dist6 a u = dist6 a v ∧ dist6 b u = dist6 b v := by
      decide
    obtain ⟨u, _, v, _, huv, hx, hy⟩ := hdec x y hxy
    exact ⟨u, v, huv, by rw [hdist_eq, hdist_eq]; exact hx, by rw [hdist_eq, hdist_eq]; exact hy⟩
  obtain ⟨u, v, huv, hx, hy⟩ := hfail
  obtain ⟨w, hw, hdw⟩ := hSgen.2 u v huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact hdw hx
  · exact hdw hy

/-- Proposition 11 -/
def claim_11 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n ∧ G.Connected ∧
      (edgeMetricDim G : ℤ) - (metricDim G : ℤ) ≥ (q : ℤ)

theorem prove_claim_11 : claim_11 := by
  intro q hq
  let m := q + 2
  have hm3 : 3 ≤ m := by omega
  let N := 2 * m
  have hmul_mod : ∀ a : ℕ, (2 * a) % N = 2 * (a % m) := fun a => Nat.mul_mod_mul_left 2 a m
  have hN6 : 6 ≤ N := by omega
  let e : Option (Fin N) ≃ Fin (N + 1) := Fintype.equivFinOfCardEq (by simp)
  let G : SimpleGraph (Fin (N + 1)) := SimpleGraph.comap e.symm (wheelGraph N)
  have iso : wheelGraph N ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      simp [G]
  }
  have hconnW := wheelGraph_connected N
  have hconnG : G.Connected := iso.connected_iff.mp hconnW
  have hedW : edgeMetricDim (wheelGraph N) = N - 1 := by
    have h := prove_claim_5 N (by omega)
    have hne34 : ¬ (N = 3 ∨ N = 4) := by omega
    simpa [hne34] using h
  have hedG : edgeMetricDim G = N - 1 := by
    rw [← iso_edgeMetricDim iso, hedW]
  have hdimW : metricDim (wheelGraph N) ≤ m := by
    let S : Finset (Option (Fin N)) :=
      Finset.univ.image (fun i : Fin m => some ⟨2 * i.val, by omega⟩)
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j h
        have := congrArg Fin.val (Option.some.inj h)
        simp only [Fin.val_mk] at this
        exact Fin.ext (by omega)
    rw [← hScard]
    refine metricDim_le ⟨by rw [← Finset.card_pos, hScard]; omega, fun x y hxy => ?_⟩
    by_contra hsame; push Not at hsame
    have hdist_S : ∀ u : Option (Fin N), ∀ i : Fin m,
        (wheelGraph N).dist (some ⟨2 * i.val, by omega⟩) u =
        match u with
        | none => 1
        | some j => if j.val = 2 * i.val then 0
                    else if (j.val + 1) % N = 2 * i.val ∨ (2 * i.val + 1) % N = j.val then 1
                    else 2 := by
      intro u i
      rw [wheelGraph_dist]
      cases u with
      | none => simp [wheelGraph]
      | some j =>
        simp only [Option.some.injEq, Fin.ext_iff]
        by_cases heq : 2 * i.val = j.val
        · simp [heq]
        · have heq' : j.val ≠ 2 * i.val := fun h => heq h.symm
          simp only [heq, heq', ↓reduceIte]
          have hadj_iff : (wheelGraph N).Adj (some ⟨2 * i.val, by omega⟩) (some j) ↔
              (j.val + 1) % N = 2 * i.val ∨ (2 * i.val + 1) % N = j.val := by
            change (cycleGraph N).Adj ⟨2 * i.val, by omega⟩ j ↔ _
            rw [cycleGraph_adj']
            simp only [Fin.val_sub]
            constructor
            · rintro (h | h)
              · by_cases hlt : j.val ≤ 2 * i.val
                · have hmod : (N - j.val + 2 * i.val) % N = 2 * i.val - j.val := by
                    rw [show N - j.val + 2 * i.val = (2 * i.val - j.val) + N by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod] at h
                  left; rw [Nat.mod_eq_of_lt (by omega)]; omega
                · have hmod : (N - j.val + 2 * i.val) % N = N - j.val + 2 * i.val :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [hmod] at h
                  left; rw [show j.val + 1 = N by omega, Nat.mod_self]; omega
              · by_cases hlt : 2 * i.val ≤ j.val
                · have hmod : (N - 2 * i.val + j.val) % N = j.val - 2 * i.val := by
                    rw [show N - 2 * i.val + j.val = (j.val - 2 * i.val) + N by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod] at h
                  right; rw [Nat.mod_eq_of_lt (by omega)]; omega
                · have hmod : (N - 2 * i.val + j.val) % N = N - 2 * i.val + j.val :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [hmod] at h
                  omega
            · rintro (h | h)
              · left
                by_cases hlt : j.val + 1 < N
                · rw [Nat.mod_eq_of_lt hlt] at h
                  rw [show N - j.val + 2 * i.val = 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · rw [show j.val + 1 = N by omega, Nat.mod_self] at h
                  rw [show N - j.val + 2 * i.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
              · right
                rw [Nat.mod_eq_of_lt (by omega)] at h
                rw [show N - 2 * i.val + j.val = 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp [hadj_iff]
    have hsi : ∀ i : Fin m, (wheelGraph N).dist (some ⟨2 * i.val, by omega⟩) x =
        (wheelGraph N).dist (some ⟨2 * i.val, by omega⟩) y :=
      fun i => hsame _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    cases x with
    | none =>
      cases y with
      | none => exact hxy rfl
      | some j =>
        by_cases hj : j.val % 2 = 0
        · have h0 := hsi ⟨j.val / 2, by omega⟩
          rw [hdist_S, hdist_S] at h0
          simp only [show 2 * (j.val / 2) = j.val by omega, ↓reduceIte] at h0
          omega
        · let i_far : Fin m := ⟨(j.val / 2 + 2) % m, Nat.mod_lt _ (by omega)⟩
          have hf := hsi i_far
          rw [hdist_S, hdist_S] at hf
          have hne_val : j.val ≠ 2 * i_far.val := by omega
          have h1 : (j.val + 1) % N ≠ 2 * i_far.val := by
            intro h
            have : (j.val + 1) % N = 2 * ((j.val / 2 + 1) % m) := by
              rw [show j.val + 1 = 2 * (j.val / 2 + 1) by omega, hmul_mod]
            rw [this] at h
            have : (j.val / 2 + 1) % m = (j.val / 2 + 2) % m := by
              simp only [i_far] at h; omega
            have hlt1 : (j.val / 2 + 1) % m < m := Nat.mod_lt _ (by omega)
            have hstep : (j.val / 2 + 2) % m = ((j.val / 2 + 1) % m + 1) % m := by
              rw [Nat.add_mod ((j.val / 2 + 1) % m), Nat.mod_mod, ← Nat.add_mod]
            rw [hstep] at this
            by_cases hm1 : (j.val / 2 + 1) % m + 1 < m
            · rw [Nat.mod_eq_of_lt hm1] at this; omega
            · rw [show (j.val / 2 + 1) % m + 1 = m by omega, Nat.mod_self] at this; omega
          have h2 : (2 * i_far.val + 1) % N ≠ j.val := by
            intro h
            rw [Nat.mod_eq_of_lt (by omega)] at h
            have : j.val / 2 = i_far.val := by omega
            have hlt0 : j.val / 2 < m := by omega
            have : j.val / 2 = (j.val / 2 + 2) % m := this
            by_cases hm2 : j.val / 2 + 2 < m
            · rw [Nat.mod_eq_of_lt hm2] at this; omega
            · rw [show j.val / 2 + 2 = (j.val / 2 + 2 - m) + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this
              omega
          simp only [hne_val, h1, h2, or_self, ↓reduceIte] at hf
          omega
    | some j₁ =>
      cases y with
      | none =>
        by_cases hj : j₁.val % 2 = 0
        · have h0 := hsi ⟨j₁.val / 2, by omega⟩
          rw [hdist_S, hdist_S] at h0
          simp only [show 2 * (j₁.val / 2) = j₁.val by omega, ↓reduceIte] at h0
          omega
        · let i_far : Fin m := ⟨(j₁.val / 2 + 2) % m, Nat.mod_lt _ (by omega)⟩
          have hf := hsi i_far
          rw [hdist_S, hdist_S] at hf
          have hne_val : j₁.val ≠ 2 * i_far.val := by omega
          have h1 : (j₁.val + 1) % N ≠ 2 * i_far.val := by
            intro h
            have : (j₁.val + 1) % N = 2 * ((j₁.val / 2 + 1) % m) := by
              rw [show j₁.val + 1 = 2 * (j₁.val / 2 + 1) by omega, hmul_mod]
            rw [this] at h
            have : (j₁.val / 2 + 1) % m = (j₁.val / 2 + 2) % m := by
              simp only [i_far] at h; omega
            have hlt1 : (j₁.val / 2 + 1) % m < m := Nat.mod_lt _ (by omega)
            have hstep : (j₁.val / 2 + 2) % m = ((j₁.val / 2 + 1) % m + 1) % m := by
              rw [Nat.add_mod ((j₁.val / 2 + 1) % m), Nat.mod_mod, ← Nat.add_mod]
            rw [hstep] at this
            by_cases hm1 : (j₁.val / 2 + 1) % m + 1 < m
            · rw [Nat.mod_eq_of_lt hm1] at this; omega
            · rw [show (j₁.val / 2 + 1) % m + 1 = m by omega, Nat.mod_self] at this; omega
          have h2 : (2 * i_far.val + 1) % N ≠ j₁.val := by
            intro h
            rw [Nat.mod_eq_of_lt (by omega)] at h
            have : j₁.val / 2 = i_far.val := by omega
            have hlt0 : j₁.val / 2 < m := by omega
            have : j₁.val / 2 = (j₁.val / 2 + 2) % m := this
            by_cases hm2 : j₁.val / 2 + 2 < m
            · rw [Nat.mod_eq_of_lt hm2] at this; omega
            · rw [show j₁.val / 2 + 2 = (j₁.val / 2 + 2 - m) + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this
              omega
          simp only [hne_val, h1, h2, or_self, ↓reduceIte] at hf
          omega
      | some j₂ =>
        by_cases hj1 : j₁.val % 2 = 0
        · have h0 := hsi ⟨j₁.val / 2, by omega⟩
          rw [hdist_S, hdist_S] at h0
          simp only [Fin.val_mk, show 2 * (j₁.val / 2) = j₁.val by omega, ↓reduceIte] at h0
          by_cases heq : j₂.val = j₁.val
          · exact hxy (congrArg some (Fin.ext (by omega)))
          · simp only [heq, ↓reduceIte] at h0; split_ifs at h0 <;> omega
        · by_cases hj2 : j₂.val % 2 = 0
          · have h0 := hsi ⟨j₂.val / 2, by omega⟩
            rw [hdist_S, hdist_S] at h0
            simp only [Fin.val_mk, show 2 * (j₂.val / 2) = j₂.val by omega, ↓reduceIte] at h0
            by_cases heq : j₁.val = j₂.val
            · exact hxy (congrArg some (Fin.ext (by omega)))
            · simp only [heq, ↓reduceIte] at h0; split_ifs at h0 <;> omega
          · let i1 : Fin m := ⟨j₁.val / 2, by omega⟩
            let i2 : Fin m := ⟨(j₁.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩
            have hi1 := hsi i1
            have hi2 := hsi i2
            rw [hdist_S, hdist_S] at hi1 hi2
            have hne11 : j₁.val ≠ 2 * i1.val := by omega
            have hne21 : j₂.val ≠ 2 * i1.val := by omega
            have hne12 : j₁.val ≠ 2 * i2.val := by omega
            have hne22 : j₂.val ≠ 2 * i2.val := by omega
            have hadj11 : (j₁.val + 1) % N = 2 * i1.val ∨ (2 * i1.val + 1) % N = j₁.val := by
              right; rw [Nat.mod_eq_of_lt (by omega)]; simp [i1]; omega
            have hadj12 : (j₁.val + 1) % N = 2 * i2.val ∨ (2 * i2.val + 1) % N = j₁.val := by
              left
              rw [show j₁.val + 1 = 2 * (j₁.val / 2 + 1) by omega, hmul_mod]
            simp only [hne11, hne21, hadj11, ↓reduceIte] at hi1
            simp only [hne12, hne22, hadj12, ↓reduceIte] at hi2
            have hadj21 : (j₂.val + 1) % N = 2 * i1.val ∨ (2 * i1.val + 1) % N = j₂.val := by
              by_contra h; simp only [h, ↓reduceIte] at hi1; omega
            have hadj22 : (j₂.val + 1) % N = 2 * i2.val ∨ (2 * i2.val + 1) % N = j₂.val := by
              by_contra h; simp only [h, ↓reduceIte] at hi2; omega
            have hq21 : (j₂.val / 2 + 1) % m = i1.val ∨ i1.val = j₂.val / 2 := by
              rcases hadj21 with h | h
              · left
                rw [show j₂.val + 1 = 2 * (j₂.val / 2 + 1) by omega, hmul_mod] at h; omega
              · right; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            have hq22 : (j₂.val / 2 + 1) % m = i2.val ∨ i2.val = j₂.val / 2 := by
              rcases hadj22 with h | h
              · left
                rw [show j₂.val + 1 = 2 * (j₂.val / 2 + 1) by omega, hmul_mod] at h; omega
              · right; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            have hdiv_eq : j₁.val / 2 = j₂.val / 2 := by
              set a := j₁.val / 2
              set b := j₂.val / 2
              have ha : a < m := by omega
              have hb : b < m := by omega
              simp only [i1, i2] at hq21 hq22
              rcases hq21 with h1 | h1
              · rcases hq22 with h2 | h2
                · have : a = (a + 1) % m := h1.symm.trans h2
                  by_cases hlt : a + 1 < m
                  · rw [Nat.mod_eq_of_lt hlt] at this; omega
                  · rw [show a + 1 = m by omega, Nat.mod_self] at this; omega
                · have : a = (a + 2) % m := by
                    have h1' : (b + 1) % m = a := h1
                    have h2' : (a + 1) % m = b := h2
                    calc a = (b + 1) % m := h1'.symm
                      _ = ((a + 1) % m + 1) % m := by rw [h2']
                      _ = ((a + 1) + 1) % m := by rw [Nat.add_mod ((a + 1) % m), Nat.mod_mod, ← Nat.add_mod]
                      _ = (a + 2) % m := by congr 1
                  by_cases hlt2 : a + 2 < m
                  · rw [Nat.mod_eq_of_lt hlt2] at this; omega
                  · rw [show a + 2 = (a + 2 - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this
                    omega
              · exact h1
            exact hxy (congrArg some (Fin.ext (by omega)))
  have hdimG : metricDim G ≤ m := by
    obtain ⟨S, hScard, hSgen⟩ := exists_metricBasis hconnW
    have hgenG : IsMetricGenerator G (S.image iso) := by
      refine ⟨hSgen.1.image iso, fun x y hxy => ?_⟩
      obtain ⟨w, hw, hdw⟩ := hSgen.2 (iso.symm x) (iso.symm y) (fun h => hxy (iso.symm.injective h))
      refine ⟨iso w, Finset.mem_image_of_mem _ hw, ?_⟩
      have hx : iso (iso.symm x) = x := iso.apply_symm_apply x
      have hy : iso (iso.symm y) = y := iso.apply_symm_apply y
      rw [← hx, ← hy, iso_dist iso, iso_dist iso]
      exact hdw
    have hle := metricDim_le hgenG
    rw [Finset.card_image_of_injective _ iso.injective, hScard] at hle
    exact hle.trans hdimW
  refine ⟨N + 1, G, by omega, hconnG, ?_⟩
  omega

/-! Theorem 7: Torus graph C_{4r} □ C_{4t} -/

/-- Theorem 7 -/
def claim_7 : Prop :=
  ∀ r t : ℕ, 1 ≤ r → 1 ≤ t →
    edgeMetricDim (cycleGraph (4 * r) □ cycleGraph (4 * t)) = 3

theorem prove_claim_7 : claim_7 := by
  classical
  intro r t hr ht
  set R := 4 * r
  set T := 4 * t
  set G := cycleGraph R □ cycleGraph T
  have hR : 3 ≤ R := by omega
  have hT : 3 ≤ T := by omega
  have hcR := cycleGraph_connected R hR
  have hcT := cycleGraph_connected T hT
  have hconn : G.Connected := hcR.boxProd hcT
  apply le_antisymm
  · let s0 : Fin R × Fin T := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let s1 : Fin R × Fin T := (⟨0, by omega⟩, ⟨2 * t, by omega⟩)
    let s2 : Fin R × Fin T := (⟨r, by omega⟩, ⟨t, by omega⟩)
    let S : Finset (Fin R × Fin T) := {s0, s1, s2}
    have hScard : S.card ≤ 3 := by
      calc S.card ≤ ({s1, s2} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({s2} : Finset _).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hcyc_adj : ∀ (k : ℕ) (hk : 1 ≤ k) (a b : Fin (4 * k)), (cycleGraph (4 * k)).Adj a b →
        ∃ i : Fin (4 * k), s(a, b) = s(i, ⟨(i.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) := by
      intro k hk a b hab
      rw [cycleGraph_adj'] at hab
      rcases hab with h | h
      · rw [Fin.val_sub] at h
        by_cases hlt : b.val ≤ a.val
        · have hmod : (4 * k - b.val + a.val) % (4 * k) = a.val - b.val := by
            rw [show 4 * k - b.val + a.val = (a.val - b.val) + 4 * k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h
          refine ⟨b, ?_⟩
          have ha : a = ⟨(b.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [ha, Sym2.eq_swap]
        · have hmod : (4 * k - b.val + a.val) % (4 * k) = 4 * k - b.val + a.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod] at h
          refine ⟨b, ?_⟩
          have ha : a = ⟨(b.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [show b.val + 1 = 4 * k by omega, Nat.mod_self]; omega
          rw [ha, Sym2.eq_swap]
      · rw [Fin.val_sub] at h
        by_cases hlt : a.val ≤ b.val
        · have hmod : (4 * k - a.val + b.val) % (4 * k) = b.val - a.val := by
            rw [show 4 * k - a.val + b.val = (b.val - a.val) + 4 * k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h
          refine ⟨a, ?_⟩
          have hb : b = ⟨(a.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hb]
        · have hmod : (4 * k - a.val + b.val) % (4 * k) = 4 * k - a.val + b.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod] at h
          refine ⟨a, ?_⟩
          have hb : b = ⟨(a.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [show a.val + 1 = 4 * k by omega, Nat.mod_self]; omega
          rw [hb]
    have hv_sum : ∀ (k : ℕ) (hk : 1 ≤ k) (x : Fin (4 * k)),
        (cycleGraph (4 * k)).dist x ⟨0, by omega⟩ + (cycleGraph (4 * k)).dist x ⟨2 * k, by omega⟩ = 2 * k := by
      intro k hk x
      rw [cycleGraph_dist (4 * k) (by omega), cycleGraph_dist (4 * k) (by omega)]
      simp only [cycleDistVal, Fin.val_mk]; omega
    have he_sum : ∀ (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k)),
        edgeDist (cycleGraph (4 * k)) s(i, ⟨(i.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ +
        edgeDist (cycleGraph (4 * k)) s(i, ⟨(i.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) ⟨2 * k, by omega⟩ = 2 * k - 1 := by
      intro k hk i
      simp only [edgeDist_mk, cycleGraph_dist (4 * k) (by omega), cycleDistVal, Fin.val_mk]
      by_cases hlt : i.val + 1 < 4 * k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show i.val + 1 = 4 * k by omega, Nat.mod_self]; omega
    have hv_symm : ∀ (k : ℕ) (hk : 1 ≤ k) (x y : Fin (4 * k)),
        (cycleGraph (4 * k)).dist x ⟨0, by omega⟩ = (cycleGraph (4 * k)).dist y ⟨0, by omega⟩ →
        x = y ∨ (x.val + y.val = 4 * k ∧ 0 < x.val ∧ x.val ≠ 2 * k) := by
      intro k hk x y h
      rw [cycleGraph_dist (4 * k) (by omega), cycleGraph_dist (4 * k) (by omega)] at h
      simp only [cycleDistVal, Fin.val_mk] at h
      by_cases hxy : x.val = y.val
      · exact Or.inl (Fin.ext hxy)
      · exact Or.inr ⟨by omega, by omega, by omega⟩
    have he_symm : ∀ (k : ℕ) (hk : 1 ≤ k) (i₁ i₂ : Fin (4 * k)),
        edgeDist (cycleGraph (4 * k)) s(i₁, ⟨(i₁.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ =
        edgeDist (cycleGraph (4 * k)) s(i₂, ⟨(i₂.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ →
        i₁ = i₂ ∨ i₁.val + i₂.val = 4 * k - 1 := by
      intro k hk i₁ i₂ h
      simp only [edgeDist_mk, cycleGraph_dist (4 * k) (by omega), cycleDistVal, Fin.val_mk] at h
      by_cases h1 : i₁.val + 1 < 4 * k <;> by_cases h2 : i₂.val + 1 < 4 * k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
        by_cases heq : i₁.val = i₂.val
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (by omega)
      · rw [Nat.mod_eq_of_lt h1, show i₂.val + 1 = 4 * k by omega, Nat.mod_self] at h
        exact Or.inr (by omega)
      · rw [show i₁.val + 1 = 4 * k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h
        exact Or.inr (by omega)
      · exact Or.inl (Fin.ext (by omega))
    have hv_parity : ∀ (k : ℕ) (hk : 1 ≤ k) (x y : Fin (4 * k)),
        x.val + y.val = 4 * k → 0 < x.val → x.val ≠ 2 * k →
        (cycleGraph (4 * k)).dist x ⟨k, by omega⟩ ≠ (cycleGraph (4 * k)).dist y ⟨k, by omega⟩ ∧
        ((cycleGraph (4 * k)).dist x ⟨k, by omega⟩ + (cycleGraph (4 * k)).dist y ⟨k, by omega⟩) % 2 = 0 := by
      intro k hk x y hxy hpos hne
      rw [cycleGraph_dist (4 * k) (by omega), cycleGraph_dist (4 * k) (by omega)]
      simp only [cycleDistVal, Fin.val_mk]
      omega
    have he_k_val : ∀ (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k)),
        edgeDist (cycleGraph (4 * k)) s(i, ⟨(i.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) ⟨k, by omega⟩ =
          if i.val < k then k - 1 - i.val
          else if i.val < 3 * k then i.val - k
          else 5 * k - 1 - i.val := by
      intro k hk i
      simp only [edgeDist_mk, cycleGraph_dist (4 * k) (by omega), cycleDistVal, Fin.val_mk]
      by_cases hlt : i.val + 1 < 4 * k
      · rw [Nat.mod_eq_of_lt hlt]; split_ifs <;> omega
      · rw [show i.val + 1 = 4 * k by omega, Nat.mod_self]; split_ifs <;> omega
    have he_parity : ∀ (k : ℕ) (hk : 1 ≤ k) (i₁ i₂ : Fin (4 * k)),
        i₁.val + i₂.val = 4 * k - 1 →
        (edgeDist (cycleGraph (4 * k)) s(i₁, ⟨(i₁.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) ⟨k, by omega⟩ +
         edgeDist (cycleGraph (4 * k)) s(i₂, ⟨(i₂.val + 1) % (4 * k), Nat.mod_lt _ (by omega)⟩) ⟨k, by omega⟩) % 2 = 1 := by
      intro k hk i₁ i₂ hsum
      rw [he_k_val k hk i₁, he_k_val k hk i₂]
      split_ifs <;> omega
    have hgen : IsEdgeMetricGenerator G S := by
      refine ⟨by simp [S], fun e₁ he₁ e₂ he₂ hne => ?_⟩
      by_contra hsame; push Not at hsame
      have h0 := hsame s0 (by simp [S])
      have h1 := hsame s1 (by simp [S])
      have h2 := hsame s2 (by simp [S])
      have hedge_form : ∀ e ∈ G.edgeSet,
          (∃ (i : Fin R) (y : Fin T), e = s((i, y), (⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩, y))) ∨
          (∃ (x : Fin R) (j : Fin T), e = s((x, j), (x, ⟨(j.val + 1) % T, Nat.mod_lt _ (by omega)⟩))) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases he with ⟨hR', hy⟩ | ⟨hT', hx⟩
          · left
            obtain ⟨i, hi⟩ := hcyc_adj r hr u.1 v.1 hR'
            refine ⟨i, u.2, ?_⟩
            rw [Sym2.eq_iff] at hi
            rcases hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [show u = (i, u.2) from Prod.ext h1' rfl,
                  show v = (⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩, u.2) from Prod.ext h2' hy.symm]
            · rw [show u = (⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩, u.2) from Prod.ext h1' rfl,
                  show v = (i, u.2) from Prod.ext h2' hy.symm, Sym2.eq_swap]
          · right
            obtain ⟨j, hj⟩ := hcyc_adj t ht u.2 v.2 hT'
            refine ⟨u.1, j, ?_⟩
            rw [Sym2.eq_iff] at hj
            rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [show u = (u.1, j) from Prod.ext rfl h1',
                  show v = (u.1, ⟨(j.val + 1) % T, Nat.mod_lt _ (by omega)⟩) from Prod.ext hx.symm h2']
            · rw [show u = (u.1, ⟨(j.val + 1) % T, Nat.mod_lt _ (by omega)⟩) from Prod.ext rfl h1',
                  show v = (u.1, j) from Prod.ext hx.symm h2', Sym2.eq_swap]
      have hHdist : ∀ (i : Fin R) (y : Fin T) (p : Fin R × Fin T),
          edgeDist G s((i, y), (⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩, y)) p =
          edgeDist (cycleGraph R) s(i, ⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩) p.1 +
          (cycleGraph T).dist y p.2 := by
        intro i y p
        simp only [edgeDist_mk, G, dist_boxProd hcR hcT]
        omega
      have hVdist : ∀ (x : Fin R) (j : Fin T) (p : Fin R × Fin T),
          edgeDist G s((x, j), (x, ⟨(j.val + 1) % T, Nat.mod_lt _ (by omega)⟩)) p =
          (cycleGraph R).dist x p.1 +
          edgeDist (cycleGraph T) s(j, ⟨(j.val + 1) % T, Nat.mod_lt _ (by omega)⟩) p.2 := by
        intro x j p
        simp only [edgeDist_mk, G, dist_boxProd hcR hcT]
        omega
      rcases hedge_form e₁ he₁ with ⟨i₁, y₁, he₁'⟩ | ⟨x₁, j₁, he₁'⟩ <;>
      rcases hedge_form e₂ he₂ with ⟨i₂, y₂, he₂'⟩ | ⟨x₂, j₂, he₂'⟩ <;>
      (rw [he₁', he₂'] at h0 h1 h2 hne)
      · rw [hHdist, hHdist] at h0 h1 h2
        have hsum1 := hv_sum t ht y₁
        have hsum2 := hv_sum t ht y₂
        dsimp only [s0, s1, s2, R, T] at h0 h1 h2
        have hx_eq : edgeDist (cycleGraph (4 * r)) s(i₁, ⟨(i₁.val + 1) % (4 * r), Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ =
                     edgeDist (cycleGraph (4 * r)) s(i₂, ⟨(i₂.val + 1) % (4 * r), Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ := by
          omega
        have hy_eq : (cycleGraph (4 * t)).dist y₁ ⟨0, by omega⟩ = (cycleGraph (4 * t)).dist y₂ ⟨0, by omega⟩ := by omega
        rcases he_symm r hr i₁ i₂ hx_eq with rfl | hi_sym <;>
        rcases hv_symm t ht y₁ y₂ hy_eq with rfl | ⟨hy_sym, hy_pos, hy_ne⟩
        · exact hne rfl
        · have ⟨hneq, _⟩ := hv_parity t ht y₁ y₂ hy_sym hy_pos hy_ne
          omega
        · have hodd := he_parity r hr i₁ i₂ hi_sym
          omega
        · have hodd := he_parity r hr i₁ i₂ hi_sym
          have ⟨_, heven⟩ := hv_parity t ht y₁ y₂ hy_sym hy_pos hy_ne
          omega
      · rw [hHdist, hVdist] at h0 h1
        have hsum1 := hv_sum t ht y₁
        have hsum2 := he_sum t ht j₂
        dsimp only [s0, s1, R, T] at h0 h1
        omega
      · rw [hVdist, hHdist] at h0 h1
        have hsum1 := he_sum t ht j₁
        have hsum2 := hv_sum t ht y₂
        dsimp only [s0, s1, R, T] at h0 h1
        omega
      · rw [hVdist, hVdist] at h0 h1 h2
        have hsum1 := he_sum t ht j₁
        have hsum2 := he_sum t ht j₂
        dsimp only [s0, s1, s2, R, T] at h0 h1 h2
        have hx_eq : (cycleGraph (4 * r)).dist x₁ ⟨0, by omega⟩ = (cycleGraph (4 * r)).dist x₂ ⟨0, by omega⟩ := by omega
        have hy_eq : edgeDist (cycleGraph (4 * t)) s(j₁, ⟨(j₁.val + 1) % (4 * t), Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ =
                     edgeDist (cycleGraph (4 * t)) s(j₂, ⟨(j₂.val + 1) % (4 * t), Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩ := by
          omega
        rcases hv_symm r hr x₁ x₂ hx_eq with rfl | ⟨hx_sym, hx_pos, hx_ne⟩ <;>
        rcases he_symm t ht j₁ j₂ hy_eq with rfl | hj_sym
        · exact hne rfl
        · have hodd := he_parity t ht j₁ j₂ hj_sym
          omega
        · have ⟨hneq, _⟩ := hv_parity r hr x₁ x₂ hx_sym hx_pos hx_ne
          omega
        · have ⟨_, heven⟩ := hv_parity r hr x₁ x₂ hx_sym hx_pos hx_ne
          have hodd := he_parity t ht j₁ j₂ hj_sym
          omega
    exact (edgeMetricDim_le hgen).trans hScard
  · obtain ⟨S, hbasis⟩ := exists_edgeMetricBasis hconn
    obtain ⟨v, hvS⟩ := hbasis.1.1
    have hdegR : (cycleGraph R).degree v.1 = 2 := cycleGraph_degree R hR v.1
    have hdegT : (cycleGraph T).degree v.2 = 2 := cycleGraph_degree T hT v.2
    have hpow := prove_claim_21 (Fin R × Fin T) G S hconn hbasis v hvS
    have hpow' : (cycleGraph R).degree v.1 + (cycleGraph T).degree v.2 ≤ 2 ^ (edgeMetricDim G - 1) := by
      rw [← SimpleGraph.degree_boxProd (G := cycleGraph R) (H := cycleGraph T) v, ← hbasis.2]
      convert hpow
    rw [hdegR, hdegT] at hpow'
    by_contra hlt; push Not at hlt
    have h1 := one_le_edgeMetricDim hconn
    have : edgeMetricDim G - 1 ≤ 1 := by omega
    have hle : 2 ^ (edgeMetricDim G - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
    omega


/-! General helpers for isomorphism of metricDim and exact distance verification -/

lemma iso_metricDim {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    metricDim G = metricDim H := by
  have hset : {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G S} =
              {k : ℕ | ∃ S : Finset W, S.card = k ∧ IsMetricGenerator H S} := by
    ext k
    constructor
    · rintro ⟨S, rfl, hne, hgen⟩
      refine ⟨S.image f, Finset.card_image_of_injective S f.injective, hne.image f, ?_⟩
      intro x y hxy
      obtain ⟨w, hw, hdw⟩ := hgen (f.symm x) (f.symm y) (fun h => hxy (f.symm.injective h))
      refine ⟨f w, Finset.mem_image_of_mem f hw, ?_⟩
      have hx : f (f.symm x) = x := f.apply_symm_apply x
      have hy : f (f.symm y) = y := f.apply_symm_apply y
      rw [← hx, ← hy, iso_dist f, iso_dist f]
      exact hdw
    · rintro ⟨S, rfl, hne, hgen⟩
      refine ⟨S.image f.symm, Finset.card_image_of_injective S f.symm.injective, hne.image f.symm, ?_⟩
      intro x y hxy
      obtain ⟨w, hw, hdw⟩ := hgen (f x) (f y) (fun h => hxy (f.injective h))
      refine ⟨f.symm w, Finset.mem_image_of_mem f.symm hw, ?_⟩
      have hx : f.symm (f x) = x := f.symm_apply_apply x
      have hy : f.symm (f y) = y := f.symm_apply_apply y
      rw [← hx, ← hy, iso_dist f.symm, iso_dist f.symm]
      exact hdw
  simp [metricDim, hset]

lemma connected_and_dist_eq_of_metric {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (d : V → V → ℕ)
    (hself : ∀ u, d u u = 0)
    (hzero : ∀ u v, d u v = 0 → u = v)
    (hlip : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (hstep : ∀ u v, u ≠ v → ∃ u', G.Adj u u' ∧ d u' v + 1 = d u v) :
    G.Connected ∧ ∀ u v, G.dist u v = d u v := by
  have hreach_le : ∀ k : ℕ, ∀ u v : V, d u v = k → G.Reachable u v ∧ G.dist u v ≤ k := by
    intro k
    induction k with
    | zero =>
      intro u v hk
      have huv : u = v := hzero u v hk
      subst huv
      exact ⟨Reachable.refl _, by simp⟩
    | succ k ih =>
      intro u v hk
      have huv : u ≠ v := by intro rfl; rw [hself] at hk; omega
      obtain ⟨u', hadj, hd'⟩ := hstep u v huv
      have hk' : d u' v = k := by omega
      obtain ⟨hr', hle'⟩ := ih u' v hk'
      have hreach : G.Reachable u v := hadj.reachable.trans hr'
      have htri := hadj.reachable.dist_triangle_left v
      have hd1 : G.dist u u' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      exact ⟨hreach, by omega⟩
  have hconn : G.Connected := ⟨fun u v => (hreach_le (d u v) u v rfl).1⟩
  have hwalk_le : ∀ {x y : V} (p : G.Walk x y), d x y ≤ p.length := by
    intro x y p
    induction p with
    | nil => simp [hself]
    | cons hadj q ih =>
      simp only [SimpleGraph.Walk.length_cons]
      exact (hlip _ _ _ hadj).trans (Nat.add_le_add_right ih 1)
  refine ⟨hconn, fun u v => le_antisymm (hreach_le (d u v) u v rfl).2 ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  exact hwalk_le p

/-! Remark 8: Family F graphs G_{a,b,c} -/

inductive FamilyFVert (a b c : ℕ) where
  | centerG1 : FamilyFVert a b c
  | tri : Fin a → Bool → FamilyFVert a b c
  | centerStar : FamilyFVert a b c
  | leaf : Fin b → FamilyFVert a b c
  | pathV : Fin c → FamilyFVert a b c
  deriving DecidableEq

def familyFEquiv (a b c : ℕ) :
    FamilyFVert a b c ≃ Unit ⊕ (Fin a × Bool) ⊕ Unit ⊕ Fin b ⊕ Fin c where
  toFun
    | .centerG1 => Sum.inl ()
    | .tri i s => Sum.inr (Sum.inl (i, s))
    | .centerStar => Sum.inr (Sum.inr (Sum.inl ()))
    | .leaf j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .pathV k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun
    | Sum.inl () => .centerG1
    | Sum.inr (Sum.inl (i, s)) => .tri i s
    | Sum.inr (Sum.inr (Sum.inl ())) => .centerStar
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .leaf j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .pathV k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨i, s⟩ | ⟨⟩ | j | k <;> rfl

instance (a b c : ℕ) : Fintype (FamilyFVert a b c) :=
  Fintype.ofEquiv _ (familyFEquiv a b c).symm

def familyFGraph (a b c : ℕ) : SimpleGraph (FamilyFVert a b c) where
  Adj u v := match u, v with
    | .centerG1, .tri _ _ => True
    | .tri _ _, .centerG1 => True
    | .tri i₁ s₁, .tri i₂ s₂ => i₁ = i₂ ∧ s₁ ≠ s₂
    | .centerStar, .leaf _ => True
    | .leaf _, .centerStar => True
    | .pathV k₁, .pathV k₂ => k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val
    | .centerG1, .centerStar => c = 0
    | .centerStar, .centerG1 => c = 0
    | .centerG1, .pathV k => k.val = 0
    | .pathV k, .centerG1 => k.val = 0
    | .pathV k, .centerStar => k.val + 1 = c
    | .centerStar, .pathV k => k.val + 1 = c
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp_all [eq_comm, ne_comm, or_comm]⟩
  loopless := ⟨fun u => by
    cases u <;> simp⟩

def familyFPos {a b c : ℕ} : FamilyFVert a b c → ℕ
  | .tri _ _ => 0
  | .centerG1 => 1
  | .pathV k => 2 + k.val
  | .centerStar => 2 + c
  | .leaf _ => 3 + c

def familyFDist (a b c : ℕ) (u v : FamilyFVert a b c) : ℕ :=
  if u = v then 0
  else match u, v with
    | .tri i₁ _, .tri i₂ _ => if i₁ = i₂ then 1 else 2
    | .leaf _, .leaf _ => 2
    | _, _ => Int.natAbs ((familyFPos u : ℤ) - (familyFPos v : ℤ))

lemma familyFGraph_connected_and_dist (a b c : ℕ) :
    (familyFGraph a b c).Connected ∧
    ∀ u v : FamilyFVert a b c, (familyFGraph a b c).dist u v = familyFDist a b c u v := by
  haveI : Nonempty (FamilyFVert a b c) := ⟨.centerG1⟩
  refine connected_and_dist_eq_of_metric (familyFDist a b c) ?_ ?_ ?_ ?_
  · intro u; simp [familyFDist]
  · intro u v h
    by_contra hne
    simp only [familyFDist, hne, ↓reduceIte] at h
    cases u <;> cases v <;> simp only [familyFPos] at h
    all_goals first
      | omega
      | (split_ifs at h <;> omega)
      | exact False.elim (hne rfl)
      | exact False.elim (hne (congrArg FamilyFVert.pathV (Fin.ext (by omega))))
  · intro u v w hadj
    cases u <;> cases v <;> simp only [familyFGraph] at hadj
    all_goals try contradiction
    all_goals cases w <;> simp only [familyFDist, familyFPos]
    all_goals split_ifs <;> (try simp only [FamilyFVert.pathV.injEq, FamilyFVert.tri.injEq, FamilyFVert.leaf.injEq, Fin.ext_iff] at *) <;> try omega
    all_goals try (exfalso; simp_all)
    all_goals omega
  · intro u v huv
    cases u with
    | centerG1 =>
      cases v with
      | centerG1 => exact False.elim (huv rfl)
      | tri i s => exact ⟨.tri i s, trivial, by simp [familyFDist, familyFPos]⟩
      | centerStar =>
        by_cases hc : c = 0
        · exact ⟨.centerStar, hc, by simp [familyFDist, familyFPos, hc]⟩
        · exact ⟨.pathV ⟨0, by omega⟩, rfl, by simp [familyFDist, familyFPos]; omega⟩
      | leaf j =>
        by_cases hc : c = 0
        · exact ⟨.centerStar, hc, by simp [familyFDist, familyFPos, hc]⟩
        · exact ⟨.pathV ⟨0, by omega⟩, rfl, by simp [familyFDist, familyFPos]; omega⟩
      | pathV k =>
        have hklt : k.val < c := k.isLt
        exact ⟨.pathV ⟨0, by omega⟩, rfl, by
          simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]
          by_cases hk : k.val = 0
          · have hk0 : (⟨0, by omega⟩ : Fin c) = k := Fin.ext hk.symm
            simp [hk0, hk]
          · have hne : (FamilyFVert.pathV ⟨0, by omega⟩ : FamilyFVert a b c) ≠ .pathV k := by
              intro h; injection h with h'; exact hk (congrArg Fin.val h').symm
            simp only [hne, ↓reduceIte]; omega⟩
    | tri i s =>
      cases v with
      | tri i₂ s₂ =>
        by_cases hi : i = i₂
        · subst hi
          have hs : s ≠ s₂ := fun h => huv (by rw [h])
          exact ⟨.tri i s₂, ⟨rfl, hs⟩, by simp [familyFDist, huv]⟩
        · exact ⟨.centerG1, trivial, by simp [familyFDist, familyFPos, huv, hi]⟩
      | _ => exact ⟨.centerG1, trivial, by simp [familyFDist, familyFPos]; try omega⟩
    | centerStar =>
      cases v with
      | centerStar => exact False.elim (huv rfl)
      | leaf j => exact ⟨.leaf j, trivial, by simp [familyFDist, familyFPos]⟩
      | centerG1 =>
        by_cases hc : c = 0
        · exact ⟨.centerG1, hc, by simp [familyFDist, familyFPos, hc]⟩
        · exact ⟨.pathV ⟨c - 1, by omega⟩, by dsimp [familyFGraph]; omega, by
            simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩
      | tri i s =>
        by_cases hc : c = 0
        · exact ⟨.centerG1, hc, by simp [familyFDist, familyFPos, hc]⟩
        · exact ⟨.pathV ⟨c - 1, by omega⟩, by dsimp [familyFGraph]; omega, by
            simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩
      | pathV k =>
        have hklt : k.val < c := k.isLt
        exact ⟨.pathV ⟨c - 1, by omega⟩, by dsimp [familyFGraph]; omega, by
          simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]
          by_cases hk : k.val = c - 1
          · have hkl : (⟨c - 1, by omega⟩ : Fin c) = k := Fin.ext hk.symm
            simp [hkl, hk]; omega
          · have hne : (FamilyFVert.pathV ⟨c - 1, by omega⟩ : FamilyFVert a b c) ≠ .pathV k := by
              intro h; injection h with h'; exact hk (congrArg Fin.val h').symm
            simp only [hne, ↓reduceIte]; omega⟩
    | leaf j =>
      cases v with
      | leaf j₂ =>
        exact ⟨.centerStar, trivial, by simp [familyFDist, familyFPos, huv]⟩
      | _ => exact ⟨.centerStar, trivial, by simp [familyFDist, familyFPos]; try omega⟩
    | pathV k =>
      cases v with
      | centerG1 =>
        by_cases hk : k.val = 0
        · exact ⟨.centerG1, hk, by simp [familyFDist, familyFPos, hk]⟩
        · exact ⟨.pathV ⟨k.val - 1, by omega⟩, by dsimp [familyFGraph]; right; omega, by
            simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩
      | tri i s =>
        by_cases hk : k.val = 0
        · exact ⟨.centerG1, hk, by simp [familyFDist, familyFPos, hk]⟩
        · exact ⟨.pathV ⟨k.val - 1, by omega⟩, by dsimp [familyFGraph]; right; omega, by
            simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩
      | centerStar =>
        by_cases hk : k.val + 1 = c
        · exact ⟨.centerStar, hk, by simp [familyFDist, familyFPos]; omega⟩
        · exact ⟨.pathV ⟨k.val + 1, by omega⟩, by dsimp [familyFGraph]; left; omega, by
            simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩
      | leaf j =>
        by_cases hk : k.val + 1 = c
        · exact ⟨.centerStar, hk, by simp [familyFDist, familyFPos]; omega⟩
        · exact ⟨.pathV ⟨k.val + 1, by omega⟩, by dsimp [familyFGraph]; left; omega, by
            simp only [familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩
      | pathV k₂ =>
        have hkne : k.val ≠ k₂.val := fun h => huv (congrArg FamilyFVert.pathV (Fin.ext h))
        by_cases hlt : k.val < k₂.val
        · exact ⟨.pathV ⟨k.val + 1, by omega⟩, by dsimp [familyFGraph]; left; omega, by
            by_cases h1 : k.val + 1 = k₂.val
            · have heq : (FamilyFVert.pathV ⟨k.val + 1, by omega⟩ : FamilyFVert a b c) = .pathV k₂ :=
                congrArg FamilyFVert.pathV (Fin.ext h1)
              rw [heq]; simp [familyFDist, familyFPos, huv]; omega
            · have hne : (FamilyFVert.pathV ⟨k.val + 1, by omega⟩ : FamilyFVert a b c) ≠ .pathV k₂ := by
                intro h; injection h with h'; exact h1 (congrArg Fin.val h')
              simp only [familyFDist, familyFPos, huv, hne, ↓reduceIte, Fin.val_mk]; omega⟩
        · exact ⟨.pathV ⟨k.val - 1, by omega⟩, by dsimp [familyFGraph]; right; omega, by
            by_cases h1 : k.val - 1 = k₂.val
            · have heq : (FamilyFVert.pathV ⟨k.val - 1, by omega⟩ : FamilyFVert a b c) = .pathV k₂ :=
                congrArg FamilyFVert.pathV (Fin.ext h1)
              rw [heq]; simp [familyFDist, familyFPos, huv]; omega
            · have hne : (FamilyFVert.pathV ⟨k.val - 1, by omega⟩ : FamilyFVert a b c) ≠ .pathV k₂ := by
                intro h; injection h with h'; exact h1 (congrArg Fin.val h')
              simp only [familyFDist, familyFPos, huv, hne, ↓reduceIte, Fin.val_mk]; omega⟩

/-- Remark 8 -/
def claim_8 : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 2 ≤ b →
    metricDim (familyFGraph a b c) = a + b - 1 ∧
    edgeMetricDim (familyFGraph a b c) = 2 * a + b - 2

theorem prove_claim_8 : claim_8 := by
  classical
  intro a b c ha hb
  set G := familyFGraph a b c
  obtain ⟨hconn, hdist⟩ := familyFGraph_connected_and_dist a b c
  let t0 : FamilyFVert a b c := .tri ⟨0, by omega⟩ false
  let l0 : FamilyFVert a b c := .leaf ⟨0, by omega⟩
  constructor
  · apply le_antisymm
    · let S1 : Finset (FamilyFVert a b c) := Finset.univ.image (fun i : Fin a => .tri i false)
      let S2 : Finset (FamilyFVert a b c) :=
        (Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b)).image .leaf
      let S : Finset (FamilyFVert a b c) := S1 ∪ S2
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        cases h
      have hScard : S.card = a + b - 1 := by
        rw [Finset.card_union_of_disjoint hdisj]
        have h1 : S1.card = a := by
          rw [Finset.card_image_of_injective _ (fun i j h => by injection h)]
          simp
        have h2 : S2.card = b - 1 := by
          rw [Finset.card_image_of_injective _ (fun i j h => by injection h),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have ht0S : t0 ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hl0S : l0 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega, Finset.mem_univ _⟩))
      rw [← hScard]
      refine metricDim_le ⟨⟨t0, ht0S⟩, fun x y hxy => ?_⟩
      by_cases hxS : x ∈ S
      · exact ⟨x, hxS, by rw [G.dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
      · by_cases hyS : y ∈ S
        · exact ⟨y, hyS, by rw [G.dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne'⟩
        · by_contra hsame; push Not at hsame
          have ht0 := hsame t0 ht0S
          have hl0 := hsame l0 hl0S
          rw [hdist, hdist] at ht0 hl0
          have hnot_tri_f : ∀ z : FamilyFVert a b c, z ∉ S → ∀ i : Fin a, z ≠ .tri i false := by
            intro z hz i rfl; exact hz (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          have hleaf_last : ∀ j : Fin b, (FamilyFVert.leaf j : FamilyFVert a b c) ∉ S → j = ⟨b - 1, by omega⟩ := by
            intro j hj; by_contra hne
            exact hj (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)))
          cases x with
          | centerG1 =>
            cases y with
            | centerG1 => exact hxy rfl
            | tri i s => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | centerStar => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | leaf j => simp [t0, l0, familyFDist, familyFPos] at ht0; omega
            | pathV k => simp [t0, l0, familyFDist, familyFPos] at ht0; omega
          | tri i₁ s₁ =>
            have hs₁ : s₁ = true := by cases s₁; exact False.elim (hnot_tri_f _ hxS i₁ rfl); rfl
            subst hs₁
            cases y with
            | centerG1 => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | tri i₂ s₂ =>
              have hs₂ : s₂ = true := by cases s₂; exact False.elim (hnot_tri_f _ hyS i₂ rfl); rfl
              subst hs₂
              have hi_ne : i₁ ≠ i₂ := fun h => hxy (by rw [h])
              have hti := hsame (.tri i₁ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₁)))
              rw [hdist, hdist] at hti
              simp [familyFDist, hi_ne] at hti
            | centerStar => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | leaf j => simp [t0, l0, familyFDist, familyFPos] at hl0; split_ifs at hl0 <;> omega
            | pathV k => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
          | centerStar =>
            cases y with
            | centerG1 => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | tri i s => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | centerStar => exact hxy rfl
            | leaf j =>
              have hj := hleaf_last j hyS
              have hne : l0 ≠ .leaf j := by intro h; injection h with h'; rw [hj] at h'; have := congrArg Fin.val h'; simp only [Fin.val_mk] at this; omega
              simp [t0, l0, familyFDist, familyFPos, hne] at hl0
            | pathV k => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
          | leaf j₁ =>
            have hj₁ := hleaf_last j₁ hxS
            have hne₁ : l0 ≠ .leaf j₁ := by intro h; injection h with h'; rw [hj₁] at h'; have := congrArg Fin.val h'; simp only [Fin.val_mk] at this; omega
            cases y with
            | centerG1 => simp [t0, l0, familyFDist, familyFPos] at ht0; omega
            | tri i s => simp [t0, l0, familyFDist, familyFPos] at hl0; split_ifs at hl0 <;> omega
            | centerStar => simp [t0, l0, familyFDist, familyFPos, hne₁] at hl0
            | leaf j₂ => exact hxy (by rw [hj₁, hleaf_last j₂ hyS])
            | pathV k => simp [t0, l0, familyFDist, familyFPos] at ht0; omega
          | pathV k₁ =>
            cases y with
            | centerG1 => simp [t0, l0, familyFDist, familyFPos] at ht0; omega
            | tri i s => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | centerStar => simp [t0, l0, familyFDist, familyFPos] at hl0; omega
            | leaf j => simp [t0, l0, familyFDist, familyFPos] at ht0; omega
            | pathV k₂ =>
              simp [t0, l0, familyFDist, familyFPos] at ht0
              exact hxy (congrArg FamilyFVert.pathV (Fin.ext (by omega)))
    · refine le_metricDim hconn fun S hS => ?_
      have htri : ∀ i : Fin a, (S ∩ {.tri i false, .tri i true}).Nonempty := by
        intro i
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        obtain ⟨w, hwS, hdw⟩ := hS.2 (.tri i false) (.tri i true) (fun h => by cases h)
        apply hdw
        have hwf : w ≠ .tri i false := fun h => by
          have : w ∈ S ∩ {.tri i false, .tri i true} := Finset.mem_inter.mpr ⟨hwS, by simp [h]⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        have hwt : w ≠ .tri i true := fun h => by
          have : w ∈ S ∩ {.tri i false, .tri i true} := Finset.mem_inter.mpr ⟨hwS, by simp [h]⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        rw [hdist, hdist]
        cases w with
        | tri i' s' =>
          have hi' : i' ≠ i := by intro rfl; cases s' <;> contradiction
          simp [familyFDist, hi']
        | _ => simp [familyFDist, familyFPos]
      have hleaf : (Finset.univ.filter (fun j : Fin b => (FamilyFVert.leaf j : FamilyFVert a b c) ∉ S)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        obtain ⟨w, hwS, hdw⟩ := hS.2 (.leaf j₁) (.leaf j₂) (fun h => hne (by injection h))
        apply hdw
        rw [hdist, hdist]
        have hw1 : w ≠ .leaf j₁ := fun h => hj₁ (h ▸ hwS)
        have hw2 : w ≠ .leaf j₂ := fun h => hj₂ (h ▸ hwS)
        cases w <;> simp [familyFDist, familyFPos, hw1, hw2]
      let A : Finset (FamilyFVert a b c) := S.filter (fun w => match w with | .tri _ _ => True | _ => False)
      let B : Finset (FamilyFVert a b c) := S.filter (fun w => match w with | .leaf _ => True | _ => False)
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_filter] at hxA hxB
        cases x <;> simp_all
      have hA_ge : a ≤ A.card := by
        let f : Fin a → FamilyFVert a b c := fun i => (htri i).choose
        have hf_mem : ∀ i, f i ∈ A := fun i => by
          have hm := (htri i).choose_spec
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hm
          simp only [A, Finset.mem_filter]
          refine ⟨hm.1, ?_⟩
          change match (htri i).choose with | .tri _ _ => True | _ => False
          rcases hm.2 with h | h <;> rw [h] <;> trivial
        have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
          have hm1 : f i₁ ∈ ({.tri i₁ false, .tri i₁ true} : Finset _) := (Finset.mem_inter.mp (htri i₁).choose_spec).2
          have hm2 : f i₂ ∈ ({.tri i₂ false, .tri i₂ true} : Finset _) := (Finset.mem_inter.mp (htri i₂).choose_spec).2
          rw [heq] at hm1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> (rw [h1] at h2; injection h2)
        calc a = (Finset.univ : Finset (Fin a)).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ A.card := Finset.card_le_card (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf_mem i)
      have hB_ge : b - 1 ≤ B.card := by
        let lf : Fin b → FamilyFVert a b c := fun j => .leaf j
        have hsub : (Finset.univ.filter (fun j : Fin b => lf j ∈ S)).image lf ⊆ B := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [B, lf, hj]
        have hsum : (Finset.univ.filter (fun j : Fin b => lf j ∈ S)).card +
                    (Finset.univ.filter (fun j : Fin b => lf j ∉ S)).card = b := by
          simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
            (p := fun j => lf j ∈ S)
        have hcard_im : ((Finset.univ.filter (fun j : Fin b => lf j ∈ S)).image lf).card =
            (Finset.univ.filter (fun j : Fin b => lf j ∈ S)).card :=
          Finset.card_image_of_injective _ (fun _ _ h => by injection h)
        have := Finset.card_le_card hsub
        have hleaf' : (Finset.univ.filter (fun j : Fin b => lf j ∉ S)).card ≤ 1 := hleaf
        omega
      have hAB_sub : A ∪ B ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have := (Finset.card_union_of_disjoint hdisjAB) ▸ Finset.card_le_card hAB_sub
      omega
  · apply le_antisymm
    · let tlast : Fin a × Bool := (⟨0, by omega⟩, true)
      let S1 : Finset (FamilyFVert a b c) :=
        (Finset.univ.erase tlast).image (fun p : Fin a × Bool => .tri p.1 p.2)
      let S2 : Finset (FamilyFVert a b c) :=
        (Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b)).image .leaf
      let S : Finset (FamilyFVert a b c) := S1 ∪ S2
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        cases h
      have hScard : S.card = 2 * a + b - 2 := by
        rw [Finset.card_union_of_disjoint hdisj]
        have h1 : S1.card = 2 * a - 1 := by
          rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
                cases p₁; cases p₂; injection h with h1 h2; exact Prod.ext h1 h2),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_bool]
          omega
        have h2 : S2.card = b - 1 := by
          rw [Finset.card_image_of_injective _ (fun i j h => by injection h),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have ht0S : t0 ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨by simp [tlast], Finset.mem_univ ((⟨0, by omega⟩ : Fin a), false)⟩))
      have hl0S : l0 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega, Finset.mem_univ _⟩))
      rw [← hScard]
      refine edgeMetricDim_le ⟨⟨t0, ht0S⟩, fun e₁ he₁ e₂ he₂ hne => ?_⟩
      by_contra hsame; push Not at hsame
      have hzero : ∀ w ∈ S, (w ∈ e₁ ↔ w ∈ e₂) := fun w hw => by
        rw [← edgeDist_eq_zero_iff hconn, ← edgeDist_eq_zero_iff hconn, hsame w hw]
      have ht0 := hsame t0 ht0S
      have hl0 := hsame l0 hl0S
      have hmem_tri : ∀ (i : Fin a) (s : Bool), (i, s) ≠ tlast → (FamilyFVert.tri i s : FamilyFVert a b c) ∈ S :=
        fun i s h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ (i, s)⟩))
      have hmem_leaf : ∀ j : Fin b, j ≠ ⟨b - 1, by omega⟩ → (FamilyFVert.leaf j : FamilyFVert a b c) ∈ S :=
        fun j h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩))
      -- Classify every edge of G into one of 6 canonical forms
      have hedge_class : ∀ e ∈ G.edgeSet,
          (∃ (i : Fin a) (s : Bool), e = s(.centerG1, .tri i s)) ∨
          (∃ i : Fin a, e = s(.tri i false, .tri i true)) ∨
          (∃ j : Fin b, e = s(.centerStar, .leaf j)) ∨
          (c = 0 ∧ e = s(.centerG1, .centerStar)) ∨
          (∃ hc : 1 ≤ c, e = s(.centerG1, .pathV ⟨0, by omega⟩)) ∨
          (∃ hc : 1 ≤ c, e = s(.pathV ⟨c - 1, by omega⟩, .centerStar)) ∨
          (∃ (k : Fin c) (hk : k.val + 1 < c), e = s(.pathV k, .pathV ⟨k.val + 1, by omega⟩)) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          cases u with
          | centerG1 =>
            cases v with
            | tri i s => exact Or.inl ⟨i, s, rfl⟩
            | centerStar => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he, rfl⟩)))
            | pathV k =>
              have hklt := k.isLt
              have hc1 : 1 ≤ c := by omega
              have hk0 : k = ⟨0, by omega⟩ := Fin.ext he
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, by rw [hk0]⟩))))
            | _ => cases he
          | tri i₁ s₁ =>
            cases v with
            | centerG1 => exact Or.inl ⟨i₁, s₁, Sym2.eq_swap⟩
            | tri i₂ s₂ =>
              rcases he with ⟨rfl, hs⟩
              cases s₁ <;> cases s₂
              · exact False.elim (hs rfl)
              · exact Or.inr (Or.inl ⟨i₁, rfl⟩)
              · exact Or.inr (Or.inl ⟨i₁, Sym2.eq_swap⟩)
              · exact False.elim (hs rfl)
            | _ => cases he
          | centerStar =>
            cases v with
            | leaf j => exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
            | centerG1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he, Sym2.eq_swap⟩)))
            | pathV k =>
              have hklt := k.isLt
              have hc1 : 1 ≤ c := by omega
              have hkl : k = ⟨c - 1, by omega⟩ := Fin.ext (by dsimp only; dsimp [G, familyFGraph] at he; omega)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, by rw [hkl, Sym2.eq_swap]⟩)))))
            | _ => cases he
          | leaf j =>
            cases v with
            | centerStar => exact Or.inr (Or.inr (Or.inl ⟨j, Sym2.eq_swap⟩))
            | _ => cases he
          | pathV k₁ =>
            cases v with
            | centerG1 =>
              have hklt := k₁.isLt
              have hc1 : 1 ≤ c := by omega
              have hk0 : k₁ = ⟨0, by omega⟩ := Fin.ext he
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, by rw [hk0, Sym2.eq_swap]⟩))))
            | centerStar =>
              have hklt := k₁.isLt
              have hc1 : 1 ≤ c := by omega
              have hkl : k₁ = ⟨c - 1, by omega⟩ := Fin.ext (by dsimp only; dsimp [G, familyFGraph] at he; omega)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, by rw [hkl]⟩)))))
            | pathV k₂ =>
              have h1lt := k₁.isLt
              have h2lt := k₂.isLt
              rcases he with h1 | h1
              · have hlt : k₁.val + 1 < c := by omega
                have hk2 : k₂ = ⟨k₁.val + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k₁, hlt, by rw [hk2]⟩)))))
              · have hlt : k₂.val + 1 < c := by omega
                have hk1 : k₁ = ⟨k₂.val + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k₂, hlt, by rw [hk1, Sym2.eq_swap]⟩)))))
            | _ => cases he
      -- Helper: exact distance pair (d(e, t0), d(e, l0)) for each edge class
      have ht0_l0_pair : ∀ e ∈ G.edgeSet, True := fun _ _ => trivial
      -- Split on whether any w in S lies in e₁ (and hence also in e₂ by hzero)
      by_cases hex : ∃ w ∈ S, w ∈ e₁
      · obtain ⟨w, hwS, hwe1⟩ := hex
        have hwe2 : w ∈ e₂ := (hzero w hwS).mp hwe1
        -- w is either a tri vertex or a leaf vertex
        rcases Finset.mem_union.mp hwS with hw1 | hw2
        · rcases Finset.mem_image.mp hw1 with ⟨⟨i, s⟩, hp, rfl⟩
          -- Edges containing tri i s are ONLY s(centerG1, tri i s) and s(tri i false, tri i true)
          have htri_edges : ∀ e ∈ G.edgeSet, FamilyFVert.tri i s ∈ e →
              e = s(.centerG1, .tri i s) ∨ e = s(.tri i false, .tri i true) := by
            intro e he hmem
            rcases hedge_class e he with ⟨i', s', rfl⟩ | ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨k', _, rfl⟩
            · simp only [Sym2.mem_iff, reduceCtorEq, false_or] at hmem
              injection hmem with hi' hs'; subst hi'; subst hs'; exact Or.inl rfl
            · simp only [Sym2.mem_iff] at hmem
              rcases hmem with h | h <;> (injection h with hi' _; subst hi'; exact Or.inr rfl)
            · simp at hmem
            · simp at hmem
            · simp at hmem
            · simp at hmem
            · simp at hmem
          rcases htri_edges e₁ he₁ hwe1 with rfl | rfl <;> rcases htri_edges e₂ he₂ hwe2 with rfl | rfl
          · exact hne rfl
          · simp only [edgeDist_mk, G, hdist, l0, familyFDist, familyFPos, reduceCtorEq, ↓reduceIte] at hl0; omega
          · simp only [edgeDist_mk, G, hdist, l0, familyFDist, familyFPos, reduceCtorEq, ↓reduceIte] at hl0; omega
          · exact hne rfl
        · rcases Finset.mem_image.mp hw2 with ⟨j, _, rfl⟩
          -- The ONLY edge containing leaf j is s(centerStar, leaf j)
          have hleaf_edge : ∀ e ∈ G.edgeSet, FamilyFVert.leaf j ∈ e → e = s(.centerStar, .leaf j) := by
            intro e he hmem
            rcases hedge_class e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨j', rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · simp at hmem
            · simp at hmem
            · simp only [Sym2.mem_iff, reduceCtorEq, false_or] at hmem
              injection hmem with hj'; subst hj'; rfl
            · simp at hmem
            · simp at hmem
            · simp at hmem
            · simp at hmem
          exact hne ((hleaf_edge e₁ he₁ hwe1).trans (hleaf_edge e₂ he₂ hwe2).symm)
      · -- Neither e₁ nor e₂ contains any vertex of S!
        push Not at hex
        have hex2 : ∀ w ∈ S, w ∉ e₂ := fun w hw h => hex w hw ((hzero w hw).mpr h)
        -- Edges with no vertex in S:
        -- 1. s(centerG1, tri 0 true): (d(t0)=1, d(l0)=2+c)
        -- 2. s(centerStar, leaf (b-1)): (d(t0)=2+c, d(l0)=1)
        -- 3. c=0, s(centerG1, centerStar): (d(t0)=1, d(l0)=1)
        -- 4. c>=1, s(centerG1, pathV 0): (d(t0)=1, d(l0)=1+c)
        -- 5. c>=1, s(pathV (c-1), centerStar): (d(t0)=1+c, d(l0)=1)
        -- 6. pathV k -- pathV (k+1): (d(t0)=2+k, d(l0)=c-k)  (here 2+k >= 2, c-k >= 2)
        have hnoS_class : ∀ e ∈ G.edgeSet, (∀ w ∈ S, w ∉ e) →
            e = s(.centerG1, .tri ⟨0, by omega⟩ true) ∨
            e = s(.centerStar, .leaf ⟨b - 1, by omega⟩) ∨
            (c = 0 ∧ e = s(.centerG1, .centerStar)) ∨
            (∃ hc : 1 ≤ c, e = s(.centerG1, .pathV ⟨0, by omega⟩)) ∨
            (∃ hc : 1 ≤ c, e = s(.pathV ⟨c - 1, by omega⟩, .centerStar)) ∨
            (∃ (k : Fin c) (hk : k.val + 1 < c), e = s(.pathV k, .pathV ⟨k.val + 1, by omega⟩)) := by
          intro e he hno
          rcases hedge_class e he with ⟨i, s, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | h | h | h | h
          · by_cases hp : (i, s) = tlast
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact Or.inl rfl
            · exact False.elim (hno (.tri i s) (hmem_tri i s hp) (by simp))
          · exact False.elim (hno (.tri i false) (hmem_tri i false (by simp [tlast])) (by simp))
          · by_cases hj : j = ⟨b - 1, by omega⟩
            · subst hj; exact Or.inr (Or.inl rfl)
            · exact False.elim (hno (.leaf j) (hmem_leaf j hj) (by simp))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        have hpair_val : ∀ e,
            (e = s(.centerG1, .tri ⟨0, by omega⟩ true) → edgeDist G e t0 = 1 ∧ edgeDist G e l0 = 2 + c) ∧
            (e = s(.centerStar, .leaf ⟨b - 1, by omega⟩) → edgeDist G e t0 = 2 + c ∧ edgeDist G e l0 = 1) ∧
            (c = 0 → e = s(.centerG1, .centerStar) → edgeDist G e t0 = 1 ∧ edgeDist G e l0 = 1) ∧
            (∀ hc1 : 1 ≤ c, e = s(.centerG1, .pathV ⟨0, by omega⟩) → edgeDist G e t0 = 1 ∧ edgeDist G e l0 = 1 + c) ∧
            (∀ hc1 : 1 ≤ c, e = s(.pathV ⟨c - 1, by omega⟩, .centerStar) → edgeDist G e t0 = 1 + c ∧ edgeDist G e l0 = 1) ∧
            (∀ (k : Fin c) (hk : k.val + 1 < c), e = s(.pathV k, .pathV ⟨k.val + 1, by omega⟩) →
              edgeDist G e t0 = 2 + k.val ∧ edgeDist G e l0 = c - k.val) := by
          intro e
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro rfl; simp only [edgeDist_mk, G, hdist, t0, l0, familyFDist, familyFPos, reduceCtorEq, ↓reduceIte, FamilyFVert.tri.injEq, Bool.true_eq_false, and_false]; omega
          · rintro rfl
            have hne_l : (FamilyFVert.leaf ⟨b - 1, by omega⟩ : FamilyFVert a b c) ≠ l0 := by
              intro h; injection h with h'; have := congrArg Fin.val h'; simp only [Fin.val_mk] at this; omega
            simp only [edgeDist_mk, G, hdist, t0, l0, familyFDist, familyFPos, hne_l, reduceCtorEq, ↓reduceIte]
            omega
          · rintro hc0 rfl; simp only [edgeDist_mk, G, hdist, t0, l0, familyFDist, familyFPos, hc0, reduceCtorEq, ↓reduceIte]; omega
          · rintro hc1 rfl; simp only [edgeDist_mk, G, hdist, t0, l0, familyFDist, familyFPos, Fin.val_mk, reduceCtorEq, ↓reduceIte]; omega
          · rintro hc1 rfl; simp only [edgeDist_mk, G, hdist, t0, l0, familyFDist, familyFPos, Fin.val_mk, reduceCtorEq, ↓reduceIte]; omega
          · rintro k hk rfl; simp only [edgeDist_mk, G, hdist, t0, l0, familyFDist, familyFPos, Fin.val_mk, reduceCtorEq, ↓reduceIte]; omega
        have p1 := hpair_val e₁
        have p2 := hpair_val e₂
        rcases hnoS_class e₁ he₁ hex with h1 | h1 | ⟨hc1, h1⟩ | ⟨hc1, h1⟩ | ⟨hc1, h1⟩ | ⟨k₁, hk₁, h1⟩ <;>
        rcases hnoS_class e₂ he₂ hex2 with h2 | h2 | ⟨hc2, h2⟩ | ⟨hc2, h2⟩ | ⟨hc2, h2⟩ | ⟨k₂, hk₂, h2⟩
        all_goals try exact hne (h1.trans h2.symm)
        all_goals try (have ⟨_, _⟩ := p1.1 h1; have ⟨_, _⟩ := p2.2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.1 h1; have ⟨_, _⟩ := p2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.1 h1; have ⟨_, _⟩ := p2.2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.1 h1; have ⟨_, _⟩ := p2.2.2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.1 h1; have ⟨_, _⟩ := p2.2.2.2.2.2 k₂ hk₂ h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.1 h1; have ⟨_, _⟩ := p2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.1 h1; have ⟨_, _⟩ := p2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.1 h1; have ⟨_, _⟩ := p2.2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.1 h1; have ⟨_, _⟩ := p2.2.2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.1 h1; have ⟨_, _⟩ := p2.2.2.2.2.2 k₂ hk₂ h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.2.1 h2; omega)
        all_goals try omega
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.2.2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.2.2.2.2.2 k₂ hk₂ h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.1 hc1 h1; have ⟨_, _⟩ := p2.2.2.2.2.2 k₂ hk₂ h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.2 k₁ hk₁ h1; have ⟨_, _⟩ := p2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.2 k₁ hk₁ h1; have ⟨_, _⟩ := p2.2.1 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.2 k₁ hk₁ h1; have ⟨_, _⟩ := p2.2.2.2.1 hc2 h2; omega)
        all_goals try (have ⟨_, _⟩ := p1.2.2.2.2.2 k₁ hk₁ h1; have ⟨_, _⟩ := p2.2.2.2.2.1 hc2 h2; omega)
        · have ⟨_, _⟩ := p1.2.2.2.2.2 k₁ hk₁ h1
          have ⟨_, _⟩ := p2.2.2.2.2.2 k₂ hk₂ h2
          have hk_eq : k₁ = k₂ := Fin.ext (by omega)
          subst hk_eq
          exact hne (h1.trans h2.symm)
    · refine le_edgeMetricDim hconn fun S hS => ?_
      have htri_miss : (Finset.univ.filter (fun p : Fin a × Bool => (FamilyFVert.tri p.1 p.2 : FamilyFVert a b c) ∉ S)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have he1 : s((FamilyFVert.centerG1 : FamilyFVert a b c), .tri p₁.1 p₁.2) ∈ G.edgeSet := trivial
        have he2 : s((FamilyFVert.centerG1 : FamilyFVert a b c), .tri p₂.1 p₂.2) ∈ G.edgeSet := trivial
        have hene : s((FamilyFVert.centerG1 : FamilyFVert a b c), .tri p₁.1 p₁.2) ≠
                    s(.centerG1, .tri p₂.1 p₂.2) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · injection h with h1 h2; exact hne (Prod.ext h1 h2)
          · cases h
        obtain ⟨w, hwS, hdw⟩ := hS.2 _ he1 _ he2 hene
        apply hdw
        have hw1 : (FamilyFVert.tri p₁.1 p₁.2 : FamilyFVert a b c) ≠ w := fun h => hp₁ (h ▸ hwS)
        have hw2 : (FamilyFVert.tri p₂.1 p₂.2 : FamilyFVert a b c) ≠ w := fun h => hp₂ (h ▸ hwS)
        simp only [edgeDist_mk, hdist]
        cases w with
        | centerG1 => simp [familyFDist]
        | tri i s => simp [familyFDist, familyFPos, hw1, hw2]; split_ifs <;> omega
        | _ => simp [familyFDist, familyFPos]; try omega
      have hleaf_miss : (Finset.univ.filter (fun j : Fin b => (FamilyFVert.leaf j : FamilyFVert a b c) ∉ S)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have he1 : s((FamilyFVert.centerStar : FamilyFVert a b c), .leaf j₁) ∈ G.edgeSet := trivial
        have he2 : s((FamilyFVert.centerStar : FamilyFVert a b c), .leaf j₂) ∈ G.edgeSet := trivial
        have hene : s((FamilyFVert.centerStar : FamilyFVert a b c), .leaf j₁) ≠
                    s(.centerStar, .leaf j₂) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · injection h with h1; exact hne h1
          · cases h
        obtain ⟨w, hwS, hdw⟩ := hS.2 _ he1 _ he2 hene
        apply hdw
        have hw1 : (FamilyFVert.leaf j₁ : FamilyFVert a b c) ≠ w := fun h => hj₁ (h ▸ hwS)
        have hw2 : (FamilyFVert.leaf j₂ : FamilyFVert a b c) ≠ w := fun h => hj₂ (h ▸ hwS)
        simp only [edgeDist_mk, hdist]
        cases w with
        | centerStar => simp [familyFDist]
        | leaf j => simp [familyFDist, familyFPos, hw1, hw2]
        | _ => simp [familyFDist, familyFPos]; try omega
      let A : Finset (FamilyFVert a b c) :=
        (Finset.univ.filter (fun p : Fin a × Bool => (FamilyFVert.tri p.1 p.2 : FamilyFVert a b c) ∈ S)).image (fun p => .tri p.1 p.2)
      let B : Finset (FamilyFVert a b c) :=
        (Finset.univ.filter (fun j : Fin b => (FamilyFVert.leaf j : FamilyFVert a b c) ∈ S)).image .leaf
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rcases Finset.mem_image.mp hxA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hxB with ⟨_, _, h⟩
        cases h
      have hAB_sub : A ∪ B ⊆ S := by
        refine Finset.union_subset ?_ ?_
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
      have hA_card : A.card = (Finset.univ.filter (fun p : Fin a × Bool => (FamilyFVert.tri p.1 p.2 : FamilyFVert a b c) ∈ S)).card :=
        Finset.card_image_of_injective _ (fun p₁ p₂ h => by cases p₁; cases p₂; injection h with h1 h2; exact Prod.ext h1 h2)
      have hB_card : B.card = (Finset.univ.filter (fun j : Fin b => (FamilyFVert.leaf j : FamilyFVert a b c) ∈ S)).card :=
        Finset.card_image_of_injective _ (fun _ _ h => by injection h)
      have hsumA : A.card + (Finset.univ.filter (fun p : Fin a × Bool => (FamilyFVert.tri p.1 p.2 : FamilyFVert a b c) ∉ S)).card = 2 * a := by
        rw [hA_card]
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a × Bool)))
          (p := fun p => (FamilyFVert.tri p.1 p.2 : FamilyFVert a b c) ∈ S)
        simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
        omega
      have hsumB : B.card + (Finset.univ.filter (fun j : Fin b => (FamilyFVert.leaf j : FamilyFVert a b c) ∉ S)).card = b := by
        rw [hB_card]
        simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
          (p := fun j => (FamilyFVert.leaf j : FamilyFVert a b c) ∈ S)
      have := (Finset.card_union_of_disjoint hdisjAB) ▸ Finset.card_le_card hAB_sub
      omega

/-! Theorem 9: Realization of (dim, edim, order) for 2 <= r <= t <= 2r <= n - 2 -/

inductive UnifiedHVert (a b L : ℕ) where
  | center : UnifiedHVert a b L
  | tri : Fin a → Bool → UnifiedHVert a b L
  | leaf : Fin b → UnifiedHVert a b L
  | pathV : Fin L → UnifiedHVert a b L
  deriving DecidableEq

def unifiedHEquiv (a b L : ℕ) :
    UnifiedHVert a b L ≃ Unit ⊕ (Fin a × Bool) ⊕ Fin b ⊕ Fin L where
  toFun
    | .center => Sum.inl ()
    | .tri i s => Sum.inr (Sum.inl (i, s))
    | .leaf j => Sum.inr (Sum.inr (Sum.inl j))
    | .pathV k => Sum.inr (Sum.inr (Sum.inr k))
  invFun
    | Sum.inl () => .center
    | Sum.inr (Sum.inl (i, s)) => .tri i s
    | Sum.inr (Sum.inr (Sum.inl j)) => .leaf j
    | Sum.inr (Sum.inr (Sum.inr k)) => .pathV k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨i, s⟩ | j | k <;> rfl

instance (a b L : ℕ) : Fintype (UnifiedHVert a b L) :=
  Fintype.ofEquiv _ (unifiedHEquiv a b L).symm

def unifiedHGraph (a b L : ℕ) : SimpleGraph (UnifiedHVert a b L) where
  Adj u v := match u, v with
    | .center, .tri _ _ => True
    | .tri _ _, .center => True
    | .tri i₁ s₁, .tri i₂ s₂ => i₁ = i₂ ∧ s₁ ≠ s₂
    | .center, .leaf _ => True
    | .leaf _, .center => True
    | .center, .pathV k => k.val = 0
    | .pathV k, .center => k.val = 0
    | .pathV k₁, .pathV k₂ => k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [eq_comm, ne_comm, or_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

def unifiedHDist (a b L : ℕ) (u v : UnifiedHVert a b L) : ℕ :=
  if u = v then 0
  else match u, v with
    | .center, .tri _ _ => 1
    | .tri _ _, .center => 1
    | .center, .leaf _ => 1
    | .leaf _, .center => 1
    | .center, .pathV k => k.val + 1
    | .pathV k, .center => k.val + 1
    | .tri i₁ _, .tri i₂ _ => if i₁ = i₂ then 1 else 2
    | .tri _ _, .leaf _ => 2
    | .leaf _, .tri _ _ => 2
    | .leaf _, .leaf _ => 2
    | .tri _ _, .pathV k => k.val + 2
    | .pathV k, .tri _ _ => k.val + 2
    | .leaf _, .pathV k => k.val + 2
    | .pathV k, .leaf _ => k.val + 2
    | .pathV k₁, .pathV k₂ => Int.natAbs ((k₁.val : ℤ) - (k₂.val : ℤ))
    | .center, .center => 0

lemma unifiedHGraph_connected_and_dist (a b L : ℕ) :
    (unifiedHGraph a b L).Connected ∧
    ∀ u v : UnifiedHVert a b L, (unifiedHGraph a b L).dist u v = unifiedHDist a b L u v := by
  haveI : Nonempty (UnifiedHVert a b L) := ⟨.center⟩
  refine connected_and_dist_eq_of_metric (unifiedHDist a b L) ?_ ?_ ?_ ?_
  · intro u; simp [unifiedHDist]
  · intro u v h
    by_contra hne
    simp only [unifiedHDist, hne, ↓reduceIte] at h
    cases u <;> cases v <;> dsimp only at h
    all_goals first
      | omega
      | (split_ifs at h <;> omega)
      | exact False.elim (hne rfl)
      | exact False.elim (hne (congrArg UnifiedHVert.pathV (Fin.ext (by omega))))
  · intro u v w hadj
    cases u <;> cases v <;> simp only [unifiedHGraph] at hadj
    all_goals try contradiction
    all_goals cases w <;> simp only [unifiedHDist]
    all_goals split_ifs <;> (try simp only [UnifiedHVert.pathV.injEq, UnifiedHVert.tri.injEq, UnifiedHVert.leaf.injEq, Fin.ext_iff] at *) <;> try omega
    all_goals try (exfalso; simp_all)
    all_goals omega
  · intro u v huv
    cases u with
    | center =>
      cases v with
      | center => exact False.elim (huv rfl)
      | tri i s => exact ⟨.tri i s, trivial, by simp [unifiedHDist]⟩
      | leaf j => exact ⟨.leaf j, trivial, by simp [unifiedHDist]⟩
      | pathV k =>
        have hklt : k.val < L := k.isLt
        exact ⟨.pathV ⟨0, by omega⟩, rfl, by
          by_cases hk : k.val = 0
          · have hk0 : (⟨0, by omega⟩ : Fin L) = k := Fin.ext hk.symm
            simp [hk0, hk, unifiedHDist]
          · have hne : (UnifiedHVert.pathV ⟨0, by omega⟩ : UnifiedHVert a b L) ≠ .pathV k := by
              intro h; injection h with h'; exact hk (congrArg Fin.val h').symm
            simp only [unifiedHDist, hne, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩
    | tri i s =>
      cases v with
      | tri i₂ s₂ =>
        by_cases hi : i = i₂
        · subst hi
          have hs : s ≠ s₂ := fun h => huv (by rw [h])
          exact ⟨.tri i s₂, ⟨rfl, hs⟩, by simp [unifiedHDist, huv]⟩
        · exact ⟨.center, trivial, by simp [unifiedHDist, huv, hi]⟩
      | _ => exact ⟨.center, trivial, by simp [unifiedHDist]; try omega⟩
    | leaf j =>
      cases v with
      | leaf j₂ => exact ⟨.center, trivial, by simp [unifiedHDist, huv]⟩
      | _ => exact ⟨.center, trivial, by simp [unifiedHDist]; try omega⟩
    | pathV k =>
      cases v with
      | pathV k₂ =>
        have hkne : k.val ≠ k₂.val := fun h => huv (congrArg UnifiedHVert.pathV (Fin.ext h))
        by_cases hlt : k.val < k₂.val
        · exact ⟨.pathV ⟨k.val + 1, by omega⟩, by dsimp [unifiedHGraph]; left; omega, by
            by_cases h1 : k.val + 1 = k₂.val
            · have heq : (UnifiedHVert.pathV ⟨k.val + 1, by omega⟩ : UnifiedHVert a b L) = .pathV k₂ :=
                congrArg UnifiedHVert.pathV (Fin.ext h1)
              rw [heq]; simp [unifiedHDist, huv]; omega
            · have hne : (UnifiedHVert.pathV ⟨k.val + 1, by omega⟩ : UnifiedHVert a b L) ≠ .pathV k₂ := by
                intro h; injection h with h'; exact h1 (congrArg Fin.val h')
              simp only [unifiedHDist, huv, hne, ↓reduceIte, Fin.val_mk]; omega⟩
        · exact ⟨.pathV ⟨k.val - 1, by omega⟩, by dsimp [unifiedHGraph]; right; omega, by
            by_cases h1 : k.val - 1 = k₂.val
            · have heq : (UnifiedHVert.pathV ⟨k.val - 1, by omega⟩ : UnifiedHVert a b L) = .pathV k₂ :=
                congrArg UnifiedHVert.pathV (Fin.ext h1)
              rw [heq]; simp [unifiedHDist, huv]; omega
            · have hne : (UnifiedHVert.pathV ⟨k.val - 1, by omega⟩ : UnifiedHVert a b L) ≠ .pathV k₂ := by
                intro h; injection h with h'; exact h1 (congrArg Fin.val h')
              simp only [unifiedHDist, huv, hne, ↓reduceIte, Fin.val_mk]; omega⟩
      | _ =>
        by_cases hk : k.val = 0
        · exact ⟨.center, hk, by simp [unifiedHDist, hk]⟩
        · exact ⟨.pathV ⟨k.val - 1, by omega⟩, by dsimp [unifiedHGraph]; right; omega, by
            simp only [unifiedHDist, reduceCtorEq, ↓reduceIte, Fin.val_mk]; omega⟩

lemma unifiedHGraph_dims (a b L : ℕ) (hab : 2 ≤ a + b) (hL : 1 ≤ L) :
    metricDim (unifiedHGraph a b L) = a + b ∧
    edgeMetricDim (unifiedHGraph a b L) = 2 * a + b := by
  classical
  set G := unifiedHGraph a b L
  obtain ⟨hconn, hdist⟩ := unifiedHGraph_connected_and_dist a b L
  constructor
  · apply le_antisymm
    · let S1 : Finset (UnifiedHVert a b L) := Finset.univ.image (fun i : Fin a => .tri i false)
      let S2 : Finset (UnifiedHVert a b L) := Finset.univ.image .leaf
      let S : Finset (UnifiedHVert a b L) := S1 ∪ S2
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
      have hScard : S.card = a + b := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => by injection h),
            Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
        simp
      have hSne : S.Nonempty := by rw [← Finset.card_pos, hScard]; omega
      rw [← hScard]
      refine metricDim_le ⟨hSne, fun x y hxy => ?_⟩
      by_cases hxS : x ∈ S
      · exact ⟨x, hxS, by rw [G.dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
      · by_cases hyS : y ∈ S
        · exact ⟨y, hyS, by rw [G.dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne'⟩
        · by_contra hsame; push Not at hsame
          have hnot_f : ∀ z : UnifiedHVert a b L, z ∉ S → ∀ i : Fin a, z ≠ .tri i false := by
            intro z hz i rfl; exact hz (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          have hnot_l : ∀ z : UnifiedHVert a b L, z ∉ S → ∀ j : Fin b, z ≠ .leaf j := by
            intro z hz j rfl; exact hz (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          obtain ⟨w0, hw0S⟩ := hSne
          have hex_other : ∀ w ∈ S, ∃ w' ∈ S, w' ≠ w := by
            intro w hw
            have h1lt : 1 < S.card := by omega
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
            by_cases hwu : w = u
            · exact ⟨v, hv, fun h => huv (hwu.symm.trans h.symm)⟩
            · exact ⟨u, hu, fun h => hwu h.symm⟩
          have hdist_S_center : ∀ w ∈ S, G.dist w .center = 1 := by
            intro w hw; rw [hdist]
            rcases Finset.mem_union.mp hw with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; simp [unifiedHDist]
            · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; simp [unifiedHDist]
          have hdist_S_path : ∀ (w : UnifiedHVert a b L), w ∈ S → ∀ k : Fin L, G.dist w (.pathV k) = k.val + 2 := by
            intro w hw k; rw [hdist]
            rcases Finset.mem_union.mp hw with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; simp [unifiedHDist]
            · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; simp [unifiedHDist]
          cases x with
          | leaf j => exact False.elim (hnot_l _ hxS j rfl)
          | center =>
            cases y with
            | center => exact hxy rfl
            | leaf j => exact False.elim (hnot_l _ hyS j rfl)
            | pathV k =>
              have h0 := hsame w0 hw0S
              rw [hdist_S_center w0 hw0S, hdist_S_path w0 hw0S k] at h0; omega
            | tri i s =>
              have hs : s = true := by cases s; exact False.elim (hnot_f _ hyS i rfl); rfl
              subst hs
              have htiS : (UnifiedHVert.tri i false : UnifiedHVert a b L) ∈ S :=
                Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              obtain ⟨w', hw'S, hne'⟩ := hex_other _ htiS
              have hw' := hsame w' hw'S
              rw [hdist_S_center w' hw'S, hdist] at hw'
              rcases Finset.mem_union.mp hw'S with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨i', _, rfl⟩
                have hi' : i' ≠ i := fun h => hne' (by rw [h])
                simp [unifiedHDist, hi'] at hw'
              · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
                simp [unifiedHDist] at hw'
          | tri i₁ s₁ =>
            have hs₁ : s₁ = true := by cases s₁; exact False.elim (hnot_f _ hxS i₁ rfl); rfl
            subst hs₁
            have htiS : (UnifiedHVert.tri i₁ false : UnifiedHVert a b L) ∈ S :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₁))
            cases y with
            | leaf j => exact False.elim (hnot_l _ hyS j rfl)
            | center =>
              obtain ⟨w', hw'S, hne'⟩ := hex_other _ htiS
              have hw' := hsame w' hw'S
              rw [hdist_S_center w' hw'S, hdist] at hw'
              rcases Finset.mem_union.mp hw'S with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨i', _, rfl⟩
                have hi' : i' ≠ i₁ := fun h => hne' (by rw [h])
                simp [unifiedHDist, hi'] at hw'
              · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
                simp [unifiedHDist] at hw'
            | tri i₂ s₂ =>
              have hs₂ : s₂ = true := by cases s₂; exact False.elim (hnot_f _ hyS i₂ rfl); rfl
              subst hs₂
              have hi_ne : i₁ ≠ i₂ := fun h => hxy (by rw [h])
              have hti := hsame _ htiS
              rw [hdist, hdist] at hti
              simp [unifiedHDist, hi_ne] at hti
            | pathV k =>
              have hti := hsame _ htiS
              rw [hdist, hdist_S_path _ htiS k] at hti
              simp [unifiedHDist] at hti
          | pathV k₁ =>
            cases y with
            | leaf j => exact False.elim (hnot_l _ hyS j rfl)
            | center =>
              have h0 := hsame w0 hw0S
              rw [hdist_S_path w0 hw0S k₁, hdist_S_center w0 hw0S] at h0; omega
            | tri i s =>
              have hs : s = true := by cases s; exact False.elim (hnot_f _ hyS i rfl); rfl
              subst hs
              have htiS : (UnifiedHVert.tri i false : UnifiedHVert a b L) ∈ S :=
                Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              have hti := hsame _ htiS
              rw [hdist_S_path _ htiS k₁, hdist] at hti
              simp [unifiedHDist] at hti
            | pathV k₂ =>
              have h0 := hsame w0 hw0S
              rw [hdist_S_path w0 hw0S k₁, hdist_S_path w0 hw0S k₂] at h0
              exact hxy (congrArg UnifiedHVert.pathV (Fin.ext (by omega)))
    · refine le_metricDim hconn fun S hS => ?_
      have htri : ∀ i : Fin a, (S ∩ {.tri i false, .tri i true}).Nonempty := by
        intro i; by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        obtain ⟨w, hwS, hdw⟩ := hS.2 (.tri i false) (.tri i true) (fun h => by cases h)
        apply hdw; rw [hdist, hdist]
        have hwf : w ≠ .tri i false := fun h => by
          have : w ∈ S ∩ {.tri i false, .tri i true} := Finset.mem_inter.mpr ⟨hwS, by simp [h]⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        have hwt : w ≠ .tri i true := fun h => by
          have : w ∈ S ∩ {.tri i false, .tri i true} := Finset.mem_inter.mpr ⟨hwS, by simp [h]⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        cases w with
        | tri i' s' =>
          have hi' : i' ≠ i := by intro rfl; cases s' <;> contradiction
          simp [unifiedHDist, hi']
        | _ => simp [unifiedHDist]
      -- Among the b+1 disjoint branches {leaf 0}, ..., {leaf (b-1)}, {pathV k | k : Fin L}, at most 1 misses S
      let branch (idx : Option (Fin b)) : Finset (UnifiedHVert a b L) :=
        match idx with
        | some j => {.leaf j}
        | none => Finset.univ.image .pathV
      let rep (idx : Option (Fin b)) : UnifiedHVert a b L :=
        match idx with
        | some j => .leaf j
        | none => .pathV ⟨0, by omega⟩
      have hmiss : (Finset.univ.filter (fun idx : Option (Fin b) => Disjoint S (branch idx))).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨idx₁, h1, idx₂, h2, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hrep_ne : rep idx₁ ≠ rep idx₂ := by
          cases idx₁ <;> cases idx₂ <;> simp [rep] at hne ⊢ <;> exact hne
        obtain ⟨w, hwS, hdw⟩ := hS.2 (rep idx₁) (rep idx₂) hrep_ne
        apply hdw; rw [hdist, hdist]
        have hnot1 : w ∉ branch idx₁ := Finset.disjoint_left.mp h1 hwS
        have hnot2 : w ∉ branch idx₂ := Finset.disjoint_left.mp h2 hwS
        have hdist_rep : ∀ (idx : Option (Fin b)), w ∉ branch idx →
            unifiedHDist a b L w (rep idx) =
              match w with | .center => 1 | .pathV k => k.val + 2 | _ => 2 := by
          intro idx hnot
          cases idx with
          | some j =>
            have hwj : w ≠ .leaf j := fun h => hnot (by simp [branch, h])
            cases w <;> simp [rep, unifiedHDist, hwj]
          | none =>
            have hwp : ∀ k : Fin L, w ≠ .pathV k := fun k h => hnot (by simp [branch, h])
            cases w with
            | pathV k => exact False.elim (hwp k rfl)
            | center => simp [rep, unifiedHDist]
            | tri _ _ => simp [rep, unifiedHDist]
            | leaf _ => simp [rep, unifiedHDist]
        rw [hdist_rep idx₁ hnot1, hdist_rep idx₂ hnot2]
      let A : Finset (UnifiedHVert a b L) := S.filter (fun w => match w with | .tri _ _ => True | _ => False)
      let B : Finset (UnifiedHVert a b L) := S.filter (fun w => match w with | .leaf _ => True | .pathV _ => True | _ => False)
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        simp only [A, B, Finset.mem_filter] at hxA hxB; cases x <;> simp_all
      have hA_ge : a ≤ A.card := by
        let f : Fin a → UnifiedHVert a b L := fun i => (htri i).choose
        have hf_mem : ∀ i, f i ∈ A := fun i => by
          have hm := (htri i).choose_spec
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hm
          simp only [A, Finset.mem_filter]
          refine ⟨hm.1, ?_⟩
          change match (htri i).choose with | .tri _ _ => True | _ => False
          rcases hm.2 with h | h <;> rw [h] <;> trivial
        have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
          have hm1 : f i₁ ∈ ({.tri i₁ false, .tri i₁ true} : Finset _) := (Finset.mem_inter.mp (htri i₁).choose_spec).2
          have hm2 : f i₂ ∈ ({.tri i₂ false, .tri i₂ true} : Finset _) := (Finset.mem_inter.mp (htri i₂).choose_spec).2
          rw [heq] at hm1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> (rw [h1] at h2; injection h2)
        calc a = (Finset.univ : Finset (Fin a)).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ A.card := Finset.card_le_card (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf_mem i)
      have hB_ge : b ≤ B.card := by
        let hit := Finset.univ.filter (fun idx : Option (Fin b) => ¬ Disjoint S (branch idx))
        have hsum : hit.card + (Finset.univ.filter (fun idx : Option (Fin b) => Disjoint S (branch idx))).card = b + 1 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Option (Fin b))))
            (p := fun idx => Disjoint S (branch idx))
          simp [Fintype.card_option, Fintype.card_fin] at this
          dsimp only [hit]
          omega
        have hhit_ge : b ≤ hit.card := by omega
        have hex_pick : ∀ idx : Option (Fin b), idx ∈ hit → ∃ w ∈ B, w ∈ branch idx := by
          intro idx hidx
          simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hidx
          obtain ⟨w, hwS, hwb⟩ := hidx
          refine ⟨w, ?_, hwb⟩
          simp only [B, Finset.mem_filter]
          refine ⟨hwS, ?_⟩
          cases idx with
          | some j => simp [branch] at hwb; subst hwb; trivial
          | none => simp [branch] at hwb; rcases hwb with ⟨k, rfl⟩; trivial
        let g : {idx : Option (Fin b) // idx ∈ hit} → UnifiedHVert a b L :=
          fun idx => (hex_pick idx.1 idx.2).choose
        have hg_mem : ∀ x, g x ∈ B := fun x => (hex_pick x.1 x.2).choose_spec.1
        have hg_inj : Function.Injective g := fun x₁ x₂ heq => by
          have h1 : g x₁ ∈ branch x₁.1 := (hex_pick x₁.1 x₁.2).choose_spec.2
          have h2 : g x₂ ∈ branch x₂.1 := (hex_pick x₂.1 x₂.2).choose_spec.2
          rw [heq] at h1
          apply Subtype.ext
          rcases hx1 : x₁.1 with _ | j₁ <;> rcases hx2 : x₂.1 with _ | j₂
          all_goals simp only [hx1, hx2, branch, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          · rfl
          · rcases h1 with ⟨_, h1'⟩; rw [h2] at h1'; cases h1'
          · rcases h2 with ⟨_, h2'⟩; rw [h1] at h2'; cases h2'
          · rw [h1] at h2; injection h2 with hj; rw [hj]
        have hle := Fintype.card_le_of_injective (fun x : {idx : Option (Fin b) // idx ∈ hit} => (⟨g x, hg_mem x⟩ : B))
          (fun x₁ x₂ h => hg_inj (congrArg Subtype.val h))
        simp only [Fintype.card_coe] at hle
        omega
      have hAB_sub : A ∪ B ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have := (Finset.card_union_of_disjoint hdisjAB) ▸ Finset.card_le_card hAB_sub
      omega
  · apply le_antisymm
    · let S1 : Finset (UnifiedHVert a b L) := Finset.univ.image (fun p : Fin a × Bool => .tri p.1 p.2)
      let S2 : Finset (UnifiedHVert a b L) := Finset.univ.image .leaf
      let S : Finset (UnifiedHVert a b L) := S1 ∪ S2
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
      have hScard : S.card = 2 * a + b := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun p₁ p₂ h => by cases p₁; cases p₂; injection h with h1 h2; exact Prod.ext h1 h2),
            Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
        simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
      have hSne : S.Nonempty := by rw [← Finset.card_pos, hScard]; omega
      rw [← hScard]
      refine edgeMetricDim_le ⟨hSne, fun e₁ he₁ e₂ he₂ hne => ?_⟩
      by_contra hsame; push Not at hsame
      have hzero : ∀ w ∈ S, (w ∈ e₁ ↔ w ∈ e₂) := fun w hw => by
        rw [← edgeDist_eq_zero_iff hconn, ← edgeDist_eq_zero_iff hconn, hsame w hw]
      obtain ⟨w0, hw0S⟩ := hSne
      have hedge_class : ∀ e ∈ G.edgeSet,
          (∃ (i : Fin a) (s : Bool), e = s(.center, .tri i s)) ∨
          (∃ i : Fin a, e = s(.tri i false, .tri i true)) ∨
          (∃ j : Fin b, e = s(.center, .leaf j)) ∨
          e = s(.center, .pathV ⟨0, by omega⟩) ∨
          (∃ (k : Fin L) (hk : k.val + 1 < L), e = s(.pathV k, .pathV ⟨k.val + 1, by omega⟩)) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          cases u with
          | center =>
            cases v with
            | tri i s => exact Or.inl ⟨i, s, rfl⟩
            | leaf j => exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
            | pathV k => exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [show k = ⟨0, by omega⟩ from Fin.ext he]))))
            | _ => cases he
          | tri i₁ s₁ =>
            cases v with
            | center => exact Or.inl ⟨i₁, s₁, Sym2.eq_swap⟩
            | tri i₂ s₂ =>
              rcases he with ⟨rfl, hs⟩
              cases s₁ <;> cases s₂
              · exact False.elim (hs rfl)
              · exact Or.inr (Or.inl ⟨i₁, rfl⟩)
              · exact Or.inr (Or.inl ⟨i₁, Sym2.eq_swap⟩)
              · exact False.elim (hs rfl)
            | _ => cases he
          | leaf j =>
            cases v with
            | center => exact Or.inr (Or.inr (Or.inl ⟨j, Sym2.eq_swap⟩))
            | _ => cases he
          | pathV k₁ =>
            cases v with
            | center => exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [show k₁ = ⟨0, by omega⟩ from Fin.ext he, Sym2.eq_swap]))))
            | pathV k₂ =>
              have h1lt := k₁.isLt
              have h2lt := k₂.isLt
              rcases he with h1 | h1
              · have hlt : k₁.val + 1 < L := by omega
                have hk2 : k₂ = ⟨k₁.val + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k₁, hlt, by rw [hk2]⟩)))
              · have hlt : k₂.val + 1 < L := by omega
                have hk1 : k₁ = ⟨k₂.val + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k₂, hlt, by rw [hk1, Sym2.eq_swap]⟩)))
            | _ => cases he
      have hw0_path : ∀ k : Fin L, G.dist (.pathV k) w0 = k.val + 2 := fun k => by
        rw [hdist]
        rcases Finset.mem_union.mp hw0S with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; simp [unifiedHDist]
        · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; simp [unifiedHDist]
      have hw0_center : G.dist .center w0 = 1 := by
        rw [hdist]
        rcases Finset.mem_union.mp hw0S with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; simp [unifiedHDist]
        · rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; simp [unifiedHDist]
      rcases hedge_class e₁ he₁ with ⟨i₁, s₁, rfl⟩ | ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ | rfl | ⟨k₁, hk₁, rfl⟩ <;>
      rcases hedge_class e₂ he₂ with ⟨i₂, s₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ | rfl | ⟨k₂, hk₂, rfl⟩
      · have hm := (hzero (.tri i₁ s₁) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, s₁))))).mp (by simp)
        simp only [Sym2.mem_iff, reduceCtorEq, false_or] at hm
        injection hm with hi hs; subst hi; subst hs; exact hne rfl
      · have h1 := (hzero (.tri i₂ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₂, false))))).mpr (by simp)
        have h2 := (hzero (.tri i₂ true) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₂, true))))).mpr (by simp)
        simp only [Sym2.mem_iff, reduceCtorEq, false_or] at h1 h2
        rw [← h1] at h2; cases h2
      · have hm := (hzero (.tri i₁ s₁) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, s₁))))).mp (by simp)
        simp at hm
      · have hm := (hzero (.tri i₁ s₁) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, s₁))))).mp (by simp)
        simp at hm
      · have hm := (hzero (.tri i₁ s₁) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, s₁))))).mp (by simp)
        simp at hm
      · have h1 := (hzero (.tri i₁ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, false))))).mp (by simp)
        have h2 := (hzero (.tri i₁ true) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, true))))).mp (by simp)
        simp only [Sym2.mem_iff, reduceCtorEq, false_or] at h1 h2
        rw [← h1] at h2; cases h2
      · have h1 := (hzero (.tri i₁ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, false))))).mp (by simp)
        simp only [Sym2.mem_iff] at h1
        rcases h1 with h | h <;> (injection h with hi _; subst hi; exact hne rfl)
      · have h1 := (hzero (.tri i₁ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, false))))).mp (by simp)
        simp at h1
      · have h1 := (hzero (.tri i₁ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, false))))).mp (by simp)
        simp at h1
      · have h1 := (hzero (.tri i₁ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, false))))).mp (by simp)
        simp at h1
      · have hm := (hzero (.leaf j₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))).mp (by simp)
        simp at hm
      · have hm := (hzero (.leaf j₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))).mp (by simp)
        simp at hm
      · have hm := (hzero (.leaf j₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))).mp (by simp)
        simp only [Sym2.mem_iff, reduceCtorEq, false_or] at hm
        injection hm with hj; subst hj; exact hne rfl
      · have hm := (hzero (.leaf j₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))).mp (by simp)
        simp at hm
      · have hm := (hzero (.leaf j₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))).mp (by simp)
        simp at hm
      · have hm := (hzero (.tri i₂ s₂) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₂, s₂))))).mpr (by simp)
        simp at hm
      · have hm := (hzero (.tri i₂ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₂, false))))).mpr (by simp)
        simp at hm
      · have hm := (hzero (.leaf j₂) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₂)))).mpr (by simp)
        simp at hm
      · exact hne rfl
      · have hw0 := hsame w0 hw0S
        simp only [edgeDist_mk, hw0_center, hw0_path, Fin.val_mk] at hw0; omega
      · have hm := (hzero (.tri i₂ s₂) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₂, s₂))))).mpr (by simp)
        simp at hm
      · have hm := (hzero (.tri i₂ false) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i₂, false))))).mpr (by simp)
        simp at hm
      · have hm := (hzero (.leaf j₂) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₂)))).mpr (by simp)
        simp at hm
      · have hw0 := hsame w0 hw0S
        simp only [edgeDist_mk, hw0_center, hw0_path, Fin.val_mk] at hw0; omega
      · have hw0 := hsame w0 hw0S
        simp only [edgeDist_mk, hw0_path, Fin.val_mk] at hw0
        have hk_eq : k₁ = k₂ := Fin.ext (by omega)
        subst hk_eq; exact hne rfl
    · refine le_edgeMetricDim hconn fun S hS => ?_
      -- 2a + b + 1 pairwise disjoint vertex sets, each paired with an edge incident to center
      let Idx := (Fin a × Bool) ⊕ Fin b ⊕ Unit
      let part : Idx → Finset (UnifiedHVert a b L)
        | Sum.inl p => {.tri p.1 p.2}
        | Sum.inr (Sum.inl j) => {.leaf j}
        | Sum.inr (Sum.inr ()) => Finset.univ.image .pathV
      let nbr : Idx → UnifiedHVert a b L
        | Sum.inl p => .tri p.1 p.2
        | Sum.inr (Sum.inl j) => .leaf j
        | Sum.inr (Sum.inr ()) => .pathV ⟨0, by omega⟩
      have hmiss : (Finset.univ.filter (fun idx : Idx => Disjoint S (part idx))).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨idx₁, h1, idx₂, h2, hne⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hadj1 : G.Adj .center (nbr idx₁) := by
          rcases idx₁ with ⟨_, _⟩ | _ | ⟨⟩ <;> dsimp [G, unifiedHGraph, nbr] <;> first | trivial | rfl
        have hadj2 : G.Adj .center (nbr idx₂) := by
          rcases idx₂ with ⟨_, _⟩ | _ | ⟨⟩ <;> dsimp [G, unifiedHGraph, nbr] <;> first | trivial | rfl
        have hnbr_ne : nbr idx₁ ≠ nbr idx₂ := by
          rcases idx₁ with ⟨i₁, s₁⟩ | j₁ | ⟨⟩ <;> rcases idx₂ with ⟨i₂, s₂⟩ | j₂ | ⟨⟩ <;>
            simp [nbr] at hne ⊢
          · intro h1 h2; exact hne (by rw [h1, h2])
          · intro h; exact hne (by rw [h])
        have hene : s((UnifiedHVert.center : UnifiedHVert a b L), nbr idx₁) ≠ s(.center, nbr idx₂) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hnbr_ne h
          · exact (G.ne_of_adj hadj2) h
        obtain ⟨w, hwS, hdw⟩ := hS.2 _ hadj1 _ hadj2 hene
        apply hdw
        have hnot1 : w ∉ part idx₁ := Finset.disjoint_left.mp h1 hwS
        have hnot2 : w ∉ part idx₂ := Finset.disjoint_left.mp h2 hwS
        have hed_eq : ∀ (idx : Idx), w ∉ part idx →
            edgeDist G s(.center, nbr idx) w = G.dist .center w := by
          intro idx hnot
          simp only [edgeDist_mk, G, hdist]
          rcases idx with ⟨i, s⟩ | j | ⟨⟩
          · have hne' : (UnifiedHVert.tri i s : UnifiedHVert a b L) ≠ w := fun h => hnot (by simp [part, h])
            cases w <;> simp [nbr, unifiedHDist, hne'] <;> try split_ifs <;> omega
          · have hne' : (UnifiedHVert.leaf j : UnifiedHVert a b L) ≠ w := fun h => hnot (by simp [part, h])
            cases w <;> simp [nbr, unifiedHDist, hne'] <;> omega
          · have hwp : ∀ k : Fin L, w ≠ .pathV k := fun k h => hnot (by simp [part, h])
            cases w with
            | pathV k => exact False.elim (hwp k rfl)
            | center => simp [nbr, unifiedHDist]
            | tri _ _ => simp [nbr, unifiedHDist]
            | leaf _ => simp [nbr, unifiedHDist]
        rw [hed_eq idx₁ hnot1, hed_eq idx₂ hnot2]
      let hit := Finset.univ.filter (fun idx : Idx => ¬ Disjoint S (part idx))
      have hsum : hit.card + (Finset.univ.filter (fun idx : Idx => Disjoint S (part idx))).card = 2 * a + b + 1 := by
        have hcard_idx : (Finset.univ : Finset Idx).card = 2 * a + b + 1 := by
          simp [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          omega
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Idx))
          (p := fun idx => Disjoint S (part idx))
        rw [hcard_idx] at this
        dsimp only [hit]
        omega
      have hex_pick : ∀ idx : Idx, idx ∈ hit → ∃ w ∈ S, w ∈ part idx := by
        intro idx hidx
        simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hidx
        exact hidx
      let g : {idx : Idx // idx ∈ hit} → S :=
        fun x => ⟨(hex_pick x.1 x.2).choose, (hex_pick x.1 x.2).choose_spec.1⟩
      let tag : UnifiedHVert a b L → Option Idx
        | .tri i s => some (Sum.inl (i, s))
        | .leaf j => some (Sum.inr (Sum.inl j))
        | .pathV _ => some (Sum.inr (Sum.inr ()))
        | .center => none
      have htag : ∀ idx w, w ∈ part idx → tag w = some idx := by
        intro idx w hw
        rcases idx with ⟨i, s⟩ | j | ⟨⟩ <;> simp only [part, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hw
        · rw [hw]
        · rw [hw]
        · rcases hw with ⟨_, rfl⟩; rfl
      have hg_inj : Function.Injective g := fun x₁ x₂ heq => by
        have hval : (g x₁).1 = (g x₂).1 := congrArg Subtype.val heq
        have ht1 := htag x₁.1 (g x₁).1 (hex_pick x₁.1 x₁.2).choose_spec.2
        have ht2 := htag x₂.1 (g x₂).1 (hex_pick x₂.1 x₂.2).choose_spec.2
        rw [hval] at ht1
        exact Subtype.ext (Option.some.inj (ht1.symm.trans ht2))
      have hle := Fintype.card_le_of_injective g hg_inj
      simp only [Fintype.card_coe] at hle
      omega

/-- Theorem 9 -/
def claim_9 : Prop :=
  ∀ r t n : ℕ, 2 ≤ r → r ≤ t → t ≤ 2 * r → 2 * r ≤ n - 2 →
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ metricDim G = r ∧ edgeMetricDim G = t

theorem prove_claim_9 : claim_9 := by
  intro r t n hr hrt ht2r h2rn
  let a := t - r
  let b := 2 * r - t
  let L := n - t - 1
  have hab : 2 ≤ a + b := by omega
  have hL : 1 ≤ L := by omega
  have hcard : Fintype.card (UnifiedHVert a b L) = n := by
    rw [Fintype.card_congr (unifiedHEquiv a b L)]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  let e : UnifiedHVert a b L ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := SimpleGraph.comap e.symm (unifiedHGraph a b L)
  have iso : unifiedHGraph a b L ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro u v
      simp [G]
  }
  have hconnH := (unifiedHGraph_connected_and_dist a b L).1
  obtain ⟨hdimH, hedH⟩ := unifiedHGraph_dims a b L hab hL
  refine ⟨G, iso.connected_iff.mp hconnH, ?_, ?_⟩
  · rw [← iso_metricDim iso, hdimH]; omega
  · rw [← iso_edgeMetricDim iso, hedH]; omega

/-! Remark 3: Trees that are not paths -/

def edgeRelAt {V : Type*} (T : SimpleGraph V) (v : V) (e f : Sym2 V) : Prop :=
  e ∈ T.edgeSet ∧ f ∈ T.edgeSet ∧
  ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ e ∈ p.edges ∧ f ∈ p.edges ∧
    (v ∈ p.support → v = a ∨ v = b)

def edgeInducedGraph {V : Type*} (C : Set (Sym2 V)) :
    SimpleGraph {x : V // ∃ e ∈ C, x ∈ e} where
  Adj x y := s(x.1, y.1) ∈ C ∧ x.1 ≠ y.1
  symm := ⟨fun _ _ h => ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def bridgeClasses {V : Type*} (T : SimpleGraph V) (v : V) : Set (Set (Sym2 V)) :=
  {C : Set (Sym2 V) | ∃ e ∈ T.edgeSet, C = {f | edgeRelAt T v e f}}

noncomputable def numLegs {V : Type*} (T : SimpleGraph V) (v : V) : ℕ :=
  Set.ncard {C ∈ bridgeClasses T v | ∃ k : ℕ, Nonempty (edgeInducedGraph C ≃g pathGraph k)}

/-! Tree path, branch, bridge, and leg lemmas -/

noncomputable def treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma treePath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma treePath_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

lemma treePath_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    treePath hT u u = Walk.nil :=
  (treePath_unique hT Walk.nil Walk.IsPath.nil).symm

lemma treePath_reverse {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  treePath_unique hT _ (treePath_isPath hT u v).reverse

lemma treePath_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).length = T.dist u v := by
  classical
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
    have hq : (p.toPath : T.Walk u v) = treePath hT u v := treePath_unique hT _ p.toPath.2
    rw [← hq, ← hp]
    have hsub := p.support_bypass_sublist_support.length_le
    simp only [Walk.length_support, Walk.toPath] at hsub ⊢
    omega
  · exact SimpleGraph.dist_le _

lemma tree_dist_triangle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (a b c : V) :
    T.dist a c ≤ T.dist a b + T.dist b c := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist b c
  calc T.dist a c ≤ (p.append q).length := SimpleGraph.dist_le _
    _ = T.dist a b + T.dist b c := by rw [Walk.length_append, hp, hq]

lemma tree_mem_support_iff_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v x : V) :
    x ∈ (treePath hT u v).support ↔ T.dist u x + T.dist x v = T.dist u v := by
  classical
  constructor
  · intro hx
    have hp := treePath_isPath hT u v
    let p1 := (treePath hT u v).takeUntil x hx
    let p2 := (treePath hT u v).dropUntil x hx
    have hp1 : p1.IsPath := hp.takeUntil hx
    have hp2 : p2.IsPath := hp.dropUntil hx
    have h1 : p1 = treePath hT u x := treePath_unique hT p1 hp1
    have h2 : p2 = treePath hT x v := treePath_unique hT p2 hp2
    have happ := Walk.take_spec (treePath hT u v) hx
    have hlen := congrArg Walk.length happ
    rw [Walk.length_append] at hlen
    change p1.length + p2.length = (treePath hT u v).length at hlen
    rw [h1, h2, treePath_length_eq_dist, treePath_length_eq_dist, treePath_length_eq_dist] at hlen
    exact hlen
  · intro hdist
    let q := (treePath hT u x).append (treePath hT x v)
    have hqlen : q.length = T.dist u v := by
      rw [Walk.length_append, treePath_length_eq_dist, treePath_length_eq_dist, hdist]
    have hq_path : q.IsPath := by
      by_contra hnot
      -- If q is not a path, its support has a duplicate, so toPath is strictly shorter!
      have hsub := Walk.support_toPath_subset_support q
      have hlen_eq : (q.toPath : T.Walk u v).length = q.length := by
        have h1 : (q.toPath : T.Walk u v) = treePath hT u v := treePath_unique hT _ q.toPath.2
        rw [h1, treePath_length_eq_dist, hqlen]
      -- In a walk, support.length = length + 1; nodup iff length of dedup = length
      have hnodup : q.support.Nodup := by
        have hcard1 : (q.toPath : T.Walk u v).support.length = q.support.length := by
          simp [Walk.length_support, hlen_eq]
        have hnodup_p : (q.toPath : T.Walk u v).support.Nodup := q.toPath.2.support_nodup
        -- A nodup list that is a subset of a list of the same length is a perm, hence the target is nodup!
        have hle_finset : (q.toPath : T.Walk u v).support.toFinset ⊆ q.support.toFinset := by
          intro z hz; simp only [List.mem_toFinset] at hz ⊢; exact hsub hz
        have hcard_le : (q.toPath : T.Walk u v).support.length ≤ q.support.toFinset.card := by
          rw [← List.toFinset_card_of_nodup hnodup_p]
          exact Finset.card_le_card hle_finset
        have hcard_ge : q.support.toFinset.card ≤ q.support.length := List.toFinset_card_le _
        have hcard_eq : q.support.toFinset.card = q.support.length := by omega
        have hdedup_len : q.support.dedup.length = q.support.length := by
          rw [← List.card_toFinset]; exact hcard_eq
        have hdedup_eq : q.support.dedup = q.support :=
          (List.dedup_sublist q.support).eq_of_length hdedup_len
        exact hdedup_eq ▸ List.nodup_dedup q.support
      exact hnot (Walk.IsPath.mk' hnodup)
    have hq_eq : q = treePath hT u v := treePath_unique hT q hq_path
    rw [← hq_eq, Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)

def inBranch {V : Type*} {T : SimpleGraph V} (_hT : T.IsTree) (v w x : V) : Prop :=
  T.Adj v w ∧ T.dist v x = 1 + T.dist w x

lemma inBranch_iff_mem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v w : V}
    (hvw : T.Adj v w) (x : V) :
    inBranch hT v w x ↔ w ∈ (treePath hT v x).support := by
  rw [inBranch, tree_mem_support_iff_dist hT v x w, SimpleGraph.dist_eq_one_iff_adj.mpr hvw]
  exact ⟨fun h => h.2.symm, fun h => ⟨hvw, h.symm⟩⟩

lemma inBranch_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v w : V} (hvw : T.Adj v w) :
    inBranch hT v w w :=
  ⟨hvw, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvw, T.dist_self]⟩

lemma not_inBranch_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    ¬ inBranch hT v w v := by
  rintro ⟨_, h⟩; rw [T.dist_self] at h; omega

lemma tree_eq_snd_of_adj_mem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v w x w' : V} (hvw : T.Adj v w) (q : T.Walk w x)
    (hpath : (Walk.cons hvw q).IsPath) (hvw' : T.Adj v w')
    (hw'_mem : w' ∈ (Walk.cons hvw q).support) : w' = w := by
  classical
  rw [Walk.support_cons, List.mem_cons] at hw'_mem
  rcases hw'_mem with rfl | hq_mem
  · exact False.elim (T.ne_of_adj hvw' rfl)
  · have hq_path : q.IsPath := hpath.of_cons
    have htake_path : (q.takeUntil w' hq_mem).IsPath := hq_path.takeUntil hq_mem
    have hv_not_q : v ∉ q.support := by
      have hnd := hpath.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hv_not_take : v ∉ (q.takeUntil w' hq_mem).support := fun h =>
      hv_not_q (Walk.support_takeUntil_subset_support q hq_mem h)
    have hp1 : (Walk.cons hvw (q.takeUntil w' hq_mem)).IsPath :=
      Walk.IsPath.cons htake_path hv_not_take
    have hp2 : (Walk.cons hvw' Walk.nil).IsPath :=
      (Walk.isPath_def _).mpr (by simp [T.ne_of_adj hvw'])
    have heq := (treePath_unique hT _ hp1).trans (treePath_unique hT _ hp2).symm
    have hlen := congrArg Walk.length heq
    simp only [Walk.length_cons, Walk.length_nil] at hlen
    have hlen0 : (q.takeUntil w' hq_mem).length = 0 := by omega
    exact (Walk.eq_of_length_eq_zero hlen0).symm

lemma existsUnique_inBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v x : V} (hxv : x ≠ v) :
    ∃! w : V, inBranch hT v w x := by
  generalize hp : treePath hT v x = p
  cases p with
  | nil => exact False.elim (hxv rfl)
  | @cons _ w _ hvw q =>
    refine ⟨w, ?_, ?_⟩
    · have hpath := treePath_isPath hT v x
      rw [hp] at hpath
      have hq_eq : q = treePath hT w x := treePath_unique hT q hpath.of_cons
      have hlen := congrArg Walk.length hp
      rw [Walk.length_cons, hq_eq, treePath_length_eq_dist, treePath_length_eq_dist] at hlen
      exact ⟨hvw, by omega⟩
    · intro w' hw'
      have hw'_mem : w' ∈ (treePath hT v x).support := (inBranch_iff_mem_support hT hw'.1 x).mp hw'
      have hpath := treePath_isPath hT v x
      rw [hp] at hw'_mem hpath
      exact tree_eq_snd_of_adj_mem_support hT hvw q hpath hw'.1 hw'_mem

lemma not_inBranch_dist_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v w x : V}
    (hvw : T.Adj v w) (hnot : ¬ inBranch hT v w x) :
    T.dist w x = 1 + T.dist v x := by
  have hdiff := hvw.diff_dist_adj (u := x)
  rw [T.dist_comm (u := x) (v := v), T.dist_comm (u := x) (v := w)] at hdiff
  have hne : T.dist v x ≠ T.dist w x := by
    intro h
    have hpx := treePath_isPath hT v x
    by_cases hxv : x = v
    · subst hxv; rw [T.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hvw.symm] at h; omega
    · have hw_not : w ∉ (treePath hT v x).support := mt (inBranch_iff_mem_support hT hvw x).mpr hnot
      have hq : (Walk.cons hvw.symm (treePath hT v x)).IsPath :=
        Walk.IsPath.cons hpx hw_not
      have hq_eq := treePath_unique hT _ hq
      have hlen := congrArg Walk.length hq_eq
      rw [Walk.length_cons, treePath_length_eq_dist, treePath_length_eq_dist] at hlen
      omega
  have hne2 : T.dist v x ≠ 1 + T.dist w x := fun h => hnot ⟨hvw, h⟩
  rcases hdiff with h | h | h <;> omega

lemma dist_across_branch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v w x y : V}
    (hx : inBranch hT v w x) (hy : ¬ inBranch hT v w y) :
    v ∈ (treePath hT x y).support ∧ T.dist x y = T.dist x v + T.dist v y := by
  have h1 : v ∈ (treePath hT x y).support := by
    -- Concatenate treePath x v and treePath v y; prove it's a path!
    have hpx := treePath_isPath hT x v
    have hpy := treePath_isPath hT v y
    have hdisj : ∀ z, z ∈ (treePath hT x v).support → z ∈ (treePath hT v y).support → z = v := by
      intro z hzx hzy
      by_contra hzv
      have hzx' : z ∈ (treePath hT v x).support := by
        rw [← treePath_reverse hT x v, Walk.support_reverse, List.mem_reverse]; exact hzx
      obtain ⟨w1, hw1, huniq1⟩ := existsUnique_inBranch hT hzv
      -- Since z is on treePath v x, w1 is also on treePath v x -> w1 = w!
      have hw1_x : inBranch hT v w1 x := by
        rw [inBranch_iff_mem_support hT hw1.1]
        have hdx := (tree_mem_support_iff_dist hT v x z).mp hzx'
        have hdz := (tree_mem_support_iff_dist hT v z w1).mp ((inBranch_iff_mem_support hT hw1.1 z).mp hw1)
        have htri := tree_dist_triangle hT v w1 x
        have htri2 := tree_dist_triangle hT w1 z x
        have h1' : T.dist v w1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw1.1
        rw [tree_mem_support_iff_dist hT v x w1]
        omega
      have hw1_eq : w1 = w := by
        have hxv : x ≠ v := fun h => not_inBranch_self hT v w (h ▸ hx)
        obtain ⟨u, _, hu⟩ := existsUnique_inBranch hT hxv
        exact (hu w1 hw1_x).trans (hu w hx).symm
      subst w1
      -- Since z is on treePath v y, w is also on treePath v y -> inBranch v w y, contradiction!
      have hwy : inBranch hT v w y := by
        rw [inBranch_iff_mem_support hT hw1.1]
        have hdy := (tree_mem_support_iff_dist hT v y z).mp hzy
        have hdz := (tree_mem_support_iff_dist hT v z w).mp ((inBranch_iff_mem_support hT hw1.1 z).mp hw1)
        have htri := tree_dist_triangle hT v w y
        have htri2 := tree_dist_triangle hT w z y
        have h1' : T.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw1.1
        rw [tree_mem_support_iff_dist hT v y w]
        omega
      exact hy hwy
    have happ_path : ((treePath hT x v).append (treePath hT v y)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      rw [List.nodup_append]
      refine ⟨hpx.support_nodup, hpy.support_nodup.tail, fun a ha b hb hab => ?_⟩
      subst a
      have hbv : b ∈ (treePath hT v y).support := List.mem_of_mem_tail hb
      have hbeq : b = v := hdisj b ha hbv
      subst b
      have hhead : (treePath hT v y).support = v :: (treePath hT v y).support.tail := by
        cases h : treePath hT v y <;> simp
      have hnd := hpy.support_nodup
      rw [hhead, List.nodup_cons] at hnd
      exact hnd.1 hb
    have heq := treePath_unique hT _ happ_path
    rw [← heq, Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)
  exact ⟨h1, ((tree_mem_support_iff_dist hT x y v).mp h1).symm⟩

lemma inBranch_adj_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v w x y : V}
    (hvw : T.Adj v w) (hxy : T.Adj x y) (hxv : x ≠ v) (hyv : y ≠ v) :
    inBranch hT v w x ↔ inBranch hT v w y := by
  constructor <;> intro h
  · by_contra hnot
    obtain ⟨_, hd⟩ := dist_across_branch hT h hnot
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy] at hd
    have h1 := hT.connected.pos_dist_of_ne hxv
    have h2 := hT.connected.pos_dist_of_ne hyv.symm
    omega
  · by_contra hnot
    obtain ⟨_, hd⟩ := dist_across_branch hT h hnot
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm] at hd
    have h1 := hT.connected.pos_dist_of_ne hyv
    have h2 := hT.connected.pos_dist_of_ne hxv.symm
    omega

lemma inBranch_trans {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v w u z x : V}
    (hu : inBranch hT v w u) (hz : inBranch hT v w z) (huz : T.Adj u z)
    (hgt : T.dist v u < T.dist v z) (hx : inBranch hT u z x) :
    inBranch hT v w x ∧ T.dist v x = T.dist v u + T.dist u x := by
  have hv_not : ¬ inBranch hT u z v := by
    rintro ⟨_, h⟩
    rw [T.dist_comm (u := u), T.dist_comm (u := z)] at h; omega
  obtain ⟨_, hdvx⟩ := dist_across_branch hT hx hv_not
  rw [T.dist_comm (u := x) (v := v), T.dist_comm (u := x) (v := u), T.dist_comm (u := u) (v := v)] at hdvx
  have hw_not : ¬ inBranch hT u z w := by
    by_cases hwu : w = u
    · subst hwu; exact not_inBranch_self hT w z
    · intro hw_in
      -- Since inBranch v w u, dist v u = 1 + dist w u, so dist w u < dist v u
      -- If inBranch u z w, then dist u w = 1 + dist z w, wait:
      -- dist z v = dist u v + 1 (by hgt and huz.diff_dist_adj)
      have hdv_z : T.dist v z = T.dist v u + 1 := by
        have hdiff := huz.diff_dist_adj (u := v)
        rcases hdiff with h | h | h <;> omega
      have hdw_z : T.dist w z = T.dist w u + 1 := by
        have := hu.2; have := hz.2; omega
      have := hw_in.2
      rw [T.dist_comm (u := u), T.dist_comm (u := z)] at this
      omega
  obtain ⟨_, hdwx⟩ := dist_across_branch hT hx hw_not
  rw [T.dist_comm (u := x) (v := w), T.dist_comm (u := x) (v := u), T.dist_comm (u := u) (v := w)] at hdwx
  have := hu.2
  exact ⟨⟨hu.1, by omega⟩, by omega⟩

/-! Bridges and legs characterization -/

def branchEdges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v w : V) : Set (Sym2 V) :=
  {e ∈ T.edgeSet | ∀ u ∈ e, u = v ∨ inBranch hT v w u}

lemma edge_mem_unique_branch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    {e : Sym2 V} (he : e ∈ T.edgeSet) :
    ∃! w : V, T.Adj v w ∧ e ∈ branchEdges hT v w := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    by_cases hxv : x = v
    · subst hxv
      refine ⟨y, ⟨he, he, fun u hu => by
        rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (inBranch_self hT he)⟩, ?_⟩
      rintro w ⟨hvw, _, hmem⟩
      rcases hmem y (by simp) with h | h
      · exact False.elim (T.ne_of_adj he h.symm)
      · obtain ⟨u, _, hu⟩ := existsUnique_inBranch hT (T.ne_of_adj he).symm
        exact (hu w h).trans (hu y (inBranch_self hT he)).symm
    · obtain ⟨w, hw, huniq⟩ := existsUnique_inBranch hT hxv
      refine ⟨w, ⟨hw.1, he, fun u hu => by
        rw [Sym2.mem_iff] at hu; rcases hu with rfl | hu
        · exact Or.inr hw
        · subst u
          by_cases hyv : y = v
          · exact Or.inl hyv
          · exact Or.inr ((inBranch_adj_iff hT hw.1 he hxv hyv).mp hw)⟩, ?_⟩
      rintro w' ⟨_, _, hmem⟩
      rcases hmem x (by simp) with h | h
      · exact False.elim (hxv h)
      · exact huniq w' h

lemma edgeRelAt_iff_same_branch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    (e f : Sym2 V) :
    edgeRelAt T v e f ↔ ∃ w : V, T.Adj v w ∧ e ∈ branchEdges hT v w ∧ f ∈ branchEdges hT v w := by
  constructor
  · rintro ⟨he, hf, a, b, p, hp, hep, hfp, hno_int⟩
    obtain ⟨w, ⟨hvw, hew⟩, _⟩ := edge_mem_unique_branch hT v he
    refine ⟨w, hvw, hew, ?_⟩
    -- Every edge of p lies in branchEdges hT v w because p does not have v as an internal vertex!
    -- Specifically, every vertex of p.support except possibly a or b is != v, and consecutive vertices != v share the same branch!
    have hall_branch : ∀ {u₁ u₂ : V} (q : T.Walk u₁ u₂), q.IsPath →
        (v ∈ q.support → v = u₁ ∨ v = u₂) →
        ∀ e₁ ∈ q.edges, ∀ e₂ ∈ q.edges,
          e₁ ∈ branchEdges hT v w → e₂ ∈ branchEdges hT v w := by
      intro u₁ u₂ q hq hno e₁ he₁ e₂ he₂ he₁w
      -- All vertices in q.support other than v lie in the SAME branch!
      have hsame_v : ∀ x ∈ q.support, ∀ y ∈ q.support, x ≠ v → y ≠ v →
          ∀ w', inBranch hT v w' x ↔ inBranch hT v w' y := by
        -- Prove by induction on q!
        clear e₁ he₁ e₂ he₂ he₁w
        induction q with
        | nil => intro x hx y hy _ _ _; simp at hx hy; subst hx; subst hy; rfl
        | @cons a₁ a₂ b₁ hadj r ih =>
          have hr_path : r.IsPath := hq.of_cons
          have hnd := hq.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          have hr_no : v ∈ r.support → v = a₂ ∨ v = b₁ := by
            intro hvr
            rcases hno (List.mem_cons_of_mem _ hvr) with rfl | rfl
            · exact False.elim (hnd.1 hvr)
            · exact Or.inr rfl
          have ih' := ih hr_path hr_no
          intro x hx y hy hxv hyv w'
          rw [Walk.support_cons, List.mem_cons] at hx hy
          by_cases ha1v : a₁ = v
          · subst ha1v
            rcases hx with rfl | hx
            · exact False.elim (hxv rfl)
            · rcases hy with rfl | hy
              · exact False.elim (hyv rfl)
              · exact ih' x hx y hy hxv hyv w'
          · by_cases ha2v' : a₂ = v
            · subst a₂
              have hb1 : v = b₁ := by
                rcases hno (List.mem_cons_of_mem _ (Walk.start_mem_support r)) with h1 | h2
                · exact False.elim (ha1v h1.symm)
                · exact h2
              subst b₁
              have hrnil : r = Walk.nil := Walk.isPath_iff_eq_nil.mp hr_path
              rw [hrnil] at hx hy; simp only [Walk.support_nil, List.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · rfl
              · exact False.elim (hyv rfl)
              · exact False.elim (hxv rfl)
              · exact False.elim (hxv rfl)
            · have ha1a2 : inBranch hT v w' a₁ ↔ inBranch hT v w' a₂ := by
                by_cases hvw' : T.Adj v w'
                · exact inBranch_adj_iff hT hvw' hadj ha1v ha2v'
                · constructor <;> intro h <;> exact False.elim (hvw' h.1)
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · rfl
              · exact ha1a2.trans (ih' a₂ (Walk.start_mem_support r) y hy ha2v' hyv w')
              · exact (ih' x hx a₂ (Walk.start_mem_support r) hxv ha2v' w').trans ha1a2.symm
              · exact ih' x hx y hy hxv hyv w'
      -- Now e1 has an endpoint x1 != v (since T is loopless), which lies in branch w!
      have hx1_ex : ∃ x₁ ∈ e₁, x₁ ≠ v ∧ x₁ ∈ q.support := by
        induction e₁ using Sym2.ind with
        | _ u₁' u₂' =>
          have hadj : T.Adj u₁' u₂' := he₁w.1
          have hmem_s := Walk.fst_mem_support_of_mem_edges q he₁
          have hmem_s2 := Walk.snd_mem_support_of_mem_edges q he₁
          by_cases h1 : u₁' = v
          · exact ⟨u₂', by simp, fun h2 => T.ne_of_adj hadj (h1.trans h2.symm), hmem_s2⟩
          · exact ⟨u₁', by simp, h1, hmem_s⟩
      obtain ⟨x₁, hx1e, hx1v, hx1s⟩ := hx1_ex
      have hx1_in : inBranch hT v w x₁ := (he₁w.2 x₁ hx1e).resolve_left hx1v
      refine ⟨Walk.edges_subset_edgeSet q he₂, fun u hu => ?_⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · right
        have hus : u ∈ q.support := by
          induction e₂ using Sym2.ind with
          | _ c₁ c₂ =>
            rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl
            · exact Walk.fst_mem_support_of_mem_edges q he₂
            · exact Walk.snd_mem_support_of_mem_edges q he₂
        exact (hsame_v x₁ hx1s u hus hx1v huv w).mp hx1_in
    exact hall_branch p hp hno_int e hep f hfp hew
  · rintro ⟨w, hvw, hew, hfw⟩
    refine ⟨hew.1, hfw.1, ?_⟩
    -- Both e and f lie in branchEdges hT v w!
    -- For any edge e = s(x, y) in branchEdges hT v w, both x, y are in {v} ∪ branch(v, w),
    -- and any treePath between two vertices in {v} ∪ branch(v, w) NEVER has v as an internal vertex!
    have hno_int_branch : ∀ a b : V, (a = v ∨ inBranch hT v w a) → (b = v ∨ inBranch hT v w b) →
        v ∈ (treePath hT a b).support → v = a ∨ v = b := by
      intro a b ha hb hv_in
      by_cases hav : a = v; · exact Or.inl hav.symm
      by_cases hbv : b = v; · exact Or.inr hbv.symm
      exfalso
      have ha' := ha.resolve_left hav
      have hb' := hb.resolve_left hbv
      -- dist a b = dist a v + dist v b = (1 + dist a w) + (1 + dist w b) = 2 + dist a w + dist w b
      -- contradicts triangle inequality dist a b <= dist a w + dist w b!
      have hd := (tree_mem_support_iff_dist hT a b v).mp hv_in
      have htri := tree_dist_triangle hT a w b
      have hda := ha'.2
      have hdb := hb'.2
      rw [T.dist_comm (u := v) (v := a), T.dist_comm (u := w) (v := a)] at hda
      omega
    -- Now find a path between endpoints of e and f containing both e and f!
    induction e using Sym2.ind with
    | _ x₁ y₁ =>
      induction f using Sym2.ind with
      | _ x₂ y₂ =>
        have hx1 : x₁ = v ∨ inBranch hT v w x₁ := hew.2 x₁ (by simp)
        have hy1 : y₁ = v ∨ inBranch hT v w y₁ := hew.2 y₁ (by simp)
        have hx2 : x₂ = v ∨ inBranch hT v w x₂ := hfw.2 x₂ (by simp)
        have hy2 : y₂ = v ∨ inBranch hT v w y₂ := hfw.2 y₂ (by simp)
        have he_adj : T.Adj x₁ y₁ := hew.1
        have hf_adj : T.Adj x₂ y₂ := hfw.1
        -- Orient e and f: among the 4 pairs (a, b) ∈ {x1,y1} × {x2,y2}, pick one maximizing T.dist a b!
        -- Wait: simpler! In a tree, orient (x1, y1) so T.dist x1 x2 <= T.dist y1 x2, etc., or just check the 4 pairs directly!
        have hmem_e_of_dist : ∀ (a b u₁ u₂ : V), T.Adj u₁ u₂ →
            T.dist a u₁ + 1 + T.dist u₂ b = T.dist a b → s(u₁, u₂) ∈ (treePath hT a b).edges := by
          intro a b u₁ u₂ hadj hd
          let q := ((treePath hT a u₁).append (Walk.cons hadj Walk.nil)).append (treePath hT u₂ b)
          have hqlen : q.length = T.dist a b := by
            simp [q, Walk.length_append, treePath_length_eq_dist]; omega
          have hq_path : q.IsPath := by
            classical
            by_contra hnot
            have hsub := Walk.support_toPath_subset_support q
            have hlen_eq : (q.toPath : T.Walk a b).length = q.length := by
              rw [treePath_unique hT _ q.toPath.2, treePath_length_eq_dist, hqlen]
            have hcard1 : (q.toPath : T.Walk a b).support.length = q.support.length := by
              simp [Walk.length_support, hlen_eq]
            have hcard_le : (q.toPath : T.Walk a b).support.length ≤ q.support.toFinset.card := by
              rw [← List.toFinset_card_of_nodup q.toPath.2.support_nodup]
              exact Finset.card_le_card (fun z hz => by simp only [List.mem_toFinset] at hz ⊢; exact hsub hz)
            have hcard_ge : q.support.toFinset.card ≤ q.support.length := List.toFinset_card_le _
            have hdedup_len : q.support.dedup.length = q.support.length := by
              rw [← List.card_toFinset]; omega
            exact hnot (Walk.IsPath.mk' ((List.dedup_sublist q.support).eq_of_length hdedup_len ▸ List.nodup_dedup q.support))
          rw [← treePath_unique hT q hq_path]
          simp [q, Walk.edges_append]
        -- Handle equal, shared-vertex, or disjoint edges cleanly!
        have hshared_path : ∀ (u a b : V), T.Adj u a → T.Adj u b →
            (u = v ∨ inBranch hT v w u) → (a = v ∨ inBranch hT v w a) → (b = v ∨ inBranch hT v w b) →
            ∃ (p₁ p₂ : V) (p : T.Walk p₁ p₂), p.IsPath ∧ s(u, a) ∈ p.edges ∧ s(u, b) ∈ p.edges ∧
              (v ∈ p.support → v = p₁ ∨ v = p₂) := by
          intro u a b ha hb hu_b ha_b hb_b
          by_cases hab : a = b
          · subst hab
            refine ⟨u, a, Walk.cons ha Walk.nil, (Walk.isPath_def _).mpr (by simp [T.ne_of_adj ha]), by simp, by simp, ?_⟩
            intro hv; simpa using hv
          · -- Since a != b and both s(u, a), s(u, b) are in branchEdges hT v w, u CANNOT equal v!
            have huv : u ≠ v := by
              intro huv'; subst u
              have ha_in : inBranch hT v w a := ha_b.resolve_left (T.ne_of_adj ha).symm
              have hb_in : inBranch hT v w b := hb_b.resolve_left (T.ne_of_adj hb).symm
              have ha_w : a = w := by
                obtain ⟨z, _, hz⟩ := existsUnique_inBranch hT (T.ne_of_adj ha).symm
                exact (hz a (inBranch_self hT ha)).trans (hz w ha_in).symm
              have hb_w : b = w := by
                obtain ⟨z, _, hz⟩ := existsUnique_inBranch hT (T.ne_of_adj hb).symm
                exact (hz b (inBranch_self hT hb)).trans (hz w hb_in).symm
              exact hab (ha_w.trans hb_w.symm)
            have hq : (Walk.cons ha.symm (Walk.cons hb Walk.nil)).IsPath := by
              rw [Walk.isPath_def]
              simp [T.ne_of_adj ha, (T.ne_of_adj ha).symm, T.ne_of_adj hb, (T.ne_of_adj hb).symm, hab, Ne.symm hab]
            refine ⟨a, b, Walk.cons ha.symm (Walk.cons hb Walk.nil), hq, by simp [Sym2.eq_swap], by simp, ?_⟩
            intro hv; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with h | h | h
            · exact Or.inl h
            · exact False.elim (huv h.symm)
            · exact Or.inr h
        have hdisj_path : ∀ (u₁ v₁ u₂ v₂ : V), T.Adj u₁ v₁ → T.Adj u₂ v₂ →
            (v₁ = v ∨ inBranch hT v w v₁) → (v₂ = v ∨ inBranch hT v w v₂) →
            ¬ inBranch hT u₁ v₁ u₂ → ¬ inBranch hT u₁ v₁ v₂ →
            ¬ inBranch hT u₂ v₂ u₁ → ¬ inBranch hT u₂ v₂ v₁ →
            ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ s(u₁, v₁) ∈ p.edges ∧ s(u₂, v₂) ∈ p.edges ∧
              (v ∈ p.support → v = a ∨ v = b) := by
          intro u₁ v₁ u₂ v₂ ha1 ha2 hv1_b hv2_b h1u2 h1v2 h2u1 h2v1
          obtain ⟨_, hd1⟩ := dist_across_branch hT (inBranch_self hT ha1) h1v2
          obtain ⟨_, hd2⟩ := dist_across_branch hT (inBranch_self hT ha2) h2u1
          obtain ⟨_, hd3⟩ := dist_across_branch hT (inBranch_self hT ha1) h1u2
          have hd1' : T.dist v₁ u₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha1.symm
          have hd2' : T.dist v₂ u₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha2.symm
          rw [T.dist_comm (u := v₂) (v := u₁), T.dist_comm (u := u₂) (v := u₁)] at hd2
          refine ⟨v₁, v₂, treePath hT v₁ v₂, treePath_isPath hT _ _, ?_, ?_, hno_int_branch v₁ v₂ hv1_b hv2_b⟩
          · rw [Sym2.eq_swap]; exact hmem_e_of_dist v₁ v₂ v₁ u₁ ha1.symm (by rw [T.dist_self]; omega)
          · exact hmem_e_of_dist v₁ v₂ u₂ v₂ ha2 (by rw [T.dist_self]; omega)
        by_cases h11 : x₁ = x₂
        · subst h11; exact hshared_path x₁ y₁ y₂ he_adj hf_adj hx1 hy1 hy2
        · by_cases h12 : x₁ = y₂
          · subst h12; rw [Sym2.eq_swap (a := x₂) (b := x₁)]
            exact hshared_path x₁ y₁ x₂ he_adj hf_adj.symm hx1 hy1 hx2
          · by_cases h21 : y₁ = x₂
            · subst h21; rw [Sym2.eq_swap (a := x₁) (b := y₁)]
              exact hshared_path y₁ x₁ y₂ he_adj.symm hf_adj hy1 hx1 hy2
            · by_cases h22 : y₁ = y₂
              · subst h22; rw [Sym2.eq_swap (a := x₁) (b := y₁), Sym2.eq_swap (a := x₂) (b := y₁)]
                exact hshared_path y₁ x₁ x₂ he_adj.symm hf_adj.symm hy1 hx1 hx2
              · have hbr1 : inBranch hT x₁ y₁ x₂ ↔ inBranch hT x₁ y₁ y₂ :=
                  inBranch_adj_iff hT he_adj hf_adj (Ne.symm h11) (Ne.symm h12)
                have hbr2 : inBranch hT x₂ y₂ x₁ ↔ inBranch hT x₂ y₂ y₁ :=
                  inBranch_adj_iff hT hf_adj he_adj h11 h21
                have hbr1_rev : ∀ z, z ≠ x₁ → z ≠ y₁ → (inBranch hT y₁ x₁ z ↔ ¬ inBranch hT x₁ y₁ z) := by
                  intro z _ _; constructor
                  · intro h h'; have d1 := h.2; have d2 := h'.2; omega
                  · intro hnot; exact ⟨he_adj.symm, not_inBranch_dist_eq hT he_adj hnot⟩
                have hbr2_rev : ∀ z, z ≠ x₂ → z ≠ y₂ → (inBranch hT y₂ x₂ z ↔ ¬ inBranch hT x₂ y₂ z) := by
                  intro z _ _; constructor
                  · intro h h'; have d1 := h.2; have d2 := h'.2; omega
                  · intro hnot; exact ⟨hf_adj.symm, not_inBranch_dist_eq hT hf_adj hnot⟩
                by_cases b1 : inBranch hT x₁ y₁ x₂ <;> by_cases b2 : inBranch hT x₂ y₂ x₁
                · rw [Sym2.eq_swap (a := x₁) (b := y₁), Sym2.eq_swap (a := x₂) (b := y₂)]
                  exact hdisj_path y₁ x₁ y₂ x₂ he_adj.symm hf_adj.symm hx1 hx2
                    ((hbr1_rev y₂ (Ne.symm h12) (Ne.symm h22)).not.mpr (not_not.mpr (hbr1.mp b1)))
                    ((hbr1_rev x₂ (Ne.symm h11) (Ne.symm h21)).not.mpr (not_not.mpr b1))
                    ((hbr2_rev y₁ h21 h22).not.mpr (not_not.mpr (hbr2.mp b2)))
                    ((hbr2_rev x₁ h11 h12).not.mpr (not_not.mpr b2))
                · rw [Sym2.eq_swap (a := x₁) (b := y₁)]
                  exact hdisj_path y₁ x₁ x₂ y₂ he_adj.symm hf_adj hx1 hy2
                    ((hbr1_rev x₂ (Ne.symm h11) (Ne.symm h21)).not.mpr (not_not.mpr b1))
                    ((hbr1_rev y₂ (Ne.symm h12) (Ne.symm h22)).not.mpr (not_not.mpr (hbr1.mp b1)))
                    (mt hbr2.mpr b2) b2
                · rw [Sym2.eq_swap (a := x₂) (b := y₂)]
                  exact hdisj_path x₁ y₁ y₂ x₂ he_adj hf_adj.symm hy1 hx2
                    (mt hbr1.mpr b1) b1
                    ((hbr2_rev x₁ h11 h12).not.mpr (not_not.mpr b2))
                    ((hbr2_rev y₁ h21 h22).not.mpr (not_not.mpr (hbr2.mp b2)))
                · exact hdisj_path x₁ y₁ x₂ y₂ he_adj hf_adj hy1 hy2
                    b1 (mt hbr1.mpr b1) b2 (mt hbr2.mpr b2)

/-- Remark 3 -/
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V),
    T.IsTree → (¬ ∃ n : ℕ, Nonempty (T ≃g pathGraph n)) →
    edgeMetricDim T = metricDim T ∧
    metricDim T = ∑ v ∈ Finset.univ.filter (fun v : V => 1 < numLegs T v), (numLegs T v - 1)

/-! Complete proof of Remark 3 -/

lemma pathGraph_degree_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  have hi := i.isLt
  have hsub : (pathGraph n).neighborFinset i ⊆
      ({⟨i.val - 1, by omega⟩, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset (Fin n)) := by
    intro j hj
    have hj' := j.isLt
    rw [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hj with h | h
    · right; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left; apply Fin.ext; dsimp only; omega
  calc (pathGraph n).degree i = ((pathGraph n).neighborFinset i).card := rfl
    _ ≤ ({⟨i.val - 1, by omega⟩, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset (Fin n)).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := by
      calc ({⟨i.val - 1, by omega⟩, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset (Fin n)).card
          ≤ ({⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp

lemma tree_walk_getVert_adj_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (p : T.Walk a b) (hp : p.IsPath) (i j : Fin (p.length + 1)) :
    T.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (p.length + 1)).Adj i j := by
  classical
  rw [pathGraph_adj]
  have hget_inj : ∀ x y : Fin (p.length + 1), p.getVert x.val = p.getVert y.val → x = y := by
    intro x y heq
    have hnd : p.support.Nodup := hp.support_nodup
    have hx : x.val < p.support.length := by rw [Walk.length_support]; exact x.isLt
    have hy : y.val < p.support.length := by rw [Walk.length_support]; exact y.isLt
    have h1 : p.support[x.val]'hx = p.getVert x.val := Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp x.isLt) |>.symm
    have h2 : p.support[y.val]'hy = p.getVert y.val := Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp y.isLt) |>.symm
    have hval := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm))
    exact Fin.ext hval
  have hadj_succ : ∀ k : ℕ, k < p.length → T.Adj (p.getVert k) (p.getVert (k + 1)) :=
    fun k hk => Walk.adj_getVert_succ p hk
  constructor
  · intro hadj
    -- In a tree, dist (p.getVert i) (p.getVert j) = |i - j|!
    have hdist_sub : ∀ (x y : ℕ), x ≤ y → y ≤ p.length →
        T.dist (p.getVert x) (p.getVert y) = y - x := by
      intro x y hxy hyp
      -- Split p into take and drop using dist from a!
      have hdist_a : ∀ z : ℕ, z ≤ p.length → T.dist a (p.getVert z) = z := by
        intro z hz
        have hmem : p.getVert z ∈ p.support := Walk.getVert_mem_support p z
        have hp_eq : p = treePath hT a b := treePath_unique hT p hp
        have htake : (p.takeUntil (p.getVert z) hmem).length = z := by
          -- Induction or use indexOf! Easier: p.support[z] = p.getVert z and support is nodup
          have h1 : (p.takeUntil (p.getVert z) hmem).support.length = z + 1 := by
            have hprefix : (p.takeUntil (p.getVert z) hmem).support <+: p.support := by
              have hspec := Walk.take_spec p hmem
              have hsup := congrArg Walk.support hspec
              rw [Walk.support_append] at hsup
              rw [← hsup]; exact List.prefix_append _ _
            -- Every element before index z is != p.getVert z; takeUntil ends at p.getVert z!
            have hend : (p.takeUntil (p.getVert z) hmem).support.getLast (Walk.support_ne_nil _) = p.getVert z :=
              Walk.getLast_support _
            have hlen_le : (p.takeUntil (p.getVert z) hmem).support.length ≤ p.support.length := hprefix.length_le
            have hlen_pos : 0 < (p.takeUntil (p.getVert z) hmem).support.length := by
              rw [Walk.length_support]; omega
            set m := (p.takeUntil (p.getVert z) hmem).support.length - 1
            have hm_lt : m < (p.takeUntil (p.getVert z) hmem).support.length := by omega
            have hm_lt_p : m < p.support.length := by omega
            have hz_lt_p : z < p.support.length := by rw [Walk.length_support]; omega
            have hlast_eq : (p.takeUntil (p.getVert z) hmem).support[m]'hm_lt = p.getVert z := by
              simpa [m, List.getLast_eq_getElem] using hend
            have hpref_eq : (p.takeUntil (p.getVert z) hmem).support[m]'hm_lt = p.support[m]'hm_lt_p :=
              hprefix.getElem hm_lt
            have hgz : p.support[z]'hz_lt_p = p.getVert z :=
              (Walk.getVert_eq_support_getElem p hz).symm
            have hmz : m = z := (List.Nodup.getElem_inj_iff hp.support_nodup).mp (hpref_eq.symm.trans (hlast_eq.trans hgz.symm))
            omega
          rw [Walk.length_support] at h1; omega
        have htake_eq : p.takeUntil (p.getVert z) hmem = treePath hT a (p.getVert z) :=
          treePath_unique hT _ (hp.takeUntil hmem)
        rw [← treePath_length_eq_dist hT, ← htake_eq, htake]
      have hmem_y : p.getVert y ∈ p.support := Walk.getVert_mem_support p y
      have hmem_x : p.getVert x ∈ (p.takeUntil (p.getVert y) hmem_y).support := by
        have hprefix : (p.takeUntil (p.getVert y) hmem_y).support <+: p.support := by
          have hsup := congrArg Walk.support (Walk.take_spec p hmem_y)
          rw [Walk.support_append] at hsup; rw [← hsup]; exact List.prefix_append _ _
        have hlen_y : (p.takeUntil (p.getVert y) hmem_y).length = y := by
          have h1 : p.takeUntil (p.getVert y) hmem_y = treePath hT a (p.getVert y) :=
            treePath_unique hT _ (hp.takeUntil hmem_y)
          rw [h1, treePath_length_eq_dist, hdist_a y hyp]
        have hx_lt : x < (p.takeUntil (p.getVert y) hmem_y).support.length := by
          rw [Walk.length_support, hlen_y]; omega
        have hgx : p.support[x]'(by rw [Walk.length_support]; omega) = p.getVert x :=
          (Walk.getVert_eq_support_getElem p (by omega)).symm
        rw [← hgx, ← hprefix.getElem hx_lt]
        exact List.getElem_mem hx_lt
      have htake_eq : p.takeUntil (p.getVert y) hmem_y = treePath hT a (p.getVert y) :=
        treePath_unique hT _ (hp.takeUntil hmem_y)
      rw [htake_eq, tree_mem_support_iff_dist hT] at hmem_x
      rw [hdist_a x (by omega), hdist_a y hyp] at hmem_x
      omega
    have hd1 : T.dist (p.getVert i.val) (p.getVert j.val) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    by_cases hle : i.val ≤ j.val
    · have := hdist_sub i.val j.val hle (Nat.lt_succ_iff.mp j.isLt); omega
    · have := hdist_sub j.val i.val (by omega) (Nat.lt_succ_iff.mp i.isLt)
      rw [T.dist_comm] at hd1; omega
  · rintro (h | h)
    · have := hadj_succ i.val (by omega)
      rwa [h] at this
    · have := hadj_succ j.val (by omega)
      rw [h] at this; exact this.symm

lemma isPath_bridge_iff_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hvw : T.Adj v w) :
    (∃ k : ℕ, Nonempty (edgeInducedGraph (branchEdges hT v w) ≃g pathGraph k)) ↔
    ∀ x : V, inBranch hT v w x → T.degree x ≤ 2 := by
  classical
  let C := branchEdges hT v w
  have hmem_vert_iff : ∀ x : V, (∃ e ∈ C, x ∈ e) ↔ x = v ∨ inBranch hT v w x := by
    intro x; constructor
    · rintro ⟨e, heC, hxe⟩; exact heC.2 x hxe
    · rintro (hx | hx)
      · subst x
        exact ⟨s(v, w), ⟨hvw, fun u hu => by
          rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (inBranch_self hT hvw)⟩, by simp⟩
      · have hxv : x ≠ v := fun h => not_inBranch_self hT v w (h ▸ hx)
        generalize hp : treePath hT x v = px
        cases px with
        | nil => exact False.elim (hxv rfl)
        | @cons _ y _ hxy q =>
          refine ⟨s(x, y), ⟨hxy, fun u hu => ?_⟩, by simp⟩
          rw [Sym2.mem_iff] at hu; rcases hu with rfl | hu
          · exact Or.inr hx
          · subst u
            by_cases hyv : y = v
            · exact Or.inl hyv
            · exact Or.inr ((inBranch_adj_iff hT hvw hxy hxv hyv).mp hx)
  constructor
  · rintro ⟨k, ⟨iso⟩⟩ x hx
    have hx_v : ∃ e ∈ C, x ∈ e := (hmem_vert_iff x).mpr (Or.inr hx)
    have hxv : x ≠ v := fun h => not_inBranch_self hT v w (h ▸ hx)
    let x' : {z : V // ∃ e ∈ C, z ∈ e} := ⟨x, hx_v⟩
    -- Inject T.neighborFinset x into (pathGraph k).neighborFinset (iso x')
    have hnbr_in : ∀ y ∈ T.neighborFinset x, ∃ e ∈ C, y ∈ e := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rw [hmem_vert_iff]
      by_cases hyv : y = v
      · exact Or.inl hyv
      · exact Or.inr ((inBranch_adj_iff hT hvw hy hxv hyv).mp hx)
    let f : {y : V // y ∈ T.neighborFinset x} → {i : Fin k // i ∈ (pathGraph k).neighborFinset (iso x')} :=
      fun y => ⟨iso ⟨y.1, hnbr_in y.1 y.2⟩, by
        rw [SimpleGraph.mem_neighborFinset, iso.map_rel_iff]
        have hy : T.Adj x y.1 := (SimpleGraph.mem_neighborFinset T x y.1).mp y.2
        refine ⟨⟨hy, fun u hu => ?_⟩, T.ne_of_adj hy⟩
        rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl
        · exact Or.inr hx
        · exact (hmem_vert_iff y.1).mp (hnbr_in y.1 y.2)⟩
    have hf_inj : Function.Injective f := fun y₁ y₂ h => by
      have h1 : iso ⟨y₁.1, hnbr_in y₁.1 y₁.2⟩ = iso ⟨y₂.1, hnbr_in y₂.1 y₂.2⟩ := congrArg Subtype.val h
      have h2 : (⟨y₁.1, hnbr_in y₁.1 y₁.2⟩ : {z : V // ∃ e ∈ C, z ∈ e}) = ⟨y₂.1, hnbr_in y₂.1 y₂.2⟩ := iso.injective h1
      exact Subtype.ext (Subtype.mk.inj h2)
    have hle := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe] at hle
    exact hle.trans (pathGraph_degree_le_two k (iso x'))
  · intro hdeg
    -- Pick u0 in branch(v, w) maximizing T.dist v u0
    let B : Finset V := Finset.univ.filter (fun x => inBranch hT v w x)
    have hBne : B.Nonempty := ⟨w, by simp [B, inBranch_self hT hvw]⟩
    obtain ⟨u₀, hu₀B, hu₀_max⟩ := Finset.exists_max_image B (fun x => T.dist v x) hBne
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀B hu₀_max
    let p := treePath hT v u₀
    have hp : p.IsPath := treePath_isPath hT v u₀
    -- Every vertex of p.support is in {v} ∪ branch(v, w)
    have hp_sub : ∀ z ∈ p.support, z = v ∨ inBranch hT v w z := by
      intro z hz
      by_cases hzv : z = v; · exact Or.inl hzv
      right
      -- Since p starts with v - w, w is on p; dist v z = 1 + dist w z!
      have hd := (tree_mem_support_iff_dist hT v u₀ z).mp hz
      have hdu0 := hu₀B.2
      obtain ⟨w', hw', huniq⟩ := existsUnique_inBranch hT hzv
      have hw'_u0 : inBranch hT v w' u₀ := by
        rw [inBranch_iff_mem_support hT hw'.1]
        have hdz := hw'.2
        have htri := tree_dist_triangle hT v w' u₀
        have htri2 := tree_dist_triangle hT w' z u₀
        have h1' : T.dist v w' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw'.1
        rw [tree_mem_support_iff_dist hT v u₀ w']; omega
      have hu0v : u₀ ≠ v := fun h => not_inBranch_self hT v w (h ▸ hu₀B)
      obtain ⟨w0, _, hw0⟩ := existsUnique_inBranch hT hu0v
      have hww' : w' = w := (hw0 w' hw'_u0).trans (hw0 w hu₀B).symm
      exact hww' ▸ hw'
    -- Every vertex in {v} ∪ branch(v, w) lies in p.support!
    have hsup_all : ∀ x : V, (x = v ∨ inBranch hT v w x) → x ∈ p.support := by
      intro x hx
      rcases hx with rfl | hx
      · exact Walk.start_mem_support p
      · by_contra hx_not
        let q := treePath hT v x
        have hq : q.IsPath := treePath_isPath hT v x
        let I : Finset V := Finset.univ.filter (fun z => z ∈ p.support ∧ z ∈ q.support)
        have hw_mem : w ∈ I := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(inBranch_iff_mem_support hT hvw u₀).mp hu₀B, (inBranch_iff_mem_support hT hvw x).mp hx⟩
        obtain ⟨z, hzI, hz_max⟩ := Finset.exists_max_image I (fun y => T.dist v y) ⟨w, hw_mem⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hzI hz_max
        have hzv : z ≠ v := by
          intro hzv'; subst z
          have h1 := hz_max w ⟨(inBranch_iff_mem_support hT hvw u₀).mp hu₀B, (inBranch_iff_mem_support hT hvw x).mp hx⟩
          rw [T.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hvw] at h1; omega
        have hz_br : inBranch hT v w z := (hp_sub z hzI.1).resolve_left hzv
        have hzu0 : z ≠ u₀ := by
          intro hzu0'; subst z
          have hdx := (tree_mem_support_iff_dist hT v x u₀).mp hzI.2
          have hzx : u₀ ≠ x := fun h => hx_not (h ▸ hzI.1)
          have hpos := hT.connected.pos_dist_of_ne hzx
          have hle := hu₀_max x hx
          omega
        have hzx : z ≠ x := fun h => hx_not (h ▸ hzI.1)
        -- Find 3 distinct neighbors of z: prev on treePath z v, next on p.dropUntil z, next on q.dropUntil z!
        have hex_prev : ∃ z₁ : V, T.Adj z z₁ ∧ T.dist v z₁ + 1 = T.dist v z := by
          generalize hzv_p : treePath hT z v = pzv
          cases pzv with
          | nil => exact False.elim (hzv rfl)
          | @cons _ z₁ _ hzz1 r =>
            refine ⟨z₁, hzz1, ?_⟩
            have hlen := congrArg Walk.length hzv_p
            rw [Walk.length_cons, treePath_length_eq_dist, T.dist_comm (u := z) (v := v)] at hlen
            have hr_eq : r = treePath hT z₁ v := treePath_unique hT r (by
              have hpath := treePath_isPath hT z v; rw [hzv_p] at hpath; exact hpath.of_cons)
            rw [hr_eq, treePath_length_eq_dist, T.dist_comm (u := z₁) (v := v)] at hlen; omega
        have hex_next_p : ∃ z₂ : V, T.Adj z z₂ ∧ z₂ ∈ p.support ∧ T.dist v z₂ = T.dist v z + 1 := by
          cases hdp : p.dropUntil z hzI.1 with
          | nil => exact False.elim (hzu0 rfl)
          | @cons _ z₂ _ hzz2 r =>
            refine ⟨z₂, hzz2, ?_, ?_⟩
            · have hsub := Walk.support_subset_support_append_right (p.takeUntil z hzI.1) (p.dropUntil z hzI.1)
              rw [Walk.take_spec] at hsub
              exact hsub (by rw [hdp]; simp)
            · have hspec := Walk.take_spec p hzI.1
              have h1 := congrArg Walk.length hspec
              rw [Walk.length_append, hdp, Walk.length_cons] at h1
              have hp_t : p.takeUntil z hzI.1 = treePath hT v z := treePath_unique hT _ (hp.takeUntil hzI.1)
              have hr_p : r = treePath hT z₂ u₀ := treePath_unique hT r (by
                have hpath := hp.dropUntil hzI.1; rw [hdp] at hpath; exact hpath.of_cons)
              rw [hp_t, hr_p, treePath_length_eq_dist, treePath_length_eq_dist, treePath_length_eq_dist] at h1
              have hmem2 : z₂ ∈ p.support := by
                have hsub := Walk.support_subset_support_append_right (p.takeUntil z hzI.1) (p.dropUntil z hzI.1)
                rw [Walk.take_spec] at hsub; exact hsub (by rw [hdp]; simp)
              have h2 := (tree_mem_support_iff_dist hT v u₀ z₂).mp hmem2
              omega
        have hex_next_q : ∃ z₃ : V, T.Adj z z₃ ∧ z₃ ∈ q.support ∧ T.dist v z₃ = T.dist v z + 1 := by
          cases hdq : q.dropUntil z hzI.2 with
          | nil => exact False.elim (hzx rfl)
          | @cons _ z₃ _ hzz3 r =>
            refine ⟨z₃, hzz3, ?_, ?_⟩
            · have hsub := Walk.support_subset_support_append_right (q.takeUntil z hzI.2) (q.dropUntil z hzI.2)
              rw [Walk.take_spec] at hsub
              exact hsub (by rw [hdq]; simp)
            · have hspec := Walk.take_spec q hzI.2
              have h1 := congrArg Walk.length hspec
              rw [Walk.length_append, hdq, Walk.length_cons] at h1
              have hq_t : q.takeUntil z hzI.2 = treePath hT v z := treePath_unique hT _ (hq.takeUntil hzI.2)
              have hr_q : r = treePath hT z₃ x := treePath_unique hT r (by
                have hpath := hq.dropUntil hzI.2; rw [hdq] at hpath; exact hpath.of_cons)
              rw [hq_t, hr_q, treePath_length_eq_dist, treePath_length_eq_dist, treePath_length_eq_dist] at h1
              have hmem3 : z₃ ∈ q.support := by
                have hsub := Walk.support_subset_support_append_right (q.takeUntil z hzI.2) (q.dropUntil z hzI.2)
                rw [Walk.take_spec] at hsub; exact hsub (by rw [hdq]; simp)
              have h2 := (tree_mem_support_iff_dist hT v x z₃).mp hmem3
              omega
        obtain ⟨z₁, hz1, hd1⟩ := hex_prev
        obtain ⟨z₂, hz2, hp2, hd2⟩ := hex_next_p
        obtain ⟨z₃, hz3, hq3, hd3⟩ := hex_next_q
        have h12 : z₁ ≠ z₂ := fun h => by rw [h] at hd1; omega
        have h13 : z₁ ≠ z₃ := fun h => by rw [h] at hd1; omega
        have h23 : z₂ ≠ z₃ := fun h => by
          subst h
          have hle := hz_max z₂ (by simp [I, hp2, hq3])
          omega
        have hsub3 : ({z₁, z₂, z₃} : Finset V) ⊆ T.neighborFinset z := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [SimpleGraph.mem_neighborFinset]
          rcases hy with rfl | rfl | rfl <;> assumption
        have hcard3 : ({z₁, z₂, z₃} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
        have hdeg3 : 3 ≤ T.degree z := by
          calc 3 = ({z₁, z₂, z₃} : Finset V).card := hcard3.symm
            _ ≤ (T.neighborFinset z).card := Finset.card_le_card hsub3
        have hdeg2 := hdeg z hz_br
        omega
    -- Build explicit isomorphism pathGraph (p.length + 1) ≃g edgeInducedGraph C
    let f : Fin (p.length + 1) → {x : V // ∃ e ∈ C, x ∈ e} :=
      fun i => ⟨p.getVert i.val, (hmem_vert_iff _).mpr (hp_sub _ (Walk.getVert_mem_support p i.val))⟩
    have hf_inj : Function.Injective f := fun i j heq => by
      have hval : p.getVert i.val = p.getVert j.val := congrArg Subtype.val heq
      have hi : i.val < p.support.length := by rw [Walk.length_support]; exact i.isLt
      have hj : j.val < p.support.length := by rw [Walk.length_support]; exact j.isLt
      have h1 := (Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp i.isLt)).symm
      have h2 := (Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp j.isLt)).symm
      exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp (h1.trans (hval.trans h2.symm)))
    have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
      have hmem : x ∈ p.support := hsup_all x ((hmem_vert_iff x).mp hx)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have hkp : k ≤ p.length := by rw [Walk.length_support] at hk; omega
      refine ⟨⟨k, by omega⟩, Subtype.ext ?_⟩
      change p.getVert k = x
      rw [Walk.getVert_eq_support_getElem p hkp]
      exact hget
    let eqv : Fin (p.length + 1) ≃ {x : V // ∃ e ∈ C, x ∈ e} := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    let iso : pathGraph (p.length + 1) ≃g edgeInducedGraph C := {
      toEquiv := eqv
      map_rel_iff' := by
        intro i j
        have hadj_iff := tree_walk_getVert_adj_iff hT p hp i j
        change (s(p.getVert i.val, p.getVert j.val) ∈ C ∧ p.getVert i.val ≠ p.getVert j.val) ↔ (pathGraph (p.length + 1)).Adj i j
        constructor
        · rintro ⟨⟨hadj, _⟩, _⟩
          exact hadj_iff.mp hadj
        · intro h
          have hadj := hadj_iff.mpr h
          refine ⟨⟨hadj, fun u hu => ?_⟩, T.ne_of_adj hadj⟩
          rw [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact hp_sub _ (Walk.getVert_mem_support p i.val)
          · exact hp_sub _ (Walk.getVert_mem_support p j.val)
    }
    exact ⟨p.length + 1, ⟨iso.symm⟩⟩

lemma numLegs_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (v : V)
    [DecidablePred (fun w : V => T.Adj v w ∧ ∀ x : V, inBranch hT v w x → T.degree x ≤ 2)] :
    numLegs T v = (Finset.univ.filter (fun w : V => T.Adj v w ∧ ∀ x : V, inBranch hT v w x → T.degree x ≤ 2)).card := by
  classical
  let legSet : Set (Set (Sym2 V)) :=
    {C ∈ bridgeClasses T v | ∃ k : ℕ, Nonempty (edgeInducedGraph C ≃g pathGraph k)}
  let legW : Finset V := Finset.univ.filter (fun w : V => T.Adj v w ∧ ∀ x : V, inBranch hT v w x → T.degree x ≤ 2)
  have hbij : legSet = (fun w => branchEdges hT v w) '' (legW : Set V) := by
    ext C; constructor
    · rintro ⟨⟨e, he, rfl⟩, hpath⟩
      obtain ⟨w, ⟨hvw, hew⟩, _⟩ := edge_mem_unique_branch hT v he
      have hCeq : {f | edgeRelAt T v e f} = branchEdges hT v w := by
        ext f; rw [Set.mem_setOf_eq, edgeRelAt_iff_same_branch hT v e f]
        constructor
        · rintro ⟨w', hw', hew', hfw'⟩
          obtain ⟨u, _, hu⟩ := edge_mem_unique_branch hT v he
          have hww' : w' = w := (hu w' ⟨hw', hew'⟩).trans (hu w ⟨hvw, hew⟩).symm
          exact hww' ▸ hfw'
        · intro hfw; exact ⟨w, hvw, hew, hfw⟩
      rw [hCeq] at hpath
      refine ⟨w, ?_, hCeq.symm⟩
      simp only [legW, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvw, (isPath_bridge_iff_deg_le_two hT hvw).mp hpath⟩
    · rintro ⟨w, hw, rfl⟩
      simp only [legW, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨⟨s(v, w), hw.1, ?_⟩, (isPath_bridge_iff_deg_le_two hT hw.1).mpr hw.2⟩
      ext f
      change f ∈ branchEdges hT v w ↔ edgeRelAt T v s(v, w) f
      rw [edgeRelAt_iff_same_branch hT v s(v, w) f]
      have hvw_mem : s(v, w) ∈ branchEdges hT v w :=
        ⟨hw.1, fun u hu => by rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (inBranch_self hT hw.1)⟩
      constructor
      · intro hfw; exact ⟨w, hw.1, hvw_mem, hfw⟩
      · rintro ⟨w', hw', hew', hfw'⟩
        obtain ⟨u, _, hu⟩ := edge_mem_unique_branch hT v (show s(v, w) ∈ T.edgeSet from hw.1)
        have hww' : w' = w := (hu w' ⟨hw', hew'⟩).trans (hu w ⟨hw.1, hvw_mem⟩).symm
        exact hww' ▸ hfw'
  have hinj : Set.InjOn (fun w => branchEdges hT v w) (legW : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp only at heq
    simp only [legW, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    have hmem1 : s(v, w₁) ∈ branchEdges hT v w₁ :=
      ⟨hw₁.1, fun u hu => by rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (inBranch_self hT hw₁.1)⟩
    rw [heq] at hmem1
    obtain ⟨u, _, hu⟩ := edge_mem_unique_branch hT v (show s(v, w₁) ∈ T.edgeSet from hw₁.1)
    exact (hu w₁ ⟨hw₁.1, ⟨hw₁.1, fun u hu => by rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (inBranch_self hT hw₁.1)⟩⟩).trans
      (hu w₂ ⟨hw₂.1, hmem1⟩).symm
  change Set.ncard legSet = legW.card
  rw [hbij, ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

lemma tree_isPath_of_forall_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : ∀ v : V, T.degree v ≤ 2) :
    ∃ n : ℕ, Nonempty (T ≃g pathGraph n) := by
  classical
  by_cases hcard : Fintype.card V ≤ 1
  · haveI : Nonempty V := hT.connected.nonempty
    have hcard1 : Fintype.card V = 1 := le_antisymm hcard Fintype.card_pos
    let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcard1
    let iso1 : T ≃g pathGraph 1 := {
      toEquiv := e
      map_rel_iff' := by
        intro u v
        have huv : u = v := Fintype.card_le_one_iff.mp hcard u v
        subst huv; simp [pathGraph_adj]
    }
    exact ⟨1, ⟨iso1⟩⟩
  · haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hr
    have hrw : T.Adj r w := (SimpleGraph.mem_neighborFinset T r w).mp (by rw [hw]; simp)
    have hall : ∀ x : V, x ≠ r → inBranch hT r w x := by
      intro x hxr
      obtain ⟨w', hw', _⟩ := existsUnique_inBranch hT hxr
      have hw'm : w' ∈ T.neighborFinset r := (SimpleGraph.mem_neighborFinset T r w').mpr hw'.1
      rw [hw, Finset.mem_singleton] at hw'm
      exact hw'm ▸ hw'
    obtain ⟨k, ⟨iso⟩⟩ := (isPath_bridge_iff_deg_le_two hT hrw).mpr (fun x _ => hdeg x)
    have hfull : ∀ x : V, ∃ e ∈ branchEdges hT r w, x ∈ e := by
      intro x
      by_cases hxr : x = r
      · subst x
        exact ⟨s(r, w), ⟨hrw, fun u hu => by rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (inBranch_self hT hrw)⟩, by simp⟩
      · have hx := hall x hxr
        generalize hp : treePath hT x r = px
        cases px with
        | nil => exact False.elim (hxr rfl)
        | @cons _ y _ hxy _ =>
          refine ⟨s(x, y), ⟨hxy, fun u hu => ?_⟩, by simp⟩
          rw [Sym2.mem_iff] at hu; rcases hu with rfl | hu
          · exact Or.inr hx
          · subst u
            by_cases hyr : y = r; exact Or.inl hyr; exact Or.inr (hall y hyr)
    let iso0 : T ≃g edgeInducedGraph (branchEdges hT r w) := {
      toEquiv := ⟨fun x => ⟨x, hfull x⟩, Subtype.val, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
      map_rel_iff' := by
        intro u v
        change (s(u, v) ∈ branchEdges hT r w ∧ u ≠ v) ↔ T.Adj u v
        constructor
        · rintro ⟨⟨h, _⟩, _⟩; exact h
        · intro h; refine ⟨⟨h, fun z hz => ?_⟩, T.ne_of_adj h⟩
          by_cases hzr : z = r; exact Or.inl hzr; exact Or.inr (hall z hzr)
    }
    exact ⟨k, ⟨iso0.trans iso⟩⟩

theorem prove_claim_3 : claim_3 := by
  classical
  intro V _ _ T hT hnotpath
  have hconn : T.Connected := hT.connected
  let isLeg (v w : V) : Prop := T.Adj v w ∧ ∀ x : V, inBranch hT v w x → T.degree x ≤ 2
  let legNbrs (v : V) : Finset V := Finset.univ.filter (fun w : V => isLeg v w)
  have hnumLegs : ∀ v : V, numLegs T v = (legNbrs v).card := fun v => numLegs_eq_card_filter hT v
  -- Every vertex with > 1 legs has degree >= 3 (otherwise T is a path!)
  have hdeg_ge3 : ∀ v : V, 1 < numLegs T v → 3 ≤ T.degree v := by
    intro v hv
    rw [hnumLegs] at hv
    have hsub : legNbrs v ⊆ T.neighborFinset v := by
      intro w hw; simp only [legNbrs, isLeg, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact (SimpleGraph.mem_neighborFinset T v w).mpr hw.1
    have hdeg2 : 2 ≤ T.degree v := by
      have := Finset.card_le_card hsub; change (legNbrs v).card ≤ T.degree v at this; omega
    by_contra hlt; push Not at hlt
    have hdeg_eq2 : T.degree v = 2 := by omega
    have hcard_eq : (legNbrs v).card = (T.neighborFinset v).card := by
      have := Finset.card_le_card hsub; change (legNbrs v).card ≤ T.degree v at this
      change (legNbrs v).card = T.degree v; omega
    have heq_set : legNbrs v = T.neighborFinset v := Finset.eq_of_subset_of_card_le hsub (by omega)
    apply hnotpath
    apply tree_isPath_of_forall_deg_le_two hT
    intro x
    by_cases hxv : x = v
    · subst hxv; omega
    · obtain ⟨w, hw, _⟩ := existsUnique_inBranch hT hxv
      have hw_leg : w ∈ legNbrs v := by rw [heq_set, SimpleGraph.mem_neighborFinset]; exact hw.1
      simp only [legNbrs, isLeg, Finset.mem_filter, Finset.mem_univ, true_and] at hw_leg
      exact hw_leg.2 x hw
  -- Legs of distinct branching vertices (or distinct legs of same vertex) have pairwise disjoint branches!
  have hdisj_legs : ∀ (v₁ v₂ w₁ w₂ : V),
      1 < numLegs T v₁ → 1 < numLegs T v₂ → w₁ ∈ legNbrs v₁ → w₂ ∈ legNbrs v₂ →
      (v₁, w₁) ≠ (v₂, w₂) → ∀ x : V, ¬ (inBranch hT v₁ w₁ x ∧ inBranch hT v₂ w₂ x) := by
    intro v₁ v₂ w₁ w₂ hv1 hv2 hw1 hw2 hne x ⟨hx1, hx2⟩
    simp only [legNbrs, isLeg, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    by_cases hv : v₁ = v₂
    · subst hv
      have hxv : x ≠ v₁ := fun h => not_inBranch_self hT v₁ w₁ (h ▸ hx1)
      obtain ⟨w0, _, hw0⟩ := existsUnique_inBranch hT hxv
      have hww : w₁ = w₂ := (hw0 w₁ hx1).trans (hw0 w₂ hx2).symm
      exact hne (Prod.ext rfl hww)
    · have hv2_not : ¬ inBranch hT v₁ w₁ v₂ := fun h => by
        have := hw1.2 v₂ h; have := hdeg_ge3 v₂ hv2; omega
      have hv1_not : ¬ inBranch hT v₂ w₂ v₁ := fun h => by
        have := hw2.2 v₁ h; have := hdeg_ge3 v₁ hv1; omega
      obtain ⟨_, hd1⟩ := dist_across_branch hT hx1 hv2_not
      obtain ⟨_, hd2⟩ := dist_across_branch hT hx2 hv1_not
      have hpos := hconn.pos_dist_of_ne hv
      rw [T.dist_comm (u := v₁) (v := v₂)] at hd1 hpos
      omega
  let Bverts : Finset V := Finset.univ.filter (fun v : V => 1 < numLegs T v)
  let target : ℕ := ∑ v ∈ Bverts, (numLegs T v - 1)
  -- LOWER BOUND for any vertex set S hitting at least l_v - 1 legs of every v in Bverts
  have hlower_common : ∀ (S : Finset V),
      (∀ v ∈ Bverts, (Finset.univ.filter (fun w : V => w ∈ legNbrs v ∧ ∀ s ∈ S, ¬ inBranch hT v w s)).card ≤ 1) →
      target ≤ S.card := by
    intro S hmiss
    let hitLegs (v : V) : Finset V := (legNbrs v).filter (fun w => ∃ s ∈ S, inBranch hT v w s)
    have hhit_ge : ∀ v ∈ Bverts, numLegs T v - 1 ≤ (hitLegs v).card := by
      intro v hv
      have hsum := Finset.card_filter_add_card_filter_not (s := legNbrs v) (p := fun w => ∃ s ∈ S, inBranch hT v w s)
      have hnot_eq : (legNbrs v).filter (fun w => ¬ ∃ s ∈ S, inBranch hT v w s) =
          Finset.univ.filter (fun w : V => w ∈ legNbrs v ∧ ∀ s ∈ S, ¬ inBranch hT v w s) := by
        ext w; simp [not_exists]
      rw [hnot_eq, ← hnumLegs] at hsum
      have := hmiss v hv
      dsimp only [hitLegs]; omega
    let pairs : Finset (V × V) := Bverts.sigma hitLegs |>.map
      ⟨fun p => (p.1, p.2), fun p₁ p₂ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)⟩
    have hpairs_card : pairs.card = ∑ v ∈ Bverts, (hitLegs v).card := by
      rw [Finset.card_map, Finset.card_sigma]
    have hex_s : ∀ p ∈ pairs, ∃ s ∈ S, inBranch hT p.1 p.2 s := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨⟨v, w⟩, hvw, rfl⟩
      rw [Finset.mem_sigma] at hvw
      exact (Finset.mem_filter.mp hvw.2).2
    let f : {p : V × V // p ∈ pairs} → S := fun p => ⟨(hex_s p.1 p.2).choose, (hex_s p.1 p.2).choose_spec.1⟩
    have hf_inj : Function.Injective f := fun p₁ p₂ heq => by
      have hs : (f p₁).1 = (f p₂).1 := congrArg Subtype.val heq
      have h1 : inBranch hT p₁.1.1 p₁.1.2 (f p₁).1 := (hex_s p₁.1 p₁.2).choose_spec.2
      have h2 : inBranch hT p₂.1.1 p₂.1.2 (f p₂).1 := (hex_s p₂.1 p₂.2).choose_spec.2
      rw [hs] at h1
      rcases Finset.mem_map.mp p₁.2 with ⟨⟨v₁, w₁⟩, hvw1, hp1⟩
      rcases Finset.mem_map.mp p₂.2 with ⟨⟨v₂, w₂⟩, hvw2, hp2⟩
      rw [Finset.mem_sigma] at hvw1 hvw2
      have hv1 : 1 < numLegs T v₁ := (Finset.mem_filter.mp hvw1.1).2
      have hv2 : 1 < numLegs T v₂ := (Finset.mem_filter.mp hvw2.1).2
      have hw1 : w₁ ∈ legNbrs v₁ := (Finset.mem_filter.mp hvw1.2).1
      have hw2 : w₂ ∈ legNbrs v₂ := (Finset.mem_filter.mp hvw2.2).1
      rw [← hp1] at h1; rw [← hp2] at h2
      by_contra hne
      have hne' : (v₁, w₁) ≠ (v₂, w₂) := fun h => hne (Subtype.ext (hp1.symm.trans (h.trans hp2)))
      exact hdisj_legs v₁ v₂ w₁ w₂ hv1 hv2 hw1 hw2 hne' _ ⟨h1, h2⟩
    have hle := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe, hpairs_card] at hle
    exact (Finset.sum_le_sum hhit_ge).trans hle
  have hdim_ge : target ≤ metricDim T := by
    refine le_metricDim hconn fun S hS => hlower_common S fun v hv => ?_
    by_contra hgt; push Not at hgt
    obtain ⟨w₁, hw1, w₂, hw2, hne⟩ := Finset.one_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    have hadj1 : T.Adj v w₁ := (Finset.mem_filter.mp hw1.1).2.1
    have hadj2 : T.Adj v w₂ := (Finset.mem_filter.mp hw2.1).2.1
    obtain ⟨s, hsS, hds⟩ := hS.2 w₁ w₂ hne
    apply hds
    rw [T.dist_comm (u := s), T.dist_comm (u := s),
        not_inBranch_dist_eq hT hadj1 (hw1.2 s hsS), not_inBranch_dist_eq hT hadj2 (hw2.2 s hsS)]
  have hed_ge : target ≤ edgeMetricDim T := by
    refine le_edgeMetricDim hconn fun S hS => hlower_common S fun v hv => ?_
    by_contra hgt; push Not at hgt
    obtain ⟨w₁, hw1, w₂, hw2, hne⟩ := Finset.one_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    have hadj1 : T.Adj v w₁ := (Finset.mem_filter.mp hw1.1).2.1
    have hadj2 : T.Adj v w₂ := (Finset.mem_filter.mp hw2.1).2.1
    have hene : s(v, w₁) ≠ s(v, w₂) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne h
      · exact T.ne_of_adj hadj2 h
    obtain ⟨s, hsS, hds⟩ := hS.2 s(v, w₁) hadj1 s(v, w₂) hadj2 hene
    apply hds
    simp only [edgeDist_mk]
    rw [not_inBranch_dist_eq hT hadj1 (hw1.2 s hsS), not_inBranch_dist_eq hT hadj2 (hw2.2 s hsS)]
  -- CONSTRUCT S' of cardinality `target`!
  have hBverts_leg_ne : ∀ v ∈ Bverts, (legNbrs v).Nonempty := by
    intro v hv
    simp only [Bverts, Finset.mem_filter, Finset.mem_univ, true_and, hnumLegs] at hv
    exact Finset.card_pos.mp (by omega)
  let omitLeg (v : V) : Option V :=
    if hv : v ∈ Bverts then some (hBverts_leg_ne v hv).choose else none
  let chosenLegs (v : V) : Finset V :=
    match omitLeg v with
    | some w => (legNbrs v).erase w
    | none => ∅
  let S' : Finset V := Bverts.biUnion chosenLegs
  have hchosen_sub : ∀ v ∈ Bverts, chosenLegs v ⊆ legNbrs v := by
    intro v hv; dsimp only [chosenLegs, omitLeg]; rw [dif_pos hv]; exact Finset.erase_subset _ _
  have hchosen_card : ∀ v ∈ Bverts, (chosenLegs v).card = numLegs T v - 1 := by
    intro v hv
    dsimp only [chosenLegs, omitLeg]; rw [dif_pos hv]
    rw [Finset.card_erase_of_mem (hBverts_leg_ne v hv).choose_spec, hnumLegs]
  have hS'_card : S'.card = target := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl hchosen_card
    · intro v₁ hv₁ v₂ hv₂ hne
      change Disjoint (chosenLegs v₁) (chosenLegs v₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hw1 : x ∈ legNbrs v₁ := hchosen_sub v₁ hv₁ hx1
      have hw2 : x ∈ legNbrs v₂ := hchosen_sub v₂ hv₂ hx2
      have ha1 : T.Adj v₁ x := (Finset.mem_filter.mp hw1).2.1
      have ha2 : T.Adj v₂ x := (Finset.mem_filter.mp hw2).2.1
      exact hdisj_legs v₁ v₂ x x (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
        hw1 hw2 (fun h => hne (Prod.mk.inj h).1) x ⟨inBranch_self hT ha1, inBranch_self hT ha2⟩
  -- Key property 1: For any v ∈ Bverts, at most ONE w ∈ legNbrs v is NOT in S'!
  have hS'_hits_legs : ∀ v ∈ Bverts, ∀ w₁ ∈ legNbrs v, ∀ w₂ ∈ legNbrs v, w₁ ≠ w₂ →
      w₁ ∈ S' ∨ w₂ ∈ S' := by
    intro v hv w₁ hw1 w₂ hw2 hne
    have hmem_chosen : ∀ w ∈ legNbrs v, w ≠ (hBverts_leg_ne v hv).choose → w ∈ S' := by
      intro w hw hne'
      apply Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
      dsimp only [chosenLegs, omitLeg]; rw [dif_pos hv]
      exact Finset.mem_erase.mpr ⟨hne', hw⟩
    by_cases h1 : w₁ = (hBverts_leg_ne v hv).choose
    · right; exact hmem_chosen w₂ hw2 (fun h2 => hne (h1.trans h2.symm))
    · left; exact hmem_chosen w₁ hw1 h1
  -- Key property 2: Every non-leg branch(x, w) contains an element of S'!
  have hS'_hits_nonLeg : ∀ (x w : V), T.Adj x w → ¬ isLeg x w →
      ∃ s ∈ S', inBranch hT x w s := by
    intro x w hxw hnotleg
    have hex_deg3 : ∃ u : V, inBranch hT x w u ∧ 3 ≤ T.degree u := by
      by_contra hno; push Not at hno
      exact hnotleg ⟨hxw, fun u hu => by have := hno u hu; omega⟩
    let D3 : Finset V := Finset.univ.filter (fun u : V => inBranch hT x w u ∧ 3 ≤ T.degree u)
    obtain ⟨u₀, hu₀D, hu₀_max⟩ := Finset.exists_max_image D3 (fun u => T.dist x u) (by
      obtain ⟨u, hu⟩ := hex_deg3; exact ⟨u, by simp [D3, hu]⟩)
    simp only [D3, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀D hu₀_max
    -- Find the unique neighbor p₀ of u₀ closer to x
    have hu0x : u₀ ≠ x := fun h => not_inBranch_self hT x w (h ▸ hu₀D.1)
    have hex_p0 : ∃ p₀ : V, T.Adj u₀ p₀ ∧ T.dist x p₀ + 1 = T.dist x u₀ := by
      cases hp : treePath hT u₀ x with
      | nil => exact False.elim (hu0x rfl)
      | @cons _ p₀ _ hup0 r =>
        refine ⟨p₀, hup0, ?_⟩
        have hlen := congrArg Walk.length hp
        rw [Walk.length_cons, treePath_length_eq_dist, T.dist_comm (u := u₀) (v := x)] at hlen
        have hr_eq : r = treePath hT p₀ x := treePath_unique hT r (by
          have hpath := treePath_isPath hT u₀ x; rw [hp] at hpath; exact hpath.of_cons)
        rw [hr_eq, treePath_length_eq_dist, T.dist_comm (u := p₀) (v := x)] at hlen; omega
    obtain ⟨p₀, hup0, hdp0⟩ := hex_p0
    -- Every neighbor z != p₀ of u₀ has T.dist x z = T.dist x u₀ + 1, lies in branch(x, w), AND is a leg of u₀!
    have hother_leg : ∀ z ∈ (T.neighborFinset u₀).erase p₀,
        z ∈ legNbrs u₀ ∧ inBranch hT x w z := by
      intro z hz
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
      -- Show T.dist x z = T.dist x u₀ + 1
      have hdz : T.dist x z = T.dist x u₀ + 1 := by
        have hdiff := hz.2.diff_dist_adj (u := x)
        by_cases hzx : z = x
        · subst hzx
          have h1 : T.dist z u₀ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz.2.symm
          have h0 : T.dist z p₀ = 0 := by omega
          have hp0z : p₀ = z := (hconn.dist_eq_zero_iff.mp h0).symm
          exact False.elim (hz.1 hp0z.symm)
        · -- Unique neighbor of u₀ on treePath u₀ x is p₀!
          have hz_not_mem : z ∉ (treePath hT u₀ x).support := by
            intro hmem
            generalize hpx : treePath hT u₀ x = px
            cases px with
            | nil => exact hu0x rfl
            | @cons _ w0 _ huw0 r0 =>
              have hpath := treePath_isPath hT u₀ x
              rw [hpx] at hmem hpath
              have h1 := tree_eq_snd_of_adj_mem_support hT huw0 r0 hpath hz.2 hmem
              have hp0_mem : p₀ ∈ (Walk.cons huw0 r0).support := by
                rw [← hpx, tree_mem_support_iff_dist hT, SimpleGraph.dist_eq_one_iff_adj.mpr hup0,
                    T.dist_comm (u := u₀), T.dist_comm (u := p₀)]; omega
              have h2 := tree_eq_snd_of_adj_mem_support hT huw0 r0 hpath hup0 hp0_mem
              exact hz.1 (h1.trans h2.symm)
          have hq : (Walk.cons hz.2.symm (treePath hT u₀ x)).IsPath :=
            Walk.IsPath.cons (treePath_isPath hT u₀ x) hz_not_mem
          have hlen := congrArg Walk.length (treePath_unique hT _ hq)
          rw [Walk.length_cons, treePath_length_eq_dist, treePath_length_eq_dist,
              T.dist_comm (u := z), T.dist_comm (u := u₀)] at hlen
          omega
      have hz_br : inBranch hT x w z :=
        (inBranch_adj_iff hT hxw hz.2 hu0x (fun h => by rw [h, T.dist_self] at hdz; omega)).mp hu₀D.1
      refine ⟨?_, hz_br⟩
      simp only [legNbrs, isLeg, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hz.2, fun y hy => ?_⟩
      obtain ⟨hy_br, hdy⟩ := inBranch_trans hT hu₀D.1 hz_br hz.2 (by omega) hy
      have hy_pos : 1 ≤ T.dist u₀ y := hconn.pos_dist_of_ne (fun h => not_inBranch_self hT u₀ z (h ▸ hy))
      by_contra hgt; push Not at hgt
      have hle := hu₀_max y ⟨hy_br, by omega⟩
      omega
    -- Since degree u₀ >= 3, (neighborFinset u₀).erase p₀ has card >= 2!
    have hcard_er : 2 ≤ ((T.neighborFinset u₀).erase p₀).card := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T u₀ p₀).mpr hup0)]
      have := hu₀D.2; change 3 ≤ (T.neighborFinset u₀).card at this; omega
    obtain ⟨z₁, hz1, z₂, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((T.neighborFinset u₀).erase p₀).card)
    have hsub_leg : (T.neighborFinset u₀).erase p₀ ⊆ legNbrs u₀ := fun z hz => (hother_leg z hz).1
    have hu0_B : u₀ ∈ Bverts := by
      simp only [Bverts, Finset.mem_filter, Finset.mem_univ, true_and, hnumLegs]
      have := Finset.card_le_card hsub_leg; omega
    rcases hS'_hits_legs u₀ hu0_B z₁ (hother_leg z₁ hz1).1 z₂ (hother_leg z₂ hz2).1 hz12 with h1 | h2
    · exact ⟨z₁, h1, (hother_leg z₁ hz1).2⟩
    · exact ⟨z₂, h2, (hother_leg z₂ hz2).2⟩
  -- Key property 3: S' is nonempty!
  have hS'_ne : S'.Nonempty := by
    have hex3 : ∃ u : V, 3 ≤ T.degree u := by
      by_contra hno; push Not at hno
      exact hnotpath (tree_isPath_of_forall_deg_le_two hT (fun v => by have := hno v; omega))
    obtain ⟨u, hu⟩ := hex3
    -- Pick any neighbor x of u; then branch(x, u) contains u (deg >= 3), so NOT a leg!
    have hne_n : (T.neighborFinset u).Nonempty := Finset.card_pos.mp (by change 0 < T.degree u; omega)
    obtain ⟨x, hx⟩ := hne_n
    have hxu : T.Adj x u := ((SimpleGraph.mem_neighborFinset T u x).mp hx).symm
    have hnot : ¬ isLeg x u := fun hl => by have := hl.2 u (inBranch_self hT hxu); omega
    obtain ⟨s, hs, _⟩ := hS'_hits_nonLeg x u hxu hnot
    exact ⟨s, hs⟩
  -- UPPER BOUND 1: S' is a metric generator!
  have hS'_mgen : IsMetricGenerator T S' := by
    refine ⟨hS'_ne, fun x y hxy => ?_⟩
    by_contra hsame; push Not at hsame
    -- For every s in S', T.dist s x = T.dist s y.
    -- Consider the unique path p = treePath hT x y.
    -- Pick s0 in S' (exists since S' nonempty!). Let M be the vertex on p minimizing T.dist s0 M!
    obtain ⟨s0, hs0⟩ := hS'_ne
    let p := treePath hT x y
    let psup : Finset V := p.support.toFinset
    have hx_p : x ∈ psup := by simp [psup, p]
    obtain ⟨M, hMp, hMmin⟩ := Finset.exists_min_image psup (fun z => T.dist s0 z) ⟨x, hx_p⟩
    simp only [psup, List.mem_toFinset] at hMp hMmin
    -- Key tree fact: M lies on treePath s0 x AND on treePath s0 y!
    have hM_dist : ∀ z ∈ p.support, T.dist s0 z = T.dist s0 M + T.dist M z := by
      intro z hz
      by_cases hzM : z = M
      · subst hzM; simp
      · -- Let w be the neighbor of M on treePath M z. If inBranch M w s0, then T.dist s0 w < T.dist s0 M!
        obtain ⟨w, hw, _⟩ := existsUnique_inBranch hT hzM
        have hw_p : w ∈ p.support := by
          -- w is on treePath M z, and M, z are on p = treePath x y, so treePath M z is a subpath of p!
          have hp_path : p.IsPath := treePath_isPath hT x y
          have hw_mem : w ∈ (treePath hT M z).support := (inBranch_iff_mem_support hT hw.1 z).mp hw
          have hsplit : z ∈ (p.takeUntil M hMp).support ∨ z ∈ (p.dropUntil M hMp).support := by
            have hsup := congrArg Walk.support (Walk.take_spec p hMp)
            rw [Walk.support_append] at hsup
            rw [← hsup, List.mem_append] at hz
            rcases hz with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_of_mem_tail h2)
          rcases hsplit with hz_take | hz_drop
          · let q := ((p.takeUntil M hMp).dropUntil z hz_take).reverse
            have hq_path : q.IsPath := ((hp_path.takeUntil hMp).dropUntil hz_take).reverse
            rw [← treePath_unique hT q hq_path] at hw_mem
            rw [Walk.support_reverse, List.mem_reverse] at hw_mem
            exact Walk.support_takeUntil_subset p hMp
              (Walk.support_dropUntil_subset (p.takeUntil M hMp) hz_take hw_mem)
          · let q := (p.dropUntil M hMp).takeUntil z hz_drop
            have hq_path : q.IsPath := (hp_path.dropUntil hMp).takeUntil hz_drop
            rw [← treePath_unique hT q hq_path] at hw_mem
            exact Walk.support_dropUntil_subset p hMp
              (Walk.support_takeUntil_subset (p.dropUntil M hMp) hz_drop hw_mem)
        have hs0_not : ¬ inBranch hT M w s0 := by
          intro hin
          have h1 := hin.2
          have hle := hMmin w hw_p
          rw [T.dist_comm (u := M), T.dist_comm (u := w)] at h1
          omega
        obtain ⟨_, hd⟩ := dist_across_branch hT hw hs0_not
        rw [T.dist_comm (u := z) (v := s0), T.dist_comm (u := z) (v := M), T.dist_comm (u := M) (v := s0)] at hd
        omega
    have hMx_eq_My : T.dist M x = T.dist M y := by
      have h1 := hM_dist x (Walk.start_mem_support p)
      have h2 := hM_dist y (Walk.end_mem_support p)
      have h3 := hsame s0 hs0
      omega
    have hMx_ne : x ≠ M := by
      intro rfl; rw [T.dist_self] at hMx_eq_My
      exact hxy (hconn.dist_eq_zero_iff.mp hMx_eq_My.symm)
    have hMy_ne : y ≠ M := by
      intro rfl; rw [T.dist_self] at hMx_eq_My
      exact hxy (hconn.dist_eq_zero_iff.mp hMx_eq_My).symm
    obtain ⟨wx, hwx, _⟩ := existsUnique_inBranch hT hMx_ne
    obtain ⟨wy, hwy, _⟩ := existsUnique_inBranch hT hMy_ne
    have hwx_ne_wy : wx ≠ wy := by
      intro rfl
      -- Both x and y in branch(M, wx) contradicts M ∈ (treePath x y).support!
      have hMp' := (tree_mem_support_iff_dist hT x y M).mp hMp
      have htri := tree_dist_triangle hT x wx y
      have hdx := hwx.2; have hdy := hwy.2
      rw [T.dist_comm (u := M) (v := x), T.dist_comm (u := wx) (v := x)] at hdx
      omega
    -- Neither branch(M, wx) nor branch(M, wy) can contain ANY s ∈ S'!
    have hno_x : ∀ s ∈ S', ¬ inBranch hT M wx s := by
      intro s hsS hs_in
      -- Since s in branch(M, wx) and y not in branch(M, wx), T.dist s y = T.dist s M + T.dist M y!
      have hy_not : ¬ inBranch hT M wx y := by
        intro hy_in
        obtain ⟨u, _, hu⟩ := existsUnique_inBranch hT hMy_ne
        exact hwx_ne_wy ((hu wx hy_in).trans (hu wy hwy).symm)
      obtain ⟨_, hdsy⟩ := dist_across_branch hT hs_in hy_not
      -- Meanwhile T.dist s x <= T.dist s wx + T.dist wx x < T.dist s M + T.dist M x!
      have htri := tree_dist_triangle hT s wx x
      have hds := hs_in.2; have hdx := hwx.2
      rw [T.dist_comm (u := M) (v := s), T.dist_comm (u := wx) (v := s)] at hds
      have hsame_s := hsame s hsS
      omega
    have hno_y : ∀ s ∈ S', ¬ inBranch hT M wy s := by
      intro s hsS hs_in
      have hx_not : ¬ inBranch hT M wy x := by
        intro hx_in
        obtain ⟨u, _, hu⟩ := existsUnique_inBranch hT hMx_ne
        exact hwx_ne_wy ((hu wx hwx).trans (hu wy hx_in).symm)
      obtain ⟨_, hdsx⟩ := dist_across_branch hT hs_in hx_not
      have htri := tree_dist_triangle hT s wy y
      have hds := hs_in.2; have hdy := hwy.2
      rw [T.dist_comm (u := M) (v := s), T.dist_comm (u := wy) (v := s)] at hds
      have hsame_s := hsame s hsS
      omega
    -- By hS'_hits_nonLeg, BOTH wx and wy MUST be legs of M!
    have hwx_leg : wx ∈ legNbrs M := by
      simp only [legNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      obtain ⟨s, hsS, hs_in⟩ := hS'_hits_nonLeg M wx hwx.1 hnot
      exact hno_x s hsS hs_in
    have hwy_leg : wy ∈ legNbrs M := by
      simp only [legNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      obtain ⟨s, hsS, hs_in⟩ := hS'_hits_nonLeg M wy hwy.1 hnot
      exact hno_y s hsS hs_in
    have hM_B : M ∈ Bverts := by
      simp only [Bverts, Finset.mem_filter, Finset.mem_univ, true_and, hnumLegs]
      have hsub : ({wx, wy} : Finset V) ⊆ legNbrs M := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard2 : ({wx, wy} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hwx_ne_wy]), Finset.card_singleton]
      have := Finset.card_le_card hsub; omega
    rcases hS'_hits_legs M hM_B wx hwx_leg wy hwy_leg hwx_ne_wy with h1 | h2
    · exact hno_x wx h1 (inBranch_self hT hwx.1)
    · exact hno_y wy h2 (inBranch_self hT hwy.1)
  -- UPPER BOUND 2: S' is ALSO an edge metric generator!
  have hS'_egen : IsEdgeMetricGenerator T S' := by
    refine ⟨hS'_ne, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        rw [SimpleGraph.mem_edgeSet] at he₁ he₂
        -- Case 1: e1 and e2 share a vertex u!
        have hshared : ∀ (u v₁ v₂ : V), T.Adj u v₁ → T.Adj u v₂ → v₁ ≠ v₂ →
            ∃ s ∈ S', edgeDist T s(u, v₁) s ≠ edgeDist T s(u, v₂) s := by
          intro u v₁ v₂ h1 h2 h12
          by_cases hhit1 : ∃ s ∈ S', inBranch hT u v₁ s
          · obtain ⟨s, hsS, hs1⟩ := hhit1
            have hs2 : ¬ inBranch hT u v₂ s := fun h => by
              have hsu : s ≠ u := fun heq => not_inBranch_self hT u v₁ (heq ▸ hs1)
              obtain ⟨w0, _, hw0⟩ := existsUnique_inBranch hT hsu
              exact h12 ((hw0 v₁ hs1).trans (hw0 v₂ h).symm)
            refine ⟨s, hsS, ?_⟩
            simp only [edgeDist_mk]
            have d1 := hs1.2; have d2 := not_inBranch_dist_eq hT h2 hs2
            omega
          · push Not at hhit1
            by_cases hhit2 : ∃ s ∈ S', inBranch hT u v₂ s
            · obtain ⟨s, hsS, hs2⟩ := hhit2
              refine ⟨s, hsS, ?_⟩
              simp only [edgeDist_mk]
              have d1 := not_inBranch_dist_eq hT h1 (hhit1 s hsS); have d2 := hs2.2
              omega
            · push Not at hhit2
              exfalso
              have hl1 : v₁ ∈ legNbrs u := by
                simp only [legNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
                by_contra hnot
                obtain ⟨s, hsS, hsin⟩ := hS'_hits_nonLeg u v₁ h1 hnot
                exact hhit1 s hsS hsin
              have hl2 : v₂ ∈ legNbrs u := by
                simp only [legNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
                by_contra hnot
                obtain ⟨s, hsS, hsin⟩ := hS'_hits_nonLeg u v₂ h2 hnot
                exact hhit2 s hsS hsin
              have huB : u ∈ Bverts := by
                simp only [Bverts, Finset.mem_filter, Finset.mem_univ, true_and, hnumLegs]
                have hsub : ({v₁, v₂} : Finset V) ⊆ legNbrs u := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have hcard2 : ({v₁, v₂} : Finset V).card = 2 := by
                  rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
                have := Finset.card_le_card hsub; omega
              rcases hS'_hits_legs u huB v₁ hl1 v₂ hl2 h12 with h1' | h2'
              · exact hhit1 v₁ h1' (inBranch_self hT h1)
              · exact hhit2 v₂ h2' (inBranch_self hT h2)
        -- Case 2: e1 and e2 are disjoint -> orient along minimal-distance pair (u1, u2)!
        have hdisj_case : ∀ (u₁ v₁ u₂ v₂ : V), T.Adj u₁ v₁ → T.Adj u₂ v₂ → u₁ ≠ u₂ →
            ¬ inBranch hT u₁ v₁ u₂ → ¬ inBranch hT u₁ v₁ v₂ →
            ¬ inBranch hT u₂ v₂ u₁ → ¬ inBranch hT u₂ v₂ v₁ →
            ∃ s ∈ S', edgeDist T s(u₁, v₁) s ≠ edgeDist T s(u₂, v₂) s := by
          intro u₁ v₁ u₂ v₂ ha1 ha2 hu12 h1u2 h1v2 h2u1 h2v1
          obtain ⟨s, hsS, hds⟩ := hS'_mgen.2 u₁ u₂ hu12
          refine ⟨s, hsS, ?_⟩
          simp only [edgeDist_mk]
          by_cases hs1 : inBranch hT u₁ v₁ s
          · -- s in branch(u1, v1): edgeDist e1 s = dist v1 s < dist u1 s < dist u2 s, dist v2 s!
            obtain ⟨_, hd_su2⟩ := dist_across_branch hT hs1 h1u2
            obtain ⟨_, hd_sv2⟩ := dist_across_branch hT hs1 h1v2
            have d1 := hs1.2
            have hpos := hconn.pos_dist_of_ne hu12
            rw [T.dist_comm (u := u₂) (v := s), T.dist_comm (u := v₂) (v := s),
                T.dist_comm (u := s) (v := u₁)] at *
            have hpos2 : 1 ≤ T.dist u₁ v₂ := hconn.pos_dist_of_ne (fun h => h2u1 (by rw [h]; exact inBranch_self hT ha2))
            omega
          · by_cases hs2 : inBranch hT u₂ v₂ s
            · obtain ⟨_, hd_su1⟩ := dist_across_branch hT hs2 h2u1
              obtain ⟨_, hd_sv1⟩ := dist_across_branch hT hs2 h2v1
              have d2 := hs2.2
              have hpos := hconn.pos_dist_of_ne hu12.symm
              rw [T.dist_comm (u := u₁) (v := s), T.dist_comm (u := v₁) (v := s),
                  T.dist_comm (u := s) (v := u₂)] at *
              have hpos1 : 1 ≤ T.dist u₂ v₁ := hconn.pos_dist_of_ne (fun h => h1u2 (by rw [h]; exact inBranch_self hT ha1))
              omega
            · have d1 := not_inBranch_dist_eq hT ha1 hs1
              have d2 := not_inBranch_dist_eq hT ha2 hs2
              rw [T.dist_comm (u := s) (v := u₁), T.dist_comm (u := s) (v := u₂)] at hds
              omega
        -- Split on whether e1 and e2 share a vertex, else orient!
        by_cases h11 : x₁ = x₂
        · subst h11; exact hshared x₁ y₁ y₂ he₁ he₂ (fun h => hne (by rw [h]))
        · by_cases h12 : x₁ = y₂
          · subst h12; rw [Sym2.eq_swap (a := x₂) (b := x₁)]
            exact hshared x₁ y₁ x₂ he₁ he₂.symm (fun h => hne (by rw [h, Sym2.eq_swap]))
          · by_cases h21 : y₁ = x₂
            · subst h21; rw [Sym2.eq_swap (a := x₁) (b := y₁)]
              exact hshared y₁ x₁ y₂ he₁.symm he₂ (fun h => hne (by rw [h, Sym2.eq_swap]))
            · by_cases h22 : y₁ = y₂
              · subst h22; rw [Sym2.eq_swap (a := x₁) (b := y₁), Sym2.eq_swap (a := x₂) (b := y₁)]
                exact hshared y₁ x₁ x₂ he₁.symm he₂.symm (fun h => hne (by rw [h]))
              · -- Disjoint edges! Orient by whether x2 is in branch(x1, y1) and whether x1 is in branch(x2, y2)!
                have hbr1 : inBranch hT x₁ y₁ x₂ ↔ inBranch hT x₁ y₁ y₂ :=
                  inBranch_adj_iff hT he₁ he₂ (Ne.symm h11) (Ne.symm h12)
                have hbr2 : inBranch hT x₂ y₂ x₁ ↔ inBranch hT x₂ y₂ y₁ :=
                  inBranch_adj_iff hT he₂ he₁ h11 h21
                have hbr1_rev : ∀ z, z ≠ x₁ → z ≠ y₁ → (inBranch hT y₁ x₁ z ↔ ¬ inBranch hT x₁ y₁ z) := by
                  intro z hz1 hz2; constructor
                  · intro h h'; have d1 := h.2; have d2 := h'.2; omega
                  · intro hnot; exact ⟨he₁.symm, not_inBranch_dist_eq hT he₁ hnot⟩
                have hbr2_rev : ∀ z, z ≠ x₂ → z ≠ y₂ → (inBranch hT y₂ x₂ z ↔ ¬ inBranch hT x₂ y₂ z) := by
                  intro z hz1 hz2; constructor
                  · intro h h'; have d1 := h.2; have d2 := h'.2; omega
                  · intro hnot; exact ⟨he₂.symm, not_inBranch_dist_eq hT he₂ hnot⟩
                by_cases b1 : inBranch hT x₁ y₁ x₂ <;> by_cases b2 : inBranch hT x₂ y₂ x₁
                · rw [Sym2.eq_swap (a := x₁) (b := y₁), Sym2.eq_swap (a := x₂) (b := y₂)]
                  exact hdisj_case y₁ x₁ y₂ x₂ he₁.symm he₂.symm h22
                    ((hbr1_rev y₂ (Ne.symm h12) (Ne.symm h22)).not.mpr (not_not.mpr (hbr1.mp b1)))
                    ((hbr1_rev x₂ (Ne.symm h11) (Ne.symm h21)).not.mpr (not_not.mpr b1))
                    ((hbr2_rev y₁ h21 h22).not.mpr (not_not.mpr (hbr2.mp b2)))
                    ((hbr2_rev x₁ h11 h12).not.mpr (not_not.mpr b2))
                · rw [Sym2.eq_swap (a := x₁) (b := y₁)]
                  exact hdisj_case y₁ x₁ x₂ y₂ he₁.symm he₂ h21
                    ((hbr1_rev x₂ (Ne.symm h11) (Ne.symm h21)).not.mpr (not_not.mpr b1))
                    ((hbr1_rev y₂ (Ne.symm h12) (Ne.symm h22)).not.mpr (not_not.mpr (hbr1.mp b1)))
                    (mt hbr2.mpr b2) b2
                · rw [Sym2.eq_swap (a := x₂) (b := y₂)]
                  exact hdisj_case x₁ y₁ y₂ x₂ he₁ he₂.symm h12
                    (mt hbr1.mpr b1) b1
                    ((hbr2_rev x₁ h11 h12).not.mpr (not_not.mpr b2))
                    ((hbr2_rev y₁ h21 h22).not.mpr (not_not.mpr (hbr2.mp b2)))
                · exact hdisj_case x₁ y₁ x₂ y₂ he₁ he₂ h11
                    b1 (mt hbr1.mpr b1) b2 (mt hbr2.mpr b2)
  have hdim_eq : metricDim T = target :=
    le_antisymm ((metricDim_le hS'_mgen).trans (le_of_eq hS'_card)) hdim_ge
  have hed_eq : edgeMetricDim T = target :=
    le_antisymm ((edgeMetricDim_le hS'_egen).trans (le_of_eq hS'_card)) hed_ge
  exact ⟨hed_eq.trans hdim_eq.symm, hdim_eq⟩

/-! Section 3: 3-SAT reduction graph G and Claims 13-14, Corollary 15, Lemmas 16-17 -/

inductive SatVarNode where
  | T | F | a1 | a2 | b1 | b2
  deriving DecidableEq

def satVarNodeEquiv : SatVarNode ≃ Fin 6 where
  toFun
    | .T => 0 | .F => 1 | .a1 => 2 | .a2 => 3 | .b1 => 4 | .b2 => 5
  invFun
    | ⟨0, _⟩ => .T | ⟨1, _⟩ => .F | ⟨2, _⟩ => .a1
    | ⟨3, _⟩ => .a2 | ⟨4, _⟩ => .b1 | ⟨5, _⟩ => .b2
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype SatVarNode := Fintype.ofEquiv (Fin 6) satVarNodeEquiv.symm

inductive SatClauseNode where
  | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10
  deriving DecidableEq

def satClauseNodeEquiv : SatClauseNode ≃ Fin 10 where
  toFun
    | .c1 => 0 | .c2 => 1 | .c3 => 2 | .c4 => 3 | .c5 => 4
    | .c6 => 5 | .c7 => 6 | .c8 => 7 | .c9 => 8 | .c10 => 9
  invFun
    | ⟨0, _⟩ => .c1 | ⟨1, _⟩ => .c2 | ⟨2, _⟩ => .c3 | ⟨3, _⟩ => .c4 | ⟨4, _⟩ => .c5
    | ⟨5, _⟩ => .c6 | ⟨6, _⟩ => .c7 | ⟨7, _⟩ => .c8 | ⟨8, _⟩ => .c9 | ⟨9, _⟩ => .c10
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype SatClauseNode := Fintype.ofEquiv (Fin 10) satClauseNodeEquiv.symm

abbrev SatVert (n m : ℕ) := (Fin n × SatVarNode) ⊕ (Fin m × SatClauseNode)

def clauseOccursPos {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (i : Fin n) : Prop :=
  ∃ k : Fin 3, clauses j k = (i, true)

def clauseOccursNeg {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (i : Fin n) : Prop :=
  ∃ k : Fin 3, clauses j k = (i, false)

def clauseOccurs {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (i : Fin n) : Prop :=
  ∃ k : Fin 3, (clauses j k).1 = i

def isThreeSatSatisfiable {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) : Prop :=
  ∃ t : Fin n → Bool, ∀ j : Fin m, ∃ k : Fin 3, t (clauses j k).1 = (clauses j k).2

def satVarAdj : SatVarNode → SatVarNode → Prop
  | .T, .a1 | .a1, .T | .T, .a2 | .a2, .T
  | .b1, .a1 | .a1, .b1 | .b2, .a2 | .a2, .b2
  | .F, .b1 | .b1, .F | .F, .b2 | .b2, .F => True
  | _, _ => False

def satClauseAdj : SatClauseNode → SatClauseNode → Prop
  | .c1, .c2 | .c2, .c1 | .c1, .c3 | .c3, .c1
  | .c4, .c2 | .c2, .c4 | .c4, .c3 | .c3, .c4
  | .c2, .c5 | .c5, .c2 | .c5, .c6 | .c6, .c5 | .c5, .c7 | .c7, .c5
  | .c3, .c8 | .c8, .c3 | .c8, .c9 | .c9, .c8 | .c8, .c10 | .c10, .c8 => True
  | _, _ => False

def satCrossAdj {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool)
    (i : Fin n) (vn : SatVarNode) (j : Fin m) (cn : SatClauseNode) : Prop :=
  (clauseOccursPos clauses j i ∧ ((vn = .T ∧ cn = .c1) ∨ (vn = .F ∧ cn = .c2))) ∨
  (clauseOccursNeg clauses j i ∧ ((vn = .T ∧ cn = .c2) ∨ (vn = .F ∧ cn = .c1))) ∨
  (¬ clauseOccurs clauses j i ∧ vn = .T ∧ cn = .c2)

def satGraph {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) :
    SimpleGraph (SatVert n m) where
  Adj u v := match u, v with
    | Sum.inl (i₁, vn₁), Sum.inl (i₂, vn₂) => i₁ = i₂ ∧ satVarAdj vn₁ vn₂
    | Sum.inr (j₁, cn₁), Sum.inr (j₂, cn₂) =>
        (j₁ = j₂ ∧ satClauseAdj cn₁ cn₂) ∨ (j₁ ≠ j₂ ∧ cn₁ = .c2 ∧ cn₂ = .c2)
    | Sum.inl (i, vn), Sum.inr (j, cn) => satCrossAdj clauses i vn j cn
    | Sum.inr (j, cn), Sum.inl (i, vn) => satCrossAdj clauses i vn j cn
  symm := ⟨fun u v h => by
    rcases u with ⟨i₁, vn₁⟩ | ⟨j₁, cn₁⟩ <;> rcases v with ⟨i₂, vn₂⟩ | ⟨j₂, cn₂⟩
    · refine ⟨h.1.symm, ?_⟩
      have h2 := h.2
      cases vn₁ <;> cases vn₂ <;> exact h2
    · exact h
    · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · left; refine ⟨h1.symm, ?_⟩; cases cn₁ <;> cases cn₂ <;> exact h2
      · right; exact ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun u h => by
    rcases u with ⟨i, vn⟩ | ⟨j, cn⟩
    · have h2 := h.2; cases vn <;> exact h2
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases cn <;> exact h2
      · exact h1 rfl⟩

lemma satGraph_connected {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (hm : 1 ≤ m) :
    (satGraph clauses).Connected := by
  let G := satGraph clauses
  let j0 : Fin m := ⟨0, by omega⟩
  have hreach_c2 : ∀ j : Fin m, ∀ cn : SatClauseNode, G.Reachable (Sum.inr (j, cn)) (Sum.inr (j, .c2)) := by
    intro j cn
    have hadj : ∀ a b : SatClauseNode, satClauseAdj a b → G.Adj (Sum.inr (j, a)) (Sum.inr (j, b)) :=
      fun _ _ h => Or.inl ⟨rfl, h⟩
    cases cn with
    | c2 => exact Reachable.refl _
    | c1 => exact (hadj .c1 .c2 trivial).reachable
    | c4 => exact (hadj .c4 .c2 trivial).reachable
    | c5 => exact (hadj .c5 .c2 trivial).reachable
    | c3 => exact (hadj .c3 .c1 trivial).reachable.trans (hadj .c1 .c2 trivial).reachable
    | c6 => exact (hadj .c6 .c5 trivial).reachable.trans (hadj .c5 .c2 trivial).reachable
    | c7 => exact (hadj .c7 .c5 trivial).reachable.trans (hadj .c5 .c2 trivial).reachable
    | c8 => exact (hadj .c8 .c3 trivial).reachable.trans ((hadj .c3 .c1 trivial).reachable.trans (hadj .c1 .c2 trivial).reachable)
    | c9 => exact (hadj .c9 .c8 trivial).reachable.trans ((hadj .c8 .c3 trivial).reachable.trans ((hadj .c3 .c1 trivial).reachable.trans (hadj .c1 .c2 trivial).reachable))
    | c10 => exact (hadj .c10 .c8 trivial).reachable.trans ((hadj .c8 .c3 trivial).reachable.trans ((hadj .c3 .c1 trivial).reachable.trans (hadj .c1 .c2 trivial).reachable))
  have hreach_c2_j0 : ∀ j : Fin m, G.Reachable (Sum.inr (j, .c2)) (Sum.inr (j0, .c2)) := by
    intro j
    by_cases h : j = j0
    · rw [h]
    · exact (SimpleGraph.Adj.reachable (Or.inr ⟨h, rfl, rfl⟩))
  have hreach_T : ∀ i : Fin n, ∀ vn : SatVarNode, G.Reachable (Sum.inl (i, vn)) (Sum.inl (i, .T)) := by
    intro i vn
    have hadj : ∀ a b : SatVarNode, satVarAdj a b → G.Adj (Sum.inl (i, a)) (Sum.inl (i, b)) :=
      fun _ _ h => ⟨rfl, h⟩
    cases vn with
    | T => exact Reachable.refl _
    | a1 => exact (hadj .a1 .T trivial).reachable
    | a2 => exact (hadj .a2 .T trivial).reachable
    | b1 => exact (hadj .b1 .a1 trivial).reachable.trans (hadj .a1 .T trivial).reachable
    | b2 => exact (hadj .b2 .a2 trivial).reachable.trans (hadj .a2 .T trivial).reachable
    | F => exact (hadj .F .b1 trivial).reachable.trans ((hadj .b1 .a1 trivial).reachable.trans (hadj .a1 .T trivial).reachable)
  have hreach_T_j0 : ∀ i : Fin n, G.Reachable (Sum.inl (i, .T)) (Sum.inr (j0, .c2)) := by
    intro i
    by_cases hocc : clauseOccurs clauses j0 i
    · obtain ⟨k, hk⟩ := hocc
      cases hb : (clauses j0 k).2
      · have hneg : clauseOccursNeg clauses j0 i := ⟨k, Prod.ext hk hb⟩
        exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hneg, Or.inl ⟨rfl, rfl⟩⟩)))
      · have hpos : clauseOccursPos clauses j0 i := ⟨k, Prod.ext hk hb⟩
        have h1 : G.Adj (Sum.inl (i, .T)) (Sum.inr (j0, .c1)) := Or.inl ⟨hpos, Or.inl ⟨rfl, rfl⟩⟩
        exact h1.reachable.trans (hreach_c2 j0 .c1)
    · exact (SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨hocc, rfl, rfl⟩)))
  have hall : ∀ u : SatVert n m, G.Reachable u (Sum.inr (j0, .c2)) := by
    rintro (⟨i, vn⟩ | ⟨j, cn⟩)
    · exact (hreach_T i vn).trans (hreach_T_j0 i)
    · exact (hreach_c2 j cn).trans (hreach_c2_j0 j)
  haveI : Nonempty (SatVert n m) := ⟨Sum.inr (j0, .c2)⟩
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

lemma clauseOccurs_iff {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (i : Fin n) :
    clauseOccurs clauses j i ↔ clauseOccursPos clauses j i ∨ clauseOccursNeg clauses j i := by
  constructor
  · rintro ⟨k, hk⟩
    cases hb : (clauses j k).2
    · exact Or.inr ⟨k, Prod.ext hk hb⟩
    · exact Or.inl ⟨k, Prod.ext hk hb⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;> exact ⟨k, congrArg Prod.fst hk⟩

lemma not_pos_and_neg {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool)
    (huniq : ∀ j, Function.Injective (fun k : Fin 3 => (clauses j k).1)) (j : Fin m) (i : Fin n) :
    ¬ (clauseOccursPos clauses j i ∧ clauseOccursNeg clauses j i) := by
  rintro ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
  have hk : k₁ = k₂ := huniq j (by dsimp only; rw [h1, h2])
  subst hk; rw [h1] at h2; cases h2

/-- Claim 13 -/
def claim_12 : Prop :=
  ∀ (n m : ℕ) (clauses : Fin m → Fin 3 → Fin n × Bool),
    1 ≤ m → (∀ j, Function.Injective (fun k : Fin 3 => (clauses j k).1)) →
    ∀ (i : Fin n) (S : Finset (SatVert n m)),
      IsEdgeMetricGenerator (satGraph clauses) S →
      ∃ vn ∈ ({SatVarNode.a1, .a2, .b1, .b2} : Finset SatVarNode), Sum.inl (i, vn) ∈ S

theorem prove_claim_12 : claim_12 := by
  intro n m clauses _ _ i S hS
  let G := satGraph clauses
  let swapV : SatVarNode → SatVarNode
    | .a1 => .a2 | .a2 => .a1 | .b1 => .b2 | .b2 => .b1 | x => x
  let f : SatVert n m → SatVert n m
    | Sum.inl (i', vn) => Sum.inl (i', if i' = i then swapV vn else vn)
    | Sum.inr y => Sum.inr y
  have hf_inv : ∀ u, f (f u) = u := by
    rintro (⟨i', vn⟩ | ⟨j, cn⟩)
    · simp only [f]; split_ifs with h
      · cases vn <;> rfl
      · rfl
    · rfl
  let iso : G ≃g G := {
    toEquiv := ⟨f, f, hf_inv, hf_inv⟩
    map_rel_iff' := by
      intro u v
      have hfwd : ∀ x y, G.Adj x y → G.Adj (f x) (f y) := by
        intro x y hxy
        rcases x with ⟨i₁, vn₁⟩ | ⟨j₁, cn₁⟩ <;> rcases y with ⟨i₂, vn₂⟩ | ⟨j₂, cn₂⟩
        · rcases hxy with ⟨rfl, hadj⟩
          dsimp [f, G, satGraph]; refine ⟨rfl, ?_⟩
          split_ifs
          · cases vn₁ <;> cases vn₂ <;> exact hadj
          · exact hadj
        · dsimp [f, G, satGraph] at hxy ⊢
          split_ifs
          · rcases hxy with ⟨hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hno, rfl, rfl⟩
            · exact Or.inl ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨hp, Or.inr ⟨rfl, rfl⟩⟩
            · exact Or.inr (Or.inl ⟨hn, Or.inl ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inl ⟨hn, Or.inr ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨hno, rfl, rfl⟩)
          · exact hxy
        · dsimp [f, G, satGraph] at hxy ⊢
          split_ifs
          · rcases hxy with ⟨hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hno, rfl, rfl⟩
            · exact Or.inl ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨hp, Or.inr ⟨rfl, rfl⟩⟩
            · exact Or.inr (Or.inl ⟨hn, Or.inl ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inl ⟨hn, Or.inr ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨hno, rfl, rfl⟩)
          · exact hxy
        · exact hxy
      exact ⟨fun h => by
        change G.Adj (f u) (f v) at h
        have := hfwd _ _ h
        rwa [hf_inv, hf_inv] at this, hfwd u v⟩
  }
  by_contra hnone; push Not at hnone
  have he1 : s((Sum.inl (i, SatVarNode.T) : SatVert n m), Sum.inl (i, .a1)) ∈ G.edgeSet := ⟨rfl, trivial⟩
  have he2 : s((Sum.inl (i, SatVarNode.T) : SatVert n m), Sum.inl (i, .a2)) ∈ G.edgeSet := ⟨rfl, trivial⟩
  have hene : s((Sum.inl (i, SatVarNode.T) : SatVert n m), Sum.inl (i, .a1)) ≠
              s(Sum.inl (i, .T), Sum.inl (i, .a2)) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  obtain ⟨w, hwS, hdw⟩ := hS.2 _ he1 _ he2 hene
  apply hdw
  have hfw : iso w = w := by
    rcases w with ⟨i', vn⟩ | ⟨j, cn⟩
    · change Sum.inl (i', if i' = i then swapV vn else vn) = Sum.inl (i', vn)
      by_cases hi : i' = i
      · subst hi; simp only [↓reduceIte]
        cases vn with
        | T => rfl | F => rfl
        | a1 => exact False.elim (hnone .a1 (by simp) hwS)
        | a2 => exact False.elim (hnone .a2 (by simp) hwS)
        | b1 => exact False.elim (hnone .b1 (by simp) hwS)
        | b2 => exact False.elim (hnone .b2 (by simp) hwS)
      · simp [hi]
    · rfl
  have hfT : iso (Sum.inl (i, SatVarNode.T)) = Sum.inl (i, .T) := by
    change Sum.inl (i, if i = i then swapV .T else .T) = _; simp [swapV]
  have hfa1 : iso (Sum.inl (i, SatVarNode.a1)) = Sum.inl (i, .a2) := by
    change Sum.inl (i, if i = i then swapV .a1 else .a1) = _; simp [swapV]
  simp only [edgeDist_mk]
  rw [← iso_dist iso (Sum.inl (i, .T)) w, ← iso_dist iso (Sum.inl (i, .a1)) w, hfT, hfa1, hfw]

/-- Claim 14 -/
def claim_13 : Prop :=
  ∀ (n m : ℕ) (clauses : Fin m → Fin 3 → Fin n × Bool),
    1 ≤ m → (∀ j, Function.Injective (fun k : Fin 3 => (clauses j k).1)) →
    ∀ (j : Fin m) (S : Finset (SatVert n m)),
      IsEdgeMetricGenerator (satGraph clauses) S →
      (Sum.inr (j, SatClauseNode.c6) ∈ S ∨ Sum.inr (j, SatClauseNode.c7) ∈ S) ∧
      (Sum.inr (j, SatClauseNode.c9) ∈ S ∨ Sum.inr (j, SatClauseNode.c10) ∈ S)

theorem prove_claim_13 : claim_13 := by
  intro n m clauses _ _ j S hS
  let G := satGraph clauses
  have hswap_clause : ∀ (a b p : SatClauseNode),
      a ≠ b → p ≠ a → p ≠ b →
      satClauseAdj p a → satClauseAdj p b →
      (∀ x, satClauseAdj x a ↔ x = p) → (∀ x, satClauseAdj x b ↔ x = p) →
      a ≠ .c1 → a ≠ .c2 → b ≠ .c1 → b ≠ .c2 →
      Sum.inr (j, a) ∈ S ∨ Sum.inr (j, b) ∈ S := by
    intro a b p hab hpa hpb hadja hadjb hna hnb ha1 ha2 hb1 hb2
    let swapC : SatClauseNode → SatClauseNode := fun x => if x = a then b else if x = b then a else x
    let f : SatVert n m → SatVert n m
      | Sum.inl x => Sum.inl x
      | Sum.inr (j', cn) => Sum.inr (j', if j' = j then swapC cn else cn)
    have hsw_inv : ∀ x, swapC (swapC x) = x := fun x => by
      dsimp [swapC]; split_ifs <;> simp_all
    have hf_inv : ∀ u, f (f u) = u := by
      rintro (⟨i', vn⟩ | ⟨j', cn⟩)
      · rfl
      · simp only [f]; split_ifs with h
        · rw [hsw_inv]
        · rfl
    have hsw_c1 : swapC .c1 = .c1 := by dsimp [swapC]; simp [ha1.symm, hb1.symm]
    have hsw_c2 : swapC .c2 = .c2 := by dsimp [swapC]; simp [ha2.symm, hb2.symm]
    have hsw_p : swapC p = p := by dsimp [swapC]; simp [hpa, hpb]
    have hsw_adj : ∀ x y, satClauseAdj x y → satClauseAdj (swapC x) (swapC y) := by
      intro x y hxy
      have hsym : ∀ u v, satClauseAdj u v → satClauseAdj v u := by
        intro u v h; cases u <;> cases v <;> exact h
      by_cases hxa : x = a
      · subst hxa; have hyp : y = p := (hna y).mp (hsym _ _ hxy); subst hyp
        simp only [swapC, ↓reduceIte, hpa, hpb]; exact hsym _ _ hadjb
      · by_cases hxb : x = b
        · subst hxb; have hyp : y = p := (hnb y).mp (hsym _ _ hxy); subst hyp
          simp only [swapC, hab.symm, ↓reduceIte, hpa, hpb]; exact hsym _ _ hadja
        · by_cases hya : y = a
          · subst hya; have hxp : x = p := (hna x).mp hxy; subst hxp
            simp only [swapC, ↓reduceIte, hpa, hpb]; exact hadjb
          · by_cases hyb : y = b
            · subst hyb; have hxp : x = p := (hnb x).mp hxy; subst hxp
              simp only [swapC, hab.symm, ↓reduceIte, hpa, hpb]; exact hadja
            · simp only [swapC, hxa, hxb, hya, hyb, ↓reduceIte]; exact hxy
    let iso : G ≃g G := {
      toEquiv := ⟨f, f, hf_inv, hf_inv⟩
      map_rel_iff' := by
        intro u v
        have hfwd : ∀ x y, G.Adj x y → G.Adj (f x) (f y) := by
          intro x y hxy
          rcases x with ⟨i₁, vn₁⟩ | ⟨j₁, cn₁⟩ <;> rcases y with ⟨i₂, vn₂⟩ | ⟨j₂, cn₂⟩
          · exact hxy
          · dsimp [f, G, satGraph] at hxy ⊢
            split_ifs
            · rcases hxy with ⟨hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hno, rfl, rfl⟩
              · rw [hsw_c1]; exact Or.inl ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
              · rw [hsw_c2]; exact Or.inl ⟨hp, Or.inr ⟨rfl, rfl⟩⟩
              · rw [hsw_c2]; exact Or.inr (Or.inl ⟨hn, Or.inl ⟨rfl, rfl⟩⟩)
              · rw [hsw_c1]; exact Or.inr (Or.inl ⟨hn, Or.inr ⟨rfl, rfl⟩⟩)
              · rw [hsw_c2]; exact Or.inr (Or.inr ⟨hno, rfl, rfl⟩)
            · exact hxy
          · dsimp [f, G, satGraph] at hxy ⊢
            split_ifs
            · rcases hxy with ⟨hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hno, rfl, rfl⟩
              · rw [hsw_c1]; exact Or.inl ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
              · rw [hsw_c2]; exact Or.inl ⟨hp, Or.inr ⟨rfl, rfl⟩⟩
              · rw [hsw_c2]; exact Or.inr (Or.inl ⟨hn, Or.inl ⟨rfl, rfl⟩⟩)
              · rw [hsw_c1]; exact Or.inr (Or.inl ⟨hn, Or.inr ⟨rfl, rfl⟩⟩)
              · rw [hsw_c2]; exact Or.inr (Or.inr ⟨hno, rfl, rfl⟩)
            · exact hxy
          · dsimp [f, G, satGraph] at hxy ⊢
            rcases hxy with ⟨rfl, hadj⟩ | ⟨hne, rfl, rfl⟩
            · left; refine ⟨rfl, ?_⟩; split_ifs; exact hsw_adj _ _ hadj; exact hadj
            · right; refine ⟨hne, ?_, ?_⟩ <;> split_ifs <;> first | exact hsw_c2 | rfl
        exact ⟨fun h => by
        change G.Adj (f u) (f v) at h
        have := hfwd _ _ h
        rwa [hf_inv, hf_inv] at this, hfwd u v⟩
    }
    by_contra hnone; push Not at hnone
    have he1 : s((Sum.inr (j, p) : SatVert n m), Sum.inr (j, a)) ∈ G.edgeSet := Or.inl ⟨rfl, hadja⟩
    have he2 : s((Sum.inr (j, p) : SatVert n m), Sum.inr (j, b)) ∈ G.edgeSet := Or.inl ⟨rfl, hadjb⟩
    have hene : s((Sum.inr (j, p) : SatVert n m), Sum.inr (j, a)) ≠ s(Sum.inr (j, p), Sum.inr (j, b)) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · injection h with h'; exact hab (Prod.mk.inj h').2
      · injection h with h'; exact hpb (Prod.mk.inj h').2
    obtain ⟨w, hwS, hdw⟩ := hS.2 _ he1 _ he2 hene
    apply hdw
    have hfw : iso w = w := by
      rcases w with ⟨i', vn⟩ | ⟨j', cn⟩
      · rfl
      · change Sum.inr (j', if j' = j then swapC cn else cn) = Sum.inr (j', cn)
        by_cases hj : j' = j
        · subst hj; simp only [↓reduceIte, swapC]
          split_ifs with h1 h2
          · subst h1; exact False.elim (hnone.1 hwS)
          · subst h2; exact False.elim (hnone.2 hwS)
          · rfl
        · simp [hj]
    have hfp : iso (Sum.inr (j, p)) = Sum.inr (j, p) := by
      change Sum.inr (j, if j = j then swapC p else p) = _; simp [hsw_p]
    have hfa : iso (Sum.inr (j, a)) = Sum.inr (j, b) := by
      change Sum.inr (j, if j = j then swapC a else a) = _; simp [swapC]
    simp only [edgeDist_mk]
    rw [← iso_dist iso (Sum.inr (j, p)) w, ← iso_dist iso (Sum.inr (j, a)) w, hfp, hfa, hfw]
  constructor
  · exact hswap_clause .c6 .c7 .c5 (by decide) (by decide) (by decide) trivial trivial
      (fun x => by cases x <;> simp [satClauseAdj]) (fun x => by cases x <;> simp [satClauseAdj])
      (by decide) (by decide) (by decide) (by decide)
  · exact hswap_clause .c9 .c10 .c8 (by decide) (by decide) (by decide) trivial trivial
      (fun x => by cases x <;> simp [satClauseAdj]) (fun x => by cases x <;> simp [satClauseAdj])
      (by decide) (by decide) (by decide) (by decide)

/-- Corollary 15 -/
def claim_14 : Prop :=
  ∀ (n m : ℕ) (clauses : Fin m → Fin 3 → Fin n × Bool),
    1 ≤ m → (∀ j, Function.Injective (fun k : Fin 3 => (clauses j k).1)) →
    2 * m + n ≤ edgeMetricDim (satGraph clauses)

theorem prove_claim_14 : claim_14 := by
  classical
  intro n m clauses hm huniq
  refine le_edgeMetricDim (satGraph_connected clauses hm) fun S hS => ?_
  let Idx := Fin n ⊕ Fin m ⊕ Fin m
  let part : Idx → Finset (SatVert n m)
    | Sum.inl i => {Sum.inl (i, .a1), Sum.inl (i, .a2), Sum.inl (i, .b1), Sum.inl (i, .b2)}
    | Sum.inr (Sum.inl j) => {Sum.inr (j, .c6), Sum.inr (j, .c7)}
    | Sum.inr (Sum.inr j) => {Sum.inr (j, .c9), Sum.inr (j, .c10)}
  have hpick : ∀ idx : Idx, ∃ w ∈ S, w ∈ part idx := by
    rintro (i | j | j)
    · obtain ⟨vn, hvn, hmem⟩ := prove_claim_12 n m clauses hm huniq i S hS
      refine ⟨Sum.inl (i, vn), hmem, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvn
      rcases hvn with rfl | rfl | rfl | rfl <;> simp [part]
    · obtain ⟨h67, _⟩ := prove_claim_13 n m clauses hm huniq j S hS
      rcases h67 with h | h
      · exact ⟨Sum.inr (j, .c6), h, by simp [part]⟩
      · exact ⟨Sum.inr (j, .c7), h, by simp [part]⟩
    · obtain ⟨_, h910⟩ := prove_claim_13 n m clauses hm huniq j S hS
      rcases h910 with h | h
      · exact ⟨Sum.inr (j, .c9), h, by simp [part]⟩
      · exact ⟨Sum.inr (j, .c10), h, by simp [part]⟩
  let g : Idx → S := fun idx => ⟨(hpick idx).choose, (hpick idx).choose_spec.1⟩
  let tag : SatVert n m → Option Idx
    | Sum.inl (i, .a1) | Sum.inl (i, .a2) | Sum.inl (i, .b1) | Sum.inl (i, .b2) => some (Sum.inl i)
    | Sum.inr (j, .c6) | Sum.inr (j, .c7) => some (Sum.inr (Sum.inl j))
    | Sum.inr (j, .c9) | Sum.inr (j, .c10) => some (Sum.inr (Sum.inr j))
    | _ => none
  have htag : ∀ idx w, w ∈ part idx → tag w = some idx := by
    intro idx w hw
    rcases idx with i | j | j <;> simp only [part, Finset.mem_insert, Finset.mem_singleton] at hw
    · rcases hw with rfl | rfl | rfl | rfl <;> rfl
    · rcases hw with rfl | rfl <;> rfl
    · rcases hw with rfl | rfl <;> rfl
  have hg_inj : Function.Injective g := fun x₁ x₂ heq => by
    have hval : (g x₁).1 = (g x₂).1 := congrArg Subtype.val heq
    have h1 := htag x₁ (g x₁).1 (hpick x₁).choose_spec.2
    have h2 := htag x₂ (g x₂).1 (hpick x₂).choose_spec.2
    rw [hval] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hle := Fintype.card_le_of_injective g hg_inj
  simp only [Idx, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hle
  omega

/-! Helper walk / distance lemmas for satGraph (for Lemmas 16 & 17) -/

lemma satGraph_dist_le_of_adj {n m : ℕ} {clauses : Fin m → Fin 3 → Fin n × Bool}
    {u v : SatVert n m} (h : (satGraph clauses).Adj u v) : (satGraph clauses).dist u v ≤ 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]

lemma satGraph_dist_ge_two {n m : ℕ} {clauses : Fin m → Fin 3 → Fin n × Bool}
    (hm : 1 ≤ m) {u v : SatVert n m} (hne : u ≠ v) (hnadj : ¬ (satGraph clauses).Adj u v) :
    2 ≤ (satGraph clauses).dist u v := by
  have hconn := satGraph_connected clauses hm
  have hpos := hconn.pos_dist_of_ne hne
  have hne1 : (satGraph clauses).dist u v ≠ 1 := fun h => hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega

lemma satGraph_dist_ge_three {n m : ℕ} {clauses : Fin m → Fin 3 → Fin n × Bool}
    (hm : 1 ≤ m) {u v : SatVert n m} (hne : u ≠ v) (hnadj : ¬ (satGraph clauses).Adj u v)
    (hno2 : ∀ z, (satGraph clauses).Adj u z → ¬ (satGraph clauses).Adj z v) :
    3 ≤ (satGraph clauses).dist u v := by
  have hconn := satGraph_connected clauses hm
  have h2 := satGraph_dist_ge_two hm hne hnadj
  by_contra hlt; push Not at hlt
  have hd2 : (satGraph clauses).dist u v = 2 := by omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [hd2] at hp
  cases p with
  | nil => simp at hp
  | cons h1 q =>
    cases q with
    | nil => simp at hp
    | cons h2 r =>
      cases r with
      | nil => exact hno2 _ h1 h2
      | cons _ _ => simp at hp

/-- Lemma 17 -/
def claim_16 : Prop :=
  ∀ (n m : ℕ) (clauses : Fin m → Fin 3 → Fin n × Bool),
    1 ≤ m → (∀ j, Function.Injective (fun k : Fin 3 => (clauses j k).1)) →
    edgeMetricDim (satGraph clauses) = 2 * m + n → isThreeSatSatisfiable clauses

theorem prove_claim_16 : claim_16 := by
  classical
  intro n m clauses hm huniq hed
  let G := satGraph clauses
  have hconn := satGraph_connected clauses hm
  obtain ⟨S, hSgen, hScard⟩ := exists_edgeMetricBasis hconn
  rw [hed] at hScard
  let Idx := Fin n ⊕ Fin m ⊕ Fin m
  let part : Idx → Finset (SatVert n m)
    | Sum.inl i => {Sum.inl (i, .a1), Sum.inl (i, .a2), Sum.inl (i, .b1), Sum.inl (i, .b2)}
    | Sum.inr (Sum.inl j) => {Sum.inr (j, .c6), Sum.inr (j, .c7)}
    | Sum.inr (Sum.inr j) => {Sum.inr (j, .c9), Sum.inr (j, .c10)}
  have hpick : ∀ idx : Idx, ∃ w ∈ S, w ∈ part idx := by
    rintro (i | j | j)
    · obtain ⟨vn, hvn, hmem⟩ := prove_claim_12 n m clauses hm huniq i S hSgen
      refine ⟨Sum.inl (i, vn), hmem, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvn
      rcases hvn with rfl | rfl | rfl | rfl <;> simp [part]
    · obtain ⟨h67, _⟩ := prove_claim_13 n m clauses hm huniq j S hSgen
      rcases h67 with h | h
      · exact ⟨Sum.inr (j, .c6), h, by simp [part]⟩
      · exact ⟨Sum.inr (j, .c7), h, by simp [part]⟩
    · obtain ⟨_, h910⟩ := prove_claim_13 n m clauses hm huniq j S hSgen
      rcases h910 with h | h
      · exact ⟨Sum.inr (j, .c9), h, by simp [part]⟩
      · exact ⟨Sum.inr (j, .c10), h, by simp [part]⟩
  let g : Idx → S := fun idx => ⟨(hpick idx).choose, (hpick idx).choose_spec.1⟩
  let tag : SatVert n m → Option Idx
    | Sum.inl (i, .a1) | Sum.inl (i, .a2) | Sum.inl (i, .b1) | Sum.inl (i, .b2) => some (Sum.inl i)
    | Sum.inr (j, .c6) | Sum.inr (j, .c7) => some (Sum.inr (Sum.inl j))
    | Sum.inr (j, .c9) | Sum.inr (j, .c10) => some (Sum.inr (Sum.inr j))
    | _ => none
  have htag : ∀ idx w, w ∈ part idx → tag w = some idx := by
    intro idx w hw
    rcases idx with i | j | j <;> simp only [part, Finset.mem_insert, Finset.mem_singleton] at hw
    · rcases hw with rfl | rfl | rfl | rfl <;> rfl
    · rcases hw with rfl | rfl <;> rfl
    · rcases hw with rfl | rfl <;> rfl
  have hg_inj : Function.Injective g := fun x₁ x₂ heq => by
    have hval : (g x₁).1 = (g x₂).1 := congrArg Subtype.val heq
    have h1 := htag x₁ (g x₁).1 (hpick x₁).choose_spec.2
    have h2 := htag x₂ (g x₂).1 (hpick x₂).choose_spec.2
    rw [hval] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hcard_eq : Fintype.card Idx = Fintype.card S := by
    simp only [Idx, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hScard]; omega
  have hg_surj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩ |>.2
  -- Define truth assignment t(i) = true iff g(inl i) in {a1, a2}
  let t : Fin n → Bool := fun i =>
    decide ((g (Sum.inl i)).1 = Sum.inl (i, .a1) ∨ (g (Sum.inl i)).1 = Sum.inl (i, .a2))
  refine ⟨t, fun j => ?_⟩
  -- Edges e1 = s(c_j^1, c_j^2) and e2 = s(c_j^2, c_j^4)
  have he1 : s((Sum.inr (j, SatClauseNode.c1) : SatVert n m), Sum.inr (j, .c2)) ∈ G.edgeSet := Or.inl ⟨rfl, trivial⟩
  have he2 : s((Sum.inr (j, SatClauseNode.c2) : SatVert n m), Sum.inr (j, .c4)) ∈ G.edgeSet := Or.inl ⟨rfl, trivial⟩
  have hene : s((Sum.inr (j, SatClauseNode.c1) : SatVert n m), Sum.inr (j, .c2)) ≠
              s(Sum.inr (j, .c2), Sum.inr (j, .c4)) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  obtain ⟨w, hwS, hdw⟩ := hSgen.2 _ he1 _ he2 hene
  obtain ⟨idx, hidx⟩ := hg_surj ⟨w, hwS⟩
  have hw_part : w ∈ part idx := by
    have := (hpick idx).choose_spec.2
    change (g idx).1 ∈ part idx at this
    rwa [hidx] at this
  have hdw' : min (G.dist (Sum.inr (j, .c1)) w) (G.dist (Sum.inr (j, .c2)) w) ≠
              min (G.dist (Sum.inr (j, .c2)) w) (G.dist (Sum.inr (j, .c4)) w) := by
    simpa only [edgeDist_mk] using hdw
  -- Every non-satisfying vertex in part idx gives equal distance to e1 and e2
  have hc2_adj_c5 : ∀ k : Fin m, G.Adj (Sum.inr (k, .c5)) (Sum.inr (k, .c2)) := fun _ => Or.inl ⟨rfl, trivial⟩
  have hc5_adj_67 : ∀ k : Fin m, ∀ x : SatClauseNode, (x = .c6 ∨ x = .c7) →
      G.Adj (Sum.inr (k, x)) (Sum.inr (k, .c5)) := fun _ _ h => by rcases h with rfl | rfl <;> exact Or.inl ⟨rfl, trivial⟩
  have hc3_adj_8 : ∀ k : Fin m, G.Adj (Sum.inr (k, .c8)) (Sum.inr (k, .c3)) := fun _ => Or.inl ⟨rfl, trivial⟩
  have hc8_adj_910 : ∀ k : Fin m, ∀ x : SatClauseNode, (x = .c9 ∨ x = .c10) →
      G.Adj (Sum.inr (k, x)) (Sum.inr (k, .c8)) := fun _ _ h => by rcases h with rfl | rfl <;> exact Or.inl ⟨rfl, trivial⟩
  -- Key helper: dist from c6/c7 in clause k to c_j^1, c_j^2, c_j^4
  rcases idx with i | k | k
  · -- w in {a_i^1, a_i^2, b_i^1, b_i^2}
    have hgi : (g (Sum.inl i)).1 = w := congrArg Subtype.val hidx
    have hw_a_or_b : (w = Sum.inl (i, .a1) ∨ w = Sum.inl (i, .a2)) ∨
                     (w = Sum.inl (i, .b1) ∨ w = Sum.inl (i, .b2)) := by
      simp only [part, Finset.mem_insert, Finset.mem_singleton] at hw_part
      rcases hw_part with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hti : t i = true ↔ (w = Sum.inl (i, .a1) ∨ w = Sum.inl (i, .a2)) := by
      simp [t, hgi]
    have hge2 : ∀ cn : SatClauseNode, 2 ≤ G.dist (Sum.inr (j, cn)) w := by
      intro cn
      apply satGraph_dist_ge_two hm
      · rcases hw_a_or_b with (rfl | rfl) | (rfl | rfl) <;> simp
      · rcases hw_a_or_b with (rfl | rfl) | (rfl | rfl) <;>
        · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
    -- If G.dist (Sum.inr (j, .c2)) w <= 2, then both mins equal 2!
    have hnot_le2 : ¬ G.dist (Sum.inr (j, .c2)) w ≤ 2 := by
      intro hle2
      have h1 := hge2 .c1
      have h2 := hge2 .c2
      have h4 := hge2 .c4
      apply hdw'; omega
    -- Check the 3 possibilities for i in clause j
    by_cases hocc : clauseOccurs clauses j i
    · obtain ⟨k, hk⟩ := hocc
      cases hpol : (clauses j k).2
      · -- Negative literal: T_i - c_j^2, F_i - c_j^1
        have hneg : clauseOccursNeg clauses j i := ⟨k, Prod.ext hk hpol⟩
        have hTc2 : G.Adj (Sum.inr (j, .c2)) (Sum.inl (i, .T)) := Or.inr (Or.inl ⟨hneg, Or.inl ⟨rfl, rfl⟩⟩)
        have hTa1 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a1)) := ⟨rfl, trivial⟩
        have hTa2 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a2)) := ⟨rfl, trivial⟩
        rcases hw_a_or_b with (rfl | rfl) | hwb
        · exfalso; apply hnot_le2
          exact SimpleGraph.dist_le (Walk.cons hTc2 (Walk.cons hTa1 Walk.nil))
        · exfalso; apply hnot_le2
          exact SimpleGraph.dist_le (Walk.cons hTc2 (Walk.cons hTa2 Walk.nil))
        · refine ⟨k, ?_⟩
          rw [hk, hpol]
          cases htv : t i
          · rfl
          · exfalso
            have ha := hti.mp htv
            rcases hwb with rfl | rfl <;> rcases ha with h | h <;> cases h
      · -- Positive literal: T_i - c_j^1, F_i - c_j^2
        have hpos : clauseOccursPos clauses j i := ⟨k, Prod.ext hk hpol⟩
        have hFc2 : G.Adj (Sum.inr (j, .c2)) (Sum.inl (i, .F)) := Or.inl ⟨hpos, Or.inr ⟨rfl, rfl⟩⟩
        have hFb1 : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, .b1)) := ⟨rfl, trivial⟩
        have hFb2 : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, .b2)) := ⟨rfl, trivial⟩
        rcases hw_a_or_b with hwa | (rfl | rfl)
        · refine ⟨k, ?_⟩
          rw [hk, hpol]
          exact hti.mpr hwa
        · exfalso; apply hnot_le2
          exact SimpleGraph.dist_le (Walk.cons hFc2 (Walk.cons hFb1 Walk.nil))
        · exfalso; apply hnot_le2
          exact SimpleGraph.dist_le (Walk.cons hFc2 (Walk.cons hFb2 Walk.nil))
    · -- i does NOT occur in clause j: neutralizing edge T_i - c_j^2
      exfalso
      have hTc2 : G.Adj (Sum.inr (j, .c2)) (Sum.inl (i, .T)) := Or.inr (Or.inr ⟨hocc, rfl, rfl⟩)
      have hTa1 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a1)) := ⟨rfl, trivial⟩
      have hTa2 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a2)) := ⟨rfl, trivial⟩
      have ha1b1 : G.Adj (Sum.inl (i, .a1)) (Sum.inl (i, .b1)) := ⟨rfl, trivial⟩
      have ha2b2 : G.Adj (Sum.inl (i, .a2)) (Sum.inl (i, .b2)) := ⟨rfl, trivial⟩
      rcases hw_a_or_b with (rfl | rfl) | (rfl | rfl)
      · exact hnot_le2 (SimpleGraph.dist_le (Walk.cons hTc2 (Walk.cons hTa1 Walk.nil)))
      · exact hnot_le2 (SimpleGraph.dist_le (Walk.cons hTc2 (Walk.cons hTa2 Walk.nil)))
      · -- w = b_i^1: d(c_j^2, b_i^1) <= 3, and d(c_j^1, b_i^1) >= 3 and d(c_j^4, b_i^1) >= 3
        have hle3 : G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .b1)) ≤ 3 :=
          SimpleGraph.dist_le (Walk.cons hTc2 (Walk.cons hTa1 (Walk.cons ha1b1 Walk.nil)))
        have hge3_1 : 3 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, .b1)) := by
          apply satGraph_dist_ge_three hm (by simp)
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
          · intro z hz1 hz2
            rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
            · rcases hz2 with ⟨hi', hadj⟩; subst i'
              have hvn : vn = .a1 ∨ vn = .F := by cases vn <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hadj
              rcases hvn with rfl | rfl
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨hn, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, h, _⟩
                · cases h
                · cases h
                · cases h
                · exact hocc ((clauseOccurs_iff clauses j i).mpr (Or.inr hn))
                · cases h
            · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
        have hge3_4 : 3 ≤ G.dist (Sum.inr (j, .c4)) (Sum.inl (i, .b1)) := by
          apply satGraph_dist_ge_three hm (by simp)
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
          · intro z hz1 hz2
            rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
            · rcases hz1 with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
            · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
        have hge2_2 := hge2 .c2
        have hge3_2 : 3 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .b1)) := by omega
        apply hdw'; omega
      · -- w = b_i^2: identical
        have hle3 : G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .b2)) ≤ 3 :=
          SimpleGraph.dist_le (Walk.cons hTc2 (Walk.cons hTa2 (Walk.cons ha2b2 Walk.nil)))
        have hge3_1 : 3 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, .b2)) := by
          apply satGraph_dist_ge_three hm (by simp)
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
          · intro z hz1 hz2
            rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
            · rcases hz2 with ⟨hi', hadj⟩; subst i'
              have hvn : vn = .a2 ∨ vn = .F := by cases vn <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hadj
              rcases hvn with rfl | rfl
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨hn, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, h, _⟩
                · cases h
                · cases h
                · cases h
                · exact hocc ((clauseOccurs_iff clauses j i).mpr (Or.inr hn))
                · cases h
            · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
        have hge3_4 : 3 ≤ G.dist (Sum.inr (j, .c4)) (Sum.inl (i, .b2)) := by
          apply satGraph_dist_ge_three hm (by simp)
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
          · intro z hz1 hz2
            rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
            · rcases hz1 with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
            · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
        have hge2_2 := hge2 .c2
        have hge3_2 : 3 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .b2)) := by omega
        apply hdw'; omega
  · -- w in {c_k^6, c_k^7}
    exfalso
    simp only [part, Finset.mem_insert, Finset.mem_singleton] at hw_part
    have hex_x : ∃ x : SatClauseNode, (x = .c6 ∨ x = .c7) ∧ w = Sum.inr (k, x) := by
      rcases hw_part with h | h
      · exact ⟨.c6, Or.inl rfl, h⟩
      · exact ⟨.c7, Or.inr rfl, h⟩
    obtain ⟨x, hx, rfl⟩ := hex_x
    -- Walk lower bound from (k, x) to any u outside {(k, x), (k, c5), (k, c6), (k, c7)}:
    -- every walk from (k, x) to u has length >= 2 + d((k, c2), u)
    have h67_ge : ∀ u : SatVert n m,
        u ≠ Sum.inr (k, .c5) → u ≠ Sum.inr (k, .c6) → u ≠ Sum.inr (k, .c7) →
        G.dist (Sum.inr (k, .c2)) u + 2 ≤ G.dist (Sum.inr (k, x)) u := by
      intro u hu5 hu6 hu7
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (Sum.inr (k, x)) u
      rw [← hp]
      have hstep_from_67 : ∀ (y : SatClauseNode) (z : SatVert n m),
          (y = .c6 ∨ y = .c7) → G.Adj (Sum.inr (k, y)) z → z = Sum.inr (k, .c5) := by
        intro y z hy hz
        rcases z with ⟨i, vn⟩ | ⟨k', cn⟩
        · rcases hy with rfl | rfl <;> rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz with ⟨rfl, hadj⟩ | ⟨_, h, _⟩
          · rcases hy with rfl | rfl <;> cases cn <;> first | rfl | cases hadj
          · rcases hy with rfl | rfl <;> cases h
      have hstep_from_5 : ∀ z : SatVert n m, G.Adj (Sum.inr (k, .c5)) z →
          z = Sum.inr (k, .c2) ∨ z = Sum.inr (k, .c6) ∨ z = Sum.inr (k, .c7) := by
        intro z hz
        rcases z with ⟨i, vn⟩ | ⟨k', cn⟩
        · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz with ⟨rfl, hadj⟩ | ⟨_, h, _⟩
          · cases cn <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | cases hadj
          · cases h
      -- Strong induction on walk length for any walk starting at (k, c6) or (k, c7)
      have hwalk : ∀ (L : ℕ) (y : SatClauseNode) (q : G.Walk (Sum.inr (k, y)) u),
          (y = .c6 ∨ y = .c7) → q.length = L → G.dist (Sum.inr (k, .c2)) u + 2 ≤ L := by
        intro L
        induction L using Nat.strongRecOn with
        | ind L ih =>
          intro y q hy hqL
          cases q with
          | nil => rcases hy with rfl | rfl; exact False.elim (hu6 rfl); exact False.elim (hu7 rfl)
          | cons h1 r =>
            have h1' := hstep_from_67 y _ hy h1; subst h1'
            cases r with
            | nil => exact False.elim (hu5 rfl)
            | cons h2 r' =>
              simp only [SimpleGraph.Walk.length_cons] at hqL
              rcases hstep_from_5 _ h2 with rfl | rfl | rfl
              · have := SimpleGraph.dist_le r'; omega
              · have := ih r'.length (by omega) .c6 r' (Or.inl rfl) rfl; omega
              · have := ih r'.length (by omega) .c7 r' (Or.inr rfl) rfl; omega
      exact hwalk p.length x p hx rfl
    have h67_le : ∀ u : SatVert n m, G.dist (Sum.inr (k, x)) u ≤ G.dist (Sum.inr (k, .c2)) u + 2 := by
      intro u
      have h1 := ((hc5_adj_67 k x hx).reachable.trans (hc2_adj_c5 k).reachable).dist_triangle_left u
      have h2 : G.dist (Sum.inr (k, x)) (Sum.inr (k, .c2)) ≤ 2 :=
        SimpleGraph.dist_le (Walk.cons (hc5_adj_67 k x hx) (Walk.cons (hc2_adj_c5 k) Walk.nil))
      omega
    have heq_c1 : G.dist (Sum.inr (j, .c1)) (Sum.inr (k, x)) = G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c1)) + 2 := by
      rw [G.dist_comm]; exact le_antisymm (h67_le _) (h67_ge _ (by simp) (by simp) (by simp))
    have heq_c2 : G.dist (Sum.inr (j, .c2)) (Sum.inr (k, x)) = G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c2)) + 2 := by
      rw [G.dist_comm]; exact le_antisymm (h67_le _) (h67_ge _ (by simp) (by simp) (by simp))
    have heq_c4 : G.dist (Sum.inr (j, .c4)) (Sum.inr (k, x)) = G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c4)) + 2 := by
      rw [G.dist_comm]; exact le_antisymm (h67_le _) (h67_ge _ (by simp) (by simp) (by simp))
    rw [heq_c1, heq_c2, heq_c4] at hdw'
    by_cases hjk : k = j
    · subst hjk
      have h0 : G.dist (Sum.inr (k, .c2)) (Sum.inr (k, .c2)) = 0 := G.dist_self
      omega
    · have h1 : G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c2)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨hjk, rfl, rfl⟩)
      have hge1_1 : 1 ≤ G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c1)) :=
        hconn.pos_dist_of_ne (by simp)
      have hge1_4 : 1 ≤ G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c4)) :=
        hconn.pos_dist_of_ne (by simp)
      apply hdw'; omega
  · -- w in {c_k^9, c_k^10}
    exfalso
    simp only [part, Finset.mem_insert, Finset.mem_singleton] at hw_part
    have hex_x : ∃ x : SatClauseNode, (x = .c9 ∨ x = .c10) ∧ w = Sum.inr (k, x) := by
      rcases hw_part with h | h
      · exact ⟨.c9, Or.inl rfl, h⟩
      · exact ⟨.c10, Or.inr rfl, h⟩
    obtain ⟨x, hx, rfl⟩ := hex_x
    -- Walk lower bound from (k, c9/c10): any walk to u outside {c9, c10, c8, c3, c4}
    -- reaches c1 in >= 3 steps or c2 in >= 4 steps!
    have h910_walk : ∀ (u : SatVert n m),
        u ≠ Sum.inr (k, .c9) → u ≠ Sum.inr (k, .c10) → u ≠ Sum.inr (k, .c8) →
        u ≠ Sum.inr (k, .c3) → u ≠ Sum.inr (k, .c4) →
        min (G.dist (Sum.inr (k, .c1)) u + 3) (G.dist (Sum.inr (k, .c2)) u + 4) ≤
          G.dist (Sum.inr (k, x)) u := by
      intro u hu9 hu10 hu8 hu3 hu4
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (Sum.inr (k, x)) u
      rw [← hp]
      -- Potential function phi on {c9,c10,c8,c3,c4,c1,c2}: dist from x within Y_k
      let phi : SatVert n m → ℕ := fun z =>
        if z = Sum.inr (k, .c9) ∨ z = Sum.inr (k, .c10) then 0
        else if z = Sum.inr (k, .c8) then 1
        else if z = Sum.inr (k, .c3) then 2
        else if z = Sum.inr (k, .c4) then 3
        else if z = Sum.inr (k, .c1) then 3
        else 4
      have hphi_x : phi (Sum.inr (k, x)) = 0 := by rcases hx with rfl | rfl <;> simp [phi]
      -- Every walk starting at a vertex in {c9, c10, c8, c3, c4} to u must leave the set via c1 or c2
      let inner : SatVert n m → Prop := fun z =>
        z = Sum.inr (k, .c9) ∨ z = Sum.inr (k, .c10) ∨ z = Sum.inr (k, .c8) ∨
        z = Sum.inr (k, .c3) ∨ z = Sum.inr (k, .c4)
      have hstep : ∀ a b, inner a → G.Adj a b →
          (inner b ∧ phi b ≤ phi a + 1) ∨
          (b = Sum.inr (k, .c1) ∧ 3 ≤ phi a + 1) ∨
          (b = Sum.inr (k, .c2) ∧ 4 ≤ phi a + 1) := by
        intro a b ha hab
        rcases ha with rfl | rfl | rfl | rfl | rfl
        all_goals rcases b with ⟨i', vn⟩ | ⟨k', cn⟩
        all_goals try (rcases hab with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h)
        all_goals rcases hab with ⟨hk', hadj⟩ | ⟨_, h, _⟩
        all_goals try cases h
        all_goals subst k'
        all_goals cases cn <;> solve
          | exact False.elim hadj
          | (left; constructor <;> [simp [inner]; (simp [phi]; try omega)])
          | (right; left; constructor <;> [rfl; (simp [phi]; try omega)])
          | (right; right; constructor <;> [rfl; (simp [phi]; try omega)])
      have hwalk_ind : ∀ (L : ℕ) (a : SatVert n m) (q : G.Walk a u), q.length = L → inner a →
          min (G.dist (Sum.inr (k, .c1)) u + 3) (G.dist (Sum.inr (k, .c2)) u + 4) ≤ phi a + L := by
        intro L
        induction L with
        | zero =>
          intro a q hL ha
          cases q with
          | nil =>
            exfalso; rcases ha with rfl | rfl | rfl | rfl | rfl
            · exact hu9 rfl
            · exact hu10 rfl
            · exact hu8 rfl
            · exact hu3 rfl
            · exact hu4 rfl
          | cons _ _ => simp at hL
        | succ L ih =>
          intro a q hL ha
          cases q with
          | nil => simp at hL
          | cons hab r =>
            simp only [SimpleGraph.Walk.length_cons] at hL
            rcases hstep _ _ ha hab with ⟨hb, hphi⟩ | ⟨rfl, hphi⟩ | ⟨rfl, hphi⟩
            · have := ih _ r (by omega) hb; omega
            · have := SimpleGraph.dist_le r; omega
            · have := SimpleGraph.dist_le r; omega
      have := hwalk_ind p.length (Sum.inr (k, x)) p rfl (by rcases hx with rfl | rfl <;> simp [inner])
      rw [hphi_x] at this; omega
    have hc3_c1 : G.Adj (Sum.inr (k, .c3)) (Sum.inr (k, .c1)) := Or.inl ⟨rfl, trivial⟩
    have hc3_c4 : G.Adj (Sum.inr (k, .c3)) (Sum.inr (k, .c4)) := Or.inl ⟨rfl, trivial⟩
    have hc4_c2 : G.Adj (Sum.inr (k, .c4)) (Sum.inr (k, .c2)) := Or.inl ⟨rfl, trivial⟩
    by_cases hjk : k = j
    · subst hjk
      -- d(c_k^1, x) = 3, d(c_k^4, x) = 3, d(c_k^2, x) = 4
      have h1_le : G.dist (Sum.inr (k, .c1)) (Sum.inr (k, x)) ≤ 3 := by
        rw [G.dist_comm]
        exact SimpleGraph.dist_le (Walk.cons (hc8_adj_910 k x hx) (Walk.cons (hc3_adj_8 k) (Walk.cons hc3_c1 Walk.nil)))
      have h4_le : G.dist (Sum.inr (k, .c4)) (Sum.inr (k, x)) ≤ 3 := by
        rw [G.dist_comm]
        exact SimpleGraph.dist_le (Walk.cons (hc8_adj_910 k x hx) (Walk.cons (hc3_adj_8 k) (Walk.cons hc3_c4 Walk.nil)))
      have h1_ge : 3 ≤ G.dist (Sum.inr (k, .c1)) (Sum.inr (k, x)) := by
        rw [G.dist_comm]
        have := h910_walk (Sum.inr (k, .c1)) (by simp) (by simp) (by simp) (by simp) (by simp)
        omega
      have h2_ge : 4 ≤ G.dist (Sum.inr (k, .c2)) (Sum.inr (k, x)) := by
        rw [G.dist_comm]
        have := h910_walk (Sum.inr (k, .c2)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h12 : 1 ≤ G.dist (Sum.inr (k, .c1)) (Sum.inr (k, .c2)) := hconn.pos_dist_of_ne (by simp)
        omega
      have h4_ge : 3 ≤ G.dist (Sum.inr (k, .c4)) (Sum.inr (k, x)) := by
        rw [G.dist_comm]
        apply satGraph_dist_ge_three hm (by rcases hx with rfl | rfl <;> simp)
        · rcases hx with rfl | rfl <;> rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h
        · intro z hz1 hz2
          rcases z with ⟨i', vn⟩ | ⟨k', cn⟩
          · rcases hx with rfl | rfl <;> rcases hz1 with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
          · rcases hz1 with ⟨rfl, h1⟩ | ⟨_, h, _⟩
            · have hcn : cn = .c8 := by rcases hx with rfl | rfl <;> cases cn <;> first | rfl | cases h1
              subst hcn
              rcases hz2 with ⟨_, h2⟩ | ⟨_, h, _⟩
              · cases h2
              · cases h
            · rcases hx with rfl | rfl <;> cases h
      apply hdw'; omega
    · -- k != j: d(c_j^2, x) = 5, d(c_j^1, x) >= 5, d(c_j^4, x) >= 5
      have h2_le : G.dist (Sum.inr (j, .c2)) (Sum.inr (k, x)) ≤ 5 := by
        rw [G.dist_comm]
        have hk2j2 : G.Adj (Sum.inr (k, .c2)) (Sum.inr (j, .c2)) := Or.inr ⟨hjk, rfl, rfl⟩
        exact SimpleGraph.dist_le (Walk.cons (hc8_adj_910 k x hx) (Walk.cons (hc3_adj_8 k)
          (Walk.cons hc3_c4 (Walk.cons hc4_c2 (Walk.cons hk2j2 Walk.nil)))))
      have h2_ge : 5 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inr (k, x)) := by
        rw [G.dist_comm]
        have := h910_walk (Sum.inr (j, .c2)) (by simp [hjk]) (by simp [hjk]) (by simp [hjk]) (by simp [hjk]) (by simp [hjk])
        have h1_2 : 2 ≤ G.dist (Sum.inr (k, .c1)) (Sum.inr (j, .c2)) := by
          apply satGraph_dist_ge_two hm (by simp [hjk])
          rintro (⟨h, _⟩ | ⟨_, h, _⟩)
          · exact hjk h
          · cases h
        have h2_1 : 1 ≤ G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c2)) := hconn.pos_dist_of_ne (by simp [hjk])
        omega
      have h1_ge : 5 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inr (k, x)) := by
        rw [G.dist_comm]
        have := h910_walk (Sum.inr (j, .c1)) (by simp [hjk]) (by simp [hjk]) (by simp [hjk]) (by simp [hjk]) (by simp [hjk])
        have h1_2 : 2 ≤ G.dist (Sum.inr (k, .c1)) (Sum.inr (j, .c1)) := by
          apply satGraph_dist_ge_two hm (by simp [hjk])
          rintro (⟨h, _⟩ | ⟨_, h, _⟩)
          · exact hjk h
          · cases h
        have h2_1 : 1 ≤ G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c1)) := hconn.pos_dist_of_ne (by simp [hjk])
        omega
      have h4_ge : 5 ≤ G.dist (Sum.inr (j, .c4)) (Sum.inr (k, x)) := by
        rw [G.dist_comm]
        have hjk' : j ≠ k := Ne.symm hjk
        have := h910_walk (Sum.inr (j, .c4)) (by simp) (by simp) (by simp) (by simp) (by simp [hjk'])
        have h1_2 : 2 ≤ G.dist (Sum.inr (k, .c1)) (Sum.inr (j, .c4)) := by
          apply satGraph_dist_ge_two hm (by simp [hjk])
          rintro (⟨h, _⟩ | ⟨_, h, _⟩)
          · exact hjk h
          · cases h
        have h2_1 : 1 ≤ G.dist (Sum.inr (k, .c2)) (Sum.inr (j, .c4)) := hconn.pos_dist_of_ne (by simp [hjk])
        omega
      apply hdw'; omega

/-! Reusable distance characterizations for satGraph (used in Lemma 16) -/

lemma satGraph_c6_dist_eq {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (hm : 1 ≤ m)
    (j : Fin m) (u : SatVert n m)
    (hu5 : u ≠ Sum.inr (j, .c5)) (hu6 : u ≠ Sum.inr (j, .c6)) (hu7 : u ≠ Sum.inr (j, .c7)) :
    (satGraph clauses).dist (Sum.inr (j, .c6)) u = (satGraph clauses).dist (Sum.inr (j, .c2)) u + 2 := by
  set G := satGraph clauses
  have hconn := satGraph_connected clauses hm
  have h65 : G.Adj (Sum.inr (j, .c6)) (Sum.inr (j, .c5)) := Or.inl ⟨rfl, trivial⟩
  have h52 : G.Adj (Sum.inr (j, .c5)) (Sum.inr (j, .c2)) := Or.inl ⟨rfl, trivial⟩
  apply le_antisymm
  · have h1 := (h65.reachable.trans h52.reachable).dist_triangle_left u
    have h2 : G.dist (Sum.inr (j, .c6)) (Sum.inr (j, .c2)) ≤ 2 :=
      SimpleGraph.dist_le (Walk.cons h65 (Walk.cons h52 Walk.nil))
    omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (Sum.inr (j, .c6)) u
    rw [← hp]
    have h67_step : ∀ (y : SatClauseNode) (z : SatVert n m),
        (y = .c6 ∨ y = .c7) → G.Adj (Sum.inr (j, y)) z → z = Sum.inr (j, .c5) := by
      intro y z hy hz
      rcases z with ⟨i, vn⟩ | ⟨j', cn⟩
      · rcases hy with rfl | rfl <;> rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
      · rcases hz with ⟨rfl, hadj⟩ | ⟨_, h, _⟩
        · rcases hy with rfl | rfl <;> cases cn <;> first | rfl | cases hadj
        · rcases hy with rfl | rfl <;> cases h
    have h5_step : ∀ z : SatVert n m, G.Adj (Sum.inr (j, .c5)) z →
        z = Sum.inr (j, .c2) ∨ z = Sum.inr (j, .c6) ∨ z = Sum.inr (j, .c7) := by
      intro z hz
      rcases z with ⟨i, vn⟩ | ⟨j', cn⟩
      · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
      · rcases hz with ⟨rfl, hadj⟩ | ⟨_, h, _⟩
        · cases cn <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | cases hadj
        · cases h
    have hwalk : ∀ (L : ℕ) (y : SatClauseNode) (q : G.Walk (Sum.inr (j, y)) u),
        (y = .c6 ∨ y = .c7) → q.length = L → G.dist (Sum.inr (j, .c2)) u + 2 ≤ L := by
      intro L
      induction L using Nat.strongRecOn with
      | ind L ih =>
        intro y q hy hqL
        cases q with
        | nil => rcases hy with rfl | rfl; exact False.elim (hu6 rfl); exact False.elim (hu7 rfl)
        | cons h1 r =>
          have h1' := h67_step y _ hy h1; subst h1'
          cases r with
          | nil => exact False.elim (hu5 rfl)
          | cons h2 r' =>
            simp only [SimpleGraph.Walk.length_cons] at hqL
            rcases h5_step _ h2 with rfl | rfl | rfl
            · have := SimpleGraph.dist_le r'; omega
            · have := ih r'.length (by omega) .c6 r' (Or.inl rfl) rfl; omega
            · have := ih r'.length (by omega) .c7 r' (Or.inr rfl) rfl; omega
    exact hwalk p.length .c6 p (Or.inl rfl) rfl

lemma satGraph_c9_dist_ge {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (hm : 1 ≤ m)
    (j : Fin m) (u : SatVert n m)
    (hu9 : u ≠ Sum.inr (j, .c9)) (hu10 : u ≠ Sum.inr (j, .c10)) (hu8 : u ≠ Sum.inr (j, .c8))
    (hu3 : u ≠ Sum.inr (j, .c3)) (hu4 : u ≠ Sum.inr (j, .c4)) :
    min ((satGraph clauses).dist (Sum.inr (j, .c1)) u + 3)
        ((satGraph clauses).dist (Sum.inr (j, .c2)) u + 4) ≤
      (satGraph clauses).dist (Sum.inr (j, .c9)) u := by
  classical
  set G := satGraph clauses
  have hconn := satGraph_connected clauses hm
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (Sum.inr (j, .c9)) u
  rw [← hp]
  let phi : SatVert n m → ℕ := fun z =>
    if z = Sum.inr (j, .c9) ∨ z = Sum.inr (j, .c10) then 0
    else if z = Sum.inr (j, .c8) then 1
    else if z = Sum.inr (j, .c3) then 2
    else if z = Sum.inr (j, .c4) then 3
    else if z = Sum.inr (j, .c1) then 3
    else 4
  let inner : SatVert n m → Prop := fun z =>
    z = Sum.inr (j, .c9) ∨ z = Sum.inr (j, .c10) ∨ z = Sum.inr (j, .c8) ∨
    z = Sum.inr (j, .c3) ∨ z = Sum.inr (j, .c4)
  have hstep : ∀ a b, inner a → G.Adj a b →
      (inner b ∧ phi b ≤ phi a + 1) ∨
      (b = Sum.inr (j, .c1) ∧ 3 ≤ phi a + 1) ∨
      (b = Sum.inr (j, .c2) ∧ 4 ≤ phi a + 1) := by
    intro a b ha hab
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals rcases b with ⟨i', vn⟩ | ⟨j', cn⟩
    all_goals try (rcases hab with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h)
    all_goals rcases hab with ⟨hj', hadj⟩ | ⟨_, h, _⟩
    all_goals try cases h
    all_goals subst j'
    all_goals cases cn <;> solve
      | exact False.elim hadj
      | (left; constructor <;> [simp [inner]; (simp [phi]; try omega)])
      | (right; left; constructor <;> [rfl; (simp [phi]; try omega)])
      | (right; right; constructor <;> [rfl; (simp [phi]; try omega)])
  have hwalk_ind : ∀ (L : ℕ) (a : SatVert n m) (q : G.Walk a u), q.length = L → inner a →
      min (G.dist (Sum.inr (j, .c1)) u + 3) (G.dist (Sum.inr (j, .c2)) u + 4) ≤ phi a + L := by
    intro L
    induction L with
    | zero =>
      intro a q hL ha
      cases q with
      | nil =>
        exfalso; rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact hu9 rfl
        · exact hu10 rfl
        · exact hu8 rfl
        · exact hu3 rfl
        · exact hu4 rfl
      | cons _ _ => simp at hL
    | succ L ih =>
      intro a q hL ha
      cases q with
      | nil => simp at hL
      | cons hab r =>
        simp only [SimpleGraph.Walk.length_cons] at hL
        rcases hstep _ _ ha hab with ⟨hb, hphi⟩ | ⟨rfl, hphi⟩ | ⟨rfl, hphi⟩
        · have := ih _ r (by omega) hb; omega
        · have := SimpleGraph.dist_le r; omega
        · have := SimpleGraph.dist_le r; omega
  have h0 : phi (Sum.inr (j, .c9)) = 0 := by simp [phi]
  have := hwalk_ind p.length (Sum.inr (j, .c9)) p rfl (by simp [inner])
  rw [h0] at this; omega

lemma satGraph_var_exit_ge {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (hm : 1 ≤ m)
    (i : Fin n) (isA : Bool) (u : SatVert n m) (hu : ∀ vn : SatVarNode, u ≠ Sum.inl (i, vn)) :
    let v0 : SatVarNode := if isA then .a1 else .b1
    let near : SatVarNode := if isA then .T else .F
    let far : SatVarNode := if isA then .F else .T
    min ((satGraph clauses).dist (Sum.inl (i, near)) u + 1)
        ((satGraph clauses).dist (Sum.inl (i, far)) u + 2) ≤
      (satGraph clauses).dist (Sum.inl (i, v0)) u := by
  classical
  let G := satGraph clauses
  have hconn := satGraph_connected clauses hm
  let v0 : SatVarNode := if isA then .a1 else .b1
  let near : SatVarNode := if isA then .T else .F
  let far : SatVarNode := if isA then .F else .T
  let opp : SatVarNode := if isA then .b1 else .a1
  let sNear : SatVarNode := if isA then .a2 else .b2
  let sFar : SatVarNode := if isA then .b2 else .a2
  show min (G.dist (Sum.inl (i, near)) u + 1) (G.dist (Sum.inl (i, far)) u + 2) ≤
    G.dist (Sum.inl (i, v0)) u
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (Sum.inl (i, v0)) u
  rw [← hp]
  let phi : SatVarNode → ℕ := fun vn =>
    if vn = v0 then 0 else if vn = near ∨ vn = opp then 1 else if vn = sNear ∨ vn = far then 2 else 3
  have hstep_in : ∀ vn : SatVarNode, ∀ b : SatVert n m, G.Adj (Sum.inl (i, vn)) b →
      (∃ vn', b = Sum.inl (i, vn') ∧ phi vn' ≤ phi vn + 1) ∨
      (vn = near ∧ 1 ≤ phi vn) ∨ (vn = far ∧ 2 ≤ phi vn) := by
    intro vn b hab
    rcases b with ⟨i', vn'⟩ | ⟨j, cn⟩
    · rcases hab with ⟨hi', hadj⟩; subst i'
      left; refine ⟨vn', rfl, ?_⟩
      cases isA <;> cases vn <;> cases vn' <;> solve
        | exact False.elim hadj
        | (simp [phi, v0, near, far, opp, sNear, sFar]; try omega)
    · rcases hab with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, rfl, _⟩
      all_goals cases isA <;> simp [phi, v0, near, far, opp, sNear, sFar]
  have hwalk_ind : ∀ (L : ℕ) (vn : SatVarNode) (q : G.Walk (Sum.inl (i, vn)) u), q.length = L →
      min (G.dist (Sum.inl (i, near)) u + 1) (G.dist (Sum.inl (i, far)) u + 2) ≤ phi vn + L := by
    intro L
    induction L with
    | zero =>
      intro vn q hL
      cases q with
      | nil => exact False.elim (hu vn rfl)
      | cons _ _ => simp at hL
    | succ L ih =>
      intro vn q hL
      cases q with
      | nil => simp at hL
      | cons hab r =>
        simp only [SimpleGraph.Walk.length_cons] at hL
        rcases hstep_in vn _ hab with ⟨vn', rfl, hphi⟩ | ⟨rfl, hphi⟩ | ⟨rfl, hphi⟩
        · have := ih vn' r (by omega); omega
        · have := SimpleGraph.dist_le (Walk.cons hab r)
          simp only [SimpleGraph.Walk.length_cons] at this; omega
        · have := SimpleGraph.dist_le (Walk.cons hab r)
          simp only [SimpleGraph.Walk.length_cons] at this; omega
  have h0 : phi v0 = 0 := by cases isA <;> simp [phi, v0]
  have := hwalk_ind p.length v0 p rfl
  rw [h0] at this; omega

lemma satGraph_var_dist_ge_of_no_clause {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (hm : 1 ≤ m)
    (i : Fin n) (hno : ∀ j : Fin m, ¬ clauseOccurs clauses j i)
    (j : Fin m) (vn : SatVarNode) :
    let dT : SatVarNode → ℕ := fun x => match x with
      | .T => 0 | .a1 | .a2 => 1 | .b1 | .b2 => 2 | .F => 3
    (satGraph clauses).dist (Sum.inr (j, .c6)) (Sum.inl (i, vn)) = 3 + dT vn := by
  let G := satGraph clauses
  have hconn := satGraph_connected clauses hm
  let dT : SatVarNode → ℕ := fun x => match x with
    | .T => 0 | .a1 | .a2 => 1 | .b1 | .b2 => 2 | .F => 3
  show G.dist (Sum.inr (j, .c6)) (Sum.inl (i, vn)) = 3 + dT vn
  have h65 : G.Adj (Sum.inr (j, .c6)) (Sum.inr (j, .c5)) := Or.inl ⟨rfl, trivial⟩
  have h52 : G.Adj (Sum.inr (j, .c5)) (Sum.inr (j, .c2)) := Or.inl ⟨rfl, trivial⟩
  have h2T : G.Adj (Sum.inr (j, .c2)) (Sum.inl (i, .T)) := Or.inr (Or.inr ⟨hno j, rfl, rfl⟩)
  have hTa1 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a1)) := ⟨rfl, trivial⟩
  have hTa2 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a2)) := ⟨rfl, trivial⟩
  have ha1b1 : G.Adj (Sum.inl (i, .a1)) (Sum.inl (i, .b1)) := ⟨rfl, trivial⟩
  have ha2b2 : G.Adj (Sum.inl (i, .a2)) (Sum.inl (i, .b2)) := ⟨rfl, trivial⟩
  have hb1F : G.Adj (Sum.inl (i, .b1)) (Sum.inl (i, .F)) := ⟨rfl, trivial⟩
  have hle : G.dist (Sum.inr (j, .c6)) (Sum.inl (i, vn)) ≤ 3 + dT vn := by
    cases vn with
    | T => exact SimpleGraph.dist_le (Walk.cons h65 (Walk.cons h52 (Walk.cons h2T Walk.nil)))
    | a1 => exact SimpleGraph.dist_le (Walk.cons h65 (Walk.cons h52 (Walk.cons h2T (Walk.cons hTa1 Walk.nil))))
    | a2 => exact SimpleGraph.dist_le (Walk.cons h65 (Walk.cons h52 (Walk.cons h2T (Walk.cons hTa2 Walk.nil))))
    | b1 => exact SimpleGraph.dist_le (Walk.cons h65 (Walk.cons h52 (Walk.cons h2T (Walk.cons hTa1 (Walk.cons ha1b1 Walk.nil)))))
    | b2 => exact SimpleGraph.dist_le (Walk.cons h65 (Walk.cons h52 (Walk.cons h2T (Walk.cons hTa2 (Walk.cons ha2b2 Walk.nil)))))
    | F => exact SimpleGraph.dist_le (Walk.cons h65 (Walk.cons h52 (Walk.cons h2T (Walk.cons hTa1 (Walk.cons ha1b1 (Walk.cons hb1F Walk.nil))))))
  apply le_antisymm hle
  rw [G.dist_comm]
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (Sum.inl (i, vn)) (Sum.inr (j, .c6))
  rw [← hp]
  have hge3 : 3 ≤ G.dist (Sum.inl (i, .T)) (Sum.inr (j, .c6)) := by
    rw [G.dist_comm, satGraph_c6_dist_eq clauses hm j _ (by simp) (by simp) (by simp)]
    have := hconn.pos_dist_of_ne (u := Sum.inr (j, .c2)) (v := Sum.inl (i, .T)) (by simp)
    omega
  have hstep_walk : ∀ (x : SatVarNode) (b : SatVert n m), G.Adj (Sum.inl (i, x)) b →
      (∃ x' : SatVarNode, b = Sum.inl (i, x') ∧ dT x ≤ dT x' + 1) ∨ x = .T := by
    intro x b hab
    rcases b with ⟨i', x'⟩ | ⟨j', cn⟩
    · rcases hab with ⟨hi', hadj⟩; subst i'
      left; refine ⟨x', rfl, ?_⟩
      cases x <;> cases x' <;> solve | exact False.elim hadj | (dsimp [dT]; omega)
    · rcases hab with ⟨hp, _⟩ | ⟨hn, _⟩ | ⟨_, rfl, _⟩
      · exact False.elim (hno j' ((clauseOccurs_iff clauses j' i).mpr (Or.inl hp)))
      · exact False.elim (hno j' ((clauseOccurs_iff clauses j' i).mpr (Or.inr hn)))
      · exact Or.inr rfl
  have hwalk : ∀ (L : ℕ) (x : SatVarNode) (q : G.Walk (Sum.inl (i, x)) (Sum.inr (j, .c6))),
      q.length = L → 3 + dT x ≤ L := by
    intro L
    induction L with
    | zero => intro x q hL; cases q with | cons _ _ => simp at hL
    | succ L ih =>
      intro x q hL
      cases q with
      | cons hab r =>
        simp only [SimpleGraph.Walk.length_cons] at hL
        rcases hstep_walk x _ hab with ⟨x', rfl, hstep⟩ | rfl
        · have := ih x' r (by omega); omega
        · have := SimpleGraph.dist_le (Walk.cons hab r)
          simp only [SimpleGraph.Walk.length_cons] at this
          dsimp [dT]; omega
  exact hwalk p.length vn p rfl

lemma satGraph_var_dist_in_gadget {n m : ℕ} (clauses : Fin m → Fin 3 → Fin n × Bool) (hm : 1 ≤ m)
    (huniq : ∀ j, Function.Injective (fun k : Fin 3 => (clauses j k).1))
    (i : Fin n) (x y : SatVarNode) :
    let d6 : SatVarNode → SatVarNode → ℕ := fun a b =>
      let idx : SatVarNode → ℕ | .T => 0 | .a1 => 1 | .b1 => 2 | .F => 3 | .b2 => 4 | .a2 => 5
      let df := if idx a ≤ idx b then idx b - idx a else idx a - idx b
      min df (6 - df)
    (satGraph clauses).dist (Sum.inl (i, x)) (Sum.inl (i, y)) = d6 x y := by
  let G := satGraph clauses
  have hconn := satGraph_connected clauses hm
  let idx : SatVarNode → ℕ | .T => 0 | .a1 => 1 | .b1 => 2 | .F => 3 | .b2 => 4 | .a2 => 5
  let d6 : SatVarNode → SatVarNode → ℕ := fun a b =>
    let df := if idx a ≤ idx b then idx b - idx a else idx a - idx b
    min df (6 - df)
  show G.dist (Sum.inl (i, x)) (Sum.inl (i, y)) = d6 x y
  have hle : G.dist (Sum.inl (i, x)) (Sum.inl (i, y)) ≤ d6 x y := by
    have hTa1 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a1)) := ⟨rfl, trivial⟩
    have ha1b1 : G.Adj (Sum.inl (i, .a1)) (Sum.inl (i, .b1)) := ⟨rfl, trivial⟩
    have hb1F : G.Adj (Sum.inl (i, .b1)) (Sum.inl (i, .F)) := ⟨rfl, trivial⟩
    have hFb2 : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, .b2)) := ⟨rfl, trivial⟩
    have hb2a2 : G.Adj (Sum.inl (i, .b2)) (Sum.inl (i, .a2)) := ⟨rfl, trivial⟩
    have ha2T : G.Adj (Sum.inl (i, .a2)) (Sum.inl (i, .T)) := ⟨rfl, trivial⟩
    cases x <;> cases y <;> simp only [d6, idx] <;> norm_num
    all_goals first
      | simp
      | exact SimpleGraph.dist_le (Walk.cons hTa1 Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hTa1.symm Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons ha1b1 Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons ha1b1.symm Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hb1F Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hb1F.symm Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hFb2 Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hFb2.symm Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hb2a2 Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hb2a2.symm Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons ha2T Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons ha2T.symm Walk.nil)
      | exact SimpleGraph.dist_le (Walk.cons hTa1 (Walk.cons ha1b1 Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons ha1b1.symm (Walk.cons hTa1.symm Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons ha1b1 (Walk.cons hb1F Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hb1F.symm (Walk.cons ha1b1.symm Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hb1F (Walk.cons hFb2 Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hFb2.symm (Walk.cons hb1F.symm Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hFb2 (Walk.cons hb2a2 Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hb2a2.symm (Walk.cons hFb2.symm Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hb2a2 (Walk.cons ha2T Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons ha2T.symm (Walk.cons hb2a2.symm Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons ha2T (Walk.cons hTa1 Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hTa1.symm (Walk.cons ha2T.symm Walk.nil))
      | exact SimpleGraph.dist_le (Walk.cons hTa1 (Walk.cons ha1b1 (Walk.cons hb1F Walk.nil)))
      | exact SimpleGraph.dist_le (Walk.cons hb1F.symm (Walk.cons ha1b1.symm (Walk.cons hTa1.symm Walk.nil)))
      | exact SimpleGraph.dist_le (Walk.cons ha1b1 (Walk.cons hb1F (Walk.cons hFb2 Walk.nil)))
      | exact SimpleGraph.dist_le (Walk.cons hFb2.symm (Walk.cons hb1F.symm (Walk.cons ha1b1.symm Walk.nil)))
      | exact SimpleGraph.dist_le (Walk.cons hb1F (Walk.cons hFb2 (Walk.cons hb2a2 Walk.nil)))
      | exact SimpleGraph.dist_le (Walk.cons hb2a2.symm (Walk.cons hFb2.symm (Walk.cons hb1F.symm Walk.nil)))
  apply le_antisymm hle
  have hge3_pair : ∀ a b : SatVarNode, (a = .T ∧ b = .F) ∨ (a = .F ∧ b = .T) ∨
      (a = .a1 ∧ b = .b2) ∨ (a = .b2 ∧ b = .a1) ∨ (a = .a2 ∧ b = .b1) ∨ (a = .b1 ∧ b = .a2) →
      3 ≤ G.dist (Sum.inl (i, a)) (Sum.inl (i, b)) := by
    intro a b hab
    have hno_common : ∀ z : SatVert n m, G.Adj (Sum.inl (i, a)) z → ¬ G.Adj z (Sum.inl (i, b)) := by
      intro z hz1 hz2
      rcases z with ⟨i', vn⟩ | ⟨j, cn⟩
      · rcases hz1 with ⟨rfl, h1⟩; rcases hz2 with ⟨_, h2⟩
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals cases vn <;> first | exact False.elim h1 | exact False.elim h2
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hz1 with ⟨hp, ⟨_, rfl⟩ | ⟨h, _⟩⟩ | ⟨hn, ⟨_, rfl⟩ | ⟨h, _⟩⟩ | ⟨hno, _, rfl⟩
          · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨hn, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, h, _⟩
            all_goals first | cases h | exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · cases h
          · rcases hz2 with ⟨hp, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
            all_goals first | cases h | exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · cases h
          · rcases hz2 with ⟨hp, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
            all_goals first | cases h | exact hno ((clauseOccurs_iff clauses j i).mpr (Or.inl hp))
        · rcases hz2 with ⟨hp, ⟨_, rfl⟩ | ⟨h, _⟩⟩ | ⟨hn, ⟨_, rfl⟩ | ⟨h, _⟩⟩ | ⟨hno, _, rfl⟩
          · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨hn, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, h, _⟩
            all_goals first | cases h | exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · cases h
          · rcases hz1 with ⟨hp, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
            all_goals first | cases h | exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · cases h
          · rcases hz1 with ⟨hp, ⟨h, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
            all_goals first | cases h | exact hno ((clauseOccurs_iff clauses j i).mpr (Or.inl hp))
        all_goals rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
    apply satGraph_dist_ge_three hm
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rintro ⟨_, h⟩; exact False.elim h
    · exact hno_common
  cases x <;> cases y <;> simp only [d6, idx] <;> norm_num
  all_goals first
    | exact Nat.zero_le _
    | exact hconn.pos_dist_of_ne (by simp)
    | exact satGraph_dist_ge_two hm (by simp) (by rintro ⟨_, h⟩; exact False.elim h)
    | exact hge3_pair _ _ (by simp)

/-- Lemma 16 -/
def claim_15 : Prop :=
  ∀ (n m : ℕ) (clauses : Fin m → Fin 3 → Fin n × Bool),
    1 ≤ m → (∀ j, Function.Injective (fun k : Fin 3 => (clauses j k).1)) →
    isThreeSatSatisfiable clauses → edgeMetricDim (satGraph clauses) = 2 * m + n

theorem prove_claim_15 : claim_15 := by
  classical
  intro n m clauses hm huniq ⟨t, ht⟩
  set G := satGraph clauses
  have hconn : G.Connected := satGraph_connected clauses hm
  apply le_antisymm _ (prove_claim_14 n m clauses hm huniq)
  let vOf : Fin n → SatVert n m := fun i => Sum.inl (i, if t i then .a1 else .b1)
  let c6 : Fin m → SatVert n m := fun j => Sum.inr (j, .c6)
  let c9 : Fin m → SatVert n m := fun j => Sum.inr (j, .c9)
  let S1 : Finset (SatVert n m) := Finset.univ.image vOf
  let S2 : Finset (SatVert n m) := Finset.univ.image c6
  let S3 : Finset (SatVert n m) := Finset.univ.image c9
  let S : Finset (SatVert n m) := S1 ∪ S2 ∪ S3
  have hvOf_inj : Function.Injective vOf := fun i₁ i₂ h => by
    dsimp [vOf] at h; injection h with h'; exact (Prod.mk.inj h').1
  have hc6_inj : Function.Injective c6 := fun j₁ j₂ h => by
    dsimp [c6] at h; injection h with h'; exact (Prod.mk.inj h').1
  have hc9_inj : Function.Injective c9 := fun j₁ j₂ h => by
    dsimp [c9] at h; injection h with h'; exact (Prod.mk.inj h').1
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro x h12 h3
    rcases Finset.mem_image.mp h3 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hScard : S.card = 2 * m + n := by
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
        Finset.card_image_of_injective _ hvOf_inj, Finset.card_image_of_injective _ hc6_inj,
        Finset.card_image_of_injective _ hc9_inj]
    simp; omega
  have hj0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
  have hvOf_mem : ∀ i, vOf i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hc6_mem : ∀ j, c6 j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hc9_mem : ∀ j, c9 j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [← hScard]
  refine edgeMetricDim_le ⟨⟨c6 ⟨0, by omega⟩, hc6_mem _⟩, fun e₁ he₁ e₂ he₂ hne => ?_⟩
  by_contra hsame; push Not at hsame
  have hzero : ∀ w ∈ S, (w ∈ e₁ ↔ w ∈ e₂) := fun w hw => by
    rw [← edgeDist_eq_zero_iff hconn, ← edgeDist_eq_zero_iff hconn, hsame w hw]
  have htri1 : ∀ a b c : SatVert n m, G.Adj a b → G.dist c b ≤ G.dist c a + 1 := by
    intro a b c hab
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist c a
    calc G.dist c b ≤ (p.append (Walk.cons hab Walk.nil)).length := SimpleGraph.dist_le _
      _ = G.dist c a + 1 := by simp [Walk.length_append, hp]
  have hvar_exit : ∀ (i : Fin n) (isA : Bool) (u : SatVert n m),
      (∀ vn : SatVarNode, u ≠ Sum.inl (i, vn)) →
      min (G.dist (Sum.inl (i, if isA then .T else .F)) u + 1)
          (G.dist (Sum.inl (i, if isA then .F else .T)) u + 2) ≤
        G.dist (Sum.inl (i, if isA then .a1 else .b1)) u :=
    fun i isA u hu => satGraph_var_exit_ge clauses hm i isA u hu
  have hvar_in : ∀ (i : Fin n) (x y : SatVarNode),
      G.dist (Sum.inl (i, x)) (Sum.inl (i, y)) =
        let idx : SatVarNode → ℕ | .T => 0 | .a1 => 1 | .b1 => 2 | .F => 3 | .b2 => 4 | .a2 => 5
        let df := if idx x ≤ idx y then idx y - idx x else idx x - idx y
        min df (6 - df) :=
    fun i x y => satGraph_var_dist_in_gadget clauses hm huniq i x y
  have hdist_ge2 : ∀ {u v : SatVert n m}, u ≠ v → ¬ G.Adj u v → 2 ≤ G.dist u v :=
    fun h1 h2 => satGraph_dist_ge_two hm h1 h2
  have hc6_eq : ∀ (j : Fin m) (u : SatVert n m),
      u ≠ Sum.inr (j, .c5) → u ≠ Sum.inr (j, .c6) → u ≠ Sum.inr (j, .c7) →
      G.dist (c6 j) u = G.dist (Sum.inr (j, .c2)) u + 2 :=
    fun j u h5 h6 h7 => satGraph_c6_dist_eq clauses hm j u h5 h6 h7
  have hc9_ge : ∀ (j : Fin m) (u : SatVert n m),
      u ≠ Sum.inr (j, .c9) → u ≠ Sum.inr (j, .c10) → u ≠ Sum.inr (j, .c8) →
      u ≠ Sum.inr (j, .c3) → u ≠ Sum.inr (j, .c4) →
      min (G.dist (Sum.inr (j, .c1)) u + 3) (G.dist (Sum.inr (j, .c2)) u + 4) ≤ G.dist (c9 j) u :=
    fun j u h9 h10 h8 h3 h4 => satGraph_c9_dist_ge clauses hm j u h9 h10 h8 h3 h4
  -- Useful exact distances from c6 j and c9 j
  have hc6_c5 : ∀ j, G.dist (c6 j) (Sum.inr (j, .c5)) = 1 :=
    fun j => SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, trivial⟩)
  have hc6_c2 : ∀ j, G.dist (c6 j) (Sum.inr (j, .c2)) = 2 := fun j => by
    rw [satGraph_c6_dist_eq clauses hm j _ (by simp) (by simp) (by simp), G.dist_self]
  have hc6_c7 : ∀ j, G.dist (c6 j) (Sum.inr (j, .c7)) = 2 := fun j => by
    apply le_antisymm
    · exact SimpleGraph.dist_le (Walk.cons (show G.Adj (c6 j) (Sum.inr (j, .c5)) from Or.inl ⟨rfl, trivial⟩)
        (Walk.cons (show G.Adj (Sum.inr (j, .c5)) (Sum.inr (j, .c7)) from Or.inl ⟨rfl, trivial⟩) Walk.nil))
    · apply satGraph_dist_ge_two hm (by simp [c6])
      rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h
  have hc6_eq1_iff : ∀ j u, G.dist (c6 j) u = 1 ↔ u = Sum.inr (j, .c5) := by
    intro j u; constructor
    · intro h
      have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h
      rcases u with ⟨i, vn⟩ | ⟨j', cn⟩
      · rcases hadj with ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩ | ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩ | ⟨_, _, h'⟩ <;> cases h'
      · rcases hadj with ⟨rfl, h'⟩ | ⟨_, h', _⟩
        · cases cn <;> first | rfl | cases h'
        · cases h'
    · rintro rfl; exact hc6_c5 j
  have hc6_eq2_iff : ∀ j u, G.dist (c6 j) u = 2 ↔ u = Sum.inr (j, .c2) ∨ u = Sum.inr (j, .c7) := by
    intro j u; constructor
    · intro h
      by_cases h7 : u = Sum.inr (j, .c7); · exact Or.inr h7
      by_cases h5 : u = Sum.inr (j, .c5); · rw [h5, hc6_c5] at h; omega
      by_cases h6 : u = Sum.inr (j, .c6); · rw [h6] at h; simp [c6] at h
      rw [hc6_eq j u h5 h6 h7] at h
      exact Or.inl ((hconn.dist_eq_zero_iff.mp (by omega)).symm)
    · rintro (rfl | rfl); exact hc6_c2 j; exact hc6_c7 j
  have hc9_c8 : ∀ j, G.dist (c9 j) (Sum.inr (j, .c8)) = 1 :=
    fun j => SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, trivial⟩)
  have hc9_c3 : ∀ j, G.dist (c9 j) (Sum.inr (j, .c3)) = 2 := fun j => by
    apply le_antisymm
    · exact SimpleGraph.dist_le (Walk.cons (show G.Adj (c9 j) (Sum.inr (j, .c8)) from Or.inl ⟨rfl, trivial⟩)
        (Walk.cons (show G.Adj (Sum.inr (j, .c8)) (Sum.inr (j, .c3)) from Or.inl ⟨rfl, trivial⟩) Walk.nil))
    · apply satGraph_dist_ge_two hm (by simp [c9])
      rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h
  have hc9_c10 : ∀ j, G.dist (c9 j) (Sum.inr (j, .c10)) = 2 := fun j => by
    apply le_antisymm
    · exact SimpleGraph.dist_le (Walk.cons (show G.Adj (c9 j) (Sum.inr (j, .c8)) from Or.inl ⟨rfl, trivial⟩)
        (Walk.cons (show G.Adj (Sum.inr (j, .c8)) (Sum.inr (j, .c10)) from Or.inl ⟨rfl, trivial⟩) Walk.nil))
    · apply satGraph_dist_ge_two hm (by simp [c9])
      rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h
  have hc9_c1 : ∀ j, G.dist (c9 j) (Sum.inr (j, .c1)) = 3 := fun j => by
    apply le_antisymm
    · exact SimpleGraph.dist_le (Walk.cons (show G.Adj (c9 j) (Sum.inr (j, .c8)) from Or.inl ⟨rfl, trivial⟩)
        (Walk.cons (show G.Adj (Sum.inr (j, .c8)) (Sum.inr (j, .c3)) from Or.inl ⟨rfl, trivial⟩)
          (Walk.cons (show G.Adj (Sum.inr (j, .c3)) (Sum.inr (j, .c1)) from Or.inl ⟨rfl, trivial⟩) Walk.nil)))
    · have := hc9_ge j (Sum.inr (j, .c1)) (by simp) (by simp) (by simp) (by simp) (by simp)
      rw [G.dist_self] at this
      omega
  have hc9_c4 : ∀ j, G.dist (c9 j) (Sum.inr (j, .c4)) = 3 := fun j => by
    apply le_antisymm
    · exact SimpleGraph.dist_le (Walk.cons (show G.Adj (c9 j) (Sum.inr (j, .c8)) from Or.inl ⟨rfl, trivial⟩)
        (Walk.cons (show G.Adj (Sum.inr (j, .c8)) (Sum.inr (j, .c3)) from Or.inl ⟨rfl, trivial⟩)
          (Walk.cons (show G.Adj (Sum.inr (j, .c3)) (Sum.inr (j, .c4)) from Or.inl ⟨rfl, trivial⟩) Walk.nil)))
    · apply satGraph_dist_ge_three hm (by simp [c9])
      · rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h
      · intro z hz1 hz2
        rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
        · rcases hz1 with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz1 with ⟨rfl, h1⟩ | ⟨_, h, _⟩
          · have hcn : cn = .c8 := by cases cn <;> first | rfl | cases h1
            subst hcn; rcases hz2 with ⟨_, h2⟩ | ⟨_, h, _⟩; cases h2; cases h
          · cases h
  have hc9_c2 : ∀ j, G.dist (c9 j) (Sum.inr (j, .c2)) = 4 := fun j => by
    apply le_antisymm
    · exact SimpleGraph.dist_le (Walk.cons (show G.Adj (c9 j) (Sum.inr (j, .c8)) from Or.inl ⟨rfl, trivial⟩)
        (Walk.cons (show G.Adj (Sum.inr (j, .c8)) (Sum.inr (j, .c3)) from Or.inl ⟨rfl, trivial⟩)
          (Walk.cons (show G.Adj (Sum.inr (j, .c3)) (Sum.inr (j, .c1)) from Or.inl ⟨rfl, trivial⟩)
            (Walk.cons (show G.Adj (Sum.inr (j, .c1)) (Sum.inr (j, .c2)) from Or.inl ⟨rfl, trivial⟩) Walk.nil))))
    · have := hc9_ge j (Sum.inr (j, .c2)) (by simp) (by simp) (by simp) (by simp) (by simp)
      have h12 : 1 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inr (j, .c2)) := hconn.pos_dist_of_ne (by simp)
      omega
  have hc9_eq1_iff : ∀ j u, G.dist (c9 j) u = 1 ↔ u = Sum.inr (j, .c8) := by
    intro j u; constructor
    · intro h
      have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h
      rcases u with ⟨i, vn⟩ | ⟨j', cn⟩
      · rcases hadj with ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩ | ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩ | ⟨_, _, h'⟩ <;> cases h'
      · rcases hadj with ⟨rfl, h'⟩ | ⟨_, h', _⟩
        · cases cn <;> first | rfl | cases h'
        · cases h'
    · rintro rfl; exact hc9_c8 j
  have hc9_eq2_iff : ∀ j u, G.dist (c9 j) u = 2 ↔ u = Sum.inr (j, .c3) ∨ u = Sum.inr (j, .c10) := by
    intro j u; constructor
    · intro h
      by_cases h3 : u = Sum.inr (j, .c3); · exact Or.inl h3
      by_cases h10 : u = Sum.inr (j, .c10); · exact Or.inr h10
      by_cases h9 : u = Sum.inr (j, .c9); · rw [h9] at h; simp [c9] at h
      by_cases h8 : u = Sum.inr (j, .c8); · rw [h8, hc9_c8] at h; omega
      by_cases h4 : u = Sum.inr (j, .c4); · rw [h4, hc9_c4] at h; omega
      have := hc9_ge j u h9 h10 h8 h3 h4
      omega
    · rintro (rfl | rfl); exact hc9_c3 j; exact hc9_c10 j
  have hc9_eq3_iff : ∀ j u, G.dist (c9 j) u = 3 ↔ u = Sum.inr (j, .c1) ∨ u = Sum.inr (j, .c4) := by
    intro j u; constructor
    · intro h
      by_cases h1 : u = Sum.inr (j, .c1); · exact Or.inl h1
      by_cases h4 : u = Sum.inr (j, .c4); · exact Or.inr h4
      by_cases h9 : u = Sum.inr (j, .c9); · rw [h9] at h; simp [c9] at h
      by_cases h10 : u = Sum.inr (j, .c10); · rw [h10, hc9_c10] at h; omega
      by_cases h8 : u = Sum.inr (j, .c8); · rw [h8, hc9_c8] at h; omega
      by_cases h3 : u = Sum.inr (j, .c3); · rw [h3, hc9_c3] at h; omega
      have := hc9_ge j u h9 h10 h8 h3 h4
      have hpos : 1 ≤ G.dist (Sum.inr (j, .c1)) u := hconn.pos_dist_of_ne (Ne.symm h1)
      omega
    · rintro (rfl | rfl); exact hc9_c1 j; exact hc9_c4 j
  -- Helper: edgeDist G e w = k implies some endpoint of e has dist k to w
  have hedge_eq_imp_mem : ∀ {e : Sym2 (SatVert n m)} {w : SatVert n m} {k : ℕ},
      edgeDist G e w = k → ∃ u ∈ e, G.dist w u = k := by
    intro e w k h
    induction e using Sym2.ind with
    | _ a b =>
      simp only [edgeDist_mk] at h
      by_cases ha : G.dist a w = k
      · exact ⟨a, by simp, by rw [G.dist_comm]; exact ha⟩
      · exact ⟨b, by simp, by rw [G.dist_comm]; omega⟩
  -- Helper: distances in X_i from c6 j and c9 j when i occurs positively or negatively in j
  have hpos_dists : ∀ (i : Fin n) (j : Fin m), clauseOccursPos clauses j i →
      G.dist (c6 j) (Sum.inl (i, .F)) = 3 ∧ G.dist (c6 j) (Sum.inl (i, .T)) = 4 ∧
      G.dist (c6 j) (Sum.inl (i, .b1)) = 4 ∧ G.dist (c6 j) (Sum.inl (i, .b2)) = 4 ∧
      G.dist (c6 j) (Sum.inl (i, .a1)) = 5 ∧ G.dist (c6 j) (Sum.inl (i, .a2)) = 5 ∧
      G.dist (c9 j) (Sum.inl (i, .T)) = 4 ∧ G.dist (c9 j) (Sum.inl (i, .a1)) = 5 ∧
      G.dist (c9 j) (Sum.inl (i, .a2)) = 5 ∧ G.dist (c9 j) (Sum.inl (i, .F)) = 5 ∧
      G.dist (c9 j) (Sum.inl (i, .b1)) = 6 ∧ G.dist (c9 j) (Sum.inl (i, .b2)) = 6 := by
    intro i j hpos
    have hnotneg : ¬ clauseOccursNeg clauses j i := fun hn => not_pos_and_neg clauses huniq j i ⟨hpos, hn⟩
    have hocc : clauseOccurs clauses j i := (clauseOccurs_iff clauses j i).mpr (Or.inl hpos)
    have hc2F : G.Adj (Sum.inr (j, .c2)) (Sum.inl (i, .F)) := Or.inl ⟨hpos, Or.inr ⟨rfl, rfl⟩⟩
    have hc1T : G.Adj (Sum.inr (j, .c1)) (Sum.inl (i, .T)) := Or.inl ⟨hpos, Or.inl ⟨rfl, rfl⟩⟩
    have hc2c1 : G.Adj (Sum.inr (j, .c2)) (Sum.inr (j, .c1)) := Or.inl ⟨rfl, trivial⟩
    have hFb1 : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, .b1)) := ⟨rfl, trivial⟩
    have hFb2 : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, .b2)) := ⟨rfl, trivial⟩
    have hTa1 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a1)) := ⟨rfl, trivial⟩
    have hTa2 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a2)) := ⟨rfl, trivial⟩
    have hd_c2_F : G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .F)) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc2F
    have hd_c2_T : G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .T)) = 2 := by
      apply le_antisymm (SimpleGraph.dist_le (Walk.cons hc2c1 (Walk.cons hc1T Walk.nil)))
      apply satGraph_dist_ge_two hm (by simp)
      rintro (⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨hn, _⟩ | ⟨hno, _⟩)
      · cases h
      · cases h
      · exact hnotneg hn
      · exact hno hocc
    have hd_c2_b : ∀ x : SatVarNode, (x = .b1 ∨ x = .b2) → G.dist (Sum.inr (j, .c2)) (Sum.inl (i, x)) = 2 := by
      intro x hx
      apply le_antisymm
      · rcases hx with rfl | rfl
        · exact SimpleGraph.dist_le (Walk.cons hc2F (Walk.cons hFb1 Walk.nil))
        · exact SimpleGraph.dist_le (Walk.cons hc2F (Walk.cons hFb2 Walk.nil))
      · apply satGraph_dist_ge_two hm (by simp)
        rcases hx with rfl | rfl <;>
        · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
    have hd_c2_a : ∀ x : SatVarNode, (x = .a1 ∨ x = .a2) → G.dist (Sum.inr (j, .c2)) (Sum.inl (i, x)) = 3 := by
      intro x hx
      apply le_antisymm
      · rcases hx with rfl | rfl
        · exact SimpleGraph.dist_le (Walk.cons hc2c1 (Walk.cons hc1T (Walk.cons hTa1 Walk.nil)))
        · exact SimpleGraph.dist_le (Walk.cons hc2c1 (Walk.cons hc1T (Walk.cons hTa2 Walk.nil)))
      · apply satGraph_dist_ge_three hm (by simp)
        · rcases hx with rfl | rfl <;>
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
        · intro z hz1 hz2
          rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
          · rcases hz2 with ⟨hi', h2⟩; subst i'
            have hvn : vn = .T ∨ vn = .b1 ∨ vn = .b2 := by
              rcases hx with rfl | rfl <;> cases vn <;> solve
                | exact False.elim h2 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
            rcases hvn with rfl | rfl | rfl
            · rcases hz1 with ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨hn, _⟩ | ⟨hno, _⟩
              · cases h
              · cases h
              · exact hnotneg hn
              · exact hno hocc
            · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
            · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
          · rcases hx with rfl | rfl <;>
            · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
    have hc6_eq : ∀ vn : SatVarNode, G.dist (c6 j) (Sum.inl (i, vn)) = G.dist (Sum.inr (j, .c2)) (Sum.inl (i, vn)) + 2 :=
      fun vn => satGraph_c6_dist_eq clauses hm j _ (by simp) (by simp) (by simp)
    have hc9_T : G.dist (c9 j) (Sum.inl (i, .T)) = 4 := by
      apply le_antisymm
      · have := htri1 _ _ (c9 j) hc1T; rw [hc9_c1] at this; exact this
      · have := hc9_ge j (Sum.inl (i, .T)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 := hconn.pos_dist_of_ne (u := Sum.inr (j, .c1)) (v := Sum.inl (i, .T)) (by simp)
        omega
    have hc9_F : G.dist (c9 j) (Sum.inl (i, .F)) = 5 := by
      apply le_antisymm
      · have := htri1 _ _ (c9 j) hc2F; rw [hc9_c2] at this; exact this
      · have := hc9_ge j (Sum.inl (i, .F)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 : 2 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, .F)) := by
          apply satGraph_dist_ge_two hm (by simp)
          rintro (⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨hn, _⟩ | ⟨_, h, _⟩)
          · cases h
          · cases h
          · exact hnotneg hn
          · cases h
        omega
    have hc9_a : ∀ x : SatVarNode, (x = .a1 ∨ x = .a2) → G.dist (c9 j) (Sum.inl (i, x)) = 5 := by
      intro x hx
      apply le_antisymm
      · have hTx : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, x)) := by rcases hx with rfl | rfl <;> exact ⟨rfl, trivial⟩
        have := htri1 _ _ (c9 j) hTx; rw [hc9_T] at this; exact this
      · have := hc9_ge j (Sum.inl (i, x)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 : 2 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, x)) := by
          apply satGraph_dist_ge_two hm (by simp)
          rcases hx with rfl | rfl <;>
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
        have h2 := hd_c2_a x hx
        omega
    have hc9_b : ∀ x : SatVarNode, (x = .b1 ∨ x = .b2) → G.dist (c9 j) (Sum.inl (i, x)) = 6 := by
      intro x hx
      apply le_antisymm
      · have hFx : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, x)) := by rcases hx with rfl | rfl <;> exact ⟨rfl, trivial⟩
        have := htri1 _ _ (c9 j) hFx; rw [hc9_F] at this; exact this
      · have := hc9_ge j (Sum.inl (i, x)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 : 3 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, x)) := by
          apply satGraph_dist_ge_three hm (by simp)
          · rcases hx with rfl | rfl <;>
            · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
          · intro z hz1 hz2
            rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
            · rcases hz2 with ⟨hi', h2⟩; subst i'
              have hvn : vn = .F ∨ vn = .a1 ∨ vn = .a2 := by
                rcases hx with rfl | rfl <;> cases vn <;> solve
                  | exact False.elim h2 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
              rcases hvn with rfl | rfl | rfl
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨hn, _⟩ | ⟨_, h, _⟩
                · cases h
                · cases h
                · exact hnotneg hn
                · cases h
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
            · rcases hx with rfl | rfl <;>
              · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
        have h2 := hd_c2_b x hx
        omega
    refine ⟨by rw [hc6_eq, hd_c2_F], by rw [hc6_eq, hd_c2_T],
            by rw [hc6_eq, hd_c2_b .b1 (Or.inl rfl)], by rw [hc6_eq, hd_c2_b .b2 (Or.inr rfl)],
            by rw [hc6_eq, hd_c2_a .a1 (Or.inl rfl)], by rw [hc6_eq, hd_c2_a .a2 (Or.inr rfl)],
            hc9_T, hc9_a .a1 (Or.inl rfl), hc9_a .a2 (Or.inr rfl), hc9_F,
            hc9_b .b1 (Or.inl rfl), hc9_b .b2 (Or.inr rfl)⟩
  have hneg_dists : ∀ (i : Fin n) (j : Fin m), clauseOccursNeg clauses j i →
      G.dist (c6 j) (Sum.inl (i, .T)) = 3 ∧ G.dist (c6 j) (Sum.inl (i, .F)) = 4 ∧
      G.dist (c6 j) (Sum.inl (i, .a1)) = 4 ∧ G.dist (c6 j) (Sum.inl (i, .a2)) = 4 ∧
      G.dist (c6 j) (Sum.inl (i, .b1)) = 5 ∧ G.dist (c6 j) (Sum.inl (i, .b2)) = 5 ∧
      G.dist (c9 j) (Sum.inl (i, .F)) = 4 ∧ G.dist (c9 j) (Sum.inl (i, .b1)) = 5 ∧
      G.dist (c9 j) (Sum.inl (i, .b2)) = 5 ∧ G.dist (c9 j) (Sum.inl (i, .T)) = 5 ∧
      G.dist (c9 j) (Sum.inl (i, .a1)) = 6 ∧ G.dist (c9 j) (Sum.inl (i, .a2)) = 6 := by
    intro i j hneg
    have hnotpos : ¬ clauseOccursPos clauses j i := fun hp => not_pos_and_neg clauses huniq j i ⟨hp, hneg⟩
    have hocc : clauseOccurs clauses j i := (clauseOccurs_iff clauses j i).mpr (Or.inr hneg)
    have hc2T : G.Adj (Sum.inr (j, .c2)) (Sum.inl (i, .T)) := Or.inr (Or.inl ⟨hneg, Or.inl ⟨rfl, rfl⟩⟩)
    have hc1F : G.Adj (Sum.inr (j, .c1)) (Sum.inl (i, .F)) := Or.inr (Or.inl ⟨hneg, Or.inr ⟨rfl, rfl⟩⟩)
    have hc2c1 : G.Adj (Sum.inr (j, .c2)) (Sum.inr (j, .c1)) := Or.inl ⟨rfl, trivial⟩
    have hTa1 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a1)) := ⟨rfl, trivial⟩
    have hTa2 : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, .a2)) := ⟨rfl, trivial⟩
    have hFb1 : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, .b1)) := ⟨rfl, trivial⟩
    have hFb2 : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, .b2)) := ⟨rfl, trivial⟩
    have hd_c2_T : G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .T)) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc2T
    have hd_c2_F : G.dist (Sum.inr (j, .c2)) (Sum.inl (i, .F)) = 2 := by
      apply le_antisymm (SimpleGraph.dist_le (Walk.cons hc2c1 (Walk.cons hc1F Walk.nil)))
      apply satGraph_dist_ge_two hm (by simp)
      rintro (⟨hp, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩)
      · exact hnotpos hp
      · cases h
      · cases h
      · cases h
    have hd_c2_a : ∀ x : SatVarNode, (x = .a1 ∨ x = .a2) → G.dist (Sum.inr (j, .c2)) (Sum.inl (i, x)) = 2 := by
      intro x hx
      apply le_antisymm
      · rcases hx with rfl | rfl
        · exact SimpleGraph.dist_le (Walk.cons hc2T (Walk.cons hTa1 Walk.nil))
        · exact SimpleGraph.dist_le (Walk.cons hc2T (Walk.cons hTa2 Walk.nil))
      · apply satGraph_dist_ge_two hm (by simp)
        rcases hx with rfl | rfl <;>
        · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
    have hd_c2_b : ∀ x : SatVarNode, (x = .b1 ∨ x = .b2) → G.dist (Sum.inr (j, .c2)) (Sum.inl (i, x)) = 3 := by
      intro x hx
      apply le_antisymm
      · rcases hx with rfl | rfl
        · exact SimpleGraph.dist_le (Walk.cons hc2c1 (Walk.cons hc1F (Walk.cons hFb1 Walk.nil)))
        · exact SimpleGraph.dist_le (Walk.cons hc2c1 (Walk.cons hc1F (Walk.cons hFb2 Walk.nil)))
      · apply satGraph_dist_ge_three hm (by simp)
        · rcases hx with rfl | rfl <;>
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
        · intro z hz1 hz2
          rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
          · rcases hz2 with ⟨hi', h2⟩; subst i'
            have hvn : vn = .F ∨ vn = .a1 ∨ vn = .a2 := by
              rcases hx with rfl | rfl <;> cases vn <;> solve
                | exact False.elim h2 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
            rcases hvn with rfl | rfl | rfl
            · rcases hz1 with ⟨hp, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
              · exact hnotpos hp
              · cases h
              · cases h
              · cases h
            · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
            · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
          · rcases hx with rfl | rfl <;>
            · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
    have hc6_eq : ∀ vn : SatVarNode, G.dist (c6 j) (Sum.inl (i, vn)) = G.dist (Sum.inr (j, .c2)) (Sum.inl (i, vn)) + 2 :=
      fun vn => satGraph_c6_dist_eq clauses hm j _ (by simp) (by simp) (by simp)
    have hc9_F : G.dist (c9 j) (Sum.inl (i, .F)) = 4 := by
      apply le_antisymm
      · have := htri1 _ _ (c9 j) hc1F; rw [hc9_c1] at this; exact this
      · have := hc9_ge j (Sum.inl (i, .F)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 := hconn.pos_dist_of_ne (u := Sum.inr (j, .c1)) (v := Sum.inl (i, .F)) (by simp)
        omega
    have hc9_T : G.dist (c9 j) (Sum.inl (i, .T)) = 5 := by
      apply le_antisymm
      · have := htri1 _ _ (c9 j) hc2T; rw [hc9_c2] at this; exact this
      · have := hc9_ge j (Sum.inl (i, .T)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 : 2 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, .T)) := by
          apply satGraph_dist_ge_two hm (by simp)
          rintro (⟨hp, _⟩ | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, _, h⟩)
          · exact hnotpos hp
          · cases h
          · cases h
          · cases h
        omega
    have hc9_b : ∀ x : SatVarNode, (x = .b1 ∨ x = .b2) → G.dist (c9 j) (Sum.inl (i, x)) = 5 := by
      intro x hx
      apply le_antisymm
      · have hFx : G.Adj (Sum.inl (i, .F)) (Sum.inl (i, x)) := by rcases hx with rfl | rfl <;> exact ⟨rfl, trivial⟩
        have := htri1 _ _ (c9 j) hFx; rw [hc9_F] at this; exact this
      · have := hc9_ge j (Sum.inl (i, x)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 : 2 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, x)) := by
          apply satGraph_dist_ge_two hm (by simp)
          rcases hx with rfl | rfl <;>
          · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
        have h2 := hd_c2_b x hx
        omega
    have hc9_a : ∀ x : SatVarNode, (x = .a1 ∨ x = .a2) → G.dist (c9 j) (Sum.inl (i, x)) = 6 := by
      intro x hx
      apply le_antisymm
      · have hTx : G.Adj (Sum.inl (i, .T)) (Sum.inl (i, x)) := by rcases hx with rfl | rfl <;> exact ⟨rfl, trivial⟩
        have := htri1 _ _ (c9 j) hTx; rw [hc9_T] at this; exact this
      · have := hc9_ge j (Sum.inl (i, x)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 : 3 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inl (i, x)) := by
          apply satGraph_dist_ge_three hm (by simp)
          · rcases hx with rfl | rfl <;>
            · rintro (⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩) <;> cases h
          · intro z hz1 hz2
            rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
            · rcases hz2 with ⟨hi', h2⟩; subst i'
              have hvn : vn = .T ∨ vn = .b1 ∨ vn = .b2 := by
                rcases hx with rfl | rfl <;> cases vn <;> solve
                  | exact False.elim h2 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
              rcases hvn with rfl | rfl | rfl
              · rcases hz1 with ⟨hp, _⟩ | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, _, h⟩
                · exact hnotpos hp
                · cases h
                · cases h
                · cases h
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
              · rcases hz1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
            · rcases hx with rfl | rfl <;>
              · rcases hz2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
        have h2 := hd_c2_a x hx
        omega
    refine ⟨by rw [hc6_eq, hd_c2_T], by rw [hc6_eq, hd_c2_F],
            by rw [hc6_eq, hd_c2_a .a1 (Or.inl rfl)], by rw [hc6_eq, hd_c2_a .a2 (Or.inr rfl)],
            by rw [hc6_eq, hd_c2_b .b1 (Or.inl rfl)], by rw [hc6_eq, hd_c2_b .b2 (Or.inr rfl)],
            hc9_F, hc9_b .b1 (Or.inl rfl), hc9_b .b2 (Or.inr rfl), hc9_T,
            hc9_a .a1 (Or.inl rfl), hc9_a .a2 (Or.inr rfl)⟩
  -- Helper: cross-edge uniqueness via vOf i
  -- For any cross edge s((i, x), (j, c)) and any other cross edge s((k, y), (j, c)) with k != i,
  -- vOf i distinguishes them!
  have hcross_dist_vOf : ∀ (i : Fin n) (x : SatVarNode) (j : Fin m) (cn : SatClauseNode),
      G.Adj (Sum.inl (i, x)) (Sum.inr (j, cn)) →
      edgeDist G s(Sum.inl (i, x), Sum.inr (j, cn)) (vOf i) < G.dist (vOf i) (Sum.inr (j, cn)) ∧
      G.dist (vOf i) (Sum.inl (i, x)) ≤ 2 := by
    intro i x j cn hadj
    have hge := hvar_exit i (t i) (Sum.inr (j, cn)) (by intro vn; simp)
    have hd_in := hvar_in i (if t i then .a1 else .b1) x
    have hxTF : x = .T ∨ x = .F := by
      rcases hadj with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, rfl, _⟩ <;> simp
    have hnot_both : ∀ y : SatVarNode, (y = .T ∨ y = .F) → y ≠ x → ¬ G.Adj (Sum.inl (i, y)) (Sum.inr (j, cn)) := by
      intro y hy hne hyadj
      rcases hy with rfl | rfl <;> rcases hxTF with rfl | rfl
      · exact hne rfl
      · rcases hadj with ⟨hp, ⟨h, _⟩ | ⟨_, rfl⟩⟩ | ⟨hn, ⟨h, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, h, _⟩
        · cases h
        · rcases hyadj with ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨hn, _⟩ | ⟨hno, _⟩
          · cases h
          · cases h
          · exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · exact hno ((clauseOccurs_iff clauses j i).mpr (Or.inl hp))
        · cases h
        · rcases hyadj with ⟨hp, _⟩ | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, _, h⟩
          · exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · cases h
          · cases h
          · cases h
        · cases h
      · rcases hadj with ⟨hp, ⟨_, rfl⟩ | ⟨h, _⟩⟩ | ⟨hn, ⟨_, rfl⟩ | ⟨h, _⟩⟩ | ⟨hno, _, rfl⟩
        · rcases hyadj with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨hn, _⟩ | ⟨_, h, _⟩
          · cases h
          · cases h
          · exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · cases h
        · cases h
        · rcases hyadj with ⟨hp, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
          · exact not_pos_and_neg clauses huniq j i ⟨hp, hn⟩
          · cases h
          · cases h
          · cases h
        · cases h
        · rcases hyadj with ⟨hp, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
          · exact hno ((clauseOccurs_iff clauses j i).mpr (Or.inl hp))
          · cases h
          · cases h
          · cases h
      · exact hne rfl
    have h1T := hconn.pos_dist_of_ne (u := Sum.inl (i, .T)) (v := Sum.inr (j, cn)) (by simp)
    have h1F := hconn.pos_dist_of_ne (u := Sum.inl (i, .F)) (v := Sum.inr (j, cn)) (by simp)
    cases hti : t i <;> rcases hxTF with rfl | rfl
    all_goals simp only [vOf, hti, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hge hd_in
    all_goals simp only [edgeDist_mk, vOf, hti, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    all_goals rw [G.dist_comm (u := Sum.inl (i, _)) (v := Sum.inl (i, _)),
                  G.dist_comm (u := Sum.inr (j, cn))]
    all_goals rw [hd_in]
    all_goals norm_num at hd_in ⊢
    all_goals change min _ _ ≤ _ at hge
    · have h2 : 2 ≤ G.dist (Sum.inl (i, .F)) (Sum.inr (j, cn)) :=
        hdist_ge2 (by simp) (hnot_both .F (Or.inr rfl) (by decide))
      omega
    · omega
    · omega
    · have h2 : 2 ≤ G.dist (Sum.inl (i, .T)) (Sum.inr (j, cn)) :=
        hdist_ge2 (by simp) (hnot_both .T (Or.inl rfl) (by decide))
      omega
  have hvOf_other_var_ge3 : ∀ (i k : Fin n) (y : SatVarNode), k ≠ i →
      3 ≤ G.dist (vOf i) (Sum.inl (k, y)) := by
    intro i k y hki
    have hge := hvar_exit i (t i) (Sum.inl (k, y)) (by intro vn h; injection h with h'; exact hki (Prod.mk.inj h').1)
    have h2 : ∀ z : SatVarNode, 2 ≤ G.dist (Sum.inl (i, z)) (Sum.inl (k, y)) := fun z =>
      hdist_ge2 (by intro h; injection h with h'; exact hki (Prod.mk.inj h').1.symm)
        (by rintro ⟨h, _⟩; exact hki h.symm)
    have ha := h2 (if t i then .T else .F)
    have hb := h2 (if t i then .F else .T)
    change min _ _ ≤ G.dist (vOf i) (Sum.inl (k, y)) at hge
    omega
  -- Helper: satisfying variable distinguishes c_j^1 c_j^2 from c_j^2 c_j^4, and c_j^1 c_j^3 from c_j^3 c_j^4
  have hsat_distinguish : ∀ (j : Fin m),
      ∃ i : Fin n,
        edgeDist G s(Sum.inr (j, .c1), Sum.inr (j, .c2)) (vOf i) ≠
        edgeDist G s(Sum.inr (j, .c2), Sum.inr (j, .c4)) (vOf i) ∧
        edgeDist G s(Sum.inr (j, .c1), Sum.inr (j, .c3)) (vOf i) ≠
        edgeDist G s(Sum.inr (j, .c3), Sum.inr (j, .c4)) (vOf i) := by
    intro j
    obtain ⟨k, hk⟩ := ht j
    let i := (clauses j k).1
    refine ⟨i, ?_⟩
    have hge_c2 := hvar_exit i (t i) (Sum.inr (j, .c2)) (by intro vn; simp)
    have hge_c3 := hvar_exit i (t i) (Sum.inr (j, .c3)) (by intro vn; simp)
    have hge_c4 := hvar_exit i (t i) (Sum.inr (j, .c4)) (by intro vn; simp)
    have hc1_le2 : G.dist (vOf i) (Sum.inr (j, .c1)) ≤ 2 := by
      cases hpol : (clauses j k).2
      · have hti : t i = false := by rw [← hpol]; exact hk
        have hneg : clauseOccursNeg clauses j i := ⟨k, Prod.ext rfl hpol⟩
        have h1 : G.Adj (vOf i) (Sum.inl (i, .F)) := by dsimp [vOf]; rw [hti]; exact ⟨rfl, trivial⟩
        have h2 : G.Adj (Sum.inl (i, .F)) (Sum.inr (j, .c1)) := Or.inr (Or.inl ⟨hneg, Or.inr ⟨rfl, rfl⟩⟩)
        exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
      · have hti : t i = true := by rw [← hpol]; exact hk
        have hpos : clauseOccursPos clauses j i := ⟨k, Prod.ext rfl hpol⟩
        have h1 : G.Adj (vOf i) (Sum.inl (i, .T)) := by dsimp [vOf]; rw [hti]; exact ⟨rfl, trivial⟩
        have h2 : G.Adj (Sum.inl (i, .T)) (Sum.inr (j, .c1)) := Or.inl ⟨hpos, Or.inl ⟨rfl, rfl⟩⟩
        exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    have hc2_ge3 : 3 ≤ G.dist (vOf i) (Sum.inr (j, .c2)) := by
      cases hpol : (clauses j k).2
      · have hti : t i = false := by rw [← hpol]; exact hk
        have hneg : clauseOccursNeg clauses j i := ⟨k, Prod.ext rfl hpol⟩
        have hnotpos : ¬ clauseOccursPos clauses j i := fun hp => not_pos_and_neg clauses huniq j i ⟨hp, hneg⟩
        simp only [hti, Bool.false_eq_true, ↓reduceIte] at hge_c2
        have hF2 : 2 ≤ G.dist (Sum.inl (i, .F)) (Sum.inr (j, .c2)) := by
          apply hdist_ge2 (by simp)
          rintro (⟨hp, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩)
          · exact hnotpos hp
          · cases h
          · cases h
          · cases h
        have hT2 : 1 ≤ G.dist (Sum.inl (i, .T)) (Sum.inr (j, .c2)) := hconn.pos_dist_of_ne (by simp)
        simp only [vOf, hti, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hti : t i = true := by rw [← hpol]; exact hk
        have hpos : clauseOccursPos clauses j i := ⟨k, Prod.ext rfl hpol⟩
        have hnotneg : ¬ clauseOccursNeg clauses j i := fun hn => not_pos_and_neg clauses huniq j i ⟨hpos, hn⟩
        have hocc : clauseOccurs clauses j i := (clauseOccurs_iff clauses j i).mpr (Or.inl hpos)
        simp only [hti, ↓reduceIte] at hge_c2
        have hT2 : 2 ≤ G.dist (Sum.inl (i, .T)) (Sum.inr (j, .c2)) := by
          apply hdist_ge2 (by simp)
          rintro (⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨hn, _⟩ | ⟨hno, _⟩)
          · cases h
          · cases h
          · exact hnotneg hn
          · exact hno hocc
        have hF2 : 1 ≤ G.dist (Sum.inl (i, .F)) (Sum.inr (j, .c2)) := hconn.pos_dist_of_ne (by simp)
        simp only [vOf, hti, ↓reduceIte]
        omega
    have hc3_ge3 : 3 ≤ G.dist (vOf i) (Sum.inr (j, .c3)) := by
      have h1 : ∀ z : SatVarNode, 2 ≤ G.dist (Sum.inl (i, z)) (Sum.inr (j, .c3)) := fun z =>
        hdist_ge2 (by simp) (by rintro (⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩) <;> cases h)
      have ha := h1 (if t i then .T else .F)
      have hb := h1 (if t i then .F else .T)
      change min _ _ ≤ G.dist (vOf i) (Sum.inr (j, .c3)) at hge_c3
      omega
    have hc4_ge3 : 3 ≤ G.dist (vOf i) (Sum.inr (j, .c4)) := by
      have h1 : ∀ z : SatVarNode, 2 ≤ G.dist (Sum.inl (i, z)) (Sum.inr (j, .c4)) := fun z =>
        hdist_ge2 (by simp) (by rintro (⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩) <;> cases h)
      have ha := h1 (if t i then .T else .F)
      have hb := h1 (if t i then .F else .T)
      change min _ _ ≤ G.dist (vOf i) (Sum.inr (j, .c4)) at hge_c4
      omega
    simp only [edgeDist_mk]
    rw [G.dist_comm (u := Sum.inr (j, .c1)), G.dist_comm (u := Sum.inr (j, .c2)),
        G.dist_comm (u := Sum.inr (j, .c3)), G.dist_comm (u := Sum.inr (j, .c4))]
    constructor <;> omega
  -- Helper: edges containing a specific vertex
  have hmem_c6_only : ∀ j e, e ∈ G.edgeSet → c6 j ∈ e → e = s(Sum.inr (j, .c5), Sum.inr (j, .c6)) := by
    intro j e he hmem
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hmem
      have hnbr : ∀ z, G.Adj (c6 j) z → z = Sum.inr (j, .c5) := by
        intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
        · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
          · cases cn <;> first | rfl | cases h
          · cases h
      rcases hmem with rfl | rfl
      · rw [hnbr _ he, Sym2.eq_swap]
      · rw [hnbr _ he.symm]
  have hmem_c9_only : ∀ j e, e ∈ G.edgeSet → c9 j ∈ e → e = s(Sum.inr (j, .c8), Sum.inr (j, .c9)) := by
    intro j e he hmem
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hmem
      have hnbr : ∀ z, G.Adj (c9 j) z → z = Sum.inr (j, .c8) := by
        intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
        · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
          · cases cn <;> first | rfl | cases h
          · cases h
      rcases hmem with rfl | rfl
      · rw [hnbr _ he, Sym2.eq_swap]
      · rw [hnbr _ he.symm]
  -- LAYER 0: e1 contains some w in S
  by_cases hL0 : ∃ w ∈ S, w ∈ e₁
  · obtain ⟨w, hwS, hwe1⟩ := hL0
    have hwe2 : w ∈ e₂ := (hzero w hwS).mp hwe1
    rcases Finset.mem_union.mp hwS with hw12 | hw3
    · rcases Finset.mem_union.mp hw12 with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨i, _, rfl⟩
        -- Both e1 and e2 contain vOf i! Only 2 edges contain vOf i!
        have hvOf_edges : ∀ e ∈ G.edgeSet, vOf i ∈ e →
            (t i = true ∧ (e = s(Sum.inl (i, .T), Sum.inl (i, .a1)) ∨ e = s(Sum.inl (i, .a1), Sum.inl (i, .b1)))) ∨
            (t i = false ∧ (e = s(Sum.inl (i, .F), Sum.inl (i, .b1)) ∨ e = s(Sum.inl (i, .a1), Sum.inl (i, .b1)))) := by
          intro e he hmem
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hmem
            have hnbr : ∀ z, G.Adj (vOf i) z →
                (t i = true ∧ (z = Sum.inl (i, .T) ∨ z = Sum.inl (i, .b1))) ∨
                (t i = false ∧ (z = Sum.inl (i, .F) ∨ z = Sum.inl (i, .a1))) := by
              intro z hz
              cases hti : t i <;> dsimp [vOf] at hz <;> rw [hti] at hz
              · rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
                · rcases hz with ⟨rfl, h⟩; right; refine ⟨rfl, ?_⟩
                  cases vn <;> solve | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl
                · rcases hz with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
              · rcases z with ⟨i', vn⟩ | ⟨j', cn⟩
                · rcases hz with ⟨rfl, h⟩; left; refine ⟨rfl, ?_⟩
                  cases vn <;> solve | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl
                · rcases hz with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩ <;> cases h
            rcases hmem with rfl | rfl
            · rcases hnbr _ he with ⟨hti, rfl | rfl⟩ | ⟨hti, rfl | rfl⟩
              · left; exact ⟨hti, Or.inl (by simp only [vOf, hti, ↓reduceIte]; exact Sym2.eq_swap)⟩
              · left; exact ⟨hti, Or.inr (by simp only [vOf, hti, ↓reduceIte])⟩
              · right; exact ⟨hti, Or.inl (by simp only [vOf, hti, Bool.false_eq_true, ↓reduceIte]; exact Sym2.eq_swap)⟩
              · right; exact ⟨hti, Or.inr (by simp only [vOf, hti, Bool.false_eq_true, ↓reduceIte]; exact Sym2.eq_swap)⟩
            · rcases hnbr _ he.symm with ⟨hti, rfl | rfl⟩ | ⟨hti, rfl | rfl⟩
              · left; exact ⟨hti, Or.inl (by simp only [vOf, hti, ↓reduceIte])⟩
              · left; exact ⟨hti, Or.inr (by simp only [vOf, hti, ↓reduceIte]; exact Sym2.eq_swap)⟩
              · right; exact ⟨hti, Or.inl (by simp only [vOf, hti, Bool.false_eq_true, ↓reduceIte])⟩
              · right; exact ⟨hti, Or.inr (by simp only [vOf, hti, Bool.false_eq_true, ↓reduceIte])⟩
        -- Distinguish the 2 edges incident to vOf i using some clause j
        rcases hvOf_edges e₁ he₁ hwe1 with ⟨hti, h1 | h1⟩ | ⟨hti, h1 | h1⟩ <;>
        rcases hvOf_edges e₂ he₂ hwe2 with ⟨hti2, h2 | h2⟩ | ⟨hti2, h2 | h2⟩
        all_goals try (rw [hti] at hti2; cases hti2)
        all_goals try exact hne (h1.trans h2.symm)
        -- Remaining 4 cases: {T-a1, a1-b1} (t i = true) or {F-b1, a1-b1} (t i = false)
        · -- e1 = T-a1, e2 = a1-b1
          by_cases hexj : ∃ j : Fin m, clauseOccurs clauses j i
          · obtain ⟨j, hj⟩ := hexj
            rcases (clauseOccurs_iff clauses j i).mp hj with hpos | hneg
            · have hd := hpos_dists i j hpos
              have h9 := hsame (c9 j) (hc9_mem j); rw [h1, h2] at h9
              simp only [edgeDist_mk] at h9
              rw [G.dist_comm (u := Sum.inl (i, .T)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h9
              omega
            · have hd := hneg_dists i j hneg
              have h6 := hsame (c6 j) (hc6_mem j); rw [h1, h2] at h6
              simp only [edgeDist_mk] at h6
              rw [G.dist_comm (u := Sum.inl (i, .T)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h6
              omega
          · push Not at hexj
            let j0 : Fin m := ⟨0, by omega⟩
            have h6 := hsame (c6 j0) (hc6_mem j0); rw [h1, h2] at h6
            simp only [edgeDist_mk] at h6
            rw [G.dist_comm (u := Sum.inl (i, .T)), G.dist_comm (u := Sum.inl (i, .a1)),
                G.dist_comm (u := Sum.inl (i, .b1))] at h6
            have hT := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .T
            have ha := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .a1
            have hb := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .b1
            dsimp only [G, c6] at h6; dsimp only at hT ha hb; omega
        · -- e1 = a1-b1, e2 = T-a1
          by_cases hexj : ∃ j : Fin m, clauseOccurs clauses j i
          · obtain ⟨j, hj⟩ := hexj
            rcases (clauseOccurs_iff clauses j i).mp hj with hpos | hneg
            · have hd := hpos_dists i j hpos
              have h9 := hsame (c9 j) (hc9_mem j); rw [h1, h2] at h9
              simp only [edgeDist_mk] at h9
              rw [G.dist_comm (u := Sum.inl (i, .T)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h9
              omega
            · have hd := hneg_dists i j hneg
              have h6 := hsame (c6 j) (hc6_mem j); rw [h1, h2] at h6
              simp only [edgeDist_mk] at h6
              rw [G.dist_comm (u := Sum.inl (i, .T)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h6
              omega
          · push Not at hexj
            let j0 : Fin m := ⟨0, by omega⟩
            have h6 := hsame (c6 j0) (hc6_mem j0); rw [h1, h2] at h6
            simp only [edgeDist_mk] at h6
            rw [G.dist_comm (u := Sum.inl (i, .T)), G.dist_comm (u := Sum.inl (i, .a1)),
                G.dist_comm (u := Sum.inl (i, .b1))] at h6
            have hT := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .T
            have ha := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .a1
            have hb := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .b1
            dsimp only [G, c6] at h6; dsimp only at hT ha hb; omega
        · -- e1 = F-b1, e2 = a1-b1
          by_cases hexj : ∃ j : Fin m, clauseOccurs clauses j i
          · obtain ⟨j, hj⟩ := hexj
            rcases (clauseOccurs_iff clauses j i).mp hj with hpos | hneg
            · have hd := hpos_dists i j hpos
              have h6 := hsame (c6 j) (hc6_mem j); rw [h1, h2] at h6
              simp only [edgeDist_mk] at h6
              rw [G.dist_comm (u := Sum.inl (i, .F)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h6
              omega
            · have hd := hneg_dists i j hneg
              have h9 := hsame (c9 j) (hc9_mem j); rw [h1, h2] at h9
              simp only [edgeDist_mk] at h9
              rw [G.dist_comm (u := Sum.inl (i, .F)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h9
              omega
          · push Not at hexj
            let j0 : Fin m := ⟨0, by omega⟩
            have h6 := hsame (c6 j0) (hc6_mem j0); rw [h1, h2] at h6
            simp only [edgeDist_mk] at h6
            rw [G.dist_comm (u := Sum.inl (i, .F)), G.dist_comm (u := Sum.inl (i, .a1)),
                G.dist_comm (u := Sum.inl (i, .b1))] at h6
            have hF := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .F
            have ha := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .a1
            have hb := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .b1
            dsimp only [G, c6] at h6; dsimp only at hF ha hb; omega
        · -- e1 = a1-b1, e2 = F-b1
          by_cases hexj : ∃ j : Fin m, clauseOccurs clauses j i
          · obtain ⟨j, hj⟩ := hexj
            rcases (clauseOccurs_iff clauses j i).mp hj with hpos | hneg
            · have hd := hpos_dists i j hpos
              have h6 := hsame (c6 j) (hc6_mem j); rw [h1, h2] at h6
              simp only [edgeDist_mk] at h6
              rw [G.dist_comm (u := Sum.inl (i, .F)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h6
              omega
            · have hd := hneg_dists i j hneg
              have h9 := hsame (c9 j) (hc9_mem j); rw [h1, h2] at h9
              simp only [edgeDist_mk] at h9
              rw [G.dist_comm (u := Sum.inl (i, .F)), G.dist_comm (u := Sum.inl (i, .a1)),
                  G.dist_comm (u := Sum.inl (i, .b1))] at h9
              omega
          · push Not at hexj
            let j0 : Fin m := ⟨0, by omega⟩
            have h6 := hsame (c6 j0) (hc6_mem j0); rw [h1, h2] at h6
            simp only [edgeDist_mk] at h6
            rw [G.dist_comm (u := Sum.inl (i, .F)), G.dist_comm (u := Sum.inl (i, .a1)),
                G.dist_comm (u := Sum.inl (i, .b1))] at h6
            have hF := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .F
            have ha := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .a1
            have hb := satGraph_var_dist_ge_of_no_clause clauses hm i hexj j0 .b1
            dsimp only [G, c6] at h6; dsimp only at hF ha hb; omega
      · rcases Finset.mem_image.mp hw2 with ⟨j, _, rfl⟩
        exact hne ((hmem_c6_only j e₁ he₁ hwe1).trans (hmem_c6_only j e₂ he₂ hwe2).symm)
    · rcases Finset.mem_image.mp hw3 with ⟨j, _, rfl⟩
      exact hne ((hmem_c9_only j e₁ he₁ hwe1).trans (hmem_c9_only j e₂ he₂ hwe2).symm)
  push Not at hL0
  have hL0_2 : ∀ w ∈ S, w ∉ e₂ := fun w hw h => hL0 w hw ((hzero w hw).mpr h)
  -- LAYER 1: some j has edgeDist e1 (c6 j) = 1
  by_cases hL1 : ∃ j : Fin m, edgeDist G e₁ (c6 j) = 1
  · obtain ⟨j, hj1⟩ := hL1
    have hj2 : edgeDist G e₂ (c6 j) = 1 := (hsame (c6 j) (hc6_mem j)).symm.trans hj1
    have hmem_c5 : ∀ e ∈ G.edgeSet, c6 j ∉ e → edgeDist G e (c6 j) = 1 →
        e = s(Sum.inr (j, .c2), Sum.inr (j, .c5)) ∨ e = s(Sum.inr (j, .c5), Sum.inr (j, .c7)) := by
      intro e he hnc6 hd1
      obtain ⟨u, hue, hdu⟩ := hedge_eq_imp_mem hd1
      rw [hc6_eq1_iff] at hdu; subst hdu
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hue
        have hnbr : ∀ z, G.Adj (Sum.inr (j, .c5)) z →
            z = Sum.inr (j, .c2) ∨ z = Sum.inr (j, .c6) ∨ z = Sum.inr (j, .c7) := by
          intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
          · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
          · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
            · cases cn <;> solve | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
            · cases h
        rcases hue with rfl | rfl
        · rcases hnbr _ he with rfl | rfl | rfl
          · exact Or.inl Sym2.eq_swap
          · exact False.elim (hnc6 (by simp [c6]))
          · exact Or.inr rfl
        · rcases hnbr _ he.symm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hnc6 (by simp [c6]))
          · exact Or.inr Sym2.eq_swap
    have hc9_c5 : G.dist (c9 j) (Sum.inr (j, .c5)) = 5 := by
      apply le_antisymm
      · have h25 : G.Adj (Sum.inr (j, .c2)) (Sum.inr (j, .c5)) := Or.inl ⟨rfl, trivial⟩
        have := htri1 _ _ (c9 j) h25; rw [hc9_c2] at this; exact this
      · have := hc9_ge j (Sum.inr (j, .c5)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h15 : 2 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inr (j, .c5)) :=
          satGraph_dist_ge_two hm (by simp) (by rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h)
        have h25 : 1 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inr (j, .c5)) := hconn.pos_dist_of_ne (by simp)
        omega
    have hc9_c7 : 5 ≤ G.dist (c9 j) (Sum.inr (j, .c7)) := by
      have := hc9_ge j (Sum.inr (j, .c7)) (by simp) (by simp) (by simp) (by simp) (by simp)
      have h17 : 2 ≤ G.dist (Sum.inr (j, .c1)) (Sum.inr (j, .c7)) :=
        satGraph_dist_ge_two hm (by simp) (by rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> cases h)
      have h27 : 2 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inr (j, .c7)) :=
        hdist_ge2 (by simp) (by rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h)
      omega
    have h9 := hsame (c9 j) (hc9_mem j)
    rcases hmem_c5 e₁ he₁ (hL0 _ (hc6_mem j)) hj1 with h1 | h1 <;>
    rcases hmem_c5 e₂ he₂ (hL0_2 _ (hc6_mem j)) hj2 with h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at h9; simp only [edgeDist_mk] at h9
      rw [G.dist_comm (u := Sum.inr (j, .c2)), G.dist_comm (u := Sum.inr (j, .c5)),
          G.dist_comm (u := Sum.inr (j, .c7)), hc9_c2, hc9_c5] at h9; omega
    · rw [h1, h2] at h9; simp only [edgeDist_mk] at h9
      rw [G.dist_comm (u := Sum.inr (j, .c2)), G.dist_comm (u := Sum.inr (j, .c5)),
          G.dist_comm (u := Sum.inr (j, .c7)), hc9_c2, hc9_c5] at h9; omega
    · exact hne (h1.trans h2.symm)
  push Not at hL1
  have hL1_2 : ∀ j : Fin m, edgeDist G e₂ (c6 j) ≠ 1 := fun j h => hL1 j ((hsame (c6 j) (hc6_mem j)).trans h)
  -- LAYER 2: some j has edgeDist e1 (c9 j) = 1
  by_cases hL2 : ∃ j : Fin m, edgeDist G e₁ (c9 j) = 1
  · obtain ⟨j, hj1⟩ := hL2
    have hj2 : edgeDist G e₂ (c9 j) = 1 := (hsame (c9 j) (hc9_mem j)).symm.trans hj1
    have hmem_c8 : ∀ e ∈ G.edgeSet, c9 j ∉ e → edgeDist G e (c9 j) = 1 →
        e = s(Sum.inr (j, .c3), Sum.inr (j, .c8)) ∨ e = s(Sum.inr (j, .c8), Sum.inr (j, .c10)) := by
      intro e he hnc9 hd1
      obtain ⟨u, hue, hdu⟩ := hedge_eq_imp_mem hd1
      rw [hc9_eq1_iff] at hdu; subst hdu
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hue
        have hnbr : ∀ z, G.Adj (Sum.inr (j, .c8)) z →
            z = Sum.inr (j, .c3) ∨ z = Sum.inr (j, .c9) ∨ z = Sum.inr (j, .c10) := by
          intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
          · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
          · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
            · cases cn <;> solve | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
            · cases h
        rcases hue with rfl | rfl
        · rcases hnbr _ he with rfl | rfl | rfl
          · exact Or.inl Sym2.eq_swap
          · exact False.elim (hnc9 (by simp [c9]))
          · exact Or.inr rfl
        · rcases hnbr _ he.symm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hnc9 (by simp [c9]))
          · exact Or.inr Sym2.eq_swap
    have hc6_c3 : G.dist (c6 j) (Sum.inr (j, .c3)) = 4 := by
      rw [hc6_eq j _ (by simp) (by simp) (by simp)]
      have hle : G.dist (Sum.inr (j, .c2)) (Sum.inr (j, .c3)) ≤ 2 :=
        SimpleGraph.dist_le (Walk.cons (show G.Adj (Sum.inr (j, .c2)) (Sum.inr (j, .c1)) from Or.inl ⟨rfl, trivial⟩)
          (Walk.cons (show G.Adj (Sum.inr (j, .c1)) (Sum.inr (j, .c3)) from Or.inl ⟨rfl, trivial⟩) Walk.nil))
      have hge : 2 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inr (j, .c3)) :=
        hdist_ge2 (by simp) (by rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h)
      omega
    have hc6_c8 : G.dist (c6 j) (Sum.inr (j, .c8)) = 5 := by
      rw [hc6_eq j _ (by simp) (by simp) (by simp)]
      have hle : G.dist (Sum.inr (j, .c2)) (Sum.inr (j, .c8)) ≤ 3 :=
        SimpleGraph.dist_le (Walk.cons (show G.Adj (Sum.inr (j, .c2)) (Sum.inr (j, .c1)) from Or.inl ⟨rfl, trivial⟩)
          (Walk.cons (show G.Adj (Sum.inr (j, .c1)) (Sum.inr (j, .c3)) from Or.inl ⟨rfl, trivial⟩)
            (Walk.cons (show G.Adj (Sum.inr (j, .c3)) (Sum.inr (j, .c8)) from Or.inl ⟨rfl, trivial⟩) Walk.nil)))
      have hge : 3 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inr (j, .c8)) := by
        apply satGraph_dist_ge_three hm (by simp) (by rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h)
        intro z hz1 hz2
        rcases z with ⟨_, _⟩ | ⟨j', cn⟩
        · rcases hz2 with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz2 with ⟨rfl, h2⟩ | ⟨_, _, h⟩
          · have hcn : cn = .c3 ∨ cn = .c9 ∨ cn = .c10 := by
              cases cn <;> solve | exact False.elim h2 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
            rcases hcn with rfl | rfl | rfl <;> (rcases hz1 with ⟨_, h1⟩ | ⟨_, _, h⟩; exact False.elim h1; cases h)
          · cases h
      omega
    have hc6_c10 : 5 ≤ G.dist (c6 j) (Sum.inr (j, .c10)) := by
      rw [hc6_eq j _ (by simp) (by simp) (by simp)]
      have hge : 3 ≤ G.dist (Sum.inr (j, .c2)) (Sum.inr (j, .c10)) := by
        apply satGraph_dist_ge_three hm (by simp) (by rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h)
        intro z hz1 hz2
        rcases z with ⟨_, _⟩ | ⟨j', cn⟩
        · rcases hz2 with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz2 with ⟨rfl, h2⟩ | ⟨_, _, h⟩
          · have hcn : cn = .c8 := by cases cn <;> solve | exact False.elim h2 | rfl
            subst hcn; rcases hz1 with ⟨_, h1⟩ | ⟨_, _, h⟩; exact False.elim h1; cases h
          · cases h
      omega
    have h6 := hsame (c6 j) (hc6_mem j)
    rcases hmem_c8 e₁ he₁ (hL0 _ (hc9_mem j)) hj1 with h1 | h1 <;>
    rcases hmem_c8 e₂ he₂ (hL0_2 _ (hc9_mem j)) hj2 with h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at h6; simp only [edgeDist_mk] at h6
      rw [G.dist_comm (u := Sum.inr (j, .c3)), G.dist_comm (u := Sum.inr (j, .c8)),
          G.dist_comm (u := Sum.inr (j, .c10)), hc6_c3, hc6_c8] at h6; omega
    · rw [h1, h2] at h6; simp only [edgeDist_mk] at h6
      rw [G.dist_comm (u := Sum.inr (j, .c3)), G.dist_comm (u := Sum.inr (j, .c8)),
          G.dist_comm (u := Sum.inr (j, .c10)), hc6_c3, hc6_c8] at h6; omega
    · exact hne (h1.trans h2.symm)
  push Not at hL2
  have hL2_2 : ∀ j : Fin m, edgeDist G e₂ (c9 j) ≠ 1 := fun j h => hL2 j ((hsame (c9 j) (hc9_mem j)).trans h)
  -- Helper: from Layers 0-2, no edge contains c5 or c8 (or c6, c7, c9, c10)
  have hno_c5 : ∀ e ∈ G.edgeSet, (∀ j, edgeDist G e (c6 j) ≠ 1) → (∀ j, c6 j ∉ e) →
      ∀ j, Sum.inr (j, .c5) ∉ e ∧ Sum.inr (j, .c7) ∉ e := by
    intro e he hne1 hnc6 j
    constructor
    · intro hmem
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hmem
        have hle : edgeDist G s(a, b) (c6 j) ≤ 1 := by
          simp only [edgeDist_mk]
          rcases hmem with rfl | rfl
          · exact (min_le_left _ _).trans (by rw [G.dist_comm, hc6_c5])
          · exact (min_le_right _ _).trans (by rw [G.dist_comm, hc6_c5])
        have hne0 : edgeDist G s(a, b) (c6 j) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (hnc6 j)
        exact hne1 j (by omega)
    · intro hmem
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hmem
        have hnbr7 : ∀ z, G.Adj (Sum.inr (j, .c7)) z → z = Sum.inr (j, .c5) := by
          intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
          · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
          · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
            · cases cn <;> solve | exact False.elim h | rfl
            · cases h
        have h5 : Sum.inr (j, .c5) ∈ s(a, b) := by
          rcases hmem with rfl | rfl
          · rw [hnbr7 _ he]; simp
          · rw [hnbr7 _ he.symm]; simp
        have hle : edgeDist G s(a, b) (c6 j) ≤ 1 := by
          simp only [edgeDist_mk]
          rw [Sym2.mem_iff] at h5
          rcases h5 with rfl | rfl
          · exact (min_le_left _ _).trans (by rw [G.dist_comm, hc6_c5])
          · exact (min_le_right _ _).trans (by rw [G.dist_comm, hc6_c5])
        have hne0 : edgeDist G s(a, b) (c6 j) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (hnc6 j)
        exact hne1 j (by omega)
  have hno_c8 : ∀ e ∈ G.edgeSet, (∀ j, edgeDist G e (c9 j) ≠ 1) → (∀ j, c9 j ∉ e) →
      ∀ j, Sum.inr (j, .c8) ∉ e ∧ Sum.inr (j, .c10) ∉ e := by
    intro e he hne1 hnc9 j
    constructor
    · intro hmem
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hmem
        have hle : edgeDist G s(a, b) (c9 j) ≤ 1 := by
          simp only [edgeDist_mk]
          rcases hmem with rfl | rfl
          · exact (min_le_left _ _).trans (by rw [G.dist_comm, hc9_c8])
          · exact (min_le_right _ _).trans (by rw [G.dist_comm, hc9_c8])
        have hne0 : edgeDist G s(a, b) (c9 j) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (hnc9 j)
        exact hne1 j (by omega)
    · intro hmem
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hmem
        have hnbr10 : ∀ z, G.Adj (Sum.inr (j, .c10)) z → z = Sum.inr (j, .c8) := by
          intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
          · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
          · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
            · cases cn <;> solve | exact False.elim h | rfl
            · cases h
        have h8 : Sum.inr (j, .c8) ∈ s(a, b) := by
          rcases hmem with rfl | rfl
          · rw [hnbr10 _ he]; simp
          · rw [hnbr10 _ he.symm]; simp
        have hle : edgeDist G s(a, b) (c9 j) ≤ 1 := by
          simp only [edgeDist_mk]
          rw [Sym2.mem_iff] at h8
          rcases h8 with rfl | rfl
          · exact (min_le_left _ _).trans (by rw [G.dist_comm, hc9_c8])
          · exact (min_le_right _ _).trans (by rw [G.dist_comm, hc9_c8])
        have hne0 : edgeDist G s(a, b) (c9 j) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (hnc9 j)
        exact hne1 j (by omega)
  -- LAYER 3: some j has edgeDist e1 (c6 j) = 2 (equivalently (j, c2) in e1 and in e2!)
  by_cases hL3 : ∃ j : Fin m, edgeDist G e₁ (c6 j) = 2
  · obtain ⟨j, hj1⟩ := hL3
    have hj2 : edgeDist G e₂ (c6 j) = 2 := (hsame (c6 j) (hc6_mem j)).symm.trans hj1
    have hc2_in : ∀ e ∈ G.edgeSet, (∀ k, edgeDist G e (c6 k) ≠ 1) → (∀ k, c6 k ∉ e) →
        ∀ k, edgeDist G e (c6 k) = 2 → Sum.inr (k, .c2) ∈ e := by
      intro e he hne1 hnc6 k hd2
      obtain ⟨u, hue, hdu⟩ := hedge_eq_imp_mem hd2
      rcases (hc6_eq2_iff k u).mp hdu with rfl | rfl
      · exact hue
      · exact False.elim ((hno_c5 e he hne1 hnc6 k).2 hue)
    have h1_c2 : Sum.inr (j, .c2) ∈ e₁ := hc2_in e₁ he₁ hL1 (fun k => hL0 _ (hc6_mem k)) j hj1
    have h2_c2 : Sum.inr (j, .c2) ∈ e₂ := hc2_in e₂ he₂ hL1_2 (fun k => hL0_2 _ (hc6_mem k)) j hj2
    -- Subcase 3a: another k != j also has edgeDist e1 (c6 k) = 2 -> correcting edge s((j,c2), (k,c2))!
    by_cases hcorr : ∃ k : Fin m, k ≠ j ∧ edgeDist G e₁ (c6 k) = 2
    · obtain ⟨k, hkj, hk1⟩ := hcorr
      have hk2 : edgeDist G e₂ (c6 k) = 2 := (hsame (c6 k) (hc6_mem k)).symm.trans hk1
      have h1_k : Sum.inr (k, .c2) ∈ e₁ := hc2_in e₁ he₁ hL1 (fun r => hL0 _ (hc6_mem r)) k hk1
      have h2_k : Sum.inr (k, .c2) ∈ e₂ := hc2_in e₂ he₂ hL1_2 (fun r => hL0_2 _ (hc6_mem r)) k hk2
      have hpair : ∀ e : Sym2 (SatVert n m), Sum.inr (j, .c2) ∈ e → Sum.inr (k, .c2) ∈ e →
          e = s(Sum.inr (j, .c2), Sum.inr (k, .c2)) := by
        intro e hj_m hk_m
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hj_m hk_m
          rcases hj_m with rfl | rfl <;> rcases hk_m with h | h
          · exact False.elim (hkj (Prod.mk.inj (Sum.inr.inj h)).1)
          · rw [h]
          · rw [h, Sym2.eq_swap]
          · exact False.elim (hkj (Prod.mk.inj (Sum.inr.inj h)).1)
      exact hne ((hpair e₁ h1_c2 h1_k).trans (hpair e₂ h2_c2 h2_k).symm)
    · push Not at hcorr
      have hcorr2 : ∀ k : Fin m, k ≠ j → edgeDist G e₂ (c6 k) ≠ 2 :=
        fun k hkj h => hcorr k hkj ((hsame (c6 k) (hc6_mem k)).trans h)
      -- Classify remaining edges containing (j, c2): either {c1-c2, c2-c4} or X_i - c2!
      have hc2_class : ∀ e ∈ G.edgeSet, Sum.inr (j, .c2) ∈ e →
          (∀ k, edgeDist G e (c6 k) ≠ 1) → (∀ k, c6 k ∉ e) → (∀ k, k ≠ j → edgeDist G e (c6 k) ≠ 2) →
          e = s(Sum.inr (j, .c1), Sum.inr (j, .c2)) ∨
          e = s(Sum.inr (j, .c2), Sum.inr (j, .c4)) ∨
          (∃ (i : Fin n) (x : SatVarNode), G.Adj (Sum.inl (i, x)) (Sum.inr (j, .c2)) ∧ e = s(Sum.inl (i, x), Sum.inr (j, .c2))) := by
        intro e he hmem hne1 hnc6 hncorr
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hmem
          have hnbr : ∀ z, G.Adj (Sum.inr (j, .c2)) z →
              z = Sum.inr (j, .c1) ∨ z = Sum.inr (j, .c4) ∨ z = Sum.inr (j, .c5) ∨
              (∃ k, k ≠ j ∧ z = Sum.inr (k, .c2)) ∨
              (∃ (i : Fin n) (x : SatVarNode), G.Adj (Sum.inl (i, x)) (Sum.inr (j, .c2)) ∧ z = Sum.inl (i, x)) := by
            intro z hz
            rcases z with ⟨i, x⟩ | ⟨k, cn⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, x, hz.symm, rfl⟩)))
            · rcases hz with ⟨rfl, h⟩ | ⟨hkj, _, rfl⟩
              · cases cn <;> solve
                  | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hkj.symm, rfl⟩)))
          have hnot_other : ∀ z, s(Sum.inr (j, .c2), z) = s(a, b) →
              z ≠ Sum.inr (j, .c5) ∧ ∀ k, k ≠ j → z ≠ Sum.inr (k, .c2) := by
            intro z hz
            constructor
            · rintro rfl; exact (hno_c5 s(a, b) he hne1 hnc6 j).1 (by rw [← hz]; simp)
            · intro k hkj rfl
              have hle : edgeDist G s(a, b) (c6 k) ≤ 2 := by
                rw [← hz]; simp only [edgeDist_mk]
                exact (min_le_right _ _).trans (by rw [G.dist_comm, hc6_c2])
              have hne0 : edgeDist G s(a, b) (c6 k) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (hnc6 k)
              have hne1' := hne1 k
              have hne2' := hncorr k hkj
              omega
          rcases hmem with rfl | rfl
          · rcases hnbr b he with rfl | rfl | rfl | ⟨k, hkj, rfl⟩ | ⟨i, x, hadj, rfl⟩
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inl rfl)
            · exact False.elim ((hnot_other _ rfl).1 rfl)
            · exact False.elim ((hnot_other _ rfl).2 k hkj rfl)
            · exact Or.inr (Or.inr ⟨i, x, hadj, Sym2.eq_swap⟩)
          · rcases hnbr a he.symm with rfl | rfl | rfl | ⟨k, hkj, rfl⟩ | ⟨i, x, hadj, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact False.elim ((hnot_other _ Sym2.eq_swap).1 rfl)
            · exact False.elim ((hnot_other _ Sym2.eq_swap).2 k hkj rfl)
            · exact Or.inr (Or.inr ⟨i, x, hadj, rfl⟩)
      have hc9_cross : ∀ (i : Fin n) (x : SatVarNode),
          edgeDist G s(Sum.inl (i, x), Sum.inr (j, .c2)) (c9 j) = 4 := by
        intro i x
        simp only [edgeDist_mk]
        rw [G.dist_comm (u := Sum.inl (i, x)), G.dist_comm (u := Sum.inr (j, .c2)), hc9_c2]
        have := hc9_ge j (Sum.inl (i, x)) (by simp) (by simp) (by simp) (by simp) (by simp)
        have h1 := hconn.pos_dist_of_ne (u := Sum.inr (j, .c1)) (v := Sum.inl (i, x)) (by simp)
        omega
      have hc9_c1c2 : edgeDist G s(Sum.inr (j, .c1), Sum.inr (j, .c2)) (c9 j) = 3 := by
        simp only [edgeDist_mk]; rw [G.dist_comm, G.dist_comm (u := Sum.inr (j, .c2)), hc9_c1, hc9_c2]; rfl
      have hc9_c2c4 : edgeDist G s(Sum.inr (j, .c2), Sum.inr (j, .c4)) (c9 j) = 3 := by
        simp only [edgeDist_mk]; rw [G.dist_comm, G.dist_comm (u := Sum.inr (j, .c4)), hc9_c2, hc9_c4]; rfl
      have h9 := hsame (c9 j) (hc9_mem j)
      rcases hc2_class e₁ he₁ h1_c2 hL1 (fun k => hL0 _ (hc6_mem k)) hcorr with h1 | h1 | ⟨i₁, x₁, ha1, h1⟩ <;>
      rcases hc2_class e₂ he₂ h2_c2 hL1_2 (fun k => hL0_2 _ (hc6_mem k)) hcorr2 with h2 | h2 | ⟨i₂, x₂, ha2, h2⟩
      · exact hne (h1.trans h2.symm)
      · obtain ⟨i, hi, _⟩ := hsat_distinguish j
        have := hsame (vOf i) (hvOf_mem i); rw [h1, h2] at this; exact hi this
      · rw [h1, h2, hc9_c1c2, hc9_cross] at h9; omega
      · obtain ⟨i, hi, _⟩ := hsat_distinguish j
        have := hsame (vOf i) (hvOf_mem i); rw [h1, h2] at this; exact hi this.symm
      · exact hne (h1.trans h2.symm)
      · rw [h1, h2, hc9_c2c4, hc9_cross] at h9; omega
      · rw [h1, h2, hc9_cross, hc9_c1c2] at h9; omega
      · rw [h1, h2, hc9_cross, hc9_c2c4] at h9; omega
      · by_cases hi : i₁ = i₂
        · subst hi
          have hx_eq : x₁ = x₂ := by
            by_contra hne_x
            rcases ha1 with ⟨hp, ⟨_, h⟩ | ⟨rfl, _⟩⟩ | ⟨hn, ⟨rfl, _⟩ | ⟨_, h⟩⟩ | ⟨hno, rfl, _⟩
            · cases h
            · rcases ha2 with ⟨_, ⟨_, h⟩ | ⟨rfl, _⟩⟩ | ⟨hn, _⟩ | ⟨hno, _⟩
              · cases h
              · exact hne_x rfl
              · exact not_pos_and_neg clauses huniq j i₁ ⟨hp, hn⟩
              · exact hno ((clauseOccurs_iff clauses j i₁).mpr (Or.inl hp))
            · rcases ha2 with ⟨hp, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, h⟩⟩ | ⟨_, rfl, _⟩
              · exact not_pos_and_neg clauses huniq j i₁ ⟨hp, hn⟩
              · exact hne_x rfl
              · cases h
              · exact hne_x rfl
            · cases h
            · rcases ha2 with ⟨hp, _⟩ | ⟨hn, _⟩ | ⟨_, rfl, _⟩
              · exact hno ((clauseOccurs_iff clauses j i₁).mpr (Or.inl hp))
              · exact hno ((clauseOccurs_iff clauses j i₁).mpr (Or.inr hn))
              · exact hne_x rfl
          subst hx_eq; exact hne (h1.trans h2.symm)
        · have hv := hsame (vOf i₁) (hvOf_mem i₁); rw [h1, h2] at hv
          obtain ⟨hlt, hle2⟩ := hcross_dist_vOf i₁ x₁ j .c2 ha1
          have hge3 := hvOf_other_var_ge3 i₁ i₂ x₂ (Ne.symm hi)
          simp only [edgeDist_mk] at hv hlt
          rw [G.dist_comm (u := Sum.inl (i₁, x₁)), G.dist_comm (u := Sum.inr (j, .c2))] at hv hlt
          rw [G.dist_comm (u := Sum.inl (i₂, x₂))] at hv
          omega
  push Not at hL3
  have hL3_2 : ∀ j : Fin m, edgeDist G e₂ (c6 j) ≠ 2 := fun j h => hL3 j ((hsame (c6 j) (hc6_mem j)).trans h)
  -- Helper: from Layers 0-3, no edge contains (j, c2)
  have hno_c2 : ∀ e ∈ G.edgeSet, (∀ j, edgeDist G e (c6 j) ≠ 1) → (∀ j, edgeDist G e (c6 j) ≠ 2) →
      (∀ j, c6 j ∉ e) → ∀ j, Sum.inr (j, .c2) ∉ e := by
    intro e he hne1 hne2 hnc6 j hmem
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hmem
      have hle : edgeDist G s(a, b) (c6 j) ≤ 2 := by
        simp only [edgeDist_mk]
        rcases hmem with rfl | rfl
        · exact (min_le_left _ _).trans (by rw [G.dist_comm, hc6_c2])
        · exact (min_le_right _ _).trans (by rw [G.dist_comm, hc6_c2])
      have hne0 : edgeDist G s(a, b) (c6 j) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (hnc6 j)
      have h1 := hne1 j; have h2 := hne2 j; omega
  -- LAYER 4: some j has edgeDist e1 (c9 j) = 2 (equivalently (j, c3) in e1 and in e2!)
  by_cases hL4 : ∃ j : Fin m, edgeDist G e₁ (c9 j) = 2
  · obtain ⟨j, hj1⟩ := hL4
    have hj2 : edgeDist G e₂ (c9 j) = 2 := (hsame (c9 j) (hc9_mem j)).symm.trans hj1
    have hc3_class : ∀ e ∈ G.edgeSet, (∀ k, edgeDist G e (c9 k) ≠ 1) → (∀ k, c9 k ∉ e) →
        edgeDist G e (c9 j) = 2 →
        e = s(Sum.inr (j, .c1), Sum.inr (j, .c3)) ∨ e = s(Sum.inr (j, .c3), Sum.inr (j, .c4)) := by
      intro e he hne1 hnc9 hd2
      obtain ⟨u, hue, hdu⟩ := hedge_eq_imp_mem hd2
      have hu3 : u = Sum.inr (j, .c3) := by
        rcases (hc9_eq2_iff j u).mp hdu with rfl | rfl
        · rfl
        · exact False.elim ((hno_c8 e he hne1 hnc9 j).2 hue)
      subst hu3
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hue
        have hnbr : ∀ z, G.Adj (Sum.inr (j, .c3)) z →
            z = Sum.inr (j, .c1) ∨ z = Sum.inr (j, .c4) ∨ z = Sum.inr (j, .c8) := by
          intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
          · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
          · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
            · cases cn <;> solve | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
            · cases h
        rcases hue with rfl | rfl
        · rcases hnbr b he with rfl | rfl | rfl
          · exact Or.inl Sym2.eq_swap
          · exact Or.inr rfl
          · exact False.elim ((hno_c8 s(Sum.inr (j, .c3), Sum.inr (j, .c8)) he hne1 hnc9 j).1 (by simp))
        · rcases hnbr a he.symm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr Sym2.eq_swap
          · exact False.elim ((hno_c8 s(Sum.inr (j, .c8), Sum.inr (j, .c3)) he hne1 hnc9 j).1 (by simp))
    rcases hc3_class e₁ he₁ hL2 (fun k => hL0 _ (hc9_mem k)) hj1 with h1 | h1 <;>
    rcases hc3_class e₂ he₂ hL2_2 (fun k => hL0_2 _ (hc9_mem k)) hj2 with h2 | h2
    · exact hne (h1.trans h2.symm)
    · obtain ⟨i, _, hi⟩ := hsat_distinguish j
      have := hsame (vOf i) (hvOf_mem i); rw [h1, h2] at this; exact hi this
    · obtain ⟨i, _, hi⟩ := hsat_distinguish j
      have := hsame (vOf i) (hvOf_mem i); rw [h1, h2] at this; exact hi this.symm
    · exact hne (h1.trans h2.symm)
  push Not at hL4
  have hL4_2 : ∀ j : Fin m, edgeDist G e₂ (c9 j) ≠ 2 := fun j h => hL4 j ((hsame (c9 j) (hc9_mem j)).trans h)
  -- Helper: from Layers 0-4, no edge contains (j, c3) or (j, c4)!
  have hno_c34 : ∀ e ∈ G.edgeSet, (∀ j, edgeDist G e (c6 j) ≠ 1) → (∀ j, edgeDist G e (c6 j) ≠ 2) →
      (∀ j, c6 j ∉ e) → (∀ j, edgeDist G e (c9 j) ≠ 1) → (∀ j, edgeDist G e (c9 j) ≠ 2) → (∀ j, c9 j ∉ e) →
      ∀ j, Sum.inr (j, .c3) ∉ e ∧ Sum.inr (j, .c4) ∉ e := by
    intro e he h16 h26 h06 h19 h29 h09 j
    have hnc3 : Sum.inr (j, .c3) ∉ e := by
      intro hmem; induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hmem
        have hle : edgeDist G s(a, b) (c9 j) ≤ 2 := by
          simp only [edgeDist_mk]
          rcases hmem with rfl | rfl
          · exact (min_le_left _ _).trans (by rw [G.dist_comm, hc9_c3])
          · exact (min_le_right _ _).trans (by rw [G.dist_comm, hc9_c3])
        have hne0 : edgeDist G s(a, b) (c9 j) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (h09 j)
        have := h19 j; have := h29 j; omega
    refine ⟨hnc3, fun hmem => ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hmem
      have hnbr : ∀ z, G.Adj (Sum.inr (j, .c4)) z → z = Sum.inr (j, .c2) ∨ z = Sum.inr (j, .c3) := by
        intro z hz; rcases z with ⟨_, _⟩ | ⟨j', cn⟩
        · rcases hz with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩ <;> cases h
        · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
          · cases cn <;> solve | exact False.elim h | exact Or.inl rfl | exact Or.inr rfl
          · cases h
      rcases hmem with rfl | rfl
      · rcases hnbr b he with rfl | rfl
        · exact hno_c2 _ he h16 h26 h06 j (by simp)
        · exact hnc3 (by simp)
      · rcases hnbr a he.symm with rfl | rfl
        · exact hno_c2 _ he h16 h26 h06 j (by simp)
        · exact hnc3 (by simp)
  -- LAYER 5: some j has edgeDist e1 (c9 j) = 3 (equivalently (j, c1) in e1 and e2 -> X_i - c1 edge!)
  by_cases hL5 : ∃ j : Fin m, edgeDist G e₁ (c9 j) = 3
  · obtain ⟨j, hj1⟩ := hL5
    have hj2 : edgeDist G e₂ (c9 j) = 3 := (hsame (c9 j) (hc9_mem j)).symm.trans hj1
    have hc1_class : ∀ e ∈ G.edgeSet, (∀ k, edgeDist G e (c6 k) ≠ 1) → (∀ k, edgeDist G e (c6 k) ≠ 2) →
        (∀ k, c6 k ∉ e) → (∀ k, edgeDist G e (c9 k) ≠ 1) → (∀ k, edgeDist G e (c9 k) ≠ 2) → (∀ k, c9 k ∉ e) →
        edgeDist G e (c9 j) = 3 →
        ∃ (i : Fin n) (x : SatVarNode), G.Adj (Sum.inl (i, x)) (Sum.inr (j, .c1)) ∧ e = s(Sum.inl (i, x), Sum.inr (j, .c1)) := by
      intro e he h16 h26 h06 h19 h29 h09 hd3
      obtain ⟨u, hue, hdu⟩ := hedge_eq_imp_mem hd3
      have hu1 : u = Sum.inr (j, .c1) := by
        rcases (hc9_eq3_iff j u).mp hdu with rfl | rfl
        · rfl
        · exact False.elim ((hno_c34 e he h16 h26 h06 h19 h29 h09 j).2 hue)
      subst hu1
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hue
        have hnbr : ∀ z, G.Adj (Sum.inr (j, .c1)) z →
            z = Sum.inr (j, .c2) ∨ z = Sum.inr (j, .c3) ∨
            ∃ (i : Fin n) (x : SatVarNode), G.Adj (Sum.inl (i, x)) (Sum.inr (j, .c1)) ∧ z = Sum.inl (i, x) := by
          intro z hz; rcases z with ⟨i, x⟩ | ⟨j', cn⟩
          · exact Or.inr (Or.inr ⟨i, x, hz.symm, rfl⟩)
          · rcases hz with ⟨rfl, h⟩ | ⟨_, h, _⟩
            · cases cn <;> solve | exact False.elim h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            · cases h
        rcases hue with rfl | rfl
        · rcases hnbr b he with rfl | rfl | ⟨i, x, hadj, rfl⟩
          · exact False.elim (hno_c2 _ he h16 h26 h06 j (by simp))
          · exact False.elim ((hno_c34 _ he h16 h26 h06 h19 h29 h09 j).1 (by simp))
          · exact ⟨i, x, hadj, Sym2.eq_swap⟩
        · rcases hnbr a he.symm with rfl | rfl | ⟨i, x, hadj, rfl⟩
          · exact False.elim (hno_c2 _ he h16 h26 h06 j (by simp))
          · exact False.elim ((hno_c34 _ he h16 h26 h06 h19 h29 h09 j).1 (by simp))
          · exact ⟨i, x, hadj, rfl⟩
    obtain ⟨i₁, x₁, ha1, h1⟩ := hc1_class e₁ he₁ hL1 hL3 (fun k => hL0 _ (hc6_mem k)) hL2 hL4 (fun k => hL0 _ (hc9_mem k)) hj1
    obtain ⟨i₂, x₂, ha2, h2⟩ := hc1_class e₂ he₂ hL1_2 hL3_2 (fun k => hL0_2 _ (hc6_mem k)) hL2_2 hL4_2 (fun k => hL0_2 _ (hc9_mem k)) hj2
    by_cases hi : i₁ = i₂
    · subst hi
      have hx_eq : x₁ = x₂ := by
        by_contra hne_x
        rcases ha1 with ⟨hp, ⟨rfl, _⟩ | ⟨_, h⟩⟩ | ⟨hn, ⟨_, h⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, h⟩
        · rcases ha2 with ⟨_, ⟨rfl, _⟩ | ⟨_, h⟩⟩ | ⟨hn, _⟩ | ⟨_, _, h⟩
          · exact hne_x rfl
          · cases h
          · exact not_pos_and_neg clauses huniq j i₁ ⟨hp, hn⟩
          · cases h
        · cases h
        · cases h
        · rcases ha2 with ⟨hp, _⟩ | ⟨_, ⟨_, h⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, h⟩
          · exact not_pos_and_neg clauses huniq j i₁ ⟨hp, hn⟩
          · cases h
          · exact hne_x rfl
          · cases h
        · cases h
      subst hx_eq; exact hne (h1.trans h2.symm)
    · have hv := hsame (vOf i₁) (hvOf_mem i₁); rw [h1, h2] at hv
      obtain ⟨hlt, _⟩ := hcross_dist_vOf i₁ x₁ j .c1 ha1
      have hge3 := hvOf_other_var_ge3 i₁ i₂ x₂ (Ne.symm hi)
      simp only [edgeDist_mk] at hv hlt
      rw [G.dist_comm (u := Sum.inl (i₁, x₁)), G.dist_comm (u := Sum.inr (j, .c1))] at hv hlt
      rw [G.dist_comm (u := Sum.inl (i₂, x₂))] at hv
      omega
  push Not at hL5
  have hL5_2 : ∀ j : Fin m, edgeDist G e₂ (c9 j) ≠ 3 := fun j h => hL5 j ((hsame (c9 j) (hc9_mem j)).trans h)
  -- LAYER 6: Neither e1 nor e2 contains ANY clause vertex! So both lie inside truth-setting gadgets X_i!
  have hno_clause : ∀ e ∈ G.edgeSet, (∀ j, edgeDist G e (c6 j) ≠ 1) → (∀ j, edgeDist G e (c6 j) ≠ 2) →
      (∀ j, c6 j ∉ e) → (∀ j, edgeDist G e (c9 j) ≠ 1) → (∀ j, edgeDist G e (c9 j) ≠ 2) →
      (∀ j, edgeDist G e (c9 j) ≠ 3) → (∀ j, c9 j ∉ e) →
      ∀ j cn, Sum.inr (j, cn) ∉ e := by
    intro e he h16 h26 h06 h19 h29 h39 h09 j cn hmem
    cases cn with
    | c6 => exact h06 j hmem
    | c9 => exact h09 j hmem
    | c5 => exact (hno_c5 e he h16 h06 j).1 hmem
    | c7 => exact (hno_c5 e he h16 h06 j).2 hmem
    | c8 => exact (hno_c8 e he h19 h09 j).1 hmem
    | c10 => exact (hno_c8 e he h19 h09 j).2 hmem
    | c2 => exact hno_c2 e he h16 h26 h06 j hmem
    | c3 => exact (hno_c34 e he h16 h26 h06 h19 h29 h09 j).1 hmem
    | c4 => exact (hno_c34 e he h16 h26 h06 h19 h29 h09 j).2 hmem
    | c1 =>
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hmem
        have hle : edgeDist G s(a, b) (c9 j) ≤ 3 := by
          simp only [edgeDist_mk]
          rcases hmem with rfl | rfl
          · exact (min_le_left _ _).trans (by rw [G.dist_comm, hc9_c1])
          · exact (min_le_right _ _).trans (by rw [G.dist_comm, hc9_c1])
        have hne0 : edgeDist G s(a, b) (c9 j) ≠ 0 := mt (edgeDist_eq_zero_iff hconn).mp (h09 j)
        have := h19 j; have := h29 j; have := h39 j; omega
  have hvar_edge : ∀ e ∈ G.edgeSet, (∀ j cn, Sum.inr (j, cn) ∉ e) → (∀ i, vOf i ∉ e) →
      ∃ (i : Fin n) (x y : SatVarNode), satVarAdj x y ∧ e = s(Sum.inl (i, x), Sum.inl (i, y)) ∧
        edgeDist G e (vOf i) ≤ 2 := by
    intro e he hnc hnv
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases u with ⟨i₁, x⟩ | ⟨j, cn⟩
      · rcases v with ⟨i₂, y⟩ | ⟨j, cn⟩
        · rcases he with ⟨rfl, hadj⟩
          refine ⟨i₁, x, y, hadj, rfl, ?_⟩
          simp only [edgeDist_mk, vOf]
          rw [satGraph_var_dist_in_gadget clauses hm huniq i₁ x _,
              satGraph_var_dist_in_gadget clauses hm huniq i₁ y _]
          cases t i₁ <;> cases x <;> cases y <;> solve | exact False.elim hadj | decide
        · exact False.elim (hnc j cn (by simp))
      · exact False.elim (hnc j cn (by simp))
  obtain ⟨i₁, x₁, y₁, ha1, h1, hle1⟩ := hvar_edge e₁ he₁
    (hno_clause e₁ he₁ hL1 hL3 (fun k => hL0 _ (hc6_mem k)) hL2 hL4 hL5 (fun k => hL0 _ (hc9_mem k)))
    (fun i => hL0 _ (hvOf_mem i))
  obtain ⟨i₂, x₂, y₂, ha2, h2, _⟩ := hvar_edge e₂ he₂
    (hno_clause e₂ he₂ hL1_2 hL3_2 (fun k => hL0_2 _ (hc6_mem k)) hL2_2 hL4_2 hL5_2 (fun k => hL0_2 _ (hc9_mem k)))
    (fun i => hL0_2 _ (hvOf_mem i))
  have hi_eq : i₁ = i₂ := by
    by_contra hne_i
    have hv := hsame (vOf i₁) (hvOf_mem i₁); rw [h2] at hv
    have hx2 := hvOf_other_var_ge3 i₁ i₂ x₂ (Ne.symm hne_i)
    have hy2 := hvOf_other_var_ge3 i₁ i₂ y₂ (Ne.symm hne_i)
    simp only [edgeDist_mk] at hv
    rw [G.dist_comm (u := Sum.inl (i₂, x₂)), G.dist_comm (u := Sum.inl (i₂, y₂))] at hv
    have hge3 : 3 ≤ edgeDist G e₁ (vOf i₁) := by
      rw [hv]; exact le_min hx2 hy2
    omega
  subst hi_eq
  -- Both e1 and e2 are non-vOf edges inside X_{i1}!
  -- Classify the 4 non-vOf edges of X_{i1}:
  have hcanon : ∀ (x y : SatVarNode), satVarAdj x y → vOf i₁ ∉ s(Sum.inl (i₁, x), Sum.inl (i₁, y)) →
      (t i₁ = true ∧
        (s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .T), Sum.inl (i₁, .a2)) ∨
         s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .b1), Sum.inl (i₁, .F)) ∨
         s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .a2), Sum.inl (i₁, .b2)) ∨
         s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .b2), Sum.inl (i₁, .F)))) ∨
      (t i₁ = false ∧
        (s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .F), Sum.inl (i₁, .b2)) ∨
         s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .a1), Sum.inl (i₁, .T)) ∨
         s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .b2), Sum.inl (i₁, .a2)) ∨
         s((Sum.inl (i₁, x) : SatVert n m), Sum.inl (i₁, y)) = s(Sum.inl (i₁, .a2), Sum.inl (i₁, .T)))) := by
    intro x y hadj hnv
    cases hti : t i₁
    · right; refine ⟨rfl, ?_⟩
      simp only [vOf, hti, Bool.false_eq_true, ↓reduceIte] at hnv
      cases x <;> cases y <;> solve
        | exact False.elim hadj
        | (apply False.elim; apply hnv; simp)
        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        | exact Or.inr (Or.inr (Or.inr rfl)) | exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · left; refine ⟨rfl, ?_⟩
      simp only [vOf, hti, ↓reduceIte] at hnv
      cases x <;> cases y <;> solve
        | exact False.elim hadj
        | (apply False.elim; apply hnv; simp)
        | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        | exact Or.inr (Or.inr (Or.inr rfl)) | exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
  have hv_same := hsame (vOf i₁) (hvOf_mem i₁)
  -- Pick a clause j to resolve within X_{i1} (one containing i1 if any, else j0)
  have hresolve_Xi : ∀ (ea eb : Sym2 (SatVert n m)),
      edgeDist G ea (vOf i₁) = edgeDist G eb (vOf i₁) →
      (∀ j, edgeDist G ea (c6 j) = edgeDist G eb (c6 j)) →
      (∀ j, edgeDist G ea (c9 j) = edgeDist G eb (c9 j)) →
      ((t i₁ = true ∧
        (ea = s(Sum.inl (i₁, .T), Sum.inl (i₁, .a2)) ∨ ea = s(Sum.inl (i₁, .b1), Sum.inl (i₁, .F)) ∨
         ea = s(Sum.inl (i₁, .a2), Sum.inl (i₁, .b2)) ∨ ea = s(Sum.inl (i₁, .b2), Sum.inl (i₁, .F))) ∧
        (eb = s(Sum.inl (i₁, .T), Sum.inl (i₁, .a2)) ∨ eb = s(Sum.inl (i₁, .b1), Sum.inl (i₁, .F)) ∨
         eb = s(Sum.inl (i₁, .a2), Sum.inl (i₁, .b2)) ∨ eb = s(Sum.inl (i₁, .b2), Sum.inl (i₁, .F)))) ∨
       (t i₁ = false ∧
        (ea = s(Sum.inl (i₁, .F), Sum.inl (i₁, .b2)) ∨ ea = s(Sum.inl (i₁, .a1), Sum.inl (i₁, .T)) ∨
         ea = s(Sum.inl (i₁, .b2), Sum.inl (i₁, .a2)) ∨ ea = s(Sum.inl (i₁, .a2), Sum.inl (i₁, .T))) ∧
        (eb = s(Sum.inl (i₁, .F), Sum.inl (i₁, .b2)) ∨ eb = s(Sum.inl (i₁, .a1), Sum.inl (i₁, .T)) ∨
         eb = s(Sum.inl (i₁, .b2), Sum.inl (i₁, .a2)) ∨ eb = s(Sum.inl (i₁, .a2), Sum.inl (i₁, .T))))) →
      ea = eb := by
    intro ea eb hv hc6s hc9s hcases
    -- First compute distances to vOf i1, and to c6 j / c9 j
    by_cases hexj : ∃ j : Fin m, clauseOccurs clauses j i₁
    · obtain ⟨j, hj⟩ := hexj
      have h6 := hc6s j; have h9 := hc9s j
      rcases (clauseOccurs_iff clauses j i₁).mp hj with hpos | hneg
      · obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := hpos_dists i₁ j hpos
        rcases hcases with ⟨hti, ha, hb⟩ | ⟨hti, ha, hb⟩
        all_goals rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals solve
          | rfl
          | (simp only [edgeDist_mk, vOf, hti, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hv
             simp only [hvar_in] at hv
             exfalso; revert hv; decide)
          | (simp only [edgeDist_mk] at h6
             simp only [G.dist_comm (v := c6 j)] at h6
             omega)
          | (simp only [edgeDist_mk] at h9
             simp only [G.dist_comm (v := c9 j)] at h9
             omega)
      · obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := hneg_dists i₁ j hneg
        rcases hcases with ⟨hti, ha, hb⟩ | ⟨hti, ha, hb⟩
        all_goals rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals solve
          | rfl
          | (simp only [edgeDist_mk, vOf, hti, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hv
             simp only [hvar_in] at hv
             exfalso; revert hv; decide)
          | (simp only [edgeDist_mk] at h6
             simp only [G.dist_comm (v := c6 j)] at h6
             omega)
          | (simp only [edgeDist_mk] at h9
             simp only [G.dist_comm (v := c9 j)] at h9
             omega)
    · push Not at hexj
      let j0 : Fin m := ⟨0, by omega⟩
      have h6 := hc6s j0
      have hT := satGraph_var_dist_ge_of_no_clause clauses hm i₁ hexj j0 .T
      have ha1' := satGraph_var_dist_ge_of_no_clause clauses hm i₁ hexj j0 .a1
      have ha2' := satGraph_var_dist_ge_of_no_clause clauses hm i₁ hexj j0 .a2
      have hb1' := satGraph_var_dist_ge_of_no_clause clauses hm i₁ hexj j0 .b1
      have hb2' := satGraph_var_dist_ge_of_no_clause clauses hm i₁ hexj j0 .b2
      have hF := satGraph_var_dist_ge_of_no_clause clauses hm i₁ hexj j0 .F
      dsimp only at hT ha1' ha2' hb1' hb2' hF
      rcases hcases with ⟨hti, ha, hb⟩ | ⟨hti, ha, hb⟩
      all_goals rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals solve
        | rfl
        | (simp only [edgeDist_mk, vOf, hti, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hv
           simp only [hvar_in] at hv
           exfalso; revert hv; decide)
        | (simp only [edgeDist_mk, c6, G] at h6
           simp only [(satGraph clauses).dist_comm (v := Sum.inr (j0, .c6))] at h6
           omega)
  have hc1 := hcanon x₁ y₁ ha1 (by rw [← h1]; exact hL0 _ (hvOf_mem i₁))
  have hc2 := hcanon x₂ y₂ ha2 (by rw [← h2]; exact hL0_2 _ (hvOf_mem i₁))
  apply hne
  rw [h1, h2]
  apply hresolve_Xi _ _ (by rw [← h1, ← h2]; exact hv_same)
    (fun j => by rw [← h1, ← h2]; exact hsame (c6 j) (hc6_mem j))
    (fun j => by rw [← h1, ← h2]; exact hsame (c9 j) (hc9_mem j))
  rcases hc1 with ⟨h1t, h1e⟩ | ⟨h1t, h1e⟩ <;> rcases hc2 with ⟨h2t, h2e⟩ | ⟨h2t, h2e⟩
  · exact Or.inl ⟨h1t, h1e, h2e⟩
  · rw [h1t] at h2t; cases h2t
  · rw [h1t] at h2t; cases h2t
  · exact Or.inr ⟨h1t, h1e, h2e⟩

end Audit.A3322
