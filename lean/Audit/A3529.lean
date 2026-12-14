import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3529

open scoped Pointwise

/-!
Core definitions and proofs for Morey-Villarreal (arXiv:1012.5329).
-/

/-- A clutter on a finite vertex type `V` with nonempty pairwise incomparable edges. -/
structure Clutter (V : Type*) [DecidableEq V] where
  edges : Finset (Finset V)
  nonempty_mem : ∀ e ∈ edges, e.Nonempty
  antichain : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ⊆ e₂ → e₁ = e₂

/-- Independent (stable) vertex set of a clutter. -/
def Clutter.IsIndepSet {V : Type*} [DecidableEq V] (C : Clutter V) (F : Finset V) : Prop :=
  ∀ e ∈ C.edges, ¬ (e ⊆ F)

instance {V : Type*} [DecidableEq V] (C : Clutter V) : DecidablePred C.IsIndepSet := by
  intro F
  unfold Clutter.IsIndepSet
  infer_instance

/-- Vertex cover of a clutter. -/
def Clutter.IsVertexCover {V : Type*} [DecidableEq V] (C : Clutter V) (S : Finset V) : Prop :=
  ∀ e ∈ C.edges, (S ∩ e).Nonempty

instance {V : Type*} [DecidableEq V] (C : Clutter V) : DecidablePred C.IsVertexCover := by
  intro S
  unfold Clutter.IsVertexCover
  infer_instance

/-- Maximal independent set of a clutter. -/
def Clutter.IsMaxIndep {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) (F : Finset V) : Prop :=
  C.IsIndepSet F ∧ ∀ F', C.IsIndepSet F' → F ⊆ F' → F' = F

instance {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : DecidablePred C.IsMaxIndep := by
  intro F
  unfold Clutter.IsMaxIndep
  infer_instance

/-- Minimal vertex cover of a clutter. -/
def Clutter.IsMinVertexCover {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) (S : Finset V) : Prop :=
  C.IsVertexCover S ∧ ∀ S', C.IsVertexCover S' → S' ⊆ S → S' = S

instance {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : DecidablePred C.IsMinVertexCover := by
  intro S
  unfold Clutter.IsMinVertexCover
  infer_instance

lemma Clutter.isVertexCover_iff_compl_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (S : Finset V) :
    C.IsVertexCover S ↔ C.IsIndepSet (Finset.univ \ S) := by
  constructor
  · intro hS e he hsub
    obtain ⟨v, hv⟩ := hS e he
    rw [Finset.mem_inter] at hv
    have hv' := hsub hv.2
    rw [Finset.mem_sdiff] at hv'
    exact hv'.2 hv.1
  · intro hF e he
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hF e he
    intro v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, fun hvS => ?_⟩
    have : v ∈ S ∩ e := Finset.mem_inter.mpr ⟨hvS, hv⟩
    rw [h] at this
    exact Finset.notMem_empty v this

lemma Clutter.isIndepSet_iff_compl_isVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (F : Finset V) :
    C.IsIndepSet F ↔ C.IsVertexCover (Finset.univ \ F) := by
  rw [C.isVertexCover_iff_compl_isIndepSet]
  have : Finset.univ \ (Finset.univ \ F) = F := by
    ext v; simp
  rw [this]

lemma Clutter.isIndepSet_empty {V : Type*} [DecidableEq V] (C : Clutter V) : C.IsIndepSet ∅ := by
  intro e he hsub
  obtain ⟨v, hv⟩ := C.nonempty_mem e he
  exact Finset.notMem_empty v (hsub hv)

lemma Clutter.isVertexCover_univ {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) :
    C.IsVertexCover Finset.univ := by
  intro e he
  obtain ⟨v, hv⟩ := C.nonempty_mem e he
  exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_univ v, hv⟩⟩

lemma Clutter.exists_maxIndep_superset {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) {F : Finset V} (hF : C.IsIndepSet F) : ∃ M, C.IsMaxIndep M ∧ F ⊆ M := by
  let S := Finset.univ.filter (fun M : Finset V => C.IsIndepSet M ∧ F ⊆ M)
  have hS : S.Nonempty := ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF, Finset.Subset.refl _⟩⟩
  obtain ⟨M, hM, hmax⟩ := S.exists_max_image Finset.card hS
  rw [Finset.mem_filter] at hM
  refine ⟨M, ⟨hM.2.1, fun M' hM' hsub => ?_⟩, hM.2.2⟩
  have hM'S : M' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM', hM.2.2.trans hsub⟩
  have hle := hmax M' hM'S
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

lemma Clutter.exists_minVertexCover_subset {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) {S : Finset V} (hS : C.IsVertexCover S) : ∃ M, C.IsMinVertexCover M ∧ M ⊆ S := by
  have hF : C.IsIndepSet (Finset.univ \ S) := (C.isVertexCover_iff_compl_isIndepSet S).mp hS
  obtain ⟨F', ⟨hF'i, hF'max⟩, hsub⟩ := C.exists_maxIndep_superset hF
  refine ⟨Finset.univ \ F', ⟨(C.isIndepSet_iff_compl_isVertexCover F').mp hF'i, fun S' hS' hS'sub => ?_⟩, ?_⟩
  · have hcompl : F' ⊆ Finset.univ \ S' := by
      intro v hv
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ v, fun hvS' => ?_⟩
      have := hS'sub hvS'
      rw [Finset.mem_sdiff] at this
      exact this.2 hv
    have heq := hF'max (Finset.univ \ S') ((C.isVertexCover_iff_compl_isIndepSet S').mp hS') hcompl
    ext v
    have hv : v ∈ Finset.univ \ S' ↔ v ∈ F' := by rw [heq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
    tauto
  · intro v hv
    rw [Finset.mem_sdiff] at hv
    by_contra hvS
    exact hv.2 (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩))

/-- Stability number `beta_0(C)`. -/
def Clutter.beta0 {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : ℕ :=
  (Finset.univ.filter C.IsIndepSet).sup Finset.card

/-- Covering number `alpha_0(C)`. -/
def Clutter.alpha0 {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : ℕ :=
  ((Finset.univ.filter C.IsVertexCover).image Finset.card).min'
    (Finset.Nonempty.image ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.isVertexCover_univ⟩⟩ _)

/-- Cardinality of a largest minimal vertex cover `alpha_0'(C)`. -/
def Clutter.alpha0' {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : ℕ :=
  (Finset.univ.filter C.IsMinVertexCover).sup Finset.card

/-- Edge independence number (monomial grade) `beta_1(C)`. -/
def Clutter.beta1 {V : Type*} [DecidableEq V] (C : Clutter V) : ℕ :=
  (C.edges.powerset.filter (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)).sup Finset.card

/-- Multiplicity `e(R/I(C))`: number of independent sets of size `beta_0(C)`. -/
def Clutter.multiplicity {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : ℕ :=
  (Finset.univ.filter (fun F : Finset V => C.IsIndepSet F ∧ F.card = C.beta0)).card

lemma Clutter.card_le_beta0 {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) {F : Finset V} (hF : C.IsIndepSet F) : F.card ≤ C.beta0 :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩)

lemma Clutter.exists_indepSet_card_beta0 {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) : ∃ F : Finset V, C.IsIndepSet F ∧ F.card = C.beta0 := by
  have hne : (Finset.univ.filter C.IsIndepSet).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.isIndepSet_empty⟩⟩
  obtain ⟨F, hF, hmax⟩ := (Finset.univ.filter C.IsIndepSet).exists_max_image Finset.card hne
  refine ⟨F, (Finset.mem_filter.mp hF).2, ?_⟩
  apply le_antisymm (C.card_le_beta0 (Finset.mem_filter.mp hF).2)
  exact Finset.sup_le fun G hG => hmax G hG

lemma Clutter.alpha0_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) {S : Finset V} (hS : C.IsVertexCover S) : C.alpha0 ≤ S.card := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, rfl⟩

lemma Clutter.exists_vertexCover_card_alpha0 {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) : ∃ S : Finset V, C.IsVertexCover S ∧ S.card = C.alpha0 := by
  have hmem := Finset.min'_mem ((Finset.univ.filter C.IsVertexCover).image Finset.card)
    (Finset.Nonempty.image ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.isVertexCover_univ⟩⟩ _)
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp hmem
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

lemma Clutter.alpha0_add_beta0 {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) : C.alpha0 + C.beta0 = Fintype.card V := by
  obtain ⟨S, hS, hSc⟩ := C.exists_vertexCover_card_alpha0
  obtain ⟨F, hF, hFc⟩ := C.exists_indepSet_card_beta0
  have h1 : Fintype.card V ≤ C.alpha0 + C.beta0 := by
    have hFi : C.IsIndepSet (Finset.univ \ S) := (C.isVertexCover_iff_compl_isIndepSet S).mp hS
    have hle := C.card_le_beta0 hFi
    have hc : (Finset.univ \ S).card + S.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
    omega
  have h2 : C.alpha0 + C.beta0 ≤ Fintype.card V := by
    have hSc2 : C.IsVertexCover (Finset.univ \ F) := (C.isIndepSet_iff_compl_isVertexCover F).mp hF
    have hle := C.alpha0_le_card hSc2
    have hc : (Finset.univ \ F).card + F.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F), Finset.card_univ]
    omega
  omega

/-- Clutter associated to a finite simple graph on `V`. -/
def Clutter.ofGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Clutter V where
  edges := ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)
    |>.image (fun p => ({p.1, p.2} : Finset V))
  nonempty_mem := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨p.1, Finset.mem_insert_self _ _⟩
  antichain := by
    intro e₁ he₁ e₂ he₂ hsub
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp he₂
    have hne₁ : p₁.1 ≠ p₁.2 := G.ne_of_adj (Finset.mem_filter.mp hp₁).2
    have hne₂ : p₂.1 ≠ p₂.2 := G.ne_of_adj (Finset.mem_filter.mp hp₂).2
    have hc₁ : ({p₁.1, p₁.2} : Finset V).card = 2 := Finset.card_pair hne₁
    have hc₂ : ({p₂.1, p₂.2} : Finset V).card = 2 := Finset.card_pair hne₂
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

lemma Clutter.mem_ofGraph_edges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Finset V) :
    e ∈ (Clutter.ofGraph G).edges ↔ ∃ u v, G.Adj u v ∧ e = {u, v} := by
  simp only [Clutter.ofGraph, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩

lemma Clutter.ofGraph_isIndepSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    (Clutter.ofGraph G).IsIndepSet F ↔ ∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v := by
  constructor
  · intro hF u hu v hv huv
    apply hF {u, v} ((Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, v, huv, rfl⟩)
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · intro hF e he hsub
    obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G e).mp he
    exact hF u (hsub (Finset.mem_insert_self u {v})) v (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) huv

/-- Definition 2.8: `G` is a `B`-graph if it has no isolated vertices and `V(G)` is covered by a family of maximum independent sets. -/
def IsBGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, ∃ w : V, G.Adj v w) ∧
  ∃ 𝒢 : Set (Finset V),
    (∀ C ∈ 𝒢, (Clutter.ofGraph G).IsIndepSet C ∧ C.card = (Clutter.ofGraph G).beta0) ∧
    (∀ v : V, ∃ C ∈ 𝒢, v ∈ C)

/-- Theorem 2.9: If `G` is a `B`-graph, then `beta_0(G) <= alpha_0(G)`. -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBGraph G → (Clutter.ofGraph G).beta0 ≤ (Clutter.ofGraph G).alpha0

theorem prove_claim_1 : claim_1 := by
  intro V _ _ G _ ⟨hnoiso, 𝒢, h𝒢ind, h𝒢cov⟩
  set C := Clutter.ofGraph G
  by_contra hlt
  push_neg at hlt
  obtain ⟨S, hSi, hSc⟩ := C.exists_indepSet_card_beta0
  let N : Finset V → Finset V := fun A =>
    Finset.univ.filter (fun w => ∃ a ∈ A, G.Adj a w)
  let f : Finset V → ℤ := fun A => (N A).card - (A.card : ℤ)
  have hNS_sub : N S ⊆ Finset.univ \ S := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨a, ha, haw⟩ := hw.2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ w, fun hwS => ?_⟩
    exact (Clutter.ofGraph_isIndepSet_iff G S).mp hSi a ha w hwS haw
  have hNS_card : (N S).card ≤ C.alpha0 := by
    have h1 := Finset.card_le_card hNS_sub
    have h2 : (Finset.univ \ S).card + S.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
    have h3 := C.alpha0_add_beta0
    omega
  have hfS_neg : f S < 0 := by
    show ((N S).card : ℤ) - (S.card : ℤ) < 0
    omega
  let P := S.powerset
  have hPne : P.Nonempty := ⟨S, Finset.mem_powerset.mpr (Finset.Subset.refl S)⟩
  obtain ⟨A₀, hA₀P, hA₀min⟩ := P.exists_min_image f hPne
  let Q := P.filter (fun A => f A = f A₀)
  have hQne : Q.Nonempty := ⟨A₀, Finset.mem_filter.mpr ⟨hA₀P, rfl⟩⟩
  obtain ⟨A, hAQ, hAmincard⟩ := Q.exists_min_image Finset.card hQne
  have hAP : A ∈ P := (Finset.mem_filter.mp hAQ).1
  have hAS : A ⊆ S := Finset.mem_powerset.mp hAP
  have hfA_eq : f A = f A₀ := (Finset.mem_filter.mp hAQ).2
  have hfA_min : ∀ B ⊆ S, f A ≤ f B := fun B hB =>
    hfA_eq ▸ hA₀min B (Finset.mem_powerset.mpr hB)
  have hfA_neg : f A < 0 := lt_of_le_of_lt (hfA_min S (Finset.Subset.refl S)) hfS_neg
  have hAne : A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty] at hAe
    subst hAe
    have : f ∅ = 0 := by simp [f, N]
    omega
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨u, hau⟩ := hnoiso a
  have huNA : u ∈ N A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, a, haA, hau⟩
  obtain ⟨I, hI𝒢, huI⟩ := h𝒢cov u
  obtain ⟨hIi, hIc⟩ := h𝒢ind I hI𝒢
  have ha_not_I : a ∉ I := fun haI =>
    (Clutter.ofGraph_isIndepSet_iff G I).mp hIi a haI u huI hau
  let A' := A ∩ I
  have hA'_ssub : A' ⊂ A := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_left, fun heq => ?_⟩
    have : a ∈ A' := heq ▸ haA
    exact ha_not_I (Finset.mem_inter.mp this).2
  have hA'_card_lt : A'.card < A.card := Finset.card_lt_card hA'_ssub
  let J := (I \ N A) ∪ A
  have hJi : C.IsIndepSet J := by
    rw [Clutter.ofGraph_isIndepSet_iff G J]
    intro x hx y hy hxy
    rw [Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (Clutter.ofGraph_isIndepSet_iff G I).mp hIi x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy
    · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, hxy.symm⟩)
    · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hx, hxy⟩)
    · exact (Clutter.ofGraph_isIndepSet_iff G S).mp hSi x (hAS hx) y (hAS hy) hxy
  have hJ_le : J.card ≤ I.card := hIc ▸ C.card_le_beta0 hJi
  have hA_disj_NA : Disjoint A (N A) := by
    rw [Finset.disjoint_left]
    intro x hxA hxNA
    obtain ⟨b, hbA, hbx⟩ := (Finset.mem_filter.mp hxNA).2
    exact (Clutter.ofGraph_isIndepSet_iff G S).mp hSi b (hAS hbA) x (hAS hxA) hbx
  have hJ_inter : (I \ N A) ∩ A = A' := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, A']
    constructor
    · rintro ⟨⟨hxI, _⟩, hxA⟩; exact ⟨hxA, hxI⟩
    · rintro ⟨hxA, hxI⟩; exact ⟨⟨hxI, Finset.disjoint_left.mp hA_disj_NA hxA⟩, hxA⟩
  have hJ_card : J.card + A'.card = (I \ N A).card + A.card := by
    have := Finset.card_union_add_card_inter (I \ N A) A
    simpa [J, hJ_inter] using this
  have hI_split : (I \ N A).card + (I ∩ N A).card = I.card := Finset.card_sdiff_add_card_inter I (N A)
  have hA_split : (A \ I).card + A'.card = A.card := Finset.card_sdiff_add_card_inter A I
  have hstep1 : (A \ I).card ≤ (I ∩ N A).card := by omega
  have hNA'_sub : N A' ⊆ N A \ (I ∩ N A) := by
    intro w hw
    obtain ⟨x, hxA', hxw⟩ := (Finset.mem_filter.mp hw).2
    have hxA : x ∈ A := (Finset.mem_inter.mp hxA').1
    have hxI : x ∈ I := (Finset.mem_inter.mp hxA').2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, x, hxA, hxw⟩, fun hwINA => ?_⟩
    have hwI : w ∈ I := (Finset.mem_inter.mp hwINA).1
    exact (Clutter.ofGraph_isIndepSet_iff G I).mp hIi x hxI w hwI hxw
  have hNA'_card : (N A').card + (I ∩ N A).card ≤ (N A).card := by
    have h1 := Finset.card_le_card hNA'_sub
    have h2 : (N A \ (I ∩ N A)).card + (I ∩ N A).card = (N A).card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
    omega
  have hfA'_le : f A' ≤ f A := by
    show ((N A').card : ℤ) - (A'.card : ℤ) ≤ ((N A).card : ℤ) - (A.card : ℤ)
    omega
  have hA'_sub_S : A' ⊆ S := Finset.inter_subset_left.trans hAS
  have hfA'_ge : f A ≤ f A' := hfA_min A' hA'_sub_S
  have hfA'_eq : f A' = f A₀ := by omega
  have hA'_in_Q : A' ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA'_sub_S, hfA'_eq⟩
  have hcard_le := hAmincard A' hA'_in_Q
  omega

/-- Independence complex `Delta_C` of a clutter `C`. -/
def Clutter.indepComplex {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : Finset (Finset V) :=
  Finset.univ.filter C.IsIndepSet

/-- The `i`-skeleton `Delta^i` of a simplicial complex `Delta`. -/
def skeleton {V : Type*} [DecidableEq V] (Δ : Finset (Finset V)) (i : ℤ) : Finset (Finset V) :=
  Δ.filter (fun F => (F.card : ℤ) - 1 ≤ i)

/-- The pure `i`-skeleton `Delta^[i]` of a simplicial complex `Delta`. -/
def pureSkeleton {V : Type*} [DecidableEq V] (Δ : Finset (Finset V)) (i : ℤ) : Finset (Finset V) :=
  Δ.filter (fun F => ∃ G ∈ Δ, (G.card : ℤ) - 1 = i ∧ F ⊆ G)

/-- Cardinality of a smallest maximal independent set `beta_0'(C)`. -/
def clutterBeta0Prime {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : ℕ :=
  ((Finset.univ.filter C.IsMaxIndep).image Finset.card).min' (by
    obtain ⟨M, hM, _⟩ := C.exists_maxIndep_superset C.isIndepSet_empty
    exact Finset.Nonempty.image ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩ _)

lemma clutterBeta0Prime_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) {M : Finset V} (hM : C.IsMaxIndep M) : clutterBeta0Prime C ≤ M.card := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩, rfl⟩

/-- Lemma 3.30: For a clutter `C` and its independence complex `Delta`, `Delta^[i] = Delta^i` for `i <= beta_0'(C) - 1`. -/
def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Clutter V) (i : ℤ),
    i ≤ (clutterBeta0Prime C : ℤ) - 1 →
    pureSkeleton (Clutter.indepComplex C) i = skeleton (Clutter.indepComplex C) i

theorem prove_claim_2 : claim_2 := by
  intro V _ _ C i hi
  ext F
  simp only [pureSkeleton, skeleton, Clutter.indepComplex, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hFi, G, _, hGdim, hFG⟩
    have hle : F.card ≤ G.card := Finset.card_le_card hFG
    exact ⟨hFi, by omega⟩
  · rintro ⟨hFi, hFdim⟩
    refine ⟨hFi, ?_⟩
    obtain ⟨M, hMmax, hFM⟩ := C.exists_maxIndep_superset hFi
    have hMcard : clutterBeta0Prime C ≤ M.card := clutterBeta0Prime_le_card C hMmax
    have hi_ge : (-1 : ℤ) ≤ i := by omega
    set t : ℕ := (i + 1).toNat
    have ht_eq : (t : ℤ) = i + 1 := Int.toNat_of_nonneg (by omega)
    have hFt : F.card ≤ t := by omega
    have htM : t ≤ M.card := by omega
    have hdiff_card : t - F.card ≤ (M \ F).card := by
      have := Finset.card_sdiff_add_card_eq_card hFM
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff_card
    refine ⟨F ∪ B, ?_, ?_, Finset.subset_union_left⟩
    · intro e he hsub
      apply hMmax.1 e he
      exact hsub.trans (Finset.union_subset hFM (hBsub.trans Finset.sdiff_subset))
    · have hdisj : Disjoint F B := by
        rw [Finset.disjoint_left]
        intro x hxF hxB
        exact (Finset.mem_sdiff.mp (hBsub hxB)).2 hxF
      rw [Finset.card_union_of_disjoint hdisj, hBcard]
      omega

/-- Alexander dual clutter (blocker) `C^v` of a clutter with at least one edge. -/
def Clutter.blocker {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (hE : C.edges.Nonempty) : Clutter V where
  edges := Finset.univ.filter C.IsMinVertexCover
  nonempty_mem := by
    intro S hS
    have hSvc := (Finset.mem_filter.mp hS).2.1
    obtain ⟨e, he⟩ := hE
    obtain ⟨v, hv⟩ := hSvc e he
    exact ⟨v, (Finset.mem_inter.mp hv).1⟩
  antichain := by
    intro S₁ hS₁ S₂ hS₂ hsub
    exact (Finset.mem_filter.mp hS₂).2.2 S₁ (Finset.mem_filter.mp hS₁).2.1 hsub

lemma Clutter.blocker_isVertexCover_iff {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (hE : C.edges.Nonempty) (T : Finset V) :
    (C.blocker hE).IsVertexCover T ↔ ∃ e ∈ C.edges, e ⊆ T := by
  constructor
  · intro hT
    by_contra hno
    push_neg at hno
    have hTi : C.IsIndepSet T := hno
    have hcompl : C.IsVertexCover (Finset.univ \ T) := (C.isIndepSet_iff_compl_isVertexCover T).mp hTi
    obtain ⟨S, hSmin, hSsub⟩ := C.exists_minVertexCover_subset hcompl
    have hSmem : S ∈ (C.blocker hE).edges := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSmin⟩
    obtain ⟨v, hv⟩ := hT S hSmem
    rw [Finset.mem_inter] at hv
    exact (Finset.mem_sdiff.mp (hSsub hv.2)).2 hv.1
  · rintro ⟨e, he, heT⟩ S hS
    have hSvc := (Finset.mem_filter.mp hS).2.1
    obtain ⟨v, hv⟩ := hSvc e he
    rw [Finset.mem_inter] at hv
    exact ⟨v, Finset.mem_inter.mpr ⟨heT hv.2, hv.1⟩⟩

lemma Clutter.blocker_isMinVertexCover_iff {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (hE : C.edges.Nonempty) (T : Finset V) :
    (C.blocker hE).IsMinVertexCover T ↔ T ∈ C.edges := by
  constructor
  · rintro ⟨hTvc, hTmin⟩
    obtain ⟨e, he, heT⟩ := (C.blocker_isVertexCover_iff hE T).mp hTvc
    have hevc : (C.blocker hE).IsVertexCover e := (C.blocker_isVertexCover_iff hE e).mpr ⟨e, he, Finset.Subset.refl e⟩
    have := hTmin e hevc heT
    rwa [← this]
  · intro hT
    refine ⟨(C.blocker_isVertexCover_iff hE T).mpr ⟨T, hT, Finset.Subset.refl T⟩, ?_⟩
    intro T' hT'vc hT'sub
    obtain ⟨e, he, heT'⟩ := (C.blocker_isVertexCover_iff hE T').mp hT'vc
    have heT : e = T := C.antichain e he T hT (heT'.trans hT'sub)
    subst heT
    exact Finset.Subset.antisymm hT'sub heT'

lemma Clutter.multiplicity_eq_card_min_vertex_covers {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) :
    C.multiplicity = (Finset.univ.filter (fun S : Finset V => C.IsVertexCover S ∧ S.card = C.alpha0)).card := by
  unfold Clutter.multiplicity
  refine Finset.card_bij (fun F _ => Finset.univ \ F) ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨Finset.mem_univ _, (C.isIndepSet_iff_compl_isVertexCover F).mp hF.2.1, ?_⟩
    have hc : (Finset.univ \ F).card + F.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F), Finset.card_univ]
    have hab := C.alpha0_add_beta0
    omega
  · intro F₁ _ F₂ _ heq
    ext v
    have h : v ∈ Finset.univ \ F₁ ↔ v ∈ Finset.univ \ F₂ := by rw [heq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h
    tauto
  · intro S hS
    rw [Finset.mem_filter] at hS
    refine ⟨Finset.univ \ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.isVertexCover_iff_compl_isIndepSet S).mp hS.2.1, ?_⟩, ?_⟩
    · have hc : (Finset.univ \ S).card + S.card = Fintype.card V := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
      have hab := C.alpha0_add_beta0
      omega
    · ext v; simp

lemma Clutter.card_vertexCovers_le_pow {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) : ∀ (k : ℕ) (C : Clutter V), (∀ e ∈ C.edges, e.card = d) → k ≤ C.alpha0 →
      (Finset.univ.filter (fun S : Finset V => C.IsVertexCover S ∧ S.card = k)).card ≤ d ^ k := by
  intro k
  induction k with
  | zero =>
    intro C _ _
    have hsub : Finset.univ.filter (fun S : Finset V => C.IsVertexCover S ∧ S.card = 0) ⊆ {∅} := by
      intro S hS
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2.2
    calc (Finset.univ.filter _).card ≤ ({∅} : Finset (Finset V)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton ∅
      _ = d ^ 0 := by simp
  | succ k ih =>
    intro C hunif hle
    have hEne : C.edges.Nonempty := by
      by_contra hEe
      rw [Finset.not_nonempty_iff_eq_empty] at hEe
      have h0 : C.IsVertexCover ∅ := by intro e he; rw [hEe] at he; exact False.elim (Finset.notMem_empty e he)
      have := C.alpha0_le_card h0
      simp at this
      omega
    obtain ⟨e, he⟩ := hEne
    set A := Finset.univ.filter (fun S : Finset V => C.IsVertexCover S ∧ S.card = k + 1)
    have hcov : A ⊆ e.biUnion (fun v => A.filter (fun S => v ∈ S)) := by
      intro S hS
      have hSvc := (Finset.mem_filter.mp hS).2.1
      obtain ⟨v, hv⟩ := hSvc e he
      rw [Finset.mem_inter] at hv
      exact Finset.mem_biUnion.mpr ⟨v, hv.2, Finset.mem_filter.mpr ⟨hS, hv.1⟩⟩
    have hbound : ∀ v ∈ e, (A.filter (fun S => v ∈ S)).card ≤ d ^ k := by
      intro v _
      let Cv : Clutter V := {
        edges := C.edges.filter (fun f => v ∉ f)
        nonempty_mem := fun f hf => C.nonempty_mem f (Finset.mem_filter.mp hf).1
        antichain := fun f₁ hf₁ f₂ hf₂ => C.antichain f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
      }
      have hCv_unif : ∀ f ∈ Cv.edges, f.card = d := fun f hf => hunif f (Finset.mem_filter.mp hf).1
      have hCv_alpha : k ≤ Cv.alpha0 := by
        obtain ⟨T, hTvc, hTcard⟩ := Cv.exists_vertexCover_card_alpha0
        have hins : C.IsVertexCover (insert v T) := by
          intro f hf
          by_cases hvf : v ∈ f
          · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v T, hvf⟩⟩
          · obtain ⟨w, hw⟩ := hTvc f (Finset.mem_filter.mpr ⟨hf, hvf⟩)
            rw [Finset.mem_inter] at hw
            exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hw.1, hw.2⟩⟩
        have h1 := C.alpha0_le_card hins
        have h2 := Finset.card_insert_le v T
        omega
      have hinj : (A.filter (fun S => v ∈ S)).card ≤
          (Finset.univ.filter (fun T : Finset V => Cv.IsVertexCover T ∧ T.card = k)).card := by
        refine Finset.card_le_card_of_injOn (fun S => S.erase v) ?_ ?_
        · intro S hS
          rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
          have hSA := Finset.mem_filter.mp hS.1
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro f hf
            have hf' := Finset.mem_filter.mp hf
            obtain ⟨w, hw⟩ := hSA.2.1 f hf'.1
            rw [Finset.mem_inter] at hw
            refine ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hw.1⟩, hw.2⟩⟩
            intro hweq; subst hweq; exact hf'.2 hw.2
          · rw [Finset.card_erase_of_mem hS.2, hSA.2.2]
            omega
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2
          have hv₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2
          rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂]
          exact congrArg (insert v) heq
      exact hinj.trans (ih Cv hCv_unif hCv_alpha)
    calc A.card ≤ (e.biUnion (fun v => A.filter (fun S => v ∈ S))).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ e, (A.filter (fun S => v ∈ S)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ e, d ^ k := Finset.sum_le_sum hbound
      _ = e.card * d ^ k := by simp
      _ = d ^ (k + 1) := by rw [hunif e he, pow_succ']

/-- Proposition 3.39: If `C` is a `d`-uniform clutter, then `e(R/I(C)) <= d^(alpha_0(C))`. -/
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) (C : Clutter V),
    (∀ e ∈ C.edges, e.card = d) → C.multiplicity ≤ d ^ C.alpha0

theorem prove_claim_3 : claim_3 := by
  intro V _ _ d C hunif
  rw [C.multiplicity_eq_card_min_vertex_covers]
  exact Clutter.card_vertexCovers_le_pow d C.alpha0 C hunif (le_refl _)

/-- Definition 4.30 (MFMC): integral LP-duality optimal solutions exist for every non-negative integral weight vector `alpha`. -/
def Clutter.HasMFMC {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : Prop :=
  ∀ α : V → ℕ, ∃ (x : V → ℕ) (y : Finset V → ℕ),
    (∀ e ∈ C.edges, 1 ≤ ∑ v ∈ e, x v) ∧
    (∀ v : V, ∑ e ∈ C.edges.filter (fun e => v ∈ e), y e ≤ α v) ∧
    (∑ v : V, α v * x v = ∑ e ∈ C.edges, y e)

/-- Definition 4.31: Konig property `alpha_0(C) = beta_1(C)`. -/
def Clutter.HasKonig {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : Prop :=
  C.alpha0 = C.beta1

/-- Minor of a clutter obtained by deleting vertices `D` and contracting vertices `K` (with no edge contained in `K`). -/
noncomputable def Clutter.minor {V : Type*} [DecidableEq V] (C : Clutter V) (D K : Finset V)
    (hK : ∀ e ∈ C.edges, ¬ (e ⊆ K)) : Clutter {v : V // v ∉ D ∧ v ∉ K} where
  edges :=
    let raw := (C.edges.filter (fun e => Disjoint e D)).image (fun e => e \ K)
    let mins := raw.filter (fun f => ∀ g ∈ raw, g ⊆ f → g = f)
    mins.image (fun f => f.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h))
  nonempty_mem := by
    intro e' he'
    obtain ⟨f, hfmins, rfl⟩ := Finset.mem_image.mp he'
    have hfraw := (Finset.mem_filter.mp hfmins).1
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hfraw
    obtain ⟨heE, hdisj⟩ := Finset.mem_filter.mp he
    have hne : (e \ K).Nonempty := Finset.sdiff_nonempty.mpr (hK e heE)
    obtain ⟨v, hv⟩ := hne
    have hv' := Finset.mem_sdiff.mp hv
    have hvD : v ∉ D := Finset.disjoint_left.mp hdisj hv'.1
    exact ⟨⟨v, hvD, hv'.2⟩, Finset.mem_preimage.mpr hv⟩
  antichain := by
    intro e₁' he₁' e₂' he₂' hsub
    obtain ⟨f₁, hf₁mins, rfl⟩ := Finset.mem_image.mp he₁'
    obtain ⟨f₂, hf₂mins, rfl⟩ := Finset.mem_image.mp he₂'
    have hf₁raw := (Finset.mem_filter.mp hf₁mins).1
    have hf₂min := (Finset.mem_filter.mp hf₂mins).2
    have hsubf : f₁ ⊆ f₂ := by
      intro v hv
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hf₁raw
      obtain ⟨_, hdisj₁⟩ := Finset.mem_filter.mp he₁
      have hv' := Finset.mem_sdiff.mp hv
      have hvD : v ∉ D := Finset.disjoint_left.mp hdisj₁ hv'.1
      have hmem : (⟨v, hvD, hv'.2⟩ : {w : V // w ∉ D ∧ w ∉ K}) ∈
          (e₁ \ K).preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h) :=
        Finset.mem_preimage.mpr hv
      exact Finset.mem_preimage.mp (hsub hmem)
    have heq := hf₂min f₁ hf₁raw hsubf
    rw [heq]

lemma Clutter.mem_minor_edges_iff {V : Type*} [DecidableEq V] (C : Clutter V) (D K : Finset V)
    (hK : ∀ e ∈ C.edges, ¬ (e ⊆ K)) (e' : Finset {v : V // v ∉ D ∧ v ∉ K}) :
    e' ∈ (C.minor D K hK).edges ↔
      ∃ f ∈ (C.edges.filter (fun e => Disjoint e D)).image (fun e => e \ K),
        (∀ g ∈ (C.edges.filter (fun e => Disjoint e D)).image (fun e => e \ K), g ⊆ f → g = f) ∧
        f.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h) = e' := by
  unfold Clutter.minor
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨f, ⟨hf1, hf2⟩, rfl⟩; exact ⟨f, hf1, hf2, rfl⟩
  · rintro ⟨f, hf1, hf2, rfl⟩; exact ⟨f, ⟨hf1, hf2⟩, rfl⟩

/-- Packing property: every minor of `C` satisfies the Konig property. -/
def Clutter.HasPacking {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : Prop :=
  ∀ (D K : Finset V) (hK : ∀ e ∈ C.edges, ¬ (e ⊆ K)), (C.minor D K hK).HasKonig

lemma Clutter.beta1_le_alpha0 {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) :
    C.beta1 ≤ C.alpha0 := by
  obtain ⟨S, hSvc, hSc⟩ := C.exists_vertexCover_card_alpha0
  rw [← hSc]
  unfold Clutter.beta1
  apply Finset.sup_le
  intro M hM
  simp only [Finset.mem_filter, Finset.mem_powerset] at hM
  obtain ⟨hMsub', hMdisj⟩ := hM
  by_cases hMe : M.Nonempty
  · obtain ⟨e₀, he₀⟩ := hMe
    obtain ⟨v₀, hv₀⟩ := hSvc e₀ (hMsub' he₀)
    have hex : ∀ e ∈ M, ∃ v ∈ S, v ∈ e := fun e he => by
      obtain ⟨v, hv⟩ := hSvc e (hMsub' he)
      exact ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    let g : Finset V → V := fun e => if h : e ∈ M then (hex e h).choose else v₀
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro e he
      rw [Finset.mem_coe] at he ⊢
      simp only [g, dif_pos he]
      exact (hex e he).choose_spec.1
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_coe] at he₁ he₂
      simp only [g, dif_pos he₁, dif_pos he₂] at heq
      by_contra hne
      have hdisj := hMdisj e₁ he₁ e₂ he₂ hne
      have h1 : (hex e₁ he₁).choose ∈ e₁ := (hex e₁ he₁).choose_spec.2
      have h2 : (hex e₁ he₁).choose ∈ e₂ := heq ▸ (hex e₂ he₂).choose_spec.2
      exact Finset.disjoint_left.mp hdisj h1 h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hMe
    simp [hMe]

lemma Clutter.hasMFMC_implies_hasKonig {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (hM : C.HasMFMC) : C.HasKonig := by
  obtain ⟨x, y, hx, hy, heq⟩ := hM (fun _ => 1)
  have h1 : C.alpha0 ≤ ∑ v : V, x v := by
    let S := Finset.univ.filter (fun v : V => 1 ≤ x v)
    have hSvc : C.IsVertexCover S := by
      intro e he
      have hsum := hx e he
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      have hzero : ∑ v ∈ e, x v = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        by_contra hpos
        have : v ∈ S ∩ e := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩, hv⟩
        rw [hno] at this
        exact Finset.notMem_empty v this
      omega
    calc C.alpha0 ≤ S.card := C.alpha0_le_card hSvc
      _ = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, x v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : V, x v := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h2 : ∑ e ∈ C.edges, y e ≤ C.beta1 := by
    let M := C.edges.filter (fun e => 1 ≤ y e)
    have hy_le_one : ∀ e ∈ C.edges, y e ≤ 1 := by
      intro e he
      obtain ⟨v, hv⟩ := C.nonempty_mem e he
      have hv_sum := hy v
      have he_mem : e ∈ C.edges.filter (fun f => v ∈ f) := Finset.mem_filter.mpr ⟨he, hv⟩
      have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) he_mem
      omega
    have hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hm₁ : e₁ ∈ C.edges.filter (fun f => v ∈ f) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1, hv₁⟩
      have hm₂ : e₂ ∈ C.edges.filter (fun f => v ∈ f) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1, hv₂⟩
      have hpair : ({e₁, e₂} : Finset (Finset V)) ⊆ C.edges.filter (fun f => v ∈ f) := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset (f := y) hpair
      rw [Finset.sum_pair hne] at hsum
      have hy1 := (Finset.mem_filter.mp he₁).2
      have hy2 := (Finset.mem_filter.mp he₂).2
      have hv_sum := hy v
      omega
    have hMle : M.card ≤ C.beta1 := by
      unfold Clutter.beta1
      apply Finset.le_sup (f := Finset.card)
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, hMdisj⟩
    have hsum_eq : ∑ e ∈ C.edges, y e = M.card := by
      calc ∑ e ∈ C.edges, y e = ∑ e ∈ M, y e := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro e he hnotM
            simp only [M, Finset.mem_filter, he, true_and, not_le] at hnotM
            omega
        _ = ∑ _e ∈ M, 1 := by
            apply Finset.sum_congr rfl
            intro e he
            have hge := (Finset.mem_filter.mp he).2
            have hle := hy_le_one e (Finset.mem_filter.mp he).1
            omega
        _ = M.card := by simp
    omega
  have h3 := C.beta1_le_alpha0
  simp only [one_mul] at heq
  unfold Clutter.HasKonig
  omega

lemma Clutter.hasMFMC_minor {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (hM : C.HasMFMC) (D K : Finset V) (hK : ∀ e ∈ C.edges, ¬ (e ⊆ K)) :
    (C.minor D K hK).HasMFMC := by
  intro α'
  let M : ℕ := 1 + ∑ v : {v : V // v ∉ D ∧ v ∉ K}, α' v
  let α : V → ℕ := fun v =>
    if hD : v ∈ D then 0
    else if hK' : v ∈ K then M
    else α' ⟨v, hD, hK'⟩
  obtain ⟨x, y, hx, hy, heq⟩ := hM α
  -- Show x v = 0 for all v in K (using feasible test solution xtilde = 0 on K, 1 outside K)
  have hxK : ∀ v ∈ K, v ∉ D → x v = 0 := by
    intro v hvK hvD
    by_contra hxpos
    have h1 : M ≤ ∑ w : V, α w * x w := by
      have hterm : M ≤ α v * x v := by
        have hαv : α v = M := by simp [α, hvD, hvK]
        rw [hαv]
        exact Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero hxpos)
      exact hterm.trans (Finset.single_le_sum (f := fun w => α w * x w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    -- Weak duality bound: sum_e y e <= sum_{w not in K} α w = M - 1
    let xtilde : V → ℕ := fun w => if w ∈ K then 0 else 1
    have hxtilde_feas : ∀ e ∈ C.edges, 1 ≤ ∑ w ∈ e, xtilde w := by
      intro e he
      obtain ⟨w, hw⟩ := Finset.sdiff_nonempty.mpr (hK e he)
      have hw' := Finset.mem_sdiff.mp hw
      have hterm : 1 ≤ xtilde w := by simp [xtilde, hw'.2]
      exact hterm.trans (Finset.single_le_sum (f := xtilde) (fun _ _ => Nat.zero_le _) hw'.1)
    have hweak : ∑ e ∈ C.edges, y e ≤ ∑ w : V, α w * xtilde w := by
      calc ∑ e ∈ C.edges, y e
          ≤ ∑ e ∈ C.edges, y e * (∑ w ∈ e, xtilde w) :=
            Finset.sum_le_sum fun e he => Nat.le_mul_of_pos_right (y e) (hxtilde_feas e he)
        _ = ∑ e ∈ C.edges, ∑ w ∈ e, y e * xtilde w := by
            apply Finset.sum_congr rfl; intro e _; rw [Finset.mul_sum]
        _ = ∑ w : V, (∑ e ∈ C.edges.filter (fun e => w ∈ e), y e) * xtilde w := by
            simp_rw [Finset.sum_mul, Finset.sum_filter]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro e _
            rw [← Finset.sum_filter]
            apply Finset.sum_congr (by ext w; simp)
            intro w _; rfl
        _ ≤ ∑ w : V, α w * xtilde w :=
            Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right (xtilde w) (hy w)
    have hxt_sum : ∑ w : V, α w * xtilde w = ∑ v : {v : V // v ∉ D ∧ v ∉ K}, α' v := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun w : V => w ∉ D ∧ w ∉ K)))]
      · symm
        refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
        · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
        · intro w hw
          have hw' := (Finset.mem_filter.mp hw).2
          exact ⟨⟨w, hw'⟩, Finset.mem_univ _, rfl⟩
        · intro v _; simp [α, xtilde, v.2.1, v.2.2]
      · intro w _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hnot
        rcases hnot with hD | hK'
        · simp [α, hD]
        · simp [xtilde, hK']
    omega
  -- Show y e = 0 for every edge intersecting D
  have hyD : ∀ e ∈ C.edges, ¬ Disjoint e D → y e = 0 := by
    intro e he hnotdisj
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨v, hve, hvD⟩ := hnotdisj
    have hαv : α v = 0 := by simp [α, hvD]
    have hv_sum := hy v
    rw [hαv] at hv_sum
    have he_mem : e ∈ C.edges.filter (fun f => v ∈ f) := Finset.mem_filter.mpr ⟨he, hve⟩
    have hle := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) he_mem
    omega
  -- Define primal x' on subtype
  let x' : {v : V // v ∉ D ∧ v ∉ K} → ℕ := fun v => x v.1
  -- For each edge e in C.edges disjoint from D, choose a minimal edge pi(e) in (C.minor D K hK).edges with pi(e).map Subtype.val ⊆ e \ K
  set raw := (C.edges.filter (fun e => Disjoint e D)).image (fun e => e \ K)
  set mins := raw.filter (fun f => ∀ g ∈ raw, g ⊆ f → g = f)
  have hpi_ex : ∀ e ∈ C.edges.filter (fun e => Disjoint e D),
      ∃ f ∈ mins, f ⊆ e \ K := by
    intro e he
    have hmem : e \ K ∈ raw := Finset.mem_image.mpr ⟨e, he, rfl⟩
    let S := raw.filter (fun g => g ⊆ e \ K)
    have hSne : S.Nonempty := ⟨e \ K, Finset.mem_filter.mpr ⟨hmem, Finset.Subset.refl _⟩⟩
    obtain ⟨f, hfS, hfmin⟩ := S.exists_min_image Finset.card hSne
    have hf' := Finset.mem_filter.mp hfS
    refine ⟨f, Finset.mem_filter.mpr ⟨hf'.1, fun g hg hgf => ?_⟩, hf'.2⟩
    have hgS : g ∈ S := Finset.mem_filter.mpr ⟨hg, hgf.trans hf'.2⟩
    exact Finset.eq_of_subset_of_card_le hgf (hfmin g hgS)
  let pi : (e : Finset V) → e ∈ C.edges.filter (fun e => Disjoint e D) → Finset V :=
    fun e h => (hpi_ex e h).choose
  have hpi_mem : ∀ (e : Finset V) (h : e ∈ C.edges.filter (fun e => Disjoint e D)), pi e h ∈ mins :=
    fun e h => (hpi_ex e h).choose_spec.1
  have hpi_sub : ∀ (e : Finset V) (h : e ∈ C.edges.filter (fun e => Disjoint e D)), pi e h ⊆ e \ K :=
    fun e h => (hpi_ex e h).choose_spec.2
  let edgeOf : Finset V → Finset {v : V // v ∉ D ∧ v ∉ K} := fun f =>
    f.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h)
  let E_good := C.edges.filter (fun e => Disjoint e D)
  let y' : Finset {v : V // v ∉ D ∧ v ∉ K} → ℕ := fun e' =>
    ∑ e ∈ E_good.filter (fun e => ∃ h : e ∈ E_good, edgeOf (pi e h) = e'), y e
  refine ⟨x', y', ?_, ?_, ?_⟩
  · -- Primal feasibility for x'
    intro e' he'
    obtain ⟨f, hfraw, _, rfl⟩ := (C.mem_minor_edges_iff D K hK e').mp he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hfraw
    obtain ⟨heE, hdisj⟩ := Finset.mem_filter.mp he
    have hxe := hx e heE
    have hsum_eq : ∑ v ∈ edgeOf (e \ K), x' v = ∑ w ∈ e, x w := by
      have h1 : ∑ v ∈ edgeOf (e \ K), x v.1 = ∑ w ∈ e \ K, x w := by
        refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
        · intro v hv; exact Finset.mem_preimage.mp hv
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
        · intro w hw
          have hw' := Finset.mem_sdiff.mp hw
          have hwD : w ∉ D := Finset.disjoint_left.mp hdisj hw'.1
          exact ⟨⟨w, hwD, hw'.2⟩, Finset.mem_preimage.mpr hw, rfl⟩
        · intro _ _; rfl
      rw [show ∑ v ∈ edgeOf (e \ K), x' v = ∑ w ∈ e \ K, x w from h1]
      apply Finset.sum_subset Finset.sdiff_subset
      intro w hwe hnot
      simp only [Finset.mem_sdiff, hwe, true_and, not_not] at hnot
      exact hxK w hnot (Finset.disjoint_left.mp hdisj hwe)
    change 1 ≤ ∑ v ∈ edgeOf (e \ K), x' v
    omega
  · -- Dual feasibility for y'
    intro v
    calc ∑ e' ∈ (C.minor D K hK).edges.filter (fun e' => v ∈ e'), y' e'
        ≤ ∑ e ∈ E_good.filter (fun e => v.1 ∈ e), y e := by
          have hfiber : ∀ e ∈ E_good, (∃ h : e ∈ E_good, edgeOf (pi e h) ∈ (C.minor D K hK).edges.filter (fun e' => v ∈ e')) →
              e ∈ E_good.filter (fun e => v.1 ∈ e) := by
            intro e he ⟨h, hmem⟩
            rw [Finset.mem_filter] at hmem ⊢
            refine ⟨he, ?_⟩
            have hvpi : v.1 ∈ pi e h := Finset.mem_preimage.mp hmem.2
            exact (Finset.mem_sdiff.mp (hpi_sub e h hvpi)).1
          have hsum_eq : ∑ e' ∈ (C.minor D K hK).edges.filter (fun e' => v ∈ e'), y' e' =
              ∑ e ∈ E_good.filter (fun e => ∃ h : e ∈ E_good, edgeOf (pi e h) ∈ (C.minor D K hK).edges.filter (fun e' => v ∈ e')), y e := by
            simp only [y']
            rw [← Finset.sum_biUnion]
            · apply Finset.sum_congr _ (fun _ _ => rfl)
              ext e
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · rintro ⟨e', he', hegood, h, rfl⟩
                exact ⟨hegood, h, he'⟩
              · rintro ⟨hegood, h, hmem⟩
                exact ⟨edgeOf (pi e h), hmem, hegood, h, rfl⟩
            · intro e₁' _ e₂' _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro e h1 h2
              obtain ⟨_, eq1⟩ := (Finset.mem_filter.mp h1).2
              obtain ⟨_, eq2⟩ := (Finset.mem_filter.mp h2).2
              exact hne (eq1.symm.trans eq2)
          rw [hsum_eq]
          apply Finset.sum_le_sum_of_subset
          intro e he
          have he' := Finset.mem_filter.mp he
          exact hfiber e he'.1 he'.2
      _ ≤ ∑ e ∈ C.edges.filter (fun e => v.1 ∈ e), y e := by
          apply Finset.sum_le_sum_of_subset
          intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨(Finset.mem_filter.mp he.1).1, he.2⟩
      _ ≤ α v.1 := hy v.1
      _ = α' v := by simp [α, v.2.1, v.2.2]
  · -- Objective equality
    have hlhs : ∑ v : {v : V // v ∉ D ∧ v ∉ K}, α' v * x' v = ∑ w : V, α w * x w := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun w : V => w ∉ D ∧ w ∉ K)))]
      · symm
        refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
        · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
        · intro w hw
          have hw' := (Finset.mem_filter.mp hw).2
          exact ⟨⟨w, hw'⟩, Finset.mem_univ _, rfl⟩
        · intro v _; simp [α, x', v.2.1, v.2.2]
      · intro w _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hnot
        rcases hnot with hD | hK'
        · simp [α, hD]
        · by_cases hD' : w ∈ D
          · simp [α, hD']
          · simp [hxK w hK' hD']
    have hrhs : ∑ e' ∈ (C.minor D K hK).edges, y' e' = ∑ e ∈ C.edges, y e := by
      have h1 : ∑ e' ∈ (C.minor D K hK).edges, y' e' = ∑ e ∈ E_good, y e := by
        simp only [y']
        rw [← Finset.sum_biUnion]
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hegood, _, _⟩; exact hegood
          · intro hegood
            refine ⟨edgeOf (pi e hegood), ?_, hegood, hegood, rfl⟩
            have hpm := Finset.mem_filter.mp (hpi_mem e hegood)
            exact (C.mem_minor_edges_iff D K hK _).mpr ⟨pi e hegood, hpm.1, hpm.2, rfl⟩
        · intro e₁' _ e₂' _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e h1 h2
          obtain ⟨_, eq1⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨_, eq2⟩ := (Finset.mem_filter.mp h2).2
          exact hne (eq1.symm.trans eq2)
      rw [h1]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e he hnotgood
      simp only [Finset.mem_filter, he, true_and] at hnotgood
      exact hyD e he hnotgood
    rw [hlhs, hrhs, heq]

/-- Corollary 4.32: If a clutter `C` has the max-flow min-cut property, then `C` has the packing property. -/
def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Clutter V),
    C.HasMFMC → C.HasPacking

theorem prove_claim_4 : claim_4 := by
  intro V _ _ C hM D K hK
  exact (C.minor D K hK).hasMFMC_implies_hasKonig (C.hasMFMC_minor hM D K hK)



/-!
Monomial ideals, edge ideals, and associated primes in `MvPolynomial V K`.
-/

/-- The monomial ideal generated by `{ X^a : a ∈ S }`. -/
noncomputable def monomialIdeal {V : Type*} (K : Type*) [Field K] (S : Set (V →₀ ℕ)) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun a => MvPolynomial.monomial a (1 : K)) '' S)

/-- An ideal of `MvPolynomial V K` is a monomial ideal. -/
def IsMonomialIdeal {V : Type*} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) : Prop :=
  ∃ S : Set (V →₀ ℕ), I = monomialIdeal K S

/-- An ideal of `MvPolynomial V K` is a square-free monomial ideal. -/
def IsSquareFreeMonomialIdeal {V : Type*} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) : Prop :=
  ∃ S : Set (V →₀ ℕ), (∀ a ∈ S, ∀ v, a v ≤ 1) ∧ I = monomialIdeal K S

/-- Exponent vector of a finite set of variables. -/
noncomputable def finsetExp {V : Type*} [DecidableEq V] (e : Finset V) : V →₀ ℕ :=
  ∑ v ∈ e, Finsupp.single v 1

lemma finsetExp_apply {V : Type*} [DecidableEq V] (e : Finset V) (v : V) :
    finsetExp e v = if v ∈ e then 1 else 0 := by
  unfold finsetExp
  induction e using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hv : v = a
    · subst hv; simp [ha]
    · simp [Ne.symm hv, hv]

lemma finsetExp_le_iff {V : Type*} [DecidableEq V] (e : Finset V) (d : V →₀ ℕ) :
    finsetExp e ≤ d ↔ ∀ v ∈ e, 1 ≤ d v := by
  constructor
  · intro h v hv
    have := h v
    rw [finsetExp_apply, if_pos hv] at this
    exact this
  · intro h v
    rw [finsetExp_apply]
    split_ifs with hv
    · exact h v hv
    · exact Nat.zero_le _

lemma prod_X_eq_monomial_finsetExp {V : Type*} [DecidableEq V] (K : Type*) [Field K] (e : Finset V) :
    (∏ v ∈ e, (MvPolynomial.X v : MvPolynomial V K)) = MvPolynomial.monomial (finsetExp e) 1 := by
  induction e using Finset.induction_on with
  | empty => simp [finsetExp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 1
    unfold finsetExp
    rw [Finset.sum_insert ha]

/-- Edge ideal `I(C)` of a clutter `C` in `K[V]`. -/
noncomputable def edgeIdeal {V : Type*} [DecidableEq V] (K : Type*) [Field K] (C : Clutter V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun e : Finset V => ∏ v ∈ e, (MvPolynomial.X v : MvPolynomial V K)) '' (C.edges : Set (Finset V)))

lemma edgeIdeal_eq_monomialIdeal {V : Type*} [DecidableEq V] (K : Type*) [Field K] (C : Clutter V) :
    edgeIdeal K C = monomialIdeal K (finsetExp '' (C.edges : Set (Finset V))) := by
  unfold edgeIdeal monomialIdeal
  congr 1
  ext f
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨finsetExp e, ⟨e, he, rfl⟩, (prod_X_eq_monomial_finsetExp K e).symm⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, prod_X_eq_monomial_finsetExp K e⟩

/-- Edge ideal `I(G)` of a simple graph `G` in `K[V]`. -/
noncomputable def graphEdgeIdeal {V : Type*} [Fintype V] [DecidableEq V] (K : Type*) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Ideal (MvPolynomial V K) :=
  edgeIdeal K (Clutter.ofGraph G)

/-- Monomial prime ideal generated by a subset `A` of variables. -/
noncomputable def varPrime {V : Type*} (K : Type*) [Field K] (A : Finset V) : Ideal (MvPolynomial V K) :=
  Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K)) '' (A : Set V))

lemma varPrime_eq_monomialIdeal {V : Type*} (K : Type*) [Field K] (A : Finset V) :
    varPrime K A = monomialIdeal K ((fun v : V => Finsupp.single v 1) '' (A : Set V)) := by
  unfold varPrime monomialIdeal
  congr 1
  ext f
  simp only [Set.mem_image, Finset.mem_coe, MvPolynomial.X]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨Finsupp.single v 1, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩

/-- Maximal homogeneous ideal `m = (x_1, ..., x_n)` in `K[V]`. -/
noncomputable def maxHomogIdeal {V : Type*} [Fintype V] (K : Type*) [Field K] : Ideal (MvPolynomial V K) :=
  varPrime K Finset.univ

/-- Fundamental characterization of membership in a monomial ideal. -/
lemma mem_monomialIdeal_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (f : MvPolynomial V K) :
    f ∈ monomialIdeal K S ↔ ∀ d ∈ f.support, ∃ a ∈ S, a ≤ d := by
  classical
  constructor
  · intro hf
    let J : Ideal (MvPolynomial V K) := {
      carrier := { g | ∀ d ∈ g.support, ∃ a ∈ S, a ≤ d }
      add_mem' := fun {g₁ g₂} h₁ h₂ d hd => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
        · exact h₁ d h
        · exact h₂ d h
      zero_mem' := fun d hd => by simp at hd
      smul_mem' := fun r {g} hg d hd => by
        obtain ⟨d₁, _, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r g hd)
        obtain ⟨a, haS, had₂⟩ := hg d₂ hd₂
        exact ⟨a, haS, had₂.trans le_add_self⟩
    }
    have hle : monomialIdeal K S ≤ J := by
      rw [monomialIdeal, Ideal.span_le]
      rintro _ ⟨a, haS, rfl⟩ d hd
      have hda : d = a := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rw [hda]
      exact ⟨a, haS, le_refl a⟩
    exact hle hf
  · intro hf
    rw [f.as_sum]
    apply Ideal.sum_mem
    intro d hd
    obtain ⟨a, haS, had⟩ := hf d hd
    have hdecomp : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.monomial (d - a) (f.coeff d) * MvPolynomial.monomial a 1 := by
      rw [MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le had]
    rw [hdecomp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, haS, rfl⟩)

lemma monomial_mem_monomialIdeal_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (d : V →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈ monomialIdeal K S ↔ ∃ a ∈ S, a ≤ d := by
  rw [mem_monomialIdeal_iff]
  simp [MvPolynomial.support_monomial]

lemma monomial_mem_monomialIdeal_of_le {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    {S : Set (V →₀ ℕ)} {d₁ d₂ : V →₀ ℕ} (h : d₁ ≤ d₂)
    (h1 : MvPolynomial.monomial d₁ (1 : K) ∈ monomialIdeal K S) :
    MvPolynomial.monomial d₂ (1 : K) ∈ monomialIdeal K S := by
  rw [monomial_mem_monomialIdeal_iff] at h1 ⊢
  obtain ⟨a, haS, had⟩ := h1
  exact ⟨a, haS, had.trans h⟩

lemma mem_varPrime_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K] (A : Finset V) (f : MvPolynomial V K) :
    f ∈ varPrime K A ↔ ∀ d ∈ f.support, ∃ v ∈ A, 1 ≤ d v := by
  rw [varPrime_eq_monomialIdeal, mem_monomialIdeal_iff]
  constructor
  · intro h d hd
    obtain ⟨_, ⟨v, hvA, rfl⟩, hle⟩ := h d hd
    exact ⟨v, hvA, by simpa using hle v⟩
  · intro h d hd
    obtain ⟨v, hvA, hdv⟩ := h d hd
    refine ⟨Finsupp.single v 1, ⟨v, hvA, rfl⟩, ?_⟩
    intro w
    by_cases hvw : w = v
    · subst hvw; simpa using hdv
    · simp [Finsupp.single_apply, Ne.symm hvw]

lemma varPrime_isPrime {V : Type*} [DecidableEq V] (K : Type*) [Field K] (A : Finset V) :
    (varPrime K A).IsPrime := by
  let φ : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
    MvPolynomial.aeval (fun v : V => if v ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X v)
  have hker : RingHom.ker φ.toRingHom = varPrime K A := by
    ext f
    rw [RingHom.mem_ker, mem_varPrime_iff]
    change φ f = 0 ↔ _
    constructor
    · intro hf d hd
      by_contra hno
      push_neg at hno
      have hcoeff : (φ f).coeff d = f.coeff d := by
        have hsum : φ f = ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) * ∏ v ∈ e.support, (if v ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X v) ^ (e v) := by
          conv_lhs => rw [f.as_sum]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro e _
          rw [MvPolynomial.monomial_eq, map_mul]
          congr 1
          · exact MvPolynomial.aeval_C _ _
          · rw [Finsupp.prod, map_prod]
            apply Finset.prod_congr rfl
            intro v _
            rw [map_pow]
            congr 1
            exact MvPolynomial.aeval_X _ _
        rw [hsum, MvPolynomial.coeff_sum]
        have hterm : ∀ e ∈ f.support,
            (MvPolynomial.C (f.coeff e) * ∏ v ∈ e.support, (if v ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X v) ^ (e v)).coeff d =
            if e = d then f.coeff d else 0 := by
          intro e _
          by_cases hA : ∃ v ∈ A, 1 ≤ e v
          · obtain ⟨v, hvA, hev⟩ := hA
            have hvsupp : v ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
            have hprod0 : (∏ u ∈ e.support, (if u ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X u) ^ (e u)) = 0 := by
              apply Finset.prod_eq_zero hvsupp
              rw [if_pos hvA, zero_pow (by omega)]
            rw [hprod0, mul_zero, MvPolynomial.coeff_zero]
            have hne : e ≠ d := by
              intro heq; subst heq; exact absurd hev (not_le.mpr (hno v hvA))
            simp [hne]
          · push Not at hA
            have hprod : (∏ u ∈ e.support, (if u ∈ A then (0 : MvPolynomial V K) else MvPolynomial.X u) ^ (e u)) =
                MvPolynomial.monomial e 1 := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              apply Finset.prod_congr rfl
              intro u hu
              have huA : u ∉ A := by
                intro hmem
                have := hA u hmem
                have := Finsupp.mem_support_iff.mp hu
                omega
              rw [if_neg huA]
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            split_ifs with hed
            · subst hed; rfl
            · rfl
        rw [Finset.sum_congr rfl hterm]
        simp [hd]
      rw [hf, MvPolynomial.coeff_zero] at hcoeff
      exact (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm
    · intro hf
      rw [f.as_sum, map_sum]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨v, hvA, hdv⟩ := hf d hd
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      have hprod0 : (∏ u ∈ d.support, φ ((MvPolynomial.X u) ^ (d u))) = 0 := by
        have hv_mem : v ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
        apply Finset.prod_eq_zero hv_mem
        rw [map_pow]
        have hX : φ (MvPolynomial.X v) = 0 := by simp [φ, hvA]
        rw [hX, zero_pow (by omega)]
      rw [hprod0, mul_zero]
  rw [← hker]
  exact RingHom.ker_isPrime φ.toRingHom

lemma monomialIdeal_pow {V : Type*} [DecidableEq V] {K : Type*} [Field K] (S : Set (V →₀ ℕ)) (t : ℕ) :
    (monomialIdeal K S) ^ t =
      monomialIdeal K { b : V →₀ ℕ | ∃ l : List (V →₀ ℕ), l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
  classical
  induction t with
  | zero =>
    rw [pow_zero]
    ext f
    rw [mem_monomialIdeal_iff, Ideal.one_eq_top]
    simp only [Submodule.mem_top, true_iff]
    intro d _
    exact ⟨0, ⟨[], rfl, (by simp), rfl⟩, fun _ => Nat.zero_le _⟩
  | succ t ih =>
    rw [pow_succ, ih]
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro f hf g hg
      rw [mem_monomialIdeal_iff] at hf hg ⊢
      intro d hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hd)
      obtain ⟨b, ⟨l, hlen, hlS, rfl⟩, hbd₁⟩ := hf d₁ hd₁
      obtain ⟨a, haS, had₂⟩ := hg d₂ hd₂
      refine ⟨a + l.sum, ⟨a :: l, by simp [hlen], ?_, by simp⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact haS
        · exact hlS x hx'
      · rw [add_comm]
        exact add_le_add hbd₁ had₂
    · rw [monomialIdeal, Ideal.span_le]
      rintro _ ⟨b, ⟨l, hlen, hlS, rfl⟩, rfl⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen ⊢
        rw [add_comm, ← mul_one (1 : K), ← MvPolynomial.monomial_mul]
        apply Ideal.mul_mem_mul
        · rw [monomial_mem_monomialIdeal_iff]
          exact ⟨l'.sum, ⟨l', hlen, fun x hx => hlS x (List.mem_cons_of_mem a hx), rfl⟩, le_refl _⟩
        · rw [monomial_mem_monomialIdeal_iff]
          exact ⟨a, hlS a List.mem_cons_self, le_refl _⟩

lemma monomial_mem_monomialIdeal_pow_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (t : ℕ) (d : V →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈ (monomialIdeal K S) ^ t ↔
      ∃ l : List (V →₀ ℕ), l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum ≤ d := by
  rw [monomialIdeal_pow, monomial_mem_monomialIdeal_iff]
  constructor
  · rintro ⟨_, ⟨l, hlen, hlS, rfl⟩, hle⟩; exact ⟨l, hlen, hlS, hle⟩
  · rintro ⟨l, hlen, hlS, hle⟩; exact ⟨l.sum, ⟨l, hlen, hlS, rfl⟩, hle⟩

lemma mem_colon_monomial_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (d : V →₀ ℕ) (r : MvPolynomial V K) :
    r ∈ (monomialIdeal K S).colon {MvPolynomial.monomial d (1 : K)} ↔
      ∀ e ∈ r.support, MvPolynomial.monomial (e + d) (1 : K) ∈ monomialIdeal K S := by
  classical
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_monomialIdeal_iff]
  constructor
  · intro h e he
    rw [monomial_mem_monomialIdeal_iff]
    have hcoeff : (r * MvPolynomial.monomial d (1 : K)).coeff (e + d) = r.coeff e := by
      rw [MvPolynomial.coeff_mul_monomial', if_pos le_add_self, add_tsub_cancel_right, mul_one]
    have hsupp : e + d ∈ (r * MvPolynomial.monomial d (1 : K)).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.mp he
    exact h (e + d) hsupp
  · intro h u hu
    obtain ⟨e, he, d', hd', rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r _ hu)
    have hd'eq : d' = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
    rw [hd'eq]
    exact (monomial_mem_monomialIdeal_iff S (e + d)).mp (h e he)

lemma colon_monomial_eq_varPrime_iff {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (d : V →₀ ℕ) (A : Finset V) :
    (monomialIdeal K S).colon {MvPolynomial.monomial d (1 : K)} = varPrime K A ↔
      (∀ v ∈ A, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ monomialIdeal K S) ∧
      (∀ e : V →₀ ℕ, (∀ v ∈ A, e v = 0) → MvPolynomial.monomial (d + e) (1 : K) ∉ monomialIdeal K S) := by
  constructor
  · intro heq
    constructor
    · intro v hvA
      have hXv : (MvPolynomial.X v : MvPolynomial V K) ∈ varPrime K A :=
        Ideal.subset_span ⟨v, hvA, rfl⟩
      rw [← heq, Submodule.mem_colon_singleton, smul_eq_mul] at hXv
      have hmul : (MvPolynomial.X v : MvPolynomial V K) * MvPolynomial.monomial d 1 =
          MvPolynomial.monomial (d + Finsupp.single v 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
      rwa [hmul] at hXv
    · intro e heA hmem
      have h1 : MvPolynomial.monomial e (1 : K) ∈ (monomialIdeal K S).colon {MvPolynomial.monomial d 1} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul, one_mul, add_comm]
        exact hmem
      rw [heq, mem_varPrime_iff] at h1
      have hesupp : e ∈ (MvPolynomial.monomial e (1 : K)).support := by simp
      obtain ⟨v, hvA, hge⟩ := h1 e hesupp
      have := heA v hvA
      omega
  · rintro ⟨h1, h2⟩
    ext r
    rw [mem_colon_monomial_iff, mem_varPrime_iff]
    constructor
    · intro hr e he
      by_contra hno
      push_neg at hno
      have he0 : ∀ v ∈ A, e v = 0 := fun v hvA => Nat.lt_one_iff.mp (hno v hvA)
      have hm := hr e he
      rw [add_comm] at hm
      exact h2 e he0 hm
    · intro hr e he
      obtain ⟨v, hvA, hge⟩ := hr e he
      have hle : d + Finsupp.single v 1 ≤ e + d := by
        intro w
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hw : v = w
        · subst hw; simp; omega
        · simp [hw]
      exact monomial_mem_monomialIdeal_of_le hle (h1 v hvA)

lemma mem_associatedPrimes_quotient_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    (J p : Ideal R) :
    p ∈ associatedPrimes R (R ⧸ J) ↔ p.IsPrime ∧ ∃ f : R, p = J.colon {f} := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨hp, x, hx⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨hp, f, ?_⟩
    rw [hx]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hsmul : r • Ideal.Quotient.mk J f = Ideal.Quotient.mk J (r * f) := by
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨hp, f, hf⟩
    refine ⟨hp, Ideal.Quotient.mk J f, ?_⟩
    rw [hf]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hsmul : r • Ideal.Quotient.mk J f = Ideal.Quotient.mk J (r * f) := by
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]

/-- Helper: Lexicographic order on `V ->0 Nat` via an equivalence `V ≃ Fin n`. -/
lemma exists_max_lex_support {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (eV : V ≃ Fin (Fintype.card V)) {f : MvPolynomial V K} (hf : f ≠ 0) :
    ∃ d ∈ f.support, ∀ d' ∈ f.support,
      toLex (fun i => d' (eV.symm i)) ≤ toLex (fun i => d (eV.symm i)) := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  exact f.support.exists_max_image (fun d => toLex (fun i => d (eV.symm i))) hne

lemma lex_add_lt_of_lt_of_le {n : ℕ} {a a' b b' : Fin n → ℕ}
    (h1 : toLex a' < toLex a) (h2 : toLex b' ≤ toLex b) :
    toLex (a' + b') < toLex (a + b) := by
  change ∃ i, (∀ j < i, (a' + b') j = (a + b) j) ∧ (a' + b') i < (a + b) i
  obtain ⟨i₁, h₁eq, h₁lt⟩ : ∃ i, (∀ j < i, a' j = a j) ∧ a' i < a i := h1
  rcases h2.eq_or_lt with h2eq | h2lt
  · have hb : b' = b := ofLex.injective h2eq
    subst hb
    refine ⟨i₁, fun j hj => ?_, ?_⟩
    · simp only [Pi.add_apply, h₁eq j hj]
    · simp only [Pi.add_apply]; omega
  · obtain ⟨i₂, h₂eq, h₂lt⟩ : ∃ i, (∀ j < i, b' j = b j) ∧ b' i < b i := h2lt
    by_cases h12 : i₁ ≤ i₂
    · refine ⟨i₁, fun j hj => ?_, ?_⟩
      · simp only [Pi.add_apply, h₁eq j hj, h₂eq j (lt_of_lt_of_le hj h12)]
      · simp only [Pi.add_apply]
        rcases h12.eq_or_lt with rfl | hlt
        · omega
        · have := h₂eq i₁ hlt; omega
    · have h21 : i₂ < i₁ := not_le.mp h12
      refine ⟨i₂, fun j hj => ?_, ?_⟩
      · simp only [Pi.add_apply, h₁eq j (lt_trans hj h21), h₂eq j hj]
      · simp only [Pi.add_apply]
        have := h₁eq i₂ h21; omega

lemma add_max_lex_mem_support_mul {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (eV : V ≃ Fin (Fintype.card V)) {r f : MvPolynomial V K}
    {e d : V →₀ ℕ} (he : e ∈ r.support) (hd : d ∈ f.support)
    (hemax : ∀ e' ∈ r.support, toLex (fun i => e' (eV.symm i)) ≤ toLex (fun i => e (eV.symm i)))
    (hdmax : ∀ d' ∈ f.support, toLex (fun i => d' (eV.symm i)) ≤ toLex (fun i => d (eV.symm i))) :
    e + d ∈ (r * f).support := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (e, d)]
  · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he) (MvPolynomial.mem_support_iff.mp hd)
  · intro ⟨e', d'⟩ hx hne
    have hsum : e' + d' = e + d := by simpa using hx
    by_cases he' : e' ∈ r.support
    · by_cases hd' : d' ∈ f.support
      · exfalso
        have hle1 := hemax e' he'
        have hle2 := hdmax d' hd'
        have hsum_fn : (fun i => e' (eV.symm i)) + (fun i => d' (eV.symm i)) =
            (fun i => e (eV.symm i)) + (fun i => d (eV.symm i)) := by
          ext i; simp only [Pi.add_apply, ← Finsupp.add_apply, hsum]
        rcases hle1.eq_or_lt with h1eq | h1lt
        · have he'e : e' = e := by
            ext v
            have := congrFun (ofLex.injective h1eq) (eV v)
            simpa using this
          subst he'e
          have hd'd : d' = d := add_left_cancel hsum
          exact hne (Prod.ext rfl hd'd)
        · have hlt := lex_add_lt_of_lt_of_le h1lt hle2
          rw [hsum_fn] at hlt
          exact lt_irrefl _ hlt
      · rw [MvPolynomial.notMem_support_iff.mp hd', mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp he', zero_mul]
  · intro h
    exact False.elim (h (by simp))

/-- Every associated prime of a monomial ideal is a monomial prime `varPrime K A` and equals the colon of a monomial `m`. -/
lemma associatedPrime_monomialIdeal_spec {V : Type*} [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] (S : Set (V →₀ ℕ)) {p : Ideal (MvPolynomial V K)}
    (hp : p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ monomialIdeal K S)) :
    (∃ A : Finset V, p = varPrime K A) ∧
    (∃ d : V →₀ ℕ, p = (monomialIdeal K S).colon {MvPolynomial.monomial d (1 : K)}) := by
  set J := monomialIdeal K S
  obtain ⟨hp_prime, f₀, hf₀⟩ := (mem_associatedPrimes_quotient_iff J p).mp hp
  -- Pick witness f with minimal support cardinality
  let P : ℕ → Prop := fun k => ∃ f : MvPolynomial V K, p = J.colon {f} ∧ f.support.card = k
  have hPex : ∃ k, P k := ⟨f₀.support.card, f₀, hf₀, rfl⟩
  classical
  obtain ⟨f, hf_eq, hf_card⟩ := Nat.find_spec hPex
  have hmin : ∀ g : MvPolynomial V K, p = J.colon {g} → f.support.card ≤ g.support.card := by
    intro g hg
    rw [hf_card]
    exact Nat.find_min' hPex ⟨g, hg, rfl⟩
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0
    have h1 : (1 : MvPolynomial V K) ∈ p := by rw [hf_eq, Submodule.mem_colon_singleton]; simp
    exact hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  -- Claim A: p is closed under taking monomial terms
  have hmon_p : ∀ r : MvPolynomial V K, r ∈ p → ∀ e ∈ r.support, MvPolynomial.monomial e (1 : K) ∈ p := by
    intro r
    induction hrc : r.support.card using Nat.strong_induction_on generalizing r with
    | ind m ih =>
      intro hrp e he
      have hr_ne : r ≠ 0 := MvPolynomial.support_nonempty.mp ⟨e, he⟩
      obtain ⟨emax, hemax_supp, hemax⟩ := exists_max_lex_support eV hr_ne
      obtain ⟨dmax, hdmax_supp, hdmax⟩ := exists_max_lex_support eV hf_ne
      have hrfJ : r * f ∈ J := by rw [← smul_eq_mul, ← Submodule.mem_colon_singleton, ← hf_eq]; exact hrp
      have hadd_supp := add_max_lex_mem_support_mul eV hemax_supp hdmax_supp hemax hdmax
      have hadd_J : MvPolynomial.monomial (emax + dmax) (1 : K) ∈ J := by
        rw [monomial_mem_monomialIdeal_iff]
        exact (mem_monomialIdeal_iff S (r * f)).mp hrfJ (emax + dmax) hadd_supp
      -- Show monomial emax 1 ∈ p by contradiction with minimality of f.support.card
      have hemax_p : MvPolynomial.monomial emax (1 : K) ∈ p := by
        by_contra hnotp
        let prod := MvPolynomial.monomial emax (1 : K) * f
        let f₁ := ∑ d ∈ prod.support.filter (fun d => MvPolynomial.monomial d (1 : K) ∉ J),
          MvPolynomial.monomial d (prod.coeff d)
        have hdiff_J : prod - f₁ ∈ J := by
          have hdecomp : prod = f₁ + ∑ d ∈ prod.support.filter (fun d => MvPolynomial.monomial d (1 : K) ∈ J),
              MvPolynomial.monomial d (prod.coeff d) := by
            conv_lhs => rw [prod.as_sum]
            rw [← Finset.sum_filter_add_sum_filter_not prod.support (fun d => MvPolynomial.monomial d (1 : K) ∈ J)]
            rw [add_comm]
          rw [hdecomp, add_sub_cancel_left]
          apply Ideal.sum_mem
          intro d hd
          have hdJ := (Finset.mem_filter.mp hd).2
          have hcm : MvPolynomial.monomial d (prod.coeff d) = MvPolynomial.C (prod.coeff d) * MvPolynomial.monomial d 1 := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hcm]
          exact Ideal.mul_mem_left _ _ hdJ
        have hf₁_colon : p = J.colon {f₁} := by
          ext x
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          have hxeq : x * f₁ ∈ J ↔ x * prod ∈ J := by
            constructor
            · intro h
              have : x * prod = x * f₁ + x * (prod - f₁) := by ring
              rw [this]
              exact J.add_mem h (Ideal.mul_mem_left _ _ hdiff_J)
            · intro h
              have : x * f₁ = x * prod - x * (prod - f₁) := by ring
              rw [this]
              exact J.sub_mem h (Ideal.mul_mem_left _ _ hdiff_J)
          rw [hxeq]
          change x ∈ p ↔ x * (MvPolynomial.monomial emax 1 * f) ∈ J
          rw [← mul_assoc, ← smul_eq_mul, ← Submodule.mem_colon_singleton, ← hf_eq]
          constructor
          · intro hx; exact Ideal.mul_mem_right _ _ hx
          · intro hxm
            rcases hp_prime.mem_or_mem hxm with hx | hm
            · exact hx
            · exact False.elim (hnotp hm)
        have hf₁_supp_sub : f₁.support ⊆ (f.support.erase dmax).image (fun d => emax + d) := by
          intro u hu
          have hu_in : u ∈ prod.support.filter (fun d => MvPolynomial.monomial d (1 : K) ∉ J) := by
            have := MvPolynomial.support_sum hu
            rw [Finset.mem_biUnion] at this
            obtain ⟨d, hd, hud⟩ := this
            have hdu : u = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hud)
            rwa [hdu]
          obtain ⟨huprod, hunotJ⟩ := Finset.mem_filter.mp hu_in
          obtain ⟨e', he', d', hd', rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ f huprod)
          have he'eq : e' = emax := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')
          subst he'eq
          refine Finset.mem_image.mpr ⟨d', Finset.mem_erase.mpr ⟨?_, hd'⟩, rfl⟩
          intro hd'eq; subst hd'eq; exact hunotJ hadd_J
        have hlt : f₁.support.card < f.support.card := by
          calc f₁.support.card ≤ ((f.support.erase dmax).image (fun d => emax + d)).card := Finset.card_le_card hf₁_supp_sub
            _ ≤ (f.support.erase dmax).card := Finset.card_image_le
            _ < f.support.card := Finset.card_erase_lt_of_mem hdmax_supp
        have hge := hmin f₁ hf₁_colon
        omega
      by_cases hee : e = emax
      · subst hee; exact hemax_p
      · let r' := r - MvPolynomial.monomial emax (r.coeff emax)
        have hr'p : r' ∈ p := by
          apply p.sub_mem hrp
          have : MvPolynomial.monomial emax (r.coeff emax) = MvPolynomial.C (r.coeff emax) * MvPolynomial.monomial emax 1 := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [this]
          exact Ideal.mul_mem_left _ _ hemax_p
        have hr'_supp : r'.support = r.support.erase emax := by
          ext u
          simp only [r', MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
            Finset.mem_erase]
          by_cases hu : u = emax
          · subst hu; simp
          · simp [Ne.symm hu, hu]
        have hr'_card : r'.support.card < m := by
          rw [hr'_supp, ← hrc]
          exact Finset.card_erase_lt_of_mem hemax_supp
        have he_r' : e ∈ r'.support := by rw [hr'_supp]; exact Finset.mem_erase.mpr ⟨hee, he⟩
        exact ih r'.support.card hr'_card r' rfl hr'p e he_r'
  -- Claim B: p = varPrime K A
  let A := Finset.univ.filter (fun v : V => (MvPolynomial.X v : MvPolynomial V K) ∈ p)
  have hp_eq_var : p = varPrime K A := by
    apply le_antisymm
    · intro r hr
      rw [mem_varPrime_iff]
      intro e he
      have hm : MvPolynomial.monomial e (1 : K) ∈ p := hmon_p r hr e he
      have hprod : (∏ v ∈ e.support, (MvPolynomial.X v : MvPolynomial V K) ^ (e v)) ∈ p := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod] at hm
        exact hm
      by_cases hsupp : e.support.Nonempty
      · obtain ⟨v, hvsupp, hvp⟩ := hp_prime.prod_mem_iff.mp hprod
        have hXv : (MvPolynomial.X v : MvPolynomial V K) ∈ p := hp_prime.mem_of_pow_mem (e v) hvp
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hXv⟩,
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvsupp)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hsupp
        rw [hsupp, Finset.prod_empty] at hprod
        exact False.elim (hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem p hprod isUnit_one))
    · rw [varPrime, Ideal.span_le]
      rintro _ ⟨v, hvA, rfl⟩
      exact (Finset.mem_filter.mp hvA).2
  -- Claim C: ∃ d ∈ f.support, p = J.colon {monomial d 1}
  refine ⟨⟨A, hp_eq_var⟩, ?_⟩
  by_contra hno
  push_neg at hno
  have hle_each : ∀ d ∈ f.support, p ≤ J.colon {MvPolynomial.monomial d (1 : K)} := by
    intro d hd
    rw [hp_eq_var, varPrime, Ideal.span_le]
    rintro _ ⟨v, hvA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    have hXvf : (MvPolynomial.X v : MvPolynomial V K) * f ∈ J := by
      rw [← smul_eq_mul, ← Submodule.mem_colon_singleton, ← hf_eq, hp_eq_var]
      exact Ideal.subset_span ⟨v, hvA, rfl⟩
    have hcoeff : ((MvPolynomial.X v : MvPolynomial V K) * f).coeff (Finsupp.single v 1 + d) = f.coeff d := by
      rw [mul_comm (MvPolynomial.X v) f, MvPolynomial.X, add_comm (Finsupp.single v 1) d,
        MvPolynomial.coeff_mul_monomial, mul_one]
    have hsupp : Finsupp.single v 1 + d ∈ ((MvPolynomial.X v : MvPolynomial V K) * f).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.mp hd
    change MvPolynomial.monomial (Finsupp.single v 1) (1 : K) * MvPolynomial.monomial d 1 ∈ J
    rw [MvPolynomial.monomial_mul, one_mul, monomial_mem_monomialIdeal_iff]
    exact (mem_monomialIdeal_iff S _).mp hXvf _ hsupp
  have hex_wit : ∀ d ∈ f.support, ∃ m : V →₀ ℕ,
      (∀ v ∈ A, m v = 0) ∧ MvPolynomial.monomial (d + m) (1 : K) ∈ J := by
    intro d hd
    by_contra hnot
    push_neg at hnot
    apply hno d
    rw [hp_eq_var, eq_comm, colon_monomial_eq_varPrime_iff]
    refine ⟨fun v hvA => ?_, hnot⟩
    have hXv : (MvPolynomial.X v : MvPolynomial V K) ∈ J.colon {MvPolynomial.monomial d 1} :=
      hle_each d hd (by rw [hp_eq_var]; exact Ideal.subset_span ⟨v, hvA, rfl⟩)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm] at hXv
    exact hXv
  let mOf : (d : V →₀ ℕ) → d ∈ f.support → (V →₀ ℕ) := fun d hd => (hex_wit d hd).choose
  let M : V →₀ ℕ := ∑ d ∈ f.support.attach, mOf d.1 d.2
  have hM_zero : ∀ v ∈ A, M v = 0 := by
    intro v hvA
    have hsum_zero : ∀ s : Finset {x // x ∈ f.support}, (∑ d ∈ s, mOf d.1 d.2) v = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s' hx ihs =>
        rw [Finset.sum_insert hx, Finsupp.add_apply, ihs, add_zero]
        exact (hex_wit x.1 x.2).choose_spec.1 v hvA
    exact hsum_zero f.support.attach
  have hM_in_p : MvPolynomial.monomial M (1 : K) ∈ p := by
    rw [hf_eq, Submodule.mem_colon_singleton, smul_eq_mul]
    rw [f.as_sum, Finset.mul_sum]
    apply Ideal.sum_mem
    intro d hd
    have hle_sum : ∀ (s : Finset {x // x ∈ f.support}) (x : {x // x ∈ f.support}),
        x ∈ s → mOf x.1 x.2 ≤ ∑ y ∈ s, mOf y.1 y.2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ h; exact False.elim (Finset.notMem_empty _ h)
      | insert a s' ha ihs =>
        intro x hx
        rw [Finset.sum_insert ha]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_self_add
        · exact (ihs x hx').trans le_add_self
    have hm_le : mOf d hd ≤ M := hle_sum f.support.attach ⟨d, hd⟩ (Finset.mem_attach _ _)
    have hdm_le : d + mOf d hd ≤ d + M := fun w => Nat.add_le_add_left (hm_le w) (d w)
    have hdm_J : MvPolynomial.monomial (d + M) (1 : K) ∈ J :=
      monomial_mem_monomialIdeal_of_le hdm_le (hex_wit d hd).choose_spec.2
    have hmul : MvPolynomial.monomial M (1 : K) * MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.C (f.coeff d) * MvPolynomial.monomial (d + M) (1 : K) := by
      rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one, add_comm]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ hdm_J
  have hM_supp : M ∈ (MvPolynomial.monomial M (1 : K)).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, if_pos rfl]
    exact one_ne_zero
  rw [hp_eq_var, mem_varPrime_iff] at hM_in_p
  obtain ⟨v, hvA, hvge⟩ := hM_in_p M hM_supp
  have := hM_zero v hvA
  omega

lemma mem_associatedPrimes_subquot_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I J : Ideal R) (p : Ideal R) :
    p ∈ associatedPrimes R (I ⧸ Submodule.comap (Submodule.subtype I) J) ↔
      p.IsPrime ∧ ∃ c ∈ I, p = J.colon {c} := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨hp, x, hx⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨hp, c, hc, ?_⟩
    rw [hx]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hsmul : r • (Submodule.Quotient.mk (⟨c, hc⟩ : I) :
        I ⧸ Submodule.comap (Submodule.subtype I) J) =
        Submodule.Quotient.mk (⟨r * c, Ideal.mul_mem_left I r hc⟩ : I) := rfl
    rw [hsmul, Submodule.Quotient.mk_eq_zero]
    rfl
  · rintro ⟨hp, c, hc, hpc⟩
    refine ⟨hp, Submodule.Quotient.mk (⟨c, hc⟩ : I), ?_⟩
    rw [hpc]
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    have hsmul : r • (Submodule.Quotient.mk (⟨c, hc⟩ : I) :
        I ⧸ Submodule.comap (Submodule.subtype I) J) =
        Submodule.Quotient.mk (⟨r * c, Ideal.mul_mem_left I r hc⟩ : I) := rfl
    rw [hsmul, Submodule.Quotient.mk_eq_zero]
    rfl

lemma monomial_mem_pow_sub_one_of_add_single {V : Type*} [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) {t : ℕ} (ht : 1 ≤ t) {d : V →₀ ℕ} {v : V}
    (hmem : MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ (monomialIdeal K S) ^ t)
    (hnot : MvPolynomial.monomial d (1 : K) ∉ (monomialIdeal K S) ^ t) :
    MvPolynomial.monomial d (1 : K) ∈ (monomialIdeal K S) ^ (t - 1) := by
  classical
  rw [monomial_mem_monomialIdeal_pow_iff] at hmem hnot ⊢
  obtain ⟨l, hlen, hlS, hle⟩ := hmem
  have hnotle : ¬ l.sum ≤ d := fun h => hnot ⟨l, hlen, hlS, h⟩
  have hex : ∃ w : V, d w < l.sum w := by
    by_contra hall
    push_neg at hall
    exact hnotle hall
  obtain ⟨w, hw⟩ := hex
  have hwu : w = v := by
    by_contra hne
    have h1 := hle w
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne), add_zero] at h1
    omega
  rw [hwu] at hw
  have hpos : 0 < l.sum v := by omega
  have hex_a : ∃ a ∈ l, 1 ≤ a v := by
    by_contra hall
    push_neg at hall
    have hzero : l.sum v = 0 := by
      clear hle hnotle hw hpos hlen hlS
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.sum_cons, Finsupp.add_apply]
        have ha0 : a v = 0 := Nat.lt_one_iff.mp (hall a List.mem_cons_self)
        have has0 : as.sum v = 0 := ih (fun b hb => hall b (List.mem_cons_of_mem a hb))
        omega
    omega
  obtain ⟨a, hal, hav⟩ := hex_a
  refine ⟨l.erase a, ?_, ?_, ?_⟩
  · rw [List.length_erase_of_mem hal, hlen]
  · intro b hb
    exact hlS b (List.mem_of_mem_erase hb)
  · have hsum_eq : a + (l.erase a).sum = l.sum := by
      have hp := List.perm_cons_erase hal
      rw [← List.sum_cons]
      exact hp.symm.sum_eq
    intro u
    have hu := hle u
    have hadd : a u + (l.erase a).sum u = l.sum u := by
      rw [← Finsupp.add_apply, hsum_eq]
    by_cases huv : u = v
    · subst huv
      rw [Finsupp.add_apply, Finsupp.single_apply, if_pos rfl] at hu
      omega
    · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm huv), add_zero] at hu
      omega

/-- Lemma 4.4 (as printed): For any monomial ideal `I` and `t ≥ 1`, `Ass(I^(t-1)/I^t) = Ass(R/I^t)`. -/
def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (I : Ideal (MvPolynomial V K)) (t : ℕ),
    IsMonomialIdeal I → 1 ≤ t →
    associatedPrimes (MvPolynomial V K)
      ((I ^ (t - 1) : Ideal (MvPolynomial V K)) ⧸
        (Submodule.comap (Submodule.subtype (I ^ (t - 1))) (I ^ t))) =
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t)

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have hI_mon : IsMonomialIdeal (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) :=
    ⟨∅, by simp [monomialIdeal]⟩
  have heq := h (Fin 1) ℚ (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) 2 hI_mon (by decide)
  have hbot2 : (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) ^ 2 = ⊥ := by
    rw [pow_two, Ideal.mul_bot]
  have hmem_rhs : (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) ∈
      associatedPrimes (MvPolynomial (Fin 1) ℚ)
        (MvPolynomial (Fin 1) ℚ ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) ^ 2) := by
    rw [mem_associatedPrimes_quotient_iff]
    have hbot_prime : (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)).IsPrime := by
      have h : (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) = varPrime ℚ ∅ := by simp [varPrime]
      rw [h]; exact varPrime_isPrime ℚ ∅
    refine ⟨hbot_prime, 1, ?_⟩
    ext r
    simp [Submodule.mem_colon_singleton, smul_eq_mul, hbot2]
  rw [← heq, mem_associatedPrimes_subquot_iff] at hmem_rhs
  obtain ⟨hpr, c, hc, hcolon⟩ := hmem_rhs
  have hc0 : c = 0 := by
    have hbot1 : (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) ^ (2 - 1) = ⊥ := by simp
    rw [hbot1, Ideal.mem_bot] at hc
    exact hc
  subst hc0
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) := by
    rw [hcolon, Submodule.mem_colon_singleton, smul_eq_mul, mul_zero]
    exact Ideal.zero_mem _
  exact hpr.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

lemma list_sum_apply_eq_zero {V : Type*} (l : List (V →₀ ℕ)) (v : V)
    (h : ∀ a ∈ l, a v = 0) : l.sum v = 0 := by
  induction l with
  | nil => simp
  | cons a as ihas =>
    rw [List.sum_cons, Finsupp.add_apply, h a List.mem_cons_self, zero_add]
    exact ihas (fun z hz => h z (List.mem_cons_of_mem a hz))

/-- Proposition 4.23 (Main New Result): If a finite graph `G` has a leaf, then `Ass(R/I(G)^t) ⊆ Ass(R/I(G)^(t+1))` for all `t`. -/
def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
    (∃! y : V, G.Adj x y) →
    ∀ t : ℕ,
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) ⊆
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ (t + 1))

theorem prove_claim_6 : claim_6 := by
  intro V _ _ K _ G _ x ⟨y, hxy, hyuniq⟩ t p hp
  set R := MvPolynomial V K
  set I := graphEdgeIdeal K G
  set S : Set (V →₀ ℕ) := finsetExp '' ((Clutter.ofGraph G).edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K (Clutter.ofGraph G)
  set e : R := MvPolynomial.X x * MvPolynomial.X y
  have he_mem : e ∈ I := by
    have hpair : ({x, y} : Finset V) ∈ (Clutter.ofGraph G).edges :=
      (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨x, y, hxy, rfl⟩
    have hprod : (∏ v ∈ ({x, y} : Finset V), (MvPolynomial.X v : R)) = e := by
      rw [Finset.prod_pair (G.ne_of_adj hxy)]
    rw [← hprod]
    exact Ideal.subset_span ⟨{x, y}, hpair, rfl⟩
  -- Key lemma: (I^(t+1) : e) = I^t
  have hcolon_e : ∀ f : R, f * e ∈ I ^ (t + 1) ↔ f ∈ I ^ t := by
    intro f
    constructor
    · intro hfe
      rw [hIS, monomialIdeal_pow, mem_monomialIdeal_iff] at hfe ⊢
      intro d hd
      have hed : e = MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1) (1 : K) := by
        dsimp only [e]
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      have hsupp : d + (Finsupp.single x 1 + Finsupp.single y 1) ∈ (f * e).support := by
        rw [hed, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial',
          if_pos le_add_self, add_tsub_cancel_right, mul_one]
        exact MvPolynomial.mem_support_iff.mp hd
      obtain ⟨_, ⟨l, hlen, hlS, rfl⟩, hle⟩ := hfe _ hsupp
      by_cases hx_in : ∃ a ∈ l, 1 ≤ a x
      · obtain ⟨a, hal, hax⟩ := hx_in
        obtain ⟨edge, hedge, rfl⟩ := hlS a hal
        obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
        have hx_mem_uv : x ∈ ({u, v} : Finset V) := by
          by_contra hnot
          rw [finsetExp_apply, if_neg hnot] at hax
          omega
        have huv_eq : ({u, v} : Finset V) = {x, y} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem_uv
          rcases hx_mem_uv with hux | hvx
          · rw [← hux] at huv
            have hv_eq : v = y := hyuniq v huv
            rw [← hux, hv_eq]
          · rw [← hvx] at huv
            have hu_eq : u = y := hyuniq u huv.symm
            rw [← hvx, hu_eq, Finset.pair_comm]
        have ha_eq : finsetExp ({u, v} : Finset V) = Finsupp.single x 1 + Finsupp.single y 1 := by
          rw [huv_eq, finsetExp, Finset.sum_pair (G.ne_of_adj hxy)]
        let l' := l.erase (finsetExp ({u, v} : Finset V))
        refine ⟨l'.sum, ⟨l', ?_, fun z hz => hlS z (List.mem_of_mem_erase hz), rfl⟩, ?_⟩
        · rw [List.length_erase_of_mem hal, hlen]; omega
        · have hperm := (List.perm_cons_erase hal).sum_eq
          rw [List.sum_cons] at hperm
          intro w
          have hw := hle w
          rw [hperm, ha_eq] at hw
          simp only [Finsupp.add_apply] at hw
          dsimp only [l']
          rw [ha_eq]
          omega
      · push Not at hx_in
        have hle_y : l.sum ≤ d + Finsupp.single y 1 := by
          intro w
          have hw := hle w
          by_cases hwx : w = x
          · rw [hwx]
            have h0 : l.sum x = 0 :=
              list_sum_apply_eq_zero l x (fun a ha => Nat.lt_one_iff.mp (hx_in a ha))
            omega
          · simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hwx] at hw ⊢
            exact hw
        by_cases hy_in : ∃ a ∈ l, 1 ≤ a y
        · obtain ⟨a, hal, hay⟩ := hy_in
          let l' := l.erase a
          refine ⟨l'.sum, ⟨l', ?_, fun z hz => hlS z (List.mem_of_mem_erase hz), rfl⟩, ?_⟩
          · rw [List.length_erase_of_mem hal, hlen]; omega
          · have hperm := (List.perm_cons_erase hal).sum_eq
            rw [List.sum_cons] at hperm
            intro w
            have hw := hle_y w
            rw [hperm, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply] at hw
            dsimp only [l']
            by_cases hwy : y = w
            · subst hwy; simp at hw; omega
            · simp [hwy] at hw; omega
        · push Not at hy_in
          cases l with
          | nil => simp at hlen
          | cons a l' =>
            refine ⟨l'.sum, ⟨l', by simp at hlen; omega, fun z hz => hlS z (List.mem_cons_of_mem a hz), rfl⟩, ?_⟩
            intro w
            have hw := hle_y w
            rw [List.sum_cons, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply] at hw
            by_cases hwy : y = w
            · subst hwy
              have h0 : (a :: l').sum y = 0 :=
                list_sum_apply_eq_zero (a :: l') y (fun z hz => Nat.lt_one_iff.mp (hy_in z hz))
              rw [List.sum_cons, Finsupp.add_apply] at h0
              omega
            · simp [hwy] at hw; omega
    · intro hf
      rw [pow_succ]
      exact Ideal.mul_mem_mul hf he_mem
  rw [mem_associatedPrimes_quotient_iff] at hp ⊢
  obtain ⟨hp_prime, c, hc⟩ := hp
  refine ⟨hp_prime, c * e, ?_⟩
  rw [hc]
  ext r
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  rw [← mul_assoc, hcolon_e]

/-!
Stage 3: Example 4.18, Proposition 4.12, Corollary 4.10, Theorem 4.24, Theorem 4.25.
-/

/-- The 5 monomial exponent vectors of Example 4.18 (`notchain`). -/
noncomputable def notChainGen (k : Fin 5) : Fin 5 →₀ ℕ :=
  Finsupp.single k 1 + Finsupp.single (k + 1) 2 + Finsupp.single (k + 2) 1

/-- The ideal `I = (x1 x2^2 x3, x2 x3^2 x4, x3 x4^2 x5, x4 x5^2 x1, x5 x1^2 x2)` of Example 4.18. -/
noncomputable def notChainIdeal (K : Type*) [Field K] : Ideal (MvPolynomial (Fin 5) K) :=
  Ideal.span
    { MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2,
      MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 * MvPolynomial.X 3,
      MvPolynomial.X 2 * (MvPolynomial.X 3) ^ 2 * MvPolynomial.X 4,
      MvPolynomial.X 3 * (MvPolynomial.X 4) ^ 2 * MvPolynomial.X 0,
      MvPolynomial.X 4 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 }

lemma notChainIdeal_eq_monomialIdeal (K : Type*) [Field K] :
    notChainIdeal K = monomialIdeal K (Set.range notChainGen) := by
  unfold notChainIdeal monomialIdeal
  congr 1
  ext f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_range,
    exists_exists_eq_and]
  have hgen : ∀ k : Fin 5,
      MvPolynomial.monomial (notChainGen k) (1 : K) =
      MvPolynomial.X k * (MvPolynomial.X (k + 1)) ^ 2 * MvPolynomial.X (k + 2) := by
    intro k
    unfold notChainGen
    rw [sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
    simp only [MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    rw [← Finsupp.single_add, show (1 : ℕ) + 1 = 2 from rfl, add_assoc]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, hgen 0⟩
    · exact ⟨1, hgen 1⟩
    · exact ⟨2, hgen 2⟩
    · exact ⟨3, hgen 3⟩
    · exact ⟨4, hgen 4⟩
  · rintro ⟨k, rfl⟩
    rw [hgen k]
    fin_cases k <;> simp

/-- Fast decidable membership in `notChainIdeal^t` for exponent 5-tuples. -/
def notChainCheck2 (d0 d1 d2 d3 d4 : ℕ) : Bool :=
  (List.range 3).any fun a0 =>
  (List.range (3 - a0)).any fun a1 =>
  (List.range (3 - a0 - a1)).any fun a2 =>
  (List.range (3 - a0 - a1 - a2)).any fun a3 =>
    let a4 := 2 - a0 - a1 - a2 - a3
    decide (a0 + a3 + 2 * a4 ≤ d0 ∧ 2 * a0 + a1 + a4 ≤ d1 ∧
            a0 + 2 * a1 + a2 ≤ d2 ∧ a1 + 2 * a2 + a3 ≤ d3 ∧ a2 + 2 * a3 + a4 ≤ d4)

def notChainCheck3 (d0 d1 d2 d3 d4 : ℕ) : Bool :=
  (List.range 4).any fun a0 =>
  (List.range (4 - a0)).any fun a1 =>
  (List.range (4 - a0 - a1)).any fun a2 =>
  (List.range (4 - a0 - a1 - a2)).any fun a3 =>
    let a4 := 3 - a0 - a1 - a2 - a3
    decide (a0 + a3 + 2 * a4 ≤ d0 ∧ 2 * a0 + a1 + a4 ≤ d1 ∧
            a0 + 2 * a1 + a2 ≤ d2 ∧ a1 + 2 * a2 + a3 ≤ d3 ∧ a2 + 2 * a3 + a4 ≤ d4)

def noWitness2 : Bool :=
  (List.range 3).all fun d1' =>
  (List.range 3).all fun d2' =>
  (List.range 3).all fun d3' =>
  (List.range 3).all fun d4' =>
    let d1 := d1' + 1; let d2 := d2' + 1; let d3 := d3' + 1; let d4 := d4' + 1
    notChainCheck2 1 d1 d2 d3 d4 ||
    !(notChainCheck2 2 d1 d2 d3 d4 && notChainCheck2 1 (d1 + 1) d2 d3 d4 &&
      notChainCheck2 1 d1 (d2 + 1) d3 d4 && notChainCheck2 1 d1 d2 (d3 + 1) d4 &&
      notChainCheck2 1 d1 d2 d3 (d4 + 1))

def noWitness3 : Bool :=
  (List.range 2).all fun d0' =>
  let d0 := d0' + 1
  (List.range (6 - d0)).all fun d1' =>
  (List.range (6 - d0)).all fun d2' =>
  (List.range (6 - d0)).all fun d3' =>
  (List.range (6 - d0)).all fun d4' =>
    let d1 := d1' + d0; let d2 := d2' + d0; let d3 := d3' + d0; let d4 := d4' + d0
    notChainCheck3 d0 d1 d2 d3 d4 ||
    !(notChainCheck3 (d0 + 1) d1 d2 d3 d4 && notChainCheck3 d0 (d1 + 1) d2 d3 d4 &&
      notChainCheck3 d0 d1 (d2 + 1) d3 d4 && notChainCheck3 d0 d1 d2 (d3 + 1) d4 &&
      notChainCheck3 d0 d1 d2 d3 (d4 + 1))

lemma noWitness2_true : noWitness2 = true := by decide
lemma noWitness3_true : noWitness3 = true := by decide

lemma notChain_mem_pow_iff_exists_counts {K : Type*} [Field K] (t : ℕ) (d : Fin 5 →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈ (notChainIdeal K) ^ t ↔
      ∃ a0 a1 a2 a3 a4 : ℕ, a0 + a1 + a2 + a3 + a4 = t ∧
        a0 + a3 + 2 * a4 ≤ d 0 ∧ 2 * a0 + a1 + a4 ≤ d 1 ∧
        a0 + 2 * a1 + a2 ≤ d 2 ∧ a1 + 2 * a2 + a3 ≤ d 3 ∧ a2 + 2 * a3 + a4 ≤ d 4 := by
  rw [notChainIdeal_eq_monomialIdeal, monomial_mem_monomialIdeal_pow_iff]
  constructor
  · rintro ⟨l, hlen, hlS, hle⟩
    have hex : ∀ x ∈ l, ∃ k : Fin 5, notChainGen k = x := hlS
    -- Count occurrences of each generator
    let c : Fin 5 → ℕ := fun k => l.count (notChainGen k)
    have hsum_counts : ∀ (L : List (Fin 5 →₀ ℕ)), (∀ x ∈ L, x ∈ Set.range notChainGen) →
        (L.count (notChainGen 0) + L.count (notChainGen 1) + L.count (notChainGen 2) +
          L.count (notChainGen 3) + L.count (notChainGen 4) = L.length) ∧
        (L.sum 0 = L.count (notChainGen 0) + L.count (notChainGen 3) + 2 * L.count (notChainGen 4)) ∧
        (L.sum 1 = 2 * L.count (notChainGen 0) + L.count (notChainGen 1) + L.count (notChainGen 4)) ∧
        (L.sum 2 = L.count (notChainGen 0) + 2 * L.count (notChainGen 1) + L.count (notChainGen 2)) ∧
        (L.sum 3 = L.count (notChainGen 1) + 2 * L.count (notChainGen 2) + L.count (notChainGen 3)) ∧
        (L.sum 4 = L.count (notChainGen 2) + 2 * L.count (notChainGen 3) + L.count (notChainGen 4)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hx
        have ih' := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
        obtain ⟨k, rfl⟩ := hx x List.mem_cons_self
        have hne : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → notChainGen k₁ ≠ notChainGen k₂ := by
          intro k₁ k₂ hne heq
          have h0 := congrFun (congrArg DFunLike.coe heq) k₁
          have h1 := congrFun (congrArg DFunLike.coe heq) (k₁ + 1)
          have h2 := congrFun (congrArg DFunLike.coe heq) (k₁ + 2)
          fin_cases k₁ <;> fin_cases k₂ <;> simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply] at hne h0 h1 h2
        have hv0 : notChainGen 0 0 = 1 ∧ notChainGen 0 1 = 2 ∧ notChainGen 0 2 = 1 ∧ notChainGen 0 3 = 0 ∧ notChainGen 0 4 = 0 := by
          simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
        have hv1 : notChainGen 1 0 = 0 ∧ notChainGen 1 1 = 1 ∧ notChainGen 1 2 = 2 ∧ notChainGen 1 3 = 1 ∧ notChainGen 1 4 = 0 := by
          simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
        have hv2 : notChainGen 2 0 = 0 ∧ notChainGen 2 1 = 0 ∧ notChainGen 2 2 = 1 ∧ notChainGen 2 3 = 2 ∧ notChainGen 2 4 = 1 := by
          simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
        have hv3 : notChainGen 3 0 = 1 ∧ notChainGen 3 1 = 0 ∧ notChainGen 3 2 = 0 ∧ notChainGen 3 3 = 1 ∧ notChainGen 3 4 = 2 := by
          simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
        have hv4 : notChainGen 4 0 = 2 ∧ notChainGen 4 1 = 1 ∧ notChainGen 4 2 = 0 ∧ notChainGen 4 3 = 0 ∧ notChainGen 4 4 = 1 := by
          simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
        have hc : ∀ i j : Fin 5, (notChainGen i :: xs).count (notChainGen j) =
            xs.count (notChainGen j) + if i = j then 1 else 0 := by
          intro i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [List.count_cons, beq_iff_eq, hne i j hij, hne j i (Ne.symm hij), hij]
        rcases ih' with ⟨ihL, ih0, ih1, ih2, ih3, ih4⟩
        have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
        rcases hk5 with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [hc, List.length_cons, List.sum_cons, Finsupp.add_apply, Fin.reduceEq, ↓reduceIte,
            hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2.1, hv0.2.2.2.2,
            hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2,
            hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2,
            hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2.1, hv3.2.2.2.2,
            hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2.1, hv4.2.2.2.2]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hL := hsum_counts l hlS
    refine ⟨c 0, c 1, c 2, c 3, c 4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [c]; omega
    · have := hle 0; dsimp only [c]; omega
    · have := hle 1; dsimp only [c]; omega
    · have := hle 2; dsimp only [c]; omega
    · have := hle 3; dsimp only [c]; omega
    · have := hle 4; dsimp only [c]; omega
  · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
    let l := List.replicate a0 (notChainGen 0) ++ List.replicate a1 (notChainGen 1) ++
      List.replicate a2 (notChainGen 2) ++ List.replicate a3 (notChainGen 3) ++
      List.replicate a4 (notChainGen 4)
    refine ⟨l, ?_, ?_, ?_⟩
    · simp only [l, List.length_append, List.length_replicate]; omega
    · intro x hx
      simp only [l, List.mem_append, List.mem_replicate] at hx
      rcases hx with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · intro i
      have hsum_l : l.sum = a0 • notChainGen 0 + a1 • notChainGen 1 +
          a2 • notChainGen 2 + a3 • notChainGen 3 + a4 • notChainGen 4 := by
        simp [l, List.sum_append, List.sum_replicate, add_assoc]
      rw [hsum_l]
      have hv0 : notChainGen 0 0 = 1 ∧ notChainGen 0 1 = 2 ∧ notChainGen 0 2 = 1 ∧ notChainGen 0 3 = 0 ∧ notChainGen 0 4 = 0 := by
        simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
      have hv1 : notChainGen 1 0 = 0 ∧ notChainGen 1 1 = 1 ∧ notChainGen 1 2 = 2 ∧ notChainGen 1 3 = 1 ∧ notChainGen 1 4 = 0 := by
        simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
      have hv2 : notChainGen 2 0 = 0 ∧ notChainGen 2 1 = 0 ∧ notChainGen 2 2 = 1 ∧ notChainGen 2 3 = 2 ∧ notChainGen 2 4 = 1 := by
        simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
      have hv3 : notChainGen 3 0 = 1 ∧ notChainGen 3 1 = 0 ∧ notChainGen 3 2 = 0 ∧ notChainGen 3 3 = 1 ∧ notChainGen 3 4 = 2 := by
        simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
      have hv4 : notChainGen 4 0 = 2 ∧ notChainGen 4 1 = 1 ∧ notChainGen 4 2 = 0 ∧ notChainGen 4 3 = 0 ∧ notChainGen 4 4 = 1 := by
        simp [notChainGen, Finsupp.add_apply, Finsupp.single_apply]
      have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
      rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2.1, hv0.2.2.2.2,
          hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2,
          hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2,
          hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2.1, hv3.2.2.2.2,
          hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2.1, hv4.2.2.2.2]
        omega

lemma notChainCheck2_iff (d0 d1 d2 d3 d4 : ℕ) :
    notChainCheck2 d0 d1 d2 d3 d4 = true ↔
      ∃ a0 a1 a2 a3 a4 : ℕ, a0 + a1 + a2 + a3 + a4 = 2 ∧
        a0 + a3 + 2 * a4 ≤ d0 ∧ 2 * a0 + a1 + a4 ≤ d1 ∧
        a0 + 2 * a1 + a2 ≤ d2 ∧ a1 + 2 * a2 + a3 ≤ d3 ∧ a2 + 2 * a3 + a4 ≤ d4 := by
  unfold notChainCheck2
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, h⟩
    exact ⟨a0, a1, a2, a3, 2 - a0 - a1 - a2 - a3, by omega, h⟩
  · rintro ⟨a0, a1, a2, a3, a4, hsum, h⟩
    refine ⟨a0, by omega, a1, by omega, a2, by omega, a3, by omega, ?_⟩
    have ha4 : 2 - a0 - a1 - a2 - a3 = a4 := by omega
    rwa [ha4]

lemma notChainCheck3_iff (d0 d1 d2 d3 d4 : ℕ) :
    notChainCheck3 d0 d1 d2 d3 d4 = true ↔
      ∃ a0 a1 a2 a3 a4 : ℕ, a0 + a1 + a2 + a3 + a4 = 3 ∧
        a0 + a3 + 2 * a4 ≤ d0 ∧ 2 * a0 + a1 + a4 ≤ d1 ∧
        a0 + 2 * a1 + a2 ≤ d2 ∧ a1 + 2 * a2 + a3 ≤ d3 ∧ a2 + 2 * a3 + a4 ≤ d4 := by
  unfold notChainCheck3
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, h⟩
    exact ⟨a0, a1, a2, a3, 3 - a0 - a1 - a2 - a3, by omega, h⟩
  · rintro ⟨a0, a1, a2, a3, a4, hsum, h⟩
    refine ⟨a0, by omega, a1, by omega, a2, by omega, a3, by omega, ?_⟩
    have ha4 : 3 - a0 - a1 - a2 - a3 = a4 := by omega
    rwa [ha4]

/-- Example 4.18: `m ∈ Ass(R/I^t)` for `t = 1, 4`, and `m ∉ Ass(R/I^t)` for `t = 2, 3`. -/
def claim_7 : Prop :=
  ∀ (K : Type) [Field K],
    maxHomogIdeal K ∈ associatedPrimes (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K ⧸ (notChainIdeal K) ^ 1) ∧
    maxHomogIdeal K ∈ associatedPrimes (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K ⧸ (notChainIdeal K) ^ 4) ∧
    maxHomogIdeal K ∉ associatedPrimes (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K ⧸ (notChainIdeal K) ^ 2) ∧
    maxHomogIdeal K ∉ associatedPrimes (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K ⧸ (notChainIdeal K) ^ 3)

theorem prove_claim_7 : claim_7 := by
  intro K _
  set R := MvPolynomial (Fin 5) K
  set I := notChainIdeal K
  set m : Ideal R := maxHomogIdeal K
  have hIpow : ∀ t, I ^ t = monomialIdeal K { b | ∃ l : List (Fin 5 →₀ ℕ),
      l.length = t ∧ (∀ a ∈ l, a ∈ Set.range notChainGen) ∧ l.sum = b } := fun t => by
    rw [show I = monomialIdeal K (Set.range notChainGen) from notChainIdeal_eq_monomialIdeal K,
      monomialIdeal_pow]
  -- Helper: witness for t = 1 and t = 4 via constant exponent vector (c,c,c,c,c)
  have hmem_t : ∀ t : ℕ, ∀ c : ℕ,
      MvPolynomial.monomial (∑ i : Fin 5, Finsupp.single i c) (1 : K) ∉ I ^ t →
      (∀ v : Fin 5, MvPolynomial.monomial ((∑ i : Fin 5, Finsupp.single i c) + Finsupp.single v 1) (1 : K) ∈ I ^ t) →
      m ∈ associatedPrimes R (R ⧸ I ^ t) := by
    intro t c hnot hadd
    rw [mem_associatedPrimes_quotient_iff]
    refine ⟨varPrime_isPrime K Finset.univ, MvPolynomial.monomial (∑ i : Fin 5, Finsupp.single i c) 1, ?_⟩
    dsimp only [m, maxHomogIdeal]
    rw [hIpow t, eq_comm, colon_monomial_eq_varPrime_iff]
    refine ⟨fun v _ => by rw [← hIpow t]; exact hadd v, fun e he => ?_⟩
    have he0 : e = 0 := by ext i; exact he i (Finset.mem_univ i)
    rw [he0, add_zero, ← hIpow t]
    exact hnot
  have hconst_apply : ∀ (c : ℕ) (i : Fin 5), (∑ j : Fin 5, Finsupp.single j c) i = c := by
    intro c i
    have hsum : ∀ s : Finset (Fin 5), (∑ j ∈ s, Finsupp.single j c) i = if i ∈ s then c else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [Ne.symm hi, hi]
    simpa using hsum Finset.univ
  -- Helper: cyclic shift invariance of witness property for any t >= 1
  have hrot_witness : ∀ (t : ℕ) (d : Fin 5 →₀ ℕ),
      (MvPolynomial.monomial d (1 : K) ∉ I ^ t) →
      (∀ v : Fin 5, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ I ^ t) →
      ∀ s : Fin 5,
        let d' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (i + s))
        (MvPolynomial.monomial d' (1 : K) ∉ I ^ t) ∧
        (∀ v : Fin 5, MvPolynomial.monomial (d' + Finsupp.single v 1) (1 : K) ∈ I ^ t) := by
    intro t d hnot hadd s
    dsimp only
    set d' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (i + s))
    have hd'_app : ∀ i : Fin 5, d' i = d (i + s) := fun i => by simp [d']
    have hequiv_app : ∀ (f : Fin 5 → ℕ) (i : Fin 5), (Finsupp.equivFunOnFinite.symm f) i = f i :=
      fun f i => by simp
    have hshift : ∀ e : Fin 5 →₀ ℕ,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => e (i + s))) (1 : K) ∈ I ^ t ↔
        MvPolynomial.monomial e (1 : K) ∈ I ^ t := by
      intro e
      rw [notChain_mem_pow_iff_exists_counts, notChain_mem_pow_iff_exists_counts]
      simp only [hequiv_app]
      have hs5 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by fin_cases s <;> simp
      rcases hs5 with rfl | rfl | rfl | rfl | rfl
      · simp
      · constructor
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
          exact ⟨a4, a0, a1, a2, a3, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd]
          exact ⟨a1, a2, a3, a4, a0, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · constructor
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
          exact ⟨a3, a4, a0, a1, a2, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd]
          exact ⟨a2, a3, a4, a0, a1, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · constructor
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
          exact ⟨a2, a3, a4, a0, a1, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd]
          exact ⟨a3, a4, a0, a1, a2, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · constructor
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
          exact ⟨a1, a2, a3, a4, a0, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
          simp only [Fin.reduceAdd]
          exact ⟨a4, a0, a1, a2, a3, by omega, by omega, by omega, by omega, by omega, by omega⟩
    refine ⟨fun h => hnot ((hshift d).mp h), fun v => ?_⟩
    have heq : d' + Finsupp.single v 1 =
        Finsupp.equivFunOnFinite.symm (fun i => (d + Finsupp.single (v + s) (1 : ℕ)) (i + s)) := by
      ext i
      simp only [Finsupp.add_apply, hd'_app, hequiv_app, Finsupp.single_apply]
      have hiff : v + s = i + s ↔ v = i := by simp
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi, mt hiff.mp hvi]
    rw [heq, hshift]
    exact hadd (v + s)
  -- Helper: any witness d for I^t (t >= 1) has 1 <= d i < 2 * t for all i
  have hwit_bounds : ∀ (t : ℕ) (d : Fin 5 →₀ ℕ), 1 ≤ t →
      (MvPolynomial.monomial d (1 : K) ∉ I ^ t) →
      (∀ v : Fin 5, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ I ^ t) →
      ∀ i : Fin 5, 1 ≤ d i ∧ d i < 2 * t := by
    intro t d ht hnot hadd i
    have ⟨hnot', hadd'⟩ := hrot_witness t d hnot hadd i
    set d' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => d (j + i))
    have hd'0 : d' 0 = d i := by simp [d']
    constructor
    · -- Prove d' 0 != 0 using our 5-line omega argument on d'+e1, d'+e2, d'+e3
      by_contra h0
      have hz : d' 0 = 0 := by omega
      have h1 := (notChain_mem_pow_iff_exists_counts t _).mp (hadd' 1)
      have h2 := (notChain_mem_pow_iff_exists_counts t _).mp (hadd' 2)
      have h3 := (notChain_mem_pow_iff_exists_counts t _).mp (hadd' 3)
      obtain ⟨a0, a1, a2, a3, a4, hs1, h10, h11, h12, h13, h14⟩ := h1
      obtain ⟨b0, b1, b2, b3, b4, hs2, h20, h21, h22, h23, h24⟩ := h2
      obtain ⟨c0, c1, c2, c3, c4, hs3, h30, h31, h32, h33, h34⟩ := h3
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero, hz] at h10 h11 h12 h13 h14 h20 h21 h22 h23 h24 h30 h31 h32 h33 h34
      apply hnot'
      rw [notChain_mem_pow_iff_exists_counts]
      by_cases hcb : b1 ≤ c1
      · exact ⟨0, c1, c2, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · by_cases hab : a1 ≤ b1 - 1
        · exact ⟨0, a1, a2, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨0, b1, b2, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · -- Prove d' 0 < 2 * t: if d' 0 >= 2 * t, then d' + e_0 in I^t implies d' in I^t
      by_contra hge
      have h0 := (notChain_mem_pow_iff_exists_counts t _).mp (hadd' 0)
      obtain ⟨a0, a1, a2, a3, a4, hsum, h00, h01, h02, h03, h04⟩ := h0
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero] at h00 h01 h02 h03 h04
      apply hnot'
      rw [notChain_mem_pow_iff_exists_counts]
      exact ⟨a0, a1, a2, a3, a4, hsum, by omega, h01, h02, h03, h04⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- t = 1: witness (1,1,1,1,1)
    apply hmem_t 1 1
    · rw [notChain_mem_pow_iff_exists_counts]
      rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
      simp only [hconst_apply] at h0 h1 h2 h3 h4
      have : a0 = 0 := by omega
      have : a1 = 0 := by omega
      have : a2 = 0 := by omega
      have : a3 = 0 := by omega
      have : a4 = 0 := by omega
      omega
    · intro v
      rw [notChain_mem_pow_iff_exists_counts]
      fin_cases v
      · exact ⟨0, 0, 0, 0, 1, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨1, 0, 0, 0, 0, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨0, 1, 0, 0, 0, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨0, 0, 1, 0, 0, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨0, 0, 0, 1, 0, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
  · -- t = 4: witness (3,3,3,3,3)
    apply hmem_t 4 3
    · rw [notChain_mem_pow_iff_exists_counts]
      rintro ⟨a0, a1, a2, a3, a4, hsum, h0, h1, h2, h3, h4⟩
      simp only [hconst_apply] at h0 h1 h2 h3 h4
      omega
    · intro v
      rw [notChain_mem_pow_iff_exists_counts]
      fin_cases v
      · exact ⟨0, 1, 1, 0, 2, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨2, 0, 1, 1, 0, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨0, 2, 0, 1, 1, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨1, 0, 2, 0, 1, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
      · exact ⟨1, 1, 0, 2, 0, by decide, by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply], by simp [hconst_apply]⟩
  · -- t = 2: no witness
    intro hm
    have hm' : m ∈ associatedPrimes R (R ⧸ monomialIdeal K _) := (hIpow 2) ▸ hm
    obtain ⟨_, d, hdm⟩ := associatedPrime_monomialIdeal_spec _ hm'
    dsimp only [m, maxHomogIdeal] at hdm
    rw [eq_comm, colon_monomial_eq_varPrime_iff] at hdm
    have hnot : MvPolynomial.monomial d (1 : K) ∉ I ^ 2 := by
      have := hdm.2 0 (fun _ _ => rfl)
      rwa [add_zero, ← hIpow 2] at this
    have hadd : ∀ v : Fin 5, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ I ^ 2 :=
      fun v => by rw [hIpow 2]; exact hdm.1 v (Finset.mem_univ v)
    -- Rotate so d' 0 is the minimum coordinate
    obtain ⟨s, _, hsmin⟩ := (Finset.univ : Finset (Fin 5)).exists_min_image d Finset.univ_nonempty
    obtain ⟨hnot', hadd'⟩ := hrot_witness 2 d hnot hadd s
    set d' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (i + s))
    have hb := hwit_bounds 2 d' (by omega) hnot' hadd'
    have hmin0 : ∀ i : Fin 5, d' 0 ≤ d' i := fun i => by
      have h1 : d' 0 = d s := by simp [d']
      have h2 : d' i = d (i + s) := by simp [d']
      rw [h1, h2]
      exact hsmin (i + s) (Finset.mem_univ _)
    have hd'0_le1 : d' 0 ≤ 1 := by
      by_contra h2
      apply hnot'
      rw [notChain_mem_pow_iff_exists_counts]
      have h0 := hmin0 0; have h1 := hmin0 1; have h2' := hmin0 2; have h3 := hmin0 3; have h4 := hmin0 4
      exact ⟨1, 0, 0, 1, 0, by decide, by omega, by omega, by omega, by omega, by omega⟩
    have hd'0_eq1 : d' 0 = 1 := by have := (hb 0).1; omega
    have hchk := noWitness2_true
    unfold noWitness2 at hchk
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.not_eq_false'] at hchk
    have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
    have hres := hchk (d' 1 - 1) (by omega) (d' 2 - 1) (by omega) (d' 3 - 1) (by omega) (d' 4 - 1) (by omega)
    have hsub1 : d' 1 - 1 + 1 = d' 1 := by omega
    have hsub2 : d' 2 - 1 + 1 = d' 2 := by omega
    have hsub3 : d' 3 - 1 + 1 = d' 3 := by omega
    have hsub4 : d' 4 - 1 + 1 = d' 4 := by omega
    rw [hsub1, hsub2, hsub3, hsub4] at hres
    have hf0 : notChainCheck2 1 (d' 1) (d' 2) (d' 3) (d' 4) = false := by
      rw [Bool.eq_false_iff, ne_eq, notChainCheck2_iff, ← hd'0_eq1]
      exact fun h => hnot' ((notChain_mem_pow_iff_exists_counts 2 d').mpr h)
    have ht0 : notChainCheck2 2 (d' 1) (d' 2) (d' 3) (d' 4) = true := by
      rw [notChainCheck2_iff]
      have := (notChain_mem_pow_iff_exists_counts 2 (d' + Finsupp.single 0 1)).mp (hadd' 0)
      simpa [Finsupp.add_apply, Finsupp.single_apply, hd'0_eq1] using this
    have ht1 : notChainCheck2 1 (d' 1 + 1) (d' 2) (d' 3) (d' 4) = true := by
      rw [notChainCheck2_iff]
      have := (notChain_mem_pow_iff_exists_counts 2 (d' + Finsupp.single 1 1)).mp (hadd' 1)
      simpa [Finsupp.add_apply, Finsupp.single_apply, hd'0_eq1] using this
    have ht2 : notChainCheck2 1 (d' 1) (d' 2 + 1) (d' 3) (d' 4) = true := by
      rw [notChainCheck2_iff]
      have := (notChain_mem_pow_iff_exists_counts 2 (d' + Finsupp.single 2 1)).mp (hadd' 2)
      simpa [Finsupp.add_apply, Finsupp.single_apply, hd'0_eq1] using this
    have ht3 : notChainCheck2 1 (d' 1) (d' 2) (d' 3 + 1) (d' 4) = true := by
      rw [notChainCheck2_iff]
      have := (notChain_mem_pow_iff_exists_counts 2 (d' + Finsupp.single 3 1)).mp (hadd' 3)
      simpa [Finsupp.add_apply, Finsupp.single_apply, hd'0_eq1] using this
    have ht4 : notChainCheck2 1 (d' 1) (d' 2) (d' 3) (d' 4 + 1) = true := by
      rw [notChainCheck2_iff]
      have := (notChain_mem_pow_iff_exists_counts 2 (d' + Finsupp.single 4 1)).mp (hadd' 4)
      simpa [Finsupp.add_apply, Finsupp.single_apply, hd'0_eq1] using this
    simp [hf0, ht0, ht1, ht2, ht3, ht4] at hres
  · -- t = 3: no witness
    intro hm
    have hm' : m ∈ associatedPrimes R (R ⧸ monomialIdeal K _) := (hIpow 3) ▸ hm
    obtain ⟨_, d, hdm⟩ := associatedPrime_monomialIdeal_spec _ hm'
    dsimp only [m, maxHomogIdeal] at hdm
    rw [eq_comm, colon_monomial_eq_varPrime_iff] at hdm
    have hnot : MvPolynomial.monomial d (1 : K) ∉ I ^ 3 := by
      have := hdm.2 0 (fun _ _ => rfl)
      rwa [add_zero, ← hIpow 3] at this
    have hadd : ∀ v : Fin 5, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ I ^ 3 :=
      fun v => by rw [hIpow 3]; exact hdm.1 v (Finset.mem_univ v)
    obtain ⟨s, _, hsmin⟩ := (Finset.univ : Finset (Fin 5)).exists_min_image d Finset.univ_nonempty
    obtain ⟨hnot', hadd'⟩ := hrot_witness 3 d hnot hadd s
    set d' : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (i + s))
    have hb := hwit_bounds 3 d' (by omega) hnot' hadd'
    have hmin0 : ∀ i : Fin 5, d' 0 ≤ d' i := fun i => by
      have h1 : d' 0 = d s := by simp [d']
      have h2 : d' i = d (i + s) := by simp [d']
      rw [h1, h2]
      exact hsmin (i + s) (Finset.mem_univ _)
    have hd'0_le2 : d' 0 ≤ 2 := by
      by_contra h3
      apply hnot'
      rw [notChain_mem_pow_iff_exists_counts]
      have h0 := hmin0 0; have h1 := hmin0 1; have h2 := hmin0 2; have h3' := hmin0 3; have h4 := hmin0 4
      exact ⟨1, 0, 1, 0, 1, by decide, by omega, by omega, by omega, by omega, by omega⟩
    have hchk := noWitness3_true
    unfold noWitness3 at hchk
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.not_eq_false'] at hchk
    have h0b := hb 0; have h1b := hb 1; have h2b := hb 2; have h3b := hb 3; have h4b := hb 4
    have h1m := hmin0 1; have h2m := hmin0 2; have h3m := hmin0 3; have h4m := hmin0 4
    have hres := hchk (d' 0 - 1) (by omega) (d' 1 - d' 0) (by omega) (d' 2 - d' 0) (by omega)
      (d' 3 - d' 0) (by omega) (d' 4 - d' 0) (by omega)
    have hs0 : d' 0 - 1 + 1 = d' 0 := by omega
    have hs1 : d' 1 - d' 0 + d' 0 = d' 1 := by omega
    have hs2 : d' 2 - d' 0 + d' 0 = d' 2 := by omega
    have hs3 : d' 3 - d' 0 + d' 0 = d' 3 := by omega
    have hs4 : d' 4 - d' 0 + d' 0 = d' 4 := by omega
    rw [hs0, hs1, hs2, hs3, hs4] at hres
    have hf0 : notChainCheck3 (d' 0) (d' 1) (d' 2) (d' 3) (d' 4) = false := by
      rw [Bool.eq_false_iff, ne_eq, notChainCheck3_iff]
      exact fun h => hnot' ((notChain_mem_pow_iff_exists_counts 3 d').mpr h)
    have ht0 : notChainCheck3 (d' 0 + 1) (d' 1) (d' 2) (d' 3) (d' 4) = true := by
      rw [notChainCheck3_iff]
      have := (notChain_mem_pow_iff_exists_counts 3 (d' + Finsupp.single 0 1)).mp (hadd' 0)
      simpa [Finsupp.add_apply, Finsupp.single_apply] using this
    have ht1 : notChainCheck3 (d' 0) (d' 1 + 1) (d' 2) (d' 3) (d' 4) = true := by
      rw [notChainCheck3_iff]
      have := (notChain_mem_pow_iff_exists_counts 3 (d' + Finsupp.single 1 1)).mp (hadd' 1)
      simpa [Finsupp.add_apply, Finsupp.single_apply] using this
    have ht2 : notChainCheck3 (d' 0) (d' 1) (d' 2 + 1) (d' 3) (d' 4) = true := by
      rw [notChainCheck3_iff]
      have := (notChain_mem_pow_iff_exists_counts 3 (d' + Finsupp.single 2 1)).mp (hadd' 2)
      simpa [Finsupp.add_apply, Finsupp.single_apply] using this
    have ht3 : notChainCheck3 (d' 0) (d' 1) (d' 2) (d' 3 + 1) (d' 4) = true := by
      rw [notChainCheck3_iff]
      have := (notChain_mem_pow_iff_exists_counts 3 (d' + Finsupp.single 3 1)).mp (hadd' 3)
      simpa [Finsupp.add_apply, Finsupp.single_apply] using this
    have ht4 : notChainCheck3 (d' 0) (d' 1) (d' 2) (d' 3) (d' 4 + 1) = true := by
      rw [notChainCheck3_iff]
      have := (notChain_mem_pow_iff_exists_counts 3 (d' + Finsupp.single 4 1)).mp (hadd' 4)
      simpa [Finsupp.add_apply, Finsupp.single_apply] using this
    simp [hf0, ht0, ht1, ht2, ht3, ht4] at hres

/-- Clutter of the induced subgraph of `G` on a vertex subset `U ⊆ V` (still on ambient vertex type `V`). -/
def inducedSubgraphClutter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Clutter V where
  edges := (Clutter.ofGraph G).edges.filter (fun e => e ⊆ U)
  nonempty_mem := fun e he => (Clutter.ofGraph G).nonempty_mem e (Finset.mem_filter.mp he).1
  antichain := fun e₁ he₁ e₂ he₂ =>
    (Clutter.ofGraph G).antichain e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1

/-- Proposition 4.12 (`buildoutward`): Building outward embedded associated primes from `p ∈ Ass(R/I^t)` to `p' ∈ Ass(R/I^(t+1))`. -/
def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (P : Finset V),
    1 ≤ t →
    (∀ v : V, ∃ w : V, G.Adj v w) →
    varPrime K P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) →
    let B := Finset.univ.filter (fun u : V => u ∈ P ∧ ∃ w : V, w ∉ P ∧ G.Adj u w)
    let Pa := Finset.univ.filter (fun u : V => u ∈ P ∧ u ∉ B ∧ ∃ v : V, v ∈ P ∧ v ∉ B ∧ G.Adj u v)
    let N1 := Finset.univ.filter (fun w : V => ∃ u ∈ Pa, G.Adj u w)
    let P1 := Pa ∪ N1
    let N2 := Finset.univ.filter (fun w : V => w ∉ P ∧ ∃ u ∈ P1, G.Adj u w)
    let I1 := edgeIdeal K (inducedSubgraphClutter G (P1 ∪ N2))
    ∀ (d : V →₀ ℕ),
      (∀ v : V, d v ≠ 0 → v ∈ Pa) →
      (∑ v : V, d v ≤ 2 * t - 1) →
      (I1 ^ t).colon {MvPolynomial.monomial d (1 : K)} = varPrime K P1 →
      ∀ (x : V), x ∈ P1 →
        let P1' := P1 ∪ Finset.univ.filter (fun w : V => G.Adj x w)
        ∀ (P2' : Finset V),
          P2' ⊆ Finset.univ \ P1' →
          (inducedSubgraphClutter G (Finset.univ \ P1')).IsMinVertexCover P2' →
          varPrime K (P1' ∪ P2') ∈
            associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ (t + 1))

theorem prove_claim_8 : claim_8 := by
  intro V _ _ K _ G _ t P ht _ _ B Pa N1 P1 N2 I1 d hd_supp hd_deg hcolon x hxP1 P1' P2' hP2'sub hP2'min
  set R := MvPolynomial V K
  set I := graphEdgeIdeal K G
  set P' := P1' ∪ P2'
  -- Step 1: Find y ∈ Pa adjacent to x
  have hxy_ex : ∃ y ∈ Pa, G.Adj x y := by
    rcases Finset.mem_union.mp hxP1 with hxPa | hxN1
    · obtain ⟨_, _, y, hyP, hyB, hxy⟩ := (Finset.mem_filter.mp hxPa).2
      have hyPa : y ∈ Pa := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyP, hyB, x,
        (Finset.mem_filter.mp hxPa).2.1, (Finset.mem_filter.mp hxPa).2.2.1, hxy.symm⟩
      exact ⟨y, hyPa, hxy⟩
    · obtain ⟨y, hyPa, hyx⟩ := (Finset.mem_filter.mp hxN1).2
      exact ⟨y, hyPa, hyx.symm⟩
  obtain ⟨y, hyPa, hxy⟩ := hxy_ex
  have hyP1 : y ∈ P1 := Finset.mem_union_left N1 hyPa
  -- Step 2: Notice I1 ≤ I
  have hI1_le_I : I1 ≤ I := by
    dsimp only [I1, I, graphEdgeIdeal]
    rw [edgeIdeal, edgeIdeal, Ideal.span_le]
    rintro _ ⟨e, he, rfl⟩
    exact Ideal.subset_span ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
  have hI1pow_le_all : ∀ k : ℕ, I1 ^ k ≤ I ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Submodule.mul_le]
      intro r hr s hs
      exact Ideal.mul_mem_mul (ih hr) (hI1_le_I hs)
  have hI1pow_le : I1 ^ t ≤ I ^ t := hI1pow_le_all t
  -- Step 3: For every u ∈ P1, monomial (d + single u 1) 1 ∈ I^t
  have hdu_mem : ∀ u ∈ P1, MvPolynomial.monomial (d + Finsupp.single u 1) (1 : K) ∈ I ^ t := by
    intro u huP1
    have hXu : (MvPolynomial.X u : R) ∈ varPrime K P1 := Ideal.subset_span ⟨u, huP1, rfl⟩
    rw [← hcolon, Submodule.mem_colon_singleton, smul_eq_mul] at hXu
    have hmul : (MvPolynomial.X u : R) * MvPolynomial.monomial d (1 : K) =
        MvPolynomial.monomial (d + Finsupp.single u 1) (1 : K) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    rw [hmul] at hXu
    exact hI1pow_le hXu
  -- Step 4: For every edge u-v of G, monomial (single u 1 + single v 1) 1 ∈ I
  have hedge_mem : ∀ u v : V, G.Adj u v →
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) ∈ I := by
    intro u v huv
    have hpair : ({u, v} : Finset V) ∈ (Clutter.ofGraph G).edges :=
      (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, v, huv, rfl⟩
    have h1 : MvPolynomial.monomial (finsetExp ({u, v} : Finset V)) (1 : K) ∈ I := by
      rw [← prod_X_eq_monomial_finsetExp K ({u, v} : Finset V)]
      exact Ideal.subset_span ⟨{u, v}, hpair, rfl⟩
    have hexp : finsetExp ({u, v} : Finset V) = Finsupp.single u 1 + Finsupp.single v 1 := by
      rw [finsetExp, Finset.sum_pair (G.ne_of_adj huv)]
    rwa [hexp] at h1
  -- Step 5: Construct witness monomial c'' = d + single x 1 + single y 1 + finsetExp (univ \ P')
  set M := finsetExp (Finset.univ \ P')
  set d'' := d + Finsupp.single x 1 + Finsupp.single y 1 + M
  set S : Set (V →₀ ℕ) := finsetExp '' ((Clutter.ofGraph G).edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K (Clutter.ofGraph G)
  have hIpow : I ^ (t + 1) = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
      l.length = t + 1 ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
    rw [hIS, monomialIdeal_pow]
  rw [mem_associatedPrimes_quotient_iff]
  refine ⟨varPrime_isPrime K P', MvPolynomial.monomial d'' (1 : K), ?_⟩
  rw [hIpow, eq_comm, colon_monomial_eq_varPrime_iff]
  constructor
  · -- Show for every v ∈ P', monomial (d'' + single v 1) 1 ∈ I^(t+1)
    intro v hvP'
    rw [← hIpow]
    rcases Finset.mem_union.mp hvP' with hvP1' | hvP2'
    · rcases Finset.mem_union.mp hvP1' with hvP1 | hvNx
      · -- v ∈ P1: (d + single v 1) ∈ I^t, (single x 1 + single y 1) ∈ I
        have h1 : MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) *
            MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1) (1 : K) ∈ I ^ (t + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul (hdu_mem v hvP1) (hedge_mem x y hxy)
        rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
        have hle : (d + Finsupp.single v 1) + (Finsupp.single x 1 + Finsupp.single y 1) ≤ d'' + Finsupp.single v 1 := by
          intro w
          simp only [d'', Finsupp.add_apply]
          omega
        rw [hIpow] at h1 ⊢
        exact monomial_mem_monomialIdeal_of_le hle h1
      · -- v ∈ N(x): (d + single y 1) ∈ I^t, (single x 1 + single v 1) ∈ I
        have hxv : G.Adj x v := (Finset.mem_filter.mp hvNx).2
        have h1 : MvPolynomial.monomial (d + Finsupp.single y 1) (1 : K) *
            MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single v 1) (1 : K) ∈ I ^ (t + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul (hdu_mem y hyP1) (hedge_mem x v hxv)
        rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
        have hle : (d + Finsupp.single y 1) + (Finsupp.single x 1 + Finsupp.single v 1) ≤ d'' + Finsupp.single v 1 := by
          intro w
          simp only [d'', Finsupp.add_apply]
          omega
        rw [hIpow] at h1 ⊢
        exact monomial_mem_monomialIdeal_of_le hle h1
    · -- v ∈ P2': since P2' is a MINIMAL vertex cover of G[V \ P1'], v has a neighbor w ∈ V \ P'
      have hnotvc : ¬ (inducedSubgraphClutter G (Finset.univ \ P1')).IsVertexCover (P2'.erase v) := by
        intro hvc
        have heq := hP2'min.2 (P2'.erase v) hvc (Finset.erase_subset v P2')
        have hv_in : v ∈ P2'.erase v := heq.symm ▸ hvP2'
        exact (Finset.mem_erase.mp hv_in).1 rfl
      unfold Clutter.IsVertexCover at hnotvc
      push Not at hnotvc
      obtain ⟨e, he, hdisj⟩ := hnotvc
      have heG := (Finset.mem_filter.mp he).1
      have hesub := (Finset.mem_filter.mp he).2
      obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G e).mp heG
      have hvc_e := hP2'min.1 {u, w} he
      obtain ⟨z, hz⟩ := hvc_e
      rw [Finset.mem_inter] at hz
      have hzv : z = v := by
        by_contra hne
        have : z ∈ P2'.erase v ∩ {u, w} := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hz.1⟩, hz.2⟩
        rw [hdisj] at this
        exact Finset.notMem_empty z this
      rw [hzv] at hz
      -- The other endpoint of {u, w} is adjacent to v, lies in V \ P1', and is NOT in P2'
      have hother : ∃ w' ∈ Finset.univ \ P', G.Adj v w' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.2 with hvu | hvw
        · refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwP' => ?_⟩, hvu ▸ huw⟩
          rcases Finset.mem_union.mp hwP' with hwP1' | hwP2'
          · exact (Finset.mem_sdiff.mp (hesub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))).2 hwP1'
          · have hne : w ≠ v := (G.ne_of_adj (hvu ▸ huw)).symm
            have : w ∈ P2'.erase v ∩ {u, w} := Finset.mem_inter.mpr
              ⟨Finset.mem_erase.mpr ⟨hne, hwP2'⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
            rw [hdisj] at this
            exact Finset.notMem_empty w this
        · refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huP' => ?_⟩, (hvw ▸ huw).symm⟩
          rcases Finset.mem_union.mp huP' with huP1' | huP2'
          · exact (Finset.mem_sdiff.mp (hesub (Finset.mem_insert_self u {w}))).2 huP1'
          · have hne : u ≠ v := G.ne_of_adj (hvw ▸ huw)
            have : u ∈ P2'.erase v ∩ {u, w} := Finset.mem_inter.mpr
              ⟨Finset.mem_erase.mpr ⟨hne, huP2'⟩, Finset.mem_insert_self u {w}⟩
            rw [hdisj] at this
            exact Finset.notMem_empty u this
      obtain ⟨w', hw'compl, hvw'⟩ := hother
      have h1 : MvPolynomial.monomial (d + Finsupp.single y 1) (1 : K) *
          MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single w' 1) (1 : K) ∈ I ^ (t + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (hdu_mem y hyP1) (hedge_mem v w' hvw')
      rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
      have hle : (d + Finsupp.single y 1) + (Finsupp.single v 1 + Finsupp.single w' 1) ≤ d'' + Finsupp.single v 1 := by
        intro a
        simp only [d'', M, Finsupp.add_apply, finsetExp_apply, Finsupp.single_apply]
        by_cases ha : w' = a
        · subst ha; simp [hw'compl]; omega
        · simp [ha]; omega
      rw [hIpow] at h1 ⊢
      exact monomial_mem_monomialIdeal_of_le hle h1
  · -- Show for every e supported outside P', monomial (d'' + e) 1 ∉ I^(t+1)
    intro e heP' hmem
    rw [← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff] at hmem
    obtain ⟨l, hlen, hlS, hle⟩ := hmem
    -- Every edge in l must be contained in P'
    have hl_in_P' : ∀ a ∈ l, ∀ v : V, v ∉ P' → a v = 0 := by
      intro a hal v hvnotP'
      obtain ⟨edge, hedge, rfl⟩ := hlS a hal
      obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
      by_contra hne0
      have hv_mem : v ∈ ({u, w} : Finset V) := by
        by_contra hnot
        rw [finsetExp_apply, if_neg hnot] at hne0
        exact hne0 rfl
      -- The other vertex z of {u, w} is adjacent to v and has 1 <= (d'' + e) z
      have hother : ∃ z : V, G.Adj v z ∧ 1 ≤ (d'' + e) z := by
        have ha_le : finsetExp ({u, w} : Finset V) ≤ d'' + e := by
          have hl_ge : ∀ L : List (V →₀ ℕ), ∀ b ∈ L, b ≤ L.sum := by
            intro L
            induction L with
            | nil => intro _ h; simp at h
            | cons x xs ih =>
              intro b hb
              rw [List.sum_cons]
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact le_self_add
              · exact (ih b hb').trans le_add_self
          exact (hl_ge l _ hal).trans hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with hvu | hvw
        · have hw_in : w ∈ ({u, w} : Finset V) := by simp
          exact ⟨w, hvu ▸ huw, (finsetExp_le_iff ({u, w} : Finset V) (d'' + e)).mp ha_le w hw_in⟩
        · have hu_in : u ∈ ({u, w} : Finset V) := by simp
          exact ⟨u, (hvw ▸ huw).symm, (finsetExp_le_iff ({u, w} : Finset V) (d'' + e)).mp ha_le u hu_in⟩
      obtain ⟨z, hvz, hzpos⟩ := hother
      -- If z ∉ P', then {v, z} is an edge in V \ P1' not covered by P2', contradiction!
      by_cases hzP' : z ∈ P'
      · -- z ∈ P' ⇒ e z = 0 and M z = 0, so z ∈ Pa ∪ {x, y} = Pa ∪ {x}
        have hez : e z = 0 := heP' z hzP'
        have hMz : M z = 0 := by simp [M, finsetExp_apply, hzP']
        have hsum_z : (d'' + e) z = d z + (Finsupp.single x 1) z + (Finsupp.single y 1) z := by
          simp only [d'', Finsupp.add_apply, hez, hMz, add_zero]
        have hz_cases : z ∈ Pa ∨ z = x := by
          by_cases hdz : d z ≠ 0
          · exact Or.inl (hd_supp z hdz)
          · push Not at hdz
            rw [hdz, zero_add] at hsum_z
            by_cases hzx : z = x
            · exact Or.inr hzx
            · by_cases hzy : z = y
              · exact Or.inl (hzy ▸ hyPa)
              · simp only [Finsupp.single_apply, Ne.symm hzx, Ne.symm hzy, ↓reduceIte, add_zero] at hsum_z
                omega
        rcases hz_cases with hzPa | hzx
        · -- z ∈ Pa ⇒ v ∈ N1 ⊆ P1 ⊆ P1' ⊆ P'
          have hvN1 : v ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, z, hzPa, hvz.symm⟩
          exact hvnotP' (Finset.mem_union_left P2' (Finset.mem_union_left _ (Finset.mem_union_right Pa hvN1)))
        · -- z = x ⇒ v ∈ N(x) ⊆ P1' ⊆ P'
          have hvNx : v ∈ Finset.univ.filter (fun w => G.Adj x w) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hzx ▸ hvz.symm⟩
          exact hvnotP' (Finset.mem_union_left P2' (Finset.mem_union_right P1 hvNx))
      · -- Both v and z are outside P', so both are outside P1' and outside P2'
        have hv_not_P1' : v ∉ P1' := fun h => hvnotP' (Finset.mem_union_left P2' h)
        have hz_not_P1' : z ∉ P1' := fun h => hzP' (Finset.mem_union_left P2' h)
        have hvz_edge : ({v, z} : Finset V) ∈ (inducedSubgraphClutter G (Finset.univ \ P1')).edges := by
          refine Finset.mem_filter.mpr ⟨(Clutter.mem_ofGraph_edges_iff G _).mpr ⟨v, z, hvz, rfl⟩, ?_⟩
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not_P1'⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_not_P1'⟩
        obtain ⟨q, hq⟩ := hP2'min.1 {v, z} hvz_edge
        rw [Finset.mem_inter] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq.2 with rfl | rfl
        · exact hvnotP' (Finset.mem_union_right P1' hq.1)
        · exact hzP' (Finset.mem_union_right P1' hq.1)
    -- Sum coordinates over P': LHS = 2 * (t + 1), RHS <= (2 * t - 1) + 2 = 2 * t + 1
    have hlhs : ∑ v ∈ P', l.sum v = 2 * (t + 1) := by
      have hsum_list : ∀ L : List (V →₀ ℕ),
          (∀ a ∈ L, a ∈ S) → (∀ a ∈ L, ∀ v, v ∉ P' → a v = 0) →
          ∑ v ∈ P', L.sum v = 2 * L.length := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons a as ihas =>
          intro haS ha0
          rw [List.sum_cons, List.length_cons]
          have hsplit : ∑ v ∈ P', (a + as.sum) v = (∑ v ∈ P', a v) + ∑ v ∈ P', as.sum v := by
            simp_rw [Finsupp.add_apply]; rw [Finset.sum_add_distrib]
          rw [hsplit, ihas (fun b hb => haS b (List.mem_cons_of_mem a hb))
            (fun b hb => ha0 b (List.mem_cons_of_mem a hb))]
          obtain ⟨edge, hedge, rfl⟩ := haS a List.mem_cons_self
          obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
          have huP' : u ∈ P' := by
            by_contra hnot
            have := ha0 _ List.mem_cons_self u hnot
            simp [finsetExp_apply] at this
          have hwP' : w ∈ P' := by
            by_contra hnot
            have := ha0 _ List.mem_cons_self w hnot
            simp [finsetExp_apply] at this
          have ha_sum : ∑ v ∈ P', finsetExp ({u, w} : Finset V) v = 2 := by
            simp_rw [finsetExp_apply]
            rw [Finset.sum_boole, Nat.cast_id]
            have hfilt : P'.filter (fun v => v ∈ ({u, w} : Finset V)) = {u, w} := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · exact fun h => h.2
              · rintro (rfl | rfl) <;> simp [huP', hwP']
            rw [hfilt, Finset.card_pair (G.ne_of_adj huw)]
          omega
      rw [hsum_list l hlS hl_in_P', hlen]
    have hrhs : ∑ v ∈ P', l.sum v ≤ 2 * t + 1 := by
      have h1 : ∑ v ∈ P', l.sum v ≤ ∑ v ∈ P', (d'' + e) v := Finset.sum_le_sum fun v _ => hle v
      have h2 : ∑ v ∈ P', (d'' + e) v =
          (∑ v ∈ P', d v) + (∑ v ∈ P', Finsupp.single x 1 v) + (∑ v ∈ P', Finsupp.single y 1 v) := by
        have hterm : ∀ v ∈ P', (d'' + e) v = d v + Finsupp.single x 1 v + Finsupp.single y 1 v := by
          intro v hvP'
          have hMz : M v = 0 := by simp [M, finsetExp_apply, hvP']
          have hez : e v = 0 := heP' v hvP'
          simp [d'', Finsupp.add_apply, hMz, hez]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hd_sum : ∑ v ∈ P', d v ≤ ∑ v : V, d v := Finset.sum_le_sum_of_subset (Finset.subset_univ P')
      have hx_sum : ∑ v ∈ P', Finsupp.single x 1 v ≤ 1 := by
        calc ∑ v ∈ P', Finsupp.single x 1 v ≤ ∑ v : V, Finsupp.single x 1 v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ P')
          _ = 1 := by simp [Finsupp.single_apply]
      have hy_sum : ∑ v ∈ P', Finsupp.single y 1 v ≤ 1 := by
        calc ∑ v ∈ P', Finsupp.single y 1 v ≤ ∑ v : V, Finsupp.single y 1 v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ P')
          _ = 1 := by simp [Finsupp.single_apply]
      omega
    omega

/-- Corollary 4.10 (as printed): Connected graph containing an odd cycle of length `2k+1` whose non-cycle vertices are leaves. -/
def claim_9 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : Fin (2 * k + 1) ↪ V),
    1 ≤ k →
    G.Connected →
    (∀ i : Fin (2 * k + 1), G.Adj (f i) (f (i + 1))) →
    (∀ v : V, (∀ i : Fin (2 * k + 1), f i ≠ v) → ∃! w : V, G.Adj v w) →
    ∀ t : ℕ, k + 1 ≤ t →
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) =
        (graphEdgeIdeal K G).minimalPrimes ∪ {maxHomogIdeal K} ∧
      ∃ d : V →₀ ℕ, (∑ v : V, d v = 2 * t - 1) ∧
        ((graphEdgeIdeal K G) ^ t).colon {MvPolynomial.monomial d (1 : K)} = maxHomogIdeal K

/-- Counterexample graph for Corollary 4.10: 5-cycle 0-1-2-3-4-0 with chord 1-3 and leaf 5 attached to 4. -/
def c410Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel c410Graph.Adj := fun u v => by
  unfold c410Graph; dsimp; infer_instance

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  let f : Fin 5 ↪ Fin 6 := Fin.castLEEmb (by omega)
  have hconn : c410Graph.Connected := by
    refine ⟨fun u v => ?_⟩
    have h4 : ∀ x : Fin 6, c410Graph.Reachable x 4 := by
      intro x
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (u := (1 : Fin 6)) (v := 0) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact (SimpleGraph.Adj.reachable (u := (2 : Fin 6)) (v := 3) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl 4
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h4 u).trans (h4 v).symm
  have hcyc : ∀ i : Fin 5, c410Graph.Adj (f i) (f (i + 1)) := by
    intro i; fin_cases i <;> decide
  have hleaf : ∀ v : Fin 6, (∀ i : Fin 5, f i ≠ v) → ∃! w : Fin 6, c410Graph.Adj v w := by
    intro v hv
    fin_cases v
    · exact False.elim (hv 0 rfl)
    · exact False.elim (hv 1 rfl)
    · exact False.elim (hv 2 rfl)
    · exact False.elim (hv 3 rfl)
    · exact False.elim (hv 4 rfl)
    · refine ⟨4, by decide, fun w hw => ?_⟩
      fin_cases w <;> simp [c410Graph] at hw ⊢
  obtain ⟨hass, _⟩ := h (Fin 6) ℚ c410Graph 2 f (by omega) hconn hcyc hleaf 3 (by omega)
  set R := MvPolynomial (Fin 6) ℚ
  set I := graphEdgeIdeal ℚ c410Graph
  set P : Finset (Fin 6) := {0, 1, 2, 3, 4}
  set p := varPrime ℚ P
  set S : Set (Fin 6 →₀ ℕ) := finsetExp '' ((Clutter.ofGraph c410Graph).edges : Set (Finset (Fin 6)))
  have hIS : I = monomialIdeal ℚ S := edgeIdeal_eq_monomialIdeal ℚ (Clutter.ofGraph c410Graph)
  have hIpow : I ^ 3 = monomialIdeal ℚ { b | ∃ l : List (Fin 6 →₀ ℕ),
      l.length = 3 ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
    rw [hIS, monomialIdeal_pow]
  -- Witness d = (0, 2, 2, 1, 0, 1) shows p ∈ Ass(R/I^3)
  let d : Fin 6 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 2 + Finsupp.single 3 1 + Finsupp.single 5 1
  have hedge : ∀ u v : Fin 6, c410Graph.Adj u v → finsetExp ({u, v} : Finset (Fin 6)) ∈ S :=
    fun u v huv => ⟨{u, v}, (Clutter.mem_ofGraph_edges_iff c410Graph _).mpr ⟨u, v, huv, rfl⟩, rfl⟩
  have hp_ass : p ∈ associatedPrimes R (R ⧸ I ^ 3) := by
    rw [mem_associatedPrimes_quotient_iff]
    refine ⟨varPrime_isPrime ℚ P, MvPolynomial.monomial d 1, ?_⟩
    rw [hIpow, eq_comm, colon_monomial_eq_varPrime_iff]
    constructor
    · intro v hvP
      rw [← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff]
      have hmemP : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
        simpa [P] using hvP
      rcases hmemP with rfl | rfl | rfl | rfl | rfl
      · refine ⟨[finsetExp {0, 1}, finsetExp {1, 2}, finsetExp {2, 3}], rfl, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hedge _ _ (by decide)
        · intro i; fin_cases i <;> simp [d, finsetExp_apply, Finsupp.add_apply, Finsupp.single_apply]
      · refine ⟨[finsetExp {1, 2}, finsetExp {1, 2}, finsetExp {1, 3}], rfl, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hedge _ _ (by decide)
        · intro i; fin_cases i <;> simp [d, finsetExp_apply, Finsupp.add_apply, Finsupp.single_apply]
      · refine ⟨[finsetExp {1, 2}, finsetExp {1, 2}, finsetExp {2, 3}], rfl, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hedge _ _ (by decide)
        · intro i; fin_cases i <;> simp [d, finsetExp_apply, Finsupp.add_apply, Finsupp.single_apply]
      · refine ⟨[finsetExp {1, 2}, finsetExp {1, 3}, finsetExp {2, 3}], rfl, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hedge _ _ (by decide)
        · intro i; fin_cases i <;> simp [d, finsetExp_apply, Finsupp.add_apply, Finsupp.single_apply]
      · refine ⟨[finsetExp {4, 5}, finsetExp {1, 2}, finsetExp {1, 3}], rfl, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact hedge _ _ (by decide)
        · intro i; fin_cases i <;> simp [d, finsetExp_apply, Finsupp.add_apply, Finsupp.single_apply]
    · intro e heP hmem
      rw [← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff] at hmem
      obtain ⟨l, hlen, hlS, hle⟩ := hmem
      have he4 : (d + e) 4 = 0 := by
        have := heP 4 (by simp [P])
        simp [d, Finsupp.add_apply, Finsupp.single_apply, this]
      have hsum_P : ∀ L : List (Fin 6 →₀ ℕ), (∀ a ∈ L, a ∈ S) → (∀ a ∈ L, a 4 = 0) →
          L.sum 0 + L.sum 1 + L.sum 2 + L.sum 3 + L.sum 4 = 2 * L.length := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons a as ih =>
          intro haS ha4
          rw [List.sum_cons, List.length_cons]
          have ih' := ih (fun b hb => haS b (List.mem_cons_of_mem a hb))
            (fun b hb => ha4 b (List.mem_cons_of_mem a hb))
          obtain ⟨edge, hedgeE, rfl⟩ := haS a List.mem_cons_self
          obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff c410Graph edge).mp hedgeE
          have h4 := ha4 _ List.mem_cons_self
          simp only [Finsupp.add_apply]
          have huw_sum : finsetExp ({u, w} : Finset (Fin 6)) 0 + finsetExp ({u, w} : Finset (Fin 6)) 1 +
              finsetExp ({u, w} : Finset (Fin 6)) 2 + finsetExp ({u, w} : Finset (Fin 6)) 3 +
              finsetExp ({u, w} : Finset (Fin 6)) 4 = 2 := by
            fin_cases u <;> fin_cases w <;> simp [c410Graph, finsetExp_apply] at huw h4 ⊢
          omega
      have hl4 : ∀ a ∈ l, a 4 = 0 := by
        intro a hal
        have ha_le : a ≤ l.sum := by
          clear hlen hlS hle he4 hsum_P
          induction l with
          | nil => simp at hal
          | cons b bs ih =>
            rw [List.sum_cons]
            rcases List.mem_cons.mp hal with rfl | h'
            · exact le_self_add
            · exact (ih h').trans le_add_self
        have := (ha_le 4).trans (hle 4)
        omega
      have hdeg := hsum_P l hlS hl4
      rw [hlen] at hdeg
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4
      have he0 : e 0 = 0 := heP 0 (by simp [P])
      have he1 : e 1 = 0 := heP 1 (by simp [P])
      have he2 : e 2 = 0 := heP 2 (by simp [P])
      have he3 : e 3 = 0 := heP 3 (by simp [P])
      simp only [d, Finsupp.add_apply, Finsupp.single_apply, he0, he1, he2, he3, he4,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at h0 h1 h2 h3 h4
      omega
  rw [hass] at hp_ass
  rcases hp_ass with hp_min | hp_max
  · -- p is not minimal: I ≤ varPrime ℚ {1, 2, 4} < p
    set Q : Finset (Fin 6) := {1, 2, 4}
    have hIQ : I ≤ varPrime ℚ Q := by
      dsimp only [I, graphEdgeIdeal]
      rw [edgeIdeal, Ideal.span_le]
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff c410Graph e).mp he
      dsimp only
      rw [SetLike.mem_coe, prod_X_eq_monomial_finsetExp, mem_varPrime_iff]
      intro u' hu'
      have hu'eq : u' = finsetExp ({u, w} : Finset (Fin 6)) :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu')
      rw [hu'eq]
      have hu6 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by fin_cases u <;> simp
      have hw6 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by fin_cases w <;> simp
      rcases hu6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [c410Graph] at huw
      all_goals
        first
        | (refine ⟨1, by simp [Q], ?_⟩; rw [finsetExp_apply]; simp; done)
        | (refine ⟨2, by simp [Q], ?_⟩; rw [finsetExp_apply]; simp; done)
        | (refine ⟨4, by simp [Q], ?_⟩; rw [finsetExp_apply]; simp; done)
    have hQp : varPrime ℚ Q ≤ p := by
      rw [varPrime, Ideal.span_le]
      rintro _ ⟨v, hvQ, rfl⟩
      exact Ideal.subset_span ⟨v, by fin_cases v <;> simp [Q, P] at hvQ ⊢, rfl⟩
    have hpQ := hp_min.2 ⟨varPrime_isPrime ℚ Q, hIQ⟩ hQp
    have hX0 : (MvPolynomial.X 0 : R) ∈ varPrime ℚ Q := hpQ (Ideal.subset_span ⟨0, by simp [P], rfl⟩)
    rw [mem_varPrime_iff] at hX0
    obtain ⟨v, hvQ, hvge⟩ := hX0 (Finsupp.single 0 1) (by simp [MvPolynomial.X])
    fin_cases v <;> simp [Q, Finsupp.single_apply] at hvQ hvge
  · -- p ≠ maxHomogIdeal ℚ
    have hX5 : (MvPolynomial.X 5 : R) ∈ p := by
      rw [Set.mem_singleton_iff.mp hp_max]
      exact Ideal.subset_span ⟨5, Finset.mem_univ 5, rfl⟩
    rw [mem_varPrime_iff] at hX5
    obtain ⟨v, hvP, hvge⟩ := hX5 (Finsupp.single 5 1) (by simp [MvPolynomial.X])
    fin_cases v <;> simp [P, Finsupp.single_apply] at hvP hvge

/-- Normally torsion-free ideal (Section 4): `Ass(R/I^i) ⊆ Ass(R/I)` for all `i >= 1` and `I ≠ R`. -/
def IsNormallyTorsionFree {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) : Prop :=
  I ≠ ⊤ ∧ ∀ i : ℕ, 1 ≤ i →
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ i) ⊆
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I)

/-- Unmixed clutter: all minimal vertex covers have the same cardinality. -/
def Clutter.IsUnmixed {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : Prop :=
  ∀ S₁ S₂ : Finset V, C.IsMinVertexCover S₁ → C.IsMinVertexCover S₂ → S₁.card = S₂.card

lemma map_rename_inl_monomialIdeal {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (K : Type*) [Field K] (S₁ : Set (V₁ →₀ ℕ)) :
    Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom (monomialIdeal K S₁) =
    monomialIdeal K (Finsupp.mapDomain Sum.inl '' S₁) := by
  unfold monomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, exists_exists_and_eq_and, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.rename_monomial]

lemma map_rename_inr_monomialIdeal {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (K : Type*) [Field K] (S₂ : Set (V₂ →₀ ℕ)) :
    Ideal.map (MvPolynomial.rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom (monomialIdeal K S₂) =
    monomialIdeal K (Finsupp.mapDomain Sum.inr '' S₂) := by
  unfold monomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, exists_exists_and_eq_and, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.rename_monomial]

lemma monomialIdeal_sup {V : Type*} (K : Type*) [Field K] (S₁ S₂ : Set (V →₀ ℕ)) :
    monomialIdeal K S₁ ⊔ monomialIdeal K S₂ = monomialIdeal K (S₁ ∪ S₂) := by
  unfold monomialIdeal
  rw [← Ideal.span_union, Set.image_union]

lemma map_rename_varPrime_sup {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (K : Type*) [Field K] (A₁ : Finset V₁) (A₂ : Finset V₂) :
    Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom (varPrime K A₁) ⊔
    Ideal.map (MvPolynomial.rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom (varPrime K A₂) =
    varPrime K (A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  unfold varPrime
  rw [Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_union, Finset.mem_map,
    Function.Embedding.coeFn_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro (⟨_, ⟨v, hv, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl v, Or.inl ⟨v, hv, rfl⟩, by simp⟩
    · exact ⟨Sum.inr w, Or.inr ⟨w, hw, rfl⟩, by simp⟩
  · rintro ⟨u, ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩
    · exact Or.inl ⟨MvPolynomial.X v, ⟨v, hv, rfl⟩, by simp⟩
    · exact Or.inr ⟨MvPolynomial.X w, ⟨w, hw, rfl⟩, by simp⟩

lemma split_sum_exp {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (d : V₁ ⊕ V₂ →₀ ℕ) :
    Finsupp.mapDomain Sum.inl (d.comapDomain Sum.inl Sum.inl_injective.injOn) +
    Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn) = d := by
  ext x
  cases x with
  | inl v =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.comapDomain_apply]
    have h0 : Finsupp.mapDomain Sum.inr (d.comapDomain Sum.inr Sum.inr_injective.injOn) (Sum.inl v) = 0 := by
      rw [Finsupp.mapDomain_notin_range]
      rintro ⟨w, hw⟩; cases hw
    rw [h0, add_zero]
  | inr w =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.comapDomain_apply]
    have h0 : Finsupp.mapDomain Sum.inl (d.comapDomain Sum.inl Sum.inl_injective.injOn) (Sum.inr w) = 0 := by
      rw [Finsupp.mapDomain_notin_range]
      rintro ⟨v, hv⟩; cases hv
    rw [h0, zero_add]

lemma monomial_mem_disjoint_sum_pow_iff {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {K : Type*} [Field K] (S₁ : Set (V₁ →₀ ℕ)) (S₂ : Set (V₂ →₀ ℕ))
    (t : ℕ) (d : V₁ ⊕ V₂ →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈
      (monomialIdeal K (Finsupp.mapDomain Sum.inl '' S₁ ∪ Finsupp.mapDomain Sum.inr '' S₂)) ^ t ↔
    ∃ a b : ℕ, a + b = t ∧
      MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) (1 : K) ∈ (monomialIdeal K S₁) ^ a ∧
      MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn) (1 : K) ∈ (monomialIdeal K S₂) ^ b := by
  classical
  simp only [monomial_mem_monomialIdeal_pow_iff]
  constructor
  · rintro ⟨l, hlen, hlS, hle⟩
    have hsplit : ∀ L : List (V₁ ⊕ V₂ →₀ ℕ),
        (∀ x ∈ L, x ∈ Finsupp.mapDomain Sum.inl '' S₁ ∪ Finsupp.mapDomain Sum.inr '' S₂) →
        ∃ (L₁ : List (V₁ →₀ ℕ)) (L₂ : List (V₂ →₀ ℕ)),
          L₁.length + L₂.length = L.length ∧
          (∀ a ∈ L₁, a ∈ S₁) ∧ (∀ b ∈ L₂, b ∈ S₂) ∧
          Finsupp.mapDomain Sum.inl L₁.sum + Finsupp.mapDomain Sum.inr L₂.sum = L.sum := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨[], [], by simp, by simp, by simp, by simp⟩
      | cons x xs ih =>
        intro hx
        obtain ⟨L₁, L₂, hlen', hL₁, hL₂, hsum⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
        rcases hx x List.mem_cons_self with ⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩
        · refine ⟨s₁ :: L₁, L₂, by simp; omega, ?_, hL₂, ?_⟩
          · intro a ha; rcases List.mem_cons.mp ha with rfl | ha'; exact hs₁; exact hL₁ a ha'
          · rw [List.sum_cons, List.sum_cons, Finsupp.mapDomain_add, add_assoc, hsum]
        · refine ⟨L₁, s₂ :: L₂, by simp; omega, hL₁, ?_, ?_⟩
          · intro b hb; rcases List.mem_cons.mp hb with rfl | hb'; exact hs₂; exact hL₂ b hb'
          · rw [List.sum_cons, List.sum_cons, Finsupp.mapDomain_add, ← add_assoc,
              add_comm (Finsupp.mapDomain Sum.inl L₁.sum), add_assoc, hsum]
    obtain ⟨L₁, L₂, hlen12, hL₁, hL₂, hsum12⟩ := hsplit l hlS
    refine ⟨L₁.length, L₂.length, by omega, ⟨L₁, rfl, hL₁, ?_⟩, ⟨L₂, rfl, hL₂, ?_⟩⟩
    · intro v
      have hv := hle (Sum.inl v)
      rw [← hsum12, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hv
      rw [Finsupp.comapDomain_apply]
      omega
    · intro w
      have hw := hle (Sum.inr w)
      rw [← hsum12, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hw
      rw [Finsupp.comapDomain_apply]
      omega
  · rintro ⟨a, b, hab, ⟨L₁, hL₁len, hL₁S, hL₁le⟩, ⟨L₂, hL₂len, hL₂S, hL₂le⟩⟩
    refine ⟨L₁.map (Finsupp.mapDomain Sum.inl) ++ L₂.map (Finsupp.mapDomain Sum.inr), ?_, ?_, ?_⟩
    · simp [hL₁len, hL₂len, hab]
    · intro x hx
      rcases List.mem_append.mp hx with hx₁ | hx₂
      · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hx₁
        exact Or.inl ⟨s₁, hL₁S s₁ hs₁, rfl⟩
      · obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hx₂
        exact Or.inr ⟨s₂, hL₂S s₂ hs₂, rfl⟩
    · have hsum_map₁ : ∀ (L : List (V₁ →₀ ℕ)),
          (L.map (Finsupp.mapDomain (Sum.inl : V₁ → V₁ ⊕ V₂))).sum = Finsupp.mapDomain Sum.inl L.sum := by
        intro L
        induction L with
        | nil => simp
        | cons u us ih => rw [List.map_cons, List.sum_cons, List.sum_cons, Finsupp.mapDomain_add, ih]
      have hsum_map₂ : ∀ (L : List (V₂ →₀ ℕ)),
          (L.map (Finsupp.mapDomain (Sum.inr : V₂ → V₁ ⊕ V₂))).sum = Finsupp.mapDomain Sum.inr L.sum := by
        intro L
        induction L with
        | nil => simp
        | cons u us ih => rw [List.map_cons, List.sum_cons, List.sum_cons, Finsupp.mapDomain_add, ih]
      rw [List.sum_append, hsum_map₁, hsum_map₂]
      intro u
      cases u with
      | inl v =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        have h0 : Finsupp.mapDomain Sum.inr L₂.sum (Sum.inl v) = 0 := by
          rw [Finsupp.mapDomain_notin_range]; rintro ⟨w, hw⟩; cases hw
        rw [h0, add_zero]
        exact hL₁le v
      | inr w =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        have h0 : Finsupp.mapDomain Sum.inl L₁.sum (Sum.inr w) = 0 := by
          rw [Finsupp.mapDomain_notin_range]; rintro ⟨v, hv⟩; cases hv
        rw [h0, zero_add]
        exact hL₂le w

/-- Monomial order `ord_S(d)`: maximum `k` with `x^d ∈ (monomialIdeal K S)^k` when `0 ∉ S`. -/
lemma monomial_not_mem_pow_gt_sum {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (S : Set (V →₀ ℕ)) (h0 : (0 : V →₀ ℕ) ∉ S) (d : V →₀ ℕ) :
    ∃ k : ℕ, MvPolynomial.monomial d (1 : K) ∉ (monomialIdeal K S) ^ (k + 1) := by
  refine ⟨∑ v : V, d v, ?_⟩
  rw [monomial_mem_monomialIdeal_pow_iff]
  rintro ⟨l, hlen, hlS, hle⟩
  have hge : l.length ≤ ∑ v : V, l.sum v := by
    clear hlen hle
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.length_cons, List.sum_cons]
      have hsplit : ∑ v : V, (a + as.sum) v = (∑ v : V, a v) + ∑ v : V, as.sum v := by
        simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
      have ha1 : 1 ≤ ∑ v : V, a v := by
        by_contra hlt
        have hzero : ∑ v : V, a v = 0 := by omega
        have ha0 : a = 0 := by
          ext v
          have hle_v : a v ≤ ∑ u : V, a u :=
            Finset.single_le_sum (f := fun u : V => a u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          rw [Finsupp.zero_apply]
          omega
        exact h0 (ha0 ▸ hlS a List.mem_cons_self)
      have ih' := ih (fun b hb => hlS b (List.mem_cons_of_mem a hb))
      omega
  have hsum_le : ∑ v : V, l.sum v ≤ ∑ v : V, d v := Finset.sum_le_sum (fun v _ => hle v)
  omega

/-- Lemma 4.11 (`disjoint`, as printed): Associated primes of powers of a sum of square-free monomial ideals in disjoint variable blocks. -/
def claim_10 : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (K : Type) [Field K]
    (I₁ : Ideal (MvPolynomial V₁ K)) (I₂ : Ideal (MvPolynomial V₂ K)) (t : ℕ),
    IsSquareFreeMonomialIdeal I₁ → IsSquareFreeMonomialIdeal I₂ →
    1 ≤ t →
    let I : Ideal (MvPolynomial (V₁ ⊕ V₂) K) :=
      Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
    ∀ p : Ideal (MvPolynomial (V₁ ⊕ V₂) K),
      p ∈ associatedPrimes (MvPolynomial (V₁ ⊕ V₂) K) (MvPolynomial (V₁ ⊕ V₂) K ⧸ I ^ t) ↔
      ∃ (p₁ : Ideal (MvPolynomial V₁ K)) (p₂ : Ideal (MvPolynomial V₂ K)) (t₁ t₂ : ℕ),
        1 ≤ t₁ ∧ 1 ≤ t₂ ∧ (t₁ - 1) + (t₂ - 1) = t - 1 ∧
        p₁ ∈ associatedPrimes (MvPolynomial V₁ K) (MvPolynomial V₁ K ⧸ I₁ ^ t₁) ∧
        p₂ ∈ associatedPrimes (MvPolynomial V₂ K) (MvPolynomial V₂ K ⧸ I₂ ^ t₂) ∧
        p = Ideal.map (MvPolynomial.rename Sum.inl).toRingHom p₁ ⊔
            Ideal.map (MvPolynomial.rename Sum.inr).toRingHom p₂

lemma associatedPrimes_disjoint_sum_pow_iff_nonzero :
    ∀ (V₁ V₂ : Type) [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
      (K : Type) [Field K]
      (I₁ : Ideal (MvPolynomial V₁ K)) (I₂ : Ideal (MvPolynomial V₂ K)) (t : ℕ),
      IsSquareFreeMonomialIdeal I₁ → IsSquareFreeMonomialIdeal I₂ →
      I₁ ≠ ⊥ → I₂ ≠ ⊥ → 1 ≤ t →
      let I : Ideal (MvPolynomial (V₁ ⊕ V₂) K) :=
        Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
      ∀ p : Ideal (MvPolynomial (V₁ ⊕ V₂) K),
        p ∈ associatedPrimes (MvPolynomial (V₁ ⊕ V₂) K) (MvPolynomial (V₁ ⊕ V₂) K ⧸ I ^ t) ↔
        ∃ (p₁ : Ideal (MvPolynomial V₁ K)) (p₂ : Ideal (MvPolynomial V₂ K)) (t₁ t₂ : ℕ),
          1 ≤ t₁ ∧ 1 ≤ t₂ ∧ (t₁ - 1) + (t₂ - 1) = t - 1 ∧
          p₁ ∈ associatedPrimes (MvPolynomial V₁ K) (MvPolynomial V₁ K ⧸ I₁ ^ t₁) ∧
          p₂ ∈ associatedPrimes (MvPolynomial V₂ K) (MvPolynomial V₂ K ⧸ I₂ ^ t₂) ∧
          p = Ideal.map (MvPolynomial.rename Sum.inl).toRingHom p₁ ⊔
              Ideal.map (MvPolynomial.rename Sum.inr).toRingHom p₂ := by
  classical
  intro V₁ V₂ _ _ _ _ K _ I₁ I₂ t ⟨S₁, _, hI₁⟩ ⟨S₂, _, hI₂⟩ hI₁ne hI₂ne ht
  dsimp only
  intro p
  subst hI₁ hI₂
  set S : Set (V₁ ⊕ V₂ →₀ ℕ) := Finsupp.mapDomain Sum.inl '' S₁ ∪ Finsupp.mapDomain Sum.inr '' S₂
  have hIeq : Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom (monomialIdeal K S₁) ⊔
      Ideal.map (MvPolynomial.rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom (monomialIdeal K S₂) =
      monomialIdeal K S := by
    rw [map_rename_inl_monomialIdeal, map_rename_inr_monomialIdeal, monomialIdeal_sup]
  rw [hIeq]
  -- Handle unit ideal cases
  by_cases h01 : (0 : V₁ →₀ ℕ) ∈ S₁
  · have htop1 : monomialIdeal K S₁ = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      have h1 : (1 : MvPolynomial V₁ K) = MvPolynomial.monomial 0 1 := by simp
      rw [h1, monomial_mem_monomialIdeal_iff]; exact ⟨0, h01, le_refl _⟩
    have htopS : monomialIdeal K S = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      have h1 : (1 : MvPolynomial (V₁ ⊕ V₂) K) = MvPolynomial.monomial 0 1 := by simp
      rw [h1, monomial_mem_monomialIdeal_iff]
      exact ⟨0, Or.inl ⟨0, h01, by simp⟩, le_refl _⟩
    constructor
    · intro hp
      rw [htopS, Ideal.top_pow, mem_associatedPrimes_quotient_iff] at hp
      obtain ⟨hpr, f, hf⟩ := hp
      have : (1 : MvPolynomial (V₁ ⊕ V₂) K) ∈ p := by rw [hf, Submodule.mem_colon_singleton]; trivial
      exact False.elim (hpr.ne_top (Ideal.eq_top_of_isUnit_mem p this isUnit_one))
    · rintro ⟨p₁, _, t₁, _, _, _, _, hp₁, _, _⟩
      rw [htop1, Ideal.top_pow, mem_associatedPrimes_quotient_iff] at hp₁
      obtain ⟨hpr, f, hf⟩ := hp₁
      have : (1 : MvPolynomial V₁ K) ∈ p₁ := by rw [hf, Submodule.mem_colon_singleton]; trivial
      exact False.elim (hpr.ne_top (Ideal.eq_top_of_isUnit_mem p₁ this isUnit_one))
  by_cases h02 : (0 : V₂ →₀ ℕ) ∈ S₂
  · have htop2 : monomialIdeal K S₂ = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      have h1 : (1 : MvPolynomial V₂ K) = MvPolynomial.monomial 0 1 := by simp
      rw [h1, monomial_mem_monomialIdeal_iff]; exact ⟨0, h02, le_refl _⟩
    have htopS : monomialIdeal K S = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      have h1 : (1 : MvPolynomial (V₁ ⊕ V₂) K) = MvPolynomial.monomial 0 1 := by simp
      rw [h1, monomial_mem_monomialIdeal_iff]
      exact ⟨0, Or.inr ⟨0, h02, by simp⟩, le_refl _⟩
    constructor
    · intro hp
      rw [htopS, Ideal.top_pow, mem_associatedPrimes_quotient_iff] at hp
      obtain ⟨hpr, f, hf⟩ := hp
      have : (1 : MvPolynomial (V₁ ⊕ V₂) K) ∈ p := by rw [hf, Submodule.mem_colon_singleton]; trivial
      exact False.elim (hpr.ne_top (Ideal.eq_top_of_isUnit_mem p this isUnit_one))
    · rintro ⟨_, p₂, _, t₂, _, _, _, _, hp₂, _⟩
      rw [htop2, Ideal.top_pow, mem_associatedPrimes_quotient_iff] at hp₂
      obtain ⟨hpr, f, hf⟩ := hp₂
      have : (1 : MvPolynomial V₂ K) ∈ p₂ := by rw [hf, Submodule.mem_colon_singleton]; trivial
      exact False.elim (hpr.ne_top (Ideal.eq_top_of_isUnit_mem p₂ this isUnit_one))
  -- Now 0 ∉ S₁ and 0 ∉ S₂, so monomial orders ord₁, ord₂ are well-defined!
  let ord₁ : (V₁ →₀ ℕ) → ℕ := fun d₁ => Nat.find (monomial_not_mem_pow_gt_sum (K := K) S₁ h01 d₁)
  let ord₂ : (V₂ →₀ ℕ) → ℕ := fun d₂ => Nat.find (monomial_not_mem_pow_gt_sum (K := K) S₂ h02 d₂)
  have hord₁_not : ∀ d₁, MvPolynomial.monomial d₁ (1 : K) ∉ (monomialIdeal K S₁) ^ (ord₁ d₁ + 1) :=
    fun d₁ => Nat.find_spec (monomial_not_mem_pow_gt_sum (K := K) S₁ h01 d₁)
  have hord₁_mem : ∀ d₁, MvPolynomial.monomial d₁ (1 : K) ∈ (monomialIdeal K S₁) ^ (ord₁ d₁) := by
    intro d₁
    cases h : ord₁ d₁ with
    | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ k =>
      have hlt : k < ord₁ d₁ := by omega
      by_contra hnot
      exact Nat.find_min (monomial_not_mem_pow_gt_sum (K := K) S₁ h01 d₁) hlt hnot
  have hord₁_iff : ∀ d₁ k, MvPolynomial.monomial d₁ (1 : K) ∈ (monomialIdeal K S₁) ^ k ↔ k ≤ ord₁ d₁ := by
    intro d₁ k
    constructor
    · intro hk
      by_contra hgt
      have hle : ord₁ d₁ + 1 ≤ k := by omega
      exact hord₁_not d₁ (Ideal.pow_le_pow_right hle hk)
    · intro hk
      exact Ideal.pow_le_pow_right hk (hord₁_mem d₁)
  have hord₂_not : ∀ d₂, MvPolynomial.monomial d₂ (1 : K) ∉ (monomialIdeal K S₂) ^ (ord₂ d₂ + 1) :=
    fun d₂ => Nat.find_spec (monomial_not_mem_pow_gt_sum (K := K) S₂ h02 d₂)
  have hord₂_mem : ∀ d₂, MvPolynomial.monomial d₂ (1 : K) ∈ (monomialIdeal K S₂) ^ (ord₂ d₂) := by
    intro d₂
    cases h : ord₂ d₂ with
    | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ k =>
      have hlt : k < ord₂ d₂ := by omega
      by_contra hnot
      exact Nat.find_min (monomial_not_mem_pow_gt_sum (K := K) S₂ h02 d₂) hlt hnot
  have hord₂_iff : ∀ d₂ k, MvPolynomial.monomial d₂ (1 : K) ∈ (monomialIdeal K S₂) ^ k ↔ k ≤ ord₂ d₂ := by
    intro d₂ k
    constructor
    · intro hk
      by_contra hgt
      have hle : ord₂ d₂ + 1 ≤ k := by omega
      exact hord₂_not d₂ (Ideal.pow_le_pow_right hle hk)
    · intro hk
      exact Ideal.pow_le_pow_right hk (hord₂_mem d₂)
  have hord₁_step : ∀ d₁ v, ord₁ (d₁ + Finsupp.single v 1) ≤ ord₁ d₁ + 1 := by
    intro d₁ v
    by_contra hgt
    have hmem : MvPolynomial.monomial (d₁ + Finsupp.single v 1) (1 : K) ∈
        (monomialIdeal K S₁) ^ (ord₁ d₁ + 2) := (hord₁_iff _ _).mpr (by omega)
    have hnot : MvPolynomial.monomial d₁ (1 : K) ∉ (monomialIdeal K S₁) ^ (ord₁ d₁ + 2) := by
      rw [hord₁_iff]; omega
    have hsub := monomial_mem_pow_sub_one_of_add_single S₁ (by omega) hmem hnot
    exact hord₁_not d₁ hsub
  have hord₂_step : ∀ d₂ w, ord₂ (d₂ + Finsupp.single w 1) ≤ ord₂ d₂ + 1 := by
    intro d₂ w
    by_contra hgt
    have hmem : MvPolynomial.monomial (d₂ + Finsupp.single w 1) (1 : K) ∈
        (monomialIdeal K S₂) ^ (ord₂ d₂ + 2) := (hord₂_iff _ _).mpr (by omega)
    have hnot : MvPolynomial.monomial d₂ (1 : K) ∉ (monomialIdeal K S₂) ^ (ord₂ d₂ + 2) := by
      rw [hord₂_iff]; omega
    have hsub := monomial_mem_pow_sub_one_of_add_single S₂ (by omega) hmem hnot
    exact hord₂_not d₂ hsub
  have hsum_iff : ∀ (d : V₁ ⊕ V₂ →₀ ℕ) (k : ℕ),
      MvPolynomial.monomial d (1 : K) ∈ (monomialIdeal K S) ^ k ↔
      k ≤ ord₁ (d.comapDomain Sum.inl Sum.inl_injective.injOn) +
          ord₂ (d.comapDomain Sum.inr Sum.inr_injective.injOn) := by
    intro d k
    rw [monomial_mem_disjoint_sum_pow_iff]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rw [hord₁_iff] at ha; rw [hord₂_iff] at hb; omega
    · intro hle
      let a := min k (ord₁ (d.comapDomain Sum.inl Sum.inl_injective.injOn))
      refine ⟨a, k - a, by omega, (hord₁_iff _ _).mpr (min_le_right _ _),
        (hord₂_iff _ _).mpr (by omega)⟩
  have hS₁ne : S₁.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    apply hI₁ne; rw [h, monomialIdeal, Set.image_empty, Ideal.span_empty]
  have hS₂ne : S₂.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    apply hI₂ne; rw [h, monomialIdeal, Set.image_empty, Ideal.span_empty]
  constructor
  · -- Forward direction
    intro hp
    have hp' : p ∈ associatedPrimes (MvPolynomial (V₁ ⊕ V₂) K)
        (MvPolynomial (V₁ ⊕ V₂) K ⧸ monomialIdeal K
          { m | ∃ l : List (V₁ ⊕ V₂ →₀ ℕ), l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = m }) := by
      rwa [← monomialIdeal_pow]
    obtain ⟨⟨A, hpA⟩, ⟨d, hpd⟩⟩ := associatedPrime_monomialIdeal_spec _ hp'
    rw [← monomialIdeal_pow] at hpd
    have hcolon := (colon_monomial_eq_varPrime_iff (K := K)
      { m | ∃ l : List (V₁ ⊕ V₂ →₀ ℕ), l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = m } d A).mp
      (by rw [← monomialIdeal_pow, ← hpd, hpA])
    rw [← monomialIdeal_pow] at hcolon
    set d₁ := d.comapDomain Sum.inl Sum.inl_injective.injOn
    set d₂ := d.comapDomain Sum.inr Sum.inr_injective.injOn
    have hd_not : ¬ t ≤ ord₁ d₁ + ord₂ d₂ := by
      rw [← hsum_iff]; simpa [add_zero] using hcolon.2 0 (fun _ _ => rfl)
    -- A is nonempty since I ≠ ⊥
    have hAne : A.Nonempty := by
      by_contra hAe
      rw [Finset.not_nonempty_iff_eq_empty] at hAe
      obtain ⟨s₁, hs₁⟩ := hS₁ne
      have hm_in : MvPolynomial.monomial (t • Finsupp.mapDomain Sum.inl s₁) (1 : K) ∈ (monomialIdeal K S) ^ t := by
        rw [monomial_mem_monomialIdeal_pow_iff]
        refine ⟨List.replicate t (Finsupp.mapDomain Sum.inl s₁), List.length_replicate, ?_, ?_⟩
        · intro x hx; rw [List.eq_of_mem_replicate hx]; exact Or.inl ⟨s₁, hs₁, rfl⟩
        · rw [List.sum_replicate]
      have hm_p : MvPolynomial.monomial (t • Finsupp.mapDomain Sum.inl s₁) (1 : K) ∈ p := by
        rw [hpd, Submodule.mem_colon_singleton, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ hm_in
      rw [hpA, hAe, varPrime, Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hm_p
      have hcoeff := congrArg (fun q : MvPolynomial (V₁ ⊕ V₂) K => q.coeff (t • Finsupp.mapDomain Sum.inl s₁)) hm_p
      simp at hcoeff
    obtain ⟨x₀, hx₀A⟩ := hAne
    have hx₀_mem : t ≤ ord₁ ((d + Finsupp.single x₀ 1).comapDomain Sum.inl Sum.inl_injective.injOn) +
        ord₂ ((d + Finsupp.single x₀ 1).comapDomain Sum.inr Sum.inr_injective.injOn) :=
      (hsum_iff _ _).mp (hcolon.1 x₀ hx₀A)
    have hsum_eq : ord₁ d₁ + ord₂ d₂ = t - 1 := by
      cases x₀ with
      | inl v₀ =>
        have h1 : (d + Finsupp.single (Sum.inl v₀) 1).comapDomain Sum.inl Sum.inl_injective.injOn =
            d₁ + Finsupp.single v₀ 1 := by
          ext v; simp [d₁, Finsupp.add_apply, Finsupp.single_apply]
        have h2 : (d + Finsupp.single (Sum.inl v₀) 1).comapDomain Sum.inr Sum.inr_injective.injOn = d₂ := by
          ext w; simp [d₂, Finsupp.add_apply, Finsupp.single_apply]
        rw [h1, h2] at hx₀_mem
        have := hord₁_step d₁ v₀
        omega
      | inr w₀ =>
        have h1 : (d + Finsupp.single (Sum.inr w₀) 1).comapDomain Sum.inl Sum.inl_injective.injOn = d₁ := by
          ext v; simp [d₁, Finsupp.add_apply, Finsupp.single_apply]
        have h2 : (d + Finsupp.single (Sum.inr w₀) 1).comapDomain Sum.inr Sum.inr_injective.injOn =
            d₂ + Finsupp.single w₀ 1 := by
          ext w; simp [d₂, Finsupp.add_apply, Finsupp.single_apply]
        rw [h1, h2] at hx₀_mem
        have := hord₂_step d₂ w₀
        omega
    let A₁ : Finset V₁ := Finset.univ.filter (fun v => Sum.inl v ∈ A)
    let A₂ : Finset V₂ := Finset.univ.filter (fun w => Sum.inr w ∈ A)
    have hAeq : A = A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext u; cases u with
      | inl v => simp [A₁, A₂]
      | inr w => simp [A₁, A₂]
    refine ⟨varPrime K A₁, varPrime K A₂, ord₁ d₁ + 1, ord₂ d₂ + 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [mem_associatedPrimes_quotient_iff]
      refine ⟨varPrime_isPrime K A₁, MvPolynomial.monomial d₁ 1, ?_⟩
      symm
      rw [monomialIdeal_pow, colon_monomial_eq_varPrime_iff]
      simp only [← monomialIdeal_pow, hord₁_iff]
      constructor
      · intro v hv
        have hvA : Sum.inl v ∈ A := (Finset.mem_filter.mp hv).2
        have hmem := (hsum_iff _ _).mp (hcolon.1 (Sum.inl v) hvA)
        have h1 : (d + Finsupp.single (Sum.inl v) 1).comapDomain Sum.inl Sum.inl_injective.injOn =
            d₁ + Finsupp.single v 1 := by ext u; simp [d₁, Finsupp.add_apply, Finsupp.single_apply]
        have h2 : (d + Finsupp.single (Sum.inl v) 1).comapDomain Sum.inr Sum.inr_injective.injOn = d₂ := by
          ext w; simp [d₂, Finsupp.add_apply, Finsupp.single_apply]
        rw [h1, h2] at hmem; omega
      · intro e₁ he₁ hle
        have heA : ∀ u ∈ A, Finsupp.mapDomain Sum.inl e₁ u = 0 := by
          intro u hu
          cases u with
          | inl v =>
            rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
            exact he₁ v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu⟩)
          | inr w =>
            rw [Finsupp.mapDomain_notin_range]; rintro ⟨v, hv⟩; cases hv
        have hnot := hcolon.2 (Finsupp.mapDomain Sum.inl e₁) heA
        rw [hsum_iff] at hnot
        have h1 : (d + Finsupp.mapDomain Sum.inl e₁).comapDomain Sum.inl Sum.inl_injective.injOn = d₁ + e₁ := by
          ext u; simp [d₁, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        have h2 : (d + Finsupp.mapDomain Sum.inl e₁).comapDomain Sum.inr Sum.inr_injective.injOn = d₂ := by
          ext w; rw [Finsupp.comapDomain_apply, Finsupp.add_apply]
          have h0 : Finsupp.mapDomain Sum.inl e₁ (Sum.inr w) = 0 := by
            rw [Finsupp.mapDomain_notin_range]; rintro ⟨v, hv⟩; cases hv
          rw [h0, add_zero]; rfl
        rw [h1, h2] at hnot; omega
    · rw [mem_associatedPrimes_quotient_iff]
      refine ⟨varPrime_isPrime K A₂, MvPolynomial.monomial d₂ 1, ?_⟩
      symm
      rw [monomialIdeal_pow, colon_monomial_eq_varPrime_iff]
      simp only [← monomialIdeal_pow, hord₂_iff]
      constructor
      · intro w hw
        have hwA : Sum.inr w ∈ A := (Finset.mem_filter.mp hw).2
        have hmem := (hsum_iff _ _).mp (hcolon.1 (Sum.inr w) hwA)
        have h1 : (d + Finsupp.single (Sum.inr w) 1).comapDomain Sum.inl Sum.inl_injective.injOn = d₁ := by
          ext u; simp [d₁, Finsupp.add_apply, Finsupp.single_apply]
        have h2 : (d + Finsupp.single (Sum.inr w) 1).comapDomain Sum.inr Sum.inr_injective.injOn =
            d₂ + Finsupp.single w 1 := by ext u; simp [d₂, Finsupp.add_apply, Finsupp.single_apply]
        rw [h1, h2] at hmem; omega
      · intro e₂ he₂ hle
        have heA : ∀ u ∈ A, Finsupp.mapDomain Sum.inr e₂ u = 0 := by
          intro u hu
          cases u with
          | inl v =>
            rw [Finsupp.mapDomain_notin_range]; rintro ⟨w, hw⟩; cases hw
          | inr w =>
            rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
            exact he₂ w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hu⟩)
        have hnot := hcolon.2 (Finsupp.mapDomain Sum.inr e₂) heA
        rw [hsum_iff] at hnot
        have h1 : (d + Finsupp.mapDomain Sum.inr e₂).comapDomain Sum.inl Sum.inl_injective.injOn = d₁ := by
          ext v; rw [Finsupp.comapDomain_apply, Finsupp.add_apply]
          have h0 : Finsupp.mapDomain Sum.inr e₂ (Sum.inl v) = 0 := by
            rw [Finsupp.mapDomain_notin_range]; rintro ⟨w, hw⟩; cases hw
          rw [h0, add_zero]; rfl
        have h2 : (d + Finsupp.mapDomain Sum.inr e₂).comapDomain Sum.inr Sum.inr_injective.injOn = d₂ + e₂ := by
          ext u; simp [d₂, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        rw [h1, h2] at hnot; omega
    · rw [map_rename_varPrime_sup, ← hAeq, hpA]
  · -- Backward direction
    rintro ⟨p₁, p₂, t₁, t₂, ht₁, ht₂, ht12, hp₁, hp₂, rfl⟩
    have hp₁' : p₁ ∈ associatedPrimes (MvPolynomial V₁ K)
        (MvPolynomial V₁ K ⧸ monomialIdeal K
          { m | ∃ l : List (V₁ →₀ ℕ), l.length = t₁ ∧ (∀ a ∈ l, a ∈ S₁) ∧ l.sum = m }) := by
      rwa [← monomialIdeal_pow]
    have hp₂' : p₂ ∈ associatedPrimes (MvPolynomial V₂ K)
        (MvPolynomial V₂ K ⧸ monomialIdeal K
          { m | ∃ l : List (V₂ →₀ ℕ), l.length = t₂ ∧ (∀ a ∈ l, a ∈ S₂) ∧ l.sum = m }) := by
      rwa [← monomialIdeal_pow]
    obtain ⟨⟨A₁, hp₁A⟩, ⟨d₁, hpd₁⟩⟩ := associatedPrime_monomialIdeal_spec _ hp₁'
    obtain ⟨⟨A₂, hp₂A⟩, ⟨d₂, hpd₂⟩⟩ := associatedPrime_monomialIdeal_spec _ hp₂'
    rw [← monomialIdeal_pow] at hpd₁ hpd₂
    have hcol₁ := (colon_monomial_eq_varPrime_iff (K := K)
      { m | ∃ l : List (V₁ →₀ ℕ), l.length = t₁ ∧ (∀ a ∈ l, a ∈ S₁) ∧ l.sum = m } d₁ A₁).mp
      (by rw [← monomialIdeal_pow, ← hpd₁, hp₁A])
    have hcol₂ := (colon_monomial_eq_varPrime_iff (K := K)
      { m | ∃ l : List (V₂ →₀ ℕ), l.length = t₂ ∧ (∀ a ∈ l, a ∈ S₂) ∧ l.sum = m } d₂ A₂).mp
      (by rw [← monomialIdeal_pow, ← hpd₂, hp₂A])
    rw [← monomialIdeal_pow] at hcol₁ hcol₂
    -- Show ord₁ d₁ = t₁ - 1 and ord₂ d₂ = t₂ - 1
    have hA₁ne : A₁.Nonempty := by
      by_contra hAe; rw [Finset.not_nonempty_iff_eq_empty] at hAe
      obtain ⟨s₁, hs₁⟩ := hS₁ne
      have hm_in : MvPolynomial.monomial (t₁ • s₁) (1 : K) ∈ (monomialIdeal K S₁) ^ t₁ := by
        rw [monomial_mem_monomialIdeal_pow_iff]
        exact ⟨List.replicate t₁ s₁, List.length_replicate, fun a ha => by rwa [List.eq_of_mem_replicate ha], by rw [List.sum_replicate]⟩
      have hm_p : MvPolynomial.monomial (t₁ • s₁) (1 : K) ∈ p₁ := by
        rw [hpd₁, Submodule.mem_colon_singleton, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hm_in
      rw [hp₁A, hAe, varPrime, Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hm_p
      have hcoeff := congrArg (fun q : MvPolynomial V₁ K => q.coeff (t₁ • s₁)) hm_p; simp at hcoeff
    have hA₂ne : A₂.Nonempty := by
      by_contra hAe; rw [Finset.not_nonempty_iff_eq_empty] at hAe
      obtain ⟨s₂, hs₂⟩ := hS₂ne
      have hm_in : MvPolynomial.monomial (t₂ • s₂) (1 : K) ∈ (monomialIdeal K S₂) ^ t₂ := by
        rw [monomial_mem_monomialIdeal_pow_iff]
        exact ⟨List.replicate t₂ s₂, List.length_replicate, fun a ha => by rwa [List.eq_of_mem_replicate ha], by rw [List.sum_replicate]⟩
      have hm_p : MvPolynomial.monomial (t₂ • s₂) (1 : K) ∈ p₂ := by
        rw [hpd₂, Submodule.mem_colon_singleton, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hm_in
      rw [hp₂A, hAe, varPrime, Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hm_p
      have hcoeff := congrArg (fun q : MvPolynomial V₂ K => q.coeff (t₂ • s₂)) hm_p; simp at hcoeff
    obtain ⟨v₁, hv₁⟩ := hA₁ne
    obtain ⟨v₂, hv₂⟩ := hA₂ne
    have hord₁_eq : ord₁ d₁ = t₁ - 1 := by
      have hnot : ¬ t₁ ≤ ord₁ d₁ := by rw [← hord₁_iff]; simpa [add_zero] using hcol₁.2 0 (fun _ _ => rfl)
      have hmem : t₁ - 1 ≤ ord₁ d₁ := by
        rw [← hord₁_iff]
        exact monomial_mem_pow_sub_one_of_add_single S₁ ht₁ (hcol₁.1 v₁ hv₁)
          (by simpa [add_zero] using hcol₁.2 0 (fun _ _ => rfl))
      omega
    have hord₂_eq : ord₂ d₂ = t₂ - 1 := by
      have hnot : ¬ t₂ ≤ ord₂ d₂ := by rw [← hord₂_iff]; simpa [add_zero] using hcol₂.2 0 (fun _ _ => rfl)
      have hmem : t₂ - 1 ≤ ord₂ d₂ := by
        rw [← hord₂_iff]
        exact monomial_mem_pow_sub_one_of_add_single S₂ ht₂ (hcol₂.1 v₂ hv₂)
          (by simpa [add_zero] using hcol₂.2 0 (fun _ _ => rfl))
      omega
    rw [hp₁A, hp₂A, map_rename_varPrime_sup, mem_associatedPrimes_quotient_iff]
    set A := A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩
    set d : V₁ ⊕ V₂ →₀ ℕ := Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂
    have hd_l : d.comapDomain Sum.inl Sum.inl_injective.injOn = d₁ := by
      ext v; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      have h0 : Finsupp.mapDomain Sum.inr d₂ (Sum.inl v) = 0 := by
        rw [Finsupp.mapDomain_notin_range]; rintro ⟨w, hw⟩; cases hw
      rw [h0, add_zero]
    have hd_r : d.comapDomain Sum.inr Sum.inr_injective.injOn = d₂ := by
      ext w; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      have h0 : Finsupp.mapDomain Sum.inl d₁ (Sum.inr w) = 0 := by
        rw [Finsupp.mapDomain_notin_range]; rintro ⟨v, hv⟩; cases hv
      rw [h0, zero_add]
    have hdl : ∀ q : V₁, d (Sum.inl q) = d₁ q := fun q => congrArg (fun m : V₁ →₀ ℕ => m q) hd_l
    have hdr : ∀ q : V₂, d (Sum.inr q) = d₂ q := fun q => congrArg (fun m : V₂ →₀ ℕ => m q) hd_r
    refine ⟨varPrime_isPrime K A, MvPolynomial.monomial d 1, ?_⟩
    symm
    rw [monomialIdeal_pow, colon_monomial_eq_varPrime_iff]
    simp only [← monomialIdeal_pow, hsum_iff]
    constructor
    · intro u hu
      simp only [A, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
      rcases hu with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
      · have h1 : (d + Finsupp.single (Sum.inl v) 1).comapDomain Sum.inl Sum.inl_injective.injOn =
            d₁ + Finsupp.single v 1 := by
          ext q; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, hdl]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : (d + Finsupp.single (Sum.inl v) 1).comapDomain Sum.inr Sum.inr_injective.injOn = d₂ := by
          ext q; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, hdr]
          simp [Finsupp.single_apply]
        rw [h1, h2]
        have hv1 : t₁ ≤ ord₁ (d₁ + Finsupp.single v 1) := (hord₁_iff _ _).mp (hcol₁.1 v hv)
        omega
      · have h1 : (d + Finsupp.single (Sum.inr w) 1).comapDomain Sum.inl Sum.inl_injective.injOn = d₁ := by
          ext q; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, hdl]
          simp [Finsupp.single_apply]
        have h2 : (d + Finsupp.single (Sum.inr w) 1).comapDomain Sum.inr Sum.inr_injective.injOn =
            d₂ + Finsupp.single w 1 := by
          ext q; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, hdr]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1, h2]
        have hw2 : t₂ ≤ ord₂ (d₂ + Finsupp.single w 1) := (hord₂_iff _ _).mp (hcol₂.1 w hw)
        omega
    · intro e he hle
      set e₁ := e.comapDomain Sum.inl Sum.inl_injective.injOn
      set e₂ := e.comapDomain Sum.inr Sum.inr_injective.injOn
      have h1 : (d + e).comapDomain Sum.inl Sum.inl_injective.injOn = d₁ + e₁ := by
        ext v; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, hdl]; rfl
      have h2 : (d + e).comapDomain Sum.inr Sum.inr_injective.injOn = d₂ + e₂ := by
        ext w; rw [Finsupp.comapDomain_apply, Finsupp.add_apply, hdr]; rfl
      rw [h1, h2] at hle
      have he₁0 : ∀ v ∈ A₁, e₁ v = 0 := fun v hv =>
        he (Sum.inl v) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
      have he₂0 : ∀ w ∈ A₂, e₂ w = 0 := fun w hw =>
        he (Sum.inr w) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨w, hw, rfl⟩))
      have hnot₁ : ¬ t₁ ≤ ord₁ (d₁ + e₁) := by rw [← hord₁_iff]; exact hcol₁.2 e₁ he₁0
      have hnot₂ : ¬ t₂ ≤ ord₂ (d₂ + e₂) := by rw [← hord₂_iff]; exact hcol₂.2 e₂ he₂0
      omega

/-- The 12-vertex 4-critical Kaiser–Stehlík–Škrekovski graph H_4 on Fin 4 × Fin 3:
    four disjoint triangles P_4 □ K_3 plus three twisted edges (0, j) -- (3, -j). -/
def h4Graph : SimpleGraph (Fin 4 × Fin 3) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨
    (v.1.val + 1 = u.1.val ∧ u.2 = v.2) ∨
    (u.1 = 0 ∧ v.1 = 3 ∧ v.2 = -u.2) ∨
    (u.1 = 3 ∧ v.1 = 0 ∧ u.2 = -v.2)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm⟩))
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact h2 rfl
    · omega
    · omega
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2⟩

instance : DecidableRel h4Graph.Adj := fun u v => by
  unfold h4Graph; dsimp; infer_instance

def h4T (v : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  if h : v.1.val < 3 then (⟨v.1.val + 1, by omega⟩, v.2) else (0, -v.2)

def h4R (v : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  (⟨3 - v.1.val, by omega⟩, v.2)

def h4Apply (a : Fin 8) (b : Bool) (v : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  h4T^[a.val] (if b then h4R v else v)

lemma h4T_adj (u v : Fin 4 × Fin 3) : h4Graph.Adj (h4T u) (h4T v) ↔ h4Graph.Adj u v := by
  decide +revert

lemma h4R_adj (u v : Fin 4 × Fin 3) : h4Graph.Adj (h4R u) (h4R v) ↔ h4Graph.Adj u v := by
  decide +revert

lemma h4T_inj : Function.Injective h4T := by
  intro u v h
  revert u v h
  decide

lemma h4R_inj : Function.Injective h4R := by
  intro u v h
  revert u v h
  decide

lemma h4T_layer (u v : Fin 4 × Fin 3) : u.1 = v.1 → (h4T u).1 = (h4T v).1 := by
  revert u v; decide

lemma h4R_layer (u v : Fin 4 × Fin 3) : u.1 = v.1 → (h4R u).1 = (h4R v).1 := by
  revert u v; decide

lemma h4T_iter_adj (k : ℕ) (u v : Fin 4 × Fin 3) :
    h4Graph.Adj (h4T^[k] u) (h4T^[k] v) ↔ h4Graph.Adj u v := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h4T_adj, ih]

lemma h4T_iter_inj (k : ℕ) : Function.Injective (h4T^[k]) := by
  induction k with
  | zero => exact Function.injective_id
  | succ n ih =>
    intro u v h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (h4T_inj h)

lemma h4T_iter_layer (k : ℕ) (u v : Fin 4 × Fin 3) (h : u.1 = v.1) :
    (h4T^[k] u).1 = (h4T^[k] v).1 := by
  induction k with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h4T_layer _ _ ih

lemma h4Apply_adj (a : Fin 8) (b : Bool) (u v : Fin 4 × Fin 3) :
    h4Graph.Adj (h4Apply a b u) (h4Apply a b v) ↔ h4Graph.Adj u v := by
  unfold h4Apply
  rw [h4T_iter_adj]
  cases b
  · rfl
  · exact h4R_adj u v

lemma h4Apply_inj (a : Fin 8) (b : Bool) : Function.Injective (h4Apply a b) := by
  intro u v h
  unfold h4Apply at h
  have h1 := h4T_iter_inj a.val h
  cases b
  · exact h1
  · exact h4R_inj h1

lemma h4Apply_layer (a : Fin 8) (b : Bool) (u v : Fin 4 × Fin 3) (h : u.1 = v.1) :
    (h4Apply a b u).1 = (h4Apply a b v).1 := by
  unfold h4Apply
  apply h4T_iter_layer
  cases b
  · exact h
  · exact h4R_layer u v h

def h4PermSign (a b c : Fin 3) : Bool :=
  (a == 0 && b == 1 && c == 2) || (a == 1 && b == 2 && c == 0) || (a == 2 && b == 0 && c == 1)

lemma h4_derangement_sign : ∀ a b c d e f : Fin 3,
    (a ≠ b ∧ b ≠ c ∧ a ≠ c) → (d ≠ e ∧ e ≠ f ∧ d ≠ f) →
    (a ≠ d ∧ b ≠ e ∧ c ≠ f) → h4PermSign a b c = h4PermSign d e f := by
  decide

lemma h4_twist_contra : ∀ a b c d e f : Fin 3,
    (a ≠ b ∧ b ≠ c ∧ a ≠ c) → (d ≠ e ∧ e ≠ f ∧ d ≠ f) →
    h4PermSign a b c = h4PermSign d e f → ¬ (a ≠ d ∧ b ≠ f ∧ c ≠ e) := by
  decide

lemma h4Graph_not_three_colorable :
    ¬ ∃ col : Fin 4 × Fin 3 → Fin 3, ∀ u v, h4Graph.Adj u v → col u ≠ col v := by
  rintro ⟨col, hcol⟩
  have htri : ∀ i : Fin 4,
      col (i, 0) ≠ col (i, 1) ∧ col (i, 1) ≠ col (i, 2) ∧ col (i, 0) ≠ col (i, 2) := by
    intro i
    refine ⟨hcol _ _ (Or.inl ⟨rfl, (by decide : (0 : Fin 3) ≠ 1)⟩),
      hcol _ _ (Or.inl ⟨rfl, (by decide : (1 : Fin 3) ≠ 2)⟩),
      hcol _ _ (Or.inl ⟨rfl, (by decide : (0 : Fin 3) ≠ 2)⟩)⟩
  have hstep : ∀ i : Fin 3,
      h4PermSign (col (⟨i.val, by omega⟩, 0)) (col (⟨i.val, by omega⟩, 1)) (col (⟨i.val, by omega⟩, 2)) =
      h4PermSign (col (⟨i.val + 1, by omega⟩, 0)) (col (⟨i.val + 1, by omega⟩, 1)) (col (⟨i.val + 1, by omega⟩, 2)) := by
    intro i
    apply h4_derangement_sign _ _ _ _ _ _ (htri ⟨i.val, by omega⟩) (htri ⟨i.val + 1, by omega⟩)
    refine ⟨hcol _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), hcol _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hcol _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hs01 := hstep 0
  have hs12 := hstep 1
  have hs23 := hstep 2
  have hs03 : h4PermSign (col (0, 0)) (col (0, 1)) (col (0, 2)) =
      h4PermSign (col (3, 0)) (col (3, 1)) (col (3, 2)) :=
    hs01.trans (hs12.trans hs23)
  apply h4_twist_contra _ _ _ _ _ _ (htri 0) (htri 3) hs03
  refine ⟨hcol _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (by decide : (0 : Fin 3) = -0)⟩)))),
    hcol _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (by decide : (2 : Fin 3) = -1)⟩)))),
    hcol _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (by decide : (1 : Fin 3) = -2)⟩))))⟩

/-- Explicit 3-coloring of `H_4 \ {(0, 0)}`. -/
def h4Col0 : Fin 4 × Fin 3 → Fin 3
  | (0, 0) => 0 | (0, 1) => 0 | (0, 2) => 1
  | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => 2
  | (2, 0) => 1 | (2, 1) => 2 | (2, 2) => 0
  | (3, 0) => 2 | (3, 1) => 0 | (3, 2) => 1

/-- Explicit 3-coloring of `H_4 \ {(0, 1)}`. -/
def h4Col1 : Fin 4 × Fin 3 → Fin 3
  | (0, 0) => 0 | (0, 1) => 0 | (0, 2) => 1
  | (1, 0) => 1 | (1, 1) => 0 | (1, 2) => 2
  | (2, 0) => 0 | (2, 1) => 2 | (2, 2) => 1
  | (3, 0) => 1 | (3, 1) => 0 | (3, 2) => 2

lemma h4Col0_valid : ∀ u v : Fin 4 × Fin 3,
    u ≠ (0, 0) → v ≠ (0, 0) → h4Graph.Adj u v → h4Col0 u ≠ h4Col0 v := by decide

lemma h4Col1_valid : ∀ u v : Fin 4 × Fin 3,
    u ≠ (0, 1) → v ≠ (0, 1) → h4Graph.Adj u v → h4Col1 u ≠ h4Col1 v := by decide

lemma h4_vert_orbit : ∀ v : Fin 4 × Fin 3,
    ∃ a : Fin 8, h4T^[a.val] (0, 0) = v ∨ h4T^[a.val] (0, 1) = v := by decide

/-- The 9 orbit representatives of the 73 4-colorable 4-tuples in (Fin 3)^4. -/
def h4Rep : Fin 9 → Fin 4 → Fin 3
  | 0 => ![0, 0, 0, 0]
  | 1 => ![0, 0, 0, 1]
  | 2 => ![0, 0, 1, 1]
  | 3 => ![0, 0, 1, 2]
  | 4 => ![0, 1, 0, 1]
  | 5 => ![0, 1, 1, 1]
  | 6 => ![0, 1, 1, 2]
  | 7 => ![0, 1, 2, 1]
  | 8 => ![1, 1, 2, 1]

/-- Explicit 4 independent sets covering each vertex `v` twice iff `v.2 = h4Rep r v.1`, else once. -/
def h4RepSets : Fin 9 → Fin 4 → Finset (Fin 4 × Fin 3)
  | 0, 0 => {(0, 0), (1, 1), (2, 0), (3, 1)}
  | 0, 1 => {(0, 0), (1, 2), (2, 0), (3, 2)}
  | 0, 2 => {(0, 1), (1, 0), (2, 1), (3, 0)}
  | 0, 3 => {(0, 2), (1, 0), (2, 2), (3, 0)}
  | 1, 0 => {(0, 0), (1, 1), (2, 0), (3, 1)}
  | 1, 1 => {(0, 0), (1, 2), (2, 0), (3, 1)}
  | 1, 2 => {(0, 1), (1, 0), (2, 2), (3, 0)}
  | 1, 3 => {(0, 2), (1, 0), (2, 1), (3, 2)}
  | 2, 0 => {(0, 0), (1, 2), (2, 1), (3, 2)}
  | 2, 1 => {(0, 0), (1, 1), (2, 0), (3, 1)}
  | 2, 2 => {(0, 2), (1, 0), (2, 1), (3, 0)}
  | 2, 3 => {(0, 1), (1, 0), (2, 2), (3, 1)}
  | 3, 0 => {(0, 0), (1, 2), (2, 1), (3, 2)}
  | 3, 1 => {(0, 0), (1, 1), (2, 0), (3, 2)}
  | 3, 2 => {(0, 2), (1, 0), (2, 1), (3, 0)}
  | 3, 3 => {(0, 1), (1, 0), (2, 2), (3, 1)}
  | 4, 0 => {(0, 0), (1, 1), (2, 0), (3, 2)}
  | 4, 1 => {(0, 0), (1, 1), (2, 2), (3, 1)}
  | 4, 2 => {(0, 1), (1, 2), (2, 0), (3, 1)}
  | 4, 3 => {(0, 2), (1, 0), (2, 1), (3, 0)}
  | 5, 0 => {(0, 0), (1, 1), (2, 0), (3, 1)}
  | 5, 1 => {(0, 0), (1, 1), (2, 2), (3, 1)}
  | 5, 2 => {(0, 1), (1, 2), (2, 1), (3, 0)}
  | 5, 3 => {(0, 2), (1, 0), (2, 1), (3, 2)}
  | 6, 0 => {(0, 0), (1, 1), (2, 0), (3, 2)}
  | 6, 1 => {(0, 0), (1, 1), (2, 2), (3, 1)}
  | 6, 2 => {(0, 2), (1, 0), (2, 1), (3, 2)}
  | 6, 3 => {(0, 1), (1, 2), (2, 1), (3, 0)}
  | 7, 0 => {(0, 0), (1, 1), (2, 0), (3, 1)}
  | 7, 1 => {(0, 0), (1, 2), (2, 1), (3, 2)}
  | 7, 2 => {(0, 2), (1, 1), (2, 2), (3, 0)}
  | 7, 3 => {(0, 1), (1, 0), (2, 2), (3, 1)}
  | 8, 0 => {(0, 1), (1, 0), (2, 2), (3, 1)}
  | 8, 1 => {(0, 1), (1, 2), (2, 1), (3, 0)}
  | 8, 2 => {(0, 0), (1, 1), (2, 2), (3, 1)}
  | 8, 3 => {(0, 2), (1, 1), (2, 0), (3, 2)}

lemma h4RepSets_indep : ∀ (r : Fin 9) (k : Fin 4),
    ∀ u ∈ h4RepSets r k, ∀ v ∈ h4RepSets r k, ¬ h4Graph.Adj u v := by decide

lemma h4RepSets_count : ∀ (r : Fin 9) (v : Fin 4 × Fin 3),
    (Finset.univ.filter (fun k : Fin 4 => v ∈ h4RepSets r k)).card =
      if v.2 = h4Rep r v.1 then 2 else 1 := by decide

lemma h4_tuple_dichotomy : ∀ t0 t1 t2 t3 : Fin 3,
    let t : Fin 4 → Fin 3 := ![t0, t1, t2, t3]
    (∃ a : Fin 8, ∀ i : Fin 4, (h4T^[a.val] (i, 1)).2 = t (h4T^[a.val] (i, 1)).1) ∨
    (∃ (a : Fin 8) (b : Bool) (r : Fin 9),
      ∀ i : Fin 4, (h4Apply a b (i, h4Rep r i)).2 = t (h4Apply a b (i, h4Rep r i)).1) := by
  decide

lemma h4_bad_orbit_nonzero : ∀ (a : Fin 8) (i : Fin 4), (h4T^[a.val] (i, 1)).2 ≠ 0 := by decide

lemma monomial_mem_graphCover_pow_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (d : V →₀ ℕ) :
    MvPolynomial.monomial d (1 : ℚ) ∈
      (monomialIdeal ℚ (finsetExp '' { S : Finset V | (Clutter.ofGraph G).IsVertexCover S })) ^ t ↔
    ∃ F : Fin t → Finset V,
      (∀ k : Fin t, (Clutter.ofGraph G).IsIndepSet (F k)) ∧
      (∀ v : V, t ≤ d v + (Finset.univ.filter (fun k : Fin t => v ∈ F k)).card) := by
  classical
  have hsum_fin : ∀ (m : ℕ) (L : List (V →₀ ℕ)) (hL : L.length = m) (v : V),
      L.sum v = ∑ k : Fin m, L.get (k.cast hL.symm) v := by
    intro m
    induction m with
    | zero =>
      intro L hL v; cases L with
      | nil => simp
      | cons _ _ => simp at hL
    | succ m ih =>
      intro L hL v; cases L with
      | nil => simp at hL
      | cons a as =>
        rw [List.sum_cons, Finsupp.add_apply, Fin.sum_univ_succ]
        congr 1
        exact ih as (Nat.succ.inj hL) v
  rw [monomial_mem_monomialIdeal_pow_iff]
  constructor
  · rintro ⟨l, hlen, hlS, hle⟩
    have hex : ∀ k : Fin t, ∃ S : Finset V, (Clutter.ofGraph G).IsVertexCover S ∧
        finsetExp S = l.get (k.cast hlen.symm) := by
      intro k
      obtain ⟨S, hSvc, hSe⟩ := hlS (l.get (k.cast hlen.symm)) (List.get_mem _ _)
      exact ⟨S, hSvc, hSe⟩
    let C : Fin t → Finset V := fun k => (hex k).choose
    let F : Fin t → Finset V := fun k => Finset.univ \ C k
    refine ⟨F, fun k => (Clutter.ofGraph G).isVertexCover_iff_compl_isIndepSet (C k) |>.mp (hex k).choose_spec.1, ?_⟩
    intro v
    have hsum_eq : l.sum v = (Finset.univ.filter (fun k : Fin t => v ∈ C k)).card := by
      rw [hsum_fin t l hlen v]
      have hterm : ∀ k : Fin t, l.get (k.cast hlen.symm) v = if v ∈ C k then 1 else 0 := by
        intro k
        rw [← (hex k).choose_spec.2, finsetExp_apply]
      simp_rw [hterm]
      rw [Finset.sum_boole, Nat.cast_id]
    have hpart : (Finset.univ.filter (fun k : Fin t => v ∈ C k)).card +
        (Finset.univ.filter (fun k : Fin t => v ∈ F k)).card = t := by
      have hunion : (Finset.univ.filter (fun k : Fin t => v ∈ C k)) ∪
          (Finset.univ.filter (fun k : Fin t => v ∈ F k)) = Finset.univ := by
        ext k; simp [F]; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin t => v ∈ C k))
          (Finset.univ.filter (fun k : Fin t => v ∈ F k)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp [F] at hk1 hk2; exact hk2 hk1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hvle := hle v
    omega
  · rintro ⟨F, hFind, hFcov⟩
    let C : Fin t → Finset V := fun k => Finset.univ \ F k
    let l : List (V →₀ ℕ) := List.ofFn (fun k : Fin t => finsetExp (C k))
    refine ⟨l, List.length_ofFn, ?_, ?_⟩
    · intro a ha
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨C k, (Clutter.ofGraph G).isIndepSet_iff_compl_isVertexCover (F k) |>.mp (hFind k), rfl⟩
    · intro v
      have hsum_eq : l.sum v = (Finset.univ.filter (fun k : Fin t => v ∈ C k)).card := by
        rw [hsum_fin t l List.length_ofFn v]
        have hterm : ∀ k : Fin t, l.get (k.cast List.length_ofFn.symm) v = if v ∈ C k then 1 else 0 := by
          intro k
          simp [l, finsetExp_apply]
        simp_rw [hterm]
        rw [Finset.sum_boole, Nat.cast_id]
      have hpart : (Finset.univ.filter (fun k : Fin t => v ∈ C k)).card +
          (Finset.univ.filter (fun k : Fin t => v ∈ F k)).card = t := by
        have hunion : (Finset.univ.filter (fun k : Fin t => v ∈ C k)) ∪
            (Finset.univ.filter (fun k : Fin t => v ∈ F k)) = Finset.univ := by
          ext k; simp [C]; tauto
        have hdisj : Disjoint (Finset.univ.filter (fun k : Fin t => v ∈ C k))
            (Finset.univ.filter (fun k : Fin t => v ∈ F k)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp [C] at hk1 hk2; exact hk1 hk2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hcov := hFcov v
      omega

theorem refute_claim_10 : ¬ claim_10 := by
  classical
  intro hclaim
  set V₁ := Fin 1
  set V₂ := Fin 4 × Fin 3
  set S₂ : Set (V₂ →₀ ℕ) := finsetExp '' { S : Finset V₂ | (Clutter.ofGraph h4Graph).IsVertexCover S }
  set I₁ : Ideal (MvPolynomial V₁ ℚ) := ⊥
  set I₂ : Ideal (MvPolynomial V₂ ℚ) := monomialIdeal ℚ S₂
  have hI₁_sf : IsSquareFreeMonomialIdeal I₁ :=
    ⟨∅, fun _ ha => False.elim ha, by simp [I₁, monomialIdeal]⟩
  have hI₂_sf : IsSquareFreeMonomialIdeal I₂ := by
    refine ⟨S₂, ?_, rfl⟩
    rintro _ ⟨S, _, rfl⟩ v
    rw [finsetExp_apply]
    split_ifs <;> omega
  -- Part 1: maxHomogIdeal ℚ ∈ Ass(S₂ / I₂^3) via witness d₀ = fun _ => 2
  have hm_in_3 : maxHomogIdeal ℚ ∈ associatedPrimes (MvPolynomial V₂ ℚ) (MvPolynomial V₂ ℚ ⧸ I₂ ^ 3) := by
    rw [mem_associatedPrimes_quotient_iff]
    let d₀ : V₂ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 2)
    refine ⟨varPrime_isPrime ℚ Finset.univ, MvPolynomial.monomial d₀ 1, ?_⟩
    symm
    rw [show I₂ ^ 3 = monomialIdeal ℚ { b | ∃ l : List (V₂ →₀ ℕ), l.length = 3 ∧ (∀ a ∈ l, a ∈ S₂) ∧ l.sum = b } from
      monomialIdeal_pow S₂ 3, maxHomogIdeal, colon_monomial_eq_varPrime_iff]
    simp only [← monomialIdeal_pow S₂ 3]
    constructor
    · intro v _
      rw [monomial_mem_graphCover_pow_iff]
      obtain ⟨a, ha | ha⟩ := h4_vert_orbit v
      · have hbij : Function.Bijective (h4T^[a.val]) :=
          (Finite.injective_iff_bijective.mp (h4T_iter_inj a.val))
        let g : V₂ ≃ V₂ := Equiv.ofBijective (h4T^[a.val]) hbij
        let F : Fin 3 → Finset V₂ := fun k =>
          Finset.univ.filter (fun u : V₂ => u ≠ v ∧ h4Col0 (g.symm u) = k)
        refine ⟨F, fun k => ?_, fun u => ?_⟩
        · rw [Clutter.ofGraph_isIndepSet_iff]
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have hgx : g.symm x ≠ (0, 0) := fun h => hx'.1 ((g.symm_apply_eq.mp h).trans ha)
          have hgy : g.symm y ≠ (0, 0) := fun h => hy'.1 ((g.symm_apply_eq.mp h).trans ha)
          have hadj : h4Graph.Adj (g.symm x) (g.symm y) := by
            rw [← h4T_iter_adj a.val]
            change h4Graph.Adj (g (g.symm x)) (g (g.symm y))
            rwa [g.apply_symm_apply, g.apply_symm_apply]
          exact h4Col0_valid _ _ hgx hgy hadj (hx'.2.trans hy'.2.symm)
        · by_cases huv : u = v
          · subst huv
            have hd : (d₀ + Finsupp.single u (1 : ℕ)) u = 3 := by simp [d₀]
            omega
          · have hd : (d₀ + Finsupp.single v (1 : ℕ)) u = 2 := by simp [d₀, Finsupp.single_apply, Ne.symm huv]
            have hmem : h4Col0 (g.symm u) ∈ Finset.univ.filter (fun k : Fin 3 => u ∈ F k) := by
              simp [F, huv]
            have hpos : 1 ≤ (Finset.univ.filter (fun k : Fin 3 => u ∈ F k)).card :=
              Finset.card_pos.mpr ⟨_, hmem⟩
            omega
      · have hbij : Function.Bijective (h4T^[a.val]) :=
          (Finite.injective_iff_bijective.mp (h4T_iter_inj a.val))
        let g : V₂ ≃ V₂ := Equiv.ofBijective (h4T^[a.val]) hbij
        let F : Fin 3 → Finset V₂ := fun k =>
          Finset.univ.filter (fun u : V₂ => u ≠ v ∧ h4Col1 (g.symm u) = k)
        refine ⟨F, fun k => ?_, fun u => ?_⟩
        · rw [Clutter.ofGraph_isIndepSet_iff]
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have hgx : g.symm x ≠ (0, 1) := fun h => hx'.1 ((g.symm_apply_eq.mp h).trans ha)
          have hgy : g.symm y ≠ (0, 1) := fun h => hy'.1 ((g.symm_apply_eq.mp h).trans ha)
          have hadj : h4Graph.Adj (g.symm x) (g.symm y) := by
            rw [← h4T_iter_adj a.val]
            change h4Graph.Adj (g (g.symm x)) (g (g.symm y))
            rwa [g.apply_symm_apply, g.apply_symm_apply]
          exact h4Col1_valid _ _ hgx hgy hadj (hx'.2.trans hy'.2.symm)
        · by_cases huv : u = v
          · subst huv
            have hd : (d₀ + Finsupp.single u (1 : ℕ)) u = 3 := by simp [d₀]
            omega
          · have hd : (d₀ + Finsupp.single v (1 : ℕ)) u = 2 := by simp [d₀, Finsupp.single_apply, Ne.symm huv]
            have hmem : h4Col1 (g.symm u) ∈ Finset.univ.filter (fun k : Fin 3 => u ∈ F k) := by
              simp [F, huv]
            have hpos : 1 ≤ (Finset.univ.filter (fun k : Fin 3 => u ∈ F k)).card :=
              Finset.card_pos.mpr ⟨_, hmem⟩
            omega
    · intro e he hmem
      have he0 : e = 0 := by ext v; exact he v (Finset.mem_univ v)
      rw [he0, add_zero, monomial_mem_graphCover_pow_iff] at hmem
      obtain ⟨F, hFind, hFcov⟩ := hmem
      apply h4Graph_not_three_colorable
      have hex : ∀ v : V₂, ∃ k : Fin 3, v ∈ F k := by
        intro v
        have hv := hFcov v
        have hd : d₀ v = 2 := by simp [d₀]
        have hpos : 0 < (Finset.univ.filter (fun k : Fin 3 => v ∈ F k)).card := by omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        exact ⟨k, (Finset.mem_filter.mp hk).2⟩
      refine ⟨fun v => (hex v).choose, fun u v huv hceq => ?_⟩
      have hu : u ∈ F (hex u).choose := (hex u).choose_spec
      have hv : v ∈ F (hex u).choose := by dsimp only at hceq; rw [hceq]; exact (hex v).choose_spec
      exact (Clutter.ofGraph_isIndepSet_iff h4Graph _).mp (hFind _) u hu v hv huv
  -- Part 2: maxHomogIdeal ℚ ∉ Ass(S₂ / I₂^4)
  have hm_not_4 : maxHomogIdeal ℚ ∉ associatedPrimes (MvPolynomial V₂ ℚ) (MvPolynomial V₂ ℚ ⧸ I₂ ^ 4) := by
    intro hm4
    have hm4' : maxHomogIdeal ℚ ∈ associatedPrimes (MvPolynomial V₂ ℚ)
        (MvPolynomial V₂ ℚ ⧸ monomialIdeal ℚ
          { b | ∃ l : List (V₂ →₀ ℕ), l.length = 4 ∧ (∀ a ∈ l, a ∈ S₂) ∧ l.sum = b }) := by
      rwa [← monomialIdeal_pow S₂ 4]
    obtain ⟨_, ⟨d, hd_eq⟩⟩ := associatedPrime_monomialIdeal_spec _ hm4'
    rw [maxHomogIdeal, eq_comm, colon_monomial_eq_varPrime_iff] at hd_eq
    simp only [← monomialIdeal_pow S₂ 4] at hd_eq
    have hd_not : MvPolynomial.monomial d (1 : ℚ) ∉ I₂ ^ 4 := by
      simpa [add_zero] using hd_eq.2 0 (fun _ _ => rfl)
    have hd_step : ∀ v : V₂, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : ℚ) ∈ I₂ ^ 4 :=
      fun v => hd_eq.1 v (Finset.mem_univ v)
    let w : V₂ → ℕ := fun v => 4 - d v
    -- Every d v ≤ 3, so 1 ≤ w v
    have hd_le3 : ∀ v : V₂, d v ≤ 3 := by
      intro v
      by_contra h4
      apply hd_not
      have hstep := (monomial_mem_graphCover_pow_iff h4Graph 4 _).mp (hd_step v)
      obtain ⟨F, hFind, hFcov⟩ := hstep
      rw [monomial_mem_graphCover_pow_iff]
      refine ⟨F, hFind, fun u => ?_⟩
      have hu := hFcov u
      by_cases huv : u = v
      · subst huv; omega
      · simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm huv] at hu
        omega
    -- Each triangle T_i has ∑_{j : Fin 3} w (i, j) ≤ 4
    have htri_le4 : ∀ i : Fin 4, ∑ j : Fin 3, w (i, j) ≤ 4 := by
      intro i
      by_contra h5
      let u : V₂ := (i + 1, 0)
      have hu_ne : ∀ j : Fin 3, (i, j) ≠ u := by
        intro j heq
        have h1 : i = i + 1 := congrArg Prod.fst heq
        fin_cases i <;> simp at h1
      obtain ⟨F, hFind, hFcov⟩ := (monomial_mem_graphCover_pow_iff h4Graph 4 _).mp (hd_step u)
      have hcov_i : ∀ j : Fin 3, w (i, j) ≤ (Finset.univ.filter (fun k : Fin 4 => (i, j) ∈ F k)).card := by
        intro j
        have h := hFcov (i, j)
        have hdu : (d + Finsupp.single u (1 : ℕ)) (i, j) = d (i, j) := by
          simp [Finsupp.add_apply, Finsupp.single_apply, (hu_ne j).symm]
        rw [hdu] at h
        have := hd_le3 (i, j)
        dsimp only [w]; omega
      have hsum_le : ∑ j : Fin 3, w (i, j) ≤
          ∑ k : Fin 4, (Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ F k)).card := by
        calc ∑ j : Fin 3, w (i, j)
            ≤ ∑ j : Fin 3, (Finset.univ.filter (fun k : Fin 4 => (i, j) ∈ F k)).card :=
              Finset.sum_le_sum fun j _ => hcov_i j
          _ = ∑ j : Fin 3, ∑ k : Fin 4, if (i, j) ∈ F k then 1 else 0 := by
              simp [Finset.sum_boole]
          _ = ∑ k : Fin 4, ∑ j : Fin 3, if (i, j) ∈ F k then 1 else 0 := Finset.sum_comm
          _ = ∑ k : Fin 4, (Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ F k)).card := by
              simp [Finset.sum_boole]
      have hcard_le1 : ∀ k : Fin 4, (Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ F k)).card ≤ 1 := by
        intro k
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        by_contra hne
        exact (Clutter.ofGraph_isIndepSet_iff h4Graph _).mp (hFind k)
          (i, j₁) (Finset.mem_filter.mp hj₁).2 (i, j₂) (Finset.mem_filter.mp hj₂).2 (Or.inl ⟨rfl, hne⟩)
      have hsum4 : ∑ k : Fin 4, (Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ F k)).card ≤ 4 := by
        calc _ ≤ ∑ _k : Fin 4, 1 := Finset.sum_le_sum fun k _ => hcard_le1 k
          _ = 4 := by simp
      omega
    -- Extract dominating choice t : Fin 4 → Fin 3
    let tFn : Fin 4 → Fin 3 := fun i =>
      if w (i, 1) = 2 then 1 else if w (i, 2) = 2 then 2 else 0
    have hw_le_t : ∀ v : V₂, w v ≤ if v.2 = tFn v.1 then 2 else 1 := by
      intro ⟨i, j⟩
      have h0 : 1 ≤ w (i, 0) := by have := hd_le3 (i, 0); dsimp [w]; omega
      have h1 : 1 ≤ w (i, 1) := by have := hd_le3 (i, 1); dsimp [w]; omega
      have h2 : 1 ≤ w (i, 2) := by have := hd_le3 (i, 2); dsimp [w]; omega
      have hsum : w (i, 0) + w (i, 1) + w (i, 2) ≤ 4 := by
        have := htri_le4 i; simp [Fin.sum_univ_three] at this; omega
      dsimp only [tFn]
      by_cases hw1 : w (i, 1) = 2 <;> by_cases hw2 : w (i, 2) = 2 <;>
        fin_cases j <;> simp [hw1, hw2] <;> omega
    have hw_eq2_of_ne0 : ∀ i : Fin 4, tFn i ≠ 0 → w (i, tFn i) = 2 := by
      intro i hne
      dsimp only [tFn] at hne ⊢
      split_ifs at hne ⊢ with h1 h2
      · exact h1
      · exact h2
      · exact False.elim (hne rfl)
    have ht_eq : tFn = ![tFn 0, tFn 1, tFn 2, tFn 3] := by
      ext i; fin_cases i <;> rfl
    rcases h4_tuple_dichotomy (tFn 0) (tFn 1) (tFn 2) (tFn 3) with ⟨a, hbad⟩ | ⟨a, b, r, hgood⟩
    · -- Bad orbit: 5-cycle g (0,1), g (1,1), g (2,1), g (3,1), g (3,2) avoids u = g (0,0) and has weight sum ≥ 9
      let g : V₂ → V₂ := h4T^[a.val]
      let u : V₂ := g (0, 0)
      let c5base : Fin 5 → V₂ := ![(0, 1), (1, 1), (2, 1), (3, 1), (3, 2)]
      let c5 : Fin 5 → V₂ := fun p => g (c5base p)
      have hc5_ne_u : ∀ p : Fin 5, c5 p ≠ u := by
        intro p heq
        have h1 : c5base p = (0, 0) := h4T_iter_inj a.val heq
        have hne : ∀ q : Fin 5, c5base q ≠ (0, 0) := by decide
        exact hne p h1
      have hc5_adj : ∀ p : Fin 5, h4Graph.Adj (c5 p) (c5 (p + 1)) := by
        intro p
        have hbase : ∀ q : Fin 5, h4Graph.Adj (c5base q) (c5base (q + 1)) := by decide
        exact (h4T_iter_adj a.val _ _).mpr (hbase p)
      have hw_c5 : ∀ i : Fin 4, w (g (i, 1)) = 2 := by
        intro i
        have hi := hbad i
        rw [← ht_eq] at hi
        have hne : tFn (g (i, 1)).1 ≠ 0 := by rw [← hi]; exact h4_bad_orbit_nonzero a i
        have h2 := hw_eq2_of_ne0 (g (i, 1)).1 hne
        have hpair : ((g (i, 1)).1, tFn (g (i, 1)).1) = g (i, 1) := Prod.ext rfl hi.symm
        rwa [hpair] at h2
      have hsum_ge9 : 9 ≤ ∑ p : Fin 5, w (c5 p) := by
        rw [Fin.sum_univ_five]
        have h0 := hw_c5 0; have h1 := hw_c5 1; have h2 := hw_c5 2; have h3 := hw_c5 3
        have h4 : 1 ≤ w (g (3, 2)) := by have := hd_le3 (g (3, 2)); dsimp [w]; omega
        change 9 ≤ w (g (0, 1)) + w (g (1, 1)) + w (g (2, 1)) + w (g (3, 1)) + w (g (3, 2))
        omega
      obtain ⟨F, hFind, hFcov⟩ := (monomial_mem_graphCover_pow_iff h4Graph 4 _).mp (hd_step u)
      have hcov_c5 : ∀ p : Fin 5, w (c5 p) ≤ (Finset.univ.filter (fun k : Fin 4 => c5 p ∈ F k)).card := by
        intro p
        have h := hFcov (c5 p)
        have hdu : (d + Finsupp.single u (1 : ℕ)) (c5 p) = d (c5 p) := by
          simp [Finsupp.add_apply, Finsupp.single_apply, (hc5_ne_u p).symm]
        rw [hdu] at h
        have := hd_le3 (c5 p)
        dsimp only [w]; omega
      have hcard_le2 : ∀ k : Fin 4, (Finset.univ.filter (fun p : Fin 5 => c5 p ∈ F k)).card ≤ 2 := by
        intro k
        have hpair : ∀ p : Fin 5,
            (if c5 p ∈ F k then 1 else 0) + (if c5 (p + 1) ∈ F k then 1 else 0) ≤ 1 := by
          intro p
          by_cases h1 : c5 p ∈ F k
          · have h2 : c5 (p + 1) ∉ F k := fun h2 =>
              (Clutter.ofGraph_isIndepSet_iff h4Graph _).mp (hFind k) (c5 p) h1 (c5 (p + 1)) h2 (hc5_adj p)
            simp [h1, h2]
          · by_cases h2 : c5 (p + 1) ∈ F k <;> simp [h1, h2]
        have h0 := hpair 0; have h1 := hpair 1; have h2 := hpair 2; have h3 := hpair 3; have h4 := hpair 4
        have hcard : (Finset.univ.filter (fun p : Fin 5 => c5 p ∈ F k)).card =
            (if c5 0 ∈ F k then 1 else 0) + (if c5 1 ∈ F k then 1 else 0) +
            (if c5 2 ∈ F k then 1 else 0) + (if c5 3 ∈ F k then 1 else 0) +
            (if c5 4 ∈ F k then 1 else 0) := by
          rw [← Nat.cast_id (Finset.univ.filter _).card, ← Finset.sum_boole, Fin.sum_univ_five]
        change (if c5 0 ∈ F k then 1 else 0) + (if c5 1 ∈ F k then 1 else 0) ≤ 1 at h0
        change (if c5 1 ∈ F k then 1 else 0) + (if c5 2 ∈ F k then 1 else 0) ≤ 1 at h1
        change (if c5 2 ∈ F k then 1 else 0) + (if c5 3 ∈ F k then 1 else 0) ≤ 1 at h2
        change (if c5 3 ∈ F k then 1 else 0) + (if c5 4 ∈ F k then 1 else 0) ≤ 1 at h3
        change (if c5 4 ∈ F k then 1 else 0) + (if c5 0 ∈ F k then 1 else 0) ≤ 1 at h4
        omega
      have hsum_le8 : ∑ p : Fin 5, w (c5 p) ≤ 8 := by
        calc ∑ p : Fin 5, w (c5 p)
            ≤ ∑ p : Fin 5, (Finset.univ.filter (fun k : Fin 4 => c5 p ∈ F k)).card :=
              Finset.sum_le_sum fun p _ => hcov_c5 p
          _ = ∑ p : Fin 5, ∑ k : Fin 4, if c5 p ∈ F k then 1 else 0 := by
              simp [Finset.sum_boole]
          _ = ∑ k : Fin 4, ∑ p : Fin 5, if c5 p ∈ F k then 1 else 0 := Finset.sum_comm
          _ = ∑ k : Fin 4, (Finset.univ.filter (fun p : Fin 5 => c5 p ∈ F k)).card := by
              simp [Finset.sum_boole]
          _ ≤ ∑ _k : Fin 4, 2 := Finset.sum_le_sum fun k _ => hcard_le2 k
          _ = 8 := by simp
      omega
    · -- Good orbit: transport explicit 4-coloring `h4RepSets r` via `h4Apply a b`
      apply hd_not
      rw [monomial_mem_graphCover_pow_iff]
      have hbij : Function.Bijective (h4Apply a b) :=
        Finite.injective_iff_bijective.mp (h4Apply_inj a b)
      let g : V₂ ≃ V₂ := Equiv.ofBijective (h4Apply a b) hbij
      let F : Fin 4 → Finset V₂ := fun k => (h4RepSets r k).image g
      refine ⟨F, fun k => ?_, fun v => ?_⟩
      · rw [Clutter.ofGraph_isIndepSet_iff]
        intro x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        exact h4RepSets_indep r k x' hx' y' hy' ((h4Apply_adj a b x' y').mp hxy)
      · let u : V₂ := g.symm v
        have hgu : g u = v := g.apply_symm_apply v
        have hcnt : (Finset.univ.filter (fun k : Fin 4 => v ∈ F k)).card =
            (Finset.univ.filter (fun k : Fin 4 => u ∈ h4RepSets r k)).card := by
          congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_image]
          constructor
          · rintro ⟨w', hw', hgw⟩
            have : w' = u := g.injective (hgw.trans hgu.symm)
            rwa [← this]
          · intro hu; exact ⟨u, hu, hgu⟩
        rw [hcnt, h4RepSets_count]
        have hiff : v.2 = tFn v.1 ↔ u.2 = h4Rep r u.1 := by
          have hi := hgood u.1
          rw [← ht_eq] at hi
          have hlay : (h4Apply a b (u.1, h4Rep r u.1)).1 = v.1 := by
            rw [← hgu]; exact h4Apply_layer a b (u.1, h4Rep r u.1) u rfl
          constructor
          · intro hv2
            have heq_v : g (u.1, h4Rep r u.1) = v := by
              apply Prod.ext hlay
              change (h4Apply a b (u.1, h4Rep r u.1)).2 = v.2
              rw [hi, hlay, hv2]
            have heq_u : (u.1, h4Rep r u.1) = u := g.injective (heq_v.trans hgu.symm)
            exact (congrArg Prod.snd heq_u).symm
          · intro hu2
            have heq_u : u = (u.1, h4Rep r u.1) := Prod.ext rfl hu2
            rw [← hgu, heq_u]
            exact hi
        have hwv := hw_le_t v
        have hdv := hd_le3 v
        dsimp only [w] at hwv
        by_cases hv2 : v.2 = tFn v.1
        · have hu2 : u.2 = h4Rep r u.1 := hiff.mp hv2
          rw [if_pos hu2]; rw [if_pos hv2] at hwv; omega
        · have hu2 : u.2 ≠ h4Rep r u.1 := fun h => hv2 (hiff.mpr h)
          rw [if_neg hu2]; rw [if_neg hv2] at hwv; omega
  -- Part 3: Instantiate claim_10 with I₁ = ⊥, I₂ = cover ideal of H_4, t = 4, p = ⊥S + m₂S
  let p : Ideal (MvPolynomial (V₁ ⊕ V₂) ℚ) :=
    Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom (⊥ : Ideal (MvPolynomial V₁ ℚ)) ⊔
    Ideal.map (MvPolynomial.rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom (maxHomogIdeal ℚ)
  have hiff := hclaim V₁ V₂ ℚ I₁ I₂ 4 hI₁_sf hI₂_sf (by decide) p
  have hrhs : ∃ (p₁ : Ideal (MvPolynomial V₁ ℚ)) (p₂ : Ideal (MvPolynomial V₂ ℚ)) (t₁ t₂ : ℕ),
      1 ≤ t₁ ∧ 1 ≤ t₂ ∧ (t₁ - 1) + (t₂ - 1) = 4 - 1 ∧
      p₁ ∈ associatedPrimes (MvPolynomial V₁ ℚ) (MvPolynomial V₁ ℚ ⧸ I₁ ^ t₁) ∧
      p₂ ∈ associatedPrimes (MvPolynomial V₂ ℚ) (MvPolynomial V₂ ℚ ⧸ I₂ ^ t₂) ∧
      p = Ideal.map (MvPolynomial.rename Sum.inl).toRingHom p₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom p₂ := by
    refine ⟨⊥, maxHomogIdeal ℚ, 2, 3, by decide, by decide, by decide, ?_, hm_in_3, rfl⟩
    rw [mem_associatedPrimes_quotient_iff]
    have hbot_prime : (⊥ : Ideal (MvPolynomial V₁ ℚ)).IsPrime := by
      have h : (⊥ : Ideal (MvPolynomial V₁ ℚ)) = varPrime ℚ ∅ := by simp [varPrime]
      rw [h]; exact varPrime_isPrime ℚ ∅
    refine ⟨hbot_prime, 1, ?_⟩
    have hbot2 : I₁ ^ 2 = ⊥ := by dsimp [I₁]; rw [pow_two, Ideal.mul_bot]
    ext r
    simp [Submodule.mem_colon_singleton, smul_eq_mul, hbot2]
  have hlhs := hiff.mpr hrhs
  -- Show p ∈ Ass(S / (I₂ S)^4) implies maxHomogIdeal ℚ ∈ Ass(S₂ / I₂^4)
  apply hm_not_4
  set S : Set (V₁ ⊕ V₂ →₀ ℕ) := Finsupp.mapDomain Sum.inl '' (∅ : Set (V₁ →₀ ℕ)) ∪ Finsupp.mapDomain Sum.inr '' S₂
  have hIeq : Ideal.map (MvPolynomial.rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom I₂ = monomialIdeal ℚ S := by
    have hI₁_eq : I₁ = monomialIdeal ℚ ∅ := by simp [I₁, monomialIdeal]
    rw [hI₁_eq, map_rename_inl_monomialIdeal, map_rename_inr_monomialIdeal, monomialIdeal_sup]
  have hpeq : p = varPrime ℚ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    dsimp only [p, maxHomogIdeal]
    have hbot : (⊥ : Ideal (MvPolynomial V₁ ℚ)) = varPrime ℚ ∅ := by simp [varPrime]
    rw [hbot, map_rename_varPrime_sup]
    simp
  rw [hIeq, monomialIdeal_pow] at hlhs
  obtain ⟨_, ⟨d, hpd⟩⟩ := associatedPrime_monomialIdeal_spec _ hlhs
  rw [hpeq, eq_comm, colon_monomial_eq_varPrime_iff] at hpd
  simp only [← monomialIdeal_pow] at hpd
  set d₂ : V₂ →₀ ℕ := d.comapDomain Sum.inr Sum.inr_injective.injOn
  rw [mem_associatedPrimes_quotient_iff]
  refine ⟨varPrime_isPrime ℚ Finset.univ, MvPolynomial.monomial d₂ 1, ?_⟩
  symm
  rw [monomialIdeal_pow S₂ 4, maxHomogIdeal, colon_monomial_eq_varPrime_iff]
  simp only [← monomialIdeal_pow S₂ 4]
  have hmem_S_iff : ∀ (m : V₁ ⊕ V₂ →₀ ℕ),
      MvPolynomial.monomial m (1 : ℚ) ∈ (monomialIdeal ℚ S) ^ 4 ↔
      MvPolynomial.monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) (1 : ℚ) ∈ I₂ ^ 4 := by
    intro m
    rw [monomial_mem_disjoint_sum_pow_iff]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      cases a with
      | zero =>
        have hb4 : b = 4 := by omega
        subst hb4; exact hb
      | succ k =>
        rw [monomial_mem_monomialIdeal_pow_iff] at ha
        obtain ⟨l, hlen, hl, _⟩ := ha
        cases l with
        | nil => simp at hlen
        | cons x _ => exact False.elim (hl x List.mem_cons_self)
    · intro hb
      exact ⟨0, 4, by omega, by rw [pow_zero, Ideal.one_eq_top]; trivial, hb⟩
  constructor
  · intro v _
    have hv := (hmem_S_iff _).mp (hpd.1 (Sum.inr v) (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩))
    have hcomap : (d + Finsupp.single (Sum.inr v) 1).comapDomain Sum.inr Sum.inr_injective.injOn =
        d₂ + Finsupp.single v 1 := by
      ext w; simp [d₂, Finsupp.add_apply, Finsupp.single_apply]
    rwa [hcomap] at hv
  · intro e₂ he₂
    have he0 : e₂ = 0 := by ext v; exact he₂ v (Finset.mem_univ v)
    rw [he0, add_zero]
    have hnot := hpd.2 0 (fun _ _ => rfl)
    rw [add_zero, hmem_S_iff] at hnot
    exact hnot

/-- Ideal of vertex covers `I_c(C)` (Definition 3.1). -/
noncomputable def coverIdeal {V : Type*} [Fintype V] [DecidableEq V] (K : Type*) [Field K]
    (C : Clutter V) : Ideal (MvPolynomial V K) :=
  Ideal.span ((fun S : Finset V => ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V K)) ''
    { S : Finset V | C.IsVertexCover S })

/-- Proper `d`-coloring of a clutter `C`: partition into `d` parts containing no edge. -/
def Clutter.IsColorable {V : Type*} [DecidableEq V] (C : Clutter V) (d : ℕ) : Prop :=
  ∃ c : V → Fin d, ∀ e ∈ C.edges, ∀ i : Fin d, ∃ v ∈ e, c v ≠ i

/-- Chromatic number `chi(C)` of a clutter. -/
noncomputable def Clutter.chromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) : ℕ :=
  sInf { d : ℕ | C.IsColorable d }

/-- Induced subclutter `C[U]` on vertex subset `U`. -/
noncomputable def Clutter.induced {V : Type*} [DecidableEq V] (C : Clutter V) (U : Finset V) :
    Clutter {v : V // v ∈ U} where
  edges := (C.edges.filter (fun e => e ⊆ U)).image
    (fun e => e.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h))
  nonempty_mem := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨heE, heU⟩ := Finset.mem_filter.mp he
    obtain ⟨v, hv⟩ := C.nonempty_mem e heE
    exact ⟨⟨v, heU hv⟩, Finset.mem_preimage.mpr hv⟩
  antichain := by
    intro e₁' he₁' e₂' he₂' hsub
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
    obtain ⟨he₁E, he₁U⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂E, _⟩ := Finset.mem_filter.mp he₂
    have hsub' : e₁ ⊆ e₂ := fun v hv =>
      Finset.mem_preimage.mp (hsub (show ⟨v, he₁U hv⟩ ∈ e₁.preimage Subtype.val _ from Finset.mem_preimage.mpr hv))
    rw [C.antichain e₁ he₁E e₂ he₂E hsub']

/-- Critically `d`-chromatic clutter (Section 4): `chi(C) = d` and `chi(C \ {x}) < d` for every vertex `x`. -/
def Clutter.IsCriticallyChromatic {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (d : ℕ) : Prop :=
  C.chromaticNumber = d ∧
  ∀ x : V, (C.induced (Finset.univ.erase x)).chromaticNumber < d

/-- Chromatic number of a finite simple graph (Definition 4.20). -/
noncomputable def graphChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { d : ℕ | Nonempty (G.Coloring (Fin d)) }

/-- Clique number of a finite simple graph (size of largest complete subgraph). -/
def graphCliqueNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun S : Finset V => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)).sup Finset.card

/-- Perfect graph (Definition 4.20): for every induced subgraph `H`, chromatic number equals clique number. -/
def IsPerfectGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ U : Finset V,
    graphChromaticNumber (G.induce (U : Set V)) = graphCliqueNumber (G.induce (U : Set V))

/-- A (nonempty) clique of a simple graph `G`: a nonempty set of mutually adjacent vertices. -/
def IsGraphClique {V : Type*} (G : SimpleGraph V) (P : Finset V) : Prop :=
  P.Nonempty ∧ ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v

/-- Theorem 4.25 (as printed): (a) cover ideal of critically (d+1)-chromatic clutter, (b) cover ideal of perfect graph. -/
def claim_11 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (C : Clutter V) (P : Finset V) (d : ℕ),
    1 ≤ d →
    (C.induced P).IsCriticallyChromatic (d + 1) →
    varPrime K P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (coverIdeal K C) ^ d) ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
      varPrime K P ∉ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (coverIdeal K C) ^ t)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (t : ℕ),
    IsPerfectGraph G → 1 ≤ t →
    (varPrime K P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (coverIdeal K (Clutter.ofGraph G)) ^ t) ↔
      IsGraphClique G P ∧ P.card ≤ t + 1))

theorem refute_claim_11 : ¬ claim_11 := by
  intro ⟨_, hb⟩
  -- Take G = K_2 (complete graph on Fin 2), P = {0}, t = 1
  let G : SimpleGraph (Fin 2) := ⊤
  have hperf : IsPerfectGraph G := by
    intro U
    -- Every induced subgraph of K_2 is complete on U, so chi = omega = U.card
    have hcliq : graphCliqueNumber (G.induce (U : Set (Fin 2))) = U.card := by
      unfold graphCliqueNumber
      apply le_antisymm
      · apply Finset.sup_le
        intro S _
        calc S.card ≤ Fintype.card {v : Fin 2 // v ∈ U} := Finset.card_le_univ S
          _ = U.card := Fintype.card_coe U
      · have hall : (Finset.univ : Finset {v : Fin 2 // v ∈ U}) ∈
            Finset.univ.filter (fun S : Finset {v : Fin 2 // v ∈ U} =>
              ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G.induce (U : Set (Fin 2))).Adj u v) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro u _ v _ hne
          exact Subtype.coe_ne_coe.mpr hne
        calc U.card = (Finset.univ : Finset {v : Fin 2 // v ∈ U}).card := by
              rw [Finset.card_univ, Fintype.card_coe]
          _ ≤ _ := Finset.le_sup (f := Finset.card) hall
    have hchrom : graphChromaticNumber (G.induce (U : Set (Fin 2))) = U.card := by
      unfold graphChromaticNumber
      have hmem : U.card ∈ { d : ℕ | Nonempty ((G.induce (U : Set (Fin 2))).Coloring (Fin d)) } := by
        let e : {v : Fin 2 // v ∈ U} ≃ Fin U.card :=
          (Fintype.equivFin _).trans (finCongr (Fintype.card_coe U))
        exact ⟨SimpleGraph.Coloring.mk e (fun {u v} huv => e.injective.ne (G.induce _ |>.ne_of_adj huv))⟩
      apply le_antisymm (Nat.sInf_le hmem)
      apply le_csInf ⟨U.card, hmem⟩
      rintro d ⟨col⟩
      have hinj : Function.Injective col := by
        intro u v heq
        by_contra hne
        exact col.valid (Subtype.coe_ne_coe.mpr hne) heq
      have hle := Fintype.card_le_of_injective col hinj
      simpa [Fintype.card_coe] using hle
    rw [hcliq, hchrom]
  have hiff := hb (Fin 2) ℚ G {0} 1 hperf (le_refl 1)
  have hrhs : IsGraphClique G ({0} : Finset (Fin 2)) ∧ ({0} : Finset (Fin 2)).card ≤ 1 + 1 := by
    refine ⟨⟨Finset.singleton_nonempty 0, fun u hu v hv hne => ?_⟩, by simp⟩
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hne
    exact False.elim (hne rfl)
  have hlhs := hiff.mpr hrhs
  rw [pow_one, mem_associatedPrimes_quotient_iff] at hlhs
  obtain ⟨_, f, hf⟩ := hlhs
  -- Cover ideal of K_2 contains X 1 (since {1} is a vertex cover of K_2)
  have hvc1 : (Clutter.ofGraph G).IsVertexCover {1} := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G e).mp he
    have hne : u ≠ v := huv
    fin_cases u <;> fin_cases v
    · exact False.elim (hne rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact False.elim (hne rfl)
  have hX1_cov : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈ coverIdeal ℚ (Clutter.ofGraph G) := by
    have hprod : (∏ v ∈ ({1} : Finset (Fin 2)), (MvPolynomial.X v : MvPolynomial (Fin 2) ℚ)) = MvPolynomial.X 1 := by simp
    rw [← hprod]
    exact Ideal.subset_span ⟨{1}, hvc1, rfl⟩
  have hX1_p : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈ varPrime ℚ {0} := by
    rw [hf, Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.mul_mem_right f _ hX1_cov
  rw [mem_varPrime_iff] at hX1_p
  obtain ⟨v, hv0, hvge⟩ := hX1_p (Finsupp.single 1 1) (by simp [MvPolynomial.X])
  rw [Finset.mem_singleton.mp hv0] at hvge
  simp [Finsupp.single_apply] at hvge


/-!
Stage 4A: MFMC implies NTF, Goring vertex Menger theorem, DAG capacitated Menger,
Theorem 4.8 (`bipartite`), Lemma 4.9 (`cycle`), Theorem 4.51 (`compara-ntf-normal`).
-/

lemma edgeIdeal_le_varPrime_of_isVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (C : Clutter V) {W : Finset V} (hW : C.IsVertexCover W) :
    edgeIdeal K C ≤ varPrime K W := by
  rw [edgeIdeal, Ideal.span_le]
  rintro _ ⟨e, he, rfl⟩
  dsimp only
  obtain ⟨v, hv⟩ := hW e he
  rw [Finset.mem_inter] at hv
  rw [SetLike.mem_coe, ← Finset.mul_prod_erase _ _ hv.2]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, hv.1, rfl⟩)

lemma mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (C : Clutter V) (W : Finset V) :
    varPrime K W ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ edgeIdeal K C) ↔
      C.IsMinVertexCover W := by
  set R := MvPolynomial V K
  set I := edgeIdeal K C
  set S : Set (V →₀ ℕ) := finsetExp '' (C.edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K C
  constructor
  · intro hmem
    rw [mem_associatedPrimes_quotient_iff] at hmem
    have hmem' : varPrime K W ∈ associatedPrimes R (R ⧸ monomialIdeal K S) := by
      rw [← hIS]; exact (mem_associatedPrimes_quotient_iff _ _).mpr hmem
    obtain ⟨_, d, hcolon⟩ := associatedPrime_monomialIdeal_spec S hmem'
    rw [eq_comm, colon_monomial_eq_varPrime_iff] at hcolon
    have hnot : MvPolynomial.monomial d (1 : K) ∉ monomialIdeal K S := by
      have := hcolon.2 0 (fun _ _ => rfl)
      rwa [add_zero] at this
    -- First show W is a vertex cover
    have hvc : C.IsVertexCover W := by
      intro e he
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hsupp : ∀ v ∈ W, finsetExp e v = 0 := by
        intro v hvW
        rw [finsetExp_apply, if_neg]
        intro hve
        have : v ∈ W ∩ e := Finset.mem_inter.mpr ⟨hvW, hve⟩
        rw [hdisj] at this
        exact Finset.notMem_empty v this
      apply hcolon.2 (finsetExp e) hsupp
      rw [monomial_mem_monomialIdeal_iff]
      exact ⟨finsetExp e, ⟨e, he, rfl⟩, le_add_self⟩
    -- Next show W is minimal
    refine ⟨hvc, fun W' hW' hsub => ?_⟩
    by_contra hne
    have hssub : W' ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨v, hvW, hvW'⟩ := Finset.exists_of_ssubset hssub
    have hvmem := hcolon.1 v hvW
    rw [monomial_mem_monomialIdeal_iff] at hvmem
    obtain ⟨_, ⟨e, he, rfl⟩, hle⟩ := hvmem
    -- Since monomial d 1 ∉ I, e cannot satisfy finsetExp e ≤ d, so v ∈ e and e \ {v} ⊆ supp(d)
    have hve : v ∈ e := by
      by_contra hvne
      apply hnot
      rw [monomial_mem_monomialIdeal_iff]
      refine ⟨finsetExp e, ⟨e, he, rfl⟩, fun u => ?_⟩
      have hu := hle u
      by_cases huv : u = v
      · subst huv; simp [finsetExp_apply, hvne]
      · simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm huv] at hu
        exact hu
    -- Also e cannot contain any other vertex of W? Wait: use minimal vertex cover characterization on d!
    -- Actually e ∩ W' is nonempty since hW' is a vertex cover, pick u ∈ W' ∩ e
    -- Better: directly use I = intersection of minimal vertex cover primes!
    obtain ⟨u, hu⟩ := hW' e he
    rw [Finset.mem_inter] at hu
    have huv : u ≠ v := fun heq => hvW' (heq ▸ hu.1)
    -- Wait: u could be in W \ {v}, so d u >= 1 does not immediately contradict hnot!
    -- Instead show directly: for any minimal VC M <= W' with M != W, construct e' supported outside W? No!
    -- Look at ALL vertices in supp(d): define F = univ.filter (fun q => 1 <= d q).
    -- Since monomial d 1 ∉ I, F is independent, so univ \ F is a vertex cover!
    -- Wait: if u ∈ W and d u >= 1, could W still be non-minimal?
    -- NO! Define e' : V →₀ ℕ by e' q = if q ∈ W then 0 else 1.
    -- Then d + e' STILL does not contain any edge of C (by hcolon.2)!
    -- So supp(d + e') = supp(d) ∪ (univ \ W) is an independent set of C!
    -- WAIT: for every w ∈ W' ∩ (univ \ (supp d ∪ (univ \ W))) = W' \ supp(d) ...
    -- Even better: supp(d) ∪ (univ \ W) is independent, so its complement W \ supp(d) IS A VERTEX COVER of C!!
    -- Wait: check that! Every edge e0 of C must intersect W \ supp(d) (since e0 cannot lie inside supp(d) ∪ (univ \ W))!
    -- AND for EVERY v0 ∈ W, v0 ∈ W \ supp(d) ONLY IF d v0 = 0!
    -- Wait: if v0 ∈ W and d v0 >= 1, then d + single v0 1 has SAME support as d!
    -- Since C is square-free (each finsetExp e is 0/1), monomial (d + single v0 1) 1 ∈ I ↔ monomial d 1 ∈ I!
    -- CONTRADICTION with monomial d 1 ∉ I and monomial (d + single v0 1) 1 ∈ I!!
    have hdu0 : d u = 0 := by
      by_contra hdu
      have hdu1 : 1 ≤ d u := Nat.pos_of_ne_zero hdu
      have huW : u ∈ W := hsub hu.1
      have humem := hcolon.1 u huW
      rw [monomial_mem_monomialIdeal_iff] at humem
      obtain ⟨_, ⟨e', he', rfl⟩, hle'⟩ := humem
      apply hnot
      rw [monomial_mem_monomialIdeal_iff]
      refine ⟨finsetExp e', ⟨e', he', rfl⟩, fun q => ?_⟩
      have hq := hle' q
      by_cases hqu : q = u
      · subst hqu
        by_cases hqe' : q ∈ e'
        · simpa [finsetExp_apply, hqe'] using hdu1
        · simp [finsetExp_apply, hqe']
      · simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hqu] at hq
        exact hq
    have hle_u := hle u
    simp [finsetExp_apply, hu.2, Finsupp.add_apply, Finsupp.single_apply, Ne.symm huv, hdu0] at hle_u
  · intro hmin
    rw [mem_associatedPrimes_quotient_iff]
    set M := finsetExp (Finset.univ \ W)
    refine ⟨varPrime_isPrime K W, MvPolynomial.monomial M (1 : K), ?_⟩
    rw [hIS, eq_comm, colon_monomial_eq_varPrime_iff]
    constructor
    · intro v hvW
      have hnotvc : ¬ C.IsVertexCover (W.erase v) := by
        intro hvc
        have heq := hmin.2 (W.erase v) hvc (Finset.erase_subset v W)
        have hv_in : v ∈ W.erase v := heq.symm ▸ hvW
        exact (Finset.mem_erase.mp hv_in).1 rfl
      unfold Clutter.IsVertexCover at hnotvc
      push Not at hnotvc
      obtain ⟨e, he, hdisj⟩ := hnotvc
      rw [monomial_mem_monomialIdeal_iff]
      refine ⟨finsetExp e, ⟨e, he, rfl⟩, fun q => ?_⟩
      by_cases hqe : q ∈ e
      · by_cases hqv : q = v
        · subst hqv; simp [finsetExp_apply, hqe, Finsupp.add_apply, Finsupp.single_apply]
        · have hqW : q ∉ W := by
            intro hqW
            have : q ∈ W.erase v ∩ e := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hqv, hqW⟩, hqe⟩
            rw [hdisj] at this
            exact Finset.notMem_empty q this
          simp [M, finsetExp_apply, hqe, hqW, Finsupp.add_apply]
      · simp [finsetExp_apply, hqe]
    · intro e heW hmem
      rw [monomial_mem_monomialIdeal_iff] at hmem
      obtain ⟨_, ⟨edge, hedge, rfl⟩, hle⟩ := hmem
      obtain ⟨v, hv⟩ := hmin.1 edge hedge
      rw [Finset.mem_inter] at hv
      have hv_le := hle v
      have hev : e v = 0 := heW v hv.1
      simp [M, finsetExp_apply, hv.1, hv.2, Finsupp.add_apply, hev] at hv_le

lemma edgeIdeal_minimalPrimes_eq_associatedPrimes {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (C : Clutter V) :
    (edgeIdeal K C).minimalPrimes =
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ edgeIdeal K C) := by
  classical
  set R := MvPolynomial V K
  set I := edgeIdeal K C
  ext p
  constructor
  · intro hp
    let W : Finset V := Finset.univ.filter (fun v => (MvPolynomial.X v : R) ∈ p)
    have hWvc : C.IsVertexCover W := by
      intro e he
      have hprod : (∏ v ∈ e, (MvPolynomial.X v : R)) ∈ p :=
        hp.1.2 (Ideal.subset_span ⟨e, he, rfl⟩)
      have hpPrime : p.IsPrime := hp.1.1
      have hex : ∃ v ∈ e, (MvPolynomial.X v : R) ∈ p := by
        clear hp
        induction e using Finset.induction_on with
        | empty =>
          obtain ⟨v, hv⟩ := C.nonempty_mem ∅ he
          exact False.elim (Finset.notMem_empty v hv)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha] at hprod
          rcases hpPrime.mem_or_mem hprod with hXa | hXs
          · exact ⟨a, Finset.mem_insert_self a s, hXa⟩
          · -- Cannot use ih directly since s might not be in C.edges; prove general prod lemma
            have hgen : ∀ t : Finset V, (∏ v ∈ t, (MvPolynomial.X v : R)) ∈ p →
                ∃ v ∈ t, (MvPolynomial.X v : R) ∈ p := by
              intro t
              induction t using Finset.induction_on with
              | empty =>
                intro h1
                rw [Finset.prod_empty] at h1
                exact False.elim (hpPrime.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one))
              | insert b t' hb iht =>
                intro hbt
                rw [Finset.prod_insert hb] at hbt
                rcases hpPrime.mem_or_mem hbt with hXb | hXt
                · exact ⟨b, Finset.mem_insert_self b t', hXb⟩
                · obtain ⟨v, hv, hXv⟩ := iht hXt
                  exact ⟨v, Finset.mem_insert_of_mem hv, hXv⟩
            obtain ⟨v, hv, hXv⟩ := hgen s hXs
            exact ⟨v, Finset.mem_insert_of_mem hv, hXv⟩
      obtain ⟨v, hve, hXv⟩ := hex
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hXv⟩, hve⟩⟩
    obtain ⟨W', hW'min, hW'sub⟩ := C.exists_minVertexCover_subset hWvc
    have hIW' : I ≤ varPrime K W' := edgeIdeal_le_varPrime_of_isVertexCover K C hW'min.1
    have hW'p : varPrime K W' ≤ p := by
      rw [varPrime, Ideal.span_le]
      rintro _ ⟨v, hvW', rfl⟩
      exact (Finset.mem_filter.mp (hW'sub hvW')).2
    have hpW' : p ≤ varPrime K W' := hp.2 ⟨varPrime_isPrime K W', hIW'⟩ hW'p
    have hpeq : p = varPrime K W' := le_antisymm hpW' hW'p
    rw [hpeq]
    exact (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K C W').mpr hW'min
  · intro hp
    have hIS : I = monomialIdeal K (finsetExp '' (C.edges : Set (Finset V))) := edgeIdeal_eq_monomialIdeal K C
    have hp' : p ∈ associatedPrimes R (R ⧸ monomialIdeal K _) := hIS ▸ hp
    obtain ⟨⟨W, rfl⟩, _⟩ := associatedPrime_monomialIdeal_spec _ hp'
    have hWmin : C.IsMinVertexCover W := (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K C W).mp hp
    refine ⟨⟨varPrime_isPrime K W, edgeIdeal_le_varPrime_of_isVertexCover K C hWmin.1⟩, ?_⟩
    intro q ⟨hqPrime, hIq⟩ hqW
    rw [varPrime, Ideal.span_le]
    rintro _ ⟨v, hvW, rfl⟩
    dsimp only
    have hnotvc : ¬ C.IsVertexCover (W.erase v) := by
      intro hvc
      have heq := hWmin.2 (W.erase v) hvc (Finset.erase_subset v W)
      have hv_in : v ∈ W.erase v := heq.symm ▸ hvW
      exact (Finset.mem_erase.mp hv_in).1 rfl
    unfold Clutter.IsVertexCover at hnotvc
    push Not at hnotvc
    obtain ⟨e, he, hdisj⟩ := hnotvc
    have hprod : (∏ u ∈ e, (MvPolynomial.X u : R)) ∈ q := hIq (Ideal.subset_span ⟨e, he, rfl⟩)
    have hex : ∃ u ∈ e, (MvPolynomial.X u : R) ∈ q := by
      clear hIq hqW hdisj he
      induction e using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty] at hprod
        exact False.elim (hqPrime.ne_top (Ideal.eq_top_of_isUnit_mem q hprod isUnit_one))
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hprod
        rcases hqPrime.mem_or_mem hprod with hXa | hXs
        · exact ⟨a, Finset.mem_insert_self a s, hXa⟩
        · obtain ⟨u, hu, hXu⟩ := ih hXs
          exact ⟨u, Finset.mem_insert_of_mem hu, hXu⟩
    obtain ⟨u, hue, hXuq⟩ := hex
    have hXuW : (MvPolynomial.X u : R) ∈ varPrime K W := hqW hXuq
    rw [mem_varPrime_iff] at hXuW
    obtain ⟨w, hwW, hwge⟩ := hXuW (Finsupp.single u 1) (by simp [MvPolynomial.X])
    have huw : u = w := by
      by_contra hne
      simp [Finsupp.single_apply, hne] at hwge
    have huW : u ∈ W := huw ▸ hwW
    have huv : u = v := by
      by_contra hne
      have : u ∈ W.erase v ∩ e := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, huW⟩, hue⟩
      rw [hdisj] at this
      exact Finset.notMem_empty u this
    exact huv ▸ hXuq

/-- Helper: list concatenation of `y e` copies of `finsetExp e` has length `∑ y e` and sum `≤ d`. -/
lemma exists_edge_list_of_packing {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (y : Finset V → ℕ) (d : V →₀ ℕ)
    (hcap : ∀ v : V, ∑ e ∈ C.edges.filter (fun e => v ∈ e), y e ≤ d v) :
    ∃ l : List (V →₀ ℕ),
      l.length = ∑ e ∈ C.edges, y e ∧
      (∀ a ∈ l, a ∈ finsetExp '' (C.edges : Set (Finset V))) ∧
      l.sum ≤ d := by
  have hgen : ∀ s : Finset (Finset V), s ⊆ C.edges →
      ∃ l : List (V →₀ ℕ),
        l.length = ∑ e ∈ s, y e ∧
        (∀ a ∈ l, a ∈ finsetExp '' (C.edges : Set (Finset V))) ∧
        ∀ v : V, l.sum v = ∑ e ∈ s.filter (fun e => v ∈ e), y e := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨[], by simp, fun _ h => by simp at h, fun _ => by simp⟩
    | insert e s' hes ih =>
      intro hsub
      obtain ⟨l', hlen', hl'mem, hl'sum⟩ := ih ((Finset.subset_insert e s').trans hsub)
      refine ⟨List.replicate (y e) (finsetExp e) ++ l', ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, hlen', Finset.sum_insert hes]
      · intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · rw [List.eq_of_mem_replicate ha1]
          exact ⟨e, hsub (Finset.mem_insert_self e s'), rfl⟩
        · exact hl'mem a ha2
      · intro v
        rw [List.sum_append, Finsupp.add_apply, List.sum_replicate, Finsupp.smul_apply, smul_eq_mul,
          hl'sum v, Finset.filter_insert]
        by_cases hve : v ∈ e
        · rw [if_pos hve, Finset.sum_insert (fun h => hes (Finset.mem_filter.mp h).1),
            finsetExp_apply, if_pos hve, mul_one]
        · rw [if_neg hve, finsetExp_apply, if_neg hve, mul_zero, zero_add]
  obtain ⟨l, hlen, hlmem, hlsum⟩ := hgen C.edges (Finset.Subset.refl _)
  exact ⟨l, hlen, hlmem, fun v => by rw [hlsum v]; exact hcap v⟩

/-- Core Theorem: Every MFMC clutter has a normally torsion-free edge ideal. -/
lemma Clutter.HasMFMC.isNormallyTorsionFree {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] {C : Clutter V} (hmfmc : C.HasMFMC) :
    IsNormallyTorsionFree (edgeIdeal K C) := by
  set R := MvPolynomial V K
  set I := edgeIdeal K C
  set S : Set (V →₀ ℕ) := finsetExp '' (C.edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K C
  have hIne_top : I ≠ ⊤ := by
    intro htop
    have hsub : I ≤ maxHomogIdeal K := edgeIdeal_le_varPrime_of_isVertexCover K C C.isVertexCover_univ
    rw [htop] at hsub
    exact (varPrime_isPrime K (Finset.univ : Finset V)).ne_top (top_le_iff.mp hsub)
  refine ⟨hIne_top, fun t ht p hp => ?_⟩
  -- Characterize monomial membership in I^t via minimal vertex covers
  have hpow_char : ∀ d : V →₀ ℕ,
      MvPolynomial.monomial d (1 : K) ∈ I ^ t ↔
        ∀ W : Finset V, C.IsMinVertexCover W → t ≤ ∑ v ∈ W, d v := by
    intro d
    rw [hIS, monomial_mem_monomialIdeal_pow_iff]
    constructor
    · rintro ⟨l, hlen, hlS, hle⟩ W hWmin
      have hlist_sum : ∀ L : List (V →₀ ℕ), (∀ a ∈ L, a ∈ S) → L.length ≤ ∑ v ∈ W, L.sum v := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro haS
          rw [List.length_cons, List.sum_cons]
          have hsplit : ∑ v ∈ W, (a + as.sum) v = (∑ v ∈ W, a v) + ∑ v ∈ W, as.sum v := by
            simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
          rw [hsplit]
          obtain ⟨e, he, rfl⟩ := haS a List.mem_cons_self
          obtain ⟨v₀, hv₀⟩ := hWmin.1 e he
          rw [Finset.mem_inter] at hv₀
          have h1 : 1 ≤ ∑ v ∈ W, finsetExp e v := by
            calc 1 = finsetExp e v₀ := by simp [finsetExp_apply, hv₀.2]
              _ ≤ ∑ v ∈ W, finsetExp e v :=
                Finset.single_le_sum (f := fun v => finsetExp e v) (fun _ _ => Nat.zero_le _) hv₀.1
          have h2 := ih (fun b hb => haS b (List.mem_cons_of_mem _ hb))
          omega
      calc t = l.length := hlen.symm
        _ ≤ ∑ v ∈ W, l.sum v := hlist_sum l hlS
        _ ≤ ∑ v ∈ W, d v := Finset.sum_le_sum fun v _ => hle v
    · intro hall
      obtain ⟨x, y, hxvc, hycap, heq⟩ := hmfmc (fun v => d v)
      let W : Finset V := Finset.univ.filter (fun v => 1 ≤ x v)
      have hWvc : C.IsVertexCover W := by
        intro e he
        have hsum := hxvc e he
        by_contra hdisj
        rw [Finset.not_nonempty_iff_eq_empty] at hdisj
        have hzero : ∑ v ∈ e, x v = 0 := by
          apply Finset.sum_eq_zero
          intro v hve
          by_contra hxne
          have hvW : v ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hxne⟩
          have : v ∈ W ∩ e := Finset.mem_inter.mpr ⟨hvW, hve⟩
          rw [hdisj] at this
          exact Finset.notMem_empty v this
        omega
      obtain ⟨W', hW'min, hW'sub⟩ := C.exists_minVertexCover_subset hWvc
      have ht_le_y : t ≤ ∑ e ∈ C.edges, y e := by
        rw [← heq]
        calc t ≤ ∑ v ∈ W', d v := hall W' hW'min
          _ ≤ ∑ v ∈ W, d v := Finset.sum_le_sum_of_subset hW'sub
          _ ≤ ∑ v ∈ W, d v * x v := Finset.sum_le_sum fun v hv => by
              have hx1 : 1 ≤ x v := (Finset.mem_filter.mp hv).2
              exact Nat.le_mul_of_pos_right _ hx1
          _ ≤ ∑ v : V, d v * x v := Finset.sum_le_sum_of_subset (Finset.subset_univ W)
      obtain ⟨l, hlen, hlS, hle⟩ := exists_edge_list_of_packing C y d hycap
      refine ⟨l.take t, ?_, ?_, ?_⟩
      · rw [List.length_take, hlen]; exact min_eq_left ht_le_y
      · intro a ha; exact hlS a (List.mem_of_mem_take ha)
      · have htake_le : (l.take t).sum ≤ l.sum := by
          have hsplit : l = l.take t ++ l.drop t := (List.take_append_drop t l).symm
          conv_rhs => rw [hsplit, List.sum_append]
          exact le_self_add
        exact htake_le.trans hle
  -- Now prove any associated prime of R / I^t is a minimal vertex cover prime
  have hIpow : I ^ t = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
      l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
    rw [hIS, monomialIdeal_pow]
  have hp' : p ∈ associatedPrimes R (R ⧸ monomialIdeal K _) := hIpow ▸ hp
  obtain ⟨⟨A, rfl⟩, ⟨d, hcolon⟩⟩ := associatedPrime_monomialIdeal_spec _ hp'
  rw [eq_comm, colon_monomial_eq_varPrime_iff] at hcolon
  have hnot : MvPolynomial.monomial d (1 : K) ∉ I ^ t := by
    have := hcolon.2 0 (fun _ _ => rfl)
    rwa [add_zero, ← hIpow] at this
  have hadd : ∀ v ∈ A, MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ I ^ t :=
    fun v hv => by rw [hIpow]; exact hcolon.1 v hv
  -- Step 1: Since monomial d 1 ∉ I^t, some minimal VC W has ∑_{v ∈ W} d v < t
  -- Step 2: For every minimal VC W with ∑_{v ∈ W} d v < t, we have A ⊆ W
  have hA_sub : ∀ W : Finset V, C.IsMinVertexCover W → ∑ v ∈ W, d v < t → A ⊆ W := by
    intro W hWmin hlt v hvA
    by_contra hvW
    have hmem := (hpow_char (d + Finsupp.single v 1)).mp (hadd v hvA) W hWmin
    have hsame : ∑ u ∈ W, (d + Finsupp.single v (1 : ℕ)) u = ∑ u ∈ W, d u := by
      apply Finset.sum_congr rfl
      intro u huW
      have huv : v ≠ u := fun heq => hvW (heq ▸ huW)
      simp [Finsupp.add_apply, Finsupp.single_apply, huv]
    omega
  -- Step 3: There exists a minimal VC W₀ with ∑_{v ∈ W₀} d v < t and W₀ ⊆ A
  have hexW : ∃ W₀ : Finset V, C.IsMinVertexCover W₀ ∧ ∑ v ∈ W₀, d v < t ∧ W₀ ⊆ A := by
    by_contra hno
    push Not at hno
    let e : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v => if v ∈ A then 0 else t)
    have he_app : ∀ v : V, e v = if v ∈ A then 0 else t := fun v => by simp [e]
    have heA : ∀ v ∈ A, e v = 0 := fun v hv => by simp [he_app, hv]
    have hmem_de : MvPolynomial.monomial (d + e) (1 : K) ∈ I ^ t := by
      rw [hpow_char]
      intro W hWmin
      by_cases hge : t ≤ ∑ v ∈ W, d v
      · calc t ≤ ∑ v ∈ W, d v := hge
          _ ≤ ∑ v ∈ W, (d + e) v := Finset.sum_le_sum fun v _ => by simp [Finsupp.add_apply]
      · push Not at hge
        have hnsub : ¬ W ⊆ A := hno W hWmin hge
        rw [Finset.not_subset] at hnsub
        obtain ⟨w, hwW, hwA⟩ := hnsub
        calc t = e w := by simp [he_app, hwA]
          _ ≤ (d + e) w := by simp [Finsupp.add_apply]
          _ ≤ ∑ v ∈ W, (d + e) v :=
            Finset.single_le_sum (f := fun v => (d + e) v) (fun _ _ => Nat.zero_le _) hwW
    rw [hIpow] at hmem_de
    exact hcolon.2 e heA hmem_de
  obtain ⟨W₀, hW₀min, hW₀lt, hW₀sub⟩ := hexW
  have hAW₀ : A = W₀ := Finset.Subset.antisymm (hA_sub W₀ hW₀min hW₀lt) hW₀sub
  rw [hAW₀]
  exact (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K C W₀).mpr hW₀min

/-!
Goring's (2000) short proof of Directed Vertex Menger's Theorem and DAG Capacitated Menger.
-/

def IsDiWalk {V : Type*} (E : Finset (V × V)) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => (u, v) ∈ E ∧ IsDiWalk E (v :: rest)

lemma isDiWalk_mono {V : Type*} {E₁ E₂ : Finset (V × V)} (hsub : E₁ ⊆ E₂) :
    ∀ {p : List V}, IsDiWalk E₁ p → IsDiWalk E₂ p
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨he, hrest⟩ => ⟨hsub he, isDiWalk_mono hsub hrest⟩

lemma isDiWalk_append_left {V : Type*} {E : Finset (V × V)} :
    ∀ {p q : List V}, IsDiWalk E (p ++ q) → IsDiWalk E p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: rest, _, ⟨he, hrest⟩ => ⟨he, isDiWalk_append_left (p := b :: rest) hrest⟩

lemma isDiWalk_append_right {V : Type*} {E : Finset (V × V)} :
    ∀ {p q : List V}, IsDiWalk E (p ++ q) → IsDiWalk E q
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, ⟨_, hrest⟩ => hrest
  | _ :: b :: rest, _, ⟨_, hrest⟩ => isDiWalk_append_right (p := b :: rest) hrest

lemma isDiWalk_append_mid {V : Type*} {E : Finset (V × V)} {x : V} :
    ∀ {p q : List V}, IsDiWalk E (p ++ [x]) → IsDiWalk E (x :: q) → IsDiWalk E (p ++ x :: q)
  | [], _, _, hq => hq
  | [_], _, hp, hq => ⟨hp.1, hq⟩
  | _ :: b :: rest, _, ⟨he, hrest⟩, hq => ⟨he, isDiWalk_append_mid (p := b :: rest) hrest hq⟩

lemma isDiWalk_append_edge {V : Type*} {E : Finset (V × V)} {u w : V} (huw : (u, w) ∈ E) :
    ∀ {p q : List V}, p ≠ [] → (∀ h, p.getLast h = u) →
      IsDiWalk E p → IsDiWalk E (w :: q) → IsDiWalk E (p ++ w :: q)
  | [], _, hp, _, _, _ => False.elim (hp rfl)
  | [a], _, _, hlast, _, hq => by
    have ha : a = u := hlast (List.cons_ne_nil _ _)
    subst ha
    exact ⟨huw, hq⟩
  | _ :: b :: rest, _, _, hlast, ⟨he, hrest⟩, hq => by
    have hlast' : ∀ h : b :: rest ≠ [], (b :: rest).getLast h = u := fun h => by
      have := hlast (List.cons_ne_nil _ _)
      rwa [List.getLast_cons h] at this
    exact ⟨he, isDiWalk_append_edge huw (List.cons_ne_nil _ _) hlast' hrest hq⟩

lemma isDiWalk_erase_or_split {V : Type*} [DecidableEq V] {E : Finset (V × V)} {u w : V} :
    ∀ {p : List V}, IsDiWalk E p →
      IsDiWalk (E.erase (u, w)) p ∨ ∃ l₁ l₂ : List V, p = l₁ ++ u :: w :: l₂
  | [], _ => Or.inl trivial
  | [_], _ => Or.inl trivial
  | a :: b :: rest, ⟨he, hrest⟩ => by
    by_cases hab : (a, b) = (u, w)
    · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      exact Or.inr ⟨[], rest, rfl⟩
    · rcases isDiWalk_erase_or_split hrest with h' | ⟨l₁, l₂, hl⟩
      · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hab, he⟩, h'⟩
      · exact Or.inr ⟨a :: l₁, l₂, by simp [hl]⟩

lemma list_head_congr {V : Type*} {x y : List V} (hx : x ≠ []) (hy : y ≠ []) (h : x = y) :
    x.head hx = y.head hy := by subst h; rfl

lemma list_getLast_congr {V : Type*} {x y : List V} (hx : x ≠ []) (hy : y ≠ []) (h : x = y) :
    x.getLast hx = y.getLast hy := by subst h; rfl

lemma list_getLast_append_right {V : Type*} (x : List V) {y : List V} (hy : y ≠ [])
    (hxy : x ++ y ≠ [] := List.append_ne_nil_of_right_ne_nil x hy) :
    (x ++ y).getLast hxy = y.getLast hy := by
  simp [hy]

lemma list_head_append_left {V : Type*} {x : List V} (y : List V) (hx : x ≠ [])
    (hxy : x ++ y ≠ [] := List.append_ne_nil_of_left_ne_nil hx y) :
    (x ++ y).head hxy = x.head hx := by
  simp [hx]

lemma exists_nodup_subwalk {V : Type*} [DecidableEq V] {E : Finset (V × V)} :
    ∀ (n : ℕ) (p : List V) (hp : p ≠ []), p.length ≤ n → IsDiWalk E p →
      ∃ (q : List V) (hq : q ≠ []),
        q.Nodup ∧ q.head hq = p.head hp ∧ q.getLast hq = p.getLast hp ∧
        IsDiWalk E q ∧ ∀ v ∈ q, v ∈ p := by
  intro n
  induction n with
  | zero =>
    intro p hp hlen _
    cases p with
    | nil => exact False.elim (hp rfl)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p hp hlen hwalk
    cases p with
    | nil => exact False.elim (hp rfl)
    | cons a rest =>
      cases rest with
      | nil =>
        exact ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a, rfl, rfl, trivial, fun _ h => h⟩
      | cons b rest' =>
        by_cases ha : a ∈ b :: rest'
        · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem ha
          have hwalk' : IsDiWalk E (a :: l₂) := by
            have h1 : IsDiWalk E (l₁ ++ a :: l₂) := hsplit ▸ hwalk.2
            exact isDiWalk_append_right h1
          have hlen' : (a :: l₂).length ≤ n := by
            have hlen_eq : (b :: rest').length = l₁.length + 1 + l₂.length := by
              rw [hsplit, List.length_append, List.length_cons]; omega
            simp only [List.length_cons] at hlen hlen_eq ⊢
            omega
          obtain ⟨q, hq, hqnd, hqhd, hqlast, hqwalk, hqsub⟩ := ih (a :: l₂) (List.cons_ne_nil _ _) hlen' hwalk'
          refine ⟨q, hq, hqnd, ?_, ?_, hqwalk, ?_⟩
          · simpa using hqhd
          · rw [hqlast, List.getLast_cons (List.cons_ne_nil _ _)]
            have hlast_eq : (b :: rest').getLast (List.cons_ne_nil _ _) =
                (a :: l₂).getLast (List.cons_ne_nil _ _) :=
              (list_getLast_congr _ (by simp) hsplit).trans (list_getLast_append_right l₁ (List.cons_ne_nil _ _))
            exact hlast_eq.symm
          · intro v hv
            have hv' := hqsub v hv
            rcases List.mem_cons.mp hv' with rfl | hvl₂
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hsplit ▸ List.mem_append_right l₁ (List.mem_cons_of_mem a hvl₂))
        · have hlen' : (b :: rest').length ≤ n := by simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨q', hq', hq'nd, hq'hd, hq'last, hq'walk, hq'sub⟩ :=
            ih (b :: rest') (List.cons_ne_nil _ _) hlen' hwalk.2
          have ha_not_q' : a ∉ q' := fun h => ha (hq'sub a h)
          have hq'cons : ∃ q'' : List V, q' = b :: q'' := by
            cases q' with
            | nil => exact False.elim (hq' rfl)
            | cons c cs =>
              have hcb : c = b := by simpa using hq'hd
              exact ⟨cs, by rw [hcb]⟩
          obtain ⟨q'', rfl⟩ := hq'cons
          refine ⟨a :: b :: q'', List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_not_q', hq'nd⟩,
            rfl, ?_, ⟨hwalk.1, hq'walk⟩, ?_⟩
          · rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
            exact hq'last
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hq'sub v hv')

def IsDiPath {V : Type*} (E : Finset (V × V)) (S T : Finset V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ (∀ h : p ≠ [], p.head h ∈ S) ∧ (∀ h : p ≠ [], p.getLast h ∈ T) ∧ IsDiWalk E p

def IsDiSep {V : Type*} (E : Finset (V × V)) (S T X : Finset V) : Prop :=
  ∀ p : List V, IsDiPath E S T p → ∃ v ∈ p, v ∈ X

def IsDisjDiPaths {V : Type*} (E : Finset (V × V)) (S T : Finset V) (P : List (List V)) : Prop :=
  (∀ p ∈ P, IsDiPath E S T p) ∧ P.Pairwise (fun p q => ∀ v, v ∈ p → v ∉ q)

lemma list_first_mem_finset {V : Type*} [DecidableEq V] (X : Finset V) :
    ∀ (p : List V), (∃ v ∈ p, v ∈ X) →
      ∃ l₁ x l₂, p = l₁ ++ x :: l₂ ∧ x ∈ X ∧ ∀ v ∈ l₁, v ∉ X
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: rest, hex => by
    by_cases ha : a ∈ X
    · exact ⟨[], a, rest, rfl, ha, fun _ h => by simp at h⟩
    · have hex' : ∃ v ∈ rest, v ∈ X := by
        obtain ⟨v, hv, hvX⟩ := hex
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact False.elim (ha hvX)
        · exact ⟨v, hv', hvX⟩
      obtain ⟨l₁, x, l₂, hsplit, hxX, havoid⟩ := list_first_mem_finset X rest hex'
      refine ⟨a :: l₁, x, l₂, by simp [hsplit], hxX, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ha
      · exact havoid v hv'

lemma list_last_mem_finset {V : Type*} [DecidableEq V] (X : Finset V) :
    ∀ (p : List V), (∃ v ∈ p, v ∈ X) →
      ∃ l₁ x l₂, p = l₁ ++ x :: l₂ ∧ x ∈ X ∧ ∀ v ∈ l₂, v ∉ X := by
  intro p hex
  have hex_rev : ∃ v ∈ p.reverse, v ∈ X := by
    obtain ⟨v, hv, hvX⟩ := hex
    exact ⟨v, List.mem_reverse.mpr hv, hvX⟩
  obtain ⟨r₁, x, r₂, hsplit, hxX, havoid⟩ := list_first_mem_finset X p.reverse hex_rev
  refine ⟨r₂.reverse, x, r₁.reverse, ?_, hxX, fun v hv => havoid v (List.mem_reverse.mp hv)⟩
  have hrev := congrArg List.reverse hsplit
  simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using hrev

lemma disjoint_paths_length_le_sep {V : Type*} [DecidableEq V]
    {E : Finset (V × V)} {S T X : Finset V} {P : List (List V)}
    (hX : IsDiSep E S T X) (hP : IsDisjDiPaths E S T P) :
    P.length ≤ X.card := by
  have hgen : ∀ (L : List (List V)) (Y : Finset V),
      (∀ p ∈ L, ∃ v ∈ p, v ∈ Y) →
      L.Pairwise (fun p q => ∀ v, v ∈ p → v ∉ q) →
      L.length ≤ Y.card := by
    intro L
    induction L with
    | nil => intro _ _ _; simp
    | cons p ps ih =>
      intro Y hhit hpw
      obtain ⟨hp_disj, hps_pw⟩ := List.pairwise_cons.mp hpw
      obtain ⟨v, hvp, hvY⟩ := hhit p List.mem_cons_self
      have hps_hit : ∀ q ∈ ps, ∃ w ∈ q, w ∈ Y.erase v := by
        intro q hq
        obtain ⟨w, hwq, hwY⟩ := hhit q (List.mem_cons_of_mem p hq)
        have hwne : w ≠ v := fun heq => hp_disj q hq v hvp (heq ▸ hwq)
        exact ⟨w, hwq, Finset.mem_erase.mpr ⟨hwne, hwY⟩⟩
      have hle := ih (Y.erase v) hps_hit hps_pw
      rw [Finset.card_erase_of_mem hvY] at hle
      have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨v, hvY⟩
      simp only [List.length_cons]; omega
  exact hgen P X (fun p hp => hX p (hP.1 p hp)) hP.2

/-- Pigeonhole lemma for Goring's glue step: given `k + 1` disjoint paths where at most 1 avoids `X₀`
    (`X₀.card = k`), there is a unique avoiding path `p_av` and every `x ∈ X₀` is hit uniquely. -/
lemma goring_decomp {V : Type*} [DecidableEq V] (X₀ : Finset V) (P : List (List V))
    (hne : ∀ p ∈ P, p ≠ [])
    (hlen : P.length = X₀.card + 1)
    (hpw : P.Pairwise (fun p q => ∀ v, v ∈ p → v ∉ q))
    (hatmost1 : ∀ p ∈ P, ∀ q ∈ P,
      (∀ v ∈ p, v ∉ X₀) → (∀ v ∈ q, v ∉ X₀) → p = q) :
    ∃ p_av ∈ P, (∀ v ∈ p_av, v ∉ X₀) ∧
      (∀ x ∈ X₀, ∃ p ∈ P, x ∈ p ∧ (∀ y ∈ p, y ∈ X₀ → y = x)) ∧
      (∀ p ∈ P, p ≠ p_av → ∃ x ∈ X₀, x ∈ p) := by
  classical
  let Phit := P.filter (fun p => decide (∃ v ∈ p, v ∈ X₀))
  let Pav := P.filter (fun p => decide (∀ v ∈ p, v ∉ X₀))
  have hsum_len_all : ∀ L : List (List V),
      (L.filter (fun p => decide (∃ v ∈ p, v ∈ X₀))).length +
      (L.filter (fun p => decide (∀ v ∈ p, v ∉ X₀))).length = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases h : ∃ v ∈ a, v ∈ X₀
      · have hnot : ¬ (∀ v ∈ a, v ∉ X₀) := by push Not; exact h
        rw [if_pos (decide_eq_true h), if_neg (by simp [hnot])]
        simp only [List.length_cons]
        omega
      · have hall : ∀ v ∈ a, v ∉ X₀ := by push Not at h; exact h
        rw [if_neg (by simp [h]), if_pos (decide_eq_true hall)]
        simp only [List.length_cons]
        omega
  have hsum_len : Phit.length + Pav.length = P.length := hsum_len_all P
  have hPhit_pw : Phit.Pairwise (fun p q => ∀ v, v ∈ p → v ∉ q) :=
    hpw.sublist (List.filter_sublist)
  have hPav_pw : Pav.Pairwise (fun p q => ∀ v, v ∈ p → v ∉ q) :=
    hpw.sublist (List.filter_sublist)
  -- Stronger pigeonhole: ∑_{p ∈ L} (p.toFinset ∩ Y).card <= Y.card, and if each is >= 1 and L.length = Y.card,
  -- then each has card = 1 and every y ∈ Y lies in some p ∈ L!
  have hsum_card_le : ∀ (L : List (List V)) (Y : Finset V),
      L.Pairwise (fun p q => ∀ v, v ∈ p → v ∉ q) →
      (L.map (fun p => (p.toFinset ∩ Y).card)).sum ≤ Y.card ∧
      ((∀ p ∈ L, 1 ≤ (p.toFinset ∩ Y).card) → L.length = Y.card →
        (∀ y ∈ Y, ∃ p ∈ L, y ∈ p ∧ ∀ z ∈ p, z ∈ Y → z = y)) := by
    intro L
    induction L with
    | nil =>
      intro Y _
      refine ⟨by simp, fun _ hlen0 y hyY => ?_⟩
      have h0 : Y.card = 0 := by simpa using hlen0.symm
      rw [Finset.card_eq_zero.mp h0] at hyY
      exact False.elim (Finset.notMem_empty y hyY)
    | cons p ps ih =>
      intro Y hpwL
      obtain ⟨hp_disj, hps_pw⟩ := List.pairwise_cons.mp hpwL
      set Yp := p.toFinset ∩ Y
      set Y' := Y \ Yp
      have hYsplit : Y'.card + Yp.card = Y.card := Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
      have hsame : ∀ q ∈ ps, q.toFinset ∩ Y = q.toFinset ∩ Y' := by
        intro q hq
        ext v
        simp only [Finset.mem_inter, List.mem_toFinset, Y', Yp, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvq, hvY⟩
          refine ⟨hvq, hvY, fun ⟨hvp, _⟩ => hp_disj q hq v hvp hvq⟩
        · rintro ⟨hvq, hvY, _⟩
          exact ⟨hvq, hvY⟩
      have hmap_eq : ps.map (fun q => (q.toFinset ∩ Y).card) = ps.map (fun q => (q.toFinset ∩ Y').card) :=
        List.map_congr_left fun q hq => congrArg Finset.card (hsame q hq)
      obtain ⟨ih_le, ih_eq⟩ := ih Y' hps_pw
      have hlen_le_sum : ∀ (M : List (List V)) (Z : Finset V),
          (∀ q ∈ M, 1 ≤ (q.toFinset ∩ Z).card) → M.length ≤ (M.map (fun q => (q.toFinset ∩ Z).card)).sum := by
        intro M Z
        induction M with
        | nil => intro _; simp
        | cons q qs ihq =>
          intro hqge
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hqge q List.mem_cons_self
          have h2 := ihq (fun r hr => hqge r (List.mem_cons_of_mem q hr))
          omega
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hmap_eq]
        dsimp only [Yp] at hYsplit
        omega
      · intro hge1 hlenY
        have hps_ge1 : ∀ q ∈ ps, 1 ≤ (q.toFinset ∩ Y').card := fun q hq => by
          rw [← hsame q hq]; exact hge1 q (List.mem_cons_of_mem p hq)
        have hps_le_sum : ps.length ≤ (ps.map (fun q => (q.toFinset ∩ Y').card)).sum :=
          hlen_le_sum ps Y' hps_ge1
        have hp_ge1 : 1 ≤ Yp.card := hge1 p List.mem_cons_self
        have hYp_eq1 : Yp.card = 1 := by
          simp only [List.length_cons] at hlenY
          omega
        have hps_len : ps.length = Y'.card := by
          simp only [List.length_cons] at hlenY
          omega
        intro y hyY
        by_cases hyp : y ∈ p
        · refine ⟨p, List.mem_cons_self, hyp, fun z hzp hzY => ?_⟩
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hYp_eq1
          have hy_in : y ∈ Yp := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyp, hyY⟩
          have hz_in : z ∈ Yp := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzp, hzY⟩
          rw [hw, Finset.mem_singleton] at hy_in hz_in
          rw [hz_in, hy_in]
        · have hyY' : y ∈ Y' := Finset.mem_sdiff.mpr ⟨hyY, fun h => hyp (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)⟩
          obtain ⟨q, hqps, hyq, huniq⟩ := ih_eq hps_ge1 hps_len y hyY'
          refine ⟨q, List.mem_cons_of_mem p hqps, hyq, fun z hzq hzY => ?_⟩
          have hzY' : z ∈ Y' := Finset.mem_sdiff.mpr ⟨hzY, fun h => hp_disj q hqps z (List.mem_toFinset.mp (Finset.mem_inter.mp h).1) hzq⟩
          exact huniq z hzq hzY'
  have hPhit_ge1 : ∀ p ∈ Phit, 1 ≤ (p.toFinset ∩ X₀).card := by
    intro p hp
    have hhit : ∃ v ∈ p, v ∈ X₀ := by simpa [Phit] using (List.mem_filter.mp hp).2
    obtain ⟨v, hvp, hvX⟩ := hhit
    exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hvp, hvX⟩⟩
  have hPhit_le : Phit.length ≤ X₀.card := by
    have hsum1 : ∀ (M : List (List V)),
        (∀ p ∈ M, 1 ≤ (p.toFinset ∩ X₀).card) → M.length ≤ (M.map (fun p => (p.toFinset ∩ X₀).card)).sum := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hge
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hge p List.mem_cons_self
        have h2 := ih (fun q hq => hge q (List.mem_cons_of_mem p hq))
        omega
    exact (hsum1 Phit hPhit_ge1).trans (hsum_card_le Phit X₀ hPhit_pw).1
  -- Pav has length <= 1
  have hPav_le1 : Pav.length ≤ 1 := by
    cases hPav : Pav with
    | nil => simp
    | cons p_av rest_av =>
      cases rest_av with
      | nil => simp
      | cons q_av _ =>
        exfalso
        have hp_mem : p_av ∈ Pav := hPav.symm ▸ List.mem_cons_self
        have hq_mem : q_av ∈ Pav := hPav.symm ▸ List.mem_cons_of_mem p_av List.mem_cons_self
        have hpP : p_av ∈ P := (List.mem_filter.mp hp_mem).1
        have hqP : q_av ∈ P := (List.mem_filter.mp hq_mem).1
        have hp_av_avoid : ∀ v ∈ p_av, v ∉ X₀ := of_decide_eq_true (List.mem_filter.mp hp_mem).2
        have hq_av_avoid : ∀ v ∈ q_av, v ∉ X₀ := of_decide_eq_true (List.mem_filter.mp hq_mem).2
        have heq := hatmost1 p_av hpP q_av hqP hp_av_avoid hq_av_avoid
        have hpw_cons := List.pairwise_cons.mp (hPav ▸ hPav_pw)
        have hdisj := hpw_cons.1 q_av List.mem_cons_self
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil p_av (hne p_av hpP)
        exact hdisj v hv (heq ▸ hv)
  have hPhit_eq : Phit.length = X₀.card := by omega
  have hPav_eq1 : Pav.length = 1 := by omega
  obtain ⟨p_av, rest_av, hPav_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < Pav.length))
  have hp_av_in : p_av ∈ Pav := hPav_eq.symm ▸ List.mem_cons_self
  have hp_av_mem : p_av ∈ P := (List.mem_filter.mp hp_av_in).1
  have hp_av_avoid : ∀ v ∈ p_av, v ∉ X₀ := of_decide_eq_true (List.mem_filter.mp hp_av_in).2
  refine ⟨p_av, hp_av_mem, hp_av_avoid, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hpPhit, hxp, huniq⟩ := (hsum_card_le Phit X₀ hPhit_pw).2 hPhit_ge1 hPhit_eq x hx
    exact ⟨p, (List.mem_filter.mp hpPhit).1, hxp, huniq⟩
  · intro p hpP hpne
    by_contra hno
    push Not at hno
    exact hpne (hatmost1 p hpP p_av hp_av_mem (fun v hvp hvX => hno v hvX hvp) hp_av_avoid)

/-- Directed Vertex Menger's Theorem (Goring 2000 short proof by induction on `E.card`). -/
theorem menger_vertex {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (E : Finset (V × V)), E.card ≤ m → ∀ (S T : Finset V),
      ∃ (X : Finset V) (P : List (List V)),
        IsDiSep E S T X ∧ IsDisjDiPaths E S T P ∧ P.length = X.card := by
  intro m
  induction m with
  | zero =>
    intro E hE S T
    have hE0 : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
    subst hE0
    refine ⟨S ∩ T, (S ∩ T).toList.map (fun v => [v]), ?_, ?_, ?_⟩
    · intro p ⟨hpne, _, hhd, hlast, hwalk⟩
      cases p with
      | nil => exact False.elim (hpne rfl)
      | cons a rest =>
        cases rest with
        | nil =>
          exact ⟨a, List.mem_cons_self, Finset.mem_inter.mpr ⟨hhd hpne, hlast hpne⟩⟩
        | cons b _ =>
          exact False.elim (Finset.notMem_empty (a, b) hwalk.1)
    · constructor
      · intro p hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        have hvST := Finset.mem_inter.mp (Finset.mem_toList.mp hv)
        exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, fun _ => hvST.1, fun _ => hvST.2, trivial⟩
      · have hnd : (S ∩ T).toList.Nodup := Finset.nodup_toList _
        have hpw : ∀ L : List V, L.Nodup →
            (L.map (fun v => [v])).Pairwise (fun p q => ∀ w, w ∈ p → w ∉ q) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a as ih =>
            intro hnd'
            obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd'
            rw [List.map_cons, List.pairwise_cons]
            refine ⟨?_, ih has⟩
            intro q hq w hwa hwq
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
            rw [List.mem_singleton] at hwa hwq
            subst hwa; subst hwq
            exact ha hb
        exact hpw _ hnd
    · rw [List.length_map, Finset.length_toList]
  | succ m ih =>
    intro E hE S T
    by_cases hEe : E = ∅
    · exact ih E (by simp [hEe]) S T
    · obtain ⟨⟨u, w⟩, huw⟩ := Finset.nonempty_iff_ne_empty.mpr hEe
      set E' := E.erase (u, w)
      have hE'sub : E' ⊆ E := Finset.erase_subset _ _
      have hE'card : E'.card ≤ m := by
        dsimp only [E']
        rw [Finset.card_erase_of_mem huw]
        omega
      -- Handle self-loop u = w trivially
      by_cases huw_eq : u = w
      · subst huw_eq
        obtain ⟨X, P, hX, hP, hlen⟩ := ih E' hE'card S T
        refine ⟨X, P, ?_, ⟨fun p hp => ?_, hP.2⟩, hlen⟩
        · intro p ⟨hpne, hpnd, hhd, hlast, hwalk⟩
          apply hX p ⟨hpne, hpnd, hhd, hlast, ?_⟩
          rcases isDiWalk_erase_or_split (u := u) (w := u) hwalk with h' | ⟨l₁, l₂, hsplit⟩
          · exact h'
          · exfalso
            rw [hsplit, List.nodup_append] at hpnd
            exact (List.nodup_cons.mp hpnd.2.1).1 List.mem_cons_self
        · obtain ⟨hpne, hpnd, hhd, hlast, hwalk⟩ := hP.1 p hp
          exact ⟨hpne, hpnd, hhd, hlast, isDiWalk_mono hE'sub hwalk⟩
      -- u ≠ w
      obtain ⟨X₀, P₀, hX₀, hP₀, hlen₀⟩ := ih E' hE'card S T
      set k := X₀.card
      -- Case 1: there exists an S-T separator X in E of size ≤ k
      by_cases hsmall : ∃ X : Finset V, IsDiSep E S T X ∧ X.card ≤ k
      · obtain ⟨X, hX, hXle⟩ := hsmall
        have hP₀E : IsDisjDiPaths E S T P₀ :=
          ⟨fun p hp =>
            let ⟨h1, h2, h3, h4, h5⟩ := hP₀.1 p hp
            ⟨h1, h2, h3, h4, isDiWalk_mono hE'sub h5⟩, hP₀.2⟩
        have hge : P₀.length ≤ X.card := disjoint_paths_length_le_sep hX hP₀E
        exact ⟨X, P₀, hX, hP₀E, by omega⟩
      -- Case 2: every S-T separator in E has size ≥ k + 1
      push Not at hsmall
      -- Subproblem 1: (E', S, insert u T)
      obtain ⟨Y₁, P₁_all, hY₁, hP₁_all, hlen₁⟩ := ih E' hE'card S (insert u T)
      have hY₁_sepE : IsDiSep E S T Y₁ := by
        intro p ⟨hpne, hpnd, hhd, hlast, hwalk⟩
        rcases isDiWalk_erase_or_split (u := u) (w := w) hwalk with hwalk' | ⟨l₁, l₂, hsplit⟩
        · exact hY₁ p ⟨hpne, hpnd, hhd, fun h => Finset.mem_insert_of_mem (hlast h), hwalk'⟩
        · -- Prefix l₁ ++ [u] avoids (u, w) because p is Nodup
          have hpref_ne : l₁ ++ [u] ≠ [] := List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil _ _)
          have hpref_nd : (l₁ ++ [u]).Nodup := by
            have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
            exact (List.nodup_append.mp (h1 ▸ hpnd)).1
          have hpref_walkE : IsDiWalk E (l₁ ++ [u]) := by
            have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
            exact isDiWalk_append_left (h1 ▸ hwalk)
          have hpref_walkE' : IsDiWalk E' (l₁ ++ [u]) := by
            rcases isDiWalk_erase_or_split (u := u) (w := w) hpref_walkE with h' | ⟨a₁, a₂, ha⟩
            · exact h'
            · exfalso
              have hlen_eq : (l₁ ++ [u]).length = a₁.length + 2 + a₂.length := by
                rw [ha, List.length_append, List.length_cons, List.length_cons]; omega
              -- u appears before the last position in l₁ ++ [u], contradicting hpref_nd
              have hlast_u : (a₁ ++ u :: w :: a₂).getLast (by simp) = u :=
                (list_getLast_congr (by simp) hpref_ne ha.symm).trans (by simp)
              have ha2_ne : a₂ ≠ [] := by
                intro hnil
                subst hnil
                have hgl : (a₁ ++ [u, w]).getLast (by simp) = w := by
                  rw [list_getLast_append_right a₁ (List.cons_ne_nil _ _)]
                  simp
                rw [hgl] at hlast_u
                exact huw_eq hlast_u.symm
              -- u ∈ a₁ ++ [u] and u ∈ w :: a₂ (specifically last element of a₂ is u)
              have hu_in_a2 : u ∈ a₂ := by
                have hgl : (a₁ ++ u :: w :: a₂).getLast (by simp) = a₂.getLast ha2_ne := by
                  rw [list_getLast_append_right a₁ (List.cons_ne_nil _ _),
                    List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons ha2_ne]
                rw [hgl] at hlast_u
                rw [← hlast_u]
                exact List.getLast_mem ha2_ne
              have hnd' := List.nodup_append.mp (ha ▸ hpref_nd)
              exact (List.nodup_cons.mp hnd'.2.1).1 (List.mem_cons_of_mem w hu_in_a2)
          have hpref_hd : ∀ h, (l₁ ++ [u]).head h ∈ S := by
            intro h
            have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
            have hhd_eq : (l₁ ++ [u]).head h = p.head hpne :=
              (List.head_append_of_ne_nil h).symm.trans (list_head_congr (by simp) hpne h1.symm)
            rw [hhd_eq]; exact hhd hpne
          have hpref_last : ∀ h, (l₁ ++ [u]).getLast h ∈ insert u T := fun _ => by
            simp [Finset.mem_insert_self]
          obtain ⟨v, hvpref, hvY₁⟩ := hY₁ (l₁ ++ [u]) ⟨hpref_ne, hpref_nd, hpref_hd, hpref_last, hpref_walkE'⟩
          refine ⟨v, ?_, hvY₁⟩
          have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
          rw [h1]; exact List.mem_append_left _ hvpref
      have hP₁_ge : k + 1 ≤ P₁_all.length := by
        have := hsmall Y₁ hY₁_sepE; omega
      set P₁ := P₁_all.take (k + 1)
      have hP₁_len : P₁.length = k + 1 := by rw [List.length_take]; exact min_eq_left hP₁_ge
      have hP₁_paths : IsDisjDiPaths E' S (insert u T) P₁ :=
        ⟨fun p hp => hP₁_all.1 p (List.mem_of_mem_take hp),
         hP₁_all.2.sublist (List.take_sublist _ _)⟩
      -- Subproblem 2: (E', insert w S, T)
      obtain ⟨Y₂, P₂_all, hY₂, hP₂_all, hlen₂⟩ := ih E' hE'card (insert w S) T
      have hY₂_sepE : IsDiSep E S T Y₂ := by
        intro p ⟨hpne, hpnd, hhd, hlast, hwalk⟩
        rcases isDiWalk_erase_or_split (u := u) (w := w) hwalk with hwalk' | ⟨l₁, l₂, hsplit⟩
        · exact hY₂ p ⟨hpne, hpnd, fun h => Finset.mem_insert_of_mem (hhd h), hlast, hwalk'⟩
        · -- Suffix w :: l₂ avoids (u, w) because p is Nodup
          have hsuff_ne : w :: l₂ ≠ [] := List.cons_ne_nil _ _
          have hsuff_nd : (w :: l₂).Nodup := by
            have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
            exact (List.nodup_append.mp (h1 ▸ hpnd)).2.1
          have hsuff_walkE : IsDiWalk E (w :: l₂) := by
            have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
            exact isDiWalk_append_right (h1 ▸ hwalk)
          have hsuff_walkE' : IsDiWalk E' (w :: l₂) := by
            rcases isDiWalk_erase_or_split (u := u) (w := w) hsuff_walkE with h' | ⟨a₁, a₂, ha⟩
            · exact h'
            · exfalso
              have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
              have hdisj := (List.nodup_append.mp (h1 ▸ hpnd)).2.2 u (List.mem_append_right l₁ List.mem_cons_self)
              have hu_in : u ∈ w :: l₂ := ha ▸ List.mem_append_right a₁ List.mem_cons_self
              exact hdisj u hu_in rfl
          have hsuff_hd : ∀ h, (w :: l₂).head h ∈ insert w S := fun _ => by simp
          have hsuff_last : ∀ h, (w :: l₂).getLast h ∈ T := by
            intro h
            have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
            have hlast_eq : (w :: l₂).getLast h = p.getLast hpne :=
              (list_getLast_append_right (l₁ ++ [u]) h).symm.trans (list_getLast_congr (by simp) hpne h1.symm)
            rw [hlast_eq]; exact hlast hpne
          obtain ⟨v, hvsuff, hvY₂⟩ := hY₂ (w :: l₂) ⟨hsuff_ne, hsuff_nd, hsuff_hd, hsuff_last, hsuff_walkE'⟩
          refine ⟨v, ?_, hvY₂⟩
          have h1 : p = (l₁ ++ [u]) ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
          rw [h1]; exact List.mem_append_right _ hvsuff
      have hP₂_ge : k + 1 ≤ P₂_all.length := by
        have := hsmall Y₂ hY₂_sepE; omega
      set P₂ := P₂_all.take (k + 1)
      have hP₂_len : P₂.length = k + 1 := by rw [List.length_take]; exact min_eq_left hP₂_ge
      have hP₂_paths : IsDisjDiPaths E' (insert w S) T P₂ :=
        ⟨fun p hp => hP₂_all.1 p (List.mem_of_mem_take hp),
         hP₂_all.2.sublist (List.take_sublist _ _)⟩
      -- Apply goring_decomp to P₁ and P₂!
      have hP₁_atmost1 : ∀ p ∈ P₁, ∀ q ∈ P₁,
          (∀ v ∈ p, v ∉ X₀) → (∀ v ∈ q, v ∉ X₀) → p = q := by
        intro p hp q hq hpav hqav
        have hp_last_u : p.getLast (hP₁_paths.1 p hp).1 = u := by
          rcases Finset.mem_insert.mp ((hP₁_paths.1 p hp).2.2.2.1 (hP₁_paths.1 p hp).1) with hu | hT
          · exact hu
          · exfalso
            obtain ⟨v, hvp, hvX⟩ := hX₀ p ⟨(hP₁_paths.1 p hp).1, (hP₁_paths.1 p hp).2.1,
              (hP₁_paths.1 p hp).2.2.1, fun _ => hT, (hP₁_paths.1 p hp).2.2.2.2⟩
            exact hpav v hvp hvX
        have hq_last_u : q.getLast (hP₁_paths.1 q hq).1 = u := by
          rcases Finset.mem_insert.mp ((hP₁_paths.1 q hq).2.2.2.1 (hP₁_paths.1 q hq).1) with hu | hT
          · exact hu
          · exfalso
            obtain ⟨v, hvq, hvX⟩ := hX₀ q ⟨(hP₁_paths.1 q hq).1, (hP₁_paths.1 q hq).2.1,
              (hP₁_paths.1 q hq).2.2.1, fun _ => hT, (hP₁_paths.1 q hq).2.2.2.2⟩
            exact hqav v hvq hvX
        have hup : u ∈ p := hp_last_u ▸ List.getLast_mem (hP₁_paths.1 p hp).1
        have huq : u ∈ q := hq_last_u ▸ List.getLast_mem (hP₁_paths.1 q hq).1
        -- Two distinct entries in P₁ are disjoint
        by_contra hne
        have hpw_disj : ∀ L : List (List V), L.Pairwise (fun a b => ∀ v, v ∈ a → v ∉ b) →
            ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ v, v ∈ a → v ∉ b := by
          intro L
          induction L with
          | nil => intro _ _ ha; simp at ha
          | cons c cs ihL =>
            intro hpwL a ha b hb hab v hva hvb
            obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hpwL
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · exact hab rfl
            · exact hc b hb' v hva hvb
            · exact hc a ha' v hvb hva
            · exact ihL hcs a ha' b hb' hab v hva hvb
        exact hpw_disj P₁ hP₁_paths.2 p hp q hq hne u hup huq
      have hP₂_atmost1 : ∀ p ∈ P₂, ∀ q ∈ P₂,
          (∀ v ∈ p, v ∉ X₀) → (∀ v ∈ q, v ∉ X₀) → p = q := by
        intro p hp q hq hpav hqav
        have hp_hd_w : p.head (hP₂_paths.1 p hp).1 = w := by
          rcases Finset.mem_insert.mp ((hP₂_paths.1 p hp).2.2.1 (hP₂_paths.1 p hp).1) with hw | hS
          · exact hw
          · exfalso
            obtain ⟨v, hvp, hvX⟩ := hX₀ p ⟨(hP₂_paths.1 p hp).1, (hP₂_paths.1 p hp).2.1,
              fun _ => hS, (hP₂_paths.1 p hp).2.2.2.1, (hP₂_paths.1 p hp).2.2.2.2⟩
            exact hpav v hvp hvX
        have hq_hd_w : q.head (hP₂_paths.1 q hq).1 = w := by
          rcases Finset.mem_insert.mp ((hP₂_paths.1 q hq).2.2.1 (hP₂_paths.1 q hq).1) with hw | hS
          · exact hw
          · exfalso
            obtain ⟨v, hvq, hvX⟩ := hX₀ q ⟨(hP₂_paths.1 q hq).1, (hP₂_paths.1 q hq).2.1,
              fun _ => hS, (hP₂_paths.1 q hq).2.2.2.1, (hP₂_paths.1 q hq).2.2.2.2⟩
            exact hqav v hvq hvX
        have hwp : w ∈ p := hp_hd_w ▸ List.head_mem (hP₂_paths.1 p hp).1
        have hwq : w ∈ q := hq_hd_w ▸ List.head_mem (hP₂_paths.1 q hq).1
        by_contra hne
        have hpw_disj : ∀ L : List (List V), L.Pairwise (fun a b => ∀ v, v ∈ a → v ∉ b) →
            ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ v, v ∈ a → v ∉ b := by
          intro L
          induction L with
          | nil => intro _ _ ha; simp at ha
          | cons c cs ihL =>
            intro hpwL a ha b hb hab v hva hvb
            obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hpwL
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · exact hab rfl
            · exact hc b hb' v hva hvb
            · exact hc a ha' v hvb hva
            · exact ihL hcs a ha' b hb' hab v hva hvb
        exact hpw_disj P₂ hP₂_paths.2 p hp q hq hne w hwp hwq
      obtain ⟨p_u, hp_u_mem, hp_u_av, hP₁_hit, _⟩ :=
        goring_decomp X₀ P₁ (fun p hp => (hP₁_paths.1 p hp).1) hP₁_len hP₁_paths.2 hP₁_atmost1
      obtain ⟨q_w, hq_w_mem, hq_w_av, hP₂_hit, _⟩ :=
        goring_decomp X₀ P₂ (fun p hp => (hP₂_paths.1 p hp).1) hP₂_len hP₂_paths.2 hP₂_atmost1
      have hp_u_last : ∀ h, p_u.getLast h = u := fun h => by
        rcases Finset.mem_insert.mp ((hP₁_paths.1 p_u hp_u_mem).2.2.2.1 h) with hu | hT
        · exact hu
        · exfalso
          obtain ⟨v, hvp, hvX⟩ := hX₀ p_u ⟨h, (hP₁_paths.1 p_u hp_u_mem).2.1,
            (hP₁_paths.1 p_u hp_u_mem).2.2.1, fun _ => hT, (hP₁_paths.1 p_u hp_u_mem).2.2.2.2⟩
          exact hp_u_av v hvp hvX
      have hq_w_hd : ∀ h, q_w.head h = w := fun h => by
        rcases Finset.mem_insert.mp ((hP₂_paths.1 q_w hq_w_mem).2.2.1 h) with hw | hS
        · exact hw
        · exfalso
          obtain ⟨v, hvq, hvX⟩ := hX₀ q_w ⟨h, (hP₂_paths.1 q_w hq_w_mem).2.1,
            fun _ => hS, (hP₂_paths.1 q_w hq_w_mem).2.2.2.1, (hP₂_paths.1 q_w hq_w_mem).2.2.2.2⟩
          exact hq_w_av v hvq hvX
      have hu_not_X₀ : u ∉ X₀ := hp_u_av u (hp_u_last (hP₁_paths.1 p_u hp_u_mem).1 ▸ List.getLast_mem _)
      -- Key no-crossing lemma: no E'-walk from S avoiding X₀ can meet an E'-walk to T avoiding X₀
      have hno_cross : ∀ (a b : List V),
          a ≠ [] → (∀ h, a.head h ∈ S) → IsDiWalk E' a → (∀ v ∈ a, v ∉ X₀) →
          b ≠ [] → (∀ h, b.getLast h ∈ T) → IsDiWalk E' b → (∀ v ∈ b, v ∉ X₀) →
          ∀ v, v ∈ a → v ∉ b := by
        intro a b hane hahd hawalk haav hbne hblast hbwalk hbav v hva hvb
        obtain ⟨a₁, a₂, ha_sp⟩ := List.append_of_mem hva
        obtain ⟨b₁, b₂, hb_sp⟩ := List.append_of_mem hvb
        set walk := a₁ ++ v :: b₂
        have hw_ne : walk ≠ [] := by simp [walk]
        have hw_walk : IsDiWalk E' walk :=
          isDiWalk_append_mid (isDiWalk_append_left (show IsDiWalk E' ((a₁ ++ [v]) ++ a₂) by simpa [List.append_assoc, ← ha_sp] using hawalk))
            (isDiWalk_append_right (hb_sp ▸ hbwalk))
        have hw_hd : walk.head hw_ne ∈ S := by
          have h1 : (a₁ ++ [v]).head (by simp) = a.head hane := by
            have : a = (a₁ ++ [v]) ++ a₂ := by simpa [List.append_assoc] using ha_sp
            exact (List.head_append_of_ne_nil (by simp)).symm.trans (list_head_congr (by simp) hane this.symm)
          have h2 : walk.head hw_ne = (a₁ ++ [v]).head (by simp) := by
            have : walk = (a₁ ++ [v]) ++ b₂ := by simp [walk, List.append_assoc]
            exact (list_head_congr hw_ne (by simp) this).trans (List.head_append_of_ne_nil (by simp))
          rw [h2, h1]; exact hahd hane
        have hw_last : walk.getLast hw_ne ∈ T := by
          have h1 : (v :: b₂).getLast (List.cons_ne_nil _ _) = b.getLast hbne :=
            (list_getLast_append_right b₁ (List.cons_ne_nil _ _)).symm.trans (list_getLast_congr (by simp) hbne hb_sp.symm)
          have h2 : walk.getLast hw_ne = (v :: b₂).getLast (List.cons_ne_nil _ _) :=
            list_getLast_append_right a₁ (List.cons_ne_nil _ _)
          rw [h2, h1]; exact hblast hbne
        have hw_av : ∀ z ∈ walk, z ∉ X₀ := by
          intro z hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact haav z (ha_sp ▸ List.mem_append_left _ hz1)
          · exact hbav z (hb_sp ▸ List.mem_append_right _ hz2)
        obtain ⟨q, hqne, hqnd, hqhd, hqlast, hqwalk, hqsub⟩ :=
          exists_nodup_subwalk walk.length walk hw_ne (le_refl _) hw_walk
        obtain ⟨z, hzq, hzX⟩ := hX₀ q ⟨hqne, hqnd, fun _ => hqhd ▸ hw_hd, fun _ => hqlast ▸ hw_last, hqwalk⟩
        exact hw_av z (hqsub z hzq) hzX
      -- Construct front a_x (before x) and suffix b_x (after x) for every x ∈ X₀
      have hex_pref : ∀ x ∈ X₀, ∃ p ∈ P₁, (∀ y ∈ p, y ∈ X₀ → y = x) ∧ ∃ a₁ a₂ : List V,
          p = a₁ ++ x :: a₂ ∧ ∀ v ∈ a₁, v ∉ X₀ := by
        intro x hx
        obtain ⟨p, hpP₁, hxp, huniq⟩ := hP₁_hit x hx
        obtain ⟨a₁, a₂, hsp⟩ := List.append_of_mem hxp
        refine ⟨p, hpP₁, huniq, a₁, a₂, hsp, fun v hva₁ hvX => ?_⟩
        have hvx : v = x := huniq v (hsp ▸ List.mem_append_left _ hva₁) hvX
        subst hvx
        have hnd := List.nodup_append.mp (hsp ▸ (hP₁_paths.1 p hpP₁).2.1)
        exact hnd.2.2 v hva₁ v List.mem_cons_self rfl
      have hex_suff : ∀ x ∈ X₀, ∃ q ∈ P₂, (∀ y ∈ q, y ∈ X₀ → y = x) ∧ ∃ b₁ b₂ : List V,
          q = b₁ ++ x :: b₂ ∧ ∀ v ∈ b₂, v ∉ X₀ := by
        intro x hx
        obtain ⟨q, hqP₂, hxq, huniq⟩ := hP₂_hit x hx
        obtain ⟨b₁, b₂, hsp⟩ := List.append_of_mem hxq
        refine ⟨q, hqP₂, huniq, b₁, b₂, hsp, fun v hvb₂ hvX => ?_⟩
        have hvx : v = x := huniq v (hsp ▸ List.mem_append_right _ (List.mem_cons_of_mem x hvb₂)) hvX
        subst hvx
        have hnd := List.nodup_append.mp (hsp ▸ (hP₂_paths.1 q hqP₂).2.1)
        exact (List.nodup_cons.mp hnd.2.1).1 hvb₂
      choose p_of hp_of_mem hp_of_uniq a₁_of a₂_of ha_split ha_av using hex_pref
      choose q_of hq_of_mem hq_of_uniq b₁_of b₂_of hb_split hb_av using hex_suff
      let c_of : ∀ x : V, x ∈ X₀ → List V := fun x hx => a₁_of x hx ++ x :: b₂_of x hx
      let c_star : List V := p_u ++ q_w
      -- Build new list of k + 1 paths: c_star :: (X₀.attach.toList.map ...)
      let P_new : List (List V) := c_star :: X₀.attach.toList.map (fun x => c_of x.1 x.2)
      -- Helper: pairwise disjointness in P₁ and P₂
      have hdisj_P₁ : ∀ p ∈ P₁, ∀ q ∈ P₁, p ≠ q → ∀ v, v ∈ p → v ∉ q := by
        have hgen : ∀ L : List (List V), L.Pairwise (fun a b => ∀ v, v ∈ a → v ∉ b) →
            ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ v, v ∈ a → v ∉ b := by
          intro L; induction L with
          | nil => intro _ _ ha; simp at ha
          | cons c cs ihL =>
            intro hpwL a ha b hb hab v hva hvb
            obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hpwL
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · exact hab rfl
            · exact hc b hb' v hva hvb
            · exact hc a ha' v hvb hva
            · exact ihL hcs a ha' b hb' hab v hva hvb
        exact hgen P₁ hP₁_paths.2
      have hdisj_P₂ : ∀ p ∈ P₂, ∀ q ∈ P₂, p ≠ q → ∀ v, v ∈ p → v ∉ q := by
        have hgen : ∀ L : List (List V), L.Pairwise (fun a b => ∀ v, v ∈ a → v ∉ b) →
            ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ v, v ∈ a → v ∉ b := by
          intro L; induction L with
          | nil => intro _ _ ha; simp at ha
          | cons c cs ihL =>
            intro hpwL a ha b hb hab v hva hvb
            obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hpwL
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · exact hab rfl
            · exact hc b hb' v hva hvb
            · exact hc a ha' v hvb hva
            · exact ihL hcs a ha' b hb' hab v hva hvb
        exact hgen P₂ hP₂_paths.2
      -- Helper: a₁_of x hx (if nonempty) avoids b₂_of y hy and q_w; p_u avoids b₂_of y hy and q_w
      have ha₁_props : ∀ x (hx : x ∈ X₀), a₁_of x hx ≠ [] →
          (∀ h, (a₁_of x hx).head h ∈ S) ∧ IsDiWalk E' (a₁_of x hx) ∧ (∀ v ∈ a₁_of x hx, v ∉ X₀) := by
        intro x hx hne
        have hp := hP₁_paths.1 (p_of x hx) (hp_of_mem x hx)
        refine ⟨fun h => ?_, isDiWalk_append_left (ha_split x hx ▸ hp.2.2.2.2), ha_av x hx⟩
        have heq : (a₁_of x hx).head h = (p_of x hx).head hp.1 :=
          (List.head_append_of_ne_nil h).symm.trans (list_head_congr (by simp [h]) hp.1 (ha_split x hx).symm)
        rw [heq]; exact hp.2.2.1 hp.1
      have hb₂_props : ∀ x (hx : x ∈ X₀), b₂_of x hx ≠ [] →
          (∀ h, (b₂_of x hx).getLast h ∈ T) ∧ IsDiWalk E' (b₂_of x hx) ∧ (∀ v ∈ b₂_of x hx, v ∉ X₀) := by
        intro x hx hne
        have hq := hP₂_paths.1 (q_of x hx) (hq_of_mem x hx)
        refine ⟨fun h => ?_, isDiWalk_append_right (show IsDiWalk E' ((b₁_of x hx ++ [x]) ++ b₂_of x hx) by
          simpa [List.append_assoc, ← hb_split x hx] using hq.2.2.2.2), hb_av x hx⟩
        have heq : (b₂_of x hx).getLast h = (q_of x hx).getLast hq.1 := by
          have : q_of x hx = (b₁_of x hx ++ [x]) ++ b₂_of x hx := by simpa [List.append_assoc] using hb_split x hx
          exact (list_getLast_append_right (b₁_of x hx ++ [x]) h).symm.trans (list_getLast_congr (by simp [h]) hq.1 this.symm)
        rw [heq]; exact hq.2.2.2.1 hq.1
      have ha₁_disj_b₂ : ∀ x (hx : x ∈ X₀) y (hy : y ∈ X₀) v, v ∈ a₁_of x hx → v ∉ b₂_of y hy := by
        intro x hx y hy v hva hvb
        have hane : a₁_of x hx ≠ [] := List.ne_nil_of_mem hva
        have hbne : b₂_of y hy ≠ [] := List.ne_nil_of_mem hvb
        have ⟨hahd, hawalk, haav⟩ := ha₁_props x hx hane
        have ⟨hblast, hbwalk, hbav⟩ := hb₂_props y hy hbne
        exact hno_cross _ _ hane hahd hawalk haav hbne hblast hbwalk hbav v hva hvb
      have hpu_disj_b₂ : ∀ y (hy : y ∈ X₀) v, v ∈ p_u → v ∉ b₂_of y hy := by
        intro y hy v hva hvb
        have hbne : b₂_of y hy ≠ [] := List.ne_nil_of_mem hvb
        have hp := hP₁_paths.1 p_u hp_u_mem
        have ⟨hblast, hbwalk, hbav⟩ := hb₂_props y hy hbne
        exact hno_cross _ _ hp.1 hp.2.2.1 hp.2.2.2.2 hp_u_av hbne hblast hbwalk hbav v hva hvb
      have ha₁_disj_qw : ∀ x (hx : x ∈ X₀) v, v ∈ a₁_of x hx → v ∉ q_w := by
        intro x hx v hva hvb
        have hane : a₁_of x hx ≠ [] := List.ne_nil_of_mem hva
        have ⟨hahd, hawalk, haav⟩ := ha₁_props x hx hane
        have hq := hP₂_paths.1 q_w hq_w_mem
        exact hno_cross _ _ hane hahd hawalk haav hq.1 hq.2.2.2.1 hq.2.2.2.2 hq_w_av v hva hvb
      have hpu_disj_qw : ∀ v, v ∈ p_u → v ∉ q_w := by
        have hp := hP₁_paths.1 p_u hp_u_mem
        have hq := hP₂_paths.1 q_w hq_w_mem
        exact hno_cross _ _ hp.1 hp.2.2.1 hp.2.2.2.2 hp_u_av hq.1 hq.2.2.2.1 hq.2.2.2.2 hq_w_av
      -- Verify c_star is a valid E-path from S to T
      have hc_star_path : IsDiPath E S T c_star := by
        have hp := hP₁_paths.1 p_u hp_u_mem
        have hq := hP₂_paths.1 q_w hq_w_mem
        have hne : c_star ≠ [] := List.append_ne_nil_of_left_ne_nil hp.1 q_w
        have hnd : c_star.Nodup := List.nodup_append.mpr ⟨hp.2.1, hq.2.1, fun a ha b hb heq => hpu_disj_qw a ha (heq ▸ hb)⟩
        have hhd : ∀ h, c_star.head h ∈ S := fun h => by
          rw [list_head_append_left q_w hp.1 h]
          exact hp.2.2.1 hp.1
        have hlast : ∀ h, c_star.getLast h ∈ T := fun h => by
          rw [list_getLast_append_right p_u hq.1 h]
          exact hq.2.2.2.1 hq.1
        have hwalk : IsDiWalk E c_star := by
          obtain ⟨q_tail, hq_eq⟩ : ∃ qt, q_w = w :: qt := by
            cases q_w with
            | nil => exact False.elim (hq.1 rfl)
            | cons z zs =>
              have hzw : z = w := by simpa using hq_w_hd (List.cons_ne_nil _ _)
              exact ⟨zs, by rw [hzw]⟩
          rw [show c_star = p_u ++ w :: q_tail by simp [c_star, hq_eq]]
          exact isDiWalk_append_edge huw hp.1 hp_u_last
            (isDiWalk_mono hE'sub hp.2.2.2.2) (isDiWalk_mono hE'sub (hq_eq ▸ hq.2.2.2.2))
        exact ⟨hne, hnd, hhd, hlast, hwalk⟩
      -- Verify each c_of x hx is a valid E-path from S to T
      have hc_of_path : ∀ x (hx : x ∈ X₀), IsDiPath E S T (c_of x hx) := by
        intro x hx
        have hp := hP₁_paths.1 (p_of x hx) (hp_of_mem x hx)
        have hq := hP₂_paths.1 (q_of x hx) (hq_of_mem x hx)
        have hne : c_of x hx ≠ [] := by simp [c_of]
        have ha₁_nd : (a₁_of x hx).Nodup := (List.nodup_append.mp (ha_split x hx ▸ hp.2.1)).1
        have hxb₂_nd : (x :: b₂_of x hx).Nodup := (List.nodup_append.mp (hb_split x hx ▸ hq.2.1)).2.1
        have hnd : (c_of x hx).Nodup := by
          refine List.nodup_append.mpr ⟨ha₁_nd, hxb₂_nd, fun a ha b hb heq => ?_⟩
          subst heq
          rcases List.mem_cons.mp hb with hax | hb'
          · exact ha_av x hx a ha (hax ▸ hx)
          · exact ha₁_disj_b₂ x hx x hx a ha hb'
        have hhd : ∀ h, (c_of x hx).head h ∈ S := fun h => by
          have h1 : (c_of x hx).head h = (p_of x hx).head hp.1 := by
            cases ha1 : a₁_of x hx with
            | nil =>
              have hsp := ha_split x hx
              rw [ha1, List.nil_append] at hsp
              simp [c_of, ha1, hsp]
            | cons a as =>
              have hsp := ha_split x hx
              rw [ha1] at hsp
              simp [c_of, ha1, hsp]
          rw [h1]; exact hp.2.2.1 hp.1
        have hlast : ∀ h, (c_of x hx).getLast h ∈ T := fun h => by
          have h1 : (c_of x hx).getLast h = (q_of x hx).getLast hq.1 := by
            have hgl1 : (c_of x hx).getLast h = (x :: b₂_of x hx).getLast (List.cons_ne_nil _ _) :=
              list_getLast_append_right (a₁_of x hx) (List.cons_ne_nil _ _) h
            have hgl2 : (q_of x hx).getLast hq.1 = (x :: b₂_of x hx).getLast (List.cons_ne_nil _ _) :=
              (list_getLast_congr hq.1 (by simp) (hb_split x hx)).trans
                (list_getLast_append_right (b₁_of x hx) (List.cons_ne_nil _ _))
            rw [hgl1, hgl2]
          rw [h1]; exact hq.2.2.2.1 hq.1
        have hwalk : IsDiWalk E (c_of x hx) := by
          have h1 : IsDiWalk E' (a₁_of x hx ++ [x]) :=
            isDiWalk_append_left (show IsDiWalk E' ((a₁_of x hx ++ [x]) ++ a₂_of x hx) by
              simpa [List.append_assoc, ← ha_split x hx] using hp.2.2.2.2)
          have h2 : IsDiWalk E' (x :: b₂_of x hx) := isDiWalk_append_right (hb_split x hx ▸ hq.2.2.2.2)
          exact isDiWalk_mono hE'sub (isDiWalk_append_mid h1 h2)
        exact ⟨hne, hnd, hhd, hlast, hwalk⟩
      -- Verify pairwise disjointness of P_new
      have hc_star_disj : ∀ x (hx : x ∈ X₀) v, v ∈ c_star → v ∉ c_of x hx := by
        intro x hx v hv1 hv2
        have hp_ne : p_u ≠ p_of x hx := fun heq => hp_u_av x (heq ▸ (ha_split x hx ▸ List.mem_append_right _ List.mem_cons_self)) hx
        have hq_ne : q_w ≠ q_of x hx := fun heq => hq_w_av x (heq ▸ (hb_split x hx ▸ List.mem_append_right _ List.mem_cons_self)) hx
        rcases List.mem_append.mp hv1 with hpu | hqw
        · rcases List.mem_append.mp hv2 with ha1 | hxb2
          · exact hdisj_P₁ p_u hp_u_mem (p_of x hx) (hp_of_mem x hx) hp_ne v hpu (ha_split x hx ▸ List.mem_append_left _ ha1)
          · rcases List.mem_cons.mp hxb2 with rfl | hb2
            · exact hp_u_av v hpu hx
            · exact hpu_disj_b₂ x hx v hpu hb2
        · rcases List.mem_append.mp hv2 with ha1 | hxb2
          · exact ha₁_disj_qw x hx v ha1 hqw
          · rcases List.mem_cons.mp hxb2 with rfl | hb2
            · exact hq_w_av v hqw hx
            · exact hdisj_P₂ q_w hq_w_mem (q_of x hx) (hq_of_mem x hx) hq_ne v hqw
                (hb_split x hx ▸ List.mem_append_right _ (List.mem_cons_of_mem x hb2))
      have hc_of_disj : ∀ x (hx : x ∈ X₀) y (hy : y ∈ X₀), x ≠ y → ∀ v, v ∈ c_of x hx → v ∉ c_of y hy := by
        intro x hx y hy hxy v hv1 hv2
        have hp_ne : p_of x hx ≠ p_of y hy := fun heq =>
          hxy (hp_of_uniq x hx y (heq ▸ (ha_split y hy ▸ List.mem_append_right _ List.mem_cons_self)) hy).symm
        have hq_ne : q_of x hx ≠ q_of y hy := fun heq =>
          hxy (hq_of_uniq x hx y (heq ▸ (hb_split y hy ▸ List.mem_append_right _ List.mem_cons_self)) hy).symm
        rcases List.mem_append.mp hv1 with ha1 | hxb2
        · rcases List.mem_append.mp hv2 with ha1' | hyb2
          · exact hdisj_P₁ (p_of x hx) (hp_of_mem x hx) (p_of y hy) (hp_of_mem y hy) hp_ne v
              (ha_split x hx ▸ List.mem_append_left _ ha1)
              (ha_split y hy ▸ List.mem_append_left _ ha1')
          · rcases List.mem_cons.mp hyb2 with rfl | hb2'
            · exact ha_av x hx v ha1 hy
            · exact ha₁_disj_b₂ x hx y hy v ha1 hb2'
        · rcases List.mem_cons.mp hxb2 with rfl | hb2
          · rcases List.mem_append.mp hv2 with ha1' | hyb2
            · exact ha_av y hy v ha1' hx
            · rcases List.mem_cons.mp hyb2 with heq | hb2'
              · exact hxy heq
              · exact hb_av y hy v hb2' hx
          · rcases List.mem_append.mp hv2 with ha1' | hyb2
            · exact ha₁_disj_b₂ y hy x hx v ha1' hb2
            · rcases List.mem_cons.mp hyb2 with rfl | hb2'
              · exact hb_av x hx v hb2 hy
              · exact hdisj_P₂ (q_of x hx) (hq_of_mem x hx) (q_of y hy) (hq_of_mem y hy) hq_ne v
                  (hb_split x hx ▸ List.mem_append_right _ (List.mem_cons_of_mem x hb2))
                  (hb_split y hy ▸ List.mem_append_right _ (List.mem_cons_of_mem y hb2'))
      refine ⟨insert u X₀, P_new, ?_, ?_, ?_⟩
      · intro p ⟨hpne, hpnd, hhd, hlast, hwalk⟩
        rcases isDiWalk_erase_or_split (u := u) (w := w) hwalk with hwalk' | ⟨l₁, l₂, hsplit⟩
        · obtain ⟨v, hvp, hvX⟩ := hX₀ p ⟨hpne, hpnd, hhd, hlast, hwalk'⟩
          exact ⟨v, hvp, Finset.mem_insert_of_mem hvX⟩
        · exact ⟨u, hsplit ▸ List.mem_append_right l₁ List.mem_cons_self, Finset.mem_insert_self u X₀⟩
      · refine ⟨?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hc_star_path
          · obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hp'
            exact hc_of_path x hx
        · rw [List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro q hq v hv1 hv2
            obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hq
            exact hc_star_disj x hx v hv1 hv2
          · have hnd : X₀.attach.toList.Nodup := Finset.nodup_toList _
            have hpw_map : ∀ L : List {x : V // x ∈ X₀}, L.Nodup →
                (L.map (fun x => c_of x.1 x.2)).Pairwise (fun p q => ∀ v, v ∈ p → v ∉ q) := by
              intro L
              induction L with
              | nil => intro _; simp
              | cons a as ihL =>
                intro hndL
                obtain ⟨ha, has⟩ := List.nodup_cons.mp hndL
                rw [List.map_cons, List.pairwise_cons]
                refine ⟨?_, ihL has⟩
                intro q hq v hv1 hv2
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
                have hab : a.1 ≠ b.1 := fun heq => ha (Subtype.ext heq ▸ hb)
                exact hc_of_disj a.1 a.2 b.1 b.2 hab v hv1 hv2
            exact hpw_map _ hnd
      · simp only [P_new, List.length_cons, List.length_map, Finset.length_toList, Finset.card_attach,
          Finset.card_insert_of_notMem hu_not_X₀]

/-- Vertex-Capacitated DAG Menger's Theorem: given a DAG V, E (via a strict order lt),
    source/target sets `S, T`, and vertex capacities `cap : V → ℕ`, there exist a separator `W`
    and a list `P` of `S`-`T` paths using each vertex `v` at most `cap v` times with `∑ v ∈ W, cap v ≤ P.length`. -/
lemma menger_dag_cap {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (S T : Finset V) (cap : V → ℕ)
    (lt : V → V → Prop) (hlt_irrefl : ∀ x, ¬ lt x x) (hlt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (hdag : ∀ e ∈ E, lt e.1 e.2) :
    ∃ (W : Finset V) (P : List (List V)),
      IsDiSep E S T W ∧
      (∀ p ∈ P, IsDiPath E S T p) ∧
      (∀ v : V, (P.filter (fun p => decide (v ∈ p))).length ≤ cap v) ∧
      ∑ v ∈ W, cap v ≤ P.length := by
  let V' := Σ v : V, Fin (cap v)
  let E' : Finset (V' × V') := Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ E)
  let S' : Finset V' := Finset.univ.filter (fun x => x.1 ∈ S)
  let T' : Finset V' := Finset.univ.filter (fun x => x.1 ∈ T)
  obtain ⟨X', P', hX', hP', hlen'⟩ := menger_vertex E'.card E' (le_refl _) S' T'
  let W : Finset V := Finset.univ.filter (fun v => ∀ i : Fin (cap v), (⟨v, i⟩ : V') ∈ X')
  let P : List (List V) := P'.map (List.map Sigma.fst)
  -- Helper: any E-walk is strictly lt-increasing, hence Nodup!
  have hwalk_lt : ∀ p : List V, IsDiWalk E p → p.Pairwise lt := by
    intro p
    induction p with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hwalk
      cases rest with
      | nil => simp
      | cons b rest' =>
        have ih' := ih hwalk.2
        rw [List.pairwise_cons]
        refine ⟨fun c hc => ?_, ih'⟩
        rcases List.mem_cons.mp hc with hcb | hc'
        · exact hcb ▸ hdag (a, b) hwalk.1
        · exact hlt_trans a b c (hdag (a, b) hwalk.1) ((List.pairwise_cons.mp ih').1 c hc')
  have hwalk_nodup : ∀ p : List V, IsDiWalk E p → p.Nodup := by
    intro p hp
    have hpw := hwalk_lt p hp
    exact hpw.imp (fun {x y} hxy heq => by subst heq; exact hlt_irrefl x hxy)
  have hwalk_proj : ∀ p' : List V', IsDiWalk E' p' → IsDiWalk E (p'.map Sigma.fst) := by
    intro p'
    induction p' with
    | nil => intro _; trivial
    | cons a rest ih =>
      cases rest with
      | nil => intro _; trivial
      | cons b rest' =>
        intro ⟨he, hrest⟩
        exact ⟨(Finset.mem_filter.mp he).2, ih hrest⟩
  refine ⟨W, P, ?_, ?_, ?_, ?_⟩
  · -- W is an S-T separator in (V, E)
    intro p hp
    by_contra hno
    push Not at hno
    have hex_copy : ∀ v : V, v ∈ p → ∃ i : Fin (cap v), (⟨v, i⟩ : V') ∉ X' := by
      intro v hv
      have hvW : v ∉ W := hno v hv
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hvW
      push Not at hvW
      exact hvW
    let lift : ∀ v : V, v ∈ p → V' := fun v hv => ⟨v, Classical.choose (hex_copy v hv)⟩
    -- Lift p using p.attach
    let p' : List V' := p.attach.map (fun x => lift x.1 x.2)
    have hp'_fst : p'.map Sigma.fst = p := by
      simp [p', lift]
    have hp'_ne : p' ≠ [] := fun h => hp.1 (by rw [← hp'_fst, h]; rfl)
    have hp'_nd : p'.Nodup := by
      have h1 : (p'.map Sigma.fst).Nodup := hp'_fst ▸ hp.2.1
      exact List.Nodup.of_map Sigma.fst h1
    have hp'_hd : ∀ h, p'.head h ∈ S' := fun h => by
      have hfst : (p'.head h).1 = p.head hp.1 := by
        have h1 : (p'.map Sigma.fst).head (by simp [hp'_ne]) = (p'.head h).1 := by simp
        exact h1.symm.trans (list_head_congr (by simp [hp'_ne]) hp.1 hp'_fst)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst ▸ hp.2.2.1 hp.1⟩
    have hp'_last : ∀ h, p'.getLast h ∈ T' := fun h => by
      have hfst : (p'.getLast h).1 = p.getLast hp.1 := by
        have h1 : (p'.map Sigma.fst).getLast (by simp [hp'_ne]) = (p'.getLast h).1 := by simp
        exact h1.symm.trans (list_getLast_congr (by simp [hp'_ne]) hp.1 hp'_fst)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst ▸ hp.2.2.2.1 hp.1⟩
    have hp'_walk : IsDiWalk E' p' := by
      have hgen : ∀ L : List V', IsDiWalk E (L.map Sigma.fst) → IsDiWalk E' L := by
        intro L
        induction L with
        | nil => intro _; trivial
        | cons a rest ihL =>
          cases rest with
          | nil => intro _; trivial
          | cons b rest' =>
            intro ⟨he, hrest⟩
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, ihL hrest⟩
      exact hgen p' (hp'_fst ▸ hp.2.2.2.2)
    obtain ⟨x', hx'p', hx'X'⟩ := hX' p' ⟨hp'_ne, hp'_nd, hp'_hd, hp'_last, hp'_walk⟩
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hx'p'
    exact Classical.choose_spec (hex_copy v hv) hx'X'
  · -- Every projected path p ∈ P is a valid E-path from S to T
    intro p hp
    obtain ⟨p', hp'P', rfl⟩ := List.mem_map.mp hp
    obtain ⟨hp'ne, _, hp'hd, hp'last, hp'walk⟩ := hP'.1 p' hp'P'
    have hwalk : IsDiWalk E (p'.map Sigma.fst) := hwalk_proj p' hp'walk
    refine ⟨by simp [hp'ne], hwalk_nodup _ hwalk, fun _ => ?_, fun _ => ?_, hwalk⟩
    · rw [List.head_map]; exact (Finset.mem_filter.mp (hp'hd hp'ne)).2
    · rw [List.getLast_map]; exact (Finset.mem_filter.mp (hp'last hp'ne)).2
  · -- Each vertex v is used at most cap v times by P
    intro v
    let Fv : Finset V' := Finset.univ.filter (fun x : V' => x.1 = v)
    have hFv_card : Fv.card = cap v := by
      have heq : Fv = (Finset.univ : Finset (Fin (cap v))).map ⟨fun i => ⟨v, i⟩, fun _ _ h => by cases h; rfl⟩ := by
        ext ⟨w, j⟩
        simp only [Fv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro rfl; exact ⟨j, rfl⟩
        · rintro ⟨i, hi⟩; exact (Sigma.mk.inj hi).1.symm
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hfilt_eq : (P.filter (fun p => decide (v ∈ p))).length =
        (P'.filter (fun p' => decide (∃ x' ∈ p', x' ∈ Fv))).length := by
      have hcomm : ∀ L : List (List V'),
          ((L.map (List.map Sigma.fst)).filter (fun p => decide (v ∈ p))).length =
          (L.filter (fun p' => decide (∃ x' ∈ p', x' ∈ Fv))).length := by
        intro L
        induction L with
        | nil => simp
        | cons a as ihL =>
          simp only [List.map_cons, List.filter_cons]
          have hiff : v ∈ a.map Sigma.fst ↔ ∃ x' ∈ a, x' ∈ Fv := by
            constructor
            · intro hv
              obtain ⟨x', hx'a, rfl⟩ := List.mem_map.mp hv
              exact ⟨x', hx'a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            · rintro ⟨x', hx'a, hx'F⟩
              exact List.mem_map.mpr ⟨x', hx'a, (Finset.mem_filter.mp hx'F).2⟩
          by_cases h : ∃ x' ∈ a, x' ∈ Fv
          · simp [hiff, h, ihL]
          · simp [hiff, h, ihL]
      exact hcomm P'
    rw [hfilt_eq, ← hFv_card]
    -- Pairwise disjointness in P' gives length <= Fv.card
    have hgen : ∀ (L : List (List V')) (Y : Finset V'),
        (∀ p' ∈ L, ∃ x' ∈ p', x' ∈ Y) →
        L.Pairwise (fun p q => ∀ z, z ∈ p → z ∉ q) →
        L.length ≤ Y.card := by
      intro L
      induction L with
      | nil => intro _ _ _; simp
      | cons a as ihL =>
        intro Y hhit hpwL
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp hpwL
        obtain ⟨x', hx'a, hx'Y⟩ := hhit a List.mem_cons_self
        have hle := ihL (Y.erase x') (fun b hb => by
          obtain ⟨y', hy'b, hy'Y⟩ := hhit b (List.mem_cons_of_mem a hb)
          exact ⟨y', hy'b, Finset.mem_erase.mpr ⟨fun heq => ha b hb x' hx'a (heq ▸ hy'b), hy'Y⟩⟩) has
        rw [Finset.card_erase_of_mem hx'Y] at hle
        have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨x', hx'Y⟩
        simp only [List.length_cons]; omega
    exact hgen _ Fv (fun p' hp' => by simpa using (List.mem_filter.mp hp').2)
      (hP'.2.sublist List.filter_sublist)
  · -- ∑ v ∈ W, cap v ≤ P.length
    have hsub : (Finset.univ.filter (fun x : V' => x.1 ∈ W)) ⊆ X' := by
      intro ⟨v, i⟩ hx
      have hvW : v ∈ W := (Finset.mem_filter.mp hx).2
      exact (Finset.mem_filter.mp hvW).2 i
    have hcard_eq : (Finset.univ.filter (fun x : V' => x.1 ∈ W)).card = ∑ v ∈ W, cap v := by
      have hbi : Finset.univ.filter (fun x : V' => x.1 ∈ W) =
          W.sigma (fun v => (Finset.univ : Finset (Fin (cap v)))) := by
        ext ⟨v, i⟩
        rw [Finset.mem_filter, Finset.mem_sigma]
        simp
      rw [hbi, Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_univ, Fintype.card_fin]
    have hPlen : P.length = P'.length := by simp [P]
    rw [← hcard_eq, hPlen, hlen']
    exact Finset.card_le_card hsub

/-- Any clutter whose edges are precisely the vertex sets of `S`-`T` paths in a DAG satisfies MFMC. -/
lemma Clutter.hasMFMC_of_dag {V : Type*} [Fintype V] [DecidableEq V]
    (C : Clutter V) (E : Finset (V × V)) (S T : Finset V)
    (lt : V → V → Prop) (hlt_irrefl : ∀ x, ¬ lt x x) (hlt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (hdag : ∀ e ∈ E, lt e.1 e.2)
    (hpath_mem : ∀ p : List V, IsDiPath E S T p → p.toFinset ∈ C.edges)
    (hedge_ex : ∀ e ∈ C.edges, ∃ p : List V, IsDiPath E S T p ∧ p.toFinset = e) :
    C.HasMFMC := by
  intro α
  obtain ⟨W, P, hW, hP, hcap, hge⟩ := menger_dag_cap E S T α lt hlt_irrefl hlt_trans hdag
  let x : V → ℕ := fun v => if v ∈ W then 1 else 0
  let y : Finset V → ℕ := fun e => (P.filter (fun p => decide (p.toFinset = e))).length
  have hsum_all : ∀ L : List (List V), (∀ p ∈ L, p.toFinset ∈ C.edges) →
      ∑ e ∈ C.edges, (L.filter (fun p => decide (p.toFinset = e))).length = L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro ha
      have haE : a.toFinset ∈ C.edges := ha a List.mem_cons_self
      simp only [List.filter_cons, List.length_cons]
      have hterm : ∀ e ∈ C.edges,
          ((if decide (a.toFinset = e) then a :: as.filter (fun p => decide (p.toFinset = e))
            else as.filter (fun p => decide (p.toFinset = e)))).length =
          (as.filter (fun p => decide (p.toFinset = e))).length + if a.toFinset = e then 1 else 0 := by
        intro e _
        by_cases he : a.toFinset = e
        · simp [he]
        · simp [he]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        ih (fun p hp => ha p (List.mem_cons_of_mem a hp))]
      have hdelta : ∑ e ∈ C.edges, (if a.toFinset = e then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq, if_pos haE]
      omega
  have hsum_v : ∀ (v : V) (L : List (List V)), (∀ p ∈ L, p.toFinset ∈ C.edges) →
      ∑ e ∈ C.edges.filter (fun e => v ∈ e), (L.filter (fun p => decide (p.toFinset = e))).length =
      (L.filter (fun p => decide (v ∈ p))).length := by
    intro v L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro ha
      have haE : a.toFinset ∈ C.edges := ha a List.mem_cons_self
      simp only [List.filter_cons]
      have hterm : ∀ e ∈ C.edges.filter (fun e => v ∈ e),
          ((if decide (a.toFinset = e) then a :: as.filter (fun p => decide (p.toFinset = e))
            else as.filter (fun p => decide (p.toFinset = e)))).length =
          (as.filter (fun p => decide (p.toFinset = e))).length + if a.toFinset = e then 1 else 0 := by
        intro e _
        by_cases he : a.toFinset = e
        · simp [he]
        · simp [he]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        ih (fun p hp => ha p (List.mem_cons_of_mem a hp)), Finset.sum_ite_eq]
      by_cases hva : v ∈ a
      · have hmem : a.toFinset ∈ C.edges.filter (fun e => v ∈ e) :=
          Finset.mem_filter.mpr ⟨haE, List.mem_toFinset.mpr hva⟩
        simp [hva, hmem]
      · have hnot : a.toFinset ∉ C.edges.filter (fun e => v ∈ e) :=
          fun h => hva (List.mem_toFinset.mp (Finset.mem_filter.mp h).2)
        simp [hva, hnot]
  have hP_edges : ∀ p ∈ P, p.toFinset ∈ C.edges := fun p hp => hpath_mem p (hP p hp)
  have hxvc : ∀ e ∈ C.edges, 1 ≤ ∑ v ∈ e, x v := by
    intro e he
    obtain ⟨p, hp, hpe⟩ := hedge_ex e he
    obtain ⟨v, hvp, hvW⟩ := hW p hp
    have hve : v ∈ e := hpe ▸ List.mem_toFinset.mpr hvp
    calc 1 = x v := by simp [x, hvW]
      _ ≤ ∑ u ∈ e, x u := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hve
  have hycap : ∀ v : V, ∑ e ∈ C.edges.filter (fun e => v ∈ e), y e ≤ α v := by
    intro v
    dsimp only [y]
    rw [hsum_v v P hP_edges]
    exact hcap v
  refine ⟨x, y, hxvc, hycap, le_antisymm ?_ ?_⟩
  · have hlhs : ∑ v : V, α v * x v = ∑ v ∈ W, α v := by
      simp only [x, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext v; simp
    have hrhs : ∑ e ∈ C.edges, y e = P.length := hsum_all P hP_edges
    rw [hlhs, hrhs]
    exact hge
  · -- Weak duality: ∑ y e ≤ ∑ α v * x v
    calc ∑ e ∈ C.edges, y e
        ≤ ∑ e ∈ C.edges, y e * (∑ v ∈ e, x v) :=
          Finset.sum_le_sum fun e he => Nat.le_mul_of_pos_right _ (hxvc e he)
      _ = ∑ e ∈ C.edges, ∑ v ∈ e, y e * x v :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ e ∈ C.edges, ∑ v : V, if v ∈ e then y e * x v else 0 :=
          Finset.sum_congr rfl fun e _ => by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ v : V, ∑ e ∈ C.edges, if v ∈ e then y e * x v else 0 := Finset.sum_comm
      _ = ∑ v : V, (∑ e ∈ C.edges.filter (fun e => v ∈ e), y e) * x v :=
          Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_mul, Finset.sum_filter]
      _ ≤ ∑ v : V, α v * x v :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right (x v) (hycap v)

/-- Bipartite graph: admits a proper 2-coloring into `Bool`. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Theorem 4.8 (`bipartite`): `G` is bipartite iff `I(G)` is normally torsion-free. -/
def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBipartite G ↔ IsNormallyTorsionFree (graphEdgeIdeal K G)

lemma bipartite_hasMFMC {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : IsBipartite G) :
    (Clutter.ofGraph G).HasMFMC := by
  obtain ⟨c, hc⟩ := hbip
  let S : Finset V := Finset.univ.filter (fun v => c v = false)
  let T : Finset V := Finset.univ.filter (fun v => c v = true)
  let E : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p => c p.1 = false ∧ c p.2 = true ∧ G.Adj p.1 p.2)
  let lt : V → V → Prop := fun u v => c u = false ∧ c v = true
  refine (Clutter.ofGraph G).hasMFMC_of_dag E S T lt
    (fun x ⟨h1, h2⟩ => by rw [h1] at h2; cases h2)
    (fun x y z ⟨_, h2⟩ ⟨h3, _⟩ => by rw [h2] at h3; cases h3)
    (fun e he => let h := (Finset.mem_filter.mp he).2; ⟨h.1, h.2.1⟩) ?_ ?_
  · intro p ⟨hpne, _, hhd, hlast, hwalk⟩
    cases p with
    | nil => exact False.elim (hpne rfl)
    | cons u rest =>
      cases rest with
      | nil =>
        have h1 : c u = false := (Finset.mem_filter.mp (hhd hpne)).2
        have h2 : c u = true := (Finset.mem_filter.mp (hlast hpne)).2
        rw [h1] at h2; cases h2
      | cons v rest' =>
        cases rest' with
        | nil =>
          have huv := (Finset.mem_filter.mp hwalk.1).2.2.2
          have hset : ([u, v] : List V).toFinset = {u, v} := by ext z; simp
          rw [hset]
          exact (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, v, huv, rfl⟩
        | cons w _ =>
          have h1 : c v = true := (Finset.mem_filter.mp hwalk.1).2.2.1
          have h2 : c v = false := (Finset.mem_filter.mp hwalk.2.1).2.1
          rw [h1] at h2; cases h2
  · intro e he
    obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G e).mp he
    have hne : c u ≠ c v := hc u v huv
    cases hcu : c u <;> cases hcv : c v
    · exact False.elim (hne (by rw [hcu, hcv]))
    · refine ⟨[u, v], ⟨List.cons_ne_nil _ _, by simp [G.ne_of_adj huv],
        fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩,
        fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hcu, hcv, huv⟩, trivial⟩⟩,
        by ext z; simp⟩
    · refine ⟨[v, u], ⟨List.cons_ne_nil _ _, by simp [(G.ne_of_adj huv).symm],
        fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩,
        fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hcv, hcu, huv.symm⟩, trivial⟩⟩,
        by ext z; simp [or_comm]⟩
    · exact False.elim (hne (by rw [hcu, hcv]))

/-- Helper: every non-bipartite finite simple graph contains a simple odd cycle of length `2k+1` (`k >= 1`). -/
lemma exists_odd_cycle_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnb : ¬ IsBipartite G) :
    ∃ (k : ℕ) (f : Fin (2 * k + 1) ↪ V), 1 ≤ k ∧ ∀ i : Fin (2 * k + 1), G.Adj (f i) (f (i + 1)) := by
  classical
  -- Step 1: Show there exists an odd closed walk f : Fin (2k+1) -> V
  have hex_walk : ∃ k : ℕ, ∃ f : Fin (2 * k + 1) → V, ∀ i : Fin (2 * k + 1), G.Adj (f i) (f (i + 1)) := by
    by_contra hno
    apply hnb
    let st : Setoid V := {
      r := G.Reachable
      iseqv := ⟨SimpleGraph.Reachable.refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
    }
    let rep : V → V := fun v => Quotient.out (Quotient.mk st v)
    have hrep_reach : ∀ v : V, G.Reachable (rep v) v := fun v =>
      Quotient.exact (Quotient.out_eq (Quotient.mk st v))
    have hrep_eq : ∀ u v : V, G.Adj u v → rep u = rep v := fun u v huv => by
      dsimp only [rep]
      have hq : Quotient.mk st u = Quotient.mk st v := Quotient.sound huv.reachable
      rw [hq]
    let c : V → Bool := fun v => decide (∃ p : G.Walk (rep v) v, p.length % 2 = 1)
    refine ⟨c, fun u v huv hceq => ?_⟩
    have hruv : rep u = rep v := hrep_eq u v huv
    -- Obtain walks p : Walk (rep u) u and q : Walk (rep u) v with same parity of length
    have hlen_cast : ∀ {a b : V} (h : a = b) (p : G.Walk a v), (h ▸ p).length = p.length := by
      rintro a _ rfl p; rfl
    have hex_pq : ∃ (p : G.Walk (rep u) u) (q : G.Walk (rep u) v), (p.length + 1 + q.length) % 2 = 1 := by
      cases hcu : c u with
      | true =>
        have hcv : c v = true := hceq.symm.trans hcu
        obtain ⟨p, hp⟩ := of_decide_eq_true hcu
        obtain ⟨q', hq'⟩ := of_decide_eq_true hcv
        let q : G.Walk (rep u) v := hruv.symm ▸ q'
        have hq : q.length % 2 = 1 := by rw [hlen_cast hruv.symm q']; exact hq'
        exact ⟨p, q, by omega⟩
      | false =>
        have hcv : c v = false := hceq.symm.trans hcu
        obtain ⟨p⟩ := hrep_reach u
        obtain ⟨q'⟩ := hrep_reach v
        let q : G.Walk (rep u) v := hruv.symm ▸ q'
        have hp_even : p.length % 2 = 0 := by
          have hnot : ¬ ∃ w : G.Walk (rep u) u, w.length % 2 = 1 := of_decide_eq_false hcu
          have hne1 : p.length % 2 ≠ 1 := fun h => hnot ⟨p, h⟩
          omega
        have hq_even : q.length % 2 = 0 := by
          have hnot : ¬ ∃ w : G.Walk (rep v) v, w.length % 2 = 1 := of_decide_eq_false hcv
          have hq'len : q'.length % 2 = 0 := by
            have hne1 : q'.length % 2 ≠ 1 := fun h => hnot ⟨q', h⟩
            omega
          rw [hlen_cast hruv.symm q']; exact hq'len
        exact ⟨p, q, by omega⟩
    obtain ⟨p, q, hodd⟩ := hex_pq
    let w : G.Walk (rep u) (rep u) := p.append (SimpleGraph.Walk.cons huv q.reverse)
    have hwlen : w.length = p.length + 1 + q.length := by
      simp [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
      omega
    have hwodd : w.length % 2 = 1 := by omega
    let k := w.length / 2
    have hwk : 2 * k + 1 = w.length := by omega
    apply hno
    refine ⟨k, fun i => w.getVert i.1, fun i => ?_⟩
    dsimp only
    have hi_lt : i.1 < w.length := by omega
    by_cases hlast : i.1 + 1 = 2 * k + 1
    · have hi1 : (i + 1 : Fin (2 * k + 1)).1 = 0 := by
        simp [Fin.val_add, hlast]
      rw [hi1]
      have h0 : w.getVert 0 = rep u := SimpleGraph.Walk.getVert_zero w
      have hend : w.getVert (i.1 + 1) = rep u := by
        rw [show i.1 + 1 = w.length by omega, SimpleGraph.Walk.getVert_length]
      have heq0 : w.getVert 0 = w.getVert (i.1 + 1) := h0.trans hend.symm
      rw [heq0]
      exact w.adj_getVert_succ hi_lt
    · have hi1 : (i + 1 : Fin (2 * k + 1)).1 = i.1 + 1 := by
        have hlt : i.1 + 1 < 2 * k + 1 := by omega
        simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [hi1]
      exact w.adj_getVert_succ hi_lt
  -- Step 2: Take minimal k via Nat.find; show k >= 1 and f is injective
  let k := Nat.find hex_walk
  obtain ⟨f, hf⟩ := Nat.find_spec hex_walk
  have hmin : ∀ k' < k, ¬ ∃ g : Fin (2 * k' + 1) → V, ∀ i, G.Adj (g i) (g (i + 1)) :=
    fun k' hk' => Nat.find_min hex_walk hk'
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have h00 : G.Adj (f ⟨0, by omega⟩) (f (⟨0, by omega⟩ + 1)) := hf ⟨0, by omega⟩
    have heq : (⟨0, by omega⟩ + 1 : Fin (2 * k + 1)) = ⟨0, by omega⟩ := by
      ext; simp [hk0]
    rw [heq] at h00
    exact G.ne_of_adj h00 rfl
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    -- WLOG i.1 < j.1
    have hlt_cases : ∀ (a b : Fin (2 * k + 1)), a.1 < b.1 → f a = f b → False := by
      intro a b hab hfab
      let d := b.1 - a.1
      have hd_pos : 0 < d := by omega
      have hd_lt : d < 2 * k + 1 := by omega
      by_cases hodd : d % 2 = 1
      · let k' := d / 2
        have hk'd : 2 * k' + 1 = d := by omega
        have hk'_lt : k' < k := by omega
        apply hmin k' hk'_lt
        refine ⟨fun m => f ⟨a.1 + m.1, by omega⟩, fun m => ?_⟩
        dsimp only
        by_cases hmlast : m.1 + 1 = 2 * k' + 1
        · have hm1 : (m + 1 : Fin (2 * k' + 1)).1 = 0 := by simp [Fin.val_add, hmlast]
          have hidx : (⟨a.1 + (m + 1).1, by omega⟩ : Fin (2 * k + 1)) = a := by
            ext; simp [hm1]
          rw [hidx]
          have hstep : G.Adj (f ⟨a.1 + m.1, by omega⟩) (f (⟨a.1 + m.1, by omega⟩ + 1)) := hf _
          have hnext : (⟨a.1 + m.1, by omega⟩ + 1 : Fin (2 * k + 1)) = b := by
            ext
            have hlt : a.1 + m.1 + 1 < 2 * k + 1 := by omega
            have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            simp [Fin.val_add, h1mod, Nat.mod_eq_of_lt hlt]
            omega
          rw [hnext, ← hfab] at hstep
          exact hstep
        · have hm1 : (m + 1 : Fin (2 * k' + 1)).1 = m.1 + 1 := by
            have hlt : m.1 + 1 < 2 * k' + 1 := by omega
            have h1mod : 1 % (2 * k' + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            simp [Fin.val_add, h1mod, Nat.mod_eq_of_lt hlt]
          have hidx : (⟨a.1 + (m + 1).1, by omega⟩ : Fin (2 * k + 1)) = ⟨a.1 + (m.1 + 1), by omega⟩ := by
            ext; simp [hm1]
          rw [hidx]
          have hstep : G.Adj (f ⟨a.1 + m.1, by omega⟩) (f (⟨a.1 + m.1, by omega⟩ + 1)) := hf _
          have hnext : (⟨a.1 + m.1, by omega⟩ + 1 : Fin (2 * k + 1)) = ⟨a.1 + (m.1 + 1), by omega⟩ := by
            ext
            have hlt : a.1 + m.1 + 1 < 2 * k + 1 := by omega
            have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            simp [Fin.val_add, h1mod, Nat.mod_eq_of_lt hlt]
            omega
          rwa [hnext] at hstep
      · let d' := (2 * k + 1) - d
        let k' := d' / 2
        have hk'd : 2 * k' + 1 = d' := by omega
        have hk'_lt : k' < k := by omega
        apply hmin k' hk'_lt
        refine ⟨fun m => f ⟨(b.1 + m.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩, fun m => ?_⟩
        dsimp only
        by_cases hmlast : m.1 + 1 = 2 * k' + 1
        · have hm1 : (m + 1 : Fin (2 * k' + 1)).1 = 0 := by simp [Fin.val_add, hmlast]
          have hidx : (⟨(b.1 + (m + 1).1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = b := by
            ext; simp [hm1, Nat.mod_eq_of_lt b.2]
          rw [hidx]
          have hstep := hf ⟨(b.1 + m.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
          have hnext : (⟨(b.1 + m.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ + 1 : Fin (2 * k + 1)) = a := by
            ext
            have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [Fin.val_add, Fin.val_one', h1mod, Nat.mod_add_mod]
            have hmod : b.1 + m.1 + 1 = (2 * k + 1) + a.1 := by omega
            rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt a.2]
          rw [hnext, hfab] at hstep
          exact hstep
        · have hm1 : (m + 1 : Fin (2 * k' + 1)).1 = m.1 + 1 := by
            have hlt : m.1 + 1 < 2 * k' + 1 := by omega
            have h1mod : 1 % (2 * k' + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            simp [Fin.val_add, h1mod, Nat.mod_eq_of_lt hlt]
          have hidx : (⟨(b.1 + (m + 1).1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
              ⟨(b.1 + (m.1 + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
            ext; simp [hm1]
          rw [hidx]
          have hstep := hf ⟨(b.1 + m.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
          have hnext : (⟨(b.1 + m.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ + 1 : Fin (2 * k + 1)) =
              ⟨(b.1 + (m.1 + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
            ext
            have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [Fin.val_add, Fin.val_one', h1mod, Nat.mod_add_mod, add_assoc]
          rwa [hnext] at hstep
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_cases i j hlt hij
    · exact hlt_cases j i hgt hij.symm
  exact ⟨k, ⟨f, hinj⟩, hk1, hf⟩

/-- Helper: decomposing `finsetExp U + single (f i) 1` into `k + 1` edges of an odd cycle `f : Fin (2k+1) ↪ V`. -/
lemma oddCycle_add_vert_mem_pow {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (f : Fin (2 * k + 1) ↪ V)
    (hcyc : ∀ i : Fin (2 * k + 1), G.Adj (f i) (f (i + 1))) (i₀ : Fin (2 * k + 1)) :
    MvPolynomial.monomial (finsetExp (Finset.univ.image f) + Finsupp.single (f i₀) 1) (1 : K) ∈
      (graphEdgeIdeal K G) ^ (k + 1) := by
  set U := Finset.univ.image f
  set S : Set (V →₀ ℕ) := finsetExp '' ((Clutter.ofGraph G).edges : Set (Finset V))
  rw [graphEdgeIdeal, edgeIdeal_eq_monomialIdeal, monomial_mem_monomialIdeal_pow_iff]
  -- Edges: {f i₀, f (i₀+1)}, {f (i₀+2), f (i₀+3)}, ..., {f (i₀+2k-2), f (i₀+2k-1)}, {f (i₀+2k), f i₀}
  let mkFin : ℕ → Fin (2 * k + 1) := fun r => ⟨r % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  let e_last : Finset V := {f (i₀ + ⟨2 * k, by omega⟩), f i₀}
  let L : List (V →₀ ℕ) := finsetExp e_last :: (List.range k).map (fun j =>
    finsetExp ({f (i₀ + mkFin (2 * j)), f (i₀ + mkFin (2 * j + 1))} : Finset V))
  refine ⟨L, by simp [L], ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · refine ⟨e_last, (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨f (i₀ + ⟨2 * k, by omega⟩), f i₀, ?_, rfl⟩, rfl⟩
      have hnext : i₀ + ⟨2 * k, by omega⟩ + 1 = i₀ := by
        ext; simp [Fin.val_add, add_assoc]
        have : (i₀.1 + (2 * k + 1)) % (2 * k + 1) = i₀.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
        simpa [add_assoc] using this
      have hstep := hcyc (i₀ + ⟨2 * k, by omega⟩)
      rwa [hnext] at hstep
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
      have hjlt : j < k := List.mem_range.mp hj
      have h1 : (2 * j) % (2 * k + 1) = 2 * j := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * j + 1) % (2 * k + 1) = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨_, _, ?_, rfl⟩, rfl⟩
      have hnext : i₀ + mkFin (2 * j) + 1 = i₀ + mkFin (2 * j + 1) := by
        ext
        have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simp [mkFin, Fin.val_add, h1, h2, h1mod, add_assoc]
      have hstep := hcyc (i₀ + mkFin (2 * j))
      rwa [hnext] at hstep
  · -- Coordinate bound: each f (i₀ + m) for 0 < m <= 2k appears once, f i₀ appears twice!
    classical
    intro v
    have hsum_range : ∀ (n : ℕ), n ≤ k →
        ((List.range n).map (fun j =>
          finsetExp ({f (i₀ + mkFin (2 * j)), f (i₀ + mkFin (2 * j + 1))} : Finset V))).sum v ≤
        if ∃ r : ℕ, r < 2 * n ∧ v = f (i₀ + mkFin r) then 1 else 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.map_append, List.sum_append, Finsupp.add_apply, List.map_singleton, List.sum_singleton]
        have ih' := ih (by omega)
        have h1 : (2 * n) % (2 * k + 1) = 2 * n := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * n + 1) % (2 * k + 1) = 2 * n + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hv_new : v ∈ ({f (i₀ + mkFin (2 * n)), f (i₀ + mkFin (2 * n + 1))} : Finset V)
        · have hv_not_old : ¬ ∃ r : ℕ, r < 2 * n ∧ v = f (i₀ + mkFin r) := by
            rintro ⟨r, hr, hv_eq⟩
            rw [hv_eq] at hv_new
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_new
            have hrmod : r % (2 * k + 1) = r := Nat.mod_eq_of_lt (by omega)
            rcases hv_new with heq | heq
            · have hv := congrArg Fin.val (add_left_cancel (f.injective heq))
              simp [mkFin, h1, hrmod] at hv; omega
            · have hv := congrArg Fin.val (add_left_cancel (f.injective heq))
              simp [mkFin, h2, hrmod] at hv; omega
          have hv_ex : ∃ r : ℕ, r < 2 * (n + 1) ∧ v = f (i₀ + mkFin r) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_new
            rcases hv_new with hv | hv
            · exact ⟨2 * n, by omega, hv⟩
            · exact ⟨2 * n + 1, by omega, hv⟩
          rw [if_neg hv_not_old] at ih'
          rw [if_pos hv_ex, finsetExp_apply, if_pos hv_new]
          omega
        · rw [finsetExp_apply, if_neg hv_new, add_zero]
          by_cases hold : ∃ r : ℕ, r < 2 * n ∧ v = f (i₀ + mkFin r)
          · obtain ⟨r, hr, hv_eq⟩ := hold
            rw [if_pos ⟨r, hr, hv_eq⟩] at ih'
            rw [if_pos ⟨r, by omega, hv_eq⟩]
            exact ih'
          · rw [if_neg hold] at ih'
            split_ifs <;> omega
    have hr := hsum_range k (le_refl k)
    simp only [L, List.sum_cons, Finsupp.add_apply]
    by_cases hvi₀ : v = f i₀
    · rw [hvi₀] at hr ⊢
      have h1 : finsetExp e_last (f i₀) = 1 := by simp [e_last, finsetExp_apply]
      have h2 : finsetExp U (f i₀) = 1 := by simp [U, finsetExp_apply]
      have h3 : (Finsupp.single (f i₀) (1 : ℕ)) (f i₀) = 1 := by simp [Finsupp.single_apply]
      have h4 : ((List.range k).map (fun j =>
          finsetExp ({f (i₀ + mkFin (2 * j)), f (i₀ + mkFin (2 * j + 1))} : Finset V))).sum (f i₀) ≤ 1 :=
        hr.trans (by split_ifs <;> omega)
      omega
    · by_cases hv_last : v = f (i₀ + ⟨2 * k, by omega⟩)
      · rw [hv_last] at hr ⊢
        have hnot_r : ¬ ∃ r : ℕ, r < 2 * k ∧ f (i₀ + ⟨2 * k, by omega⟩) = f (i₀ + mkFin r) := by
          rintro ⟨r, hr_lt, heq⟩
          have hv := congrArg Fin.val (add_left_cancel (f.injective heq))
          have hrmod : r % (2 * k + 1) = r := Nat.mod_eq_of_lt (by omega)
          simp [mkFin, hrmod] at hv; omega
        rw [if_neg hnot_r] at hr
        have h1 : finsetExp e_last (f (i₀ + ⟨2 * k, by omega⟩)) = 1 := by simp [e_last, finsetExp_apply]
        have h2 : finsetExp U (f (i₀ + ⟨2 * k, by omega⟩)) = 1 := by simp [U, finsetExp_apply]
        omega
      · have h1 : finsetExp e_last v = 0 := by simp [e_last, finsetExp_apply, hvi₀, hv_last]
        by_cases hvr : ∃ r : ℕ, r < 2 * k ∧ v = f (i₀ + mkFin r)
        · obtain ⟨r, hr_lt, hv_eq⟩ := hvr
          have h2 : finsetExp U v = 1 := by rw [hv_eq]; simp [U, finsetExp_apply]
          rw [if_pos ⟨r, hr_lt, hv_eq⟩] at hr
          omega
        · rw [if_neg hvr] at hr
          omega

theorem prove_claim_12 : claim_12 := by
  intro V _ _ K _ G _
  constructor
  · intro hbip
    exact (bipartite_hasMFMC G hbip).isNormallyTorsionFree K
  · intro hntf
    by_contra hnb
    obtain ⟨k, f, hk1, hcyc⟩ := exists_odd_cycle_of_not_isBipartite G hnb
    set R := MvPolynomial V K
    set I := graphEdgeIdeal K G
    set U : Finset V := Finset.univ.image f
    set N1 : Finset V := Finset.univ.filter (fun v => v ∉ U ∧ ∃ u ∈ U, G.Adj u v)
    set P1 : Finset V := U ∪ N1
    obtain ⟨P2, hP2min, hP2sub⟩ := (inducedSubgraphClutter G (Finset.univ \ P1)).exists_minVertexCover_subset
      (inducedSubgraphClutter G (Finset.univ \ P1)).isVertexCover_univ
    set P : Finset V := P1 ∪ P2
    set M := finsetExp (Finset.univ \ P)
    set d := finsetExp U + M
    set S : Set (V →₀ ℕ) := finsetExp '' ((Clutter.ofGraph G).edges : Set (Finset V))
    have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K (Clutter.ofGraph G)
    have hIpow : I ^ (k + 1) = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
        l.length = k + 1 ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
      rw [hIS, monomialIdeal_pow]
    -- Helper: edge monomial ∈ I
    have hedge_mem : ∀ u v : V, G.Adj u v →
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) ∈ I := by
      intro u v huv
      have hpair : ({u, v} : Finset V) ∈ (Clutter.ofGraph G).edges :=
        (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, v, huv, rfl⟩
      have h1 : MvPolynomial.monomial (finsetExp ({u, v} : Finset V)) (1 : K) ∈ I := by
        rw [← prod_X_eq_monomial_finsetExp K ({u, v} : Finset V)]
        exact Ideal.subset_span ⟨{u, v}, hpair, rfl⟩
      have hexp : finsetExp ({u, v} : Finset V) = Finsupp.single u 1 + Finsupp.single v 1 := by
        rw [finsetExp, Finset.sum_pair (G.ne_of_adj huv)]
      rwa [hexp] at h1
    -- Helper: U \ {f i₀} has k disjoint edges in G, so monomial (finsetExp (U.erase (f i₀))) 1 ∈ I^k
    have hU_erase_mem : ∀ i₀ : Fin (2 * k + 1),
        MvPolynomial.monomial (finsetExp (U.erase (f i₀))) (1 : K) ∈ I ^ k := by
      intro i₀
      rw [hIS, monomial_mem_monomialIdeal_pow_iff]
      let L : List (V →₀ ℕ) := (List.range k).map (fun j =>
        finsetExp ({f (i₀ + ⟨(2 * j + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩),
                    f (i₀ + ⟨(2 * j + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)} : Finset V))
      refine ⟨L, by simp [L], ?_, ?_⟩
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        have hjlt : j < k := List.mem_range.mp hj
        have h1 : (2 * j + 1) % (2 * k + 1) = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * j + 2) % (2 * k + 1) = 2 * j + 2 := Nat.mod_eq_of_lt (by omega)
        refine ⟨_, (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨_, _, ?_, rfl⟩, rfl⟩
        have hnext : i₀ + ⟨(2 * j + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ + 1 =
            i₀ + ⟨(2 * j + 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
          ext
          have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
          simp [Fin.val_add, h1, h2, h1mod, add_assoc]
        have hstep := hcyc (i₀ + ⟨(2 * j + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)
        rwa [hnext] at hstep
      · classical
        intro v
        let mkFin : ℕ → Fin (2 * k + 1) := fun r => ⟨r % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        have hsum_range : ∀ n : ℕ, n ≤ k →
            ((List.range n).map (fun j =>
              finsetExp ({f (i₀ + mkFin (2 * j + 1)), f (i₀ + mkFin (2 * j + 2))} : Finset V))).sum v ≤
            if ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 * n ∧ v = f (i₀ + mkFin r) then 1 else 0 := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            rw [List.range_succ, List.map_append, List.sum_append, Finsupp.add_apply, List.map_singleton, List.sum_singleton]
            have ih' := ih (by omega)
            have h1 : (2 * n + 1) % (2 * k + 1) = 2 * n + 1 := Nat.mod_eq_of_lt (by omega)
            have h2 : (2 * n + 2) % (2 * k + 1) = 2 * n + 2 := Nat.mod_eq_of_lt (by omega)
            by_cases hv_new : v ∈ ({f (i₀ + mkFin (2 * n + 1)), f (i₀ + mkFin (2 * n + 2))} : Finset V)
            · have hv_not_old : ¬ ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 * n ∧ v = f (i₀ + mkFin r) := by
                rintro ⟨r, _, hr, hv_eq⟩
                rw [hv_eq] at hv_new
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_new
                have hrmod : r % (2 * k + 1) = r := Nat.mod_eq_of_lt (by omega)
                rcases hv_new with heq | heq
                · have hv := congrArg Fin.val (add_left_cancel (f.injective heq))
                  simp [mkFin, h1, hrmod] at hv; omega
                · have hv := congrArg Fin.val (add_left_cancel (f.injective heq))
                  simp [mkFin, h2, hrmod] at hv; omega
              have hv_ex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 * (n + 1) ∧ v = f (i₀ + mkFin r) := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_new
                rcases hv_new with hv | hv
                · exact ⟨2 * n + 1, by omega, by omega, hv⟩
                · exact ⟨2 * n + 2, by omega, by omega, hv⟩
              rw [if_neg hv_not_old] at ih'
              rw [if_pos hv_ex, finsetExp_apply, if_pos hv_new]
              omega
            · rw [finsetExp_apply, if_neg hv_new, add_zero]
              by_cases hold : ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 * n ∧ v = f (i₀ + mkFin r)
              · obtain ⟨r, hr1, hr2, hv_eq⟩ := hold
                rw [if_pos ⟨r, hr1, hr2, hv_eq⟩] at ih'
                rw [if_pos ⟨r, hr1, by omega, hv_eq⟩]
                exact ih'
              · rw [if_neg hold] at ih'
                split_ifs <;> omega
        have hr := hsum_range k (le_refl k)
        by_cases hvr : ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2 * k ∧ v = f (i₀ + mkFin r)
        · obtain ⟨r, hr1, hr2, hv_eq⟩ := hvr
          have hrmod : r % (2 * k + 1) = r := Nat.mod_eq_of_lt (by omega)
          have hne : f (i₀ + mkFin r) ≠ f i₀ := by
            intro heq
            have hin := f.injective heq
            have hv := congrArg Fin.val (add_left_cancel (show i₀ + mkFin r = i₀ + 0 by simpa using hin))
            simp [mkFin, hrmod] at hv; omega
          have hmem : v ∈ U.erase (f i₀) :=
            hv_eq ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
          rw [if_pos ⟨r, hr1, hr2, hv_eq⟩] at hr
          simpa [finsetExp_apply, hmem] using hr
        · rw [if_neg hvr] at hr
          exact hr.trans (Nat.zero_le _)
    -- Show varPrime K P ∈ Ass(R / I^{k+1})
    have hP_ass : varPrime K P ∈ associatedPrimes R (R ⧸ I ^ (k + 1)) := by
      rw [mem_associatedPrimes_quotient_iff]
      refine ⟨varPrime_isPrime K P, MvPolynomial.monomial d (1 : K), ?_⟩
      rw [hIpow, eq_comm, colon_monomial_eq_varPrime_iff]
      constructor
      · intro v hvP
        rw [← hIpow]
        rcases Finset.mem_union.mp hvP with hvP1 | hvP2
        · rcases Finset.mem_union.mp hvP1 with hvU | hvN1
          · obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hvU
            have h1 := oddCycle_add_vert_mem_pow K G k hk1 f hcyc i₀
            have hle : finsetExp U + Finsupp.single (f i₀) 1 ≤ d + Finsupp.single (f i₀) 1 := by
              intro w; simp only [d, Finsupp.add_apply]; omega
            rw [hIpow] at h1 ⊢
            exact monomial_mem_monomialIdeal_of_le hle h1
          · obtain ⟨_, u, huU, huv⟩ := (Finset.mem_filter.mp hvN1).2
            obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp huU
            have h1 : MvPolynomial.monomial (finsetExp (U.erase (f i₀))) (1 : K) *
                MvPolynomial.monomial (Finsupp.single (f i₀) 1 + Finsupp.single v 1) (1 : K) ∈ I ^ (k + 1) := by
              rw [pow_succ]
              exact Ideal.mul_mem_mul (hU_erase_mem i₀) (hedge_mem (f i₀) v huv)
            rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
            have hle : finsetExp (U.erase (f i₀)) + (Finsupp.single (f i₀) 1 + Finsupp.single v 1) ≤
                d + Finsupp.single v 1 := by
              intro w
              simp only [d, Finsupp.add_apply, finsetExp_apply, Finset.mem_erase, Finsupp.single_apply]
              by_cases hw : w = f i₀
              · subst hw; simp [U]
              · have : f i₀ ≠ w := Ne.symm hw
                simp [hw, this]
            rw [hIpow] at h1 ⊢
            exact monomial_mem_monomialIdeal_of_le hle h1
        · -- v ∈ P2: since P2 is minimal VC of G[V \ P1], v has neighbor w' ∈ V \ P
          have hnotvc : ¬ (inducedSubgraphClutter G (Finset.univ \ P1)).IsVertexCover (P2.erase v) := by
            intro hvc
            have heq := hP2min.2 (P2.erase v) hvc (Finset.erase_subset v P2)
            exact (Finset.mem_erase.mp (heq.symm ▸ hvP2)).1 rfl
          unfold Clutter.IsVertexCover at hnotvc
          push Not at hnotvc
          obtain ⟨e, he, hdisj⟩ := hnotvc
          have heG := (Finset.mem_filter.mp he).1
          have hesub := (Finset.mem_filter.mp he).2
          obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G e).mp heG
          obtain ⟨z, hz⟩ := hP2min.1 {u, w} he
          rw [Finset.mem_inter] at hz
          have hzv : z = v := by
            by_contra hne
            have : z ∈ P2.erase v ∩ {u, w} := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hz.1⟩, hz.2⟩
            rw [hdisj] at this; exact Finset.notMem_empty z this
          rw [hzv] at hz
          have hother : ∃ w' ∈ Finset.univ \ P, G.Adj v w' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.2 with hvu | hvw
            · refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwP => ?_⟩, hvu ▸ huw⟩
              rcases Finset.mem_union.mp hwP with hwP1 | hwP2
              · exact (Finset.mem_sdiff.mp (hesub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))).2 hwP1
              · have : w ∈ P2.erase v ∩ {u, w} := Finset.mem_inter.mpr
                  ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj (hvu ▸ huw)).symm, hwP2⟩, by simp⟩
                rw [hdisj] at this; exact Finset.notMem_empty w this
            · refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huP => ?_⟩, (hvw ▸ huw).symm⟩
              rcases Finset.mem_union.mp huP with huP1 | huP2
              · exact (Finset.mem_sdiff.mp (hesub (Finset.mem_insert_self u {w}))).2 huP1
              · have : u ∈ P2.erase v ∩ {u, w} := Finset.mem_inter.mpr
                  ⟨Finset.mem_erase.mpr ⟨G.ne_of_adj (hvw ▸ huw), huP2⟩, by simp⟩
                rw [hdisj] at this; exact Finset.notMem_empty u this
          obtain ⟨w', hw'compl, hvw'⟩ := hother
          have h1 : MvPolynomial.monomial (finsetExp (U.erase (f ⟨0, by omega⟩))) (1 : K) *
              MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single w' 1) (1 : K) ∈ I ^ (k + 1) := by
            rw [pow_succ]
            exact Ideal.mul_mem_mul (hU_erase_mem ⟨0, by omega⟩) (hedge_mem v w' hvw')
          rw [MvPolynomial.monomial_mul_monomial, mul_one] at h1
          have hle : finsetExp (U.erase (f ⟨0, by omega⟩)) + (Finsupp.single v 1 + Finsupp.single w' 1) ≤
              d + Finsupp.single v 1 := by
            intro q
            simp only [d, M, Finsupp.add_apply, finsetExp_apply, Finset.mem_erase, Finsupp.single_apply]
            by_cases hqw : w' = q
            · subst hqw; by_cases hqU : w' ∈ U <;> simp [hw'compl, hqU] <;> split_ifs <;> omega
            · by_cases hqU : q ∈ U <;> simp [hqw, hqU] <;> split_ifs <;> omega
          rw [hIpow] at h1 ⊢
          exact monomial_mem_monomialIdeal_of_le hle h1
      · -- For any e supported outside P, monomial (d + e) 1 ∉ I^{k+1}
        intro e heP hmem
        rw [← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff] at hmem
        obtain ⟨l, hlen, hlS, hle⟩ := hmem
        -- Every edge in l must have both endpoints in U
        have hl_in_U : ∀ a ∈ l, ∀ v : V, v ∉ U → a v = 0 := by
          intro a hal v hvU
          obtain ⟨edge, hedge, rfl⟩ := hlS a hal
          obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
          by_contra hne0
          have hv_mem : v ∈ ({u, w} : Finset V) := by
            by_contra hnot; rw [finsetExp_apply, if_neg hnot] at hne0; exact hne0 rfl
          have ha_le : finsetExp ({u, w} : Finset V) ≤ d + e := by
            have hl_ge : ∀ L : List (V →₀ ℕ), ∀ b ∈ L, b ≤ L.sum := by
              intro L; induction L with
              | nil => intro _ h; simp at h
              | cons x xs ihL =>
                intro b hb; rw [List.sum_cons]
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact le_self_add
                · exact (ihL b hb').trans le_add_self
            exact (hl_ge l _ hal).trans hle
          -- If v ∈ P \ U, then (d + e) v = 0, contradicting finsetExp {u, w} ≤ d + e
          by_cases hvP : v ∈ P
          · have h1 : 1 ≤ (d + e) v := (finsetExp_le_iff ({u, w} : Finset V) (d + e)).mp ha_le v hv_mem
            have hev : e v = 0 := heP v hvP
            have hMv : M v = 0 := by simp [M, finsetExp_apply, hvP]
            have hUv : finsetExp U v = 0 := by simp [finsetExp_apply, hvU]
            simp only [d, Finsupp.add_apply, hev, hMv, hUv] at h1
            omega
          · -- v ∉ P: pick the other endpoint z adjacent to v with (d + e) z >= 1
            have hother : ∃ z : V, G.Adj v z ∧ 1 ≤ (d + e) z := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
              rcases hv_mem with hvu | hvw
              · exact ⟨w, hvu ▸ huw, (finsetExp_le_iff ({u, w} : Finset V) (d + e)).mp ha_le w (by simp)⟩
              · exact ⟨u, (hvw ▸ huw).symm, (finsetExp_le_iff ({u, w} : Finset V) (d + e)).mp ha_le u (by simp)⟩
            obtain ⟨z, hvz, hzpos⟩ := hother
            by_cases hzP : z ∈ P
            · have hez : e z = 0 := heP z hzP
              have hMz : M z = 0 := by simp [M, finsetExp_apply, hzP]
              have hzU : z ∈ U := by
                by_contra hzU
                have hUz : finsetExp U z = 0 := by simp [finsetExp_apply, hzU]
                simp only [d, Finsupp.add_apply, hez, hMz, hUz] at hzpos; omega
              have hvN1 : v ∈ N1 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU, z, hzU, hvz.symm⟩
              exact hvP (Finset.mem_union_left P2 (Finset.mem_union_right U hvN1))
            · have hvz_edge : ({v, z} : Finset V) ∈ (inducedSubgraphClutter G (Finset.univ \ P1)).edges := by
                refine Finset.mem_filter.mpr ⟨(Clutter.mem_ofGraph_edges_iff G _).mpr ⟨v, z, hvz, rfl⟩, ?_⟩
                intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hvP (Finset.mem_union_left P2 h)⟩
                · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hzP (Finset.mem_union_left P2 h)⟩
              obtain ⟨q, hq⟩ := hP2min.1 {v, z} hvz_edge
              rw [Finset.mem_inter] at hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq.2 with rfl | rfl
              · exact hvP (Finset.mem_union_right P1 hq.1)
              · exact hzP (Finset.mem_union_right P1 hq.1)
        -- Sum over U: 2 * (k + 1) ≤ |U| = 2k + 1, contradiction!
        have hlhs : ∑ v ∈ U, l.sum v = 2 * (k + 1) := by
          have hsum_list : ∀ L : List (V →₀ ℕ), (∀ a ∈ L, a ∈ S) → (∀ a ∈ L, ∀ v, v ∉ U → a v = 0) →
              ∑ v ∈ U, L.sum v = 2 * L.length := by
            intro L; induction L with
            | nil => intro _ _; simp
            | cons a as ihL =>
              intro haS ha0
              rw [List.sum_cons, List.length_cons]
              have hsplit : ∑ v ∈ U, (a + as.sum) v = (∑ v ∈ U, a v) + ∑ v ∈ U, as.sum v := by
                simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
              rw [hsplit, ihL (fun b hb => haS b (List.mem_cons_of_mem a hb))
                (fun b hb => ha0 b (List.mem_cons_of_mem a hb))]
              obtain ⟨edge, hedge, rfl⟩ := haS a List.mem_cons_self
              obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
              have huU : u ∈ U := by by_contra h; have := ha0 _ List.mem_cons_self u h; simp [finsetExp_apply] at this
              have hwU : w ∈ U := by by_contra h; have := ha0 _ List.mem_cons_self w h; simp [finsetExp_apply] at this
              have ha_sum : ∑ v ∈ U, finsetExp ({u, w} : Finset V) v = 2 := by
                simp_rw [finsetExp_apply]; rw [Finset.sum_boole, Nat.cast_id]
                have hfilt : U.filter (fun v => v ∈ ({u, w} : Finset V)) = {u, w} := by
                  ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => by rcases h with rfl | rfl <;> simp [huU, hwU]⟩
                rw [hfilt, Finset.card_pair (G.ne_of_adj huw)]
              omega
          rw [hsum_list l hlS hl_in_U, hlen]
        have hrhs : ∑ v ∈ U, l.sum v ≤ 2 * k + 1 := by
          have h1 : ∑ v ∈ U, l.sum v ≤ ∑ v ∈ U, (d + e) v := Finset.sum_le_sum fun v _ => hle v
          have h2 : ∑ v ∈ U, (d + e) v = U.card := by
            have hterm : ∀ v ∈ U, (d + e) v = 1 := fun v hvU => by
              have hvP : v ∈ P := Finset.mem_union_left P2 (Finset.mem_union_left N1 hvU)
              have hev : e v = 0 := heP v hvP
              have hMv : M v = 0 := by simp [M, finsetExp_apply, hvP]
              simp [d, Finsupp.add_apply, finsetExp_apply, hvU, hev, hMv]
            rw [Finset.sum_congr rfl hterm]; simp
          have hUcard : U.card = 2 * k + 1 := by
            rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
          omega
        omega
    -- By NTF, varPrime K P ∈ Ass(R/I), so P is a minimal vertex cover of G
    have hP_min : (Clutter.ofGraph G).IsMinVertexCover P :=
      (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K (Clutter.ofGraph G) P).mp
        (hntf.2 (k + 1) (by omega) hP_ass)
    -- Contradiction: P.erase (f 0) is STILL a vertex cover of G!
    let u₀ : V := f ⟨0, by omega⟩
    have hu₀U : u₀ ∈ U := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hu₀P : u₀ ∈ P := Finset.mem_union_left P2 (Finset.mem_union_left N1 hu₀U)
    have herase_vc : (Clutter.ofGraph G).IsVertexCover (P.erase u₀) := by
      intro e he
      obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G e).mp he
      by_cases hu : u = u₀
      · subst hu
        have hwP1 : w ∈ P1 := by
          by_cases hwU : w ∈ U
          · exact Finset.mem_union_left N1 hwU
          · exact Finset.mem_union_right U (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwU, u₀, hu₀U, huw⟩)
        exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj huw).symm, Finset.mem_union_left P2 hwP1⟩, by simp⟩⟩
      · by_cases hw : w = u₀
        · subst hw
          have huP1 : u ∈ P1 := by
            by_cases huU : u ∈ U
            · exact Finset.mem_union_left N1 huU
            · exact Finset.mem_union_right U (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huU, u₀, hu₀U, huw.symm⟩)
          exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨G.ne_of_adj huw, Finset.mem_union_left P2 huP1⟩, by simp⟩⟩
        · obtain ⟨z, hz⟩ := hP_min.1 {u, w} ((Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, w, huw, rfl⟩)
          rw [Finset.mem_inter] at hz
          have hzne : z ≠ u₀ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.2 with rfl | rfl <;> assumption
          exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hzne, hz.1⟩, hz.2⟩⟩
    have heq := hP_min.2 (P.erase u₀) herase_vc (Finset.erase_subset u₀ P)
    exact (Finset.mem_erase.mp (heq.symm ▸ hu₀P)).1 rfl

/-- Comparability graph: arises from a poset ordering on `V`. -/
def IsComparabilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (_ : PartialOrder V), ∀ u v : V, G.Adj u v ↔ u < v ∨ v < u

/-- Clutter of maximal nonempty cliques of a finite simple graph. -/
def Clutter.maximalCliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Clutter V where
  edges := Finset.univ.filter (fun S : Finset V =>
    S.Nonempty ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∧
    ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) → S ⊆ T → T = S)
  nonempty_mem := fun _ h => (Finset.mem_filter.mp h).2.1
  antichain := fun e₁ h₁ e₂ h₂ hsub =>
    ((Finset.mem_filter.mp h₁).2.2.2 e₂ (Finset.mem_filter.mp h₂).2.2.1 hsub).symm

/-- Theorem 4.51 (`compara-ntf-normal`): Maximal clique clutter of a comparability graph has NTF edge ideal. -/
def claim_14 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsComparabilityGraph G →
    IsNormallyTorsionFree (edgeIdeal K (Clutter.maximalCliques G))

theorem prove_claim_14 : claim_14 := by
  intro V _ _ K _ G _ ⟨po, hcomp⟩
  classical
  letI : PartialOrder V := po
  let S : Finset V := Finset.univ.filter (fun v => ∀ u : V, ¬ u < v)
  let T : Finset V := Finset.univ.filter (fun v => ∀ u : V, ¬ v < u)
  let E : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter
    (fun p => p.1 < p.2 ∧ ∀ z : V, ¬ (p.1 < z ∧ z < p.2))
  have hmfmc : (Clutter.maximalCliques G).HasMFMC := by
    refine (Clutter.maximalCliques G).hasMFMC_of_dag E S T (· < ·) lt_irrefl (fun _ _ _ => lt_trans)
      (fun e he => (Finset.mem_filter.mp he).2.1) ?_ ?_
    · -- Every S-T path in the Hasse DAG has toFinset a maximal nonempty clique of G
      intro p ⟨hpne, _, hhd, hlast, hwalk⟩
      have hpw_lt_all : ∀ q : List V, IsDiWalk E q → q.Pairwise (· < ·) := by
        intro q
        induction q with
        | nil => intro _; simp
        | cons a rest ih =>
          intro hq
          cases rest with
          | nil => simp
          | cons b rest' =>
            have ih' := ih hq.2
            rw [List.pairwise_cons]
            have hab : a < b := (Finset.mem_filter.mp hq.1).2.1
            refine ⟨fun c hc => ?_, ih'⟩
            rcases List.mem_cons.mp hc with hcb | hc'
            · exact hcb ▸ hab
            · exact lt_trans hab ((List.pairwise_cons.mp ih').1 c hc')
      have hpw_lt : p.Pairwise (· < ·) := hpw_lt_all p hwalk
      have hcliq : ∀ u ∈ p.toFinset, ∀ v ∈ p.toFinset, u ≠ v → G.Adj u v := by
        intro u hu v hv huv
        rw [List.mem_toFinset] at hu hv
        have hcomp_all : ∀ q : List V, q.Pairwise (· < ·) → u ∈ q → v ∈ q → u < v ∨ v < u := by
          intro q
          induction q with
          | nil => intro _ h; simp at h
          | cons a rest ih =>
            intro hpw huq hvq
            obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hpw
            rcases List.mem_cons.mp huq with rfl | hu' <;> rcases List.mem_cons.mp hvq with rfl | hv'
            · exact False.elim (huv rfl)
            · exact Or.inl (ha v hv')
            · exact Or.inr (ha u hu')
            · exact ih hrest hu' hv'
        exact (hcomp u v).mpr (hcomp_all p hpw_lt hu hv)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hcliq, ?_⟩
      · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil p hpne
        exact ⟨v, List.mem_toFinset.mpr hv⟩
      · intro Q hQ hsub
        apply Finset.Subset.antisymm _ hsub
        intro z hzQ
        by_contra hzp
        have hzp' : z ∉ p := fun h => hzp (List.mem_toFinset.mpr h)
        -- z is comparable to every vertex of p
        have hzcomp : ∀ v ∈ p, z < v ∨ v < z := fun v hv => by
          have hvQ : v ∈ Q := hsub (List.mem_toFinset.mpr hv)
          have hne : z ≠ v := fun heq => hzp' (heq ▸ hv)
          exact (hcomp z v).mp (hQ z hzQ v hvQ hne)
        -- Cannot have z < p.head (since p.head ∈ S is minimal)
        have hhd_lt_z : p.head hpne < z := by
          rcases hzcomp (p.head hpne) (List.head_mem hpne) with hlt | hgt
          · exact False.elim ((Finset.mem_filter.mp (hhd hpne)).2 z hlt)
          · exact hgt
        -- Cannot have p.getLast < z (since p.getLast ∈ T is maximal)
        have hz_lt_last : z < p.getLast hpne := by
          rcases hzcomp (p.getLast hpne) (List.getLast_mem hpne) with hlt | hgt
          · exact hlt
          · exact False.elim ((Finset.mem_filter.mp (hlast hpne)).2 z hgt)
        -- Find consecutive pair (a, b) in p with a < z < b, contradicting covering relation!
        have hfind : ∀ L : List V, (hL : L ≠ []) → IsDiWalk E L →
            L.head hL < z → z < L.getLast hL → (∀ v ∈ L, z < v ∨ v < z) → False := by
          intro L
          induction L with
          | nil => intro hL; exact False.elim (hL rfl)
          | cons a rest ihL =>
            intro hL hwalkL hhead htail hcmp
            cases rest with
            | nil =>
              simp only [List.head_cons, List.getLast_singleton] at hhead htail
              exact lt_irrefl a (lt_trans hhead htail)
            | cons b rest' =>
              simp only [List.head_cons] at hhead
              rcases hcmp b (List.mem_cons_of_mem a List.mem_cons_self) with hzb | hbz
              · exact (Finset.mem_filter.mp hwalkL.1).2.2 z ⟨hhead, hzb⟩
              · exact ihL (List.cons_ne_nil _ _) hwalkL.2 (by simpa using hbz)
                  (by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at htail)
                  (fun v hv => hcmp v (List.mem_cons_of_mem a hv))
        exact hfind p hpne hwalk hhd_lt_z hz_lt_last hzcomp
    · -- Every maximal nonempty clique e of G sorts into an S-T path in the Hasse DAG
      intro e he
      obtain ⟨hne, hcliq, hmax⟩ := (Finset.mem_filter.mp he).2
      -- Sort e strictly increasingly by induction on e.card
      have hsort : ∀ (n : ℕ) (A : Finset V), A.card = n →
          (∀ u ∈ A, ∀ v ∈ A, u ≠ v → u < v ∨ v < u) →
          ∃ p : List V, p.Nodup ∧ p.Pairwise (· < ·) ∧ p.toFinset = A := by
        intro n
        induction n with
        | zero =>
          intro A hcard _
          exact ⟨[], List.nodup_nil, List.Pairwise.nil, by simp [Finset.card_eq_zero.mp hcard]⟩
        | succ n ih =>
          intro A hcard htot
          have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
          -- Find minimum element of A in the poset ordering (since A is finite & totally ordered)
          have hmin : ∃ a ∈ A, ∀ b ∈ A, b ≠ a → a < b := by
            clear hcard ih
            induction A using Finset.induction_on with
            | empty => exact False.elim (Finset.not_nonempty_empty hAne)
            | insert x s hxs ihs =>
              by_cases hs : s.Nonempty
              · obtain ⟨m, hm, hmless⟩ := ihs (fun u hu v hv =>
                  htot u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)) hs
                have hxm_ne : x ≠ m := fun heq => hxs (heq ▸ hm)
                rcases htot x (Finset.mem_insert_self x s) m (Finset.mem_insert_of_mem hm) hxm_ne with hxm | hmx
                · refine ⟨x, Finset.mem_insert_self x s, fun b hb hbx => ?_⟩
                  rcases Finset.mem_insert.mp hb with rfl | hbs
                  · exact False.elim (hbx rfl)
                  · by_cases hbm : b = m
                    · exact hbm ▸ hxm
                    · exact lt_trans hxm (hmless b hbs hbm)
                · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb hbm => ?_⟩
                  rcases Finset.mem_insert.mp hb with rfl | hbs
                  · exact hmx
                  · exact hmless b hbs hbm
              · rw [Finset.not_nonempty_iff_eq_empty] at hs
                subst hs
                exact ⟨x, Finset.mem_singleton_self x, fun b hb hbx => False.elim (hbx (Finset.mem_singleton.mp hb))⟩
          obtain ⟨a, haA, hamin⟩ := hmin
          have hcard' : (A.erase a).card = n := by rw [Finset.card_erase_of_mem haA, hcard]; omega
          obtain ⟨p', hp'nd, hp'lt, hp'set⟩ := ih (A.erase a) hcard' (fun u hu v hv =>
            htot u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
          have ha_not_p' : a ∉ p' := fun h => (Finset.mem_erase.mp (hp'set ▸ List.mem_toFinset.mpr h)).1 rfl
          refine ⟨a :: p', List.nodup_cons.mpr ⟨ha_not_p', hp'nd⟩,
            List.pairwise_cons.mpr ⟨fun b hb => ?_, hp'lt⟩, ?_⟩
          · have hb' := Finset.mem_erase.mp (hp'set ▸ List.mem_toFinset.mpr hb)
            exact hamin b hb'.2 hb'.1
          · rw [List.toFinset_cons, hp'set, Finset.insert_erase haA]
      obtain ⟨p, hpnd, hplt, hpset⟩ := hsort e.card e rfl (fun u hu v hv huv => (hcomp u v).mp (hcliq u hu v hv huv))
      have hpne : p ≠ [] := fun h => by rw [h, List.toFinset_nil] at hpset; exact hne.ne_empty hpset.symm
      -- Helper: any z comparable to all of e must belong to e (by maximality of e)
      have hmax_mem : ∀ z : V, (∀ v ∈ e, z ≠ v → z < v ∨ v < z) → z ∈ e := by
        intro z hz
        have hcliq_ins : ∀ u ∈ insert z e, ∀ v ∈ insert z e, u ≠ v → G.Adj u v := by
          intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hue <;> rcases Finset.mem_insert.mp hv with rfl | hve
          · exact False.elim (huv rfl)
          · exact (hcomp u v).mpr (hz v hve huv)
          · exact (hcomp u v).mpr ((hz u hue huv.symm).symm)
          · exact hcliq u hue v hve huv
        have heq := hmax (insert z e) hcliq_ins (Finset.subset_insert z e)
        exact heq ▸ Finset.mem_insert_self z e
      -- Check head ∈ S, last ∈ T, and consecutive pairs are in E
      have hhd_S : ∀ h, p.head h ∈ S := fun h => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hzlt => ?_⟩
        have hz_lt_all : ∀ v ∈ e, z < v := by
          intro v hve
          have hvp : v ∈ p := List.mem_toFinset.mp (hpset ▸ hve)
          cases hp_eq : p with
          | nil => exact False.elim (h hp_eq)
          | cons a rest =>
            simp only [hp_eq, List.head_cons] at hzlt
            rw [hp_eq] at hvp hplt
            rcases List.mem_cons.mp hvp with rfl | hv'
            · exact hzlt
            · exact lt_trans hzlt ((List.pairwise_cons.mp hplt).1 v hv')
        have hze : z ∈ e := hmax_mem z (fun v hve _ => Or.inl (hz_lt_all v hve))
        exact lt_irrefl z (hz_lt_all z hze)
      have hlast_T : ∀ h, p.getLast h ∈ T := fun h => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hzgt => ?_⟩
        have hall_lt_z : ∀ v ∈ e, v < z := by
          intro v hve
          have hvp : v ∈ p := List.mem_toFinset.mp (hpset ▸ hve)
          by_cases hvlast : v = p.getLast h
          · exact hvlast ▸ hzgt
          · obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hvp
            have hl2_ne : l₂ ≠ [] := by
              intro hnil; subst hnil
              have : p.getLast h = v := (list_getLast_congr h (by simp) hsp).trans (by simp)
              exact hvlast this.symm
            have hgl : p.getLast h ∈ l₂ := by
              have : p.getLast h = l₂.getLast hl2_ne :=
                (list_getLast_congr h (by simp [hl2_ne]) hsp).trans
                  (list_getLast_append_right l₁ (List.cons_ne_nil _ _)) |>.trans (List.getLast_cons hl2_ne)
              rw [this]; exact List.getLast_mem hl2_ne
            have hpw := (List.pairwise_append.mp (hsp ▸ hplt)).2.1
            exact lt_trans ((List.pairwise_cons.mp hpw).1 _ hgl) hzgt
        have hze : z ∈ e := hmax_mem z (fun v hve _ => Or.inr (hall_lt_z v hve))
        exact lt_irrefl z (hall_lt_z z hze)
      have hwalk_E : IsDiWalk E p := by
        have hgen : ∀ L : List V, (∀ x ∈ L, x ∈ p) → L.Pairwise (· < ·) →
            (∀ a b, (∃ l₁ l₂, L = l₁ ++ a :: b :: l₂) → ∀ v ∈ p, v ≤ a ∨ b ≤ v) → IsDiWalk E L := by
          intro L
          induction L with
          | nil => intro _ _ _; trivial
          | cons a rest ihL =>
            intro hsub hpw hconsec
            cases rest with
            | nil => trivial
            | cons b rest' =>
              have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hab, fun z ⟨haz, hzb⟩ => ?_⟩, ?_⟩
              · have hze : z ∈ e := hmax_mem z (fun v hve _ => by
                  rcases hconsec a b ⟨[], rest', rfl⟩ v (List.mem_toFinset.mp (hpset ▸ hve)) with hva | hbv
                  · exact Or.inr (lt_of_le_of_lt hva haz)
                  · exact Or.inl (lt_of_lt_of_le hzb hbv))
                rcases hconsec a b ⟨[], rest', rfl⟩ z (List.mem_toFinset.mp (hpset ▸ hze)) with hza | hbz
                · exact lt_irrefl a (lt_of_lt_of_le haz hza)
                · exact lt_irrefl z (lt_of_lt_of_le hzb hbz)
              · exact ihL (fun x hx => hsub x (List.mem_cons_of_mem a hx))
                  (List.pairwise_cons.mp hpw).2
                  (fun a' b' ⟨l₁, l₂, hsp⟩ => hconsec a' b' ⟨a :: l₁, l₂, by simp [hsp]⟩)
        refine hgen p (fun _ h => h) hplt (fun a b ⟨l₁, l₂, hsp⟩ v hvp => ?_)
        have hpw := hsp ▸ hplt
        rw [hsp] at hvp
        rcases List.mem_append.mp hvp with hv1 | hv2
        · exact Or.inl (le_of_lt ((List.pairwise_append.mp hpw).2.2 v hv1 a List.mem_cons_self))
        · rcases List.mem_cons.mp hv2 with rfl | hv3
          · exact Or.inl (le_refl v)
          · rcases List.mem_cons.mp hv3 with rfl | hv4
            · exact Or.inr (le_refl v)
            · have hpw2 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
              exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw2).1 v hv4))
      exact ⟨p, ⟨hpne, hpnd, hhd_S, hlast_T, hwalk_E⟩, hpset⟩
  exact hmfmc.isNormallyTorsionFree K

/-- Minimal primes of a clutter edge ideal are associated primes of every positive power `I^t`. -/
lemma edgeIdeal_minimalPrimes_subset_associatedPrimes_pow {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (C : Clutter V) {t : ℕ} (ht : 1 ≤ t) :
    (edgeIdeal K C).minimalPrimes ⊆
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (edgeIdeal K C) ^ t) := by
  set R := MvPolynomial V K
  set I := edgeIdeal K C
  set S : Set (V →₀ ℕ) := finsetExp '' (C.edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K C
  have hIpow : I ^ t = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
      l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by
    rw [hIS, monomialIdeal_pow]
  intro p hp
  rw [edgeIdeal_minimalPrimes_eq_associatedPrimes] at hp
  have hp' : p ∈ associatedPrimes R (R ⧸ monomialIdeal K S) := hIS ▸ hp
  obtain ⟨⟨W, rfl⟩, _⟩ := associatedPrime_monomialIdeal_spec S hp'
  have hWmin : C.IsMinVertexCover W := (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K C W).mp hp
  by_cases hWe : W = ∅
  · subst hWe
    have hE0 : C.edges = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he; obtain ⟨v, hv⟩ := hWmin.1 e he; simp at hv
    have hIbot : I = ⊥ := by
      dsimp only [I]; rw [edgeIdeal, Ideal.span_eq_bot]
      rintro _ ⟨e, he, rfl⟩; rw [hE0] at he; exact False.elim (Finset.notMem_empty e he)
    have hpowbot : I ^ t = ⊥ := by rw [hIbot, Ideal.bot_pow (by omega : t ≠ 0)]
    rwa [hpowbot, ← hIbot]
  · obtain ⟨v₀, hv₀W⟩ := Finset.nonempty_iff_ne_empty.mpr hWe
    -- For every v ∈ W, there exists e_v ∈ C.edges with e_v ∩ W = {v}
    have hex_edge : ∀ v ∈ W, ∃ e ∈ C.edges, v ∈ e ∧ ∀ u ∈ e, u ∈ W → u = v := by
      intro v hvW
      have hnotvc : ¬ C.IsVertexCover (W.erase v) := by
        intro hvc
        have heq := hWmin.2 (W.erase v) hvc (Finset.erase_subset v W)
        exact (Finset.mem_erase.mp (heq.symm ▸ hvW)).1 rfl
      unfold Clutter.IsVertexCover at hnotvc
      push Not at hnotvc
      obtain ⟨e, he, hdisj⟩ := hnotvc
      obtain ⟨u, hu⟩ := hWmin.1 e he
      rw [Finset.mem_inter] at hu
      have huv : u = v := by
        by_contra hne
        have : u ∈ W.erase v ∩ e := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hu.1⟩, hu.2⟩
        rw [hdisj] at this; exact Finset.notMem_empty u this
      refine ⟨e, he, huv ▸ hu.2, fun w hwe hwW => ?_⟩
      by_contra hne
      have : w ∈ W.erase v ∩ e := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hwW⟩, hwe⟩
      rw [hdisj] at this; exact Finset.notMem_empty w this
    obtain ⟨e₀, he₀, hv₀e₀, he₀uniq⟩ := hex_edge v₀ hv₀W
    set d : V →₀ ℕ := (t - 1) • Finsupp.single v₀ 1 + t • finsetExp (Finset.univ \ W)
    rw [mem_associatedPrimes_quotient_iff]
    refine ⟨varPrime_isPrime K W, MvPolynomial.monomial d (1 : K), ?_⟩
    rw [hIpow, eq_comm, colon_monomial_eq_varPrime_iff]
    constructor
    · intro v hvW
      rw [← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff]
      obtain ⟨ev, hev, hvev, hevuniq⟩ := hex_edge v hvW
      refine ⟨finsetExp ev :: List.replicate (t - 1) (finsetExp e₀), ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_replicate]; omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hrep
        · exact ⟨ev, hev, rfl⟩
        · rw [List.eq_of_mem_replicate hrep]; exact ⟨e₀, he₀, rfl⟩
      · intro q
        rw [List.sum_cons, List.sum_replicate, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        simp only [d, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsetExp_apply,
          Finsupp.single_apply, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hqW : q ∈ W
        · have h1 : (if q ∈ ev then (1 : ℕ) else 0) ≤ if v = q then 1 else 0 := by
            by_cases hqev : q ∈ ev
            · have heq := hevuniq q hqev hqW
              subst heq; simp [hqev]
            · simp [hqev]
          have h2 : (if q ∈ e₀ then (1 : ℕ) else 0) ≤ if v₀ = q then 1 else 0 := by
            by_cases hqe₀ : q ∈ e₀
            · have heq := he₀uniq q hqe₀ hqW
              subst heq; simp [hqe₀]
            · simp [hqe₀]
          have h3 : (t - 1) * (if q ∈ e₀ then (1 : ℕ) else 0) ≤ (t - 1) * (if v₀ = q then 1 else 0) :=
            Nat.mul_le_mul_left (t - 1) h2
          omega
        · have h1 : (if q ∈ ev then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
          have h2 : (if q ∈ e₀ then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
          have h3 : (t - 1) * (if q ∈ e₀ then (1 : ℕ) else 0) ≤ t - 1 := by
            simpa using Nat.mul_le_mul_left (t - 1) h2
          simp only [hqW, not_false_eq_true, ↓reduceIte, mul_one]
          omega
    · intro e' he'W hmem
      rw [← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff] at hmem
      obtain ⟨l, hlen, hlS, hle⟩ := hmem
      -- Sum over W: LHS >= l.length = t, RHS = t - 1, contradiction!
      have hlist_sum : ∀ L : List (V →₀ ℕ), (∀ a ∈ L, a ∈ S) → L.length ≤ ∑ v ∈ W, L.sum v := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a as ihL =>
          intro haS
          rw [List.length_cons, List.sum_cons]
          have hsplit : ∑ v ∈ W, (a + as.sum) v = (∑ v ∈ W, a v) + ∑ v ∈ W, as.sum v := by
            simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
          rw [hsplit]
          obtain ⟨edge, hedge, rfl⟩ := haS a List.mem_cons_self
          obtain ⟨u, hu⟩ := hWmin.1 edge hedge
          rw [Finset.mem_inter] at hu
          have h1 : 1 ≤ ∑ v ∈ W, finsetExp edge v := by
            calc 1 = finsetExp edge u := by simp [finsetExp_apply, hu.2]
              _ ≤ ∑ v ∈ W, finsetExp edge v :=
                Finset.single_le_sum (f := fun v => finsetExp edge v) (fun _ _ => Nat.zero_le _) hu.1
          have h2 := ihL (fun b hb => haS b (List.mem_cons_of_mem _ hb))
          omega
      have hlhs : t ≤ ∑ v ∈ W, l.sum v := hlen ▸ hlist_sum l hlS
      have hmid : ∑ v ∈ W, l.sum v ≤ ∑ v ∈ W, (d + e') v := Finset.sum_le_sum fun v _ => hle v
      have hrhs : ∑ v ∈ W, (d + e') v = t - 1 := by
        have hterm : ∀ v ∈ W, (d + e') v = if v₀ = v then t - 1 else 0 := fun v hvW => by
          have hev : e' v = 0 := he'W v hvW
          simp only [d, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsetExp_apply,
            Finset.mem_sdiff, Finset.mem_univ, true_and, hvW, not_true_eq_false, ↓reduceIte,
            mul_zero, add_zero, hev, Finsupp.single_apply]
          by_cases h : v₀ = v <;> simp [h]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hv₀W]
      omega

/-- Lemma 4.9 (`cycle`): Associated primes of powers of the edge ideal of an odd cycle `C_{2k+1}`. -/
def claim_13 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (e : V ≃ Fin (2 * k + 1)),
    1 ≤ k →
    (∀ u v : V, G.Adj u v ↔ e v = e u + 1 ∨ e u = e v + 1) →
    (∀ t : ℕ, 1 ≤ t → t ≤ k →
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) =
        (graphEdgeIdeal K G).minimalPrimes) ∧
    (∀ t : ℕ, k + 1 ≤ t →
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) =
        (graphEdgeIdeal K G).minimalPrimes ∪ {maxHomogIdeal K} ∧
      ∃ d : V →₀ ℕ, (∑ v : V, d v = 2 * t - 1) ∧
        ((graphEdgeIdeal K G) ^ t).colon {MvPolynomial.monomial d (1 : K)} = maxHomogIdeal K)

lemma oddCycle_associatedPrime_ne_max_mem_minimalPrimes
    {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (e : V ≃ Fin (2 * k + 1)) (hk : 1 ≤ k)
    (hG : ∀ u v : V, G.Adj u v ↔ e v = e u + 1 ∨ e u = e v + 1) :
    ∀ t : ℕ, 1 ≤ t → ∀ p : Ideal (MvPolynomial V K),
      p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) →
      p ≠ maxHomogIdeal K → p ∈ (graphEdgeIdeal K G).minimalPrimes := by
  classical
  set R := MvPolynomial V K
  set I := graphEdgeIdeal K G
  set S : Set (V →₀ ℕ) := finsetExp '' ((Clutter.ofGraph G).edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K (Clutter.ofGraph G)
  have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  intro t ht p hp hpne
  have hIpow : I ^ t = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
      l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by rw [hIS, monomialIdeal_pow]
  have hp' : p ∈ associatedPrimes R (R ⧸ monomialIdeal K _) := hIpow ▸ hp
  obtain ⟨⟨A, rfl⟩, ⟨d, hcolon⟩⟩ := associatedPrime_monomialIdeal_spec _ hp'
  have hAne : A ≠ Finset.univ := fun heq => hpne (by rw [heq]; rfl)
  obtain ⟨v₀, hv₀A⟩ : ∃ v₀ : V, v₀ ∉ A := by
    by_contra hall; push Not at hall
    exact hAne (Finset.eq_univ_iff_forall.mpr hall)
  set i₀ : Fin (2 * k + 1) := e v₀
  have hstub_indent : True := trivial
  have hres : varPrime K A ∈ I.minimalPrimes := by
    let mkFin : ℕ → Fin (2 * k + 1) := fun r => ⟨r % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    set w₁ : V := e.symm (i₀ + 1)
    set w₂ : V := e.symm (i₀ + ⟨2 * k, by omega⟩)
    have hGw₁ : G.Adj v₀ w₁ := (hG v₀ w₁).mpr (Or.inl (by simp [w₁, i₀]))
    have hGw₂ : G.Adj v₀ w₂ := (hG v₀ w₂).mpr (Or.inr (by
      simp only [w₂, e.apply_symm_apply, i₀]
      ext
      simp only [Fin.val_add, Fin.val_one', h1mod]
      rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt (e v₀).2]))
    have hw₁ne : w₁ ≠ v₀ := (G.ne_of_adj hGw₁).symm
    have hw₂ne : w₂ ≠ v₀ := (G.ne_of_adj hGw₂).symm
    have hw₁₂ne : w₁ ≠ w₂ := by
      intro heq
      have h1 := add_left_cancel (e.symm.injective heq)
      have hv := congrArg Fin.val h1
      simp [Fin.val_one', h1mod] at hv; omega
    -- Define clutter C'' with edges {w₁}, {w₂}, and edges of G disjoint from {v₀, w₁, w₂}
    let bad : Finset V := {v₀, w₁, w₂}
    let C'' : Clutter V := {
      edges := insert ({w₁} : Finset V) (insert ({w₂} : Finset V)
        ((Clutter.ofGraph G).edges.filter (fun f => Disjoint f bad)))
      nonempty_mem := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_filter] at hf
        rcases hf with rfl | rfl | ⟨hfE, _⟩
        · exact Finset.singleton_nonempty w₁
        · exact Finset.singleton_nonempty w₂
        · exact (Clutter.ofGraph G).nonempty_mem f hfE
      antichain := by
        intro f₁ hf₁ f₂ hf₂ hsub
        simp only [Finset.mem_insert, Finset.mem_filter] at hf₁ hf₂
        have hcard2 : ∀ f ∈ (Clutter.ofGraph G).edges, f.card = 2 := by
          intro f hf
          obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G f).mp hf
          exact Finset.card_pair (G.ne_of_adj huw)
        rcases hf₁ with rfl | rfl | ⟨hf₁E, hf₁d⟩ <;> rcases hf₂ with rfl | rfl | ⟨hf₂E, hf₂d⟩
        · rfl
        · exfalso; exact hw₁₂ne (Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self w₁)))
        · exfalso; exact Finset.disjoint_left.mp hf₂d (hsub (Finset.mem_singleton_self w₁)) (by simp [bad])
        · exfalso; exact hw₁₂ne.symm (Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self w₂)))
        · rfl
        · exfalso; exact Finset.disjoint_left.mp hf₂d (hsub (Finset.mem_singleton_self w₂)) (by simp [bad])
        · exfalso; have := Finset.card_le_card hsub; rw [hcard2 _ hf₁E, Finset.card_singleton] at this; omega
        · exfalso; have := Finset.card_le_card hsub; rw [hcard2 _ hf₁E, Finset.card_singleton] at this; omega
        · exact (Clutter.ofGraph G).antichain f₁ hf₁E f₂ hf₂E hsub
    }
    -- Show C'' has MFMC via 2-layer DAG with S ∩ T = {w₁, w₂}
    let idx : V → ℕ := fun v => ((e v).1 + (2 * k + 1) - i₀.1) % (2 * k + 1)
    have hidx_spec : ∀ v : V, e v = i₀ + ⟨idx v, Nat.mod_lt _ (by omega)⟩ := fun v => by
      ext
      simp only [Fin.val_add, idx]
      have h1 : (i₀.1 + ((e v).1 + (2 * k + 1) - i₀.1) % (2 * k + 1)) % (2 * k + 1) =
          (i₀.1 + ((e v).1 + (2 * k + 1) - i₀.1)) % (2 * k + 1) := Nat.add_mod_mod _ _ _
      rw [h1]
      have h2 : i₀.1 + ((e v).1 + (2 * k + 1) - i₀.1) = (e v).1 + (2 * k + 1) := by have := i₀.2; omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (e v).2]
    have hidx_bad : ∀ v : V, v ∈ bad ↔ idx v = 0 ∨ idx v = 1 ∨ idx v = 2 * k := by
      intro v
      have h0 : idx v = 0 ↔ v = v₀ := by
        constructor
        · intro h0
          have hv := hidx_spec v
          have hfin : (⟨idx v, Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = 0 := by ext; exact h0
          rw [hfin] at hv
          exact e.injective (by simpa [i₀] using hv)
        · rintro rfl; simp [idx, i₀]
      have h1 : idx v = 1 ↔ v = w₁ := by
        constructor
        · intro h1
          have hv := hidx_spec v
          have hfin : (⟨idx v, Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = 1 := by
            ext; simp [Fin.val_one', h1mod, h1]
          rw [hfin] at hv
          apply e.injective
          simpa [w₁] using hv
        · rintro rfl
          have hv := hidx_spec w₁
          simp only [w₁, e.apply_symm_apply] at hv
          have hc := congrArg Fin.val (add_left_cancel hv)
          simpa [Fin.val_one', h1mod] using hc.symm
      have h2 : idx v = 2 * k ↔ v = w₂ := by
        constructor
        · intro h2
          have hv := hidx_spec v
          have hfin : (⟨idx v, Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ := by
            ext; exact h2
          rw [hfin] at hv
          apply e.injective
          simpa [w₂] using hv
        · rintro rfl
          have : idx w₂ = 2 * k := by
            have hv := hidx_spec w₂
            simp only [w₂, e.apply_symm_apply] at hv
            have hc := congrArg Fin.val (add_left_cancel hv)
            simpa using hc.symm
          exact this
      simp only [bad, Finset.mem_insert, Finset.mem_singleton, h0, h1, h2]
    have hidx_adj : ∀ u w : V, u ∉ bad → w ∉ bad → G.Adj u w → (idx w = idx u + 1 ∨ idx u = idx w + 1) := by
      intro u w hu hw huw
      have hu' := (hidx_bad u).not.mp hu
      have hw' := (hidx_bad w).not.mp hw
      have hiu_lt : idx u < 2 * k + 1 := Nat.mod_lt _ (by omega)
      have hiw_lt : idx w < 2 * k + 1 := Nat.mod_lt _ (by omega)
      rcases (hG u w).mp huw with h1 | h2
      · rw [hidx_spec u, hidx_spec w, add_assoc] at h1
        have hc := congrArg Fin.val (add_left_cancel h1)
        simp only [Fin.val_add, Fin.val_one', h1mod] at hc
        have hlt : idx u + 1 < 2 * k + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt] at hc
        exact Or.inl hc
      · rw [hidx_spec u, hidx_spec w, add_assoc] at h2
        have hc := congrArg Fin.val (add_left_cancel h2)
        simp only [Fin.val_add, Fin.val_one', h1mod] at hc
        have hlt : idx w + 1 < 2 * k + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt] at hc
        exact Or.inr hc
    let S0 : Finset V := Finset.univ.filter (fun v => v ∉ bad ∧ idx v % 2 = 0)
    let T0 : Finset V := Finset.univ.filter (fun v => v ∉ bad ∧ idx v % 2 = 1)
    let Sdag : Finset V := {w₁, w₂} ∪ S0
    let Tdag : Finset V := {w₁, w₂} ∪ T0
    let Edag : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ∈ S0 ∧ p.2 ∈ T0 ∧ G.Adj p.1 p.2)
    have hC''_mfmc : C''.HasMFMC := by
      refine C''.hasMFMC_of_dag Edag Sdag Tdag (fun u w => u ∈ S0 ∧ w ∈ T0)
        (fun x ⟨h1, h2⟩ => by have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2; omega)
        (fun x y z ⟨_, h2⟩ ⟨h3, _⟩ => by have a := (Finset.mem_filter.mp h2).2.2; have b := (Finset.mem_filter.mp h3).2.2; omega)
        (fun f hf => let h := (Finset.mem_filter.mp hf).2; ⟨h.1, h.2.1⟩) ?_ ?_
      · intro q ⟨hqne, _, hhd, hlast, hwalk⟩
        cases q with
        | nil => exact False.elim (hqne rfl)
        | cons u rest =>
          cases rest with
          | nil =>
            have h1 := Finset.mem_union.mp (hhd hqne)
            have h2 := Finset.mem_union.mp (hlast hqne)
            simp only [List.head_cons, List.getLast_singleton] at h1 h2
            rcases h1 with hu12 | huS0
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hu12
              rcases hu12 with rfl | rfl
              · simp [C'']
              · simp [C'']
            · rcases h2 with hu12 | huT0
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hu12
                rcases hu12 with rfl | rfl
                · simp [C'']
                · simp [C'']
              · have a := (Finset.mem_filter.mp huS0).2.2
                have b := (Finset.mem_filter.mp huT0).2.2
                omega
          | cons w rest' =>
            cases rest' with
            | nil =>
              have ⟨huS0, hwT0, huw⟩ := (Finset.mem_filter.mp hwalk.1).2
              have hset : ([u, w] : List V).toFinset = {u, w} := by ext z; simp
              rw [hset]
              refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨(Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, w, huw, rfl⟩, ?_⟩))
              rw [Finset.disjoint_left]
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact (Finset.mem_filter.mp huS0).2.1
              · exact (Finset.mem_filter.mp hwT0).2.1
            | cons z _ =>
              have hwT0 := (Finset.mem_filter.mp hwalk.1).2.2.1
              have hwS0 := (Finset.mem_filter.mp hwalk.2.1).2.1
              dsimp only at hwT0 hwS0
              have a := (Finset.mem_filter.mp hwS0).2.2
              have b := (Finset.mem_filter.mp hwT0).2.2
              omega
      · intro f hf
        simp only [C'', Finset.mem_insert, Finset.mem_filter] at hf
        rcases hf with rfl | rfl | ⟨hfE, hdisj⟩
        · exact ⟨[w₁], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun _ => by simp [Sdag],
            fun _ => by simp [Tdag], trivial⟩, by simp⟩
        · exact ⟨[w₂], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun _ => by simp [Sdag],
            fun _ => by simp [Tdag], trivial⟩, by simp⟩
        · obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G f).mp hfE
          have hu_nb : u ∉ bad := Finset.disjoint_left.mp hdisj (by simp)
          have hw_nb : w ∉ bad := Finset.disjoint_left.mp hdisj (by simp)
          have hpar := hidx_adj u w hu_nb hw_nb huw
          by_cases hu0 : idx u % 2 = 0
          · have hw1 : idx w % 2 = 1 := by omega
            have huS0 : u ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_nb, hu0⟩
            have hwT0 : w ∈ T0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nb, hw1⟩
            refine ⟨[u, w], ⟨List.cons_ne_nil _ _, by simp [G.ne_of_adj huw],
              fun _ => Finset.mem_union_right _ huS0, fun _ => Finset.mem_union_right _ hwT0,
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                huS0, hwT0, huw⟩, trivial⟩⟩, by ext z; simp⟩
          · have hw0 : idx w % 2 = 0 := by omega
            have hu1 : idx u % 2 = 1 := by omega
            have hwS0 : w ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nb, hw0⟩
            have huT0 : u ∈ T0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_nb, hu1⟩
            refine ⟨[w, u], ⟨List.cons_ne_nil _ _, by simp [(G.ne_of_adj huw).symm],
              fun _ => Finset.mem_union_right _ hwS0, fun _ => Finset.mem_union_right _ huT0,
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hwS0, huT0, huw.symm⟩, trivial⟩⟩, by ext z; simp [or_comm]⟩
    -- Compare membership in I^t vs (edgeIdeal K C'')^t for exponent vectors b with t <= b v₀
    have hmem_equiv : ∀ b : V →₀ ℕ, t ≤ b v₀ →
        (MvPolynomial.monomial b (1 : K) ∈ I ^ t ↔ MvPolynomial.monomial b (1 : K) ∈ (edgeIdeal K C'') ^ t) := by
      intro b hbv₀
      rw [hIS, edgeIdeal_eq_monomialIdeal K C'', monomial_mem_monomialIdeal_pow_iff, monomial_mem_monomialIdeal_pow_iff]
      constructor
      · rintro ⟨l, hlen, hlS, hle⟩
        -- Every edge of G contains an edge of C''
        have hstep : ∀ a ∈ S, ∃ a' ∈ finsetExp '' (C''.edges : Set (Finset V)), a' ≤ a := by
          rintro _ ⟨edge, hedge, rfl⟩
          obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
          by_cases hw1 : w₁ ∈ ({u, w} : Finset V)
          · refine ⟨finsetExp {w₁}, ⟨{w₁}, by simp [C''], rfl⟩, fun q => ?_⟩
            by_cases hq : q = w₁
            · subst hq; simp [finsetExp_apply, hw1]
            · simp [finsetExp_apply, hq]
          · by_cases hw2 : w₂ ∈ ({u, w} : Finset V)
            · refine ⟨finsetExp {w₂}, ⟨{w₂}, by simp [C''], rfl⟩, fun q => ?_⟩
              by_cases hq : q = w₂
              · subst hq; simp [finsetExp_apply, hw2]
              · simp [finsetExp_apply, hq]
            · have hnotv0 : v₀ ∉ ({u, w} : Finset V) := by
                intro hv0
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
                rcases hv0 with rfl | rfl
                · rcases (hG v₀ w).mp huw with h1 | h2
                  · have : w = w₁ := e.injective (by simpa [w₁, i₀] using h1)
                    exact hw1 (by simp [this])
                  · have : w = w₂ := by
                      apply e.injective; simp only [w₂, e.apply_symm_apply]
                      ext; have h2v := congrArg Fin.val h2
                      simp only [Fin.val_add, Fin.val_one', h1mod] at h2v ⊢
                      have hi : i₀.1 = (e v₀).1 := rfl
                      have hw2lt := (e w).2; have hi2 := i₀.2
                      by_cases hw_lt : (e w).1 + 1 < 2 * k + 1
                      · rw [Nat.mod_eq_of_lt hw_lt] at h2v
                        have hsum : (e v₀).1 + 2 * k = (e w).1 + (2 * k + 1) := by omega
                        rw [hi, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hw2lt]
                      · have hew : (e w).1 = 2 * k := by omega
                        rw [hew, Nat.mod_self] at h2v
                        rw [hi, h2v, zero_add, Nat.mod_eq_of_lt (by omega)]; exact hew
                    exact hw2 (by simp [this])
                · rcases (hG u v₀).mp huw with h1 | h2
                  · have : u = w₂ := by
                      apply e.injective; simp only [w₂, e.apply_symm_apply]
                      ext; have h1v := congrArg Fin.val h1
                      simp only [Fin.val_add, Fin.val_one', h1mod] at h1v ⊢
                      have hi : i₀.1 = (e v₀).1 := rfl
                      have hu2lt := (e u).2; have hi2 := i₀.2
                      by_cases hu_lt : (e u).1 + 1 < 2 * k + 1
                      · rw [Nat.mod_eq_of_lt hu_lt] at h1v
                        have hsum : (e v₀).1 + 2 * k = (e u).1 + (2 * k + 1) := by omega
                        rw [hi, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hu2lt]
                      · have heu : (e u).1 = 2 * k := by omega
                        rw [heu, Nat.mod_self] at h1v
                        rw [hi, h1v, zero_add, Nat.mod_eq_of_lt (by omega)]; exact heu
                    exact hw2 (by simp [this])
                  · have : u = w₁ := e.injective (by simpa [w₁, i₀] using h2)
                    exact hw1 (by simp [this])
              have hdisj : Disjoint ({u, w} : Finset V) bad := by
                rw [Finset.disjoint_left]
                intro q hq hqbad
                simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hqbad
                rcases hqbad with rfl | rfl | rfl
                · exact hnotv0 hq
                · exact hw1 hq
                · exact hw2 hq
              exact ⟨finsetExp {u, w}, ⟨{u, w}, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨(Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, w, huw, rfl⟩, hdisj⟩)), rfl⟩,
                le_refl _⟩
        have hlift : ∀ L : List (V →₀ ℕ), (∀ a ∈ L, a ∈ S) →
            ∃ L' : List (V →₀ ℕ), L'.length = L.length ∧
              (∀ a ∈ L', a ∈ finsetExp '' (C''.edges : Set (Finset V))) ∧ L'.sum ≤ L.sum := by
          intro L; induction L with
          | nil => intro _; exact ⟨[], rfl, fun _ h => by simp at h, le_refl _⟩
          | cons a as ihL =>
            intro haS
            obtain ⟨a', ha'mem, ha'le⟩ := hstep a (haS a List.mem_cons_self)
            obtain ⟨L', hL'len, hL'mem, hL'le⟩ := ihL (fun x hx => haS x (List.mem_cons_of_mem a hx))
            refine ⟨a' :: L', by simp [hL'len], fun x hx => ?_, fun q => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ha'mem
              · exact hL'mem x hx'
            · simp only [List.sum_cons, Finsupp.add_apply]; have := ha'le q; have := hL'le q; omega
        obtain ⟨l', hl'len, hl'mem, hl'le⟩ := hlift l hlS
        exact ⟨l', hl'len.trans hlen, hl'mem, hl'le.trans hle⟩
      · rintro ⟨l, hlen, hlS'', hle⟩
        -- Lift each edge of C'' to an edge of G by adding v₀ to {w₁} and {w₂}
        have hstep : ∀ a ∈ finsetExp '' (C''.edges : Set (Finset V)),
            ∃ a' ∈ S, ∀ q : V, a' q ≤ a q + if q = v₀ then 1 else 0 := by
          rintro _ ⟨edge, hedge, rfl⟩
          simp only [C'', Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at hedge
          rcases hedge with rfl | rfl | ⟨hGedge, _⟩
          · refine ⟨finsetExp {v₀, w₁}, ⟨{v₀, w₁}, (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨v₀, w₁, hGw₁, rfl⟩, rfl⟩,
              fun q => ?_⟩
            by_cases hqv : q = v₀
            · subst hqv; simp [finsetExp_apply]
            · by_cases hqw : q = w₁
              · subst hqw; simp [finsetExp_apply, hqv]
              · simp [finsetExp_apply, hqv, hqw]
          · refine ⟨finsetExp {v₀, w₂}, ⟨{v₀, w₂}, (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨v₀, w₂, hGw₂, rfl⟩, rfl⟩,
              fun q => ?_⟩
            by_cases hqv : q = v₀
            · subst hqv; simp [finsetExp_apply]
            · by_cases hqw : q = w₂
              · subst hqw; simp [finsetExp_apply, hqv]
              · simp [finsetExp_apply, hqv, hqw]
          · exact ⟨finsetExp edge, ⟨edge, hGedge, rfl⟩, fun q => by simp⟩
        have hlift : ∀ L : List (V →₀ ℕ), (∀ a ∈ L, a ∈ finsetExp '' (C''.edges : Set (Finset V))) →
            ∃ L' : List (V →₀ ℕ), L'.length = L.length ∧ (∀ a ∈ L', a ∈ S) ∧
              ∀ q : V, L'.sum q ≤ L.sum q + if q = v₀ then L.length else 0 := by
          intro L; induction L with
          | nil => intro _; exact ⟨[], rfl, fun _ h => by simp at h, fun _ => by simp⟩
          | cons a as ihL =>
            intro haS
            obtain ⟨a', ha'mem, ha'le⟩ := hstep a (haS a List.mem_cons_self)
            obtain ⟨L', hL'len, hL'mem, hL'le⟩ := ihL (fun x hx => haS x (List.mem_cons_of_mem a hx))
            refine ⟨a' :: L', by simp [hL'len], fun x hx => ?_, fun q => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ha'mem
              · exact hL'mem x hx'
            · simp only [List.sum_cons, List.length_cons, Finsupp.add_apply]
              have := ha'le q; have := hL'le q
              by_cases hqv : q = v₀ <;> simp [hqv] at * <;> omega
        obtain ⟨l', hl'len, hl'mem, hl'le⟩ := hlift l hlS''
        refine ⟨l', hl'len.trans hlen, hl'mem, fun q => ?_⟩
        by_cases hqv : q = v₀
        · rw [hqv]
          -- Wait: if q = v₀, could L.sum v₀ be positive? NO! v₀ is in NO edge of C''!
          have hl_v0 : ∀ L : List (V →₀ ℕ), (∀ a ∈ L, a ∈ finsetExp '' (C''.edges : Set (Finset V))) → L.sum v₀ = 0 := by
            intro L; induction L with
            | nil => intro _; simp
            | cons a as ihL =>
              intro haS
              rw [List.sum_cons, Finsupp.add_apply, ihL (fun x hx => haS x (List.mem_cons_of_mem a hx)), add_zero]
              obtain ⟨edge, hedge, rfl⟩ := haS a List.mem_cons_self
              simp only [C'', Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at hedge
              rcases hedge with rfl | rfl | ⟨_, hdisj⟩
              · simp [finsetExp_apply, hw₁ne.symm]
              · simp [finsetExp_apply, hw₂ne.symm]
              · have hv0e : v₀ ∉ edge := fun h => Finset.disjoint_left.mp hdisj h (by simp [bad])
                simp [finsetExp_apply, hv0e]
          have h1 := hl'le v₀
          rw [hl_v0 l hlS'', hlen] at h1
          simp only [↓reduceIte, zero_add] at h1
          omega
        · have h1 := hl'le q; simp only [hqv, ↓reduceIte, add_zero] at h1; exact h1.trans (hle q)
    -- Transfer colon ideal witness d to d' = d + single v₀ t
    rw [eq_comm, colon_monomial_eq_varPrime_iff] at hcolon
    set d' : V →₀ ℕ := d + Finsupp.single v₀ t
    have hcolonC'' : ((edgeIdeal K C'') ^ t).colon {MvPolynomial.monomial d' (1 : K)} = varPrime K A := by
      have hC''pow : (edgeIdeal K C'') ^ t = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
          l.length = t ∧ (∀ a ∈ l, a ∈ finsetExp '' (C''.edges : Set (Finset V))) ∧ l.sum = b } := by
        rw [edgeIdeal_eq_monomialIdeal K C'', monomialIdeal_pow]
      rw [hC''pow, colon_monomial_eq_varPrime_iff]
      constructor
      · intro v hvA
        rw [← hC''pow, ← hmem_equiv (d' + Finsupp.single v 1) (by simp [d', Finsupp.add_apply, Finsupp.single_apply]; omega)]
        have h1 : MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ I ^ t := by
          rw [hIpow]; exact hcolon.1 v hvA
        have hle : d + Finsupp.single v 1 ≤ d' + Finsupp.single v 1 := fun q => by simp [d', Finsupp.add_apply]
        rw [hIpow] at h1 ⊢
        exact monomial_mem_monomialIdeal_of_le hle h1
      · intro m hmA hmem
        rw [← hC''pow, ← hmem_equiv (d' + m) (by simp [d', Finsupp.add_apply, Finsupp.single_apply]; omega), hIpow] at hmem
        have hsum_eq : d' + m = d + (Finsupp.single v₀ t + m) := by ext q; simp [d', Finsupp.add_apply]; omega
        rw [hsum_eq] at hmem
        apply hcolon.2 (Finsupp.single v₀ t + m) (fun v hvA => by
          have hvne : v₀ ≠ v := fun heq => hv₀A (heq ▸ hvA)
          simp [Finsupp.add_apply, Finsupp.single_apply, hvne, hmA v hvA]) hmem
    have hA_assC'' : varPrime K A ∈ associatedPrimes R (R ⧸ (edgeIdeal K C'') ^ t) := by
      rw [mem_associatedPrimes_quotient_iff]
      exact ⟨varPrime_isPrime K A, MvPolynomial.monomial d' 1, hcolonC''.symm⟩
    have hA_minC'' : C''.IsMinVertexCover A :=
      (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K C'' A).mp
        ((hC''_mfmc.isNormallyTorsionFree K).2 t ht hA_assC'')
    -- Show A is a minimal vertex cover of G!
    have hA_minG : (Clutter.ofGraph G).IsMinVertexCover A := by
      have hw₁A : w₁ ∈ A := by
        obtain ⟨z, hz⟩ := hA_minC''.1 {w₁} (by simp [C''])
        rw [Finset.mem_inter, Finset.mem_singleton] at hz; exact hz.2 ▸ hz.1
      have hw₂A : w₂ ∈ A := by
        obtain ⟨z, hz⟩ := hA_minC''.1 {w₂} (by simp [C''])
        rw [Finset.mem_inter, Finset.mem_singleton] at hz; exact hz.2 ▸ hz.1
      refine ⟨?_, ?_⟩
      · intro f hf
        obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G f).mp hf
        by_cases hw1 : w₁ ∈ ({u, w} : Finset V)
        · exact ⟨w₁, Finset.mem_inter.mpr ⟨hw₁A, hw1⟩⟩
        · by_cases hw2 : w₂ ∈ ({u, w} : Finset V)
          · exact ⟨w₂, Finset.mem_inter.mpr ⟨hw₂A, hw2⟩⟩
          · have hv0_not : v₀ ∉ ({u, w} : Finset V) := by
              intro hv0; simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
              rcases hv0 with rfl | rfl
              · rcases (hG v₀ w).mp huw with h1 | h2
                · exact hw1 (by simp [show w = w₁ from e.injective (by simpa [w₁, i₀] using h1)])
                · have : w = w₂ := by
                    apply e.injective; simp only [w₂, e.apply_symm_apply]; ext
                    have h2v := congrArg Fin.val h2
                    simp only [Fin.val_add, Fin.val_one', h1mod] at h2v ⊢
                    have hi : i₀.1 = (e v₀).1 := rfl
                    have hw2lt := (e w).2; have hi2 := i₀.2
                    by_cases hw_lt : (e w).1 + 1 < 2 * k + 1
                    · rw [Nat.mod_eq_of_lt hw_lt] at h2v
                      have hsum : (e v₀).1 + 2 * k = (e w).1 + (2 * k + 1) := by omega
                      rw [hi, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hw2lt]
                    · have hew : (e w).1 = 2 * k := by omega
                      rw [hew, Nat.mod_self] at h2v
                      rw [hi, h2v, zero_add, Nat.mod_eq_of_lt (by omega)]; exact hew
                  exact hw2 (by simp [this])
              · rcases (hG u v₀).mp huw with h1 | h2
                · have : u = w₂ := by
                    apply e.injective; simp only [w₂, e.apply_symm_apply]; ext
                    have h1v := congrArg Fin.val h1
                    simp only [Fin.val_add, Fin.val_one', h1mod] at h1v ⊢
                    have hi : i₀.1 = (e v₀).1 := rfl
                    have hu2lt := (e u).2; have hi2 := i₀.2
                    by_cases hu_lt : (e u).1 + 1 < 2 * k + 1
                    · rw [Nat.mod_eq_of_lt hu_lt] at h1v
                      have hsum : (e v₀).1 + 2 * k = (e u).1 + (2 * k + 1) := by omega
                      rw [hi, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hu2lt]
                    · have heu : (e u).1 = 2 * k := by omega
                      rw [heu, Nat.mod_self] at h1v
                      rw [hi, h1v, zero_add, Nat.mod_eq_of_lt (by omega)]; exact heu
                  exact hw2 (by simp [this])
                · exact hw1 (by simp [show u = w₁ from e.injective (by simpa [w₁, i₀] using h2)])
            have hdisj : Disjoint ({u, w} : Finset V) bad := by
              rw [Finset.disjoint_left]; intro q hq hqb
              simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hqb
              rcases hqb with rfl | rfl | rfl
              · exact hv0_not hq
              · exact hw1 hq
              · exact hw2 hq
            exact hA_minC''.1 {u, w} (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨(Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, w, huw, rfl⟩, hdisj⟩)))
      · intro A' hA'vc hA'sub
        have hv0A' : v₀ ∉ A' := fun h => hv₀A (hA'sub h)
        have hA'vcC'' : C''.IsVertexCover A' := by
          intro f hf
          simp only [C'', Finset.mem_insert, Finset.mem_filter] at hf
          rcases hf with rfl | rfl | ⟨hfE, _⟩
          · obtain ⟨z, hz⟩ := hA'vc {v₀, w₁} ((Clutter.mem_ofGraph_edges_iff G _).mpr ⟨v₀, w₁, hGw₁, rfl⟩)
            rw [Finset.mem_inter] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.2 with rfl | rfl
            · exact False.elim (hv0A' hz.1)
            · exact ⟨w₁, Finset.mem_inter.mpr ⟨hz.1, Finset.mem_singleton_self _⟩⟩
          · obtain ⟨z, hz⟩ := hA'vc {v₀, w₂} ((Clutter.mem_ofGraph_edges_iff G _).mpr ⟨v₀, w₂, hGw₂, rfl⟩)
            rw [Finset.mem_inter] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.2 with rfl | rfl
            · exact False.elim (hv0A' hz.1)
            · exact ⟨w₂, Finset.mem_inter.mpr ⟨hz.1, Finset.mem_singleton_self _⟩⟩
          · exact hA'vc f hfE
        exact hA_minC''.2 A' hA'vcC'' hA'sub
    change varPrime K A ∈ (edgeIdeal K (Clutter.ofGraph G)).minimalPrimes
    rw [edgeIdeal_minimalPrimes_eq_associatedPrimes]
    exact (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K (Clutter.ofGraph G) A).mpr hA_minG
  exact hres

theorem prove_claim_13 : claim_13 := by
  intro V _ _ K _ G _ k e hk hG
  classical
  set R := MvPolynomial V K
  set I := graphEdgeIdeal K G
  set S : Set (V →₀ ℕ) := finsetExp '' ((Clutter.ofGraph G).edges : Set (Finset V))
  have hIS : I = monomialIdeal K S := edgeIdeal_eq_monomialIdeal K (Clutter.ofGraph G)
  have h1mod : 1 % (2 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have hcardV : Fintype.card V = 2 * k + 1 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcyc : ∀ i : Fin (2 * k + 1), G.Adj (e.symm i) (e.symm (i + 1)) := fun i =>
    (hG _ _).mpr (Or.inl (by simp))
  have hproper : ∀ t : ℕ, 1 ≤ t → ∀ p : Ideal R,
      p ∈ associatedPrimes R (R ⧸ I ^ t) → p ≠ maxHomogIdeal K → p ∈ I.minimalPrimes :=
    oddCycle_associatedPrime_ne_max_mem_minimalPrimes G k e hk hG
  -- Now prove both parts!
  constructor
  · -- Part 1: 1 <= t <= k => Ass(R/I^t) = Min(R/I)
    intro t ht htk
    apply Set.Subset.antisymm _ (edgeIdeal_minimalPrimes_subset_associatedPrimes_pow K (Clutter.ofGraph G) ht)
    intro p hp
    by_cases hpm : p = maxHomogIdeal K
    · exfalso
      subst hpm
      have hIpow : I ^ t = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
          l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by rw [hIS, monomialIdeal_pow]
      have hp' : maxHomogIdeal K ∈ associatedPrimes R (R ⧸ monomialIdeal K _) := hIpow ▸ hp
      obtain ⟨_, d, hcolon⟩ := associatedPrime_monomialIdeal_spec _ hp'
      rw [maxHomogIdeal, eq_comm, colon_monomial_eq_varPrime_iff] at hcolon
      have hnot : MvPolynomial.monomial d (1 : K) ∉ I ^ t := by
        have := hcolon.2 0 (fun _ _ => rfl)
        rwa [add_zero, ← hIpow] at this
      by_cases hall : ∀ v : V, 1 ≤ d v
      · -- Case B: all d v >= 1 => t disjoint edges fit in d since t <= k!
        apply hnot
        rw [hIS, monomial_mem_monomialIdeal_pow_iff]
        let mkFin : ℕ → Fin (2 * k + 1) := fun r => ⟨r % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        let L : List (V →₀ ℕ) := (List.range t).map (fun j =>
          finsetExp ({e.symm (mkFin (2 * j)), e.symm (mkFin (2 * j + 1))} : Finset V))
        refine ⟨L, by simp [L], ?_, ?_⟩
        · intro a ha
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
          have hjlt : j < t := List.mem_range.mp hj
          have h1 : (2 * j) % (2 * k + 1) = 2 * j := Nat.mod_eq_of_lt (by omega)
          have h2 : (2 * j + 1) % (2 * k + 1) = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨_, (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨_, _, ?_, rfl⟩, rfl⟩
          have hnext : mkFin (2 * j) + 1 = mkFin (2 * j + 1) := by
            ext; simp [mkFin, Fin.val_add, Fin.val_one', h1, h2, h1mod]
          have hstep := hcyc (mkFin (2 * j))
          rwa [hnext] at hstep
        · intro v
          have hsum_le1 : ∀ n : ℕ, n ≤ t →
              ((List.range n).map (fun j =>
                finsetExp ({e.symm (mkFin (2 * j)), e.symm (mkFin (2 * j + 1))} : Finset V))).sum v ≤
              if ∃ r : ℕ, r < 2 * n ∧ v = e.symm (mkFin r) then 1 else 0 := by
            intro n; induction n with
            | zero => intro _; simp
            | succ n ih =>
              intro hn
              rw [List.range_succ, List.map_append, List.sum_append, Finsupp.add_apply, List.map_singleton, List.sum_singleton]
              have ih' := ih (by omega)
              have h1 : (2 * n) % (2 * k + 1) = 2 * n := Nat.mod_eq_of_lt (by omega)
              have h2 : (2 * n + 1) % (2 * k + 1) = 2 * n + 1 := Nat.mod_eq_of_lt (by omega)
              by_cases hv_new : v ∈ ({e.symm (mkFin (2 * n)), e.symm (mkFin (2 * n + 1))} : Finset V)
              · have hv_not_old : ¬ ∃ r : ℕ, r < 2 * n ∧ v = e.symm (mkFin r) := by
                  rintro ⟨r, hr, hv_eq⟩
                  rw [hv_eq] at hv_new
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_new
                  have hrmod : r % (2 * k + 1) = r := Nat.mod_eq_of_lt (by omega)
                  rcases hv_new with heq | heq
                  · have hv := congrArg Fin.val (e.symm.injective heq); simp [mkFin, h1, hrmod] at hv; omega
                  · have hv := congrArg Fin.val (e.symm.injective heq); simp [mkFin, h2, hrmod] at hv; omega
                have hv_ex : ∃ r : ℕ, r < 2 * (n + 1) ∧ v = e.symm (mkFin r) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_new
                  rcases hv_new with hv | hv
                  · exact ⟨2 * n, by omega, hv⟩
                  · exact ⟨2 * n + 1, by omega, hv⟩
                rw [if_neg hv_not_old] at ih'
                rw [if_pos hv_ex, finsetExp_apply, if_pos hv_new]; omega
              · rw [finsetExp_apply, if_neg hv_new, add_zero]
                by_cases hold : ∃ r : ℕ, r < 2 * n ∧ v = e.symm (mkFin r)
                · obtain ⟨r, hr, hv_eq⟩ := hold
                  rw [if_pos ⟨r, hr, hv_eq⟩] at ih'; rw [if_pos ⟨r, by omega, hv_eq⟩]; exact ih'
                · rw [if_neg hold] at ih'; split_ifs <;> omega
          have h1 := (hsum_le1 t (le_refl t)).trans (by split_ifs <;> omega : (if _ then 1 else 0) ≤ 1)
          exact h1.trans (hall v)
      · -- Case A: ∃ v₀, d v₀ = 0 => delete v₀ to get bipartite path G'
        push Not at hall
        obtain ⟨v₀, hv₀lt⟩ := hall
        have hdv₀ : d v₀ = 0 := by omega
        let G' : SimpleGraph V := {
          Adj := fun u w => G.Adj u w ∧ u ≠ v₀ ∧ w ≠ v₀
          symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
          loopless := ⟨fun u ⟨h1, _, _⟩ => G.ne_of_adj h1 rfl⟩
        }
        have hG'bip : IsBipartite G' := by
          set i₀ := e v₀
          let idx : V → ℕ := fun v => ((e v).1 + (2 * k + 1) - i₀.1) % (2 * k + 1)
          have hidx_spec : ∀ v : V, e v = i₀ + ⟨idx v, Nat.mod_lt _ (by omega)⟩ := fun v => by
            ext; simp only [Fin.val_add, idx]
            rw [Nat.add_mod_mod]
            have h2 : i₀.1 + ((e v).1 + (2 * k + 1) - i₀.1) = (e v).1 + (2 * k + 1) := by have := i₀.2; omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (e v).2]
          refine ⟨fun v => decide (idx v % 2 = 1), fun u w ⟨huw, hu0, hw0⟩ heq => ?_⟩
          have hiu_pos : 0 < idx u := by
            by_contra h0; have hz : idx u = 0 := by omega
            have hu_spec := hidx_spec u
            have hfin : (⟨idx u, Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = 0 := by ext; exact hz
            rw [hfin] at hu_spec; exact hu0 (e.injective (by simpa [i₀] using hu_spec))
          have hiw_pos : 0 < idx w := by
            by_contra h0; have hz : idx w = 0 := by omega
            have hw_spec := hidx_spec w
            have hfin : (⟨idx w, Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = 0 := by ext; exact hz
            rw [hfin] at hw_spec; exact hw0 (e.injective (by simpa [i₀] using hw_spec))
          have hiu_lt : idx u < 2 * k + 1 := Nat.mod_lt _ (by omega)
          have hiw_lt : idx w < 2 * k + 1 := Nat.mod_lt _ (by omega)
          have hpar : idx w = idx u + 1 ∨ idx u = idx w + 1 := by
            rcases (hG u w).mp huw with h1 | h2
            · rw [hidx_spec u, hidx_spec w, add_assoc] at h1
              have hc := congrArg Fin.val (add_left_cancel h1); simp only [Fin.val_add, Fin.val_one', h1mod] at hc
              by_cases hwrap : idx u + 1 < 2 * k + 1
              · rw [Nat.mod_eq_of_lt hwrap] at hc; exact Or.inl hc
              · have h2k : idx u + 1 = 2 * k + 1 := by omega
                rw [h2k, Nat.mod_self] at hc; omega
            · rw [hidx_spec u, hidx_spec w, add_assoc] at h2
              have hc := congrArg Fin.val (add_left_cancel h2); simp only [Fin.val_add, Fin.val_one', h1mod] at hc
              by_cases hwrap : idx w + 1 < 2 * k + 1
              · rw [Nat.mod_eq_of_lt hwrap] at hc; exact Or.inr hc
              · have h2k : idx w + 1 = 2 * k + 1 := by omega
                rw [h2k, Nat.mod_self] at hc; omega
          have hiff : idx u % 2 = 1 ↔ idx w % 2 = 1 := by
            simpa using congrArg (· = true) heq
          omega
        set I' := graphEdgeIdeal K G'
        have hI'_eq : I' = edgeIdeal K (Clutter.ofGraph G') := rfl
        have hI'pow : I' ^ t = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
            l.length = t ∧ (∀ a ∈ l, a ∈ finsetExp '' ((Clutter.ofGraph G').edges : Set (Finset V))) ∧ l.sum = b } := by
          rw [hI'_eq, edgeIdeal_eq_monomialIdeal K (Clutter.ofGraph G'), monomialIdeal_pow]
        have hcolon' : (I' ^ t).colon {MvPolynomial.monomial d (1 : K)} = varPrime K (Finset.univ.erase v₀) := by
          rw [hI'pow, colon_monomial_eq_varPrime_iff]
          constructor
          · intro v hv
            have hvne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
            rw [← hI'pow, hI'_eq, edgeIdeal_eq_monomialIdeal, monomial_mem_monomialIdeal_pow_iff]
            have hmemG : MvPolynomial.monomial (d + Finsupp.single v 1) (1 : K) ∈ I ^ t := by
              rw [hIpow]; exact hcolon.1 v (Finset.mem_univ v)
            rw [hIS, monomial_mem_monomialIdeal_pow_iff] at hmemG
            obtain ⟨l, hlen, hlS, hle⟩ := hmemG
            refine ⟨l, hlen, fun a hal => ?_, hle⟩
            obtain ⟨edge, hedge, rfl⟩ := hlS a hal
            obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
            have hv0_0 : (d + Finsupp.single v (1 : ℕ)) v₀ = 0 := by
              simp [Finsupp.add_apply, Finsupp.single_apply, hdv₀, hvne]
            have ha_le : finsetExp ({u, w} : Finset V) ≤ d + Finsupp.single v 1 := by
              have hl_ge : ∀ L : List (V →₀ ℕ), ∀ b ∈ L, b ≤ L.sum := by
                intro L; induction L with
                | nil => intro _ h; simp at h
                | cons x xs ihL =>
                  intro b hb
                  rw [List.sum_cons]
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · exact le_self_add
                  · exact (ihL b hb').trans le_add_self
              exact (hl_ge l _ hal).trans hle
            have hu0 : u ≠ v₀ := by
              intro h; rw [h] at ha_le
              have := ha_le v₀; simp [finsetExp_apply, hv0_0] at this
            have hw0 : w ≠ v₀ := by
              intro h; rw [h] at ha_le
              have := ha_le v₀; simp [finsetExp_apply, hv0_0] at this
            exact ⟨{u, w}, (Clutter.mem_ofGraph_edges_iff G' _).mpr ⟨u, w, ⟨huw, hu0, hw0⟩, rfl⟩, rfl⟩
          · intro m hm hmem
            rw [← hI'pow, hI'_eq, edgeIdeal_eq_monomialIdeal, monomial_mem_monomialIdeal_pow_iff] at hmem
            obtain ⟨l, hlen, hlS', hle⟩ := hmem
            apply hnot
            rw [hIS, monomial_mem_monomialIdeal_pow_iff]
            refine ⟨l, hlen, fun a hal => ?_, fun q => ?_⟩
            · obtain ⟨edge, hedge, rfl⟩ := hlS' a hal
              obtain ⟨u, w, ⟨huw, _, _⟩, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G' edge).mp hedge
              exact ⟨{u, w}, (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨u, w, huw, rfl⟩, rfl⟩
            · by_cases hqv0 : q = v₀
              · rw [hqv0]
                have hzero : l.sum v₀ = 0 := list_sum_apply_eq_zero l v₀ (fun a hal => by
                  obtain ⟨edge, hedge, rfl⟩ := hlS' a hal
                  obtain ⟨u, w, ⟨_, hu0, hw0⟩, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G' edge).mp hedge
                  simp [finsetExp_apply, hu0.symm, hw0.symm])
                rw [hzero]; exact Nat.zero_le _
              · have hmq : m q = 0 := hm q (Finset.mem_erase.mpr ⟨hqv0, Finset.mem_univ q⟩)
                have := hle q; simp [Finsupp.add_apply, hmq] at this; exact this
        have hass' : varPrime K (Finset.univ.erase v₀) ∈ associatedPrimes R (R ⧸ I' ^ t) := by
          rw [mem_associatedPrimes_quotient_iff]
          exact ⟨varPrime_isPrime K _, MvPolynomial.monomial d 1, hcolon'.symm⟩
        have hmin' : (Clutter.ofGraph G').IsMinVertexCover (Finset.univ.erase v₀) :=
          (mem_associatedPrimes_edgeIdeal_iff_isMinVertexCover K (Clutter.ofGraph G') _).mp
            (((bipartite_hasMFMC G' hG'bip).isNormallyTorsionFree K).2 t ht hass')
        -- Contradiction: (univ.erase v₀).erase (e.symm (e v₀ + 1)) is still a vertex cover of G'!
        set v₁ : V := e.symm (e v₀ + 1)
        have hv₁ne : v₁ ≠ v₀ := fun heq => by
          have := congrArg Fin.val (add_left_cancel (show e v₀ + 1 = e v₀ + 0 by simpa [v₁] using congrArg e heq))
          simp [Fin.val_one', h1mod] at this
        have hv₁in : v₁ ∈ Finset.univ.erase v₀ := Finset.mem_erase.mpr ⟨hv₁ne, Finset.mem_univ _⟩
        have hvc_er : (Clutter.ofGraph G').IsVertexCover ((Finset.univ.erase v₀).erase v₁) := by
          intro edge hedge
          obtain ⟨u, w, ⟨huw, hu0, hw0⟩, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G' edge).mp hedge
          by_cases huv1 : u = v₁
          · subst huv1
            exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj huw).symm,
              Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ _⟩⟩, by simp⟩⟩
          · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨huv1,
              Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩⟩, by simp⟩⟩
        have heq := hmin'.2 _ hvc_er (Finset.erase_subset v₁ _)
        exact (Finset.mem_erase.mp (heq.symm ▸ hv₁in)).1 rfl
    · exact hproper t ht p hp hpm
  · -- Part 2: t >= k + 1 => Ass(R/I^t) = Min(R/I) ∪ {m} with degree-(2t-1) witness
    intro t ht
    have ht1 : 1 ≤ t := by omega
    set e0 : V := e.symm ⟨0, by omega⟩
    set e1 : V := e.symm ⟨1, by omega⟩
    have he01 : G.Adj e0 e1 := by
      have hnext : (⟨0, by omega⟩ + 1 : Fin (2 * k + 1)) = ⟨1, by omega⟩ := by ext; simp [Fin.val_add, Fin.val_one', h1mod]
      have h1 := hcyc ⟨0, by omega⟩
      rw [hnext] at h1
      exact h1
    set d : V →₀ ℕ := finsetExp Finset.univ + (t - k - 1) • (Finsupp.single e0 1 + Finsupp.single e1 1)
    have hd_deg : ∑ v : V, d v = 2 * t - 1 := by
      have hterm : ∀ v : V, d v = 1 + (t - k - 1) * ((Finsupp.single e0 1) v + (Finsupp.single e1 1) v) := fun v => by
        simp only [d, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, finsetExp_apply,
          Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : ∑ _v : V, (1 : ℕ) = 2 * k + 1 := by simp [hcardV]
      have h2 : ∑ v : V, (Finsupp.single e0 (1 : ℕ)) v = 1 := by simp [Finsupp.single_apply]
      have h3 : ∑ v : V, (Finsupp.single e1 (1 : ℕ)) v = 1 := by simp [Finsupp.single_apply]
      rw [h1, h2, h3]; omega
    have hIpow : I ^ t = monomialIdeal K { b | ∃ l : List (V →₀ ℕ),
        l.length = t ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } := by rw [hIS, monomialIdeal_pow]
    have hcolon_m : (I ^ t).colon {MvPolynomial.monomial d (1 : K)} = maxHomogIdeal K := by
      rw [hIpow, maxHomogIdeal, colon_monomial_eq_varPrime_iff]
      constructor
      · intro v _
        rw [← hIpow]
        have hbase : MvPolynomial.monomial (finsetExp Finset.univ + Finsupp.single v 1) (1 : K) ∈ I ^ (k + 1) := by
          have himg : Finset.univ.image e.symm.toEmbedding = (Finset.univ : Finset V) := by
            ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
            exact ⟨e q, by simp⟩
          have h1 := oddCycle_add_vert_mem_pow K G k hk e.symm.toEmbedding hcyc (e v)
          rw [himg] at h1
          change MvPolynomial.monomial (finsetExp Finset.univ + Finsupp.single (e.symm (e v)) 1) (1 : K) ∈ I ^ (k + 1) at h1
          rw [e.symm_apply_apply] at h1
          exact h1
        have hedge : MvPolynomial.monomial (Finsupp.single e0 1 + Finsupp.single e1 1) (1 : K) ∈ I := by
          have hpair : ({e0, e1} : Finset V) ∈ (Clutter.ofGraph G).edges :=
            (Clutter.mem_ofGraph_edges_iff G _).mpr ⟨e0, e1, he01, rfl⟩
          have h1 : MvPolynomial.monomial (finsetExp ({e0, e1} : Finset V)) (1 : K) ∈ I := by
            rw [← prod_X_eq_monomial_finsetExp K ({e0, e1} : Finset V)]
            exact Ideal.subset_span ⟨{e0, e1}, hpair, rfl⟩
          have hexp : finsetExp ({e0, e1} : Finset V) = Finsupp.single e0 1 + Finsupp.single e1 1 := by
            rw [finsetExp, Finset.sum_pair (G.ne_of_adj he01)]
          rwa [hexp] at h1
        have hpow_edge : MvPolynomial.monomial ((t - k - 1) • (Finsupp.single e0 1 + Finsupp.single e1 1)) (1 : K) ∈
            I ^ (t - k - 1) := by
          have hgen : ∀ n : ℕ, MvPolynomial.monomial (n • (Finsupp.single e0 1 + Finsupp.single e1 1)) (1 : K) ∈ I ^ n := by
            intro n; induction n with
            | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
            | succ n ih =>
              rw [pow_succ, succ_nsmul]
              have hmul : MvPolynomial.monomial (n • (Finsupp.single e0 1 + Finsupp.single e1 1)) (1 : K) *
                  MvPolynomial.monomial (Finsupp.single e0 1 + Finsupp.single e1 1) (1 : K) =
                  MvPolynomial.monomial (n • (Finsupp.single e0 1 + Finsupp.single e1 1) +
                    (Finsupp.single e0 1 + Finsupp.single e1 1)) (1 : K) := by
                rw [MvPolynomial.monomial_mul_monomial, mul_one]
              rw [← hmul]
              exact Ideal.mul_mem_mul ih hedge
          exact hgen (t - k - 1)
        have hmul_mem : MvPolynomial.monomial (finsetExp Finset.univ + Finsupp.single v 1) (1 : K) *
            MvPolynomial.monomial ((t - k - 1) • (Finsupp.single e0 1 + Finsupp.single e1 1)) (1 : K) ∈
            I ^ (k + 1) * I ^ (t - k - 1) := Ideal.mul_mem_mul hbase hpow_edge
        rw [← pow_add, show (k + 1) + (t - k - 1) = t by omega, MvPolynomial.monomial_mul_monomial, mul_one] at hmul_mem
        have hsum_eq : (finsetExp Finset.univ + Finsupp.single v 1) +
            (t - k - 1) • (Finsupp.single e0 1 + Finsupp.single e1 1) = d + Finsupp.single v 1 := by
          ext q; simp [d, Finsupp.add_apply]; omega
        rwa [hsum_eq] at hmul_mem
      · intro m hm hmem
        have hm0 : m = 0 := by ext v; exact hm v (Finset.mem_univ v)
        rw [hm0, add_zero, ← hIpow, hIS, monomial_mem_monomialIdeal_pow_iff] at hmem
        obtain ⟨l, hlen, hlS, hle⟩ := hmem
        have hlhs : ∑ v : V, l.sum v = 2 * t := by
          have hsum_list : ∀ L : List (V →₀ ℕ), (∀ a ∈ L, a ∈ S) → ∑ v : V, L.sum v = 2 * L.length := by
            intro L; induction L with
            | nil => intro _; simp
            | cons a as ihL =>
              intro haS
              rw [List.sum_cons, List.length_cons]
              have hsplit : ∑ v : V, (a + as.sum) v = (∑ v : V, a v) + ∑ v : V, as.sum v := by
                simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
              rw [hsplit, ihL (fun b hb => haS b (List.mem_cons_of_mem a hb))]
              obtain ⟨edge, hedge, rfl⟩ := haS a List.mem_cons_self
              obtain ⟨u, w, huw, rfl⟩ := (Clutter.mem_ofGraph_edges_iff G edge).mp hedge
              have ha2 : ∑ v : V, finsetExp ({u, w} : Finset V) v = 2 := by
                simp_rw [finsetExp_apply]; rw [Finset.sum_boole, Nat.cast_id]
                have hfilt : Finset.univ.filter (fun v => v ∈ ({u, w} : Finset V)) = {u, w} := by ext q; simp
                rw [hfilt, Finset.card_pair (G.ne_of_adj huw)]
              omega
          rw [hsum_list l hlS, hlen]
        have hrhs : ∑ v : V, l.sum v ≤ ∑ v : V, d v := Finset.sum_le_sum fun v _ => hle v
        omega
    refine ⟨?_, d, hd_deg, hcolon_m⟩
    apply Set.Subset.antisymm
    · intro p hp
      by_cases hpm : p = maxHomogIdeal K
      · exact Or.inr (Set.mem_singleton_iff.mpr hpm)
      · exact Or.inl (hproper t ht1 p hp hpm)
    · rintro p (hpmin | hpmax)
      · exact edgeIdeal_minimalPrimes_subset_associatedPrimes_pow K (Clutter.ofGraph G) ht1 hpmin
      · rw [Set.mem_singleton_iff.mp hpmax, mem_associatedPrimes_quotient_iff]
        exact ⟨varPrime_isPrime K Finset.univ, MvPolynomial.monomial d 1, hcolon_m.symm⟩


/-!
Integral closure of an ideal via the Rees subalgebra, Lemma 4.7, and open claims 16..22.
-/

/-- The Rees subalgebra `R[Jt] ⊆ R[t]` of an ideal `J` in a commutative ring `R`. -/
def reesSubalgebra {R : Type*} [CommRing R] (J : Ideal R) : Subalgebra R (Polynomial R) where
  carrier := { f : Polynomial R | ∀ k : ℕ, f.coeff k ∈ J ^ k }
  mul_mem' := by
    intro f g hf hg k
    rw [Polynomial.coeff_mul]
    apply Ideal.sum_mem
    intro x hx
    have hsum : x.1 + x.2 = k := by simpa using hx
    rw [← hsum, pow_add]
    exact Ideal.mul_mem_mul (hf x.1) (hg x.2)
  one_mem' := by
    intro k
    rw [Polynomial.coeff_one]
    split_ifs with hk
    · subst hk; rw [pow_zero, Ideal.one_eq_top]; trivial
    · exact Ideal.zero_mem _
  add_mem' := by
    intro f g hf hg k
    rw [Polynomial.coeff_add]
    exact Ideal.add_mem _ (hf k) (hg k)
  zero_mem' := by
    intro k
    rw [Polynomial.coeff_zero]
    exact Ideal.zero_mem _
  algebraMap_mem' := by
    intro r k
    change (Polynomial.C r).coeff k ∈ J ^ k
    rw [Polynomial.coeff_C]
    split_ifs with hk
    · subst hk; rw [pow_zero, Ideal.one_eq_top]; trivial
    · exact Ideal.zero_mem _

/-- Integral closure of an ideal `J`: elements `r ∈ R` such that `r * t` is integral over `R[Jt]`. -/
def idealIntegralClosure {R : Type*} [CommRing R] (J : Ideal R) : Ideal R where
  carrier := { r : R | IsIntegral (reesSubalgebra J) (Polynomial.C r * Polynomial.X) }
  add_mem' := by
    intro a b ha hb
    change IsIntegral (reesSubalgebra J) (Polynomial.C (a + b) * Polynomial.X)
    rw [map_add, add_mul]
    exact ha.add hb
  zero_mem' := by
    change IsIntegral (reesSubalgebra J) (Polynomial.C 0 * Polynomial.X)
    rw [map_zero, zero_mul]
    exact isIntegral_zero
  smul_mem' := by
    intro c r hr
    change IsIntegral (reesSubalgebra J) (Polynomial.C (c * r) * Polynomial.X)
    rw [map_mul, mul_assoc]
    have hc : Polynomial.C c ∈ reesSubalgebra J := (reesSubalgebra J).algebraMap_mem c
    have hci : IsIntegral (reesSubalgebra J) (Polynomial.C c) :=
      isIntegral_algebraMap (x := (⟨Polynomial.C c, hc⟩ : reesSubalgebra J))
    exact hci.mul hr

lemma le_idealIntegralClosure {R : Type*} [CommRing R] (J : Ideal R) :
    J ≤ idealIntegralClosure J := by
  intro r hr
  change IsIntegral (reesSubalgebra J) (Polynomial.C r * Polynomial.X)
  have hmem : Polynomial.C r * Polynomial.X ∈ reesSubalgebra J := by
    intro k
    rw [Polynomial.coeff_C_mul_X]
    split_ifs with hk
    · subst hk; simpa using hr
    · exact Ideal.zero_mem _
  exact isIntegral_algebraMap (x := (⟨Polynomial.C r * Polynomial.X, hmem⟩ : reesSubalgebra J))

lemma mem_idealIntegralClosure_iff_monic_eq {R : Type*} [CommRing R] [Nontrivial R]
    (J : Ideal R) (r : R) :
    r ∈ idealIntegralClosure J ↔
      ∃ (k : ℕ) (a : ℕ → R), 1 ≤ k ∧ (∀ j < k, a j ∈ J ^ (k - j)) ∧
        r ^ k + ∑ j ∈ Finset.range k, a j * r ^ j = 0 := by
  constructor
  · rintro ⟨p, hp_monic, hp_eval⟩
    set k := p.natDegree
    have hk_pos : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hk0
      rw [hp1, Polynomial.eval₂_one] at hp_eval
      exact one_ne_zero hp_eval
    refine ⟨k, fun j => ((p.coeff j : Polynomial R)).coeff (k - j), hk_pos, ?_, ?_⟩
    · intro j _
      exact (p.coeff j).2 (k - j)
    · have hcoeff := congrArg (fun f : Polynomial R => f.coeff k) hp_eval
      rw [Polynomial.coeff_zero, Polynomial.eval₂_eq_sum_range] at hcoeff
      have hsum_coeff : (∑ i ∈ Finset.range (k + 1),
          (algebraMap (reesSubalgebra J) (Polynomial R)) (p.coeff i) *
            (Polynomial.C r * Polynomial.X) ^ i).coeff k =
          ∑ i ∈ Finset.range (k + 1),
            ((algebraMap (reesSubalgebra J) (Polynomial R)) (p.coeff i) *
              (Polynomial.C r * Polynomial.X) ^ i).coeff k := by
        simpa [Polynomial.lcoeff_apply] using
          map_sum (Polynomial.lcoeff R k)
            (fun i => (algebraMap (reesSubalgebra J) (Polynomial R)) (p.coeff i) *
              (Polynomial.C r * Polynomial.X) ^ i)
            (Finset.range (k + 1))
      rw [hsum_coeff, Finset.sum_range_succ] at hcoeff
      have htop : ((algebraMap (reesSubalgebra J) (Polynomial R)) (p.coeff k) *
          (Polynomial.C r * Polynomial.X) ^ k).coeff k = r ^ k := by
        have hlc : p.coeff k = 1 := hp_monic.coeff_natDegree
        rw [hlc, map_one, one_mul, mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      rw [htop, add_comm] at hcoeff
      have hterms : ∀ j ∈ Finset.range k,
          ((algebraMap (reesSubalgebra J) (Polynomial R)) (p.coeff j) *
            (Polynomial.C r * Polynomial.X) ^ j).coeff k =
          ((p.coeff j : Polynomial R).coeff (k - j)) * r ^ j := by
        intro j hj
        have hjk : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
        rw [mul_pow, ← map_pow, ← mul_assoc, Polynomial.coeff_mul_X_pow', if_pos hjk,
          Polynomial.coeff_mul_C]
        rfl
      rw [Finset.sum_congr rfl hterms] at hcoeff
      exact hcoeff
  · rintro ⟨k, a, hk_pos, ha, heq⟩
    let mkCoeff : ℕ → reesSubalgebra J := fun j =>
      ⟨Polynomial.C (if j < k then a j else 0) * Polynomial.X ^ (k - j), by
        intro m
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hm hj
        · subst hm; exact ha j hj
        · exact Ideal.zero_mem _
        · exact Ideal.zero_mem _⟩
    let p : Polynomial (reesSubalgebra J) :=
      Polynomial.X ^ k + ∑ j ∈ Finset.range k, Polynomial.C (mkCoeff j) * Polynomial.X ^ j
    refine ⟨p, ?_, ?_⟩
    · have hdeg : (∑ j ∈ Finset.range k, Polynomial.C (mkCoeff j) * Polynomial.X ^ j).degree <
          (Polynomial.X ^ k : Polynomial (reesSubalgebra J)).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr ?_
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        calc (Polynomial.C (mkCoeff j) * Polynomial.X ^ j).degree
            ≤ (Polynomial.C (mkCoeff j)).degree + (Polynomial.X ^ j).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (j : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
          _ = (j : WithBot ℕ) := zero_add _
          _ < (k : WithBot ℕ) := WithBot.coe_lt_coe.mpr hjk
      exact (Polynomial.monic_X_pow k).add_of_left hdeg
    · have heval_p : Polynomial.eval₂ (algebraMap (reesSubalgebra J) (Polynomial R))
          (Polynomial.C r * Polynomial.X) p =
          (Polynomial.C r * Polynomial.X) ^ k +
          ∑ j ∈ Finset.range k,
            ((mkCoeff j : Polynomial R)) * (Polynomial.C r * Polynomial.X) ^ j := by
        simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
          Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rfl
      rw [heval_p]
      have hterm : ∀ j ∈ Finset.range k,
          ((mkCoeff j : Polynomial R)) * (Polynomial.C r * Polynomial.X) ^ j =
          Polynomial.C (a j * r ^ j) * Polynomial.X ^ k := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hjk_le : j ≤ k := le_of_lt hjk
        change (Polynomial.C (if j < k then a j else 0) * Polynomial.X ^ (k - j)) *
            (Polynomial.C r * Polynomial.X) ^ j = _
        rw [if_pos hjk, mul_pow, ← map_pow, map_mul]
        calc (Polynomial.C (a j) * Polynomial.X ^ (k - j)) * (Polynomial.C (r ^ j) * Polynomial.X ^ j)
            = (Polynomial.C (a j) * Polynomial.C (r ^ j)) * (Polynomial.X ^ (k - j) * Polynomial.X ^ j) := by ring
          _ = (Polynomial.C (a j) * Polynomial.C (r ^ j)) * Polynomial.X ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hjk_le]
      rw [Finset.sum_congr rfl hterm, mul_pow, ← map_pow, ← Finset.sum_mul, ← map_sum,
        ← add_mul, ← map_add, heq, map_zero, zero_mul]

lemma wdeg_mul_ge {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (w : V → ℕ) {f g : MvPolynomial V K} {a b : ℕ}
    (hf : ∀ d ∈ f.support, a ≤ ∑ v : V, w v * d v)
    (hg : ∀ d ∈ g.support, b ≤ ∑ v : V, w v * d v) :
    ∀ d ∈ (f * g).support, a + b ≤ ∑ v : V, w v * d v := by
  intro d hd
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hd)
  have h1 := hf d₁ hd₁
  have h2 := hg d₂ hd₂
  have hsplit : ∑ v : V, w v * (d₁ + d₂) v = (∑ v : V, w v * d₁ v) + ∑ v : V, w v * d₂ v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.add_apply, mul_add]
  omega

lemma wdeg_pow_ge {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (w : V → ℕ) {f : MvPolynomial V K} {a : ℕ}
    (hf : ∀ d ∈ f.support, a ≤ ∑ v : V, w v * d v) (k : ℕ) :
    ∀ d ∈ (f ^ k).support, k * a ≤ ∑ v : V, w v * d v := by
  induction k with
  | zero => intro d _; simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact wdeg_mul_ge w ih hf

lemma wdeg_ideal_pow_ge {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (w : V → ℕ) {J : Ideal (MvPolynomial V K)} {M : ℕ}
    (hJ : ∀ g ∈ J, ∀ d ∈ g.support, M ≤ ∑ v : V, w v * d v) (m : ℕ) :
    ∀ g ∈ J ^ m, ∀ d ∈ g.support, m * M ≤ ∑ v : V, w v * d v := by
  induction m with
  | zero => intro g _ d _; simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    intro g hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro x hx y hy
      exact wdeg_mul_ge w (ih x hx) (hJ y hy)
    · intro x y hx hy d hd
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hdx | hdy
      · exact hx d hdx
      · exact hy d hdy

lemma lex_min_wdeg_pow_support {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (w : V → ℕ) (eV : V ≃ Fin (Fintype.card V)) {r : MvPolynomial V K}
    {d₀ : V →₀ ℕ} (hd₀ : d₀ ∈ r.support)
    (hmin_w : ∀ d ∈ r.support, ∑ v : V, w v * d₀ v ≤ ∑ v : V, w v * d v)
    (hmin_lex : ∀ d ∈ r.support, ∑ v : V, w v * d v = ∑ v : V, w v * d₀ v →
      toLex (fun i => d₀ (eV.symm i)) ≤ toLex (fun i => d (eV.symm i))) :
    ∀ k : ℕ, k • d₀ ∈ (r ^ k).support ∧
      (∀ d ∈ (r ^ k).support, k * (∑ v : V, w v * d₀ v) ≤ ∑ v : V, w v * d v) ∧
      (∀ d ∈ (r ^ k).support, ∑ v : V, w v * d v = k * (∑ v : V, w v * d₀ v) →
        toLex (fun i => (k • d₀) (eV.symm i)) ≤ toLex (fun i => d (eV.symm i))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, by intro d _; simp, ?_⟩
    intro d hd _
    have hd0 : d = 0 := by simpa using hd
    subst hd0; simp
  | succ k ih =>
    obtain ⟨ih_supp, ih_w, ih_lex⟩ := ih
    rw [pow_succ, succ_nsmul]
    have hmul_w : ∀ d ∈ (r ^ k * r).support, (k + 1) * (∑ v : V, w v * d₀ v) ≤ ∑ v : V, w v * d v := by
      rw [Nat.succ_mul]
      exact wdeg_mul_ge w ih_w hmin_w
    have hkey : ∀ d₁ ∈ (r ^ k).support, ∀ d₂ ∈ r.support,
        d₁ + d₂ = k • d₀ + d₀ → d₁ = k • d₀ ∧ d₂ = d₀ := by
      intro d₁ hd₁ d₂ hd₂ hsum
      have hw_sum : ∑ v : V, w v * (d₁ + d₂) v =
          (∑ v : V, w v * d₁ v) + ∑ v : V, w v * d₂ v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.add_apply, mul_add]
      have hw_rhs : ∑ v : V, w v * (k • d₀ + d₀) v =
          k * (∑ v : V, w v * d₀ v) + ∑ v : V, w v * d₀ v := by
        have : ∀ v : V, w v * (k • d₀ + d₀) v = k * (w v * d₀ v) + w v * d₀ v := by
          intro v; simp [Finsupp.add_apply, Finsupp.smul_apply]; ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := ih_w d₁ hd₁
      have h2 := hmin_w d₂ hd₂
      have hw1 : ∑ v : V, w v * d₁ v = k * (∑ v : V, w v * d₀ v) := by
        rw [hsum] at hw_sum; omega
      have hw2 : ∑ v : V, w v * d₂ v = ∑ v : V, w v * d₀ v := by
        rw [hsum] at hw_sum; omega
      have hlex1 := ih_lex d₁ hd₁ hw1
      have hlex2 := hmin_lex d₂ hd₂ hw2
      rcases hlex1.eq_or_lt with h1eq | h1lt
      · have hd1eq : d₁ = k • d₀ := by
          ext v; have := congrFun (ofLex.injective h1eq) (eV v); simpa using this.symm
        subst hd1eq
        exact ⟨rfl, add_left_cancel hsum⟩
      · exfalso
        have hlt := lex_add_lt_of_lt_of_le h1lt hlex2
        have hfeq : (fun i => (k • d₀) (eV.symm i)) + (fun i => d₀ (eV.symm i)) =
            (fun i => d₁ (eV.symm i)) + (fun i => d₂ (eV.symm i)) := by
          ext i; simp only [Pi.add_apply, ← Finsupp.add_apply, hsum]
        rw [hfeq] at hlt
        exact lt_irrefl _ hlt
    refine ⟨?_, hmul_w, ?_⟩
    · classical
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (k • d₀, d₀)]
      · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ih_supp) (MvPolynomial.mem_support_iff.mp hd₀)
      · intro ⟨d₁, d₂⟩ hx hne
        have hsum : d₁ + d₂ = k • d₀ + d₀ := by simpa using hx
        by_cases h1 : d₁ ∈ (r ^ k).support
        · by_cases h2 : d₂ ∈ r.support
          · obtain ⟨rfl, rfl⟩ := hkey d₁ h1 d₂ h2 hsum
            exact False.elim (hne rfl)
          · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
      · intro h; exact False.elim (h (by simp))
    · intro d hd hwd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (r ^ k) r hd)
      have hw_sum : ∑ v : V, w v * (d₁ + d₂) v =
          (∑ v : V, w v * d₁ v) + ∑ v : V, w v * d₂ v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.add_apply, mul_add]
      have h1 := ih_w d₁ hd₁
      have h2 := hmin_w d₂ hd₂
      have hw1 : ∑ v : V, w v * d₁ v = k * (∑ v : V, w v * d₀ v) := by
        rw [Nat.succ_mul] at hwd; omega
      have hw2 : ∑ v : V, w v * d₂ v = ∑ v : V, w v * d₀ v := by
        rw [Nat.succ_mul] at hwd; omega
      have hlex1 := ih_lex d₁ hd₁ hw1
      have hlex2 := hmin_lex d₂ hd₂ hw2
      rcases hlex1.eq_or_lt with h1eq | h1lt
      · have hd1eq : d₁ = k • d₀ := by
          ext v; have := congrFun (ofLex.injective h1eq) (eV v); simpa using this.symm
        subst hd1eq
        rcases hlex2.eq_or_lt with h2eq | h2lt
        · have hd2eq : d₂ = d₀ := by
            ext v; have := congrFun (ofLex.injective h2eq) (eV v); simpa using this.symm
          subst hd2eq; exact le_refl _
        · have hlt := lex_add_lt_of_lt_of_le h2lt (le_refl (toLex (fun i => (k • d₀) (eV.symm i))))
          have hfeq1 : (fun i => d₀ (eV.symm i)) + (fun i => (k • d₀) (eV.symm i)) =
              (fun i => (k • d₀ + d₀) (eV.symm i)) := by ext i; simp [add_comm]
          have hfeq2 : (fun i => d₂ (eV.symm i)) + (fun i => (k • d₀) (eV.symm i)) =
              (fun i => (k • d₀ + d₂) (eV.symm i)) := by ext i; simp [add_comm]
          rw [hfeq1, hfeq2] at hlt
          exact le_of_lt hlt
      · have hlt := lex_add_lt_of_lt_of_le h1lt hlex2
        have hfeq1 : (fun i => (k • d₀) (eV.symm i)) + (fun i => d₀ (eV.symm i)) =
            (fun i => (k • d₀ + d₀) (eV.symm i)) := by ext i; simp
        have hfeq2 : (fun i => d₁ (eV.symm i)) + (fun i => d₂ (eV.symm i)) =
            (fun i => (d₁ + d₂) (eV.symm i)) := by ext i; simp
        rw [hfeq1, hfeq2] at hlt
        exact le_of_lt hlt

lemma wdeg_idealIntegralClosure_ge {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (w : V → ℕ) {J : Ideal (MvPolynomial V K)} {M : ℕ}
    (hJ : ∀ g ∈ J, ∀ d ∈ g.support, M ≤ ∑ v : V, w v * d v)
    {r : MvPolynomial V K} (hr : r ∈ idealIntegralClosure J) :
    ∀ d ∈ r.support, M ≤ ∑ v : V, w v * d v := by
  classical
  by_contra hnot
  push_neg at hnot
  obtain ⟨d_bad, hd_bad, hbad_lt⟩ := hnot
  have hne : r.support.Nonempty := ⟨d_bad, hd_bad⟩
  obtain ⟨d_m, hd_m, hmin_w⟩ := r.support.exists_min_image (fun d => ∑ v : V, w v * d v) hne
  set m := ∑ v : V, w v * d_m v
  have hm_lt : m < M := lt_of_le_of_lt (hmin_w d_bad hd_bad) hbad_lt
  let minSet := r.support.filter (fun d => ∑ v : V, w v * d v = m)
  have hminSet_ne : minSet.Nonempty := ⟨d_m, Finset.mem_filter.mpr ⟨hd_m, rfl⟩⟩
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨d₀, hd₀_min, hlex_min⟩ :=
    minSet.exists_min_image (fun d => toLex (fun i => d (eV.symm i))) hminSet_ne
  have hd₀ : d₀ ∈ r.support := (Finset.mem_filter.mp hd₀_min).1
  have hd₀_w : ∑ v : V, w v * d₀ v = m := (Finset.mem_filter.mp hd₀_min).2
  obtain ⟨k, a, hk_pos, ha, heq⟩ := (mem_idealIntegralClosure_iff_monic_eq J r).mp hr
  have hk_supp : k • d₀ ∈ (r ^ k).support :=
    (lex_min_wdeg_pow_support w eV hd₀ (fun d hd => by rw [hd₀_w]; exact hmin_w d hd)
      (fun d hd hwd => hlex_min d (Finset.mem_filter.mpr ⟨hd, by rwa [hd₀_w] at hwd⟩)) k).1
  have hsum_zero : (∑ j ∈ Finset.range k, a j * r ^ j).coeff (k • d₀) = 0 := by
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    by_contra hnz
    have hsupp_j : k • d₀ ∈ (a j * r ^ j).support := MvPolynomial.mem_support_iff.mpr hnz
    have hge := wdeg_mul_ge w
      (wdeg_ideal_pow_ge w hJ (k - j) (a j) (ha j hjk))
      (wdeg_pow_ge w (fun d hd => hmin_w d hd) j)
      (k • d₀) hsupp_j
    have hkd0_w : ∑ v : V, w v * (k • d₀) v = k * m := by
      have : ∀ v : V, w v * (k • d₀) v = k * (w v * d₀ v) := by intro v; simp; ring
      simp_rw [this, ← Finset.mul_sum, hd₀_w]
    rw [hkd0_w] at hge
    have hstrict : k * m < (k - j) * M + j * m := by
      have h1 : (k - j) * m < (k - j) * M := Nat.mul_lt_mul_of_pos_left hm_lt (by omega)
      have h2 : (k - j) * m + j * m = k * m := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hjk)]
      omega
    omega
  have hcoeff := congrArg (fun q : MvPolynomial V K => q.coeff (k • d₀)) heq
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero, hsum_zero, add_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hk_supp hcoeff

lemma mul_mem_idealIntegralClosure_iff {R : Type*} [CommRing R] [IsDomain R]
    (J : Ideal R) {c : R} (hc : c ≠ 0) (u : R) :
    c * u ∈ idealIntegralClosure (Ideal.span {c} * J) ↔ u ∈ idealIntegralClosure J := by
  rw [mem_idealIntegralClosure_iff_monic_eq, mem_idealIntegralClosure_iff_monic_eq]
  constructor
  · rintro ⟨k, a, hk, ha, heq⟩
    have hex : ∀ j < k, ∃ b ∈ J ^ (k - j), a j = c ^ (k - j) * b := by
      intro j hj
      have haj : a j ∈ Ideal.span {c ^ (k - j)} * J ^ (k - j) := by
        have h1 : (Ideal.span {c} * J) ^ (k - j) = Ideal.span {c ^ (k - j)} * J ^ (k - j) := by
          rw [mul_pow, Ideal.span_singleton_pow]
        rw [← h1]; exact ha j hj
      have hsub : Ideal.span {c ^ (k - j)} * J ^ (k - j) ≤
          Submodule.map (LinearMap.mulLeft R (c ^ (k - j))) (J ^ (k - j)) := by
        rw [Ideal.mul_le]
        intro x hx y hy
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
        change c ^ (k - j) * q * y ∈ _
        rw [mul_assoc]
        exact ⟨q * y, Ideal.mul_mem_left _ q hy, rfl⟩
      have haj' := hsub haj
      obtain ⟨b, hb, hbeq⟩ := haj'
      exact ⟨b, hb, hbeq.symm⟩
    classical
    refine ⟨k, fun j => if hj : j < k then (hex j hj).choose else 0, hk, ?_, ?_⟩
    · intro j hj; simp [hj, (hex j hj).choose_spec.1]
    · have hck_ne : c ^ k ≠ 0 := pow_ne_zero k hc
      apply mul_left_cancel₀ hck_ne
      rw [mul_zero, mul_add, ← mul_pow, Finset.mul_sum]
      have hterms : ∀ j ∈ Finset.range k,
          c ^ k * ((if hj : j < k then (hex j hj).choose else 0) * u ^ j) =
          a j * (c * u) ^ j := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        simp only [hjk, dite_true]
        set b := (hex j hjk).choose
        have hspec : a j = c ^ (k - j) * b := (hex j hjk).choose_spec.2
        rw [hspec, mul_pow]
        have hpow : c ^ (k - j) * c ^ j = c ^ k := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjk)]
        calc c ^ k * (b * u ^ j)
            = (c ^ (k - j) * c ^ j) * (b * u ^ j) := by rw [hpow]
          _ = c ^ (k - j) * b * (c ^ j * u ^ j) := by ring
      rw [Finset.sum_congr rfl hterms]
      exact heq
  · rintro ⟨k, b, hk, hb, heq⟩
    refine ⟨k, fun j => c ^ (k - j) * b j, hk, ?_, ?_⟩
    · intro j hj
      rw [mul_pow, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hb j hj)
    · have hterms : ∀ j ∈ Finset.range k,
          c ^ (k - j) * b j * (c * u) ^ j = c ^ k * (b j * u ^ j) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hpow : c ^ (k - j) * c ^ j = c ^ k := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjk)]
        rw [mul_pow]
        calc c ^ (k - j) * b j * (c ^ j * u ^ j)
            = (c ^ (k - j) * c ^ j) * (b j * u ^ j) := by ring
          _ = c ^ k * (b j * u ^ j) := by rw [hpow]
      rw [Finset.sum_congr rfl hterms, mul_pow, ← Finset.mul_sum, ← mul_add, heq, mul_zero]

lemma varPrime_univ_isMaximal {V : Type*} [Fintype V] [DecidableEq V] (K : Type*) [Field K] :
    (varPrime K (Finset.univ : Finset V)).IsMaximal := by
  have hker : RingHom.ker (MvPolynomial.eval (fun _ : V => (0 : K))) = varPrime K Finset.univ := by
    ext f
    rw [RingHom.mem_ker, mem_varPrime_iff]
    constructor
    · intro h0 d hd
      by_contra hno
      push_neg at hno
      have hd0 : d = 0 := by ext v; have := hno v (Finset.mem_univ v); rw [Finsupp.zero_apply]; omega
      subst hd0
      have hev : MvPolynomial.eval (fun _ : V => (0 : K)) f = f.coeff 0 := by
        rw [MvPolynomial.eval_eq']
        rw [Finset.sum_eq_single (0 : V →₀ ℕ)]
        · simp
        · intro b hb hb0
          have hex : ∃ v : V, b v ≠ 0 := by
            by_contra hall; push_neg at hall; exact hb0 (Finsupp.ext hall)
          obtain ⟨v, hv⟩ := hex
          have hprod : ∏ i : V, (0 : K) ^ b i = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ v) (zero_pow hv)
          rw [hprod, mul_zero]
        · intro h0s; exact False.elim (h0s hd)
      rw [hev] at h0
      exact MvPolynomial.mem_support_iff.mp hd h0
    · intro h
      rw [MvPolynomial.eval_eq']
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨v, _, hv⟩ := h d hd
      have hprod : ∏ i : V, (0 : K) ^ d i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (zero_pow (by omega))
      rw [hprod, mul_zero]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩)

/-- Lemma 4.7 (`ME`): For a monomial ideal in `n <= 2` variables, `Ass(R / \overline{I^t}) = Ass(R / \overline{I})` for all `t >= 1`. -/
def claim_15 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (I : Ideal (MvPolynomial V K)) (t : ℕ),
    Fintype.card V ≤ 2 → IsMonomialIdeal I → 1 ≤ t →
    associatedPrimes (MvPolynomial V K)
      (MvPolynomial V K ⧸ idealIntegralClosure (I ^ t)) =
    associatedPrimes (MvPolynomial V K)
      (MvPolynomial V K ⧸ idealIntegralClosure I)

theorem prove_claim_15 : claim_15 := by
  classical
  intro V _ _ K _ I t hcard ⟨S, hIS⟩ ht
  subst hIS
  -- Handle I = ⊥ or I = ⊤
  by_cases hSne : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    have hbot : monomialIdeal K S = ⊥ := by rw [hSne, monomialIdeal, Set.image_empty, Ideal.span_empty]
    rw [hbot, Ideal.bot_pow (by omega : t ≠ 0)]
  by_cases h0S : (0 : V →₀ ℕ) ∈ S
  · have htop : monomialIdeal K S = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      have h1 : (1 : MvPolynomial V K) = MvPolynomial.monomial 0 1 := by simp
      rw [h1, monomial_mem_monomialIdeal_iff]; exact ⟨0, h0S, le_refl _⟩
    rw [htop, Ideal.top_pow]
  -- Split by Fintype.card V = 0, 1, 2
  have hcard_cases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · -- card V = 0: every exponent is 0, contradicting 0 ∉ S and S.Nonempty
    obtain ⟨s, hs⟩ := hSne
    have hs0 : s = 0 := by
      ext v
      exact False.elim (Fintype.card_eq_zero_iff.mp h0 |>.false v)
    exact False.elim (h0S (hs0 ▸ hs))
  · -- card V = 1
    let eV : V ≃ Fin 1 := Fintype.equivFinOfCardEq h1
    let v₀ : V := eV.symm 0
    have hall_v : ∀ v : V, v = v₀ := fun v => by
      have : eV v = 0 := Subsingleton.elim _ _
      exact eV.injective (by simpa [v₀] using this)
    have hex_a : ∃ a : ℕ, ∃ s ∈ S, s v₀ = a := by
      obtain ⟨s, hs⟩ := hSne; exact ⟨s v₀, s, hs, rfl⟩
    let a := Nat.find hex_a
    obtain ⟨s₀, hs₀S, hs₀a⟩ := Nat.find_spec hex_a
    have ha_le : ∀ s ∈ S, a ≤ s v₀ := fun s hs => Nat.find_min' hex_a ⟨s, hs, rfl⟩
    have ha_pos : 1 ≤ a := by
      by_contra hlt
      have ha0 : a = 0 := by omega
      have hs00 : s₀ = 0 := by ext v; rw [hall_v v, Finsupp.zero_apply]; omega
      exact h0S (hs00 ▸ hs₀S)
    have hIeq : monomialIdeal K S = monomialIdeal K {Finsupp.single v₀ a} := by
      ext f
      rw [mem_monomialIdeal_iff, mem_monomialIdeal_iff]
      constructor
      · intro hf d hd
        obtain ⟨s, hsS, hsle⟩ := hf d hd
        refine ⟨Finsupp.single v₀ a, rfl, fun v => ?_⟩
        rw [hall_v v, Finsupp.single_apply, if_pos rfl]
        exact le_trans (ha_le s hsS) (hsle v₀)
      · intro hf d hd
        obtain ⟨_, rfl, hle⟩ := hf d hd
        refine ⟨s₀, hs₀S, fun v => ?_⟩
        rw [hall_v v, hs₀a]
        have h1 := hle v₀
        rw [Finsupp.single_apply, if_pos rfl] at h1
        exact h1
    have hclosed : ∀ k : ℕ, 1 ≤ k →
        idealIntegralClosure ((monomialIdeal K S) ^ k) = monomialIdeal K {Finsupp.single v₀ (k * a)} := by
      intro k hk
      have hpow_eq : (monomialIdeal K S) ^ k = monomialIdeal K {Finsupp.single v₀ (k * a)} := by
        rw [hIeq, monomialIdeal_pow]
        ext f; rw [mem_monomialIdeal_iff, mem_monomialIdeal_iff]
        constructor
        · intro hf d hd
          obtain ⟨_, ⟨l, hlen, hl, rfl⟩, hle⟩ := hf d hd
          refine ⟨Finsupp.single v₀ (k * a), rfl, fun v => ?_⟩
          rw [hall_v v, Finsupp.single_apply, if_pos rfl]
          have hlsum : l.sum v₀ = k * a := by
            have hrep : l = List.replicate k (Finsupp.single v₀ a) :=
              List.eq_replicate_iff.mpr ⟨hlen, fun x hx => Set.mem_singleton_iff.mp (hl x hx)⟩
            rw [hrep, List.sum_replicate]; simp
          have := hle v₀; omega
        · intro hf d hd
          obtain ⟨_, rfl, hle⟩ := hf d hd
          refine ⟨Finsupp.single v₀ (k * a), ⟨List.replicate k (Finsupp.single v₀ a),
            List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl,
            by rw [List.sum_replicate]; ext v; rw [hall_v v]; simp⟩, hle⟩
      rw [hpow_eq]
      apply le_antisymm _ (le_idealIntegralClosure _)
      intro r hr
      rw [mem_monomialIdeal_iff]
      intro d hd
      have hge := wdeg_idealIntegralClosure_ge (fun _ => 1)
        (J := monomialIdeal K {Finsupp.single v₀ (k * a)}) (M := k * a)
        (fun g hg d' hd' => by
          obtain ⟨_, rfl, hle⟩ := (mem_monomialIdeal_iff _ g).mp hg d' hd'
          have h1 := hle v₀
          simp only [Finsupp.single_apply, if_pos rfl] at h1
          have hsum : ∑ v : V, 1 * d' v = d' v₀ := by
            rw [Finset.sum_eq_single v₀]
            · simp
            · intro v _ hv; exact False.elim (hv (hall_v v))
            · intro h; exact False.elim (h (Finset.mem_univ v₀))
          rw [hsum]; exact h1)
        hr d hd
      have hsum : ∑ v : V, 1 * d v = d v₀ := by
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro v _ hv; exact False.elim (hv (hall_v v))
        · intro h; exact False.elim (h (Finset.mem_univ v₀))
      refine ⟨Finsupp.single v₀ (k * a), rfl, fun v => ?_⟩
      rw [hall_v v, Finsupp.single_apply, if_pos rfl]; omega
    have hass_eq : ∀ m : ℕ, 1 ≤ m →
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ monomialIdeal K {Finsupp.single v₀ m}) =
        {varPrime K {v₀}} := by
      intro m hm
      ext p
      rw [Set.mem_singleton_iff]
      constructor
      · intro hp
        obtain ⟨⟨A, hpA⟩, ⟨d, hpd⟩⟩ := associatedPrime_monomialIdeal_spec _ hp
        have hcol := (colon_monomial_eq_varPrime_iff _ d A).mp (by rw [← hpd, hpA])
        have hv₀A : v₀ ∈ A := by
          by_contra hnot
          have h1 := hcol.2 (Finsupp.single v₀ m) (fun v hv => by
            rw [hall_v v] at hv; exact False.elim (hnot hv))
          apply h1
          rw [monomial_mem_monomialIdeal_iff]
          exact ⟨Finsupp.single v₀ m, rfl, le_add_self⟩
        have hAeq : A = {v₀} := by
          ext v; simp only [Finset.mem_singleton]
          constructor
          · intro _; exact hall_v v
          · rintro rfl; exact hv₀A
        rw [hpA, hAeq]
      · rintro rfl
        rw [mem_associatedPrimes_quotient_iff]
        refine ⟨varPrime_isPrime K {v₀}, MvPolynomial.monomial (Finsupp.single v₀ (m - 1)) 1, ?_⟩
        symm
        rw [colon_monomial_eq_varPrime_iff]
        constructor
        · intro v hv
          rw [Finset.mem_singleton.mp hv, monomial_mem_monomialIdeal_iff]
          refine ⟨Finsupp.single v₀ m, rfl, fun u => ?_⟩
          rw [hall_v u]; simp; omega
        · intro e he
          rw [monomial_mem_monomialIdeal_iff]
          rintro ⟨_, rfl, hle⟩
          have h1 := hle v₀
          have he0 := he v₀ (Finset.mem_singleton_self v₀)
          simp [he0] at h1; omega
    conv_rhs => rw [← pow_one (monomialIdeal K S)]
    rw [hclosed t ht, hclosed 1 (le_refl 1), one_mul,
      hass_eq (t * a) (Nat.mul_pos ht ha_pos), hass_eq a ha_pos]
  · -- card V = 2
    let eV : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
    let v₀ : V := eV.symm 0
    let v₁ : V := eV.symm 1
    have hv01 : v₀ ≠ v₁ := fun h => by
      have := eV.symm.injective h; exact absurd this (by decide)
    have hall2 : ∀ v : V, v = v₀ ∨ v = v₁ := fun v => by
      have hv : eV v = 0 ∨ eV v = 1 := by generalize eV v = x; fin_cases x <;> simp
      rcases hv with h | h
      · left; exact eV.injective (by simpa [v₀] using h)
      · right; exact eV.injective (by simpa [v₁] using h)
    have hex_a : ∃ a : ℕ, ∃ s ∈ S, s v₀ = a := by obtain ⟨s, hs⟩ := hSne; exact ⟨s v₀, s, hs, rfl⟩
    have hex_b : ∃ b : ℕ, ∃ s ∈ S, s v₁ = b := by obtain ⟨s, hs⟩ := hSne; exact ⟨s v₁, s, hs, rfl⟩
    let a := Nat.find hex_a
    let b := Nat.find hex_b
    obtain ⟨sa, hsaS, hsaa⟩ := Nat.find_spec hex_a
    obtain ⟨sb, hsbS, hsbb⟩ := Nat.find_spec hex_b
    have ha_le : ∀ s ∈ S, a ≤ s v₀ := fun s hs => Nat.find_min' hex_a ⟨s, hs, rfl⟩
    have hb_le : ∀ s ∈ S, b ≤ s v₁ := fun s hs => Nat.find_min' hex_b ⟨s, hs, rfl⟩
    set base : V →₀ ℕ := Finsupp.single v₀ a + Finsupp.single v₁ b
    let S' : Set (V →₀ ℕ) := { m : V →₀ ℕ | m + base ∈ S }
    set c : MvPolynomial V K := MvPolynomial.monomial base (1 : K)
    have hc_ne : c ≠ 0 := by
      intro h0; have := congrArg (fun q : MvPolynomial V K => q.coeff base) h0; simp [c] at this
    have hbase_le : ∀ s ∈ S, base ≤ s := fun s hs v => by
      rcases hall2 v with rfl | rfl
      · simp [base, Finsupp.single_apply, hv01.symm]; exact ha_le s hs
      · simp [base, Finsupp.single_apply, hv01]; exact hb_le s hs
    have hIfact : monomialIdeal K S = Ideal.span {c} * monomialIdeal K S' := by
      apply le_antisymm
      · rw [monomialIdeal, Ideal.span_le]
        rintro _ ⟨s, hsS, rfl⟩
        have hle := hbase_le s hsS
        have hsum : (s - base) + base = s := tsub_add_cancel_of_le hle
        have hmul : c * MvPolynomial.monomial (s - base) (1 : K) = MvPolynomial.monomial s (1 : K) := by
          dsimp only [c]
          rw [MvPolynomial.monomial_mul, one_mul, add_comm, hsum]
        dsimp only
        rw [← hmul]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c)
          ((monomial_mem_monomialIdeal_iff S' (s - base)).mpr ⟨s - base, by simpa [S'] using hsum.symm ▸ hsS, le_refl _⟩)
      · rw [Ideal.mul_le]
        intro x hx y hy
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [mul_comm c q, mul_assoc]
        apply Ideal.mul_mem_left
        rw [mem_monomialIdeal_iff] at hy ⊢
        intro d hd
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul c y hd)
        have hd₁eq : d₁ = base := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd₁)
        subst hd₁eq
        obtain ⟨m, hmS', hmle⟩ := hy d₂ hd₂
        exact ⟨m + base, hmS', by rw [add_comm base d₂]; exact add_le_add hmle (le_refl base)⟩
    -- Helper: divisibility by c^k via wdeg
    have hdiv_pow : ∀ (k : ℕ) (r : MvPolynomial V K),
        r ∈ idealIntegralClosure ((monomialIdeal K S) ^ k) →
        ∃ u : MvPolynomial V K, r = c ^ k * u := by
      intro k r hr
      have hge0 : ∀ d ∈ r.support, k * a ≤ d v₀ := by
        have h1 := wdeg_idealIntegralClosure_ge (fun v => if v = v₀ then 1 else 0)
          (J := (monomialIdeal K S) ^ k) (M := k * a)
          (wdeg_ideal_pow_ge _ (fun g hg d hd => by
            obtain ⟨s, hsS, hsle⟩ := (mem_monomialIdeal_iff S g).mp hg d hd
            have hsum : ∑ v : V, (if v = v₀ then 1 else 0) * d v = d v₀ := by
              rw [Finset.sum_eq_single v₀]; simp; intro v _ hv; simp [hv]; intro h; exact False.elim (h (Finset.mem_univ v₀))
            have := ha_le s hsS; have := hsle v₀; omega) k) hr
        intro d hd
        have h2 := h1 d hd
        have hsum : ∑ v : V, (if v = v₀ then 1 else 0) * d v = d v₀ := by
          rw [Finset.sum_eq_single v₀]; simp; intro v _ hv; simp [hv]; intro h; exact False.elim (h (Finset.mem_univ v₀))
        omega
      have hge1 : ∀ d ∈ r.support, k * b ≤ d v₁ := by
        have h1 := wdeg_idealIntegralClosure_ge (fun v => if v = v₁ then 1 else 0)
          (J := (monomialIdeal K S) ^ k) (M := k * b)
          (wdeg_ideal_pow_ge _ (fun g hg d hd => by
            obtain ⟨s, hsS, hsle⟩ := (mem_monomialIdeal_iff S g).mp hg d hd
            have hsum : ∑ v : V, (if v = v₁ then 1 else 0) * d v = d v₁ := by
              rw [Finset.sum_eq_single v₁]; simp; intro v _ hv; simp [hv]; intro h; exact False.elim (h (Finset.mem_univ v₁))
            have := hb_le s hsS; have := hsle v₁; omega) k) hr
        intro d hd
        have h2 := h1 d hd
        have hsum : ∑ v : V, (if v = v₁ then 1 else 0) * d v = d v₁ := by
          rw [Finset.sum_eq_single v₁]; simp; intro v _ hv; simp [hv]; intro h; exact False.elim (h (Finset.mem_univ v₁))
        omega
      have hck_eq : c ^ k = MvPolynomial.monomial (k • base) (1 : K) := by
        clear hr hge0 hge1
        induction k with
        | zero => simp [c]
        | succ k ih =>
          rw [pow_succ, ih, show c = MvPolynomial.monomial base (1 : K) from rfl,
            MvPolynomial.monomial_mul, one_mul, succ_nsmul]
      refine ⟨∑ d ∈ r.support, MvPolynomial.monomial (d - k • base) (r.coeff d), ?_⟩
      rw [hck_eq, Finset.mul_sum]
      conv_lhs => rw [r.as_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [MvPolynomial.monomial_mul, one_mul]
      have hle : k • base ≤ d := fun v => by
        rcases hall2 v with rfl | rfl
        · simp [base, Finsupp.single_apply, hv01.symm]; exact hge0 d hd
        · simp [base, Finsupp.single_apply, hv01]; exact hge1 d hd
      exact congrArg (fun m => MvPolynomial.monomial m (r.coeff d))
        (by ext v; have := hle v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega)
    have hmem_L : ∀ (k : ℕ) (r : MvPolynomial V K),
        r ∈ idealIntegralClosure ((monomialIdeal K S) ^ k) ↔
        ∃ u ∈ idealIntegralClosure ((monomialIdeal K S') ^ k), r = c ^ k * u := by
      intro k r
      have hpow_fact : (monomialIdeal K S) ^ k = Ideal.span {c ^ k} * (monomialIdeal K S') ^ k := by
        rw [hIfact, mul_pow, Ideal.span_singleton_pow]
      constructor
      · intro hr
        obtain ⟨u, rfl⟩ := hdiv_pow k r hr
        rw [hpow_fact, mul_mem_idealIntegralClosure_iff _ (pow_ne_zero k hc_ne)] at hr
        exact ⟨u, hr, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rw [hpow_fact, mul_mem_idealIntegralClosure_iff _ (pow_ne_zero k hc_ne)]
        exact hu
    -- Subcase 1: 0 ∈ S' (so J = ⊤ and L_k = (c^k))
    by_cases h0S' : (0 : V →₀ ℕ) ∈ S'
    · have hJtop : monomialIdeal K S' = ⊤ := by
        apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
        have h1 : (1 : MvPolynomial V K) = MvPolynomial.monomial 0 1 := by simp
        rw [h1, monomial_mem_monomialIdeal_iff]; exact ⟨0, h0S', le_refl _⟩
      have hLk : ∀ k : ℕ, idealIntegralClosure ((monomialIdeal K S) ^ k) = monomialIdeal K {k • base} := by
        intro k
        have hck_eq : c ^ k = MvPolynomial.monomial (k • base) (1 : K) := by
          induction k with
          | zero => simp [c]
          | succ k ih =>
            rw [pow_succ, ih, show c = MvPolynomial.monomial base (1 : K) from rfl,
              MvPolynomial.monomial_mul, one_mul, succ_nsmul]
        ext r
        rw [hmem_L, hJtop, Ideal.top_pow]
        have htop_ic : idealIntegralClosure (⊤ : Ideal (MvPolynomial V K)) = ⊤ :=
          top_unique (le_idealIntegralClosure ⊤)
        rw [htop_ic]
        simp only [Submodule.mem_top, true_and, hck_eq]
        rw [monomialIdeal, Set.image_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
        · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
      have hass_princ : ∀ k : ℕ, 1 ≤ k →
          associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ monomialIdeal K {k • base}) =
          { p | (p = varPrime K {v₀} ∧ 0 < a) ∨ (p = varPrime K {v₁} ∧ 0 < b) } := by
        intro k hk
        ext p
        simp only [Set.mem_setOf_eq]
        constructor
        · intro hp
          obtain ⟨⟨A, hpA⟩, ⟨d, hpd⟩⟩ := associatedPrime_monomialIdeal_spec _ hp
          have hcol := (colon_monomial_eq_varPrime_iff _ d A).mp (by rw [← hpd, hpA])
          have hd_not : ¬ k • base ≤ d := by
            intro hle
            exact hcol.2 0 (fun _ _ => rfl) (by rw [add_zero, monomial_mem_monomialIdeal_iff]; exact ⟨k • base, rfl, hle⟩)
          have hcase : d v₀ < k * a ∨ d v₁ < k * b := by
            by_contra hno; push_neg at hno; apply hd_not; intro v
            rcases hall2 v with rfl | rfl
            · simp [base, Finsupp.single_apply, hv01.symm]; exact hno.1
            · simp [base, Finsupp.single_apply, hv01]; exact hno.2
          have hnot_both : ¬ (v₀ ∈ A ∧ v₁ ∈ A) := by
            rintro ⟨hv₀A, hv₁A⟩
            have h0 := (monomial_mem_monomialIdeal_iff _ _).mp (hcol.1 v₀ hv₀A)
            have h1 := (monomial_mem_monomialIdeal_iff _ _).mp (hcol.1 v₁ hv₁A)
            obtain ⟨_, rfl, h0le⟩ := h0
            obtain ⟨_, rfl, h1le⟩ := h1
            have h0_v1 := h0le v₁
            have h1_v0 := h1le v₀
            simp [base, Finsupp.single_apply, hv01, hv01.symm] at h0_v1 h1_v0
            omega
          have hAne : v₀ ∈ A ∨ v₁ ∈ A := by
            by_contra hneither; push_neg at hneither
            apply hcol.2 (k • base) (fun v hv => by
              rcases hall2 v with rfl | rfl
              · exact False.elim (hneither.1 hv)
              · exact False.elim (hneither.2 hv))
            rw [monomial_mem_monomialIdeal_iff]
            exact ⟨k • base, rfl, le_add_self⟩
          rcases hAne with hv₀A | hv₁A
          · have hv₁n : v₁ ∉ A := fun h => hnot_both ⟨hv₀A, h⟩
            have hAeq : A = {v₀} := by
              ext v; simp only [Finset.mem_singleton]
              constructor
              · intro hv; rcases hall2 v with rfl | rfl; rfl; exact False.elim (hv₁n hv)
              · rintro rfl; exact hv₀A
            have ha0 : 0 < a := by
              have h0 := (monomial_mem_monomialIdeal_iff _ _).mp (hcol.1 v₀ hv₀A)
              obtain ⟨_, rfl, h0le⟩ := h0
              have h0_v1 := h0le v₁
              simp [base, Finsupp.single_apply, hv01, hv01.symm] at h0_v1
              rcases hcase with hlt0 | hlt1
              · by_contra ha0; have : a = 0 := by omega
                rw [this, mul_zero] at hlt0; omega
              · omega
            exact Or.inl ⟨by rw [hpA, hAeq], ha0⟩
          · have hv₀n : v₀ ∉ A := fun h => hnot_both ⟨h, hv₁A⟩
            have hAeq : A = {v₁} := by
              ext v; simp only [Finset.mem_singleton]
              constructor
              · intro hv; rcases hall2 v with rfl | rfl; exact False.elim (hv₀n hv); rfl
              · rintro rfl; exact hv₁A
            have hb0 : 0 < b := by
              have h1 := (monomial_mem_monomialIdeal_iff _ _).mp (hcol.1 v₁ hv₁A)
              obtain ⟨_, rfl, h1le⟩ := h1
              have h1_v0 := h1le v₀
              simp [base, Finsupp.single_apply, hv01, hv01.symm] at h1_v0
              rcases hcase with hlt0 | hlt1
              · omega
              · by_contra hb0; have : b = 0 := by omega
                rw [this, mul_zero] at hlt1; omega
            exact Or.inr ⟨by rw [hpA, hAeq], hb0⟩
        · rintro (⟨rfl, ha0⟩ | ⟨rfl, hb0⟩)
          · rw [mem_associatedPrimes_quotient_iff]
            refine ⟨varPrime_isPrime K {v₀}, MvPolynomial.monomial (Finsupp.single v₀ (k * a - 1) + Finsupp.single v₁ (k * b)) 1, ?_⟩
            symm; rw [colon_monomial_eq_varPrime_iff]
            constructor
            · intro v hv; rw [Finset.mem_singleton.mp hv, monomial_mem_monomialIdeal_iff]
              refine ⟨k • base, rfl, fun u => ?_⟩
              rcases hall2 u with rfl | rfl <;> simp [base, Finsupp.single_apply, hv01, hv01.symm]
              have : 1 ≤ k * a := Nat.mul_pos hk ha0; omega
            · intro e he; rw [monomial_mem_monomialIdeal_iff]; rintro ⟨_, rfl, hle⟩
              have h0 := hle v₀; have he0 := he v₀ (Finset.mem_singleton_self v₀)
              simp [base, Finsupp.single_apply, hv01, hv01.symm, he0] at h0
              have : 1 ≤ k * a := Nat.mul_pos hk ha0; omega
          · rw [mem_associatedPrimes_quotient_iff]
            refine ⟨varPrime_isPrime K {v₁}, MvPolynomial.monomial (Finsupp.single v₀ (k * a) + Finsupp.single v₁ (k * b - 1)) 1, ?_⟩
            symm; rw [colon_monomial_eq_varPrime_iff]
            constructor
            · intro v hv; rw [Finset.mem_singleton.mp hv, monomial_mem_monomialIdeal_iff]
              refine ⟨k • base, rfl, fun u => ?_⟩
              rcases hall2 u with rfl | rfl <;> simp [base, Finsupp.single_apply, hv01, hv01.symm]
              have : 1 ≤ k * b := Nat.mul_pos hk hb0; omega
            · intro e he; rw [monomial_mem_monomialIdeal_iff]; rintro ⟨_, rfl, hle⟩
              have h1 := hle v₁; have he1 := he v₁ (Finset.mem_singleton_self v₁)
              simp [base, Finsupp.single_apply, hv01, hv01.symm, he1] at h1
              have : 1 ≤ k * b := Nat.mul_pos hk hb0; omega
      conv_rhs => rw [← pow_one (monomialIdeal K S)]
      rw [hLk t, hLk 1, hass_princ t ht, hass_princ 1 (le_refl 1)]
    -- Subcase 2: 0 ∉ S' (so J has height 2: contains x^p and y^q with p, q ≥ 1, and 1 ∉ \overline{J^k})
    · set p_exp := sb v₀ - a
      set q_exp := sa v₁ - b
      have hp_memJ : MvPolynomial.monomial (Finsupp.single v₀ p_exp) (1 : K) ∈ monomialIdeal K S' := by
        rw [monomial_mem_monomialIdeal_iff]
        refine ⟨sb - base, ?_, ?_⟩
        · show (sb - base) + base ∈ S; rw [tsub_add_cancel_of_le (hbase_le sb hsbS)]; exact hsbS
        · intro v; rcases hall2 v with rfl | rfl
          · simp [a, b, base, p_exp, Finsupp.tsub_apply, hv01.symm]
          · simp [a, b, base, Finsupp.tsub_apply, hv01, hsbb]
      have hq_memJ : MvPolynomial.monomial (Finsupp.single v₁ q_exp) (1 : K) ∈ monomialIdeal K S' := by
        rw [monomial_mem_monomialIdeal_iff]
        refine ⟨sa - base, ?_, ?_⟩
        · show (sa - base) + base ∈ S; rw [tsub_add_cancel_of_le (hbase_le sa hsaS)]; exact hsaS
        · intro v; rcases hall2 v with rfl | rfl
          · simp [a, b, base, Finsupp.tsub_apply, hv01.symm, hsaa]
          · simp [a, b, base, q_exp, Finsupp.tsub_apply, hv01]
      have hp_pos : 1 ≤ p_exp := by
        by_contra hlt; have hp0 : p_exp = 0 := by omega
        have hsb0 : sb - base = 0 := by
          ext v; rcases hall2 v with rfl | rfl
          · simp [a, b, base, Finsupp.tsub_apply, Finsupp.zero_apply, hv01.symm]; omega
          · simp [a, b, base, Finsupp.tsub_apply, Finsupp.zero_apply, hv01, hsbb]
        apply h0S'; show (0 : V →₀ ℕ) + base ∈ S
        rw [← hsb0, tsub_add_cancel_of_le (hbase_le sb hsbS)]; exact hsbS
      have hq_pos : 1 ≤ q_exp := by
        by_contra hlt; have hq0 : q_exp = 0 := by omega
        have hsa0 : sa - base = 0 := by
          ext v; rcases hall2 v with rfl | rfl
          · simp [a, b, base, Finsupp.tsub_apply, Finsupp.zero_apply, hv01.symm, hsaa]
          · simp [a, b, base, Finsupp.tsub_apply, Finsupp.zero_apply, hv01]; omega
        apply h0S'; show (0 : V →₀ ℕ) + base ∈ S
        rw [← hsa0, tsub_add_cancel_of_le (hbase_le sa hsaS)]; exact hsaS
      have h1_not_Kt : ∀ k : ℕ, 1 ≤ k →
          (1 : MvPolynomial V K) ∉ idealIntegralClosure ((monomialIdeal K S') ^ k) := by
        intro k hk h1mem
        have hge := wdeg_idealIntegralClosure_ge (fun _ => 1)
          (J := (monomialIdeal K S') ^ k) (M := k * 1)
          (wdeg_ideal_pow_ge _ (fun g hg d hd => by
            obtain ⟨m, hmS', hmle⟩ := (mem_monomialIdeal_iff S' g).mp hg d hd
            have hm1 : 1 ≤ ∑ v : V, 1 * m v := by
              by_contra hlt; have hz : ∑ v : V, 1 * m v = 0 := by omega
              have hm0 : m = 0 := by
                ext v
                have hle_v : 1 * m v ≤ ∑ u : V, 1 * m u :=
                  Finset.single_le_sum (f := fun u : V => 1 * m u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
                rw [Finsupp.zero_apply]; omega
              exact h0S' (hm0 ▸ hmS')
            have hle_sum : ∑ v : V, 1 * m v ≤ ∑ v : V, 1 * d v :=
              Finset.sum_le_sum fun v _ => by simpa using hmle v
            exact le_trans hm1 hle_sum) k) h1mem 0 (by simp)
        simp at hge; omega
      have hmon_pow : ∀ (v : V) (n k : ℕ),
          (MvPolynomial.monomial (Finsupp.single v n) (1 : K)) ^ k =
          MvPolynomial.monomial (Finsupp.single v (k * n)) (1 : K) := by
        intro v n k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add, Nat.succ_mul]
      have hxp_Kt : ∀ k : ℕ, MvPolynomial.monomial (Finsupp.single v₀ (k * p_exp)) (1 : K) ∈
          idealIntegralClosure ((monomialIdeal K S') ^ k) := fun k => by
        rw [← hmon_pow]
        exact le_idealIntegralClosure _ (Ideal.pow_mem_pow hp_memJ k)
      have hyq_Kt : ∀ k : ℕ, MvPolynomial.monomial (Finsupp.single v₁ (k * q_exp)) (1 : K) ∈
          idealIntegralClosure ((monomialIdeal K S') ^ k) := fun k => by
        rw [← hmon_pow]
        exact le_idealIntegralClosure _ (Ideal.pow_mem_pow hq_memJ k)
      have hck_eq : ∀ k : ℕ, c ^ k = MvPolynomial.monomial (k • base) (1 : K) := fun k => by
        induction k with
        | zero => simp [c]
        | succ k ih =>
          rw [pow_succ, ih, show c = MvPolynomial.monomial base (1 : K) from rfl,
            MvPolynomial.monomial_mul, one_mul, succ_nsmul]
      -- Characterize Ass(R / idealIntegralClosure (I^k)) completely independently of k ≥ 1!
      have hass_h2 : ∀ k : ℕ, 1 ≤ k →
          associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ idealIntegralClosure ((monomialIdeal K S) ^ k)) =
          { p | (p = varPrime K {v₀} ∧ 0 < a) ∨ (p = varPrime K {v₁} ∧ 0 < b) ∨ p = varPrime K Finset.univ } := by
        intro k hk
        set Lk := idealIntegralClosure ((monomialIdeal K S) ^ k)
        set Kk := idealIntegralClosure ((monomialIdeal K S') ^ k)
        ext P
        simp only [Set.mem_setOf_eq]
        rw [mem_associatedPrimes_quotient_iff]
        constructor
        · rintro ⟨hPprime, f, hPf⟩
          have hf_not : f ∉ Lk := by
            intro hmem
            have h1 : (1 : MvPolynomial V K) ∈ P := by rw [hPf, Submodule.mem_colon_singleton]; simpa using hmem
            exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
          have hx_pow_in : (MvPolynomial.X v₀ : MvPolynomial V K) ^ (k * (a + p_exp)) *
              (MvPolynomial.X v₁) ^ (k * b) ∈ Lk := by
            dsimp only [Lk]; rw [hmem_L]
            refine ⟨MvPolynomial.monomial (Finsupp.single v₀ (k * p_exp)) 1, hxp_Kt k, ?_⟩
            rw [hck_eq, MvPolynomial.monomial_mul, one_mul, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
            exact congrArg (fun m => MvPolynomial.monomial m (1 : K)) (by
              ext v; rcases hall2 v with rfl | rfl <;>
                simp [base, hv01, hv01.symm] <;> ring)
          have hy_pow_in : (MvPolynomial.X v₀ : MvPolynomial V K) ^ (k * a) *
              (MvPolynomial.X v₁) ^ (k * (b + q_exp)) ∈ Lk := by
            dsimp only [Lk]; rw [hmem_L]
            refine ⟨MvPolynomial.monomial (Finsupp.single v₁ (k * q_exp)) 1, hyq_Kt k, ?_⟩
            rw [hck_eq, MvPolynomial.monomial_mul, one_mul, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
            exact congrArg (fun m => MvPolynomial.monomial m (1 : K)) (by
              ext v; rcases hall2 v with rfl | rfl <;>
                simp [base, hv01, hv01.symm] <;> ring)
          have hmemP_of_Lk : ∀ z ∈ Lk, z ∈ P := fun z hz => by
            rw [hPf, Submodule.mem_colon_singleton, smul_eq_mul]; exact Ideal.mul_mem_right f Lk hz
          have hxy_or : (MvPolynomial.X v₀ : MvPolynomial V K) ∈ P ∨ MvPolynomial.X v₁ ∈ P := by
            have h1 := hmemP_of_Lk _ hx_pow_in
            rcases hPprime.mem_or_mem h1 with h | h
            · exact Or.inl (hPprime.mem_of_pow_mem _ h)
            · exact Or.inr (hPprime.mem_of_pow_mem _ h)
          by_cases hxP : (MvPolynomial.X v₀ : MvPolynomial V K) ∈ P
          · by_cases hyP : (MvPolynomial.X v₁ : MvPolynomial V K) ∈ P
            · -- Both X v₀, X v₁ ∈ P => P = varPrime K univ
              right; right
              have hle : varPrime K (Finset.univ : Finset V) ≤ P := by
                rw [varPrime, Ideal.span_le]
                rintro _ ⟨v, _, rfl⟩
                rcases hall2 v with rfl | rfl
                · exact hxP
                · exact hyP
              exact ((varPrime_univ_isMaximal K).eq_of_le hPprime.ne_top hle).symm
            · -- X v₀ ∈ P, X v₁ ∉ P => a > 0 and P = varPrime K {v₀}
              left
              have ha0 : 0 < a := by
                by_contra h0a
                have haeq : a = 0 := by omega
                have hy_in : (MvPolynomial.X v₁ : MvPolynomial V K) ^ (k * (b + q_exp)) ∈ P := by
                  have h1 := hmemP_of_Lk _ hy_pow_in
                  simpa [haeq] using h1
                exact hyP (hPprime.mem_of_pow_mem _ hy_in)
              refine ⟨?_, ha0⟩
              apply le_antisymm
              · intro g hgP
                by_contra hg_not
                -- Split g = g_x + g_0 where g_x ∈ varPrime {v₀} and g_0 has d v₀ = 0
                let g₀ := ∑ d ∈ g.support.filter (fun d => d v₀ = 0), MvPolynomial.monomial d (g.coeff d)
                have hdiff : g - g₀ ∈ varPrime K {v₀} := by
                  rw [mem_varPrime_iff]
                  intro d hd
                  have hd_in : d ∈ g.support ∧ d v₀ ≠ 0 := by
                    by_contra hbad
                    have hcoeff0 : (g - g₀).coeff d = 0 := by
                      rw [MvPolynomial.coeff_sub]; dsimp only [g₀]; rw [MvPolynomial.coeff_sum]
                      by_cases hdg : d ∈ g.support
                      · have hdv0 : d v₀ = 0 := by by_contra hne; exact hbad ⟨hdg, hne⟩
                        rw [Finset.sum_eq_single d]
                        · rw [MvPolynomial.coeff_monomial, if_pos rfl, sub_self]
                        · intro d' _ hd'; simp [MvPolynomial.coeff_monomial, hd']
                        · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hdg, hdv0⟩))
                      · rw [MvPolynomial.notMem_support_iff.mp hdg, zero_sub, neg_eq_zero]
                        apply Finset.sum_eq_zero
                        intro d' hd'
                        have hne : d' ≠ d := fun heq => hdg (heq ▸ (Finset.mem_filter.mp hd').1)
                        simp [MvPolynomial.coeff_monomial, hne]
                    exact MvPolynomial.mem_support_iff.mp hd hcoeff0
                  exact ⟨v₀, Finset.mem_singleton_self v₀, by omega⟩
                have hv0_le : varPrime K {v₀} ≤ P := by
                  rw [varPrime, Ideal.span_le]; rintro _ ⟨v, hv, rfl⟩
                  rw [Finset.mem_singleton.mp hv]; exact hxP
                have hg₀P : g₀ ∈ P := by
                  have := P.sub_mem hgP (hv0_le hdiff)
                  simpa using this
                have hg₀_ne : g₀ ≠ 0 := by
                  intro h0; rw [h0, sub_zero] at hdiff; exact hg_not hdiff
                have hg₀f : g₀ * f ∈ Lk := by
                  rw [hPf, Submodule.mem_colon_singleton, smul_eq_mul] at hg₀P; exact hg₀P
                have hf_div : ∀ d₂ ∈ f.support, k * a ≤ d₂ v₀ := by
                  by_contra hbad; push_neg at hbad
                  obtain ⟨d₁, hd₁, hd₁_min⟩ := g₀.support.exists_min_image (fun d => d v₁)
                    (MvPolynomial.support_nonempty.mpr hg₀_ne)
                  have hd₁_v0 : d₁ v₀ = 0 := by
                    have hnz := MvPolynomial.mem_support_iff.mp hd₁
                    by_contra hne0
                    apply hnz
                    dsimp only [g₀]; rw [MvPolynomial.coeff_sum]
                    apply Finset.sum_eq_zero
                    intro d' hd'
                    have hne : d' ≠ d₁ := fun heq => hne0 (heq ▸ (Finset.mem_filter.mp hd').2)
                    simp [MvPolynomial.coeff_monomial, hne]
                  have hg₀_v0 : ∀ d ∈ g₀.support, d v₀ = 0 := by
                    intro d hd; by_contra hne0
                    apply MvPolynomial.mem_support_iff.mp hd
                    dsimp only [g₀]; rw [MvPolynomial.coeff_sum]
                    apply Finset.sum_eq_zero
                    intro d' hd'
                    have hne : d' ≠ d := fun heq => hne0 (heq ▸ (Finset.mem_filter.mp hd').2)
                    simp [MvPolynomial.coeff_monomial, hne]
                  have hf_ne : f ≠ 0 := by
                    obtain ⟨d₂, hd₂, _⟩ := hbad; exact MvPolynomial.support_nonempty.mp ⟨d₂, hd₂⟩
                  obtain ⟨d₂, hd₂, hd₂_min⟩ := f.support.exists_min_image
                    (fun d => toLex (fun i : Fin 2 => if i = 0 then d v₀ else d v₁))
                    (MvPolynomial.support_nonempty.mpr hf_ne)
                  obtain ⟨d_bad, hd_bad, hd_bad_lt⟩ := hbad
                  have hd₂_lt : d₂ v₀ < k * a := by
                    have hle := hd₂_min d_bad hd_bad
                    rcases hle.eq_or_lt with heq | hlt
                    · have := congrFun (ofLex.injective heq) 0; simp at this; omega
                    · obtain ⟨i, hi_eq, hi_lt⟩ := hlt
                      fin_cases i
                      · simp at hi_lt; omega
                      · have := hi_eq 0 (by decide); simp at this; omega
                  have hprod_supp : d₁ + d₂ ∈ (g₀ * f).support := by
                    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
                    rw [Finset.sum_eq_single (d₁, d₂)]
                    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd₁) (MvPolynomial.mem_support_iff.mp hd₂)
                    · intro ⟨x₁, x₂⟩ hx hne
                      have hsum : x₁ + x₂ = d₁ + d₂ := by simpa using hx
                      by_cases hx1 : x₁ ∈ g₀.support
                      · by_cases hx2 : x₂ ∈ f.support
                        · exfalso
                          have hx1_v0 : x₁ v₀ = 0 := hg₀_v0 x₁ hx1
                          have hx1_v1 : d₁ v₁ ≤ x₁ v₁ := hd₁_min x₁ hx1
                          have hx2_v0 : x₂ v₀ = d₂ v₀ := by
                            have := congrArg (fun m : V →₀ ℕ => m v₀) hsum
                            simp [hx1_v0, hd₁_v0] at this; exact this
                          have hx2_lex := hd₂_min x₂ hx2
                          have hx2_v1 : d₂ v₁ ≤ x₂ v₁ := by
                            rcases hx2_lex.eq_or_lt with heq | hlt
                            · have := congrFun (ofLex.injective heq) 1; simp at this; omega
                            · obtain ⟨i, hi_eq, hi_lt⟩ := hlt
                              fin_cases i
                              · simp [hx2_v0] at hi_lt
                              · simp at hi_lt; omega
                          have hsum_v1 : x₁ v₁ + x₂ v₁ = d₁ v₁ + d₂ v₁ := by
                            have := congrArg (fun m : V →₀ ℕ => m v₁) hsum
                            simpa [Finsupp.add_apply] using this
                          have hx1_eq : x₁ = d₁ := by
                            ext v; rcases hall2 v with rfl | rfl <;> omega
                          subst hx1_eq
                          exact hne (Prod.ext rfl (add_left_cancel hsum))
                        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
                      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
                    · intro h; exact False.elim (h (by simp))
                  obtain ⟨u, hu⟩ := hdiv_pow k (g₀ * f) hg₀f
                  rw [hu, hck_eq] at hprod_supp
                  obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ u hprod_supp)
                  have hm₁eq : m₁ = k • base := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
                  subst hm₁eq
                  have := congrArg (fun m : V →₀ ℕ => m v₀) hm_eq
                  simp [base, Finsupp.single_apply, hv01.symm, hd₁_v0] at this
                  omega
                -- Now x^{ka} ∣ f, so y^{k(b+q_exp)} * f ∈ Lk, hence y ∈ P, contradiction!
                have hf_eq : ∃ f' : MvPolynomial V K, f = (MvPolynomial.X v₀) ^ (k * a) * f' := by
                  refine ⟨∑ d ∈ f.support, MvPolynomial.monomial (d - Finsupp.single v₀ (k * a)) (f.coeff d), ?_⟩
                  rw [MvPolynomial.X_pow_eq_monomial, Finset.mul_sum]
                  conv_lhs => rw [f.as_sum]
                  apply Finset.sum_congr rfl
                  intro d hd
                  rw [MvPolynomial.monomial_mul, one_mul]
                  have hle : Finsupp.single v₀ (k * a) ≤ d := fun v => by
                    rcases hall2 v with rfl | rfl
                    · simp [Finsupp.single_apply]; exact hf_div d hd
                    · simp [Finsupp.single_apply, hv01]
                  exact congrArg (fun m => MvPolynomial.monomial m (f.coeff d))
                    (by ext v; have := hle v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega)
                obtain ⟨f', hf'⟩ := hf_eq
                have hy_in_P : (MvPolynomial.X v₁ : MvPolynomial V K) ^ (k * (b + q_exp)) ∈ P := by
                  rw [hPf, Submodule.mem_colon_singleton, smul_eq_mul, hf']
                  have heq_mul : (MvPolynomial.X v₁ : MvPolynomial V K) ^ (k * (b + q_exp)) *
                      ((MvPolynomial.X v₀) ^ (k * a) * f') =
                      ((MvPolynomial.X v₀) ^ (k * a) * (MvPolynomial.X v₁) ^ (k * (b + q_exp))) * f' := by ring
                  rw [heq_mul]
                  exact Ideal.mul_mem_right f' Lk hy_pow_in
                exact hyP (hPprime.mem_of_pow_mem _ hy_in_P)
              · rw [varPrime, Ideal.span_le]; rintro _ ⟨v, hv, rfl⟩
                rw [Finset.mem_singleton.mp hv]; exact hxP
          · -- X v₀ ∉ P, so X v₁ ∈ P => b > 0 and P = varPrime K {v₁}
            have hyP : (MvPolynomial.X v₁ : MvPolynomial V K) ∈ P := hxy_or.resolve_left hxP
            right; left
            have hb0 : 0 < b := by
              by_contra h0b
              have hbeq : b = 0 := by omega
              have hx_in : (MvPolynomial.X v₀ : MvPolynomial V K) ^ (k * (a + p_exp)) ∈ P := by
                have h1 := hmemP_of_Lk _ hx_pow_in
                simpa [hbeq] using h1
              exact hxP (hPprime.mem_of_pow_mem _ hx_in)
            refine ⟨?_, hb0⟩
            apply le_antisymm
            · intro g hgP
              by_contra hg_not
              let g₀ := ∑ d ∈ g.support.filter (fun d => d v₁ = 0), MvPolynomial.monomial d (g.coeff d)
              have hdiff : g - g₀ ∈ varPrime K {v₁} := by
                rw [mem_varPrime_iff]
                intro d hd
                have hd_in : d ∈ g.support ∧ d v₁ ≠ 0 := by
                  by_contra hbad
                  have hcoeff0 : (g - g₀).coeff d = 0 := by
                    rw [MvPolynomial.coeff_sub]; dsimp only [g₀]; rw [MvPolynomial.coeff_sum]
                    by_cases hdg : d ∈ g.support
                    · have hdv1 : d v₁ = 0 := by by_contra hne; exact hbad ⟨hdg, hne⟩
                      rw [Finset.sum_eq_single d]
                      · rw [MvPolynomial.coeff_monomial, if_pos rfl, sub_self]
                      · intro d' _ hd'; simp [MvPolynomial.coeff_monomial, hd']
                      · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hdg, hdv1⟩))
                    · rw [MvPolynomial.notMem_support_iff.mp hdg, zero_sub, neg_eq_zero]
                      apply Finset.sum_eq_zero
                      intro d' hd'
                      have hne : d' ≠ d := fun heq => hdg (heq ▸ (Finset.mem_filter.mp hd').1)
                      simp [MvPolynomial.coeff_monomial, hne]
                  exact MvPolynomial.mem_support_iff.mp hd hcoeff0
                exact ⟨v₁, Finset.mem_singleton_self v₁, by omega⟩
              have hv1_le : varPrime K {v₁} ≤ P := by
                rw [varPrime, Ideal.span_le]; rintro _ ⟨v, hv, rfl⟩
                rw [Finset.mem_singleton.mp hv]; exact hyP
              have hg₀P : g₀ ∈ P := by
                have := P.sub_mem hgP (hv1_le hdiff)
                simpa using this
              have hg₀_ne : g₀ ≠ 0 := by
                intro h0; rw [h0, sub_zero] at hdiff; exact hg_not hdiff
              have hg₀f : g₀ * f ∈ Lk := by
                rw [hPf, Submodule.mem_colon_singleton, smul_eq_mul] at hg₀P; exact hg₀P
              have hf_div : ∀ d₂ ∈ f.support, k * b ≤ d₂ v₁ := by
                by_contra hbad; push_neg at hbad
                obtain ⟨d₁, hd₁, hd₁_min⟩ := g₀.support.exists_min_image (fun d => d v₀)
                  (MvPolynomial.support_nonempty.mpr hg₀_ne)
                have hg₀_v1 : ∀ d ∈ g₀.support, d v₁ = 0 := by
                  intro d hd; by_contra hne0
                  apply MvPolynomial.mem_support_iff.mp hd
                  dsimp only [g₀]; rw [MvPolynomial.coeff_sum]
                  apply Finset.sum_eq_zero
                  intro d' hd'
                  have hne : d' ≠ d := fun heq => hne0 (heq ▸ (Finset.mem_filter.mp hd').2)
                  simp [MvPolynomial.coeff_monomial, hne]
                have hd₁_v1 : d₁ v₁ = 0 := hg₀_v1 d₁ hd₁
                have hf_ne : f ≠ 0 := by
                  obtain ⟨d₂, hd₂, _⟩ := hbad; exact MvPolynomial.support_nonempty.mp ⟨d₂, hd₂⟩
                obtain ⟨d₂, hd₂, hd₂_min⟩ := f.support.exists_min_image
                  (fun d => toLex (fun i : Fin 2 => if i = 0 then d v₁ else d v₀))
                  (MvPolynomial.support_nonempty.mpr hf_ne)
                obtain ⟨d_bad, hd_bad, hd_bad_lt⟩ := hbad
                have hd₂_lt : d₂ v₁ < k * b := by
                  have hle := hd₂_min d_bad hd_bad
                  rcases hle.eq_or_lt with heq | hlt
                  · have := congrFun (ofLex.injective heq) 0; simp at this; omega
                  · obtain ⟨i, hi_eq, hi_lt⟩ := hlt
                    fin_cases i
                    · simp at hi_lt; omega
                    · have := hi_eq 0 (by decide); simp at this; omega
                have hprod_supp : d₁ + d₂ ∈ (g₀ * f).support := by
                  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
                  rw [Finset.sum_eq_single (d₁, d₂)]
                  · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd₁) (MvPolynomial.mem_support_iff.mp hd₂)
                  · intro ⟨x₁, x₂⟩ hx hne
                    have hsum : x₁ + x₂ = d₁ + d₂ := by simpa using hx
                    by_cases hx1 : x₁ ∈ g₀.support
                    · by_cases hx2 : x₂ ∈ f.support
                      · exfalso
                        have hx1_v1 : x₁ v₁ = 0 := hg₀_v1 x₁ hx1
                        have hx1_v0 : d₁ v₀ ≤ x₁ v₀ := hd₁_min x₁ hx1
                        have hx2_v1 : x₂ v₁ = d₂ v₁ := by
                          have := congrArg (fun m : V →₀ ℕ => m v₁) hsum
                          simp [hx1_v1, hd₁_v1] at this; exact this
                        have hx2_lex := hd₂_min x₂ hx2
                        have hx2_v0 : d₂ v₀ ≤ x₂ v₀ := by
                          rcases hx2_lex.eq_or_lt with heq | hlt
                          · have := congrFun (ofLex.injective heq) 1; simp at this; omega
                          · obtain ⟨i, hi_eq, hi_lt⟩ := hlt
                            fin_cases i
                            · simp [hx2_v1] at hi_lt
                            · simp at hi_lt; omega
                        have hsum_v0 : x₁ v₀ + x₂ v₀ = d₁ v₀ + d₂ v₀ := by
                          have := congrArg (fun m : V →₀ ℕ => m v₀) hsum
                          simpa [Finsupp.add_apply] using this
                        have hx1_eq : x₁ = d₁ := by
                          ext v; rcases hall2 v with rfl | rfl <;> omega
                        subst hx1_eq
                        exact hne (Prod.ext rfl (add_left_cancel hsum))
                      · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
                    · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
                  · intro h; exact False.elim (h (by simp))
                obtain ⟨u, hu⟩ := hdiv_pow k (g₀ * f) hg₀f
                rw [hu, hck_eq] at hprod_supp
                obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ u hprod_supp)
                have hm₁eq : m₁ = k • base := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
                subst hm₁eq
                have := congrArg (fun m : V →₀ ℕ => m v₁) hm_eq
                simp [base, Finsupp.single_apply, hv01, hd₁_v1] at this
                omega
              have hf_eq : ∃ f' : MvPolynomial V K, f = (MvPolynomial.X v₁) ^ (k * b) * f' := by
                refine ⟨∑ d ∈ f.support, MvPolynomial.monomial (d - Finsupp.single v₁ (k * b)) (f.coeff d), ?_⟩
                rw [MvPolynomial.X_pow_eq_monomial, Finset.mul_sum]
                conv_lhs => rw [f.as_sum]
                apply Finset.sum_congr rfl
                intro d hd
                rw [MvPolynomial.monomial_mul, one_mul]
                have hle : Finsupp.single v₁ (k * b) ≤ d := fun v => by
                  rcases hall2 v with rfl | rfl
                  · simp [Finsupp.single_apply, hv01.symm]
                  · simp [Finsupp.single_apply]; exact hf_div d hd
                exact congrArg (fun m => MvPolynomial.monomial m (f.coeff d))
                  (by ext v; have := hle v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega)
              obtain ⟨f', hf'⟩ := hf_eq
              have hx_in_P : (MvPolynomial.X v₀ : MvPolynomial V K) ^ (k * (a + p_exp)) ∈ P := by
                rw [hPf, Submodule.mem_colon_singleton, smul_eq_mul, hf']
                have heq_mul : (MvPolynomial.X v₀ : MvPolynomial V K) ^ (k * (a + p_exp)) *
                    ((MvPolynomial.X v₁) ^ (k * b) * f') =
                    ((MvPolynomial.X v₀) ^ (k * (a + p_exp)) * (MvPolynomial.X v₁) ^ (k * b)) * f' := by ring
                rw [heq_mul]
                exact Ideal.mul_mem_right f' Lk hx_pow_in
              exact hxP (hPprime.mem_of_pow_mem _ hx_in_P)
            · rw [varPrime, Ideal.span_le]; rintro _ ⟨v, hv, rfl⟩
              rw [Finset.mem_singleton.mp hv]; exact hyP
        · -- Backward direction: exhibit witnesses for each of the 3 possible primes
          rintro (⟨rfl, ha0⟩ | ⟨rfl, hb0⟩ | rfl)
          · -- varPrime K {v₀} when a > 0
            refine ⟨varPrime_isPrime K {v₀},
              MvPolynomial.monomial (Finsupp.single v₀ (k * a - 1) + Finsupp.single v₁ (k * (b + q_exp))) 1, ?_⟩
            ext r
            rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_varPrime_iff]
            constructor
            · intro hr
              have hmul : r * MvPolynomial.monomial (Finsupp.single v₀ (k * a - 1) + Finsupp.single v₁ (k * (b + q_exp))) (1 : K) =
                  c ^ k * (MvPolynomial.monomial (Finsupp.single v₁ (k * q_exp)) 1 *
                    ∑ d ∈ r.support, MvPolynomial.monomial (d - Finsupp.single v₀ 1) (r.coeff d)) := by
                rw [hck_eq, ← mul_assoc, MvPolynomial.monomial_mul, one_mul, Finset.mul_sum]
                conv_lhs => rw [r.as_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro d hd
                obtain ⟨v, hv, hge⟩ := hr d hd
                rw [Finset.mem_singleton.mp hv] at hge
                rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, one_mul]
                exact congrArg (fun m => MvPolynomial.monomial m (r.coeff d)) (by
                  ext u; rcases hall2 u with rfl | rfl <;>
                    simp [base, Finsupp.tsub_apply, hv01, hv01.symm]
                  · have : 1 ≤ k * a := Nat.mul_pos hk ha0; omega
                  · ring)
              rw [hmul]; dsimp only [Lk]; rw [hmem_L]
              exact ⟨_, Ideal.mul_mem_right _ Kk (hyq_Kt k), rfl⟩
            · intro hrL d hd
              by_contra hno
              push_neg at hno
              have hd_v0 : d v₀ = 0 := by have := hno v₀ (Finset.mem_singleton_self v₀); omega
              set m_wit := Finsupp.single v₀ (k * a - 1) + Finsupp.single v₁ (k * (b + q_exp))
              have hsupp : d + m_wit ∈ (r * MvPolynomial.monomial m_wit (1 : K)).support := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial', if_pos le_add_self,
                  add_tsub_cancel_right, mul_one]
                exact MvPolynomial.mem_support_iff.mp hd
              obtain ⟨u, hu⟩ := hdiv_pow k _ hrL
              rw [hu, hck_eq] at hsupp
              obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ u hsupp)
              have hm₁eq : m₁ = k • base := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
              subst hm₁eq
              have h0 := congrArg (fun m : V →₀ ℕ => m v₀) hm_eq
              simp [base, m_wit, Finsupp.single_apply, hv01.symm, hd_v0] at h0
              have : 1 ≤ k * a := Nat.mul_pos hk ha0; omega
          · -- varPrime K {v₁} when b > 0
            refine ⟨varPrime_isPrime K {v₁},
              MvPolynomial.monomial (Finsupp.single v₀ (k * (a + p_exp)) + Finsupp.single v₁ (k * b - 1)) 1, ?_⟩
            ext r
            rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_varPrime_iff]
            constructor
            · intro hr
              have hmul : r * MvPolynomial.monomial (Finsupp.single v₀ (k * (a + p_exp)) + Finsupp.single v₁ (k * b - 1)) (1 : K) =
                  c ^ k * (MvPolynomial.monomial (Finsupp.single v₀ (k * p_exp)) 1 *
                    ∑ d ∈ r.support, MvPolynomial.monomial (d - Finsupp.single v₁ 1) (r.coeff d)) := by
                rw [hck_eq, ← mul_assoc, MvPolynomial.monomial_mul, one_mul, Finset.mul_sum]
                conv_lhs => rw [r.as_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro d hd
                obtain ⟨v, hv, hge⟩ := hr d hd
                rw [Finset.mem_singleton.mp hv] at hge
                rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, one_mul]
                exact congrArg (fun m => MvPolynomial.monomial m (r.coeff d)) (by
                  ext u; rcases hall2 u with rfl | rfl <;>
                    simp [base, Finsupp.tsub_apply, hv01, hv01.symm]
                  · ring
                  · have : 1 ≤ k * b := Nat.mul_pos hk hb0; omega)
              rw [hmul]; dsimp only [Lk]; rw [hmem_L]
              exact ⟨_, Ideal.mul_mem_right _ Kk (hxp_Kt k), rfl⟩
            · intro hrL d hd
              by_contra hno
              push_neg at hno
              have hd_v1 : d v₁ = 0 := by have := hno v₁ (Finset.mem_singleton_self v₁); omega
              set m_wit := Finsupp.single v₀ (k * (a + p_exp)) + Finsupp.single v₁ (k * b - 1)
              have hsupp : d + m_wit ∈ (r * MvPolynomial.monomial m_wit (1 : K)).support := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial', if_pos le_add_self,
                  add_tsub_cancel_right, mul_one]
                exact MvPolynomial.mem_support_iff.mp hd
              obtain ⟨u, hu⟩ := hdiv_pow k _ hrL
              rw [hu, hck_eq] at hsupp
              obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ u hsupp)
              have hm₁eq : m₁ = k • base := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
              subst hm₁eq
              have h1 := congrArg (fun m : V →₀ ℕ => m v₁) hm_eq
              simp [base, m_wit, Finsupp.single_apply, hv01, hd_v1] at h1
              have : 1 ≤ k * b := Nat.mul_pos hk hb0; omega
          · -- varPrime K univ: pick maximal-degree monomial outside Kk
            let box : Finset (ℕ × ℕ) := (Finset.range (k * p_exp)) ×ˢ (Finset.range (k * q_exp))
            let mkExp : ℕ × ℕ → (V →₀ ℕ) := fun ij => Finsupp.single v₀ ij.1 + Finsupp.single v₁ ij.2
            let outside := box.filter (fun ij => MvPolynomial.monomial (mkExp ij) (1 : K) ∉ Kk)
            have hout_ne : outside.Nonempty := by
              refine ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
                Finset.mem_range.mpr (Nat.mul_pos hk hp_pos),
                Finset.mem_range.mpr (Nat.mul_pos hk hq_pos)⟩, ?_⟩⟩
              have h0m : MvPolynomial.monomial (mkExp (0, 0)) (1 : K) = 1 := by simp [mkExp]
              rw [h0m]; exact h1_not_Kt k hk
            obtain ⟨⟨i₀, j₀⟩, h0out, hmax⟩ := outside.exists_max_image (fun ij => ij.1 + ij.2) hout_ne
            have h0not : MvPolynomial.monomial (mkExp (i₀, j₀)) (1 : K) ∉ Kk := (Finset.mem_filter.mp h0out).2
            have h0box := Finset.mem_product.mp (Finset.mem_filter.mp h0out).1
            have hi₀_lt : i₀ < k * p_exp := Finset.mem_range.mp h0box.1
            have hj₀_lt : j₀ < k * q_exp := Finset.mem_range.mp h0box.2
            have hstep0 : MvPolynomial.X v₀ * MvPolynomial.monomial (mkExp (i₀, j₀)) (1 : K) ∈ Kk := by
              have hmul : (MvPolynomial.X v₀ : MvPolynomial V K) * MvPolynomial.monomial (mkExp (i₀, j₀)) 1 =
                  MvPolynomial.monomial (mkExp (i₀ + 1, j₀)) 1 := by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
                exact congrArg (fun m => MvPolynomial.monomial m (1 : K)) (by
                  ext v; rcases hall2 v with rfl | rfl <;>
                    simp [mkExp, hv01, hv01.symm]; omega)
              rw [hmul]
              by_cases hlt : i₀ + 1 < k * p_exp
              · by_contra hnot
                have hmem_out : (i₀ + 1, j₀) ∈ outside :=
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, h0box.2⟩, hnot⟩
                have := hmax (i₀ + 1, j₀) hmem_out; dsimp at this; omega
              · have heq_i : i₀ + 1 = k * p_exp := by omega
                have hfac : MvPolynomial.monomial (mkExp (i₀ + 1, j₀)) (1 : K) =
                    MvPolynomial.monomial (Finsupp.single v₀ (k * p_exp)) 1 *
                    MvPolynomial.monomial (Finsupp.single v₁ j₀) 1 := by
                  dsimp only [mkExp]; rw [MvPolynomial.monomial_mul, one_mul, heq_i]
                rw [hfac]; exact Ideal.mul_mem_right _ Kk (hxp_Kt k)
            have hstep1 : MvPolynomial.X v₁ * MvPolynomial.monomial (mkExp (i₀, j₀)) (1 : K) ∈ Kk := by
              have hmul : (MvPolynomial.X v₁ : MvPolynomial V K) * MvPolynomial.monomial (mkExp (i₀, j₀)) 1 =
                  MvPolynomial.monomial (mkExp (i₀, j₀ + 1)) 1 := by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
                exact congrArg (fun m => MvPolynomial.monomial m (1 : K)) (by
                  ext v; rcases hall2 v with rfl | rfl <;>
                    simp [mkExp, hv01, hv01.symm]; omega)
              rw [hmul]
              by_cases hlt : j₀ + 1 < k * q_exp
              · by_contra hnot
                have hmem_out : (i₀, j₀ + 1) ∈ outside :=
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0box.1, Finset.mem_range.mpr hlt⟩, hnot⟩
                have := hmax (i₀, j₀ + 1) hmem_out; dsimp at this; omega
              · have heq_j : j₀ + 1 = k * q_exp := by omega
                have hfac : MvPolynomial.monomial (mkExp (i₀, j₀ + 1)) (1 : K) =
                    MvPolynomial.monomial (Finsupp.single v₁ (k * q_exp)) 1 *
                    MvPolynomial.monomial (Finsupp.single v₀ i₀) 1 := by
                  dsimp only [mkExp]; rw [MvPolynomial.monomial_mul, one_mul, heq_j, add_comm]
                rw [hfac]; exact Ideal.mul_mem_right _ Kk (hyq_Kt k)
            refine ⟨varPrime_isPrime K Finset.univ, c ^ k * MvPolynomial.monomial (mkExp (i₀, j₀)) 1, ?_⟩
            have hcol_le : varPrime K (Finset.univ : Finset V) ≤
                Lk.colon {c ^ k * MvPolynomial.monomial (mkExp (i₀, j₀)) 1} := by
              rw [varPrime, Ideal.span_le]
              rintro _ ⟨v, _, rfl⟩
              change MvPolynomial.X v ∈ Lk.colon {c ^ k * MvPolynomial.monomial (mkExp (i₀, j₀)) 1}
              rw [Submodule.mem_colon_singleton, smul_eq_mul]; dsimp only [Lk]; rw [hmem_L]
              rcases hall2 v with rfl | rfl
              · exact ⟨MvPolynomial.X v₀ * MvPolynomial.monomial (mkExp (i₀, j₀)) 1, hstep0, by ring⟩
              · exact ⟨MvPolynomial.X v₁ * MvPolynomial.monomial (mkExp (i₀, j₀)) 1, hstep1, by ring⟩
            have hcol_ne_top : Lk.colon {c ^ k * MvPolynomial.monomial (mkExp (i₀, j₀)) 1} ≠ ⊤ := by
              intro htop
              have h1 : (1 : MvPolynomial V K) ∈ Lk.colon {c ^ k * MvPolynomial.monomial (mkExp (i₀, j₀)) 1} := by
                rw [htop]; trivial
              rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
              dsimp only [Lk] at h1; rw [hmem_L] at h1
              obtain ⟨u, hu, heq_u⟩ := h1
              have hu_eq : MvPolynomial.monomial (mkExp (i₀, j₀)) 1 = u :=
                mul_left_cancel₀ (pow_ne_zero k hc_ne) heq_u
              exact h0not (hu_eq ▸ hu)
            exact (varPrime_univ_isMaximal K).eq_of_le hcol_ne_top hcol_le
      conv_rhs => rw [← pow_one (monomialIdeal K S)]
      rw [hass_h2 t ht, hass_h2 1 (le_refl 1)]

/-- Example 4.21 (`perfectgraph`): Cover ideal of a perfect graph has ascending chain of associated primes. -/
def claim_16 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsPerfectGraph G →
    ∀ t : ℕ, 1 ≤ t →
      associatedPrimes (MvPolynomial V K)
        (MvPolynomial V K ⧸ (coverIdeal K (Clutter.ofGraph G)) ^ t) ⊆
      associatedPrimes (MvPolynomial V K)
        (MvPolynomial V K ⧸ (coverIdeal K (Clutter.ofGraph G)) ^ (t + 1))

/-- Incidence matrix of a clutter `C` over `ℤ`: rows indexed by vertices, columns by edges. -/
def Clutter.incidenceMatrix {V : Type*} [DecidableEq V] (C : Clutter V) :
    Matrix V { e : Finset V // e ∈ C.edges } ℤ :=
  fun v e => if v ∈ e.1 then 1 else 0

/-- Totally unimodular matrix: every `i × i` subdeterminant is `0`, `1`, or `-1` for all `i >= 1`. -/
def IsTotallyUnimodular {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → ∀ (r : Fin i → m) (c : Fin i → n),
    (A.submatrix r c).det = 0 ∨ (A.submatrix r c).det = 1 ∨ (A.submatrix r c).det = -1

/-- Corollary 4.38 (`dec26-02`): If the incidence matrix `A` of a clutter `C` is totally unimodular, then `I(C)` and `I(C^v)` are normally torsion-free. -/
def claim_17 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (C : Clutter V) (hE : C.edges.Nonempty),
    IsTotallyUnimodular C.incidenceMatrix →
    IsNormallyTorsionFree (edgeIdeal K C) ∧
    IsNormallyTorsionFree (edgeIdeal K (C.blocker hE))

/-- Proposition 4.44: If `C` is the clutter of bases of a matroid and has the packing property, then `C` has MFMC. -/
def claim_18 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Matroid V) (C : Clutter V),
    M.E = Set.univ →
    (∀ e : Finset V, e ∈ C.edges ↔ M.IsBase (e : Set V)) →
    C.HasPacking → C.HasMFMC

/-- Definition 4.46: A clutter is binary if every edge and every minimal vertex cover intersect in an odd number of vertices. -/
def Clutter.IsBinary {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : Prop :=
  ∀ e ∈ C.edges, ∀ S : Finset V, C.IsMinVertexCover S → Odd (e ∩ S).card

/-- The clutter `Q_6` on `Fin 6` with edges `{0,1,4}, {0,2,3}, {1,2,5}, {3,4,5}` (Example 4.28). -/
def clutterQ6 : Clutter (Fin 6) where
  edges := {{0, 1, 4}, {0, 2, 3}, {1, 2, 5}, {3, 4, 5}}
  nonempty_mem := by decide
  antichain := by decide

/-- Minor containment: `C'` is isomorphic to a minor `C.minor D K hK` of `C`. -/
def Clutter.HasMinor {V W : Type*} [DecidableEq V] [DecidableEq W]
    (C : Clutter V) (C' : Clutter W) : Prop :=
  ∃ (D K : Finset V) (hK : ∀ e ∈ C.edges, ¬ (e ⊆ K))
    (e : { v : V // v ∉ D ∧ v ∉ K } ≃ W),
    (C.minor D K hK).edges.image (fun f => f.map e.toEmbedding) = C'.edges

/-- Theorem 4.47 (`binary-seymour`): A binary clutter has MFMC iff `Q_6` is not a minor. -/
def claim_19 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Clutter V),
    C.IsBinary → (C.HasMFMC ↔ ¬ C.HasMinor clutterQ6)

/-- Corollary 4.48: A binary clutter with the packing property has MFMC. -/
def claim_20 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Clutter V),
    C.IsBinary → C.HasPacking → C.HasMFMC

/-- Meyniel graph: every odd cycle of length at least 5 has at least two chords. -/
def IsMeynielGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (k : ℕ) (hk : 5 ≤ k), Odd k →
    ∀ (c : Fin k → V), Function.Injective c →
      (∀ i : Fin k, G.Adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
      ∃ i₁ j₁ i₂ j₂ : Fin k,
        i₁ < j₁ ∧ i₂ < j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) ∧
        (j₁.val - i₁.val ≠ 1 ∧ ¬ (i₁.val = 0 ∧ j₁.val = k - 1)) ∧
        (j₂.val - i₂.val ≠ 1 ∧ ¬ (i₂.val = 0 ∧ j₂.val = k - 1)) ∧
        G.Adj (c i₁) (c j₁) ∧ G.Adj (c i₂) (c j₂)

/-- Theorem 4.50: Maximal clique clutter of a Meyniel graph with the packing property has MFMC. -/
def claim_21 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMeynielGraph G →
    (Clutter.maximalCliques G).HasPacking →
    (Clutter.maximalCliques G).HasMFMC

/-- Perfect matching of a clutter: pairwise disjoint edges partitioning the vertex set `V`. -/
def Clutter.HasPerfectMatching {V : Type*} [Fintype V] [DecidableEq V] (C : Clutter V) : Prop :=
  ∃ M : Finset (Finset V), M ⊆ C.edges ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    ∀ v : V, ∃ e ∈ M, v ∈ e

/-- Theorem 4.52: Uniform clutter with perfect matching, packing property, `alpha_0 = 2`, and linearly independent incidence columns has MFMC. -/
def claim_22 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Clutter V),
    (∃ d : ℕ, ∀ e ∈ C.edges, e.card = d) →
    C.HasPerfectMatching →
    C.HasPacking →
    C.alpha0 = 2 →
    LinearIndependent ℝ (fun e : { e : Finset V // e ∈ C.edges } =>
      fun v : V => if v ∈ e.1 then (1 : ℝ) else 0) →
    C.HasMFMC


/-!
Stage 4: Theorem 4.13 (claim_23), Corollary 4.14 (claim_24),
Corollary 4.15 (claim_25), and Theorem 4.24 (claim_26).
-/

lemma varPrime_injective {V : Type*} [DecidableEq V] (K : Type*) [Field K]
    {A B : Finset V} (h : varPrime K A = varPrime K B) : A = B := by
  ext v
  constructor <;> intro hv
  · have hmem : (MvPolynomial.X v : MvPolynomial V K) ∈ varPrime K B := by
      rw [← h]; exact Ideal.subset_span ⟨v, hv, rfl⟩
    rw [mem_varPrime_iff] at hmem
    have hsupp : Finsupp.single v (1 : ℕ) ∈ (MvPolynomial.X v : MvPolynomial V K).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X']
      simp
    obtain ⟨u, huB, hge⟩ := hmem _ hsupp
    have huv : u = v := by
      by_contra hne'
      simp [Finsupp.single_apply, Ne.symm hne'] at hge
    exact huv ▸ huB
  · have hmem : (MvPolynomial.X v : MvPolynomial V K) ∈ varPrime K A := by
      rw [h]; exact Ideal.subset_span ⟨v, hv, rfl⟩
    rw [mem_varPrime_iff] at hmem
    have hsupp : Finsupp.single v (1 : ℕ) ∈ (MvPolynomial.X v : MvPolynomial V K).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X']
      simp
    obtain ⟨u, huA, hge⟩ := hmem _ hsupp
    have huv : u = v := by
      by_contra hne'
      simp [Finsupp.single_apply, Ne.symm hne'] at hge
    exact huv ▸ huA

lemma maxHomogIdeal_not_mem_minimalPrimes_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] {I : Ideal (MvPolynomial V K)} {W : Finset V} {v : V}
    (hIW : I ≤ varPrime K W) (hv : v ∉ W) :
    maxHomogIdeal K ∉ I.minimalPrimes := by
  intro hm
  have hWle : varPrime K W ≤ maxHomogIdeal K := by
    rw [varPrime, maxHomogIdeal, varPrime, Ideal.span_le]
    rintro _ ⟨u, _, rfl⟩
    exact Ideal.subset_span ⟨u, Finset.mem_univ u, rfl⟩
  have hle : maxHomogIdeal K ≤ varPrime K W :=
    hm.2 ⟨varPrime_isPrime K W, hIW⟩ hWle
  have hXv : (MvPolynomial.X v : MvPolynomial V K) ∈ varPrime K W :=
    hle (Ideal.subset_span ⟨v, Finset.mem_univ v, rfl⟩)
  rw [mem_varPrime_iff] at hXv
  have hsupp : Finsupp.single v (1 : ℕ) ∈ (MvPolynomial.X v : MvPolynomial V K).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X']
    simp
  obtain ⟨u, huW, hge⟩ := hXv _ hsupp
  have huv : u = v := by
    by_contra hne'
    simp [Finsupp.single_apply, Ne.symm hne'] at hge
  exact hv (huv ▸ huW)

/-- Index of stability `N` of an ideal `I` (Section 4): minimal `N ≥ 1` such that
`Ass(R/I^t) = Ass(R/I^N)` for all `t ≥ N`. -/
def IsStabilityIndex {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) (N : ℕ) : Prop :=
  1 ≤ N ∧
  (∀ t : ℕ, N ≤ t →
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t) =
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ N)) ∧
  (∀ M : ℕ, 1 ≤ M →
    (∀ t : ℕ, M ≤ t →
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t) =
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ M)) →
    N ≤ M)

lemma exists_stabilityIndex_of_ascending_monomial {V : Type*} [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] (S : Set (V →₀ ℕ))
    (hasc : ∀ t : ℕ, 1 ≤ t →
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (monomialIdeal K S) ^ t) ⊆
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (monomialIdeal K S) ^ (t + 1))) :
    ∃ N : ℕ, IsStabilityIndex (monomialIdeal K S) N := by
  classical
  set R := MvPolynomial V K
  set I := monomialIdeal K S
  have hmono : ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ ≤ t₂ →
      associatedPrimes R (R ⧸ I ^ t₁) ⊆ associatedPrimes R (R ⧸ I ^ t₂) := by
    intro t₁ t₂ ht₁ hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction k with
    | zero => simp
    | succ k ih =>
      exact (ih (by omega)).trans (hasc (t₁ + k) (by omega))
  let Aset : ℕ → Finset (Finset V) :=
    fun t => Finset.univ.filter (fun A => varPrime K A ∈ associatedPrimes R (R ⧸ I ^ t))
  have hAset_mono : ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ ≤ t₂ → Aset t₁ ⊆ Aset t₂ := by
    intro t₁ t₂ ht₁ hle A hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨Finset.mem_univ A, hmono t₁ t₂ ht₁ hle hA.2⟩
  have hAset_eq_iff : ∀ t₁ t₂ : ℕ, Aset t₁ = Aset t₂ →
      associatedPrimes R (R ⧸ I ^ t₁) = associatedPrimes R (R ⧸ I ^ t₂) := by
    intro t₁ t₂ hAeq
    ext p
    constructor <;> intro hp
    · have hpow : I ^ t₁ = monomialIdeal K
          { b : V →₀ ℕ | ∃ l : List (V →₀ ℕ), l.length = t₁ ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } :=
        monomialIdeal_pow S t₁
      have hp' : p ∈ associatedPrimes R (R ⧸ monomialIdeal K
          { b : V →₀ ℕ | ∃ l : List (V →₀ ℕ), l.length = t₁ ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b }) := by
        rw [← hpow]; exact hp
      obtain ⟨⟨A, rfl⟩, _⟩ := associatedPrime_monomialIdeal_spec _ hp'
      have hA1 : A ∈ Aset t₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hp⟩
      rw [hAeq] at hA1
      exact (Finset.mem_filter.mp hA1).2
    · have hpow : I ^ t₂ = monomialIdeal K
          { b : V →₀ ℕ | ∃ l : List (V →₀ ℕ), l.length = t₂ ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b } :=
        monomialIdeal_pow S t₂
      have hp' : p ∈ associatedPrimes R (R ⧸ monomialIdeal K
          { b : V →₀ ℕ | ∃ l : List (V →₀ ℕ), l.length = t₂ ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = b }) := by
        rw [← hpow]; exact hp
      obtain ⟨⟨A, rfl⟩, _⟩ := associatedPrime_monomialIdeal_spec _ hp'
      have hA2 : A ∈ Aset t₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hp⟩
      rw [← hAeq] at hA2
      exact (Finset.mem_filter.mp hA2).2
  have hbound : ∃ c : ℕ, ∀ t : ℕ, 1 ≤ t → (Aset t).card ≤ c :=
    ⟨Fintype.card (Finset V), fun t _ => Finset.card_le_univ (Aset t)⟩
  set c := Nat.find hbound with hc_def
  have hc_spec : ∀ t : ℕ, 1 ≤ t → (Aset t).card ≤ c := Nat.find_spec hbound
  have hstab_ex : ∃ M : ℕ, 1 ≤ M ∧ ∀ t : ℕ, M ≤ t →
      associatedPrimes R (R ⧸ I ^ t) = associatedPrimes R (R ⧸ I ^ M) := by
    cases hc : c with
    | zero =>
      refine ⟨1, le_refl 1, fun t ht => hAset_eq_iff t 1 ?_⟩
      have h1 : Aset t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hc ▸ hc_spec t ht))
      have h2 : Aset 1 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hc ▸ hc_spec 1 (le_refl 1)))
      rw [h1, h2]
    | succ c' =>
      have hlt : c' < Nat.find hbound := by rw [← hc_def, hc]; omega
      have hnot : ¬ ∀ t : ℕ, 1 ≤ t → (Aset t).card ≤ c' := Nat.find_min hbound hlt
      push Not at hnot
      obtain ⟨M, hM1, hMgt⟩ := hnot
      have hMcard : (Aset M).card = c := by
        have hle := hc_spec M hM1
        omega
      refine ⟨M, hM1, fun t ht => hAset_eq_iff t M ?_⟩
      have hsub : Aset M ⊆ Aset t := hAset_mono M t hM1 ht
      have hle : (Aset t).card ≤ (Aset M).card := by
        rw [hMcard]; exact hc_spec t (le_trans hM1 ht)
      exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  refine ⟨Nat.find hstab_ex, (Nat.find_spec hstab_ex).1, (Nat.find_spec hstab_ex).2, ?_⟩
  intro M hM1 hMstab
  exact Nat.find_min' hstab_ex ⟨hM1, hMstab⟩

lemma ascending_of_unique_leaf_gen {V : Type*} [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] (S : Set (V →₀ ℕ)) {x y : V} (hxy : x ≠ y)
    (heS : Finsupp.single x 1 + Finsupp.single y 1 ∈ S)
    (huniq : ∀ a ∈ S, 1 ≤ a x → a = Finsupp.single x 1 + Finsupp.single y 1) :
    ∀ t : ℕ,
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (monomialIdeal K S) ^ t) ⊆
      associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (monomialIdeal K S) ^ (t + 1)) := by
  intro t p hp
  set R := MvPolynomial V K
  set I := monomialIdeal K S
  set e : R := MvPolynomial.X x * MvPolynomial.X y
  have hed : e = MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1) (1 : K) := by
    dsimp only [e]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  have he_mem : e ∈ I := by
    rw [hed]
    exact Ideal.subset_span ⟨_, heS, rfl⟩
  have hcolon_e : ∀ f : R, f * e ∈ I ^ (t + 1) ↔ f ∈ I ^ t := by
    intro f
    constructor
    · intro hfe
      rw [monomialIdeal_pow, mem_monomialIdeal_iff] at hfe ⊢
      intro d hd
      have hsupp : d + (Finsupp.single x 1 + Finsupp.single y 1) ∈ (f * e).support := by
        rw [hed, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial',
          if_pos le_add_self, add_tsub_cancel_right, mul_one]
        exact MvPolynomial.mem_support_iff.mp hd
      obtain ⟨_, ⟨l, hlen, hlS, rfl⟩, hle⟩ := hfe _ hsupp
      by_cases hx_in : ∃ a ∈ l, 1 ≤ a x
      · obtain ⟨a, hal, hax⟩ := hx_in
        have ha_eq : a = Finsupp.single x 1 + Finsupp.single y 1 := huniq a (hlS a hal) hax
        let l' := l.erase a
        refine ⟨l'.sum, ⟨l', ?_, fun z hz => hlS z (List.mem_of_mem_erase hz), rfl⟩, ?_⟩
        · rw [List.length_erase_of_mem hal, hlen]; omega
        · have hperm := (List.perm_cons_erase hal).sum_eq
          rw [List.sum_cons] at hperm
          intro w
          have hw := hle w
          rw [hperm, ha_eq] at hw
          simp only [Finsupp.add_apply] at hw
          dsimp only [l']
          rw [ha_eq]
          omega
      · push Not at hx_in
        have hle_y : l.sum ≤ d + Finsupp.single y 1 := by
          intro w
          have hw := hle w
          by_cases hwx : w = x
          · rw [hwx]
            have h0 : l.sum x = 0 :=
              list_sum_apply_eq_zero l x (fun a ha => Nat.lt_one_iff.mp (hx_in a ha))
            omega
          · simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hwx] at hw ⊢
            exact hw
        by_cases hy_in : ∃ a ∈ l, 1 ≤ a y
        · obtain ⟨a, hal, hay⟩ := hy_in
          let l' := l.erase a
          refine ⟨l'.sum, ⟨l', ?_, fun z hz => hlS z (List.mem_of_mem_erase hz), rfl⟩, ?_⟩
          · rw [List.length_erase_of_mem hal, hlen]; omega
          · have hperm := (List.perm_cons_erase hal).sum_eq
            rw [List.sum_cons] at hperm
            intro w
            have hw := hle_y w
            rw [hperm, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply] at hw
            dsimp only [l']
            by_cases hwy : y = w
            · subst hwy; simp at hw; omega
            · simp [hwy] at hw; omega
        · push Not at hy_in
          cases l with
          | nil => simp at hlen
          | cons a l' =>
            refine ⟨l'.sum, ⟨l', by simp at hlen; omega, fun z hz => hlS z (List.mem_cons_of_mem a hz), rfl⟩, ?_⟩
            intro w
            have hw := hle_y w
            rw [List.sum_cons, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply] at hw
            by_cases hwy : y = w
            · subst hwy
              have h0 : (a :: l').sum y = 0 :=
                list_sum_apply_eq_zero (a :: l') y (fun z hz => Nat.lt_one_iff.mp (hy_in z hz))
              rw [List.sum_cons, Finsupp.add_apply] at h0
              omega
            · simp [hwy] at hw; omega
    · intro hf
      rw [pow_succ]
      exact Ideal.mul_mem_mul hf he_mem
  rw [mem_associatedPrimes_quotient_iff] at hp ⊢
  obtain ⟨hp_prime, c, hc⟩ := hp
  refine ⟨hp_prime, c * e, ?_⟩
  rw [hc]
  ext r
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  rw [← mul_assoc, hcolon_e]

/-- An odd cycle of length `2*k + 1` (`k ≥ 1`) in `G`, represented by its vertex set `C`
and edge set `E`. -/
def IsOddCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (C : Finset V) (E : Finset (Sym2 V)) : Prop :=
  1 ≤ k ∧ ∃ f : Fin (2 * k + 1) ↪ V,
    (∀ i : Fin (2 * k + 1),
      G.Adj (f i) (f ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)) ∧
    C = Finset.univ.image f ∧
    E = Finset.univ.image (fun i : Fin (2 * k + 1) =>
      s(f i, f ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩))

lemma oddCycle_exists_same_color {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {f : Fin (2 * k + 1) ↪ V}
    (hadj : ∀ i : Fin (2 * k + 1),
      G.Adj (f i) (f ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩))
    (col : V → Bool) :
    ∃ i : Fin (2 * k + 1),
      col (f i) = col (f ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
  by_contra h
  push Not at h
  have halt : ∀ m : ℕ, (hm : m < 2 * k + 1) →
      col (f ⟨m, hm⟩) = if m % 2 = 0 then col (f ⟨0, by omega⟩) else !(col (f ⟨0, by omega⟩)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm0 : m < 2 * k + 1 := by omega
      have hstep := h ⟨m, hm0⟩
      have hmod : (m + 1) % (2 * k + 1) = m + 1 := Nat.mod_eq_of_lt hm
      have hne : col (f ⟨m, hm0⟩) ≠ col (f ⟨m + 1, hm⟩) := by
        simpa [hmod] using hstep
      have hprev := ih hm0
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        rw [if_pos hm2] at hprev
        rw [if_neg hm1]
        cases hb : col (f ⟨0, by omega⟩) <;> cases h1 : col (f ⟨m + 1, hm⟩) <;> simp_all
      · have hm0' : m % 2 ≠ 0 := by omega
        have hm1 : (m + 1) % 2 = 0 := by omega
        rw [if_neg hm0'] at hprev
        rw [if_pos hm1]
        cases hb : col (f ⟨0, by omega⟩) <;> cases h1 : col (f ⟨m + 1, hm⟩) <;> simp_all
  have hlast := halt (2 * k) (by omega)
  have hwrap := h ⟨2 * k, by omega⟩
  have hmod : (2 * k + 1) % (2 * k + 1) = 0 := Nat.mod_self _
  have hne : col (f ⟨2 * k, by omega⟩) ≠ col (f ⟨0, by omega⟩) := by
    simpa [hmod] using hwrap
  have heven : (2 * k) % 2 = 0 := by omega
  rw [if_pos heven] at hlast
  exact hne hlast

/-- `G` has a unique odd cycle (both vertex set and edge set are uniquely determined). -/
def HasUniqueOddCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ k₀ C₀ E₀, IsOddCycle G k₀ C₀ E₀ ∧
    ∀ k C E, IsOddCycle G k C E → C = C₀ ∧ E = E₀

/-- Closed neighborhood `C ∪ N(C)` of a vertex subset `C` in `G`. -/
def closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  C ∪ Finset.univ.filter (fun w => ∃ u ∈ C, G.Adj u w)

/-- Inductive reachability of pair `t, P1` in the outward-building process of Proposition 4.12
starting from any nonempty collection of pairwise vertex-disjoint odd cycles of `G`. -/
inductive GraphBuildReach {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → Prop where
  | base (cs : List (ℕ × Finset V))
      (hne : cs ≠ [])
      (hcyc : ∀ a ∈ cs, ∃ E, IsOddCycle G a.1 a.2 E)
      (hdisj : cs.Pairwise (fun a b => Disjoint a.2 b.2)) :
      GraphBuildReach G (1 + (cs.map Prod.fst).sum)
        ((cs.map (fun a => closedNbhd G a.2)).foldr (· ∪ ·) ∅)
  | step {t : ℕ} {P1 : Finset V} (h : GraphBuildReach G t P1) {x : V} (hx : x ∈ P1) :
      GraphBuildReach G (t + 1) (P1 ∪ Finset.univ.filter (fun w => G.Adj x w))

/-- `Ass(R/I^t)^*` (Section 4, before Theorem 4.13): embedded associated primes of `I(G)^t`
produced by Proposition 4.12 starting from any odd cycle or collection of odd cycles. -/
noncomputable def graphAssStar {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    Set (Ideal (MvPolynomial V K)) :=
  { p | p ∉ (graphEdgeIdeal K G).minimalPrimes ∧
    ∃ P1 P2 : Finset V,
      GraphBuildReach G t P1 ∧
      P2 ⊆ Finset.univ \ P1 ∧
      Clutter.IsMinVertexCover (inducedSubgraphClutter G (Finset.univ \ P1)) P2 ∧
      p = varPrime K (P1 ∪ P2) }

/-- Theorem 4.13 (`graphs`): For a connected non-bipartite graph `G` with `n` vertices, `s` leaves,
and index of stability `N` for `I = I(G)`:
(a) `Ass(R/I^N) = Min(R/I) ∪ Ass(R/I^N)^*`;
(b) if the smallest odd cycle of `G` has length `2*k + 1`, then `N ≤ n - k - s`;
(c) if `G` has a unique odd cycle, then `Ass(R/I^t) = Min(R/I) ∪ Ass(R/I^t)^*` for all `t ≥ 1`
    and `Ass(R/I^t)` form an ascending chain;
(d) if `p ∈ Ass(R/I^N)` and `N0` is the smallest positive integer with `p ∈ Ass(R/I^N0)^*`,
    then `p ∈ Ass(R/I^t)` for all `t ≥ N0`. -/
def claim_23 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ),
    G.Connected →
    ¬ IsBipartite G →
    IsStabilityIndex (graphEdgeIdeal K G) N →
    let s := (Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun w : V => G.Adj v w)).card = 1)).card
    (associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ N) =
      (graphEdgeIdeal K G).minimalPrimes ∪ graphAssStar K G N) ∧
    (∀ k : ℕ, (∃ C E, IsOddCycle G k C E) →
      (∀ k' C' E', IsOddCycle G k' C' E' → k ≤ k') →
      N ≤ Fintype.card V - k - s) ∧
    (HasUniqueOddCycle G →
      (∀ t : ℕ, 1 ≤ t →
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) =
        (graphEdgeIdeal K G).minimalPrimes ∪ graphAssStar K G t) ∧
      (∀ t : ℕ, 1 ≤ t →
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t) ⊆
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ (t + 1)))) ∧
    (∀ (p : Ideal (MvPolynomial V K)) (N0 : ℕ),
      p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ N) →
      1 ≤ N0 →
      p ∈ graphAssStar K G N0 →
      (∀ m : ℕ, 1 ≤ m → p ∈ graphAssStar K G m → N0 ≤ m) →
      ∀ t : ℕ, N0 ≤ t →
        p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (graphEdgeIdeal K G) ^ t))

/-- Adjacency predicate for the 9-vertex counterexample graph to Theorem 4.13(c):
triangle 0-7-8, 4-cycle 0-4-3-5-0, and leaves 1-4, 2-5, 6-3. -/
def g9Adj (u v : Fin 9) : Bool :=
  (u == 0 && v == 7) || (u == 7 && v == 0) ||
  (u == 7 && v == 8) || (u == 8 && v == 7) ||
  (u == 8 && v == 0) || (u == 0 && v == 8) ||
  (u == 0 && v == 4) || (u == 4 && v == 0) ||
  (u == 0 && v == 5) || (u == 5 && v == 0) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 3 && v == 5) || (u == 5 && v == 3) ||
  (u == 1 && v == 4) || (u == 4 && v == 1) ||
  (u == 2 && v == 5) || (u == 5 && v == 2) ||
  (u == 6 && v == 3) || (u == 3 && v == 6)

def g9Graph : SimpleGraph (Fin 9) where
  Adj u v := g9Adj u v = true
  symm := ⟨fun u v => by revert u v; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

instance : DecidableRel g9Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (g9Adj u v = true))

def g9Color (v : Fin 9) : Bool :=
  v == 4 || v == 5 || v == 6 || v == 7 || v == 8

lemma g9Graph_unique_oddCycle : HasUniqueOddCycle g9Graph := by
  let f0 : Fin (2 * 1 + 1) ↪ Fin 9 :=
    ⟨fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8,
      fun a b => by revert a b; decide⟩
  have hC0 : IsOddCycle g9Graph 1 ({0, 7, 8} : Finset (Fin 9))
      ({s(0, 7), s(7, 8), s(8, 0)} : Finset (Sym2 (Fin 9))) := by
    refine ⟨le_refl 1, f0, ?_, ?_, ?_⟩
    · dsimp only [f0]; decide
    · dsimp only [f0]; decide
    · dsimp only [f0]; decide
  refine ⟨1, {0, 7, 8}, {s(0, 7), s(7, 8), s(8, 0)}, hC0, ?_⟩
  intro k C E ⟨hk, f, hadj, hCeq, hEeq⟩
  have hmono_edge : ∀ u v : Fin 9, g9Graph.Adj u v → g9Color u = g9Color v →
      (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7) := by decide
  have hnb7 : ∀ u : Fin 9, g9Graph.Adj 7 u → u = 0 ∨ u = 8 := by decide
  have hnb8 : ∀ u : Fin 9, g9Graph.Adj 8 u → u = 0 ∨ u = 7 := by decide
  obtain ⟨i₀, hi₀⟩ := oddCycle_exists_same_color hadj g9Color
  let n := 2 * k + 1
  have hn3 : 3 ≤ n := by omega
  have hi0_lt : i₀.val < n := i₀.isLt
  let i₁ : Fin n := ⟨(i₀.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let i₂ : Fin n := ⟨(i₁.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let ip : Fin n := ⟨(i₀.val + 2 * k) % n, Nat.mod_lt _ (by omega)⟩
  have hi₂_val : i₂.val = (i₀.val + 2) % n := by
    show ((i₀.val + 1) % n + 1) % n = (i₀.val + 2) % n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hip_next : (⟨(ip.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ := by
    apply Fin.ext
    show ((i₀.val + 2 * k) % n + 1) % n = i₀.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i₀.val + 2 * k + 1 = i₀.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
  have hi₂_ne_i₀ : i₂ ≠ i₀ := by
    intro heq
    have hv : (i₀.val + 2) % n = i₀.val := by rw [← hi₂_val]; exact congrArg Fin.val heq
    by_cases hlt : i₀.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hsub : (i₀.val + 2) % n = i₀.val + 2 - n := by
        have hlt' : i₀.val + 2 - n < n := by omega
        have : i₀.val + 2 = (i₀.val + 2 - n) + n := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
      rw [hsub] at hv; omega
  have hip_ne_i₁ : ip ≠ i₁ := by
    intro heq
    have hv : (i₀.val + 2 * k) % n = (i₀.val + 1) % n := congrArg Fin.val heq
    by_cases h0 : i₀.val = 0
    · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 2 * k < n),
        Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
      omega
    · have hL : (i₀.val + 2 * k) % n = i₀.val - 1 := by
        have : i₀.val + 2 * k = (i₀.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hL] at hv
      by_cases hlt : i₀.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hR : (i₀.val + 1) % n = 0 := by
          have : i₀.val + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [hR] at hv; omega
  have hadj01 : g9Graph.Adj (f i₀) (f i₁) := hadj i₀
  have hadj12 : g9Graph.Adj (f i₁) (f i₂) := hadj i₁
  have hadjp0 : g9Graph.Adj (f ip) (f i₀) := by
    have h := hadj ip
    rwa [hip_next] at h
  have hfi₂_eq_ip : f i₂ = 0 ∧ f ip = 0 := by
    rcases hmono_edge (f i₀) (f i₁) hadj01 hi₀ with ⟨h7, h8⟩ | ⟨h8, h7⟩
    · have h2 : f i₂ = 0 := by
        rw [h8] at hadj12
        rcases hnb8 (f i₂) hadj12 with h0 | h7'
        · exact h0
        · exact False.elim (hi₂_ne_i₀ (f.injective (h7'.trans h7.symm)))
      have hp : f ip = 0 := by
        rw [h7] at hadjp0
        rcases hnb7 (f ip) hadjp0.symm with h0 | h8'
        · exact h0
        · exact False.elim (hip_ne_i₁ (f.injective (h8'.trans h8.symm)))
      exact ⟨h2, hp⟩
    · have h2 : f i₂ = 0 := by
        rw [h7] at hadj12
        rcases hnb7 (f i₂) hadj12 with h0 | h8'
        · exact h0
        · exact False.elim (hi₂_ne_i₀ (f.injective (h8'.trans h8.symm)))
      have hp : f ip = 0 := by
        rw [h8] at hadjp0
        rcases hnb8 (f ip) hadjp0.symm with h0 | h7'
        · exact h0
        · exact False.elim (hip_ne_i₁ (f.injective (h7'.trans h7.symm)))
      exact ⟨h2, hp⟩
  have hip_eq_i₂ : ip = i₂ := f.injective (hfi₂_eq_ip.2.trans hfi₂_eq_ip.1.symm)
  have hk1 : k = 1 := by
    have hv : (i₀.val + 2 * k) % n = (i₀.val + 2) % n := by
      rw [← hi₂_val]; exact congrArg Fin.val hip_eq_i₂
    by_cases h0 : i₀.val = 0
    · rw [h0] at hv
      rw [zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 2 * k < n),
        Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
      omega
    · have hL : (i₀.val + 2 * k) % n = i₀.val - 1 := by
        have : i₀.val + 2 * k = (i₀.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hL] at hv
      by_cases hlt : i₀.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hR : (i₀.val + 2) % n = i₀.val + 2 - n := by
          have hlt' : i₀.val + 2 - n < n := by omega
          have : i₀.val + 2 = (i₀.val + 2 - n) + n := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
        rw [hR] at hv; omega
  subst hk1
  have hfi0_mem : f i₀ ∈ ({0, 7, 8} : Finset (Fin 9)) := by
    rcases hmono_edge (f i₀) (f i₁) hadj01 hi₀ with ⟨h7, _⟩ | ⟨h8, _⟩
    · rw [h7]; decide
    · rw [h8]; decide
  have hfi1_mem : f i₁ ∈ ({0, 7, 8} : Finset (Fin 9)) := by
    rcases hmono_edge (f i₀) (f i₁) hadj01 hi₀ with ⟨_, h8⟩ | ⟨_, h7⟩
    · rw [h8]; decide
    · rw [h7]; decide
  have hfi2_mem : f i₂ ∈ ({0, 7, 8} : Finset (Fin 9)) := by
    rw [hfi₂_eq_ip.1]; decide
  have hmem078 : ∀ i : Fin 3, f i ∈ ({0, 7, 8} : Finset (Fin 9)) := by
    intro i
    have hi_cases : i = i₀ ∨ i = i₁ ∨ i = i₂ := by
      have h1 := i.isLt; have h2 := i₀.isLt; have h3 := i₁.isLt; have h4 := i₂.isLt
      have hval1 : i₁.val = (i₀.val + 1) % 3 := rfl
      have hval2 : i₂.val = (i₀.val + 2) % 3 := hi₂_val
      have : i.val = i₀.val ∨ i.val = i₁.val ∨ i.val = i₂.val := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hi_cases with rfl | rfl | rfl
    · exact hfi0_mem
    · exact hfi1_mem
    · exact hfi2_mem
  have hCsub : C ⊆ ({0, 7, 8} : Finset (Fin 9)) := by
    rw [hCeq]
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hmem078 i
  have hCcard : C.card = 3 := by
    rw [hCeq, Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hC_final : C = ({0, 7, 8} : Finset (Fin 9)) :=
    Finset.eq_of_subset_of_card_le hCsub (by rw [hCcard]; decide)
  refine ⟨hC_final, ?_⟩
  rw [hEeq]
  have hEsub : Finset.univ.image (fun i : Fin 3 =>
      s(f i, f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)) ⊆
      ({s(0, 7), s(7, 8), s(8, 0)} : Finset (Sym2 (Fin 9))) := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have ha := hmem078 i
    have hb := hmem078 ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hne : f i ≠ f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ :=
      fun h => by
        have := congrArg Fin.val (f.injective h)
        change i.val = (i.val + 1) % 3 at this; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;>
      rw [h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | simp [Sym2.eq_swap]
  have hEinj : Function.Injective (fun i : Fin 3 =>
      s(f i, f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)) := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact f.injective h1
    · have ha := congrArg Fin.val (f.injective h1)
      have hb := congrArg Fin.val (f.injective h2)
      change i.val = (j.val + 1) % 3 at ha
      change (i.val + 1) % 3 = j.val at hb
      omega
  have hEcard : (Finset.univ.image (fun i : Fin 3 =>
      s(f i, f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩))).card = 3 := by
    rw [Finset.card_image_of_injective _ hEinj, Finset.card_fin]
  exact Finset.eq_of_subset_of_card_le hEsub (by rw [hEcard]; decide)

lemma g9_max_not_mem_graphAssStar4 :
    maxHomogIdeal ℚ ∉ graphAssStar ℚ g9Graph 4 := by
  rintro ⟨_, P1, P2, hreach, hP2sub, hP2min, hpeq⟩
  have hx6_1 : ∀ u : Fin 9, u ∈ ({0, 4, 5, 7, 8} : Finset (Fin 9)) → ¬ g9Graph.Adj u 6 := by decide
  have hx2_2 : ∀ u : Fin 9, u ∈ ({0, 1, 3, 4, 5, 7, 8} : Finset (Fin 9)) → u ≠ 5 → ¬ g9Graph.Adj u 2 := by decide
  have hx1_3 : ∀ u : Fin 9, u ∈ ({0, 2, 3, 4, 5, 7, 8} : Finset (Fin 9)) → u ≠ 4 → ¬ g9Graph.Adj u 1 := by decide
  have hinv : ∀ t P1, GraphBuildReach g9Graph t P1 →
      2 ≤ t ∧
      (t = 2 → P1 = {0, 4, 5, 7, 8}) ∧
      (t = 3 → P1 ⊆ {0, 4, 5, 7, 8} ∨ P1 ⊆ {0, 1, 3, 4, 5, 7, 8} ∨ P1 ⊆ {0, 2, 3, 4, 5, 7, 8}) ∧
      (t = 4 → (1 : Fin 9) ∉ P1 ∨ (2 : Fin 9) ∉ P1 ∨ (6 : Fin 9) ∉ P1) := by
    intro t P1 hr
    induction hr with
    | base cs hne hcyc hdisj =>
      obtain ⟨k₀, C₀, E₀, hC0, huniq⟩ := g9Graph_unique_oddCycle
      have hC0_eq : C₀ = {0, 7, 8} := by
        have htri : IsOddCycle g9Graph 1 ({0, 7, 8} : Finset (Fin 9))
            ({s(0, 7), s(7, 8), s(8, 0)} : Finset (Sym2 (Fin 9))) :=
          ⟨le_refl 1, ⟨fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8,
            fun a b => by revert a b; decide⟩,
            by decide, by decide, by decide⟩
        exact (huniq 1 _ _ htri).1.symm
      have hcs_all : ∀ a ∈ cs, a.1 = 1 ∧ a.2 = ({0, 7, 8} : Finset (Fin 9)) := by
        intro a ha
        obtain ⟨E, hE⟩ := hcyc a ha
        have hCeq : a.2 = {0, 7, 8} := (huniq a.1 a.2 E hE).1.trans hC0_eq
        obtain ⟨_, f, _, hfC, _⟩ := hE
        have hcard : 2 * a.1 + 1 = 3 := by
          have := congrArg Finset.card (hfC.symm.trans hCeq)
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin] at this
          exact this
        exact ⟨by omega, hCeq⟩
      cases cs with
      | nil => exact absurd rfl hne
      | cons a tl =>
        cases tl with
        | nil =>
          rcases a with ⟨ak, aC⟩
          obtain ⟨ha1, ha2⟩ := hcs_all (ak, aC) (List.mem_cons_self ..)
          dsimp only at ha1 ha2
          subst ha1; subst ha2
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.foldr_cons, List.foldr_nil, Finset.union_empty]
          exact ⟨by omega, fun _ => by decide, fun h => by omega, fun h => by omega⟩
        | cons b rest =>
          have hda := (List.pairwise_cons.mp hdisj).1 b (List.mem_cons_self ..)
          rw [(hcs_all a (List.mem_cons_self ..)).2,
            (hcs_all b (List.mem_cons_of_mem a (List.mem_cons_self ..))).2] at hda
          have h0in : (0 : Fin 9) ∈ ({0, 7, 8} : Finset (Fin 9)) := by decide
          exact absurd h0in (Finset.disjoint_left.mp hda h0in)
    | @step t P1 hr x hx ih =>
      obtain ⟨ht2, ht2_eq, ht3_eq, _⟩ := ih
      refine ⟨by omega, fun h => by omega, ?_, ?_⟩
      · intro ht3
        have ht_eq : t = 2 := by omega
        have hP1 : P1 = {0, 4, 5, 7, 8} := ht2_eq ht_eq
        subst hP1
        have hx' : x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8 := by revert x hx; decide
        rcases hx' with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr (by decide))
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
      · intro ht4
        have ht_eq : t = 3 := by omega
        rcases ht3_eq ht_eq with hsub | hsub | hsub
        · right; right
          have hx' := hsub hx
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact (by decide : (6 : Fin 9) ∉ ({0, 4, 5, 7, 8} : Finset (Fin 9))) (hsub h1)
          · exact hx6_1 x hx' (Finset.mem_filter.mp h2).2
        · have hx' := hsub hx
          by_cases hx5 : x = 5
          · subst hx5; right; right
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (6 : Fin 9) ∉ ({0, 1, 3, 4, 5, 7, 8} : Finset (Fin 9))) (hsub h1)
            · exact (by decide : ¬ g9Graph.Adj 5 6) (Finset.mem_filter.mp h2).2
          · right; left
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (2 : Fin 9) ∉ ({0, 1, 3, 4, 5, 7, 8} : Finset (Fin 9))) (hsub h1)
            · exact hx2_2 x hx' hx5 (Finset.mem_filter.mp h2).2
        · have hx' := hsub hx
          by_cases hx4 : x = 4
          · subst hx4; right; right
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (6 : Fin 9) ∉ ({0, 2, 3, 4, 5, 7, 8} : Finset (Fin 9))) (hsub h1)
            · exact (by decide : ¬ g9Graph.Adj 4 6) (Finset.mem_filter.mp h2).2
          · left
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (1 : Fin 9) ∉ ({0, 2, 3, 4, 5, 7, 8} : Finset (Fin 9))) (hsub h1)
            · exact hx1_3 x hx' hx4 (Finset.mem_filter.mp h2).2
  have hmiss : ∃ u : Fin 9, u ∉ P1 := by
    rcases (hinv 4 P1 hreach).2.2.2 rfl with h1 | h2 | h6
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨6, h6⟩
  have huniv : P1 ∪ P2 = Finset.univ := (varPrime_injective ℚ hpeq).symm
  obtain ⟨u, huP1⟩ := hmiss
  have huP2 : u ∈ P2 := by
    have : u ∈ P1 ∪ P2 := huniv ▸ Finset.mem_univ u
    exact (Finset.mem_union.mp this).resolve_left huP1
  have hP2eq : P2 = Finset.univ \ P1 := by
    ext w
    constructor
    · exact fun hw => hP2sub hw
    · intro hw
      have hw1 : w ∉ P1 := (Finset.mem_sdiff.mp hw).2
      have : w ∈ P1 ∪ P2 := huniv ▸ Finset.mem_univ w
      exact (Finset.mem_union.mp this).resolve_left hw1
  have herase_vc : (inducedSubgraphClutter g9Graph (Finset.univ \ P1)).IsVertexCover (P2.erase u) := by
    intro e he
    have hfilt := Finset.mem_filter.mp he
    obtain ⟨a, b, hab, rfl⟩ := (Clutter.mem_ofGraph_edges_iff g9Graph e).mp hfilt.1
    have haU : a ∈ P2 := hP2eq ▸ hfilt.2 (by simp)
    have hbU : b ∈ P2 := hP2eq ▸ hfilt.2 (by simp)
    by_cases hau : a = u
    · refine ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hbU⟩, by simp⟩⟩
      rw [hau] at hab; exact (g9Graph.ne_of_adj hab).symm
    · exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hau, haU⟩, by simp⟩⟩
  have heq_er := hP2min.2 (P2.erase u) herase_vc (Finset.erase_subset u P2)
  rw [← heq_er] at huP2
  exact Finset.notMem_erase u P2 huP2

theorem refute_claim_23 : ¬ claim_23 := by
  intro h23
  set R := MvPolynomial (Fin 9) ℚ
  set I := graphEdgeIdeal ℚ g9Graph
  set S : Set (Fin 9 →₀ ℕ) := finsetExp '' ((Clutter.ofGraph g9Graph).edges : Set (Finset (Fin 9)))
  have hIS : I = monomialIdeal ℚ S := edgeIdeal_eq_monomialIdeal ℚ (Clutter.ofGraph g9Graph)
  have hconn : g9Graph.Connected := by
    refine ⟨fun u v => ?_⟩
    have h0 : ∀ w : Fin 9, g9Graph.Reachable 0 w := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 4)).trans
          (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 4 1))
      · exact (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 5)).trans
          (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 5 2))
      · exact (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 4)).trans
          (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 4 3))
      · exact SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 4)
      · exact SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 5)
      · exact ((SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 4)).trans
          (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 4 3))).trans
          (SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 3 6))
      · exact SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 7)
      · exact SimpleGraph.Adj.reachable (by decide : g9Graph.Adj 0 8)
    exact (h0 u).symm.trans (h0 v)
  have hnotbip : ¬ IsBipartite g9Graph := by
    rintro ⟨c, hc⟩
    have h07 : c 0 ≠ c 7 := hc 0 7 (by decide)
    have h78 : c 7 ≠ c 8 := hc 7 8 (by decide)
    have h80 : c 8 ≠ c 0 := hc 8 0 (by decide)
    cases h0 : c 0 <;> cases h7 : c 7 <;> cases h8 : c 8 <;> simp_all
  have hleaf : ∃! y : Fin 9, g9Graph.Adj 1 y := by
    refine ⟨4, by decide, ?_⟩
    intro y hy; fin_cases y <;> simp_all [g9Graph, g9Adj]
  have hasc : ∀ t : ℕ, 1 ≤ t →
      associatedPrimes R (R ⧸ (monomialIdeal ℚ S) ^ t) ⊆
      associatedPrimes R (R ⧸ (monomialIdeal ℚ S) ^ (t + 1)) := by
    intro t _
    rw [← hIS]
    exact prove_claim_6 (Fin 9) ℚ g9Graph 1 hleaf t
  obtain ⟨N, hN⟩ := exists_stabilityIndex_of_ascending_monomial S hasc
  rw [← hIS] at hN
  have hpartc := (h23 (Fin 9) ℚ g9Graph N hconn hnotbip hN).2.2.1 g9Graph_unique_oddCycle
  have heq4 := hpartc.1 4 (by omega)
  -- Show maxHomogIdeal ℚ ∈ Ass(R / I^4) via witness d9 = (2, 0, 0, 1, 1, 1, 0, 1, 1)
  let d9 : Fin 9 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0, 0, 1, 1, 1, 0, 1, 1]
  have hd9_val : ∀ v : Fin 9, d9 v = (![2, 0, 0, 1, 1, 1, 0, 1, 1] : Fin 9 → ℕ) v := fun _ => rfl
  have hm_in4 : maxHomogIdeal ℚ ∈ associatedPrimes R (R ⧸ I ^ 4) := by
    rw [mem_associatedPrimes_quotient_iff]
    refine ⟨varPrime_isPrime ℚ Finset.univ, MvPolynomial.monomial d9 (1 : ℚ), ?_⟩
    rw [eq_comm, hIS, monomialIdeal_pow S 4, maxHomogIdeal, colon_monomial_eq_varPrime_iff]
    constructor
    · intro v _
      rw [← monomialIdeal_pow S 4, monomial_mem_monomialIdeal_pow_iff]
      have hmem4 : ∀ (u₁ w₁ u₂ w₂ u₃ w₃ u₄ w₄ : Fin 9),
          g9Graph.Adj u₁ w₁ → g9Graph.Adj u₂ w₂ → g9Graph.Adj u₃ w₃ → g9Graph.Adj u₄ w₄ →
          (∀ z : Fin 9, finsetExp ({u₁, w₁} : Finset (Fin 9)) z +
            finsetExp ({u₂, w₂} : Finset (Fin 9)) z +
            finsetExp ({u₃, w₃} : Finset (Fin 9)) z +
            finsetExp ({u₄, w₄} : Finset (Fin 9)) z ≤
            d9 z + (Finsupp.single v (1 : ℕ)) z) →
          ∃ l : List (Fin 9 →₀ ℕ), l.length = 4 ∧ (∀ x ∈ l, x ∈ S) ∧ l.sum ≤ d9 + Finsupp.single v 1 := by
        intro u₁ w₁ u₂ w₂ u₃ w₃ u₄ w₄ h1 h2 h3 h4 hle
        refine ⟨[finsetExp {u₁, w₁}, finsetExp {u₂, w₂}, finsetExp {u₃, w₃}, finsetExp {u₄, w₄}],
          rfl, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨{u₁, w₁}, (Clutter.mem_ofGraph_edges_iff g9Graph _).mpr ⟨u₁, w₁, h1, rfl⟩, rfl⟩
          · exact ⟨{u₂, w₂}, (Clutter.mem_ofGraph_edges_iff g9Graph _).mpr ⟨u₂, w₂, h2, rfl⟩, rfl⟩
          · exact ⟨{u₃, w₃}, (Clutter.mem_ofGraph_edges_iff g9Graph _).mpr ⟨u₃, w₃, h3, rfl⟩, rfl⟩
          · exact ⟨{u₄, w₄}, (Clutter.mem_ofGraph_edges_iff g9Graph _).mpr ⟨u₄, w₄, h4, rfl⟩, rfl⟩
        · intro z
          have hz := hle z
          simp only [List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply] at hz ⊢
          omega
      fin_cases v
      · exact hmem4 0 4 3 5 0 7 0 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 1 4 3 5 0 7 0 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 2 5 3 4 0 7 0 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 3 4 3 5 0 7 0 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 0 4 0 4 3 5 7 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 0 4 0 5 3 5 7 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 0 4 0 5 3 6 7 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 0 4 3 5 0 7 7 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
      · exact hmem4 0 4 3 5 7 8 0 8 (by decide) (by decide) (by decide) (by decide)
          (fun z => by fin_cases z <;> simp [hd9_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
    · -- d9 ∉ I^4 by degree count (7 < 8)
      intro e he hmem
      have he0 : e = 0 := Finsupp.ext fun v => he v (Finset.mem_univ v)
      rw [he0, add_zero, ← monomialIdeal_pow S 4, monomial_mem_monomialIdeal_pow_iff] at hmem
      obtain ⟨l, hlen, hlS, hle⟩ := hmem
      have hdeg_l : ∀ L : List (Fin 9 →₀ ℕ), (∀ a ∈ L, a ∈ S) →
          ∑ v : Fin 9, L.sum v = 2 * L.length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro haS
          rw [List.sum_cons, List.length_cons]
          have hsplit : ∑ v : Fin 9, (a + as.sum) v = (∑ v : Fin 9, a v) + ∑ v : Fin 9, as.sum v := by
            simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
          rw [hsplit, ih (fun z hz => haS z (List.mem_cons_of_mem a hz))]
          obtain ⟨e', he', rfl⟩ := haS a (List.mem_cons_self ..)
          obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff g9Graph e').mp he'
          have ha2 : ∑ w : Fin 9, finsetExp ({u, v} : Finset (Fin 9)) w = 2 := by
            simp_rw [finsetExp_apply]
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.card_pair (g9Graph.ne_of_adj huv)]
            simp
          omega
      have h8 : 8 ≤ ∑ v : Fin 9, d9 v := by
        calc 8 = 2 * l.length := by omega
          _ = ∑ v : Fin 9, l.sum v := (hdeg_l l hlS).symm
          _ ≤ ∑ v : Fin 9, d9 v := Finset.sum_le_sum (fun v _ => hle v)
      have h7 : ∑ v : Fin 9, d9 v = 7 := by
        simp only [hd9_val]; decide
      omega
  -- Show maxHomogIdeal ℚ ∉ I.minimalPrimes
  have hm_not_min : maxHomogIdeal ℚ ∉ I.minimalPrimes := by
    have hvc : (Clutter.ofGraph g9Graph).IsVertexCover (Finset.univ.erase (1 : Fin 9)) := by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff g9Graph e).mp he
      by_cases hu : u = 1
      · refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩, by simp⟩⟩
        rw [hu] at huv; exact (g9Graph.ne_of_adj huv).symm
      · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, by simp⟩⟩
    exact maxHomogIdeal_not_mem_minimalPrimes_of_le ℚ
      (edgeIdeal_le_varPrime_of_isVertexCover ℚ (Clutter.ofGraph g9Graph) hvc)
      (Finset.notMem_erase 1 Finset.univ)
  -- Show maxHomogIdeal ℚ ∉ graphAssStar ℚ g9Graph 4
  rw [heq4] at hm_in4
  exact hm_in4.elim hm_not_min g9_max_not_mem_graphAssStar4

/-!
Corollaries 4.14 and 4.15 (monomial ideals with loops / pure powers of variables).
-/

/-- A looped odd cycle of length `2*k + 1` in graph `G` with loops `L`: either a loop `{v}` (`k = 0`, `v ∈ L`)
or an ordinary odd cycle of length `2*k + 1` (`k ≥ 1`) in `G`. -/
def IsLoopedOddCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : Finset V)
    (k : ℕ) (C : Finset V) (E : Finset (Sym2 V)) : Prop :=
  (k = 0 ∧ ∃ v ∈ L, C = {v} ∧ E = ∅) ∨ IsOddCycle G k C E

/-- Looped graph `G, L` has a unique looped odd cycle. -/
def HasUniqueLoopedOddCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∃ k₀ C₀ E₀, IsLoopedOddCycle G L k₀ C₀ E₀ ∧
    ∀ k C E, IsLoopedOddCycle G L k C E → C = C₀ ∧ E = E₀

/-- Inductive reachability of pair `t, P1` in Proposition 4.12 for a looped graph `G, L`,
starting from any nonempty pairwise vertex-disjoint collection of looped odd cycles. -/
inductive LoopedBuildReach {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) : ℕ → Finset V → Prop where
  | base (cs : List (ℕ × Finset V))
      (hne : cs ≠ [])
      (hcyc : ∀ a ∈ cs, ∃ E, IsLoopedOddCycle G L a.1 a.2 E)
      (hdisj : cs.Pairwise (fun a b => Disjoint a.2 b.2)) :
      LoopedBuildReach G L (1 + (cs.map Prod.fst).sum)
        ((cs.map (fun a => closedNbhd G a.2)).foldr (· ∪ ·) ∅)
  | step {t : ℕ} {P1 : Finset V} (h : LoopedBuildReach G L t P1) {x : V} (hx : x ∈ P1) :
      LoopedBuildReach G L (t + 1) (P1 ∪ Finset.univ.filter (fun w => G.Adj x w))

/-- Vertex cover of the looped induced subgraph of `G, L` on vertex subset `U ⊆ V`. -/
def IsLoopedVertexCover {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L U P : Finset V) : Prop :=
  P ⊆ U ∧
  (∀ v ∈ L, v ∈ U → v ∈ P) ∧
  (∀ u ∈ U, ∀ w ∈ U, G.Adj u w → u ∈ P ∨ w ∈ P)

/-- Minimal vertex cover of the looped induced subgraph of `G, L` on `U`. -/
def IsMinLoopedVertexCover {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L U P : Finset V) : Prop :=
  IsLoopedVertexCover G L U P ∧
  ∀ Q : Finset V, IsLoopedVertexCover G L U Q → Q ⊆ P → Q = P

/-- Monomial ideal generated in degree at most two: degree-1 variables `D1`,
squares `x_v^2` for `v ∈ L`, and graph edges `I(G)`. -/
noncomputable def loopedGraphIdeal {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D1 L : Finset V) : Ideal (MvPolynomial V K) :=
  varPrime K D1 ⊔
  Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K) ^ 2) '' (L : Set V)) ⊔
  graphEdgeIdeal K G

/-- `Ass(R/I^t)^*` for looped / pure-power graph ideals (Corollaries 4.14 and 4.15). -/
noncomputable def loopedAssStar {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D1 L : Finset V) (I : Ideal (MvPolynomial V K)) (t : ℕ) :
    Set (Ideal (MvPolynomial V K)) :=
  { p | p ∉ I.minimalPrimes ∧
    ∃ P1 P2 : Finset V,
      LoopedBuildReach G L t P1 ∧
      IsMinLoopedVertexCover G L (Finset.univ \ (D1 ∪ P1)) P2 ∧
      p = varPrime K (D1 ∪ P1 ∪ P2) }

/-- Corollary 4.14 (`loops`): For a monomial ideal `I` generated in degree at most two
(degree-1 generators `D1`, square loops `L`, and graph edges `G` connected on `V \ D1`
with at least one looped odd cycle), the results of Theorem 4.13 hold with `Ass(R/I^t)^*`
treating non-square-free generators as cycles of length one. -/
def claim_24 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D1 L : Finset V) (N : ℕ),
    Disjoint D1 L →
    (∀ u ∈ D1, ∀ v : V, ¬ G.Adj u v) →
    (∃ v : V, v ∉ D1) →
    (∀ u v : V, u ∉ D1 → v ∉ D1 → G.Reachable u v) →
    (∃ k C E, IsLoopedOddCycle G L k C E) →
    let I := loopedGraphIdeal K G D1 L
    IsStabilityIndex I N →
    let s := (Finset.univ.filter (fun v : V =>
      v ∉ D1 ∧ v ∉ L ∧ (Finset.univ.filter (fun w : V => G.Adj v w)).card = 1)).card
    (associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ N) =
      I.minimalPrimes ∪ loopedAssStar K G D1 L I N) ∧
    (∀ k : ℕ, (∃ C E, IsLoopedOddCycle G L k C E) →
      (∀ k' C' E', IsLoopedOddCycle G L k' C' E' → k ≤ k') →
      N ≤ (Finset.univ \ D1).card - k - s) ∧
    (HasUniqueLoopedOddCycle G L →
      (∀ t : ℕ, 1 ≤ t →
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t) =
        I.minimalPrimes ∪ loopedAssStar K G D1 L I t) ∧
      (∀ t : ℕ, 1 ≤ t →
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t) ⊆
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ (t + 1)))) ∧
    (∀ (p : Ideal (MvPolynomial V K)) (N0 : ℕ),
      p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ N) →
      1 ≤ N0 →
      p ∈ loopedAssStar K G D1 L I N0 →
      (∀ m : ℕ, 1 ≤ m → p ∈ loopedAssStar K G D1 L I m → N0 ≤ m) →
      ∀ t : ℕ, N0 ≤ t →
        p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t))

/-- 7-vertex bipartite graph for counterexamples to Corollaries 4.14 and 4.15:
4-cycle 0-4-3-5-0 and leaves 1-4, 2-5, 6-3 (with a loop/pure power at vertex 0). -/
def g7Adj (u v : Fin 7) : Bool :=
  (u == 0 && v == 4) || (u == 4 && v == 0) ||
  (u == 0 && v == 5) || (u == 5 && v == 0) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 3 && v == 5) || (u == 5 && v == 3) ||
  (u == 1 && v == 4) || (u == 4 && v == 1) ||
  (u == 2 && v == 5) || (u == 5 && v == 2) ||
  (u == 6 && v == 3) || (u == 3 && v == 6)

def g7Graph : SimpleGraph (Fin 7) where
  Adj u v := g7Adj u v = true
  symm := ⟨fun u v => by revert u v; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

instance : DecidableRel g7Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (g7Adj u v = true))

def g7Color (v : Fin 7) : Bool :=
  v == 4 || v == 5 || v == 6

lemma g7Graph_reachable : ∀ u v : Fin 7, g7Graph.Reachable u v := by
  have h0 : ∀ w : Fin 7, g7Graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 4 1))
    · exact (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 0 5)).trans
        (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 5 2))
    · exact (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 4 3))
    · exact SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 0 4)
    · exact SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 0 5)
    · exact ((SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 4 3))).trans
        (SimpleGraph.Adj.reachable (by decide : g7Graph.Adj 3 6))
  exact fun u v => (h0 u).symm.trans (h0 v)

lemma g7Graph_no_oddCycle (k : ℕ) (C : Finset (Fin 7)) (E : Finset (Sym2 (Fin 7))) :
    ¬ IsOddCycle g7Graph k C E := by
  rintro ⟨_, f, hadj, _, _⟩
  obtain ⟨i, hi⟩ := oddCycle_exists_same_color hadj g7Color
  have hcol : ∀ u v : Fin 7, g7Graph.Adj u v → g7Color u ≠ g7Color v := by decide
  exact hcol _ _ (hadj i) hi

lemma g7Graph_unique_loopedOddCycle : HasUniqueLoopedOddCycle g7Graph {0} := by
  refine ⟨0, {0}, ∅, Or.inl ⟨rfl, 0, Finset.mem_singleton_self 0, rfl, rfl⟩, ?_⟩
  intro k C E h
  rcases h with ⟨_, v, hv, hC, hE⟩ | hodd
  · rw [Finset.mem_singleton.mp hv] at hC
    exact ⟨hC, hE⟩
  · exact False.elim (g7Graph_no_oddCycle k C E hodd)

lemma g7_max_not_mem_loopedAssStar3 (I : Ideal (MvPolynomial (Fin 7) ℚ)) :
    maxHomogIdeal ℚ ∉ loopedAssStar ℚ g7Graph ∅ {0} I 3 := by
  rintro ⟨_, P1, P2, hreach, hP2min, hpeq⟩
  have hx6_1 : ∀ u : Fin 7, u ∈ ({0, 4, 5} : Finset (Fin 7)) → ¬ g7Graph.Adj u 6 := by decide
  have hx2_2 : ∀ u : Fin 7, u ∈ ({0, 1, 3, 4, 5} : Finset (Fin 7)) → u ≠ 5 → ¬ g7Graph.Adj u 2 := by decide
  have hx1_3 : ∀ u : Fin 7, u ∈ ({0, 2, 3, 4, 5} : Finset (Fin 7)) → u ≠ 4 → ¬ g7Graph.Adj u 1 := by decide
  have hinv : ∀ t P1, LoopedBuildReach g7Graph {0} t P1 →
      1 ≤ t ∧
      (0 : Fin 7) ∈ P1 ∧
      (t = 1 → P1 = {0, 4, 5}) ∧
      (t = 2 → P1 ⊆ {0, 4, 5} ∨ P1 ⊆ {0, 1, 3, 4, 5} ∨ P1 ⊆ {0, 2, 3, 4, 5}) ∧
      (t = 3 → (1 : Fin 7) ∉ P1 ∨ (2 : Fin 7) ∉ P1 ∨ (6 : Fin 7) ∉ P1) := by
    intro t P1 hr
    induction hr with
    | base cs hne hcyc hdisj =>
      have hcs_all : ∀ a ∈ cs, a.1 = 0 ∧ a.2 = ({0} : Finset (Fin 7)) := by
        intro a ha
        obtain ⟨E, hE⟩ := hcyc a ha
        rcases hE with ⟨hk0, v, hv, hC, _⟩ | hodd
        · exact ⟨hk0, by rw [hC, Finset.mem_singleton.mp hv]⟩
        · exact False.elim (g7Graph_no_oddCycle a.1 a.2 E hodd)
      cases cs with
      | nil => exact absurd rfl hne
      | cons a tl =>
        cases tl with
        | nil =>
          rcases a with ⟨ak, aC⟩
          obtain ⟨ha1, ha2⟩ := hcs_all (ak, aC) (List.mem_cons_self ..)
          dsimp only at ha1 ha2
          subst ha1; subst ha2
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.foldr_cons, List.foldr_nil, Finset.union_empty]
          exact ⟨le_refl 1, by decide, fun _ => by decide, fun h => by omega, fun h => by omega⟩
        | cons b rest =>
          have hda := (List.pairwise_cons.mp hdisj).1 b (List.mem_cons_self ..)
          rw [(hcs_all a (List.mem_cons_self ..)).2,
            (hcs_all b (List.mem_cons_of_mem a (List.mem_cons_self ..))).2] at hda
          have h0in : (0 : Fin 7) ∈ ({0} : Finset (Fin 7)) := by decide
          exact absurd h0in (Finset.disjoint_left.mp hda h0in)
    | @step t P1 hr x hx ih =>
      obtain ⟨ht1, h0P1, ht1_eq, ht2_eq, _⟩ := ih
      refine ⟨by omega, Finset.mem_union_left _ h0P1, fun h => by omega, ?_, ?_⟩
      · intro ht2
        have ht_eq : t = 1 := by omega
        have hP1 : P1 = {0, 4, 5} := ht1_eq ht_eq
        subst hP1
        have hx' : x = 0 ∨ x = 4 ∨ x = 5 := by revert x hx; decide
        rcases hx' with rfl | rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr (by decide))
      · intro ht3
        have ht_eq : t = 2 := by omega
        rcases ht2_eq ht_eq with hsub | hsub | hsub
        · right; right
          have hx' := hsub hx
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact (by decide : (6 : Fin 7) ∉ ({0, 4, 5} : Finset (Fin 7))) (hsub h1)
          · exact hx6_1 x hx' (Finset.mem_filter.mp h2).2
        · have hx' := hsub hx
          by_cases hx5 : x = 5
          · subst hx5; right; right
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (6 : Fin 7) ∉ ({0, 1, 3, 4, 5} : Finset (Fin 7))) (hsub h1)
            · exact (by decide : ¬ g7Graph.Adj 5 6) (Finset.mem_filter.mp h2).2
          · right; left
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (2 : Fin 7) ∉ ({0, 1, 3, 4, 5} : Finset (Fin 7))) (hsub h1)
            · exact hx2_2 x hx' hx5 (Finset.mem_filter.mp h2).2
        · have hx' := hsub hx
          by_cases hx4 : x = 4
          · subst hx4; right; right
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (6 : Fin 7) ∉ ({0, 2, 3, 4, 5} : Finset (Fin 7))) (hsub h1)
            · exact (by decide : ¬ g7Graph.Adj 4 6) (Finset.mem_filter.mp h2).2
          · left
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (by decide : (1 : Fin 7) ∉ ({0, 2, 3, 4, 5} : Finset (Fin 7))) (hsub h1)
            · exact hx1_3 x hx' hx4 (Finset.mem_filter.mp h2).2
  have h0P1 : (0 : Fin 7) ∈ P1 := (hinv 3 P1 hreach).2.1
  have hmiss : ∃ u : Fin 7, u ∉ P1 := by
    rcases (hinv 3 P1 hreach).2.2.2.2 rfl with h1 | h2 | h6
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨6, h6⟩
  simp only [Finset.empty_union] at hP2min hpeq
  have huniv : P1 ∪ P2 = Finset.univ := (varPrime_injective ℚ hpeq).symm
  obtain ⟨u, huP1⟩ := hmiss
  have huP2 : u ∈ P2 := by
    have : u ∈ P1 ∪ P2 := huniv ▸ Finset.mem_univ u
    exact (Finset.mem_union.mp this).resolve_left huP1
  have hP2eq : P2 = Finset.univ \ P1 := by
    ext w
    constructor
    · exact fun hw => hP2min.1.1 hw
    · intro hw
      have hw1 : w ∉ P1 := (Finset.mem_sdiff.mp hw).2
      have : w ∈ P1 ∪ P2 := huniv ▸ Finset.mem_univ w
      exact (Finset.mem_union.mp this).resolve_left hw1
  have herase_vc : IsLoopedVertexCover g7Graph {0} (Finset.univ \ P1) (P2.erase u) := by
    refine ⟨(Finset.erase_subset u P2).trans hP2min.1.1, ?_, ?_⟩
    · intro v hvL hvU
      rw [Finset.mem_singleton.mp hvL] at hvU
      exact absurd h0P1 (Finset.mem_sdiff.mp hvU).2
    · intro a haU b hbU hab
      have haP2 : a ∈ P2 := hP2eq ▸ haU
      have hbP2 : b ∈ P2 := hP2eq ▸ hbU
      by_cases hau : a = u
      · right; refine Finset.mem_erase.mpr ⟨?_, hbP2⟩
        rw [hau] at hab; exact (g7Graph.ne_of_adj hab).symm
      · left; exact Finset.mem_erase.mpr ⟨hau, haP2⟩
  have heq_er := hP2min.2 (P2.erase u) herase_vc (Finset.erase_subset u P2)
  rw [← heq_er] at huP2
  exact Finset.notMem_erase u P2 huP2

lemma g7_purePower_ideal_eq_monomialIdeal (k : ℕ) :
    Ideal.span ({(MvPolynomial.X (0 : Fin 7) : MvPolynomial (Fin 7) ℚ) ^ k}) ⊔
      graphEdgeIdeal ℚ g7Graph =
    monomialIdeal ℚ ({Finsupp.single (0 : Fin 7) k} ∪
      finsetExp '' ((Clutter.ofGraph g7Graph).edges : Set (Finset (Fin 7)))) := by
  have h1 : Ideal.span ({(MvPolynomial.X (0 : Fin 7) : MvPolynomial (Fin 7) ℚ) ^ k}) =
      monomialIdeal ℚ {Finsupp.single (0 : Fin 7) k} := by
    unfold monomialIdeal
    congr 1
    ext f
    simp only [Set.mem_singleton_iff, Set.mem_image, exists_eq_left]
    rw [MvPolynomial.X_pow_eq_monomial]
    exact eq_comm
  rw [h1, graphEdgeIdeal, edgeIdeal_eq_monomialIdeal, monomialIdeal_sup]

lemma g7_purePower_helpers (k : ℕ) (hk : 2 ≤ k) :
    let S : Set (Fin 7 →₀ ℕ) :=
      {Finsupp.single (0 : Fin 7) k} ∪
      finsetExp '' ((Clutter.ofGraph g7Graph).edges : Set (Finset (Fin 7)))
    let I := monomialIdeal ℚ S
    (∃ N : ℕ, IsStabilityIndex I N) ∧
    maxHomogIdeal ℚ ∉ I.minimalPrimes ∧
    (∀ v : Fin 7,
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![k, 0, 0, 1, 1, 1, 0] + Finsupp.single v 1) (1 : ℚ) ∈
        I ^ 3) := by
  intro S I
  refine ⟨?_, ?_, ?_⟩
  · -- Leaf 1-4 gives ascending chain and hence stability index
    have heS : Finsupp.single (1 : Fin 7) 1 + Finsupp.single (4 : Fin 7) 1 ∈ S := by
      right
      refine ⟨{1, 4}, (Clutter.mem_ofGraph_edges_iff g7Graph _).mpr ⟨1, 4, by decide, rfl⟩, ?_⟩
      rw [finsetExp, Finset.sum_pair (by decide : (1 : Fin 7) ≠ 4)]
    have huniq : ∀ a ∈ S, 1 ≤ a 1 → a = Finsupp.single (1 : Fin 7) 1 + Finsupp.single (4 : Fin 7) 1 := by
      intro a ha ha1
      rcases ha with rfl | ⟨e, he, rfl⟩
      · simp [Finsupp.single_apply] at ha1
      · obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff g7Graph e).mp he
        have h1mem : (1 : Fin 7) ∈ ({u, v} : Finset (Fin 7)) := by
          by_contra hnot
          rw [finsetExp_apply, if_neg hnot] at ha1; omega
        have huv_eq : ({u, v} : Finset (Fin 7)) = {1, 4} := by
          have hnb1 : ∀ w : Fin 7, g7Graph.Adj 1 w → w = 4 := by decide
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
          rcases h1mem with rfl | rfl
          · rw [hnb1 v huv]
          · rw [hnb1 u huv.symm, Finset.pair_comm]
        rw [huv_eq, finsetExp, Finset.sum_pair (by decide : (1 : Fin 7) ≠ 4)]
    exact exists_stabilityIndex_of_ascending_monomial S
      (fun t _ => ascending_of_unique_leaf_gen S (by decide : (1 : Fin 7) ≠ 4) heS huniq t)
  · -- Finset.univ.erase 1 covers all generators of S
    have hle : I ≤ varPrime ℚ (Finset.univ.erase (1 : Fin 7)) := by
      rw [show I = monomialIdeal ℚ S from rfl, monomialIdeal, Ideal.span_le]
      rintro _ ⟨a, haS, rfl⟩
      rw [SetLike.mem_coe, mem_varPrime_iff]
      intro d hd
      have hda : d = a := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst hda
      rcases haS with rfl | ⟨e, he, rfl⟩
      · exact ⟨0, by decide, by simp [Finsupp.single_apply]; omega⟩
      · obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff g7Graph e).mp he
        by_cases hu : u = 1
        · refine ⟨v, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩, by simp [finsetExp_apply]⟩
          rw [hu] at huv; exact (g7Graph.ne_of_adj huv).symm
        · exact ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, by simp [finsetExp_apply]⟩
    exact maxHomogIdeal_not_mem_minimalPrimes_of_le ℚ hle (Finset.notMem_erase 1 Finset.univ)
  · -- Explicit 3-generator decompositions for w7(k) + e_v
    intro v
    rw [show I = monomialIdeal ℚ S from rfl, monomial_mem_monomialIdeal_pow_iff]
    let d : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![k, 0, 0, 1, 1, 1, 0]
    have hd_val : ∀ z : Fin 7, d z = (![k, 0, 0, 1, 1, 1, 0] : Fin 7 → ℕ) z := fun _ => rfl
    have hloopS : Finsupp.single (0 : Fin 7) k ∈ S := Or.inl rfl
    have hedgeS : ∀ u w : Fin 7, g7Graph.Adj u w → finsetExp ({u, w} : Finset (Fin 7)) ∈ S :=
      fun u w h => Or.inr ⟨{u, w}, (Clutter.mem_ofGraph_edges_iff g7Graph _).mpr ⟨u, w, h, rfl⟩, rfl⟩
    have h2e_loop : ∀ (u₁ w₁ u₂ w₂ : Fin 7), g7Graph.Adj u₁ w₁ → g7Graph.Adj u₂ w₂ →
        (∀ z : Fin 7, finsetExp ({u₁, w₁} : Finset (Fin 7)) z +
          finsetExp ({u₂, w₂} : Finset (Fin 7)) z + (Finsupp.single (0 : Fin 7) k) z ≤
          d z + (Finsupp.single v (1 : ℕ)) z) →
        ∃ l : List (Fin 7 →₀ ℕ), l.length = 3 ∧ (∀ x ∈ l, x ∈ S) ∧ l.sum ≤ d + Finsupp.single v 1 := by
      intro u₁ w₁ u₂ w₂ h1 h2 hle
      refine ⟨[finsetExp {u₁, w₁}, finsetExp {u₂, w₂}, Finsupp.single 0 k], rfl, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hedgeS u₁ w₁ h1
        · exact hedgeS u₂ w₂ h2
        · exact hloopS
      · intro z
        have hz := hle z
        simp only [List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply] at hz ⊢
        omega
    have h3e : ∀ (u₁ w₁ u₂ w₂ u₃ w₃ : Fin 7),
        g7Graph.Adj u₁ w₁ → g7Graph.Adj u₂ w₂ → g7Graph.Adj u₃ w₃ →
        (∀ z : Fin 7, finsetExp ({u₁, w₁} : Finset (Fin 7)) z +
          finsetExp ({u₂, w₂} : Finset (Fin 7)) z +
          finsetExp ({u₃, w₃} : Finset (Fin 7)) z ≤
          d z + (Finsupp.single v (1 : ℕ)) z) →
        ∃ l : List (Fin 7 →₀ ℕ), l.length = 3 ∧ (∀ x ∈ l, x ∈ S) ∧ l.sum ≤ d + Finsupp.single v 1 := by
      intro u₁ w₁ u₂ w₂ u₃ w₃ h1 h2 h3 hle
      refine ⟨[finsetExp {u₁, w₁}, finsetExp {u₂, w₂}, finsetExp {u₃, w₃}], rfl, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hedgeS u₁ w₁ h1
        · exact hedgeS u₂ w₂ h2
        · exact hedgeS u₃ w₃ h3
      · intro z
        have hz := hle z
        simp only [List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply] at hz ⊢
        omega
    fin_cases v
    · exact h2e_loop 0 4 3 5 (by decide) (by decide)
        (fun z => by fin_cases z <;> simp [hd_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
    · exact h2e_loop 1 4 3 5 (by decide) (by decide)
        (fun z => by fin_cases z <;> simp [hd_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
    · exact h2e_loop 2 5 3 4 (by decide) (by decide)
        (fun z => by fin_cases z <;> simp [hd_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
    · exact h2e_loop 3 4 3 5 (by decide) (by decide)
        (fun z => by fin_cases z <;> simp [hd_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
    · exact h3e 0 4 0 4 3 5 (by decide) (by decide) (by decide)
        (fun z => by fin_cases z <;> simp [hd_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
    · exact h3e 0 4 0 5 3 5 (by decide) (by decide) (by decide)
        (fun z => by fin_cases z <;> simp [hd_val, finsetExp_apply, Finsupp.single_apply] <;> omega)
    · exact h3e 0 4 0 5 3 6 (by decide) (by decide) (by decide)
        (fun z => by fin_cases z <;> simp [hd_val, finsetExp_apply, Finsupp.single_apply] <;> omega)

theorem refute_claim_24 : ¬ claim_24 := by
  intro h24
  set R := MvPolynomial (Fin 7) ℚ
  set S : Set (Fin 7 →₀ ℕ) :=
    {Finsupp.single (0 : Fin 7) 2} ∪
    finsetExp '' ((Clutter.ofGraph g7Graph).edges : Set (Finset (Fin 7)))
  have hIS : loopedGraphIdeal ℚ g7Graph ∅ {0} = monomialIdeal ℚ S := by
    unfold loopedGraphIdeal
    have hbot : varPrime ℚ (∅ : Finset (Fin 7)) = ⊥ := by simp [varPrime]
    rw [hbot, bot_sup_eq]
    simpa only [Finset.coe_singleton, Set.image_singleton] using g7_purePower_ideal_eq_monomialIdeal 2
  obtain ⟨⟨N, hN⟩, hm_not_min, hdecomp⟩ := g7_purePower_helpers 2 (le_refl 2)
  rw [← hIS] at hN hm_not_min
  have hpartc := (h24 (Fin 7) ℚ g7Graph ∅ {0} N
    (Finset.disjoint_empty_left _)
    (fun u hu => absurd hu (Finset.notMem_empty u))
    ⟨0, Finset.notMem_empty 0⟩
    (fun u v _ _ => g7Graph_reachable u v)
    ⟨0, {0}, ∅, Or.inl ⟨rfl, 0, Finset.mem_singleton_self 0, rfl, rfl⟩⟩
    hN).2.2.1 g7Graph_unique_loopedOddCycle
  have heq3 := hpartc.1 3 (by omega)
  let d7 : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0, 0, 1, 1, 1, 0]
  have hd7_val : ∀ v : Fin 7, d7 v = (![2, 0, 0, 1, 1, 1, 0] : Fin 7 → ℕ) v := fun _ => rfl
  have hm_in3 : maxHomogIdeal ℚ ∈
      associatedPrimes R (R ⧸ (loopedGraphIdeal ℚ g7Graph ∅ {0}) ^ 3) := by
    rw [mem_associatedPrimes_quotient_iff]
    refine ⟨varPrime_isPrime ℚ Finset.univ, MvPolynomial.monomial d7 (1 : ℚ), ?_⟩
    rw [eq_comm, hIS, monomialIdeal_pow S 3, maxHomogIdeal, colon_monomial_eq_varPrime_iff]
    refine ⟨fun v _ => by rw [← monomialIdeal_pow S 3]; exact hdecomp v, ?_⟩
    -- d7 ∉ I^3 by degree count (5 < 6)
    intro e he hmem
    have he0 : e = 0 := Finsupp.ext fun v => he v (Finset.mem_univ v)
    rw [he0, add_zero, ← monomialIdeal_pow S 3, monomial_mem_monomialIdeal_pow_iff] at hmem
    obtain ⟨l, hlen, hlS, hle⟩ := hmem
    have hdeg_l : ∀ L : List (Fin 7 →₀ ℕ), (∀ a ∈ L, a ∈ S) →
        ∑ v : Fin 7, L.sum v = 2 * L.length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a as ih =>
        intro haS
        rw [List.sum_cons, List.length_cons]
        have hsplit : ∑ v : Fin 7, (a + as.sum) v = (∑ v : Fin 7, a v) + ∑ v : Fin 7, as.sum v := by
          simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
        rw [hsplit, ih (fun z hz => haS z (List.mem_cons_of_mem a hz))]
        have ha2 : ∑ w : Fin 7, a w = 2 := by
          rcases haS a (List.mem_cons_self ..) with rfl | ⟨e', he', rfl⟩
          · simp [Finsupp.single_apply]
          · obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff g7Graph e').mp he'
            simp_rw [finsetExp_apply]
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.card_pair (g7Graph.ne_of_adj huv)]
            simp
        omega
    have h6 : 6 ≤ ∑ v : Fin 7, d7 v := by
      calc 6 = 2 * l.length := by omega
        _ = ∑ v : Fin 7, l.sum v := (hdeg_l l hlS).symm
        _ ≤ ∑ v : Fin 7, d7 v := Finset.sum_le_sum (fun v _ => hle v)
    have h5 : ∑ v : Fin 7, d7 v = 5 := by simp only [hd7_val]; decide
    omega
  rw [heq3] at hm_in3
  exact hm_in3.elim hm_not_min (g7_max_not_mem_loopedAssStar3 _)

/-- Ideal `I = (x_v^(exp v) : v ∈ L) + I(G)` of Corollary 4.15. -/
noncomputable def purePowerGraphIdeal {V : Type*} [Fintype V] [DecidableEq V]
    (K : Type*) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (exp : V → ℕ) : Ideal (MvPolynomial V K) :=
  Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K) ^ (exp v)) '' (L : Set V)) ⊔
  graphEdgeIdeal K G

/-- Corollary 4.15: For `I = (I1, I2)` where `I2 = I(G)` and `I1 = (x_v^(exp v) : v ∈ L)` with
`exp v ≥ 1` (writing `D1` for `exp v = 1` and `L2` for `exp v ≥ 2`, with `G` connected on `V \ D1`
and looped graph `G, L2` having a looped odd cycle), the results of Theorem 4.13 hold with `Ass(R/I^t)^*`
defined as in Corollary 4.14. -/
def claim_25 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (exp : V → ℕ) (N : ℕ),
    (∀ v ∈ L, 1 ≤ exp v) →
    let D1 := L.filter (fun v => exp v = 1)
    let L2 := L.filter (fun v => 2 ≤ exp v)
    (∀ u ∈ D1, ∀ v : V, ¬ G.Adj u v) →
    (∃ v : V, v ∉ D1) →
    (∀ u v : V, u ∉ D1 → v ∉ D1 → G.Reachable u v) →
    (∃ k C E, IsLoopedOddCycle G L2 k C E) →
    let I := purePowerGraphIdeal K G L exp
    IsStabilityIndex I N →
    let s := (Finset.univ.filter (fun v : V =>
      v ∉ D1 ∧ v ∉ L2 ∧ (Finset.univ.filter (fun w : V => G.Adj v w)).card = 1)).card
    (associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ N) =
      I.minimalPrimes ∪ loopedAssStar K G D1 L2 I N) ∧
    (∀ k : ℕ, (∃ C E, IsLoopedOddCycle G L2 k C E) →
      (∀ k' C' E', IsLoopedOddCycle G L2 k' C' E' → k ≤ k') →
      N ≤ (Finset.univ \ D1).card - k - s) ∧
    (HasUniqueLoopedOddCycle G L2 →
      (∀ t : ℕ, 1 ≤ t →
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t) =
        I.minimalPrimes ∪ loopedAssStar K G D1 L2 I t) ∧
      (∀ t : ℕ, 1 ≤ t →
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t) ⊆
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ (t + 1)))) ∧
    (∀ (p : Ideal (MvPolynomial V K)) (N0 : ℕ),
      p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ N) →
      1 ≤ N0 →
      p ∈ loopedAssStar K G D1 L2 I N0 →
      (∀ m : ℕ, 1 ≤ m → p ∈ loopedAssStar K G D1 L2 I m → N0 ≤ m) →
      ∀ t : ℕ, N0 ≤ t →
        p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t))

theorem refute_claim_25 : ¬ claim_25 := by
  intro h25
  set R := MvPolynomial (Fin 7) ℚ
  set S : Set (Fin 7 →₀ ℕ) :=
    {Finsupp.single (0 : Fin 7) 3} ∪
    finsetExp '' ((Clutter.ofGraph g7Graph).edges : Set (Finset (Fin 7)))
  have hIS : purePowerGraphIdeal ℚ g7Graph {0} (fun _ => 3) = monomialIdeal ℚ S := by
    unfold purePowerGraphIdeal
    simpa only [Finset.coe_singleton, Set.image_singleton] using g7_purePower_ideal_eq_monomialIdeal 3
  have hD1 : ({0} : Finset (Fin 7)).filter (fun _ => (3 : ℕ) = 1) = ∅ := by decide
  have hL2 : ({0} : Finset (Fin 7)).filter (fun _ => 2 ≤ (3 : ℕ)) = {0} := by decide
  obtain ⟨⟨N, hN⟩, hm_not_min, hdecomp⟩ := g7_purePower_helpers 3 (by omega)
  rw [← hIS] at hN hm_not_min
  have hpartc := (h25 (Fin 7) ℚ g7Graph {0} (fun _ => 3) N
    (fun _ _ => by omega)
    (fun u hu => by rw [hD1] at hu; exact absurd hu (Finset.notMem_empty u))
    ⟨0, by rw [hD1]; exact Finset.notMem_empty 0⟩
    (fun u v _ _ => g7Graph_reachable u v)
    (by rw [hL2]; exact ⟨0, {0}, ∅, Or.inl ⟨rfl, 0, Finset.mem_singleton_self 0, rfl, rfl⟩⟩)
    hN).2.2.1 (by rw [hL2]; exact g7Graph_unique_loopedOddCycle)
  have heq3 := hpartc.1 3 (by omega)
  rw [hD1, hL2] at heq3
  let d7 : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 0, 0, 1, 1, 1, 0]
  have hd7_val : ∀ v : Fin 7, d7 v = (![3, 0, 0, 1, 1, 1, 0] : Fin 7 → ℕ) v := fun _ => rfl
  have hm_in3 : maxHomogIdeal ℚ ∈
      associatedPrimes R (R ⧸ (purePowerGraphIdeal ℚ g7Graph {0} (fun _ => 3)) ^ 3) := by
    rw [mem_associatedPrimes_quotient_iff]
    refine ⟨varPrime_isPrime ℚ Finset.univ, MvPolynomial.monomial d7 (1 : ℚ), ?_⟩
    rw [eq_comm, hIS, monomialIdeal_pow S 3, maxHomogIdeal, colon_monomial_eq_varPrime_iff]
    refine ⟨fun v _ => by rw [← monomialIdeal_pow S 3]; exact hdecomp v, ?_⟩
    -- Weighted-degree certificate w = (1, 10, 10, 1, 2, 2, 10): every generator has weight >= 3,
    -- so any sum of 3 generators has weight >= 9, whereas w · d7 = 8.
    intro e he hmem
    have he0 : e = 0 := Finsupp.ext fun v => he v (Finset.mem_univ v)
    rw [he0, add_zero, ← monomialIdeal_pow S 3, monomial_mem_monomialIdeal_pow_iff] at hmem
    obtain ⟨l, hlen, hlS, hle⟩ := hmem
    let w : Fin 7 → ℕ := ![1, 10, 10, 1, 2, 2, 10]
    have hwt_gen : ∀ a ∈ S, 3 ≤ ∑ v : Fin 7, w v * a v := by
      intro a ha
      rcases ha with rfl | ⟨e, he, rfl⟩
      · have hval : ∑ v : Fin 7, w v * (Finsupp.single (0 : Fin 7) 3) v = 3 := by
          simp [w, Finsupp.single_apply]
        omega
      · obtain ⟨u, v, huv, rfl⟩ := (Clutter.mem_ofGraph_edges_iff g7Graph e).mp he
        have hpair : ∀ u v : Fin 7, g7Graph.Adj u v →
            3 ≤ ∑ z : Fin 7, w z * (if z ∈ ({u, v} : Finset (Fin 7)) then 1 else 0) := by
          dsimp only [w]; decide
        simpa [finsetExp_apply] using hpair u v huv
    have hwt_l : ∀ L : List (Fin 7 →₀ ℕ), (∀ a ∈ L, a ∈ S) →
        3 * L.length ≤ ∑ v : Fin 7, w v * L.sum v := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a as ih =>
        intro haS
        rw [List.sum_cons, List.length_cons]
        have hsplit : ∑ v : Fin 7, w v * (a + as.sum) v =
            (∑ v : Fin 7, w v * a v) + ∑ v : Fin 7, w v * as.sum v := by
          simp_rw [Finsupp.add_apply, mul_add]
          exact Finset.sum_add_distrib
        rw [hsplit]
        have h1 := hwt_gen a (haS a (List.mem_cons_self ..))
        have h2 := ih (fun z hz => haS z (List.mem_cons_of_mem a hz))
        omega
    have h9 : 9 ≤ ∑ v : Fin 7, w v * d7 v := by
      calc 9 = 3 * l.length := by omega
        _ ≤ ∑ v : Fin 7, w v * l.sum v := hwt_l l hlS
        _ ≤ ∑ v : Fin 7, w v * d7 v :=
          Finset.sum_le_sum (fun v _ => Nat.mul_le_mul_left (w v) (hle v))
    have h8 : ∑ v : Fin 7, w v * d7 v = 8 := by simp only [w, hd7_val]; decide
    omega
  rw [heq3] at hm_in3
  exact hm_in3.elim hm_not_min (g7_max_not_mem_loopedAssStar3 _)

/-!
Theorem 4.24 (claim_26) and its refutation.
-/

/-- Theorem 4.24 (`family-cc`): If `I = I(C)` is a square-free monomial ideal whose every
proper minor is normally torsion-free and `beta_1 = C.beta1` is its monomial grade, then:
(a) `m ∉ Ass(R/I^t)` for `1 ≤ t ≤ beta_1`;
(b) if `C` fails the packing property, then `m ∈ Ass(R/I^(beta_1 + 1))`;
(c) if `C` is unmixed and satisfies the packing property, then `I(C)` is normally torsion-free. -/
def claim_26 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K] (C : Clutter V),
    (∀ (D Kset : Finset V) (hK : ∀ e ∈ C.edges, ¬ (e ⊆ Kset)),
      D.Nonempty ∨ Kset.Nonempty →
      IsNormallyTorsionFree (edgeIdeal K (Clutter.minor C D Kset hK))) →
    (∀ t : ℕ, 1 ≤ t → t ≤ Clutter.beta1 C →
      maxHomogIdeal K ∉
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (edgeIdeal K C) ^ t)) ∧
    (¬ Clutter.HasPacking C →
      maxHomogIdeal K ∈
        associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ (edgeIdeal K C) ^ (Clutter.beta1 C + 1))) ∧
    (Clutter.IsUnmixed C → Clutter.HasPacking C → IsNormallyTorsionFree (edgeIdeal K C))

theorem refute_claim_26 : ¬ claim_26 := by
  intro h26
  let C : Clutter (Fin 2) :=
    { edges := {{0}, {1}}
      nonempty_mem := by decide
      antichain := by decide }
  have hmfmc : C.HasMFMC := by
    intro α
    refine ⟨fun _ => 1, fun e => if e = {0} then α 0 else if e = {1} then α 1 else 0, ?_, ?_, ?_⟩
    · intro e he
      have hcases : e = {0} ∨ e = {1} := by simpa [C] using he
      rcases hcases with rfl | rfl <;> simp
    · intro v
      have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      fin_cases v
      · have hfilt : C.edges.filter (fun e => (0 : Fin 2) ∈ e) = {{0}} := by
          dsimp only [C]; decide
        change ∑ e ∈ C.edges.filter (fun e => (0 : Fin 2) ∈ e), _ ≤ α 0
        rw [hfilt]; simp
      · have hfilt : C.edges.filter (fun e => (1 : Fin 2) ∈ e) = {{1}} := by
          dsimp only [C]; decide
        change ∑ e ∈ C.edges.filter (fun e => (1 : Fin 2) ∈ e), _ ≤ α 1
        rw [hfilt]; simp [h10]
    · have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      have hsumL : ∑ v : Fin 2, α v * 1 = α 0 + α 1 := by simp [Fin.sum_univ_two]
      have hsumR : ∑ e ∈ C.edges, (if e = {0} then α 0 else if e = {1} then α 1 else 0) = α 0 + α 1 := by
        show ∑ e ∈ ({{0}, {1}} : Finset (Finset (Fin 2))),
          (if e = {0} then α 0 else if e = {1} then α 1 else 0) = α 0 + α 1
        rw [Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
        simp [h10]
      rw [hsumL, hsumR]
  have hminors : ∀ (D Kset : Finset (Fin 2)) (hK : ∀ e ∈ C.edges, ¬ (e ⊆ Kset)),
      D.Nonempty ∨ Kset.Nonempty →
      IsNormallyTorsionFree (edgeIdeal ℚ (Clutter.minor C D Kset hK)) :=
    fun D Kset hK _ => (C.hasMFMC_minor hmfmc D Kset hK).isNormallyTorsionFree ℚ
  have hparta := (h26 (Fin 2) ℚ C hminors).1
  have hbeta1 : 1 ≤ Clutter.beta1 C := by
    have hmemM : ({{0}} : Finset (Finset (Fin 2))) ∈
        C.edges.powerset.filter (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) := by
      dsimp only [C]; decide
    have hle := Finset.le_sup (f := Finset.card) hmemM
    simpa [Clutter.beta1] using hle
  have hnot_mem := hparta 1 (le_refl 1) hbeta1
  have hI_eq : edgeIdeal ℚ C = maxHomogIdeal ℚ := by
    unfold edgeIdeal maxHomogIdeal varPrime
    congr 1
    ext f
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hcases : e = {0} ∨ e = {1} := by simpa [C] using he
      rcases hcases with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rintro ⟨v, rfl⟩
      fin_cases v
      · exact ⟨{0}, by simp [C], by simp⟩
      · exact ⟨{1}, by simp [C], by simp⟩
  have hmem : maxHomogIdeal ℚ ∈
      associatedPrimes (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ (edgeIdeal ℚ C) ^ 1) := by
    rw [pow_one, hI_eq, mem_associatedPrimes_quotient_iff]
    refine ⟨varPrime_isPrime ℚ Finset.univ, 1, ?_⟩
    ext r
    simp [Submodule.mem_colon_singleton, smul_eq_mul]
  exact hnot_mem hmem

end Audit.A3529
