import Mathlib

set_option autoImplicit false

namespace Audit.A2902

/-- A finite simplicial complex encoded as a downward closed finset of faces. The empty finset of faces is the void complex. -/
def IsComplex {V : Type} [DecidableEq V] (D : Finset (Finset V)) : Prop :=
  ∀ s ∈ D, ∀ t ⊆ s, t ∈ D

/-- A facet (maximal face) of a family of faces. -/
def IsFacet {V : Type} [DecidableEq V] (D : Finset (Finset V)) (F : Finset V) : Prop :=
  F ∈ D ∧ ∀ G ∈ D, F ⊆ G → G = F

/-- Pure of dimension d: every facet has exactly d plus one vertices. -/
def IsPureD {V : Type} [DecidableEq V] (D : Finset (Finset V)) (d : ℕ) : Prop :=
  ∀ F, IsFacet D F → F.card = d + 1

/-- The link of a face s in D: faces t disjoint from s with t union s in D. -/
def linkOf {V : Type} [DecidableEq V] (D : Finset (Finset V)) (s : Finset V) :
    Finset (Finset V) :=
  D.filter (fun t => Disjoint t s ∧ t ∪ s ∈ D)

/-- Dimension of a family of faces: largest face cardinality minus one, as an integer. -/
def cdim {V : Type} [DecidableEq V] (D : Finset (Finset V)) : ℤ :=
  ((D.sup fun s => s.card : ℕ) : ℤ) - 1

/-- Cohen-Macaulay in the Reisner form used in the paper, with H for the vanishing of reduced homology groups: H X i means the i-th reduced homology group of X vanishes. -/
def IsCMOf {V : Type} [DecidableEq V] (H : Finset (Finset V) → ℤ → Prop)
    (D : Finset (Finset V)) : Prop :=
  ∀ s ∈ D, ∀ i : ℤ, i < cdim (linkOf D s) → H (linkOf D s) i

/-- The relative Reisner condition for a pair (D, G), with RH for vanishing of relative reduced homology. -/
def IsRelCMOf {V : Type} [DecidableEq V]
    (RH : Finset (Finset V) → Finset (Finset V) → ℤ → Prop)
    (D G : Finset (Finset V)) : Prop :=
  ∀ s ∈ D, ∀ i : ℤ, i < cdim (linkOf D s) → RH (linkOf D s) (linkOf G s) i

/-- Partitionable: a pairwise disjoint decomposition into Boolean intervals whose top elements are exactly the facets. The interval data is a finset of pairs (bottom, top), as in the partitioning definition of the paper. -/
def IsPartitionable {V : Type} [DecidableEq V] (D : Finset (Finset V)) : Prop :=
  ∃ S : Finset (Finset V × Finset V),
    (∀ p ∈ S, IsFacet D p.2 ∧ p.1 ⊆ p.2) ∧
    (∀ G, IsFacet D G → ∃ p ∈ S, p.2 = G) ∧
    (∀ s, s ∈ D ↔ ∃ p ∈ S, p.1 ⊆ s ∧ s ⊆ p.2) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ s, p.1 ⊆ s → s ⊆ p.2 → ¬ (q.1 ⊆ s ∧ s ⊆ q.2))

/-- Induced subcomplex: A is the set of faces of D contained in a vertex set W. -/
def IsInduced {V : Type} [DecidableEq V] (A D : Finset (Finset V)) : Prop :=
  ∃ W : Set V, ∀ s, s ∈ A ↔ s ∈ D ∧ ∀ v ∈ s, v ∈ W


/-- Oriented simplicial chains in chain degree n: formal integer combinations of faces with n vertices (reduced degree n-1). The sign of a vertex v in a face s is (-1) to the number of vertices of s smaller than v. Faces are oriented by the given linear order on vertices. -/
abbrev ChainNat {V : Type} [LinearOrder V] [DecidableEq V] (X : Finset (Finset V)) (n : ℕ) :=
  {s : Finset V // s ∈ X ∧ s.card = n} →₀ ℤ

/-- Oriented simplicial boundary: deleting v from a face s contributes with sign (-1) to the number of smaller vertices of s. Erased faces outside X contribute zero (for a simplicial complex X every erased face lies in X). -/
noncomputable def boundaryChain {V : Type} [LinearOrder V] [DecidableEq V] (X : Finset (Finset V)) (n : ℕ)
    (z : ChainNat X (n + 1)) : ChainNat X n :=
  z.sum fun s c => c • ∑ v ∈ s.1, if h : s.1.erase v ∈ X ∧ (s.1.erase v).card = n then
      (-1 : ℤ) ^ (s.1.filter (· < v)).card • Finsupp.single ⟨s.1.erase v, h.1, h.2⟩ (1 : ℤ)
    else 0

/-- Augmentation in chain degree 0: the sum of coefficients (only the empty face occurs). -/
def augChain {V : Type} [LinearOrder V] [DecidableEq V] (X : Finset (Finset V))
    (z : ChainNat X 0) : ℤ :=
  z.sum fun _ c => c

/-- Vanishing of reduced homology in reduced degree n-1 with integer coefficients: every cycle is a boundary (in degree 0, every augmentation-zero chain is a boundary). -/
def RedVanishNat {V : Type} [LinearOrder V] [DecidableEq V] (X : Finset (Finset V)) (n : ℕ) : Prop :=
  match n with
  | 0 => ∀ z : ChainNat X 0, augChain X z = 0 → ∃ w : ChainNat X 1, boundaryChain X 0 w = z
  | m + 1 => ∀ z : ChainNat X (m + 1), boundaryChain X m z = 0 →
      ∃ w : ChainNat X (m + 2), boundaryChain X (m + 1) w = z

/-- Inclusion of chains of G into chains of X (faces not in X are dropped). -/
noncomputable def embedChainNat {V : Type} [LinearOrder V] [DecidableEq V] (X G : Finset (Finset V)) (n : ℕ)
    (z : ChainNat G n) : ChainNat X n :=
  z.sum fun s c => if h : s.1 ∈ X then c • Finsupp.single ⟨s.1, h, s.2.2⟩ (1 : ℤ) else 0

/-- Vanishing of relative reduced homology in reduced degree n-1 for the pair (X, G): every relative cycle is a boundary modulo chains of G. -/
def RedRelVanishNat {V : Type} [LinearOrder V] [DecidableEq V] (X G : Finset (Finset V)) (n : ℕ) : Prop :=
  match n with
  | 0 => ∀ z : ChainNat X 0, augChain X z = 0 →
      ∃ w : ChainNat X 1, ∃ u : ChainNat G 0, z = boundaryChain X 0 w + embedChainNat X G 0 u
  | m + 1 => ∀ z : ChainNat X (m + 1), (∃ u : ChainNat G m, boundaryChain X m z = embedChainNat X G m u) →
      ∃ w : ChainNat X (m + 2), ∃ u : ChainNat G (m + 1),
        z = boundaryChain X (m + 1) w + embedChainNat X G (m + 1) u

/-- Cohen-Macaulayness by Reisner's criterion with the concrete reduced homology above: for every face s, reduced homology of link_D(s) vanishes in every reduced degree i = n-1 (n a natural number, so i ≥ -1) with i < dim link_D(s), equivalently (n : ℤ) ≤ cdim (link_D(s)). -/
def IsCM {V : Type} [LinearOrder V] [DecidableEq V] (D : Finset (Finset V)) : Prop :=
  ∀ s ∈ D, ∀ n : ℕ, (n : ℤ) ≤ cdim (linkOf D s) → RedVanishNat (linkOf D s) n

/-- Relative Cohen-Macaulayness by the relative Reisner criterion, with concrete relative reduced homology. -/
def IsRelCM {V : Type} [LinearOrder V] [DecidableEq V] (D G : Finset (Finset V)) : Prop :=
  ∀ s ∈ D, ∀ n : ℕ, (n : ℤ) ≤ cdim (linkOf D s) → RedRelVanishNat (linkOf D s) (linkOf G s) n

/-- Pure of integer dimension k: every facet has exactly k+1 vertices. For k+1 = 0 this is dimension -1, with no natural-number subtraction. -/
def IsPureZ {V : Type} [DecidableEq V] (D : Finset (Finset V)) (k : ℤ) : Prop :=
  ∀ F, IsFacet D F → (F.card : ℤ) = k + 1

/-- The set of vertices occurring in faces of D. -/
def vertsOf {V : Type} [DecidableEq V] (D : Finset (Finset V)) : Finset V :=
  D.biUnion id

/-- Transport of a family of faces along a vertex map. -/
def complexImage {V W : Type} [DecidableEq V] [DecidableEq W] (e : V → W)
    (D : Finset (Finset V)) : Finset (Finset W) :=
  D.image (fun s => s.image e)

/-- Cop is a copy of X under a vertex permutation fixing every vertex of A: faces of A are identified pointwise. -/
def IsCopyOf {V : Type} [DecidableEq V] (Cop X A : Finset (Finset V)) : Prop :=
  ∃ e : V ≃ V, complexImage e X = Cop ∧ ∀ v ∈ vertsOf A, e v = v

theorem exists_facet_ge {V : Type} [DecidableEq V] (D : Finset (Finset V)) (hD : IsComplex D)
    (s : Finset V) (hs : s ∈ D) : ∃ F, IsFacet D F ∧ s ⊆ F := by
  have hne : (D.filter (fun t => s ⊆ t)).Nonempty := by
    refine ⟨s, ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨hs, Finset.Subset.refl s⟩
  obtain ⟨F, hF, hFmax⟩ := Finset.exists_max_image _ (fun t : Finset V => t.card) hne
  simp only [Finset.mem_filter] at hF
  obtain ⟨hFD, hsF⟩ := hF
  refine ⟨F, ⟨hFD, ?_⟩, hsF⟩
  intro G hG hFG
  have hGS : G ∈ D.filter (fun t => s ⊆ t) := by
    simp only [Finset.mem_filter]
    exact ⟨hG, hsF.trans hFG⟩
  have hle := hFmax G hGS
  exact (Finset.eq_of_subset_of_card_le hFG hle).symm

theorem linkOf_union_of_not_mem {V : Type} [DecidableEq V] (D1 D2 : Finset (Finset V))
    (h1 : IsComplex D1) (h2 : IsComplex D2) (s : Finset V) (hs : s ∉ D2) :
    linkOf (D1 ∪ D2) s = linkOf D1 s := by
  ext t
  simp only [linkOf, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨ht | ht, hdisj, hts | hts⟩
    · exact ⟨ht, hdisj, hts⟩
    · exact absurd (h2 _ hts _ Finset.subset_union_right) hs
    · exact ⟨h1 _ hts _ Finset.subset_union_left, hdisj, hts⟩
    · exact absurd (h2 _ hts _ Finset.subset_union_right) hs
  · rintro ⟨ht, hdisj, hts⟩
    exact ⟨Or.inl ht, hdisj, Or.inl hts⟩

theorem linkOf_union_inter {V : Type} [DecidableEq V] (D1 D2 G : Finset (Finset V))
    (h1 : IsComplex D1) (h2 : IsComplex D2) (hG : G = D1 ∩ D2) (s : Finset V) :
    linkOf (D1 ∪ D2) s = linkOf D1 s ∪ linkOf D2 s ∧
      linkOf G s = linkOf D1 s ∩ linkOf D2 s := by
  constructor
  · ext t
    simp only [linkOf, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ht | ht, hdisj, hts | hts⟩
      · exact Or.inl ⟨ht, hdisj, hts⟩
      · exact Or.inr ⟨h2 _ hts _ Finset.subset_union_left, hdisj, hts⟩
      · exact Or.inl ⟨h1 _ hts _ Finset.subset_union_left, hdisj, hts⟩
      · exact Or.inr ⟨ht, hdisj, hts⟩
    · rintro (⟨ht, hdisj, hts⟩ | ⟨ht, hdisj, hts⟩)
      · exact ⟨Or.inl ht, hdisj, Or.inl hts⟩
      · exact ⟨Or.inr ht, hdisj, Or.inr hts⟩
  · ext t
    simp only [linkOf, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hG]
    tauto

theorem linkOf_facet_eq {V : Type} [DecidableEq V] (D : Finset (Finset V)) (s : Finset V)
    (hD : IsComplex D) (hf : IsFacet D s) : linkOf D s = {∅} := by
  ext t
  simp only [linkOf, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hdisj, hts⟩
    have hEq : t ∪ s = s := hf.2 _ hts Finset.subset_union_right
    ext x
    constructor
    · intro hx
      have hxs : x ∈ s := hEq ▸ Finset.mem_union_left s hx
      exact absurd hxs (Finset.disjoint_left.mp hdisj hx)
    · intro hx
      exact absurd hx (Finset.notMem_empty x)
  · intro ht
    subst ht
    exact ⟨hD s hf.1 ∅ (Finset.empty_subset s), by simp, by simpa using hf.1⟩

/-- The fourteen facets of the combinatorial closure of the relative complex Q in the paper. -/
def Qlist : Finset (Finset (Fin 10)) :=
  {{1,2,4,9}, {1,2,6,9}, {1,5,6,9}, {1,5,8,9}, {1,4,8,9}, {1,4,5,8}, {1,4,5,7},
   {4,5,7,8}, {1,2,5,6}, {0,1,2,5}, {0,2,5,6}, {0,1,2,3}, {1,2,3,4}, {1,3,4,7}}

/-- The five facets of the subcomplex A. -/
def Alist : Finset (Finset (Fin 10)) :=
  {{0,2,6}, {0,2,3}, {2,3,4}, {3,4,7}, {4,7,8}}

/-- Face set of the combinatorial closure of Q. -/
def ClQ : Finset (Finset (Fin 10)) := Qlist.biUnion Finset.powerset

/-- Face set of A. -/
def Afaces : Finset (Finset (Fin 10)) := Alist.biUnion Finset.powerset

/-- Face set of the relative complex Q (closure minus A), as printed in the paper. -/
def Qfaces : Finset (Finset (Fin 10)) := ClQ \ Afaces

theorem afaces_subset_clq : Afaces ⊆ ClQ := by
  intro s hs
  simp only [Afaces, ClQ, Finset.mem_biUnion, Finset.mem_powerset] at hs ⊢
  obtain ⟨G, hG, hsG⟩ := hs
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl
  · exact ⟨{0,2,5,6}, by simp [Qlist], hsG.trans (by simp [Finset.insert_subset_iff])⟩
  · exact ⟨{0,1,2,3}, by simp [Qlist], hsG.trans (by simp [Finset.insert_subset_iff])⟩
  · exact ⟨{1,2,3,4}, by simp [Qlist], hsG.trans (by simp [Finset.insert_subset_iff])⟩
  · exact ⟨{1,3,4,7}, by simp [Qlist], hsG.trans (by simp [Finset.insert_subset_iff])⟩
  · exact ⟨{4,5,7,8}, by simp [Qlist], hsG.trans (by simp [Finset.insert_subset_iff])⟩

theorem cardQlist : ∀ F ∈ Qlist, F.card = 4 := by
  intro F hF
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem cardAlist : ∀ G ∈ Alist, G.card = 3 := by
  intro G hG
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem qlistMemQfaces : ∀ F ∈ Qlist, F ∈ Qfaces := by
  intro F hF
  have hcard := cardQlist F hF
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨F, hF, Finset.Subset.refl F⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  have h1 := cardAlist G hG
  have h2 := Finset.card_le_card hsub
  omega

theorem facetCharQfaces : ∀ F : Finset (Fin 10),
    IsFacet Qfaces F ↔ F ∈ Qlist := by
  intro F
  constructor
  · intro hF
    obtain ⟨hFmem, hmax⟩ := hF
    simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
      at hFmem
    obtain ⟨⟨F', hF'list, hFF'⟩, -⟩ := hFmem
    have hF'mem := qlistMemQfaces F' hF'list
    have hEq := hmax F' hF'mem hFF'
    rw [← hEq]
    exact hF'list
  · intro hF
    refine ⟨qlistMemQfaces F hF, ?_⟩
    intro G hG hFG
    simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
      at hG
    obtain ⟨⟨G', hG'list, hGG'⟩, -⟩ := hG
    have hcardF := cardQlist F hF
    have hcardG' := cardQlist G' hG'list
    have hsub : F ⊆ G' := hFG.trans hGG'
    have hFG' : F = G' := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hGsub : G ⊆ F := by rw [hFG']; exact hGG'
    exact Finset.Subset.antisymm hGsub hFG


theorem qfact1 : ∀ F ∈ Qlist, ({4,8,9} : Finset (Fin 10)) ⊆ F → F = {1,4,8,9} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact2 : ∀ F ∈ Qlist, ({1,4,8} : Finset (Fin 10)) ⊆ F →
    F = {1,4,8,9} ∨ F = {1,4,5,8} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact3 : ∀ F ∈ Qlist, ({4,5} : Finset (Fin 10)) ⊆ F →
    F = {1,4,5,8} ∨ F = {1,4,5,7} ∨ F = {4,5,7,8} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact4 : ∀ F ∈ Qlist, ({5,7} : Finset (Fin 10)) ⊆ F →
    F = {1,4,5,7} ∨ F = {4,5,7,8} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact5 : ∀ F ∈ Qlist, ({4,5,7} : Finset (Fin 10)) ⊆ F →
    F = {1,4,5,7} ∨ F = {4,5,7,8} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact6 : ∀ F ∈ Qlist, ({2,6,9} : Finset (Fin 10)) ⊆ F → F = {1,2,6,9} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact7 : ∀ F ∈ Qlist, ({1,2,6} : Finset (Fin 10)) ⊆ F →
    F = {1,2,6,9} ∨ F = {1,2,5,6} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact8 : ∀ F ∈ Qlist, ({2,5} : Finset (Fin 10)) ⊆ F →
    F = {1,2,5,6} ∨ F = {0,1,2,5} ∨ F = {0,2,5,6} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact9 : ∀ F ∈ Qlist, ({0,5} : Finset (Fin 10)) ⊆ F →
    F = {0,1,2,5} ∨ F = {0,2,5,6} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qfact10 : ∀ F ∈ Qlist, ({0,2,5} : Finset (Fin 10)) ⊆ F →
    F = {0,1,2,5} ∨ F = {0,2,5,6} := by
  intro F hF hsub
  simp only [Qlist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem489 : ({4,8,9} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,4,8,9}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem148 : ({1,4,8} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,4,5,8}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem458 : ({4,5,8} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,4,5,8}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem45 : ({4,5} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,4,5,7}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem457 : ({4,5,7} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,4,5,7}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem57 : ({5,7} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,4,5,7}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem269 : ({2,6,9} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,2,6,9}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem126 : ({1,2,6} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,2,5,6}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem256 : ({2,5,6} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,2,5,6}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem25 : ({2,5} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{1,2,5,6}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem025 : ({0,2,5} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{0,1,2,5}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qmem05 : ({0,5} : Finset (Fin 10)) ∈ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  refine ⟨⟨{0,1,2,5}, by simp [Qlist], by simp [Finset.insert_subset_iff]⟩, ?_⟩
  rintro ⟨G, hG, hsub⟩
  simp only [Alist, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl|rfl|rfl|rfl|rfl <;> simp_all [Finset.insert_subset_iff]

theorem qnot48 : ({4,8} : Finset (Fin 10)) ∉ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  rintro ⟨-, h2⟩
  exact h2 ⟨{4,7,8}, by simp [Alist], by simp [Finset.insert_subset_iff]⟩

theorem qnot26 : ({2,6} : Finset (Fin 10)) ∉ Qfaces := by
  simp only [Qfaces, ClQ, Afaces, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  rintro ⟨-, h2⟩
  exact h2 ⟨{0,2,6}, by simp [Alist], by simp [Finset.insert_subset_iff]⟩

theorem inter148_489 : ({1,4,8} : Finset (Fin 10)) ∩ {4,8,9} = {4,8} := by
  ext x
  fin_cases x <;> simp

theorem inter148_458 : ({1,4,8} : Finset (Fin 10)) ∩ {4,5,8} = {4,8} := by
  ext x
  fin_cases x <;> simp

theorem inter126_269 : ({1,2,6} : Finset (Fin 10)) ∩ {2,6,9} = {2,6} := by
  ext x
  fin_cases x <;> simp

theorem inter126_256 : ({1,2,6} : Finset (Fin 10)) ∩ {2,5,6} = {2,6} := by
  ext x
  fin_cases x <;> simp

theorem inter45_57 : ({4,5} : Finset (Fin 10)) ∩ {5,7} = {5} := by
  ext x
  fin_cases x <;> simp

theorem inter25_05 : ({2,5} : Finset (Fin 10)) ∩ {0,5} = {5} := by
  ext x
  fin_cases x <;> simp

theorem ne1457_4578 : ({1,4,5,7} : Finset (Fin 10)) ≠ {4,5,7,8} := by
  intro h
  have h1 : (1 : Fin 10) ∈ ({4,5,7,8} : Finset (Fin 10)) := h ▸ (by simp)
  simp at h1

theorem ne0125_0256 : ({0,1,2,5} : Finset (Fin 10)) ≠ {0,2,5,6} := by
  intro h
  have h1 : (1 : Fin 10) ∈ ({0,2,5,6} : Finset (Fin 10)) := h ▸ (by simp)
  simp at h1

theorem ne1457_0125 : ({1,4,5,7} : Finset (Fin 10)) ≠ {0,1,2,5} := by
  intro h
  have h1 : (4 : Fin 10) ∈ ({0,1,2,5} : Finset (Fin 10)) := h ▸ (by simp)
  simp at h1

theorem ne1457_0256 : ({1,4,5,7} : Finset (Fin 10)) ≠ {0,2,5,6} := by
  intro h
  have h1 : (4 : Fin 10) ∈ ({0,2,5,6} : Finset (Fin 10)) := h ▸ (by simp)
  simp at h1

theorem ne4578_0125 : ({4,5,7,8} : Finset (Fin 10)) ≠ {0,1,2,5} := by
  intro h
  have h1 : (4 : Fin 10) ∈ ({0,1,2,5} : Finset (Fin 10)) := h ▸ (by simp)
  simp at h1

theorem ne4578_0256 : ({4,5,7,8} : Finset (Fin 10)) ≠ {0,2,5,6} := by
  intro h
  have h1 : (4 : Fin 10) ∈ ({0,2,5,6} : Finset (Fin 10)) := h ▸ (by simp)
  simp at h1

/-- The interval chase used in the proof that Q is not partitionable, abstracted over the faces and facets involved. -/
theorem chase {S : Finset (Finset (Fin 10) × Finset (Fin 10))}
    (hSsub : ∀ p ∈ S, p.1 ⊆ p.2)
    (hScov : ∀ s, s ∈ Qfaces ↔ ∃ p ∈ S, p.1 ⊆ s ∧ s ⊆ p.2)
    (hSdisj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ s, p.1 ⊆ s → s ⊆ p.2 → ¬ (q.1 ⊆ s ∧ s ⊆ q.2))
    (hSfacet : ∀ p ∈ S, IsFacet Qfaces p.2)
    {a b c e1 e2 t0 FA FB FC FD : Finset (Fin 10)}
    (ha : a ∈ Qfaces) (hb : b ∈ Qfaces)
    (he1 : e1 ∈ Qfaces) (he2 : e2 ∈ Qfaces) (ht0 : t0 ∈ Qfaces)
    (hbad : b ∩ c ∉ Qfaces) (hbad2 : b ∩ a = b ∩ c)
    (he1c : e1 ⊆ c) (he1t : e1 ⊆ t0) (he2t : e2 ⊆ t0)
    (htC : t0 ⊆ FC) (htD : t0 ⊆ FD) (hcB : c ⊆ FB) (hFCFD : FC ≠ FD)
    (h0 : ∀ F ∈ Qlist, a ⊆ F → F = FA)
    (h1 : ∀ F ∈ Qlist, b ⊆ F → F = FA ∨ F = FB)
    (h2 : ∀ F ∈ Qlist, e1 ⊆ F → F = FB ∨ F = FC ∨ F = FD)
    (h3 : ∀ F ∈ Qlist, e2 ⊆ F → F = FC ∨ F = FD)
    (h4 : ∀ F ∈ Qlist, t0 ⊆ F → F = FC ∨ F = FD) :
    (∃ p ∈ S, p.2 = FC ∧ p.1 ⊆ e1 ∩ e2 ∧ e1 ∩ e2 ⊆ p.2) ∨
    (∃ p ∈ S, p.2 = FD ∧ p.1 ⊆ e1 ∩ e2 ∧ e1 ∩ e2 ⊆ p.2) := by
  have huniq : ∀ {p q : Finset (Fin 10) × Finset (Fin 10)} {s : Finset (Fin 10)},
      p ∈ S → q ∈ S → p.1 ⊆ s → s ⊆ p.2 → q.1 ⊆ s → s ⊆ q.2 → p = q := by
    intro p q s hp hq hp1 hp2 hq1 hq2
    by_contra hne
    exact hSdisj p hp q hq hne s hp1 hp2 ⟨hq1, hq2⟩
  have htop : ∀ {p q : Finset (Fin 10) × Finset (Fin 10)},
      p ∈ S → q ∈ S → p.2 = q.2 → p = q := by
    intro p q hp hq hpq
    refine huniq hp hq (hSsub p hp) (Finset.Subset.refl _) ?_ ?_
    · intro x hx
      have hx2 := hSsub q hq hx
      rwa [← hpq] at hx2
    · intro x hx
      rwa [hpq] at hx
  have hex : ∀ s ∈ Qfaces, ∃ p ∈ S, p.1 ⊆ s ∧ s ⊆ p.2 := fun s hs => (hScov s).mp hs
  have hfacetlist : ∀ {p : Finset (Fin 10) × Finset (Fin 10)}, p ∈ S → p.2 ∈ Qlist :=
    by
      intro p hp
      exact (facetCharQfaces p.2).mp (hSfacet p hp)
  obtain ⟨pa, hpaS, hpa1, hpa2⟩ := hex a ha
  have hpaTop : pa.2 = FA := h0 pa.2 (hfacetlist hpaS) hpa2
  have hstep2 : ¬ (pa.1 ⊆ b ∧ b ⊆ pa.2) := by
    rintro ⟨hb1, hb2⟩
    have hmem : b ∩ a ∈ Qfaces :=
      (hScov _).mpr ⟨pa, hpaS, Finset.subset_inter hb1 hpa1,
        Finset.inter_subset_left.trans hb2⟩
    rw [hbad2] at hmem
    exact hbad hmem
  obtain ⟨pb, hpbS, hpb1, hpb2⟩ := hex b hb
  have hpbTopFB : pb.2 = FB := by
    rcases h1 pb.2 (hfacetlist hpbS) hpb2 with h | h
    · exfalso
      apply hstep2
      have hpeq : pb = pa := htop hpbS hpaS (by rw [h, hpaTop])
      subst hpeq
      exact ⟨hpb1, hpb2⟩
    · exact h
  have hstep5 : ¬ (pb.1 ⊆ e1 ∧ e1 ⊆ pb.2) := by
    rintro ⟨he1b1, -⟩
    have hcsub : c ⊆ pb.2 := by rw [hpbTopFB]; exact hcB
    have hbadmem : b ∩ c ∈ Qfaces :=
      (hScov _).mpr ⟨pb, hpbS, Finset.subset_inter hpb1 (he1b1.trans he1c),
        Finset.inter_subset_right.trans hcsub⟩
    exact hbad hbadmem
  obtain ⟨p1, hp1S, hp11, hp12⟩ := hex e1 he1
  obtain ⟨p2, hp2S, hp21, hp22⟩ := hex e2 he2
  have hp1top := h2 p1.2 (hfacetlist hp1S) hp12
  have hp2top := h3 p2.2 (hfacetlist hp2S) hp22
  have hp1ne : p1.2 ≠ FB := by
    intro h
    apply hstep5
    have hpeq : p1 = pb := htop hp1S hpbS (by rw [h, hpbTopFB])
    subst hpeq
    exact ⟨hp11, hp12⟩
  rcases hp1top with h | h | h
  · exact absurd h hp1ne
  · rcases hp2top with h2top | h2top
    · have hpeq : p1 = p2 := htop hp1S hp2S (by rw [h, h2top])
      subst hpeq
      exact Or.inl ⟨p1, hp1S, h, Finset.subset_inter hp11 hp21,
        Finset.inter_subset_left.trans hp12⟩
    · exfalso
      have ht_p1 : p1.1 ⊆ t0 ∧ t0 ⊆ p1.2 := ⟨hp11.trans he1t, by rw [h]; exact htC⟩
      have ht_p2 : p2.1 ⊆ t0 ∧ t0 ⊆ p2.2 := ⟨hp21.trans he2t, by rw [h2top]; exact htD⟩
      have hpeq : p1 = p2 := huniq hp1S hp2S ht_p1.1 ht_p1.2 ht_p2.1 ht_p2.2
      apply hFCFD
      rw [← h, ← h2top, hpeq]
  · rcases hp2top with h2top | h2top
    · exfalso
      have ht_p1 : p1.1 ⊆ t0 ∧ t0 ⊆ p1.2 := ⟨hp11.trans he1t, by rw [h]; exact htD⟩
      have ht_p2 : p2.1 ⊆ t0 ∧ t0 ⊆ p2.2 := ⟨hp21.trans he2t, by rw [h2top]; exact htC⟩
      have hpeq : p1 = p2 := huniq hp1S hp2S ht_p1.1 ht_p1.2 ht_p2.1 ht_p2.2
      apply hFCFD
      rw [← h, ← h2top, hpeq]
    · have hpeq : p1 = p2 := htop hp1S hp2S (by rw [h, h2top])
      subst hpeq
      exact Or.inr ⟨p1, hp1S, h, Finset.subset_inter hp11 hp21,
        Finset.inter_subset_left.trans hp12⟩



/-- Conjecture 1.1 (Partitionability Conjecture): every Cohen-Macaulay simplicial complex is partitionable. Cohen-Macaulayness is the concrete Reisner predicate IsCM (reduced homology of links, integer coefficients). -/
def claim_1 : Prop :=
  ∀ {V : Type} [LinearOrder V] [DecidableEq V] (D : Finset (Finset V)),
    IsComplex D → IsCM D → IsPartitionable D

/-- Theorem 2.1 (Reisner criterion): the paper states that this criterion will be taken as the definition of Cohen-Macaulayness, in absolute and in relative form, with i ranging over reduced degrees i ≥ -1 (written n = i+1 a natural number, the bound i < dim link rewritten as (n : ℤ) ≤ cdim link). This is the definition unfolding for the concrete homology predicates. -/
def claim_2 : Prop :=
  ∀ {V : Type} [LinearOrder V] [DecidableEq V] (D G : Finset (Finset V)),
    IsComplex D → IsComplex G → G ⊆ D →
    (IsCM D ↔ ∀ s ∈ D, ∀ n : ℕ, (n : ℤ) ≤ cdim (linkOf D s) → RedVanishNat (linkOf D s) n) ∧
    (IsRelCM D G ↔ ∀ s ∈ D, ∀ n : ℕ, (n : ℤ) ≤ cdim (linkOf D s) →
      RedRelVanishNat (linkOf D s) (linkOf G s) n)

theorem prove_claim_2 : claim_2 := by
  intro V _ _ D G _ _ _
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Lemma 2.2 (gluing lemma): two d-dimensional Cohen-Macaulay complexes, each containing a copy of a Cohen-Macaulay complex Gamma of dimension d or d-1 (integer dimension) as an induced subcomplex, glued by identifying the two copies of Gamma, give a Cohen-Macaulay complex. After identification Gamma is D1 ∩ D2 and the glued complex is D1 ∪ D2. -/
def claim_3 : Prop :=
  ∀ {V : Type} [LinearOrder V] [DecidableEq V] (D1 D2 G : Finset (Finset V)) (d : ℕ),
    IsComplex D1 → IsComplex D2 → IsComplex G →
    IsPureD D1 d → IsPureD D2 d →
    IsCM D1 → IsCM D2 → IsCM G →
    (IsPureZ G (d : ℤ) ∨ IsPureZ G ((d : ℤ) - 1)) →
    IsInduced G D1 → IsInduced G D2 →
    G = D1 ∩ D2 →
    IsCM (D1 ∪ D2)

/-- Proposition 2.3: the gluing lemma iterated over n complexes identified along a common induced Cohen-Macaulay subcomplex Gamma of dimension d-1 or d (integer dimension). -/
def claim_4 : Prop :=
  ∀ {V : Type} [LinearOrder V] [DecidableEq V] (n : ℕ)
    (D : Fin n → Finset (Finset V)) (G : Finset (Finset V)) (d : ℕ),
    (∀ i, IsComplex (D i)) → (∀ i, IsPureD (D i) d) → (∀ i, IsCM (D i)) →
    IsComplex G → IsCM G → (IsPureZ G (d : ℤ) ∨ IsPureZ G ((d : ℤ) - 1)) →
    (∀ i, IsInduced G (D i)) →
    (∀ i j, i ≠ j → D i ∩ D j = G) →
    IsCM (Finset.univ.biUnion D)

/-- Theorem 3.1 (glue): for a relative complex Q = (X, A) with X and A Cohen-Macaulay, A an induced subcomplex of X of codimension at most 1, and Q not partitionable, gluing N > k copies of X along A (k the number of faces of A) gives a Cohen-Macaulay non-partitionable complex C. Each copy is a genuine copy of X (a vertex permutation fixing A pointwise), is a complex, is Cohen-Macaulay, and contains A as an induced subcomplex; pairwise intersections are exactly A. -/
def claim_5 : Prop :=
  ∀ {V : Type} [LinearOrder V] [DecidableEq V]
    (X A C : Finset (Finset V)) (N k : ℕ) (copies : Fin N → Finset (Finset V)),
    IsComplex X → IsComplex A → A ⊆ X → IsInduced A X →
    IsCM X → IsCM A →
    (cdim A = cdim X ∨ cdim A + 1 = cdim X) →
    ¬ IsPartitionable (X \ A) → A.card = k → k < N →
    (∀ i, IsComplex (copies i)) → IsComplex C →
    (∀ i, IsCM (copies i)) → (∀ i, IsInduced A (copies i)) →
    (∀ i, IsCopyOf (copies i) X A) →
    (∀ i j, i ≠ j → copies i ∩ copies j = A) →
    C = Finset.univ.biUnion copies →
    IsCM C ∧ ¬ IsPartitionable C

/-- Theorem 3.3: the relative complex Q from the printed facet lists is not partitionable. -/
def claim_6 : Prop := ¬ IsPartitionable Qfaces

theorem prove_claim_6 : claim_6 := by
  intro hpart
  obtain ⟨S, hS1, -, hScov, hSdisj⟩ := hpart
  have hSfacet : ∀ p ∈ S, IsFacet Qfaces p.2 := fun p hp => (hS1 p hp).1
  have hSsub : ∀ p ∈ S, p.1 ⊆ p.2 := fun p hp => (hS1 p hp).2
  have key1 := chase hSsub hScov hSdisj hSfacet
    qmem489 qmem148 qmem45 qmem57 qmem457
    (by rw [inter148_458]; exact qnot48) (by rw [inter148_458, inter148_489])
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (by simp [Finset.insert_subset_iff])
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (by simp [Finset.insert_subset_iff]) ne1457_4578
    qfact1 qfact2 qfact3 qfact4 qfact5
  have key2 := chase hSsub hScov hSdisj hSfacet
    qmem269 qmem126 qmem25 qmem05 qmem025
    (by rw [inter126_256]; exact qnot26) (by rw [inter126_256, inter126_269])
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (by simp [Finset.insert_subset_iff])
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (by simp [Finset.insert_subset_iff]) ne0125_0256
    qfact6 qfact7 qfact8 qfact9 qfact10
  have h5of : ∀ {p q : Finset (Fin 10) × Finset (Fin 10)}, p ∈ S → q ∈ S →
      p.2 ≠ q.2 → p.1 ⊆ ({5} : Finset (Fin 10)) → ({5} : Finset (Fin 10)) ⊆ p.2 →
      q.1 ⊆ ({5} : Finset (Fin 10)) → ({5} : Finset (Fin 10)) ⊆ q.2 → False := by
    intro p q hp hq hpq hp1 hp2 hq1 hq2
    exact hSdisj p hp q hq (fun h => hpq (by rw [h])) {5} hp1 hp2 ⟨hq1, hq2⟩
  rcases key1 with ⟨p, hpS, hpTop, hp1, hp2⟩ | ⟨p, hpS, hpTop, hp1, hp2⟩ <;>
    rcases key2 with ⟨q, hqS, hqTop, hq1, hq2⟩ | ⟨q, hqS, hqTop, hq1, hq2⟩
  · rw [inter45_57] at hp1 hp2
    rw [inter25_05] at hq1 hq2
    exact h5of hpS hqS (by rw [hpTop, hqTop]; exact ne1457_0125) hp1 hp2 hq1 hq2
  · rw [inter45_57] at hp1 hp2
    rw [inter25_05] at hq1 hq2
    exact h5of hpS hqS (by rw [hpTop, hqTop]; exact ne1457_0256) hp1 hp2 hq1 hq2
  · rw [inter45_57] at hp1 hp2
    rw [inter25_05] at hq1 hq2
    exact h5of hpS hqS (by rw [hpTop, hqTop]; exact ne4578_0125) hp1 hp2 hq1 hq2
  · rw [inter45_57] at hp1 hp2
    rw [inter25_05] at hq1 hq2
    exact h5of hpS hqS (by rw [hpTop, hqTop]; exact ne4578_0256) hp1 hp2 hq1 hq2


/-- Theorem 3.4: the complex C25 obtained by gluing 25 copies of X = closure(Q) along A, as in Theorem 3.1 (N = 25 exceeds the 24 faces of A), is Cohen-Macaulay and non-partitionable. The printed Fin 10 example is transported to an arbitrary vertex type V by the bijection ι; each copy is a genuine copy of the transported X fixing A pointwise, a complex, Cohen-Macaulay, and contains the transported A as an induced subcomplex; pairwise intersections are exactly A. -/
def claim_7 : Prop :=
  ∀ {V : Type} [LinearOrder V] [DecidableEq V] (ι : Fin 10 ≃ V)
    (C : Finset (Finset V)) (copies : Fin 25 → Finset (Finset V)),
    IsComplex (complexImage ι ClQ) → IsComplex (complexImage ι Afaces) →
    IsInduced (complexImage ι Afaces) (complexImage ι ClQ) →
    IsCM (complexImage ι ClQ) → IsCM (complexImage ι Afaces) →
    (complexImage ι Afaces).card < 25 →
    ¬ IsPartitionable (complexImage ι Qfaces) →
    (∀ i, IsComplex (copies i)) → IsComplex C → (∀ i, IsCM (copies i)) →
    (∀ i, IsInduced (complexImage ι Afaces) (copies i)) →
    (∀ i, IsCopyOf (copies i) (complexImage ι ClQ) (complexImage ι Afaces)) →
    (∀ i j, i ≠ j → copies i ∩ copies j = complexImage ι Afaces) →
    C = Finset.univ.biUnion copies →
    IsCM C ∧ ¬ IsPartitionable C

/-- Theorem 3.5: the complex C3 obtained by gluing three copies of X = closure(Q) along A is Cohen-Macaulay and non-partitionable. Copies and transport are as in Theorem 3.4, with three copies; no extra restriction hypothesis is assumed. -/
def claim_8 : Prop :=
  ∀ {V : Type} [LinearOrder V] [DecidableEq V] (ι : Fin 10 ≃ V)
    (C : Finset (Finset V)) (copies : Fin 3 → Finset (Finset V)),
    IsComplex (complexImage ι ClQ) → IsComplex (complexImage ι Afaces) →
    IsInduced (complexImage ι Afaces) (complexImage ι ClQ) →
    IsCM (complexImage ι ClQ) → IsCM (complexImage ι Afaces) →
    ¬ IsPartitionable (complexImage ι Qfaces) →
    (∀ i, IsComplex (copies i)) → IsComplex C → (∀ i, IsCM (copies i)) →
    (∀ i, IsInduced (complexImage ι Afaces) (copies i)) →
    (∀ i, IsCopyOf (copies i) (complexImage ι ClQ) (complexImage ι Afaces)) →
    (∀ i j, i ≠ j → copies i ∩ copies j = complexImage ι Afaces) →
    C = Finset.univ.biUnion copies →
    IsCM C ∧ ¬ IsPartitionable C


/-- Proof step from Lemma 2.2: for a face outside the second complex, the link in the union equals the link in the first complex (equation link-union-int, first case). -/
def claim_9 : Prop :=
  ∀ {V : Type} [DecidableEq V] (D1 D2 : Finset (Finset V)),
    IsComplex D1 → IsComplex D2 → ∀ s, s ∉ D2 → linkOf (D1 ∪ D2) s = linkOf D1 s

theorem prove_claim_9 : claim_9 := by
  intro V _ D1 D2 h1 h2 s hs
  exact linkOf_union_of_not_mem D1 D2 h1 h2 s hs

/-- Proof step from Lemma 2.2: over the identified subcomplex, the link in the union is the union of the links and the link in the subcomplex is the meet of the links (equation link-union-int, second case). -/
def claim_10 : Prop :=
  ∀ {V : Type} [DecidableEq V] (D1 D2 G : Finset (Finset V)),
    IsComplex D1 → IsComplex D2 → G = D1 ∩ D2 → ∀ s ∈ G,
    linkOf (D1 ∪ D2) s = linkOf D1 s ∪ linkOf D2 s ∧
      linkOf G s = linkOf D1 s ∩ linkOf D2 s

theorem prove_claim_10 : claim_10 := by
  intro V _ D1 D2 G h1 h2 hG s _
  exact linkOf_union_inter D1 D2 G h1 h2 hG s

/-- Proof step from the preliminaries: the link of a facet is the trivial complex with only the empty face. -/
def claim_11 : Prop :=
  ∀ {V : Type} [DecidableEq V] (D : Finset (Finset V)) (s : Finset V),
    IsComplex D → IsFacet D s → linkOf D s = {∅}

theorem prove_claim_11 : claim_11 := by
  intro V _ D s hD hf
  exact linkOf_facet_eq D s hD hf

/-- Proof step used throughout Theorem 3.3: Boolean intervals are closed under taking faces between the bottom and a member, and under meet of two members. -/
def claim_12 : Prop :=
  ∀ {V : Type} [DecidableEq V] (R F s t : Finset V),
    R ⊆ s → s ⊆ F → R ⊆ t → t ⊆ F →
    (R ⊆ s ∩ t ∧ s ∩ t ⊆ F) ∧ ∀ u, R ⊆ u → u ⊆ s → u ⊆ F

theorem prove_claim_12 : claim_12 := by
  intro V _ R F s t hs1 hs2 ht1 ht2
  refine ⟨⟨Finset.subset_inter hs1 ht1, Finset.inter_subset_left.trans hs2⟩, ?_⟩
  intro u hu1 hu2
  exact hu2.trans hs2

/-- Proof step from Theorem 3.1 (pigeonhole): with fewer labelled faces of A than copies, two copies receive the same label. -/
def claim_13 : Prop :=
  ∀ (N : ℕ) (β : Type) [DecidableEq β] (s : Finset β) (f : Fin N → β),
    s.card < N → (∀ i, f i ∈ s) → ∃ i j, i ≠ j ∧ f i = f j

theorem prove_claim_13 : claim_13 := by
  intro N β _ s f hcard hf
  by_contra hcon
  push_neg at hcon
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin N)) := by
    intro i _ j _ hij
    by_contra hne
    exact hcon i j hne hij
  have hle := Finset.card_le_card_of_injOn f (fun i _ => hf i) hinj
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Proof step from Lemma 2.2: the Mayer-Vietoris vanishing consequence along the link union and meet. -/
def claim_14 : Prop :=
  ∀ {V : Type} [DecidableEq V] (H : Finset (Finset V) → ℤ → Prop)
    (MV : ∀ (X Y : Finset (Finset V)) (i : ℤ), H X i → H Y i → H (X ∩ Y) (i - 1) → H (X ∪ Y) i)
    (X Y : Finset (Finset V)) (i : ℤ),
    H X i → H Y i → H (X ∩ Y) (i - 1) → H (X ∪ Y) i

theorem prove_claim_14 : claim_14 := by
  intro V _ H MV X Y i h1 h2 h3
  exact MV X Y i h1 h2 h3

/-- Proof step from the preliminaries: in a pure d-dimensional complex, a face of the link of s together with s has at most d plus one vertices. -/
def claim_15 : Prop :=
  ∀ {V : Type} [DecidableEq V] (D : Finset (Finset V)) (d : ℕ) (s : Finset V),
    IsComplex D → IsPureD D d → s ∈ D → ∀ t ∈ linkOf D s, t.card + s.card ≤ d + 1

theorem prove_claim_15 : claim_15 := by
  intro V _ D d s hD hpure hs t ht
  simp only [linkOf, Finset.mem_filter] at ht
  obtain ⟨-, hdisj, hts⟩ := ht
  obtain ⟨F, hFfacet, hFsub⟩ := exists_facet_ge D hD _ hts
  have hcard := Finset.card_le_card hFsub
  rw [Finset.card_union_of_disjoint hdisj, hpure F hFfacet] at hcard
  exact hcard

/-- Remark 3.2: a subcomplex A of X is induced if and only if every minimal face of X minus A has dimension zero, encoded as cardinality one. -/
def claim_16 : Prop :=
  ∀ {V : Type} [DecidableEq V] (D A : Finset (Finset V)),
    IsComplex D → IsComplex A → A ⊆ D →
    (IsInduced A D ↔
      ∀ s ∈ D, s ∉ A → (∀ t ∈ D, t ∉ A → t ⊆ s → t = s) → s.card = 1)

theorem prove_claim_16 : claim_16 := by
  intro V _ D A hD hA hAD
  have hexmin : ∀ s ∈ D, s ∉ A → ∃ μ : Finset V, μ ⊆ s ∧ μ ∈ D ∧ μ ∉ A ∧
      ∀ t ∈ D, t ∉ A → t ⊆ μ → t = μ := by
    intro s hsD hsA
    have hne : (D.filter (fun t => t ∉ A ∧ t ⊆ s)).Nonempty := by
      refine ⟨s, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨hsD, hsA, Finset.Subset.refl s⟩
    obtain ⟨μ, hμ, hμmin⟩ := Finset.exists_min_image _ (fun t : Finset V => t.card) hne
    simp only [Finset.mem_filter] at hμ
    obtain ⟨hμD, hμA, hμs⟩ := hμ
    refine ⟨μ, hμs, hμD, hμA, ?_⟩
    intro t htD htA htμ
    have htS : t ∈ D.filter (fun t => t ∉ A ∧ t ⊆ s) := by
      simp only [Finset.mem_filter]
      exact ⟨htD, htA, htμ.trans hμs⟩
    have hle1 := hμmin t htS
    have hle2 := Finset.card_le_card htμ
    exact Finset.eq_of_subset_of_card_le htμ (by omega)
  constructor
  · rintro ⟨W, hW⟩
    intro s hsD hsA hmin
    by_contra hc1
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hsempty
      apply hsA
      rw [hsempty]
      exact (hW ∅).mpr ⟨hD s hsD ∅ (Finset.empty_subset s),
        fun v hv => (Finset.notMem_empty v hv).elim⟩
    obtain ⟨v, hvs, hvW⟩ : ∃ v ∈ s, v ∉ W := by
      by_contra hcon
      push_neg at hcon
      exact hsA ((hW s).mpr ⟨hsD, hcon⟩)
    have hsingD : ({v} : Finset V) ∈ D :=
      hD s hsD {v} (Finset.singleton_subset_iff.mpr hvs)
    have hsingA : ({v} : Finset V) ∉ A := by
      intro hmem
      exact hvW (((hW {v}).mp hmem).2 v (Finset.mem_singleton_self v))
    have heq := hmin {v} hsingD hsingA (Finset.singleton_subset_iff.mpr hvs)
    have hcard : ({v} : Finset V).card = s.card := by rw [heq]
    rw [Finset.card_singleton] at hcard
    have hpos : 0 < s.card := Finset.card_pos.mpr hne
    omega
  · intro hminprop
    refine ⟨{v | ({v} : Finset V) ∈ A}, ?_⟩
    intro s
    constructor
    · intro hsA
      exact ⟨hAD hsA, fun v hv => hA s hsA {v} (Finset.singleton_subset_iff.mpr hv)⟩
    · rintro ⟨hsD, hsW⟩
      by_contra hsA
      obtain ⟨μ, hμs, hμD, hμA, hμmin⟩ := hexmin s hsD hsA
      have hcard1 : μ.card = 1 := hminprop μ hμD hμA hμmin
      obtain ⟨v, hvμ⟩ := Finset.card_eq_one.mp hcard1
      have hvs : v ∈ s := hμs (by rw [hvμ]; exact Finset.mem_singleton_self v)
      have hvA : ({v} : Finset V) ∈ A := hsW v hvs
      rw [← hvμ] at hvA
      exact hμA hvA

/-- Proof step from Theorem 3.3: the facet containment table for the faces used in the interval chase over the printed facet list of Q. -/
def claim_17 : Prop :=
  (∀ F ∈ Qlist, ({4,8,9} : Finset (Fin 10)) ⊆ F → F = {1,4,8,9}) ∧
  (∀ F ∈ Qlist, ({1,4,8} : Finset (Fin 10)) ⊆ F → F = {1,4,8,9} ∨ F = {1,4,5,8}) ∧
  (∀ F ∈ Qlist, ({4,5} : Finset (Fin 10)) ⊆ F →
    F = {1,4,5,8} ∨ F = {1,4,5,7} ∨ F = {4,5,7,8}) ∧
  (∀ F ∈ Qlist, ({5,7} : Finset (Fin 10)) ⊆ F → F = {1,4,5,7} ∨ F = {4,5,7,8}) ∧
  (∀ F ∈ Qlist, ({4,5,7} : Finset (Fin 10)) ⊆ F → F = {1,4,5,7} ∨ F = {4,5,7,8}) ∧
  (∀ F ∈ Qlist, ({2,6,9} : Finset (Fin 10)) ⊆ F → F = {1,2,6,9}) ∧
  (∀ F ∈ Qlist, ({1,2,6} : Finset (Fin 10)) ⊆ F → F = {1,2,6,9} ∨ F = {1,2,5,6}) ∧
  (∀ F ∈ Qlist, ({2,5} : Finset (Fin 10)) ⊆ F →
    F = {1,2,5,6} ∨ F = {0,1,2,5} ∨ F = {0,2,5,6}) ∧
  (∀ F ∈ Qlist, ({0,5} : Finset (Fin 10)) ⊆ F → F = {0,1,2,5} ∨ F = {0,2,5,6}) ∧
  (∀ F ∈ Qlist, ({0,2,5} : Finset (Fin 10)) ⊆ F → F = {0,1,2,5} ∨ F = {0,2,5,6})

theorem prove_claim_17 : claim_17 :=
  ⟨qfact1, qfact2, qfact3, qfact4, qfact5, qfact6, qfact7, qfact8, qfact9, qfact10⟩

/-- Proof step from Theorem 3.3: the maximal faces of Q are exactly the fourteen printed facets. -/
def claim_18 : Prop := ∀ F : Finset (Fin 10), IsFacet Qfaces F ↔ F ∈ Qlist

theorem prove_claim_18 : claim_18 := facetCharQfaces

/-- The five facets of Example 2.6 with the printed vertex labels 1,2,3,4,5,6 (vertices are elements of Fin 7). -/
def Blist : Finset (Finset (Fin 7)) := {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}, {1, 5, 6}}

/-- Face set of that example. -/
def Bfaces : Finset (Finset (Fin 7)) := Blist.biUnion Finset.powerset

theorem cardBlist : ∀ F ∈ Blist, F.card = 3 := by
  intro F hF
  simp only [Blist, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem facetBlist : ∀ F ∈ Blist, IsFacet Bfaces F := by
  intro F hF
  refine ⟨?_, ?_⟩
  · simp only [Bfaces, Finset.mem_biUnion, Finset.mem_powerset]
    exact ⟨F, hF, Finset.Subset.refl F⟩
  · intro G hG hFG
    simp only [Bfaces, Finset.mem_biUnion, Finset.mem_powerset] at hG
    obtain ⟨G', hG'list, hGG'⟩ := hG
    have h1 := cardBlist F hF
    have h2 := cardBlist G' hG'list
    have hsub : F ⊆ G' := hFG.trans hGG'
    have hFG' : F = G' := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hGsub : G ⊆ F := by rw [hFG']; exact hGG'
    exact Finset.Subset.antisymm hGsub hFG

theorem facetBfacesChar : ∀ F : Finset (Fin 7), IsFacet Bfaces F → F ∈ Blist := by
  intro F hF
  have hFmem := hF.1
  simp only [Bfaces, Finset.mem_biUnion, Finset.mem_powerset] at hFmem
  obtain ⟨F', hF'list, hFF'⟩ := hFmem
  have hEq := hF.2 F' (facetBlist F' hF'list).1 hFF'
  rw [← hEq]
  exact hF'list

/-- Example 2.6 (partitionable part): the displayed five-facet complex is partitionable, with the decomposition printed in the paper. -/
def claim_19 : Prop := IsPartitionable Bfaces

theorem prove_claim_19 : claim_19 := by
  refine ⟨{((∅ : Finset (Fin 7)), {1, 5, 6}), ({2}, {1, 2, 3}), ({3}, {1, 3, 4}),
    ({4}, {1, 2, 4}), ({2, 3, 4}, {2, 3, 4})}, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact ⟨facetBlist _ (by simp [Blist]), Finset.empty_subset _⟩
    · exact ⟨facetBlist _ (by simp [Blist]), by simp [Finset.insert_subset_iff]⟩
    · exact ⟨facetBlist _ (by simp [Blist]), by simp [Finset.insert_subset_iff]⟩
    · exact ⟨facetBlist _ (by simp [Blist]), by simp [Finset.insert_subset_iff]⟩
    · exact ⟨facetBlist _ (by simp [Blist]), by simp [Finset.insert_subset_iff]⟩
  · intro G hG
    have hGlist := facetBfacesChar G hG
    simp only [Blist, Finset.mem_insert, Finset.mem_singleton] at hGlist
    rcases hGlist with rfl|rfl|rfl|rfl|rfl
    · exact ⟨({2}, {1, 2, 3}), by simp, rfl⟩
    · exact ⟨({4}, {1, 2, 4}), by simp, rfl⟩
    · exact ⟨({3}, {1, 3, 4}), by simp, rfl⟩
    · exact ⟨({2, 3, 4}, {2, 3, 4}), by simp, rfl⟩
    · exact ⟨(∅, {1, 5, 6}), by simp, rfl⟩
  · intro s
    constructor
    · intro hs
      simp only [Bfaces, Finset.mem_biUnion, Finset.mem_powerset] at hs
      obtain ⟨F', hF'list, hsF'⟩ := hs
      simp only [Blist, Finset.mem_insert, Finset.mem_singleton] at hF'list
      rcases hF'list with rfl|rfl|rfl|rfl|rfl
      · by_cases h1 : (2 : Fin 7) ∈ s
        · exact ⟨({2}, {1, 2, 3}), by simp, Finset.singleton_subset_iff.mpr h1, hsF'⟩
        · by_cases h2 : (3 : Fin 7) ∈ s
          · refine ⟨({3}, {1, 3, 4}), by simp, Finset.singleton_subset_iff.mpr h2, ?_⟩
            intro x hx
            have hx2 := hsF' hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl|rfl|rfl <;> simp_all
          · refine ⟨(∅, {1, 5, 6}), by simp, Finset.empty_subset _, ?_⟩
            intro x hx
            have hx2 := hsF' hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl|rfl|rfl <;> simp_all
      · by_cases h3 : (4 : Fin 7) ∈ s
        · exact ⟨({4}, {1, 2, 4}), by simp, Finset.singleton_subset_iff.mpr h3, hsF'⟩
        · by_cases h1 : (2 : Fin 7) ∈ s
          · refine ⟨({2}, {1, 2, 3}), by simp, Finset.singleton_subset_iff.mpr h1, ?_⟩
            intro x hx
            have hx2 := hsF' hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl|rfl|rfl <;> simp_all
          · refine ⟨(∅, {1, 5, 6}), by simp, Finset.empty_subset _, ?_⟩
            intro x hx
            have hx2 := hsF' hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl|rfl|rfl <;> simp_all
      · by_cases h2 : (3 : Fin 7) ∈ s
        · exact ⟨({3}, {1, 3, 4}), by simp, Finset.singleton_subset_iff.mpr h2, hsF'⟩
        · by_cases h3 : (4 : Fin 7) ∈ s
          · refine ⟨({4}, {1, 2, 4}), by simp, Finset.singleton_subset_iff.mpr h3, ?_⟩
            intro x hx
            have hx2 := hsF' hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl|rfl|rfl <;> simp_all
          · refine ⟨(∅, {1, 5, 6}), by simp, Finset.empty_subset _, ?_⟩
            intro x hx
            have hx2 := hsF' hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl|rfl|rfl <;> simp_all
      · by_cases h1 : (2 : Fin 7) ∈ s
        · by_cases h2 : (3 : Fin 7) ∈ s
          · by_cases h3 : (4 : Fin 7) ∈ s
            · refine ⟨({2, 3, 4}, {2, 3, 4}), by simp, ?_, hsF'⟩
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl
              · exact h1
              · exact h2
              · exact h3
            · refine ⟨({2}, {1, 2, 3}), by simp, Finset.singleton_subset_iff.mpr h1, ?_⟩
              intro x hx
              have hx2 := hsF' hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
              rcases hx2 with rfl|rfl|rfl <;> simp_all
          · by_cases h3 : (4 : Fin 7) ∈ s
            · refine ⟨({4}, {1, 2, 4}), by simp, Finset.singleton_subset_iff.mpr h3, ?_⟩
              intro x hx
              have hx2 := hsF' hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
              rcases hx2 with rfl|rfl|rfl <;> simp_all
            · refine ⟨({2}, {1, 2, 3}), by simp, Finset.singleton_subset_iff.mpr h1, ?_⟩
              intro x hx
              have hx2 := hsF' hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
              rcases hx2 with rfl|rfl|rfl <;> simp_all
        · by_cases h2 : (3 : Fin 7) ∈ s
          · refine ⟨({3}, {1, 3, 4}), by simp, Finset.singleton_subset_iff.mpr h2, ?_⟩
            intro x hx
            have hx2 := hsF' hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl|rfl|rfl <;> simp_all
          · by_cases h3 : (4 : Fin 7) ∈ s
            · refine ⟨({4}, {1, 2, 4}), by simp, Finset.singleton_subset_iff.mpr h3, ?_⟩
              intro x hx
              have hx2 := hsF' hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
              rcases hx2 with rfl|rfl|rfl <;> simp_all
            · refine ⟨(∅, {1, 5, 6}), by simp, Finset.empty_subset _, ?_⟩
              intro x hx
              have hx2 := hsF' hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
              rcases hx2 with rfl|rfl|rfl <;> simp_all
      · exact ⟨(∅, {1, 5, 6}), by simp, Finset.empty_subset _, hsF'⟩
    · rintro ⟨p, hp, -, hp2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Bfaces, Finset.mem_biUnion, Finset.mem_powerset]
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · exact ⟨{1, 5, 6}, by simp [Blist], hp2⟩
      · exact ⟨{1, 2, 3}, by simp [Blist], hp2⟩
      · exact ⟨{1, 3, 4}, by simp [Blist], hp2⟩
      · exact ⟨{1, 2, 4}, by simp [Blist], hp2⟩
      · exact ⟨{2, 3, 4}, by simp [Blist], hp2⟩
  · intro p hp q hq hpq s hp1 hp2 hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
      dsimp only at hp1 hp2 hqmem
    · exact hpq rfl
    · have hx := hqmem.1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hqmem.1 (show (3 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hqmem.1 (show (4 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hqmem.1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hp1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · exact hpq rfl
    · have hx := hp1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hqmem.1 (show (4 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hqmem.1 (show (4 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hp1 (show (3 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hqmem.1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · exact hpq rfl
    · have hx := hp1 (show (3 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hqmem.1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hp1 (show (4 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hp1 (show (4 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hqmem.1 (show (3 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · exact hpq rfl
    · have hx := hqmem.1 (show (3 : Fin 7) ∈ _ by simp)
      have hy := hp2 hx
      simp at hy
    · have hx := hp1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hp1 (show (4 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hp1 (show (2 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · have hx := hp1 (show (3 : Fin 7) ∈ _ by simp)
      have hy := hqmem.2 hx
      simp at hy
    · exact hpq rfl

end Audit.A2902
