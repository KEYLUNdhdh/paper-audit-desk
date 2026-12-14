import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513

open Classical

/-- Open neighborhood N(X) of a vertex subset X. -/
noncomputable def openNbSet {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, G.Adj x y)

/-- Closed neighborhood N[X] = X ∪ N(X) of a vertex subset X. -/
noncomputable def closedNbSet {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V :=
  X ∪ openNbSet G X

/-- Set N_2(v) of vertices at distance exactly 2 from v. -/
noncomputable def N2 {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun z => z ≠ v ∧ ¬ G.Adj v z ∧ ∃ u, G.Adj v u ∧ G.Adj u z)

/-- Inner-degree of u at v: |N(u) ∩ N(v)|. -/
noncomputable def innerDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset v).card

/-- Outer-degree of u at v: |N(u) ∩ N_2(v)|. -/
noncomputable def outerDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) : ℕ :=
  (G.neighborFinset u ∩ N2 G v).card

/-- Number of edges f_v between N[v] (equivalently N(v)) and N_2(v). -/
noncomputable def fv {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, outerDeg G v u

/-- Number of vertices q_v of degree < d in N_2(v). -/
noncomputable def qv {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (v : V) : ℕ :=
  ((N2 G v).filter (fun z => G.degree z < d)).card

/-- Number k_i of degree-i neighbors of v. -/
noncomputable def kdeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) : ℕ :=
  ((G.neighborFinset v).filter (fun u => G.degree u = i)).card

/-- Set N^*(v) of extending children of v. -/
noncomputable def extChildren {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun u => outerDeg G v u = 1)

/-- Set S_v \ {v} of extending grandchildren of v. -/
noncomputable def extGrandchildren {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  (N2 G v).filter (fun s => ∃ u ∈ extChildren G v, G.Adj u s)

/-- Unconfined vertex as defined in Section 2.3. -/
def IsUnconfined {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  (∃ u ∈ G.neighborFinset v, outerDeg G v u = 0) ∨
    ¬ G.IsIndepSet (extGrandchildren G v : Set V)

/-- Graph G / X obtained by contracting X into a single vertex (removing loops and parallel edges). -/
def contractGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    SimpleGraph (Option {x : V // x ∉ X}) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x.1 y.1
    | none, some y => ∃ x ∈ X, G.Adj x y.1
    | some x, none => ∃ y ∈ X, G.Adj y x.1
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact False.elim h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.irrefl h⟩

/-- Complete k-independent set A of k degree-(k+1) vertices sharing identical neighborhoods. -/
def IsCompleteKIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  1 ≤ k ∧ A.card = k ∧ (∀ v ∈ A, G.degree v = k + 1) ∧
    (∀ u ∈ A, ∀ v ∈ A, G.neighborFinset u = G.neighborFinset v)

/-- Two disjoint independent subsets A, B of equal positive size such that some MIS satisfies S ∩ (A ∪ B) = A or B. -/
def IsAltPair {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
    A.card = B.card ∧ 1 ≤ A.card ∧
    ∃ S : Finset V, G.IsNIndepSet G.indepNum S ∧ (S ∩ (A ∪ B) = A ∨ S ∩ (A ∪ B) = B)

/-- Graph G^\dagger obtained from G by removing A ∪ B ∪ (N(A) ∩ N(B)) and joining N(A) \ N[B] to N(B) \ N[A]. -/
noncomputable def daggerGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    SimpleGraph {x : V // x ∉ A ∪ B ∪ (openNbSet G A ∩ openNbSet G B)} where
  Adj x y :=
    G.Adj x.1 y.1 ∨
    (x.1 ∈ openNbSet G A \ closedNbSet G B ∧ y.1 ∈ openNbSet G B \ closedNbSet G A) ∨
    (y.1 ∈ openNbSet G A \ closedNbSet G B ∧ x.1 ∈ openNbSet G B \ closedNbSet G A)
  symm := ⟨by
    intro x y h
    rcases h with h | h | h
    · exact Or.inl (G.adj_symm h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact G.irrefl h
    · simp only [Finset.mem_sdiff, closedNbSet, Finset.mem_union] at hx1 hx2
      exact hx1.2 (Or.inr hx2.1)
    · simp only [Finset.mem_sdiff, closedNbSet, Finset.mem_union] at hx1 hx2
      exact hx1.2 (Or.inr hx2.1)⟩

/-- Bipartite graph with bipartition (V1, V2) where vertices in V1 have degree d1 and in V2 have degree d2. -/
def IsBipartiteRegular {W : Type*} [Fintype W] (H : SimpleGraph W) (d1 d2 : ℕ) : Prop :=
  ∃ V1 V2 : Set W, Disjoint V1 V2 ∧ V1 ∪ V2 = Set.univ ∧
    (∀ u v, H.Adj u v → (u ∈ V1 ∧ v ∈ V2) ∨ (u ∈ V2 ∧ v ∈ V1)) ∧
    (∀ v ∈ V1, H.degree v = d1) ∧ (∀ v ∈ V2, H.degree v = d2)

/-- G is isomorphic to the line graph of a finite d-regular simple graph. -/
def IsLineGraphOfRegular {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    H.IsRegularOfDegree d ∧ Nonempty (G ≃g H.lineGraph)

/-- G is isomorphic to the line graph of a finite (d1, d2)-bipartite simple graph. -/
def IsLineGraphOfBipartite {V : Type*} (G : SimpleGraph V) (d1 d2 : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    IsBipartiteRegular H d1 d2 ∧ Nonempty (G ≃g H.lineGraph)

/-- Reduced graph as in Definition 1. -/
def IsReduced {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (∀ v : V, ¬ IsUnconfined G v) ∧
  (∀ A : Finset V, ¬ IsCompleteKIndepSet G 1 A) ∧
  (∀ A : Finset V, ¬ IsCompleteKIndepSet G 2 A) ∧
  (∀ C : G.ConnectedComponent,
    ¬ IsLineGraphOfRegular (G.induce C.supp) 4 ∧
    ¬ IsLineGraphOfBipartite (G.induce C.supp) 4 5 ∧
    ¬ IsLineGraphOfRegular (G.induce C.supp) 5)

/-- Existence of a short edge in MIS-theta (theta in {6, 7, 8}). -/
def HasShortEdge {V : Type*} [Fintype V] (G : SimpleGraph V) (θ : ℕ) : Prop :=
  ∃ v v' : V, G.Adj v v' ∧
    if θ = 6 then
      ((G.degree v = 6 ∧ (G.degree v' = 5 ∨ G.degree v' = 6)) ∨
       (G.degree v' = 6 ∧ (G.degree v = 5 ∨ G.degree v = 6))) ∧
      3 ≤ (G.neighborFinset v ∩ G.neighborFinset v').card
    else
      G.degree v = θ ∧ G.degree v' = θ ∧
      4 ≤ (G.neighborFinset v ∩ G.neighborFinset v').card

/-- Optimal degree-6 vertex in MIS-6. -/
def IsOptimal6 {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  G.degree v = 6 ∧
    (kdeg G v 3 ≥ 1 ∨ kdeg G v 6 ≤ 3 ∨
     (kdeg G v 6 = 4 ∧ kdeg G v 5 ≤ 1) ∨
     (kdeg G v 6 = 4 ∧ kdeg G v 5 = 2 ∧ fv G v + (fv G v - (N2 G v).card) + qv G 6 v ≥ 17) ∨
     (kdeg G v 6 = 5 ∧ kdeg G v 4 = 1 ∧ fv G v + (fv G v - (N2 G v).card) + qv G 6 v ≥ 18) ∨
     (kdeg G v 6 = 5 ∧ kdeg G v 5 = 1 ∧ fv G v + (fv G v - (N2 G v).card) + qv G 6 v ≥ 19) ∨
     (kdeg G v 6 = 6 ∧ fv G v + (fv G v - (N2 G v).card) + qv G 6 v ≥ 22))

/-- Optimal degree-7 vertex in MIS-7. -/
def IsOptimal7 {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  G.degree v = 7 ∧
    ((extChildren G v).Nonempty ∨
     kdeg G v 7 ≤ 5 ∨
     (kdeg G v 7 = 6 ∧ fv G v + (fv G v - (N2 G v).card) ≥ 22 - 2 * kdeg G v 3 - kdeg G v 4) ∨
     (kdeg G v 7 = 7 ∧ fv G v + (fv G v - (N2 G v).card) ≥ 26))

/-- Optimal degree-8 vertex in MIS-8. -/
def IsOptimal8 {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  G.degree v = 8 ∧
    (kdeg G v 8 ≤ 7 ∨
     (kdeg G v 8 = 8 ∧ fv G v + (fv G v - (N2 G v).card) ≥ 36))

/-- Lemma 1: For an unconfined vertex v in graph G, alpha(G) = alpha(G - v). -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (v : V),
    IsUnconfined G v → G.indepNum = (G.induce ({v}ᶜ : Set V)).indepNum

/-- Lemma 2: For a complete k-independent set A, alpha(G) = alpha(G^*) + k. -/
def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ) (A : Finset V),
    IsCompleteKIndepSet G k A →
    G.indepNum =
      (if G.IsIndepSet (openNbSet G A : Set V)
       then (contractGraph G (closedNbSet G A)).indepNum
       else (G.induce ((closedNbSet G A : Set V)ᶜ)).indepNum) + k

/-- Lemma 5: Maximum of C(mu - (sum k_i a_i + c)) + C(mu - (sum k_i b_i + d)) over simplex equals vertex maximum. -/
def claim_3 : Prop :=
  ∀ (l : ℕ) (hl : 1 ≤ l) (τ p μ c d : ℝ) (a b : Fin l → ℝ),
    1 < τ → 0 ≤ p → 0 ≤ μ → (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
    IsGreatest
      { y : ℝ | ∃ k : Fin l → ℝ, (∀ i, 0 ≤ k i) ∧ (∑ i, k i) = p ∧
        y = τ ^ (μ - ((∑ i, k i * a i) + c)) + τ ^ (μ - ((∑ i, k i * b i) + d)) }
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩)
        (fun i : Fin l => τ ^ (μ - (p * a i + c)) + τ ^ (μ - (p * b i + d))))

/-- Lemma 6: For alt pair A, B in G, alpha(G) = alpha(G^\dagger) + |A|. -/
def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Finset V),
    IsAltPair G A B → G.indepNum = (daggerGraph G A B).indepNum + A.card

/-- Lemma 7: For an edge v v', alpha(G) = max { alpha(G - {v, v'}), alpha(G^\dagger) + 1 }. -/
def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (v v' : V),
    G.Adj v v' →
    G.indepNum = max (G.induce (({v, v'} : Set V)ᶜ)).indepNum
      ((daggerGraph G {v} {v'}).indepNum + 1)

/-- Lemma 8: Reduced graph of max degree theta in {6,7,8} with no short edges has an optimal vertex. -/
def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (θ : ℕ),
    (θ = 6 ∨ θ = 7 ∨ θ = 8) →
    IsReduced G → G.maxDegree = θ → ¬ HasShortEdge G θ →
    ∃ v : V,
      if θ = 6 then IsOptimal6 G v
      else if θ = 7 then IsOptimal7 G v
      else IsOptimal8 G v

/-- Lemma 16: Graph of max deg 6, min deg >= 3, inner-deg <= 2 at deg-6 vertices, not line graph of 4-regular, has an optimal deg-6 vertex. -/
def claim_7 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.maxDegree = 6 → 3 ≤ G.minDegree →
    (∀ v : V, G.degree v = 6 → ∀ u ∈ G.neighborFinset v, innerDeg G v u ≤ 2) →
    ¬ IsLineGraphOfRegular G 4 →
    ∃ v : V, IsOptimal6 G v

/-- Bridge-type vertex in an 8-regular graph (Section 9.3). -/
def IsBridgeType {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ (X : Finset V) (u1 u2 : V),
    X ⊆ G.neighborFinset v ∧ u1 ∈ X ∧ u2 ∈ G.neighborFinset v \ X ∧ G.Adj u1 u2 ∧
    (∀ a ∈ X, ∀ b ∈ G.neighborFinset v \ X, G.Adj a b → a = u1 ∧ b = u2) ∧
    (X.card = (G.neighborFinset v \ X).card ∨ (innerDeg G v u1 = 3 ∧ innerDeg G v u2 = 3))

/-- Semi-clique-type vertex in an 8-regular graph (Section 9.3). -/
def IsSemiCliqueType {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ X : Finset V,
    X ⊆ G.neighborFinset v ∧ X.card = 4 ∧ G.IsClique (X : Set V) ∧
    (∀ a ∈ X, ∀ b ∈ G.neighborFinset v \ X, ¬ G.Adj a b) ∧
    ∃ a ∈ G.neighborFinset v \ X, ∃ b ∈ G.neighborFinset v \ X, a ≠ b ∧ ¬ G.Adj a b

/-- Lemma 17: 7-regular graph with inner-deg <= 3, not line graph of (4,5)-bipartite, has v with f_v + (f_v - |N_2(v)|) >= 26. -/
def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsRegularOfDegree 7 →
    (∀ v : V, ∀ u ∈ G.neighborFinset v, innerDeg G v u ≤ 3) →
    ¬ IsLineGraphOfBipartite G 4 5 →
    ∃ v : V, fv G v + (fv G v - (N2 G v).card) ≥ 26

/-- Lemma 18: Reduced graph of max deg 7 with no short edges has at least one optimal vertex. -/
def claim_9 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsReduced G → G.maxDegree = 7 → ¬ HasShortEdge G 7 →
    ∃ v : V, IsOptimal7 G v

/-- Lemma 19: 8-regular graph with inner-deg <= 3 containing a bridge-type vertex has v with f_v + (f_v - |N_2(v)|) >= 36. -/
def claim_10 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsRegularOfDegree 8 →
    (∀ v : V, ∀ u ∈ G.neighborFinset v, innerDeg G v u ≤ 3) →
    (∃ v : V, IsBridgeType G v) →
    ∃ v : V, fv G v + (fv G v - (N2 G v).card) ≥ 36

/-- Lemma 21: 8-regular graph with inner-deg <= 3, not line graph of 5-regular, has v with f_v + (f_v - |N_2(v)|) >= 36. -/
def claim_11 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsRegularOfDegree 8 →
    (∀ v : V, ∀ u ∈ G.neighborFinset v, innerDeg G v u ≤ 3) →
    ¬ IsLineGraphOfRegular G 5 →
    ∃ v : V, fv G v + (fv G v - (N2 G v).card) ≥ 36

/-- Lemma 22: Reduced graph of max deg 8 with no short edges has at least one optimal vertex. -/
def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsReduced G → G.maxDegree = 8 → ¬ HasShortEdge G 8 →
    ∃ v : V, IsOptimal8 G v

/- ===================== PROOFS ===================== -/

lemma indepNum_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).indepNum ≤ G.indepNum := by
  obtain ⟨T, hT⟩ := (G.induce s).exists_isNIndepSet_indepNum
  have hcard : (T.map ⟨Subtype.val, Subtype.val_injective⟩).card = (G.induce s).indepNum := by
    rw [Finset.card_map, hT.card_eq]
  rw [← hcard]
  apply SimpleGraph.IsIndepSet.card_le_indepNum
  intro a ha b hb hab
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
  rcases ha with ⟨a', ha', rfl⟩
  rcases hb with ⟨b', hb', rfl⟩
  exact hT.isIndepSet ha' hb' (fun h => hab (congrArg Subtype.val h))

lemma le_indepNum_induce_of_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) (hsub : ∀ x ∈ I, x ∈ s) :
    I.card ≤ (G.induce s).indepNum := by
  let T : Finset s := I.attach.map ⟨fun x => ⟨x.1, hsub x.1 x.2⟩, by
    intro a b h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hTcard : T.card = I.card := by
    simp [T]
  rw [← hTcard]
  apply SimpleGraph.IsIndepSet.card_le_indepNum
  intro a ha b hb hab
  simp only [T, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
    Function.Embedding.coeFn_mk, true_and, Subtype.exists] at ha hb
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  exact hI hx hy (fun h => hab (Subtype.ext h))

lemma mem_N2_of_adj_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) {v u w : V}
    (hvu : G.Adj v u) (huw : G.Adj u w) (hwv : w ≠ v) (hnot : ¬ G.Adj v w) :
    w ∈ N2 G v := by
  simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hwv, hnot, u, hvu, huw⟩

theorem prove_claim_1 : claim_1 := by
  intro V _ G v hunconf
  apply le_antisymm _ (indepNum_induce_le G ({v}ᶜ : Set V))
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  by_cases hv : v ∈ I
  · have hswap : ∃ u ∈ G.neighborFinset v, ∀ w ∈ I, w ≠ v → ¬ G.Adj u w := by
      rcases hunconf with ⟨u, hu, hzero⟩ | hnotindep
      · refine ⟨u, hu, ?_⟩
        intro w hw hwv hadj
        have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        by_cases hvw : G.Adj v w
        · exact hI.isIndepSet hv hw (Ne.symm hwv) hvw
        · have hwN2 : w ∈ N2 G v := mem_N2_of_adj_neighbor G hvu hadj hwv hvw
          have hmem : w ∈ G.neighborFinset u ∩ N2 G v :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hadj, hwN2⟩
          have hpos : 0 < outerDeg G v u := Finset.card_pos.mpr ⟨w, hmem⟩
          omega
      · rw [SimpleGraph.IsIndepSet] at hnotindep
        simp only [Set.Pairwise, Finset.mem_coe, not_forall, Classical.not_imp, not_not] at hnotindep
        rcases hnotindep with ⟨s1, hs1, s2, hs2, hne, hadj12⟩
        have hnotboth : s1 ∉ I ∨ s2 ∉ I := by
          by_contra h
          push_neg at h
          exact hI.isIndepSet h.1 h.2 hne hadj12
        have hpick : ∃ s ∈ extGrandchildren G v, s ∉ I := by
          rcases hnotboth with h1 | h2
          · exact ⟨s1, hs1, h1⟩
          · exact ⟨s2, hs2, h2⟩
        rcases hpick with ⟨s, hs, hsI⟩
        simp only [extGrandchildren, Finset.mem_filter] at hs
        rcases hs with ⟨hsN2, u, huext, hus⟩
        simp only [extChildren, Finset.mem_filter] at huext
        rcases huext with ⟨hu, hout1⟩
        refine ⟨u, hu, ?_⟩
        intro w hw hwv hadj
        have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        by_cases hvw : G.Adj v w
        · exact hI.isIndepSet hv hw (Ne.symm hwv) hvw
        · have hwN2 : w ∈ N2 G v := mem_N2_of_adj_neighbor G hvu hadj hwv hvw
          have hs_mem : s ∈ G.neighborFinset u ∩ N2 G v :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u s).mpr hus, hsN2⟩
          have hw_mem : w ∈ G.neighborFinset u ∩ N2 G v :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hadj, hwN2⟩
          have hcard1 : (G.neighborFinset u ∩ N2 G v).card ≤ 1 := by
            simpa [outerDeg] using le_of_eq hout1
          have hws : w = s := (Finset.card_le_one_iff.mp hcard1) hw_mem hs_mem
          exact hsI (hws ▸ hw)
    rcases hswap with ⟨u, hu, huno⟩
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have huI : u ∉ I := fun h => hI.isIndepSet hv h (G.ne_of_adj hvu) hvu
    let I' : Finset V := insert u (I.erase v)
    have hI'card : I'.card = G.indepNum := by
      have hu_not : u ∉ I.erase v := fun h => huI (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hv]
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨v, hv⟩
      rw [← hI.card_eq]
      omega
    have hI'indep : G.IsIndepSet (I' : Set V) := by
      intro x hx y hy hxy
      simp only [I', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hx hy
      rcases hx with rfl | ⟨hxv, hxI⟩
      · rcases hy with rfl | ⟨hyv, hyI⟩
        · exact absurd rfl hxy
        · exact huno y hyI hyv
      · rcases hy with rfl | ⟨hyv, hyI⟩
        · exact fun h => huno x hxI hxv (G.adj_symm h)
        · exact hI.isIndepSet hxI hyI hxy
    have hI'sub : ∀ x ∈ I', x ∈ ({v}ᶜ : Set V) := by
      intro x hx
      simp only [I', Finset.mem_insert, Finset.mem_erase] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases hx with rfl | ⟨hxv, _⟩
      · exact (G.ne_of_adj hvu).symm
      · exact hxv
    rw [← hI'card]
    exact le_indepNum_induce_of_subset G ({v}ᶜ : Set V) I' hI'indep hI'sub
  · rw [← hI.card_eq]
    refine le_indepNum_induce_of_subset G ({v}ᶜ : Set V) I hI.isIndepSet ?_
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => hv (h ▸ hx)

lemma completeK_props {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {A : Finset V}
    (hA : IsCompleteKIndepSet G k A) :
    G.IsIndepSet (A : Set V) ∧ Disjoint A (openNbSet G A) ∧
    (openNbSet G A).card = k + 1 ∧
    (∀ a ∈ A, ∀ b ∈ openNbSet G A, G.Adj a b) ∧
    (∀ a ∈ A, G.neighborFinset a = openNbSet G A) := by
  rcases hA with ⟨hk, hAcard, hdeg, hsame⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hAne
  have hAindep : G.IsIndepSet (A : Set V) := by
    intro u hu v hv _ hadj
    have h1 : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr hadj
    rw [hsame u hu v hv] at h1
    exact G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp h1)
  have hdisj : Disjoint A (openNbSet G A) := by
    rw [Finset.disjoint_left]
    intro x hx hxb
    simp only [openNbSet, Finset.mem_filter] at hxb
    exact hxb.2.1 hx
  have hnb_eq : ∀ a ∈ A, G.neighborFinset a = openNbSet G A := by
    intro a ha
    ext y
    simp only [SimpleGraph.mem_neighborFinset, openNbSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      refine ⟨?_, a, ha, hadj⟩
      intro hyA
      exact hAindep ha hyA (G.ne_of_adj hadj) hadj
    · rintro ⟨_, x, hxA, hxy⟩
      have : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
      rw [hsame x hxA a ha] at this
      exact (SimpleGraph.mem_neighborFinset G a y).mp this
  have hBcard : (openNbSet G A).card = k + 1 := by
    rw [← hnb_eq v0 hv0]
    exact hdeg v0 hv0
  have hall : ∀ a ∈ A, ∀ b ∈ openNbSet G A, G.Adj a b := by
    intro a ha b hb
    rw [← hnb_eq a ha] at hb
    exact (SimpleGraph.mem_neighborFinset G a b).mp hb
  exact ⟨hAindep, hdisj, hBcard, hall, hnb_eq⟩

theorem prove_claim_2 : claim_2 := by
  intro V _ G k A hA
  obtain ⟨hAindep, hdisjAB, hBcard, hallAB, hnb_eq⟩ := completeK_props hA
  rcases hA with ⟨hk, hAcard, _, _⟩
  set B := openNbSet G A
  set NA := closedNbSet G A
  have hNA_eq : NA = A ∪ B := rfl
  have hno_out : ∀ a ∈ A, ∀ x, x ∉ NA → ¬ G.Adj a x := by
    intro a ha x hxNA hadj
    have hxB : x ∈ B := by
      rw [← hnb_eq a ha]
      exact (SimpleGraph.mem_neighborFinset G a x).mpr hadj
    exact hxNA (Finset.mem_union_right A hxB)
  split_ifs with hBindep
  · -- Case 1: B is independent, G* = contractGraph G NA
    apply le_antisymm
    · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      let I0 := I \ NA
      let I0' : Finset (Option {x : V // x ∉ NA}) :=
        I0.attach.map ⟨fun x => some ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, by
          intro a b h
          simp only [Option.some.injEq, Subtype.mk.injEq] at h
          exact Subtype.ext h⟩
      have hI0'card : I0'.card = I0.card := by simp [I0']
      have hI0'indep : (contractGraph G NA).IsIndepSet (I0' : Set _) := by
        intro p hp q hq hpq
        simp only [I0', Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
          Function.Embedding.coeFn_mk, true_and, Subtype.exists] at hp hq
        rcases hp with ⟨x, hx, rfl⟩
        rcases hq with ⟨y, hy, rfl⟩
        have hxy : x ≠ y := fun h => hpq (by subst h; rfl)
        exact hI.isIndepSet (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
      by_cases hBI : B ⊆ I
      · have hnone_not : (none : Option {x : V // x ∉ NA}) ∉ I0' := by
          simp [I0']
        have hI0'none : (contractGraph G NA).IsIndepSet ((insert none I0' : Finset _) : Set _) := by
          intro p hp q hq hpq
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
          rcases hp with rfl | hp
          · rcases hq with rfl | hq
            · exact absurd rfl hpq
            · simp only [I0', Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
                true_and, Subtype.exists] at hq
              rcases hq with ⟨y, hy, rfl⟩
              rintro ⟨z, hzNA, hzy⟩
              have hyI : y ∈ I := (Finset.mem_sdiff.mp hy).1
              have hyNA : y ∉ NA := (Finset.mem_sdiff.mp hy).2
              rcases Finset.mem_union.mp hzNA with hzA | hzB
              · exact hno_out z hzA y hyNA hzy
              · exact hI.isIndepSet (hBI hzB) hyI (fun h => hyNA (h ▸ hzNA)) hzy
          · rcases hq with rfl | hq
            · simp only [I0', Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
                true_and, Subtype.exists] at hp
              rcases hp with ⟨x, hx, rfl⟩
              rintro ⟨z, hzNA, hzx⟩
              have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
              have hxNA : x ∉ NA := (Finset.mem_sdiff.mp hx).2
              rcases Finset.mem_union.mp hzNA with hzA | hzB
              · exact hno_out z hzA x hxNA hzx
              · exact hI.isIndepSet (hBI hzB) hxI (fun h => hxNA (h ▸ hzNA)) hzx
            · exact hI0'indep hp hq hpq
        have hle : (insert none I0').card ≤ (contractGraph G NA).indepNum :=
          SimpleGraph.IsIndepSet.card_le_indepNum hI0'none
        rw [Finset.card_insert_of_notMem hnone_not, hI0'card] at hle
        have hIA : Disjoint I A := by
          rw [Finset.disjoint_left]
          intro a haI haA
          obtain ⟨b, hbB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          exact hI.isIndepSet haI (hBI hbB) (fun h => Finset.disjoint_left.mp hdisjAB haA (h ▸ hbB))
            (hallAB a haA b hbB)
        have hINA : I ∩ NA = B := by
          ext x
          simp only [Finset.mem_inter, hNA_eq, Finset.mem_union]
          constructor
          · rintro ⟨hxI, hxA | hxB⟩
            · exact absurd hxA (Finset.disjoint_left.mp hIA hxI)
            · exact hxB
          · intro hxB
            exact ⟨hBI hxB, Or.inr hxB⟩
        have hsplit : I.card = I0.card + (I ∩ NA).card :=
          (Finset.card_sdiff_add_card_inter I NA).symm
        rw [← hI.card_eq, hsplit, hINA, hBcard]
        omega
      · have hINA_le : (I ∩ NA).card ≤ k := by
          by_cases hIB_empty : (I ∩ B).Nonempty
          · rcases hIB_empty with ⟨b0, hb0⟩
            have hb0I : b0 ∈ I := (Finset.mem_inter.mp hb0).1
            have hb0B : b0 ∈ B := (Finset.mem_inter.mp hb0).2
            have hsubB : I ∩ NA ⊆ I ∩ B := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxI, hxNA⟩
              rcases Finset.mem_union.mp hxNA with hxA | hxB
              · exfalso
                exact hI.isIndepSet hxI hb0I
                  (fun h => Finset.disjoint_left.mp hdisjAB hxA (h ▸ hb0B))
                  (hallAB x hxA b0 hb0B)
              · exact Finset.mem_inter.mpr ⟨hxI, hxB⟩
            have hssub : I ∩ B ⊂ B := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.inter_subset_right, ?_⟩
              intro heq
              apply hBI
              rw [← heq]
              exact Finset.inter_subset_left
            have hlt : (I ∩ B).card < B.card := Finset.card_lt_card hssub
            have h1 : (I ∩ NA).card ≤ (I ∩ B).card := Finset.card_le_card hsubB
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hIB_empty
            have hsubA : I ∩ NA ⊆ A := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxI, hxNA⟩
              rcases Finset.mem_union.mp hxNA with hxA | hxB
              · exact hxA
              · exfalso
                have : x ∈ I ∩ B := Finset.mem_inter.mpr ⟨hxI, hxB⟩
                rw [hIB_empty] at this
                exact Finset.notMem_empty x this
            have := Finset.card_le_card hsubA
            omega
        have hle : I0.card ≤ (contractGraph G NA).indepNum := by
          rw [← hI0'card]
          exact SimpleGraph.IsIndepSet.card_le_indepNum hI0'indep
        have hsplit : I.card = I0.card + (I ∩ NA).card :=
          (Finset.card_sdiff_add_card_inter I NA).symm
        rw [← hI.card_eq, hsplit]
        omega
    · -- Lower bound: (contractGraph G NA).indepNum + k ≤ G.indepNum
      obtain ⟨J, hJ⟩ := (contractGraph G NA).exists_isNIndepSet_indepNum
      let Jval : Finset V := Finset.univ.filter (fun x => ∃ hx : x ∉ NA, some ⟨x, hx⟩ ∈ J)
      have hJval_sub : ∀ x ∈ Jval, x ∉ NA := by
        intro x hx
        simp only [Jval, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.1
      have hJval_indep : G.IsIndepSet (Jval : Set V) := by
        intro x hx y hy hxy
        simp only [Jval, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨hxNA, hxJ⟩
        rcases hy with ⟨hyNA, hyJ⟩
        have hne : (some ⟨x, hxNA⟩ : Option {z : V // z ∉ NA}) ≠ some ⟨y, hyNA⟩ := by
          intro h; apply hxy; simp at h; exact h
        exact hJ.isIndepSet hxJ hyJ hne
      by_cases hnone : (none : Option {z : V // z ∉ NA}) ∈ J
      · have hJval_card : Jval.card + 1 = J.card := by
          have hbij : Jval.card = (J.erase none).card := by
            refine Finset.card_bij (fun x hx => some ⟨x, hJval_sub x hx⟩) ?_ ?_ ?_
            · intro x hx
              simp only [Jval, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact Finset.mem_erase.mpr ⟨Option.some_ne_none _, hx.2⟩
            · intro x1 _ x2 _ h
              simp only [Option.some.injEq, Subtype.mk.injEq] at h
              exact h
            · rintro (_ | ⟨x, hxNA⟩) h
              · exfalso; exact (Finset.mem_erase.mp h).1 rfl
              · exact ⟨x, by simp [Jval, hxNA, (Finset.mem_erase.mp h).2], rfl⟩
          rw [hbij, Finset.card_erase_add_one hnone]
        have hdisjJB : Disjoint Jval B := by
          rw [Finset.disjoint_left]
          intro x hxJ hxB
          exact hJval_sub x hxJ (Finset.mem_union_right A hxB)
        have hJB_indep : G.IsIndepSet ((Jval ∪ B : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
          rcases hx with hxJ | hxB
          · rcases hy with hyJ | hyB
            · exact hJval_indep hxJ hyJ hxy
            · simp only [Jval, Finset.mem_filter, Finset.mem_univ, true_and] at hxJ
              rcases hxJ with ⟨hxNA, hxmem⟩
              intro hadj
              have hadj_c : (contractGraph G NA).Adj none (some ⟨x, hxNA⟩) :=
                ⟨y, Finset.mem_union_right A hyB, G.adj_symm hadj⟩
              exact hJ.isIndepSet hnone hxmem (Option.some_ne_none _).symm hadj_c
          · rcases hy with hyJ | hyB
            · simp only [Jval, Finset.mem_filter, Finset.mem_univ, true_and] at hyJ
              rcases hyJ with ⟨hyNA, hymem⟩
              intro hadj
              have hadj_c : (contractGraph G NA).Adj none (some ⟨y, hyNA⟩) :=
                ⟨x, Finset.mem_union_right A hxB, hadj⟩
              exact hJ.isIndepSet hnone hymem (Option.some_ne_none _).symm hadj_c
            · exact hBindep hxB hyB hxy
        have hle := SimpleGraph.IsIndepSet.card_le_indepNum hJB_indep
        rw [Finset.card_union_of_disjoint hdisjJB, hBcard] at hle
        rw [← hJ.card_eq]
        omega
      · have hJval_card : Jval.card = J.card := by
          refine Finset.card_bij (fun x hx => some ⟨x, hJval_sub x hx⟩) ?_ ?_ ?_
          · intro x hx
            simp only [Jval, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact hx.2
          · intro x1 _ x2 _ h
            simp only [Option.some.injEq, Subtype.mk.injEq] at h
            exact h
          · rintro (_ | ⟨x, hxNA⟩) h
            · exact absurd h hnone
            · exact ⟨x, by simp [Jval, hxNA, h], rfl⟩
        have hdisjJA : Disjoint Jval A := by
          rw [Finset.disjoint_left]
          intro x hxJ hxA
          exact hJval_sub x hxJ (Finset.mem_union_left B hxA)
        have hJA_indep : G.IsIndepSet ((Jval ∪ A : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
          rcases hx with hxJ | hxA
          · rcases hy with hyJ | hyA
            · exact hJval_indep hxJ hyJ hxy
            · exact fun h => hno_out y hyA x (hJval_sub x hxJ) (G.adj_symm h)
          · rcases hy with hyJ | hyA
            · exact fun h => hno_out x hxA y (hJval_sub y hyJ) h
            · exact hAindep hxA hyA hxy
        have hle := SimpleGraph.IsIndepSet.card_le_indepNum hJA_indep
        rw [Finset.card_union_of_disjoint hdisjJA, hJval_card, hJ.card_eq, hAcard] at hle
        exact hle
  · -- Case 2: B is NOT independent, G* = G - NA
    apply le_antisymm
    · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      have hINA_le : (I ∩ NA).card ≤ k := by
        by_cases hIB : (I ∩ B).Nonempty
        · rcases hIB with ⟨b0, hb0⟩
          have hb0I : b0 ∈ I := (Finset.mem_inter.mp hb0).1
          have hb0B : b0 ∈ B := (Finset.mem_inter.mp hb0).2
          have hsubB : I ∩ NA ⊆ I ∩ B := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxI, hxNA⟩
            rcases Finset.mem_union.mp hxNA with hxA | hxB
            · exfalso
              exact hI.isIndepSet hxI hb0I
                (fun h => Finset.disjoint_left.mp hdisjAB hxA (h ▸ hb0B))
                (hallAB x hxA b0 hb0B)
            · exact Finset.mem_inter.mpr ⟨hxI, hxB⟩
          have hnotBsub : ¬ B ⊆ I := by
            intro hsub
            apply hBindep
            intro x hx y hy hxy
            exact hI.isIndepSet (hsub hx) (hsub hy) hxy
          have hssub : I ∩ B ⊂ B := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_right, ?_⟩
            intro heq
            apply hnotBsub
            rw [← heq]
            exact Finset.inter_subset_left
          have hlt := Finset.card_lt_card hssub
          have hle := Finset.card_le_card hsubB
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hIB
          have hsubA : I ∩ NA ⊆ A := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxI, hxNA⟩
            rcases Finset.mem_union.mp hxNA with hxA | hxB
            · exact hxA
            · exfalso
              have : x ∈ I ∩ B := Finset.mem_inter.mpr ⟨hxI, hxB⟩
              rw [hIB] at this
              exact Finset.notMem_empty x this
          have := Finset.card_le_card hsubA
          omega
      have hI0 : (I \ NA).card ≤ (G.induce ((NA : Set V)ᶜ)).indepNum := by
        refine le_indepNum_induce_of_subset G ((NA : Set V)ᶜ) (I \ NA) ?_ ?_
        · intro x hx y hy hxy
          exact hI.isIndepSet (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
        · intro x hx
          exact (Finset.mem_sdiff.mp hx).2
      have hsplit := Finset.card_sdiff_add_card_inter I NA
      rw [← hI.card_eq]
      omega
    · obtain ⟨J, hJ⟩ := (G.induce ((NA : Set V)ᶜ)).exists_isNIndepSet_indepNum
      let Jval : Finset V := J.map ⟨Subtype.val, Subtype.val_injective⟩
      have hdisjJA : Disjoint Jval A := by
        rw [Finset.disjoint_left]
        intro x hxJ hxA
        simp only [Jval, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hxJ
        rcases hxJ with ⟨y, hyNA, _, rfl⟩
        exact hyNA (Finset.mem_union_left B hxA)
      have hJA_indep : G.IsIndepSet ((Jval ∪ A : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
        rcases hx with hxJ | hxA
        · rcases hy with hyJ | hyA
          · simp only [Jval, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hxJ hyJ
            rcases hxJ with ⟨x', hx', hxmem, rfl⟩
            rcases hyJ with ⟨y', hy', hymem, rfl⟩
            exact hJ.isIndepSet hxmem hymem (fun h => hxy (congrArg Subtype.val h))
          · simp only [Jval, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hxJ
            rcases hxJ with ⟨x', hx', _, rfl⟩
            exact fun h => hno_out y hyA x' hx' (G.adj_symm h)
        · rcases hy with hyJ | hyA
          · simp only [Jval, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hyJ
            rcases hyJ with ⟨y', hy', _, rfl⟩
            exact fun h => hno_out x hxA y' hy' h
          · exact hAindep hxA hyA hxy
      have hle := SimpleGraph.IsIndepSet.card_le_indepNum hJA_indep
      rw [Finset.card_union_of_disjoint hdisjJA, Finset.card_map, hJ.card_eq, hAcard] at hle
      exact hle

theorem prove_claim_3 : claim_3 := by
  intro l hl τ p μ c d a b hτ hp hμ ha hb
  have hne : (Finset.univ : Finset (Fin l)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩
  set f : Fin l → ℝ := fun i => τ ^ (μ - (p * a i + c)) + τ ^ (μ - (p * b i + d))
  set M := Finset.univ.sup' hne f
  constructor
  · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' hne f
    refine ⟨fun i => if i = i0 then p else 0, ?_, ?_, ?_⟩
    · intro i; dsimp; split_ifs <;> linarith
    · simp
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hi0
  · rintro y ⟨k, hk0, hksum, rfl⟩
    have hτpos : 0 < τ := by linarith
    by_cases hp0 : p = 0
    · subst hp0
      have hkzero : ∀ i, k i = 0 := by
        intro i
        by_contra hne0
        have hpos : 0 < k i := lt_of_le_of_ne (hk0 i) (Ne.symm hne0)
        have hsum_pos : 0 < ∑ j : Fin l, k j :=
          Finset.sum_pos' (fun j _ => hk0 j) ⟨i, Finset.mem_univ i, hpos⟩
        linarith
      have h0 : Fin l := ⟨0, hl⟩
      have hleM : f h0 ≤ M := Finset.le_sup' f (Finset.mem_univ h0)
      have heq : τ ^ (μ - ((∑ i, k i * a i) + c)) + τ ^ (μ - ((∑ i, k i * b i) + d)) = f h0 := by
        simp [f, hkzero]
      linarith
    · have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      let w : Fin l → ℝ := fun i => k i / p
      have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin l)), 0 ≤ w i :=
        fun i _ => div_nonneg (hk0 i) hp
      have hwsum : ∑ i ∈ (Finset.univ : Finset (Fin l)), w i = 1 := by
        simp only [w, ← Finset.sum_div, hksum, div_self hp0]
      have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => τ ^ x) := convexOn_rpow_left hτpos
      have h1 : τ ^ (μ - ((∑ i, k i * a i) + c)) ≤ ∑ i, w i * τ ^ (μ - (p * a i + c)) := by
        have heq : μ - ((∑ i, k i * a i) + c) = ∑ i, w i * (μ - (p * a i + c)) := by
          have hmul : ∀ i, w i * (μ - (p * a i + c)) = w i * (μ - c) - k i * a i := by
            intro i
            simp only [w]
            field_simp [hp0]
            ring
          simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
          ring
        rw [heq]
        simpa [smul_eq_mul] using
          hconv.map_sum_le hw0 hwsum (fun i _ => Set.mem_univ (μ - (p * a i + c)))
      have h2 : τ ^ (μ - ((∑ i, k i * b i) + d)) ≤ ∑ i, w i * τ ^ (μ - (p * b i + d)) := by
        have heq : μ - ((∑ i, k i * b i) + d) = ∑ i, w i * (μ - (p * b i + d)) := by
          have hmul : ∀ i, w i * (μ - (p * b i + d)) = w i * (μ - d) - k i * b i := by
            intro i
            simp only [w]
            field_simp [hp0]
            ring
          simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
          ring
        rw [heq]
        simpa [smul_eq_mul] using
          hconv.map_sum_le hw0 hwsum (fun i _ => Set.mem_univ (μ - (p * b i + d)))
      have h3 : (∑ i, w i * τ ^ (μ - (p * a i + c))) + (∑ i, w i * τ ^ (μ - (p * b i + d))) ≤ M := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i, (w i * τ ^ (μ - (p * a i + c)) + w i * τ ^ (μ - (p * b i + d)))
            = ∑ i, w i * f i := by
              congr 1; ext i; simp only [f]; ring
          _ ≤ ∑ i, w i * M := by
              apply Finset.sum_le_sum
              intro i _
              exact mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ i))
                (hw0 i (Finset.mem_univ i))
          _ = M := by rw [← Finset.sum_mul, hwsum, one_mul]
      linarith

lemma dagger_indepNum_le {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (hAindep : G.IsIndepSet (A : Set V)) (hBindep : G.IsIndepSet (B : Set V))
    (hcard : A.card = B.card) :
    (daggerGraph G A B).indepNum + A.card ≤ G.indepNum := by
  set D := A ∪ B ∪ (openNbSet G A ∩ openNbSet G B)
  obtain ⟨J, hJ⟩ := (daggerGraph G A B).exists_isNIndepSet_indepNum
  let Jval : Finset V := J.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJval_notD : ∀ x ∈ Jval, x ∉ D := by
    intro x hx
    simp only [Jval, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hx
    rcases hx with ⟨y, hy, _, rfl⟩
    exact hy
  have hJval_indep : G.IsIndepSet (Jval : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Jval, Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    exact hJ.isIndepSet hx' hy' (fun h => hxy (congrArg Subtype.val h)) (Or.inl hadj)
  have hnotboth : ¬ ((∃ x ∈ Jval, x ∈ openNbSet G A \ closedNbSet G B) ∧
      (∃ y ∈ Jval, y ∈ openNbSet G B \ closedNbSet G A)) := by
    rintro ⟨⟨x, hxJ, hxAB⟩, ⟨y, hyJ, hyBA⟩⟩
    simp only [Jval, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hxJ hyJ
    rcases hxJ with ⟨x', hx', hxmem, rfl⟩
    rcases hyJ with ⟨y', hy', hymem, rfl⟩
    have hxy : (⟨x', hx'⟩ : {z : V // z ∉ D}) ≠ ⟨y', hy'⟩ := by
      intro h
      have heq : x' = y' := congrArg Subtype.val h
      subst heq
      simp only [Finset.mem_sdiff, closedNbSet, Finset.mem_union] at hxAB hyBA
      exact hxAB.2 (Or.inr hyBA.1)
    exact hJ.isIndepSet hxmem hymem hxy (Or.inr (Or.inl ⟨hxAB, hyBA⟩))
  by_cases hA_nb : ∃ x ∈ Jval, x ∈ openNbSet G A \ closedNbSet G B
  · have hnoB : ∀ y ∈ Jval, y ∉ openNbSet G B \ closedNbSet G A := by
      intro y hy hmem
      exact hnotboth ⟨hA_nb, y, hy, hmem⟩
    have hdisjJB : Disjoint Jval B := by
      rw [Finset.disjoint_left]
      intro x hxJ hxB
      exact hJval_notD x hxJ (Finset.mem_union_left _ (Finset.mem_union_right _ hxB))
    have hJB_indep : G.IsIndepSet ((Jval ∪ B : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      rcases hx with hxJ | hxB
      · rcases hy with hyJ | hyB
        · exact hJval_indep hxJ hyJ hxy
        · intro hadj
          have hx_notD := hJval_notD x hxJ
          have hx_notA : x ∉ A := fun h => hx_notD (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hx_notB : x ∉ B := fun h => hx_notD (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hx_nbB : x ∈ openNbSet G B := by
            simp only [openNbSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx_notB, y, hyB, G.adj_symm hadj⟩
          have hx_notnbA : x ∉ openNbSet G A := fun h =>
            hx_notD (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hx_nbB⟩))
          exact hnoB x hxJ (Finset.mem_sdiff.mpr ⟨hx_nbB, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hx_notA h1
            · exact hx_notnbA h2⟩)
      · rcases hy with hyJ | hyB
        · intro hadj
          have hy_notD := hJval_notD y hyJ
          have hy_notA : y ∉ A := fun h => hy_notD (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hy_notB : y ∉ B := fun h => hy_notD (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hy_nbB : y ∈ openNbSet G B := by
            simp only [openNbSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hy_notB, x, hxB, hadj⟩
          have hy_notnbA : y ∉ openNbSet G A := fun h =>
            hy_notD (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hy_nbB⟩))
          exact hnoB y hyJ (Finset.mem_sdiff.mpr ⟨hy_nbB, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hy_notA h1
            · exact hy_notnbA h2⟩)
        · exact hBindep hxB hyB hxy
    have hle := SimpleGraph.IsIndepSet.card_le_indepNum hJB_indep
    rw [Finset.card_union_of_disjoint hdisjJB, Finset.card_map, hJ.card_eq, ← hcard] at hle
    exact hle
  · push_neg at hA_nb
    have hdisjJA : Disjoint Jval A := by
      rw [Finset.disjoint_left]
      intro x hxJ hxA
      exact hJval_notD x hxJ (Finset.mem_union_left _ (Finset.mem_union_left _ hxA))
    have hJA_indep : G.IsIndepSet ((Jval ∪ A : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      rcases hx with hxJ | hxA
      · rcases hy with hyJ | hyA
        · exact hJval_indep hxJ hyJ hxy
        · intro hadj
          have hx_notD := hJval_notD x hxJ
          have hx_notA : x ∉ A := fun h => hx_notD (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hx_notB : x ∉ B := fun h => hx_notD (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hx_nbA : x ∈ openNbSet G A := by
            simp only [openNbSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx_notA, y, hyA, G.adj_symm hadj⟩
          have hx_notnbB : x ∉ openNbSet G B := fun h =>
            hx_notD (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx_nbA, h⟩))
          exact hA_nb x hxJ (Finset.mem_sdiff.mpr ⟨hx_nbA, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hx_notB h1
            · exact hx_notnbB h2⟩)
      · rcases hy with hyJ | hyA
        · intro hadj
          have hy_notD := hJval_notD y hyJ
          have hy_notA : y ∉ A := fun h => hy_notD (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hy_notB : y ∉ B := fun h => hy_notD (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hy_nbA : y ∈ openNbSet G A := by
            simp only [openNbSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hy_notA, x, hxA, hadj⟩
          have hy_notnbB : y ∉ openNbSet G B := fun h =>
            hy_notD (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy_nbA, h⟩))
          exact hA_nb y hyJ (Finset.mem_sdiff.mpr ⟨hy_nbA, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hy_notB h1
            · exact hy_notnbB h2⟩)
        · exact hAindep hxA hyA hxy
    have hle := SimpleGraph.IsIndepSet.card_le_indepNum hJA_indep
    rw [Finset.card_union_of_disjoint hdisjJA, Finset.card_map, hJ.card_eq] at hle
    exact hle

lemma indepNum_le_dagger_of_mem_side {V : Type*} [Fintype V] (G : SimpleGraph V) (A B S : Finset V)
    (hdisj : Disjoint A B) (hS : G.IsNIndepSet G.indepNum S) (hSA : S ∩ (A ∪ B) = A) :
    G.indepNum ≤ (daggerGraph G A B).indepNum + A.card := by
  set D := A ∪ B ∪ (openNbSet G A ∩ openNbSet G B)
  have hAsubS : A ⊆ S := by
    rw [← hSA]
    exact Finset.inter_subset_left
  have hS_no_nbA : ∀ x ∈ S \ A, x ∉ openNbSet G A := by
    intro x hx hnb
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    simp only [openNbSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnb
    rcases hnb with ⟨hxA, a, haA, hax⟩
    exact hS.isIndepSet (hAsubS haA) hxS (fun h => hxA (h ▸ haA)) hax
  have hS_notD : ∀ x ∈ S \ A, x ∉ D := by
    intro x hx hD
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    rcases Finset.mem_union.mp hD with hAB | hnb
    · rcases Finset.mem_union.mp hAB with hxA' | hxB
      · exact hxA hxA'
      · have : x ∈ S ∩ (A ∪ B) := Finset.mem_inter.mpr ⟨hxS, Finset.mem_union_right A hxB⟩
        rw [hSA] at this
        exact hxA this
    · exact hS_no_nbA x hx (Finset.mem_inter.mp hnb).1
  let T : Finset {x : V // x ∉ D} :=
    (S \ A).attach.map ⟨fun x => ⟨x.1, hS_notD x.1 x.2⟩, by
      intro a b h; exact Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hTindep : (daggerGraph G A B).IsIndepSet (T : Set _) := by
    intro p hp q hq hpq hadj
    simp only [T, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      Function.Embedding.coeFn_mk, true_and, Subtype.exists] at hp hq
    rcases hp with ⟨x, hx, rfl⟩
    rcases hq with ⟨y, hy, rfl⟩
    rcases hadj with hG | ⟨hxAB, _⟩ | ⟨hyAB, _⟩
    · exact hS.isIndepSet (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
        (fun h => hpq (Subtype.ext h)) hG
    · exact hS_no_nbA x hx (Finset.mem_sdiff.mp hxAB).1
    · exact hS_no_nbA y hy (Finset.mem_sdiff.mp hyAB).1
  have hle := SimpleGraph.IsIndepSet.card_le_indepNum hTindep
  have hTcard : T.card = (S \ A).card := by simp [T]
  rw [hTcard, Finset.card_sdiff_of_subset hAsubS, hS.card_eq] at hle
  have hAle : A.card ≤ G.indepNum := by
    rw [← hS.card_eq]
    exact Finset.card_le_card hAsubS
  omega

theorem prove_claim_4 : claim_4 := by
  intro V _ G A B hAB
  rcases hAB with ⟨hdisj, hAindep, hBindep, hcard, _, S, hS, hSide⟩
  apply le_antisymm _ (dagger_indepNum_le G A B hAindep hBindep hcard)
  rcases hSide with hSA | hSB
  · exact indepNum_le_dagger_of_mem_side G A B S hdisj hS hSA
  · have hswap : (daggerGraph G B A).indepNum = (daggerGraph G A B).indepNum := by
      let e : daggerGraph G B A ≃g daggerGraph G A B :=
        { toFun := fun x => ⟨x.1, by
            intro h
            apply x.2
            simpa [Finset.union_comm, Finset.inter_comm] using h⟩
          invFun := fun x => ⟨x.1, by
            intro h
            apply x.2
            simpa [Finset.union_comm, Finset.inter_comm] using h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            intro x y
            simp only [daggerGraph]
            tauto }
      have h1 : (daggerGraph G B A).indepNum ≤ (daggerGraph G A B).indepNum := by
        obtain ⟨I, hI⟩ := (daggerGraph G B A).exists_isNIndepSet_indepNum
        rw [← hI.card_eq]
        have hcardmap : (I.map e.toEquiv.toEmbedding).card = I.card := Finset.card_map _
        rw [← hcardmap]
        apply SimpleGraph.IsIndepSet.card_le_indepNum
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at ha hb
        rcases ha with ⟨a', ha', rfl⟩
        rcases hb with ⟨b', hb', rfl⟩
        change ¬ (daggerGraph G A B).Adj (e a') (e b')
        rw [e.map_rel_iff]
        exact hI.isIndepSet ha' hb' (fun h => hab (congrArg e h))
      have h2 : (daggerGraph G A B).indepNum ≤ (daggerGraph G B A).indepNum := by
        obtain ⟨I, hI⟩ := (daggerGraph G A B).exists_isNIndepSet_indepNum
        rw [← hI.card_eq]
        have hcardmap : (I.map e.symm.toEquiv.toEmbedding).card = I.card := Finset.card_map _
        rw [← hcardmap]
        apply SimpleGraph.IsIndepSet.card_le_indepNum
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at ha hb
        rcases ha with ⟨a', ha', rfl⟩
        rcases hb with ⟨b', hb', rfl⟩
        change ¬ (daggerGraph G B A).Adj (e.symm a') (e.symm b')
        rw [e.symm.map_rel_iff]
        exact hI.isIndepSet ha' hb' (fun h => hab (congrArg e.symm h))
      exact le_antisymm h1 h2
    have hSB' : S ∩ (B ∪ A) = B := by simpa [Finset.union_comm] using hSB
    have hle := indepNum_le_dagger_of_mem_side G B A S hdisj.symm hS hSB'
    rw [hswap, ← hcard] at hle
    exact hle

theorem prove_claim_5 : claim_5 := by
  intro V _ G v v' hadj
  have hne : v ≠ v' := G.ne_of_adj hadj
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    by_cases hv : v ∈ S
    · have hv' : v' ∉ S := fun h => hS.isIndepSet hv h hne hadj
      have hSA : S ∩ ({v} ∪ {v'}) = {v} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, rfl | rfl⟩
          · rfl
          · exact absurd hxS hv'
        · rintro rfl
          exact ⟨hv, Or.inl rfl⟩
      have hle := indepNum_le_dagger_of_mem_side G {v} {v'} S
        (Finset.disjoint_singleton.mpr hne) hS hSA
      simp only [Finset.card_singleton] at hle
      exact le_trans hle (le_max_right _ _)
    · by_cases hv' : v' ∈ S
      · have hSB : S ∩ ({v} ∪ {v'}) = {v'} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hxS, rfl | rfl⟩
            · exact absurd hxS hv
            · rfl
          · rintro rfl
            exact ⟨hv', Or.inr rfl⟩
        have hAlt : IsAltPair G {v} {v'} := by
          refine ⟨Finset.disjoint_singleton.mpr hne, ?_, ?_, by simp, by simp, S, hS, Or.inr hSB⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
            exact absurd (hx.trans hy.symm) hxy
          · intro x hx y hy hxy
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
            exact absurd (hx.trans hy.symm) hxy
        have heq := prove_claim_4 V G {v} {v'} hAlt
        simp only [Finset.card_singleton] at heq
        rw [heq]
        exact le_max_right _ _
      · have hle : S.card ≤ (G.induce (({v, v'} : Set V)ᶜ)).indepNum := by
          refine le_indepNum_induce_of_subset G (({v, v'} : Set V)ᶜ) S hS.isIndepSet ?_
          intro x hx
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h => hv (h ▸ hx), fun h => hv' (h ▸ hx)⟩
        rw [hS.card_eq] at hle
        exact le_trans hle (le_max_left _ _)
  · apply max_le
    · exact indepNum_induce_le G (({v, v'} : Set V)ᶜ)
    · have hle := dagger_indepNum_le G {v} {v'}
        (by intro x hx y hy hxy; simp at hx hy; exact absurd (hx.trans hy.symm) hxy)
        (by intro x hx y hy hxy; simp at hx hy; exact absurd (hx.trans hy.symm) hxy)
        (by simp)
      simpa using hle

/- ===================== COUNTEREXAMPLE G35 FOR LEMMAS 8 & 16 ===================== -/

lemma lineGraph_degree_eq {W : Type*} [Fintype W] (H : SimpleGraph W) (e : H.edgeSet)
    (u v : W) (he : (e : Sym2 W) = s(u, v)) :
    H.lineGraph.degree e = H.degree u + H.degree v - 2 := by
  have huv : H.Adj u v := by
    have hmem : s(u, v) ∈ H.edgeSet := he ▸ e.2
    exact (H.mem_edgeSet).mp hmem
  have hne : u ≠ v := H.ne_of_adj huv
  let Su : Finset W := (H.neighborFinset u).erase v
  let Sv : Finset W := (H.neighborFinset v).erase u
  have hSucard : Su.card = H.degree u - 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H u v).mpr huv)]
    rfl
  have hSvcard : Sv.card = H.degree v - 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H v u).mpr (H.adj_symm huv))]
    rfl
  have hdu : 1 ≤ H.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩
  have hdv : 1 ≤ H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr (H.adj_symm huv)⟩
  let f : Su ⊕ Sv → H.edgeSet := fun s =>
    match s with
    | Sum.inl ⟨w, hw⟩ =>
      ⟨s(u, w), H.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset H u w).mp (Finset.mem_of_mem_erase hw))⟩
    | Sum.inr ⟨w, hw⟩ =>
      ⟨s(v, w), H.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset H v w).mp (Finset.mem_of_mem_erase hw))⟩
  have hf_inj : Function.Injective f := by
    rintro (⟨w1, hw1⟩ | ⟨w1, hw1⟩) (⟨w2, hw2⟩ | ⟨w2, hw2⟩) h
    · have h' : s(u, w1) = s(u, w2) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨_, rfl⟩ | ⟨_, h2⟩
      · rfl
      · exfalso
        have : H.Adj u u := h2 ▸ (SimpleGraph.mem_neighborFinset H u w1).mp (Finset.mem_of_mem_erase hw1)
        exact H.irrefl this
    · exfalso
      have h' : s(u, w1) = s(v, w2) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne h1
      · exact (Finset.mem_erase.mp hw1).1 h2
    · exfalso
      have h' : s(v, w1) = s(u, w2) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne h1.symm
      · exact (Finset.mem_erase.mp hw1).1 h2
    · have h' : s(v, w1) = s(v, w2) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨_, rfl⟩ | ⟨_, h2⟩
      · rfl
      · exfalso
        have : H.Adj v v := h2 ▸ (SimpleGraph.mem_neighborFinset H v w1).mp (Finset.mem_of_mem_erase hw1)
        exact H.irrefl this
  have hcard_eq : (H.lineGraph.neighborFinset e).card = Fintype.card (Su ⊕ Sv) := by
    symm
    refine Finset.card_bij (fun s _ => f s) ?_ ?_ ?_
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩) _
      · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists]
        refine ⟨?_, u, by rw [he]; simp, by simp [f]⟩
        intro heq
        have h' : s(u, v) = s(u, w) := he.symm.trans (congrArg Subtype.val heq)
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨_, hvw⟩ | ⟨_, hvu⟩
        · exact (Finset.mem_erase.mp hw).1 hvw.symm
        · exact hne hvu.symm
      · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists]
        refine ⟨?_, v, by rw [he]; simp, by simp [f]⟩
        intro heq
        have h' : s(u, v) = s(v, w) := he.symm.trans (congrArg Subtype.val heq)
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨huv', _⟩ | ⟨huw, _⟩
        · exact hne huv'
        · exact (Finset.mem_erase.mp hw).1 huw.symm
    · intro a _ b _ h; exact hf_inj h
    · intro e2 he2
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists] at he2
      rcases he2 with ⟨hne12, x, hxe1, hxe2⟩
      rw [he, Sym2.mem_iff] at hxe1
      rcases e2 with ⟨e2val, he2mem⟩
      rcases e2val with ⟨a, b⟩
      have hab : H.Adj a b := H.mem_edgeSet.mp he2mem
      simp only [Sym2.mem_iff] at hxe2
      rcases hxe1 with hxu | hxv
      · subst hxu
        rcases hxe2 with hxa | hxb
        · subst hxa
          have hbv : b ≠ v := by
            intro h; subst h; apply hne12; exact Subtype.ext he
          refine ⟨Sum.inl ⟨b, Finset.mem_erase.mpr ⟨hbv, (SimpleGraph.mem_neighborFinset H x b).mpr hab⟩⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩
        · subst hxb
          have hav : a ≠ v := by
            intro h; subst h; apply hne12; exact Subtype.ext (he.trans Sym2.eq_swap)
          refine ⟨Sum.inl ⟨a, Finset.mem_erase.mpr ⟨hav, (SimpleGraph.mem_neighborFinset H x a).mpr (H.adj_symm hab)⟩⟩,
            Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
      · subst hxv
        rcases hxe2 with hxa | hxb
        · subst hxa
          have hbu : b ≠ u := by
            intro h; subst h; apply hne12; exact Subtype.ext (he.trans Sym2.eq_swap)
          refine ⟨Sum.inr ⟨b, Finset.mem_erase.mpr ⟨hbu, (SimpleGraph.mem_neighborFinset H x b).mpr hab⟩⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩
        · subst hxb
          have hau : a ≠ u := by
            intro h; subst h; apply hne12; exact Subtype.ext he
          refine ⟨Sum.inr ⟨a, Finset.mem_erase.mpr ⟨hau, (SimpleGraph.mem_neighborFinset H x a).mpr (H.adj_symm hab)⟩⟩,
            Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard_eq, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_coe, hSucard, hSvcard]
  omega

lemma degree_eq_of_isLineGraphOfRegular {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : IsLineGraphOfRegular G d) (v : V) [Fintype (G.neighborSet v)] : G.degree v = 2 * d - 2 := by
  rcases h with ⟨W, _, H, hreg, ⟨iso⟩⟩
  rw [← iso.degree_eq v]
  rcases he : (iso v).1 with ⟨a, b⟩
  have hdeg := lineGraph_degree_eq H (iso v) a b he
  rw [hreg.degree_eq a, hreg.degree_eq b] at hdeg
  omega

lemma degree_eq_of_isLineGraphOfBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} {d1 d2 : ℕ}
    (h : IsLineGraphOfBipartite G d1 d2) (v : V) [Fintype (G.neighborSet v)] : G.degree v = d1 + d2 - 2 := by
  rcases h with ⟨W, _, H, ⟨V1, V2, _, _, hadj, hd1, hd2⟩, ⟨iso⟩⟩
  rw [← iso.degree_eq v]
  rcases he : (iso v).1 with ⟨a, b⟩
  have hab : H.Adj a b := by
    have hmem : (iso v).val ∈ H.edgeSet := (iso v).2
    rw [he] at hmem
    exact H.mem_edgeSet.mp hmem
  have hdeg := lineGraph_degree_eq H (iso v) a b he
  rcases hadj a b hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
  · rw [hd1 a ha1, hd2 b hb2] at hdeg; omega
  · rw [hd2 a ha2, hd1 b hb1] at hdeg; omega

/-- Adjacency list of our 35-vertex connected counterexample G35 = L(H'). -/
def adjList35 (i : Fin 35) : List (Fin 35) :=
  match i.val with
  | 0 => [2, 4, 6, 8, 16, 33]
  | 1 => [3, 9, 11, 17, 19, 34]
  | 2 => [0, 3, 4, 6, 24, 32]
  | 3 => [1, 2, 11, 19, 24, 32]
  | 4 => [0, 2, 5, 6, 26, 27]
  | 5 => [4, 9, 13, 21, 26, 27]
  | 6 => [0, 2, 4, 7, 29, 30]
  | 7 => [6, 15, 17, 23, 29, 30]
  | 8 => [0, 10, 12, 14, 16, 33]
  | 9 => [1, 5, 13, 17, 21, 34]
  | 10 => [8, 11, 12, 14, 30, 31]
  | 11 => [1, 3, 10, 19, 30, 31]
  | 12 => [8, 10, 13, 14, 24, 25]
  | 13 => [5, 9, 12, 21, 24, 25]
  | 14 => [8, 10, 12, 15, 27, 28]
  | 15 => [7, 14, 17, 23, 27, 28]
  | 16 => [0, 8, 18, 20, 22, 33]
  | 17 => [1, 7, 9, 15, 23, 34]
  | 18 => [16, 19, 20, 22, 28, 29]
  | 19 => [1, 3, 11, 18, 28, 29]
  | 20 => [16, 18, 21, 22, 31, 32]
  | 21 => [5, 9, 13, 20, 31, 32]
  | 22 => [16, 18, 20, 23, 25, 26]
  | 23 => [7, 15, 17, 22, 25, 26]
  | 24 => [2, 3, 12, 13, 25, 32]
  | 25 => [12, 13, 22, 23, 24, 26]
  | 26 => [4, 5, 22, 23, 25, 27]
  | 27 => [4, 5, 14, 15, 26, 28]
  | 28 => [14, 15, 18, 19, 27, 29]
  | 29 => [6, 7, 18, 19, 28, 30]
  | 30 => [6, 7, 10, 11, 29, 31]
  | 31 => [10, 11, 20, 21, 30, 32]
  | 32 => [2, 3, 20, 21, 24, 31]
  | 33 => [0, 8, 16, 34]
  | _ => [1, 9, 17, 33]

def adj35 (u v : Fin 35) : Bool := v ∈ adjList35 u

lemma adj35_symm : ∀ u v : Fin 35, adj35 u v = true → adj35 v u = true := by decide
lemma adj35_irrefl : ∀ u : Fin 35, adj35 u u = false := by decide

def G35 : SimpleGraph (Fin 35) where
  Adj u v := adj35 u v = true
  symm := ⟨fun u v h => adj35_symm u v h⟩
  loopless := ⟨fun u h => by rw [adj35_irrefl u] at h; exact Bool.false_ne_true h⟩

lemma adjList35_nodup : ∀ u : Fin 35, (adjList35 u).Nodup := by decide

lemma finset_card_eq_list_length {α : Type*} [DecidableEq α] (s : Finset α) (l : List α)
    (hnodup : l.Nodup) (hmem : ∀ x, x ∈ s ↔ x ∈ l) : s.card = l.length := by
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp [hmem]

lemma G35_adj_iff (u v : Fin 35) : G35.Adj u v ↔ v ∈ adjList35 u := by
  simp [G35, adj35]

lemma G35_neighborFinset_eq (u : Fin 35) [Fintype (G35.neighborSet u)] :
    G35.neighborFinset u = (adjList35 u).toFinset := by
  ext v
  simp [SimpleGraph.mem_neighborFinset, G35_adj_iff]

lemma G35_degree_eq (u : Fin 35) [Fintype (G35.neighborSet u)] :
    G35.degree u = (adjList35 u).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact finset_card_eq_list_length _ _ (adjList35_nodup u) (fun v => by
    simp [SimpleGraph.mem_neighborFinset, G35_adj_iff])

def n2List35 (v : Fin 35) : List (Fin 35) :=
  ((adjList35 v).flatMap adjList35).filter (fun z => z != v && !(adj35 v z)) |>.dedup

lemma G35_mem_N2_iff (v z : Fin 35) : z ∈ N2 G35 v ↔ z ∈ n2List35 v := by
  simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and, n2List35,
    List.mem_dedup, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, bne_iff_ne,
    Bool.not_eq_true', G35_adj_iff]
  constructor
  · rintro ⟨hzv, hnot, u, hvu, huz⟩
    exact ⟨⟨u, hvu, huz⟩, hzv, by simp [adj35, hnot]⟩
  · rintro ⟨⟨u, hvu, huz⟩, hzv, hnot⟩
    refine ⟨hzv, ?_, u, hvu, huz⟩
    simp [adj35] at hnot
    exact hnot

def innerDeg35 (v u : Fin 35) : ℕ :=
  ((adjList35 u).filter (fun w => adj35 v w)).length

def outerDeg35 (v u : Fin 35) : ℕ :=
  ((adjList35 u).filter (fun w => w != v && !(adj35 v w))).length

lemma G35_innerDeg_eq (v u : Fin 35) : innerDeg G35 v u = innerDeg35 v u := by
  unfold innerDeg innerDeg35
  exact finset_card_eq_list_length _ _ ((adjList35_nodup u).filter _) (fun w => by
    simp [SimpleGraph.mem_neighborFinset, G35_adj_iff, adj35])

lemma G35_outerDeg_eq (v u : Fin 35) (hvu : u ∈ adjList35 v) : outerDeg G35 v u = outerDeg35 v u := by
  unfold outerDeg outerDeg35
  exact finset_card_eq_list_length _ _ ((adjList35_nodup u).filter _) (fun w => by
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G35_adj_iff, N2, Finset.mem_filter,
      Finset.mem_univ, true_and, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    constructor
    · rintro ⟨huw, hwv, hnot, _⟩
      exact ⟨huw, hwv, by simp [adj35, hnot]⟩
    · rintro ⟨huw, hwv, hnot⟩
      refine ⟨huw, hwv, ?_, u, hvu, huw⟩
      simp [adj35] at hnot
      exact hnot)

def fv35 (v : Fin 35) : ℕ := ((adjList35 v).map (outerDeg35 v)).sum

lemma G35_fv_eq (v : Fin 35) : fv G35 v = fv35 v := by
  unfold fv fv35
  have h1 : G35.neighborFinset v = (adjList35 v).toFinset := G35_neighborFinset_eq v
  rw [h1]
  have hsum : ∀ u ∈ (adjList35 v).toFinset, outerDeg G35 v u = outerDeg35 v u := by
    intro u hu
    exact G35_outerDeg_eq v u (List.mem_toFinset.mp hu)
  rw [Finset.sum_congr rfl hsum]
  rw [List.sum_toFinset _ (adjList35_nodup v)]

def qv35 (v : Fin 35) : ℕ := ((n2List35 v).filter (fun z => (adjList35 z).length < 6)).length

lemma G35_qv_eq (v : Fin 35) : qv G35 6 v = qv35 v := by
  unfold qv qv35
  exact finset_card_eq_list_length _ _ ((List.nodup_dedup _).filter _) (fun z => by
    simp [G35_mem_N2_iff, G35_degree_eq])

def kdeg35 (v : Fin 35) (i : ℕ) : ℕ :=
  ((adjList35 v).filter (fun u => (adjList35 u).length == i)).length

lemma G35_kdeg_eq (v : Fin 35) (i : ℕ) : kdeg G35 v i = kdeg35 v i := by
  unfold kdeg kdeg35
  exact finset_card_eq_list_length _ _ ((adjList35_nodup v).filter _) (fun u => by
    simp [SimpleGraph.mem_neighborFinset, G35_adj_iff, G35_degree_eq])

lemma G35_N2_card_eq (v : Fin 35) : (N2 G35 v).card = (n2List35 v).length :=
  finset_card_eq_list_length _ _ (List.nodup_dedup _) (G35_mem_N2_iff v)

lemma checkG35_deg : ∀ v : Fin 35, (adjList35 v).length = 4 ∨ (adjList35 v).length = 6 := by decide
lemma checkG35_indeg : ∀ v : Fin 35, (adjList35 v).length = 6 → ∀ u ∈ adjList35 v, innerDeg35 v u ≤ 2 := by decide
lemma checkG35_outer_pos : ∀ v : Fin 35, ∀ u ∈ adjList35 v, 1 ≤ outerDeg35 v u := by decide
lemma checkG35_ext_le_one : ∀ v : Fin 35,
    ((adjList35 v).filter (fun u => outerDeg35 v u == 1)).length ≤ 1 := by decide
lemma checkG35_not_opt : ∀ v : Fin 35, (adjList35 v).length = 6 →
    kdeg35 v 3 = 0 ∧
    4 ≤ kdeg35 v 6 ∧
    (kdeg35 v 6 = 4 → kdeg35 v 5 = 2 ∧ fv35 v + (fv35 v - (n2List35 v).length) + qv35 v < 17) ∧
    (kdeg35 v 6 = 5 → (kdeg35 v 4 = 1 → fv35 v + (fv35 v - (n2List35 v).length) + qv35 v < 18) ∧
                      (kdeg35 v 5 = 1 → fv35 v + (fv35 v - (n2List35 v).length) + qv35 v < 19)) ∧
    (kdeg35 v 6 = 6 → fv35 v + (fv35 v - (n2List35 v).length) + qv35 v < 22) := by decide

lemma G35_not_opt (v : Fin 35) : ¬ IsOptimal6 G35 v := by
  rintro ⟨hdeg, hopt⟩
  rw [G35_degree_eq] at hdeg
  have h := checkG35_not_opt v hdeg
  simp only [G35_kdeg_eq, G35_fv_eq, G35_N2_card_eq, G35_qv_eq] at hopt
  rcases h with ⟨hk3, hk6, h4, h5, h6⟩
  rcases hopt with h | h | ⟨h64, h51⟩ | ⟨h64, h52, hsc⟩ | ⟨h65, h41, hsc⟩ | ⟨h65, h51, hsc⟩ | ⟨h66, hsc⟩
  · omega
  · omega
  · have := (h4 h64).1; omega
  · have := (h4 h64).2; omega
  · have := (h5 h65).1 h41; omega
  · have := (h5 h65).2 h51; omega
  · have := h6 h66; omega

lemma G35_maxDegree [DecidableRel G35.Adj] : G35.maxDegree = 6 := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [G35_degree_eq]
    rcases checkG35_deg v with h | h <;> omega
  · have h0 : G35.degree 0 = 6 := by rw [G35_degree_eq]; decide
    rw [← h0]
    exact G35.degree_le_maxDegree 0

lemma G35_minDegree_ge_3 [DecidableRel G35.Adj] : 3 ≤ G35.minDegree := by
  haveI : Nonempty (Fin 35) := ⟨0⟩
  obtain ⟨v, hv⟩ := G35.exists_minimal_degree_vertex
  rw [hv, G35_degree_eq]
  rcases checkG35_deg v with h | h <;> omega

lemma G35_not_unconfined (v : Fin 35) : ¬ IsUnconfined G35 v := by
  rintro (⟨u, hu, hzero⟩ | hnotindep)
  · have hu' : u ∈ adjList35 v := (G35_adj_iff v u).mp ((SimpleGraph.mem_neighborFinset G35 v u).mp hu)
    rw [G35_outerDeg_eq v u hu'] at hzero
    have := checkG35_outer_pos v u hu'
    omega
  · apply hnotindep
    have hcard_ext : (extChildren G35 v).card ≤ 1 := by
      have heq : (extChildren G35 v).card =
          ((adjList35 v).filter (fun u => outerDeg35 v u == 1)).length := by
        exact finset_card_eq_list_length _ _ ((adjList35_nodup v).filter _) (fun u => by
          simp only [extChildren, Finset.mem_filter, SimpleGraph.mem_neighborFinset, G35_adj_iff,
            List.mem_filter, beq_iff_eq]
          constructor
          · rintro ⟨hu, h1⟩
            rw [G35_outerDeg_eq v u hu] at h1
            exact ⟨hu, h1⟩
          · rintro ⟨hu, h1⟩
            exact ⟨hu, by rw [G35_outerDeg_eq v u hu]; exact h1⟩)
      rw [heq]
      exact checkG35_ext_le_one v
    intro s1 hs1 s2 hs2 hne
    exfalso
    simp only [extGrandchildren, Finset.coe_filter, Set.mem_setOf_eq] at hs1 hs2
    rcases hs1 with ⟨hs1N2, u1, hu1, hu1s1⟩
    rcases hs2 with ⟨hs2N2, u2, hu2, hu2s2⟩
    have hu12 : u1 = u2 := (Finset.card_le_one_iff.mp hcard_ext) hu1 hu2
    subst hu12
    simp only [extChildren, Finset.mem_filter] at hu1
    have hm1 : s1 ∈ G35.neighborFinset u1 ∩ N2 G35 v :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G35 u1 s1).mpr hu1s1, hs1N2⟩
    have hm2 : s2 ∈ G35.neighborFinset u1 ∩ N2 G35 v :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G35 u1 s2).mpr hu2s2, hs2N2⟩
    have hle1 : (G35.neighborFinset u1 ∩ N2 G35 v).card ≤ 1 := by
      have h1 : (G35.neighborFinset u1 ∩ N2 G35 v).card = outerDeg G35 v u1 := by
        unfold outerDeg
        congr 1
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      omega
    exact hne ((Finset.card_le_one_iff.mp hle1) hm1 hm2)

lemma checkG35_reach3 : ∀ v : Fin 35,
    v = 0 ∨ adj35 0 v = true ∨ (∃ u ∈ adjList35 0, adj35 u v = true) ∨
    (∃ u ∈ adjList35 0, ∃ w ∈ adjList35 u, adj35 w v = true) := by decide

lemma G35_connected : G35.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ x : Fin 35, G35.Reachable 0 x := by
    intro x
    rcases checkG35_reach3 x with rfl | h1 | ⟨u, hu, h2⟩ | ⟨u, hu, w, hw, h3⟩
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable h1
    · exact (SimpleGraph.Adj.reachable ((G35_adj_iff 0 u).mpr hu)).trans
        (SimpleGraph.Adj.reachable h2)
    · exact ((SimpleGraph.Adj.reachable ((G35_adj_iff 0 u).mpr hu)).trans
        (SimpleGraph.Adj.reachable ((G35_adj_iff u w).mpr hw))).trans
        (SimpleGraph.Adj.reachable h3)
  exact (h0 u).symm.trans (h0 v)

lemma G35_isReduced : IsReduced G35 := by
  refine ⟨G35_not_unconfined, ?_, ?_, ?_⟩
  · rintro A ⟨_, hcard, hdeg, _⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hd := hdeg v hv
    rw [G35_degree_eq] at hd
    rcases checkG35_deg v with h | h <;> omega
  · rintro A ⟨_, hcard, hdeg, _⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hd := hdeg v hv
    rw [G35_degree_eq] at hd
    rcases checkG35_deg v with h | h <;> omega
  · intro C
    have hsupp : C.supp = Set.univ := by
      ext x
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      obtain ⟨y, hy⟩ := C.nonempty_supp
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
      rw [← hy]
      exact SimpleGraph.ConnectedComponent.eq.mpr (G35_connected x y)
    let v33 : C.supp := ⟨⟨33, by decide⟩, by rw [hsupp]; trivial⟩
    have hdeg33 : ∀ [Fintype ((G35.induce C.supp).neighborSet v33)],
        (G35.induce C.supp).degree v33 = 4 := by
      intro _
      let iso : G35.induce C.supp ≃g G35 :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, by rw [hsupp]; trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      rw [← iso.degree_eq v33]
      change G35.degree ⟨33, by decide⟩ = 4
      rw [G35_degree_eq]
      decide
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := degree_eq_of_isLineGraphOfRegular h v33
      have h4 := hdeg33
      omega
    · intro h
      have := degree_eq_of_isLineGraphOfBipartite h v33
      have h4 := hdeg33
      omega
    · intro h
      have := degree_eq_of_isLineGraphOfRegular h v33
      have h4 := hdeg33
      omega

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have hnoShort : ¬ HasShortEdge G35 6 := by
    rintro ⟨v, v', hadj, hcond⟩
    simp only [↓reduceIte] at hcond
    rcases hcond with ⟨hdegs, h3⟩
    rcases hdegs with ⟨hv6, _⟩ | ⟨hv'6, _⟩
    · rw [G35_degree_eq] at hv6
      have hmem : v' ∈ adjList35 v := (G35_adj_iff v v').mp hadj
      have hle := checkG35_indeg v hv6 v' hmem
      rw [finset_card_eq_list_length _ _ ((adjList35_nodup v').filter (fun w => adj35 v w)) (fun w => by
        simp [SimpleGraph.mem_neighborFinset, G35_adj_iff, adj35, and_comm])] at h3
      unfold innerDeg35 at hle
      omega
    · rw [G35_degree_eq] at hv'6
      have hmem : v ∈ adjList35 v' := (G35_adj_iff v' v).mp (G35.adj_symm hadj)
      have hle := checkG35_indeg v' hv'6 v hmem
      rw [finset_card_eq_list_length _ _ ((adjList35_nodup v).filter (fun w => adj35 v' w)) (fun w => by
        simp [SimpleGraph.mem_neighborFinset, G35_adj_iff, adj35])] at h3
      unfold innerDeg35 at hle
      omega
  obtain ⟨v, hv⟩ := h (Fin 35) G35 6 (Or.inl rfl) G35_isReduced G35_maxDegree hnoShort
  simp only [↓reduceIte] at hv
  exact G35_not_opt v hv

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hind : ∀ v : Fin 35, G35.degree v = 6 → ∀ u ∈ G35.neighborFinset v, innerDeg G35 v u ≤ 2 := by
    intro v hv u hu
    rw [G35_degree_eq] at hv
    rw [G35_neighborFinset_eq, List.mem_toFinset] at hu
    rw [G35_innerDeg_eq]
    exact checkG35_indeg v hv u hu
  have hnotL4 : ¬ IsLineGraphOfRegular G35 4 := by
    intro hL
    have h1 := degree_eq_of_isLineGraphOfRegular hL ⟨33, by decide⟩
    have h2 : G35.degree ⟨33, by decide⟩ = 4 := by rw [G35_degree_eq]; decide
    omega
  obtain ⟨v, hv⟩ := h (Fin 35) G35 G35_maxDegree G35_minDegree_ge_3 hind hnotL4
  exact G35_not_opt v hv


/- ===================== SECTION 9 SHARED HELPERS ===================== -/

noncomputable def twoE_sub {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) : ℕ :=
  ∑ u ∈ A, (G.neighborFinset u ∩ A).card

lemma even_twoE_sub {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    Even (twoE_sub G A) := by
  have hsum : twoE_sub G A = ∑ x : (A : Set V), (G.induce (A : Set V)).degree x := by
    unfold twoE_sub
    rw [← Finset.sum_attach A (fun u => (G.neighborFinset u ∩ A).card)]
    refine Finset.sum_bij (fun x _ => (⟨x.1, x.2⟩ : (A : Set V))) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x _ y _ h; exact Subtype.ext (congrArg Subtype.val h)
    · intro x _; exact ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩
    · intro x _
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y hy => (⟨y, (Finset.mem_inter.mp hy).2⟩ : (A : Set V))) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset]
        exact (SimpleGraph.mem_neighborFinset G x.1 y).mp (Finset.mem_inter.mp hy).1
      · intro y1 _ y2 _ h; exact congrArg Subtype.val h
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact ⟨y.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.1 y.1).mpr hy, y.2⟩, rfl⟩
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

lemma deg_in_sub_le {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) {u : V} (hu : u ∈ A) :
    (G.neighborFinset u ∩ A).card ≤ A.card - 1 := by
  have hsub : G.neighborFinset u ∩ A ⊆ A.erase u := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u w).mp hadj)).symm, hwA⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hu] at hle

lemma twoE_sub_le_clique {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    twoE_sub G A ≤ A.card * (A.card - 1) := by
  calc twoE_sub G A
      ≤ ∑ _u ∈ A, (A.card - 1) := Finset.sum_le_sum (fun u hu => deg_in_sub_le G A hu)
    _ = A.card * (A.card - 1) := by simp

lemma twoE_sub_add_two_le_of_not_clique {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    (hnot : ¬ G.IsClique (A : Set V)) :
    twoE_sub G A + 2 ≤ A.card * (A.card - 1) := by
  rw [SimpleGraph.IsClique] at hnot
  simp only [Set.Pairwise, Finset.mem_coe, not_forall, Classical.not_imp, not_not] at hnot
  rcases hnot with ⟨a, haA, b, hbA, hab, hnotadj⟩
  have hda : (G.neighborFinset a ∩ A).card + 1 ≤ A.card - 1 := by
    have hsub : G.neighborFinset a ∩ A ⊆ (A.erase a).erase b := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
      have haw : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).mp hadj
      refine Finset.mem_erase.mpr ⟨fun hwb => hnotadj (hwb ▸ haw),
        Finset.mem_erase.mpr ⟨(G.ne_of_adj haw).symm, hwA⟩⟩
    have hle := Finset.card_le_card hsub
    have hb_mem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbA⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem haA] at hle
    have h2 : 2 ≤ A.card := by
      have : ({a, b} : Finset V) ⊆ A := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_pair hab] at this
      exact this
    omega
  have hdb : (G.neighborFinset b ∩ A).card + 1 ≤ A.card - 1 := by
    have hsub : G.neighborFinset b ∩ A ⊆ (A.erase b).erase a := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
      have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp hadj
      refine Finset.mem_erase.mpr ⟨fun hwa => hnotadj (G.adj_symm (hwa ▸ hbw)),
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hbw).symm, hwA⟩⟩
    have hle := Finset.card_le_card hsub
    have ha_mem : a ∈ A.erase b := Finset.mem_erase.mpr ⟨hab, haA⟩
    rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem hbA] at hle
    have h2 : 2 ≤ A.card := by
      have : ({a, b} : Finset V) ⊆ A := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_pair hab] at this
      exact this
    omega
  have hsum : twoE_sub G A + 2 ≤ ∑ _u ∈ A, (A.card - 1) := by
    have hrest : ∑ u ∈ (A.erase a).erase b, (G.neighborFinset u ∩ A).card ≤
        ∑ _u ∈ (A.erase a).erase b, (A.card - 1) :=
      Finset.sum_le_sum (fun u hu => deg_in_sub_le G A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
    have hb_mem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbA⟩
    have hsplit1 : twoE_sub G A = (G.neighborFinset a ∩ A).card + (G.neighborFinset b ∩ A).card +
        ∑ u ∈ (A.erase a).erase b, (G.neighborFinset u ∩ A).card := by
      unfold twoE_sub
      rw [← Finset.add_sum_erase _ _ haA, ← Finset.add_sum_erase _ _ hb_mem]
      omega
    have hsplit2 : ∑ _u ∈ A, (A.card - 1) = (A.card - 1) + (A.card - 1) +
        ∑ _u ∈ (A.erase a).erase b, (A.card - 1) := by
      rw [← Finset.add_sum_erase _ _ haA, ← Finset.add_sum_erase _ _ hb_mem]
      omega
    omega
  simpa using hsum

lemma twoE_sub_add_four_le_of_two_nonadj {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) :
    twoE_sub G A + 4 ≤ A.card * (A.card - 1) := by
  have h3 : 3 ≤ A.card := by
    have hsub : ({a, b, c} : Finset V) ⊆ A := by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    have hcard3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    omega
  have hda : (G.neighborFinset a ∩ A).card + 2 ≤ A.card - 1 := by
    have hsub : G.neighborFinset a ∩ A ⊆ ((A.erase a).erase b).erase c := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
      have haw : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).mp hadj
      refine Finset.mem_erase.mpr ⟨fun h => hnac (h ▸ haw),
        Finset.mem_erase.mpr ⟨fun h => hnab (h ▸ haw),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj haw).symm, hwA⟩⟩⟩
    have hle := Finset.card_le_card hsub
    have hb1 : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hc1 : c ∈ (A.erase a).erase b := Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
    rw [Finset.card_erase_of_mem hc1, Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha] at hle
    omega
  have hdb : (G.neighborFinset b ∩ A).card + 1 ≤ A.card - 1 := by
    have hsub : G.neighborFinset b ∩ A ⊆ (A.erase b).erase a := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
      have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp hadj
      refine Finset.mem_erase.mpr ⟨fun h => hnab (G.adj_symm (h ▸ hbw)),
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hbw).symm, hwA⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, ha⟩), Finset.card_erase_of_mem hb] at hle
    omega
  have hdc : (G.neighborFinset c ∩ A).card + 1 ≤ A.card - 1 := by
    have hsub : G.neighborFinset c ∩ A ⊆ (A.erase c).erase a := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
      have hcw : G.Adj c w := (SimpleGraph.mem_neighborFinset G c w).mp hadj
      refine Finset.mem_erase.mpr ⟨fun h => hnac (G.adj_symm (h ▸ hcw)),
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hcw).symm, hwA⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac, ha⟩), Finset.card_erase_of_mem hc] at hle
    omega
  have hb1 : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hc1 : c ∈ (A.erase a).erase b := Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have hrest : ∑ u ∈ ((A.erase a).erase b).erase c, (G.neighborFinset u ∩ A).card ≤
      ∑ _u ∈ ((A.erase a).erase b).erase c, (A.card - 1) :=
    Finset.sum_le_sum (fun u hu => deg_in_sub_le G A
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))))
  have hsplit1 : twoE_sub G A = (G.neighborFinset a ∩ A).card + (G.neighborFinset b ∩ A).card +
      (G.neighborFinset c ∩ A).card + ∑ u ∈ ((A.erase a).erase b).erase c, (G.neighborFinset u ∩ A).card := by
    unfold twoE_sub
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb1, ← Finset.add_sum_erase _ _ hc1]
    omega
  have hsplit2 : ∑ _u ∈ A, (A.card - 1) = (A.card - 1) + (A.card - 1) + (A.card - 1) +
      ∑ _u ∈ ((A.erase a).erase b).erase c, (A.card - 1) := by
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb1, ← Finset.add_sum_erase _ _ hc1]
    omega
  have hfin : ∑ _u ∈ A, (A.card - 1) = A.card * (A.card - 1) := by simp
  omega

lemma twoE_sub_union_of_no_cross {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (hdisj : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    twoE_sub G (A ∪ B) = twoE_sub G A + twoE_sub G B := by
  unfold twoE_sub
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl (fun a ha => ?_)
    congr 1; ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union]
    exact ⟨fun ⟨hadj, hw⟩ => ⟨hadj, hw.elim id (fun hwB => absurd hadj (hno a ha w hwB))⟩,
           fun ⟨hadj, hwA⟩ => ⟨hadj, Or.inl hwA⟩⟩
  · refine Finset.sum_congr rfl (fun b hb => ?_)
    congr 1; ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union]
    exact ⟨fun ⟨hadj, hw⟩ => ⟨hadj, hw.elim (fun hwA => absurd (G.adj_symm hadj) (hno w hwA b hb)) id⟩,
           fun ⟨hadj, hwB⟩ => ⟨hadj, Or.inr hwB⟩⟩

lemma innerDeg_add_outerDeg {V : Type*} [Fintype V] (G : SimpleGraph V) {v u : V}
    (hu : u ∈ G.neighborFinset v) :
    innerDeg G v u + outerDeg G v u + 1 = G.degree u := by
  have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
  have huv : G.Adj u v := G.adj_symm hvu
  have hv_mem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
  have hpart : G.neighborFinset u = insert v ((G.neighborFinset u ∩ G.neighborFinset v) ∪
      (G.neighborFinset u ∩ N2 G v)) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · intro huw
      by_cases hwv : w = v
      · exact Or.inl hwv
      · by_cases hvw : G.Adj v w
        · exact Or.inr (Or.inl ⟨huw, hvw⟩)
        · exact Or.inr (Or.inr ⟨huw, mem_N2_of_adj_neighbor G hvu huw hwv hvw⟩)
    · rintro (rfl | ⟨huw, _⟩ | ⟨huw, _⟩)
      · exact huv
      · exact huw
      · exact huw
  have hdisj : Disjoint (G.neighborFinset u ∩ G.neighborFinset v) (G.neighborFinset u ∩ N2 G v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp h1).2
    have hwN2 := (Finset.mem_inter.mp h2).2
    simp only [N2, Finset.mem_filter] at hwN2
    exact hwN2.2.2.1 hvw
  have hv_not : v ∉ (G.neighborFinset u ∩ G.neighborFinset v) ∪ (G.neighborFinset u ∩ N2 G v) := by
    simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, N2,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (⟨_, hvv⟩ | ⟨_, hvv, _⟩)
    · exact G.irrefl hvv
    · exact hvv rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_insert_of_notMem hv_not,
      Finset.card_union_of_disjoint hdisj]
  rfl

lemma twoE_nb_add_fv {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    twoE_sub G (G.neighborFinset v) + fv G v + G.degree v =
      ∑ u ∈ G.neighborFinset v, G.degree u := by
  have hsum : ∑ u ∈ G.neighborFinset v, (innerDeg G v u + outerDeg G v u + 1) =
      ∑ u ∈ G.neighborFinset v, G.degree u :=
    Finset.sum_congr rfl (fun u hu => innerDeg_add_outerDeg G hu)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree] at hsum
  exact hsum

lemma twoE_nb_add_fv_regular {V : Type*} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (v : V) :
    twoE_sub G (G.neighborFinset v) + fv G v = d * (d - 1) ∧ Even (fv G v) := by
  have h1 := twoE_nb_add_fv G v
  have hsum : ∑ u ∈ G.neighborFinset v, G.degree u = d * d := by
    rw [Finset.sum_congr rfl (fun u _ => hreg.degree_eq u)]
    simp [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
  rw [hreg.degree_eq v, hsum] at h1
  have hmul : d * (d - 1) + d = d * d := by
    cases d with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have heq : twoE_sub G (G.neighborFinset v) + fv G v = d * (d - 1) := by omega
  have heven_tot : Even (d * (d - 1)) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
  have heven_fv : Even (fv G v) := by
    have hev := even_twoE_sub G (G.neighborFinset v)
    rcases hev with ⟨a, ha⟩
    rcases heven_tot with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    omega
  exact ⟨heq, heven_fv⟩

lemma fv_eq_sum_N2 {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    fv G v = ∑ z ∈ N2 G v, (G.neighborFinset z ∩ G.neighborFinset v).card := by
  unfold fv outerDeg
  simp only [Finset.card_eq_sum_ones]
  have hL : ∑ u ∈ G.neighborFinset v, ∑ _z ∈ G.neighborFinset u ∩ N2 G v, 1 =
      ∑ u ∈ G.neighborFinset v, ∑ z ∈ N2 G v, if G.Adj u z then 1 else 0 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_filter]
    congr 1; ext z
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hR : ∑ z ∈ N2 G v, ∑ _u ∈ G.neighborFinset z ∩ G.neighborFinset v, 1 =
      ∑ z ∈ N2 G v, ∑ u ∈ G.neighborFinset v, if G.Adj u z then 1 else 0 := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.sum_filter]
    congr 1; ext u
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [hL, hR, Finset.sum_comm]

lemma one_le_deg_in_nb_of_mem_N2 {V : Type*} [Fintype V] (G : SimpleGraph V) {v z : V}
    (hz : z ∈ N2 G v) : 1 ≤ (G.neighborFinset z ∩ G.neighborFinset v).card := by
  simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rcases hz with ⟨_, _, u, hvu, huz⟩
  exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
    ⟨(SimpleGraph.mem_neighborFinset G z u).mpr (G.adj_symm huz),
     (SimpleGraph.mem_neighborFinset G v u).mpr hvu⟩⟩

lemma N2_card_le_fv {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (N2 G v).card ≤ fv G v := by
  rw [fv_eq_sum_N2]
  calc (N2 G v).card = ∑ _z ∈ N2 G v, 1 := by simp
    _ ≤ ∑ z ∈ N2 G v, (G.neighborFinset z ∩ G.neighborFinset v).card :=
        Finset.sum_le_sum (fun z hz => one_le_deg_in_nb_of_mem_N2 G hz)

lemma fv_sub_N2_card_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    fv G v - (N2 G v).card =
      ∑ z ∈ N2 G v, ((G.neighborFinset z ∩ G.neighborFinset v).card - 1) := by
  have hadd : (∑ z ∈ N2 G v, ((G.neighborFinset z ∩ G.neighborFinset v).card - 1)) + (N2 G v).card =
      fv G v := by
    rw [fv_eq_sum_N2]
    have h1 : (N2 G v).card = ∑ _z ∈ N2 G v, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have := one_le_deg_in_nb_of_mem_N2 G hz
    omega
  omega

lemma two_le_fv_sub_N2_of_four_shared {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (S : Finset V) (hSsub : S ⊆ G.neighborFinset v) (hScard : 4 ≤ S.card)
    (hshared : ∀ u ∈ S, ∃ z ∈ N2 G v, G.Adj u z ∧ ∃ w ∈ G.neighborFinset v, w ≠ u ∧ G.Adj w z) :
    2 ≤ fv G v - (N2 G v).card := by
  by_contra hlt
  push_neg at hlt
  rw [fv_sub_N2_card_eq] at hlt
  have hbad : ∀ z1 ∈ N2 G v, ∀ z2 ∈ N2 G v,
      2 ≤ (G.neighborFinset z1 ∩ G.neighborFinset v).card →
      2 ≤ (G.neighborFinset z2 ∩ G.neighborFinset v).card → z1 = z2 := by
    intro z1 hz1 z2 hz2 h1 h2
    by_contra hne
    have hsub : ({z1, z2} : Finset V) ⊆ N2 G v := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      (f := fun z => (G.neighborFinset z ∩ G.neighborFinset v).card - 1)
    rw [Finset.sum_pair hne] at hle
    omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨z0, hz0, hu0z0, w0, hw0, hwu0, hw0z0⟩ := hshared u0 hu0
  have hz0_ge2 : 2 ≤ (G.neighborFinset z0 ∩ G.neighborFinset v).card := by
    have hsub : ({u0, w0} : Finset V) ⊆ G.neighborFinset z0 ∩ G.neighborFinset v := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z0 x).mpr (G.adj_symm hu0z0), hSsub hu0⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z0 x).mpr (G.adj_symm hw0z0), hw0⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hwu0.symm] at this
    exact this
  have hz0_le2 : (G.neighborFinset z0 ∩ G.neighborFinset v).card ≤ 2 := by
    have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz0
      (f := fun z => (G.neighborFinset z ∩ G.neighborFinset v).card - 1)
    omega
  have hS_in_z0 : S ⊆ G.neighborFinset z0 ∩ G.neighborFinset v := by
    intro u hu
    obtain ⟨z, hz, huz, w, hw, hwu, hwz⟩ := hshared u hu
    have hz_ge2 : 2 ≤ (G.neighborFinset z ∩ G.neighborFinset v).card := by
      have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset z ∩ G.neighborFinset v := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z x).mpr (G.adj_symm huz), hSsub hu⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z x).mpr (G.adj_symm hwz), hw⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hwu.symm] at this
      exact this
    have hzz0 : z = z0 := hbad z hz z0 hz0 hz_ge2 hz0_ge2
    subst hzz0
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u).mpr (G.adj_symm huz), hSsub hu⟩
  have hle := Finset.card_le_card hS_in_z0
  omega

lemma two_le_fv_sub_N2_of_two_cross {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V)
    (hu : u ∈ G.neighborFinset v)
    (h2 : 2 ≤ (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
      (fun p => G.Adj p.1 p.2)).card) :
    2 ≤ fv G v - (N2 G v).card := by
  rw [fv_sub_N2_card_eq]
  set P := ((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
    (fun p => G.Adj p.1 p.2)
  have hP_le : P.card ≤ ∑ z ∈ N2 G v, ((G.neighborFinset z ∩ G.neighborFinset v).card - 1) := by
    have hfiber : P.card = ∑ z ∈ N2 G v, (P.filter (fun p => p.2 = z)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp
          have hzN2 : p.2 ∈ N2 G v := (Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
          exact ⟨p.2, hzN2, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro z1 _ z2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfiber]
    apply Finset.sum_le_sum
    intro z hz
    by_cases huz : G.Adj u z
    · have hu_mem : u ∈ G.neighborFinset z ∩ G.neighborFinset v :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u).mpr (G.adj_symm huz), hu⟩
      have hcard_le : (P.filter (fun p => p.2 = z)).card ≤
          ((G.neighborFinset z ∩ G.neighborFinset v).erase u).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_product, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset] at hp
          rcases hp with ⟨⟨⟨⟨hup1, hvp1⟩, _, _⟩, hp1p2⟩, rfl⟩
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hup1).symm,
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G p.2 p.1).mpr (G.adj_symm hp1p2),
              (SimpleGraph.mem_neighborFinset G v p.1).mpr hvp1⟩⟩
        · intro p1 hp1 p2 hp2 hfst
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext hfst (h1.trans h2.symm)
      rw [Finset.card_erase_of_mem hu_mem] at hcard_le
      exact hcard_le
    · have hempty : P.filter (fun p => p.2 = z) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset] at hp
        exact huz (hp.2 ▸ hp.1.1.2.1)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  omega

lemma four_le_fv_sub_N2_of_twelve_triples {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (hnoK4 : ∀ X : Finset V, X ⊆ G.neighborFinset v → X.card = 4 → ¬ G.IsClique (X : Set V))
    (h12 : 12 ≤ ∑ u ∈ G.neighborFinset v,
      (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
        (fun p => G.Adj p.1 p.2)).card) :
    4 ≤ fv G v - (N2 G v).card := by
  have hdouble : ∑ u ∈ G.neighborFinset v,
      (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
        (fun p => G.Adj p.1 p.2)).card =
      ∑ z ∈ N2 G v, twoE_sub G (G.neighborFinset z ∩ G.neighborFinset v) := by
    have hL : ∀ u ∈ G.neighborFinset v,
        (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
          (fun p => G.Adj p.1 p.2)).card =
        ∑ z ∈ N2 G v, ∑ w ∈ G.neighborFinset v,
          if G.Adj u w ∧ G.Adj u z ∧ G.Adj w z then 1 else 0 := by
      intro u _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_comm]
      have hstep1 : ∑ z ∈ G.neighborFinset u ∩ N2 G v, ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
            (if G.Adj w z then 1 else 0) =
          ∑ z ∈ G.neighborFinset u ∩ N2 G v, ∑ w ∈ G.neighborFinset v,
            (if G.Adj u w ∧ G.Adj w z then 1 else 0) := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Finset.inter_comm]
        have hfl : (G.neighborFinset v).filter (fun w => w ∈ G.neighborFinset u) =
            G.neighborFinset v ∩ G.neighborFinset u := by ext w; simp
        rw [← hfl, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        simp only [SimpleGraph.mem_neighborFinset]
        split_ifs <;> tauto
      rw [hstep1, Finset.inter_comm]
      have hfl2 : (N2 G v).filter (fun z => z ∈ G.neighborFinset u) = N2 G v ∩ G.neighborFinset u := by
        ext z; simp
      rw [← hfl2, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      simp only [SimpleGraph.mem_neighborFinset]
      by_cases huz : G.Adj u z
      · simp [huz]
      · simp [huz]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    unfold twoE_sub
    have hR : ∑ u ∈ G.neighborFinset z ∩ G.neighborFinset v,
        (G.neighborFinset u ∩ (G.neighborFinset z ∩ G.neighborFinset v)).card =
        ∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset v,
          if G.Adj u w ∧ G.Adj u z ∧ G.Adj w z then 1 else 0 := by
      have hfl : G.neighborFinset z ∩ G.neighborFinset v =
          (G.neighborFinset v).filter (fun u => u ∈ G.neighborFinset z) := by ext u; simp [and_comm]
      rw [Finset.sum_congr hfl (fun _ _ => rfl), Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [SimpleGraph.mem_neighborFinset]
      by_cases hzu : G.Adj z u
      · have huz : G.Adj u z := G.adj_symm hzu
        simp only [hzu, huz, ↓reduceIte, true_and]
        have hflw : (G.neighborFinset v).filter (fun w => G.Adj u w ∧ G.Adj w z) =
            G.neighborFinset u ∩ (G.neighborFinset z ∩ G.neighborFinset v) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
          tauto
        rw [← hflw, Finset.card_eq_sum_ones, Finset.sum_filter]
      · have huz : ¬ G.Adj u z := fun h => hzu (G.adj_symm h)
        simp [hzu, huz]
    exact hR.symm
  rw [hdouble] at h12
  by_contra hlt
  push_neg at hlt
  rw [fv_sub_N2_card_eq] at hlt
  by_cases hex4 : ∃ z0 ∈ N2 G v, (G.neighborFinset z0 ∩ G.neighborFinset v).card = 4
  · rcases hex4 with ⟨z0, hz0, hcard4⟩
    have hother : ∀ z ∈ (N2 G v).erase z0, (G.neighborFinset z ∩ G.neighborFinset v).card = 1 := by
      intro z hz
      have hne : z ≠ z0 := (Finset.mem_erase.mp hz).1
      have hzN2 : z ∈ N2 G v := Finset.mem_of_mem_erase hz
      have h1 := one_le_deg_in_nb_of_mem_N2 G hzN2
      have hsub : ({z0, z} : Finset V) ⊆ N2 G v := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        (f := fun w => (G.neighborFinset w ∩ G.neighborFinset v).card - 1)
      rw [Finset.sum_pair hne.symm] at hle
      omega
    have hsplit : ∑ z ∈ N2 G v, twoE_sub G (G.neighborFinset z ∩ G.neighborFinset v) =
        twoE_sub G (G.neighborFinset z0 ∩ G.neighborFinset v) +
        ∑ z ∈ (N2 G v).erase z0, twoE_sub G (G.neighborFinset z ∩ G.neighborFinset v) :=
      (Finset.add_sum_erase _ _ hz0).symm
    have hzero : ∑ z ∈ (N2 G v).erase z0, twoE_sub G (G.neighborFinset z ∩ G.neighborFinset v) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have hle := twoE_sub_le_clique G (G.neighborFinset z ∩ G.neighborFinset v)
      rw [hother z hz] at hle
      omega
    have hnotcl := hnoK4 (G.neighborFinset z0 ∩ G.neighborFinset v) Finset.inter_subset_right hcard4
    have hle10 := twoE_sub_add_two_le_of_not_clique G (G.neighborFinset z0 ∩ G.neighborFinset v) hnotcl
    rw [hcard4] at hle10
    omega
  · push_neg at hex4
    have hbound : ∀ z ∈ N2 G v,
        twoE_sub G (G.neighborFinset z ∩ G.neighborFinset v) ≤
        3 * ((G.neighborFinset z ∩ G.neighborFinset v).card - 1) := by
      intro z hz
      have hle3 : (G.neighborFinset z ∩ G.neighborFinset v).card - 1 ≤ 3 := by
        have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
          (f := fun w => (G.neighborFinset w ∩ G.neighborFinset v).card - 1)
        omega
      have hne4 := hex4 z hz
      have h1 := one_le_deg_in_nb_of_mem_N2 G hz
      have hcl := twoE_sub_le_clique G (G.neighborFinset z ∩ G.neighborFinset v)
      have hc3 : (G.neighborFinset z ∩ G.neighborFinset v).card ≤ 3 := by omega
      interval_cases h : (G.neighborFinset z ∩ G.neighborFinset v).card
      · omega
      · omega
      · omega
    have htot : ∑ z ∈ N2 G v, twoE_sub G (G.neighborFinset z ∩ G.neighborFinset v) ≤
        3 * ∑ z ∈ N2 G v, ((G.neighborFinset z ∩ G.neighborFinset v).card - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hbound
    omega

/- ===================== LEMMA 19 (claim_10) ===================== -/

lemma shared_of_cross_edge {V : Type*} [Fintype V] (G : SimpleGraph V) {v u : V}
    (hu : u ∈ G.neighborFinset v)
    (hcross : ∃ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
      ∃ z ∈ G.neighborFinset u ∩ N2 G v, G.Adj w z) :
    ∃ z ∈ N2 G v, G.Adj u z ∧ ∃ w ∈ G.neighborFinset v, w ≠ u ∧ G.Adj w z := by
  rcases hcross with ⟨w, hw, z, hz, hwz⟩
  rcases Finset.mem_inter.mp hw with ⟨huw, hvw⟩
  rcases Finset.mem_inter.mp hz with ⟨huz, hzN2⟩
  exact ⟨z, hzN2, (SimpleGraph.mem_neighborFinset G u z).mp huz, w, hvw,
    (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u w).mp huw)).symm, hwz⟩

lemma nb_split_at_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) {v u : V}
    (hu : u ∈ G.neighborFinset v) :
    Disjoint (insert v (G.neighborFinset u ∩ G.neighborFinset v)) (G.neighborFinset u ∩ N2 G v) ∧
    insert v (G.neighborFinset u ∩ G.neighborFinset v) ∪ (G.neighborFinset u ∩ N2 G v) =
      G.neighborFinset u ∧
    (insert v (G.neighborFinset u ∩ G.neighborFinset v)).card = innerDeg G v u + 1 := by
  have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
  have huv : G.Adj u v := G.adj_symm hvu
  have hv_not_in : v ∉ G.neighborFinset u ∩ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset, N2,
      Finset.mem_filter] at h1 h2
    rcases h1 with rfl | ⟨_, hvw⟩
    · exact h2.2.2.1 rfl
    · exact h2.2.2.2.1 hvw
  · ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ((rfl | ⟨huw, _⟩) | ⟨huw, _⟩)
      · exact huv
      · exact huw
      · exact huw
    · intro huw
      by_cases hwv : w = v
      · exact Or.inl (Or.inl hwv)
      · by_cases hvw : G.Adj v w
        · exact Or.inl (Or.inr ⟨huw, hvw⟩)
        · exact Or.inr ⟨huw, mem_N2_of_adj_neighbor G hvu huw hwv hvw⟩
  · rw [Finset.card_insert_of_notMem hv_not_in]
    rfl

lemma no_cross_indeg2_deg8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : G.IsRegularOfDegree 8)
    (hind : ∀ x : V, ∀ y ∈ G.neighborFinset x, innerDeg G x y ≤ 3)
    {v u : V} (hu : u ∈ G.neighborFinset v) (h2 : innerDeg G v u = 2)
    (hno : ∀ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
      ∀ z ∈ G.neighborFinset u ∩ N2 G v, ¬ G.Adj w z) :
    36 ≤ fv G u := by
  have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
  obtain ⟨hdisj, hunion, hcardA⟩ := nb_split_at_neighbor G hu
  set A := insert v (G.neighborFinset u ∩ G.neighborFinset v)
  set B := G.neighborFinset u ∩ N2 G v
  have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · have hbN2 := (Finset.mem_inter.mp hb).2
      simp only [N2, Finset.mem_filter] at hbN2
      exact hbN2.2.2.1 hadj
    · exact hno a ha' b hb hadj
  have hA3 : A.card = 3 := by omega
  have hB5 : B.card = 5 := by
    have h8 : (G.neighborFinset u).card = 8 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq u]
    rw [← hunion, Finset.card_union_of_disjoint hdisj] at h8
    omega
  have h2e : twoE_sub G (G.neighborFinset u) = twoE_sub G A + twoE_sub G B := by
    rw [← hunion]
    exact twoE_sub_union_of_no_cross G A B hdisj hnoAB
  have hA_le : twoE_sub G A ≤ 6 := by
    have := twoE_sub_le_clique G A; rw [hA3] at this; omega
  have hB_le : twoE_sub G B ≤ 15 := by
    have : ∀ b ∈ B, (G.neighborFinset b ∩ B).card ≤ 3 := by
      intro b hb
      have hb_nb : b ∈ G.neighborFinset u := (Finset.mem_inter.mp hb).1
      have hsub : G.neighborFinset b ∩ B ⊆ G.neighborFinset b ∩ G.neighborFinset u := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1⟩
      exact le_trans (Finset.card_le_card hsub) (hind u b hb_nb)
    calc twoE_sub G B ≤ ∑ _b ∈ B, 3 := Finset.sum_le_sum this
      _ = 15 := by simp [hB5]
  have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg u
  have hev := even_twoE_sub G (G.neighborFinset u)
  rcases hev with ⟨m, hm⟩
  omega

lemma no_cross_bridge_end_deg8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : G.IsRegularOfDegree 8)
    {v u x1 x2 y : V} (hu : u ∈ G.neighborFinset v) (h3 : innerDeg G v u = 3)
    (hx1 : x1 ∈ G.neighborFinset u ∩ G.neighborFinset v)
    (hx2 : x2 ∈ G.neighborFinset u ∩ G.neighborFinset v)
    (hy : y ∈ G.neighborFinset u ∩ G.neighborFinset v)
    (hx12 : x1 ≠ x2) (hy1 : y ≠ x1) (hy2 : y ≠ x2)
    (hny1 : ¬ G.Adj y x1) (hny2 : ¬ G.Adj y x2)
    (hno : ∀ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
      ∀ z ∈ G.neighborFinset u ∩ N2 G v, ¬ G.Adj w z) :
    36 ≤ fv G u := by
  obtain ⟨hdisj, hunion, hcardA⟩ := nb_split_at_neighbor G hu
  set A := insert v (G.neighborFinset u ∩ G.neighborFinset v)
  set B := G.neighborFinset u ∩ N2 G v
  have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · have hbN2 := (Finset.mem_inter.mp hb).2
      simp only [N2, Finset.mem_filter] at hbN2
      exact hbN2.2.2.1 hadj
    · exact hno a ha' b hb hadj
  have hA4 : A.card = 4 := by omega
  have hB4 : B.card = 4 := by
    have h8 : (G.neighborFinset u).card = 8 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq u]
    rw [← hunion, Finset.card_union_of_disjoint hdisj] at h8
    omega
  have h2e : twoE_sub G (G.neighborFinset u) = twoE_sub G A + twoE_sub G B := by
    rw [← hunion]
    exact twoE_sub_union_of_no_cross G A B hdisj hnoAB
  have hA_le : twoE_sub G A ≤ 8 := by
    have hle := twoE_sub_add_four_le_of_two_nonadj G A
      (Finset.mem_insert_of_mem hy) (Finset.mem_insert_of_mem hx1) (Finset.mem_insert_of_mem hx2)
      hy1 hy2 hx12 hny1 hny2
    rw [hA4] at hle
    omega
  have hB_le : twoE_sub G B ≤ 12 := by
    have := twoE_sub_le_clique G B; rw [hB4] at this; omega
  have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg u
  omega

theorem prove_claim_10 : claim_10 := by
  intro V _ G hreg hind ⟨v, hv⟩
  by_contra hno_res
  push_neg at hno_res
  have hfv_le34 : ∀ w : V, fv G w ≤ 34 := by
    intro w
    have h1 := hno_res w
    have h2 := N2_card_le_fv G w
    have ⟨_, hev⟩ := twoE_nb_add_fv_regular G hreg w
    rcases hev with ⟨m, hm⟩
    omega
  rcases hv with ⟨X, u1, u2, hXsub, hu1X, hu2Y, hu12, hbridge, hcond⟩
  set Y := G.neighborFinset v \ X
  have hdisjXY : Disjoint X Y := Finset.disjoint_sdiff
  have hunionXY : X ∪ Y = G.neighborFinset v := Finset.union_sdiff_of_subset hXsub
  have hdeg8 : (G.neighborFinset v).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
  have hsumXY : X.card + Y.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisjXY, hunionXY, hdeg8]
  -- WLOG |X| <= |Y| by symmetry
  suffices hmain : ∀ (X1 X2 : Finset V) (a1 a2 : V),
      Disjoint X1 X2 → X1 ∪ X2 = G.neighborFinset v → X1.card ≤ X2.card →
      a1 ∈ X1 → a2 ∈ X2 → G.Adj a1 a2 →
      (∀ x ∈ X1, ∀ y ∈ X2, G.Adj x y → x = a1 ∧ y = a2) →
      (X1.card = X2.card ∨ (innerDeg G v a1 = 3 ∧ innerDeg G v a2 = 3)) → False by
    by_cases hle : X.card ≤ Y.card
    · exact hmain X Y u1 u2 hdisjXY hunionXY hle hu1X hu2Y hu12 hbridge hcond
    · refine hmain Y X u2 u1 hdisjXY.symm (by rw [Finset.union_comm]; exact hunionXY)
        (by omega) hu2Y hu1X (G.adj_symm hu12)
        (fun y hy x hx hadj => (hbridge x hx y hy (G.adj_symm hadj)).symm) ?_
      rcases hcond with heq | ⟨h1, h2⟩
      · exact Or.inl heq.symm
      · exact Or.inr ⟨h2, h1⟩
  intro X1 X2 a1 a2 hdisj hux hle ha1 ha2 ha12 hbr hcond
  have hsum : X1.card + X2.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj, hux, hdeg8]
  have ha1_nb : a1 ∈ G.neighborFinset v := hux ▸ Finset.mem_union_left X2 ha1
  have ha2_nb : a2 ∈ G.neighborFinset v := hux ▸ Finset.mem_union_right X1 ha2
  -- Inner-degree of x in X1 \ {a1} is <= X1.card - 1, and innerDeg(a1) <= X1.card
  have hind_X1_other : ∀ x ∈ X1, x ≠ a1 →
      G.neighborFinset x ∩ G.neighborFinset v ⊆ X1.erase x := by
    intro x hx hxa w hw
    rcases Finset.mem_inter.mp hw with ⟨hxw, hwv⟩
    have hxw' : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp hxw
    have hwX1 : w ∈ X1 := by
      rw [← hux] at hwv
      rcases Finset.mem_union.mp hwv with h1 | h2
      · exact h1
      · exact absurd (hbr x hx w h2 hxw').1 hxa
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hxw').symm, hwX1⟩
  have hind_a1_sub : G.neighborFinset a1 ∩ G.neighborFinset v ⊆ insert a2 (X1.erase a1) := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨haw, hwv⟩
    have haw' : G.Adj a1 w := (SimpleGraph.mem_neighborFinset G a1 w).mp haw
    rw [← hux] at hwv
    rcases Finset.mem_union.mp hwv with h1 | h2
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj haw').symm, h1⟩)
    · rw [(hbr a1 ha1 w h2 haw').2]
      exact Finset.mem_insert_self a2 _
  have hind_a1_le : innerDeg G v a1 ≤ X1.card := by
    unfold innerDeg
    have h1 := Finset.card_le_card hind_a1_sub
    have h2 : (insert a2 (X1.erase a1)).card ≤ (X1.erase a1).card + 1 := Finset.card_insert_le _ _
    rw [Finset.card_erase_of_mem ha1] at h2
    have hpos : 1 ≤ X1.card := Finset.card_pos.mpr ⟨a1, ha1⟩
    omega
  have hX1_ge3 : 3 ≤ X1.card := by
    rcases hcond with heq | ⟨h1, _⟩
    · omega
    · omega
  -- Helper: twoE_sub at v is >= 22 (since fv v <= 34)
  have h2ev_ge22 : 22 ≤ twoE_sub G (G.neighborFinset v) := by
    have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg v
    have := hfv_le34 v
    omega
  -- Helper: any u in N(v) with innerDeg 2 must have a cross edge (else fv u >= 36)
  have hcross_of_ind2 : ∀ u ∈ G.neighborFinset v, innerDeg G v u = 2 →
      ∃ z ∈ N2 G v, G.Adj u z ∧ ∃ w ∈ G.neighborFinset v, w ≠ u ∧ G.Adj w z := by
    intro u hu h2
    by_contra hno
    have hno' : ∀ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
        ∀ z ∈ G.neighborFinset u ∩ N2 G v, ¬ G.Adj w z := by
      intro w hw z hz hadj
      exact hno (shared_of_cross_edge G hu ⟨w, hw, z, hz, hadj⟩)
    have := no_cross_indeg2_deg8 G hreg hind hu h2 hno'
    have := hfv_le34 u
    omega
  -- Helper: bridge endpoint a1 (or a2) with innerDeg 3 must have a cross edge
  have hcross_of_bridge_a1 : innerDeg G v a1 = 3 →
      ∃ z ∈ N2 G v, G.Adj a1 z ∧ ∃ w ∈ G.neighborFinset v, w ≠ a1 ∧ G.Adj w z := by
    intro ha1_3
    have ha2_in : a2 ∈ G.neighborFinset a1 ∩ G.neighborFinset v :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a1 a2).mpr ha12, ha2_nb⟩
    have hrest_card : ((G.neighborFinset a1 ∩ G.neighborFinset v).erase a2).card = 2 := by
      rw [Finset.card_erase_of_mem ha2_in]; exact by unfold innerDeg at ha1_3; omega
    obtain ⟨x1, x2, hx12, hpair⟩ := Finset.card_eq_two.mp hrest_card
    have hx1_mem : x1 ∈ (G.neighborFinset a1 ∩ G.neighborFinset v).erase a2 := by rw [hpair]; simp
    have hx2_mem : x2 ∈ (G.neighborFinset a1 ∩ G.neighborFinset v).erase a2 := by rw [hpair]; simp
    have hx1_in : x1 ∈ G.neighborFinset a1 ∩ G.neighborFinset v := Finset.mem_of_mem_erase hx1_mem
    have hx2_in : x2 ∈ G.neighborFinset a1 ∩ G.neighborFinset v := Finset.mem_of_mem_erase hx2_mem
    have hx1_X1 : x1 ∈ X1 := by
      have hsub := hind_a1_sub hx1_in
      rcases Finset.mem_insert.mp hsub with h | h
      · exact absurd h (Finset.mem_erase.mp hx1_mem).1
      · exact Finset.mem_of_mem_erase h
    have hx2_X1 : x2 ∈ X1 := by
      have hsub := hind_a1_sub hx2_in
      rcases Finset.mem_insert.mp hsub with h | h
      · exact absurd h (Finset.mem_erase.mp hx2_mem).1
      · exact Finset.mem_of_mem_erase h
    have hx1_ne_a1 : x1 ≠ a1 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a1 x1).mp (Finset.mem_inter.mp hx1_in).1)).symm
    have hx2_ne_a1 : x2 ≠ a1 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a1 x2).mp (Finset.mem_inter.mp hx2_in).1)).symm
    have hna2x1 : ¬ G.Adj a2 x1 := fun h => hx1_ne_a1 (hbr x1 hx1_X1 a2 ha2 (G.adj_symm h)).1
    have hna2x2 : ¬ G.Adj a2 x2 := fun h => hx2_ne_a1 (hbr x2 hx2_X1 a2 ha2 (G.adj_symm h)).1
    by_contra hno
    have hno' : ∀ w ∈ G.neighborFinset a1 ∩ G.neighborFinset v,
        ∀ z ∈ G.neighborFinset a1 ∩ N2 G v, ¬ G.Adj w z := by
      intro w hw z hz hadj
      exact hno (shared_of_cross_edge G ha1_nb ⟨w, hw, z, hz, hadj⟩)
    have := no_cross_bridge_end_deg8 G hreg ha1_nb ha1_3 hx1_in hx2_in ha2_in
      hx12 (Finset.mem_erase.mp hx1_mem).1.symm (Finset.mem_erase.mp hx2_mem).1.symm
      hna2x1 hna2x2 hno'
    have := hfv_le34 a1
    omega
  have hcross_of_bridge_a2 : innerDeg G v a2 = 3 →
      ∃ z ∈ N2 G v, G.Adj a2 z ∧ ∃ w ∈ G.neighborFinset v, w ≠ a2 ∧ G.Adj w z := by
    intro ha2_3
    have ha1_in : a1 ∈ G.neighborFinset a2 ∩ G.neighborFinset v :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a2 a1).mpr (G.adj_symm ha12), ha1_nb⟩
    have hrest_card : ((G.neighborFinset a2 ∩ G.neighborFinset v).erase a1).card = 2 := by
      rw [Finset.card_erase_of_mem ha1_in]; exact by unfold innerDeg at ha2_3; omega
    obtain ⟨x1, x2, hx12, hpair⟩ := Finset.card_eq_two.mp hrest_card
    have hx1_mem : x1 ∈ (G.neighborFinset a2 ∩ G.neighborFinset v).erase a1 := by rw [hpair]; simp
    have hx2_mem : x2 ∈ (G.neighborFinset a2 ∩ G.neighborFinset v).erase a1 := by rw [hpair]; simp
    have hx1_in : x1 ∈ G.neighborFinset a2 ∩ G.neighborFinset v := Finset.mem_of_mem_erase hx1_mem
    have hx2_in : x2 ∈ G.neighborFinset a2 ∩ G.neighborFinset v := Finset.mem_of_mem_erase hx2_mem
    have hx1_X2 : x1 ∈ X2 := by
      have hwv := (Finset.mem_inter.mp hx1_in).2
      rw [← hux] at hwv
      rcases Finset.mem_union.mp hwv with h1 | h2
      · exfalso
        have := (hbr x1 h1 a2 ha2 (G.adj_symm ((SimpleGraph.mem_neighborFinset G a2 x1).mp (Finset.mem_inter.mp hx1_in).1))).1
        exact (Finset.mem_erase.mp hx1_mem).1 this
      · exact h2
    have hx2_X2 : x2 ∈ X2 := by
      have hwv := (Finset.mem_inter.mp hx2_in).2
      rw [← hux] at hwv
      rcases Finset.mem_union.mp hwv with h1 | h2
      · exfalso
        have := (hbr x2 h1 a2 ha2 (G.adj_symm ((SimpleGraph.mem_neighborFinset G a2 x2).mp (Finset.mem_inter.mp hx2_in).1))).1
        exact (Finset.mem_erase.mp hx2_mem).1 this
      · exact h2
    have hx1_ne_a2 : x1 ≠ a2 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a2 x1).mp (Finset.mem_inter.mp hx1_in).1)).symm
    have hx2_ne_a2 : x2 ≠ a2 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a2 x2).mp (Finset.mem_inter.mp hx2_in).1)).symm
    have hna1x1 : ¬ G.Adj a1 x1 := fun h => hx1_ne_a2 (hbr a1 ha1 x1 hx1_X2 h).2
    have hna1x2 : ¬ G.Adj a1 x2 := fun h => hx2_ne_a2 (hbr a1 ha1 x2 hx2_X2 h).2
    by_contra hno
    have hno' : ∀ w ∈ G.neighborFinset a2 ∩ G.neighborFinset v,
        ∀ z ∈ G.neighborFinset a2 ∩ N2 G v, ¬ G.Adj w z := by
      intro w hw z hz hadj
      exact hno (shared_of_cross_edge G ha2_nb ⟨w, hw, z, hz, hadj⟩)
    have := no_cross_bridge_end_deg8 G hreg ha2_nb ha2_3 hx1_in hx2_in ha1_in
      hx12 (Finset.mem_erase.mp hx1_mem).1.symm (Finset.mem_erase.mp hx2_mem).1.symm
      hna1x1 hna1x2 hno'
    have := hfv_le34 a2
    omega
  -- Now split on X1.card = 3 vs X1.card = 4
  have hcases : X1.card = 3 ∨ X1.card = 4 := by omega
  rcases hcases with hX1_3 | hX1_4
  · -- Case |X1| = 3, |X2| = 5
    have h33 : innerDeg G v a1 = 3 ∧ innerDeg G v a2 = 3 := by
      rcases hcond with heq | h33
      · omega
      · exact h33
    have hrest2 : (X1.erase a1).card = 2 := by rw [Finset.card_erase_of_mem ha1]; omega
    obtain ⟨b1, b2, hb12, hX1pair⟩ := Finset.card_eq_two.mp hrest2
    have hb1_e : b1 ∈ X1.erase a1 := by rw [hX1pair]; simp
    have hb2_e : b2 ∈ X1.erase a1 := by rw [hX1pair]; simp
    have hb1_X1 : b1 ∈ X1 := Finset.mem_of_mem_erase hb1_e
    have hb2_X1 : b2 ∈ X1 := Finset.mem_of_mem_erase hb2_e
    have hb1_nb : b1 ∈ G.neighborFinset v := hux ▸ Finset.mem_union_left X2 hb1_X1
    have hb2_nb : b2 ∈ G.neighborFinset v := hux ▸ Finset.mem_union_left X2 hb2_X1
    have hb1_le2 : innerDeg G v b1 ≤ 2 := by
      have := Finset.card_le_card (hind_X1_other b1 hb1_X1 (Finset.mem_erase.mp hb1_e).1)
      rw [Finset.card_erase_of_mem hb1_X1] at this; unfold innerDeg; omega
    have hb2_le2 : innerDeg G v b2 ≤ 2 := by
      have := Finset.card_le_card (hind_X1_other b2 hb2_X1 (Finset.mem_erase.mp hb2_e).1)
      rw [Finset.card_erase_of_mem hb2_X1] at this; unfold innerDeg; omega
    -- Since twoE_sub >= 22 and every vertex has innerDeg <= 3, b1 and b2 must BOTH have innerDeg = 2 and fv v = 34!
    have hsum_le : twoE_sub G (G.neighborFinset v) ≤ innerDeg G v b1 + innerDeg G v b2 + 18 := by
      have hsplit : twoE_sub G (G.neighborFinset v) =
          innerDeg G v b1 + innerDeg G v b2 +
          ∑ u ∈ ((G.neighborFinset v).erase b1).erase b2, innerDeg G v u := by
        unfold twoE_sub innerDeg
        have hb2' : b2 ∈ (G.neighborFinset v).erase b1 := Finset.mem_erase.mpr ⟨hb12.symm, hb2_nb⟩
        rw [← Finset.add_sum_erase _ _ hb1_nb, ← Finset.add_sum_erase _ _ hb2']
        omega
      have hrest_le : ∑ u ∈ ((G.neighborFinset v).erase b1).erase b2, innerDeg G v u ≤ 18 := by
        calc ∑ u ∈ ((G.neighborFinset v).erase b1).erase b2, innerDeg G v u
            ≤ ∑ _u ∈ ((G.neighborFinset v).erase b1).erase b2, 3 :=
              Finset.sum_le_sum (fun u hu => hind v u
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
          _ = 18 := by
              have hb2' : b2 ∈ (G.neighborFinset v).erase b1 := Finset.mem_erase.mpr ⟨hb12.symm, hb2_nb⟩
              rw [Finset.sum_const, Finset.card_erase_of_mem hb2', Finset.card_erase_of_mem hb1_nb, hdeg8]
              simp
      omega
    have hb1_eq2 : innerDeg G v b1 = 2 := by omega
    have hb2_eq2 : innerDeg G v b2 = 2 := by omega
    have hfv34 : fv G v = 34 := by
      have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg v
      have := hfv_le34 v
      omega
    -- All four {a1, a2, b1, b2} are distinct and have shared N2 neighbors!
    set S4 : Finset V := {a1, a2, b1, b2}
    have ha1a2 : a1 ≠ a2 := G.ne_of_adj ha12
    have ha1b1 : a1 ≠ b1 := (Finset.mem_erase.mp hb1_e).1.symm
    have ha1b2 : a1 ≠ b2 := (Finset.mem_erase.mp hb2_e).1.symm
    have ha2b1 : a2 ≠ b1 := fun h => Finset.disjoint_left.mp hdisj hb1_X1 (h ▸ ha2)
    have ha2b2 : a2 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj hb2_X1 (h ▸ ha2)
    have hS4_card : S4.card = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hb12]
      · simp [ha2b1, ha2b2]
      · simp [ha1a2, ha1b1, ha1b2]
    have hS4_sub : S4 ⊆ G.neighborFinset v := by
      intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hdiff2 : 2 ≤ fv G v - (N2 G v).card := by
      refine two_le_fv_sub_N2_of_four_shared G v S4 hS4_sub (by omega) ?_
      intro u hu
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hcross_of_bridge_a1 h33.1
      · exact hcross_of_bridge_a2 h33.2
      · exact hcross_of_ind2 u hb1_nb hb1_eq2
      · exact hcross_of_ind2 u hb2_nb hb2_eq2
    have := hno_res v
    omega
  · -- Case |X1| = 4, |X2| = 4
    have hX2_4 : X2.card = 4 := by omega
    -- In any 4-vertex side X_i with 1 outgoing bridge edge, sum of inner-degrees in X_i is odd,
    -- hence there is a vertex w_i in X_i \ {a_i} with innerDeg <= 2, AND a_i has innerDeg = 3 (if f_v <= 34).
    have hex_low_X1 : ∃ w1 ∈ X1, innerDeg G v w1 ≤ 2 := by
      by_contra hall3
      push_neg at hall3
      -- sum of degrees inside G[X1] is (sum innerDeg) - 1 = 12 - 1 = 11 (odd!), impossible!
      have hdeg_in : ∑ x ∈ X1, (G.neighborFinset x ∩ X1).card = 11 := by
        have ha1_eq : (G.neighborFinset a1 ∩ X1).card = 2 := by
          have ha1_3 : innerDeg G v a1 = 3 := le_antisymm (hind v a1 ha1_nb) (hall3 a1 ha1)
          have hpart : G.neighborFinset a1 ∩ G.neighborFinset v = insert a2 (G.neighborFinset a1 ∩ X1) := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨haw, hwv⟩
              rw [← hux] at hwv
              rcases Finset.mem_union.mp hwv with h1 | h2
              · exact Or.inr ⟨haw, h1⟩
              · exact Or.inl (hbr a1 ha1 w h2 ((SimpleGraph.mem_neighborFinset G a1 w).mp haw)).2
            · rintro (rfl | ⟨haw, hw1⟩)
              · exact ⟨(SimpleGraph.mem_neighborFinset G a1 w).mpr ha12, ha2_nb⟩
              · exact ⟨haw, hux ▸ Finset.mem_union_left X2 hw1⟩
          have ha2_not : a2 ∉ G.neighborFinset a1 ∩ X1 := fun h =>
            Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h).2 ha2
          unfold innerDeg at ha1_3
          rw [hpart, Finset.card_insert_of_notMem ha2_not] at ha1_3
          omega
        have hother_eq : ∀ x ∈ X1.erase a1, (G.neighborFinset x ∩ X1).card = 3 := by
          intro x hx
          have hx1 : x ∈ X1 := Finset.mem_of_mem_erase hx
          have hxn : x ≠ a1 := (Finset.mem_erase.mp hx).1
          have hx_nb : x ∈ G.neighborFinset v := hux ▸ Finset.mem_union_left X2 hx1
          have hx3 : innerDeg G v x = 3 := le_antisymm (hind v x hx_nb) (hall3 x hx1)
          have heq : G.neighborFinset x ∩ G.neighborFinset v = G.neighborFinset x ∩ X1 := by
            ext w; simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hxw, hwv⟩
              rw [← hux] at hwv
              rcases Finset.mem_union.mp hwv with h1 | h2
              · exact ⟨hxw, h1⟩
              · exact absurd (hbr x hx1 w h2 ((SimpleGraph.mem_neighborFinset G x w).mp hxw)).1 hxn
            · rintro ⟨hxw, hw1⟩; exact ⟨hxw, hux ▸ Finset.mem_union_left X2 hw1⟩
          unfold innerDeg at hx3
          rw [heq] at hx3
          exact hx3
        rw [← Finset.add_sum_erase _ _ ha1, ha1_eq, Finset.sum_congr rfl hother_eq]
        rw [Finset.sum_const, Finset.card_erase_of_mem ha1, hX1_4]
        simp
      have hev := even_twoE_sub G X1
      unfold twoE_sub at hev
      rw [hdeg_in] at hev
      rcases hev with ⟨m, hm⟩
      omega
    have hex_low_X2 : ∃ w2 ∈ X2, innerDeg G v w2 ≤ 2 := by
      by_contra hall3
      push_neg at hall3
      have hdeg_in : ∑ x ∈ X2, (G.neighborFinset x ∩ X2).card = 11 := by
        have ha2_eq : (G.neighborFinset a2 ∩ X2).card = 2 := by
          have ha2_3 : innerDeg G v a2 = 3 := le_antisymm (hind v a2 ha2_nb) (hall3 a2 ha2)
          have hpart : G.neighborFinset a2 ∩ G.neighborFinset v = insert a1 (G.neighborFinset a2 ∩ X2) := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨haw, hwv⟩
              rw [← hux] at hwv
              rcases Finset.mem_union.mp hwv with h1 | h2
              · exact Or.inl (hbr w h1 a2 ha2 (G.adj_symm ((SimpleGraph.mem_neighborFinset G a2 w).mp haw))).1
              · exact Or.inr ⟨haw, h2⟩
            · rintro (rfl | ⟨haw, hw2⟩)
              · exact ⟨(SimpleGraph.mem_neighborFinset G a2 w).mpr (G.adj_symm ha12), ha1_nb⟩
              · exact ⟨haw, hux ▸ Finset.mem_union_right X1 hw2⟩
          have ha1_not : a1 ∉ G.neighborFinset a2 ∩ X2 := fun h =>
            Finset.disjoint_left.mp hdisj ha1 (Finset.mem_inter.mp h).2
          unfold innerDeg at ha2_3
          rw [hpart, Finset.card_insert_of_notMem ha1_not] at ha2_3
          omega
        have hother_eq : ∀ x ∈ X2.erase a2, (G.neighborFinset x ∩ X2).card = 3 := by
          intro x hx
          have hx2 : x ∈ X2 := Finset.mem_of_mem_erase hx
          have hxn : x ≠ a2 := (Finset.mem_erase.mp hx).1
          have hx_nb : x ∈ G.neighborFinset v := hux ▸ Finset.mem_union_right X1 hx2
          have hx3 : innerDeg G v x = 3 := le_antisymm (hind v x hx_nb) (hall3 x hx2)
          have heq : G.neighborFinset x ∩ G.neighborFinset v = G.neighborFinset x ∩ X2 := by
            ext w; simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hxw, hwv⟩
              rw [← hux] at hwv
              rcases Finset.mem_union.mp hwv with h1 | h2
              · exact absurd (hbr w h1 x hx2 (G.adj_symm ((SimpleGraph.mem_neighborFinset G x w).mp hxw))).2 hxn
              · exact ⟨hxw, h2⟩
            · rintro ⟨hxw, hw2⟩; exact ⟨hxw, hux ▸ Finset.mem_union_right X1 hw2⟩
          unfold innerDeg at hx3
          rw [heq] at hx3
          exact hx3
        rw [← Finset.add_sum_erase _ _ ha2, ha2_eq, Finset.sum_congr rfl hother_eq]
        rw [Finset.sum_const, Finset.card_erase_of_mem ha2, hX2_4]
        simp
      have hev := even_twoE_sub G X2
      unfold twoE_sub at hev
      rw [hdeg_in] at hev
      rcases hev with ⟨m, hm⟩
      omega
    rcases hex_low_X1 with ⟨w1, hw1X1, hw1_le2⟩
    rcases hex_low_X2 with ⟨w2, hw2X2, hw2_le2⟩
    have hw1_nb : w1 ∈ G.neighborFinset v := hux ▸ Finset.mem_union_left X2 hw1X1
    have hw2_nb : w2 ∈ G.neighborFinset v := hux ▸ Finset.mem_union_right X1 hw2X2
    have hw12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hdisj hw1X1 (h ▸ hw2X2)
    -- Every other vertex in N(v) \ {w1, w2} must have innerDeg = 3, and w1, w2 have innerDeg = 2, and fv v = 34!
    have hsplit : twoE_sub G (G.neighborFinset v) =
        innerDeg G v w1 + innerDeg G v w2 +
        ∑ u ∈ ((G.neighborFinset v).erase w1).erase w2, innerDeg G v u := by
      unfold twoE_sub innerDeg
      have hw2' : w2 ∈ (G.neighborFinset v).erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2_nb⟩
      rw [← Finset.add_sum_erase _ _ hw1_nb, ← Finset.add_sum_erase _ _ hw2']
      omega
    have hrest_le : ∑ u ∈ ((G.neighborFinset v).erase w1).erase w2, innerDeg G v u ≤ 18 := by
      calc ∑ u ∈ ((G.neighborFinset v).erase w1).erase w2, innerDeg G v u
          ≤ ∑ _u ∈ ((G.neighborFinset v).erase w1).erase w2, 3 :=
            Finset.sum_le_sum (fun u hu => hind v u
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
        _ = 18 := by
            have hw2' : w2 ∈ (G.neighborFinset v).erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2_nb⟩
            rw [Finset.sum_const, Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1_nb, hdeg8]
            simp
    have hw1_eq2 : innerDeg G v w1 = 2 := by omega
    have hw2_eq2 : innerDeg G v w2 = 2 := by omega
    have hfv34 : fv G v = 34 := by
      have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg v
      have := hfv_le34 v
      omega
    have hall_other3 : ∀ u ∈ ((G.neighborFinset v).erase w1).erase w2, innerDeg G v u = 3 := by
      intro u hu
      have hu_nb : u ∈ G.neighborFinset v := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
      have hle3 := hind v u hu_nb
      by_contra hne3
      have hle2 : innerDeg G v u ≤ 2 := by omega
      have hsum_drop : ∑ x ∈ ((G.neighborFinset v).erase w1).erase w2, innerDeg G v x ≤ 17 := by
        rw [← Finset.add_sum_erase _ _ hu]
        have hsub_le : ∑ x ∈ (((G.neighborFinset v).erase w1).erase w2).erase u, innerDeg G v x ≤ 15 := by
          calc ∑ x ∈ (((G.neighborFinset v).erase w1).erase w2).erase u, innerDeg G v x
              ≤ ∑ _x ∈ (((G.neighborFinset v).erase w1).erase w2).erase u, 3 :=
                Finset.sum_le_sum (fun x hx => hind v x
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))))
            _ = 15 := by
                have hw2' : w2 ∈ (G.neighborFinset v).erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2_nb⟩
                rw [Finset.sum_const, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hw2',
                    Finset.card_erase_of_mem hw1_nb, hdeg8]
                simp
        omega
      omega
    -- Neither a1 nor a2 can equal w1 or w2 (since a 4-vertex graph cannot have degree sequence (1,3,3,3)!)
    have hw1_ne_a1 : w1 ≠ a1 := by
      intro heq
      subst heq
      -- Every x in X1 \ {w1} has innerDeg 3 inside X1 (size 4), so adjacent to ALL 3 other vertices of X1, including w1!
      have hsub_all : X1.erase w1 ⊆ G.neighborFinset w1 ∩ X1 := by
        intro x hx
        have hxX1 : x ∈ X1 := Finset.mem_of_mem_erase hx
        have hxw1 : x ≠ w1 := (Finset.mem_erase.mp hx).1
        have hxw2 : x ≠ w2 := fun h => Finset.disjoint_left.mp hdisj hxX1 (h ▸ hw2X2)
        have hx_nb : x ∈ G.neighborFinset v := hux ▸ Finset.mem_union_left X2 hxX1
        have hx3 : innerDeg G v x = 3 :=
          hall_other3 x (Finset.mem_erase.mpr ⟨hxw2, Finset.mem_erase.mpr ⟨hxw1, hx_nb⟩⟩)
        have hsub_x := hind_X1_other x hxX1 hxw1
        have hcard_eq : (G.neighborFinset x ∩ G.neighborFinset v).card = (X1.erase x).card := by
          rw [Finset.card_erase_of_mem hxX1, hX1_4]; exact hx3
        have heq_set : G.neighborFinset x ∩ G.neighborFinset v = X1.erase x :=
          Finset.eq_of_subset_of_card_le hsub_x (by omega)
        have hw1_in : w1 ∈ X1.erase x := Finset.mem_erase.mpr ⟨hxw1.symm, hw1X1⟩
        rw [← heq_set] at hw1_in
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w1 x).mpr
          (G.adj_symm ((SimpleGraph.mem_neighborFinset G x w1).mp (Finset.mem_inter.mp hw1_in).1)), hxX1⟩
      have hge3 : 3 ≤ (G.neighborFinset w1 ∩ X1).card := by
        have := Finset.card_le_card hsub_all
        rw [Finset.card_erase_of_mem hw1X1, hX1_4] at this
        exact this
      have hle_in : (G.neighborFinset w1 ∩ X1).card + 1 ≤ innerDeg G v w1 := by
        have ha2_in : a2 ∈ G.neighborFinset w1 ∩ G.neighborFinset v :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w1 a2).mpr ha12, ha2_nb⟩
        have hsub : insert a2 (G.neighborFinset w1 ∩ X1) ⊆ G.neighborFinset w1 ∩ G.neighborFinset v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha2_in
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx').1,
              hux ▸ Finset.mem_union_left X2 (Finset.mem_inter.mp hx').2⟩
        have hle := Finset.card_le_card hsub
        have ha2_not : a2 ∉ G.neighborFinset w1 ∩ X1 := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h).2 ha2
        rw [Finset.card_insert_of_notMem ha2_not] at hle
        exact hle
      omega
    have hw2_ne_a2 : w2 ≠ a2 := by
      intro heq
      subst heq
      have hsub_all : X2.erase w2 ⊆ G.neighborFinset w2 ∩ X2 := by
        intro x hx
        have hxX2 : x ∈ X2 := Finset.mem_of_mem_erase hx
        have hxw2 : x ≠ w2 := (Finset.mem_erase.mp hx).1
        have hxw1 : x ≠ w1 := fun h => Finset.disjoint_left.mp hdisj hw1X1 (h ▸ hxX2)
        have hx_nb : x ∈ G.neighborFinset v := hux ▸ Finset.mem_union_right X1 hxX2
        have hx3 : innerDeg G v x = 3 :=
          hall_other3 x (Finset.mem_erase.mpr ⟨hxw2, Finset.mem_erase.mpr ⟨hxw1, hx_nb⟩⟩)
        have hsub_x : G.neighborFinset x ∩ G.neighborFinset v ⊆ X2.erase x := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hxz, hzv⟩
          have hxz' : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hxz
          have hzX2 : z ∈ X2 := by
            rw [← hux] at hzv
            rcases Finset.mem_union.mp hzv with h1 | h2
            · exact absurd (hbr z h1 x hxX2 (G.adj_symm hxz')).2 hxw2
            · exact h2
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hxz').symm, hzX2⟩
        have hcard_eq : (G.neighborFinset x ∩ G.neighborFinset v).card = (X2.erase x).card := by
          rw [Finset.card_erase_of_mem hxX2, hX2_4]; exact hx3
        have heq_set : G.neighborFinset x ∩ G.neighborFinset v = X2.erase x :=
          Finset.eq_of_subset_of_card_le hsub_x (by omega)
        have hw2_in : w2 ∈ X2.erase x := Finset.mem_erase.mpr ⟨hxw2.symm, hw2X2⟩
        rw [← heq_set] at hw2_in
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w2 x).mpr
          (G.adj_symm ((SimpleGraph.mem_neighborFinset G x w2).mp (Finset.mem_inter.mp hw2_in).1)), hxX2⟩
      have hge3 : 3 ≤ (G.neighborFinset w2 ∩ X2).card := by
        have := Finset.card_le_card hsub_all
        rw [Finset.card_erase_of_mem hw2X2, hX2_4] at this
        exact this
      have hle_in : (G.neighborFinset w2 ∩ X2).card + 1 ≤ innerDeg G v w2 := by
        have ha1_in : a1 ∈ G.neighborFinset w2 ∩ G.neighborFinset v :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w2 a1).mpr (G.adj_symm ha12), ha1_nb⟩
        have hsub : insert a1 (G.neighborFinset w2 ∩ X2) ⊆ G.neighborFinset w2 ∩ G.neighborFinset v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha1_in
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx').1,
              hux ▸ Finset.mem_union_right X1 (Finset.mem_inter.mp hx').2⟩
        have hle := Finset.card_le_card hsub
        have ha1_not : a1 ∉ G.neighborFinset w2 ∩ X2 := fun h =>
          Finset.disjoint_left.mp hdisj ha1 (Finset.mem_inter.mp h).2
        rw [Finset.card_insert_of_notMem ha1_not] at hle
        exact hle
      omega
    have ha1_ne_w2 : a1 ≠ w2 := fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hw2X2)
    have ha2_ne_w1 : a2 ≠ w1 := fun h => Finset.disjoint_left.mp hdisj hw1X1 (h ▸ ha2)
    have ha1_3 : innerDeg G v a1 = 3 :=
      hall_other3 a1 (Finset.mem_erase.mpr ⟨ha1_ne_w2, Finset.mem_erase.mpr ⟨hw1_ne_a1.symm, ha1_nb⟩⟩)
    have ha2_3 : innerDeg G v a2 = 3 :=
      hall_other3 a2 (Finset.mem_erase.mpr ⟨hw2_ne_a2.symm, Finset.mem_erase.mpr ⟨ha2_ne_w1, ha2_nb⟩⟩)
    set S4 : Finset V := {a1, a2, w1, w2}
    have ha1a2 : a1 ≠ a2 := G.ne_of_adj ha12
    have hS4_card : S4.card = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hw12]
      · simp [ha2_ne_w1, hw2_ne_a2.symm]
      · simp [ha1a2, hw1_ne_a1.symm, ha1_ne_w2]
    have hS4_sub : S4 ⊆ G.neighborFinset v := by
      intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hdiff2 : 2 ≤ fv G v - (N2 G v).card := by
      refine two_le_fv_sub_N2_of_four_shared G v S4 hS4_sub (by omega) ?_
      intro u hu
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hcross_of_bridge_a1 ha1_3
      · exact hcross_of_bridge_a2 ha2_3
      · exact hcross_of_ind2 u hw1_nb hw1_eq2
      · exact hcross_of_ind2 u hw2_nb hw2_eq2
    have := hno_res v
    omega

/- ===================== LEMMA 20 (claim_11) ===================== -/

lemma semi_deg8_36 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hreg : G.IsRegularOfDegree 8)
    (hind : ∀ v : V, ∀ u ∈ G.neighborFinset v, innerDeg G v u ≤ 3)
    (hsemi : ∃ v : V, IsSemiCliqueType G v) :
    ∃ v : V, fv G v + (fv G v - (N2 G v).card) ≥ 36 := by
  rcases hsemi with ⟨v, X, hXsub, hX4, hXcl, hnoXY, a0, ha0, b0, hb0, hab0, hna0b0⟩
  set Y := G.neighborFinset v \ X
  have hdisjXY : Disjoint X Y := Finset.disjoint_sdiff
  have hunionXY : X ∪ Y = G.neighborFinset v := Finset.union_sdiff_of_subset hXsub
  have hdeg8 : (G.neighborFinset v).card = 8 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
  have hY4 : Y.card = 4 := by
    have := Finset.card_union_of_disjoint hdisjXY
    rw [hunionXY, hdeg8, hX4] at this
    omega
  have h2ev : twoE_sub G (G.neighborFinset v) = twoE_sub G X + twoE_sub G Y := by
    rw [← hunionXY]
    exact twoE_sub_union_of_no_cross G X Y hdisjXY hnoXY
  have h2eX : twoE_sub G X ≤ 12 := by
    have := twoE_sub_le_clique G X; rw [hX4] at this; omega
  have hY_notcl : ¬ G.IsClique (Y : Set V) := by
    intro hcl
    exact hna0b0 (hcl ha0 hb0 hab0)
  have h2eY : twoE_sub G Y ≤ 10 := by
    have := twoE_sub_add_two_le_of_not_clique G Y hY_notcl; rw [hY4] at this; omega
  have ⟨htot_v, hev_v⟩ := twoE_nb_add_fv_regular G hreg v
  by_cases hfv36 : 36 ≤ fv G v
  · exact ⟨v, by omega⟩
  -- So twoE_sub G Y = 10 and fv G v = 34; hence a0 has inner-degree 2 at v!
  rcases hev_v with ⟨mv, hmv⟩
  have h2eY10 : twoE_sub G Y = 10 := by omega
  have hfv34 : fv G v = 34 := by omega
  have ha0_nb : a0 ∈ G.neighborFinset v := (Finset.mem_sdiff.mp ha0).1
  have ha0_ind : innerDeg G v a0 = 2 := by
    have hle2 : innerDeg G v a0 ≤ 2 := by
      have hsub : G.neighborFinset a0 ∩ G.neighborFinset v ⊆ (Y.erase a0).erase b0 := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨haw, hwv⟩
        have haw' : G.Adj a0 w := (SimpleGraph.mem_neighborFinset G a0 w).mp haw
        have hwY : w ∈ Y := by
          rw [← hunionXY] at hwv
          rcases Finset.mem_union.mp hwv with h1 | h2
          · exact absurd (G.adj_symm haw') (hnoXY w h1 a0 ha0)
          · exact h2
        exact Finset.mem_erase.mpr ⟨fun h => hna0b0 (h ▸ haw'),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj haw').symm, hwY⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab0.symm, hb0⟩),
          Finset.card_erase_of_mem ha0, hY4] at hle
      exact hle
    have hge2 : 2 ≤ innerDeg G v a0 := by
      -- Since twoE_sub G Y = 10 and b0 has <= 2, and the other 2 vertices of Y have <= 3, a0 must have >= 2!
      have heq_in : (G.neighborFinset a0 ∩ Y).card = innerDeg G v a0 := by
        unfold innerDeg; congr 1; ext w
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, (Finset.mem_sdiff.mp h2).1⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [← hunionXY] at h2
          rcases Finset.mem_union.mp h2 with hx | hy
          · exact absurd (G.adj_symm ((SimpleGraph.mem_neighborFinset G a0 w).mp h1)) (hnoXY w hx a0 ha0)
          · exact hy
      have hb0_le2 : (G.neighborFinset b0 ∩ Y).card ≤ 2 := by
        have hsub : G.neighborFinset b0 ∩ Y ⊆ (Y.erase b0).erase a0 := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hbw, hwY⟩
          have hbw' : G.Adj b0 w := (SimpleGraph.mem_neighborFinset G b0 w).mp hbw
          exact Finset.mem_erase.mpr ⟨fun h => hna0b0 (G.adj_symm (h ▸ hbw')),
            Finset.mem_erase.mpr ⟨(G.ne_of_adj hbw').symm, hwY⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab0, ha0⟩),
            Finset.card_erase_of_mem hb0, hY4] at hle
        exact hle
      have hsplit : twoE_sub G Y = (G.neighborFinset a0 ∩ Y).card + (G.neighborFinset b0 ∩ Y).card +
          ∑ u ∈ (Y.erase a0).erase b0, (G.neighborFinset u ∩ Y).card := by
        unfold twoE_sub
        have hb0' : b0 ∈ Y.erase a0 := Finset.mem_erase.mpr ⟨hab0.symm, hb0⟩
        rw [← Finset.add_sum_erase _ _ ha0, ← Finset.add_sum_erase _ _ hb0']
        omega
      have hrest_le : ∑ u ∈ (Y.erase a0).erase b0, (G.neighborFinset u ∩ Y).card ≤ 6 := by
        calc ∑ u ∈ (Y.erase a0).erase b0, (G.neighborFinset u ∩ Y).card
            ≤ ∑ _u ∈ (Y.erase a0).erase b0, 3 := Finset.sum_le_sum (fun u hu => by
              have := deg_in_sub_le G Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
              rw [hY4] at this; exact this)
          _ = 6 := by
              have hb0' : b0 ∈ Y.erase a0 := Finset.mem_erase.mpr ⟨hab0.symm, hb0⟩
              rw [Finset.sum_const, Finset.card_erase_of_mem hb0', Finset.card_erase_of_mem ha0, hY4]
              simp
      omega
    omega
  -- Look at cross edges between N(a0) ∩ N(v) (size 2) and N(a0) ∩ N_2(v) (size 5)
  set P := ((G.neighborFinset a0 ∩ G.neighborFinset v) ×ˢ (G.neighborFinset a0 ∩ N2 G v)).filter
    (fun p => G.Adj p.1 p.2)
  by_cases hP2 : 2 ≤ P.card
  · have hdiff2 := two_le_fv_sub_N2_of_two_cross G v a0 ha0_nb hP2
    exact ⟨v, by omega⟩
  · by_cases hP0 : P.card = 0
    · have hno : ∀ w ∈ G.neighborFinset a0 ∩ G.neighborFinset v,
          ∀ z ∈ G.neighborFinset a0 ∩ N2 G v, ¬ G.Adj w z := by
        intro w hw z hz hadj
        have hmem : (w, z) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hz⟩, hadj⟩
        have := Finset.card_pos.mpr ⟨(w, z), hmem⟩
        omega
      have hfv36 := no_cross_indeg2_deg8 G hreg hind ha0_nb ha0_ind hno
      exact ⟨a0, by omega⟩
    · -- Exactly 1 edge (w1, z1) between N(a0) ∩ N(v) and N(a0) ∩ N_2(v)!
      have hP1 : P.card = 1 := by omega
      obtain ⟨⟨w1, z1⟩, hPeq⟩ := Finset.card_eq_one.mp hP1
      have hw1z1_mem : (w1, z1) ∈ P := by rw [hPeq]; simp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hw1z1_mem
      rcases hw1z1_mem with ⟨⟨hw1_in, hz1_in⟩, hw1z1⟩
      -- In N(a0) = A ∪ B with |A| = 3, |B| = 5, (w1, z1) is a bridge between A and B!
      obtain ⟨hdisjAB, hunionAB, hcardA⟩ := nb_split_at_neighbor G ha0_nb
      set A := insert v (G.neighborFinset a0 ∩ G.neighborFinset v)
      set B := G.neighborFinset a0 ∩ N2 G v
      have hA3 : A.card = 3 := by omega
      have hB5 : B.card = 5 := by
        have h8 : (G.neighborFinset a0).card = 8 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq a0]
        rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB] at h8
        omega
      have hA_sub : A ⊆ G.neighborFinset a0 := by
        rw [← hunionAB]; exact Finset.subset_union_left
      have hB_eq : G.neighborFinset a0 \ A = B := by
        rw [← hunionAB, Finset.union_sdiff_cancel_left hdisjAB]
      -- Check innerDeg of z1 at a0: if <= 2, then fv(a0) >= 36! Otherwise z1 and w1 both have innerDeg 3 at a0, so a0 is bridge-type!
      have hz1_nb : z1 ∈ G.neighborFinset a0 := (Finset.mem_inter.mp hz1_in).1
      have hw1_nb : w1 ∈ G.neighborFinset a0 := (Finset.mem_inter.mp hw1_in).1
      have hbr_a0 : ∀ a ∈ A, ∀ b ∈ G.neighborFinset a0 \ A, G.Adj a b → a = w1 ∧ b = z1 := by
        intro a ha b hb hadj
        rw [hB_eq] at hb
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exfalso
          have hbN2 := (Finset.mem_inter.mp hb).2
          simp only [N2, Finset.mem_filter] at hbN2
          exact hbN2.2.2.1 hadj
        · have hmem : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb⟩, hadj⟩
          rw [hPeq, Finset.mem_singleton] at hmem
          exact Prod.mk.inj hmem
      by_cases hboth3 : innerDeg G a0 w1 = 3 ∧ innerDeg G a0 z1 = 3
      · apply prove_claim_10 V G hreg hind
        refine ⟨a0, A, w1, z1, hA_sub, Finset.mem_insert_of_mem hw1_in,
          hB_eq.symm ▸ hz1_in, hw1z1, hbr_a0, Or.inr hboth3⟩
      · -- At least one of w1 or z1 has innerDeg <= 2 at a0!
        -- Also v and the other vertex w2 of N(a0) ∩ N(v) have NO edges to B, so their innerDeg at a0 is <= 2!
        have hw2_exists : ∃ w2 ∈ A, w2 ≠ v ∧ w2 ≠ w1 := by
          have hcard2 : (A.erase v).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self v _), hA3]
          have hw1_e : w1 ∈ A.erase v := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_of_mem hw1_in⟩
            exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w1).mp (Finset.mem_inter.mp hw1_in).2)).symm
          have hcard1 : ((A.erase v).erase w1).card = 1 := by
            rw [Finset.card_erase_of_mem hw1_e, hcard2]
          obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (by omega : 0 < ((A.erase v).erase w1).card)
          exact ⟨w2, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw2),
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw2)).1, (Finset.mem_erase.mp hw2).1⟩
        rcases hw2_exists with ⟨w2, hw2A, hw2v, hw2w1⟩
        have hv_le2 : innerDeg G a0 v ≤ 2 := by
          have hsub : G.neighborFinset v ∩ G.neighborFinset a0 ⊆ A.erase v := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hvx, hxa0⟩
            have hxA : x ∈ A := by
              rw [← hunionAB] at hxa0
              rcases Finset.mem_union.mp hxa0 with h1 | h2
              · exact h1
              · exfalso
                have hxN2 := (Finset.mem_inter.mp h2).2
                simp only [N2, Finset.mem_filter] at hxN2
                exact hxN2.2.2.1 ((SimpleGraph.mem_neighborFinset G v x).mp hvx)
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v x).mp hvx)).symm, hxA⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self v _), hA3] at this
          exact this
        have hw2_le2 : innerDeg G a0 w2 ≤ 2 := by
          have hsub : G.neighborFinset w2 ∩ G.neighborFinset a0 ⊆ A.erase w2 := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hw2x, hxa0⟩
            have hxA : x ∈ A := by
              rw [← hunionAB] at hxa0
              rcases Finset.mem_union.mp hxa0 with h1 | h2
              · exact h1
              · exact absurd (hbr_a0 w2 hw2A x (hB_eq.symm ▸ h2)
                  ((SimpleGraph.mem_neighborFinset G w2 x).mp hw2x)).1 hw2w1
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G w2 x).mp hw2x)).symm, hxA⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hw2A, hA3] at this
          exact this
        -- Pick third vertex u3 in {w1, z1} with innerDeg <= 2
        have hex3 : ∃ u3 ∈ G.neighborFinset a0, u3 ≠ v ∧ u3 ≠ w2 ∧ innerDeg G a0 u3 ≤ 2 := by
          by_cases hw13 : innerDeg G a0 w1 = 3
          · have hz1_le2 : innerDeg G a0 z1 ≤ 2 := by
              have := hind a0 z1 hz1_nb
              have : innerDeg G a0 z1 ≠ 3 := fun h => hboth3 ⟨hw13, h⟩
              omega
            refine ⟨z1, hz1_nb, ?_, ?_, hz1_le2⟩
            · intro h; subst h; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_insert_self z1 _) hz1_in
            · intro h; subst h; exact Finset.disjoint_left.mp hdisjAB hw2A hz1_in
          · have hw1_le2 : innerDeg G a0 w1 ≤ 2 := by
              have := hind a0 w1 hw1_nb
              omega
            refine ⟨w1, hw1_nb, ?_, hw2w1.symm, hw1_le2⟩
            exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w1).mp (Finset.mem_inter.mp hw1_in).2)).symm
        rcases hex3 with ⟨u3, hu3_nb, hu3v, hu3w2, hu3_le2⟩
        have hv_nb : v ∈ G.neighborFinset a0 := hA_sub (Finset.mem_insert_self v _)
        have hw2_nb : w2 ∈ G.neighborFinset a0 := hA_sub hw2A
        have h2e_le21 : twoE_sub G (G.neighborFinset a0) ≤ 21 := by
          have hw2' : w2 ∈ (G.neighborFinset a0).erase v := Finset.mem_erase.mpr ⟨hw2v, hw2_nb⟩
          have hu3' : u3 ∈ ((G.neighborFinset a0).erase v).erase w2 :=
            Finset.mem_erase.mpr ⟨hu3w2, Finset.mem_erase.mpr ⟨hu3v, hu3_nb⟩⟩
          have hsplit : twoE_sub G (G.neighborFinset a0) =
              innerDeg G a0 v + innerDeg G a0 w2 + innerDeg G a0 u3 +
              ∑ x ∈ (((G.neighborFinset a0).erase v).erase w2).erase u3, innerDeg G a0 x := by
            unfold twoE_sub innerDeg
            rw [← Finset.add_sum_erase _ _ hv_nb, ← Finset.add_sum_erase _ _ hw2',
                ← Finset.add_sum_erase _ _ hu3']
            omega
          have hrest : ∑ x ∈ (((G.neighborFinset a0).erase v).erase w2).erase u3, innerDeg G a0 x ≤ 15 := by
            calc ∑ x ∈ (((G.neighborFinset a0).erase v).erase w2).erase u3, innerDeg G a0 x
                ≤ ∑ _x ∈ (((G.neighborFinset a0).erase v).erase w2).erase u3, 3 :=
                  Finset.sum_le_sum (fun x hx => hind a0 x
                    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))))
              _ = 15 := by
                  have h8 : (G.neighborFinset a0).card = 8 := by
                    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq a0]
                  rw [Finset.sum_const, Finset.card_erase_of_mem hu3', Finset.card_erase_of_mem hw2',
                      Finset.card_erase_of_mem hv_nb, h8]
                  simp
          omega
        have ⟨htot_a0, _⟩ := twoE_nb_add_fv_regular G hreg a0
        have hev := even_twoE_sub G (G.neighborFinset a0)
        rcases hev with ⟨m, hm⟩
        exact ⟨a0, by omega⟩

/- ===================== LEMMA 21 (claim_12) ===================== -/

lemma isLineGraphOfRegular5_of_all_clique44 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hreg : G.IsRegularOfDegree 8)
    (hall : ∀ v : V, ∃ C1 C2 : Finset V, Disjoint C1 C2 ∧ C1 ∪ C2 = G.neighborFinset v ∧
      C1.card = 4 ∧ C2.card = 4 ∧ G.IsClique (C1 : Set V) ∧ G.IsClique (C2 : Set V) ∧
      ∀ a ∈ C1, ∀ b ∈ C2, ¬ G.Adj a b) :
    IsLineGraphOfRegular G 5 := by
  let W := { S : Finset V // S.card = 5 ∧ G.IsClique (S : Set V) }
  let H : SimpleGraph W :=
    { Adj := fun a b => a ≠ b ∧ (a.1 ∩ b.1).Nonempty
      symm := ⟨fun a b ⟨hne, hne_i⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
      loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩ }
  -- Helper: any 5-clique containing v must be insert v C1 or insert v C2
  have hmem_5cl : ∀ (v : V) (C1 C2 : Finset V),
      Disjoint C1 C2 → C1 ∪ C2 = G.neighborFinset v → C1.card = 4 → C2.card = 4 →
      G.IsClique (C1 : Set V) → G.IsClique (C2 : Set V) →
      (∀ a ∈ C1, ∀ b ∈ C2, ¬ G.Adj a b) →
      ∀ S : W, v ∈ S.1 → S.1 = insert v C1 ∨ S.1 = insert v C2 := by
    intro v C1 C2 hdisj hunion h41 h42 hcl1 hcl2 hno S hvS
    have hsub : S.1.erase v ⊆ C1 ∪ C2 := by
      intro x hx
      rw [hunion, SimpleGraph.mem_neighborFinset]
      exact S.2.2 hvS (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm
    have h4 : (S.1.erase v).card = 4 := by rw [Finset.card_erase_of_mem hvS, S.2.1]
    have hnotboth : ¬ ((∃ a ∈ S.1.erase v, a ∈ C1) ∧ (∃ b ∈ S.1.erase v, b ∈ C2)) := by
      rintro ⟨⟨a, ha, ha1⟩, ⟨b, hb, hb2⟩⟩
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha1 (h ▸ hb2)
      exact hno a ha1 b hb2 (S.2.2 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
    by_cases hex1 : ∃ a ∈ S.1.erase v, a ∈ C1
    · have hsub1 : S.1.erase v ⊆ C1 := by
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact h1
        · exact absurd ⟨hex1, x, hx, h2⟩ hnotboth
      have heq1 : S.1.erase v = C1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
      left; rw [← Finset.insert_erase hvS, heq1]
    · push_neg at hex1
      have hsub2 : S.1.erase v ⊆ C2 := by
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact absurd h1 (hex1 x hx)
        · exact h2
      have heq2 : S.1.erase v = C2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
      right; rw [← Finset.insert_erase hvS, heq2]
  -- For each v, construct the unique unordered pair of 5-cliques containing v
  have hcl_of_C : ∀ (v : V) (C : Finset V), C ⊆ G.neighborFinset v → C.card = 4 →
      G.IsClique (C : Set V) → (insert v C).card = 5 ∧ G.IsClique ((insert v C : Finset V) : Set V) := by
    intro v C hsub h4 hcl
    have hvnot : v ∉ C := fun h => G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp (hsub h))
    refine ⟨by rw [Finset.card_insert_of_notMem hvnot, h4], ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxC
    · rcases hy with rfl | hyC
      · exact absurd rfl hxy
      · exact (SimpleGraph.mem_neighborFinset G x y).mp (hsub hyC)
    · rcases hy with rfl | hyC
      · exact G.adj_symm ((SimpleGraph.mem_neighborFinset G y x).mp (hsub hxC))
      · exact hcl hxC hyC hxy
  -- Unique intersection: if a != b in W and v ∈ a ∩ b, then a ∩ b = {v}
  have hinter_eq : ∀ (a b : W) (v : V), a ≠ b → v ∈ a.1 → v ∈ b.1 → a.1 ∩ b.1 = {v} := by
    intro a b v hab hva hvb
    obtain ⟨C1, C2, hdisj, hunion, h41, h42, hcl1, hcl2, hno⟩ := hall v
    have ha := hmem_5cl v C1 C2 hdisj hunion h41 h42 hcl1 hcl2 hno a hva
    have hb := hmem_5cl v C1 C2 hdisj hunion h41 h42 hcl1 hcl2 hno b hvb
    have hvnot1 : v ∉ C1 := fun h => G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp
      (hunion ▸ Finset.mem_union_left C2 h))
    have hvnot2 : v ∉ C2 := fun h => G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp
      (hunion ▸ Finset.mem_union_right C1 h))
    rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
    · exfalso; exact hab (Subtype.ext (ha1.trans hb1.symm))
    · rw [ha1, hb2]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx1, hy | hx2⟩
        · exact hx
        · exact hx
        · exact hy
        · exact absurd hx2 (Finset.disjoint_left.mp hdisj hx1)
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    · rw [ha2, hb1]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx2, hy | hx1⟩
        · exact hx
        · exact hx
        · exact hy
        · exact absurd hx2 (Finset.disjoint_left.mp hdisj hx1)
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exfalso; exact hab (Subtype.ext (ha2.trans hb2.symm))
  -- For each v, define its pair of 5-cliques (c1 v, c2 v)
  let c1 : V → W := fun v =>
    let C1 := (hall v).choose
    let h := (hall v).choose_spec.choose_spec
    ⟨insert v C1, hcl_of_C v C1 (by rw [← h.2.1]; exact Finset.subset_union_left) h.2.2.1 h.2.2.2.2.1⟩
  let c2 : V → W := fun v =>
    let C2 := (hall v).choose_spec.choose
    let h := (hall v).choose_spec.choose_spec
    ⟨insert v C2, hcl_of_C v C2 (by rw [← h.2.1]; exact Finset.subset_union_right) h.2.2.2.1 h.2.2.2.2.2.1⟩
  have hc_ne : ∀ v : V, c1 v ≠ c2 v := by
    intro v heq
    have hval := congrArg Subtype.val heq
    have hspec := (hall v).choose_spec.choose_spec
    set C1 := (hall v).choose
    set C2 := (hall v).choose_spec.choose
    have hC1card : C1.card = 4 := hspec.2.2.1
    obtain ⟨x, hx1⟩ := Finset.card_pos.mp (by omega : 0 < C1.card)
    have hx_in : x ∈ insert v C2 := by
      have : x ∈ insert v C1 := Finset.mem_insert_of_mem hx1
      change insert v C1 = insert v C2 at hval
      rwa [← hval]
    rcases Finset.mem_insert.mp hx_in with rfl | hx2
    · exact G.irrefl ((SimpleGraph.mem_neighborFinset G x x).mp (hspec.2.1 ▸ Finset.mem_union_left C2 hx1))
    · exact Finset.disjoint_left.mp hspec.1 hx1 hx2
  have hc_adj : ∀ v : V, H.Adj (c1 v) (c2 v) := fun v =>
    ⟨hc_ne v, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v _, Finset.mem_insert_self v _⟩⟩⟩
  have hc_mem_iff : ∀ (v : V) (a : W), v ∈ a.1 ↔ a = c1 v ∨ a = c2 v := by
    intro v a
    constructor
    · intro hva
      have hspec := (hall v).choose_spec.choose_spec
      rcases hmem_5cl v _ _ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
          hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2 a hva with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h2)
    · rintro (rfl | rfl)
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_self v _
  -- H is 5-regular
  have hH_reg : H.IsRegularOfDegree 5 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    trans a.1.card
    · refine Finset.card_bij (fun b hb => (SimpleGraph.mem_neighborFinset H a b |>.mp hb).2.choose) ?_ ?_ ?_
      · intro b hb
        have hne_i := (SimpleGraph.mem_neighborFinset H a b |>.mp hb).2
        exact (Finset.mem_inter.mp hne_i.choose_spec).1
      · intro b1 hb1 b2 hb2 heq
        have h1 := (SimpleGraph.mem_neighborFinset H a b1).mp hb1
        have h2 := (SimpleGraph.mem_neighborFinset H a b2).mp hb2
        set v := h1.2.choose
        have hv1 := Finset.mem_inter.mp h1.2.choose_spec
        have hv2 : v ∈ a.1 ∧ v ∈ b2.1 := by
          have hv2' : h2.2.choose ∈ a.1 ∩ b2.1 := h2.2.choose_spec
          rw [← heq] at hv2'
          exact Finset.mem_inter.mp hv2'
        have ha_c := (hc_mem_iff v a).mp hv1.1
        have hb1_c := (hc_mem_iff v b1).mp hv1.2
        have hb2_c := (hc_mem_iff v b2).mp hv2.2
        rcases ha_c with ha1 | ha2 <;> rcases hb1_c with hb11 | hb12 <;> rcases hb2_c with hb21 | hb22
        · exfalso; exact h1.1 (ha1.trans hb11.symm)
        · exfalso; exact h1.1 (ha1.trans hb11.symm)
        · exfalso; exact h2.1 (ha1.trans hb21.symm)
        · exact hb12.trans hb22.symm
        · exact hb11.trans hb21.symm
        · exfalso; exact h2.1 (ha2.trans hb22.symm)
        · exfalso; exact h1.1 (ha2.trans hb12.symm)
        · exfalso; exact h1.1 (ha2.trans hb12.symm)
      · intro v hva
        rcases (hc_mem_iff v a).mp hva with rfl | rfl
        · refine ⟨c2 v, (SimpleGraph.mem_neighborFinset H (c1 v) (c2 v)).mpr (hc_adj v), ?_⟩
          set x := ((SimpleGraph.mem_neighborFinset H (c1 v) (c2 v)).mp
            ((SimpleGraph.mem_neighborFinset H (c1 v) (c2 v)).mpr (hc_adj v))).2.choose
          have h1 : x ∈ (c1 v).1 ∩ (c2 v).1 := ((SimpleGraph.mem_neighborFinset H (c1 v) (c2 v)).mp
            ((SimpleGraph.mem_neighborFinset H (c1 v) (c2 v)).mpr (hc_adj v))).2.choose_spec
          have hinter := hinter_eq (c1 v) (c2 v) v (hc_ne v) (Finset.mem_insert_self v _) (Finset.mem_insert_self v _)
          rw [hinter, Finset.mem_singleton] at h1
          exact h1
        · refine ⟨c1 v, (SimpleGraph.mem_neighborFinset H (c2 v) (c1 v)).mpr (H.adj_symm (hc_adj v)), ?_⟩
          set x := ((SimpleGraph.mem_neighborFinset H (c2 v) (c1 v)).mp
            ((SimpleGraph.mem_neighborFinset H (c2 v) (c1 v)).mpr (H.adj_symm (hc_adj v)))).2.choose
          have h1 : x ∈ (c2 v).1 ∩ (c1 v).1 := ((SimpleGraph.mem_neighborFinset H (c2 v) (c1 v)).mp
            ((SimpleGraph.mem_neighborFinset H (c2 v) (c1 v)).mpr (H.adj_symm (hc_adj v)))).2.choose_spec
          have hinter := hinter_eq (c2 v) (c1 v) v (hc_ne v).symm (Finset.mem_insert_self v _) (Finset.mem_insert_self v _)
          rw [hinter, Finset.mem_singleton] at h1
          exact h1
    · exact a.2.1
  -- Construct G ≃g H.lineGraph
  let toEdge : V → H.edgeSet := fun v => ⟨s(c1 v, c2 v), H.mem_edgeSet.mpr (hc_adj v)⟩
  have htoEdge_inj : Function.Injective toEdge := by
    intro u v h
    have h' : s(c1 u, c2 u) = s(c1 v, c2 v) := congrArg Subtype.val h
    have hu_in : u ∈ (c1 u).1 ∩ (c2 u).1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_self u _, Finset.mem_insert_self u _⟩
    have hv_in : v ∈ (c1 v).1 ∩ (c2 v).1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_self v _, Finset.mem_insert_self v _⟩
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hu_in
      have hinter := hinter_eq (c1 v) (c2 v) v (hc_ne v) (Finset.mem_insert_self v _) (Finset.mem_insert_self v _)
      rw [hinter, Finset.mem_singleton] at hu_in
      exact hu_in
    · rw [h1, h2, Finset.inter_comm] at hu_in
      have hinter := hinter_eq (c1 v) (c2 v) v (hc_ne v) (Finset.mem_insert_self v _) (Finset.mem_insert_self v _)
      rw [hinter, Finset.mem_singleton] at hu_in
      exact hu_in
  have htoEdge_surj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    rcases e with ⟨a, b⟩
    have hab : H.Adj a b := H.mem_edgeSet.mp he
    obtain ⟨v, hv⟩ := hab.2
    have hva : v ∈ a.1 := (Finset.mem_inter.mp hv).1
    have hvb : v ∈ b.1 := (Finset.mem_inter.mp hv).2
    refine ⟨v, Subtype.ext ?_⟩
    rcases (hc_mem_iff v a).mp hva with rfl | rfl <;> rcases (hc_mem_iff v b).mp hvb with rfl | rfl
    · exact absurd rfl hab.1
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab.1
  let eqv : V ≃ H.edgeSet := Equiv.ofBijective toEdge ⟨htoEdge_inj, htoEdge_surj⟩
  have heqv_apply : ∀ u : V, eqv u = toEdge u := fun _ => rfl
  let iso : G ≃g H.lineGraph :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        rw [heqv_apply, heqv_apply]
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        constructor
        · rintro ⟨hne, a, hau, hav⟩
          have huv : u ≠ v := fun h => hne (by subst h; rfl)
          simp only [toEdge, Sym2.mem_iff] at hau hav
          have hu_in : u ∈ a.1 := (hc_mem_iff u a).mpr hau
          have hv_in : v ∈ a.1 := (hc_mem_iff v a).mpr hav
          exact a.2.2 hu_in hv_in huv
        · intro huv
          have hne : u ≠ v := G.ne_of_adj huv
          refine ⟨fun h => hne (htoEdge_inj h), ?_⟩
          have hspec := (hall u).choose_spec.choose_spec
          have hv_nb : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
          rw [← hspec.2.1] at hv_nb
          rcases Finset.mem_union.mp hv_nb with hv1 | hv2
          · refine ⟨c1 u, by simp [toEdge], ?_⟩
            have hv_in : v ∈ (c1 u).1 := Finset.mem_insert_of_mem hv1
            simpa [toEdge, Sym2.mem_iff] using (hc_mem_iff v (c1 u)).mp hv_in
          · refine ⟨c2 u, by simp [toEdge], ?_⟩
            have hv_in : v ∈ (c2 u).1 := Finset.mem_insert_of_mem hv2
            simpa [toEdge, Sym2.mem_iff] using (hc_mem_iff v (c2 u)).mp hv_in }
  exact ⟨W, inferInstance, H, by convert hH_reg, ⟨iso⟩⟩

theorem prove_claim_11 : claim_11 := by
  intro V _ G hreg hind hnotL5
  by_contra hno_res
  push_neg at hno_res
  have hfv_le34 : ∀ w : V, fv G w ≤ 34 := by
    intro w
    have h1 := hno_res w
    have h2 := N2_card_le_fv G w
    have ⟨_, hev⟩ := twoE_nb_add_fv_regular G hreg w
    rcases hev with ⟨m, hm⟩
    omega
  have hno_bridge : ∀ w : V, ¬ IsBridgeType G w := by
    intro w hw
    obtain ⟨z, hz⟩ := prove_claim_10 V G hreg hind ⟨w, hw⟩
    exact absurd hz (not_le.mpr (hno_res z))
  have hno_semi : ∀ w : V, ¬ IsSemiCliqueType G w := by
    intro w hw
    obtain ⟨z, hz⟩ := semi_deg8_36 V G hreg hind ⟨w, hw⟩
    exact absurd hz (not_le.mpr (hno_res z))
  -- There must exist a vertex v that is not (4,4)-clique-type
  have hex_not44 : ∃ v : V, ¬ (∃ C1 C2 : Finset V, Disjoint C1 C2 ∧ C1 ∪ C2 = G.neighborFinset v ∧
      C1.card = 4 ∧ C2.card = 4 ∧ G.IsClique (C1 : Set V) ∧ G.IsClique (C2 : Set V) ∧
      ∀ a ∈ C1, ∀ b ∈ C2, ¬ G.Adj a b) := by
    by_contra hall
    push_neg at hall
    exact hnotL5 (isLineGraphOfRegular5_of_all_clique44 G hreg hall)
  rcases hex_not44 with ⟨v, hv_not44⟩
  -- Since v is neither (4,4)-clique-type nor semi-clique-type, G[N(v)] has NO 4-clique!
  have hnoK4 : ∀ X : Finset V, X ⊆ G.neighborFinset v → X.card = 4 → ¬ G.IsClique (X : Set V) := by
    intro X hXsub hX4 hXcl
    set Y := G.neighborFinset v \ X
    have hdisj : Disjoint X Y := Finset.disjoint_sdiff
    have hunion : X ∪ Y = G.neighborFinset v := Finset.union_sdiff_of_subset hXsub
    have hdeg8 : (G.neighborFinset v).card = 8 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
    have hY4 : Y.card = 4 := by
      have := Finset.card_union_of_disjoint hdisj; rw [hunion, hdeg8, hX4] at this; omega
    -- No edges between X and Y since every x in X already has 3 neighbors in X and innerDeg <= 3!
    have hnoXY : ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b := by
      intro a ha b hb hadj
      have ha_nb : a ∈ G.neighborFinset v := hXsub ha
      have hsub : insert b (X.erase a) ⊆ G.neighborFinset a ∩ G.neighborFinset v := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a w).mpr hadj,
            (Finset.mem_sdiff.mp hb).1⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a w).mpr
            (hXcl ha (Finset.mem_of_mem_erase hw') (Finset.mem_erase.mp hw').1.symm),
            hXsub (Finset.mem_of_mem_erase hw')⟩
      have hb_not : b ∉ X.erase a := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase h)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hb_not, Finset.card_erase_of_mem ha, hX4] at hle
      have := hind v a ha_nb
      unfold innerDeg at this
      omega
    by_cases hYcl : G.IsClique (Y : Set V)
    · exact hv_not44 ⟨X, Y, hdisj, hunion, hX4, hY4, hXcl, hYcl, hnoXY⟩
    · rw [SimpleGraph.IsClique] at hYcl
      simp only [Set.Pairwise, Finset.mem_coe, not_forall, Classical.not_imp, not_not] at hYcl
      rcases hYcl with ⟨a, ha, b, hb, hab, hnab⟩
      exact hno_semi v ⟨X, hXsub, hX4, hXcl, hnoXY, a, ha, b, hb, hab, hnab⟩
  -- At least 6 neighbors of v have inner-degree 3 at v (since twoE_sub >= 22)
  set U3 := (G.neighborFinset v).filter (fun u => innerDeg G v u = 3)
  have hU3_ge6 : 6 ≤ U3.card := by
    have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg v
    have h22 : 22 ≤ twoE_sub G (G.neighborFinset v) := by have := hfv_le34 v; omega
    have hsplit : twoE_sub G (G.neighborFinset v) =
        ∑ u ∈ U3, innerDeg G v u + ∑ u ∈ G.neighborFinset v \ U3, innerDeg G v u := by
      unfold twoE_sub innerDeg
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h1 : ∑ u ∈ U3, innerDeg G v u = 3 * U3.card := by
      calc ∑ u ∈ U3, innerDeg G v u = ∑ _u ∈ U3, 3 :=
            Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
        _ = 3 * U3.card := by simp [mul_comm]
    have h2 : ∑ u ∈ G.neighborFinset v \ U3, innerDeg G v u ≤ 2 * (G.neighborFinset v \ U3).card := by
      calc ∑ u ∈ G.neighborFinset v \ U3, innerDeg G v u
          ≤ ∑ _u ∈ G.neighborFinset v \ U3, 2 := Finset.sum_le_sum (fun u hu => by
            have hu_nb := (Finset.mem_sdiff.mp hu).1
            have hne3 : innerDeg G v u ≠ 3 := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hu_nb, h⟩)
            have := hind v u hu_nb
            omega)
        _ = 2 * (G.neighborFinset v \ U3).card := by simp [mul_comm]
    have hdeg8 : (G.neighborFinset v).card = 8 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
    have hcards : U3.card + (G.neighborFinset v \ U3).card = 8 := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hdeg8]
    omega
  -- Every u in U3 MUST have >= 2 edges between N(u) ∩ N(v) and N(u) ∩ N_2(v)
  have hge2_all : ∀ u ∈ U3,
      2 ≤ (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
        (fun p => G.Adj p.1 p.2)).card := by
    intro u hu
    have hu_nb : u ∈ G.neighborFinset v := (Finset.mem_filter.mp hu).1
    have hu3 : innerDeg G v u = 3 := (Finset.mem_filter.mp hu).2
    set P := ((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
      (fun p => G.Adj p.1 p.2)
    obtain ⟨hdisjAB, hunionAB, hcardA⟩ := nb_split_at_neighbor G hu_nb
    set A := insert v (G.neighborFinset u ∩ G.neighborFinset v)
    set B := G.neighborFinset u ∩ N2 G v
    have hA4 : A.card = 4 := by omega
    have hB4 : B.card = 4 := by
      have h8 : (G.neighborFinset u).card = 8 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq u]
      rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB] at h8
      omega
    have hA_sub : A ⊆ G.neighborFinset u := by rw [← hunionAB]; exact Finset.subset_union_left
    have hB_eq : G.neighborFinset u \ A = B := by
      rw [← hunionAB, Finset.union_sdiff_cancel_left hdisjAB]
    by_contra hlt2
    push_neg at hlt2
    by_cases hP1 : P.card = 1
    · -- Exactly 1 edge between A and B -> u is bridge-type (|A| = |B| = 4)!
      obtain ⟨⟨w1, z1⟩, hPeq⟩ := Finset.card_eq_one.mp hP1
      have hw1z1_mem : (w1, z1) ∈ P := by rw [hPeq]; simp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hw1z1_mem
      rcases hw1z1_mem with ⟨⟨hw1_in, hz1_in⟩, hw1z1⟩
      apply hno_bridge u
      refine ⟨A, w1, z1, hA_sub, Finset.mem_insert_of_mem hw1_in, hB_eq.symm ▸ hz1_in, hw1z1, ?_, ?_⟩
      · intro a ha b hb hadj
        rw [hB_eq] at hb
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exfalso
          have hbN2 := (Finset.mem_inter.mp hb).2
          simp only [N2, Finset.mem_filter] at hbN2
          exact hbN2.2.2.1 hadj
        · have hmem : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb⟩, hadj⟩
          rw [hPeq, Finset.mem_singleton] at hmem
          exact Prod.mk.inj hmem
      · left; rw [hB_eq, hA4, hB4]
    · -- 0 edges between A and B!
      have hP0 : P.card = 0 := by omega
      have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
        intro a ha b hb hadj
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · have hbN2 := (Finset.mem_inter.mp hb).2
          simp only [N2, Finset.mem_filter] at hbN2
          exact hbN2.2.2.1 hadj
        · have hmem : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb⟩, hadj⟩
          have := Finset.card_pos.mpr ⟨(a, b), hmem⟩
          omega
      -- A is NOT a 4-clique (else {u} ∪ (N(u) ∩ N(v)) is a 4-clique in N(v)!)
      have hA_notcl : ¬ G.IsClique (A : Set V) := by
        intro hAcl
        let K := insert u (G.neighborFinset u ∩ G.neighborFinset v)
        have hu_not : u ∉ G.neighborFinset u ∩ G.neighborFinset v := by
          simp [SimpleGraph.mem_neighborFinset]
        have hKsub : K ⊆ G.neighborFinset v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu_nb
          · exact (Finset.mem_inter.mp hx').2
        have hK4 : K.card = 4 := by rw [Finset.card_insert_of_notMem hu_not]; exact by unfold innerDeg at hu3; omega
        apply hnoK4 K hKsub hK4
        intro x hx y hy hxy
        simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx'
        · rcases hy with rfl | hy'
          · exact absurd rfl hxy
          · exact (SimpleGraph.mem_neighborFinset G x y).mp (Finset.mem_inter.mp hy').1
        · rcases hy with rfl | hy'
          · exact G.adj_symm ((SimpleGraph.mem_neighborFinset G y x).mp (Finset.mem_inter.mp hx').1)
          · exact hAcl (Finset.mem_insert_of_mem hx') (Finset.mem_insert_of_mem hy') hxy
      by_cases hBcl : G.IsClique (B : Set V)
      · -- B is a 4-clique and A is not -> u is semi-clique-type (with X = B)!
        rw [SimpleGraph.IsClique] at hA_notcl
        simp only [Set.Pairwise, Finset.mem_coe, not_forall, Classical.not_imp, not_not] at hA_notcl
        rcases hA_notcl with ⟨a, ha, b, hb, hab, hnab⟩
        have hB_sub : B ⊆ G.neighborFinset u := by rw [← hunionAB]; exact Finset.subset_union_right
        have hA_eq : G.neighborFinset u \ B = A := by
          rw [← hunionAB, Finset.union_sdiff_cancel_right hdisjAB]
        exact hno_semi u ⟨B, hB_sub, hB4, hBcl,
          fun x hx y hy hadj => hnoAB y (hA_eq ▸ hy) x hx (G.adj_symm hadj),
          a, hA_eq.symm ▸ ha, b, hA_eq.symm ▸ hb, hab, hnab⟩
      · -- Neither A nor B is a 4-clique -> twoE_sub(N(u)) <= 10 + 10 = 20 -> fv(u) >= 36!
        have h2eA := twoE_sub_add_two_le_of_not_clique G A hA_notcl
        have h2eB := twoE_sub_add_two_le_of_not_clique G B hBcl
        rw [hA4] at h2eA; rw [hB4] at h2eB
        have h2eu : twoE_sub G (G.neighborFinset u) = twoE_sub G A + twoE_sub G B := by
          rw [← hunionAB]; exact twoE_sub_union_of_no_cross G A B hdisjAB hnoAB
        have ⟨htot_u, _⟩ := twoE_nb_add_fv_regular G hreg u
        have := hfv_le34 u
        omega
  -- Now sum over all u in N(v) >= sum over U3 >= 6 * 2 = 12 -> fv v - |N2 v| >= 4!
  have h12 : 12 ≤ ∑ u ∈ G.neighborFinset v,
      (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
        (fun p => G.Adj p.1 p.2)).card := by
    calc 12 ≤ 2 * U3.card := by omega
      _ = ∑ _u ∈ U3, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ U3, (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
            (fun p => G.Adj p.1 p.2)).card := Finset.sum_le_sum hge2_all
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hdiff4 := four_le_fv_sub_N2_of_twelve_triples G v hnoK4 h12
  have hfv_ge32 : 32 ≤ fv G v := by
    have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg v
    have h2e_le24 : twoE_sub G (G.neighborFinset v) ≤ 24 := by
      calc twoE_sub G (G.neighborFinset v)
          ≤ ∑ _u ∈ G.neighborFinset v, 3 := Finset.sum_le_sum (fun u hu => hind v u hu)
        _ = 24 := by simp [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
    omega
  have := hno_res v
  omega

/- ===================== COMPONENT TRANSFER & LEMMA 22 (claim_14) ===================== -/

lemma component_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (C : G.ConnectedComponent)
    (v : C.supp) : (G.induce C.supp).degree v = G.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu
  · intro u1 _ u2 _ h; exact Subtype.ext h
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have huC : u ∈ C.supp := by
      have hvC := v.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC ⊢
      rw [← hvC]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.adj_symm hu))
    exact ⟨⟨u, huC⟩, (SimpleGraph.mem_neighborFinset (G.induce C.supp) v ⟨u, huC⟩).mpr hu, rfl⟩

lemma component_innerDeg_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (C : G.ConnectedComponent)
    (v u : C.supp) : innerDeg (G.induce C.supp) v u = innerDeg G v.1 u.1 := by
  unfold innerDeg
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    have hwC : w ∈ C.supp := by
      have hvC := v.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC ⊢
      rw [← hvC]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.adj_symm hw.2))
    refine ⟨⟨w, hwC⟩, ?_, rfl⟩
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact hw

lemma component_N2_card_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (C : G.ConnectedComponent)
    (v : C.supp) : (N2 (G.induce C.supp) v).card = (N2 G v.1).card := by
  refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with ⟨hne, hnot, u, hvu, huz⟩
    exact ⟨fun h => hne (Subtype.ext h), hnot, u.1, hvu, huz⟩
  · intro z1 _ z2 _ h; exact Subtype.ext h
  · intro z hz
    simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨hne, hnot, u, hvu, huz⟩
    have hvC := v.2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC
    have huC : u ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hvC]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.adj_symm hvu))
    have hzC : z ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hvC]
      exact SimpleGraph.ConnectedComponent.eq.mpr
        ((SimpleGraph.Adj.reachable (G.adj_symm huz)).trans (SimpleGraph.Adj.reachable (G.adj_symm hvu)))
    refine ⟨⟨z, hzC⟩, ?_, rfl⟩
    simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hne (congrArg Subtype.val h), hnot, ⟨u, huC⟩, hvu, huz⟩

lemma component_fv_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (C : G.ConnectedComponent)
    (v : C.supp) : fv (G.induce C.supp) v = fv G v.1 := by
  unfold fv
  refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
  · intro u hu
    exact (SimpleGraph.mem_neighborFinset G v.1 u.1).mpr
      ((SimpleGraph.mem_neighborFinset (G.induce C.supp) v u).mp hu)
  · intro u1 _ u2 _ h; exact Subtype.ext h
  · intro u hu
    have hvu : G.Adj v.1 u := (SimpleGraph.mem_neighborFinset G v.1 u).mp hu
    have huC : u ∈ C.supp := by
      have hvC := v.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC ⊢
      rw [← hvC]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.adj_symm hvu))
    exact ⟨⟨u, huC⟩, (SimpleGraph.mem_neighborFinset (G.induce C.supp) v ⟨u, huC⟩).mpr hvu, rfl⟩
  · intro u _
    unfold outerDeg
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, N2, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz ⊢
      rcases hz with ⟨huz, hne, hnot, w, hvw, hwz⟩
      exact ⟨huz, fun h => hne (Subtype.ext h), hnot, w.1, hvw, hwz⟩
    · intro z1 _ z2 _ h; exact Subtype.ext h
    · intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, N2, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz
      rcases hz with ⟨huz, hne, hnot, w, hvw, hwz⟩
      have hvC := v.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC
      have hwC : w ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hvC]
        exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.adj_symm hvw))
      have hzC : z ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hvC]
        exact SimpleGraph.ConnectedComponent.eq.mpr
          ((SimpleGraph.Adj.reachable (G.adj_symm hwz)).trans (SimpleGraph.Adj.reachable (G.adj_symm hvw)))
      refine ⟨⟨z, hzC⟩, ?_, rfl⟩
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, N2, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨huz, fun h => hne (congrArg Subtype.val h), hnot, ⟨w, hwC⟩, hvw, hwz⟩

lemma exists_edge_deg_lt_walk {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (C : G.ConnectedComponent) :
    ∀ {x y : V} (_p : G.Walk x y), x ∈ C.supp → G.degree x = d → G.degree y ≠ d →
    ∃ v : C.supp, G.degree v.1 = d ∧ ∃ u ∈ G.neighborFinset v.1, G.degree u ≠ d := by
  intro x y p
  induction p with
  | nil => intro _ hx hy; exact absurd hx hy
  | @cons a b c hab p ih =>
    intro haC had hcd
    have hbC : b ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at haC ⊢
      rw [← haC]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.adj_symm hab))
    by_cases hbd : G.degree b = d
    · exact ih hbC hbd hcd
    · exact ⟨⟨a, haC⟩, had, b, (SimpleGraph.mem_neighborFinset G a b).mpr hab, hbd⟩

lemma exists_edge_deg_lt_in_component {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (C : G.ConnectedComponent) (v0 w0 : C.supp)
    (hv0 : G.degree v0.1 = d) (hw0 : G.degree w0.1 ≠ d) :
    ∃ v : C.supp, G.degree v.1 = d ∧ ∃ u ∈ G.neighborFinset v.1, G.degree u ≠ d := by
  have hreach : G.Reachable v0.1 w0.1 := by
    have h1 := v0.2
    have h2 := w0.2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1 h2
    exact SimpleGraph.ConnectedComponent.eq.mp (h1.trans h2.symm)
  obtain ⟨p⟩ := hreach
  exact exists_edge_deg_lt_walk G d C p v0.2 hv0 hw0

theorem prove_claim_12 : claim_12 := by
  intro V _ G hred hmax hnoShort
  have hne : Nonempty V := by
    by_contra h
    haveI : IsEmpty V := not_nonempty_iff.mp h
    have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  obtain ⟨v0, hv0⟩ := G.exists_maximal_degree_vertex
  rw [hmax] at hv0
  let C := G.connectedComponentMk v0
  have hv0C : v0 ∈ C.supp := by simp [C, SimpleGraph.ConnectedComponent.mem_supp_iff]
  by_cases hCreg : (G.induce C.supp).IsRegularOfDegree 8
  · have hCind : ∀ x : C.supp, ∀ y ∈ (G.induce C.supp).neighborFinset x,
        innerDeg (G.induce C.supp) x y ≤ 3 := by
      intro x y hy
      by_contra hgt
      push_neg at hgt
      apply hnoShort
      refine ⟨x.1, y.1, (SimpleGraph.mem_neighborFinset (G.induce C.supp) x y).mp hy, ?_⟩
      simp only [show (8 : ℕ) ≠ 6 by omega, ↓reduceIte]
      have hdx : G.degree x.1 = 8 := by rw [← component_degree_eq G C x]; exact hCreg.degree_eq x
      have hdy : G.degree y.1 = 8 := by rw [← component_degree_eq G C y]; exact hCreg.degree_eq y
      have hind_eq := component_innerDeg_eq G C x y
      have hcomm : (G.neighborFinset x.1 ∩ G.neighborFinset y.1).card = innerDeg G x.1 y.1 := by
        unfold innerDeg
        congr 1; ext w; simp [and_comm]
      refine ⟨hdx, hdy, by omega⟩
    have hCnotL5 : ¬ IsLineGraphOfRegular (G.induce C.supp) 5 := (hred.2.2.2 C).2.2
    obtain ⟨v, hv⟩ := prove_claim_11 C.supp (G.induce C.supp) hCreg hCind hCnotL5
    refine ⟨v.1, by rw [← component_degree_eq G C v]; exact hCreg.degree_eq v, ?_⟩
    by_cases hk8 : kdeg G v.1 8 ≤ 7
    · exact Or.inl hk8
    · right
      have hdv : G.degree v.1 = 8 := by rw [← component_degree_eq G C v]; exact hCreg.degree_eq v
      have hk8_le : kdeg G v.1 8 ≤ 8 := by
        unfold kdeg
        have := Finset.card_filter_le (G.neighborFinset v.1) (fun u => G.degree u = 8)
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdv] at this
        exact this
      rw [component_fv_eq G C v, component_N2_card_eq G C v] at hv
      exact ⟨by omega, hv⟩
  · -- C is not 8-regular, so there is w0 in C with degree != 8
    have hex_w : ∃ w0 : C.supp, G.degree w0.1 ≠ 8 := by
      by_contra hall
      push_neg at hall
      apply hCreg
      intro x
      rw [component_degree_eq G C x]
      exact hall x
    rcases hex_w with ⟨w0, hw0⟩
    obtain ⟨v, hv8, u, hu, hud⟩ := exists_edge_deg_lt_in_component G 8 C ⟨v0, hv0C⟩ w0 hv0.symm hw0
    refine ⟨v.1, hv8, Or.inl ?_⟩
    unfold kdeg
    have hsub : (G.neighborFinset v.1).filter (fun x => G.degree x = 8) ⊆ (G.neighborFinset v.1).erase u := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxnb, hx8⟩
      exact Finset.mem_erase.mpr ⟨fun h => hud (h ▸ hx8), hxnb⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree, hv8] at hle
    exact hle


/- ===================== LEMMA 17 (claim_8) ===================== -/

lemma twoE_sub_union_cross {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (hdisj : Disjoint A B) :
    twoE_sub G (A ∪ B) = twoE_sub G A + twoE_sub G B +
      2 * (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card) := by
  set P := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  have hA : ∑ a ∈ A, (G.neighborFinset a ∩ (A ∪ B)).card =
      twoE_sub G A + ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
    unfold twoE_sub
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
  have hB : ∑ b ∈ B, (G.neighborFinset b ∩ (A ∪ B)).card =
      twoE_sub G B + ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
    unfold twoE_sub
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.inter_union_distrib_left, Finset.union_comm, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj.symm)
  have hP1 : ∑ a ∈ A, (G.neighborFinset a ∩ B).card = P.card := by
    simp only [P, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hfl : B.filter (fun b => G.Adj a b) = G.neighborFinset a ∩ B := by
      ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [← hfl, Finset.sum_filter]
  have hP2 : ∑ b ∈ B, (G.neighborFinset b ∩ A).card = P.card := by
    simp only [P, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hfl : A.filter (fun a => G.Adj a b) = G.neighborFinset b ∩ A := by
      ext a; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    rw [← hfl, Finset.sum_filter]
  change ∑ x ∈ A ∪ B, (G.neighborFinset x ∩ (A ∪ B)).card = twoE_sub G A + twoE_sub G B + 2 * P.card
  rw [Finset.sum_union hdisj, hA, hB, hP1, hP2]
  omega

lemma isLineGraphOfBipartite45_of_all_clique34 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hreg : G.IsRegularOfDegree 7)
    (hall : ∀ v : V, ∃ C3 C4 : Finset V, Disjoint C3 C4 ∧ C3 ∪ C4 = G.neighborFinset v ∧
      C3.card = 3 ∧ C4.card = 4 ∧ G.IsClique (C3 : Set V) ∧ G.IsClique (C4 : Set V) ∧
      ∀ a ∈ C3, ∀ b ∈ C4, ¬ G.Adj a b) :
    IsLineGraphOfBipartite G 4 5 := by
  let W4 := { S : Finset V // S.card = 4 ∧ G.IsClique (S : Set V) ∧
    ∀ x : V, x ∉ S → ¬ G.IsClique ((insert x S : Finset V) : Set V) }
  let W5 := { S : Finset V // S.card = 5 ∧ G.IsClique (S : Set V) }
  let H : SimpleGraph (W4 ⊕ W5) :=
    { Adj := fun p q => match p, q with
        | Sum.inl a, Sum.inr b => (a.1 ∩ b.1).Nonempty
        | Sum.inr b, Sum.inl a => (b.1 ∩ a.1).Nonempty
        | _, _ => False
      symm := ⟨by
        rintro (a | a) (b | b) h
        · exact h
        · dsimp only at h ⊢; rwa [Finset.inter_comm]
        · dsimp only at h ⊢; rwa [Finset.inter_comm]
        · exact h⟩
      loopless := ⟨by rintro (a | a) h <;> exact h⟩ }
  have hcl_of_C : ∀ (v : V) (C : Finset V) (k : ℕ), C ⊆ G.neighborFinset v → C.card = k →
      G.IsClique (C : Set V) → (insert v C).card = k + 1 ∧ G.IsClique ((insert v C : Finset V) : Set V) := by
    intro v C k hsub hk hcl
    have hvnot : v ∉ C := fun h => G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp (hsub h))
    refine ⟨by rw [Finset.card_insert_of_notMem hvnot, hk], ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxC
    · rcases hy with rfl | hyC
      · exact absurd rfl hxy
      · exact (SimpleGraph.mem_neighborFinset G x y).mp (hsub hyC)
    · rcases hy with rfl | hyC
      · exact G.adj_symm ((SimpleGraph.mem_neighborFinset G y x).mp (hsub hxC))
      · exact hcl hxC hyC hxy
  have hmax4_of_C3 : ∀ (v : V) (C3 C4 : Finset V), Disjoint C3 C4 → C3 ∪ C4 = G.neighborFinset v →
      C3.card = 3 → C4.card = 4 → G.IsClique (C3 : Set V) → G.IsClique (C4 : Set V) →
      (∀ a ∈ C3, ∀ b ∈ C4, ¬ G.Adj a b) →
      (insert v C3).card = 4 ∧ G.IsClique ((insert v C3 : Finset V) : Set V) ∧
      ∀ x : V, x ∉ insert v C3 → ¬ G.IsClique ((insert x (insert v C3) : Finset V) : Set V) := by
    intro v C3 C4 hdisj hunion h3 h4 hcl3 hcl4 hno
    have ⟨hcard, hcl⟩ := hcl_of_C v C3 3 (by rw [← hunion]; exact Finset.subset_union_left) h3 hcl3
    refine ⟨hcard, hcl, ?_⟩
    intro x hx hclx
    have hxv : x ≠ v := fun h => hx (by subst h; exact Finset.mem_insert_self _ _)
    have hxv_adj : G.Adj x v := hclx (Finset.mem_insert_self x _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) hxv
    have hx_nb : x ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v x).mpr (G.adj_symm hxv_adj)
    rw [← hunion] at hx_nb
    rcases Finset.mem_union.mp hx_nb with hx3 | hx4
    · exact hx (Finset.mem_insert_of_mem hx3)
    · obtain ⟨a, ha3⟩ := Finset.card_pos.mp (by omega : 0 < C3.card)
      have hax : a ≠ x := fun h => Finset.disjoint_left.mp hdisj ha3 (h ▸ hx4)
      have hadj : G.Adj a x := hclx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha3))
        (Finset.mem_insert_self x _) hax
      exact hno a ha3 x hx4 hadj
  have huniq5 : ∀ (v : V) (C3 C4 : Finset V), Disjoint C3 C4 → C3 ∪ C4 = G.neighborFinset v →
      C3.card = 3 → C4.card = 4 → G.IsClique (C3 : Set V) → G.IsClique (C4 : Set V) →
      (∀ a ∈ C3, ∀ b ∈ C4, ¬ G.Adj a b) →
      ∀ S : W5, v ∈ S.1 → S.1 = insert v C4 := by
    intro v C3 C4 hdisj hunion h3 h4 hcl3 hcl4 hno S hvS
    have hsub : S.1.erase v ⊆ C3 ∪ C4 := by
      intro x hx
      rw [hunion, SimpleGraph.mem_neighborFinset]
      exact S.2.2 hvS (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm
    have hcard4 : (S.1.erase v).card = 4 := by rw [Finset.card_erase_of_mem hvS, S.2.1]
    have hnotboth : ¬ ((∃ a ∈ S.1.erase v, a ∈ C3) ∧ (∃ b ∈ S.1.erase v, b ∈ C4)) := by
      rintro ⟨⟨a, ha, ha3⟩, ⟨b, hb, hb4⟩⟩
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha3 (h ▸ hb4)
      exact hno a ha3 b hb4 (S.2.2 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
    have hsub4 : S.1.erase v ⊆ C4 := by
      by_cases hex3 : ∃ a ∈ S.1.erase v, a ∈ C3
      · exfalso
        have hsub3 : S.1.erase v ⊆ C3 := by
          intro x hx
          rcases Finset.mem_union.mp (hsub hx) with h1 | h2
          · exact h1
          · exact absurd ⟨hex3, x, hx, h2⟩ hnotboth
        have := Finset.card_le_card hsub3
        omega
      · push_neg at hex3
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact absurd h1 (hex3 x hx)
        · exact h2
    have heq : S.1.erase v = C4 := Finset.eq_of_subset_of_card_le hsub4 (by omega)
    rw [← Finset.insert_erase hvS, heq]
  have huniq4 : ∀ (v : V) (C3 C4 : Finset V), Disjoint C3 C4 → C3 ∪ C4 = G.neighborFinset v →
      C3.card = 3 → C4.card = 4 → G.IsClique (C3 : Set V) → G.IsClique (C4 : Set V) →
      (∀ a ∈ C3, ∀ b ∈ C4, ¬ G.Adj a b) →
      ∀ S : W4, v ∈ S.1 → S.1 = insert v C3 := by
    intro v C3 C4 hdisj hunion h3 h4 hcl3 hcl4 hno S hvS
    have hsub : S.1.erase v ⊆ C3 ∪ C4 := by
      intro x hx
      rw [hunion, SimpleGraph.mem_neighborFinset]
      exact S.2.2.1 hvS (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm
    have hcard3 : (S.1.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvS, S.2.1]
    have hnotboth : ¬ ((∃ a ∈ S.1.erase v, a ∈ C3) ∧ (∃ b ∈ S.1.erase v, b ∈ C4)) := by
      rintro ⟨⟨a, ha, ha3⟩, ⟨b, hb, hb4⟩⟩
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha3 (h ▸ hb4)
      exact hno a ha3 b hb4 (S.2.2.1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
    have hsub3 : S.1.erase v ⊆ C3 := by
      by_cases hex4 : ∃ b ∈ S.1.erase v, b ∈ C4
      · exfalso
        have hsub4 : S.1.erase v ⊆ C4 := by
          intro x hx
          rcases Finset.mem_union.mp (hsub hx) with h1 | h2
          · exact absurd ⟨⟨x, hx, h1⟩, hex4⟩ hnotboth
          · exact h2
        have hdiff : (C4 \ S.1.erase v).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hsub4]; omega)
        obtain ⟨x, hx⟩ := hdiff
        have hx4 : x ∈ C4 := (Finset.mem_sdiff.mp hx).1
        have hx_not_e : x ∉ S.1.erase v := (Finset.mem_sdiff.mp hx).2
        have hxv : x ≠ v := fun h => G.irrefl ((SimpleGraph.mem_neighborFinset G v v).mp
          (hunion ▸ Finset.mem_union_right C3 (h ▸ hx4)))
        have hx_notS : x ∉ S.1 := fun h => hx_not_e (Finset.mem_erase.mpr ⟨hxv, h⟩)
        apply S.2.2.2 x hx_notS
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haS
        · rcases hb with rfl | hbS
          · exact absurd rfl hab
          · by_cases hbv : b = v
            · subst hbv
              exact G.adj_symm ((SimpleGraph.mem_neighborFinset G b a).mp (hunion ▸ Finset.mem_union_right C3 hx4))
            · exact hcl4 hx4 (hsub4 (Finset.mem_erase.mpr ⟨hbv, hbS⟩)) hab
        · rcases hb with rfl | hbS
          · by_cases hav : a = v
            · subst hav
              exact (SimpleGraph.mem_neighborFinset G a b).mp (hunion ▸ Finset.mem_union_right C3 hx4)
            · exact hcl4 (hsub4 (Finset.mem_erase.mpr ⟨hav, haS⟩)) hx4 hab
          · exact S.2.2.1 haS hbS hab
      · push_neg at hex4
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact h1
        · exact absurd h2 (hex4 x hx)
    have heq : S.1.erase v = C3 := Finset.eq_of_subset_of_card_le hsub3 (by omega)
    rw [← Finset.insert_erase hvS, heq]
  let c4 : V → W4 := fun v =>
    let C3 := (hall v).choose
    let C4 := (hall v).choose_spec.choose
    let h := (hall v).choose_spec.choose_spec
    ⟨insert v C3, hmax4_of_C3 v C3 C4 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
  let c5 : V → W5 := fun v =>
    let C4 := (hall v).choose_spec.choose
    let h := (hall v).choose_spec.choose_spec
    ⟨insert v C4, hcl_of_C v C4 4 (by rw [← h.2.1]; exact Finset.subset_union_right) h.2.2.2.1 h.2.2.2.2.2.1⟩
  have hc4_iff : ∀ (v : V) (a : W4), v ∈ a.1 ↔ a = c4 v := by
    intro v a
    constructor
    · intro hv
      have h := (hall v).choose_spec.choose_spec
      exact Subtype.ext (huniq4 v _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 a hv)
    · rintro rfl; exact Finset.mem_insert_self v _
  have hc5_iff : ∀ (v : V) (b : W5), v ∈ b.1 ↔ b = c5 v := by
    intro v b
    constructor
    · intro hv
      have h := (hall v).choose_spec.choose_spec
      exact Subtype.ext (huniq5 v _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 b hv)
    · rintro rfl; exact Finset.mem_insert_self v _
  have hinter_eq : ∀ (a : W4) (b : W5) (v : V), v ∈ a.1 → v ∈ b.1 → a.1 ∩ b.1 = {v} := by
    intro a b v hva hvb
    have ha : a = c4 v := (hc4_iff v a).mp hva
    have hb : b = c5 v := (hc5_iff v b).mp hvb
    subst ha; subst hb
    have h := (hall v).choose_spec.choose_spec
    ext x
    simp only [c4, c5, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx1 | hx3, hx2 | hx4⟩
      · exact hx1
      · exact hx1
      · exact hx2
      · exact absurd hx4 (Finset.disjoint_left.mp h.1 hx3)
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hc_adj : ∀ v : V, H.Adj (Sum.inl (c4 v)) (Sum.inr (c5 v)) := fun v =>
    ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v _, Finset.mem_insert_self v _⟩⟩
  have hbip : IsBipartiteRegular H 4 5 := by
    refine ⟨Set.range Sum.inl, Set.range Sum.inr, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, h⟩
      exact Sum.inl_ne_inr h.symm
    · ext p; rcases p with a | b <;> simp
    · rintro (a | a) (b | b) h
      · exact False.elim h
      · exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact Or.inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact False.elim h
    · rintro _ ⟨a, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      trans a.1.card
      · refine Finset.card_bij (fun p hp => match p with
          | Sum.inl _ => False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inl a) _).mp hp)
          | Sum.inr b => ((SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr b)).mp hp).choose) ?_ ?_ ?_
        · rintro (b | b) hp
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inl a) _).mp hp)
          · exact (Finset.mem_inter.mp ((SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr b)).mp hp).choose_spec).1
        · rintro (b1 | b1) hp1 (b2 | b2) hp2 heq
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inl a) _).mp hp1)
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inl a) _).mp hp1)
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inl a) _).mp hp2)
          · have h1 := (SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr b1)).mp hp1
            have h2 := (SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr b2)).mp hp2
            set v := h1.choose
            have hv1 : v ∈ b1.1 := (Finset.mem_inter.mp h1.choose_spec).2
            have hv2 : v ∈ b2.1 := by
              have h2' : h2.choose ∈ a.1 ∩ b2.1 := h2.choose_spec
              have heq' : v = h2.choose := heq
              rw [← heq'] at h2'
              exact (Finset.mem_inter.mp h2').2
            rw [(hc5_iff v b1).mp hv1, (hc5_iff v b2).mp hv2]
        · intro v hva
          refine ⟨Sum.inr (c5 v), (SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr (c5 v))).mpr
            ⟨v, Finset.mem_inter.mpr ⟨hva, Finset.mem_insert_self v _⟩⟩, ?_⟩
          set x := ((SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr (c5 v))).mp
            ((SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr (c5 v))).mpr
              ⟨v, Finset.mem_inter.mpr ⟨hva, Finset.mem_insert_self v _⟩⟩)).choose
          have hx : x ∈ a.1 ∩ (c5 v).1 := ((SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr (c5 v))).mp
            ((SimpleGraph.mem_neighborFinset H (Sum.inl a) (Sum.inr (c5 v))).mpr
              ⟨v, Finset.mem_inter.mpr ⟨hva, Finset.mem_insert_self v _⟩⟩)).choose_spec
          have hinter := hinter_eq a (c5 v) v hva (Finset.mem_insert_self v _)
          rw [hinter, Finset.mem_singleton] at hx
          exact hx
      · exact a.2.1
    · rintro _ ⟨b, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      trans b.1.card
      · refine Finset.card_bij (fun p hp => match p with
          | Sum.inr _ => False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inr b) _).mp hp)
          | Sum.inl a => ((SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl a)).mp hp).choose) ?_ ?_ ?_
        · rintro (a | a) hp
          · exact (Finset.mem_inter.mp ((SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl a)).mp hp).choose_spec).1
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inr b) _).mp hp)
        · rintro (a1 | a1) hp1 (a2 | a2) hp2 heq
          · have h1 := (SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl a1)).mp hp1
            have h2 := (SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl a2)).mp hp2
            set v := h1.choose
            have hv1 : v ∈ a1.1 := (Finset.mem_inter.mp h1.choose_spec).2
            have hv2 : v ∈ a2.1 := by
              have h2' : h2.choose ∈ b.1 ∩ a2.1 := h2.choose_spec
              have heq' : v = h2.choose := heq
              rw [← heq'] at h2'
              exact (Finset.mem_inter.mp h2').2
            rw [(hc4_iff v a1).mp hv1, (hc4_iff v a2).mp hv2]
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inr b) _).mp hp2)
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inr b) _).mp hp1)
          · exact False.elim ((SimpleGraph.mem_neighborFinset H (Sum.inr b) _).mp hp1)
        · intro v hvb
          refine ⟨Sum.inl (c4 v), (SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl (c4 v))).mpr
            ⟨v, Finset.mem_inter.mpr ⟨hvb, Finset.mem_insert_self v _⟩⟩, ?_⟩
          set x := ((SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl (c4 v))).mp
            ((SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl (c4 v))).mpr
              ⟨v, Finset.mem_inter.mpr ⟨hvb, Finset.mem_insert_self v _⟩⟩)).choose
          have hx : x ∈ b.1 ∩ (c4 v).1 := ((SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl (c4 v))).mp
            ((SimpleGraph.mem_neighborFinset H (Sum.inr b) (Sum.inl (c4 v))).mpr
              ⟨v, Finset.mem_inter.mpr ⟨hvb, Finset.mem_insert_self v _⟩⟩)).choose_spec
          have hinter := hinter_eq (c4 v) b v (Finset.mem_insert_self v _) hvb
          rw [Finset.inter_comm, hinter, Finset.mem_singleton] at hx
          exact hx
      · exact b.2.1
  let toEdge : V → H.edgeSet := fun v => ⟨s(Sum.inl (c4 v), Sum.inr (c5 v)), H.mem_edgeSet.mpr (hc_adj v)⟩
  have htoEdge_inj : Function.Injective toEdge := by
    intro u v h
    have h' : s(Sum.inl (c4 u), Sum.inr (c5 u)) = s(Sum.inl (c4 v), Sum.inr (c5 v)) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have h1' : c4 u = c4 v := Sum.inl.inj h1
      have h2' : c5 u = c5 v := Sum.inr.inj h2
      have hu_in : u ∈ (c4 v).1 ∩ (c5 v).1 := by
        rw [← h1', ← h2']
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self u _, Finset.mem_insert_self u _⟩
      have hinter := hinter_eq (c4 v) (c5 v) v (Finset.mem_insert_self v _) (Finset.mem_insert_self v _)
      rw [hinter, Finset.mem_singleton] at hu_in
      exact hu_in
    · exact absurd h1 Sum.inl_ne_inr
  have htoEdge_surj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    rcases e with ⟨p, q⟩
    have hpq : H.Adj p q := H.mem_edgeSet.mp he
    rcases p with a | b <;> rcases q with a' | b'
    · exact False.elim hpq
    · obtain ⟨v, hv⟩ := hpq
      have ha : a = c4 v := (hc4_iff v a).mp (Finset.mem_inter.mp hv).1
      have hb : b' = c5 v := (hc5_iff v b').mp (Finset.mem_inter.mp hv).2
      refine ⟨v, Subtype.ext ?_⟩
      simp [toEdge, ha, hb]
    · obtain ⟨v, hv⟩ := hpq
      have hb : b = c5 v := (hc5_iff v b).mp (Finset.mem_inter.mp hv).1
      have ha : a' = c4 v := (hc4_iff v a').mp (Finset.mem_inter.mp hv).2
      refine ⟨v, Subtype.ext ?_⟩
      simp only [toEdge, ha, hb]
      exact Sym2.eq_swap
    · exact False.elim hpq
  let eqv : V ≃ H.edgeSet := Equiv.ofBijective toEdge ⟨htoEdge_inj, htoEdge_surj⟩
  have heqv_apply : ∀ u : V, eqv u = toEdge u := fun _ => rfl
  let iso : G ≃g H.lineGraph :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        rw [heqv_apply, heqv_apply, SimpleGraph.lineGraph_adj_iff_exists]
        constructor
        · rintro ⟨hne, p, hpu, hpv⟩
          have huv : u ≠ v := fun h => hne (by subst h; rfl)
          simp only [toEdge, Sym2.mem_iff] at hpu hpv
          rcases p with a | b
          · rcases hpu with h1 | h2
            · rcases hpv with h3 | h4
              · have ha1 : a = c4 u := Sum.inl.inj h1
                have ha2 : a = c4 v := Sum.inl.inj h3
                exact a.2.2.1 ((hc4_iff u a).mpr ha1) ((hc4_iff v a).mpr ha2) huv
              · exact absurd h4 Sum.inl_ne_inr
            · exact absurd h2 Sum.inl_ne_inr
          · rcases hpu with h1 | h2
            · exact absurd h1 Sum.inr_ne_inl
            · rcases hpv with h3 | h4
              · exact absurd h3 Sum.inr_ne_inl
              · have hb1 : b = c5 u := Sum.inr.inj h2
                have hb2 : b = c5 v := Sum.inr.inj h4
                exact b.2.2 ((hc5_iff u b).mpr hb1) ((hc5_iff v b).mpr hb2) huv
        · intro huv
          have hne : u ≠ v := G.ne_of_adj huv
          refine ⟨fun h => hne (htoEdge_inj h), ?_⟩
          have hspec := (hall u).choose_spec.choose_spec
          have hv_nb : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
          rw [← hspec.2.1] at hv_nb
          rcases Finset.mem_union.mp hv_nb with hv3 | hv4
          · refine ⟨Sum.inl (c4 u), by simp [toEdge], ?_⟩
            have hv_in : v ∈ (c4 u).1 := Finset.mem_insert_of_mem hv3
            have hc4eq : c4 u = c4 v := (hc4_iff v (c4 u)).mp hv_in
            simp [toEdge, hc4eq]
          · refine ⟨Sum.inr (c5 u), by simp [toEdge], ?_⟩
            have hv_in : v ∈ (c5 u).1 := Finset.mem_insert_of_mem hv4
            have hc5eq : c5 u = c5 v := (hc5_iff v (c5 u)).mp hv_in
            simp [toEdge, hc5eq] }
  exact ⟨W4 ⊕ W5, inferInstance, H, by convert hbip, ⟨iso⟩⟩

theorem prove_claim_8 : claim_8 := by
  intro V _ G hreg hind hnotL45
  by_contra hno_res
  push_neg at hno_res
  -- (P0): for every w, fv(w) in {22, 24} and 18 <= twoE_sub(N(w)) <= 20
  have hP0 : ∀ w : V, (fv G w = 22 ∨ fv G w = 24) ∧
      18 ≤ twoE_sub G (G.neighborFinset w) ∧ twoE_sub G (G.neighborFinset w) ≤ 20 := by
    intro w
    have h1 := hno_res w
    have h2 := N2_card_le_fv G w
    have ⟨htot, hev⟩ := twoE_nb_add_fv_regular G hreg w
    have hle21 : twoE_sub G (G.neighborFinset w) ≤ 21 := by
      calc twoE_sub G (G.neighborFinset w)
          ≤ ∑ _u ∈ G.neighborFinset w, 3 := Finset.sum_le_sum (fun u hu => hind w u hu)
        _ = 21 := by simp [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq w]
    rcases hev with ⟨m, hm⟩
    exact ⟨by omega, by omega, by omega⟩
  let IsClique34 : V → Prop := fun w =>
    ∃ C3 C4 : Finset V, Disjoint C3 C4 ∧ C3 ∪ C4 = G.neighborFinset w ∧
      C3.card = 3 ∧ C4.card = 4 ∧ G.IsClique (C3 : Set V) ∧ G.IsClique (C4 : Set V) ∧
      ∀ a ∈ C3, ∀ b ∈ C4, ¬ G.Adj a b
  -- (P1): if ¬ IsClique34 w, then no 4-clique in N(w)
  have hP1 : ∀ w : V, ¬ IsClique34 w →
      ∀ X : Finset V, X ⊆ G.neighborFinset w → X.card = 4 → ¬ G.IsClique (X : Set V) := by
    intro w hnot34 X hXsub hX4 hXcl
    set Y := G.neighborFinset w \ X
    have hdisj : Disjoint X Y := Finset.disjoint_sdiff
    have hunion : X ∪ Y = G.neighborFinset w := Finset.union_sdiff_of_subset hXsub
    have hdeg7 : (G.neighborFinset w).card = 7 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq w]
    have hY3 : Y.card = 3 := by
      have := Finset.card_union_of_disjoint hdisj; rw [hunion, hdeg7, hX4] at this; omega
    have hnoXY : ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b := by
      intro a ha b hb hadj
      have ha_nb : a ∈ G.neighborFinset w := hXsub ha
      have hsub : insert b (X.erase a) ⊆ G.neighborFinset a ∩ G.neighborFinset w := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a z).mpr hadj,
            (Finset.mem_sdiff.mp hb).1⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a z).mpr
            (hXcl ha (Finset.mem_of_mem_erase hz') (Finset.mem_erase.mp hz').1.symm),
            hXsub (Finset.mem_of_mem_erase hz')⟩
      have hb_not : b ∉ X.erase a := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase h)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hb_not, Finset.card_erase_of_mem ha, hX4] at hle
      have := hind w a ha_nb; unfold innerDeg at this; omega
    have h2e : twoE_sub G (G.neighborFinset w) = twoE_sub G X + twoE_sub G Y := by
      rw [← hunion]; exact twoE_sub_union_of_no_cross G X Y hdisj hnoXY
    have h2eX : twoE_sub G X ≤ 12 := by have := twoE_sub_le_clique G X; rw [hX4] at this; omega
    have hYcl : G.IsClique (Y : Set V) := by
      by_contra hnotY
      have := twoE_sub_add_two_le_of_not_clique G Y hnotY
      rw [hY3] at this
      have hge18 := (hP0 w).2.1
      omega
    exact hnot34 ⟨Y, X, hdisj.symm, by rw [Finset.union_comm]; exact hunion,
      hY3, hX4, hYcl, hXcl, fun a ha b hb hadj => hnoXY b hb a ha (G.adj_symm hadj)⟩
  -- (P2): if no 4-clique in N(w), every u ∈ N(w) with innerDeg = 3 has >= 1 cross edge
  have hP2 : ∀ w : V, (∀ X : Finset V, X ⊆ G.neighborFinset w → X.card = 4 → ¬ G.IsClique (X : Set V)) →
      ∀ u ∈ G.neighborFinset w, innerDeg G w u = 3 →
      1 ≤ (((G.neighborFinset u ∩ G.neighborFinset w) ×ˢ (G.neighborFinset u ∩ N2 G w)).filter
        (fun p => G.Adj p.1 p.2)).card := by
    intro w hnoK4 u hu hu3
    by_contra hlt
    have h0 : (((G.neighborFinset u ∩ G.neighborFinset w) ×ˢ (G.neighborFinset u ∩ N2 G w)).filter
        (fun p => G.Adj p.1 p.2)).card = 0 := by omega
    obtain ⟨hdisjAB, hunionAB, hcardA⟩ := nb_split_at_neighbor G hu
    set A := insert w (G.neighborFinset u ∩ G.neighborFinset w)
    set B := G.neighborFinset u ∩ N2 G w
    have hA4 : A.card = 4 := by omega
    have hB3 : B.card = 3 := by
      have h7 : (G.neighborFinset u).card = 7 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq u]
      rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB] at h7; omega
    have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hadj
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · have hbN2 := (Finset.mem_inter.mp hb).2
        simp only [N2, Finset.mem_filter] at hbN2
        exact hbN2.2.2.1 hadj
      · have hmem : (a, b) ∈ ((G.neighborFinset u ∩ G.neighborFinset w) ×ˢ B).filter
            (fun p => G.Adj p.1 p.2) := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb⟩, hadj⟩
        have hpos : 0 < (((G.neighborFinset u ∩ G.neighborFinset w) ×ˢ B).filter
            (fun p => G.Adj p.1 p.2)).card := Finset.card_pos.mpr ⟨(a, b), hmem⟩
        omega
    have h2eu : twoE_sub G (G.neighborFinset u) = twoE_sub G A + twoE_sub G B := by
      rw [← hunionAB]; exact twoE_sub_union_of_no_cross G A B hdisjAB hnoAB
    have hB6 : twoE_sub G B ≤ 6 := by have := twoE_sub_le_clique G B; rw [hB3] at this; omega
    have hAcl : G.IsClique (A : Set V) := by
      by_contra hnotA
      have := twoE_sub_add_two_le_of_not_clique G A hnotA; rw [hA4] at this
      have hge18 := (hP0 u).2.1; omega
    let K := insert u (G.neighborFinset u ∩ G.neighborFinset w)
    have hu_not : u ∉ G.neighborFinset u ∩ G.neighborFinset w := by simp [SimpleGraph.mem_neighborFinset]
    have hKsub : K ⊆ G.neighborFinset w := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · exact (Finset.mem_inter.mp hx').2
    have hK4 : K.card = 4 := by rw [Finset.card_insert_of_notMem hu_not]; exact by unfold innerDeg at hu3; omega
    apply hnoK4 K hKsub hK4
    intro x hx y hy hxy
    simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · exact absurd rfl hxy
      · exact (SimpleGraph.mem_neighborFinset G x y).mp (Finset.mem_inter.mp hy').1
    · rcases hy with rfl | hy'
      · exact G.adj_symm ((SimpleGraph.mem_neighborFinset G y x).mp (Finset.mem_inter.mp hx').1)
      · exact hAcl (Finset.mem_insert_of_mem hx') (Finset.mem_insert_of_mem hy') hxy
  -- (P3): if X ⊆ N(w) of size 4 has exactly 1 cross edge to Y = N(w) \ X, then ¬ IsClique34 w ∧ fv G w = 24
  have hP3 : ∀ (w : V) (X : Finset V), X ⊆ G.neighborFinset w → X.card = 4 →
      ((X ×ˢ (G.neighborFinset w \ X)).filter (fun p => G.Adj p.1 p.2)).card = 1 →
      ¬ IsClique34 w ∧ fv G w = 24 := by
    intro w X hXsub hX4 hcard1
    set Y := G.neighborFinset w \ X
    have hdisj : Disjoint X Y := Finset.disjoint_sdiff
    have hunion : X ∪ Y = G.neighborFinset w := Finset.union_sdiff_of_subset hXsub
    have hdeg7 : (G.neighborFinset w).card = 7 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq w]
    have hY3 : Y.card = 3 := by
      have := Finset.card_union_of_disjoint hdisj; rw [hunion, hdeg7, hX4] at this; omega
    obtain ⟨⟨x0, y0⟩, hPeq⟩ := Finset.card_eq_one.mp hcard1
    have hmem0 : (x0, y0) ∈ (X ×ˢ Y).filter (fun p => G.Adj p.1 p.2) := by rw [hPeq]; simp
    simp only [Finset.mem_filter, Finset.mem_product] at hmem0
    rcases hmem0 with ⟨⟨hx0X, hy0Y⟩, hx0y0⟩
    have huniq : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b → a = x0 ∧ b = y0 := by
      intro a ha b hb hadj
      have hm : (a, b) ∈ (X ×ˢ Y).filter (fun p => G.Adj p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hadj⟩
      rw [hPeq, Finset.mem_singleton] at hm
      exact Prod.mk.inj hm
    constructor
    · rintro ⟨C3, C4, hdisjC, hunionC, h3C, h4C, hcl3, hcl4, hnoC⟩
      have hx0_nb : x0 ∈ C3 ∪ C4 := hunionC.symm ▸ hXsub hx0X
      have hy0_nb : y0 ∈ C3 ∪ C4 := hunionC.symm ▸ (Finset.mem_sdiff.mp hy0Y).1
      -- Helper: a clique K of size >= 3 intersecting both X and Y produces >= 2 cross edges!
      have hbadK : ∀ K : Finset V, 3 ≤ K.card → K ⊆ G.neighborFinset w → G.IsClique (K : Set V) →
          x0 ∈ K → y0 ∈ K → False := by
        intro K hK3 hKsub hKcl hxK hyK
        have hx0y0_ne : x0 ≠ y0 := G.ne_of_adj hx0y0
        have hrem : ((K.erase x0).erase y0).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0y0_ne.symm, hyK⟩),
              Finset.card_erase_of_mem hxK]; omega)
        obtain ⟨z, hz⟩ := hrem
        have hzy0 : z ≠ y0 := (Finset.mem_erase.mp hz).1
        have hzx0 : z ≠ x0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        have hzK : z ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        have hz_nb : z ∈ X ∪ Y := hunion.symm ▸ hKsub hzK
        rcases Finset.mem_union.mp hz_nb with hzX | hzY
        · exact hzx0 (huniq z hzX y0 hy0Y (hKcl hzK hyK hzy0)).1
        · exact hzy0 (huniq x0 hx0X z hzY (hKcl hxK hzK hzx0.symm)).2
      rcases Finset.mem_union.mp hx0_nb with hx3 | hx4 <;> rcases Finset.mem_union.mp hy0_nb with hy3 | hy4
      · exact hbadK C3 (by omega) (by rw [← hunionC]; exact Finset.subset_union_left) hcl3 hx3 hy3
      · exact hnoC x0 hx3 y0 hy4 hx0y0
      · exact hnoC y0 hy3 x0 hx4 (G.adj_symm hx0y0)
      · exact hbadK C4 (by omega) (by rw [← hunionC]; exact Finset.subset_union_right) hcl4 hx4 hy4
    · -- Show fv G w = 24
      have hx0_inX : (G.neighborFinset x0 ∩ X).card ≤ 2 := by
        have hsub : insert y0 (G.neighborFinset x0 ∩ X) ⊆ G.neighborFinset x0 ∩ G.neighborFinset w := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x0 z).mpr hx0y0,
              (Finset.mem_sdiff.mp hy0Y).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz').1, hXsub (Finset.mem_inter.mp hz').2⟩
        have hy0_not : y0 ∉ G.neighborFinset x0 ∩ X := fun h => (Finset.mem_sdiff.mp hy0Y).2 (Finset.mem_inter.mp h).2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hy0_not] at hle
        have := hind w x0 (hXsub hx0X); unfold innerDeg at this; omega
      have h2eX : twoE_sub G X ≤ 10 := by
        have hle11 : twoE_sub G X ≤ 11 := by
          unfold twoE_sub
          rw [← Finset.add_sum_erase _ _ hx0X]
          have hrest : ∑ x ∈ X.erase x0, (G.neighborFinset x ∩ X).card ≤ 9 := by
            calc ∑ x ∈ X.erase x0, (G.neighborFinset x ∩ X).card
                ≤ ∑ _x ∈ X.erase x0, 3 := Finset.sum_le_sum (fun x hx => by
                  have := deg_in_sub_le G X (Finset.mem_of_mem_erase hx); rw [hX4] at this; exact this)
              _ = 9 := by rw [Finset.sum_const, Finset.card_erase_of_mem hx0X, hX4]; simp
          omega
        have hevX := even_twoE_sub G X
        rcases hevX with ⟨m, hm⟩
        omega
      have h2eY : twoE_sub G Y ≤ 6 := by have := twoE_sub_le_clique G Y; rw [hY3] at this; omega
      have h2ew := twoE_sub_union_cross G X Y hdisj
      rw [hunion, hcard1] at h2ew
      have ⟨htot, _⟩ := twoE_nb_add_fv_regular G hreg w
      have hP0w := (hP0 w).1
      omega
  -- Choose v not (3,4)-clique-type maximizing fv G v
  let Snon := Finset.univ.filter (fun w : V => ¬ IsClique34 w)
  have hSnon : Snon.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnotL45
    apply isLineGraphOfBipartite45_of_all_clique34 G hreg
    intro w
    by_contra hnot
    have : w ∈ Snon := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnot⟩
    rw [hemp] at this
    exact Finset.notMem_empty w this
  obtain ⟨v, hvS, hv_max⟩ := Finset.exists_max_image Snon (fv G) hSnon
  have hv_not34 : ¬ IsClique34 v := (Finset.mem_filter.mp hvS).2
  have hv_noK4 := hP1 v hv_not34
  set U3 := (G.neighborFinset v).filter (fun u => innerDeg G v u = 3)
  have hdeg7 : (G.neighborFinset v).card = 7 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq v]
  have hsplit_U3 : twoE_sub G (G.neighborFinset v) ≤ 3 * U3.card + 2 * (7 - U3.card) := by
    have hsplit : twoE_sub G (G.neighborFinset v) =
        ∑ u ∈ U3, innerDeg G v u + ∑ u ∈ G.neighborFinset v \ U3, innerDeg G v u := by
      unfold twoE_sub innerDeg
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h1 : ∑ u ∈ U3, innerDeg G v u = 3 * U3.card := by
      calc ∑ u ∈ U3, innerDeg G v u = ∑ _u ∈ U3, 3 :=
            Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
        _ = 3 * U3.card := by simp [mul_comm]
    have h2 : ∑ u ∈ G.neighborFinset v \ U3, innerDeg G v u ≤ 2 * (G.neighborFinset v \ U3).card := by
      calc ∑ u ∈ G.neighborFinset v \ U3, innerDeg G v u
          ≤ ∑ _u ∈ G.neighborFinset v \ U3, 2 := Finset.sum_le_sum (fun u hu => by
            have hu_nb := (Finset.mem_sdiff.mp hu).1
            have hne3 : innerDeg G v u ≠ 3 := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hu_nb, h⟩)
            have := hind v u hu_nb; omega)
        _ = 2 * (G.neighborFinset v \ U3).card := by simp [mul_comm]
    have hcards : U3.card + (G.neighborFinset v \ U3).card = 7 := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hdeg7]
    omega
  rcases (hP0 v).1 with hfv22 | hfv24
  · -- Case fv G v = 22 -> twoE_sub = 20 -> U3.card >= 6!
    have ⟨htot_v, _⟩ := twoE_nb_add_fv_regular G hreg v
    have hU3_ge6 : 6 ≤ U3.card := by omega
    have hge2_all : ∀ u ∈ U3,
        2 ≤ (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
          (fun p => G.Adj p.1 p.2)).card := by
      intro u hu
      have hu_nb := (Finset.mem_filter.mp hu).1
      have hu3 := (Finset.mem_filter.mp hu).2
      have hge1 := hP2 v hv_noK4 u hu_nb hu3
      by_contra hlt2
      have hcard1 : (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
          (fun p => G.Adj p.1 p.2)).card = 1 := by omega
      obtain ⟨hdisjAB, hunionAB, hcardA⟩ := nb_split_at_neighbor G hu_nb
      set A := insert v (G.neighborFinset u ∩ G.neighborFinset v)
      set B := G.neighborFinset u ∩ N2 G v
      have hA_sub : A ⊆ G.neighborFinset u := by rw [← hunionAB]; exact Finset.subset_union_left
      have hB_eq : G.neighborFinset u \ A = B := by rw [← hunionAB, Finset.union_sdiff_cancel_left hdisjAB]
      have hP_eq : ((A ×ˢ (G.neighborFinset u \ A)).filter (fun p => G.Adj p.1 p.2)) =
          ((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ B).filter (fun p => G.Adj p.1 p.2) := by
        rw [hB_eq]
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, A, Finset.mem_insert]
        constructor
        · rintro ⟨⟨rfl | ha', hb⟩, hadj⟩
          · exfalso
            have hbN2 := (Finset.mem_inter.mp hb).2
            simp only [N2, Finset.mem_filter] at hbN2
            exact hbN2.2.2.1 hadj
          · exact ⟨⟨ha', hb⟩, hadj⟩
        · rintro ⟨⟨ha', hb⟩, hadj⟩
          exact ⟨⟨Or.inr ha', hb⟩, hadj⟩
      have hP3u := hP3 u A hA_sub (by omega) (by rw [hP_eq]; exact hcard1)
      have huS : u ∈ Snon := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hP3u.1⟩
      have hle_max := hv_max u huS
      omega
    have h12 : 12 ≤ ∑ u ∈ G.neighborFinset v,
        (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
          (fun p => G.Adj p.1 p.2)).card := by
      calc 12 ≤ 2 * U3.card := by omega
        _ = ∑ _u ∈ U3, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ U3, (((G.neighborFinset u ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u ∩ N2 G v)).filter
              (fun p => G.Adj p.1 p.2)).card := Finset.sum_le_sum hge2_all
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have hdiff4 := four_le_fv_sub_N2_of_twelve_triples G v hv_noK4 h12
    have := hno_res v
    omega
  · -- Case fv G v = 24 -> twoE_sub = 18 -> U3.card >= 4 -> fv - |N2| >= 2!
    have ⟨htot_v, _⟩ := twoE_nb_add_fv_regular G hreg v
    have hU3_ge4 : 4 ≤ U3.card := by omega
    have hdiff2 : 2 ≤ fv G v - (N2 G v).card := by
      refine two_le_fv_sub_N2_of_four_shared G v U3 (Finset.filter_subset _ _) hU3_ge4 ?_
      intro u hu
      have hu_nb := (Finset.mem_filter.mp hu).1
      have hu3 := (Finset.mem_filter.mp hu).2
      have hpos := hP2 v hv_noK4 u hu_nb hu3
      obtain ⟨⟨w, z⟩, hwz⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
      simp only [Finset.mem_filter, Finset.mem_product] at hwz
      exact shared_of_cross_edge G hu_nb ⟨w, hwz.1.1, z, hwz.1.2, hwz.2⟩
    have := hno_res v
    omega

/- ===================== LEMMA 18 (claim_9) ===================== -/

lemma lemma_18_subcase_B2_clique {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v u1 u2 : V) (hv7 : G.degree v = 7) (hu1_nb : u1 ∈ G.neighborFinset v)
    (hu2_nb : u2 ∈ G.neighborFinset v) (hu1_nb_u2 : u1 ∈ G.neighborFinset u2)
    (hu1_lt7 : G.degree u1 < 7) (hu2_ind3 : innerDeg G v u2 = 3)
    (hall7_v : ∀ x ∈ (G.neighborFinset v).erase u1, G.degree x = 7)
    (hout2_v : ∀ x ∈ G.neighborFinset v, 2 ≤ outerDeg G v x)
    (hind3_v : ∀ x ∈ G.neighborFinset v, G.degree x = 7 → innerDeg G v x ≤ 3 ∧ 3 ≤ outerDeg G v x)
    (hv_lt' : fv G v + (fv G v - (N2 G v).card) < if G.degree u1 = 4 then 21 else 22)
    (hAcl : G.IsClique ((insert v (G.neighborFinset u2 ∩ G.neighborFinset v) : Finset V) : Set V)) :
    False := by
  let K := insert u2 (G.neighborFinset u2 ∩ G.neighborFinset v)
  have hu2_not : u2 ∉ G.neighborFinset u2 ∩ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  have hKsub : K ⊆ G.neighborFinset v := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu2_nb
    · exact (Finset.mem_inter.mp hx').2
  have hK4 : K.card = 4 := by
    rw [Finset.card_insert_of_notMem hu2_not]; unfold innerDeg at hu2_ind3; omega
  have hKcl : G.IsClique (K : Set V) := by
    intro x hx y hy hxy
    simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · exact absurd rfl hxy
      · exact (SimpleGraph.mem_neighborFinset G x y).mp (Finset.mem_inter.mp hy').1
    · rcases hy with rfl | hy'
      · exact G.adj_symm ((SimpleGraph.mem_neighborFinset G y x).mp (Finset.mem_inter.mp hx').1)
      · exact hAcl (Finset.mem_insert_of_mem hx') (Finset.mem_insert_of_mem hy') hxy
  have hu1_inK : u1 ∈ K := Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hu1_nb_u2, hu1_nb⟩)
  have hu1_ind_ge3 : 3 ≤ innerDeg G v u1 := by
    have hsub : K.erase u1 ⊆ G.neighborFinset u1 ∩ G.neighborFinset v := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u1 x).mpr
        (hKcl hu1_inK (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm),
        hKsub (Finset.mem_of_mem_erase hx)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu1_inK, hK4] at hle
    exact hle
  have hu1_o2 := hout2_v u1 hu1_nb
  have hu1_io := innerDeg_add_outerDeg G hu1_nb
  have hu1_deg6 : G.degree u1 = 6 := by omega
  have hu1_ind3 : innerDeg G v u1 = 3 := by omega
  have hno_cross_K : ∀ a ∈ K, ∀ b ∈ G.neighborFinset v \ K, ¬ G.Adj a b := by
    intro a ha b hb hadj
    have ha_nb : a ∈ G.neighborFinset v := hKsub ha
    have hsub : insert b (K.erase a) ⊆ G.neighborFinset a ∩ G.neighborFinset v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a x).mpr hadj,
          (Finset.mem_sdiff.mp hb).1⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a x).mpr
          (hKcl ha (Finset.mem_of_mem_erase hx') (Finset.mem_erase.mp hx').1.symm),
          hKsub (Finset.mem_of_mem_erase hx')⟩
    have hb_not : b ∉ K.erase a := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase h)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb_not, Finset.card_erase_of_mem ha, hK4] at hle
    by_cases hau1 : a = u1
    · subst hau1; unfold innerDeg at hu1_ind3; omega
    · have ha7 : G.degree a = 7 := hall7_v a (Finset.mem_erase.mpr ⟨hau1, ha_nb⟩)
      have := (hind3_v a ha_nb ha7).1; unfold innerDeg at this; omega
  have h2ev_split : twoE_sub G (G.neighborFinset v) =
      twoE_sub G K + twoE_sub G (G.neighborFinset v \ K) := by
    have h := twoE_sub_union_of_no_cross G K (G.neighborFinset v \ K) Finset.disjoint_sdiff hno_cross_K
    rwa [Finset.union_sdiff_of_subset hKsub] at h
  have hK_2e : twoE_sub G K ≤ 12 := by have := twoE_sub_le_clique G K; rw [hK4] at this; omega
  have hR_card : (G.neighborFinset v \ K).card = 3 := by
    rw [Finset.card_sdiff_of_subset hKsub, SimpleGraph.card_neighborFinset_eq_degree, hv7, hK4]
  have hR_2e : twoE_sub G (G.neighborFinset v \ K) ≤ 6 := by
    have := twoE_sub_le_clique G (G.neighborFinset v \ K); rw [hR_card] at this; omega
  have hsum_v : twoE_sub G (G.neighborFinset v) + fv G v = 35 + G.degree u1 := by
    have h1 := twoE_nb_add_fv G v
    have hsum_deg : ∑ x ∈ G.neighborFinset v, G.degree x = 42 + G.degree u1 := by
      rw [← Finset.add_sum_erase _ _ hu1_nb]
      have hcard6 : ((G.neighborFinset v).erase u1).card = 6 := by
        rw [Finset.card_erase_of_mem hu1_nb, SimpleGraph.card_neighborFinset_eq_degree, hv7]
      have hrest : ∑ x ∈ (G.neighborFinset v).erase u1, G.degree x = 42 := by
        calc ∑ x ∈ (G.neighborFinset v).erase u1, G.degree x
            = ∑ _x ∈ (G.neighborFinset v).erase u1, 7 := Finset.sum_congr rfl hall7_v
          _ = 42 := by simp [hcard6]
      omega
    rw [hv7, hsum_deg] at h1; omega
  split_ifs at hv_lt' <;> omega

theorem prove_claim_9 : claim_9 := by
  intro V _ G hred hmax hnoShort
  have hne : Nonempty V := by
    by_contra h
    haveI : IsEmpty V := not_nonempty_iff.mp h
    have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  obtain ⟨v0, hv0⟩ := G.exists_maximal_degree_vertex
  rw [hmax] at hv0
  let C := G.connectedComponentMk v0
  have hv0C : v0 ∈ C.supp := by simp [C, SimpleGraph.ConnectedComponent.mem_supp_iff]
  by_cases hCreg : (G.induce C.supp).IsRegularOfDegree 7
  · have hCind : ∀ x : C.supp, ∀ y ∈ (G.induce C.supp).neighborFinset x,
        innerDeg (G.induce C.supp) x y ≤ 3 := by
      intro x y hy
      by_contra hgt
      push_neg at hgt
      apply hnoShort
      refine ⟨x.1, y.1, (SimpleGraph.mem_neighborFinset (G.induce C.supp) x y).mp hy, ?_⟩
      simp only [show (7 : ℕ) ≠ 6 by omega, ↓reduceIte]
      have hdx : G.degree x.1 = 7 := by rw [← component_degree_eq G C x]; exact hCreg.degree_eq x
      have hdy : G.degree y.1 = 7 := by rw [← component_degree_eq G C y]; exact hCreg.degree_eq y
      have hind_eq := component_innerDeg_eq G C x y
      have hcomm : (G.neighborFinset x.1 ∩ G.neighborFinset y.1).card = innerDeg G x.1 y.1 := by
        unfold innerDeg; congr 1; ext w; simp [and_comm]
      refine ⟨hdx, hdy, by omega⟩
    have hCnotL45 : ¬ IsLineGraphOfBipartite (G.induce C.supp) 4 5 := (hred.2.2.2 C).2.1
    obtain ⟨v, hv⟩ := prove_claim_8 C.supp (G.induce C.supp) hCreg hCind hCnotL45
    refine ⟨v.1, by rw [← component_degree_eq G C v]; exact hCreg.degree_eq v, ?_⟩
    by_cases hk7 : kdeg G v.1 7 ≤ 5
    · exact Or.inr (Or.inl hk7)
    · have hdv : G.degree v.1 = 7 := by rw [← component_degree_eq G C v]; exact hCreg.degree_eq v
      have hk7_eq : kdeg G v.1 7 = 7 := by
        unfold kdeg
        have hall7 : ∀ u ∈ G.neighborFinset v.1, G.degree u = 7 := by
          intro u hu
          have hvu : G.Adj v.1 u := (SimpleGraph.mem_neighborFinset G v.1 u).mp hu
          have huC : u ∈ C.supp := by
            have hvC := v.2; rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC ⊢
            rw [← hvC]; exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.adj_symm hvu))
          rw [← component_degree_eq G C ⟨u, huC⟩]
          exact hCreg.degree_eq ⟨u, huC⟩
        rw [Finset.filter_true_of_mem hall7, SimpleGraph.card_neighborFinset_eq_degree, hdv]
      rw [component_fv_eq G C v, component_N2_card_eq G C v] at hv
      exact Or.inr (Or.inr (Or.inr ⟨hk7_eq, hv⟩))
  · -- Component C is not 7-regular
    by_contra hno_opt
    push_neg at hno_opt
    have hdeg_le7 : ∀ w : V, G.degree w ≤ 7 := fun w => by
      have := G.degree_le_maxDegree w; omega
    have hdeg_ne2 : ∀ w : V, G.degree w ≠ 2 := by
      intro w hw2
      apply hred.2.1 {w}
      refine ⟨by omega, by simp, ?_, ?_⟩
      · intro x hx; simp at hx; subst hx; omega
      · intro x hx y hy; simp at hx hy; subst hx; subst hy; rfl
    have hdeg_ne1 : ∀ w : V, G.degree w ≠ 1 := by
      intro w hw1
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hw1]; omega :
        0 < (G.neighborFinset w).card)
      have hwy : G.Adj w y := (SimpleGraph.mem_neighborFinset G w y).mp hy
      apply hred.1 y
      left
      refine ⟨w, (SimpleGraph.mem_neighborFinset G y w).mpr (G.adj_symm hwy), ?_⟩
      have hio := innerDeg_add_outerDeg G ((SimpleGraph.mem_neighborFinset G y w).mpr (G.adj_symm hwy))
      omega
    -- Properties of any degree-7 vertex w under ¬ IsOptimal7 G w
    have hdeg7_props : ∀ w : V, G.degree w = 7 →
        (∀ x ∈ G.neighborFinset w, 2 ≤ outerDeg G w x) ∧
        6 ≤ kdeg G w 7 ∧
        (∀ x ∈ G.neighborFinset w, G.degree x = 7 → innerDeg G w x ≤ 3 ∧ 3 ≤ outerDeg G w x) := by
      intro w hw7
      have hnot := hno_opt w
      have hnot_ext : ¬ (extChildren G w).Nonempty := fun h => hnot ⟨hw7, Or.inl h⟩
      have hk7_ge6 : 6 ≤ kdeg G w 7 := by
        by_contra hlt; exact hnot ⟨hw7, Or.inr (Or.inl (by omega))⟩
      have hout2 : ∀ x ∈ G.neighborFinset w, 2 ≤ outerDeg G w x := by
        intro x hx
        have hne0 : outerDeg G w x ≠ 0 := fun h0 => hred.1 w (Or.inl ⟨x, hx, h0⟩)
        have hne1 : outerDeg G w x ≠ 1 := fun h1 => hnot_ext ⟨x, Finset.mem_filter.mpr ⟨hx, h1⟩⟩
        omega
      have hind3 : ∀ x ∈ G.neighborFinset w, G.degree x = 7 → innerDeg G w x ≤ 3 ∧ 3 ≤ outerDeg G w x := by
        intro x hx hx7
        have hle3 : innerDeg G w x ≤ 3 := by
          by_contra hgt
          push_neg at hgt
          apply hnoShort
          refine ⟨w, x, (SimpleGraph.mem_neighborFinset G w x).mp hx, ?_⟩
          simp only [show (7 : ℕ) ≠ 6 by omega, ↓reduceIte]
          have hcomm : (G.neighborFinset w ∩ G.neighborFinset x).card = innerDeg G w x := by
            unfold innerDeg; congr 1; ext z; simp [and_comm]
          exact ⟨hw7, hx7, by omega⟩
        have hio := innerDeg_add_outerDeg G hx
        exact ⟨hle3, by omega⟩
      exact ⟨hout2, hk7_ge6, hind3⟩
    -- Helper: if w has deg 7 and neighbor u with deg u < 7, then kdeg G w 7 = 6 and all other neighbors have deg 7
    have hk7_six : ∀ w : V, G.degree w = 7 → ∀ u ∈ G.neighborFinset w, G.degree u < 7 →
        kdeg G w 7 = 6 ∧ (∀ x ∈ (G.neighborFinset w).erase u, G.degree x = 7) ∧
        3 ≤ G.degree u ∧ 20 ≤ fv G w ∧
        (G.degree u = 3 → False) ∧
        (4 ≤ G.degree u → kdeg G w 3 = 0 ∧ kdeg G w 4 = if G.degree u = 4 then 1 else 0) ∧
        (4 ≤ G.degree u → fv G w + (fv G w - (N2 G w).card) < if G.degree u = 4 then 21 else 22) := by
      intro w hw7 u hu hud
      obtain ⟨hout2, hk7_ge6, hind3⟩ := hdeg7_props w hw7
      have hsub : (G.neighborFinset w).filter (fun x => G.degree x = 7) ⊆ (G.neighborFinset w).erase u := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxnb, hx7⟩
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, hxnb⟩
      have hcard_e : ((G.neighborFinset w).erase u).card = 6 := by
        rw [Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree, hw7]
      have hk7_le6 : kdeg G w 7 ≤ 6 := by
        unfold kdeg; have := Finset.card_le_card hsub; omega
      have hk7_eq6 : kdeg G w 7 = 6 := by omega
      have heq_f : (G.neighborFinset w).filter (fun x => G.degree x = 7) = (G.neighborFinset w).erase u :=
        Finset.eq_of_subset_of_card_le hsub (by unfold kdeg at hk7_eq6; omega)
      have hall7 : ∀ x ∈ (G.neighborFinset w).erase u, G.degree x = 7 := by
        intro x hx; rw [← heq_f] at hx; exact (Finset.mem_filter.mp hx).2
      have hdu3 : 3 ≤ G.degree u := by
        have hpos : 0 < G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr
            (G.adj_symm ((SimpleGraph.mem_neighborFinset G w u).mp hu))⟩
        have := hdeg_ne1 u; have := hdeg_ne2 u; omega
      have hfv20 : 20 ≤ fv G w := by
        unfold fv
        rw [← Finset.add_sum_erase _ _ hu]
        have hu2 := hout2 u hu
        have hrest : 18 ≤ ∑ x ∈ (G.neighborFinset w).erase u, outerDeg G w x := by
          calc 18 = ∑ _x ∈ (G.neighborFinset w).erase u, 3 := by simp [hcard_e]
            _ ≤ ∑ x ∈ (G.neighborFinset w).erase u, outerDeg G w x :=
                Finset.sum_le_sum (fun x hx => (hind3 x (Finset.mem_of_mem_erase hx) (hall7 x hx)).2)
        omega
      have hk3_eq : ∀ d3 : ℕ, d3 ≠ 7 → kdeg G w d3 = if G.degree u = d3 then 1 else 0 := by
        intro d3 hd3
        unfold kdeg
        by_cases heq : G.degree u = d3
        · rw [if_pos heq]
          have hf_eq : (G.neighborFinset w).filter (fun x => G.degree x = d3) = {u} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hxnb, hxd⟩
              by_contra hne
              have := hall7 x (Finset.mem_erase.mpr ⟨hne, hxnb⟩); omega
            · rintro rfl; exact ⟨hu, heq⟩
          rw [hf_eq, Finset.card_singleton]
        · rw [if_neg heq]
          have hf_eq : (G.neighborFinset w).filter (fun x => G.degree x = d3) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxnb, hxd⟩
            by_cases hxu : x = u
            · subst hxu; exact heq hxd
            · have := hall7 x (Finset.mem_erase.mpr ⟨hxu, hxnb⟩); omega
          rw [hf_eq, Finset.card_empty]
      have hnot3 : G.degree u = 3 → False := by
        intro hu3
        have hk3 : kdeg G w 3 = 1 := by rw [hk3_eq 3 (by omega), if_pos hu3]
        have hk4 : kdeg G w 4 = 0 := by rw [hk3_eq 4 (by omega), if_neg (by omega)]
        exact hno_opt w ⟨hw7, Or.inr (Or.inr (Or.inl ⟨hk7_eq6, by rw [hk3, hk4]; omega⟩))⟩
      have hk34 : 4 ≤ G.degree u → kdeg G w 3 = 0 ∧ kdeg G w 4 = if G.degree u = 4 then 1 else 0 := by
        intro hge4
        exact ⟨by rw [hk3_eq 3 (by omega), if_neg (by omega)], hk3_eq 4 (by omega)⟩
      have hlt_opt : 4 ≤ G.degree u →
          fv G w + (fv G w - (N2 G w).card) < if G.degree u = 4 then 21 else 22 := by
        intro hge4
        obtain ⟨hk3, hk4⟩ := hk34 hge4
        by_contra hge
        push_neg at hge
        apply hno_opt w
        refine ⟨hw7, Or.inr (Or.inr (Or.inl ⟨hk7_eq6, ?_⟩))⟩
        rw [hk3, hk4]
        split_ifs at hge ⊢ <;> omega
      exact ⟨hk7_eq6, hall7, hdu3, hfv20, hnot3, hk34, hlt_opt⟩
    -- Find v in C of degree 7 with a neighbor u1 of degree < 7
    have hex_w : ∃ w0 : C.supp, G.degree w0.1 ≠ 7 := by
      by_contra hall; push_neg at hall
      apply hCreg; intro x; rw [component_degree_eq G C x]; exact hall x
    rcases hex_w with ⟨w0, hw0⟩
    obtain ⟨vC, hv7, u1, hu1_nb, hu1_ne7⟩ :=
      exists_edge_deg_lt_in_component G 7 C ⟨v0, hv0C⟩ w0 hv0.symm hw0
    set v := vC.1
    have hu1_lt7 : G.degree u1 < 7 := by have := hdeg_le7 u1; omega
    obtain ⟨_, hall7_v, hu1_ge3, hfv20, hu1_ne3, _, hv_lt⟩ := hk7_six v hv7 u1 hu1_nb hu1_lt7
    have hu1_ge4 : 4 ≤ G.degree u1 := by
      have hu1_ne3' : G.degree u1 ≠ 3 := hu1_ne3
      omega
    have hv_lt' := hv_lt hu1_ge4
    obtain ⟨hout2_v, _, hind3_v⟩ := hdeg7_props v hv7
    -- Case A: innerDeg G v u1 = 0
    by_cases hu1_ind0 : innerDeg G v u1 = 0
    · have hu1_out : outerDeg G v u1 = G.degree u1 - 1 := by
        have := innerDeg_add_outerDeg G hu1_nb; omega
      have hfv_lb : G.degree u1 + 17 ≤ fv G v := by
        unfold fv
        rw [← Finset.add_sum_erase _ _ hu1_nb]
        have hrest : 18 ≤ ∑ x ∈ (G.neighborFinset v).erase u1, outerDeg G v x := by
          have hcard6 : ((G.neighborFinset v).erase u1).card = 6 := by
            rw [Finset.card_erase_of_mem hu1_nb, SimpleGraph.card_neighborFinset_eq_degree, hv7]
          calc 18 = ∑ _x ∈ (G.neighborFinset v).erase u1, 3 := by simp [hcard6]
            _ ≤ ∑ x ∈ (G.neighborFinset v).erase u1, outerDeg G v x :=
                Finset.sum_le_sum (fun x hx => (hind3_v x (Finset.mem_of_mem_erase hx) (hall7_v x hx)).2)
        omega
      split_ifs at hv_lt' <;> omega
    · -- Case B: u1 has a neighbor u2 in N(v) (so deg u2 = 7!)
      obtain ⟨u2, hu2_in⟩ := Finset.card_pos.mp (by unfold innerDeg at hu1_ind0; omega :
        0 < (G.neighborFinset u1 ∩ G.neighborFinset v).card)
      have hu1u2 : G.Adj u1 u2 := (SimpleGraph.mem_neighborFinset G u1 u2).mp (Finset.mem_inter.mp hu2_in).1
      have hu2_nb : u2 ∈ G.neighborFinset v := (Finset.mem_inter.mp hu2_in).2
      have hu2_ne_u1 : u2 ≠ u1 := (G.ne_of_adj hu1u2).symm
      have hu2_deg7 : G.degree u2 = 7 := hall7_v u2 (Finset.mem_erase.mpr ⟨hu2_ne_u1, hu2_nb⟩)
      -- Subcase B0: outerDeg G v u2 >= 5 -> fv G v >= 22!
      by_cases hu2_out5 : 5 ≤ outerDeg G v u2
      · have hfv22 : 22 ≤ fv G v := by
          unfold fv
          have hu2_e : u2 ∈ (G.neighborFinset v).erase u1 := Finset.mem_erase.mpr ⟨hu2_ne_u1, hu2_nb⟩
          rw [← Finset.add_sum_erase _ _ hu1_nb, ← Finset.add_sum_erase _ _ hu2_e]
          have hu1_o2 := hout2_v u1 hu1_nb
          have hcard5 : (((G.neighborFinset v).erase u1).erase u2).card = 5 := by
            rw [Finset.card_erase_of_mem hu2_e, Finset.card_erase_of_mem hu1_nb,
                SimpleGraph.card_neighborFinset_eq_degree, hv7]
          have hrest : 15 ≤ ∑ x ∈ ((G.neighborFinset v).erase u1).erase u2, outerDeg G v x := by
            calc 15 = ∑ _x ∈ ((G.neighborFinset v).erase u1).erase u2, 3 := by simp [hcard5]
              _ ≤ ∑ x ∈ ((G.neighborFinset v).erase u1).erase u2, outerDeg G v x :=
                  Finset.sum_le_sum (fun x hx => (hind3_v x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
                    (hall7_v x (Finset.mem_of_mem_erase hx))).2)
          omega
        split_ifs at hv_lt' <;> omega
      · -- outerDeg G v u2 is 3 or 4!
        have hu2_ind_out := hind3_v u2 hu2_nb hu2_deg7
        set P := ((G.neighborFinset u2 ∩ G.neighborFinset v) ×ˢ (G.neighborFinset u2 ∩ N2 G v)).filter
          (fun p => G.Adj p.1 p.2)
        by_cases hP2 : 2 ≤ P.card
        · have hdiff2 := two_le_fv_sub_N2_of_two_cross G v u2 hu2_nb hP2
          split_ifs at hv_lt' <;> omega
        · -- P.card <= 1; analyze u2 (degree 7, neighbor u1 of degree < 7)
          have hu1_nb_u2 : u1 ∈ G.neighborFinset u2 := (SimpleGraph.mem_neighborFinset G u2 u1).mpr (G.adj_symm hu1u2)
          obtain ⟨_, hall7_u2, _, _, _, _, hu2_lt⟩ := hk7_six u2 hu2_deg7 u1 hu1_nb_u2 hu1_lt7
          have hu2_lt' := hu2_lt hu1_ge4
          obtain ⟨_, _, hind3_u2⟩ := hdeg7_props u2 hu2_deg7
          have hsum_u2 : twoE_sub G (G.neighborFinset u2) + fv G u2 = 35 + G.degree u1 := by
            have h1 := twoE_nb_add_fv G u2
            have hsum_deg : ∑ x ∈ G.neighborFinset u2, G.degree x = 42 + G.degree u1 := by
              rw [← Finset.add_sum_erase _ _ hu1_nb_u2]
              have hcard6 : ((G.neighborFinset u2).erase u1).card = 6 := by
                rw [Finset.card_erase_of_mem hu1_nb_u2, SimpleGraph.card_neighborFinset_eq_degree, hu2_deg7]
              have hrest : ∑ x ∈ (G.neighborFinset u2).erase u1, G.degree x = 42 := by
                calc ∑ x ∈ (G.neighborFinset u2).erase u1, G.degree x
                    = ∑ _x ∈ (G.neighborFinset u2).erase u1, 7 := Finset.sum_congr rfl hall7_u2
                  _ = 42 := by simp [hcard6]
              omega
            rw [hu2_deg7, hsum_deg] at h1
            omega
          obtain ⟨hdisjAB, hunionAB, hcardA⟩ := nb_split_at_neighbor G hu2_nb
          set A := insert v (G.neighborFinset u2 ∩ G.neighborFinset v)
          set B := G.neighborFinset u2 ∩ N2 G v
          have hP_AB : (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) = P := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, A, Finset.mem_insert, P]
            constructor
            · rintro ⟨⟨rfl | ha', hb⟩, hadj⟩
              · exfalso
                have hbN2 := (Finset.mem_inter.mp hb).2
                simp only [N2, Finset.mem_filter] at hbN2
                exact hbN2.2.2.1 hadj
              · exact ⟨⟨ha', hb⟩, hadj⟩
            · rintro ⟨⟨ha', hb⟩, hadj⟩
              exact ⟨⟨Or.inr ha', hb⟩, hadj⟩
          have h2eu2 : twoE_sub G (G.neighborFinset u2) = twoE_sub G A + twoE_sub G B + 2 * P.card := by
            rw [← hunionAB, ← hP_AB]
            exact twoE_sub_union_cross G A B hdisjAB
          have hio_u2 := innerDeg_add_outerDeg G hu2_nb
          have hAB_sum : A.card + B.card = 7 := by
            rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB,
                SimpleGraph.card_neighborFinset_eq_degree, hu2_deg7]
          have hu1_in_A : u1 ∈ A := Finset.mem_insert_of_mem
            (Finset.mem_inter.mpr ⟨hu1_nb_u2, hu1_nb⟩)
          have hcases_out : outerDeg G v u2 = 4 ∨ outerDeg G v u2 = 3 := by omega
          rcases hcases_out with hout4 | hout3
          · -- Subcase B1: |A| = 3, |B| = 4 -> twoE_sub(N(u2)) <= 18
            have hA3 : A.card = 3 := by omega
            have hB4 : B.card = 4 := by omega
            have h2eA : twoE_sub G A ≤ 6 := by have := twoE_sub_le_clique G A; rw [hA3] at this; omega
            have h2eu2_le18 : twoE_sub G (G.neighborFinset u2) ≤ 18 := by
              by_cases hP0 : P.card = 0
              · have h2eB : twoE_sub G B ≤ 12 := by have := twoE_sub_le_clique G B; rw [hB4] at this; omega
                omega
              · have hP1 : P.card = 1 := by omega
                obtain ⟨⟨w1, z1⟩, hPeq⟩ := Finset.card_eq_one.mp hP1
                have hw1z1_m : (w1, z1) ∈ P := by rw [hPeq]; simp
                simp only [P, Finset.mem_filter, Finset.mem_product] at hw1z1_m
                rcases hw1z1_m with ⟨⟨hw1_in, hz1_in⟩, hw1z1⟩
                have hz1_nb_u2 : z1 ∈ G.neighborFinset u2 := (Finset.mem_inter.mp hz1_in).1
                have hz1_ne_u1 : z1 ≠ u1 := fun h => Finset.disjoint_left.mp hdisjAB hu1_in_A (h ▸ hz1_in)
                have hz1_deg7 : G.degree z1 = 7 := hall7_u2 z1 (Finset.mem_erase.mpr ⟨hz1_ne_u1, hz1_nb_u2⟩)
                have hz1_ind3 := (hind3_u2 z1 hz1_nb_u2 hz1_deg7).1
                have hz1_inB : (G.neighborFinset z1 ∩ B).card ≤ 2 := by
                  have hsub : insert w1 (G.neighborFinset z1 ∩ B) ⊆ G.neighborFinset z1 ∩ G.neighborFinset u2 := by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z1 x).mpr (G.adj_symm hw1z1),
                        (Finset.mem_inter.mp hw1_in).1⟩
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx').1,
                        (Finset.mem_inter.mp (Finset.mem_inter.mp hx').2).1⟩
                  have hw1_notB : w1 ∉ G.neighborFinset z1 ∩ B := fun h =>
                    Finset.disjoint_left.mp hdisjAB (Finset.mem_insert_of_mem hw1_in) (Finset.mem_inter.mp h).2
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem hw1_notB] at hle
                  unfold innerDeg at hz1_ind3
                  omega
                have hz1_inB' : z1 ∈ B := hz1_in
                have h2eB_le11 : twoE_sub G B ≤ 11 := by
                  unfold twoE_sub
                  rw [← Finset.add_sum_erase _ _ hz1_inB']
                  have hrest : ∑ b ∈ B.erase z1, (G.neighborFinset b ∩ B).card ≤ 9 := by
                    calc ∑ b ∈ B.erase z1, (G.neighborFinset b ∩ B).card
                        ≤ ∑ _b ∈ B.erase z1, 3 := Finset.sum_le_sum (fun b hb => by
                          have := deg_in_sub_le G B (Finset.mem_of_mem_erase hb); rw [hB4] at this; exact this)
                      _ = 9 := by rw [Finset.sum_const, Finset.card_erase_of_mem hz1_inB', hB4]; simp
                  omega
                have hevB := even_twoE_sub G B
                rcases hevB with ⟨mb, hmb⟩
                omega
            split_ifs at hu2_lt' <;> omega
          · -- Subcase B2: |A| = 4, |B| = 3
            have hA4 : A.card = 4 := by omega
            have hB3 : B.card = 3 := by omega
            have h2eB : twoE_sub G B ≤ 6 := by have := twoE_sub_le_clique G B; rw [hB3] at this; omega
            by_cases hAcl : G.IsClique (A : Set V)
            · exact lemma_18_subcase_B2_clique G v u1 u2 hv7 hu1_nb hu2_nb hu1_nb_u2 hu1_lt7
                (by omega) hall7_v hout2_v hind3_v hv_lt' hAcl
            · -- A is NOT a 4-clique -> twoE_sub(A) <= 10 -> twoE_sub(N(u2)) <= 10 + 6 + 2 = 18!
              have h2eA := twoE_sub_add_two_le_of_not_clique G A hAcl
              rw [hA4] at h2eA
              split_ifs at hu2_lt' <;> omega

/- ===================== LEMMA 10 (claim_13) & LEMMA 20 (claim_14) ===================== -/

/-- Lemma 10: Under the MIS-6 weight setting of Section 6.1 (monotonicity with w_0=w_1=w_2=0, w_6=1,
    linear extension w_k = w_6 + (k-6)(w_6-w_5) for k >= 7, 6(w_6-w_5) <= w_3, and merge constraint
    w_i + w_j >= w_{i+j-2} for 3 <= i, j <= 6), w_i + w_j >= w_{i+j-2} holds for all i, j >= 1. -/
def claim_13 : Prop :=
  ∀ (w : ℕ → ℝ),
    w 0 = 0 → w 1 = 0 → w 2 = 0 → w 6 = 1 →
    (∀ k : ℕ, w k ≤ w (k + 1)) →
    (∀ k : ℕ, 7 ≤ k → w k = w 6 + ((k : ℝ) - 6) * (w 6 - w 5)) →
    6 * (w 6 - w 5) ≤ w 3 →
    (∀ i j : ℕ, 3 ≤ i → i ≤ 6 → 3 ≤ j → j ≤ 6 → w (i + j - 2) ≤ w i + w j) →
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → w (i + j - 2) ≤ w i + w j

/-- Printed semi-clique-type vertex definition in Section 9.3 (verbatim):
    a set X ⊆ N(v) induces a 4-clique, there is no edge between X and N(v) \ X,
    and X ⊆ N(v) contains at least one pair of non-adjacent vertices. -/
def IsSemiCliqueTypePrinted {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ X : Finset V,
    X ⊆ G.neighborFinset v ∧ X.card = 4 ∧ G.IsClique (X : Set V) ∧
    (∀ a ∈ X, ∀ b ∈ G.neighborFinset v \ X, ¬ G.Adj a b) ∧
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ G.Adj a b

/-- Lemma 20: 8-regular graph with inner-deg <= 3 containing a semi-clique-type vertex
    (under the verbatim printed definition in Section 9.3) has v with
    f_v + (f_v - |N_2(v)|) >= 36. -/
def claim_14 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsRegularOfDegree 8 →
    (∀ v : V, ∀ u ∈ G.neighborFinset v, innerDeg G v u ≤ 3) →
    (∃ v : V, IsSemiCliqueTypePrinted G v) →
    ∃ v : V, fv G v + (fv G v - (N2 G v).card) ≥ 36

theorem prove_claim_13 : claim_13 := by
  intro w hw0 hw1 hw2 hw6 hmono hlin h6Δ hmerge i j hi hj
  have hmono_le : ∀ a b : ℕ, a ≤ b → w a ≤ w b := monotone_nat_of_le_succ hmono
  have hΔ_nonneg : 0 ≤ w 6 - w 5 := by linarith [hmono 5]
  have hge6_formula : ∀ k : ℕ, 6 ≤ k → w k = w 6 + ((k : ℝ) - 6) * (w 6 - w 5) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · norm_num
    · exact hlin k hlt
  have hw_ge_Δ : ∀ k : ℕ, 3 ≤ k → ((k : ℝ) - 2) * (w 6 - w 5) ≤ w k := by
    intro k hk
    by_cases hk6 : k ≤ 6
    · have hw3k : w 3 ≤ w k := hmono_le 3 k hk
      have hk_le : (k : ℝ) - 2 ≤ 6 := by
        have hkr : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
        linarith
      nlinarith
    · have hk7 : 7 ≤ k := by omega
      have hwk := hlin k hk7
      have hw36 : w 3 ≤ w 6 := hmono_le 3 6 (by omega)
      nlinarith
  by_cases hi2 : i ≤ 2
  · have hwi : w i = 0 := by
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl <;> assumption
    have hle : i + j - 2 ≤ j := by omega
    rw [hwi, zero_add]
    exact hmono_le (i + j - 2) j hle
  · by_cases hj2 : j ≤ 2
    · have hwj : w j = 0 := by
        have : j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl <;> assumption
      have hle : i + j - 2 ≤ i := by omega
      rw [hwj, add_zero]
      exact hmono_le (i + j - 2) i hle
    · have hi3 : 3 ≤ i := by omega
      have hj3 : 3 ≤ j := by omega
      by_cases hi6 : i ≤ 6
      · by_cases hj6 : j ≤ 6
        · exact hmerge i j hi3 hi6 hj3 hj6
        · have hjge6 : 6 ≤ j := by omega
          have hsum7 : 7 ≤ i + j - 2 := by omega
          have h1 := hlin (i + j - 2) hsum7
          have h2 := hge6_formula j hjge6
          have h3 := hw_ge_Δ i hi3
          have hcast : ((i + j - 2 : ℕ) : ℝ) = (i : ℝ) + (j : ℝ) - 2 := by
            have hle2 : 2 ≤ i + j := by omega
            rw [Nat.cast_sub hle2, Nat.cast_add]
            norm_num
          rw [hcast] at h1
          linarith
      · have hige6 : 6 ≤ i := by omega
        have hsum7 : 7 ≤ i + j - 2 := by omega
        have h1 := hlin (i + j - 2) hsum7
        have h2 := hge6_formula i hige6
        have h3 := hw_ge_Δ j hj3
        have hcast : ((i + j - 2 : ℕ) : ℝ) = (i : ℝ) + (j : ℝ) - 2 := by
          have hle2 : 2 ≤ i + j := by omega
          rw [Nat.cast_sub hle2, Nat.cast_add]
          norm_num
        rw [hcast] at h1
        linarith

theorem prove_claim_14 : claim_14 := by
  rintro V _ G _ _ ⟨v, X, _, _, hXcl, _, a, ha, b, hb, hab, hnab⟩
  exact False.elim (hnab (hXcl ha hb hab))

end Audit.A3513
