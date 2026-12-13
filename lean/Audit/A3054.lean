import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3054

open Classical

-- ============================================================================
-- Part 1: Basic Graph and Tournament Definitions (Exact from Paper)
-- ============================================================================

/-- Maximum size of a clique in a finite simple graph G. -/
noncomputable def cliqueNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun S : Finset V => if G.IsClique (S : Set V) then S.card else 0)

/-- Maximum size of a stable set in a finite simple graph G (= cliqueNum Gᶜ). -/
noncomputable def stabNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  cliqueNum Gᶜ

/-- Proper k-coloring of a simple graph G. -/
def HasProperColoring {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u v : V, G.Adj u v → c u ≠ c v

lemma exists_properColoring {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ k : ℕ, HasProperColoring G k :=
  ⟨Fintype.card V, Fintype.equivFin V, fun _ _ hadj h =>
    G.ne_of_adj hadj ((Fintype.equivFin V).injective h)⟩

/-- Chromatic number chi(G) of a finite simple graph G. -/
noncomputable def chromNum {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.find (exists_properColoring G)

/-- A finite simple graph G is perfect if chi(H) = omega(H) for every induced subgraph H. -/
def IsPerfect {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, chromNum (G.induce (S : Set V)) = cliqueNum (G.induce (S : Set V))

/-- G has an induced subgraph isomorphic to H. -/
def HasInducedSubgraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W ↪ V, ∀ u v : W, G.Adj (f u) (f v) ↔ H.Adj u v

/-- G is H-free: no induced subgraph of G is isomorphic to H. -/
def IsInducedFree {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ HasInducedSubgraph G H

/-- The three-edge path P_4 on Fin 4: 0 - 1 - 2 - 3. -/
def path4 : SimpleGraph (Fin 4) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

/-- The Erdos-Hajnal property for a finite simple graph H. -/
def HasEHGraph {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsInducedFree G H →
      (n : ℝ) ^ δ ≤ (cliqueNum G : ℝ) ∨ (n : ℝ) ^ δ ≤ (stabNum G : ℝ)

/-- Graph obtained from H1 by substituting H2 for vertex v in V(H1). -/
def graphSubst {V₁ V₂ : Type} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (v : V₁) : SimpleGraph ({u : V₁ // u ≠ v} ⊕ V₂) where
  Adj x y := match x, y with
    | Sum.inl u₁, Sum.inl u₂ => H₁.Adj u₁.1 u₂.1
    | Sum.inr w₁, Sum.inr w₂ => H₂.Adj w₁ w₂
    | Sum.inl u, Sum.inr _ => H₁.Adj u.1 v
    | Sum.inr _, Sum.inl u => H₁.Adj v u.1
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only at h ⊢
    · exact H₁.symm.symm _ _ h
    · exact H₁.symm.symm _ _ h
    · exact H₁.symm.symm _ _ h
    · exact H₂.symm.symm _ _ h⟩
  loopless := ⟨fun x => by
    cases x with
    | inl u => exact H₁.loopless.irrefl u.1
    | inr w => exact H₂.loopless.irrefl w⟩

/-- H is obtained from H1 and H2 (each on at least two vertices) by substitution. -/
def IsGraphSubst {m₁ m₂ m : ℕ} (H₁ : SimpleGraph (Fin m₁)) (H₂ : SimpleGraph (Fin m₂))
    (H : SimpleGraph (Fin m)) : Prop :=
  2 ≤ m₁ ∧ 2 ≤ m₂ ∧ ∃ v : Fin m₁, Nonempty (H ≃g graphSubst H₁ H₂ v)

/-- Good function f : V(G) -> [0, 1] for alpha-narrowness. -/
def IsGoodFunc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ f v ∧ f v ≤ 1) ∧
  ∀ S : Finset V, IsPerfect (G.induce (S : Set V)) → ∑ v ∈ S, f v ≤ 1

/-- G is alpha-narrow if sum_{v in V(G)} f(v)^alpha <= 1 for every good function f. -/
def IsNarrow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : ℝ) : Prop :=
  ∀ f : V → ℝ, IsGoodFunc G f → ∑ v : V, (f v) ^ α ≤ 1

/-- A tournament on V: irreflexive, asymmetric, and total on distinct pairs. -/
def IsTournament {V : Type} (T : V → V → Prop) : Prop :=
  (∀ u : V, ¬ T u u) ∧
  ∀ u v : V, u ≠ v → (T u v ∧ ¬ T v u) ∨ (T v u ∧ ¬ T u v)

/-- Transitivity of a tournament T restricted to a subset S (no cyclic triangles). -/
def IsTransitiveOn {V : Type} (T : V → V → Prop) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, T a b → T b c → T a c

/-- Maximum size alpha(T) of a transitive subtournament of T. -/
noncomputable def transNum {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop) : ℕ :=
  Finset.univ.sup (fun S : Finset V => if IsTransitiveOn T S then S.card else 0)

/-- T has a subtournament isomorphic to S. -/
def HasSubtournament {V W : Type} (T : V → V → Prop) (S : W → W → Prop) : Prop :=
  ∃ f : W ↪ V, ∀ u v : W, T (f u) (f v) ↔ S u v

/-- T is S-free. -/
def IsTournFree {V W : Type} (T : V → V → Prop) (S : W → W → Prop) : Prop :=
  ¬ HasSubtournament T S

/-- The Erdos-Hajnal property for a finite tournament S. -/
def HasEHTourn {m : ℕ} (S : Fin m → Fin m → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (T : Fin n → Fin n → Prop),
      IsTournament T → IsTournFree T S → (n : ℝ) ^ δ ≤ (transNum T : ℝ)

/-- Tournament obtained from S1 by substituting S2 for v in V(S1). -/
def tournSubst {V₁ V₂ : Type} (S₁ : V₁ → V₁ → Prop) (S₂ : V₂ → V₂ → Prop)
    (v : V₁) : ({u : V₁ // u ≠ v} ⊕ V₂) → ({u : V₁ // u ≠ v} ⊕ V₂) → Prop
  | Sum.inl u₁, Sum.inl u₂ => S₁ u₁.1 u₂.1
  | Sum.inr w₁, Sum.inr w₂ => S₂ w₁ w₂
  | Sum.inl u, Sum.inr _ => S₁ u.1 v
  | Sum.inr _, Sum.inl u => S₁ v u.1

/-- S is obtained from S1 and S2 (each on at least two vertices) by tournament substitution. -/
def IsTournSubst {m₁ m₂ m : ℕ} (S₁ : Fin m₁ → Fin m₁ → Prop) (S₂ : Fin m₂ → Fin m₂ → Prop)
    (S : Fin m → Fin m → Prop) : Prop :=
  2 ≤ m₁ ∧ 2 ≤ m₂ ∧
  ∃ (v : Fin m₁) (e : Fin m ≃ ({u : Fin m₁ // u ≠ v} ⊕ Fin m₂)),
    ∀ x y : Fin m, S x y ↔ tournSubst S₁ S₂ v (e x) (e y)

-- ============================================================================
-- Part 2: Formal Statements of All 7 Claims
-- ============================================================================

/-- Theorem 1.3: If G is perfect, then omega(G) >= sqrt(|V(G)|) or alpha(G) >= sqrt(|V(G)|). -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsPerfect G →
    Real.sqrt (n : ℝ) ≤ (cliqueNum G : ℝ) ∨ Real.sqrt (n : ℝ) ≤ (stabNum G : ℝ)

/-- Theorem 2.1 (Seinsche): Every P4-free graph on >= 2 vertices has G or G^c disconnected. -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ n → IsInducedFree G path4 → ¬ G.Connected ∨ ¬ Gᶜ.Connected

/-- Theorem 2.2 (Alon-Pach-Solymosi): Graph substitution preserves the Erdos-Hajnal property. -/
def claim_3 : Prop :=
  ∀ (m₁ m₂ m : ℕ) (H₁ : SimpleGraph (Fin m₁)) (H₂ : SimpleGraph (Fin m₂))
    (H : SimpleGraph (Fin m)),
    HasEHGraph H₁ → HasEHGraph H₂ → IsGraphSubst H₁ H₂ H → HasEHGraph H

/-- Theorem 2.5: Graph substitution preserves alpha-narrowness for alpha >= 1. -/
def claim_4 : Prop :=
  ∀ (m₁ m₂ m : ℕ) (H₁ : SimpleGraph (Fin m₁)) (H₂ : SimpleGraph (Fin m₂))
    (H : SimpleGraph (Fin m)) (α : ℝ),
    1 ≤ α → IsNarrow H₁ α → IsNarrow H₂ α → IsGraphSubst H₁ H₂ H → IsNarrow H α

/-- Theorem 3.1 as printed: omits floor / size threshold, fails on H = K3, G = E3. -/
def claim_5 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsInducedFree G H →
        ∃ A B : Finset (Fin n), Disjoint A B ∧
          (n : ℝ) ^ δ ≤ (A.card : ℝ) ∧ (n : ℝ) ^ δ ≤ (B.card : ℝ) ∧
          ((∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b))

/-- Theorem 3.2 as printed: omits floor / size threshold, fails on H = K3, G = E3. -/
def claim_6 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        IsInducedFree G H → (cliqueNum G : ℝ) < (n : ℝ) ^ δ →
        ∃ A B : Finset (Fin n), Disjoint A B ∧
          (n : ℝ) ^ δ ≤ (A.card : ℝ) ∧ (n : ℝ) ^ δ ≤ (B.card : ℝ) ∧
          (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)

/-- Theorem 4.1: Tournament substitution preserves the Erdos-Hajnal property. -/
def claim_7 : Prop :=
  ∀ (m₁ m₂ m : ℕ) (S₁ : Fin m₁ → Fin m₁ → Prop) (S₂ : Fin m₂ → Fin m₂ → Prop)
    (S : Fin m → Fin m → Prop),
    IsTournament S₁ → IsTournament S₂ → IsTournament S →
    HasEHTourn S₁ → HasEHTourn S₂ → IsTournSubst S₁ S₂ S → HasEHTourn S

-- ============================================================================
-- Part 3: Basic Lemmas on cliqueNum, stabNum, chromNum, Isomorphism, and Proof of claim_1
-- ============================================================================

lemma card_le_cliqueNum {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsClique (S : Set V)) : S.card ≤ cliqueNum G := by
  unfold cliqueNum
  have h := Finset.le_sup (f := fun T : Finset V => if G.IsClique (T : Set V) then T.card else 0)
    (Finset.mem_univ S)
  simpa [hS] using h

lemma exists_clique_card_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsClique (S : Set V) ∧ S.card = cliqueNum G := by
  unfold cliqueNum
  have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ ∅⟩
  obtain ⟨S, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun T : Finset V => if G.IsClique (T : Set V) then T.card else 0)
  by_cases hS : G.IsClique (S : Set V)
  · exact ⟨S, hS, by simpa [hS] using hmax.symm⟩
  · refine ⟨∅, by simp [SimpleGraph.IsClique], ?_⟩
    simpa [hS] using hmax.symm

lemma cliqueNum_le_iff {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} :
    cliqueNum G ≤ k ↔ ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k := by
  constructor
  · intro h S hS; exact (card_le_cliqueNum hS).trans h
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_clique_card_eq G
    rw [← hcard]; exact h S hS

lemma chromNum_spec {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasProperColoring G (chromNum G) :=
  Nat.find_spec (exists_properColoring G)

lemma chromNum_le_of_coloring {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasProperColoring G k) : chromNum G ≤ k :=
  Nat.find_min' (exists_properColoring G) h

lemma cliqueNum_le_chromNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    cliqueNum G ≤ chromNum G := by
  obtain ⟨S, hS, hcard⟩ := exists_clique_card_eq G
  obtain ⟨c, hc⟩ := chromNum_spec G
  have hinj : Set.InjOn c (S : Set V) := by
    intro u hu v hv hEq
    by_contra hne
    exact hc u v (hS hu hv hne) hEq
  rw [← hcard]
  calc S.card = (S.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (chromNum G))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = chromNum G := by simp

lemma cliqueNum_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cliqueNum G = cliqueNum H := by
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro S hS
    have hImg : H.IsClique ((S.image e : Finset W) : Set W) := by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have huv : u ≠ v := fun h => hxy (congr_arg e h)
      exact e.map_rel_iff.mpr (hS hu hv huv)
    rw [← Finset.card_image_of_injective S e.injective]
    exact card_le_cliqueNum hImg
  · rw [cliqueNum_le_iff]
    intro S hS
    have hImg : G.IsClique ((S.image e.symm : Finset V) : Set V) := by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have huv : u ≠ v := fun h => hxy (congr_arg e.symm h)
      exact e.symm.map_rel_iff.mpr (hS hu hv huv)
    rw [← Finset.card_image_of_injective S e.symm.injective]
    exact card_le_cliqueNum hImg

lemma chromNum_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    chromNum G = chromNum H := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := chromNum_spec H
    apply chromNum_le_of_coloring
    exact ⟨fun u => c (e u), fun u v huv => hc (e u) (e v) (e.map_rel_iff.mpr huv)⟩
  · obtain ⟨c, hc⟩ := chromNum_spec G
    apply chromNum_le_of_coloring
    exact ⟨fun u => c (e.symm u), fun u v huv => hc (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr huv)⟩

lemma isPerfect_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsPerfect G) :
    IsPerfect H := by
  intro S
  let T : Finset V := S.image e.symm
  let eST : (G.induce (T : Set V)) ≃g (H.induce (S : Set W)) :=
    { toFun := fun x => ⟨e x.1, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp x.2)
        rw [← hyx]; simpa using hy⟩
      invFun := fun y => ⟨e.symm y.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem e.symm (Finset.mem_coe.mp y.2))⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_rel_iff' := fun {x y} => by exact e.map_rel_iff }
  rw [← chromNum_iso eST, ← cliqueNum_iso eST]
  exact hG T

lemma isPerfect_induce {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsPerfect G) (S : Finset V) : IsPerfect (G.induce (S : Set V)) := by
  intro T
  let U : Finset V := T.image Subtype.val
  let eTU : ((G.induce (S : Set V)).induce (T : Set ↥(S : Set V))) ≃g (G.induce (U : Set V)) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val (Finset.mem_coe.mp x.2))⟩
      invFun := fun y =>
        let hy : ∃ a ∈ T, a.1 = y.1 := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        ⟨Classical.choose hy, Finset.mem_coe.mpr (Classical.choose_spec hy).1⟩
      left_inv := fun x => by
        ext
        exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val (Finset.mem_coe.mp x.2)))))).2
      right_inv := fun y => by
        ext
        exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp y.2))).2
      map_rel_iff' := Iff.rfl }
  rw [chromNum_iso eTU, cliqueNum_iso eTU]
  exact hG U

lemma card_le_chromNum_mul_stabNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype.card V ≤ chromNum G * stabNum G := by
  obtain ⟨c, hc⟩ := chromNum_spec G
  have hpart : Fintype.card V = ∑ i : Fin (chromNum G), (Finset.univ.filter (fun v => c v = i)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  calc ∑ i : Fin (chromNum G), (Finset.univ.filter (fun v => c v = i)).card
      ≤ ∑ _i : Fin (chromNum G), stabNum G := by
        apply Finset.sum_le_sum
        intro i _
        apply card_le_cliqueNum (G := Gᶜ)
        intro u hu v hv huv
        refine ⟨huv, fun hadj => ?_⟩
        have hcu := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
        have hcv := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        exact hc u v hadj (hcu.trans hcv.symm)
    _ = chromNum G * stabNum G := by simp

def induce_univ_iso {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toFun x := x.1
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem prove_claim_1 : claim_1 := by
  intro n G hPerf
  have hchi : chromNum G = cliqueNum G := by
    have h1 := hPerf Finset.univ
    rw [chromNum_iso (induce_univ_iso G), cliqueNum_iso (induce_univ_iso G)] at h1
    exact h1
  have hmul : n ≤ cliqueNum G * stabNum G := by
    have h := card_le_chromNum_mul_stabNum G
    rw [Fintype.card_fin, hchi] at h
    exact h
  by_contra hnot
  push_neg at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hprod : (cliqueNum G : ℝ) * (stabNum G : ℝ) < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    mul_lt_mul'' h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hprod
  have hmulR : (n : ℝ) ≤ (cliqueNum G : ℝ) * (stabNum G : ℝ) := by exact_mod_cast hmul
  linarith

-- ============================================================================
-- Part 4: Proof of claim_2 (Theorem 2.1, Seinsche's Theorem)
-- ============================================================================

/-- Self-complementarity of path4 via permutation 0 -> 2, 1 -> 0, 2 -> 3, 3 -> 1. -/
def path4ComplEquiv : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

lemma path4_free_compl {V : Type} {G : SimpleGraph V} (hfree : IsInducedFree G path4) :
    IsInducedFree Gᶜ path4 := by
  rintro ⟨f, hf⟩
  apply hfree
  refine ⟨path4ComplEquiv.toEmbedding.trans f, fun u v => ?_⟩
  have h1 := hf (path4ComplEquiv u) (path4ComplEquiv v)
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  have hne_iff : path4ComplEquiv u ≠ path4ComplEquiv v ↔ u ≠ v :=
    path4ComplEquiv.injective.ne_iff
  have hcompl_p4 : path4.Adj (path4ComplEquiv u) (path4ComplEquiv v) ↔ u ≠ v ∧ ¬ path4.Adj u v := by
    fin_cases u <;> fin_cases v <;> simp [path4, path4ComplEquiv]
  rw [hcompl_p4] at h1
  by_cases huv : u = v
  · subst huv; simp [G.loopless.irrefl, path4.loopless.irrefl]
  · have hfv : f (path4ComplEquiv u) ≠ f (path4ComplEquiv v) :=
      f.injective.ne (hne_iff.mpr huv)
    have h1' : ¬ G.Adj (f (path4ComplEquiv u)) (f (path4ComplEquiv v)) ↔ ¬ path4.Adj u v := by
      simpa [SimpleGraph.compl_adj, hfv, huv] using h1
    exact not_iff_not.mp h1'

/-- Along a walk from u (with P u) to w (with not P w), there is an edge x-y crossing P
    with both x and y reachable from u. -/
lemma exists_edge_crossing_reachable {V : Type} {G : SimpleGraph V} (P : V → Prop)
    {u w : V} (p : G.Walk u w) (hu : P u) (hw : ¬ P w) :
    ∃ x y : V, G.Reachable u x ∧ G.Reachable u y ∧ G.Adj x y ∧ P x ∧ ¬ P y := by
  induction p with
  | nil => exact absurd hu hw
  | @cons a b c hab p' ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hbx, hby, hxy, hPx, hPy⟩ := ih hb hw
      exact ⟨x, y, (SimpleGraph.Adj.reachable hab).trans hbx,
        (SimpleGraph.Adj.reachable hab).trans hby, hxy, hPx, hPy⟩
    · exact ⟨a, b, SimpleGraph.Reachable.refl a, SimpleGraph.Adj.reachable hab, hab, hu, hb⟩

/-- Core inductive step for Seinsche's theorem: if G is connected, Gᶜ is connected,
    and G \ {v} is disconnected, then G contains an induced path4. -/
lemma has_path4_of_delete_disconnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hGc : Gᶜ.Connected)
    (v : V) (hdisc : ¬ (G.induce {u : V | u ≠ v}).Connected)
    (hne2 : 2 ≤ Fintype.card V) :
    HasInducedSubgraph G path4 := by
  let G' := G.induce {u : V | u ≠ v}
  have hG'ne : Nonempty {u : V // u ≠ v} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hcard : Fintype.card V ≤ 1 := by
      rw [← Finset.card_univ]
      have hsub : (Finset.univ : Finset V) ⊆ {v} := by
        intro u _
        rw [Finset.mem_singleton]
        by_contra huv
        exact h.false ⟨u, huv⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hex_nonadj : ∃ w0 : {u : V // u ≠ v}, ¬ G.Adj v w0.1 := by
    obtain ⟨⟨u0, hu0⟩⟩ := hG'ne
    obtain ⟨p⟩ := hGc.preconnected v u0
    cases p with
    | nil => exact absurd rfl hu0
    | @cons _ b _ hvb _ => exact ⟨⟨b, hvb.1.symm⟩, hvb.2⟩
  obtain ⟨w0, hw0⟩ := hex_nonadj
  let C : Set {u : V // u ≠ v} := {u | G'.Reachable w0 u}
  have hex_D : ∃ d0 : {u : V // u ≠ v}, d0 ∉ C := by
    by_contra hall
    push_neg at hall
    apply hdisc
    exact ⟨fun x y => (hall x).symm.trans (hall y)⟩
  obtain ⟨d0, hd0⟩ := hex_D
  have hno_CD : ∀ x y : {u : V // u ≠ v}, x ∈ C → y ∉ C → ¬ G.Adj x.1 y.1 := by
    intro x y hx hy hadj
    exact hy (hx.trans (SimpleGraph.Adj.reachable hadj))
  have hex_x0 : ∃ x0 : {u : V // u ≠ v}, x0 ∈ C ∧ G.Adj v x0.1 := by
    obtain ⟨p⟩ := hG.preconnected w0.1 d0.1
    let Q : V → Prop := fun u => ∃ h : u ≠ v, (⟨u, h⟩ : {a : V // a ≠ v}) ∈ C
    have hQw0 : Q w0.1 := ⟨w0.2, SimpleGraph.Reachable.refl w0⟩
    have hQd0 : ¬ Q d0.1 := fun ⟨_, h⟩ => hd0 h
    obtain ⟨x, y, _, _, hxy, hQx, hQy⟩ := exists_edge_crossing_reachable Q p hQw0 hQd0
    obtain ⟨hxne, hxC⟩ := hQx
    by_cases hyv : y = v
    · subst hyv; exact ⟨⟨x, hxne⟩, hxC, G.symm.symm _ _ hxy⟩
    · exfalso
      exact hno_CD ⟨x, hxne⟩ ⟨y, hyv⟩ hxC (fun hyC => hQy ⟨hyv, hyC⟩) hxy
  obtain ⟨x0, hx0C, hvx0⟩ := hex_x0
  have hex_z : ∃ z : {u : V // u ≠ v}, z ∉ C ∧ G.Adj v z.1 := by
    obtain ⟨p⟩ := hG.preconnected d0.1 w0.1
    let R : V → Prop := fun u => ∃ h : u ≠ v, (⟨u, h⟩ : {a : V // a ≠ v}) ∉ C
    have hRd0 : R d0.1 := ⟨d0.2, hd0⟩
    have hRw0 : ¬ R w0.1 := fun ⟨_, h⟩ => h (SimpleGraph.Reachable.refl w0)
    obtain ⟨z, y, _, _, hzy, hRz, hRy⟩ := exists_edge_crossing_reachable R p hRd0 hRw0
    obtain ⟨hzne, hzD⟩ := hRz
    by_cases hyv : y = v
    · subst hyv; exact ⟨⟨z, hzne⟩, hzD, G.symm.symm _ _ hzy⟩
    · exfalso
      have hyC : (⟨y, hyv⟩ : {a : V // a ≠ v}) ∈ C := by
        by_contra hnot; exact hRy ⟨hyv, hnot⟩
      exact hno_CD ⟨y, hyv⟩ ⟨z, hzne⟩ hyC hzD (G.symm.symm _ _ hzy)
  obtain ⟨z, hzD, hvz⟩ := hex_z
  obtain ⟨p'⟩ := hx0C.symm
  obtain ⟨x, y, hx_r, hy_r, hxy, hvx, hvy⟩ :=
    exists_edge_crossing_reachable (fun u : {a : V // a ≠ v} => G.Adj v u.1) p' hvx0 hw0
  have hxC : x ∈ C := hx0C.trans hx_r
  have hyC : y ∈ C := hx0C.trans hy_r
  -- The 4 vertices (z.1, v, x.1, y.1) form an induced path4!
  have hzv : z.1 ≠ v := z.2
  have hxv : x.1 ≠ v := x.2
  have hyv : y.1 ≠ v := y.2
  have hzx : z.1 ≠ x.1 := fun h => hzD (by rwa [show z = x from Subtype.ext h])
  have hzy : z.1 ≠ y.1 := fun h => hzD (by rwa [show z = y from Subtype.ext h])
  have hxy_ne : x.1 ≠ y.1 := G.ne_of_adj hxy
  have hnot_zx : ¬ G.Adj z.1 x.1 := fun h => hno_CD x z hxC hzD (G.symm.symm _ _ h)
  have hnot_zy : ¬ G.Adj z.1 y.1 := fun h => hno_CD y z hyC hzD (G.symm.symm _ _ h)
  let fFun : Fin 4 → V := ![z.1, v, x.1, y.1]
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [fFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hab ⊢
    all_goals first | rfl | exact absurd hab hzv | exact absurd hab hzx | exact absurd hab hzy |
      exact absurd hab hzv.symm | exact absurd hab hxv.symm | exact absurd hab hyv.symm |
      exact absurd hab hzx.symm | exact absurd hab hxv | exact absurd hab hxy_ne |
      exact absurd hab hzy.symm | exact absurd hab hyv | exact absurd hab hxy_ne.symm
  refine ⟨⟨fFun, hf_inj⟩, fun a b => ?_⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Function.Embedding.coeFn_mk, fFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, path4]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true (G.symm.symm _ _ hvz) (by decide)
    | exact iff_of_true hvz (by decide)
    | exact iff_of_true hvx (by decide)
    | exact iff_of_true (G.symm.symm _ _ hvx) (by decide)
    | exact iff_of_true hxy (by decide)
    | exact iff_of_true (G.symm.symm _ _ hxy) (by decide)
    | exact iff_of_false hnot_zx (by decide)
    | exact iff_of_false (fun h => hnot_zx (G.symm.symm _ _ h)) (by decide)
    | exact iff_of_false hnot_zy (by decide)
    | exact iff_of_false (fun h => hnot_zy (G.symm.symm _ _ h)) (by decide)
    | exact iff_of_false hvy (by decide)
    | exact iff_of_false (fun h => hvy (G.symm.symm _ _ h)) (by decide)

lemma connected_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Connected ↔ H.Connected := by
  constructor
  · intro hG
    haveI : Nonempty W := ⟨e (Classical.choice hG.nonempty)⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hG.preconnected (e.symm x) (e.symm y)
    have hmap : H.Reachable (e (e.symm x)) (e (e.symm y)) := (p.map e.toHom).reachable
    simpa using hmap
  · intro hH
    haveI : Nonempty V := ⟨e.symm (Classical.choice hH.nonempty)⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hH.preconnected (e x) (e y)
    have hmap : G.Reachable (e.symm (e x)) (e.symm (e y)) := (p.map e.symm.toHom).reachable
    simpa using hmap

theorem prove_claim_2 : claim_2 := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ m ih =>
    intro G hm hfree
    by_cases hm1 : m = 1
    · subst hm1
      by_cases hadj : G.Adj 0 1
      · right
        intro hGc
        obtain ⟨p⟩ := hGc.preconnected 0 1
        cases p with
        | @cons _ b _ h0b _ =>
          have hb1 : b = 1 := by fin_cases b; exact absurd rfl h0b.1; rfl
          subst hb1; exact h0b.2 hadj
      · left
        intro hG
        obtain ⟨p⟩ := hG.preconnected 0 1
        cases p with
        | @cons _ b _ h0b _ =>
          have hb1 : b = 1 := by fin_cases b; exact absurd rfl (G.ne_of_adj h0b); rfl
          subst hb1; exact hadj h0b
    · have hm2 : 2 ≤ m := by omega
      by_contra hboth
      push_neg at hboth
      obtain ⟨hG, hGc⟩ := hboth
      let v : Fin (m + 1) := 0
      let G' := G.induce {u : Fin (m + 1) | u ≠ v}
      let eFin : {u : Fin (m + 1) // u ≠ v} ≃ Fin m :=
        { toFun := fun u => ⟨u.1.1 - 1, by
            have hpos : 0 < u.1.1 := Nat.pos_of_ne_zero (fun h => u.2 (Fin.ext h))
            have hlt := u.1.2; omega⟩
          invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
          left_inv := fun u => by
            ext; dsimp
            have hpos : 0 < u.1.1 := Nat.pos_of_ne_zero (fun h => u.2 (Fin.ext h))
            omega
          right_inv := fun i => by ext; simp }
      let G0 : SimpleGraph (Fin m) := G'.map eFin.toEmbedding
      let eIso : G' ≃g G0 := SimpleGraph.Iso.map eFin G'
      have hG0_free : IsInducedFree G0 path4 := by
        rintro ⟨f, hf⟩
        apply hfree
        refine ⟨(f.trans eFin.symm.toEmbedding).trans (Function.Embedding.subtype _), fun a b => ?_⟩
        have h1 := hf a b
        have h2 : G0.Adj (f a) (f b) ↔ G'.Adj (eFin.symm (f a)) (eFin.symm (f b)) :=
          (eIso.symm.map_rel_iff (a := f a) (b := f b)).symm
        exact h2.symm.trans h1
      rcases ih G0 hm2 hG0_free with hG0_disc | hG0c_disc
      · have hG'disc : ¬ G'.Connected := fun h => hG0_disc ((connected_iso eIso).mp h)
        exact hfree (has_path4_of_delete_disconnected hG hGc v hG'disc (by simp; omega))
      · have hG'c_disc : ¬ (Gᶜ.induce {u : Fin (m + 1) | u ≠ v}).Connected := by
          intro h
          apply hG0c_disc
          have eIsoC : (Gᶜ.induce {u : Fin (m + 1) | u ≠ v}) ≃g G0ᶜ :=
            { toEquiv := eFin
              map_rel_iff' := fun {a b} => by
                simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj]
                have hne : eFin a ≠ eFin b ↔ a.1 ≠ b.1 :=
                  eFin.injective.ne_iff.trans Subtype.coe_ne_coe.symm
                have hadj : G0.Adj (eFin a) (eFin b) ↔ G.Adj a.1 b.1 := eIso.map_rel_iff
                rw [hne, hadj] }
          exact (connected_iso eIsoC).mp h
        have hGc_free : IsInducedFree Gᶜ path4 := path4_free_compl hfree
        have hGcc : (Gᶜ)ᶜ.Connected := by rwa [compl_compl]
        exact hGc_free (has_path4_of_delete_disconnected hGc hGcc v hG'c_disc (by simp; omega))

-- ============================================================================
-- Part 5: Alon-Pach-Solymosi Counting Lemma & Proofs of claim_3 and claim_7
-- ============================================================================

lemma pow_le_descFactorial {n k : ℕ} : (n - k) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : n - (k + 1) ≤ n - k := by omega
    exact Nat.mul_le_mul h2 (h1.trans ih)

lemma choose_mul_factorial_ge {n k : ℕ} :
    (n - k) ^ k ≤ n.choose k * k.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact pow_le_descFactorial

lemma choose_mul_factorial_le {s k : ℕ} :
    s.choose k * k.factorial ≤ s ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow s k

/-- Alon-Pach-Solymosi double counting lemma for induced embeddings. -/
lemma aps_extension_counting {n k s : ℕ} (hks : k ≤ s) (hsn : s ≤ n)
    (v : Fin k) (Emb : Finset (Fin k ↪ Fin n))
    (hcover : ∀ U : Finset (Fin n), U.card = s → ∃ f ∈ Emb, Finset.univ.image f ⊆ U) :
    ∃ g : {u : Fin k // u ≠ v} → Fin n,
      (n - k) ^ k ≤
        (Finset.univ.filter (fun w : Fin n =>
          ∃ f ∈ Emb, (∀ u : {u : Fin k // u ≠ v}, f u.1 = g u) ∧ f v = w)).card *
        n ^ (k - 1) * s ^ k := by
  -- Step 1: Double count pairs (U, f) with |U| = s, f ∈ Emb, image f ⊆ U
  let P := Finset.powersetCard s (Finset.univ : Finset (Fin n))
  have hP_card : P.card = n.choose s := by
    simp [P, Finset.card_powersetCard]
  have hstep1 : n.choose s ≤ Emb.card * (n - k).choose (s - k) := by
    have hsub : P ⊆ Emb.biUnion (fun f => P.filter (fun U => Finset.univ.image f ⊆ U)) := by
      intro U hU
      rw [Finset.mem_powersetCard] at hU
      obtain ⟨f, hf, hsubf⟩ := hcover U hU.2
      exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr hU, hsubf⟩⟩
    have hfiber : ∀ f ∈ Emb, (P.filter (fun U => Finset.univ.image f ⊆ U)).card =
        (n - k).choose (s - k) := by
      intro f _
      let I := Finset.univ.image f
      have hIcard : I.card = k := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      let R := Finset.univ \ I
      have hRcard : R.card = n - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIcard]
      have hbij : (P.filter (fun U => I ⊆ U)).card = (Finset.powersetCard (s - k) R).card := by
        apply Finset.card_bij (fun U _ => U \ I)
        · intro U hU
          have hUP := (Finset.mem_filter.mp hU).1
          have hIU := (Finset.mem_filter.mp hU).2
          have hUc := (Finset.mem_powersetCard.mp hUP).2
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
          rw [Finset.card_sdiff_of_subset hIU, hUc, hIcard]
        · intro U₁ hU₁ U₂ hU₂ heq
          have h1 := (Finset.mem_filter.mp hU₁).2
          have h2 := (Finset.mem_filter.mp hU₂).2
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          refine ⟨T ∪ I, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            have hdisj : Disjoint T I := by
              rw [Finset.disjoint_left]
              intro x hxT hxI
              exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxI
            refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
            rw [Finset.card_union_of_disjoint hdisj, hT.2, hIcard]; omega
          · have hdisj : Disjoint T I := by
              rw [Finset.disjoint_left]
              intro x hxT hxI
              exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxI
            exact Finset.union_sdiff_cancel_right hdisj
      rw [hbij, Finset.card_powersetCard, hRcard]
    calc n.choose s = P.card := hP_card.symm
      _ ≤ (Emb.biUnion (fun f => P.filter (fun U => Finset.univ.image f ⊆ U))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ f ∈ Emb, (P.filter (fun U => Finset.univ.image f ⊆ U)).card :=
          Finset.card_biUnion_le
      _ = ∑ _f ∈ Emb, (n - k).choose (s - k) := Finset.sum_congr rfl hfiber
      _ = Emb.card * (n - k).choose (s - k) := by simp
  -- Step 2: Deduce n.choose k ≤ Emb.card * s.choose k
  have hstep2 : n.choose k ≤ Emb.card * s.choose k := by
    have hident : n.choose s * s.choose k = n.choose k * (n - k).choose (s - k) :=
      Nat.choose_mul hks
    have hpos : 0 < (n - k).choose (s - k) := Nat.choose_pos (by omega)
    have hmul : n.choose k * (n - k).choose (s - k) ≤ (Emb.card * s.choose k) * (n - k).choose (s - k) := by
      calc n.choose k * (n - k).choose (s - k)
          = n.choose s * s.choose k := hident.symm
        _ ≤ (Emb.card * (n - k).choose (s - k)) * s.choose k := Nat.mul_le_mul_right _ hstep1
        _ = (Emb.card * s.choose k) * (n - k).choose (s - k) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  -- Step 3: Pigeonhole over restrictions g : {u : Fin k // u ≠ v} → Fin n
  let Ext : ({u : Fin k // u ≠ v} → Fin n) → Finset (Fin n) := fun g =>
    Finset.univ.filter (fun w : Fin n =>
      ∃ f ∈ Emb, (∀ u : {u : Fin k // u ≠ v}, f u.1 = g u) ∧ f v = w)
  have hEmb_le : Emb.card ≤ ∑ g : {u : Fin k // u ≠ v} → Fin n, (Ext g).card := by
    let restrict : (Fin k ↪ Fin n) → ({u : Fin k // u ≠ v} → Fin n) := fun f u => f u.1
    have hpart : Emb.card = ∑ g : {u : Fin k // u ≠ v} → Fin n, (Emb.filter (fun f => restrict f = g)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f; simp
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro f h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    apply Finset.sum_le_sum
    intro g _
    have hinj : Set.InjOn (fun f : Fin k ↪ Fin n => f v) (Emb.filter (fun f => restrict f = g) : Set _) := by
      intro f₁ hf₁ f₂ hf₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2
      apply Function.Embedding.ext
      intro x
      by_cases hxv : x = v
      · rw [hxv]; exact heq
      · exact congr_fun (h1.trans h2.symm) ⟨x, hxv⟩
    have hsub : (Emb.filter (fun f => restrict f = g)).image (fun f => f v) ⊆ Ext g := by
      intro w hw
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
      have hfE := (Finset.mem_filter.mp hf).1
      have hfr := (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f, hfE, fun u => congr_fun hfr u, rfl⟩⟩
    calc (Emb.filter (fun f => restrict f = g)).card
        = ((Emb.filter (fun f => restrict f = g)).image (fun f => f v)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Ext g).card := Finset.card_le_card hsub
  have hdom_card : Fintype.card ({u : Fin k // u ≠ v} → Fin n) = n ^ (k - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hsub_card : Fintype.card {u : Fin k // u ≠ v} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hsub_card]
  have hne_dom : (Finset.univ : Finset ({u : Fin k // u ≠ v} → Fin n)).Nonempty := by
    by_cases hn0 : n = 0
    · subst hn0
      have hk0 : k = 0 := by omega
      subst hk0; exact absurd v.2 (by omega)
    · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      exact Finset.univ_nonempty
  obtain ⟨g0, _, hg0max⟩ := Finset.exists_max_image Finset.univ (fun g => (Ext g).card) hne_dom
  have hEmb_bound : Emb.card ≤ (Ext g0).card * n ^ (k - 1) := by
    calc Emb.card ≤ ∑ g : {u : Fin k // u ≠ v} → Fin n, (Ext g).card := hEmb_le
      _ ≤ ∑ _g : {u : Fin k // u ≠ v} → Fin n, (Ext g0).card :=
          Finset.sum_le_sum (fun g _ => hg0max g (Finset.mem_univ g))
      _ = Fintype.card ({u : Fin k // u ≠ v} → Fin n) * (Ext g0).card := by simp
      _ = (Ext g0).card * n ^ (k - 1) := by rw [hdom_card, mul_comm]
  refine ⟨g0, ?_⟩
  calc (n - k) ^ k ≤ n.choose k * k.factorial := choose_mul_factorial_ge
    _ ≤ (Emb.card * s.choose k) * k.factorial := Nat.mul_le_mul_right _ hstep2
    _ = Emb.card * (s.choose k * k.factorial) := by ring
    _ ≤ ((Ext g0).card * n ^ (k - 1)) * s ^ k :=
        Nat.mul_le_mul hEmb_bound choose_mul_factorial_le

/-- Real-analysis exponent setup for Alon-Pach-Solymosi substitution theorems. -/
lemma aps_exponent_bound {k : ℕ} (hk2 : 2 ≤ k) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ n : ℕ, 2 ≤ n → n ≤ (4 * k + 4) ^ (4 * k) → (n : ℝ) ^ δ ≤ 2) ∧
      (∀ n : ℕ, (4 * k + 4) ^ (4 * k) < n →
        let s : ℕ := max k (Nat.ceil ((n : ℝ) ^ (δ / δ₁)))
        k ≤ s ∧ s ≤ n ∧ (n : ℝ) ^ δ ≤ (s : ℝ) ^ δ₁ ∧
        ∀ W : ℕ, (n - k) ^ k ≤ W * n ^ (k - 1) * s ^ k → (n : ℝ) ^ δ ≤ (W : ℝ) ^ δ₂) := by
  let N₀ : ℕ := (4 * k + 4) ^ (4 * k)
  have hN₀_gt2 : (2 : ℝ) < (N₀ : ℝ) := by
    have h1 : 12 ≤ 4 * k + 4 := by omega
    have h2 : 12 ^ 1 ≤ N₀ := by
      calc 12 ^ 1 ≤ (4 * k + 4) ^ 1 := Nat.pow_le_pow_left h1 1
        _ ≤ (4 * k + 4) ^ (4 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 < N₀ := by omega
    exact_mod_cast this
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := min (δ₁ / (2 * (k : ℝ))) (min (δ₂ / 4) (Real.log 2 / Real.log (N₀ : ℝ)))
  have hδ_pos : 0 < δ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    exact lt_min (by positivity) (lt_min (by positivity) (div_pos hlog2_pos hlogN₀_pos))
  have hδ_le1 : δ ≤ δ₁ / (2 * (k : ℝ)) := min_le_left _ _
  have hδ_le2 : δ ≤ δ₂ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ Real.log 2 / Real.log (N₀ : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro n hn2 hnN
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hleN : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hnN
    have h1 : (n : ℝ) ^ δ ≤ (N₀ : ℝ) ^ δ :=
      Real.rpow_le_rpow (le_of_lt hn_pos) hleN (le_of_lt hδ_pos)
    have h2 : (N₀ : ℝ) ^ δ ≤ (N₀ : ℝ) ^ (Real.log 2 / Real.log (N₀ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hδ_le3
    have h3 : (N₀ : ℝ) ^ (Real.log 2 / Real.log (N₀ : ℝ)) = 2 := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (N₀ : ℝ))]
      rw [mul_div_cancel₀ _ (ne_of_gt hlogN₀_pos), Real.exp_log (by norm_num)]
    linarith
  · intro n hnN
    dsimp only
    let s : ℕ := max k (Nat.ceil ((n : ℝ) ^ (δ / δ₁)))
    have hks : k ≤ s := le_max_left _ _
    have hn_ge_N₀ : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hnN)
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hN₀_fourth : ((4 * k + 4 : ℕ) : ℝ) ^ k = (N₀ : ℝ) ^ ((1 : ℝ) / 4) := by
      have hcast : (N₀ : ℝ) = ((4 * k + 4 : ℕ) : ℝ) ^ (4 * k) := by push_cast [N₀]; rfl
      conv_rhs => rw [hcast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : ((4 * k : ℕ) : ℝ) * ((1 : ℝ) / 4) = (k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have h2s_pow : (2 * (s : ℝ)) ^ k ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      have hceil_bound : (s : ℝ) ≤ max (k : ℝ) (2 * (n : ℝ) ^ (δ / δ₁)) := by
        dsimp only [s]
        rw [Nat.cast_max]
        apply max_le_max_left
        have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (δ / δ₁) :=
          Real.one_le_rpow (le_of_lt hn_gt1) (by positivity)
        have hlt : (Nat.ceil ((n : ℝ) ^ (δ / δ₁)) : ℝ) < (n : ℝ) ^ (δ / δ₁) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith
      rcases le_total (k : ℝ) (2 * (n : ℝ) ^ (δ / δ₁)) with hle | hge
      · rw [max_eq_right hle] at hceil_bound
        have h2s : 2 * (s : ℝ) ≤ 4 * (n : ℝ) ^ (δ / δ₁) := by linarith
        have h4le : (4 : ℝ) ≤ ((4 * k + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 4 * k + 4 by omega)
        have hpow1 : (2 * (s : ℝ)) ^ k ≤ (4 : ℝ) ^ k * (n : ℝ) ^ (δ / δ₁ * (k : ℝ)) := by
          have h0 : (2 * (s : ℝ)) ^ k ≤ (4 * (n : ℝ) ^ (δ / δ₁)) ^ k :=
            pow_le_pow_left₀ (by positivity) h2s k
          conv_rhs at h0 =>
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / δ₁)), ← Real.rpow_mul (le_of_lt hn_pos)]
          exact h0
        have hexp_le : δ / δ₁ * (k : ℝ) ≤ (1 : ℝ) / 2 := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hδ₁]
          have hmul := mul_le_mul_of_nonneg_right hδ_le1 (le_of_lt (show (0 : ℝ) < 2 * (k : ℝ) by positivity))
          rw [div_mul_cancel₀ _ (ne_of_gt (show (0 : ℝ) < 2 * (k : ℝ) by positivity))] at hmul
          linarith
        have hr1 : (4 : ℝ) ^ k ≤ (N₀ : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← hN₀_fourth]; exact pow_le_pow_left₀ (by norm_num) h4le k
        have hr2 : (N₀ : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hn_ge_N₀ (by norm_num)
        have hr3 : (n : ℝ) ^ (δ / δ₁ * (k : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) hexp_le
        calc (2 * (s : ℝ)) ^ k
            ≤ (4 : ℝ) ^ k * (n : ℝ) ^ (δ / δ₁ * (k : ℝ)) := hpow1
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul (hr1.trans hr2) hr3 (by positivity) (by positivity)
          _ = (n : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
      · rw [max_eq_left hge] at hceil_bound
        have h2s : 2 * (s : ℝ) ≤ ((4 * k + 4 : ℕ) : ℝ) := by
          have : (2 * (k : ℝ)) ≤ ((4 * k + 4 : ℕ) : ℝ) := by push_cast; linarith
          linarith
        calc (2 * (s : ℝ)) ^ k
            ≤ ((4 * k + 4 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h2s k
          _ = (N₀ : ℝ) ^ ((1 : ℝ) / 4) := hN₀_fourth
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hn_ge_N₀ (by norm_num)
          _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) (by norm_num)
    have hsn : s ≤ n := by
      have hs_ge1 : (1 : ℝ) ≤ (2 * (s : ℝ)) := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (hk2.trans hks)
        linarith
      have h1 : (s : ℝ) ≤ (2 * (s : ℝ)) ^ k := by
        have : (2 * (s : ℝ)) ^ 1 ≤ (2 * (s : ℝ)) ^ k := pow_le_pow_right₀ hs_ge1 (by omega)
        simp only [pow_one] at this; linarith
      have h2 : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) (by norm_num)
      rw [Real.rpow_one] at h2
      have hsnR : (s : ℝ) ≤ (n : ℝ) := (h1.trans h2s_pow).trans h2
      exact_mod_cast hsnR
    have hs_rpow : (n : ℝ) ^ δ ≤ (s : ℝ) ^ δ₁ := by
      have hle_s : (n : ℝ) ^ (δ / δ₁) ≤ (s : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right k _))
      calc (n : ℝ) ^ δ = (n : ℝ) ^ ((δ / δ₁) * δ₁) := by rw [div_mul_cancel₀ _ (ne_of_gt hδ₁)]
        _ = ((n : ℝ) ^ (δ / δ₁)) ^ δ₁ := Real.rpow_mul (le_of_lt hn_pos) _ _
        _ ≤ (s : ℝ) ^ δ₁ := Real.rpow_le_rpow (by positivity) hle_s (le_of_lt hδ₁)
    refine ⟨hks, hsn, hs_rpow, ?_⟩
    intro W hW
    have h2kn : 2 * k ≤ n := by
      have h1 : 2 * k ≤ 4 * k + 4 := by omega
      have h2 : 4 * k + 4 ≤ N₀ := by
        calc 4 * k + 4 = (4 * k + 4) ^ 1 := (pow_one _).symm
          _ ≤ (4 * k + 4) ^ (4 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hW_real : ((n - k : ℕ) : ℝ) ^ k ≤ (W : ℝ) * (n : ℝ) ^ (k - 1) * (s : ℝ) ^ k := by
      exact_mod_cast hW
    have hhalf : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n)]
      have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2kn
      linarith
    have hW_lower : (n : ℝ) ≤ (W : ℝ) * (2 * (s : ℝ)) ^ k := by
      have h1 : ((n : ℝ) / 2) ^ k ≤ (W : ℝ) * (n : ℝ) ^ (k - 1) * (s : ℝ) ^ k :=
        (pow_le_pow_left₀ (by positivity) hhalf k).trans hW_real
      rw [div_pow, div_le_iff₀ (by positivity)] at h1
      have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hnk] at h1
      have hrew : (W : ℝ) * (n : ℝ) ^ (k - 1) * (s : ℝ) ^ k * 2 ^ k =
          ((W : ℝ) * (2 * (s : ℝ)) ^ k) * (n : ℝ) ^ (k - 1) := by
        rw [mul_pow]; ring
      rw [hrew] at h1
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hW_ge_quarter : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (W : ℝ) := by
      have h1 : (n : ℝ) ≤ (W : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
        hW_lower.trans (mul_le_mul_of_nonneg_left h2s_pow (Nat.cast_nonneg W))
      have hsplit : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      conv_lhs at h1 => rw [hsplit]
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hn_pos _)
    have hW_ge_rpow : (n : ℝ) ^ (δ / δ₂) ≤ (W : ℝ) := by
      have hexp : δ / δ₂ ≤ (1 : ℝ) / 4 := by
        rw [div_le_iff₀ hδ₂]; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) hexp).trans hW_ge_quarter
    calc (n : ℝ) ^ δ = (n : ℝ) ^ ((δ / δ₂) * δ₂) := by rw [div_mul_cancel₀ _ (ne_of_gt hδ₂)]
      _ = ((n : ℝ) ^ (δ / δ₂)) ^ δ₂ := Real.rpow_mul (le_of_lt hn_pos) _ _
      _ ≤ (W : ℝ) ^ δ₂ := Real.rpow_le_rpow (by positivity) hW_ge_rpow (le_of_lt hδ₂)

lemma cliqueNum_or_stabNum_ge_two {n : ℕ} (hn2 : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    2 ≤ cliqueNum G ∨ 2 ≤ stabNum G := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congr_arg Fin.val h; dsimp [a, b] at this; omega
  by_cases hadj : G.Adj a b
  · left
    have hcl : G.IsClique (({a, b} : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact G.symm.symm _ _ hadj
      · exact absurd rfl hxy
    have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
    rw [← hcard]; exact card_le_cliqueNum hcl
  · right
    have hcl : Gᶜ.IsClique (({a, b} : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨hab, hadj⟩
      · exact ⟨hab.symm, fun h => hadj (G.symm.symm _ _ h)⟩
      · exact absurd rfl hxy
    have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
    rw [← hcard]; exact card_le_cliqueNum hcl

lemma cliqueNum_mono_induce {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    cliqueNum (G.induce (U : Set V)) ≤ cliqueNum G := by
  rw [cliqueNum_le_iff]
  intro S hS
  have hcl : G.IsClique ((S.image Subtype.val : Finset V) : Set V) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hS ha hb (fun h => hxy (congr_arg Subtype.val h))
  rw [← Finset.card_image_of_injective S Subtype.val_injective]
  exact card_le_cliqueNum hcl

lemma stabNum_mono_induce {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    stabNum (G.induce (U : Set V)) ≤ stabNum G := by
  unfold stabNum
  rw [cliqueNum_le_iff]
  intro S hS
  have hcl : Gᶜ.IsClique ((S.image Subtype.val : Finset V) : Set V) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have h1 := hS ha hb (fun h => hxy (congr_arg Subtype.val h))
    exact ⟨hxy, h1.2⟩
  rw [← Finset.card_image_of_injective S Subtype.val_injective]
  exact card_le_cliqueNum hcl

def isoCompl {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {a b} => by
    simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv]
    have hne : e a ≠ e b ↔ a ≠ b := e.injective.ne_iff
    rw [hne, e.map_rel_iff]

theorem prove_claim_3 : claim_3 := by
  intro m₁ m₂ m H₁ H₂ H hEH₁ hEH₂ ⟨hm₁, hm₂, v, ⟨eH⟩⟩
  obtain ⟨δ₁, hδ₁, hH₁⟩ := hEH₁
  obtain ⟨δ₂, hδ₂, hH₂⟩ := hEH₂
  obtain ⟨δ, hδ_pos, hsmall, hlarge⟩ := aps_exponent_bound hm₁ hδ₁ hδ₂
  refine ⟨δ, hδ_pos, ?_⟩
  intro n G hGfree
  by_cases hn0 : n = 0
  · subst hn0; left; simp [Real.zero_rpow (ne_of_gt hδ_pos)]
  · by_cases hn1 : n = 1
    · subst hn1
      left
      have h1 : 1 ≤ cliqueNum G := by
        have hcl : G.IsClique (({(0 : Fin 1)} : Finset (Fin 1)) : Set (Fin 1)) := by
          intro x hx y hy hxy
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        simpa using card_le_cliqueNum hcl
      simp only [Nat.cast_one, Real.one_rpow]
      exact_mod_cast h1
    · have hn2 : 2 ≤ n := by omega
      by_cases hn_le : n ≤ (4 * m₁ + 4) ^ (4 * m₁)
      · have hle2 := hsmall n hn2 hn_le
        rcases cliqueNum_or_stabNum_ge_two hn2 G with hcl | hst
        · left; exact hle2.trans (by exact_mod_cast hcl)
        · right; exact hle2.trans (by exact_mod_cast hst)
      · have hn_gt : (4 * m₁ + 4) ^ (4 * m₁) < n := by omega
        obtain ⟨hks, hsn, hs_rpow, hW_rpow⟩ := hlarge n hn_gt
        let s : ℕ := max m₁ (Nat.ceil ((n : ℝ) ^ (δ / δ₁)))
        by_contra hnot
        push_neg at hnot
        obtain ⟨hcliq_lt, hstab_lt⟩ := hnot
        let Emb : Finset (Fin m₁ ↪ Fin n) := Finset.univ.filter (fun f =>
          ∀ a b : Fin m₁, G.Adj (f a) (f b) ↔ H₁.Adj a b)
        have hcover : ∀ U : Finset (Fin n), U.card = s → ∃ f ∈ Emb, Finset.univ.image f ⊆ U := by
          intro U hUc
          let eU : Fin s ≃ ↥(U : Set (Fin n)) :=
            (Fintype.equivFinOfCardEq (by simpa using hUc)).symm
          let GU : SimpleGraph (Fin s) := (G.induce (U : Set (Fin n))).comap eU
          have eIsoU : GU ≃g G.induce (U : Set (Fin n)) :=
            { toEquiv := eU, map_rel_iff' := Iff.rfl }
          have hnot_free : ¬ IsInducedFree GU H₁ := by
            intro hfreeU
            rcases hH₁ s GU hfreeU with hc | hs'
            · rw [cliqueNum_iso eIsoU] at hc
              have : (cliqueNum (G.induce (U : Set (Fin n))) : ℝ) ≤ (cliqueNum G : ℝ) := by
                exact_mod_cast cliqueNum_mono_induce G U
              linarith [hs_rpow]
            · have hstab_iso : stabNum GU = stabNum (G.induce (U : Set (Fin n))) :=
                cliqueNum_iso (isoCompl eIsoU)
              rw [hstab_iso] at hs'
              have : (stabNum (G.induce (U : Set (Fin n))) : ℝ) ≤ (stabNum G : ℝ) := by
                exact_mod_cast stabNum_mono_induce G U
              linarith [hs_rpow]
          rw [IsInducedFree, not_not] at hnot_free
          obtain ⟨f0, hf0⟩ := hnot_free
          let f : Fin m₁ ↪ Fin n := (f0.trans eU.toEmbedding).trans (Function.Embedding.subtype _)
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun a b => hf0 a b⟩, ?_⟩
          intro x hx
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          exact (eU (f0 a)).2
        obtain ⟨g, hg⟩ := aps_extension_counting hks hsn v Emb hcover
        let W : Finset (Fin n) := Finset.univ.filter (fun w : Fin n =>
          ∃ f ∈ Emb, (∀ u : {u : Fin m₁ // u ≠ v}, f u.1 = g u) ∧ f v = w)
        have hW_bound : (n : ℝ) ^ δ ≤ (W.card : ℝ) ^ δ₂ := hW_rpow W.card hg
        let eW : Fin W.card ≃ ↥(W : Set (Fin n)) :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        let GW : SimpleGraph (Fin W.card) := (G.induce (W : Set (Fin n))).comap eW
        have eIsoW : GW ≃g G.induce (W : Set (Fin n)) :=
          { toEquiv := eW, map_rel_iff' := Iff.rfl }
        -- GW must be H₂-free, otherwise g + copy of H₂ in W gives an induced copy of H in G!
        have hGW_free : IsInducedFree GW H₂ := by
          rintro ⟨f₂, hf₂⟩
          apply hGfree
          -- Build an induced embedding of graphSubst H₁ H₂ v into G, then compose with eH!
          have hmem_W : ∀ w : Fin m₂, (eW (f₂ w)).1 ∈ W := fun w => (eW (f₂ w)).2
          have hg_emb : ∀ w : Fin m₂, ∃ f ∈ Emb,
              (∀ u : {u : Fin m₁ // u ≠ v}, f u.1 = g u) ∧ f v = (eW (f₂ w)).1 := fun w =>
            (Finset.mem_filter.mp (hmem_W w)).2
          have hw0_ex : ∃ w₀ : Fin m₂, True := ⟨⟨0, by omega⟩, trivial⟩
          obtain ⟨w₀, _⟩ := hw0_ex
          obtain ⟨f0, hf0E, hf0g, _⟩ := hg_emb w₀
          have hf0adj := (Finset.mem_filter.mp hf0E).2
          let φFun : ({u : Fin m₁ // u ≠ v} ⊕ Fin m₂) → Fin n := fun x =>
            match x with
            | Sum.inl u => g u
            | Sum.inr w => (eW (f₂ w)).1
          have hφ_inj : Function.Injective φFun := by
            intro x y hxy
            cases x with
            | inl u₁ =>
              cases y with
              | inl u₂ =>
                have : f0 u₁.1 = f0 u₂.1 := by rw [hf0g u₁, hf0g u₂]; exact hxy
                exact congr_arg Sum.inl (Subtype.ext (f0.injective this))
              | inr w₂ =>
                obtain ⟨fw, _, hfwg, hfwv⟩ := hg_emb w₂
                have : fw u₁.1 = fw v := by rw [hfwg u₁, hfwv]; exact hxy
                exact absurd (fw.injective this) u₁.2
            | inr w₁ =>
              cases y with
              | inl u₂ =>
                obtain ⟨fw, _, hfwg, hfwv⟩ := hg_emb w₁
                have : fw v = fw u₂.1 := by rw [hfwv, hfwg u₂]; exact hxy
                exact absurd (fw.injective this).symm u₂.2
              | inr w₂ =>
                exact congr_arg Sum.inr (f₂.injective (eW.injective (Subtype.ext hxy)))
          refine ⟨eH.toEquiv.toEmbedding.trans ⟨φFun, hφ_inj⟩, fun a b => ?_⟩
          rw [← eH.map_rel_iff]
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coeFn_mk]
          cases eH a with
          | inl u₁ =>
            cases eH b with
            | inl u₂ =>
              dsimp only [φFun, graphSubst]
              rw [← hf0g u₁, ← hf0g u₂]; exact hf0adj u₁.1 u₂.1
            | inr w₂ =>
              obtain ⟨fw, hfwE, hfwg, hfwv⟩ := hg_emb w₂
              dsimp only [φFun, graphSubst]
              rw [← hfwg u₁, ← hfwv]; exact (Finset.mem_filter.mp hfwE).2 u₁.1 v
          | inr w₁ =>
            cases eH b with
            | inl u₂ =>
              obtain ⟨fw, hfwE, hfwg, hfwv⟩ := hg_emb w₁
              dsimp only [φFun, graphSubst]
              rw [← hfwv, ← hfwg u₂]; exact (Finset.mem_filter.mp hfwE).2 v u₂.1
            | inr w₂ =>
              dsimp only [φFun, graphSubst]
              exact hf₂ w₁ w₂
        rcases hH₂ W.card GW hGW_free with hc | hs'
        · rw [cliqueNum_iso eIsoW] at hc
          have : (cliqueNum (G.induce (W : Set (Fin n))) : ℝ) ≤ (cliqueNum G : ℝ) := by
            exact_mod_cast cliqueNum_mono_induce G W
          linarith
        · have hstab_iso : stabNum GW = stabNum (G.induce (W : Set (Fin n))) :=
            cliqueNum_iso (isoCompl eIsoW)
          rw [hstab_iso] at hs'
          have : (stabNum (G.induce (W : Set (Fin n))) : ℝ) ≤ (stabNum G : ℝ) := by
            exact_mod_cast stabNum_mono_induce G W
          linarith

-- Tournament helpers and proof of claim_7 (Theorem 4.1)

lemma card_le_transNum {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    {S : Finset V} (hS : IsTransitiveOn T S) : S.card ≤ transNum T := by
  unfold transNum
  have h := Finset.le_sup (f := fun U : Finset V => if IsTransitiveOn T U then U.card else 0)
    (Finset.mem_univ S)
  simpa [hS] using h

lemma transNum_ge_two {n : ℕ} (hn2 : 2 ≤ n) {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    2 ≤ transNum T := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congr_arg Fin.val h; dsimp [a, b] at this; omega
  have htr : IsTransitiveOn T {a, b} := by
    intro x hx y hy z hz hxy hyz
    have hxy_ne : x ≠ y := fun h => hT.1 x (h ▸ hxy)
    have hyz_ne : y ≠ z := fun h => hT.1 y (h ▸ hyz)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    all_goals first
      | exact absurd rfl hxy_ne
      | exact absurd rfl hyz_ne
      | (rcases hT.2 a b hab with ⟨_, hba⟩ | ⟨_, hab'⟩
         · exact absurd hyz hba
         · exact absurd hxy hab')
      | (rcases hT.2 a b hab with ⟨_, hba⟩ | ⟨_, hab'⟩
         · exact absurd hxy hba
         · exact absurd hyz hab')
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  rw [← hcard]; exact card_le_transNum htr

lemma transNum_mono_embed {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : V → V → Prop} {U : W → W → Prop} (f : W ↪ V) (hf : ∀ a b, T (f a) (f b) ↔ U a b) :
    transNum U ≤ transNum T := by
  unfold transNum
  apply Finset.sup_le
  intro S _
  split_ifs with hS
  · have hImg : IsTransitiveOn T (S.image f) := by
      intro x hx y hy z hz hxy hyz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      exact (hf a c).mpr (hS a ha b hb c hc ((hf a b).mp hxy) ((hf b c).mp hyz))
    rw [← Finset.card_image_of_injective S f.injective]
    exact card_le_transNum hImg
  · exact Nat.zero_le _

theorem prove_claim_7 : claim_7 := by
  intro m₁ m₂ m S₁ S₂ S _ _ _ hEH₁ hEH₂ ⟨hm₁, hm₂, v, eS, heS⟩
  obtain ⟨δ₁, hδ₁, hS₁⟩ := hEH₁
  obtain ⟨δ₂, hδ₂, hS₂⟩ := hEH₂
  obtain ⟨δ, hδ_pos, hsmall, hlarge⟩ := aps_exponent_bound hm₁ hδ₁ hδ₂
  refine ⟨δ, hδ_pos, ?_⟩
  intro n T hT hTfree
  by_cases hn0 : n = 0
  · subst hn0; simp [Real.zero_rpow (ne_of_gt hδ_pos)]
  · by_cases hn1 : n = 1
    · subst hn1
      have h1 : 1 ≤ transNum T := by
        have htr : IsTransitiveOn T {(0 : Fin 1)} := by
          intro a ha b hb _ _ hab _
          rw [Finset.mem_singleton] at ha hb
          subst ha; subst hb
          exact absurd hab (hT.1 0)
        simpa using card_le_transNum htr
      simp only [Nat.cast_one, Real.one_rpow]
      exact_mod_cast h1
    · have hn2 : 2 ≤ n := by omega
      by_cases hn_le : n ≤ (4 * m₁ + 4) ^ (4 * m₁)
      · exact (hsmall n hn2 hn_le).trans (by exact_mod_cast transNum_ge_two hn2 hT)
      · have hn_gt : (4 * m₁ + 4) ^ (4 * m₁) < n := by omega
        obtain ⟨hks, hsn, hs_rpow, hW_rpow⟩ := hlarge n hn_gt
        let s : ℕ := max m₁ (Nat.ceil ((n : ℝ) ^ (δ / δ₁)))
        by_contra hlt
        push_neg at hlt
        let Emb : Finset (Fin m₁ ↪ Fin n) := Finset.univ.filter (fun f =>
          ∀ a b : Fin m₁, T (f a) (f b) ↔ S₁ a b)
        have hcover : ∀ U : Finset (Fin n), U.card = s → ∃ f ∈ Emb, Finset.univ.image f ⊆ U := by
          intro U hUc
          let eU : Fin s ≃ ↥(U : Set (Fin n)) :=
            (Fintype.equivFinOfCardEq (by simpa using hUc)).symm
          let TU : Fin s → Fin s → Prop := fun a b => T (eU a).1 (eU b).1
          have hTU : IsTournament TU := by
            refine ⟨fun a => hT.1 (eU a).1, fun a b hab => ?_⟩
            exact hT.2 (eU a).1 (eU b).1 (fun h => hab (eU.injective (Subtype.ext h)))
          have hnot_free : ¬ IsTournFree TU S₁ := by
            intro hfreeU
            have hge := hS₁ s TU hTU hfreeU
            have hmono : transNum TU ≤ transNum T :=
              transNum_mono_embed (eU.toEmbedding.trans (Function.Embedding.subtype _)) (fun _ _ => Iff.rfl)
            have hmonoR : (transNum TU : ℝ) ≤ (transNum T : ℝ) := by exact_mod_cast hmono
            linarith [hs_rpow]
          rw [IsTournFree, not_not] at hnot_free
          obtain ⟨f0, hf0⟩ := hnot_free
          let f : Fin m₁ ↪ Fin n := (f0.trans eU.toEmbedding).trans (Function.Embedding.subtype _)
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun a b => hf0 a b⟩, ?_⟩
          intro x hx
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          exact (eU (f0 a)).2
        obtain ⟨g, hg⟩ := aps_extension_counting hks hsn v Emb hcover
        let W : Finset (Fin n) := Finset.univ.filter (fun w : Fin n =>
          ∃ f ∈ Emb, (∀ u : {u : Fin m₁ // u ≠ v}, f u.1 = g u) ∧ f v = w)
        have hW_bound : (n : ℝ) ^ δ ≤ (W.card : ℝ) ^ δ₂ := hW_rpow W.card hg
        let eW : Fin W.card ≃ ↥(W : Set (Fin n)) :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        let TW : Fin W.card → Fin W.card → Prop := fun a b => T (eW a).1 (eW b).1
        have hTW : IsTournament TW := by
          refine ⟨fun a => hT.1 (eW a).1, fun a b hab => ?_⟩
          exact hT.2 (eW a).1 (eW b).1 (fun h => hab (eW.injective (Subtype.ext h)))
        have hTW_free : IsTournFree TW S₂ := by
          rintro ⟨f₂, hf₂⟩
          apply hTfree
          have hg_emb : ∀ w : Fin m₂, ∃ f ∈ Emb,
              (∀ u : {u : Fin m₁ // u ≠ v}, f u.1 = g u) ∧ f v = (eW (f₂ w)).1 := fun w =>
            (Finset.mem_filter.mp (eW (f₂ w)).2).2
          obtain ⟨f0, hf0E, hf0g, _⟩ := hg_emb ⟨0, by omega⟩
          have hf0adj := (Finset.mem_filter.mp hf0E).2
          let φFun : ({u : Fin m₁ // u ≠ v} ⊕ Fin m₂) → Fin n := fun x =>
            match x with
            | Sum.inl u => g u
            | Sum.inr w => (eW (f₂ w)).1
          have hφ_inj : Function.Injective φFun := by
            intro x y hxy
            cases x with
            | inl u₁ =>
              cases y with
              | inl u₂ =>
                have : f0 u₁.1 = f0 u₂.1 := by rw [hf0g u₁, hf0g u₂]; exact hxy
                exact congr_arg Sum.inl (Subtype.ext (f0.injective this))
              | inr w₂ =>
                obtain ⟨fw, _, hfwg, hfwv⟩ := hg_emb w₂
                have : fw u₁.1 = fw v := by rw [hfwg u₁, hfwv]; exact hxy
                exact absurd (fw.injective this) u₁.2
            | inr w₁ =>
              cases y with
              | inl u₂ =>
                obtain ⟨fw, _, hfwg, hfwv⟩ := hg_emb w₁
                have : fw v = fw u₂.1 := by rw [hfwv, hfwg u₂]; exact hxy
                exact absurd (fw.injective this).symm u₂.2
              | inr w₂ =>
                exact congr_arg Sum.inr (f₂.injective (eW.injective (Subtype.ext hxy)))
          refine ⟨eS.toEmbedding.trans ⟨φFun, hφ_inj⟩, fun a b => ?_⟩
          rw [heS a b]
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coeFn_mk]
          cases eS a with
          | inl u₁ =>
            cases eS b with
            | inl u₂ =>
              dsimp only [φFun, tournSubst]
              rw [← hf0g u₁, ← hf0g u₂]; exact hf0adj u₁.1 u₂.1
            | inr w₂ =>
              obtain ⟨fw, hfwE, hfwg, hfwv⟩ := hg_emb w₂
              dsimp only [φFun, tournSubst]
              rw [← hfwg u₁, ← hfwv]; exact (Finset.mem_filter.mp hfwE).2 u₁.1 v
          | inr w₁ =>
            cases eS b with
            | inl u₂ =>
              obtain ⟨fw, hfwE, hfwg, hfwv⟩ := hg_emb w₁
              dsimp only [φFun, tournSubst]
              rw [← hfwv, ← hfwg u₂]; exact (Finset.mem_filter.mp hfwE).2 v u₂.1
            | inr w₂ =>
              dsimp only [φFun, tournSubst]
              exact hf₂ w₁ w₂
        have hge := hS₂ W.card TW hTW hTW_free
        have hmono : transNum TW ≤ transNum T :=
          transNum_mono_embed (eW.toEmbedding.trans (Function.Embedding.subtype _)) (fun _ _ => Iff.rfl)
        have hmonoR : (transNum TW : ℝ) ≤ (transNum T : ℝ) := by exact_mod_cast hmono
        linarith


-- ============================================================================
-- Part 6: Lovasz's Replication Lemma, Perfection of Substitution, and Proof of claim_4
-- ============================================================================

/-- Replicate a vertex v of G by adding a true twin none adjacent to v and all neighbors of v. -/
def replicateVertex {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u₁, some u₂ => G.Adj u₁ u₂
    | none, some u => u = v ∨ G.Adj v u
    | some u, none => u = v ∨ G.Adj u v
    | none, none => False
  symm := ⟨fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some u => rcases h with rfl | h; exact Or.inl rfl; exact Or.inr (G.symm.symm _ _ h)
    | some u₁ =>
      cases y with
      | none => rcases h with rfl | h; exact Or.inl rfl; exact Or.inr (G.symm.symm _ _ h)
      | some u₂ => exact G.symm.symm _ _ h⟩
  loopless := ⟨fun x => by
    cases x with
    | none => simp
    | some u => exact G.loopless.irrefl u⟩

/-- Core Lovasz Replication Lemma: if H is perfect, then chi(replicateVertex H v) <= omega(replicateVertex H v). -/
lemma chromNum_replicateVertex_le {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : IsPerfect H) (v : V) :
    chromNum (replicateVertex H v) ≤ cliqueNum (replicateVertex H v) := by
  let H' := replicateVertex H v
  let ω := cliqueNum H
  have hω_pos : 1 ≤ ω := by
    have hcl : H.IsClique (({v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    simpa [ω] using card_le_cliqueNum hcl
  have hω_le : ω ≤ cliqueNum H' := by
    obtain ⟨K, hK, hKcard⟩ := exists_clique_card_eq H
    have hK' : H'.IsClique ((K.image some : Finset (Option V)) : Set (Option V)) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hK ha hb (fun h => hxy (congr_arg some h))
    have hcard : (K.image some).card = ω := by
      rw [Finset.card_image_of_injective K (Option.some_injective V), hKcard]
    rw [← hcard]; exact card_le_cliqueNum hK'
  have hchiH : chromNum H = ω := by
    have h1 := hH Finset.univ
    rw [chromNum_iso (induce_univ_iso H), cliqueNum_iso (induce_univ_iso H)] at h1
    exact h1
  have hspecH : HasProperColoring H ω := hchiH ▸ chromNum_spec H
  obtain ⟨c, hc⟩ := hspecH
  by_cases hcase : ∃ K : Finset V, H.IsClique (K : Set V) ∧ K.card = ω ∧ v ∈ K
  · -- Case 1: v lies in a maximum clique K of H, so omega(H') >= omega + 1
    obtain ⟨K, hK, hKcard, hvK⟩ := hcase
    have hK' : H'.IsClique ((insert none (K.image some) : Finset (Option V)) : Set (Option V)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hx hy
      rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
      · exact absurd rfl hxy
      · dsimp only [H', replicateVertex]
        by_cases hbv : b = v
        · exact Or.inl hbv
        · exact Or.inr (hK hvK hb (Ne.symm hbv))
      · dsimp only [H', replicateVertex]
        by_cases hav : a = v
        · exact Or.inl hav
        · exact Or.inr (hK ha hvK hav)
      · exact hK ha hb (fun h => hxy (congr_arg some h))
    have hcard : (insert none (K.image some)).card = ω + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective K (Option.some_injective V), hKcard]
    have hω'_ge : ω + 1 ≤ cliqueNum H' := hcard ▸ card_le_cliqueNum hK'
    have hcol : HasProperColoring H' (ω + 1) := by
      refine ⟨fun x => match x with | some u => Fin.castSucc (c u) | none => Fin.last ω, ?_⟩
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim hxy
        | some u => exact (Fin.castSucc_lt_last (c u)).ne.symm
      | some u =>
        cases y with
        | none => exact (Fin.castSucc_lt_last (c u)).ne
        | some w => exact fun h => hc u w hxy (Fin.castSucc_injective ω h)
    exact (chromNum_le_of_coloring hcol).trans hω'_ge
  · -- Case 2: v lies in NO maximum clique of H; color H \ (C \ {v}) with omega - 1 colors!
    push_neg at hcase
    let C : Finset V := Finset.univ.filter (fun u => c u = c v)
    let S : Finset V := Finset.univ \ (C.erase v)
    have hωS : cliqueNum (H.induce (S : Set V)) ≤ ω - 1 := by
      rw [cliqueNum_le_iff]
      intro K hK
      let K0 : Finset V := K.image Subtype.val
      have hK0_cl : H.IsClique (K0 : Set V) := by
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact hK ha hb (fun h => hxy (congr_arg Subtype.val h))
      have hK0_card : K0.card = K.card := Finset.card_image_of_injective K Subtype.val_injective
      have hle : K0.card ≤ ω := card_le_cliqueNum hK0_cl
      have hne : K0.card ≠ ω := by
        intro heq
        have hinj : Set.InjOn c (K0 : Set V) := by
          intro a ha b hb hcab
          by_contra hab
          exact hc a b (hK0_cl ha hb hab) hcab
        have himg_eq : K0.image c = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, heq, Fintype.card_fin])
        have hcv_mem : c v ∈ K0.image c := by rw [himg_eq]; exact Finset.mem_univ _
        obtain ⟨u, huK0, hcu⟩ := Finset.mem_image.mp hcv_mem
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huK0
        have haS : a.1 ∈ S := a.2
        have haC : a.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
        have hav : a.1 = v := by
          by_contra hne_av
          exact (Finset.mem_sdiff.mp haS).2 (Finset.mem_erase.mpr ⟨hne_av, haC⟩)
        exact hcase K0 hK0_cl heq (hav ▸ huK0)
      omega
    have hchiS : chromNum (H.induce (S : Set V)) ≤ ω - 1 := by
      rw [hH S]; exact hωS
    obtain ⟨c1, hc1⟩ := chromNum_spec (H.induce (S : Set V))
    have hcol : HasProperColoring H' ω := by
      let col : Option V → Fin ω := fun x =>
        match x with
        | none => ⟨ω - 1, by omega⟩
        | some u =>
          if hu : u ∈ S then ⟨(c1 ⟨u, hu⟩).1, by have := (c1 ⟨u, hu⟩).2; omega⟩
          else ⟨ω - 1, by omega⟩
      refine ⟨col, fun x y hxy => ?_⟩
      cases x with
      | none =>
        cases y with
        | none => exact False.elim hxy
        | some u =>
          dsimp only [col]
          split_ifs with hu
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv
            have := (c1 ⟨u, hu⟩).2; omega
          · exfalso
            have huC : u ∈ C.erase v := by
              by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
            have hune : u ≠ v := (Finset.mem_erase.mp huC).1
            have hcu : c u = c v := (Finset.mem_filter.mp (Finset.mem_erase.mp huC).2).2
            rcases hxy with rfl | hadj
            · exact hune rfl
            · exact hc v u hadj hcu.symm
      | some u =>
        cases y with
        | none =>
          dsimp only [col]
          split_ifs with hu
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv
            have := (c1 ⟨u, hu⟩).2; omega
          · exfalso
            have huC : u ∈ C.erase v := by
              by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
            have hune : u ≠ v := (Finset.mem_erase.mp huC).1
            have hcu : c u = c v := (Finset.mem_filter.mp (Finset.mem_erase.mp huC).2).2
            rcases hxy with rfl | hadj
            · exact hune rfl
            · exact hc u v hadj hcu
        | some w =>
          dsimp only [col]
          by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;> simp only [hu, hw, ↓reduceDIte]
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv
            exact hc1 ⟨u, hu⟩ ⟨w, hw⟩ hxy (Fin.ext hv)
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv
            have := (c1 ⟨u, hu⟩).2; omega
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv
            have := (c1 ⟨w, hw⟩).2; omega
          · exfalso
            have huC : u ∈ C.erase v := by
              by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
            have hwC : w ∈ C.erase v := by
              by_contra hnot; exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
            have hcu : c u = c v := (Finset.mem_filter.mp (Finset.mem_erase.mp huC).2).2
            have hcw : c w = c v := (Finset.mem_filter.mp (Finset.mem_erase.mp hwC).2).2
            exact hc u w hxy (hcu.trans hcw.symm)
    exact (chromNum_le_of_coloring hcol).trans hω_le

/-- Lovasz's Replication Lemma: replicating a vertex of a perfect graph yields a perfect graph. -/
lemma isPerfect_replicateVertex {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfect G) (v : V) :
    IsPerfect (replicateVertex G v) := by
  intro S
  apply le_antisymm _ (cliqueNum_le_chromNum _)
  by_cases hnone : (none : Option V) ∈ S
  · by_cases hv : (some v : Option V) ∈ S
    · -- S contains both none and some v: isomorphic to replicateVertex (G.induce S') ⟨v, _⟩
      let S' : Finset V := Finset.univ.filter (fun u => (some u : Option V) ∈ S)
      have hvS' : v ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      let eRep : ((replicateVertex G v).induce (S : Set (Option V))) ≃g
          replicateVertex (G.induce (S' : Set V)) ⟨v, hvS'⟩ :=
        { toFun := fun ⟨x, hx⟩ =>
            match x, hx with
            | none, _ => none
            | some u, hx => some ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩)⟩
          invFun := fun y =>
            match y with
            | none => ⟨none, hnone⟩
            | some u => ⟨some u.1, (Finset.mem_filter.mp (Finset.mem_coe.mp u.2)).2⟩
          left_inv := fun ⟨x, hx⟩ => by cases x <;> rfl
          right_inv := fun y => by cases y <;> rfl
          map_rel_iff' := fun {x y} => by
            rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
            cases x <;> cases y <;> simp [replicateVertex, Subtype.ext_iff] }
      rw [chromNum_iso eRep, cliqueNum_iso eRep]
      exact chromNum_replicateVertex_le (isPerfect_induce hG S') ⟨v, hvS'⟩
    · -- S contains none but NOT some v: embed S into G by mapping none -> v!
      let S' : Finset V := insert v (Finset.univ.filter (fun u => (some u : Option V) ∈ S))
      let eSub : ((replicateVertex G v).induce (S : Set (Option V))) ≃g (G.induce (S' : Set V)) :=
        { toFun := fun ⟨x, hx⟩ =>
            match x, hx with
            | none, _ => ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _)⟩
            | some u, hx => ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩))⟩
          invFun := fun y =>
            if hy : y.1 = v then ⟨none, hnone⟩
            else ⟨some y.1, by
              have hmem := Finset.mem_insert.mp (Finset.mem_coe.mp y.2)
              exact (Finset.mem_filter.mp (hmem.resolve_left hy)).2⟩
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | none => simp
            | some u =>
              have huv : u ≠ v := fun h => hv (h ▸ hx)
              ext; simp [huv]
          right_inv := fun ⟨y, hy2⟩ => by
            by_cases hy : y = v
            · dsimp only; rw [dif_pos hy]; ext; exact hy.symm
            · dsimp only; rw [dif_neg hy]
          map_rel_iff' := fun {x y} => by
            rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
            cases x with
            | none =>
              cases y with
              | none => simp [replicateVertex, G.loopless.irrefl]
              | some u =>
                have huv : u ≠ v := fun h => hv (h ▸ hy)
                simp [replicateVertex, huv]
            | some u =>
              cases y with
              | none =>
                have huv : u ≠ v := fun h => hv (h ▸ hx)
                simp [replicateVertex, huv]
              | some w => simp [replicateVertex] }
      rw [chromNum_iso eSub, cliqueNum_iso eSub, hG S']
  · -- S does not contain none: directly isomorphic to G.induce S'
    let S' : Finset V := Finset.univ.filter (fun u => (some u : Option V) ∈ S)
    let eSub : ((replicateVertex G v).induce (S : Set (Option V))) ≃g (G.induce (S' : Set V)) :=
      { toFun := fun ⟨x, hx⟩ =>
          match x, hx with
          | none, hx => absurd hx hnone
          | some u, hx => ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩)⟩
        invFun := fun y => ⟨some y.1, (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2⟩
        left_inv := fun ⟨x, hx⟩ => by
          cases x with
          | none => exact absurd hx hnone
          | some u => rfl
        right_inv := fun y => rfl
        map_rel_iff' := fun {x y} => by
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
          cases x with
          | none => exact absurd hx hnone
          | some u =>
            cases y with
            | none => exact absurd hy hnone
            | some w => rfl }
    rw [chromNum_iso eSub, cliqueNum_iso eSub, hG S']

/-- Substituting a clique K_k (k >= 1) for vertex v in a perfect graph yields a perfect graph. -/
lemma isPerfect_graphSubst_top {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfect G) (v : V) :
    ∀ k : ℕ, 1 ≤ k → IsPerfect (graphSubst G (⊤ : SimpleGraph (Fin k)) v) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      -- graphSubst G (⊤ : SimpleGraph (Fin 1)) v ≃g G
      let e1 : graphSubst G (⊤ : SimpleGraph (Fin 1)) v ≃g G :=
        { toFun := fun x => match x with | Sum.inl u => u.1 | Sum.inr _ => v
          invFun := fun u => if h : u = v then Sum.inr 0 else Sum.inl ⟨u, h⟩
          left_inv := fun x => by
            cases x with
            | inl u => simp [u.2]
            | inr j => have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
          right_inv := fun u => by by_cases h : u = v <;> simp [h]
          map_rel_iff' := fun {x y} => by
            cases x with
            | inl u₁ =>
              cases y with
              | inl u₂ => rfl
              | inr j => rfl
            | inr j₁ =>
              cases y with
              | inl u₂ => rfl
              | inr j₂ =>
                have h1 : j₁ = 0 := Subsingleton.elim j₁ 0
                have h2 : j₂ = 0 := Subsingleton.elim j₂ 0
                subst h1; subst h2; simp [graphSubst, G.loopless.irrefl] }
      exact isPerfect_iso e1.symm hG
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hprev := ih hk1
      have hrep := isPerfect_replicateVertex hprev (Sum.inr ⟨0, hk1⟩)
      -- Show replicateVertex (graphSubst G ⊤_k v) (inr 0) ≃g graphSubst G ⊤_{k+1} v
      let eStep : replicateVertex (graphSubst G (⊤ : SimpleGraph (Fin k)) v) (Sum.inr ⟨0, hk1⟩) ≃g
          graphSubst G (⊤ : SimpleGraph (Fin (k + 1))) v :=
        { toFun := fun x => match x with
            | none => Sum.inr (Fin.last k)
            | some (Sum.inl u) => Sum.inl u
            | some (Sum.inr j) => Sum.inr j.castSucc
          invFun := fun y => match y with
            | Sum.inl u => some (Sum.inl u)
            | Sum.inr j => if hj : j.1 < k then some (Sum.inr ⟨j.1, hj⟩) else none
          left_inv := fun x => by
            cases x with
            | none => simp [Fin.last]
            | some z =>
              cases z with
              | inl u => rfl
              | inr j => simp [Fin.castSucc, j.2]
          right_inv := fun y => by
            cases y with
            | inl u => rfl
            | inr j =>
              by_cases hj : j.1 < k
              · simp [hj, Fin.castSucc]
              · have hjeq : j = Fin.last k := Fin.ext (by have := j.2; dsimp [Fin.last]; omega)
                simp [hj, hjeq]
          map_rel_iff' := fun {x y} => by
            cases x with
            | none =>
              cases y with
              | none => simp [replicateVertex, graphSubst]
              | some z =>
                cases z with
                | inl u => simp [replicateVertex, graphSubst]
                | inr j =>
                  have hne : j.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
                  simp only [replicateVertex, graphSubst, SimpleGraph.top_adj, Sum.inr.injEq]
                  exact iff_of_true hne.symm (by by_cases hj0 : j = ⟨0, hk1⟩; exact Or.inl hj0; exact Or.inr (Ne.symm hj0))
            | some z₁ =>
              cases z₁ with
              | inl u₁ =>
                cases y with
                | none => simp [replicateVertex, graphSubst]
                | some z₂ =>
                  cases z₂ with
                  | inl u₂ => simp [replicateVertex, graphSubst]
                  | inr j₂ => simp [replicateVertex, graphSubst]
              | inr j₁ =>
                cases y with
                | none =>
                  have hne : j₁.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j₁).ne
                  simp only [replicateVertex, graphSubst, SimpleGraph.top_adj, Sum.inr.injEq]
                  exact iff_of_true hne (by by_cases hj0 : j₁ = ⟨0, hk1⟩; exact Or.inl hj0; exact Or.inr hj0)
                | some z₂ =>
                  cases z₂ with
                  | inl u₂ => simp [replicateVertex, graphSubst]
                  | inr j₂ =>
                    simp [replicateVertex, graphSubst] }
      exact isPerfect_iso eStep hrep

/-- Core substitution coloring step: if P1 and P2 are perfect, then chi(graphSubst P1 P2 v) <= omega(graphSubst P1 P2 v). -/
lemma chromNum_graphSubst_le {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {P₁ : SimpleGraph V₁} {P₂ : SimpleGraph V₂} (hP₁ : IsPerfect P₁) (hP₂ : IsPerfect P₂) (v : V₁) :
    chromNum (graphSubst P₁ P₂ v) ≤ cliqueNum (graphSubst P₁ P₂ v) := by
  let k := cliqueNum P₂
  by_cases hk0 : k = 0
  · -- V₂ must be empty! So graphSubst P₁ P₂ v embeds isomorphically into P₁ \ {v}
    have hV2_empty : IsEmpty V₂ := by
      refine ⟨fun w => ?_⟩
      have h1 : 1 ≤ k := by
        have hcl : P₂.IsClique (({w} : Finset V₂) : Set V₂) := by
          intro a ha b hb hab
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          exact absurd (ha.trans hb.symm) hab
        simpa [k] using card_le_cliqueNum hcl
      omega
    let S₁ : Finset V₁ := Finset.univ.erase v
    let eEmpty : graphSubst P₁ P₂ v ≃g P₁.induce (S₁ : Set V₁) :=
      { toFun := fun x => match x with
          | Sum.inl u => ⟨u.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)⟩
          | Sum.inr w => hV2_empty.elim w
        invFun := fun u => Sum.inl ⟨u.1, (Finset.mem_erase.mp (Finset.mem_coe.mp u.2)).1⟩
        left_inv := fun x => by cases x with | inl u => rfl | inr w => exact hV2_empty.elim w
        right_inv := fun _ => rfl
        map_rel_iff' := fun {x y} => by
          cases x with
          | inl u₁ => cases y with | inl u₂ => rfl | inr w => exact hV2_empty.elim w
          | inr w => exact hV2_empty.elim w }
    rw [chromNum_iso eEmpty, cliqueNum_iso eEmpty, hP₁ S₁]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let Gtop := graphSubst P₁ (⊤ : SimpleGraph (Fin k)) v
    have hGtop_perf : IsPerfect Gtop := isPerfect_graphSubst_top hP₁ v k hk1
    have hω_le : cliqueNum Gtop ≤ cliqueNum (graphSubst P₁ P₂ v) := by
      obtain ⟨Q, hQcl, hQcard⟩ := exists_clique_card_eq P₂
      rw [cliqueNum_le_iff]
      intro K hK
      let K₁ : Finset {u : V₁ // u ≠ v} := Finset.univ.filter (fun u => Sum.inl u ∈ K)
      let K₂ : Finset (Fin k) := Finset.univ.filter (fun j => Sum.inr j ∈ K)
      have hK_card : K.card = K₁.card + K₂.card := by
        have hdisj : Disjoint (K₁.image Sum.inl) (K₂.image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
          nomatch h
        have hunion : K = (K₁.image Sum.inl) ∪ (K₂.image Sum.inr) := by
          ext x
          cases x with
          | inl u => simp [K₁]
          | inr j => simp [K₂]
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      by_cases hK₂_ne : K₂.Nonempty
      · -- Every u ∈ K₁ is adjacent to v in P₁, so K₁.image inl ∪ Q.image inr is a clique in graphSubst P₁ P₂ v!
        obtain ⟨j0, hj0⟩ := hK₂_ne
        have hj0K : Sum.inr j0 ∈ K := (Finset.mem_filter.mp hj0).2
        let K' : Finset ({u : V₁ // u ≠ v} ⊕ V₂) := K₁.image Sum.inl ∪ Q.image Sum.inr
        have hK'_cl : (graphSubst P₁ P₂ v).IsClique (K' : Set _) := by
          intro x hx y hy hxy
          simp only [K', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hx hy
          rcases hx with ⟨u₁, hu₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ <;>
          rcases hy with ⟨u₂, hu₂, rfl⟩ | ⟨w₂, hw₂, rfl⟩
          · have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            exact hK h1 h2 (fun h => hxy (congr_arg Sum.inl (Sum.inl.inj h)))
          · have h1 := (Finset.mem_filter.mp hu₁).2
            exact hK h1 hj0K (fun h => nomatch h)
          · have h2 := (Finset.mem_filter.mp hu₂).2
            exact hK hj0K h2 (fun h => nomatch h)
          · exact hQcl hw₁ hw₂ (fun h => hxy (congr_arg Sum.inr h))
        have hdisj' : Disjoint (K₁.image Sum.inl) (Q.image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
          nomatch h
        have hK'_card : K'.card = K₁.card + k := by
          rw [Finset.card_union_of_disjoint hdisj',
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective, hQcard]
        have hK2_le : K₂.card ≤ k := by
          calc K₂.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = k := by simp
        calc K.card = K₁.card + K₂.card := hK_card
          _ ≤ K₁.card + k := Nat.add_le_add_left hK2_le _
          _ = K'.card := hK'_card.symm
          _ ≤ cliqueNum (graphSubst P₁ P₂ v) := card_le_cliqueNum hK'_cl
      · rw [Finset.not_nonempty_iff_eq_empty] at hK₂_ne
        let K' : Finset ({u : V₁ // u ≠ v} ⊕ V₂) := K₁.image Sum.inl
        have hK'_cl : (graphSubst P₁ P₂ v).IsClique (K' : Set _) := by
          intro x hx y hy hxy
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact hK (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
            (fun h => hxy (congr_arg Sum.inl (Sum.inl.inj h)))
        have hK'_card : K'.card = K₁.card := Finset.card_image_of_injective _ Sum.inl_injective
        calc K.card = K₁.card + K₂.card := hK_card
          _ = K'.card := by rw [hK₂_ne, Finset.card_empty, add_zero, hK'_card]
          _ ≤ cliqueNum (graphSubst P₁ P₂ v) := card_le_cliqueNum hK'_cl
    have hchi_top : chromNum Gtop = cliqueNum Gtop := by
      have h1 := hGtop_perf Finset.univ
      rw [chromNum_iso (induce_univ_iso Gtop), cliqueNum_iso (induce_univ_iso Gtop)] at h1
      exact h1
    have hchi_P2 : chromNum P₂ = k := by
      have h1 := hP₂ Finset.univ
      rw [chromNum_iso (induce_univ_iso P₂), cliqueNum_iso (induce_univ_iso P₂)] at h1
      exact h1
    obtain ⟨c1, hc1⟩ := chromNum_spec Gtop
    have hspecP2 : HasProperColoring P₂ k := hchi_P2 ▸ chromNum_spec P₂
    obtain ⟨c2, hc2⟩ := hspecP2
    have hcol : HasProperColoring (graphSubst P₁ P₂ v) (chromNum Gtop) := by
      refine ⟨fun x => match x with | Sum.inl u => c1 (Sum.inl u) | Sum.inr w => c1 (Sum.inr (c2 w)), ?_⟩
      intro x y hxy
      cases x with
      | inl u₁ =>
        cases y with
        | inl u₂ => exact hc1 (Sum.inl u₁) (Sum.inl u₂) hxy
        | inr w₂ => exact hc1 (Sum.inl u₁) (Sum.inr (c2 w₂)) hxy
      | inr w₁ =>
        cases y with
        | inl u₂ => exact hc1 (Sum.inr (c2 w₁)) (Sum.inl u₂) hxy
        | inr w₂ => exact hc1 (Sum.inr (c2 w₁)) (Sum.inr (c2 w₂)) (hc2 w₁ w₂ hxy)
    calc chromNum (graphSubst P₁ P₂ v) ≤ chromNum Gtop := chromNum_le_of_coloring hcol
      _ = cliqueNum Gtop := hchi_top
      _ ≤ cliqueNum (graphSubst P₁ P₂ v) := hω_le

/-- Substitution of two perfect graphs is perfect. -/
lemma isPerfect_graphSubst {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {P₁ : SimpleGraph V₁} {P₂ : SimpleGraph V₂} (hP₁ : IsPerfect P₁) (hP₂ : IsPerfect P₂) (v : V₁) :
    IsPerfect (graphSubst P₁ P₂ v) := by
  intro S
  apply le_antisymm _ (cliqueNum_le_chromNum _)
  let S₁ : Finset V₁ := insert v (Finset.univ.filter (fun u => ∃ h : u ≠ v, Sum.inl ⟨u, h⟩ ∈ S))
  let S₂ : Finset V₂ := Finset.univ.filter (fun w => Sum.inr w ∈ S)
  have hvS₁ : v ∈ S₁ := Finset.mem_insert_self v _
  let eSub : ((graphSubst P₁ P₂ v).induce (S : Set _)) ≃g
      graphSubst (P₁.induce (S₁ : Set V₁)) (P₂.induce (S₂ : Set V₂)) ⟨v, hvS₁⟩ :=
    { toFun := fun ⟨x, hx⟩ =>
        match x, hx with
        | Sum.inl u, hx => Sum.inl ⟨⟨u.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hx⟩))⟩,
            fun h => u.2 (congr_arg Subtype.val h)⟩
        | Sum.inr w, hx => Sum.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩
      invFun := fun y =>
        match y with
        | Sum.inl u =>
          have hne : u.1.1 ≠ v := fun h => u.2 (Subtype.ext h)
          have hmem := (Finset.mem_insert.mp (Finset.mem_coe.mp u.1.2)).resolve_left hne
          ⟨Sum.inl ⟨u.1.1, hne⟩, by
            obtain ⟨_, h⟩ := (Finset.mem_filter.mp hmem).2; exact h⟩
        | Sum.inr w => ⟨Sum.inr w.1, (Finset.mem_filter.mp (Finset.mem_coe.mp w.2)).2⟩
      left_inv := fun ⟨x, hx⟩ => by cases x <;> rfl
      right_inv := fun y => by cases y <;> rfl
      map_rel_iff' := fun {x y} => by
        rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
        cases x <;> cases y <;> rfl }
  rw [chromNum_iso eSub, cliqueNum_iso eSub]
  exact chromNum_graphSubst_le (isPerfect_induce hP₁ S₁) (isPerfect_induce hP₂ S₂) ⟨v, hvS₁⟩

lemma isPerfect_singleton {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    IsPerfect (G.induce (({v} : Finset V) : Set V)) := by
  intro S
  apply le_antisymm _ (cliqueNum_le_chromNum _)
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    have hcl : ((G.induce (({v} : Finset V) : Set V)).induce (S : Set _)).IsClique
        (({(⟨x, Finset.mem_coe.mpr hx⟩ : ↥(S : Set _))} : Finset ↥(S : Set _)) : Set _) := by
      intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
    have hω1 : 1 ≤ cliqueNum ((G.induce (({v} : Finset V) : Set V)).induce (S : Set _)) := by
      simpa using card_le_cliqueNum hcl
    have hcol : HasProperColoring ((G.induce (({v} : Finset V) : Set V)).induce (S : Set _)) 1 := by
      refine ⟨fun _ => 0, fun a b hab => ?_⟩
      have ha : a.1.1 = v := Finset.mem_singleton.mp (Finset.mem_coe.mp a.1.2)
      have hb : b.1.1 = v := Finset.mem_singleton.mp (Finset.mem_coe.mp b.1.2)
      exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
    exact (chromNum_le_of_coloring hcol).trans hω1
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hcol : HasProperColoring ((G.induce (({v} : Finset V) : Set V)).induce
        ((∅ : Finset ↥(({v} : Finset V) : Set V)) : Set _)) 0 :=
      ⟨fun a => absurd (Finset.mem_coe.mp a.2) (Finset.notMem_empty _),
       fun a => absurd (Finset.mem_coe.mp a.2) (Finset.notMem_empty _)⟩
    exact (chromNum_le_of_coloring hcol).trans (Nat.zero_le _)

lemma isNarrow_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {α : ℝ}
    (hG : IsNarrow G α) : IsNarrow H α := by
  intro f hf
  let f' : V → ℝ := fun u => f (e u)
  have hf' : IsGoodFunc G f' := by
    refine ⟨fun u => hf.1 (e u), fun S hS => ?_⟩
    let T : Finset W := S.image e
    let eST : G.induce (S : Set V) ≃g H.induce (T : Set W) :=
      { toFun := fun x => ⟨e x.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_coe.mp x.2))⟩
        invFun := fun y => ⟨e.symm y.1, by
          obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
          rw [← hae, RelIso.symm_apply_apply]; exact ha⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp
        map_rel_iff' := fun {x y} => e.map_rel_iff }
    have hTperf : IsPerfect (H.induce (T : Set W)) := isPerfect_iso eST hS
    have hsum : ∑ u ∈ S, f' u = ∑ w ∈ T, f w := by
      dsimp only [T, f']
      rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
    rw [hsum]; exact hf.2 T hTperf
  have hsum_eq : ∑ w : W, (f w) ^ α = ∑ u : V, (f' u) ^ α := by
    symm
    exact Fintype.sum_equiv e.toEquiv (fun u => (f' u) ^ α) (fun w => (f w) ^ α) (fun _ => rfl)
  rw [hsum_eq]
  exact hG f' hf'

theorem prove_claim_4 : claim_4 := by
  intro m₁ m₂ m H₁ H₂ H α hα hN₁ hN₂ ⟨_, _, v, ⟨eH⟩⟩
  apply isNarrow_iso eH.symm
  intro f hf
  have hα_pos : 0 < α := by linarith
  -- Consider all perfect induced subgraphs of H₂ and maximize ∑_{w ∈ P₂} f (inr w)
  let Perf₂ : Finset (Finset (Fin m₂)) :=
    Finset.univ.filter (fun S => IsPerfect (H₂.induce (S : Set (Fin m₂))))
  have hPerf₂_ne : Perf₂.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, ?_⟩⟩
    intro S
    apply le_antisymm _ (cliqueNum_le_chromNum _)
    have hcol : HasProperColoring ((H₂.induce ((∅ : Finset (Fin m₂)) : Set _)).induce (S : Set _)) 0 :=
      ⟨fun a => absurd (Finset.mem_coe.mp a.1.2) (Finset.notMem_empty _),
       fun a => absurd (Finset.mem_coe.mp a.1.2) (Finset.notMem_empty _)⟩
    exact (chromNum_le_of_coloring hcol).trans (Nat.zero_le _)
  obtain ⟨P₂, hP₂_mem, hP₂_max⟩ := Finset.exists_max_image Perf₂ (fun S => ∑ w ∈ S, f (Sum.inr w)) hPerf₂_ne
  let M : ℝ := ∑ w ∈ P₂, f (Sum.inr w)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun w _ => (hf.1 (Sum.inr w)).1)
  have hP₂_perf : IsPerfect (H₂.induce (P₂ : Set (Fin m₂))) := (Finset.mem_filter.mp hP₂_mem).2
  have hM_le1 : M ≤ 1 := by
    let Simg : Finset ({u : Fin m₁ // u ≠ v} ⊕ Fin m₂) := P₂.image Sum.inr
    let eP2 : H₂.induce (P₂ : Set (Fin m₂)) ≃g (graphSubst H₁ H₂ v).induce (Simg : Set _) :=
      { toFun := fun x => ⟨Sum.inr x.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Sum.inr (Finset.mem_coe.mp x.2))⟩
        invFun := fun ⟨y, hy⟩ =>
          match y, hy with
          | Sum.inl u, hy => by
            exfalso
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            nomatch h
          | Sum.inr w, hy => ⟨w, by
            obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            cases haeq; exact ha⟩
        left_inv := fun x => by ext; simp
        right_inv := fun ⟨y, hy⟩ => by
          cases y with
          | inl u =>
            exfalso
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            nomatch h
          | inr w => rfl
        map_rel_iff' := Iff.rfl }
    have hsum : M = ∑ x ∈ Simg, f x := by
      dsimp only [M, Simg]; rw [Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)]
    rw [hsum]
    exact hf.2 Simg (isPerfect_iso eP2 hP₂_perf)
  -- Step 1: ∑_{w : Fin m₂} (f (inr w))^α ≤ M^α
  have hsum2_le : ∑ w : Fin m₂, (f (Sum.inr w)) ^ α ≤ M ^ α := by
    by_cases hM0 : M = 0
    · rw [hM0, Real.zero_rpow (ne_of_gt hα_pos)]
      have hzero : ∀ w : Fin m₂, f (Sum.inr w) = 0 := by
        intro w
        have hsing : ({w} : Finset (Fin m₂)) ∈ Perf₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPerfect_singleton H₂ w⟩
        have hle := hP₂_max {w} hsing
        simp only [Finset.sum_singleton] at hle
        linarith [(hf.1 (Sum.inr w)).1, hM0]
      have hterms : ∀ w : Fin m₂, (f (Sum.inr w)) ^ α = 0 := fun w => by
        rw [hzero w, Real.zero_rpow (ne_of_gt hα_pos)]
      simp [hterms]
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      let f₂ : Fin m₂ → ℝ := fun w => f (Sum.inr w) / M
      have hf₂ : IsGoodFunc H₂ f₂ := by
        refine ⟨fun w => ?_, fun S hS => ?_⟩
        · have hsing : ({w} : Finset (Fin m₂)) ∈ Perf₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPerfect_singleton H₂ w⟩
          have hle : f (Sum.inr w) ≤ M := by simpa using hP₂_max {w} hsing
          exact ⟨div_nonneg (hf.1 (Sum.inr w)).1 (le_of_lt hM_pos), (div_le_one hM_pos).mpr hle⟩
        · have hSmem : S ∈ Perf₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
          have hle : ∑ w ∈ S, f (Sum.inr w) ≤ M := hP₂_max S hSmem
          dsimp only [f₂]
          rw [← Finset.sum_div, div_le_one hM_pos]
          exact hle
      have h2 := hN₂ f₂ hf₂
      have hdiv : ∑ w : Fin m₂, (f (Sum.inr w) / M) ^ α = (∑ w : Fin m₂, (f (Sum.inr w)) ^ α) / M ^ α := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro w _
        exact Real.div_rpow (hf.1 (Sum.inr w)).1 (le_of_lt hM_pos) α
      rw [hdiv, div_le_one (Real.rpow_pos_of_pos hM_pos α)] at h2
      exact h2
  -- Step 2: Define f₁ on H₁ by f₁ v = M, f₁ u = f (inl u) for u ≠ v; show f₁ is good for H₁!
  let f₁ : Fin m₁ → ℝ := fun u => if hu : u = v then M else f (Sum.inl ⟨u, hu⟩)
  have hf₁ : IsGoodFunc H₁ f₁ := by
    refine ⟨fun u => ?_, fun S₁ hS₁ => ?_⟩
    · dsimp only [f₁]
      split_ifs with hu
      · exact ⟨hM_nn, hM_le1⟩
      · exact hf.1 _
    · by_cases hvS₁ : v ∈ S₁
      · -- Substitute P₂ for v in H₁.induce S₁!
        let S1' : Finset {u : Fin m₁ // u ≠ v} := Finset.univ.filter (fun u => u.1 ∈ S₁)
        let Scomb : Finset ({u : Fin m₁ // u ≠ v} ⊕ Fin m₂) := S1'.image Sum.inl ∪ P₂.image Sum.inr
        let eComb : graphSubst (H₁.induce (S₁ : Set (Fin m₁))) (H₂.induce (P₂ : Set (Fin m₂))) ⟨v, hvS₁⟩ ≃g
            (graphSubst H₁ H₂ v).induce (Scomb : Set _) :=
          { toFun := fun x =>
              match x with
              | Sum.inl u => ⟨Sum.inl ⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩,
                  Finset.mem_coe.mpr (Finset.mem_union_left _
                    (Finset.mem_image_of_mem Sum.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1.2⟩)))⟩
              | Sum.inr w => ⟨Sum.inr w.1,
                  Finset.mem_coe.mpr (Finset.mem_union_right _
                    (Finset.mem_image_of_mem Sum.inr (Finset.mem_coe.mp w.2)))⟩
            invFun := fun ⟨y, hy⟩ =>
              match y, hy with
              | Sum.inl u, hy =>
                have huS₁ : u.1 ∈ S₁ := by
                  rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h1 | h2
                  · obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp h1
                    cases haeq; exact (Finset.mem_filter.mp ha).2
                  · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; nomatch h
                Sum.inl ⟨⟨u.1, huS₁⟩, fun h => u.2 (congr_arg Subtype.val h)⟩
              | Sum.inr w, hy =>
                have hwP₂ : w ∈ P₂ := by
                  rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h1 | h2
                  · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; nomatch h
                  · obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp h2; cases haeq; exact ha
                Sum.inr ⟨w, hwP₂⟩
            left_inv := fun x => by cases x <;> rfl
            right_inv := fun ⟨y, hy⟩ => by cases y <;> rfl
            map_rel_iff' := fun {x y} => by cases x <;> cases y <;> rfl }
        have hComb_perf : IsPerfect ((graphSubst H₁ H₂ v).induce (Scomb : Set _)) :=
          isPerfect_iso eComb (isPerfect_graphSubst hS₁ hP₂_perf ⟨v, hvS₁⟩)
        have hdisj : Disjoint (S1'.image Sum.inl) (P₂.image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
          nomatch h
        have hsum_eq : ∑ u ∈ S₁, f₁ u = ∑ x ∈ Scomb, f x := by
          rw [← Finset.add_sum_erase _ _ hvS₁]
          have hfv : f₁ v = M := by simp [f₁]
          rw [hfv, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => Sum.inl.inj h),
            Finset.sum_image (fun a _ b _ h => Sum.inr.inj h), add_comm]
          congr 1
          apply Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
          · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩
          · intro _ _ _ _ h; exact congr_arg Subtype.val h
          · intro u hu
            exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩, rfl⟩
          · intro u hu
            have hne := (Finset.mem_erase.mp hu).1
            simp [f₁, hne]
        rw [hsum_eq]
        exact hf.2 Scomb hComb_perf
      · -- v ∉ S₁: H₁.induce S₁ embeds directly into graphSubst H₁ H₂ v
        let S1' : Finset {u : Fin m₁ // u ≠ v} := Finset.univ.filter (fun u => u.1 ∈ S₁)
        let Simg : Finset ({u : Fin m₁ // u ≠ v} ⊕ Fin m₂) := S1'.image Sum.inl
        let e1 : H₁.induce (S₁ : Set (Fin m₁)) ≃g (graphSubst H₁ H₂ v).induce (Simg : Set _) :=
          { toFun := fun x =>
              have hne : x.1 ≠ v := fun h => hvS₁ (h ▸ x.2)
              ⟨Sum.inl ⟨x.1, hne⟩, Finset.mem_coe.mpr
                (Finset.mem_image_of_mem Sum.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩))⟩
            invFun := fun ⟨y, hy⟩ =>
              match y, hy with
              | Sum.inl u, hy => ⟨u.1, by
                obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
                cases haeq; exact (Finset.mem_filter.mp ha).2⟩
              | Sum.inr w, hy => by
                exfalso
                obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
                nomatch h
            left_inv := fun x => by ext; simp
            right_inv := fun ⟨y, hy⟩ => by
              cases y with
              | inl u => rfl
              | inr w =>
                exfalso
                obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
                nomatch h
            map_rel_iff' := Iff.rfl }
        have hsum_eq : ∑ u ∈ S₁, f₁ u = ∑ x ∈ Simg, f x := by
          rw [Finset.sum_image (fun a _ b _ h => Sum.inl.inj h)]
          apply Finset.sum_bij (fun u hu => ⟨u, fun h => hvS₁ (h ▸ hu)⟩)
          · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          · intro _ _ _ _ h; exact congr_arg Subtype.val h
          · intro u hu; exact ⟨u.1, (Finset.mem_filter.mp hu).2, rfl⟩
          · intro u hu
            have hne : u ≠ v := fun h => hvS₁ (h ▸ hu)
            simp [f₁, hne]
        rw [hsum_eq]
        exact hf.2 Simg (isPerfect_iso e1 hS₁)
  -- Step 3: Combine ∑_{inl} f^α + ∑_{inr} f^α ≤ ∑_{inl} f^α + M^α = ∑_{H₁} f₁^α ≤ 1
  have h1 := hN₁ f₁ hf₁
  have hsum_split : ∑ x : ({u : Fin m₁ // u ≠ v} ⊕ Fin m₂), (f x) ^ α =
      (∑ u : {u : Fin m₁ // u ≠ v}, (f (Sum.inl u)) ^ α) + ∑ w : Fin m₂, (f (Sum.inr w)) ^ α :=
    Fintype.sum_sum_type _
  have hsum1_eq : ∑ u : Fin m₁, (f₁ u) ^ α =
      (∑ u : {u : Fin m₁ // u ≠ v}, (f (Sum.inl u)) ^ α) + M ^ α := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
    congr 1
    · apply Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congr_arg Subtype.val h
      · intro u _; exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩
      · intro u hu
        have hne := (Finset.mem_erase.mp hu).1
        simp [f₁, hne]
    · simp [f₁]
  linarith

-- ============================================================================
-- Part 7: Refutations of claim_5 (Theorem 3.1) and claim_6 (Theorem 3.2)
-- ============================================================================

lemma isInducedFree_bot_top3 : IsInducedFree (⊥ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨f, hf⟩
  have h := (hf 0 1).mpr (by decide : (0 : Fin 3) ≠ 1)
  exact h

lemma cliqueNum_bot3 : cliqueNum (⊥ : SimpleGraph (Fin 3)) = 1 := by
  apply le_antisymm
  · rw [cliqueNum_le_iff]
    intro S hS
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hS ha hb hab
  · have hcl : (⊥ : SimpleGraph (Fin 3)).IsClique (({(0 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)) := by
      intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
    simpa using card_le_cliqueNum hcl

lemma no_two_disjoint_gt_one_fin3 {δ : ℝ} (hδ : 0 < δ) (A B : Finset (Fin 3))
    (hdisj : Disjoint A B) (hA : (3 : ℝ) ^ δ ≤ (A.card : ℝ)) (hB : (3 : ℝ) ^ δ ≤ (B.card : ℝ)) :
    False := by
  have hgt1 : (1 : ℝ) < (3 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hA_gt1 : (1 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le hgt1 hA
  have hB_gt1 : (1 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le hgt1 hB
  have hA2 : 2 ≤ A.card := by
    have : 1 < A.card := by exact_mod_cast hA_gt1
    omega
  have hB2 : 2 ≤ B.card := by
    have : 1 < B.card := by exact_mod_cast hB_gt1
    omega
  have hcard : (A ∪ B).card ≤ 3 := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := by simp
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

theorem refute_claim_5 : ¬ claim_5 := by
  intro h5
  obtain ⟨δ, hδ, hG⟩ := h5 3 (⊤ : SimpleGraph (Fin 3))
  obtain ⟨A, B, hdisj, hA, hB, _⟩ := hG 3 (⊥ : SimpleGraph (Fin 3)) isInducedFree_bot_top3
  exact no_two_disjoint_gt_one_fin3 hδ A B hdisj hA hB

theorem refute_claim_6 : ¬ claim_6 := by
  intro h6
  obtain ⟨δ, hδ, hG⟩ := h6 3 (⊤ : SimpleGraph (Fin 3))
  have hω : (cliqueNum (⊥ : SimpleGraph (Fin 3)) : ℝ) < (3 : ℝ) ^ δ := by
    rw [cliqueNum_bot3]; norm_num
    exact Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨A, B, hdisj, hA, hB, _⟩ := hG 3 (⊥ : SimpleGraph (Fin 3)) isInducedFree_bot_top3 hω
  exact no_two_disjoint_gt_one_fin3 hδ A B hdisj hA hB

end Audit.A3054
