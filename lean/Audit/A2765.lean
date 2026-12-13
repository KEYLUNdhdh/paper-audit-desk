import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A2765

open scoped Classical Matrix
open SimpleGraph

noncomputable def hermMaxEig {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, by simp [hn]⟩

noncomputable def hermMinEig {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨n - 1, by simp; omega⟩

noncomputable def adjMaxEig {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  hermMaxEig hn (G.isHermitian_adjMatrix ℝ)

noncomputable def adjMinEig {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  hermMinEig hn (G.isHermitian_adjMatrix ℝ)

noncomputable def qMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.degMatrix ℝ + G.adjMatrix ℝ

lemma isHermitian_qMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    (qMatrix G).IsHermitian :=
  (G.isHermitian_degMatrix ℝ).add (G.isHermitian_adjMatrix ℝ)

noncomputable def qMaxEig {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  hermMaxEig hn (isHermitian_qMatrix G)

def HasHamiltonianPath {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (u v : Fin n) (p : G.Walk u v), p.IsHamiltonian

def HasHamiltonianCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (v : Fin n) (p : G.Walk v v), p.IsHamiltonianCycle

def IsKnMinus1PlusK1 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, ∀ x y : Fin n, G.Adj x y ↔ (x ≠ y ∧ x ≠ v ∧ y ≠ v)

def IsKnMinus1PlusE {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (v u : Fin n), v ≠ u ∧ ∀ x y : Fin n,
    G.Adj x y ↔ (x ≠ y ∧ ((x ≠ v ∧ y ≠ v) ∨ (x = v ∧ y = u) ∨ (x = u ∧ y = v)))

def IsDisjointUnionTwoCliques {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), ∀ x y : Fin n,
    G.Adj x y ↔ (x ≠ y ∧ ((x ∈ S ∧ y ∈ S) ∨ (x ∉ S ∧ y ∉ S)))

def IsUnionTwoCliquesSharingOneVertex {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (A B : Finset (Fin n)) (v : Fin n),
    A ∪ B = Finset.univ ∧ A ∩ B = {v} ∧
    ∀ x y : Fin n, G.Adj x y ↔ (x ≠ y ∧ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)))

def IsCompleteBipartite {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), S.card = a ∧ (Finset.univ \ S).card = b ∧
    ∀ x y : Fin n, G.Adj x y ↔ ((x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S))

noncomputable def inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ X)).card

/-- Theorem 2.1 (Turan theorem with equality characterization). -/
def claim_1 : Prop :=
  ∀ (n r : ℕ), 2 ≤ r → r ≤ n →
    ∀ (G : SimpleGraph (Fin n)),
      G.CliqueFree (r + 1) →
      G.edgeFinset.card ≤ SimpleGraph.turanNumber n r ∧
        (G.edgeFinset.card = SimpleGraph.turanNumber n r →
          Nonempty (G ≃g SimpleGraph.turanGraph n r))

/-- Theorem 2.2 (Erdos-Stone theorem). -/
def claim_2 : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (r p : ℕ), 1 ≤ r → 1 ≤ p →
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ < n →
      ∀ (G : SimpleGraph (Fin n)),
        (G.edgeFinset.card : ℝ) ≥ (1 - 1 / (r : ℝ) + c) * (n : ℝ) ^ 2 / 2 →
        SimpleGraph.completeEquipartiteGraph (r + 1) p ⊑ G

/-- Theorem 2.18 (Erdos-Simonovits stability, missing large-n hypothesis as printed). -/
def claim_3 : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
    ∀ (m : ℕ) (F : SimpleGraph (Fin m)), F.Colorable (r + 1) →
      ∀ (δ : ℝ), 0 < δ →
        ∃ (ε : ℝ), 0 < ε ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
            (G.edgeFinset.card : ℝ) > (1 - 1 / (r : ℝ) - ε) * (n : ℝ) ^ 2 / 2 →
            (F ⊑ G) ∨
              ∃ (H : SimpleGraph (Fin n)),
                Nonempty (H ≃g SimpleGraph.turanGraph n r) ∧
                ((symmDiff G.edgeFinset H.edgeFinset).card : ℝ) < δ * (n : ℝ) ^ 2

/-- Theorem 3.4 (spectral radius lower bound via independence number). -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)),
    adjMaxEig hn G ≥ (Nat.ceil ((n : ℝ) / (G.indepNum : ℝ)) : ℝ) - 1

/-- Theorem 3.18 (Ore size condition for Hamiltonian paths and cycles, as printed). -/
def claim_5 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    (G.edgeFinset.card ≥ Nat.choose (n - 1) 2 →
      HasHamiltonianPath G ∨ IsKnMinus1PlusK1 G) ∧
    (G.edgeFinset.card > Nat.choose (n - 1) 2 →
      HasHamiltonianCycle G ∨ IsKnMinus1PlusE G)

/-- Theorem 3.21 (signless Laplacian condition for Hamiltonian paths and cycles, as printed). -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)),
    (qMaxEig hn Gᶜ ≤ (n : ℝ) →
      HasHamiltonianPath G ∨
      IsDisjointUnionTwoCliques G ∨
      (Even n ∧ IsCompleteBipartite (n / 2 - 1) (n / 2 + 1) G)) ∧
    (qMaxEig hn Gᶜ ≤ (n : ℝ) - 1 →
      HasHamiltonianCycle G ∨
      IsUnionTwoCliquesSharingOneVertex G ∨
      (Odd n ∧ IsCompleteBipartite (n / 2) ((n + 1) / 2) G))

/-- Theorem 3.22 (smallest adjacency eigenvalue strict upper bound, as printed). -/
def claim_7 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)),
    adjMinEig hn G <
      -(2 / (G.cliqueNum : ℝ)) *
        ((2 * (G.edgeFinset.card : ℝ)) / (n : ℝ) ^ 2) ^ G.cliqueNum * (n : ℝ)

/-- Lemma 4.1 (Moon-Moser clique ratio inequality). -/
def claim_8 : Prop :=
  ∀ (n s t : ℕ), 1 ≤ s → s < t → t < n →
    ∀ (G : SimpleGraph (Fin n)),
      0 < (G.cliqueFinset t).card →
      (((t + 1 : ℕ) : ℝ) * ((G.cliqueFinset (t + 1)).card : ℝ)) /
          ((t : ℝ) * ((G.cliqueFinset t).card : ℝ)) - (n : ℝ) / (t : ℝ) ≥
        (((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ)) /
          ((s : ℝ) * ((G.cliqueFinset s).card : ℝ)) - (n : ℝ) / (s : ℝ)

/-- Lemma 4.3 (bipartite K2(s,t) lemma with sign error in exponent as printed). -/
def claim_9 : Prop :=
  ∀ (α c : ℝ) (n m : ℕ),
    0 < α → α ≤ 1 →
    1 ≤ c * Real.log (n : ℝ) →
    c * Real.log (n : ℝ) ≤ α * (m : ℝ) / 2 + 1 →
    ∀ (G : SimpleGraph (Fin m ⊕ Fin n)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.edgeFinset.card : ℝ) ≥ α * (m : ℝ) * (n : ℝ) →
      ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
        (∀ a ∈ S, ∀ b ∈ T, G.Adj (Sum.inl a) (Sum.inr b)) ∧
        S.card = Nat.floor (c * Real.log (n : ℝ)) ∧
        (T.card : ℝ) > (n : ℝ) ^ (1 - c * Real.log α / 2)

/-- Theorem 4.9 (Bollobas-Nikiforov partition inequality for smallest eigenvalue). -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)) (V₁ V₂ : Finset (Fin n)),
    V₁.Nonempty → V₂.Nonempty → Disjoint V₁ V₂ → V₁ ∪ V₂ = Finset.univ →
    adjMinEig hn G ≤
      (2 * (inducedEdgeCount G V₁ : ℝ)) / (V₁.card : ℝ) +
      (2 * (inducedEdgeCount G V₂ : ℝ)) / (V₂.card : ℝ) -
      (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ)

/-! Helper lemmas for Hermitian Rayleigh quotients -/

lemma herm_eigenvalues_le_max {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues i ≤ hermMaxEig hn hA := by
  unfold hermMaxEig Matrix.IsHermitian.eigenvalues
  exact hA.eigenvalues₀_antitone (Nat.zero_le _)

lemma herm_min_le_eigenvalues {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    hermMinEig hn hA ≤ hA.eigenvalues i := by
  unfold hermMinEig Matrix.IsHermitian.eigenvalues
  apply hA.eigenvalues₀_antitone
  have hlt := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i).isLt
  simp only [Fintype.card_fin] at hlt
  exact Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)

lemma herm_quad_eq_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    dotProduct x (A *ᵥ x) =
      ∑ i : Fin n, hA.eigenvalues i *
        (inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 x)) ^ 2 ∧
    dotProduct x x =
      ∑ i : Fin n, (inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 x)) ^ 2 := by
  set b := hA.eigenvectorBasis
  set vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hrepr : vx = ∑ i : Fin n, inner ℝ (b i) vx • b i := by
    have h0 := (b.sum_repr vx).symm
    conv_lhs => rw [h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.repr_apply_apply vx i]
  have hx : x = ∑ i : Fin n, inner ℝ (b i) vx • ⇑(b i) := by
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) hrepr
    simpa [vx] using hk
  have hAx : A *ᵥ x = ∑ i : Fin n, (inner ℝ (b i) vx * hA.eigenvalues i) • ⇑(b i) := by
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
  have hinner_dot : ∀ u v : EuclideanSpace ℝ (Fin n),
      dotProduct (⇑u) (⇑v) = inner ℝ u v := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  have hnorm : dotProduct x x = ∑ i : Fin n, (inner ℝ (b i) vx) ^ 2 := by
    have h1 : dotProduct x x = inner ℝ vx vx := hinner_dot vx vx
    rw [h1]
    conv_lhs => rw [hrepr]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left]
    simp only [conj_trivial, sq]
    rw [← hrepr]
  have hquad : dotProduct x (A *ᵥ x) =
      ∑ i : Fin n, hA.eigenvalues i * (inner ℝ (b i) vx) ^ 2 := by
    have h1 : dotProduct x (A *ᵥ x) = inner ℝ vx (WithLp.toLp 2 (A *ᵥ x)) :=
      hinner_dot vx (WithLp.toLp 2 (A *ᵥ x))
    rw [h1]
    have hAxLp : WithLp.toLp 2 (A *ᵥ x) =
        ∑ i : Fin n, (inner ℝ (b i) vx * hA.eigenvalues i) • b i := by
      ext k
      have hk := congrArg (fun f : Fin n → ℝ => f k) hAx
      simpa using hk
    rw [hAxLp, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm vx (b i)]
    ring
  exact ⟨hquad, hnorm⟩

lemma herm_rayleigh_le_max {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    dotProduct x (A *ᵥ x) ≤ hermMaxEig hn hA * dotProduct x x := by
  obtain ⟨hquad, hnorm⟩ := herm_quad_eq_sum_eigenvalues hA x
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (herm_eigenvalues_le_max hn hA i) (sq_nonneg _)

lemma herm_min_le_rayleigh {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    hermMinEig hn hA * dotProduct x x ≤ dotProduct x (A *ᵥ x) := by
  obtain ⟨hquad, hnorm⟩ := herm_quad_eq_sum_eigenvalues hA x
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (herm_min_le_eigenvalues hn hA i) (sq_nonneg _)

lemma herm_exists_max_eigenvector {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ x : Fin n → ℝ, dotProduct x x = 1 ∧ dotProduct x (A *ᵥ x) = hermMaxEig hn hA := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idx : Fin n := e ⟨0, by simp [hn]⟩
  refine ⟨⇑(hA.eigenvectorBasis idx), ?_, ?_⟩
  · have h1 : dotProduct (⇑(hA.eigenvectorBasis idx)) (⇑(hA.eigenvectorBasis idx)) =
        inner ℝ (hA.eigenvectorBasis idx) (hA.eigenvectorBasis idx) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    rw [h1, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 idx]
    norm_num
  · have h2 := hA.eigenvalues_eq idx
    have heq : hA.eigenvalues idx = hermMaxEig hn hA := by
      unfold hermMaxEig Matrix.IsHermitian.eigenvalues
      simp [idx, e]
    rw [← heq, h2]
    simp

lemma herm_exists_min_eigenvector {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ x : Fin n → ℝ, dotProduct x x = 1 ∧ dotProduct x (A *ᵥ x) = hermMinEig hn hA := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idx : Fin n := e ⟨n - 1, by simp; omega⟩
  refine ⟨⇑(hA.eigenvectorBasis idx), ?_, ?_⟩
  · have h1 : dotProduct (⇑(hA.eigenvectorBasis idx)) (⇑(hA.eigenvectorBasis idx)) =
        inner ℝ (hA.eigenvectorBasis idx) (hA.eigenvectorBasis idx) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    rw [h1, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 idx]
    norm_num
  · have h2 := hA.eigenvalues_eq idx
    have heq : hA.eigenvalues idx = hermMinEig hn hA := by
      unfold hermMinEig Matrix.IsHermitian.eigenvalues
      simp [idx, e]
    rw [← heq, h2]
    simp

lemma herm_maxEig_le_of_quad_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (M : ℝ)
    (hM : ∀ x : Fin n → ℝ, dotProduct x (A *ᵥ x) ≤ M * dotProduct x x) :
    hermMaxEig hn hA ≤ M := by
  obtain ⟨x, hx1, hx2⟩ := herm_exists_max_eigenvector hn hA
  have := hM x
  rw [hx1, hx2, mul_one] at this
  exact this

/-! Proof of claim_1 (Theorem 2.1: Turan theorem) -/

theorem prove_claim_1 : claim_1 := by
  intro n r hr _ G hcf
  have hle : G.edgeFinset.card ≤ SimpleGraph.turanNumber n r := by
    simpa [Fintype.card_fin] using hcf.card_edgeFinset_le
  refine ⟨hle, fun heq => ?_⟩
  have hmax : G.IsTuranMaximal r := by
    refine ⟨hcf, fun H _ hH => ?_⟩
    have hHle : H.edgeFinset.card ≤ SimpleGraph.turanNumber n r := by
      simpa [Fintype.card_fin] using hH.card_edgeFinset_le
    omega
  have hrpos : 0 < r := by omega
  have hiso := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph hrpos).mp hmax
  rw [Fintype.card_fin] at hiso
  exact hiso

/-! Proof of claim_2 (Theorem 2.2: Erdos-Stone theorem) -/

lemma induced_edge_count_twice {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2 * (inducedEdgeCount G S : ℝ) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 := by
  let H : SimpleGraph S := G.induce (S : Set (Fin n))
  have hdeg : ∑ u : S, H.degree u = 2 * H.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hcard : H.edgeFinset.card = inducedEdgeCount G S := by
    unfold inducedEdgeCount
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨?_, ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact he
      · intro v hv
        rw [Sym2.mem_map] at hv
        obtain ⟨w, _, rfl⟩ := hv
        exact w.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨heG, heS⟩ := he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ S := heS a (Sym2.mem_mk_left a b)
        have hb : b ∈ S := heS b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact heG
  have hsum_deg : (∑ u : S, (H.degree u : ℝ)) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 := by
    rw [← Finset.sum_coe_sort S (fun u => ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [SimpleGraph.degree_eq_sum_if_adj H u,
      ← Finset.sum_coe_sort S (fun v => if G.Adj u.1 v then (1 : ℝ) else 0)]
    rfl
  rw [← hsum_deg, ← Nat.cast_sum, hdeg, hcard]
  push_cast
  ring

lemma induced_edge_count_sdiff_singleton {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) {u : Fin n} (hu : u ∈ S) :
    2 * (inducedEdgeCount G (S.erase u) : ℝ) =
      2 * (inducedEdgeCount G S : ℝ) -
        2 * ((S.filter (G.Adj u)).card : ℝ) := by
  rw [induced_edge_count_twice, induced_edge_count_twice]
  have h1 : ∀ f : Fin n → ℝ, ∑ x ∈ S, f x = f u + ∑ x ∈ S.erase u, f x :=
    fun f => (Finset.add_sum_erase S f hu).symm
  rw [h1 (fun x => ∑ y ∈ S, if G.Adj x y then (1 : ℝ) else 0)]
  have h2 : ∑ x ∈ S.erase u, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) =
      ∑ x ∈ S.erase u, ((if G.Adj x u then (1 : ℝ) else 0) +
        ∑ y ∈ S.erase u, if G.Adj x y then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun x _ => h1 _
  rw [h2, Finset.sum_add_distrib]
  have hrow : ∑ y ∈ S, (if G.Adj u y then (1 : ℝ) else 0) = ((S.filter (G.Adj u)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hcol : ∑ x ∈ S.erase u, (if G.Adj x u then (1 : ℝ) else 0) =
      ((S.filter (G.Adj u)).card : ℝ) := by
    have hsu : ∑ x ∈ S, (if G.Adj x u then (1 : ℝ) else 0) =
        (if G.Adj u u then (1 : ℝ) else 0) +
        ∑ x ∈ S.erase u, (if G.Adj x u then (1 : ℝ) else 0) := h1 _
    have hirr : ¬ G.Adj u u := G.loopless.irrefl u
    rw [ite_eq_right_iff.mpr (fun h => absurd h hirr), zero_add] at hsu
    rw [← hsu]
    have hsymm : ∀ x ∈ S, (if G.Adj x u then (1 : ℝ) else 0) =
        (if G.Adj u x then (1 : ℝ) else 0) := fun x _ => by
      simp [G.adj_comm]
    rw [Finset.sum_congr rfl hsymm, Finset.sum_boole]
  rw [hrow, hcol]
  ring

lemma induced_edge_count_univ {n : ℕ} (G : SimpleGraph (Fin n)) :
    inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
  unfold inducedEdgeCount
  congr 1
  ext e
  simp

lemma induced_edge_count_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2 * (inducedEdgeCount G S : ℝ) ≤ (S.card : ℝ) ^ 2 := by
  rw [induced_edge_count_twice]
  calc ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0)
      ≤ ∑ _u ∈ S, ∑ _v ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs <;> norm_num
    _ = (S.card : ℝ) ^ 2 := by simp [sq]

theorem prove_claim_2 : claim_2 := by
  intro c hc r p hr hp
  have hc4 : 0 < c / 4 := by linarith
  obtain ⟨N, hES⟩ := Filter.eventually_atTop.mp
    (SimpleGraph.eventually_completeEquipartiteGraph_isContained_of_minDegree hc4 r p)
  let γ : ℝ := 1 - 1 / (r : ℝ) + c / 2
  have hγ_nonneg : 0 ≤ γ := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h1r : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hr1
    dsimp [γ]; linarith
  let M : ℕ := max N (Nat.ceil (4 * γ / c) + 1)
  let n₀ : ℕ := Nat.ceil ((M : ℝ) / Real.sqrt (c / 2)) + 1
  refine ⟨n₀, fun n hn G hG => ?_⟩
  let P : Finset (Fin n) → Prop :=
    fun S => 2 * (inducedEdgeCount G S : ℝ) - γ * (S.card : ℝ) * ((S.card : ℝ) - 1) ≥
      (c / 2) * (n : ℝ) ^ 2
  have huniv : P Finset.univ := by
    dsimp [P]
    rw [induced_edge_count_univ, Fintype.card_fin]
    have h1 : 2 * (G.edgeFinset.card : ℝ) ≥ (1 - 1 / (r : ℝ) + c) * (n : ℝ) ^ 2 := by linarith
    have h2 : γ * (n : ℝ) * ((n : ℝ) - 1) ≤ γ * (n : ℝ) ^ 2 := by
      have : γ * (n : ℝ) ≥ 0 := mul_nonneg hγ_nonneg (Nat.cast_nonneg n)
      nlinarith
    dsimp [γ] at h2 ⊢
    linarith
  have hex : ∃ k : ℕ, ∃ S : Finset (Fin n), S.card = k ∧ P S :=
    ⟨n, Finset.univ, by simp, huniv⟩
  let k := Nat.find hex
  obtain ⟨S, hScard, hSP⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset (Fin n), P T → S.card ≤ T.card := by
    intro T hT
    rw [hScard]
    exact Nat.find_min' hex ⟨T, rfl, hT⟩
  have hScard_sq : (c / 2) * (n : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
    have hle := induced_edge_count_le_sq G S
    have hnn : 0 ≤ γ * (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      rcases eq_or_ne S.card 0 with h0 | hne
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        exact mul_nonneg (mul_nonneg hγ_nonneg (Nat.cast_nonneg _)) (by linarith)
    dsimp [P] at hSP
    linarith
  have hsqrt_pos : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.mpr (by linarith)
  have hS_ge_M : M ≤ S.card := by
    have hn_ge : (M : ℝ) / Real.sqrt (c / 2) ≤ (n : ℝ) := by
      have h1 : (n₀ : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h2 : (M : ℝ) / Real.sqrt (c / 2) ≤ (Nat.ceil ((M : ℝ) / Real.sqrt (c / 2)) : ℝ) :=
        Nat.le_ceil _
      dsimp [n₀] at h1
      push_cast at h1
      linarith
    have hMn : (M : ℝ) ≤ Real.sqrt (c / 2) * (n : ℝ) := by
      rwa [div_le_iff₀ hsqrt_pos, mul_comm] at hn_ge
    have hsq : (M : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      calc (M : ℝ) ^ 2
          ≤ (Real.sqrt (c / 2) * (n : ℝ)) ^ 2 := by
            exact pow_le_pow_left₀ (Nat.cast_nonneg M) hMn 2
        _ = (c / 2) * (n : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ (S.card : ℝ) ^ 2 := hScard_sq
    have hMle : (M : ℝ) ≤ (S.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) S.card]
    exact_mod_cast hMle
  have hS_ge_N : N ≤ S.card := le_trans (le_max_left _ _) hS_ge_M
  have hS_ge_gam : 4 * γ / c ≤ (S.card : ℝ) := by
    have h1 : Nat.ceil (4 * γ / c) ≤ S.card :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hS_ge_M)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hdeg_S : ∀ u ∈ S, ((S.filter (G.Adj u)).card : ℝ) ≥ γ * ((S.card : ℝ) - 1) := by
    intro u hu
    by_contra hlt
    push Not at hlt
    have hP' : P (S.erase u) := by
      dsimp [P]
      rw [induced_edge_count_sdiff_singleton G S hu, Finset.card_erase_of_mem hu]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
      rw [Nat.cast_sub hpos, Nat.cast_one]
      dsimp [P] at hSP
      nlinarith
    have hle := hmin (S.erase u) hP'
    have hlt_card : (S.erase u).card < S.card := Finset.card_erase_lt_of_mem hu
    omega
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let H : SimpleGraph (Fin S.card) :=
    { Adj := fun i j => G.Adj (eS i).1 (eS j).1
      symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
      loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
  have hH_min : (H.minDegree : ℝ) ≥ (1 - 1 / (r : ℝ) + c / 4) * (S.card : ℝ) := by
    have hSpos : 0 < S.card := by
      have : 1 ≤ M := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
      omega
    have hne : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp hSpos
    obtain ⟨v0, hv0⟩ := H.exists_minimal_degree_vertex
    rw [hv0]
    have hdeg_eq : H.degree v0 = (S.filter (G.Adj (eS v0).1)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun j _ => (eS j).1) ?_ ?_ ?_
      · intro j hj
        rw [SimpleGraph.mem_neighborFinset] at hj
        exact Finset.mem_filter.mpr ⟨(eS j).2, hj⟩
      · intro j₁ _ j₂ _ heq
        exact eS.injective (Subtype.ext heq)
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨eS.symm ⟨w, hw.1⟩, ?_, by simp⟩
        rw [SimpleGraph.mem_neighborFinset]
        simpa [H] using hw.2
    rw [hdeg_eq]
    have hdv := hdeg_S (eS v0).1 (eS v0).2
    have hγc : γ ≤ (c / 4) * (S.card : ℝ) := by
      have h1 : 4 * γ ≤ (S.card : ℝ) * c := (div_le_iff₀ hc).mp hS_ge_gam
      linarith
    dsimp [γ] at hdv hγc ⊢
    nlinarith
  have hsub : SimpleGraph.completeEquipartiteGraph (r + 1) p ⊑ H :=
    hES S.card hS_ge_N hH_min
  have hHG : H ⊑ G :=
    ⟨⟨⟨fun i => (eS i).1, fun hab => hab⟩, fun _ _ h => eS.injective (Subtype.ext h)⟩⟩
  exact hsub.trans hHG

/-! Refutation of claim_3 (Theorem 2.18: missing large-n hypothesis) -/

def counterF_3 : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm := ⟨by intro i j ⟨hne, h⟩; exact ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨by intro i ⟨hne, _⟩; exact hne rfl⟩

lemma card_edgeFinset_eq_half_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * G.edgeFinset.card = ∑ v : Fin n, G.degree v :=
  (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm

lemma degree_eq_pred_of_top {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ a b, G.Adj a b ↔ a ≠ b) (v : Fin n) : G.degree v = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : G.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, hG, ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

lemma card_edgeFinset_top_fin {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ a b, G.Adj a b ↔ a ≠ b) : 2 * G.edgeFinset.card = n * (n - 1) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  have hd : ∀ v : Fin n, G.degree v = n - 1 := degree_eq_pred_of_top G hG
  simp [hd]

lemma card_edgeFinset_zero_of_bot {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ a b, ¬ G.Adj a b) : G.edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ a b => exact hG a b he

def complete3 : SimpleGraph (Fin 3) where
  Adj a b := a ≠ b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hcol : counterF_3.Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun i : Fin 4 => if i = 0 then (0 : Fin 3) else if i = 1 then 1 else 2) ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [counterF_3] at hab ⊢
  obtain ⟨ε, hε, hmain⟩ := h 2 (le_refl 2) 4 counterF_3 hcol (1 / 10) (by norm_num)
  have hK3 : complete3.edgeFinset.card = 3 := by
    have h2 := card_edgeFinset_top_fin complete3 (fun _ _ => Iff.rfl)
    omega
  have hedge : (complete3.edgeFinset.card : ℝ) >
      (1 - 1 / (2 : ℝ) - ε) * (3 : ℝ) ^ 2 / 2 := by
    rw [hK3]
    norm_num
    linarith
  rcases hmain 3 complete3 hedge with hcopy | ⟨H, ⟨hiso⟩, hdiff⟩
  · obtain ⟨f⟩ := hcopy
    have hcard := Fintype.card_le_of_injective f.toHom f.injective
    simp at hcard
  · have hHcard : H.edgeFinset.card = 2 := by
      have h1 : H.edgeFinset.card = SimpleGraph.turanNumber 3 2 := by
        unfold SimpleGraph.turanNumber
        exact hiso.card_edgeFinset_eq
      rw [h1, SimpleGraph.turanNumber_two]
      decide
    have hsdiff : 1 ≤ (symmDiff complete3.edgeFinset H.edgeFinset).card := by
      have hsub : complete3.edgeFinset \ H.edgeFinset ⊆
          symmDiff complete3.edgeFinset H.edgeFinset := by
        intro x hx
        rw [Finset.mem_symmDiff]
        exact Or.inl (Finset.mem_sdiff.mp hx)
      have h1 := Finset.card_le_card hsub
      have h2 : complete3.edgeFinset.card ≤
          (complete3.edgeFinset \ H.edgeFinset).card + H.edgeFinset.card := by
        calc complete3.edgeFinset.card
            ≤ (complete3.edgeFinset \ H.edgeFinset ∪ H.edgeFinset).card :=
              Finset.card_le_card (fun x hx => by
                by_cases hmem : x ∈ H.edgeFinset
                · exact Finset.mem_union_right _ hmem
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩))
          _ ≤ (complete3.edgeFinset \ H.edgeFinset).card + H.edgeFinset.card :=
              Finset.card_union_le _ _
      omega
    have hsdiffR : (1 : ℝ) ≤ ((symmDiff complete3.edgeFinset H.edgeFinset).card : ℝ) := by
      exact_mod_cast hsdiff
    norm_num at hdiff
    linarith

/-! Proof of claim_4 (Theorem 3.4: spectral radius and independence number) -/

lemma adjMaxEig_ge_minDegree {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (d : ℝ)
    (hd : ∀ v : Fin n, d ≤ (G.degree v : ℝ)) :
    d ≤ adjMaxEig hn G := by
  let x : Fin n → ℝ := fun _ => 1
  have hxx : dotProduct x x = (n : ℝ) := by
    simp [dotProduct, x]
  have hxAx : dotProduct x (G.adjMatrix ℝ *ᵥ x) = ∑ v : Fin n, (G.degree v : ℝ) := by
    simp only [dotProduct, x, one_mul, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.degree_eq_sum_if_adj G v]
    simp
  have hray := herm_rayleigh_le_max hn (G.isHermitian_adjMatrix ℝ) x
  rw [hxx, hxAx] at hray
  have hsum : d * (n : ℝ) ≤ ∑ v : Fin n, (G.degree v : ℝ) := by
    calc d * (n : ℝ) = ∑ _v : Fin n, d := by simp [mul_comm]
      _ ≤ ∑ v : Fin n, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ => hd v
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold adjMaxEig
  nlinarith

lemma adjMaxEig_induce_le {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hS : 0 < S.card) :
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let H : SimpleGraph (Fin S.card) :=
      { Adj := fun i j => G.Adj (eS i).1 (eS j).1
        symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
        loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
    adjMaxEig hS H ≤ adjMaxEig hn G := by
  intro eS H
  obtain ⟨y, hy1, hy2⟩ := herm_exists_max_eigenvector hS (H.isHermitian_adjMatrix ℝ)
  let x : Fin n → ℝ := fun v => if hv : v ∈ S then y (eS.symm ⟨v, hv⟩) else 0
  have hxx : dotProduct x x = dotProduct y y := by
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by simp [x, hv])]
    rw [← Finset.sum_coe_sort S (fun v => x v * x v)]
    refine Fintype.sum_equiv eS.symm _ _ fun v => ?_
    simp [x, v.2]
  have hxAx : dotProduct x (G.adjMatrix ℝ *ᵥ x) = dotProduct y (H.adjMatrix ℝ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec]
    have houter : ∑ u : Fin n, x u * ∑ v : Fin n, G.adjMatrix ℝ u v * x v =
        ∑ u ∈ S, x u * ∑ v ∈ S, G.adjMatrix ℝ u v * x v := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => by simp [x, hu])]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by simp [x, hv])]
    rw [houter, ← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv eS.symm _ _ fun u => ?_
    simp only [x, u.2, ↓reduceDIte]
    congr 1
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv eS.symm _ _ fun v => ?_
    simp only [v.2, ↓reduceDIte]
    have hadj : G.adjMatrix ℝ u.1 v.1 = H.adjMatrix ℝ (eS.symm u) (eS.symm v) := by
      simp [SimpleGraph.adjMatrix_apply, H]
    rw [hadj]
  have hray := herm_rayleigh_le_max hn (G.isHermitian_adjMatrix ℝ) x
  rw [hxx, hxAx, hy1, hy2, mul_one] at hray
  exact hray

lemma indepNum_pos {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    0 < G.indepNum := by
  have h1 : G.IsIndepSet ({⟨0, hn⟩} : Finset (Fin n)) := by
    simp [SimpleGraph.isIndepSet_iff]
  have hle : ({⟨0, hn⟩} : Finset (Fin n)).card ≤ G.indepNum := h1.card_le_indepNum
  simp only [Finset.card_singleton] at hle
  omega

lemma claim_4_aux : ∀ n : ℕ, (hn : 0 < n) → ∀ (G : SimpleGraph (Fin n)),
    adjMaxEig hn G ≥ (Nat.ceil ((n : ℝ) / (G.indepNum : ℝ)) : ℝ) - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn G
    let α := G.indepNum
    have hα_pos : 0 < α := indepNum_pos hn G
    let k := Nat.ceil ((n : ℝ) / (α : ℝ))
    by_cases hdeg : ∀ v : Fin n, (k : ℝ) - 1 ≤ (G.degree v : ℝ)
    · exact adjMaxEig_ge_minDegree hn G ((k : ℝ) - 1) hdeg
    · push Not at hdeg
      obtain ⟨u, hu⟩ := hdeg
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k ≤ 1 := by omega
        have hkR : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
        have hdg : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
        linarith
      have hdu_lt : G.degree u + 1 ≤ k - 1 := by
        have : (G.degree u : ℝ) < (k : ℝ) - 1 := hu
        have h1 : G.degree u < k - 1 := by
          rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega), Nat.cast_one]
          exact this
        omega
      have hn_gt : (k - 1) * α < n := by
        have h1 : ((k - 1 : ℕ) : ℝ) < (n : ℝ) / (α : ℝ) := by
          have hk_pos : 0 < k := by omega
          exact Nat.lt_ceil.mp (Nat.sub_lt hk_pos Nat.one_pos)
        have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
        rw [lt_div_iff₀ hαR] at h1
        exact_mod_cast h1
      have hα_ge2 : 2 ≤ α := by
        by_contra hlt
        have hα1 : α = 1 := by omega
        have hdu_eq : G.degree u = n - 1 := by
          have htop : G = ⊤ := by
            ext a b
            simp only [SimpleGraph.top_adj]
            refine ⟨fun hab => G.ne_of_adj hab, fun hne => ?_⟩
            by_contra hna
            have hi : G.IsIndepSet ({a, b} : Finset (Fin n)) := by
              rw [SimpleGraph.isIndepSet_iff]
              intro x hx y hy hxy
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact absurd rfl hxy
              · exact hna
              · exact fun h => hna h.symm
              · exact absurd rfl hxy
            have hle := hi.card_le_indepNum
            rw [Finset.card_pair hne] at hle
            change 2 ≤ α at hle
            omega
          exact degree_eq_pred_of_top G (fun a b => by simp [htop]) u
        have hk_eq : k = n := by
          dsimp [k]
          rw [hα1]
          simp
        omega
      let S : Finset (Fin n) := Finset.univ.filter (fun v => v ≠ u ∧ ¬ G.Adj u v)
      have hScard : S.card = n - 1 - G.degree u := by
        have hdisj : Disjoint (insert u (G.neighborFinset u)) S := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [Finset.mem_filter] at hv2
          rcases Finset.mem_insert.mp hv1 with rfl | hnb
          · exact hv2.2.1 rfl
          · rw [SimpleGraph.mem_neighborFinset] at hnb
            exact hv2.2.2 hnb
        have hunion : insert u (G.neighborFinset u) ∪ S = Finset.univ := by
          ext v
          simp only [Finset.mem_union, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
            Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
          by_cases h1 : v = u
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : G.Adj u v
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨h1, h2⟩
        have htot : (insert u (G.neighborFinset u)).card + S.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hu_not_mem : u ∉ G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset]
          exact G.loopless.irrefl u
        rw [Finset.card_insert_of_notMem hu_not_mem, SimpleGraph.card_neighborFinset_eq_degree] at htot
        omega
      have hS_ge : n - (k - 1) ≤ S.card := by omega
      have hS_pos : 0 < S.card := by
        have : k - 1 < n := by
          calc k - 1 ≤ (k - 1) * α := Nat.le_mul_of_pos_right _ hα_pos
            _ < n := hn_gt
        omega
      have hS_lt : S.card < n := by
        have hne : S ≠ Finset.univ := by
          intro heq
          have : u ∈ S := by rw [heq]; exact Finset.mem_univ u
          rw [Finset.mem_filter] at this
          exact this.2.1 rfl
        have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let H : SimpleGraph (Fin S.card) :=
        { Adj := fun i j => G.Adj (eS i).1 (eS j).1
          symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
          loopless := ⟨fun i h => G.loopless.irrefl _ h⟩ }
      have hHindep_le : H.indepNum + 1 ≤ α := by
        have hH_exists : ∃ I : Finset (Fin S.card), H.IsNIndepSet H.indepNum I := by
          have hne : ({m | ∃ s, H.IsNIndepSet m s} : Set ℕ).Nonempty :=
            ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
          have hbdd : BddAbove {m | ∃ s, H.IsNIndepSet m s} :=
            ⟨S.card, fun m ⟨s, hs⟩ => by
              rw [← hs.card_eq]
              simpa [Fintype.card_fin] using Finset.card_le_univ s⟩
          exact Nat.sSup_mem hne hbdd
        obtain ⟨I, hI⟩ := hH_exists
        let I' : Finset (Fin n) := I.image (fun i => (eS i).1)
        have hu_notin : u ∉ I' := by
          intro hmem
          rw [Finset.mem_image] at hmem
          obtain ⟨i, _, hi⟩ := hmem
          have hSmem := (eS i).2
          rw [hi, Finset.mem_filter] at hSmem
          exact hSmem.2.1 rfl
        have hI'_indep : G.IsIndepSet ((insert u I' : Finset (Fin n)) : Set (Fin n)) := by
          rw [SimpleGraph.isIndepSet_iff]
          intro x hx y hy hxy
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · rw [Finset.mem_coe, Finset.mem_image] at hy
            obtain ⟨j, _, rfl⟩ := hy
            have hjS := (eS j).2
            rw [Finset.mem_filter] at hjS
            exact hjS.2.2
          · rw [Finset.mem_coe, Finset.mem_image] at hx
            obtain ⟨i, _, rfl⟩ := hx
            have hiS := (eS i).2
            rw [Finset.mem_filter] at hiS
            exact fun hadj => hiS.2.2 hadj.symm
          · rw [Finset.mem_coe, Finset.mem_image] at hx hy
            obtain ⟨i, hi, rfl⟩ := hx
            obtain ⟨j, hj, rfl⟩ := hy
            have hij : i ≠ j := fun h => hxy (congrArg (fun z => (eS z).1) h)
            exact hI.isIndepSet hi hj hij
        have hcardI' : I'.card = I.card :=
          Finset.card_image_of_injective I (fun a b h => eS.injective (Subtype.ext h))
        have hle := hI'_indep.card_le_indepNum
        rw [Finset.card_insert_of_notMem hu_notin, hcardI', hI.card_eq] at hle
        exact hle
      have hH_ceil : k ≤ Nat.ceil ((S.card : ℝ) / (H.indepNum : ℝ)) := by
        have hHpos : 0 < H.indepNum := indepNum_pos hS_pos H
        have hmul : (k - 1) * H.indepNum < S.card := by
          have h1 : (k - 1) * H.indepNum ≤ (k - 1) * (α - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2 : (k - 1) * (α - 1) + (k - 1) = (k - 1) * α := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        have hmulR : ((k - 1 : ℕ) : ℝ) < (S.card : ℝ) / (H.indepNum : ℝ) := by
          rw [lt_div_iff₀ (by exact_mod_cast hHpos : (0 : ℝ) < (H.indepNum : ℝ))]
          exact_mod_cast hmul
        have hlt_ceil : k - 1 < Nat.ceil ((S.card : ℝ) / (H.indepNum : ℝ)) :=
          Nat.lt_ceil.mpr hmulR
        omega
      have hIH := ih S.card hS_lt hS_pos H
      have hmono := adjMaxEig_induce_le hn G S hS_pos
      have hkR : (k : ℝ) ≤ (Nat.ceil ((S.card : ℝ) / (H.indepNum : ℝ)) : ℝ) := by
        exact_mod_cast hH_ceil
      linarith

theorem prove_claim_4 : claim_4 := fun n hn G => claim_4_aux n hn G

/-! Refutation of claim_5 (Theorem 3.18: Ore size condition for Hamiltonicity) -/

def star4 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have h1 := (h 4 (by omega) star4).1
  have hcard : star4.edgeFinset.card ≥ Nat.choose (4 - 1) 2 := by
    have h2 : (2 * star4.edgeFinset.card : ℝ) = ∑ v : Fin 4, (star4.degree v : ℝ) := by
      have := card_edgeFinset_eq_half_sum_deg star4
      exact_mod_cast this
    have hsum : ∑ v : Fin 4, (star4.degree v : ℝ) = 6 := by
      simp_rw [SimpleGraph.degree_eq_sum_if_adj]
      simp [Fin.sum_univ_four, star4]
      norm_num
    have he3 : star4.edgeFinset.card = 3 := by
      have : (2 * star4.edgeFinset.card : ℝ) = 6 := by linarith
      have : (star4.edgeFinset.card : ℝ) = 3 := by linarith
      exact_mod_cast this
    have hc3 : Nat.choose (4 - 1) 2 = 3 := by decide
    omega
  rcases h1 hcard with ⟨u, v, p, hp⟩ | ⟨w, hw⟩
  · have hlen : p.support.length = 4 := by
      simpa [Fintype.card_fin] using hp.length_support
    have hnodup : p.support.Nodup := hp.isPath.support_nodup
    have hchain : p.support.IsChain star4.Adj := p.isChain_adj_support
    rcases hlist : p.support with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
      subst hlen
      rw [hlist] at hnodup hchain
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
      obtain ⟨hab, hbc, hcd⟩ := hchain
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      obtain ⟨⟨hne_ab, hne_ac, hne_ad⟩, ⟨hne_bc, hne_bd⟩, hne_cd, _⟩ := hnodup
      rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hne_ab rfl
        · exact hne_ac rfl
      · rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hne_bc rfl
        · exact hne_bd rfl
  · fin_cases w
    · have hadj : star4.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
      have := (hw 0 1).mp hadj
      exact this.2.1 rfl
    · have hadj : star4.Adj 1 0 := Or.inr ⟨rfl, by decide⟩
      have := (hw 1 0).mp hadj
      exact this.2.1 rfl
    · have hadj : star4.Adj 2 0 := Or.inr ⟨rfl, by decide⟩
      have := (hw 2 0).mp hadj
      exact this.2.1 rfl
    · have hadj : star4.Adj 3 0 := Or.inr ⟨rfl, by decide⟩
      have := (hw 3 0).mp hadj
      exact this.2.1 rfl

/-! Refutation of claim_6 (Theorem 3.21: signless Laplacian Hamiltonicity) -/

def split5 : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i.val < 2 ∨ j.val < 2)
  symm := ⟨by intro i j ⟨hne, h⟩; exact ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨by intro i ⟨hne, _⟩; exact hne rfl⟩

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have h2 := (h 5 (by omega) split5).2
  have hq : qMaxEig (by omega) split5ᶜ ≤ (5 : ℝ) - 1 := by
    unfold qMaxEig
    apply herm_maxEig_le_of_quad_le (by omega) (isHermitian_qMatrix split5ᶜ) ((5 : ℝ) - 1)
    intro x
    have hadj : ∀ i j : Fin 5, split5ᶜ.Adj i j ↔ (i ≠ j ∧ 2 ≤ i.val ∧ 2 ≤ j.val) := by
      intro i j
      simp only [SimpleGraph.compl_adj, split5]
      omega
    simp only [dotProduct, Matrix.mulVec, qMatrix, Matrix.add_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj,
      Fin.sum_univ_five, hadj]
    norm_num
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2 - x 3),
      sq_nonneg (x 2 - x 4), sq_nonneg (x 3 - x 4)]
  rcases h2 hq with ⟨v, p, hp⟩ | ⟨A, B, w, hAB, _, hclq⟩ | ⟨_, ⟨S, _, _, hbip⟩⟩
  · let e : Fin p.tail.support.length ≃ Fin 5 := hp.isHamiltonian_tail.getVertEquiv
    have hlen : p.tail.support.length = 5 := by
      simpa [Fintype.card_fin] using hp.isHamiltonian_tail.length_support
    let f : Fin 5 ≃ Fin 5 := (finCongr hlen.symm).trans e
    have hadj_cyc : ∀ i : Fin 5, split5.Adj (f i) (f (i + 1)) := by
      intro i
      have hplen : p.length = 5 := by
        simpa [Fintype.card_fin] using hp.length_eq
      have hget : ∀ k : Fin 5, f k = p.getVert (k.val + 1) := by
        intro k
        simp only [f, e, Equiv.trans_apply, finCongr_apply,
          SimpleGraph.Walk.IsHamiltonian.getVertEquiv_apply, Function.comp_apply, Fin.val_cast,
          SimpleGraph.Walk.getVert_tail]
      rw [hget i, hget (i + 1)]
      by_cases hi : i.val < 4
      · have hsucc : (i + 1 : Fin 5).val = i.val + 1 := by
          have : i.val + 1 < 5 := by omega
          simp [Fin.val_add, Nat.mod_eq_of_lt this]
        rw [hsucc]
        exact p.adj_getVert_succ (by omega)
      · have hi4 : i.val = 4 := by omega
        have hi0 : (i + 1 : Fin 5).val = 0 := by
          have : i = 4 := Fin.ext hi4
          subst this; decide
        rw [hi4, hi0]
        have h5 : p.getVert 5 = v := by
          calc p.getVert 5 = p.getVert p.length := congrArg p.getVert hplen.symm
            _ = v := p.getVert_length
        rw [h5]
        have hstep : split5.Adj (p.getVert 0) (p.getVert 1) :=
          p.adj_getVert_succ (by omega)
        rw [p.getVert_zero] at hstep
        exact hstep
    let I : Finset (Fin 5) := Finset.univ.filter (fun i => 2 ≤ (f i).val)
    have hIcard : I.card = 3 := by
      have h1 : I.card = (Finset.univ.filter (fun x : Fin 5 => 2 ≤ x.val)).card := by
        refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq; exact f.injective heq
        · intro x hx
          refine ⟨f.symm x, ?_, by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hx).2⟩
      rw [h1]
      decide
    have hmap : ∀ i ∈ I, i + 1 ∈ Iᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      intro hi1
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hi1).2
      have hadj := (hadj_cyc i).2
      omega
    have hle : I.card ≤ Iᶜ.card := by
      refine Finset.card_le_card_of_injOn (fun i => i + 1) hmap ?_
      intro a _ b _ hab
      exact add_right_cancel hab
    have hcomp : Iᶜ.card = 5 - I.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    omega
  · have h2mem : (2 : Fin 5) ∈ A ∨ (2 : Fin 5) ∈ B := by
      rw [← Finset.mem_union, hAB]; exact Finset.mem_univ _
    have h3mem : (3 : Fin 5) ∈ A ∨ (3 : Fin 5) ∈ B := by
      rw [← Finset.mem_union, hAB]; exact Finset.mem_univ _
    have h4mem : (4 : Fin 5) ∈ A ∨ (4 : Fin 5) ∈ B := by
      rw [← Finset.mem_union, hAB]; exact Finset.mem_univ _
    have hna23 : ¬ split5.Adj 2 3 := by simp [split5]
    have hna24 : ¬ split5.Adj 2 4 := by simp [split5]
    have hna34 : ¬ split5.Adj 3 4 := by simp [split5]
    rcases h2mem with h2A | h2B <;> rcases h3mem with h3A | h3B <;> rcases h4mem with h4A | h4B
    · exact hna23 ((hclq 2 3).mpr ⟨by decide, Or.inl ⟨h2A, h3A⟩⟩)
    · exact hna23 ((hclq 2 3).mpr ⟨by decide, Or.inl ⟨h2A, h3A⟩⟩)
    · exact hna24 ((hclq 2 4).mpr ⟨by decide, Or.inl ⟨h2A, h4A⟩⟩)
    · exact hna34 ((hclq 3 4).mpr ⟨by decide, Or.inr ⟨h3B, h4B⟩⟩)
    · exact hna34 ((hclq 3 4).mpr ⟨by decide, Or.inl ⟨h3A, h4A⟩⟩)
    · exact hna24 ((hclq 2 4).mpr ⟨by decide, Or.inr ⟨h2B, h4B⟩⟩)
    · exact hna23 ((hclq 2 3).mpr ⟨by decide, Or.inr ⟨h2B, h3B⟩⟩)
    · exact hna23 ((hclq 2 3).mpr ⟨by decide, Or.inr ⟨h2B, h3B⟩⟩)
  · have h01 : split5.Adj 0 1 := by simp [split5]
    have h02 : split5.Adj 0 2 := by simp [split5]
    have h12 : split5.Adj 1 2 := by simp [split5]
    have c01 := (hbip 0 1).mp h01
    have c02 := (hbip 0 2).mp h02
    have c12 := (hbip 1 2).mp h12
    tauto

/-! Refutation of claim_7 (Theorem 3.22: strict bound fails on edgeless graphs) -/

def empty2 : SimpleGraph (Fin 2) where
  Adj _ _ := False
  symm := ⟨fun _ _ h => h⟩
  loopless := ⟨fun _ h => h⟩

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hbot := h 2 (by omega) empty2
  have hmin : adjMinEig (by omega) empty2 = 0 := by
    obtain ⟨x, _, hx2⟩ := herm_exists_min_eigenvector (by omega)
      (empty2.isHermitian_adjMatrix ℝ)
    have hA0 : empty2.adjMatrix ℝ = 0 := by
      ext i j
      rw [SimpleGraph.adjMatrix_apply, Matrix.zero_apply]
      exact ite_eq_right_iff.mpr (fun hadj => hadj.elim)
    have h0 : dotProduct x (empty2.adjMatrix ℝ *ᵥ x) = 0 := by
      rw [hA0, Matrix.zero_mulVec, dotProduct_zero]
    unfold adjMinEig
    exact hx2.symm.trans h0
  have hedge : empty2.edgeFinset.card = 0 :=
    card_edgeFinset_zero_of_bot empty2 (fun _ _ hadj => hadj)
  have hclq : empty2.cliqueNum = 1 := by
    have heq : empty2 = ⊥ := by ext a b; simp [empty2]
    rw [heq]
    exact SimpleGraph.cliqueNum_bot (Fin 2)
  rw [hmin, hedge, hclq] at hbot
  norm_num at hbot

/-! Proof of claim_8 (Lemma 4.1: Moon-Moser clique ratio inequality) -/

lemma clique_common_neighbors_sum {n s : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ K ∈ G.cliqueFinset s,
      (Finset.univ.filter (fun v : Fin n => v ∉ K ∧ ∀ u ∈ K, G.Adj u v)).card =
    (s + 1) * (G.cliqueFinset (s + 1)).card := by
  let P : Finset (Finset (Fin n) × Fin n) :=
    (G.cliqueFinset s).biUnion (fun K =>
      (Finset.univ.filter (fun v : Fin n => v ∉ K ∧ ∀ u ∈ K, G.Adj u v)).image (fun v => (K, v)))
  let Q : Finset (Finset (Fin n) × Fin n) :=
    (G.cliqueFinset (s + 1)).biUnion (fun T => T.image (fun v => (T.erase v, v)))
  have hPQ : P = Q := by
    ext ⟨K, v⟩
    simp only [P, Q, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.mem_cliqueFinset_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨K', hK', v', ⟨hv'not, hv'adj⟩, rfl, rfl⟩
      refine ⟨insert v' K', ?_, v', Finset.mem_insert_self v' K', ?_, rfl⟩
      · rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.isClique_iff]
          intro a ha b hb hab
          rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · exact (hv'adj b hb).symm
          · exact hv'adj a ha
          · exact hK'.isClique ha hb hab
        · rw [Finset.card_insert_of_notMem hv'not, hK'.card_eq]
      · exact Finset.erase_insert hv'not
    · rintro ⟨T, hT, v', hv'T, rfl, rfl⟩
      refine ⟨T.erase v', ?_, v', ⟨Finset.notMem_erase v' T, ?_⟩, rfl, rfl⟩
      · rw [SimpleGraph.isNClique_iff]
        refine ⟨hT.isClique.subset (Finset.erase_subset v' T), ?_⟩
        rw [Finset.card_erase_of_mem hv'T, hT.card_eq]
        omega
      · intro u hu
        have huT : u ∈ T := Finset.mem_of_mem_erase hu
        have hne : u ≠ v' := Finset.ne_of_mem_erase hu
        exact hT.isClique huT hv'T hne
  have hPcard : P.card =
      ∑ K ∈ G.cliqueFinset s,
        (Finset.univ.filter (fun v : Fin n => v ∉ K ∧ ∀ u ∈ K, G.Adj u v)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun K _ => Finset.card_image_of_injective _ ?_
      intro a b h; exact (Prod.mk.inj h).2
    · intro K₁ _ K₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h2⟩ := hx2
      exact hne (Prod.mk.inj h2).1.symm
  have hQcard : Q.card = (s + 1) * (G.cliqueFinset (s + 1)).card := by
    rw [Finset.card_biUnion]
    · calc ∑ T ∈ G.cliqueFinset (s + 1), (T.image (fun v => (T.erase v, v))).card
          = ∑ T ∈ G.cliqueFinset (s + 1), (s + 1) := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
            exact (SimpleGraph.mem_cliqueFinset_iff.mp hT).card_eq
        _ = (s + 1) * (G.cliqueFinset (s + 1)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨v₁, hv₁, rfl⟩ := hx1
      obtain ⟨v₂, hv₂, h2⟩ := hx2
      obtain ⟨herase, rfl⟩ := Prod.mk.inj h2
      have : T₁ = T₂ := by
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, herase]
      exact hne this
  rw [← hPcard, hPQ, hQcard]

lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hsub : ∀ i j, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) :=
      fun i j => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

lemma moon_moser_step {n s : ℕ} (hs : 1 ≤ s) (G : SimpleGraph (Fin n))
    (hkt : 0 < (G.cliqueFinset (s + 1)).card) :
    (((s + 2 : ℕ) : ℝ) * ((G.cliqueFinset (s + 2)).card : ℝ)) /
        (((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ)) -
        (n : ℝ) / ((s + 1 : ℕ) : ℝ) ≥
      (((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ)) /
        ((s : ℝ) * ((G.cliqueFinset s).card : ℝ)) -
        (n : ℝ) / (s : ℝ) := by
  let d : Finset (Fin n) → ℕ :=
    fun K => (Finset.univ.filter (fun v : Fin n => v ∉ K ∧ ∀ u ∈ K, G.Adj u v)).card
  have hsum_d : ∑ K ∈ G.cliqueFinset s, d K = (s + 1) * (G.cliqueFinset (s + 1)).card :=
    clique_common_neighbors_sum G
  have hsum_d1 : ∑ T ∈ G.cliqueFinset (s + 1), d T = (s + 2) * (G.cliqueFinset (s + 2)).card :=
    clique_common_neighbors_sum G
  have hks_pos : 0 < (G.cliqueFinset s).card := by
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hkt
    have hTc := SimpleGraph.mem_cliqueFinset_iff.mp hT
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hTc.card_eq]; omega : 0 < T.card)
    refine Finset.card_pos.mpr ⟨T.erase v, SimpleGraph.mem_cliqueFinset_iff.mpr ?_⟩
    rw [SimpleGraph.isNClique_iff]
    exact ⟨hTc.isClique.subset (Finset.erase_subset v T), by rw [Finset.card_erase_of_mem hv, hTc.card_eq]; omega⟩
  let Lset : Finset ((Finset (Fin n) × Fin n) × Fin n) :=
    (G.cliqueFinset s).biUnion (fun K =>
      let N := Finset.univ.filter (fun v : Fin n => v ∉ K ∧ ∀ u ∈ K, G.Adj u v)
      N.biUnion (fun w => (N.erase w).image (fun v => ((K, w), v))))
  let Rset : Finset ((Finset (Fin n) × Fin n) × Fin n) :=
    (G.cliqueFinset (s + 1)).biUnion (fun T =>
      (Finset.univ.filter (fun v : Fin n => v ∉ T)).biUnion (fun v =>
        (T.filter (fun w => ∀ u ∈ T.erase w, G.Adj u v)).image (fun w => ((T.erase w, w), v))))
  have hLR : Lset = Rset := by
    ext ⟨⟨K, w⟩, v⟩
    simp only [Lset, Rset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase, SimpleGraph.mem_cliqueFinset_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨K', hK', w', ⟨hw'not, hw'adj⟩, v', ⟨hv'ne, hv'not, hv'adj⟩, ⟨rfl, rfl⟩, rfl⟩
      refine ⟨insert w' K', ?_, v', ?_, w', ⟨Finset.mem_insert_self w' K', ?_⟩,
        ⟨Finset.erase_insert hw'not, rfl⟩, rfl⟩
      · rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, by rw [Finset.card_insert_of_notMem hw'not, hK'.card_eq]⟩
        rw [SimpleGraph.isClique_iff]
        intro a ha b hb hab
        rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (hw'adj b hb).symm
        · exact hw'adj a ha
        · exact hK'.isClique ha hb hab
      · rw [Finset.mem_insert]
        push Not
        exact ⟨hv'ne, hv'not⟩
      · intro u ⟨hune, huins⟩
        rcases Finset.mem_insert.mp huins with rfl | huK
        · exact absurd rfl hune
        · exact hv'adj u huK
    · rintro ⟨T, hT, v', hv'notT, w', ⟨hw'T, hw'adj⟩, ⟨rfl, rfl⟩, rfl⟩
      refine ⟨T.erase w', ?_, w', ⟨Finset.notMem_erase w' T, ?_⟩, v', ⟨?_, ?_, ?_⟩,
        ⟨rfl, rfl⟩, rfl⟩
      · rw [SimpleGraph.isNClique_iff]
        exact ⟨hT.isClique.subset (Finset.erase_subset w' T),
          by rw [Finset.card_erase_of_mem hw'T, hT.card_eq]; omega⟩
      · intro u hu
        exact hT.isClique (Finset.mem_of_mem_erase hu) hw'T (Finset.ne_of_mem_erase hu)
      · intro heq; subst heq; exact hv'notT hw'T
      · intro hmem; exact hv'notT (Finset.mem_of_mem_erase hmem)
      · intro u hu
        exact hw'adj u (Finset.mem_erase.mp hu)
  have hLcard : Lset.card = ∑ K ∈ G.cliqueFinset s, d K * (d K - 1) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun K _ => ?_
      let N := Finset.univ.filter (fun v : Fin n => v ∉ K ∧ ∀ u ∈ K, G.Adj u v)
      rw [Finset.card_biUnion]
      · calc ∑ w ∈ N, ((N.erase w).image (fun v => ((K, w), v))).card
            = ∑ w ∈ N, (N.card - 1) := by
              refine Finset.sum_congr rfl fun w hw => ?_
              rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
                Finset.card_erase_of_mem hw]
          _ = d K * (d K - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1
        obtain ⟨_, _, h2⟩ := hx2
        exact hne (Prod.mk.inj (Prod.mk.inj h2).1).2.symm
    · intro K₁ _ K₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_biUnion] at hx1 hx2
      obtain ⟨_, _, hx1⟩ := hx1
      obtain ⟨_, _, hx2⟩ := hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h2⟩ := hx2
      exact hne (Prod.mk.inj (Prod.mk.inj h2).1).1.symm
  have hRcard_le : Rset.card ≤
      (n - (s + 1)) * (G.cliqueFinset (s + 1)).card + s * ((s + 2) * (G.cliqueFinset (s + 2)).card) := by
    rw [Finset.card_biUnion]
    · calc ∑ T ∈ G.cliqueFinset (s + 1),
            ((Finset.univ.filter (fun v : Fin n => v ∉ T)).biUnion (fun v =>
              (T.filter (fun w => ∀ u ∈ T.erase w, G.Adj u v)).image (fun w => ((T.erase w, w), v)))).card
          ≤ ∑ T ∈ G.cliqueFinset (s + 1),
            ((n - (s + 1)) + s * d T) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hTcard : T.card = s + 1 := (SimpleGraph.mem_cliqueFinset_iff.mp hT).card_eq
            have h1 : ((Finset.univ.filter (fun v : Fin n => v ∉ T)).biUnion (fun v =>
                (T.filter (fun w => ∀ u ∈ T.erase w, G.Adj u v)).image (fun w => ((T.erase w, w), v)))).card ≤
                ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ T),
                  (T.filter (fun w => ∀ u ∈ T.erase w, G.Adj u v)).card := by
              refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun v _ => ?_)
              exact Finset.card_image_le
            refine le_trans h1 ?_
            have hpoint : ∀ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ T),
                (T.filter (fun w => ∀ u ∈ T.erase w, G.Adj u v)).card ≤
                  1 + if (∀ u ∈ T, G.Adj u v) then s else 0 := by
              intro v _
              by_cases hall : ∀ u ∈ T, G.Adj u v
              · rw [if_pos hall]
                have hle : (T.filter (fun w => ∀ u ∈ T.erase w, G.Adj u v)).card ≤ T.card :=
                  Finset.card_filter_le _ _
                omega
              · rw [if_neg hall]
                push Not at hall
                obtain ⟨u₀, hu₀T, hna⟩ := hall
                have hsub : T.filter (fun w => ∀ u ∈ T.erase w, G.Adj u v) ⊆ {u₀} := by
                  intro w hw
                  rw [Finset.mem_singleton]
                  rw [Finset.mem_filter] at hw
                  by_contra hne
                  exact hna (hw.2 u₀ (Finset.mem_erase.mpr ⟨Ne.symm hne, hu₀T⟩))
                exact le_trans (Finset.card_le_card hsub) (by simp)
            refine le_trans (Finset.sum_le_sum hpoint) ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            have hnotT : (Finset.univ.filter (fun v : Fin n => v ∉ T)).card = n - (s + 1) := by
              have hcomp : Finset.univ.filter (fun v : Fin n => v ∉ T) = Tᶜ := by
                ext v; simp
              rw [hcomp, Finset.card_compl, Fintype.card_fin, hTcard]
            have hsum_if : ∑ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ T),
                (if (∀ u ∈ T, G.Adj u v) then s else 0) = s * d T := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
              congr 2
              ext v
              simp [Finset.mem_filter]
            rw [hnotT, hsum_if]
        _ = (n - (s + 1)) * (G.cliqueFinset (s + 1)).card + s * ((s + 2) * (G.cliqueFinset (s + 2)).card) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ (n - (s + 1)),
              ← Finset.mul_sum, hsum_d1]
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_biUnion] at hx1 hx2
      obtain ⟨_, _, hx1⟩ := hx1
      obtain ⟨_, _, hx2⟩ := hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨w₁, hw₁, rfl⟩ := hx1
      obtain ⟨w₂, hw₂, h2⟩ := hx2
      obtain ⟨hpair, _⟩ := Prod.mk.inj h2
      obtain ⟨herase, rfl⟩ := Prod.mk.inj hpair
      have hw₁T := (Finset.mem_filter.mp hw₁).1
      have hw₂T := (Finset.mem_filter.mp hw₂).1
      have : T₁ = T₂ := by rw [← Finset.insert_erase hw₁T, ← Finset.insert_erase hw₂T, herase]
      exact hne this
  have hmainN : ∑ K ∈ G.cliqueFinset s, d K * (d K - 1) ≤
      (n - (s + 1)) * (G.cliqueFinset (s + 1)).card + s * ((s + 2) * (G.cliqueFinset (s + 2)).card) := by
    rw [← hLcard, hLR]; exact hRcard_le
  have hcs : ((∑ K ∈ G.cliqueFinset s, (d K : ℝ)) ^ 2) ≤
      ((G.cliqueFinset s).card : ℝ) * ∑ K ∈ G.cliqueFinset s, (d K : ℝ) ^ 2 :=
    finset_sq_sum_le_card_mul_sum_sq (G.cliqueFinset s) (fun K => (d K : ℝ))
  have hdd : ∑ K ∈ G.cliqueFinset s, (d K : ℝ) ^ 2 - ∑ K ∈ G.cliqueFinset s, (d K : ℝ) =
      ((∑ K ∈ G.cliqueFinset s, d K * (d K - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    rcases eq_or_ne (d K) 0 with h0 | hne
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one]
      ring
  have hsn : s + 1 ≤ n := by
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hkt
    have hTc := SimpleGraph.mem_cliqueFinset_iff.mp hT
    have hle : T.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ T
    rw [hTc.card_eq] at hle
    exact hle
  have hmainR : ∑ K ∈ G.cliqueFinset s, (d K : ℝ) ^ 2 - ∑ K ∈ G.cliqueFinset s, (d K : ℝ) ≤
      ((n : ℝ) - ((s + 1 : ℕ) : ℝ)) * ((G.cliqueFinset (s + 1)).card : ℝ) +
        (s : ℝ) * (((s + 2 : ℕ) : ℝ) * ((G.cliqueFinset (s + 2)).card : ℝ)) := by
    rw [hdd]
    have hcast : ((∑ K ∈ G.cliqueFinset s, d K * (d K - 1) : ℕ) : ℝ) ≤
        (((n - (s + 1)) * (G.cliqueFinset (s + 1)).card +
          s * ((s + 2) * (G.cliqueFinset (s + 2)).card) : ℕ) : ℝ) := by
      exact_mod_cast hmainN
    push_cast [Nat.cast_sub hsn] at hcast ⊢
    exact hcast
  have hsum_dR : ∑ K ∈ G.cliqueFinset s, (d K : ℝ) =
      ((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ) := by
    exact_mod_cast hsum_d
  rw [hsum_dR] at hcs hmainR
  have hksR : (0 : ℝ) < ((G.cliqueFinset s).card : ℝ) := by exact_mod_cast hks_pos
  have hktR : (0 : ℝ) < ((G.cliqueFinset (s + 1)).card : ℝ) := by exact_mod_cast hkt
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs1R : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hcomb : (((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ)) ^ 2 ≤
      ((G.cliqueFinset s).card : ℝ) *
        ((n : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ) +
          (s : ℝ) * (((s + 2 : ℕ) : ℝ) * ((G.cliqueFinset (s + 2)).card : ℝ))) := by
    have h1 : ∑ K ∈ G.cliqueFinset s, (d K : ℝ) ^ 2 ≤
        (n : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ) +
          (s : ℝ) * (((s + 2 : ℕ) : ℝ) * ((G.cliqueFinset (s + 2)).card : ℝ)) := by
      linarith
    exact le_trans hcs (mul_le_mul_of_nonneg_left h1 hksR.le)
  rw [ge_iff_le, sub_le_sub_iff]
  have hden : (0 : ℝ) < (s : ℝ) * ((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset s).card : ℝ) *
      ((G.cliqueFinset (s + 1)).card : ℝ) := by positivity
  rw [← sub_nonneg]
  have hident :
      (((s + 2 : ℕ) : ℝ) * ((G.cliqueFinset (s + 2)).card : ℝ)) /
          (((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ)) +
        (n : ℝ) / (s : ℝ) -
      ((((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ)) /
          ((s : ℝ) * ((G.cliqueFinset s).card : ℝ)) +
        (n : ℝ) / ((s + 1 : ℕ) : ℝ)) =
      (((G.cliqueFinset s).card : ℝ) *
        ((n : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ) +
          (s : ℝ) * (((s + 2 : ℕ) : ℝ) * ((G.cliqueFinset (s + 2)).card : ℝ))) -
        (((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset (s + 1)).card : ℝ)) ^ 2) /
      ((s : ℝ) * ((s + 1 : ℕ) : ℝ) * ((G.cliqueFinset s).card : ℝ) *
        ((G.cliqueFinset (s + 1)).card : ℝ)) := by
    have hsne : (s : ℝ) ≠ 0 := hsR.ne'
    have hs1ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := hs1R.ne'
    have hksne : ((G.cliqueFinset s).card : ℝ) ≠ 0 := hksR.ne'
    have hktne : ((G.cliqueFinset (s + 1)).card : ℝ) ≠ 0 := hktR.ne'
    field_simp
    push_cast
    ring
  rw [hident]
  exact div_nonneg (sub_nonneg.mpr hcomb) hden.le

theorem prove_claim_8 : claim_8 := by
  intro n s t hs hst htn G hkt
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hsm : s = m
    · subst hsm
      exact moon_moser_step hs G hkt
    · have hsm_lt : s < m := by omega
      have hkm : 0 < (G.cliqueFinset m).card := by
        obtain ⟨T, hT⟩ := Finset.card_pos.mp hkt
        have hTc := SimpleGraph.mem_cliqueFinset_iff.mp hT
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hTc.card_eq]; omega : 0 < T.card)
        refine Finset.card_pos.mpr ⟨T.erase v, SimpleGraph.mem_cliqueFinset_iff.mpr ?_⟩
        rw [SimpleGraph.isNClique_iff]
        exact ⟨hTc.isClique.subset (Finset.erase_subset v T),
          by rw [Finset.card_erase_of_mem hv, hTc.card_eq]; omega⟩
      have hstep1 := ih hsm_lt (by omega) hkm
      have hstep2 := moon_moser_step (by omega : 1 ≤ m) G hkt
      exact le_trans hstep1 hstep2

/-! Refutation of claim_9 (Lemma 4.3: exponent sign error) -/

def bip23 : SimpleGraph (Fin 2 ⊕ Fin 3) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨by intro u v h; tauto⟩
  loopless := ⟨by intro u h; rcases u with a | b <;> simp at h⟩

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have hlog3_ge : 1 ≤ Real.log (3 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    have := Real.exp_one_lt_d9
    linarith
  have hlog3_le : Real.log (3 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) / 2 + 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)]
    have he := Real.exp_one_gt_d9
    have hexp3 : (3 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; norm_num
      rw [hsq]
      have : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
        exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith [show (2.7 : ℝ) ^ 3 = 19.683 by norm_num]
    have hpos : 0 ≤ Real.exp (3 / 2 : ℝ) := (Real.exp_pos _).le
    have hle : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by nlinarith
    have h32 : (1 / 2 : ℝ) * (2 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
    rw [h32]
    exact hle
  have hcard : (bip23.edgeFinset.card : ℝ) ≥ (1 / 2 : ℝ) * (2 : ℝ) * (3 : ℝ) := by
    have h2 : (2 * bip23.edgeFinset.card : ℝ) =
        ∑ u : Fin 2 ⊕ Fin 3, (bip23.degree u : ℝ) := by
      exact_mod_cast (SimpleGraph.sum_degrees_eq_twice_card_edges bip23).symm
    have hsum : ∑ u : Fin 2 ⊕ Fin 3, (bip23.degree u : ℝ) = 12 := by
      simp_rw [SimpleGraph.degree_eq_sum_if_adj]
      simp [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, bip23]
      norm_num
    linarith
  have hmain := h (1 / 2) 1 3 2 (by norm_num) (by norm_num)
    (by simpa using hlog3_ge) (by simpa using hlog3_le)
    bip23 (fun _ _ hadj => hadj) hcard
  obtain ⟨S, T, _, _, hT⟩ := hmain
  have hTle : (T.card : ℝ) ≤ 3 := by
    have : T.card ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ T
    exact_mod_cast this
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := by
    exact Real.log_neg (by norm_num) (by norm_num)
  have hexp_gt : (1 : ℝ) < 1 - 1 * Real.log (1 / 2 : ℝ) / 2 := by linarith
  have hpow_gt : (3 : ℝ) < (3 : ℝ) ^ (1 - 1 * Real.log (1 / 2 : ℝ) / 2) := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ < (3 : ℝ) ^ (1 - 1 * Real.log (1 / 2 : ℝ) / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_gt
  linarith

/-! Proof of claim_10 (Theorem 4.9: Bollobas-Nikiforov partition inequality) -/

theorem prove_claim_10 : claim_10 := by
  intro n hn G V₁ V₂ hV₁ hV₂ hdisj hunion
  have hc1_pos : (0 : ℝ) < (V₁.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hV₁
  have hc2_pos : (0 : ℝ) < (V₂.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hV₂
  have hn_eq : V₁.card + V₂.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hnR : (V₁.card : ℝ) + (V₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let a : ℝ := (V₂.card : ℝ)
  let b : ℝ := -(V₁.card : ℝ)
  let x : Fin n → ℝ := fun v => if v ∈ V₁ then a else b
  have hmem_iff : ∀ v : Fin n, v ∉ V₁ ↔ v ∈ V₂ := by
    intro v
    constructor
    · intro hv1
      have hv := Finset.mem_univ v
      rw [← hunion, Finset.mem_union] at hv
      exact hv.resolve_left hv1
    · intro hv2 hv1
      exact Finset.disjoint_left.mp hdisj hv1 hv2
  have hxx : dotProduct x x = (V₁.card : ℝ) * (V₂.card : ℝ) * (n : ℝ) := by
    simp only [dotProduct]
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ v ∈ V₁, x v * x v = (V₁.card : ℝ) * a ^ 2 := by
      calc ∑ v ∈ V₁, x v * x v = ∑ _v ∈ V₁, a ^ 2 := by
            refine Finset.sum_congr rfl fun v hv => by simp [x, hv, sq]
        _ = (V₁.card : ℝ) * a ^ 2 := by simp
    have hs2 : ∑ v ∈ V₂, x v * x v = (V₂.card : ℝ) * b ^ 2 := by
      calc ∑ v ∈ V₂, x v * x v = ∑ _v ∈ V₂, b ^ 2 := by
            refine Finset.sum_congr rfl fun v hv => by
              have hv1 : v ∉ V₁ := (hmem_iff v).mpr hv
              simp [x, hv1, sq]
        _ = (V₂.card : ℝ) * b ^ 2 := by simp
    rw [hs1, hs2, ← hnR]
    dsimp [a, b]
    ring
  let e11 : ℝ := ∑ u ∈ V₁, ∑ v ∈ V₁, if G.Adj u v then (1 : ℝ) else 0
  let e22 : ℝ := ∑ u ∈ V₂, ∑ v ∈ V₂, if G.Adj u v then (1 : ℝ) else 0
  let e12 : ℝ := ∑ u ∈ V₁, ∑ v ∈ V₂, if G.Adj u v then (1 : ℝ) else 0
  let e21 : ℝ := ∑ u ∈ V₂, ∑ v ∈ V₁, if G.Adj u v then (1 : ℝ) else 0
  have he11_eq : e11 = 2 * (inducedEdgeCount G V₁ : ℝ) := (induced_edge_count_twice G V₁).symm
  have he22_eq : e22 = 2 * (inducedEdgeCount G V₂ : ℝ) := (induced_edge_count_twice G V₂).symm
  have htot : e11 + e12 + e21 + e22 = 2 * (G.edgeFinset.card : ℝ) := by
    rw [← induced_edge_count_univ, induced_edge_count_twice]
    rw [← hunion, Finset.sum_union hdisj]
    have hsplit : ∀ S : Finset (Fin n),
        ∑ u ∈ S, ∑ v ∈ V₁ ∪ V₂, (if G.Adj u v then (1 : ℝ) else 0) =
        (∑ u ∈ S, ∑ v ∈ V₁, if G.Adj u v then (1 : ℝ) else 0) +
        (∑ u ∈ S, ∑ v ∈ V₂, if G.Adj u v then (1 : ℝ) else 0) := by
      intro S
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_union hdisj
    rw [hsplit V₁, hsplit V₂]
    dsimp [e11, e12, e21, e22]
    ring
  have hxAx : dotProduct x (G.adjMatrix ℝ *ᵥ x) =
      a ^ 2 * e11 + a * b * e12 + b * a * e21 + b ^ 2 * e22 := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
    rw [← hunion, Finset.sum_union hdisj]
    have hsplit : ∀ S : Finset (Fin n),
        ∑ u ∈ S, x u * ∑ v ∈ V₁ ∪ V₂, (if G.Adj u v then (1 : ℝ) else 0) * x v =
        (∑ u ∈ S, ∑ v ∈ V₁, x u * x v * (if G.Adj u v then (1 : ℝ) else 0)) +
        (∑ u ∈ S, ∑ v ∈ V₂, x u * x v * (if G.Adj u v then (1 : ℝ) else 0)) := by
      intro S
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit V₁, hsplit V₂]
    have s11 : ∑ u ∈ V₁, ∑ v ∈ V₁, x u * x v * (if G.Adj u v then (1 : ℝ) else 0) = a ^ 2 * e11 := by
      dsimp [e11]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by simp [x, hu, hv, sq]
    have s12 : ∑ u ∈ V₁, ∑ v ∈ V₂, x u * x v * (if G.Adj u v then (1 : ℝ) else 0) = a * b * e12 := by
      dsimp [e12]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by
        have hv1 : v ∉ V₁ := (hmem_iff v).mpr hv
        simp [x, hu, hv1]
    have s21 : ∑ u ∈ V₂, ∑ v ∈ V₁, x u * x v * (if G.Adj u v then (1 : ℝ) else 0) = b * a * e21 := by
      dsimp [e21]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by
        have hu1 : u ∉ V₁ := (hmem_iff u).mpr hu
        simp [x, hu1, hv]
    have s22 : ∑ u ∈ V₂, ∑ v ∈ V₂, x u * x v * (if G.Adj u v then (1 : ℝ) else 0) = b ^ 2 * e22 := by
      dsimp [e22]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by
        have hu1 : u ∉ V₁ := (hmem_iff u).mpr hu
        have hv1 : v ∉ V₁ := (hmem_iff v).mpr hv
        simp [x, hu1, hv1, sq]
    rw [s11, s12, s21, s22]
    ring
  have hray := herm_min_le_rayleigh hn (G.isHermitian_adjMatrix ℝ) x
  rw [hxx, hxAx] at hray
  have hdiv : (a ^ 2 * e11 + a * b * e12 + b * a * e21 + b ^ 2 * e22) /
      ((V₁.card : ℝ) * (V₂.card : ℝ) * (n : ℝ)) =
      (2 * (inducedEdgeCount G V₁ : ℝ)) / (V₁.card : ℝ) +
      (2 * (inducedEdgeCount G V₂ : ℝ)) / (V₂.card : ℝ) -
      (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ) := by
    have hnum : a ^ 2 * e11 + a * b * e12 + b * a * e21 + b ^ 2 * e22 =
        (V₂.card : ℝ) * (n : ℝ) * e11 + (V₁.card : ℝ) * (n : ℝ) * e22 -
        (V₁.card : ℝ) * (V₂.card : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
      rw [← htot, ← hnR]
      dsimp [a, b]
      ring
    rw [hnum, he11_eq, he22_eq]
    have h1ne : (V₁.card : ℝ) ≠ 0 := hc1_pos.ne'
    have h2ne : (V₂.card : ℝ) ≠ 0 := hc2_pos.ne'
    have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hpos_den : (0 : ℝ) < (V₁.card : ℝ) * (V₂.card : ℝ) * (n : ℝ) := by positivity
  unfold adjMinEig
  rw [← hdiv, le_div_iff₀ hpos_den]
  exact hray

end Audit.A2765
