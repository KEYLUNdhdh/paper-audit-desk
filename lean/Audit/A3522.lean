import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522

open scoped BigOperators Matrix
open Classical

/-!
Formalisation of Jiang, Tidor, Yao, Zhang, Zhao (2021), arXiv:1907.12466v5:
Equiangular lines with a fixed angle.
-/

-- ============================================================================
-- Shared Definitions
-- ============================================================================

/-- A family of N unit vectors in R^d with pairwise inner products +- alpha. -/
def IsEquiangularVecs {d N : ℕ} (α : ℝ) (v : Fin N → Fin d → ℝ) : Prop :=
  (∀ i, v i ⬝ᵥ v i = 1) ∧ ∀ i j, i ≠ j → |v i ⬝ᵥ v j| = α

/-- Existence of N equiangular lines in R^d with common angle arccos alpha. -/
def HasEquiangularLines (d : ℕ) (α : ℝ) (N : ℕ) : Prop :=
  ∃ v : Fin N → Fin d → ℝ, IsEquiangularVecs α v

/-- Maximum number N_alpha(d) of equiangular lines in R^d with angle arccos alpha. -/
noncomputable def maxEquiangular (d : ℕ) (α : ℝ) : ℕ :=
  sSup {N : ℕ | HasEquiangularLines d α N}

/-- Associated graph of unit vectors: edge ij iff inner product is -alpha. -/
def assocGraph {d N : ℕ} (α : ℝ) (v : Fin N → Fin d → ℝ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ v i ⬝ᵥ v j = -α
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adjMatrix_isHermitian {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

/-- The eigenvalues of the adjacency matrix of G in nonincreasing order. -/
noncomputable def graphEigenvalues {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fin (Fintype.card V) → ℝ :=
  (adjMatrix_isHermitian G).eigenvalues₀

/-- Spectral radius lambda_1(G) of the adjacency matrix of G (0 for empty graph). -/
noncomputable def graphSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  if h : 0 < Fintype.card V then graphEigenvalues G ⟨0, h⟩ else 0

/-- Multiplicity of mu as an eigenvalue of G. -/
noncomputable def graphEigMult {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (Fintype.card V) => graphEigenvalues G i = μ)).card

/-- There exists a k-vertex simple graph with spectral radius exactly lam. -/
def HasGraphWithSpectralRadius (lam : ℝ) (k : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin k), graphSpectralRadius G = lam

/-- Spectral radius order k(lam) in N union {infty} (Definition 1.1). -/
noncomputable def spectralRadiusOrder (lam : ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ HasGraphWithSpectralRadius lam m}

/-- The r-neighborhood vertex set of v in G using extended graph distance edist. -/
def rBall {V : Type*} (G : SimpleGraph V) (r : ℕ) (v : V) : Set V :=
  {u | G.edist v u ≤ (r : ℕ∞)}

/-- An r-net of G: every vertex has graph distance at most r to some vertex in S. -/
def IsRNet {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.edist v u ≤ (r : ℕ∞)

/-- The set C_X(A) of vertices outside X adjacent to all of A and none of X \ A (Definition 5.2). -/
noncomputable def C_X {V : Type*} [Fintype V] (G : SimpleGraph V) (X A : Finset V) : Finset V :=
  Finset.univ.filter (fun v =>
    v ∉ X ∧ (∀ x ∈ A, G.Adj v x) ∧ (∀ x ∈ X \ A, ¬ G.Adj v x))

theorem mem_C_X {V : Type*} [Fintype V] {G : SimpleGraph V} {X A : Finset V} {v : V} :
    v ∈ C_X G X A ↔ v ∉ X ∧ (∀ x ∈ A, G.Adj v x) ∧ (∀ x ∈ X, x ∉ A → ¬ G.Adj v x) := by
  simp only [C_X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x hx hna => h3 x ⟨hx, hna⟩⟩,
         fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x ⟨hx, hna⟩ => h3 x hx hna⟩⟩

-- ============================================================================
-- Claims
-- ============================================================================

/-- Theorem 1.2 (Main theorem). -/
def claim_1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    let lam := (1 - α) / (2 * α)
    let k := spectralRadiusOrder lam
    (∀ k₀ : ℕ, k = (k₀ : ℕ∞) →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ < d →
        maxEquiangular d α = (k₀ * (d - 1)) / (k₀ - 1)) ∧
    (k = ⊤ →
      ∀ ε : ℝ, 0 < ε →
        ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
          |(maxEquiangular d α : ℝ) - (d : ℝ)| ≤ ε * (d : ℝ))

/-- Corollary 1.3. -/
def claim_2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ < d →
      maxEquiangular d (1 / (2 * (k : ℝ) - 1)) = (k * (d - 1)) / (k - 1)

/-- Theorem 2.1 (Switching to a bounded degree graph). -/
def claim_3 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∃ Δ : ℕ, ∀ d N : ℕ, ∀ v : Fin N → Fin d → ℝ,
      IsEquiangularVecs α v →
        ∃ s : Fin N → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
          ∀ i : Fin N,
            (Finset.univ.filter (fun j => j ≠ i ∧ (s i • v i) ⬝ᵥ (s j • v j) = -α)).card ≤ Δ

/-- Theorem 2.2 (Sublinear j-th eigenvalue multiplicity). -/
def claim_4 : Prop :=
  ∀ (j : ℕ) (_ : 1 ≤ j) (Δ : ℕ),
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (_ : 3 ≤ n) (_ : j ≤ n),
        ∀ G : SimpleGraph (Fin n), G.Connected → (∀ v : Fin n, G.degree v ≤ Δ) →
          (graphEigMult G (graphEigenvalues G ⟨j - 1, by rw [Fintype.card_fin]; omega⟩) : ℝ) ≤
            C * (n : ℝ) / Real.log (Real.log (n : ℝ))

/-- Lemma 3.1 (Gram matrix spectral characterization). -/
def claim_5 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ d N : ℕ,
    let lam := (1 - α) / (2 * α)
    HasEquiangularLines d α N ↔
      ∃ G : SimpleGraph (Fin N),
        let M : Matrix (Fin N) (Fin N) ℝ :=
          lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ +
            (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))
        M.PosSemidef ∧ M.rank ≤ d

/-- Proposition 3.2 (Lower bounds on N_alpha(d)). -/
def claim_6 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    let lam := (1 - α) / (2 * α)
    ∀ d : ℕ, 1 ≤ d →
      d ≤ maxEquiangular d α ∧
      ∀ k₀ : ℕ, spectralRadiusOrder lam = (k₀ : ℕ∞) →
        (k₀ * (d - 1)) / (k₀ - 1) ≤ maxEquiangular d α

/-- Lemma 4.2 (Small r-net in a connected graph). -/
def claim_7 : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
    ∀ G : SimpleGraph (Fin n), G.Connected →
      ∃ S : Finset (Fin n), IsRNet G r S ∧ S.card ≤ ⌈(n : ℝ) / ((r : ℝ) + 1)⌉₊

/-- Lemma 4.3 (Deleting an r-net decreases spectral radius). -/
def claim_8 : Prop :=
  ∀ n r : ℕ, 1 ≤ r →
    ∀ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), IsRNet G r S →
        let V_H : Set (Fin n) := {v | v ∉ S}
        V_H.Nonempty →
          graphSpectralRadius (G.induce V_H) ^ (2 * r) ≤ graphSpectralRadius G ^ (2 * r) - 1

/-- Lemma 4.4 (Global eigenvalue power sum vs local r-neighborhoods). -/
def claim_9 : Prop :=
  ∀ n r : ℕ, 1 ≤ r →
    ∀ G : SimpleGraph (Fin n),
      ∑ i : Fin (Fintype.card (Fin n)), graphEigenvalues G i ^ (2 * r) ≤
        ∑ v : Fin n, graphSpectralRadius (G.induce (rBall G r v)) ^ (2 * r)

/-- Lemma 5.1 (Bounded clique size). -/
def claim_10 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∀ d N : ℕ, ∀ v : Fin N → Fin d → ℝ,
      IsEquiangularVecs α v →
        ∀ K : Finset (Fin N), (assocGraph α v).IsClique (K : Set (Fin N)) →
          (K.card : ℝ) ≤ α⁻¹ + 1

/-- Lemma 5.3 (Neighborhood structure of a large independent set). -/
def claim_11 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    let lam := (1 - α) / (2 * α)
    ∃ M₁ M₂ : ℕ, 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
      ∀ d N : ℕ, ∀ v : Fin N → Fin d → ℝ,
        IsEquiangularVecs α v →
          let G := assocGraph α v
          ∀ X : Finset (Fin N), G.IsIndepSet (X : Set (Fin N)) → M₁ ≤ X.card →
            (∀ u ∈ C_X G X ∅,
              ((C_X G X ∅).filter (fun w => G.Adj u w)).card ≤ ⌈lam ^ 2⌉₊) ∧
            (∀ Y : Finset (Fin N), Y.Nonempty → Y ⊂ X →
              (C_X G X Y).card ≤ M₂)

-- ============================================================================
-- Section 1: Core Spectral Theory Helpers for Symmetric Matrices and Graphs
-- ============================================================================

/-- Expand quadratic form x^T A^m x in the eigenvector basis of a real symmetric matrix A. -/
theorem hermitian_pow_quad_eq_sum {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (m : ℕ) (x : V → ℝ) :
    x ⬝ᵥ ((A ^ m) *ᵥ x) =
      ∑ i : V, hA.eigenvalues i ^ m * (⇑(hA.eigenvectorBasis i) ⬝ᵥ x) ^ 2 := by
  let b := hA.eigenvectorBasis
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hx_repr : x = ∑ i : V, (⇑(b i) ⬝ᵥ x) • ⇑(b i) := by
    have hr := b.sum_repr xE
    have hcoeff : ∀ i : V, b.repr xE i = ⇑(b i) ⬝ᵥ x := by
      intro i
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [xE, dotProduct_comm]
    ext v
    have hv := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp v) hr
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hcoeff] at hv
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hv.symm
  have hpow_eig : ∀ (k : ℕ) (i : V), (A ^ k) *ᵥ ⇑(b i) = (hA.eigenvalues i ^ k) • ⇑(b i) := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis,
          smul_smul, pow_succ]
  have hAx : (A ^ m) *ᵥ x = ∑ i : V, (hA.eigenvalues i ^ m * (⇑(b i) ⬝ᵥ x)) • ⇑(b i) := by
    conv_lhs => rw [hx_repr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mulVec_smul, hpow_eig m i, smul_smul, mul_comm]
  have horth : ∀ i j : V, ⇑(b i) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    have h1 := b.orthonormal.2
    have h2 := b.orthonormal.1
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hn : ‖b i‖ = 1 := h2 i
      have hsq : inner ℝ (b i) (b i) = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
    · rw [if_neg hij]
      have ho : inner ℝ (b i) (b j) = 0 := h1 hij
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
      exact ho
  rw [hAx, dotProduct_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x ⇑(b i)]
  ring

theorem hermitian_norm_sq_eq_sum {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ x = ∑ i : V, (⇑(hA.eigenvectorBasis i) ⬝ᵥ x) ^ 2 := by
  have h := hermitian_pow_quad_eq_sum hA 0 x
  simpa using h

theorem hermitian_quad_eq_sum {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i : V, hA.eigenvalues i * (⇑(hA.eigenvectorBasis i) ⬝ᵥ x) ^ 2 := by
  have h := hermitian_pow_quad_eq_sum hA 1 x
  simpa using h

theorem hermitian_quad_le_max_eig {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (M : ℝ) (hM : ∀ i : V, hA.eigenvalues i ≤ M) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
  rw [hermitian_quad_eq_sum hA x, hermitian_norm_sq_eq_sum hA x, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _))

theorem graphEigenvalues_le_spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    graphEigenvalues G i ≤ graphSpectralRadius G := by
  have hpos : 0 < Fintype.card V := Fin.pos i
  simp only [graphSpectralRadius, hpos, dif_pos]
  exact (adjMatrix_isHermitian G).eigenvalues₀_antitone (show (⟨0, hpos⟩ : Fin (Fintype.card V)) ≤ i from Nat.zero_le i.val)

theorem graph_eig_le_spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    (adjMatrix_isHermitian G).eigenvalues i ≤ graphSpectralRadius G := by
  exact graphEigenvalues_le_spectralRadius G _

theorem graph_rayleigh_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ graphSpectralRadius G * (x ⬝ᵥ x) := by
  convert hermitian_quad_le_max_eig (adjMatrix_isHermitian G) (graphSpectralRadius G)
    (graph_eig_le_spectralRadius G) x

theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

theorem graph_exists_unit_top_eigenvector_aux {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ G.adjMatrix ℝ *ᵥ u = graphSpectralRadius G • u := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  set hA := adjMatrix_isHermitian G
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  set i0 : V := e ⟨0, hcard⟩
  have heig0 : hA.eigenvalues i0 = graphSpectralRadius G := by
    simp [graphSpectralRadius, hcard, graphEigenvalues, Matrix.IsHermitian.eigenvalues, i0, e]
  refine ⟨⇑(hA.eigenvectorBasis i0), ?_, ?_⟩
  · have hn : ‖hA.eigenvectorBasis i0‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i0
    have hsq : inner ℝ (hA.eigenvectorBasis i0) (hA.eigenvectorBasis i0) = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  · rw [← heig0]; exact hA.mulVec_eigenvectorBasis i0

theorem graph_exists_unit_top_eigenvector {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ G.adjMatrix ℝ *ᵥ u = graphSpectralRadius G • u := by
  obtain ⟨u, h1, h2⟩ := graph_exists_unit_top_eigenvector_aux G
  exact ⟨u, h1, by convert h2⟩

theorem adj_edist_le_one {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v ≤ 1 := by
  simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

theorem hom_edist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (u v : V) : H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · rw [h]; exact le_top
  · have hreach : G.Reachable u v := SimpleGraph.edist_ne_top_iff_reachable.mp h
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have h1 : H.edist (f u) (f v) ≤ ((p.map f).length : ℕ∞) := SimpleGraph.edist_le (p.map f)
    rw [SimpleGraph.Walk.length_map, hp, hreach.coe_dist_eq_edist] at h1
    exact h1

theorem graph_abs_eig_le_spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    |(adjMatrix_isHermitian G).eigenvalues i| ≤ graphSpectralRadius G := by
  set hA := adjMatrix_isHermitian G
  set u : V → ℝ := ⇑(hA.eigenvectorBasis i)
  have hu_norm : u ⬝ᵥ u = 1 := by
    have hn : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hsq : inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have heig : hA.eigenvalues i = u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
    rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
  set v : V → ℝ := fun x => |u x|
  have hv_norm : v ⬝ᵥ v = 1 := by
    have : v ⬝ᵥ v = u ⬝ᵥ u := by
      simp only [dotProduct, v]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← sq, ← sq, sq_abs]
    rw [this, hu_norm]
  have habs : |u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u)| ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    simp only [SimpleGraph.dotProduct_mulVec_adjMatrix]
    calc |∑ x : V, ∑ y : V, if G.Adj x y then u x * u y else 0|
        ≤ ∑ x : V, |∑ y : V, if G.Adj x y then u x * u y else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : V, ∑ y : V, |if G.Adj x y then u x * u y else 0| :=
          Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ x : V, ∑ y : V, if G.Adj x y then v x * v y else 0 := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          split_ifs <;> simp [v, abs_mul]
  calc |hA.eigenvalues i|
      = |u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u)| := by rw [heig]
    _ ≤ v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := habs
    _ ≤ graphSpectralRadius G * (v ⬝ᵥ v) := graph_rayleigh_le G v
    _ = graphSpectralRadius G := by rw [hv_norm, mul_one]

theorem graph_abs_eig₀_le_spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : |graphEigenvalues G i| ≤ graphSpectralRadius G := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have h := graph_abs_eig_le_spectralRadius G (e i)
  simpa [graphEigenvalues, Matrix.IsHermitian.eigenvalues, e] using h

theorem graphSpectralRadius_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ graphSpectralRadius G := by
  by_cases h : 0 < Fintype.card V
  · haveI : Nonempty V := Fintype.card_pos_iff.mp h
    obtain ⟨v⟩ := ‹Nonempty V›
    exact le_trans (abs_nonneg _) (graph_abs_eig_le_spectralRadius G v)
  · simp [graphSpectralRadius, h]

theorem graph_even_pow_rayleigh_le_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (x : V → ℝ) :
    x ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ x) ≤ graphSpectralRadius G ^ (2 * r) * (x ⬝ᵥ x) := by
  set hA := adjMatrix_isHermitian G
  rw [hermitian_pow_quad_eq_sum hA (2 * r) x, hermitian_norm_sq_eq_sum hA x, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : |hA.eigenvalues i| ≤ graphSpectralRadius G := graph_abs_eig_le_spectralRadius G i
  have h2 : (hA.eigenvalues i) ^ (2 * r) = |hA.eigenvalues i| ^ (2 * r) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [h2]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 (2 * r)

theorem graph_even_pow_rayleigh_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (x : V → ℝ) :
    x ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ x) ≤ graphSpectralRadius G ^ (2 * r) * (x ⬝ᵥ x) := by
  convert graph_even_pow_rayleigh_le_aux G r x

theorem graph_trace_pow_eq_sum_eig {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    (G.adjMatrix ℝ ^ m).trace = ∑ i : Fin (Fintype.card V), graphEigenvalues G i ^ m := by
  set hA := adjMatrix_isHermitian G
  have hpow : G.adjMatrix ℝ ^ m =
      (hA.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (fun i => hA.eigenvalues i ^ m) *
        star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
    induction m with
    | zero =>
      simp [Unitary.coe_mul_star_self]
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs =>
        arg 2
        rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have hstar : star (hA.eigenvectorUnitary : Matrix V V ℝ) * (hA.eigenvectorUnitary : Matrix V V ℝ) = 1 :=
        Unitary.coe_star_mul_self _
      calc (hA.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) *
              star (hA.eigenvectorUnitary : Matrix V V ℝ) *
              ((hA.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
                star (hA.eigenvectorUnitary : Matrix V V ℝ))
          = (hA.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) *
              (star (hA.eigenvectorUnitary : Matrix V V ℝ) * (hA.eigenvectorUnitary : Matrix V V ℝ)) *
              Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
              star (hA.eigenvectorUnitary : Matrix V V ℝ) := by simp only [Matrix.mul_assoc]
        _ = (hA.eigenvectorUnitary : Matrix V V ℝ) *
              (Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * Matrix.diagonal (fun i => hA.eigenvalues i)) *
              star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
            rw [hstar, mul_one]; simp [Matrix.mul_assoc, Function.comp]
        _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [← pow_succ]
  rw [hpow, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
  simp [graphEigenvalues, Matrix.IsHermitian.eigenvalues, e]

theorem graphSpectralRadius_le_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    graphSpectralRadius G ≤ (Δ : ℝ) := by
  by_cases hcard : 0 < Fintype.card V
  · set hA := adjMatrix_isHermitian G
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    set i0 : V := e ⟨0, hcard⟩
    have heig0 : hA.eigenvalues i0 = graphSpectralRadius G := by
      simp [graphSpectralRadius, hcard, graphEigenvalues, Matrix.IsHermitian.eigenvalues, i0, e]
    set u : V → ℝ := ⇑(hA.eigenvectorBasis i0)
    have hu_norm : u ⬝ᵥ u = 1 := by
      have hn : ‖hA.eigenvectorBasis i0‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i0
      have hsq : inner ℝ (hA.eigenvectorBasis i0) (hA.eigenvectorBasis i0) = 1 := by
        rw [real_inner_self_eq_norm_sq, hn, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
    have hval : graphSpectralRadius G = u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
      rw [← heig0, hA.mulVec_eigenvectorBasis i0, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
    rw [hval, SimpleGraph.dotProduct_mulVec_adjMatrix]
    calc ∑ x : V, ∑ y : V, (if G.Adj x y then u x * u y else 0)
        ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then (u x ^ 2 + u y ^ 2) / 2 else 0) := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
          split_ifs
          · nlinarith [sq_nonneg (u x - u y)]
          · exact le_rfl
      _ = (∑ x : V, (G.degree x : ℝ) * u x ^ 2) := by
          have hsplit : ∀ x y : V,
              (if G.Adj x y then (u x ^ 2 + u y ^ 2) / 2 else 0) =
              (if G.Adj x y then u x ^ 2 / 2 else 0) + (if G.Adj x y then u y ^ 2 / 2 else 0) := by
            intro x y; split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          have h1 : ∑ x : V, ∑ y : V, (if G.Adj x y then u x ^ 2 / 2 else 0) =
              ∑ x : V, (G.degree x : ℝ) * (u x ^ 2 / 2) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hdeg : (Finset.univ.filter (fun y => G.Adj x y)).card = G.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
            exact_mod_cast hdeg
          have h2 : ∑ x : V, ∑ y : V, (if G.Adj x y then u y ^ 2 / 2 else 0) =
              ∑ y : V, (G.degree y : ℝ) * (u y ^ 2 / 2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hdeg : (Finset.univ.filter (fun x => G.Adj x y)).card = G.degree y := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
            exact_mod_cast hdeg
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ ∑ x : V, (Δ : ℝ) * u x ^ 2 := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ x) (sq_nonneg _)
      _ = (Δ : ℝ) * (u ⬝ᵥ u) := by
          rw [← Finset.mul_sum]; simp [dotProduct, sq]
      _ = (Δ : ℝ) := by rw [hu_norm, mul_one]
  · simp [graphSpectralRadius, hcard]

/-- Symmetric matrix PSD kernel characterization: x^T M x = 0 iff M x = 0. -/
theorem posSemidef_quad_eq_zero_iff {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = 0 ↔ M *ᵥ x = 0 := by
  constructor
  · intro h0
    set hH := hM.isHermitian
    rw [hermitian_quad_eq_sum hH x] at h0
    have hnn : ∀ i ∈ (Finset.univ : Finset V),
        0 ≤ hH.eigenvalues i * (⇑(hH.eigenvectorBasis i) ⬝ᵥ x) ^ 2 :=
      fun i _ => mul_nonneg (hM.eigenvalues_nonneg i) (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
    have hcoeff : ∀ i : V, hH.eigenvalues i * (⇑(hH.eigenvectorBasis i) ⬝ᵥ x) = 0 := by
      intro i
      have hi := hall i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h1 | h2
      · rw [h1, zero_mul]
      · rw [sq_eq_zero_iff.mp h2, mul_zero]
    let b := hH.eigenvectorBasis
    let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
    have hx_repr : x = ∑ i : V, (⇑(b i) ⬝ᵥ x) • ⇑(b i) := by
      have hr := b.sum_repr xE
      have hc : ∀ i : V, b.repr xE i = ⇑(b i) ⬝ᵥ x := by
        intro i
        rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [xE, dotProduct_comm]
      ext v
      have hv := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp v) hr
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hc] at hv
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hv.symm
    conv_lhs => rw [hx_repr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm, hcoeff i, zero_smul]
  · intro h0; rw [h0, dotProduct_zero]

/-- Symmetric connected Perron-Frobenius: existence of a strictly positive top eigenvector
    and simplicity (1-dimensionality) of the top eigenspace. -/
theorem connected_perron_frobenius_aux {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hconn : G.Connected) :
    ∃ u : V → ℝ, (∀ v, 0 < u v) ∧
      G.adjMatrix ℝ *ᵥ u = graphSpectralRadius G • u ∧
      ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = graphSpectralRadius G • y → ∃ c : ℝ, y = c • u := by
  set hA := adjMatrix_isHermitian G
  set lam := graphSpectralRadius G
  have hPSD : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam)).sub hA
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
      exact graph_rayleigh_le G x
  -- Any nonzero eigenvector for lam has no zero entry
  have hno_zero : ∀ y : V → ℝ, y ≠ 0 → G.adjMatrix ℝ *ᵥ y = lam • y → ∀ v : V, y v ≠ 0 := by
    intro y hy_ne hy_eig
    set z : V → ℝ := fun v => |y v|
    have hz_norm : z ⬝ᵥ z = y ⬝ᵥ y := by
      simp only [dotProduct, z]
      refine Finset.sum_congr rfl (fun v _ => by rw [← sq, ← sq, sq_abs])
    have hy_quad : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = lam * (y ⬝ᵥ y) := by
      rw [hy_eig, dotProduct_smul, smul_eq_mul]
    have hz_ge : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
      simp only [SimpleGraph.dotProduct_mulVec_adjMatrix]
      refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => ?_))
      split_ifs
      · calc y v * y w ≤ |y v * y w| := le_abs_self _
          _ = z v * z w := abs_mul _ _
      · exact le_rfl
    have hz_le : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ lam * (z ⬝ᵥ z) := graph_rayleigh_le G z
    have hz_eq : z ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ z) = 0 := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      rw [hz_norm] at hz_le ⊢
      linarith
    have hz_eig_sub : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ z = 0 :=
      (posSemidef_quad_eq_zero_iff hPSD z).mp hz_eq
    have hz_eig : G.adjMatrix ℝ *ᵥ z = lam • z := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz_eig_sub
      exact hz_eig_sub.symm
    -- If z v = 0, then z vanishes on all neighbors of v, hence everywhere by connectedness
    have hprop : ∀ a b : V, G.Adj a b → z a = 0 → z b = 0 := by
      intro a b hab hza
      have hrow := congrFun hz_eig a
      simp only [Pi.smul_apply, smul_eq_mul, hza, mul_zero, Matrix.mulVec, dotProduct,
        SimpleGraph.adjMatrix_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at hrow
      have hnn : ∀ w ∈ (Finset.univ : Finset V), 0 ≤ if G.Adj a w then z w else 0 := by
        intro w _; split_ifs <;> positivity
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrow
      have hb := hall b (Finset.mem_univ b)
      rwa [if_pos hab] at hb
    have hwalk : ∀ {a b : V}, G.Walk a b → z a = 0 → z b = 0 := by
      intro a b p
      induction p with
      | nil => intro h; exact h
      | cons hab _ ih => intro ha; exact ih (hprop _ _ hab ha)
    intro v hv0
    have hzv0 : z v = 0 := by simp [z, hv0]
    have hall0 : ∀ w : V, y w = 0 := by
      intro w
      obtain ⟨p⟩ := hconn v w
      have hzw : z w = 0 := hwalk p hzv0
      exact abs_eq_zero.mp hzw
    exact hy_ne (funext hall0)
  -- Construct strictly positive top eigenvector u = |e_0|
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  set i0 : V := e ⟨0, hcard⟩
  have heig0 : hA.eigenvalues i0 = lam := by
    simp [lam, graphSpectralRadius, hcard, graphEigenvalues, Matrix.IsHermitian.eigenvalues, i0, e]
  set x : V → ℝ := ⇑(hA.eigenvectorBasis i0)
  have hx_ne : x ≠ 0 := by
    intro h0
    have hn : ‖hA.eigenvectorBasis i0‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i0
    have hsq : inner ℝ (hA.eigenvectorBasis i0) (hA.eigenvectorBasis i0) = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
    change x ⬝ᵥ x = 1 at hsq
    rw [h0, dotProduct_zero] at hsq
    norm_num at hsq
  have hx_eig : G.adjMatrix ℝ *ᵥ x = lam • x := by
    rw [← heig0]; exact hA.mulVec_eigenvectorBasis i0
  set u : V → ℝ := fun v => |x v|
  have hu_pos : ∀ v, 0 < u v := fun v => abs_pos.mpr (hno_zero x hx_ne hx_eig v)
  have hu_eig : G.adjMatrix ℝ *ᵥ u = lam • u := by
    have hu_norm : u ⬝ᵥ u = x ⬝ᵥ x := by
      simp only [dotProduct, u]
      refine Finset.sum_congr rfl (fun v _ => by rw [← sq, ← sq, sq_abs])
    have hx_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = lam * (x ⬝ᵥ x) := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul]
    have hu_ge : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
      simp only [SimpleGraph.dotProduct_mulVec_adjMatrix]
      refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => ?_))
      split_ifs
      · calc x v * x w ≤ |x v * x w| := le_abs_self _
          _ = u v * u w := abs_mul _ _
      · exact le_rfl
    have hu_le : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ lam * (u ⬝ᵥ u) := graph_rayleigh_le G u
    have hu_eq : u ⬝ᵥ ((lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ u) = 0 := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      rw [hu_norm] at hu_le ⊢
      linarith
    have hsub := (posSemidef_quad_eq_zero_iff hPSD u).mp hu_eq
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  refine ⟨u, hu_pos, hu_eig, ?_⟩
  intro y hy_eig
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨y v₀ / u v₀, ?_⟩
  set w : V → ℝ := y - (y v₀ / u v₀) • u
  have hw_eig : G.adjMatrix ℝ *ᵥ w = lam • w := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy_eig, hu_eig, smul_sub, smul_comm]
  have hw_v0 : w v₀ = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (hu_pos v₀).ne', sub_self]
  have hw0 : w = 0 := by
    by_contra hne
    exact hno_zero w hne hw_eig v₀ hw_v0
  exact sub_eq_zero.mp hw0

theorem connected_perron_frobenius {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ u : V → ℝ, (∀ v, 0 < u v) ∧
      G.adjMatrix ℝ *ᵥ u = graphSpectralRadius G • u ∧
      ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = graphSpectralRadius G • y → ∃ c : ℝ, y = c • u := by
  obtain ⟨u, h1, h2, h3⟩ := connected_perron_frobenius_aux G hconn
  exact ⟨u, h1, by convert h2, fun y hy => h3 y (by convert hy)⟩

/-- Eigenvalue multiplicity equals kernel finrank of (mu I - A_G). -/
theorem graphEigMult_eq_finrank_ker {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) :
    graphEigMult G μ =
      Module.finrank ℝ (LinearMap.ker (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVecLin) := by
  set hA := adjMatrix_isHermitian G
  set B : Matrix V V ℝ := μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hB : B.IsHermitian := (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ)).sub hA
  have hdiag : (star (hA.eigenvectorUnitary : Matrix V V ℝ)) * B * (hA.eigenvectorUnitary : Matrix V V ℝ) =
      Matrix.diagonal (fun i => μ - hA.eigenvalues i) := by
    have hU := hA.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, Function.comp, RCLike.ofReal_real_eq_id,
      id_eq] at hU
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Unitary.coe_star_mul_self, hU]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hrank : B.rank = Fintype.card {i : V // μ - hA.eigenvalues i ≠ 0} := by
    have hr1 : B.rank = ((star (hA.eigenvectorUnitary : Matrix V V ℝ)) * B *
        (hA.eigenvectorUnitary : Matrix V V ℝ)).rank := by
      have hU1 : (hA.eigenvectorUnitary : Matrix V V ℝ) * star (hA.eigenvectorUnitary : Matrix V V ℝ) = 1 :=
        Unitary.coe_mul_star_self _
      refine le_antisymm ?_ ?_
      · have heq : B = (hA.eigenvectorUnitary : Matrix V V ℝ) *
            ((star (hA.eigenvectorUnitary : Matrix V V ℝ)) * B * (hA.eigenvectorUnitary : Matrix V V ℝ)) *
            star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
          simp only [← Matrix.mul_assoc, hU1, one_mul]
          rw [Matrix.mul_assoc, hU1, mul_one]
        conv_lhs => rw [heq]
        exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      · exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    rw [hr1, hdiag, Matrix.rank_diagonal]
  have hnull := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hnull
  have hr_eq : Module.finrank ℝ (LinearMap.range B.mulVecLin) = B.rank := rfl
  rw [hr_eq, hrank] at hnull
  have hcard_eq : Fintype.card {i : V // μ - hA.eigenvalues i ≠ 0} +
      (Finset.univ.filter (fun i : V => hA.eigenvalues i = μ)).card = Fintype.card V := by
    rw [Fintype.card_subtype]
    have h1 : Finset.univ.filter (fun i : V => μ - hA.eigenvalues i ≠ 0) =
        Finset.univ.filter (fun i : V => ¬ (hA.eigenvalues i = μ)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, ne_eq]; exact ne_comm
    rw [h1, add_comm]
    exact card_filter_add_not Finset.univ (fun i : V => hA.eigenvalues i = μ)
  have hmult_eq : graphEigMult G μ = (Finset.univ.filter (fun i : V => hA.eigenvalues i = μ)).card := by
    unfold graphEigMult graphEigenvalues
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [Matrix.IsHermitian.eigenvalues, e] using hi
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv
  omega

/-- Isomorphic graphs have identical eigenvalues and spectral radius. -/
theorem graphIso_eigenvalues {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ∀ (i : Fin (Fintype.card V)),
      graphEigenvalues G i = graphEigenvalues H (i.cast (Fintype.card_congr e.toEquiv)) := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hsub : (G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv = H.adjMatrix ℝ :=
    e.reindex_adjMatrix ℝ
  have hchar : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [← hsub, Matrix.charpoly_reindex]
  have hsort : List.ofFn (graphEigenvalues G) = List.ofFn (graphEigenvalues H) := by
    unfold graphEigenvalues
    rw [← (adjMatrix_isHermitian G).sort_roots_charpoly_eq_eigenvalues₀,
        ← (adjMatrix_isHermitian H).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  intro i
  have hlen : i.val < (List.ofFn (graphEigenvalues G)).length := by simp [i.isLt]
  have hget := congrArg (fun l => l[i.val]?) hsort
  simp only [List.getElem?_ofFn, i.isLt, dite_true,
    show i.val < Fintype.card W by omega] at hget
  exact Option.some.inj hget

theorem graphIso_spectralRadius {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphSpectralRadius G = graphSpectralRadius H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  by_cases h : 0 < Fintype.card V
  · have hW : 0 < Fintype.card W := hcard ▸ h
    simp only [graphSpectralRadius, h, hW, dif_pos]
    exact graphIso_eigenvalues e ⟨0, h⟩
  · have hW : ¬ 0 < Fintype.card W := hcard ▸ h
    simp [graphSpectralRadius, h, hW]

/-- Deleting a set D of vertices drops eigenvalue multiplicity by at most |D|. -/
theorem graphEigMult_delete_le {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Finset V) (μ : ℝ) :
    graphEigMult G μ ≤ graphEigMult (G.induce {v : V | v ∉ D}) μ + D.card := by
  rw [graphEigMult_eq_finrank_ker G μ, graphEigMult_eq_finrank_ker (G.induce {v : V | v ∉ D}) μ]
  set S : Set V := {v : V | v ∉ D}
  set K := LinearMap.ker (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVecLin
  set KH := LinearMap.ker (μ • (1 : Matrix S S ℝ) - (G.induce S).adjMatrix ℝ).mulVecLin
  -- Restriction linear map f : K → (D → ℝ)
  let f : K →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun x d => x.1 d.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfn := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : Module.finrank ℝ (LinearMap.range f) ≤ D.card := by
    calc Module.finrank ℝ (LinearMap.range f)
        ≤ Module.finrank ℝ (D → ℝ) := Submodule.finrank_le _
      _ = Fintype.card D := Module.finrank_fintype_fun_eq_card ℝ
      _ = D.card := Fintype.card_coe D
  -- Inject ker f into KH via restriction to S
  let g : LinearMap.ker f →ₗ[ℝ] KH :=
    { toFun := fun x => ⟨fun s => x.1.1 s.1, by
        rw [LinearMap.mem_ker]
        have hxK : (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x.1.1 = 0 := x.1.2
        have hxD : ∀ d ∈ D, x.1.1 d = 0 := fun d hd => congrFun x.2 ⟨d, hd⟩
        ext s
        have hs := congrFun hxK s.1
        simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.induce_adj] at hs ⊢
        rw [sub_eq_zero] at hs ⊢
        rw [hs]
        have hsum : ∑ w : V, (if G.Adj s.1 w then (1 : ℝ) else 0) * x.1.1 w =
            ∑ w ∈ Finset.univ.filter (fun w => w ∉ D), (if G.Adj s.1 w then (1 : ℝ) else 0) * x.1.1 w := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hwn => ?_)
          have hwD : w ∈ D := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hwn
            exact hwn
          rw [hxD w hwD, mul_zero]
        rw [hsum]
        symm
        refine Finset.sum_nbij (fun w : S => w.1) ?_ ?_ ?_ ?_
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨w, hw⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro _ _; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ h
    apply Subtype.ext; apply Subtype.ext; ext v
    by_cases hv : v ∈ D
    · have h1 : x₁.1.1 v = 0 := congrFun x₁.2 ⟨v, hv⟩
      have h2 : x₂.1.1 v = 0 := congrFun x₂.2 ⟨v, hv⟩
      rw [h1, h2]
    · exact congrFun (congrArg Subtype.val h) ⟨v, hv⟩
  have hker_le : Module.finrank ℝ (LinearMap.ker f) ≤ Module.finrank ℝ KH :=
    LinearMap.finrank_le_finrank_of_injective hg_inj
  convert (show Module.finrank ℝ K ≤ Module.finrank ℝ KH + D.card by omega)

/-- Well-separated vertices with local spectral radius > lambda_j(G) number strictly fewer than j. -/
theorem card_separated_high_balls_lt_j {V : Type*} [Fintype V] (G : SimpleGraph V)
    {j r : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V)
    (U₀ : Finset V)
    (hsep : ∀ u ∈ U₀, ∀ v ∈ U₀, u ≠ v → ((2 * (r + 1) : ℕ) : ℕ∞) ≤ G.edist u v)
    (hhigh : ∀ u ∈ U₀, graphEigenvalues G ⟨j - 1, by omega⟩ <
      graphSpectralRadius (G.induce (rBall G r u))) :
    U₀.card < j := by
  set hA := adjMatrix_isHermitian G
  set lam := graphEigenvalues G ⟨j - 1, by omega⟩
  -- For each u ∈ U₀, choose a unit top eigenvector f u supported on rBall G r u
  have hex : ∀ u : U₀, ∃ f : V → ℝ,
      (∀ x, x ∉ rBall G r u.1 → f x = 0) ∧
      f ⬝ᵥ f = 1 ∧
      lam < f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
    intro u
    set S := rBall G r u.1
    haveI : Nonempty S := ⟨⟨u.1, by simp [S, rBall]⟩⟩
    obtain ⟨g, hg_norm, hg_eig⟩ := graph_exists_unit_top_eigenvector (G.induce S)
    have hg_quad : g ⬝ᵥ ((G.induce S).adjMatrix ℝ *ᵥ g) = graphSpectralRadius (G.induce S) := by
      rw [hg_eig, dotProduct_smul, smul_eq_mul, hg_norm, mul_one]
    let f : V → ℝ := fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0
    refine ⟨f, fun x hx => dif_neg hx, ?_, ?_⟩
    · have hf_norm : f ⬝ᵥ f = g ⬝ᵥ g := by
        simp only [dotProduct]
        have h1 : ∑ x : V, f x * f x = ∑ x ∈ Finset.univ.filter (fun x => x ∈ S), f x * f x := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [f, hx]
        rw [h1]
        symm
        refine Finset.sum_nbij (fun s : S => s.1) ?_ ?_ ?_ ?_
        · intro s _; simp [Finset.mem_filter, s.2]
        · intro s₁ _ s₂ _ h; exact Subtype.ext h
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨⟨x, hx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro s _; simp [f, s.2]
      rw [hf_norm, hg_norm]
    · have hf_quad : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = g ⬝ᵥ ((G.induce S).adjMatrix ℝ *ᵥ g) := by
        simp only [SimpleGraph.dotProduct_mulVec_adjMatrix, SimpleGraph.induce_adj]
        have houter : ∀ x : V,
            (∑ y : V, if G.Adj x y then f x * f y else 0) =
            if hx : x ∈ S then ∑ y : S, if G.Adj x y.1 then g ⟨x, hx⟩ * g y else 0 else 0 := by
          intro x
          by_cases hx : x ∈ S
          · rw [dif_pos hx]
            have h1 : ∑ y : V, (if G.Adj x y then f x * f y else 0) =
                ∑ y ∈ Finset.univ.filter (fun y => y ∈ S), (if G.Adj x y then f x * f y else 0) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) (fun y _ hy => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp [f, hy]
            rw [h1]
            symm
            refine Finset.sum_nbij (fun s : S => s.1) ?_ ?_ ?_ ?_
            · intro s _; simp [Finset.mem_filter, s.2]
            · intro s₁ _ s₂ _ h; exact Subtype.ext h
            · intro y hy
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              exact ⟨⟨y, hy⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
            · intro s _; simp [f, hx, s.2]
          · rw [dif_neg hx]
            refine Finset.sum_eq_zero (fun y _ => by simp [f, hx])
        simp_rw [houter]
        have h2 : ∑ x : V, (if hx : x ∈ S then ∑ y : S, if G.Adj x y.1 then g ⟨x, hx⟩ * g y else 0 else 0) =
            ∑ x ∈ Finset.univ.filter (fun x => x ∈ S),
              (if hx : x ∈ S then ∑ y : S, if G.Adj x y.1 then g ⟨x, hx⟩ * g y else 0 else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [hx]
        rw [h2]
        symm
        refine Finset.sum_nbij (fun s : S => s.1) ?_ ?_ ?_ ?_
        · intro s _; simp [Finset.mem_filter, s.2]
        · intro s₁ _ s₂ _ h; exact Subtype.ext h
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨⟨x, hx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro s _; simp [s.2]
      rw [hf_quad, hg_quad]
      exact hhigh u.1 u.2
  choose f hf_supp hf_norm hf_quad using hex
  -- Disjointness and no cross-edges between distinct r-balls of U₀
  have hball_disj : ∀ u v : U₀, u ≠ v → ∀ x : V, ¬ (x ∈ rBall G r u.1 ∧ x ∈ rBall G r v.1) := by
    intro u v huv x ⟨hxu, hxv⟩
    have htri : G.edist u.1 v.1 ≤ G.edist u.1 x + G.edist x v.1 := SimpleGraph.edist_triangle
    rw [SimpleGraph.edist_comm (u := x) (v := v.1)] at htri
    have hle : G.edist u.1 v.1 ≤ (r : ℕ∞) + (r : ℕ∞) := le_trans htri (add_le_add hxu hxv)
    have hge := hsep u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))
    have hcomp : ((2 * (r + 1) : ℕ) : ℕ∞) ≤ ((r + r : ℕ) : ℕ∞) := by
      calc ((2 * (r + 1) : ℕ) : ℕ∞) ≤ G.edist u.1 v.1 := hge
        _ ≤ (r : ℕ∞) + (r : ℕ∞) := hle
        _ = ((r + r : ℕ) : ℕ∞) := by norm_cast
    have hnat : 2 * (r + 1) ≤ r + r := Nat.cast_le.mp hcomp
    omega
  have hball_no_edge : ∀ u v : U₀, u ≠ v → ∀ x y : V,
      x ∈ rBall G r u.1 → y ∈ rBall G r v.1 → ¬ G.Adj x y := by
    intro u v huv x y hxu hyv hxy
    have h1 : G.edist x y ≤ 1 := adj_edist_le_one hxy
    have htri1 : G.edist u.1 y ≤ G.edist u.1 x + G.edist x y := SimpleGraph.edist_triangle
    have htri2 : G.edist u.1 v.1 ≤ G.edist u.1 y + G.edist y v.1 := SimpleGraph.edist_triangle
    rw [SimpleGraph.edist_comm (u := y) (v := v.1)] at htri2
    have hle : G.edist u.1 v.1 ≤ (r : ℕ∞) + 1 + (r : ℕ∞) :=
      le_trans htri2 (add_le_add (le_trans htri1 (add_le_add hxu h1)) hyv)
    have hge := hsep u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))
    have hcomp : ((2 * (r + 1) : ℕ) : ℕ∞) ≤ ((r + 1 + r : ℕ) : ℕ∞) := by
      calc ((2 * (r + 1) : ℕ) : ℕ∞) ≤ G.edist u.1 v.1 := hge
        _ ≤ (r : ℕ∞) + 1 + (r : ℕ∞) := hle
        _ = ((r + 1 + r : ℕ) : ℕ∞) := by norm_cast
    have hnat : 2 * (r + 1) ≤ r + 1 + r := Nat.cast_le.mp hcomp
    omega
  have hf_orth : ∀ u v : U₀, u ≠ v → f u ⬝ᵥ f v = 0 := by
    intro u v huv
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hx : x ∈ rBall G r u.1
    · have hxv : x ∉ rBall G r v.1 := fun h => hball_disj u v huv x ⟨hx, h⟩
      rw [hf_supp v x hxv, mul_zero]
    · rw [hf_supp u x hx, zero_mul]
  have hf_Aorth : ∀ u v : U₀, u ≠ v → f u ⬝ᵥ (G.adjMatrix ℝ *ᵥ f v) = 0 := by
    intro u v huv
    rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
    refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
    split_ifs with hxy
    · by_cases hx : x ∈ rBall G r u.1
      · by_cases hy : y ∈ rBall G r v.1
        · exact absurd hxy (hball_no_edge u v huv x y hx hy)
        · rw [hf_supp v y hy, mul_zero]
      · rw [hf_supp u x hx, zero_mul]
    · rfl
  -- Linear independence of {f u : u ∈ U₀}
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hdot := congrArg (fun w : V → ℝ => f u ⬝ᵥ w) hc
    rw [dotProduct_zero, dotProduct_sum] at hdot
    have hsingle : ∑ v : U₀, f u ⬝ᵥ (c v • f v) = c u := by
      have hterm : ∀ v : U₀, f u ⬝ᵥ (c v • f v) = if v = u then c u else 0 := by
        intro v
        rw [dotProduct_smul, smul_eq_mul]
        by_cases hv : v = u
        · rw [hv, if_pos rfl, hf_norm u, mul_one]
        · rw [if_neg hv, hf_orth u v (Ne.symm hv), mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsingle] at hdot
    exact hdot
  -- Subspace W₁ = span (range f) has finrank = U₀.card, and every nonzero w ∈ W₁ has w^T A w > lam ‖w‖^2
  set W₁ : Submodule ℝ (V → ℝ) := Submodule.span ℝ (Set.range f)
  have hdimW₁ : Module.finrank ℝ W₁ = U₀.card := by
    rw [finrank_span_eq_card hf_li, Fintype.card_coe]
  have hW₁_pos : ∀ w ∈ W₁, w ≠ 0 → lam * (w ⬝ᵥ w) < w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    intro w hw hwne
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    have hc_ne : ∃ u : U₀, c u ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hwne (Finset.sum_eq_zero (fun u _ => by rw [hall u, zero_smul]))
    have hnorm : (∑ u : U₀, c u • f u) ⬝ᵥ (∑ v : U₀, c v • f v) = ∑ u : U₀, c u ^ 2 := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [dotProduct_sum]
      have hterm : ∀ v : U₀, (c u • f u) ⬝ᵥ (c v • f v) = if v = u then c u ^ 2 else 0 := by
        intro v
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        by_cases hv : v = u
        · rw [hv, if_pos rfl, hf_norm u]; ring
        · rw [if_neg hv, hf_orth u v (Ne.symm hv)]; ring
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hquad : (∑ u : U₀, c u • f u) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (∑ v : U₀, c v • f v)) =
        ∑ u : U₀, c u ^ 2 * (f u ⬝ᵥ (G.adjMatrix ℝ *ᵥ f u)) := by
      rw [Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [dotProduct_sum]
      have hterm : ∀ v : U₀, (c u • f u) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c v • f v)) =
          if v = u then c u ^ 2 * (f u ⬝ᵥ (G.adjMatrix ℝ *ᵥ f u)) else 0 := by
        intro v
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        by_cases hv : v = u
        · subst hv; rw [if_pos rfl]; ring
        · rw [if_neg hv, hf_Aorth u v (Ne.symm hv)]; ring
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hnorm, hquad, Finset.mul_sum]
    rcases hc_ne with ⟨u₀, hu₀⟩
    refine Finset.sum_lt_sum (fun u _ => ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
    · rw [mul_comm lam]
      exact mul_le_mul_of_nonneg_left (hf_quad u).le (sq_nonneg _)
    · rw [mul_comm lam]
      exact mul_lt_mul_of_pos_left (hf_quad u₀) (sq_pos_of_ne_zero hu₀)
  -- Subspace W₂ spanned by eigenvectors with index >= j - 1 has finrank = n - (j - 1) and w^T A w <= lam ‖w‖^2
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  set I₂ : Finset (Fin (Fintype.card V)) := Finset.univ.filter (fun k => j - 1 ≤ k.val)
  let g₂ : I₂ → (V → ℝ) := fun k => ⇑(hA.eigenvectorBasis (e k.1))
  have hg₂_li : LinearIndependent ℝ g₂ := by
    have hli_all : LinearIndependent ℝ (fun i : V => (⇑(hA.eigenvectorBasis i) : V → ℝ)) := by
      have h1 := hA.eigenvectorBasis.toBasis.linearIndependent
      have h2 := LinearIndependent.map' h1
        ((WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap) (LinearEquiv.ker _)
      exact h2
    exact hli_all.comp (fun k : I₂ => e k.1) (fun k₁ k₂ h => Subtype.ext (e.injective h))
  set W₂ : Submodule ℝ (V → ℝ) := Submodule.span ℝ (Set.range g₂)
  have hdimW₂ : Module.finrank ℝ W₂ = Fintype.card V - (j - 1) := by
    rw [finrank_span_eq_card hg₂_li, Fintype.card_coe]
    have hcard_I₂ : I₂.card = Fintype.card V - (j - 1) := by
      have hbij : I₂.card = (Finset.Ico (j - 1) (Fintype.card V)).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk
          simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    exact hcard_I₂
  have hW₂_le : ∀ w ∈ W₂, w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) ≤ lam * (w ⬝ᵥ w) := by
    intro w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    have horth : ∀ k₁ k₂ : I₂, g₂ k₁ ⬝ᵥ g₂ k₂ = if k₁ = k₂ then 1 else 0 := by
      intro k₁ k₂
      by_cases h : k₁ = k₂
      · subst h; rw [if_pos rfl]
        have hn : ‖hA.eigenvectorBasis (e k₁.1)‖ = 1 := hA.eigenvectorBasis.orthonormal.1 _
        have hsq : inner ℝ (hA.eigenvectorBasis (e k₁.1)) (hA.eigenvectorBasis (e k₁.1)) = 1 := by
          rw [real_inner_self_eq_norm_sq, hn, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
      · rw [if_neg h]
        have hne : e k₁.1 ≠ e k₂.1 := fun heq => h (Subtype.ext (e.injective heq))
        have ho : inner ℝ (hA.eigenvectorBasis (e k₁.1)) (hA.eigenvectorBasis (e k₂.1)) = 0 :=
          hA.eigenvectorBasis.orthonormal.2 hne
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
        exact ho
    have hnorm : (∑ k : I₂, c k • g₂ k) ⬝ᵥ (∑ k : I₂, c k • g₂ k) = ∑ k : I₂, c k ^ 2 := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl (fun k₁ _ => ?_)
      rw [dotProduct_sum]
      have hterm : ∀ k₂ : I₂, (c k₁ • g₂ k₁) ⬝ᵥ (c k₂ • g₂ k₂) = if k₂ = k₁ then c k₁ ^ 2 else 0 := by
        intro k₂
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        by_cases h : k₂ = k₁
        · rw [h, if_pos rfl, horth k₁ k₁, if_pos rfl]; ring
        · rw [if_neg h, horth k₁ k₂, if_neg (Ne.symm h)]; ring
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hquad : (∑ k : I₂, c k • g₂ k) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (∑ k : I₂, c k • g₂ k)) =
        ∑ k : I₂, c k ^ 2 * graphEigenvalues G k.1 := by
      rw [Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl (fun k₁ _ => ?_)
      rw [dotProduct_sum]
      have hterm : ∀ k₂ : I₂, (c k₁ • g₂ k₁) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c k₂ • g₂ k₂)) =
          if k₂ = k₁ then c k₁ ^ 2 * graphEigenvalues G k₁.1 else 0 := by
        intro k₂
        have heig_k : G.adjMatrix ℝ *ᵥ g₂ k₂ = graphEigenvalues G k₂.1 • g₂ k₂ := by
          simpa [g₂, graphEigenvalues, Matrix.IsHermitian.eigenvalues, e] using
            hA.mulVec_eigenvectorBasis (e k₂.1)
        rw [Matrix.mulVec_smul, heig_k, smul_dotProduct, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
        by_cases h : k₂ = k₁
        · rw [h, if_pos rfl, horth k₁ k₁, if_pos rfl]; ring
        · rw [if_neg h, horth k₁ k₂, if_neg (Ne.symm h)]; ring
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hk : j - 1 ≤ k.1.val := (Finset.mem_filter.mp k.2).2
    have hle : graphEigenvalues G k.1 ≤ lam := hA.eigenvalues₀_antitone (by exact hk)
    rw [mul_comm lam]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  -- W₁ ⊓ W₂ = ⊥, hence dim W₁ + dim W₂ ≤ card V
  have hinf : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hw1, hw2⟩
    by_contra hwne
    have h1 := hW₁_pos w hw1 hwne
    have h2 := hW₂_le w hw2
    linarith
  have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hinf, finrank_bot, add_zero, hdimW₁, hdimW₂] at hsum_dim
  have hsup_le : Module.finrank ℝ (W₁ ⊔ W₂ : Submodule ℝ (V → ℝ)) ≤ Fintype.card V := by
    calc Module.finrank ℝ (W₁ ⊔ W₂ : Submodule ℝ (V → ℝ))
        ≤ Module.finrank ℝ (V → ℝ) := Submodule.finrank_le _
      _ = Fintype.card V := Module.finrank_fintype_fun_eq_card ℝ
  omega

-- ============================================================================
-- Section 2: Equiangular Lines Bounds, Lemma 3.1 (claim_5), Prop 3.2 (claim_6)
-- ============================================================================

/-- Elementary bound N <= d^2 for equiangular lines with angle arccos alpha, alpha in (0,1). -/
theorem equiangular_card_le_sq {d N : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : HasEquiangularLines d α N) : N ≤ d * d := by
  rcases h with ⟨v, hv_unit, hv_ang⟩
  let M : Fin N → Matrix (Fin d) (Fin d) ℝ := fun i => Matrix.vecMulVec (v i) (v i)
  have hli : LinearIndependent ℝ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have htr : ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, c i • M i) a b ^ 2 = 0 := by
      rw [hc]; simp
    have hexpand : ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, c i • M i) a b ^ 2 =
        (1 - α ^ 2) * (∑ i : Fin N, c i ^ 2) + α ^ 2 * (∑ i : Fin N, c i) ^ 2 := by
      have hsq : ∀ a b : Fin d, (∑ i : Fin N, c i • M i) a b ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, c i * c j * (v i a * v j a) * (v i b * v j b) := by
        intro a b
        rw [sq, Matrix.sum_apply, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        simp only [M, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        ring
      simp_rw [hsq]
      trans ∑ i : Fin N, ∑ j : Fin N, c i * c j * (v i ⬝ᵥ v j) ^ 2
      · rw [Finset.sum_comm]
        have h1 : ∀ b : Fin d, ∑ a : Fin d, ∑ i : Fin N, ∑ j : Fin N,
            c i * c j * (v i a * v j a) * (v i b * v j b) =
            ∑ i : Fin N, ∑ j : Fin N, c i * c j * (v i ⬝ᵥ v j) * (v i b * v j b) := by
          intro b
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [dotProduct]
          rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum]
        change c i * c j * (v i ⬝ᵥ v j) * (v i ⬝ᵥ v j) = _
        ring
      · have hval : ∀ i j : Fin N, (v i ⬝ᵥ v j) ^ 2 = if i = j then 1 else α ^ 2 := by
          intro i j
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, hv_unit i, one_pow]
          · rw [if_neg hij, ← sq_abs, hv_ang i j hij]
        simp_rw [hval]
        have hsplit : ∀ i j : Fin N,
            c i * c j * (if i = j then (1 : ℝ) else α ^ 2) =
            (if i = j then (1 - α ^ 2) * c i ^ 2 else 0) + α ^ 2 * (c i * c j) := by
          intro i j
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        · calc ∑ i : Fin N, ∑ j : Fin N, α ^ 2 * (c i * c j)
              = α ^ 2 * ∑ i : Fin N, ∑ j : Fin N, c i * c j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
            _ = α ^ 2 * (∑ i : Fin N, c i) ^ 2 := by
                  congr 1; rw [sq, Finset.sum_mul_sum]
    rw [hexpand] at htr
    have h1a : 0 < 1 - α ^ 2 := by nlinarith
    have hsum0 : ∑ i : Fin N, c i ^ 2 = 0 := by
      have hnn1 : 0 ≤ ∑ i : Fin N, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hnn2 : 0 ≤ α ^ 2 * (∑ i : Fin N, c i) ^ 2 := by positivity
      nlinarith
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hsum0 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hle
  exact hle

theorem hasEquiangularLines_maxEquiangular {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasEquiangularLines d α (maxEquiangular d α) := by
  have hne : {N : ℕ | HasEquiangularLines d α N}.Nonempty :=
    ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hbdd : BddAbove {N : ℕ | HasEquiangularLines d α N} :=
    ⟨d * d, fun N hN => equiangular_card_le_sq hα0 hα1 hN⟩
  exact Nat.sSup_mem hne hbdd

theorem le_maxEquiangular {d N : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : HasEquiangularLines d α N) : N ≤ maxEquiangular d α := by
  have hbdd : BddAbove {M : ℕ | HasEquiangularLines d α M} :=
    ⟨d * d, fun M hM => equiangular_card_le_sq hα0 hα1 hM⟩
  exact le_csSup hbdd h

theorem maxEquiangular_le {d B : ℕ} {α : ℝ}
    (h : ∀ N, HasEquiangularLines d α N → N ≤ B) : maxEquiangular d α ≤ B := by
  have hne : {N : ℕ | HasEquiangularLines d α N}.Nonempty :=
    ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact csSup_le hne h

/-- Gram matrix identity for associated graph of equiangular unit vectors. -/
theorem assocGraph_gram_eq {d N : ℕ} {α : ℝ} (hα0 : 0 < α) (v : Fin N → Fin d → ℝ)
    (hv : IsEquiangularVecs α v) :
    let lam := (1 - α) / (2 * α)
    let G := assocGraph α v
    let M : Matrix (Fin N) (Fin N) ℝ :=
      lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ +
        (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))
    (2 * α) • M = Matrix.of (fun i j => v i ⬝ᵥ v j) := by
  intro lam G M
  ext i j
  simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, Matrix.of_apply, smul_eq_mul, lam]
  simp only [G, assocGraph]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, ne_eq, not_true_eq_false, false_and, ite_false, hv.1 i]
    field_simp
    ring
  · simp only [hij, ite_false, ne_eq, not_false_eq_true, true_and, mul_zero, zero_sub]
    have habs := hv.2 i j hij
    rcases abs_eq hα0.le |>.mp habs with hpos | hneg
    · have hne : v i ⬝ᵥ v j ≠ -α := by linarith
      rw [if_neg hne, hpos]; ring
    · rw [if_pos hneg, hneg]; ring

theorem assocGraph_matrix_posSemidef {d N : ℕ} {α : ℝ} (hα0 : 0 < α) (v : Fin N → Fin d → ℝ)
    (hv : IsEquiangularVecs α v) :
    let lam := (1 - α) / (2 * α)
    let G := assocGraph α v
    let M : Matrix (Fin N) (Fin N) ℝ :=
      lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ +
        (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))
    M.PosSemidef ∧ M.rank ≤ d := by
  intro lam G M
  have hgram := assocGraph_gram_eq hα0 v hv
  let V : Matrix (Fin d) (Fin N) ℝ := Matrix.of (fun k i => v i k)
  have hVTV : Vᵀ * V = Matrix.of (fun i j => v i ⬝ᵥ v j) := by
    ext i j
    simp [V, Matrix.mul_apply, dotProduct]
  have hM_eq : M = (1 / (2 * α)) • (Vᵀ * V) := by
    rw [hVTV, ← hgram, smul_smul]
    have hne : 2 * α ≠ 0 := by positivity
    rw [one_div_mul_cancel hne, one_smul]
  have hVTV_psd : (Vᵀ * V).PosSemidef := by
    have : Vᵀ = Vᴴ := rfl
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self V
  constructor
  · rw [hM_eq]
    exact hVTV_psd.smul (by positivity)
  · rw [hM_eq]
    have hne : (1 / (2 * α) : ℝ) ≠ 0 := by positivity
    have hsmul : ((1 / (2 * α)) • (Vᵀ * V)).rank ≤ (Vᵀ * V).rank := by
      have : ((1 / (2 * α)) • (Vᵀ * V)) = Matrix.diagonal (fun _ => (1 / (2 * α))) * (Vᵀ * V) := by
        ext i j; simp [Matrix.diagonal_mul]
      rw [this]
      exact Matrix.rank_mul_le_right _ _
    have hr1 : (Vᵀ * V).rank ≤ V.rank := Matrix.rank_mul_le_right Vᵀ V
    have hr2 : V.rank ≤ d := by
      calc V.rank = (Vᵀ).rank := by rw [Matrix.rank_transpose]
        _ ≤ d := Matrix.rank_le_width Vᵀ
    omega

/-- Proof of claim_5 (Lemma 3.1). -/
theorem prove_claim_5 : claim_5 := by
  intro α hα0 hα1 d N
  dsimp only
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨assocGraph α v, assocGraph_matrix_posSemidef hα0 v hv⟩
  · rintro ⟨G, hPSD, hrank⟩
    set lam := (1 - α) / (2 * α)
    set M : Matrix (Fin N) (Fin N) ℝ :=
      lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ +
        (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))
    set hH := hPSD.isHermitian
    -- Positive eigenvalue indices have cardinality = M.rank <= d
    set I_pos : Finset (Fin N) := Finset.univ.filter (fun k => hH.eigenvalues k ≠ 0)
    have hcard_le : I_pos.card ≤ d := by
      have h1 : M.rank = Fintype.card {k : Fin N // hH.eigenvalues k ≠ 0} :=
        hH.rank_eq_card_non_zero_eigs
      rw [Fintype.card_subtype] at h1
      have h2 : I_pos = Finset.univ.filter (fun k : Fin N => hH.eigenvalues k ≠ 0) := by
        ext k; simp [I_pos]
      rw [h2]
      omega
    -- Embed I_pos into Fin d
    have hemb : ∃ emb : Fin N → Option (Fin d),
        (∀ k ∈ I_pos, (emb k).isSome) ∧
        (∀ k₁ ∈ I_pos, ∀ k₂ ∈ I_pos, emb k₁ = emb k₂ → k₁ = k₂) := by
      set e := I_pos.equivFin
      let emb : Fin N → Option (Fin d) := fun k =>
        if hk : k ∈ I_pos then some ⟨(e ⟨k, hk⟩).val, lt_of_lt_of_le (e ⟨k, hk⟩).isLt hcard_le⟩
        else none
      refine ⟨emb, fun k hk => by simp [emb, hk], fun k₁ hk₁ k₂ hk₂ heq => ?_⟩
      simp only [emb, dif_pos hk₁, dif_pos hk₂, Option.some.injEq, Fin.mk.injEq] at heq
      have hfin : e ⟨k₁, hk₁⟩ = e ⟨k₂, hk₂⟩ := Fin.ext heq
      exact congrArg Subtype.val (e.injective hfin)
    rcases hemb with ⟨emb, hemb_some, hemb_inj⟩
    -- Define vectors v i ∈ Fin d → ℝ by v i t = √(2α * eig k) * (e_k i) if emb k = some t
    let v : Fin N → Fin d → ℝ := fun i t =>
      ∑ k ∈ I_pos, if emb k = some t then
        Real.sqrt (2 * α * hH.eigenvalues k) * ⇑(hH.eigenvectorBasis k) i
      else 0
    have hdot : ∀ i j : Fin N, v i ⬝ᵥ v j = (2 * α) * M i j := by
      intro i j
      -- First compute v i ⬝ᵥ v j = ∑ k ∈ I_pos, 2α * eig k * e_k i * e_k j
      have h1 : v i ⬝ᵥ v j =
          ∑ k ∈ I_pos, 2 * α * hH.eigenvalues k *
            ⇑(hH.eigenvectorBasis k) i * ⇑(hH.eigenvectorBasis k) j := by
        simp only [dotProduct, v]
        have hterm : ∀ t : Fin d,
            (∑ k ∈ I_pos, if emb k = some t then
              Real.sqrt (2 * α * hH.eigenvalues k) * ⇑(hH.eigenvectorBasis k) i else 0) *
            (∑ l ∈ I_pos, if emb l = some t then
              Real.sqrt (2 * α * hH.eigenvalues l) * ⇑(hH.eigenvectorBasis l) j else 0) =
            ∑ k ∈ I_pos, if emb k = some t then
              2 * α * hH.eigenvalues k * ⇑(hH.eigenvectorBasis k) i * ⇑(hH.eigenvectorBasis k) j
            else 0 := by
          intro t
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hinner : ∀ l ∈ I_pos,
              (if emb k = some t then Real.sqrt (2 * α * hH.eigenvalues k) * ⇑(hH.eigenvectorBasis k) i else 0) *
              (if emb l = some t then Real.sqrt (2 * α * hH.eigenvalues l) * ⇑(hH.eigenvectorBasis l) j else 0) =
              if l = k then
                (if emb k = some t then
                  2 * α * hH.eigenvalues k * ⇑(hH.eigenvectorBasis k) i * ⇑(hH.eigenvectorBasis k) j
                else 0)
              else 0 := by
            intro l hl
            by_cases hlk : l = k
            · subst hlk
              rw [if_pos rfl]
              by_cases het : emb l = some t
              · simp only [het, ↓reduceIte]
                have hnn : 0 ≤ 2 * α * hH.eigenvalues l :=
                  mul_nonneg (by positivity) (hPSD.eigenvalues_nonneg l)
                have hsq : Real.sqrt (2 * α * hH.eigenvalues l) * Real.sqrt (2 * α * hH.eigenvalues l) =
                    2 * α * hH.eigenvalues l := Real.mul_self_sqrt hnn
                calc (Real.sqrt (2 * α * hH.eigenvalues l) * ⇑(hH.eigenvectorBasis l) i) *
                      (Real.sqrt (2 * α * hH.eigenvalues l) * ⇑(hH.eigenvectorBasis l) j)
                    = (Real.sqrt (2 * α * hH.eigenvalues l) * Real.sqrt (2 * α * hH.eigenvalues l)) *
                      ⇑(hH.eigenvectorBasis l) i * ⇑(hH.eigenvectorBasis l) j := by ring
                  _ = _ := by rw [hsq]
              · simp [het]
            · rw [if_neg hlk]
              by_cases het : emb k = some t
              · have hne : emb l ≠ some t := fun h => hlk (hemb_inj l hl k hk (h.trans het.symm))
                simp [het, hne]
              · simp [het]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' I_pos k, if_pos hk]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp (hemb_some k hk)
        have hsingle : ∀ t : Fin d,
            (if emb k = some t then
              2 * α * hH.eigenvalues k * ⇑(hH.eigenvectorBasis k) i * ⇑(hH.eigenvectorBasis k) j
            else 0) =
            if t = t₀ then
              2 * α * hH.eigenvalues k * ⇑(hH.eigenvectorBasis k) i * ⇑(hH.eigenvectorBasis k) j
            else 0 := by
          intro t
          rw [ht₀]
          by_cases h : t = t₀
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      -- Second relate ∑ k, eig k * e_k i * e_k j = M i j via spectral_theorem
      have h2 : M i j = ∑ k : Fin N, hH.eigenvalues k *
          ⇑(hH.eigenvectorBasis k) i * ⇑(hH.eigenvectorBasis k) j := by
        have hsp := congrFun (congrFun hH.spectral_theorem i) j
        simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.star_apply, star_trivial, Function.comp, RCLike.ofReal_real_eq_id, id_eq,
          Matrix.IsHermitian.eigenvectorUnitary_apply] at hsp
        rw [hsp]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      rw [h1, h2, Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin N => hH.eigenvalues k ≠ 0) Finset.univ)]
      · refine Finset.sum_congr rfl (fun k _ => by ring)
      · intro k _ hk
        simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        simp [hk]
    refine ⟨v, fun i => ?_, fun i j hij => ?_⟩
    · rw [hdot i i]
      simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ite_false, Matrix.of_apply, smul_eq_mul,
        mul_one, sub_zero, lam]
      field_simp; ring
    · rw [hdot i j]
      simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        SimpleGraph.adjMatrix_apply, Matrix.of_apply, smul_eq_mul, mul_zero, zero_sub, mul_one]
      split_ifs
      · have : 2 * α * (-1 + 1 / 2) = -α := by ring
        rw [this, abs_neg, abs_of_pos hα0]
      · have : 2 * α * (-0 + 1 / 2) = α := by ring
        rw [this, abs_of_pos hα0]

/-- Spectral radius order of any lam > 0 is at least 2 when finite. -/
theorem spectralRadiusOrder_ge_two {lam : ℝ} (hlam : 0 < lam) {k₀ : ℕ}
    (hk : spectralRadiusOrder lam = (k₀ : ℕ∞)) : 2 ≤ k₀ := by
  have hmem : (k₀ : ℕ∞) ∈ {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ HasGraphWithSpectralRadius lam m} := by
    rw [← hk]
    apply csInf_mem
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : spectralRadiusOrder lam = ⊤ := by simp [spectralRadiusOrder, hemp]
    rw [this] at hk
    exact WithTop.top_ne_coe hk
  rcases hmem with ⟨m, hm_eq, G, hG⟩
  have hm : m = k₀ := by exact_mod_cast hm_eq.symm
  subst hm
  by_contra hlt
  have hle1 : m ≤ 1 := by omega
  have hdeg : ∀ v : Fin m, G.degree v ≤ 0 := by
    intro v
    have hlt_v : G.degree v < m := G.degree_lt_card_verts v |>.trans_eq (Fintype.card_fin m)
    omega
  have hsr0 : graphSpectralRadius G ≤ 0 := by
    simpa using graphSpectralRadius_le_maxDegree G 0 hdeg
  linarith

theorem spectralRadiusOrder_exists_graph {lam : ℝ} {k₀ : ℕ}
    (hk : spectralRadiusOrder lam = (k₀ : ℕ∞)) :
    HasGraphWithSpectralRadius lam k₀ := by
  have hmem : (k₀ : ℕ∞) ∈ {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ HasGraphWithSpectralRadius lam m} := by
    rw [← hk]
    apply csInf_mem
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : spectralRadiusOrder lam = ⊤ := by simp [spectralRadiusOrder, hemp]
    rw [this] at hk
    exact WithTop.top_ne_coe hk
  rcases hmem with ⟨m, hm_eq, hG⟩
  have hm : m = k₀ := by exact_mod_cast hm_eq.symm
  rwa [← hm]

theorem spectralRadiusOrder_le_of_graph {lam : ℝ} {m : ℕ}
    (hG : HasGraphWithSpectralRadius lam m) :
    spectralRadiusOrder lam ≤ (m : ℕ∞) :=
  sInf_le ⟨m, rfl, hG⟩

/-- Proof of claim_6 (Proposition 3.2). -/
theorem prove_claim_6 : claim_6 := by
  intro α hα0 hα1
  dsimp only
  intro d hd
  set lam := (1 - α) / (2 * α)
  have hlam_pos : 0 < lam := by simp only [lam]; positivity
  constructor
  · -- Empty graph on d vertices gives N_alpha(d) >= d
    apply le_maxEquiangular hα0 hα1
    have h5 := prove_claim_5 α hα0 hα1 d d; dsimp only at h5; rw [h5]
    refine ⟨⊥, ?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
      · exact ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam)).sub (adjMatrix_isHermitian ⊥)).add
          (Matrix.IsHermitian.smul (by ext i j; simp) (IsSelfAdjoint.all _))
      · simp only [star_trivial, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hsub0 : ∀ (a : ℝ) (M : Matrix (Fin d) (Fin d) ℝ),
            (∀ i j, M i j = 0) → a - x ⬝ᵥ (M *ᵥ x) = a := by
          intro a M hM
          simp [dotProduct, Matrix.mulVec, hM]
        rw [hsub0 _ _ (fun i j => by simp [SimpleGraph.adjMatrix_apply])]
        have h1 : 0 ≤ lam * (x ⬝ᵥ x) := mul_nonneg hlam_pos.le (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
        have h2 : x ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ)) *ᵥ x) = (∑ i : Fin d, x i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
          rw [← Finset.sum_mul, sq]
        have h3 : 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin d, x i) ^ 2 := by positivity
        rw [h2]
        change 0 ≤ lam * (x ⬝ᵥ x) + (1 / 2 : ℝ) * (∑ i : Fin d, x i) ^ 2
        linarith
    · exact Matrix.rank_le_width _
  · -- Disjoint union of q copies of H (on k₀ vertices) + r isolated vertices
    intro k₀ hk₀
    have hk2 : 2 ≤ k₀ := spectralRadiusOrder_ge_two hlam_pos hk₀
    obtain ⟨H, hH⟩ := spectralRadiusOrder_exists_graph hk₀
    set q := (d - 1) / (k₀ - 1)
    set r := (d - 1) - (k₀ - 1) * q
    set N := q * k₀ + r
    have hidx_lt : ∀ (t : Fin q) (a : Fin k₀), t.val * k₀ + a.val < N := fun t a => by
      have ht := t.isLt; have ha := a.isLt
      have hle : q * k₀ ≤ N := Nat.le_add_right _ _
      nlinarith
    have hidx_lt_qk : ∀ (t : Fin q) (a : Fin k₀), t.val * k₀ + a.val < q * k₀ := fun t a => by
      have ht := t.isLt; have ha := a.isLt; nlinarith
    have hN_eq : N = (k₀ * (d - 1)) / (k₀ - 1) := by
      have hdiv : (k₀ - 1) * q + (d - 1) % (k₀ - 1) = d - 1 := Nat.div_add_mod (d - 1) (k₀ - 1)
      have hr_eq : r = (d - 1) % (k₀ - 1) := by omega
      have h1 : N = (d - 1) + q := by
        have hmul : q * k₀ = (k₀ - 1) * q + q := by
          have : k₀ = (k₀ - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have h2 : k₀ * (d - 1) = (k₀ - 1) * (d - 1) + (d - 1) := by
        have : k₀ = (k₀ - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      have hk1_pos : 0 < k₀ - 1 := by omega
      rw [h1, h2, Nat.mul_add_div hk1_pos]
    rw [← hN_eq]
    apply le_maxEquiangular hα0 hα1
    have h5 := prove_claim_5 α hα0 hα1 d N; dsimp only at h5; rw [h5]
    -- Build G on Fin N: q copies of H on [0, q*k₀), isolated vertices on [q*k₀, N)
    let G : SimpleGraph (Fin N) :=
      { Adj := fun i j =>
          i.val < q * k₀ ∧ j.val < q * k₀ ∧ i.val / k₀ = j.val / k₀ ∧
            H.Adj ⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩ ⟨j.val % k₀, Nat.mod_lt _ (by omega)⟩
        symm := ⟨fun i j ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, (H.adj_comm _ _).mp h4⟩⟩
        loopless := ⟨fun i ⟨_, _, _, h4⟩ => H.loopless.irrefl _ h4⟩ }
    set A₁ : Matrix (Fin N) (Fin N) ℝ := lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ
    set J_half : Matrix (Fin N) (Fin N) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))
    have hA₁_psd : A₁.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam)).sub (by convert adjMatrix_isHermitian G))
        (fun x => ?_)
      simp only [star_trivial, A₁, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
      -- Split quadratic form by blocks t ∈ Fin q and isolated vertices
      let blockVec : Fin q → Fin k₀ → ℝ := fun t a => x ⟨t.val * k₀ + a.val, hidx_lt t a⟩
      have hquad_G : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
          ∑ t : Fin q, blockVec t ⬝ᵥ (H.adjMatrix ℝ *ᵥ blockVec t) := by
        simp only [SimpleGraph.dotProduct_mulVec_adjMatrix]
        have h1 : ∀ t : Fin q,
            ∑ a : Fin k₀, ∑ b : Fin k₀, (if H.Adj a b then blockVec t a * blockVec t b else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < q * k₀ ∧ i.val / k₀ = t.val),
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < q * k₀ ∧ j.val / k₀ = t.val),
                if G.Adj i j then x i * x j else 0 := by
          intro t
          refine Finset.sum_nbij (fun a : Fin k₀ => ⟨t.val * k₀ + a.val, hidx_lt t a⟩)
            ?_ ?_ ?_ ?_
          · intro a _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hidx_lt_qk t a, ?_⟩
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
          · intro a₁ _ a₂ _ h
            have hv : t.val * k₀ + a₁.val = t.val * k₀ + a₂.val := congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            apply Fin.ext; dsimp only
            have hdm := Nat.div_add_mod i.val k₀
            rw [hi.2] at hdm; linarith
          · intro a _
            refine Finset.sum_nbij (fun b : Fin k₀ => ⟨t.val * k₀ + b.val, hidx_lt t b⟩)
              ?_ ?_ ?_ ?_
            · intro b _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hidx_lt_qk t b, ?_⟩
              rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, add_zero]
            · intro b₁ _ b₂ _ h
              have hv : t.val * k₀ + b₁.val = t.val * k₀ + b₂.val := congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨⟨j.val % k₀, Nat.mod_lt _ (by omega)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
              apply Fin.ext; dsimp only
              have hdm := Nat.div_add_mod j.val k₀
              rw [hj.2] at hdm; linarith
            · intro b _
              have hda : (t.val * k₀ + a.val) / k₀ = t.val := by
                rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
              have hdb : (t.val * k₀ + b.val) / k₀ = t.val := by
                rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, add_zero]
              have hma : (t.val * k₀ + a.val) % k₀ = a.val := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
              have hmb : (t.val * k₀ + b.val) % k₀ = b.val := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
              have hiff : G.Adj ⟨t.val * k₀ + a.val, hidx_lt t a⟩
                  ⟨t.val * k₀ + b.val, hidx_lt t b⟩ ↔ H.Adj a b := by
                simp only [G, hda, hdb, true_and, and_iff_right_iff_imp]
                constructor
                · intro h
                  have h' := h.2.2
                  convert h' using 1
                  · exact Fin.ext hma.symm
                  · exact Fin.ext hmb.symm
                · intro h
                  refine ⟨hidx_lt_qk t a, hidx_lt_qk t b, ?_⟩
                  convert h using 1
                  · exact Fin.ext hma
                  · exact Fin.ext hmb
              by_cases hab : H.Adj a b
              · rw [if_pos hab, if_pos (hiff.mpr hab)]
              · rw [if_neg hab, if_neg (mt hiff.mp hab)]
        simp_rw [h1]
        have hpart : ∀ i : Fin N,
            (∑ j : Fin N, if G.Adj i j then x i * x j else 0) =
            if i.val < q * k₀ then
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < q * k₀ ∧ j.val / k₀ = i.val / k₀),
                if G.Adj i j then x i * x j else 0
            else 0 := by
          intro i
          by_cases hi : i.val < q * k₀
          · rw [if_pos hi]; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [if_neg (fun h => hj ⟨h.2.1, h.2.2.1.symm⟩)]
          · rw [if_neg hi]
            refine Finset.sum_eq_zero (fun j _ => if_neg (fun h => hi h.1))
        simp_rw [hpart]
        rw [← Finset.sum_filter (s := Finset.univ) (p := fun i : Fin N => i.val < q * k₀)]
        -- Group Finset.univ.filter (i.val < q * k₀) by fiber i.val / k₀
        have hbiU : Finset.univ.filter (fun i : Fin N => i.val < q * k₀) =
            Finset.univ.biUnion (fun t : Fin q =>
              Finset.univ.filter (fun i : Fin N => i.val < q * k₀ ∧ i.val / k₀ = t.val)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hi
            have hlt : i.val / k₀ < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
            exact ⟨⟨i.val / k₀, hlt⟩, hi, rfl⟩
          · rintro ⟨_, hi, _⟩; exact hi
        rw [hbiU, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun i hi => ?_))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi.1, hi.2]
        · intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (Fin.ext (h1.2.symm.trans h2.2))
      have hnorm_ge : ∑ t : Fin q, blockVec t ⬝ᵥ blockVec t ≤ x ⬝ᵥ x := by
        simp only [dotProduct]
        have hblk : ∀ t : Fin q,
            ∑ a : Fin k₀, blockVec t a * blockVec t a =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < q * k₀ ∧ i.val / k₀ = t.val),
              x i * x i := by
          intro t
          refine Finset.sum_nbij (fun a : Fin k₀ => ⟨t.val * k₀ + a.val, hidx_lt t a⟩)
            ?_ ?_ ?_ ?_
          · intro a _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hidx_lt_qk t a, ?_⟩
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
          · intro a₁ _ a₂ _ h
            have hv : t.val * k₀ + a₁.val = t.val * k₀ + a₂.val := congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            apply Fin.ext; dsimp only
            have hdm := Nat.div_add_mod i.val k₀; rw [hi.2] at hdm; linarith
          · intro _ _; rfl
        simp_rw [hblk]
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_self_nonneg _)
        · intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (Fin.ext (h1.2.symm.trans h2.2))
      calc x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)
          = ∑ t : Fin q, blockVec t ⬝ᵥ (H.adjMatrix ℝ *ᵥ blockVec t) := hquad_G
        _ ≤ ∑ t : Fin q, lam * (blockVec t ⬝ᵥ blockVec t) := by
            refine Finset.sum_le_sum (fun t _ => ?_)
            rw [← hH]; exact graph_rayleigh_le H (blockVec t)
        _ = lam * ∑ t : Fin q, blockVec t ⬝ᵥ blockVec t := (Finset.mul_sum _ _ _).symm
        _ ≤ lam * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hnorm_ge hlam_pos.le
    have hJ_psd : J_half.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.IsHermitian.smul (by ext i j; simp) (IsSelfAdjoint.all _)) (fun x => ?_)
      simp only [star_trivial, J_half, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hsq : x ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ)) *ᵥ x) = (∑ i : Fin N, x i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
        rw [← Finset.sum_mul, sq]
      rw [hsq]; positivity
    refine ⟨G, by convert hA₁_psd.add hJ_psd, ?_⟩
    -- Show rank A₁ ≤ d - 1 by producing q linearly independent vectors in ker A₁
    have hker_ge : q ≤ Module.finrank ℝ (LinearMap.ker A₁.mulVecLin) := by
      haveI : Nonempty (Fin k₀) := ⟨⟨0, by omega⟩⟩
      obtain ⟨uH, huH_norm, huH_eig⟩ := graph_exists_unit_top_eigenvector H
      rw [hH] at huH_eig
      let f : Fin q → Fin N → ℝ := fun t i =>
        if i.val < q * k₀ ∧ i.val / k₀ = t.val then uH ⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩ else 0
      have hf_ker : ∀ t : Fin q, f t ∈ LinearMap.ker A₁.mulVecLin := by
        intro t
        rw [LinearMap.mem_ker]
        ext i
        simp only [A₁, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
        by_cases hi : i.val < q * k₀ ∧ i.val / k₀ = t.val
        · simp only [f, if_pos hi, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
          have hrow := congrFun huH_eig ⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩
          simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
            smul_eq_mul] at hrow
          rw [← hrow]
          symm
          have hsub : ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) * f t j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < q * k₀ ∧ j.val / k₀ = t.val),
                (if G.Adj i j then (1 : ℝ) else 0) * f t j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [f, hj]
          rw [hsub]
          symm
          refine Finset.sum_nbij (fun b : Fin k₀ => ⟨t.val * k₀ + b.val, hidx_lt t b⟩)
            ?_ ?_ ?_ ?_
          · intro b _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hidx_lt_qk t b, ?_⟩
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, add_zero]
          · intro b₁ _ b₂ _ h
            have hv : t.val * k₀ + b₁.val = t.val * k₀ + b₂.val := congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.val % k₀, Nat.mod_lt _ (by omega)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            apply Fin.ext; dsimp only
            have hdm := Nat.div_add_mod j.val k₀; rw [hj.2] at hdm; linarith
          · intro b _
            have hdb : (t.val * k₀ + b.val) / k₀ = t.val := by
              rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, add_zero]
            have hmb : (t.val * k₀ + b.val) % k₀ = b.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
            have hltb : t.val * k₀ + b.val < q * k₀ := by nlinarith [t.isLt, b.isLt]
            have hiff : G.Adj i ⟨t.val * k₀ + b.val, by omega⟩ ↔
                H.Adj ⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩ b := by
              simp only [G, hi.1, hi.2, hltb, hdb, true_and]
              constructor
              · intro h; convert h using 1; exact Fin.ext hmb.symm
              · intro h; convert h using 1; exact Fin.ext hmb
            have hfb : f t ⟨t.val * k₀ + b.val, by omega⟩ = uH b := by
              simp only [f, hltb, hdb, and_self, ite_true]
              congr 1; exact Fin.ext hmb
            rw [hfb]
            by_cases hab : H.Adj ⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩ b
            · rw [if_pos hab, if_pos (hiff.mpr hab)]
            · rw [if_neg hab, if_neg (mt hiff.mp hab)]
        · simp only [f, if_neg hi, mul_zero, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
          symm
          refine Finset.sum_eq_zero (fun j _ => ?_)
          by_cases hj : j.val < q * k₀ ∧ j.val / k₀ = t.val
          · have hnot : ¬ G.Adj i j := fun h => hi ⟨h.1, h.2.2.1.trans hj.2⟩
            simp [hnot]
          · simp [hj]
      let fK : Fin q → LinearMap.ker A₁.mulVecLin := fun t => ⟨f t, hf_ker t⟩
      have hfK_li : LinearIndependent ℝ fK := by
        rw [Fintype.linearIndependent_iff]
        intro c hc t
        have hdot : f t ⬝ᵥ (∑ s : Fin q, c s • f s) = 0 := by
          have h0 : ∑ s : Fin q, c s • f s = 0 := by
            have := congrArg Subtype.val hc
            simpa [fK] using this
          rw [h0, dotProduct_zero]
        rw [dotProduct_sum] at hdot
        have hnorm : f t ⬝ᵥ f t = 1 := by
          rw [← huH_norm]
          simp only [dotProduct]
          have hsub : ∑ i : Fin N, f t i * f t i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < q * k₀ ∧ i.val / k₀ = t.val),
                f t i * f t i := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [f, hi]
          rw [hsub]
          symm
          refine Finset.sum_nbij (fun a : Fin k₀ => ⟨t.val * k₀ + a.val, hidx_lt t a⟩)
            ?_ ?_ ?_ ?_
          · intro a _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hidx_lt_qk t a, ?_⟩
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
          · intro a₁ _ a₂ _ h
            have hv : t.val * k₀ + a₁.val = t.val * k₀ + a₂.val := congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨⟨i.val % k₀, Nat.mod_lt _ (by omega)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            apply Fin.ext; dsimp only
            have hdm := Nat.div_add_mod i.val k₀; rw [hi.2] at hdm; linarith
          · intro a _
            have hda : (t.val * k₀ + a.val) / k₀ = t.val := by
              rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
            have hma : (t.val * k₀ + a.val) % k₀ = a.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
            have hlta : t.val * k₀ + a.val < q * k₀ := by nlinarith [t.isLt, a.isLt]
            simp only [f, hlta, hda, and_self, ite_true]
            congr 2 <;> exact Fin.ext hma.symm
        have horth : ∀ s : Fin q, s ≠ t → f t ⬝ᵥ f s = 0 := by
          intro s hst
          refine Finset.sum_eq_zero (fun i _ => ?_)
          by_cases hi : i.val < q * k₀ ∧ i.val / k₀ = t.val
          · have hns : ¬ (i.val < q * k₀ ∧ i.val / k₀ = s.val) :=
              fun h => hst (Fin.ext (h.2.symm.trans hi.2))
            simp [f, hns]
          · simp [f, hi]
        have hsingle : ∑ s : Fin q, f t ⬝ᵥ (c s • f s) = c t := by
          have hterm : ∀ s : Fin q, f t ⬝ᵥ (c s • f s) = if s = t then c t else 0 := by
            intro s
            rw [dotProduct_smul, smul_eq_mul]
            by_cases h : s = t
            · subst h; rw [if_pos rfl, hnorm, mul_one]
            · rw [if_neg h, horth s h, mul_zero]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rwa [hsingle] at hdot
      simpa [Fintype.card_fin] using hfK_li.fintype_card_le_finrank
    have hA₁_rank : A₁.rank ≤ d - 1 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
      have hr_eq : Module.finrank ℝ (LinearMap.range A₁.mulVecLin) = A₁.rank := rfl
      rw [hr_eq] at hnull
      have hNq : N = (d - 1) + q := by
        have hmul : q * k₀ = (k₀ - 1) * q + q := by
          have : k₀ = (k₀ - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        have hle : (k₀ - 1) * q ≤ d - 1 := Nat.mul_div_le (d - 1) (k₀ - 1)
        calc N = q * k₀ + r := rfl
          _ = ((k₀ - 1) * q + q) + ((d - 1) - (k₀ - 1) * q) := by rw [hmul]
          _ = (d - 1) + q := by rw [add_right_comm, Nat.add_sub_of_le hle]
      omega
    have hJ_rank : J_half.rank ≤ 1 := by
      have hvec : J_half = Matrix.vecMulVec (fun _ : Fin N => (1 / 2 : ℝ)) (fun _ : Fin N => (1 : ℝ)) := by
        ext i j; simp [J_half, Matrix.vecMulVec_apply]
      rw [hvec]
      exact Matrix.rank_vecMulVec_le _ _
    have hadd_rank : (A₁ + J_half).rank ≤ A₁.rank + J_half.rank := by
      change Module.finrank ℝ (LinearMap.range (A₁ + J_half).mulVecLin) ≤
        Module.finrank ℝ (LinearMap.range A₁.mulVecLin) + Module.finrank ℝ (LinearMap.range J_half.mulVecLin)
      rw [Matrix.mulVecLin_add]
      have hle1 := Submodule.finrank_mono (LinearMap.range_add_le A₁.mulVecLin J_half.mulVecLin)
      have hle2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A₁.mulVecLin) (LinearMap.range J_half.mulVecLin)
      omega
    convert (show (A₁ + J_half).rank ≤ d by omega)

-- ============================================================================
-- Section 3: Lemma 5.1 (claim_10), Lemma 5.3 (claim_11), Theorem 2.1 (claim_3)
-- ============================================================================

/-- Proof of claim_10 (Lemma 5.1). -/
theorem prove_claim_10 : claim_10 := by
  intro α hα0 hα1 d N v hv K hK
  set w : Fin d → ℝ := ∑ i ∈ K, v i
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  have hexp : w ⬝ᵥ w = (K.card : ℝ) - (K.card : ℝ) * ((K.card : ℝ) - 1) * α := by
    have h1 : w ⬝ᵥ w = ∑ i ∈ K, ∑ j ∈ K, v i ⬝ᵥ v j := by
      simp only [w, sum_dotProduct]
      exact Finset.sum_congr rfl (fun i _ => dotProduct_sum _ _ _)
    rw [h1]
    have hterm : ∀ i ∈ K, ∀ j ∈ K, v i ⬝ᵥ v j = if i = j then 1 else -α := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, hv.1 i]
      · rw [if_neg hij]
        exact (hK hi hj hij).2
    have h2 : ∑ i ∈ K, ∑ j ∈ K, v i ⬝ᵥ v j =
        ∑ i ∈ K, ∑ j ∈ K, (if i = j then (1 : ℝ) else -α) :=
      Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hterm i hi j hj))
    rw [h2]
    have hsplit : ∀ i ∈ K, ∑ j ∈ K, (if i = j then (1 : ℝ) else -α) = 1 - ((K.card : ℝ) - 1) * α := by
      intro i hi
      have hrew : ∀ j ∈ K, (if i = j then (1 : ℝ) else -α) = (if j = i then 1 + α else 0) + (-α) := by
        intro j _
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' K i, if_pos hi,
          Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp] at hnn
  by_cases hK0 : K.card = 0
  · rw [hK0, Nat.cast_zero]; positivity
  · have hKpos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK0
    have hmul : (K.card : ℝ) * (1 - ((K.card : ℝ) - 1) * α) ≥ 0 := by linarith
    have h1 : 1 - ((K.card : ℝ) - 1) * α ≥ 0 := nonneg_of_mul_nonneg_right hmul hKpos
    have h2 : ((K.card : ℝ) - 1) * α ≤ 1 := by linarith
    have h3 : (K.card : ℝ) - 1 ≤ α⁻¹ := by
      rw [← one_div, le_div_iff₀ hα0]; linarith
    linarith

/-- Proof of claim_11 (Lemma 5.3). -/
theorem prove_claim_11 : claim_11 := by
  intro α hα0 hα1
  dsimp only
  set lam := (1 - α) / (2 * α)
  have hlam_pos : 0 < lam := by simp only [lam]; positivity
  set D : ℕ := ⌈lam ^ 2⌉₊ + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hsqrtD_gt : lam < Real.sqrt (D : ℝ) := by
    have h1 : lam ^ 2 < (D : ℝ) := by
      have hc : lam ^ 2 ≤ (⌈lam ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have : (D : ℝ) = (⌈lam ^ 2⌉₊ : ℝ) + 1 := by exact_mod_cast rfl
      linarith
    have h2 : Real.sqrt (lam ^ 2) < Real.sqrt (D : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq hlam_pos.le] at h2
  set M₁ : ℕ := max (⌈2 * lam ^ 2⌉₊ + 2)
    (⌈lam * ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam))⌉₊ + 1)
  set M₂ : ℕ := ⌈2 * lam ^ 2 + 2 * lam⌉₊ + 1
  refine ⟨M₁, M₂, by omega, by omega, ?_⟩
  intro d N v hv
  set G := assocGraph α v
  set M : Matrix (Fin N) (Fin N) ℝ :=
    lam • (1 : Matrix (Fin N) (Fin N) ℝ) - G.adjMatrix ℝ +
      (1 / 2 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ))
  have hM_psd : M.PosSemidef := (assocGraph_matrix_posSemidef hα0 v hv).1
  have hM_quad : ∀ w : Fin N → ℝ,
      0 ≤ lam * (w ⬝ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) + (1 / 2) * (∑ i : Fin N, w i) ^ 2 := by
    intro w
    have hq := hM_psd.dotProduct_mulVec_nonneg w
    simp only [star_trivial, M, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    have hJ : w ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ)) *ᵥ w) = (∑ i : Fin N, w i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
      rw [← Finset.sum_mul, sq]
    rwa [hJ] at hq
  intro X hX_indep hX_card
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by
    have : 1 ≤ X.card := by omega
    exact_mod_cast this
  constructor
  · -- Part (a): max degree of C_X(∅) is at most ⌈lam^2⌉
    intro u hu
    by_contra hgt
    push_neg at hgt
    have hD_le : D ≤ ((C_X G X ∅).filter (fun w => G.Adj u w)).card := by omega
    obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hD_le
    have hu_notX : u ∉ X := (mem_C_X.mp hu).1
    have hu_noX : ∀ x ∈ X, ¬ G.Adj u x := fun x hx =>
      (mem_C_X.mp hu).2.2 x hx (Finset.notMem_empty x)
    have hL_in : ∀ l ∈ L, l ∈ C_X G X ∅ ∧ G.Adj u l := fun l hl => by
      have := Finset.mem_filter.mp (hL_sub hl); exact this
    have hu_notL : u ∉ L := fun h => G.loopless.irrefl u (hL_in u h).2
    have hL_disjX : Disjoint L X := Finset.disjoint_left.mpr (fun l hl =>
      (mem_C_X.mp (hL_in l hl).1).1)
    -- Test vector w: √D on u, 1 on L, -(D + √D)/|X| on X, 0 elsewhere
    let w : Fin N → ℝ := fun i =>
      if i = u then Real.sqrt (D : ℝ)
      else if i ∈ L then 1
      else if i ∈ X then -((D : ℝ) + Real.sqrt (D : ℝ)) / (X.card : ℝ)
      else 0
    have hw_sum : ∑ i : Fin N, w i = 0 := by
      have hdisj1 : Disjoint ({u} : Finset (Fin N)) L := Finset.disjoint_singleton_left.mpr hu_notL
      have hdisj2 : Disjoint ({u} ∪ L) X :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hu_notX, hL_disjX⟩
      have hsub : ∑ i : Fin N, w i = ∑ i ∈ ({u} ∪ L) ∪ X, w i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hi
        simp [w, hi.1.1, hi.1.2, hi.2]
      rw [hsub, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      have hwu : w u = Real.sqrt (D : ℝ) := by simp [w]
      have hwL : ∑ i ∈ L, w i = (D : ℝ) := by
        have h1 : ∀ i ∈ L, w i = 1 := fun i hi => by
          have hne : i ≠ u := fun h => hu_notL (h ▸ hi)
          simp [w, hne, hi]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hL_card]
      have hwX : ∑ i ∈ X, w i = -((D : ℝ) + Real.sqrt (D : ℝ)) := by
        have h1 : ∀ i ∈ X, w i = -((D : ℝ) + Real.sqrt (D : ℝ)) / (X.card : ℝ) := fun i hi => by
          have hne : i ≠ u := fun h => hu_notX (h ▸ hi)
          have hnl : i ∉ L := Finset.disjoint_right.mp hL_disjX hi
          simp [w, hne, hnl, hi]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hX_pos.ne']
      rw [hwu, hwL, hwX]; ring
    have hw_norm : w ⬝ᵥ w = 2 * (D : ℝ) + ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (X.card : ℝ) := by
      have hdisj1 : Disjoint ({u} : Finset (Fin N)) L := Finset.disjoint_singleton_left.mpr hu_notL
      have hdisj2 : Disjoint ({u} ∪ L) X :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hu_notX, hL_disjX⟩
      simp only [dotProduct]
      have hsub : ∑ i : Fin N, w i * w i = ∑ i ∈ ({u} ∪ L) ∪ X, w i * w i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hi
        simp [w, hi.1.1, hi.1.2, hi.2]
      rw [hsub, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      have hwu : w u * w u = (D : ℝ) := by simp [w, Real.mul_self_sqrt hD_pos.le]
      have hwL : ∑ i ∈ L, w i * w i = (D : ℝ) := by
        have h1 : ∀ i ∈ L, w i * w i = 1 := fun i hi => by
          have hne : i ≠ u := fun h => hu_notL (h ▸ hi)
          simp [w, hne, hi]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hL_card]
      have hwX : ∑ i ∈ X, w i * w i = ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (X.card : ℝ) := by
        have h1 : ∀ i ∈ X, w i * w i = (((D : ℝ) + Real.sqrt (D : ℝ)) / (X.card : ℝ)) ^ 2 := fun i hi => by
          have hne : i ≠ u := fun h => hu_notX (h ▸ hi)
          have hnl : i ∉ L := Finset.disjoint_right.mp hL_disjX hi
          simp [w, hne, hnl, hi]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, div_pow, sq (X.card : ℝ),
            mul_div_assoc', mul_div_mul_left _ _ hX_pos.ne']
      rw [hwu, hwL, hwX]; ring
    have hw_adj : 2 * (D : ℝ) * Real.sqrt (D : ℝ) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
      rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
      -- Every nonzero edge term has both endpoints in {u} ∪ L, where w ≥ 0
      have hnn : ∀ i j : Fin N, 0 ≤ if G.Adj i j then w i * w j else 0 := by
        intro i j
        split_ifs with hij
        · by_cases hi : i = u ∨ i ∈ L
          · by_cases hj : j = u ∨ j ∈ L
            · have hwi : 0 ≤ w i := by
                rcases hi with rfl | h
                · simp [w, Real.sqrt_nonneg]
                · have hne : i ≠ u := fun h' => hu_notL (h' ▸ h)
                  simp [w, hne, h]
              have hwj : 0 ≤ w j := by
                rcases hj with rfl | h
                · simp [w, Real.sqrt_nonneg]
                · have hne : j ≠ u := fun h' => hu_notL (h' ▸ h)
                  simp [w, hne, h]
              exact mul_nonneg hwi hwj
            · push_neg at hj
              by_cases hjX : j ∈ X
              · exfalso
                rcases hi with rfl | h
                · exact hu_noX j hjX hij
                · exact (mem_C_X.mp (hL_in i h).1).2.2 j hjX (Finset.notMem_empty j) hij
              · simp [w, hj.1, hj.2, hjX]
          · push_neg at hi
            by_cases hiX : i ∈ X
            · by_cases hj : j = u ∨ j ∈ L
              · exfalso
                rcases hj with rfl | h
                · exact hu_noX i hiX ((G.adj_comm _ _).mp hij)
                · exact (mem_C_X.mp (hL_in j h).1).2.2 i hiX (Finset.notMem_empty i) ((G.adj_comm _ _).mp hij)
              · push_neg at hj
                by_cases hjX : j ∈ X
                · exact absurd hij (hX_indep hiX hjX (G.ne_of_adj hij))
                · simp [w, hj.1, hj.2, hjX]
            · simp [w, hi.1, hi.2, hiX]
        · exact le_rfl
      -- Lower bound by pairs (u, l) and (l, u) for l ∈ L
      have hdisj1 : Disjoint ({u} : Finset (Fin N)) L := Finset.disjoint_singleton_left.mpr hu_notL
      calc 2 * (D : ℝ) * Real.sqrt (D : ℝ)
          = (∑ l ∈ L, Real.sqrt (D : ℝ)) + (∑ l ∈ L, Real.sqrt (D : ℝ)) := by
            rw [Finset.sum_const, hL_card, nsmul_eq_mul]; ring
        _ = (∑ l ∈ L, if G.Adj u l then w u * w l else 0) +
            (∑ l ∈ L, if G.Adj l u then w l * w u else 0) := by
            congr 1
            · refine Finset.sum_congr rfl (fun l hl => ?_)
              have hne : l ≠ u := fun h => hu_notL (h ▸ hl)
              rw [if_pos (hL_in l hl).2]; simp [w, hne, hl]
            · refine Finset.sum_congr rfl (fun l hl => ?_)
              have hne : l ≠ u := fun h => hu_notL (h ▸ hl)
              rw [if_pos ((G.adj_comm _ _).mp (hL_in l hl).2)]; simp [w, hne, hl]
        _ ≤ (∑ j : Fin N, if G.Adj u j then w u * w j else 0) +
            (∑ l ∈ L, ∑ j : Fin N, if G.Adj l j then w l * w j else 0) := by
            refine add_le_add ?_ ?_
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) (fun j _ _ => hnn u j)
            · refine Finset.sum_le_sum (fun l _ => ?_)
              exact Finset.single_le_sum (fun j _ => hnn l j) (Finset.mem_univ u)
        _ = ∑ i ∈ ({u} ∪ L), ∑ j : Fin N, if G.Adj i j then w i * w j else 0 := by
            rw [Finset.sum_union hdisj1, Finset.sum_singleton]
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then w i * w j else 0 := by
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => Finset.sum_nonneg (fun j _ => hnn i j))
    have hq := hM_quad w
    rw [hw_sum, hw_norm] at hq
    have hX_big : lam * ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam)) < (X.card : ℝ) := by
      have h1 : lam * ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam)) ≤
          (⌈lam * ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam))⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈lam * ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam))⌉₊ + 1 : ℕ) ≤ X.card := by
        omega
      have h2R : (⌈lam * ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam))⌉₊ : ℝ) + 1 ≤
          (X.card : ℝ) := by exact_mod_cast h2
      linarith
    have hden_pos : 0 < 2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam) := by
      have : 0 < Real.sqrt (D : ℝ) - lam := by linarith
      positivity
    have hmul : lam * ((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 < (X.card : ℝ) * (2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam)) :=
      (div_lt_iff₀ hden_pos).mp hX_big
    have hdiv : lam * (((D : ℝ) + Real.sqrt (D : ℝ)) ^ 2 / (X.card : ℝ)) < 2 * (D : ℝ) * (Real.sqrt (D : ℝ) - lam) := by
      rw [← mul_div_assoc, div_lt_iff₀ hX_pos]; linarith
    linarith
  · -- Part (b): |C_X(Y)| ≤ M₂ for nonempty proper subset Y ⊂ X
    intro Y hYne hYss
    have hYsub : Y ⊆ X := hYss.subset
    set Z := X \ Y
    have hZne : Z.Nonempty := Finset.sdiff_nonempty.mpr (fun h => hYss.not_subset h)
    set C := C_X G X Y
    set a : ℝ := (Y.card : ℝ)
    set b : ℝ := (Z.card : ℝ)
    set c : ℝ := (C.card : ℝ)
    have ha_pos : 1 ≤ a := by change (1 : ℝ) ≤ (Y.card : ℝ); exact_mod_cast (show 1 ≤ Y.card from hYne.card_pos)
    have hb_pos : 1 ≤ b := by change (1 : ℝ) ≤ (Z.card : ℝ); exact_mod_cast (show 1 ≤ Z.card from hZne.card_pos)
    have hc_nn : 0 ≤ c := by positivity
    have hab_sum : a + b = (X.card : ℝ) := by
      have hYZ : Y.card + Z.card = X.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hYsub]
      change (Y.card : ℝ) + (Z.card : ℝ) = (X.card : ℝ)
      exact_mod_cast hYZ
    -- Quadratic form bound for any real x, y, z
    have hquad_xyz : ∀ x y z : ℝ,
        0 ≤ lam * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) - 2 * a * c * x * z +
          (1 / 2) * (a * x + b * y + c * z) ^ 2 := by
      intro x y z
      have hdisjYZ : Disjoint Y Z := Finset.disjoint_sdiff
      have hdisjXC : Disjoint X C := Finset.disjoint_right.mpr (fun v hv => (mem_C_X.mp hv).1)
      have hdisjYZC : Disjoint (Y ∪ Z) C := by rwa [Finset.union_sdiff_of_subset hYsub]
      let w : Fin N → ℝ := fun i =>
        if i ∈ Y then x else if i ∈ Z then y else if i ∈ C then z else 0
      have hw_sum : ∑ i : Fin N, w i = a * x + b * y + c * z := by
        have hsub : ∑ i : Fin N, w i = ∑ i ∈ (Y ∪ Z) ∪ C, w i := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          simp only [Finset.mem_union, not_or] at hi; simp [w, hi.1.1, hi.1.2, hi.2]
        rw [hsub, Finset.sum_union hdisjYZC, Finset.sum_union hdisjYZ]
        have h1 : ∑ i ∈ Y, w i = a * x := by
          rw [Finset.sum_congr rfl (fun i hi => show w i = x by simp only [w, if_pos hi]),
              Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ i ∈ Z, w i = b * y := by
          rw [Finset.sum_congr rfl (fun i hi => show w i = y by
            have hny : i ∉ Y := Finset.disjoint_right.mp hdisjYZ hi
            simp only [w, if_neg hny, if_pos hi]), Finset.sum_const, nsmul_eq_mul]
        have h3 : ∑ i ∈ C, w i = c * z := by
          rw [Finset.sum_congr rfl (fun i hi => show w i = z by
            have hnx : i ∉ X := (mem_C_X.mp hi).1
            have hny : i ∉ Y := fun h => hnx (hYsub h)
            have hnz : i ∉ Z := fun h => hnx (Finset.sdiff_subset h)
            simp only [w, if_neg hny, if_neg hnz, if_pos hi]), Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2, h3]
      have hw_norm : w ⬝ᵥ w = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 := by
        simp only [dotProduct]
        have hsub : ∑ i : Fin N, w i * w i = ∑ i ∈ (Y ∪ Z) ∪ C, w i * w i := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          simp only [Finset.mem_union, not_or] at hi; simp [w, hi.1.1, hi.1.2, hi.2]
        rw [hsub, Finset.sum_union hdisjYZC, Finset.sum_union hdisjYZ]
        have h1 : ∑ i ∈ Y, w i * w i = a * x ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi => show w i * w i = x ^ 2 by simp only [w, if_pos hi, sq]),
              Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ i ∈ Z, w i * w i = b * y ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi => show w i * w i = y ^ 2 by
            have hny : i ∉ Y := Finset.disjoint_right.mp hdisjYZ hi
            simp only [w, if_neg hny, if_pos hi, sq]), Finset.sum_const, nsmul_eq_mul]
        have h3 : ∑ i ∈ C, w i * w i = c * z ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi => show w i * w i = z ^ 2 by
            have hnx : i ∉ X := (mem_C_X.mp hi).1
            have hny : i ∉ Y := fun h => hnx (hYsub h)
            have hnz : i ∉ Z := fun h => hnx (Finset.sdiff_subset h)
            simp only [w, if_neg hny, if_neg hnz, if_pos hi, sq]), Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2, h3]
      have hw_adj : 2 * a * c * x * z ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
        rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
        -- Partition by Y ∪ Z ∪ C; only Y-C, C-Y, and C-C edges exist
        have hsub : ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then w i * w j else 0) =
            ∑ i ∈ (Y ∪ Z) ∪ C, ∑ j ∈ (Y ∪ Z) ∪ C, (if G.Adj i j then w i * w j else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_ |>.trans ?_
          · intro i _ hi
            simp only [Finset.mem_union, not_or] at hi
            refine Finset.sum_eq_zero (fun j _ => by simp [w, hi.1.1, hi.1.2, hi.2])
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
            simp only [Finset.mem_union, not_or] at hj
            simp [w, hj.1.1, hj.1.2, hj.2]
        rw [hsub]
        have hrowY : ∀ i ∈ Y, ∑ j ∈ (Y ∪ Z) ∪ C, (if G.Adj i j then w i * w j else 0) = c * (x * z) := by
          intro i hi
          rw [Finset.sum_union hdisjYZC, Finset.sum_union hdisjYZ]
          have h1 : ∑ j ∈ Y, (if G.Adj i j then w i * w j else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => if_neg (fun h => hX_indep (hYsub hi) (hYsub hj) (G.ne_of_adj h) h))
          have h2 : ∑ j ∈ Z, (if G.Adj i j then w i * w j else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => if_neg (fun h => hX_indep (hYsub hi) (Finset.sdiff_subset hj) (G.ne_of_adj h) h))
          have h3 : ∑ j ∈ C, (if G.Adj i j then w i * w j else 0) = c * (x * z) := by
            have ht : ∀ j ∈ C, (if G.Adj i j then w i * w j else 0) = x * z := fun j hj => by
              have hadj : G.Adj i j := (G.adj_comm _ _).mp ((mem_C_X.mp hj).2.1 i hi)
              have hnx : j ∉ X := (mem_C_X.mp hj).1
              have hny : j ∉ Y := fun h => hnx (hYsub h)
              have hnz : j ∉ Z := fun h => hnx (Finset.sdiff_subset h)
              rw [if_pos hadj]; simp [w, hi, hny, hnz, hj]
            rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
          rw [h1, h2, h3, zero_add, zero_add]
        have hrowZ : ∀ i ∈ Z, ∑ j ∈ (Y ∪ Z) ∪ C, (if G.Adj i j then w i * w j else 0) = 0 := by
          intro i hi
          rw [Finset.sum_union hdisjYZC, Finset.sum_union hdisjYZ]
          have h1 : ∑ j ∈ Y, (if G.Adj i j then w i * w j else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => if_neg (fun h => hX_indep (Finset.sdiff_subset hi) (hYsub hj) (G.ne_of_adj h) h))
          have h2 : ∑ j ∈ Z, (if G.Adj i j then w i * w j else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => if_neg (fun h => hX_indep (Finset.sdiff_subset hi) (Finset.sdiff_subset hj) (G.ne_of_adj h) h))
          have h3 : ∑ j ∈ C, (if G.Adj i j then w i * w j else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => if_neg (fun h =>
              (mem_C_X.mp hj).2.2 i (Finset.sdiff_subset hi) (Finset.mem_sdiff.mp hi).2 ((G.adj_comm _ _).mp h)))
          rw [h1, h2, h3]; ring
        have hrowC : ∀ i ∈ C, a * (x * z) ≤ ∑ j ∈ (Y ∪ Z) ∪ C, (if G.Adj i j then w i * w j else 0) := by
          intro i hi
          rw [Finset.sum_union hdisjYZC, Finset.sum_union hdisjYZ]
          have hnx : i ∉ X := (mem_C_X.mp hi).1
          have hny : i ∉ Y := fun h => hnx (hYsub h)
          have hnz : i ∉ Z := fun h => hnx (Finset.sdiff_subset h)
          have h1 : ∑ j ∈ Y, (if G.Adj i j then w i * w j else 0) = a * (x * z) := by
            have ht : ∀ j ∈ Y, (if G.Adj i j then w i * w j else 0) = x * z := fun j hj => by
              rw [if_pos ((mem_C_X.mp hi).2.1 j hj)]
              simp [w, hny, hnz, hi, hj]; ring
            rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ j ∈ Z, (if G.Adj i j then w i * w j else 0) = 0 :=
            Finset.sum_eq_zero (fun j hj => if_neg
              ((mem_C_X.mp hi).2.2 j (Finset.sdiff_subset hj) (Finset.mem_sdiff.mp hj).2))
          have h3 : 0 ≤ ∑ j ∈ C, (if G.Adj i j then w i * w j else 0) := by
            refine Finset.sum_nonneg (fun j hj => ?_)
            split_ifs
            · have hjnx : j ∉ X := (mem_C_X.mp hj).1
              have hjny : j ∉ Y := fun h => hjnx (hYsub h)
              have hjnz : j ∉ Z := fun h => hjnx (Finset.sdiff_subset h)
              simp [w, hny, hnz, hi, hjny, hjnz, hj, mul_self_nonneg]
            · exact le_rfl
          linarith
        rw [Finset.sum_union hdisjYZC, Finset.sum_union hdisjYZ]
        have hSY : ∑ i ∈ Y, ∑ j ∈ (Y ∪ Z) ∪ C, (if G.Adj i j then w i * w j else 0) = a * (c * (x * z)) := by
          rw [Finset.sum_congr rfl hrowY, Finset.sum_const, nsmul_eq_mul]
        have hSZ : ∑ i ∈ Z, ∑ j ∈ (Y ∪ Z) ∪ C, (if G.Adj i j then w i * w j else 0) = 0 :=
          Finset.sum_eq_zero hrowZ
        have hSC : c * (a * (x * z)) ≤ ∑ i ∈ C, ∑ j ∈ (Y ∪ Z) ∪ C, (if G.Adj i j then w i * w j else 0) := by
          calc c * (a * (x * z)) = ∑ _i ∈ C, a * (x * z) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum hrowC
        linarith
      have hq := hM_quad w
      rw [hw_sum, hw_norm] at hq
      linarith
    -- Optimize y = -(a x + c z) / (b + 2 lam), then check discriminant of quadratic in (x, z)
    have hden : 0 < b + 2 * lam := by linarith
    have hquad_xz : ∀ x z : ℝ,
        0 ≤ (lam * a + lam * a ^ 2 / (b + 2 * lam)) * x ^ 2 -
          2 * ((b + lam) / (b + 2 * lam) * a * c) * x * z +
          (lam * c + lam * c ^ 2 / (b + 2 * lam)) * z ^ 2 := by
      intro x z
      have h := hquad_xyz x (-(a * x + c * z) / (b + 2 * lam)) z
      have hid : lam * (a * x ^ 2 + b * (-(a * x + c * z) / (b + 2 * lam)) ^ 2 + c * z ^ 2) -
          2 * a * c * x * z + (1 / 2) * (a * x + b * (-(a * x + c * z) / (b + 2 * lam)) + c * z) ^ 2 =
          (lam * a + lam * a ^ 2 / (b + 2 * lam)) * x ^ 2 -
            2 * ((b + lam) / (b + 2 * lam) * a * c) * x * z +
            (lam * c + lam * c ^ 2 / (b + 2 * lam)) * z ^ 2 := by
        field_simp; ring
      linarith
    -- Evaluate at x = B, z = A where A = coeff of x^2 > 0
    set A_q := lam * a + lam * a ^ 2 / (b + 2 * lam)
    set B_q := (b + lam) / (b + 2 * lam) * a * c
    set C_q := lam * c + lam * c ^ 2 / (b + 2 * lam)
    have hA_pos : 0 < A_q := by positivity
    have hdisc_eval := hquad_xz B_q A_q
    have hdisc_fac : A_q * B_q ^ 2 - 2 * B_q * B_q * A_q + C_q * A_q ^ 2 = A_q * (A_q * C_q - B_q ^ 2) := by
      ring
    have hB2_le : B_q ^ 2 ≤ A_q * C_q := by
      have h1 : 0 ≤ A_q * (A_q * C_q - B_q ^ 2) := by linarith
      have h2 : 0 ≤ A_q * C_q - B_q ^ 2 := nonneg_of_mul_nonneg_right h1 hA_pos
      linarith
    -- Multiply through by (b + 2 lam)^2 and cancel a * (b + 2 lam) > 0
    have hstep1 : (b + lam) ^ 2 * a ^ 2 * c ^ 2 ≤
        (lam * a * (b + 2 * lam) + lam * a ^ 2) * (lam * c * (b + 2 * lam) + lam * c ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hB2_le (sq_nonneg (b + 2 * lam))
      have hlhs : B_q ^ 2 * (b + 2 * lam) ^ 2 = (b + lam) ^ 2 * a ^ 2 * c ^ 2 := by
        simp only [B_q]; field_simp
      have hrhs : A_q * C_q * (b + 2 * lam) ^ 2 =
          (lam * a * (b + 2 * lam) + lam * a ^ 2) * (lam * c * (b + 2 * lam) + lam * c ^ 2) := by
        simp only [A_q, C_q]; field_simp
      linarith
    by_cases hc0 : C.card = 0
    · omega
    · have hc_pos : 0 < c := by change (0 : ℝ) < (C.card : ℝ); exact_mod_cast Nat.pos_of_ne_zero hc0
      have hstep2 : (b + lam) ^ 2 * a * c ≤
          (lam * (a + b + 2 * lam)) * (lam * (c + b + 2 * lam)) := by
        have hfac : a * c * ((b + lam) ^ 2 * a * c) ≤
            a * c * ((lam * (a + b + 2 * lam)) * (lam * (c + b + 2 * lam))) := by linarith
        exact le_of_mul_le_mul_left hfac (mul_pos (by linarith) hc_pos)
      have hstep3 : c * (a * b - lam ^ 2) ≤ lam ^ 2 * (a + b + 2 * lam) := by
        have hfac : (b + 2 * lam) * (c * (a * b - lam ^ 2)) ≤
            (b + 2 * lam) * (lam ^ 2 * (a + b + 2 * lam)) := by linarith
        exact le_of_mul_le_mul_left hfac hden
      have hab_ge : a + b - 1 ≤ a * b := by nlinarith
      have hX_ge : 2 * lam ^ 2 + 2 ≤ a + b := by
        have h1 : 2 * lam ^ 2 ≤ (⌈2 * lam ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 * lam ^ 2⌉₊ + 2 : ℕ) ≤ X.card := by omega
        have h2R : (⌈2 * lam ^ 2⌉₊ : ℝ) + 2 ≤ a + b := by rw [hab_sum]; exact_mod_cast h2
        linarith
      have hab_sub : (a + b) / 2 ≤ a * b - lam ^ 2 := by linarith
      have hc_le : c ≤ 2 * lam ^ 2 + 2 * lam := by
        have h1 : c * ((a + b) / 2) ≤ lam ^ 2 * (a + b + 2 * lam) :=
          le_trans (mul_le_mul_of_nonneg_left hab_sub hc_nn) hstep3
        have h2 : lam ^ 2 * (a + b + 2 * lam) ≤ (2 * lam ^ 2 + 2 * lam) * ((a + b) / 2) := by
          have : (2 * lam ^ 2 + 2 * lam) * ((a + b) / 2) - lam ^ 2 * (a + b + 2 * lam) =
              lam * (a + b - 2 * lam ^ 2) := by ring
          have : 0 ≤ lam * (a + b - 2 * lam ^ 2) := mul_nonneg hlam_pos.le (by linarith)
          linarith
        have h3 : c * ((a + b) / 2) ≤ (2 * lam ^ 2 + 2 * lam) * ((a + b) / 2) := le_trans h1 h2
        exact le_of_mul_le_mul_right h3 (by linarith)
      have hc_ceil : C.card ≤ ⌈2 * lam ^ 2 + 2 * lam⌉₊ := by
        have h1 : (C.card : ℝ) ≤ (⌈2 * lam ^ 2 + 2 * lam⌉₊ : ℝ) := le_trans hc_le (Nat.le_ceil _)
        exact_mod_cast h1
      omega

/-- Ramsey's theorem: every sufficiently large graph has an a-clique or a b-independent set. -/
theorem ramsey_clique_or_indep (a b : ℕ) :
    ∃ R : ℕ, ∀ (V : Type*) [Fintype V], R < Fintype.card V → ∀ G : SimpleGraph V,
      (∃ K : Finset V, K.card = a ∧ G.IsClique (K : Set V)) ∨
      (∃ I : Finset V, I.card = b ∧ G.IsIndepSet (I : Set V)) := by
  induction hsum : a + b generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    refine ⟨0, fun V _ _ G => Or.inl ⟨∅, rfl, by simp⟩⟩
  | succ s ih =>
    rcases a with _ | a
    · refine ⟨0, fun V _ _ G => Or.inl ⟨∅, rfl, by simp⟩⟩
    rcases b with _ | b
    · refine ⟨0, fun V _ _ G => Or.inr ⟨∅, rfl, by simp⟩⟩
    obtain ⟨R₁, hR₁⟩ := ih a (b + 1) (by omega)
    obtain ⟨R₂, hR₂⟩ := ih (a + 1) b (by omega)
    refine ⟨R₁ + R₂ + 1, fun V _ hcard G => ?_⟩
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    set N₁ : Finset V := Finset.univ.filter (fun u => G.Adj v₀ u)
    set N₂ : Finset V := Finset.univ.filter (fun u => u ≠ v₀ ∧ ¬ G.Adj v₀ u)
    have hpart : N₁.card + N₂.card + 1 = Fintype.card V := by
      have hdisj1 : Disjoint N₁ N₂ := Finset.disjoint_left.mpr (fun u h1 h2 =>
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2)
      have hv1 : v₀ ∉ N₁ := fun h => G.loopless.irrefl v₀ (Finset.mem_filter.mp h).2
      have hv2 : v₀ ∉ N₂ := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have hunion : insert v₀ (N₁ ∪ N₂) = Finset.univ := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_union, N₁, N₂, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases hu : u = v₀
        · left; exact hu
        · right; by_cases hadj : G.Adj v₀ u
          · left; exact hadj
          · right; exact ⟨hu, hadj⟩
      have hc := congrArg Finset.card hunion
      rw [Finset.card_insert_of_notMem (by simp [hv1, hv2]), Finset.card_union_of_disjoint hdisj1,
          Finset.card_univ] at hc
      omega
    by_cases h1 : R₁ < N₁.card
    · have hc1 : R₁ < Fintype.card N₁ := by rwa [Fintype.card_coe]
      rcases hR₁ N₁ hc1 (G.induce (N₁ : Set V)) with ⟨K, hKc, hK⟩ | ⟨I, hIc, hI⟩
      · left
        set K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
        have hv0K' : v₀ ∉ K' := by
          simp only [K', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro u _ hu; exact G.loopless.irrefl v₀ (hu ▸ (Finset.mem_filter.mp u.2).2)
        refine ⟨insert v₀ K', ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv0K', Finset.card_map, hKc]
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, K',
            Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
          rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp y'.2).2
          · exact (G.adj_comm _ _).mp (Finset.mem_filter.mp x'.2).2
          · exact hK hx' hy' (fun h => hxy (congrArg Subtype.val h))
      · right
        set I' : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
        refine ⟨I', by rw [Finset.card_map, hIc], ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_coe, I', Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
        exact hI hx' hy' (fun h => hxy (congrArg Subtype.val h))
    · have h2 : R₂ < N₂.card := by omega
      have hc2 : R₂ < Fintype.card N₂ := by rwa [Fintype.card_coe]
      rcases hR₂ N₂ hc2 (G.induce (N₂ : Set V)) with ⟨K, hKc, hK⟩ | ⟨I, hIc, hI⟩
      · left
        set K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
        refine ⟨K', by rw [Finset.card_map, hKc], ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_coe, K', Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
        exact hK hx' hy' (fun h => hxy (congrArg Subtype.val h))
      · right
        set I' : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
        have hv0I' : v₀ ∉ I' := by
          simp only [I', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro u _ hu; exact (Finset.mem_filter.mp u.2).2.1 hu
        refine ⟨insert v₀ I', ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv0I', Finset.card_map, hIc]
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, I',
            Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
          rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp y'.2).2.2
          · exact fun h => (Finset.mem_filter.mp x'.2).2.2 ((G.adj_comm _ _).mp h)
          · exact hI hx' hy' (fun h => hxy (congrArg Subtype.val h))

/-- Proof of claim_3 (Theorem 2.1). -/
theorem prove_claim_3 : claim_3 := by
  intro α hα0 hα1
  set lam := (1 - α) / (2 * α)
  set M₀ : ℕ := ⌈α⁻¹⌉₊ + 2
  obtain ⟨M₁, M₂, hM₁, hM₂, hLem53⟩ := prove_claim_11 α hα0 hα1
  obtain ⟨R, hRamsey⟩ := ramsey_clique_or_indep M₀ (2 * M₁)
  set M : ℕ := 2 * M₁ + 2 ^ (2 * M₁) * M₂
  set Δ : ℕ := max R (⌈lam ^ 2⌉₊ + M)
  refine ⟨Δ, fun d N v hv => ?_⟩
  by_cases hNR : N ≤ R
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
    calc (Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ((1 : ℝ) • v i) ⬝ᵥ ((1 : ℝ) • v j) = -α)).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := Finset.card_fin N
      _ ≤ Δ := by omega
  · push_neg at hNR
    set G₀ := assocGraph α v
    have hcardN : R < Fintype.card (Fin N) := by rwa [Fintype.card_fin]
    have hno_clique : ¬ ∃ K : Finset (Fin N), K.card = M₀ ∧ G₀.IsClique (K : Set (Fin N)) := by
      rintro ⟨K, hKc, hK⟩
      have hbd := prove_claim_10 α hα0 hα1 d N v hv K hK
      have h1 : α⁻¹ ≤ (⌈α⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (K.card : ℝ) = (⌈α⁻¹⌉₊ : ℝ) + 2 := by rw [hKc]; exact_mod_cast rfl
      linarith
    obtain ⟨V₁, hV₁_card, hV₁_indep⟩ :
        ∃ V₁ : Finset (Fin N), V₁.card = 2 * M₁ ∧ G₀.IsIndepSet (V₁ : Set (Fin N)) := by
      rcases hRamsey (Fin N) hcardN G₀ with hcl | hind
      · exact absurd hcl hno_clique
      · exact hind
    -- Switch vertices outside V₁ adjacent to more than half of V₁
    let s : Fin N → ℝ := fun i =>
      if i ∉ V₁ ∧ M₁ < (V₁.filter (fun u => G₀.Adj i u)).card then -1 else 1
    have hs_sign : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
      simp only [s]; split_ifs <;> simp
    let w : Fin N → Fin d → ℝ := fun i => s i • v i
    have hw_eq : IsEquiangularVecs α w := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv.1 i, mul_one]
        rcases hs_sign i with h | h <;> rw [h] <;> norm_num
      · simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [abs_mul, abs_mul, hv.2 i j hij]
        rcases hs_sign i with h1 | h1 <;> rcases hs_sign j with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
    set G := assocGraph α w
    have hs_V₁ : ∀ u ∈ V₁, s u = 1 := fun u hu => by simp [s, hu]
    have hV₁_indep_G : G.IsIndepSet (V₁ : Set (Fin N)) := by
      intro x hx y hy hxy hadj
      have h1 : v x ⬝ᵥ v y = -α := by
        have h2 := hadj.2
        simp only [w, hs_V₁ x hx, hs_V₁ y hy, one_smul] at h2
        exact h2
      exact hV₁_indep hx hy hxy ⟨hxy, h1⟩
    -- After switching, every vertex i ∉ V₁ has at most M₁ neighbors in V₁ in G
    have hdeg_V₁ : ∀ i : Fin N, i ∉ V₁ → (V₁.filter (fun u => G.Adj i u)).card ≤ M₁ := by
      intro i hi
      by_cases hflip : M₁ < (V₁.filter (fun u => G₀.Adj i u)).card
      · have hsi : s i = -1 := by simp [s, hi, hflip]
        have hcomp : V₁.filter (fun u => G.Adj i u) = V₁.filter (fun u => ¬ G₀.Adj i u) := by
          ext u
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hu
          have hne : i ≠ u := fun h => hi (h ▸ hu)
          simp only [G, G₀, assocGraph, w, hsi, hs_V₁ u hu, neg_one_smul, one_smul, neg_dotProduct,
            hne, ne_eq, not_false_eq_true, true_and]
          have habs := hv.2 i u hne
          rcases abs_eq hα0.le |>.mp habs with hpos | hneg
          · rw [hpos]; simp [show α ≠ -α by linarith]
          · rw [hneg]; simp [show α ≠ -α by linarith]
        rw [hcomp]
        have hsum := card_filter_add_not V₁ (fun u => G₀.Adj i u)
        omega
      · have hsi : s i = 1 := by simp [s, hi, hflip]
        have hsame : V₁.filter (fun u => G.Adj i u) = V₁.filter (fun u => G₀.Adj i u) := by
          ext u
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hu
          simp [G, G₀, assocGraph, w, hsi, hs_V₁ u hu]
        rw [hsame]; omega
    -- Apply Lemma 5.3 to V₁ (size 2 M₁ ≥ M₁)
    have hV₁_ge : M₁ ≤ V₁.card := by omega
    have h53_V₁ := (hLem53 d N w hw_eq V₁ hV₁_indep_G hV₁_ge).2
    set V₂ : Finset (Fin N) := C_X G V₁ ∅
    have hnotV₂_card : (Finset.univ \ V₂).card ≤ M := by
      have hsub : Finset.univ \ V₂ ⊆
          V₁ ∪ (V₁.powerset.filter (fun Y => Y.Nonempty ∧ Y ⊂ V₁)).biUnion (fun Y => C_X G V₁ Y) := by
        intro x _
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at *
        by_cases hxV₁ : x ∈ V₁
        · exact Finset.mem_union_left _ hxV₁
        · apply Finset.mem_union_right
          set Y := V₁.filter (fun u => G.Adj x u)
          have hYsub : Y ⊆ V₁ := Finset.filter_subset _ _
          have hYle : Y.card ≤ M₁ := hdeg_V₁ x hxV₁
          have hYss : Y ⊂ V₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hYsub, fun heq => by
            have := congrArg Finset.card heq; omega⟩
          have hYne : Y.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hxV₂ : x ∈ V₂ := by
              simp only [V₂, C_X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                IsEmpty.forall_iff, implies_true, Finset.sdiff_empty, true_and]
              refine ⟨hxV₁, fun u hu hadj => ?_⟩
              have : u ∈ Y := Finset.mem_filter.mpr ⟨hu, hadj⟩
              rw [hemp] at this; exact Finset.notMem_empty u this
            exact absurd hxV₂ (by assumption)
          refine Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYsub, hYne, hYss⟩, ?_⟩
          rw [mem_C_X]
          refine ⟨hxV₁, fun u hu => (Finset.mem_filter.mp hu).2, fun u hu hnu hadj => ?_⟩
          exact hnu (Finset.mem_filter.mpr ⟨hu, hadj⟩)
      calc (Finset.univ \ V₂).card
          ≤ (V₁ ∪ (V₁.powerset.filter (fun Y => Y.Nonempty ∧ Y ⊂ V₁)).biUnion (fun Y => C_X G V₁ Y)).card :=
            Finset.card_le_card hsub
        _ ≤ V₁.card + ((V₁.powerset.filter (fun Y => Y.Nonempty ∧ Y ⊂ V₁)).biUnion (fun Y => C_X G V₁ Y)).card :=
            Finset.card_union_le _ _
        _ ≤ V₁.card + ∑ Y ∈ V₁.powerset.filter (fun Y => Y.Nonempty ∧ Y ⊂ V₁), (C_X G V₁ Y).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ V₁.card + ∑ _Y ∈ V₁.powerset.filter (fun Y => Y.Nonempty ∧ Y ⊂ V₁), M₂ := by
            refine Nat.add_le_add_left (Finset.sum_le_sum (fun Y hY => ?_)) _
            have hYf := Finset.mem_filter.mp hY
            exact h53_V₁ Y hYf.2.1 hYf.2.2
        _ = 2 * M₁ + (V₁.powerset.filter (fun Y => Y.Nonempty ∧ Y ⊂ V₁)).card * M₂ := by
            rw [Finset.sum_const, smul_eq_mul, hV₁_card]
        _ ≤ 2 * M₁ + V₁.powerset.card * M₂ := by
            refine Nat.add_le_add_left (Nat.mul_le_mul_right M₂ (Finset.card_filter_le _ _)) _
        _ = M := by rw [Finset.card_powerset, hV₁_card]
    -- Bound degree of every vertex i in G
    refine ⟨s, hs_sign, fun i => ?_⟩
    have hdeg_eq : (Finset.univ.filter (fun j => j ≠ i ∧ (s i • v i) ⬝ᵥ (s j • v j) = -α)).card =
        (Finset.univ.filter (fun j => G.Adj i j)).card := by
      congr 1; ext j; simp [G, assocGraph, w, ne_comm]
    rw [hdeg_eq]
    by_cases hi : i ∈ V₁
    · have hsub : Finset.univ.filter (fun j => G.Adj i j) ⊆ Finset.univ \ V₂ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hjV₂
        simp only [V₂, C_X, Finset.mem_filter, Finset.mem_univ, true_and] at hjV₂
        exact hjV₂.2.2 i (by simp [hi]) ((G.adj_comm _ _).mp hj)
      exact le_trans (Finset.card_le_card hsub) (le_trans hnotV₂_card (by omega))
    · set Y := V₁.filter (fun u => ¬ G.Adj i u)
      have hY_card : M₁ ≤ Y.card := by
        have hsum := card_filter_add_not V₁ (fun u => G.Adj i u)
        have hle := hdeg_V₁ i hi
        dsimp only [Y]
        omega
      have hY_indep : G.IsIndepSet (Y : Set (Fin N)) :=
        hV₁_indep_G.mono (Finset.filter_subset _ _)
      have hi_CY : i ∈ C_X G Y ∅ := by
        simp only [C_X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, Finset.sdiff_empty, true_and]
        exact ⟨fun h => hi (Finset.filter_subset _ _ h), fun u hu => (Finset.mem_filter.mp hu).2⟩
      have hV₂_sub : V₂ ⊆ C_X G Y ∅ := by
        intro j hj
        simp only [V₂, C_X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, Finset.sdiff_empty, true_and] at hj ⊢
        exact ⟨fun h => hj.1 (Finset.filter_subset _ _ h),
          fun u hu => hj.2 u (Finset.filter_subset _ _ hu)⟩
      have h53_Y := (hLem53 d N w hw_eq Y hY_indep hY_card).1 i hi_CY
      have hsub : Finset.univ.filter (fun j => G.Adj i j) ⊆
          ((C_X G Y ∅).filter (fun j => G.Adj i j)) ∪ (Finset.univ \ V₂) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases hjV₂ : j ∈ V₂
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hV₂_sub hjV₂, hj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjV₂⟩)
      calc (Finset.univ.filter (fun j => G.Adj i j)).card
          ≤ (((C_X G Y ∅).filter (fun j => G.Adj i j)) ∪ (Finset.univ \ V₂)).card :=
            Finset.card_le_card hsub
        _ ≤ ((C_X G Y ∅).filter (fun j => G.Adj i j)).card + (Finset.univ \ V₂).card :=
            Finset.card_union_le _ _
        _ ≤ ⌈lam ^ 2⌉₊ + M := add_le_add h53_Y hnotV₂_card
        _ ≤ Δ := by omega

-- ============================================================================
-- Section 4: Lemma 4.2 (claim_7), Lemma 4.3 (claim_8), Lemma 4.4 (claim_9),
--            and Theorem 2.2 (claim_4)
-- ============================================================================

/-- Every connected graph on n >= 1 vertices has an r-net of size <= ceil(n / (r + 1)). -/
theorem connected_exists_small_rNet {V : Type*} [Fintype V] (r : ℕ) (hr : 1 ≤ r)
    (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ S : Finset V, IsRNet G r S ∧ S.card ≤ ⌈(Fintype.card V : ℝ) / ((r : ℝ) + 1)⌉₊ := by
  -- Strong induction on n = Fintype.card V
  suffices hgen : ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Fintype W], Fintype.card W = n →
      ∀ H : SimpleGraph W, H.Connected →
        ∃ S : Finset W, IsRNet H r S ∧ S.card ≤ ⌈(n : ℝ) / ((r : ℝ) + 1)⌉₊ by
    -- Transfer V to Fin (Fintype.card V) to stay in Type 0
    set n := Fintype.card V
    have hn : 1 ≤ n := Fintype.card_pos_iff.mpr hconn.nonempty
    set e : V ≃ Fin n := Fintype.equivFin V
    let H : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    let hiso : G ≃g H :=
      { toEquiv := e
        map_rel_iff' := fun {a b} => by simp [H] }
    have hHconn : H.Connected := hiso.connected_iff.mp hconn
    obtain ⟨S', hS'_net, hS'_card⟩ := hgen n hn (Fin n) (Fintype.card_fin n) H hHconn
    refine ⟨S'.map e.symm.toEmbedding, ?_, ?_⟩
    · intro v
      obtain ⟨u', hu', hdist⟩ := hS'_net (e v)
      refine ⟨e.symm u', Finset.mem_map.mpr ⟨u', hu', rfl⟩, ?_⟩
      have heq : G.edist v (e.symm u') = H.edist (e v) u' := by
        have h1 := hiso.edist_eq v (e.symm u')
        change H.edist (e v) (e (e.symm u')) = G.edist v (e.symm u') at h1
        simpa using h1.symm
      rwa [heq]
    · rwa [Finset.card_map]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn W _ hcard H hHconn
    have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w₀⟩ := hneW
    have huniv_ne : (Finset.univ : Finset W).Nonempty := ⟨w₀, Finset.mem_univ w₀⟩
    obtain ⟨v_far, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset W) (fun x => H.dist w₀ x) huniv_ne
    set D := H.dist w₀ v_far
    by_cases hDr : D ≤ r
    · refine ⟨{w₀}, ?_, ?_⟩
      · intro x
        refine ⟨w₀, Finset.mem_singleton_self w₀, ?_⟩
        rw [SimpleGraph.edist_comm, ← (hHconn w₀ x).coe_dist_eq_edist]
        have hle : H.dist w₀ x ≤ D := hv_max x (Finset.mem_univ x)
        exact_mod_cast le_trans hle hDr
      · rw [Finset.card_singleton]
        have hpos : (0 : ℝ) < (n : ℝ) / ((r : ℝ) + 1) := by positivity
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    · push_neg at hDr
      -- Construct BFS parent function toward w₀
      have hparent_ex : ∀ x : W, ∃ y : W, (x = w₀ ∧ y = w₀) ∨
          (x ≠ w₀ ∧ H.Adj x y ∧ H.dist w₀ y + 1 = H.dist w₀ x) := by
        intro x
        by_cases hxw : x = w₀
        · exact ⟨w₀, Or.inl ⟨hxw, rfl⟩⟩
        · obtain ⟨p, hp⟩ := hHconn.exists_walk_length_eq_dist w₀ x
          have hplen : 0 < p.length := by
            rw [hp]; exact hHconn.pos_dist_of_ne (Ne.symm hxw)
          -- Reverse p to get a walk from x to w₀ of length >= 1, take its first step
          have hqlen : p.reverse.length = H.dist w₀ x := by simp [hp]
          cases hq : p.reverse with
          | nil => exact absurd rfl hxw
          | @cons _ y _ hxy q' =>
            rw [hq] at hqlen
            refine ⟨y, Or.inr ⟨hxw, hxy, ?_⟩⟩
            have hle1 : H.dist w₀ y ≤ q'.length := by
              rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q'
            have hle2 : H.dist w₀ x ≤ H.dist w₀ y + 1 := by
              obtain ⟨ry, hry⟩ := hHconn.exists_walk_length_eq_dist w₀ y
              have := SimpleGraph.dist_le (ry.reverse.cons hxy).reverse
              simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons, hry] at this
              exact this
            simp only [SimpleGraph.Walk.length_cons] at hqlen
            omega
      choose parent hparent using hparent_ex
      have hp_self : parent w₀ = w₀ := by
        rcases hparent w₀ with ⟨_, h⟩ | ⟨hne, _⟩
        · exact h
        · exact absurd rfl hne
      have hp_adj : ∀ x : W, x ≠ w₀ → H.Adj x (parent x) := fun x hx => by
        rcases hparent x with ⟨h, _⟩ | ⟨_, hadj, _⟩
        · exact absurd h hx
        · exact hadj
      have hp_dist : ∀ x : W, x ≠ w₀ → H.dist w₀ (parent x) + 1 = H.dist w₀ x := fun x hx => by
        rcases hparent x with ⟨h, _⟩ | ⟨_, _, hd⟩
        · exact absurd h hx
        · exact hd
      -- Iterating parent k times strictly decreases dist while > 0 and gives a walk of length k
      have hiter_dist : ∀ (k : ℕ) (x : W), k ≤ H.dist w₀ x →
          H.dist w₀ (parent^[k] x) + k = H.dist w₀ x := by
        intro k
        induction k with
        | zero => intro x _; simp
        | succ k ih =>
          intro x hkx
          have hprev := ih x (by omega)
          have hne : parent^[k] x ≠ w₀ := by
            intro h0
            rw [h0, SimpleGraph.dist_self, zero_add] at hprev
            omega
          rw [Function.iterate_succ_apply']
          have hd := hp_dist (parent^[k] x) hne
          omega
      have hiter_edist : ∀ (k : ℕ) (x : W), H.edist x (parent^[k] x) ≤ (k : ℕ∞) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [Function.iterate_succ_apply']
          have h1 : H.edist x (parent^[k] x) ≤ (k : ℕ∞) := ih x
          have h2 : H.edist (parent^[k] x) (parent (parent^[k] x)) ≤ 1 := by
            by_cases h0 : parent^[k] x = w₀
            · rw [h0, hp_self, SimpleGraph.edist_self]; exact bot_le
            · exact adj_edist_le_one (hp_adj _ h0)
          have htri := SimpleGraph.edist_triangle (G := H) (u := x) (v := parent^[k] x)
            (w := parent (parent^[k] x))
          calc H.edist x (parent (parent^[k] x))
              ≤ H.edist x (parent^[k] x) + H.edist (parent^[k] x) (parent (parent^[k] x)) := htri
            _ ≤ (k : ℕ∞) + 1 := add_le_add h1 h2
            _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast
      have hiter_root : ∀ x : W, parent^[H.dist w₀ x] x = w₀ := by
        intro x
        have h := hiter_dist (H.dist w₀ x) x le_rfl
        have h0 : H.dist w₀ (parent^[H.dist w₀ x] x) = 0 := by omega
        exact (hHconn.dist_eq_zero_iff.mp h0).symm
      -- Choose u = parent^[r] v_far
      set u : W := parent^[r] v_far
      have hu_dist : H.dist w₀ u = D - r := by
        have h := hiter_dist r v_far (by omega)
        change H.dist w₀ u + r = D at h
        omega
      have hu_ne : u ≠ w₀ := by
        intro h0; rw [h0, SimpleGraph.dist_self] at hu_dist; omega
      -- Subtree of u: vertices that reach u under iteration of parent
      set SubU : Finset W := Finset.univ.filter (fun x => ∃ k : ℕ, parent^[k] x = u)
      have hw0_notSubU : w₀ ∉ SubU := by
        simp only [SubU, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        intro k hk
        have hfix : ∀ m : ℕ, parent^[m] w₀ = w₀ := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, hp_self]
        rw [hfix k] at hk
        exact hu_ne hk.symm
      -- Every vertex in SubU is within distance r of u
      have hSubU_cov : ∀ x ∈ SubU, H.edist x u ≤ (r : ℕ∞) := by
        intro x hx
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
        -- First note k ≤ H.dist w₀ x (otherwise parent^[k] x = w₀ ≠ u)
        have hkle : k ≤ H.dist w₀ x := by
          by_contra hgt; push_neg at hgt
          have hsplit : k = (k - H.dist w₀ x) + H.dist w₀ x := by omega
          rw [hsplit, Function.iterate_add_apply, hiter_root x] at hk
          have hfix : ∀ m : ℕ, parent^[m] w₀ = w₀ := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, hp_self]
          rw [hfix] at hk
          exact hu_ne hk.symm
        have hd := hiter_dist k x hkle
        rw [hk, hu_dist] at hd
        have hxD : H.dist w₀ x ≤ D := hv_max x (Finset.mem_univ x)
        have hkr : k ≤ r := by omega
        calc H.edist x u = H.edist x (parent^[k] x) := by rw [hk]
          _ ≤ (k : ℕ∞) := hiter_edist k x
          _ ≤ (r : ℕ∞) := by exact_mod_cast hkr
      -- SubU has at least r + 1 vertices: parent^[t] v_far for t = 0..r
      have hSubU_card : r + 1 ≤ SubU.card := by
        have hinj : Set.InjOn (fun t : ℕ => parent^[t] v_far) (Finset.range (r + 1) : Set ℕ) := by
          intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have h1 := hiter_dist t₁ v_far (by omega)
          have h2 := hiter_dist t₂ v_far (by omega)
          dsimp only at heq
          rw [heq] at h1
          omega
        have hmaps : Set.MapsTo (fun t : ℕ => parent^[t] v_far) (Finset.range (r + 1) : Set ℕ) (SubU : Set W) := by
          intro t ht
          rw [Finset.mem_coe, Finset.mem_range] at ht
          rw [Finset.mem_coe]
          simp only [SubU, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨r - t, ?_⟩
          rw [← Function.iterate_add_apply, show (r - t) + t = r by omega]
        have := Finset.card_le_card_of_injOn (fun t => parent^[t] v_far) hmaps hinj
        rwa [Finset.card_range] at this
      -- The complement Rest = {x | x ∉ SubU} is nonempty, connected, and has card ≤ n - (r + 1)
      set Rest : Set W := {x : W | x ∉ SubU}
      set H' : SimpleGraph Rest := H.induce Rest
      have hRest_card : Fintype.card Rest = n - SubU.card := by
        have h1 : Fintype.card Rest = (Finset.univ.filter (fun x : W => x ∉ SubU)).card := by
          convert Fintype.card_subtype (fun x : W => x ∉ SubU)
        have h2 := card_filter_add_not (Finset.univ : Finset W)
          (fun x : W => x ∈ SubU)
        have h3 : (Finset.univ.filter (fun x : W => x ∈ SubU)).card = SubU.card := by
          congr 1; ext x; simp
        rw [h3, Finset.card_univ, hcard] at h2
        omega
      have hRest_pos : 1 ≤ Fintype.card Rest := Fintype.card_pos_iff.mpr ⟨⟨w₀, hw0_notSubU⟩⟩
      have hRest_lt : Fintype.card Rest < n := by omega
      haveI : Nonempty Rest := ⟨⟨w₀, hw0_notSubU⟩⟩
      have hH'_conn : H'.Connected := by
        refine SimpleGraph.Connected.mk (fun a b => ?_)
        have hto_root : ∀ x : Rest, H'.Reachable x ⟨w₀, hw0_notSubU⟩ := by
          intro x
          suffices hall : ∀ k : ℕ, ∀ y : Rest, H.dist w₀ y.1 = k → H'.Reachable y ⟨w₀, hw0_notSubU⟩ from
            hall (H.dist w₀ x.1) x rfl
          intro k
          induction k with
          | zero =>
            intro y hy
            have hyw : y.1 = w₀ := (hHconn.dist_eq_zero_iff.mp hy).symm
            have : y = ⟨w₀, hw0_notSubU⟩ := Subtype.ext hyw
            rw [this]
          | succ k ihk =>
            intro y hy
            have hyne : y.1 ≠ w₀ := by intro h0; rw [h0, SimpleGraph.dist_self] at hy; omega
            have hpy_rest : parent y.1 ∈ Rest := by
              intro hsub
              obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hsub).2
              apply y.2
              simp only [SubU, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
            have hadj : H'.Adj y ⟨parent y.1, hpy_rest⟩ := hp_adj y.1 hyne
            have hd : H.dist w₀ (parent y.1) = k := by have := hp_dist y.1 hyne; omega
            exact SimpleGraph.Reachable.trans hadj.reachable (ihk ⟨parent y.1, hpy_rest⟩ hd)
        exact (hto_root a).trans (hto_root b).symm
      obtain ⟨S', hS'_net, hS'_card⟩ := ih (Fintype.card Rest) hRest_lt hRest_pos Rest rfl H' hH'_conn
      set S_lift : Finset W := S'.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨insert u S_lift, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ SubU
        · exact ⟨u, Finset.mem_insert_self u S_lift, hSubU_cov x hx⟩
        · obtain ⟨u', hu', hdist'⟩ := hS'_net ⟨x, hx⟩
          refine ⟨u'.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', hu', rfl⟩), ?_⟩
          have hle : H.edist x u'.1 ≤ H'.edist ⟨x, hx⟩ u' := by
            let emb : H' →g H := SimpleGraph.Embedding.induce Rest |>.toHom
            exact hom_edist_le emb ⟨x, hx⟩ u'
          exact le_trans hle hdist'
      · have hcard_le : (insert u S_lift).card ≤ S'.card + 1 := by
          calc (insert u S_lift).card ≤ S_lift.card + 1 := Finset.card_insert_le u S_lift
            _ = S'.card + 1 := by rw [Finset.card_map]
        have hceil_step : ⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1)⌉₊ + 1 ≤
            ⌈(n : ℝ) / ((r : ℝ) + 1)⌉₊ := by
          have h1 : (Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1 ≤ (n : ℝ) / ((r : ℝ) + 1) := by
            have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
            rw [div_add_one hrpos.ne']
            have hleR : (Fintype.card Rest : ℝ) + ((r : ℝ) + 1) ≤ (n : ℝ) := by
              have hnat : Fintype.card Rest + (r + 1) ≤ n := by omega
              exact_mod_cast hnat
            exact div_le_div_of_nonneg_right hleR hrpos.le
          have h2 : ⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1⌉₊ ≤ ⌈(n : ℝ) / ((r : ℝ) + 1)⌉₊ :=
            Nat.ceil_mono h1
          have h3 : ⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1⌉₊ =
              ⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1)⌉₊ + 1 := by
            apply le_antisymm
            · rw [Nat.ceil_le]; push_cast
              linarith [Nat.le_ceil ((Fintype.card Rest : ℝ) / ((r : ℝ) + 1))]
            · have h1' : (⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1)⌉₊ : ℝ) <
                  (Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1 :=
                Nat.ceil_lt_add_one (by positivity)
              have h2' : (Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1 ≤
                  (⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1⌉₊ : ℝ) :=
                Nat.le_ceil _
              have h3' : (⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1)⌉₊ : ℝ) <
                  (⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1⌉₊ : ℝ) :=
                lt_of_lt_of_le h1' h2'
              have h4' : ⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1)⌉₊ <
                  ⌈(Fintype.card Rest : ℝ) / ((r : ℝ) + 1) + 1⌉₊ := by exact_mod_cast h3'
              omega
          omega
        omega

/-- Proof of claim_7 (Lemma 4.2). -/
theorem prove_claim_7 : claim_7 := by
  intro n r hn hr G hconn
  simpa [Fintype.card_fin] using connected_exists_small_rNet r hr G hconn

/-- Helper: general Lemma 4.3 on any finite vertex type V. -/
theorem delete_rNet_spectralRadius_le {V : Type*} [Fintype V] (r : ℕ) (hr : 1 ≤ r)
    (G : SimpleGraph V) (S : Finset V) (hnet : IsRNet G r S)
    (hne : ({v : V | v ∉ S} : Set V).Nonempty) :
    graphSpectralRadius (G.induce {v : V | v ∉ S}) ^ (2 * r) ≤ graphSpectralRadius G ^ (2 * r) - 1 := by
  set V_H : Set V := {v : V | v ∉ S}
  set H : SimpleGraph V_H := G.induce V_H
  haveI : Nonempty V_H := hne.to_subtype
  -- Construct injective map from length-2r walks in H to length-2r walks in G
  let emb : H →g G := (SimpleGraph.Embedding.induce V_H).toHom
  have hwalk_inj : ∀ {a b : V_H} {w₁ w₂ : H.Walk a b},
      w₁.map emb = w₂.map emb → w₁ = w₂ := by
    intro a b w₁
    induction w₁ with
    | nil => intro w₂ h; cases w₂ with | nil => rfl | cons _ _ => simp at h
    | cons _ _ ih =>
      intro w₂ h
      cases w₂ with
      | nil => simp at h
      | cons _ _ =>
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons.injEq] at h
        rcases h with ⟨hv, htail⟩
        have hsub : _ = _ := Subtype.ext hv
        subst hsub
        congr 1
        exact ih (eq_of_heq htail)
  have hmap_inj : ∀ (u v : V_H),
      Function.Injective (fun p : {p : H.Walk u v | p.length = 2 * r} =>
        (⟨p.1.map emb, by change (p.1.map emb).length = 2 * r; rw [SimpleGraph.Walk.length_map]; exact p.2⟩ :
          {q : G.Walk u.1 v.1 | q.length = 2 * r})) := by
    intro u v p₁ p₂ heq
    apply Subtype.ext
    have hval : p₁.1.map emb = p₂.1.map emb := congrArg Subtype.val heq
    exact hwalk_inj hval
  have hentry_le : ∀ u v : V_H, (H.adjMatrix ℝ ^ (2 * r)) u v ≤ (G.adjMatrix ℝ ^ (2 * r)) u.1 v.1 := by
    intro u v
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    exact_mod_cast Fintype.card_le_of_injective _ (hmap_inj u v)
  -- For each diagonal entry u ∈ V_H, exhibit a closed walk of length 2r in G visiting S (not in H)
  have hdiag_lt : ∀ u : V_H, (H.adjMatrix ℝ ^ (2 * r)) u u + 1 ≤ (G.adjMatrix ℝ ^ (2 * r)) u.1 u.1 := by
    intro u
    obtain ⟨s, hs, hdist⟩ := hnet u.1
    have hus : u.1 ≠ s := fun h => u.2 (h ▸ hs)
    have hreach : G.Reachable u.1 s := SimpleGraph.edist_ne_top_iff_reachable.mp (by
      intro htop; rw [htop] at hdist; exact ENat.coe_ne_top _ (top_le_iff.mp hdist))
    obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
    have hd_pos : 1 ≤ p.length := by
      rw [hp_len]; exact hreach.pos_dist_of_ne hus
    have hd_le : p.length ≤ r := by
      rw [hp_len]
      have h1 : (G.dist u.1 s : ℕ∞) = G.edist u.1 s := hreach.coe_dist_eq_edist
      rw [← h1] at hdist
      exact Nat.cast_le.mp hdist
    -- Extract first neighbor v₁ of u.1 along p
    have hex_adj : ∃ v₁ : V, G.Adj u.1 v₁ := by
      cases p with
      | nil => simp at hd_pos
      | @cons _ v₁ _ huv _ => exact ⟨v₁, huv⟩
    obtain ⟨v₁, huv₁⟩ := hex_adj
    -- Build bounce walk of length 2*k at u.1 using edge u.1 ~ v₁
    have hbounce : ∀ k : ℕ, ∃ b : G.Walk u.1 u.1, b.length = 2 * k := by
      intro k
      induction k with
      | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ k ih =>
        obtain ⟨b, hb⟩ := ih
        exact ⟨SimpleGraph.Walk.cons huv₁ (SimpleGraph.Walk.cons ((G.adj_comm _ _).mp huv₁) b), by simp [hb]; omega⟩
    obtain ⟨b, hb_len⟩ := hbounce (r - p.length)
    set q : G.Walk u.1 u.1 := (p.append p.reverse).append b
    have hq_len : q.length = 2 * r := by
      simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hb_len]
      omega
    have hs_mem_q : s ∈ q.support := by
      simp only [q, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (List.mem_append_left _ (SimpleGraph.Walk.end_mem_support p))
    -- q is not in the range of map emb (every walk in H has support inside V_H, hence avoids s)
    have hq_not_img : ∀ p' : {p' : H.Walk u u | p'.length = 2 * r},
        (⟨p'.1.map emb, by change (p'.1.map emb).length = 2 * r; rw [SimpleGraph.Walk.length_map]; exact p'.2⟩ :
          {w : G.Walk u.1 u.1 | w.length = 2 * r}) ≠ ⟨q, hq_len⟩ := by
      intro p' heq
      have hval : p'.1.map emb = q := congrArg Subtype.val heq
      have hs_in : s ∈ (p'.1.map emb).support := hval ▸ hs_mem_q
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hs_in
      rcases hs_in with ⟨x, _, hxs⟩
      change x.1 = s at hxs
      exact x.2 (hxs.symm ▸ hs)
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    -- Card of subtype + 1 <= Card of G walks via Option injection
    let f : Option {p' : H.Walk u u | p'.length = 2 * r} → {w : G.Walk u.1 u.1 | w.length = 2 * r} :=
      fun o => match o with
        | none => ⟨q, hq_len⟩
        | some p' => ⟨p'.1.map emb, by change (p'.1.map emb).length = 2 * r; rw [SimpleGraph.Walk.length_map]; exact p'.2⟩
    have hf_inj : Function.Injective f := by
      intro o₁ o₂ h
      cases o₁ <;> cases o₂
      · rfl
      · exact absurd h.symm (hq_not_img _)
      · exact absurd h (hq_not_img _)
      · exact congrArg some (hmap_inj u u h)
    have hle_nat := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_option] at hle_nat
    exact_mod_cast hle_nat
  -- Pick unit top eigenvector x of H; lift |x| to V by zero-padding
  obtain ⟨x, hx_norm, hx_eig⟩ := graph_exists_unit_top_eigenvector H
  have hx_pow : (H.adjMatrix ℝ ^ (2 * r)) *ᵥ x = (graphSpectralRadius H ^ (2 * r)) • x := by
    have hpow : ∀ m : ℕ, (H.adjMatrix ℝ ^ m) *ᵥ x = (graphSpectralRadius H ^ m) • x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hx_eig, Matrix.mulVec_smul, ih, smul_smul,
            mul_comm, pow_succ]
    exact hpow (2 * r)
  set y : V_H → ℝ := fun u => |x u|
  have hy_norm : y ⬝ᵥ y = 1 := by
    have : y ⬝ᵥ y = x ⬝ᵥ x := by
      simp only [dotProduct, y]
      exact Finset.sum_congr rfl (fun u _ => by rw [← sq, ← sq, sq_abs])
    rw [this, hx_norm]
  let z : V → ℝ := fun v => if hv : v ∈ V_H then y ⟨v, hv⟩ else 0
  have hz_norm : z ⬝ᵥ z = 1 := by
    rw [← hy_norm]
    simp only [dotProduct]
    have hsub : ∑ v : V, z v * z v = ∑ v ∈ Finset.univ.filter (fun v => v ∈ V_H), z v * z v := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun v _ hv => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; simp [z, hv]
    rw [hsub]
    symm
    refine Finset.sum_nbij (fun u : V_H => u.1) ?_ ?_ ?_ ?_
    · intro u _; simp [Finset.mem_filter, u.2]
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro u _; simp [z, u.2]
  have hH_nn : ∀ u v : V_H, 0 ≤ (H.adjMatrix ℝ ^ (2 * r)) u v := fun u v => by
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]; positivity
  have h1 : graphSpectralRadius H ^ (2 * r) ≤ y ⬝ᵥ ((H.adjMatrix ℝ ^ (2 * r)) *ᵥ y) := by
    have heq : graphSpectralRadius H ^ (2 * r) = x ⬝ᵥ ((H.adjMatrix ℝ ^ (2 * r)) *ᵥ x) := by
      rw [hx_pow, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
    rw [heq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
    have hnn := hH_nn u v
    calc x u * ((H.adjMatrix ℝ ^ (2 * r)) u v * x v)
        = (H.adjMatrix ℝ ^ (2 * r)) u v * (x u * x v) := by ring
      _ ≤ (H.adjMatrix ℝ ^ (2 * r)) u v * |x u * x v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hnn
      _ = y u * ((H.adjMatrix ℝ ^ (2 * r)) u v * y v) := by rw [abs_mul]; simp only [y]; ring
  have h2 : y ⬝ᵥ ((H.adjMatrix ℝ ^ (2 * r)) *ᵥ y) + 1 ≤ z ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ z) := by
    have hz_eq : z ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ z) =
        ∑ u : V_H, ∑ v : V_H, y u * ((G.adjMatrix ℝ ^ (2 * r)) u.1 v.1 * y v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have houter : ∀ a : V,
          ∑ b : V, z a * ((G.adjMatrix ℝ ^ (2 * r)) a b * z b) =
          if ha : a ∈ V_H then ∑ v : V_H, y ⟨a, ha⟩ * ((G.adjMatrix ℝ ^ (2 * r)) a v.1 * y v) else 0 := by
        intro a
        by_cases ha : a ∈ V_H
        · rw [dif_pos ha]
          have hsub : ∑ b : V, z a * ((G.adjMatrix ℝ ^ (2 * r)) a b * z b) =
              ∑ b ∈ Finset.univ.filter (fun b => b ∈ V_H), z a * ((G.adjMatrix ℝ ^ (2 * r)) a b * z b) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun b _ hb => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp [z, hb]
          rw [hsub]
          symm
          refine Finset.sum_nbij (fun v : V_H => v.1) ?_ ?_ ?_ ?_
          · intro v _; simp [Finset.mem_filter, v.2]
          · intro v₁ _ v₂ _ h; exact Subtype.ext h
          · intro b hb
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact ⟨⟨b, hb⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro v _; simp [z, ha, v.2]
        · rw [dif_neg ha]
          refine Finset.sum_eq_zero (fun b _ => by simp [z, ha])
      simp_rw [houter]
      have hsub : ∑ a : V, (if ha : a ∈ V_H then ∑ v : V_H, y ⟨a, ha⟩ * ((G.adjMatrix ℝ ^ (2 * r)) a v.1 * y v) else 0) =
          ∑ a ∈ Finset.univ.filter (fun a => a ∈ V_H),
            (if ha : a ∈ V_H then ∑ v : V_H, y ⟨a, ha⟩ * ((G.adjMatrix ℝ ^ (2 * r)) a v.1 * y v) else 0) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun a _ ha => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simp [ha]
      rw [hsub]
      symm
      refine Finset.sum_nbij (fun u : V_H => u.1) ?_ ?_ ?_ ?_
      · intro u _; simp [Finset.mem_filter, u.2]
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨⟨a, ha⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro u _; simp [u.2]
    rw [hz_eq, ← hy_norm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    have hsplit : ∑ v : V_H, y u * ((H.adjMatrix ℝ ^ (2 * r)) u v * y v) + y u * y u =
        ∑ v : V_H, (y u * ((H.adjMatrix ℝ ^ (2 * r)) u v * y v) + if v = u then y u * y u else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u, if_pos (Finset.mem_univ u)]
    rw [hsplit]
    refine Finset.sum_le_sum (fun v _ => ?_)
    by_cases huv : v = u
    · subst huv
      rw [if_pos rfl]
      have hdl := hdiag_lt v
      have hy2 : 0 ≤ y v * y v := mul_self_nonneg _
      nlinarith
    · rw [if_neg huv, add_zero]
      have hle := hentry_le u v
      have hyu : 0 ≤ y u := abs_nonneg _
      have hyv : 0 ≤ y v := abs_nonneg _
      have hprod : 0 ≤ y u * y v := mul_nonneg hyu hyv
      nlinarith
  have h3 : z ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ z) ≤ graphSpectralRadius G ^ (2 * r) := by
    have := graph_even_pow_rayleigh_le G r z
    rwa [hz_norm, mul_one] at this
  linarith

/-- Proof of claim_8 (Lemma 4.3). -/
theorem prove_claim_8 : claim_8 := by
  intro n r hr G S hnet
  dsimp only
  intro hne
  convert delete_rNet_spectralRadius_le r hr G S hnet hne

/-- Helper: general Lemma 4.4 on any finite vertex type V. -/
theorem sum_eig_pow_le_sum_local_spectralRadius {V : Type*} [Fintype V] (r : ℕ) (hr : 1 ≤ r)
    (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), graphEigenvalues G i ^ (2 * r) ≤
      ∑ v : V, graphSpectralRadius (G.induce (rBall G r v)) ^ (2 * r) := by
  rw [← graph_trace_pow_eq_sum_eig G (2 * r), Matrix.trace]
  refine Finset.sum_le_sum (fun v _ => ?_)
  set B : Set V := rBall G r v
  set Gv : SimpleGraph B := G.induce B
  have hvB : v ∈ B := by simp [B, rBall]
  set v₀ : B := ⟨v, hvB⟩
  -- Every closed walk of length 2r at v in G stays inside B = rBall G r v
  have hstay : ∀ (p : G.Walk v v), p.length = 2 * r → ∀ u ∈ p.support, u ∈ B := by
    intro p hp u hu
    -- Split p at u using takeUntil and dropUntil
    have hsplit := SimpleGraph.Walk.take_spec p hu
    set p₁ := p.takeUntil u hu
    set p₂ := p.dropUntil u hu
    have hlen : p₁.length + p₂.length = 2 * r := by
      have := congrArg SimpleGraph.Walk.length hsplit
      rw [SimpleGraph.Walk.length_append, hp] at this
      exact this
    by_cases h1 : p₁.length ≤ r
    · calc G.edist v u ≤ (p₁.length : ℕ∞) := SimpleGraph.edist_le p₁
        _ ≤ (r : ℕ∞) := by exact_mod_cast h1
    · have h2 : p₂.length ≤ r := by omega
      change G.edist v u ≤ (r : ℕ∞)
      rw [SimpleGraph.edist_comm]
      calc G.edist u v ≤ (p₂.length : ℕ∞) := SimpleGraph.edist_le p₂
        _ ≤ (r : ℕ∞) := by exact_mod_cast h2
  -- Lift any G-walk whose support lies in B to a Gv-walk of the same length
  have hwalk_lift : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ B) (hb : b ∈ B),
      (∀ u ∈ p.support, u ∈ B) →
      ∃ q : Gv.Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length = p.length ∧
        q.map (SimpleGraph.Embedding.induce B).toHom = p := by
    intro a b p
    induction p with
    | nil =>
      intro ha hb _
      exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
    | @cons a c b hac p' ih =>
      intro ha hb hsupp
      have hc : c ∈ B := hsupp c (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support p'))
      have hsupp' : ∀ u ∈ p'.support, u ∈ B := fun u hu => hsupp u (List.mem_cons_of_mem a hu)
      obtain ⟨q', hq'len, hq'map⟩ := ih hc hb hsupp'
      refine ⟨SimpleGraph.Walk.cons (show Gv.Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac) q', by simp [hq'len], ?_⟩
      simp [SimpleGraph.Walk.map_cons, hq'map]
  -- Thus (A_G^(2r)) v v <= (A_Gv^(2r)) v₀ v₀
  have hdiag_le : (G.adjMatrix ℝ ^ (2 * r)) v v ≤ (Gv.adjMatrix ℝ ^ (2 * r)) v₀ v₀ := by
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    have hsurj : Function.Surjective
        (fun q : {q : Gv.Walk v₀ v₀ | q.length = 2 * r} =>
          (⟨q.1.map (SimpleGraph.Embedding.induce B).toHom, by
            change (q.1.map (SimpleGraph.Embedding.induce B).toHom).length = 2 * r
            rw [SimpleGraph.Walk.length_map]; exact q.2⟩ :
            {p : G.Walk v v | p.length = 2 * r})) := by
      intro ⟨p, hp⟩
      obtain ⟨q, hqlen, hqmap⟩ := hwalk_lift p hvB hvB (hstay p hp)
      exact ⟨⟨q, hqlen.trans hp⟩, Subtype.ext hqmap⟩
    exact_mod_cast Fintype.card_le_of_surjective _ hsurj
  -- And (A_Gv^(2r)) v₀ v₀ = e_{v₀}^T A_Gv^(2r) e_{v₀} <= lambda_1(Gv)^(2r)
  let e_v : B → ℝ := fun x => if x = v₀ then 1 else 0
  have hev_norm : e_v ⬝ᵥ e_v = 1 := by
    simp only [dotProduct, e_v]
    have hterm : ∀ x : B, (if x = v₀ then (1 : ℝ) else 0) * (if x = v₀ then 1 else 0) =
        if x = v₀ then 1 else 0 := fun x => by split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hev_quad : e_v ⬝ᵥ ((Gv.adjMatrix ℝ ^ (2 * r)) *ᵥ e_v) = (Gv.adjMatrix ℝ ^ (2 * r)) v₀ v₀ := by
    simp only [dotProduct, Matrix.mulVec, e_v]
    have hinner : ∀ x : B, (∑ y : B, (Gv.adjMatrix ℝ ^ (2 * r)) x y * (if y = v₀ then (1 : ℝ) else 0)) =
        (Gv.adjMatrix ℝ ^ (2 * r)) x v₀ := by
      intro x
      have h1 : ∀ y : B, (Gv.adjMatrix ℝ ^ (2 * r)) x y * (if y = v₀ then (1 : ℝ) else 0) =
          if y = v₀ then (Gv.adjMatrix ℝ ^ (2 * r)) x v₀ else 0 := fun y => by
        by_cases hy : y = v₀
        · subst hy; simp
        · simp [hy]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner]
    have houter : ∀ x : B, (if x = v₀ then (1 : ℝ) else 0) * (Gv.adjMatrix ℝ ^ (2 * r)) x v₀ =
        if x = v₀ then (Gv.adjMatrix ℝ ^ (2 * r)) v₀ v₀ else 0 := fun x => by
      by_cases hx : x = v₀
      · subst hx; simp
      · simp [hx]
    simp_rw [houter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hray : e_v ⬝ᵥ ((Gv.adjMatrix ℝ ^ (2 * r)) *ᵥ e_v) ≤ graphSpectralRadius Gv ^ (2 * r) := by
    have h := graph_even_pow_rayleigh_le Gv r e_v
    rwa [hev_norm, mul_one] at h
  rw [hev_quad] at hray
  exact le_trans hdiag_le hray

/-- Proof of claim_9 (Lemma 4.4). -/
theorem prove_claim_9 : claim_9 := by
  intro n r hr G
  exact sum_eig_pow_le_sum_local_spectralRadius r hr G

/-- Degree sum of a connected graph on n >= 1 vertices is at least 2*(n - 1). -/
theorem connected_sum_degrees_ge {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) :
    2 * (Fintype.card V - 1) ≤ ∑ v : V, G.degree v := by
  obtain ⟨w₀⟩ := hconn.nonempty
  -- BFS parent function: for x ≠ w₀, pick neighbor parent x with dist w₀ (parent x) < dist w₀ x
  have hpar_ex : ∀ x : V, x ≠ w₀ → ∃ y : V, G.Adj x y ∧ G.dist w₀ y < G.dist w₀ x := by
    intro x hxw
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w₀ x
    have hqlen : p.reverse.length = G.dist w₀ x := by simp [hp]
    have hpos : 0 < p.reverse.length := by rw [hqlen]; exact hconn.pos_dist_of_ne (Ne.symm hxw)
    cases hq : p.reverse with
    | nil => rw [hq] at hpos; simp at hpos
    | @cons _ y _ hxy q' =>
      rw [hq] at hqlen
      refine ⟨y, hxy, ?_⟩
      have hle : G.dist w₀ y ≤ q'.length := by rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q'
      simp only [SimpleGraph.Walk.length_cons] at hqlen
      omega
  choose parent hpar_adj hpar_lt using fun (x : {x : V // x ≠ w₀}) => hpar_ex x.1 x.2
  -- Total directed edges ∑ v, degree v = card of {(a, b) : V × V | G.Adj a b}
  set Darts : Finset (V × V) := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  have hdarts_card : Darts.card = ∑ v : V, G.degree v := by
    have h1 : Darts.card = ∑ v : V, (Finset.univ.filter (fun u : V => G.Adj v u)).card := by
      have hbiU : Darts = Finset.univ.biUnion (fun v : V =>
          (Finset.univ.filter (fun u : V => G.Adj v u)).map ⟨fun u => (v, u), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨a, b⟩
        simp only [Darts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro h; exact ⟨a, b, h, rfl⟩
        · rintro ⟨_, _, h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
      rw [hbiU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun v _ => Finset.card_map _)
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at h1 h2
        rcases h1 with ⟨_, _, h1a⟩; rcases h2 with ⟨_, _, h2a⟩
        exact hne ((Prod.mk.inj h1a).1.trans (Prod.mk.inj h2a).1.symm)
    rw [h1]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  -- Embed Bool × {x : V // x ≠ w₀} injectively into Darts
  let emb : Bool × {x : V // x ≠ w₀} → V × V := fun bx =>
    if bx.1 then (bx.2.1, parent bx.2) else (parent bx.2, bx.2.1)
  have hemb_mem : ∀ bx, emb bx ∈ Darts := by
    intro ⟨b, x⟩
    cases b <;> simp only [emb, Darts, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.false_eq_true, ↓reduceIte]
    · exact (G.adj_comm _ _).mp (hpar_adj x)
    · exact hpar_adj x
  have hemb_inj : Function.Injective emb := by
    intro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ heq
    cases b₁ <;> cases b₂ <;>
      simp only [emb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
    · exact Prod.ext rfl (Subtype.ext heq.2)
    · exfalso
      have h1 := hpar_lt x₁; have h2 := hpar_lt x₂
      rw [heq.1, heq.2] at h1; omega
    · exfalso
      have h1 := hpar_lt x₁; have h2 := hpar_lt x₂
      rw [← heq.1, ← heq.2] at h2; omega
    · exact Prod.ext rfl (Subtype.ext heq.1)
  have hle : Fintype.card (Bool × {x : V // x ≠ w₀}) ≤ Darts.card := by
    have hmaps : Set.MapsTo emb (Finset.univ : Finset (Bool × {x : V // x ≠ w₀})) (Darts : Set (V × V)) :=
      fun bx _ => Finset.mem_coe.mpr (hemb_mem bx)
    have := Finset.card_le_card_of_injOn emb hmaps (fun _ _ _ _ h => hemb_inj h)
    rwa [Finset.card_univ] at this
  have hcard_ne : Fintype.card {x : V // x ≠ w₀} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hdarts_card, Fintype.card_prod, Fintype.card_bool, hcard_ne] at hle
  exact hle

/-- Volume of ball of radius D in a graph of max degree <= Δ is at most (Δ + 1)^D. -/
theorem rBall_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (D : ℕ) (v : V) :
    (Finset.univ.filter (fun u : V => G.edist v u ≤ (D : ℕ∞))).card ≤ (Δ + 1) ^ D := by
  induction D with
  | zero =>
    have hsub : Finset.univ.filter (fun u : V => G.edist v u ≤ ((0 : ℕ) : ℕ∞)) = {v} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
      exact eq_comm
    rw [hsub, Finset.card_singleton, pow_zero]
  | succ D ih =>
    set B_D := Finset.univ.filter (fun u : V => G.edist v u ≤ (D : ℕ∞))
    set B_succ := Finset.univ.filter (fun u : V => G.edist v u ≤ ((D + 1 : ℕ) : ℕ∞))
    have hsub : B_succ ⊆ B_D.biUnion (fun w => insert w (G.neighborFinset w)) := by
      intro u hu
      simp only [B_succ, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      by_cases hleD : G.edist v u ≤ (D : ℕ∞)
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleD⟩,
          Finset.mem_insert_self u _⟩
      · have hreach : G.Reachable v u := SimpleGraph.edist_ne_top_iff_reachable.mp (by
          intro htop; rw [htop] at hu; exact ENat.coe_ne_top _ (top_le_iff.mp hu))
        obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
        have hd_le : G.dist v u ≤ D + 1 := by
          have h1 : (G.dist v u : ℕ∞) = G.edist v u := hreach.coe_dist_eq_edist
          rw [← h1] at hu; exact Nat.cast_le.mp hu
        have hd_gt : D < G.dist v u := by
          by_contra h; push_neg at h
          have h1 : (G.dist v u : ℕ∞) = G.edist v u := hreach.coe_dist_eq_edist
          exact hleD (h1 ▸ (by exact_mod_cast h))
        have hqlen : p.reverse.length = G.dist v u := by simp [hp]
        cases hq : p.reverse with
        | nil => simp only [SimpleGraph.dist_self] at hd_gt; omega
        | @cons _ w _ huw q' =>
          rw [hq] at hqlen
          have hwD : G.edist v w ≤ (D : ℕ∞) := by
            have h1 : G.edist w v ≤ (q'.length : ℕ∞) := SimpleGraph.edist_le q'
            rw [SimpleGraph.edist_comm] at h1
            simp only [SimpleGraph.Walk.length_cons] at hqlen
            exact le_trans h1 (by exact_mod_cast (show q'.length ≤ D by omega))
          refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD⟩,
            Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G w u).mpr ((G.adj_comm _ _).mp huw))⟩
    calc B_succ.card
        ≤ (B_D.biUnion (fun w => insert w (G.neighborFinset w))).card := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ B_D, (insert w (G.neighborFinset w)).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ B_D, (Δ + 1) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          have h1 : (insert w (G.neighborFinset w)).card ≤ (G.neighborFinset w).card + 1 :=
            Finset.card_insert_le _ _
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
          have := hΔ w; omega
      _ = B_D.card * (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ + 1) ^ D * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (D + 1) := by rw [pow_succ]

-- Proof of claim_4 (Theorem 2.2).
set_option maxHeartbeats 800000 in
theorem prove_claim_4 : claim_4 := by
  intro j hj1 Δ
  set B : ℕ := max 2 (Δ + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB_gt1
  set c : ℝ := 1 / (16 * Real.log (B : ℝ))
  have hc_pos : 0 < c := by positivity
  -- Explicit elementary threshold N₀ for asymptotic bounds
  set M_neg : ℕ := j ^ 2 * Δ ^ 2 + 2
  set T₀ : ℝ := max (max 256 (Real.exp (Real.exp (2 / c))))
    (Real.exp (max (64 / c ^ 2) ((16 / c) ^ 2)))
  set N₀ : ℕ := max (max 16 M_neg) (⌈max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)))⌉₊ + 1)
  have hN₀_ge16 : 16 ≤ N₀ := by omega
  set C_asymp : ℝ := 4 / c + 4
  set C : ℝ := max C_asymp (Real.log (Real.log (N₀ : ℝ)) + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn3 hjn G hconn hdeg => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < (n : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hn3)
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  -- Small n < N₀ handled directly since mult <= n and log(log n) <= log(log N₀) <= C
  by_cases hn_small : n < N₀
  · have hmult_le : (graphEigMult G (graphEigenvalues G ⟨j - 1, by rw [Fintype.card_fin]; omega⟩) : ℝ) ≤ (n : ℝ) := by
      have : graphEigMult G (graphEigenvalues G ⟨j - 1, by rw [Fintype.card_fin]; omega⟩) ≤ n := by
        unfold graphEigMult
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ C := by
      have h1 : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast hn_small.le)
      have h2 : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N₀ : ℝ)) :=
        Real.log_le_log (by linarith) h1
      have h3 : Real.log (Real.log (N₀ : ℝ)) + 1 ≤ C := le_max_right _ _
      linarith
    rw [le_div_iff₀ hlln_pos]
    calc (graphEigMult G (graphEigenvalues G ⟨j - 1, by rw [Fintype.card_fin]; omega⟩) : ℝ) * Real.log (Real.log (n : ℝ))
        ≤ (n : ℝ) * C := mul_le_mul hmult_le hll_le hlln_pos.le hn_pos.le
      _ = C * (n : ℝ) := mul_comm _ _
  · push_neg at hn_small
    -- Now n >= N₀ >= max(16, M_neg, T₀, ...)
    set lam := graphEigenvalues G ⟨j - 1, by rw [Fintype.card_fin]; omega⟩
    have hlam_le_Δ : lam ≤ (Δ : ℝ) :=
      le_trans (graphEigenvalues_le_spectralRadius G _) (graphSpectralRadius_le_maxDegree G Δ hdeg)
    -- Case 1: lam <= 0 is impossible for n >= N₀ >= j^2 * Δ^2 + 2
    have hlam_pos : 0 < lam := by
      by_contra hle0
      push_neg at hle0
      -- 2*(n - 1) <= ∑ deg(v) = trace(A_G^2) = ∑ λ_i^2 <= j^2 Δ^2
      have hdeg_ge : 2 * (n - 1) ≤ ∑ v : Fin n, G.degree v := by
        simpa [Fintype.card_fin] using connected_sum_degrees_ge G hconn
      have htr2 : (∑ v : Fin n, (G.degree v : ℝ)) = ∑ i : Fin (Fintype.card (Fin n)), graphEigenvalues G i ^ 2 := by
        have h1 : (G.adjMatrix ℝ ^ 2).trace = ∑ i : Fin (Fintype.card (Fin n)), graphEigenvalues G i ^ 2 := by
          convert graph_trace_pow_eq_sum_eig G 2
        rw [← h1, pow_two, Matrix.trace]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Matrix.diag_apply]
        exact (G.adjMatrix_mul_self_apply_self v).symm
      have htr1 : ∑ i : Fin (Fintype.card (Fin n)), graphEigenvalues G i = 0 := by
        have h1 : (G.adjMatrix ℝ ^ 1).trace = ∑ i : Fin (Fintype.card (Fin n)), graphEigenvalues G i ^ 1 := by
          convert graph_trace_pow_eq_sum_eig G 1
        simp only [pow_one] at h1
        rw [← h1, Matrix.trace]
        refine Finset.sum_eq_zero (fun v _ => by simp [Matrix.diag_apply, SimpleGraph.adjMatrix_apply])
      set Top : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun i => i.val < j - 1)
      set Bot : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun i => j - 1 ≤ i.val)
      have hdisj : Disjoint Top Bot := Finset.disjoint_left.mpr (fun i h1 h2 => by
        simp only [Top, Bot, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)
      have hunion : Top ∪ Bot = Finset.univ := by
        ext i; simp only [Top, Bot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have hBot_nonpos : ∀ i ∈ Bot, graphEigenvalues G i ≤ 0 := by
        intro i hi
        have hge : j - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
        have hanti : graphEigenvalues G i ≤ lam := (adjMatrix_isHermitian G).eigenvalues₀_antitone hge
        linarith
      have hBot_sq : ∑ i ∈ Bot, graphEigenvalues G i ^ 2 ≤ (∑ i ∈ Bot, -graphEigenvalues G i) ^ 2 := by
        have hnn : ∀ i ∈ Bot, 0 ≤ -graphEigenvalues G i := fun i hi => neg_nonneg.mpr (hBot_nonpos i hi)
        calc ∑ i ∈ Bot, graphEigenvalues G i ^ 2
            = ∑ i ∈ Bot, (-graphEigenvalues G i) ^ 2 := Finset.sum_congr rfl (fun i _ => by ring)
          _ ≤ (∑ i ∈ Bot, -graphEigenvalues G i) ^ 2 := by
              rw [sq, Finset.sum_mul_sum]
              have hdiag : ∀ i ∈ Bot, (-graphEigenvalues G i) ^ 2 ≤
                  ∑ k ∈ Bot, (-graphEigenvalues G i) * (-graphEigenvalues G k) := fun i hi => by
                have h1 := Finset.single_le_sum (f := fun k => (-graphEigenvalues G i) * (-graphEigenvalues G k))
                  (fun k hk => mul_nonneg (hnn i hi) (hnn k hk)) hi
                rwa [sq]
              exact Finset.sum_le_sum hdiag
      have hBot_eq_Top : ∑ i ∈ Bot, -graphEigenvalues G i = ∑ i ∈ Top, graphEigenvalues G i := by
        rw [← hunion, Finset.sum_union hdisj] at htr1
        rw [Finset.sum_neg_distrib]; linarith
      have hTop_card : Top.card ≤ j - 1 := by
        have hmaps : Set.MapsTo (fun i : Fin (Fintype.card (Fin n)) => i.val)
            (Top : Set (Fin (Fintype.card (Fin n)))) (Finset.range (j - 1) : Set ℕ) := by
          intro i hi; rw [Finset.mem_coe, Finset.mem_range]
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        have hinj : Set.InjOn (fun i : Fin (Fintype.card (Fin n)) => i.val)
            (Top : Set (Fin (Fintype.card (Fin n)))) := fun _ _ _ _ h => Fin.ext h
        have := Finset.card_le_card_of_injOn (fun i : Fin (Fintype.card (Fin n)) => i.val) hmaps hinj
        rwa [Finset.card_range] at this
      have habs_le : ∀ i : Fin (Fintype.card (Fin n)), |graphEigenvalues G i| ≤ (Δ : ℝ) := fun i =>
        le_trans (graph_abs_eig₀_le_spectralRadius G i) (graphSpectralRadius_le_maxDegree G Δ hdeg)
      have hTop_sq : ∑ i ∈ Top, graphEigenvalues G i ^ 2 ≤ ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 := by
        calc ∑ i ∈ Top, graphEigenvalues G i ^ 2
            ≤ ∑ _i ∈ Top, (Δ : ℝ) ^ 2 := Finset.sum_le_sum (fun i _ => by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (graphEigenvalues G i), habs_le i]) (habs_le i))
          _ = (Top.card : ℝ) * (Δ : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTop_card) (sq_nonneg _)
      have hTop_sum : |∑ i ∈ Top, graphEigenvalues G i| ≤ ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) := by
        calc |∑ i ∈ Top, graphEigenvalues G i|
            ≤ ∑ i ∈ Top, |graphEigenvalues G i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Top, (Δ : ℝ) := Finset.sum_le_sum (fun i _ => habs_le i)
          _ = (Top.card : ℝ) * (Δ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTop_card) (by positivity)
      have hTop_sum_sq : (∑ i ∈ Top, graphEigenvalues G i) ^ 2 ≤ (((j - 1 : ℕ) : ℝ) * (Δ : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (∑ i ∈ Top, graphEigenvalues G i), hTop_sum]) hTop_sum
      have hsum_all : ∑ i : Fin (Fintype.card (Fin n)), graphEigenvalues G i ^ 2 ≤ (j : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by
        rw [← hunion, Finset.sum_union hdisj]
        have hj1R : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
        have h1 : ((j - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 + (((j - 1 : ℕ) : ℝ) * (Δ : ℝ)) ^ 2 ≤
            (j : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by
          rw [hj1R]
          have : (j : ℝ) ^ 2 * (Δ : ℝ) ^ 2 - (((j : ℝ) - 1) * (Δ : ℝ) ^ 2 + (((j : ℝ) - 1) * (Δ : ℝ)) ^ 2) =
              (j : ℝ) * (Δ : ℝ) ^ 2 := by ring
          have : 0 ≤ (j : ℝ) * (Δ : ℝ) ^ 2 := by positivity
          linarith
        rw [hBot_eq_Top] at hBot_sq
        linarith
      have hdeg_R : (2 * ((n : ℝ) - 1)) ≤ ∑ v : Fin n, (G.degree v : ℝ) := by
        have h1 : ((2 * (n - 1) : ℕ) : ℝ) ≤ ((∑ v : Fin n, G.degree v : ℕ) : ℝ) := by exact_mod_cast hdeg_ge
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_sum] at h1
        exact h1
      have h2n : (2 * ((n : ℝ) - 1)) ≤ (j : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by linarith
      have hnM : (j : ℝ) ^ 2 * (Δ : ℝ) ^ 2 + 2 ≤ (n : ℝ) := by
        have : M_neg ≤ n := by omega
        exact_mod_cast this
      linarith
    -- Case 2: lam > 0. Define r₁ = ⌊c * log(log n)⌋, q = ⌊c * log n / r₁⌋, r₂ = q * r₁, r = r₁ + r₂
    have hn_ge_T0 : T₀ ≤ (n : ℝ) := by
      have h1 : T₀ ≤ max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4))) :=
        le_max_left _ _
      have h2 : max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4))) ≤
          (⌈max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)))⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h3 : (⌈max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)))⌉₊ : ℝ) ≤ (n : ℝ) := by
        have : ⌈max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)))⌉₊ ≤ n := by omega
        exact_mod_cast this
      linarith
    have hlln_ge : 2 / c ≤ Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.exp (Real.exp (2 / c)) ≤ (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge_T0
      have h2 : Real.exp (2 / c) ≤ Real.log (n : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      have h3 : 2 / c ≤ Real.log (Real.log (n : ℝ)) := by
        have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
      exact h3
    have hlogn_ge1 : 64 / c ^ 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp (max (64 / c ^ 2) ((16 / c) ^ 2)) ≤ (n : ℝ) :=
        le_trans (le_max_right _ _) hn_ge_T0
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      exact le_trans (le_max_left _ _) h2
    have hlogn_ge2 : (16 / c) ^ 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp (max (64 / c ^ 2) ((16 / c) ^ 2)) ≤ (n : ℝ) :=
        le_trans (le_max_right _ _) hn_ge_T0
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      exact le_trans (le_max_right _ _) h2
    set r₁ : ℕ := ⌊c * Real.log (Real.log (n : ℝ))⌋₊
    have hr₁_ge2 : 2 ≤ r₁ := by
      have h1 : (2 : ℝ) ≤ c * Real.log (Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlln_ge hc_pos.le
        rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
      exact Nat.le_floor h1
    have hr₁_le : (r₁ : ℝ) ≤ c * Real.log (Real.log (n : ℝ)) := Nat.floor_le (by positivity)
    have hr₁_ge_half : c * Real.log (Real.log (n : ℝ)) / 2 ≤ (r₁ : ℝ) := by
      have h1 : c * Real.log (Real.log (n : ℝ)) - 1 < (r₁ : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ c * Real.log (Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlln_ge hc_pos.le
        rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
      linarith
    have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (show 0 < r₁ by omega)
    set q : ℕ := ⌊c * Real.log (n : ℝ) / (r₁ : ℝ)⌋₊
    have hq_ge2 : 2 ≤ q := by
      -- log n >= 4 * log(log n) for log n >= 16, so c * log n / r₁ >= log n / log(log n) >= 2
      have hll_le_sq : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 4 := by
        have h1 : Real.log (Real.log (n : ℝ) / 4) ≤ Real.log (n : ℝ) / 4 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        -- Even simpler: log(x) <= sqrt(x) for all x > 0, and sqrt(log n) <= log n / 4 when log n >= 16
        have hsqrt : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
          have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (n : ℝ)))
          rw [Real.log_sqrt (by linarith)] at hs
          linarith
        have hlog_ge64 : (64 : ℝ) ≤ Real.log (n : ℝ) := by
          have hc1 : c ≤ 1 := by
            simp only [c]
            have hlb : 1 / 2 ≤ Real.log (B : ℝ) := by
              have h2B : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
              have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
                have : Real.exp (1 / 2) ≤ 2 := by
                  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
                    rw [← Real.exp_add]; norm_num
                  have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
                  nlinarith [Real.exp_pos (1 / 2)]
                have := Real.log_le_log (Real.exp_pos _) this
                rwa [Real.log_exp] at this
              exact le_trans hl2 (Real.log_le_log (by norm_num) h2B)
            rw [div_le_one (by positivity)]; linarith
          have : (64 : ℝ) ≤ 64 / c ^ 2 := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          linarith
        have h8s : 8 * Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
          have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
            Real.mul_self_sqrt (by linarith)
          nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))]
        linarith
      have hdiv_ge : (2 : ℝ) ≤ c * Real.log (n : ℝ) / (r₁ : ℝ) := by
        rw [le_div_iff₀ hr₁_pos]
        have : 2 * (r₁ : ℝ) ≤ 2 * (c * Real.log (Real.log (n : ℝ))) := by linarith
        nlinarith
      exact Nat.le_floor hdiv_ge
    set r₂ : ℕ := q * r₁
    have hr₂_ge4 : 4 ≤ r₂ := by change 4 ≤ q * r₁; nlinarith
    set r : ℕ := r₁ + r₂
    have hr₂_le : (r₂ : ℝ) ≤ c * Real.log (n : ℝ) := by
      have hqle : (q : ℝ) ≤ c * Real.log (n : ℝ) / (r₁ : ℝ) := Nat.floor_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hqle hr₁_pos.le
      rw [div_mul_cancel₀ _ hr₁_pos.ne'] at hmul
      simpa [r₂] using hmul
    have hr₂_ge : c * Real.log (n : ℝ) / 2 ≤ (r₂ : ℝ) := by
      have hqgt : c * Real.log (n : ℝ) / (r₁ : ℝ) - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
      have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
      have hqhalf : c * Real.log (n : ℝ) / (r₁ : ℝ) / 2 ≤ (q : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hqhalf hr₁_pos.le
      have : c * Real.log (n : ℝ) / (r₁ : ℝ) / 2 * (r₁ : ℝ) = c * Real.log (n : ℝ) / 2 := by
        field_simp
      rw [this] at hmul
      simpa [r₂] using hmul
    have hr_le : (r : ℝ) ≤ 2 * c * Real.log (n : ℝ) := by
      have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (n : ℝ)); linarith
      have hr_cast : (r : ℝ) = (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast rfl
      nlinarith
    -- Define U = {v : λ_1(G_r(v)) > lam} and maximal 2(r+1)-separated subset U₀ ⊆ U
    set U : Finset (Fin n) := Finset.univ.filter (fun v => lam < graphSpectralRadius (G.induce (rBall G r v)))
    -- Existence of maximal 2(r+1)-separated subset U₀ of U
    have hU₀_ex : ∃ U₀ : Finset (Fin n), U₀ ⊆ U ∧
        (∀ u ∈ U₀, ∀ v ∈ U₀, u ≠ v → ((2 * (r + 1) : ℕ) : ℕ∞) ≤ G.edist u v) ∧
        (∀ v ∈ U, ∃ u ∈ U₀, G.edist u v ≤ ((2 * (r + 1) : ℕ) : ℕ∞)) := by
      set Fams : Finset (Finset (Fin n)) := U.powerset.filter (fun A =>
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((2 * (r + 1) : ℕ) : ℕ∞) ≤ G.edist u v)
      have hFams_ne : Fams.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
      obtain ⟨U₀, hU₀_mem, hU₀_max⟩ := Finset.exists_max_image Fams Finset.card hFams_ne
      have hU₀f := Finset.mem_filter.mp hU₀_mem
      refine ⟨U₀, Finset.mem_powerset.mp hU₀f.1, hU₀f.2, ?_⟩
      intro v hv
      by_contra hfar
      push_neg at hfar
      have hv_not : v ∉ U₀ := fun h => by
        have hlt := hfar v h; simp at hlt
      have hins_mem : insert v U₀ ∈ Fams := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hv, Finset.mem_powerset.mp hU₀f.1⟩), ?_⟩
        intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · rw [SimpleGraph.edist_comm]; exact (hfar b hb).le
        · exact (hfar a ha).le
        · exact hU₀f.2 a ha b hb hab
      have hle := hU₀_max (insert v U₀) hins_mem
      rw [Finset.card_insert_of_notMem hv_not] at hle
      omega
    obtain ⟨U₀, hU₀_sub, hU₀_sep, hU₀_cov⟩ := hU₀_ex
    have hU₀_lt : U₀.card < j := by
      refine card_separated_high_balls_lt_j G hj1 (by rwa [Fintype.card_fin]) U₀ hU₀_sep ?_
      intro u hu
      exact (Finset.mem_filter.mp (hU₀_sub hu)).2
    have hU_card : U.card ≤ j * B ^ (2 * (r + 1)) := by
      have hsub : U ⊆ U₀.biUnion (fun u => Finset.univ.filter (fun v => G.edist u v ≤ ((2 * (r + 1) : ℕ) : ℕ∞))) := by
        intro v hv
        obtain ⟨u, hu, hd⟩ := hU₀_cov v hv
        exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
      calc U.card
          ≤ (U₀.biUnion (fun u => Finset.univ.filter (fun v => G.edist u v ≤ ((2 * (r + 1) : ℕ) : ℕ∞)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u ∈ U₀, (Finset.univ.filter (fun v => G.edist u v ≤ ((2 * (r + 1) : ℕ) : ℕ∞))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U₀, (Δ + 1) ^ (2 * (r + 1)) :=
            Finset.sum_le_sum (fun u _ => rBall_card_le G Δ hdeg (2 * (r + 1)) u)
        _ = U₀.card * (Δ + 1) ^ (2 * (r + 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ j * B ^ (2 * (r + 1)) :=
            Nat.mul_le_mul (le_of_lt hU₀_lt) (Nat.pow_le_pow_left (le_max_right 2 (Δ + 1)) _)
    -- Get r₁-net V₀ of G of size <= ceil(n / (r₁ + 1))
    obtain ⟨V₀, hV₀_net, hV₀_card⟩ := prove_claim_7 n r₁ (by omega) (by omega) G hconn
    -- Delete D = V₀ ∪ U to get H = G.induce {v | v ∉ D}
    set D : Finset (Fin n) := V₀ ∪ U
    set V_H : Set (Fin n) := {v : Fin n | v ∉ D}
    set H : SimpleGraph V_H := G.induce V_H
    -- Bound multiplicity of lam in H
    have hmult_H : (graphEigMult H lam : ℝ) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      -- For every v ∈ V_H, λ_1(H_{r₂}(v))^(2 r₁) <= lam^(2 r₁) - 1
      have hloc_bd : ∀ v : V_H, graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₁) ≤ lam ^ (2 * r₁) - 1 := by
        intro v
        have hvU : v.1 ∉ U := fun h => v.2 (Finset.mem_union_right _ h)
        have hGr_le : graphSpectralRadius (G.induce (rBall G r v.1)) ≤ lam := by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hvU
          exact hvU
        -- Vertices of G_r(v) outside H_{r₂}(v) form an r₁-net of G_r(v)
        set Grv := G.induce (rBall G r v.1)
        set S_loc : Finset (rBall G r v.1) := Finset.univ.filter (fun x =>
          ¬ (∃ hx : x.1 ∈ V_H, H.edist v ⟨x.1, hx⟩ ≤ (r₂ : ℕ∞)))
        have hS_loc_net : IsRNet Grv r₁ S_loc := by
          intro x
          by_cases hxS : x ∈ S_loc
          · exact ⟨x, hxS, by simp⟩
          · simp only [S_loc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hxS
            obtain ⟨hxH, hx_edist⟩ := hxS
            -- Since V₀ is an r₁-net of G, find s ∈ V₀ with G.edist x.1 s <= r₁
            obtain ⟨s, hsV₀, hxs⟩ := hV₀_net x.1
            have hreach : G.Reachable x.1 s := SimpleGraph.edist_ne_top_iff_reachable.mp (by
              intro htop; rw [htop] at hxs; exact ENat.coe_ne_top _ (top_le_iff.mp hxs))
            obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
            have hplen_le : p.length ≤ r₁ := by
              rw [hp_len]
              have h1 : (G.dist x.1 s : ℕ∞) = G.edist x.1 s := hreach.coe_dist_eq_edist
              rw [← h1] at hxs; exact Nat.cast_le.mp hxs
            -- Every vertex z on p lies in rBall G r v.1 (since G.edist v.1 x.1 <= r₂ and G.edist x.1 z <= r₁)
            have hvx : G.edist v.1 x.1 ≤ (r₂ : ℕ∞) := by
              have h1 : G.edist v.1 x.1 ≤ H.edist v ⟨x.1, hxH⟩ :=
                hom_edist_le (SimpleGraph.Embedding.induce V_H).toHom v ⟨x.1, hxH⟩
              exact le_trans h1 hx_edist
            have hp_in_B : ∀ z ∈ p.support, z ∈ rBall G r v.1 := by
              intro z hz
              have hxz : G.edist x.1 z ≤ (p.length : ℕ∞) := by
                have h1 := SimpleGraph.edist_le (p.takeUntil z hz)
                have h2 : (p.takeUntil z hz).length ≤ p.length := SimpleGraph.Walk.length_takeUntil_le p hz
                exact le_trans h1 (by exact_mod_cast h2)
              have htri := SimpleGraph.edist_triangle (G := G) (u := v.1) (v := x.1) (w := z)
              calc G.edist v.1 z ≤ G.edist v.1 x.1 + G.edist x.1 z := htri
                _ ≤ (r₂ : ℕ∞) + (r₁ : ℕ∞) := add_le_add hvx (le_trans hxz (by exact_mod_cast hplen_le))
                _ = (r : ℕ∞) := by norm_cast; omega
            have hs_in_B : s ∈ rBall G r v.1 := hp_in_B s (SimpleGraph.Walk.end_mem_support p)
            have hs_in_S : ⟨s, hs_in_B⟩ ∈ S_loc := by
              simp only [S_loc, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
              intro hsH _; exact hsH (Finset.mem_union_left _ hsV₀)
            -- Lift p to a walk in Grv of length p.length <= r₁
            have hlift : ∀ {a b : Fin n} (w : G.Walk a b) (ha : a ∈ rBall G r v.1) (hb : b ∈ rBall G r v.1),
                (∀ z ∈ w.support, z ∈ rBall G r v.1) →
                ∃ q' : Grv.Walk ⟨a, ha⟩ ⟨b, hb⟩, q'.length = w.length := by
              intro a b w
              induction w with
              | nil => intro _ _ _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
              | @cons a c b hac w' ihw =>
                intro ha hb hsupp
                have hc := hsupp c (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support w'))
                obtain ⟨q', hq'⟩ := ihw hc hb (fun z hz => hsupp z (List.mem_cons_of_mem a hz))
                exact ⟨SimpleGraph.Walk.cons (show Grv.Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac) q', by simp [hq']⟩
            obtain ⟨q', hq'⟩ := hlift p x.2 hs_in_B hp_in_B
            refine ⟨⟨s, hs_in_B⟩, hs_in_S, ?_⟩
            calc Grv.edist x ⟨s, hs_in_B⟩ ≤ (q'.length : ℕ∞) := SimpleGraph.edist_le q'
              _ = (p.length : ℕ∞) := by rw [hq']
              _ ≤ (r₁ : ℕ∞) := by exact_mod_cast hplen_le
        -- Note Grv.induce {x | x ∉ S_loc} is isomorphic to H.induce (rBall H r₂ v)
        have hrem_ne : ({x : rBall G r v.1 | x ∉ S_loc} : Set (rBall G r v.1)).Nonempty := by
          refine ⟨⟨v.1, by simp [rBall]⟩, ?_⟩
          simp only [Set.mem_setOf_eq, S_loc, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          exact ⟨v.2, by simp⟩
        have hdel := delete_rNet_spectralRadius_le r₁ (by omega) Grv S_loc hS_loc_net hrem_ne
        -- Build graph iso between H.induce (rBall H r₂ v) and Grv.induce {x | x ∉ S_loc}
        have hv_ball_sub : ∀ w : rBall H r₂ v, w.1.1 ∈ rBall G r v.1 := fun w => by
          have h1 : G.edist v.1 w.1.1 ≤ H.edist v w.1 :=
            hom_edist_le (SimpleGraph.Embedding.induce V_H).toHom v w.1
          have h2 : H.edist v w.1 ≤ (r₂ : ℕ∞) := w.2
          exact le_trans (le_trans h1 h2) (by exact_mod_cast (show r₂ ≤ r by omega))
        let hiso : (H.induce (rBall H r₂ v)) ≃g (Grv.induce {x : rBall G r v.1 | x ∉ S_loc}) :=
          { toFun := fun w => ⟨⟨w.1.1, hv_ball_sub w⟩, by
              simp only [Set.mem_setOf_eq, S_loc, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              exact ⟨w.1.2, w.2⟩⟩
            invFun := fun x =>
              let hx : ∃ h : x.1.1 ∈ V_H, H.edist v ⟨x.1.1, h⟩ ≤ (r₂ : ℕ∞) := by
                have h := x.2
                simp only [Set.mem_setOf_eq, S_loc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
                exact h
              ⟨⟨x.1.1, hx.choose⟩, hx.choose_spec⟩
            left_inv := fun w => by apply Subtype.ext; apply Subtype.ext; rfl
            right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
            map_rel_iff' := fun {a b} => by rfl }
        rw [graphIso_spectralRadius hiso]
        have hdel' : graphSpectralRadius (Grv.induce {x : rBall G r v.1 | x ∉ S_loc}) ^ (2 * r₁) ≤
            graphSpectralRadius Grv ^ (2 * r₁) - 1 := by convert hdel
        have hpow_le : graphSpectralRadius Grv ^ (2 * r₁) ≤ lam ^ (2 * r₁) :=
          pow_le_pow_left₀ (graphSpectralRadius_nonneg Grv) hGr_le (2 * r₁)
        linarith
      -- Now split on whether lam <= 1 or lam > 1
      by_cases hlam1 : lam ≤ 1
      · -- If 0 < lam <= 1, then lam^(2 r₁) - 1 <= 0, so every H_{r₂}(v) has spectral radius 0, so mult_H(lam) = 0
        have hsum0 : ∑ i : Fin (Fintype.card V_H), graphEigenvalues H i ^ (2 * r₂) ≤ 0 := by
          have h44 := sum_eig_pow_le_sum_local_spectralRadius r₂ (by omega) H
          have hloc0 : ∀ v : V_H, graphSpectralRadius (H.induce (rBall H r₂ v)) = 0 := by
            intro v
            have h1 := hloc_bd v
            have h2 : lam ^ (2 * r₁) ≤ 1 := pow_le_one₀ hlam_pos.le hlam1
            have h3 : graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₁) ≤ 0 := by linarith
            have h4 : 0 ≤ graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₁) :=
              pow_nonneg (graphSpectralRadius_nonneg _) _
            have h5 : graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₁) = 0 := by linarith
            exact eq_zero_of_pow_eq_zero h5
          have hrhs0 : ∑ v : V_H, graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₂) = 0 :=
            Finset.sum_eq_zero (fun v _ => by rw [hloc0 v, zero_pow (by omega)])
          linarith
        have hm0 : graphEigMult H lam = 0 := by
          by_contra hne0
          have hpos : 0 < (Finset.univ.filter (fun i : Fin (Fintype.card V_H) => graphEigenvalues H i = lam)).card :=
            Nat.pos_of_ne_zero hne0
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
          have heq : graphEigenvalues H i₀ = lam := (Finset.mem_filter.mp hi₀).2
          have hle := Finset.single_le_sum (f := fun i : Fin (Fintype.card V_H) => graphEigenvalues H i ^ (2 * r₂))
            (fun i _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i₀)
          rw [heq] at hle
          have hlampow : 0 < lam ^ (2 * r₂) := pow_pos hlam_pos _
          linarith
        rw [hm0, Nat.cast_zero]; positivity
      · push_neg at hlam1
        -- lam > 1 and lam <= Δ <= B
        have h44 := sum_eig_pow_le_sum_local_spectralRadius r₂ (by omega) H
        have hmult_pow : (graphEigMult H lam : ℝ) * lam ^ (2 * r₂) ≤
            ∑ i : Fin (Fintype.card V_H), graphEigenvalues H i ^ (2 * r₂) := by
          unfold graphEigMult
          calc ((Finset.univ.filter (fun i : Fin (Fintype.card V_H) => graphEigenvalues H i = lam)).card : ℝ) *
                lam ^ (2 * r₂)
              = ∑ _i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V_H) => graphEigenvalues H i = lam),
                  lam ^ (2 * r₂) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V_H) => graphEigenvalues H i = lam),
                  graphEigenvalues H i ^ (2 * r₂) :=
                Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
            _ ≤ ∑ i : Fin (Fintype.card V_H), graphEigenvalues H i ^ (2 * r₂) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun i _ _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        have hloc_r₂ : ∀ v : V_H, graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₂) ≤
            (lam ^ (2 * r₁) - 1) ^ q := by
          intro v
          have h1 : 2 * r₂ = (2 * r₁) * q := by simp only [r₂]; ring
          rw [h1, pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg (graphSpectralRadius_nonneg _) _) (hloc_bd v) q
        have hcardVH : (Fintype.card V_H : ℝ) ≤ (n : ℝ) := by
          have : Fintype.card V_H ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
          rw [Fintype.card_fin] at this; exact_mod_cast this
        have hlam_r1_gt1 : 1 < lam ^ (2 * r₁) := one_lt_pow₀ hlam1 (by omega)
        have hsum_le : ∑ v : V_H, graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₂) ≤
            (lam ^ (2 * r₁) - 1) ^ q * (n : ℝ) := by
          calc ∑ v : V_H, graphSpectralRadius (H.induce (rBall H r₂ v)) ^ (2 * r₂)
              ≤ ∑ _v : V_H, (lam ^ (2 * r₁) - 1) ^ q := Finset.sum_le_sum (fun v _ => hloc_r₂ v)
            _ = (Fintype.card V_H : ℝ) * (lam ^ (2 * r₁) - 1) ^ q := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ (n : ℝ) * (lam ^ (2 * r₁) - 1) ^ q :=
                mul_le_mul_of_nonneg_right hcardVH (pow_nonneg (by linarith) _)
            _ = (lam ^ (2 * r₁) - 1) ^ q * (n : ℝ) := mul_comm _ _
        -- Divide by lam^(2 * r₂) = (lam^(2 * r₁))^q
        have hrat : (graphEigMult H lam : ℝ) ≤ (1 - (lam ^ (2 * r₁))⁻¹) ^ q * (n : ℝ) := by
          have hlampow_pos : 0 < lam ^ (2 * r₂) := pow_pos hlam_pos _
          have hdiv_eq : (lam ^ (2 * r₁) - 1) ^ q / lam ^ (2 * r₂) = (1 - (lam ^ (2 * r₁))⁻¹) ^ q := by
            have h1 : 2 * r₂ = (2 * r₁) * q := by simp only [r₂]; ring
            have h2 : lam ^ (2 * r₂) = (lam ^ (2 * r₁)) ^ q := by rw [h1, pow_mul]
            rw [h2, ← div_pow]
            congr 1
            have hne : lam ^ (2 * r₁) ≠ 0 := (pow_pos hlam_pos _).ne'
            field_simp
          have hle1 : (graphEigMult H lam : ℝ) * lam ^ (2 * r₂) ≤ (lam ^ (2 * r₁) - 1) ^ q * (n : ℝ) :=
            le_trans hmult_pow (le_trans h44 hsum_le)
          rw [← le_div_iff₀ hlampow_pos] at hle1
          calc (graphEigMult H lam : ℝ)
              ≤ (lam ^ (2 * r₁) - 1) ^ q * (n : ℝ) / lam ^ (2 * r₂) := hle1
            _ = ((lam ^ (2 * r₁) - 1) ^ q / lam ^ (2 * r₂)) * (n : ℝ) := by ring
            _ = (1 - (lam ^ (2 * r₁))⁻¹) ^ q * (n : ℝ) := by rw [hdiv_eq]
        -- Use 1 - x <= exp(-x), so (1 - lam^(-2 r₁))^q <= exp(-q * lam^(-2 r₁)) <= 1 / (q * lam^(-2 r₁))
        have hexp_bd : (1 - (lam ^ (2 * r₁))⁻¹) ^ q ≤ Real.exp (-((q : ℝ) * (lam ^ (2 * r₁))⁻¹)) := by
          have h1 : 1 - (lam ^ (2 * r₁))⁻¹ ≤ Real.exp (-(lam ^ (2 * r₁))⁻¹) := by
            have := Real.add_one_le_exp (-(lam ^ (2 * r₁))⁻¹); linarith
          have hnn : 0 ≤ 1 - (lam ^ (2 * r₁))⁻¹ := by
            have : (lam ^ (2 * r₁))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_r1_gt1.le
            linarith
          calc (1 - (lam ^ (2 * r₁))⁻¹) ^ q
              ≤ Real.exp (-(lam ^ (2 * r₁))⁻¹) ^ q := pow_le_pow_left₀ hnn h1 q
            _ = Real.exp ((q : ℝ) * -(lam ^ (2 * r₁))⁻¹) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (-((q : ℝ) * (lam ^ (2 * r₁))⁻¹)) := by congr 1; ring
        -- Bound lam^(2 r₁) <= B^(2 r₁) <= (log n)^(1/8) <= (log n)^(1/2) / 4? Check directly:
        have hlam_pow_le : lam ^ (2 * r₁) ≤ Real.sqrt (Real.log (n : ℝ)) := by
          have hlamB : lam ≤ (B : ℝ) := by
            have : Δ ≤ B := le_trans (Nat.le_succ Δ) (le_max_right 2 (Δ + 1))
            exact le_trans hlam_le_Δ (by exact_mod_cast this)
          have h1 : lam ^ (2 * r₁) ≤ (B : ℝ) ^ (2 * r₁) := pow_le_pow_left₀ hlam_pos.le hlamB _
          have h2 : (B : ℝ) ^ (2 * r₁) = Real.exp ((2 * (r₁ : ℝ)) * Real.log (B : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; push_cast; ring
          have h3 : 2 * (r₁ : ℝ) * Real.log (B : ℝ) ≤ (1 / 2) * Real.log (Real.log (n : ℝ)) := by
            have hcB : c * Real.log (B : ℝ) = 1 / 16 := by simp only [c]; field_simp
            have : 2 * (r₁ : ℝ) * Real.log (B : ℝ) ≤ 2 * (c * Real.log (Real.log (n : ℝ))) * Real.log (B : ℝ) := by
              have := mul_le_mul_of_nonneg_right hr₁_le hlogB_pos.le; linarith
            calc 2 * (r₁ : ℝ) * Real.log (B : ℝ)
                ≤ 2 * (c * Real.log (B : ℝ)) * Real.log (Real.log (n : ℝ)) := by linarith
              _ = (1 / 8) * Real.log (Real.log (n : ℝ)) := by rw [hcB]; ring
              _ ≤ (1 / 2) * Real.log (Real.log (n : ℝ)) := by linarith
          calc lam ^ (2 * r₁) ≤ Real.exp ((1 / 2) * Real.log (Real.log (n : ℝ))) :=
                le_trans h1 (h2 ▸ Real.exp_le_exp.mpr h3)
            _ = Real.sqrt (Real.log (n : ℝ)) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; congr 1; ring
        -- Show q * lam^(-2 r₁) >= log(log n)
        have hq_big : Real.log (Real.log (n : ℝ)) ≤ (q : ℝ) * (lam ^ (2 * r₁))⁻¹ := by
          have hq_lo : c * Real.log (n : ℝ) / (2 * (r₁ : ℝ)) ≤ (q : ℝ) := by
            have h1 : (r₂ : ℝ) = (q : ℝ) * (r₁ : ℝ) := by exact_mod_cast rfl
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hr₁_hi : (r₁ : ℝ) ≤ c * Real.log (Real.log (n : ℝ)) := hr₁_le
          have hq_lo2 : Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) ≤ (q : ℝ) := by
            calc Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ)))
                = c * Real.log (n : ℝ) / (2 * (c * Real.log (Real.log (n : ℝ)))) := by field_simp
              _ ≤ c * Real.log (n : ℝ) / (2 * (r₁ : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
              _ ≤ (q : ℝ) := hq_lo
          have hll_sq_le : 2 * (Real.log (Real.log (n : ℝ))) ^ 2 ≤ Real.log (n : ℝ) / lam ^ (2 * r₁) := by
            have hlamB : lam ≤ (B : ℝ) := by
              have : Δ ≤ B := le_trans (Nat.le_succ Δ) (le_max_right 2 (Δ + 1))
              exact le_trans hlam_le_Δ (by exact_mod_cast this)
            have h1 : lam ^ (2 * r₁) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 8) := by
              have h1a : lam ^ (2 * r₁) ≤ (B : ℝ) ^ (2 * r₁) := pow_le_pow_left₀ hlam_pos.le hlamB _
              have h2a : (B : ℝ) ^ (2 * r₁) = Real.exp ((2 * (r₁ : ℝ)) * Real.log (B : ℝ)) := by
                rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; push_cast; ring
              have hcB : c * Real.log (B : ℝ) = 1 / 16 := by simp only [c]; field_simp
              have h3a : 2 * (r₁ : ℝ) * Real.log (B : ℝ) ≤ (1 / 8) * Real.log (Real.log (n : ℝ)) := by
                have := mul_le_mul_of_nonneg_right hr₁_le hlogB_pos.le
                calc 2 * (r₁ : ℝ) * Real.log (B : ℝ)
                    ≤ 2 * (c * Real.log (B : ℝ)) * Real.log (Real.log (n : ℝ)) := by linarith
                  _ = (1 / 8) * Real.log (Real.log (n : ℝ)) := by rw [hcB]; ring
              calc lam ^ (2 * r₁) ≤ Real.exp ((1 / 8) * Real.log (Real.log (n : ℝ))) :=
                    le_trans h1a (h2a ▸ Real.exp_le_exp.mpr h3a)
                _ = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 8) := by
                    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
            -- Now show 2 * (log(log n))^2 * (log n)^(1/8) <= log n, i.e. 2 * (log(log n))^2 <= (log n)^(7/8)
            -- Put y = (log n)^(1/8). Then log(log n) = 8 * log y, and we need 128 * (log y)^2 <= y^7.
            -- Using log y = 2 * log(y^(1/2)) <= 2 * (y^(1/2) - 1) <= 2 * y^(1/2), Wait:
            -- log y <= y - 1? Even tighter: log(y / 1) -> y^7 >= 128 * (2 * y^(1/2))^2 = 512 * y iff y^6 >= 512 iff y >= 512^(1/6) = 2.83 iff log n >= 2.83^8 = 4096!
            -- And since c = 1 / (16 * log B) <= 1 / (16 * log 2) < 1 / 11, (16 / c)^2 > 176^2 = 30976 > 4096!!
            set y := (Real.log (n : ℝ)) ^ ((1 : ℝ) / 8)
            have hy_pos : 0 < y := Real.rpow_pos_of_pos (by linarith) _
            have hy8 : y ^ 8 = Real.log (n : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
            have hy_ge3 : (3 : ℝ) ≤ y := by
              have hlog_ge : (3 : ℝ) ^ 8 ≤ Real.log (n : ℝ) := by
                have hc_le : c ≤ 1 / 10 := by
                  simp only [c]
                  have hlb : (5 : ℝ) / 8 ≤ Real.log (B : ℝ) := by
                    have h2B : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
                    have hl2 : (5 : ℝ) / 8 ≤ Real.log 2 := by
                      have : Real.exp (5 / 8) ≤ 2 := by
                        -- exp(5/8)^8 = exp(5) < 2^8 = 256 since exp(1) < 2.72 and 2.72^5 = 148.9 < 256!
                        have hpow : Real.exp (5 / 8) ^ 8 = Real.exp 5 := by
                          rw [← Real.exp_nat_mul]; norm_num
                        have he5 : Real.exp 5 < 256 := by
                          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
                          have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
                          rw [h5]
                          have : (Real.exp 1) ^ 5 < 3 ^ 5 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by norm_num)
                          norm_num at this; linarith
                        by_contra hgt; push_neg at hgt
                        have : (2 : ℝ) ^ 8 < Real.exp (5 / 8) ^ 8 :=
                          pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
                        norm_num [hpow] at this; linarith
                      have := Real.log_le_log (Real.exp_pos _) this; rwa [Real.log_exp] at this
                    exact le_trans hl2 (Real.log_le_log (by norm_num) h2B)
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                have h160 : (160 : ℝ) ≤ 16 / c := by rw [le_div_iff₀ hc_pos]; linarith
                have : (3 : ℝ) ^ 8 ≤ (16 / c) ^ 2 := by nlinarith
                linarith
              by_contra hlt; push_neg at hlt
              have : y ^ 8 < (3 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hy_pos.le (by norm_num)
              linarith
            have hll_le_y : Real.log (Real.log (n : ℝ)) ≤ 16 * Real.sqrt y := by
              have h1a : Real.log (Real.log (n : ℝ)) = 8 * Real.log y := by
                rw [← hy8, Real.log_pow]; ring
              have h2a : Real.log y = 2 * Real.log (Real.sqrt y) := by
                rw [Real.log_sqrt hy_pos.le]; ring
              have h3a : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
                Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
              linarith
            have h512 : 2 * (16 * Real.sqrt y) ^ 2 ≤ y ^ 7 := by
              have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy_pos.le
              have hlhs : 2 * (16 * Real.sqrt y) ^ 2 = 512 * y := by
                calc 2 * (16 * Real.sqrt y) ^ 2 = 512 * (Real.sqrt y) ^ 2 := by ring
                  _ = 512 * y := by rw [hsq]
              rw [hlhs]
              have hy6 : (512 : ℝ) ≤ y ^ 6 := by
                have : (3 : ℝ) ^ 6 ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy_ge3 6
                norm_num at this; linarith
              calc 512 * y ≤ y ^ 6 * y := mul_le_mul_of_nonneg_right hy6 hy_pos.le
                _ = y ^ 7 := by ring
            have h2ll : 2 * (Real.log (Real.log (n : ℝ))) ^ 2 ≤ y ^ 7 := by
              have : (Real.log (Real.log (n : ℝ))) ^ 2 ≤ (16 * Real.sqrt y) ^ 2 :=
                pow_le_pow_left₀ hlln_pos.le hll_le_y 2
              linarith
            rw [le_div_iff₀ (pow_pos hlam_pos _)]
            calc 2 * (Real.log (Real.log (n : ℝ))) ^ 2 * lam ^ (2 * r₁)
                ≤ y ^ 7 * y := mul_le_mul h2ll h1 (pow_nonneg hlam_pos.le _) (by positivity)
              _ = y ^ 8 := by ring
              _ = Real.log (n : ℝ) := hy8
          calc Real.log (Real.log (n : ℝ))
              ≤ (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ)))) * (lam ^ (2 * r₁))⁻¹ := by
                rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hlam_pos _), le_div_iff₀ (by positivity)]
                have hmul := mul_le_mul_of_nonneg_right hll_sq_le (pow_pos hlam_pos (2 * r₁)).le
                rw [div_mul_cancel₀ _ (pow_pos hlam_pos _).ne'] at hmul
                calc Real.log (Real.log (n : ℝ)) * lam ^ (2 * r₁) * (2 * Real.log (Real.log (n : ℝ)))
                    = 2 * (Real.log (Real.log (n : ℝ))) ^ 2 * lam ^ (2 * r₁) := by ring
                  _ ≤ Real.log (n : ℝ) := hmul
            _ ≤ (q : ℝ) * (lam ^ (2 * r₁))⁻¹ :=
                mul_le_mul_of_nonneg_right hq_lo2 (inv_nonneg.mpr (pow_nonneg hlam_pos.le _))
        have hexp_inv : Real.exp (-((q : ℝ) * (lam ^ (2 * r₁))⁻¹)) ≤ 1 / Real.log (Real.log (n : ℝ)) := by
          rw [Real.exp_neg, one_div]
          have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.exp ((q : ℝ) * (lam ^ (2 * r₁))⁻¹) := by
            have h2 := Real.add_one_le_exp ((q : ℝ) * (lam ^ (2 * r₁))⁻¹)
            linarith
          exact inv_anti₀ hlln_pos h1
        calc (graphEigMult H lam : ℝ)
            ≤ (1 - (lam ^ (2 * r₁))⁻¹) ^ q * (n : ℝ) := hrat
          _ ≤ Real.exp (-((q : ℝ) * (lam ^ (2 * r₁))⁻¹)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_bd hn_pos.le
          _ ≤ (1 / Real.log (Real.log (n : ℝ))) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_inv hn_pos.le
          _ = (n : ℝ) / Real.log (Real.log (n : ℝ)) := by ring
    -- Combine: mult_G(lam) <= mult_H(lam) + |V₀| + |U|
    have hdel_mult : graphEigMult G lam ≤ graphEigMult H lam + D.card := by
      convert graphEigMult_delete_le G D lam
    have hD_le : D.card ≤ V₀.card + U.card := Finset.card_union_le V₀ U
    -- Bound |V₀| <= (4/c) * n / log(log n)
    have hV₀_R : (V₀.card : ℝ) ≤ (4 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      have h1 : (V₀.card : ℝ) ≤ (⌈(n : ℝ) / ((r₁ : ℝ) + 1)⌉₊ : ℝ) := by exact_mod_cast hV₀_card
      have h2 : (⌈(n : ℝ) / ((r₁ : ℝ) + 1)⌉₊ : ℝ) < (n : ℝ) / ((r₁ : ℝ) + 1) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h3 : (n : ℝ) / ((r₁ : ℝ) + 1) ≤ (2 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
        have hden : c * Real.log (Real.log (n : ℝ)) / 2 ≤ (r₁ : ℝ) + 1 := by linarith
        calc (n : ℝ) / ((r₁ : ℝ) + 1)
            ≤ (n : ℝ) / (c * Real.log (Real.log (n : ℝ)) / 2) :=
              div_le_div_of_nonneg_left hn_pos.le (by positivity) hden
          _ = (2 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by field_simp
      have h4 : (1 : ℝ) ≤ (2 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
        have hll_le_n : Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) := by
          have ha := Real.log_le_sub_one_of_pos hn_pos
          have hb := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (n : ℝ))
          linarith
        have h1le : (1 : ℝ) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) := (one_le_div hlln_pos).mpr hll_le_n
        have hc1 : (1 : ℝ) ≤ 2 / c := by
          have hc_le : c ≤ 1 := by
            simp only [c]
            have hlb : 1 / 2 ≤ Real.log (B : ℝ) := by
              have h2B : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
              have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
                have : Real.exp (1 / 2) ≤ 2 := by
                  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
                  nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
                have := Real.log_le_log (Real.exp_pos _) this; rwa [Real.log_exp] at this
              exact le_trans hl2 (Real.log_le_log (by norm_num) h2B)
            rw [div_le_one (by positivity)]; linarith
          rw [le_div_iff₀ hc_pos]; linarith
        nlinarith
      have h24 : (2 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) +
          (2 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) =
          (4 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by ring
      linarith
    -- Bound |U| <= n / log(log n)
    have hU_R : (U.card : ℝ) ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      have h1 : (U.card : ℝ) ≤ (j : ℝ) * (B : ℝ) ^ (2 * (r + 1)) := by exact_mod_cast hU_card
      -- B^(2(r+1)) = B^2 * B^(2r) <= B^2 * n^(1/4)
      have hBr : (B : ℝ) ^ (2 * r) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have hpow : (B : ℝ) ^ (2 * r) = Real.exp ((2 * (r : ℝ)) * Real.log (B : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; push_cast; ring
        have hcB : c * Real.log (B : ℝ) = 1 / 16 := by simp only [c]; field_simp
        have hexp_le : 2 * (r : ℝ) * Real.log (B : ℝ) ≤ (1 / 4) * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hr_le hlogB_pos.le
          calc 2 * (r : ℝ) * Real.log (B : ℝ)
              ≤ 4 * (c * Real.log (B : ℝ)) * Real.log (n : ℝ) := by linarith
            _ = (1 / 4) * Real.log (n : ℝ) := by rw [hcB]; ring
        rw [hpow, Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hB2r : (j : ℝ) * (B : ℝ) ^ (2 * (r + 1)) ≤ ((j : ℝ) * (B : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have : (B : ℝ) ^ (2 * (r + 1)) = (B : ℝ) ^ 2 * (B : ℝ) ^ (2 * r) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hBr (by positivity : (0 : ℝ) ≤ (j : ℝ) * (B : ℝ) ^ 2)
        linarith
      -- Need (j * B^2) * n^(1/4) * log(log n) <= n, i.e., (j * B^2) * log(log n) <= n^(3/4)
      -- From N₀ def: log(log n) >= log(j * B^2 + 1) + 4, so log n >= exp(4) * (j * B^2 + 1)
      have hlogn_big : (j : ℝ) * (B : ℝ) ^ 2 + 1 ≤ Real.log (n : ℝ) := by
        have h1a : Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)) ≤ (n : ℝ) := by
          have ha : Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)) ≤
              max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4))) := le_max_right _ _
          have hb : max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4))) ≤
              (⌈max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)))⌉₊ : ℝ) := Nat.le_ceil _
          have hc : (⌈max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)))⌉₊ : ℝ) ≤ (n : ℝ) := by
            have : ⌈max T₀ (Real.exp (Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4)))⌉₊ ≤ n := by omega
            exact_mod_cast this
          linarith
        have h2a := Real.log_le_log (Real.exp_pos _) h1a
        rw [Real.log_exp] at h2a
        have h3a : (j : ℝ) * (B : ℝ) ^ 2 + 1 ≤ Real.exp (Real.log ((j : ℝ) * (B : ℝ) ^ 2 + 1) + 4) := by
          rw [Real.exp_add, Real.exp_log (by positivity)]
          have he4 : (1 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
          have hpos : (0 : ℝ) ≤ (j : ℝ) * (B : ℝ) ^ 2 + 1 := by positivity
          nlinarith only [he4, hpos]
        linarith
      -- Show (log n)^2 <= n^(3/4), i.e., log n <= n^(3/8):
      -- log(n^(3/8)) = (3/8) log n, wait: log n = (8/3) log(n^(3/8)) <= (8/3) n^(3/8) -> need (8/3) log n <= n^(3/8)!
      -- Even cleaner: n^(1/4) >= (log n) / 4? No, use z = n^(1/4) >= 4:
      -- log n = 4 log z <= 4 z. Wait: we need (j B^2) * log(log n) <= z^3!
      -- We have j B^2 <= log n and log(log n) <= log n, so (j B^2) * log(log n) <= (log n)^2 = 16 (log z)^2!
      -- And 16 (log z)^2 <= z^3 for all z >= 4! (Since log z <= z - 1? Better: log z = 2 log(√z) <= 2 √z, so 16 (log z)^2 <= 64 z <= z^3 for z >= 8, i.e., n >= 8^4 = 4096!)
      -- Check if n >= 4096: from hlogn_ge2, log n >= (16/c)^2 >= 160^2 = 25600 > 10, so n >= exp(10) > 22000 > 4096!!
      set z := (n : ℝ) ^ ((1 : ℝ) / 4)
      have hz_pos : 0 < z := Real.rpow_pos_of_pos hn_pos _
      have hz4 : z ^ 4 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hz_ge8 : (8 : ℝ) ≤ z := by
        have hlogn_ge10 : (10 : ℝ) ≤ Real.log (n : ℝ) := by
          have hc1 : c ≤ 1 := by
            simp only [c]
            have hlb : 1 / 2 ≤ Real.log (B : ℝ) := by
              have h2B : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
              have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
                have : Real.exp (1 / 2) ≤ 2 := by
                  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
                  nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
                have := Real.log_le_log (Real.exp_pos _) this; rwa [Real.log_exp] at this
              exact le_trans hl2 (Real.log_le_log (by norm_num) h2B)
            rw [div_le_one (by positivity)]; linarith
          have : (64 : ℝ) ≤ 64 / c ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
          linarith
        have hn_ge : (8 : ℝ) ^ 4 ≤ (n : ℝ) := by
          have h1 : Real.exp 10 ≤ (n : ℝ) := by
            have := Real.exp_le_exp.mpr hlogn_ge10; rwa [Real.exp_log hn_pos] at this
          have h2 : (8 : ℝ) ^ 4 ≤ Real.exp 10 := by
            have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
            have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            rw [h10]
            have : (2.5 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he25 10
            norm_num at this ⊢; linarith
          linarith
        by_contra hlt; push_neg at hlt
        have : z ^ 4 < (8 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hz_pos.le (by norm_num)
        linarith
      have hlogn_le_z : Real.log (n : ℝ) ≤ 8 * Real.sqrt z := by
        have h1a : Real.log (n : ℝ) = 4 * Real.log z := by rw [← hz4, Real.log_pow]; ring
        have h2a : Real.log z = 2 * Real.log (Real.sqrt z) := by rw [Real.log_sqrt hz_pos.le]; ring
        have h3a : Real.log (Real.sqrt z) ≤ Real.sqrt z - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz_pos)
        linarith
      have hprod_le : ((j : ℝ) * (B : ℝ) ^ 2) * Real.log (Real.log (n : ℝ)) ≤ z ^ 3 := by
        have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (n : ℝ)); linarith
        have h1a : ((j : ℝ) * (B : ℝ) ^ 2) * Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 := by
          rw [sq (Real.log (n : ℝ))]
          exact mul_le_mul (by linarith only [hlogn_big]) hll_le hlln_pos.le (by linarith only [hlogn_gt1])
        have h2a : (Real.log (n : ℝ)) ^ 2 ≤ (8 * Real.sqrt z) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlogn_le_z 2
        have h3a : (8 * Real.sqrt z) ^ 2 = 64 * z := by
          calc (8 * Real.sqrt z) ^ 2 = 64 * (Real.sqrt z) ^ 2 := by ring
            _ = 64 * z := by rw [Real.sq_sqrt hz_pos.le]
        have h4a : 64 * z ≤ z ^ 3 := by
          have : (64 : ℝ) ≤ z ^ 2 := by nlinarith only [hz_ge8]
          nlinarith only [this, hz_pos]
        linarith only [h1a, h2a, h3a, h4a]
      rw [le_div_iff₀ hlln_pos]
      calc (U.card : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ (((j : ℝ) * (B : ℝ) ^ 2) * z) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_trans h1 hB2r) hlln_pos.le
        _ = (((j : ℝ) * (B : ℝ) ^ 2) * Real.log (Real.log (n : ℝ))) * z := by ring
        _ ≤ z ^ 3 * z := mul_le_mul_of_nonneg_right hprod_le hz_pos.le
        _ = z ^ 4 := by ring
        _ = (n : ℝ) := hz4
    have htot_nat : (graphEigMult G lam : ℝ) ≤ (graphEigMult H lam : ℝ) + (V₀.card : ℝ) + (U.card : ℝ) := by
      have : graphEigMult G lam ≤ graphEigMult H lam + V₀.card + U.card := by omega
      exact_mod_cast this
    have hC_ge : 4 / c + 2 ≤ C := by
      have : C_asymp ≤ C := le_max_left _ _
      simp only [C_asymp] at this; linarith
    calc (graphEigMult G lam : ℝ)
        ≤ (n : ℝ) / Real.log (Real.log (n : ℝ)) +
          (4 / c) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) +
          (n : ℝ) / Real.log (Real.log (n : ℝ)) := by linarith
      _ = (4 / c + 2) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by ring
      _ ≤ C * ((n : ℝ) / Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C * (n : ℝ) / Real.log (Real.log (n : ℝ)) := by ring

-- ============================================================================
-- Section 5: Connected Component Spectral Decomposition, Theorem 1.2 (claim_1),
--            and Corollary 1.3 (claim_2)
-- ============================================================================

/-- Every connected component of G induces a nonempty connected subgraph. -/
theorem connectedComponent_induce_connected {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected := by
  have hne : Nonempty c.supp := c.nonempty_supp.to_subtype
  refine SimpleGraph.Connected.mk (fun a b => ?_)
  have hreach : G.Reachable a.1 b.1 :=
    SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
  obtain ⟨p⟩ := hreach
  have hwalk_lift : ∀ {x y : V} (w : G.Walk x y) (hx : x ∈ c.supp) (hy : y ∈ c.supp),
      (G.induce c.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y w
    induction w with
    | nil => intro hx hy; rfl
    | @cons x z y hxz w' ih =>
      intro hx hy
      have hz : z ∈ c.supp := by
        change G.connectedComponentMk z = c
        rw [← hx]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hxz.reachable).symm
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (show (G.induce c.supp).Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz)) (ih hz hy)
  exact hwalk_lift p a.2 b.2

/-- Component decomposition of ker (lam I - A_G): finrank is the sum over connected components. -/
theorem finrank_ker_eq_sum_components {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    Module.finrank ℝ (LinearMap.ker (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVecLin) =
      ∑ c : G.ConnectedComponent,
        Module.finrank ℝ (LinearMap.ker (lam • (1 : Matrix c.supp c.supp ℝ) - (G.induce c.supp).adjMatrix ℝ).mulVecLin) := by
  -- Build a linear equivalence between ker_G and Π c, ker_{G_c}
  let K := LinearMap.ker (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVecLin
  let Kc : G.ConnectedComponent → Type _ := fun c =>
    LinearMap.ker (lam • (1 : Matrix c.supp c.supp ℝ) - (G.induce c.supp).adjMatrix ℝ).mulVecLin
  let equiv : K ≃ₗ[ℝ] (∀ c : G.ConnectedComponent, Kc c) :=
    { toFun := fun x c => ⟨fun v => x.1 v.1, by
        rw [LinearMap.mem_ker]
        have hx := x.2
        rw [LinearMap.mem_ker] at hx
        ext v
        have hv := congrFun hx v.1
        simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.induce_adj] at hv ⊢
        rw [sub_eq_zero] at hv ⊢
        rw [hv]
        have hsub : ∑ w : V, (if G.Adj v.1 w then (1 : ℝ) else 0) * x.1 w =
            ∑ w ∈ Finset.univ.filter (fun w => w ∈ c.supp), (if G.Adj v.1 w then (1 : ℝ) else 0) * x.1 w := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hw => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hna : ¬ G.Adj v.1 w := fun hadj => hw (by
            change G.connectedComponentMk w = c
            rw [← v.2]; exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm)
          simp [hna]
        rw [hsub]
        symm
        refine Finset.sum_nbij (fun w : c.supp => w.1) ?_ ?_ ?_ ?_
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨w, hw⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro _ _; rfl⟩
      invFun := fun f => ⟨fun v => (f (G.connectedComponentMk v)).1 ⟨v, rfl⟩, by
        rw [LinearMap.mem_ker]
        ext v
        set c := G.connectedComponentMk v
        have hfc := (f c).2
        rw [LinearMap.mem_ker] at hfc
        have hv := congrFun hfc ⟨v, rfl⟩
        simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.induce_adj] at hv ⊢
        rw [sub_eq_zero] at hv ⊢
        rw [hv]
        have hsub : ∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * (f (G.connectedComponentMk w)).1 ⟨w, rfl⟩ =
            ∑ w ∈ Finset.univ.filter (fun w => w ∈ c.supp),
              (if G.Adj v w then (1 : ℝ) else 0) * (f (G.connectedComponentMk w)).1 ⟨w, rfl⟩ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hw => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hna : ¬ G.Adj v w := fun hadj => hw (by
            change G.connectedComponentMk w = c
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm)
          simp [hna]
        rw [hsub]
        refine Finset.sum_nbij (fun w : c.supp => w.1) ?_ ?_ ?_ ?_
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨w, hw⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro w _
          congr 1
          rcases w with ⟨w, hw⟩
          have heq_f : ∀ (c₁ c₂ : G.ConnectedComponent) (hc : c₁ = c₂) (h1 : w ∈ c₁.supp) (h2 : w ∈ c₂.supp),
              (f c₁).1 ⟨w, h1⟩ = (f c₂).1 ⟨w, h2⟩ := by
            rintro c₁ _ rfl h1 h2; rfl
          exact heq_f c (G.connectedComponentMk w) hw.symm hw rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by apply Subtype.ext; ext v; rfl
      right_inv := fun f => by
        ext c v
        rcases v with ⟨v, hv⟩
        change (f (G.connectedComponentMk v)).1 ⟨v, rfl⟩ = (f c).1 ⟨v, hv⟩
        have hvc : G.connectedComponentMk v = c := hv
        subst hvc; rfl }
  rw [equiv.finrank_eq, Module.finrank_pi_fintype]

/-- Spectral radius of a nonempty graph equals the max over its connected components. -/
theorem graphSpectralRadius_components {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (∀ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) ≤ graphSpectralRadius G) ∧
    (∃ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) = graphSpectralRadius G) := by
  have hle_all : ∀ c : G.ConnectedComponent, graphSpectralRadius (G.induce c.supp) ≤ graphSpectralRadius G := by
    intro c
    haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
    obtain ⟨u, hu_pos, hu_eig, _⟩ := connected_perron_frobenius (G.induce c.supp)
      (connectedComponent_induce_connected G c)
    let w : V → ℝ := fun v => if hv : v ∈ c.supp then u ⟨v, hv⟩ else 0
    have hw_norm : w ⬝ᵥ w = u ⬝ᵥ u := by
      simp only [dotProduct]
      have hsub : ∑ v : V, w v * w v = ∑ v ∈ Finset.univ.filter (fun v => v ∈ c.supp), w v * w v := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun v _ hv => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [w, dif_neg hv, mul_zero]
      rw [hsub]; symm
      refine Finset.sum_nbij (fun v : c.supp => v.1) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro v _; simp only [w, dif_pos v.2]
    have hw_quad : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = u ⬝ᵥ ((G.induce c.supp).adjMatrix ℝ *ᵥ u) := by
      simp only [SimpleGraph.dotProduct_mulVec_adjMatrix, SimpleGraph.induce_adj]
      have houter : ∀ a : V, (∑ b : V, if G.Adj a b then w a * w b else 0) =
          if ha : a ∈ c.supp then ∑ b : c.supp, if G.Adj a b.1 then u ⟨a, ha⟩ * u b else 0 else 0 := by
        intro a
        by_cases ha : a ∈ c.supp
        · rw [dif_pos ha]
          have hsub : ∑ b : V, (if G.Adj a b then w a * w b else 0) =
              ∑ b ∈ Finset.univ.filter (fun b => b ∈ c.supp), (if G.Adj a b then w a * w b else 0) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun b _ hb => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            simp only [w, dif_neg hb, mul_zero, ite_self]
          rw [hsub]; symm
          refine Finset.sum_nbij (fun b : c.supp => b.1) ?_ ?_ ?_ ?_
          · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
          · intro b₁ _ b₂ _ h; exact Subtype.ext h
          · intro b hb
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact ⟨⟨b, hb⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro b _; simp only [w, dif_pos ha, dif_pos b.2]
        · rw [dif_neg ha]
          exact Finset.sum_eq_zero (fun b _ => by simp only [w, dif_neg ha, zero_mul, ite_self])
      simp_rw [houter]
      have hsub : ∑ a : V, (if ha : a ∈ c.supp then ∑ b : c.supp, if G.Adj a b.1 then u ⟨a, ha⟩ * u b else 0 else 0) =
          ∑ a ∈ Finset.univ.filter (fun a => a ∈ c.supp),
            (if ha : a ∈ c.supp then ∑ b : c.supp, if G.Adj a b.1 then u ⟨a, ha⟩ * u b else 0 else 0) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun a _ ha => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact dif_neg ha
      rw [hsub]; symm
      refine Finset.sum_nbij (fun a : c.supp => a.1) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨⟨a, ha⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro a _; simp only [dif_pos a.2]
    have hu_pos_norm : 0 < u ⬝ᵥ u := by
      obtain ⟨v₀⟩ := ‹Nonempty c.supp›
      exact lt_of_lt_of_le (mul_pos (hu_pos v₀) (hu_pos v₀))
        (Finset.single_le_sum (fun x _ => mul_self_nonneg (u x)) (Finset.mem_univ v₀))
    have hray := graph_rayleigh_le G w
    rw [hw_quad, hw_norm, hu_eig, dotProduct_smul, smul_eq_mul] at hray
    exact le_of_mul_le_mul_right hray hu_pos_norm
  refine ⟨hle_all, ?_⟩
  -- Existence: lam_1(G) is an eigenvalue of G, so ker(lam_1 I - A_G) ≠ ⊥, so some component has ker ≠ ⊥
  have hmult_pos : 0 < graphEigMult G (graphSpectralRadius G) := by
    have hcard : 0 < Fintype.card V := Fintype.card_pos
    unfold graphEigMult
    refine Finset.card_pos.mpr ⟨⟨0, hcard⟩, ?_⟩
    simp [graphSpectralRadius, hcard]
  rw [graphEigMult_eq_finrank_ker, finrank_ker_eq_sum_components] at hmult_pos
  have hex : ∃ c : G.ConnectedComponent,
      0 < Module.finrank ℝ (LinearMap.ker (graphSpectralRadius G • (1 : Matrix c.supp c.supp ℝ) -
        (G.induce c.supp).adjMatrix ℝ).mulVecLin) := by
    by_contra hall; push_neg at hall
    have h0 : ∑ c : G.ConnectedComponent,
        Module.finrank ℝ (LinearMap.ker (graphSpectralRadius G • (1 : Matrix c.supp c.supp ℝ) -
          (G.induce c.supp).adjMatrix ℝ).mulVecLin) = 0 :=
      Finset.sum_eq_zero (fun c _ => Nat.eq_zero_of_le_zero (hall c))
    omega
  rcases hex with ⟨c, hc⟩
  refine ⟨c, le_antisymm (hle_all c) ?_⟩
  -- >=: ker is nontrivial, so pick nonzero vector y with A_{G_c} y = lam_1(G) y
  have hne_ker : ∃ y : c.supp → ℝ, y ≠ 0 ∧ (G.induce c.supp).adjMatrix ℝ *ᵥ y = graphSpectralRadius G • y := by
    have hnt : Nontrivial (LinearMap.ker (graphSpectralRadius G • (1 : Matrix c.supp c.supp ℝ) -
        (G.induce c.supp).adjMatrix ℝ).mulVecLin) := Module.nontrivial_of_finrank_pos hc
    obtain ⟨⟨y, hy⟩, hne0⟩ := exists_ne (0 : LinearMap.ker (graphSpectralRadius G • (1 : Matrix c.supp c.supp ℝ) -
        (G.induce c.supp).adjMatrix ℝ).mulVecLin)
    have hy_ne : y ≠ 0 := fun h => hne0 (Subtype.ext h)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at hy
    exact ⟨y, hy_ne, hy.symm⟩
  rcases hne_ker with ⟨y, hy_ne, hy_eig⟩
  have hy_pos : 0 < y ⬝ᵥ y := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy_ne
    exact lt_of_lt_of_le (mul_self_pos.mpr hv₀)
      (Finset.single_le_sum (fun x _ => mul_self_nonneg (y x)) (Finset.mem_univ v₀))
  have hray := graph_rayleigh_le (G.induce c.supp) y
  rw [hy_eig, dotProduct_smul, smul_eq_mul] at hray
  exact le_of_mul_le_mul_right hray hy_pos

end Audit.A3522
