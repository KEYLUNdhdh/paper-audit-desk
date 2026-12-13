import Mathlib

set_option autoImplicit false

namespace Audit.A2916

/-!
Formalization of:
Shenglong Hu, Liqun Qi, Jia-Yu Shao,
Cored Hypergraphs, Power Hypergraphs and Their Laplacian H-Eigenvalues (arXiv:1304.6839).
-/

-- ============================================================================
-- Part 1: Core Definitions (Preliminaries and Sunflower)
-- ============================================================================

abbrev Tensor (k n : ℕ) := (Fin k → Fin n) → ℝ

def tensorApply {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ f : Fin (k - 1) → Fin n,
    T (fun j : Fin k => if h : j.1 = 0 then i else f ⟨j.1 - 1, by omega⟩) *
    ∏ r : Fin (k - 1), x (f r)

def idTensor (k n : ℕ) : Tensor k n :=
  fun idx => if ∀ a b : Fin k, idx a = idx b then 1 else 0

def IsHEigenpair {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ i : Fin n, tensorApply hk (fun idx => lam * idTensor k n idx - T idx) x i = 0

def IsHEigenvalue {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, IsHEigenpair hk T lam x

noncomputable def largestHEigenvalue {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) : ℝ :=
  sSup {lam : ℝ | IsHEigenvalue hk T lam}

structure KUniformHypergraph (k n : ℕ) where
  edges : Finset (Finset (Fin n))
  hk : 3 ≤ k
  hn : k ≤ n
  uniform : ∀ e ∈ edges, e.card = k
  nonempty_edges : edges.Nonempty

def KUniformHypergraph.incidentEdges {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  G.edges.filter (fun e => i ∈ e)

def KUniformHypergraph.degree {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n) : ℕ :=
  (G.incidentEdges i).card

def KUniformHypergraph.maxDegree {k n : ℕ} (G : KUniformHypergraph k n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => G.degree i)

def KUniformHypergraph.IsCoredVertex {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n) : Prop :=
  G.degree i = 1

def KUniformHypergraph.IsIntersectionalVertex {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n) :
    Prop :=
  1 < G.degree i

def KUniformHypergraph.IsCoredHypergraph {k n : ℕ} (G : KUniformHypergraph k n) : Prop :=
  ∀ e ∈ G.edges, ∃ i ∈ e, G.IsCoredVertex i

def KUniformHypergraph.IsPowerHypergraph {k n : ℕ} (G : KUniformHypergraph k n) : Prop :=
  ∃ (V0 : Finset (Fin n)) (E0 : Finset (Finset (Fin n))) (add : Finset (Fin n) → Finset (Fin n)),
    (∀ e0 ∈ E0, e0 ⊆ V0 ∧ e0.card = 2) ∧
    (∀ e0 ∈ E0, Disjoint (add e0) V0 ∧ (add e0).card = k - 2) ∧
    (∀ e1 ∈ E0, ∀ e2 ∈ E0, e1 ≠ e2 → Disjoint (add e1) (add e2)) ∧
    (∀ v : Fin n, v ∈ V0 ∨ ∃ e0 ∈ E0, v ∈ add e0) ∧
    G.edges = E0.image (fun e0 => e0 ∪ add e0)

def KUniformHypergraph.IsHyperstar {k n : ℕ} (G : KUniformHypergraph k n) (d : ℕ)
    (heart : Fin n) : Prop :=
  0 < d ∧
  ∃ leaves : Fin d → Finset (Fin n),
    (∀ i : Fin d, heart ∉ leaves i ∧ (leaves i).card = k - 1) ∧
    (∀ i j : Fin d, i ≠ j → Disjoint (leaves i) (leaves j)) ∧
    (∀ v : Fin n, v = heart ∨ ∃ i : Fin d, v ∈ leaves i) ∧
    G.edges = Finset.univ.image (fun i : Fin d => insert heart (leaves i))

def KUniformHypergraph.IsHypercycle {k n : ℕ} (G : KUniformHypergraph k n) (d : ℕ) : Prop :=
  ∃ (hd : 0 < d) (f : Fin d × Fin (k - 1) ≃ Fin n),
    G.edges = Finset.univ.image (fun r : Fin d =>
      insert (f (⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩, ⟨0, by have := G.hk; omega⟩))
        (Finset.univ.image (fun j : Fin (k - 1) => f (r, j))))

private theorem hp_idx_lt {k d r j : ℕ} (hk : 3 ≤ k) (hr : r < d) (hj : j < k) :
    r * (k - 1) + j < d * (k - 1) + 1 := by
  have h1 : (r + 1) * (k - 1) ≤ d * (k - 1) := Nat.mul_le_mul_right _ hr
  have h2 : r * (k - 1) + (k - 1) = (r + 1) * (k - 1) := by ring
  omega

private theorem hp_mul_lt {k d s : ℕ} (hs : s < d) :
    s * (k - 1) < d * (k - 1) + 1 := by
  have h1 : s * (k - 1) ≤ d * (k - 1) := Nat.mul_le_mul_right _ (le_of_lt hs)
  omega

def KUniformHypergraph.IsHyperpath {k n : ℕ} (G : KUniformHypergraph k n) (d : ℕ) : Prop :=
  ∃ (hd : 0 < d) (f : Fin (d * (k - 1) + 1) ≃ Fin n),
    G.edges = Finset.univ.image (fun r : Fin d =>
      Finset.univ.image (fun j : Fin k =>
        f ⟨r.1 * (k - 1) + j.1, hp_idx_lt G.hk r.2 j.2⟩))

def KUniformHypergraph.IsOddBipartite {k n : ℕ} (G : KUniformHypergraph k n) : Prop :=
  Even k ∧
  (G.edges = ∅ ∨
    ∃ V1 V2 : Finset (Fin n),
      Disjoint V1 V2 ∧ V1 ∪ V2 = Finset.univ ∧ V1.Nonempty ∧ V2.Nonempty ∧
      ∀ e ∈ G.edges, Odd (e ∩ V1).card)

def KUniformHypergraph.IsSunflower {k n : ℕ} (G : KUniformHypergraph k n) : Prop :=
  ∃ f : Option (Fin (k - 1) × Fin k) ≃ Fin n,
    G.edges = insert
      (insert (f none)
        (Finset.univ.image (fun j : Fin (k - 1) => f (some (j, ⟨0, by have := G.hk; omega⟩)))))
      (Finset.univ.image (fun j : Fin (k - 1) =>
        Finset.univ.image (fun s : Fin k => f (some (j, s)))))

noncomputable def adjTensor {k n : ℕ} (G : KUniformHypergraph k n) : Tensor k n :=
  fun idx =>
    if Finset.image idx Finset.univ ∈ G.edges then
      (1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)
    else 0

def degTensor {k n : ℕ} (G : KUniformHypergraph k n) : Tensor k n :=
  fun idx =>
    if ∀ a b : Fin k, idx a = idx b then
      (G.degree (idx ⟨0, by have := G.hk; omega⟩) : ℝ)
    else 0

noncomputable def laplacianTensor {k n : ℕ} (G : KUniformHypergraph k n) : Tensor k n :=
  fun idx => degTensor G idx - adjTensor G idx

noncomputable def signlessLaplacianTensor {k n : ℕ} (G : KUniformHypergraph k n) : Tensor k n :=
  fun idx => degTensor G idx + adjTensor G idx

-- ============================================================================
-- Part 2: All 24 Formalized Claims
-- ============================================================================

/-- Lemma 3.1 (lem-ch-1) -/
def claim_1 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), G.IsCoredHypergraph →
    ∀ (lam : ℝ) (x : Fin n → ℝ),
      IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x → lam ≠ 1 →
      ∀ e ∈ G.edges, ∀ i ∈ e, ∀ j ∈ e,
        G.IsCoredVertex i → G.IsCoredVertex j →
        |x i| = |x j| ∧ (Odd k → x i = x j)

/-- Lemma 3.2 (lem-ch-2) -/
def claim_2 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n),
    0 < G.maxDegree →
    (G.maxDegree : ℝ) ≤ largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)

/-- Lemma 3.3 (lem-ch-3) -/
def claim_3 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), G.IsCoredHypergraph →
    ∀ (lam : ℝ) (x : Fin n → ℝ),
      IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x → 1 ≤ lam →
      (Even k → ∀ e ∈ G.edges, ∏ s ∈ e, x s ≤ 0) ∧
      (Odd k → ∀ e ∈ G.edges, ∀ i ∈ e, G.IsCoredVertex i → ∏ s ∈ e.erase i, x s ≤ 0)

/-- Proposition 3.1 (prop-ch-0) -/
def claim_4 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), G.IsCoredHypergraph →
    ∀ (x : Fin n → ℝ),
      IsHEigenpair (by have := G.hk; omega) (laplacianTensor G)
        (largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)) x →
      (Even k → ∀ e ∈ G.edges, ∏ s ∈ e, x s ≤ 0) ∧
      (Odd k → ∀ e ∈ G.edges, ∀ i ∈ e, G.IsCoredVertex i → ∏ s ∈ e.erase i, x s ≤ 0)

/-- Proposition 3.2 (prop-ch-1) -/
def claim_5 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Even k → G.IsCoredHypergraph →
    G.IsOddBipartite ∧
    largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) =
      largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G)

/-- Proposition 3.3 (prop-ch-2) -/
def claim_6 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Even k → G.IsCoredHypergraph →
    ∀ (c : Finset (Fin n) → Fin n), (∀ e ∈ G.edges, c e ∈ e ∧ G.IsCoredVertex (c e)) →
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
        IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G)
          (largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G)) x →
        IsHEigenpair (by have := G.hk; omega) (laplacianTensor G)
          (largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G))
          (fun j => if j ∈ G.edges.image c then -x j else x j)) ∧
      (∀ x : Fin n → ℝ,
        IsHEigenpair (by have := G.hk; omega) (laplacianTensor G)
          (largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)) x →
        IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G)
          (largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G))
          (fun i => |x i|))

/-- Proposition 3.4 (prop-ch-4) -/
def claim_7 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Even k → G.IsSunflower →
    G.IsOddBipartite ∧
    let lam := largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)
    (2 < lam ∧ lam < 4 ∧
      (lam - 2) - (1 / (lam - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) -
        (1 / (lam - 1)) ^ (k - 1) = 0) ∧
    (∀ mu : ℝ, 2 < mu → mu < 4 →
      (mu - 2) - (1 / (mu - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) -
        (1 / (mu - 1)) ^ (k - 1) = 0 → mu = lam)

/-- Proposition 3.5 (prop-ch-5) -/
def claim_8 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Odd k → G.IsSunflower →
    largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) = 2

/-- Lemma 4.1 (lem-ph-1) -/
def claim_9 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Odd k → G.IsPowerHypergraph →
    ∀ (lam : ℝ) (x : Fin n → ℝ),
      IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x → lam ≠ 1 →
      ∀ e ∈ G.edges,
        (∀ i ∈ e, (∀ v ∈ e, G.IsIntersectionalVertex v ↔ v = i) →
          ∀ s ∈ e, G.IsCoredVertex s → x s ≠ 0 → (1 - lam) * x s = x i) ∧
        (∀ i ∈ e, ∀ j ∈ e, i ≠ j →
          (∀ v ∈ e, G.IsIntersectionalVertex v ↔ v = i ∨ v = j) →
          ∀ s ∈ e, G.IsCoredVertex s → x s ≠ 0 → x i * x j = (1 - lam) * (x s) ^ 2)

/-- Corollary 4.1 (cor-ph-1) -/
def claim_10 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Odd k → G.IsPowerHypergraph →
    ∀ (lam : ℝ) (x : Fin n → ℝ),
      IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x → 1 < lam →
      ∀ e ∈ G.edges,
        (∀ i ∈ e, (∀ v ∈ e, G.IsIntersectionalVertex v ↔ v = i) →
          ∀ s ∈ e, G.IsCoredVertex s → x s ≠ 0 → x i * x s < 0) ∧
        (∀ i ∈ e, ∀ j ∈ e, i ≠ j →
          (∀ v ∈ e, G.IsIntersectionalVertex v ↔ v = i ∨ v = j) →
          ∀ s ∈ e, G.IsCoredVertex s → x s ≠ 0 → x i * x j < 0)

/-- Proposition 4.1 (prop-ph-2) -/
def claim_11 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (r : ℕ), Odd k → 2 ≤ r → G.IsHypercycle r →
    largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) = 2

/-- Proposition 4.2 (prop-ph-3) -/
def claim_12 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (r : ℕ), Odd k → 3 ≤ r → G.IsHyperpath r →
    largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) = 2

/-- Proposition 4.3 (prop-ph-1), as printed (allows size d = 1 hyperstar per Definition 2.5) -/
def claim_13 : Prop :=
  (∀ {k1 k2 n1 n2 : ℕ} (G1 : KUniformHypergraph k1 n1) (G2 : KUniformHypergraph k2 n2)
      (d : ℕ) (h1 : Fin n1) (h2 : Fin n2),
      Even k1 → Even k2 → k1 < k2 → G1.IsHyperstar d h1 → G2.IsHyperstar d h2 →
      largestHEigenvalue (by have := G1.hk; omega) (laplacianTensor G1) =
        largestHEigenvalue (by have := G1.hk; omega) (signlessLaplacianTensor G1) ∧
      largestHEigenvalue (by have := G2.hk; omega) (laplacianTensor G2) =
        largestHEigenvalue (by have := G2.hk; omega) (signlessLaplacianTensor G2) ∧
      largestHEigenvalue (by have := G2.hk; omega) (laplacianTensor G2) <
        largestHEigenvalue (by have := G1.hk; omega) (laplacianTensor G1)) ∧
  (∀ {k1 k2 n1 n2 : ℕ} (G1 : KUniformHypergraph k1 n1) (G2 : KUniformHypergraph k2 n2) (d : ℕ),
      Even k1 → Even k2 → k1 < k2 → G1.IsHypercycle d → G2.IsHypercycle d →
      largestHEigenvalue (by have := G1.hk; omega) (laplacianTensor G1) =
        largestHEigenvalue (by have := G1.hk; omega) (signlessLaplacianTensor G1) ∧
      largestHEigenvalue (by have := G2.hk; omega) (laplacianTensor G2) =
        largestHEigenvalue (by have := G2.hk; omega) (signlessLaplacianTensor G2) ∧
      largestHEigenvalue (by have := G2.hk; omega) (laplacianTensor G2) <
        largestHEigenvalue (by have := G1.hk; omega) (laplacianTensor G1))

/-- Lemma 5.1 (lem-0) -/
def claim_14 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (d : ℕ) (heart : Fin n),
    2 ≤ d → G.IsHyperstar d heart →
    ∀ (lam : ℝ) (x : Fin n → ℝ),
      IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x → lam ≠ 1 →
      (∀ i j : Fin n, i ≠ heart → j ≠ heart →
        (∃ e ∈ G.edges, i ∈ e ∧ j ∈ e) →
        (Odd k → x i = x j) ∧ (Even k → |x i| = |x j|)) ∧
      (∀ i j : Fin n, i ≠ heart → j ≠ heart → x i ≠ 0 → x j ≠ 0 →
        (Odd k → x i = x j) ∧ (Even k → |x i| = |x j|))

/-- Proposition 5.1 (thm-1) -/
def claim_15 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (d : ℕ) (heart : Fin n),
    Odd k → 2 ≤ d → G.IsHyperstar d heart →
    (∀ lam : ℝ, lam ≠ 1 →
      (IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam ↔
        ∃ r : ℕ, r ≤ d ∧ (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0)) ∧
    (∀ (r : ℕ) (lam : ℝ), r ≤ d → lam ≠ 1 →
      (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0 →
      ∀ x : Fin n → ℝ,
        IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x ↔
        ∃ (c : ℝ) (S : Finset (Finset (Fin n))),
          c ≠ 0 ∧ S ⊆ G.edges ∧ S.card = r ∧
          x heart = c * (1 - lam) ∧
          ∀ j : Fin n, j ≠ heart → x j = if ∃ e ∈ S, j ∈ e then c else 0)

/-- Proposition 5.2 (thm-2) -/
def claim_16 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (d : ℕ) (heart : Fin n),
    Even k → 2 ≤ d → G.IsHyperstar d heart →
    (∀ lam : ℝ, lam ≠ 1 →
      (IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam ↔
        ∃ r : ℕ, r ≤ d ∧ (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0)) ∧
    (∀ (r : ℕ) (lam : ℝ), r ≤ d → lam ≠ 1 →
      (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0 →
      ∀ x : Fin n → ℝ,
        IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x ↔
        ∃ (c : ℝ) (S : Finset (Finset (Fin n))) (y : Fin n → ℝ),
          c ≠ 0 ∧ S ⊆ G.edges ∧ S.card = r ∧
          y heart = 1 - lam ∧
          (∀ e ∈ S,
            (∀ j ∈ e.erase heart, y j = 1 ∨ y j = -1) ∧
            Even ((e.erase heart).filter (fun j => y j = -1)).card) ∧
          (∀ j : Fin n, j ≠ heart → (∀ e ∈ S, j ∉ e) → y j = 0) ∧
          ∀ v : Fin n, x v = c * y v)

/-- Proposition 5.3 (thm-3) -/
def claim_17 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (d : ℕ) (heart : Fin n),
    2 ≤ d → G.IsHyperstar d heart →
    ∀ x : Fin n → ℝ, x ≠ 0 →
      (IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) 1 x ↔
        x heart = 0 ∧ ∑ e ∈ G.edges, ∏ s ∈ e.erase heart, x s = 0)

/-- Lemma 5.2 (lem-000) -/
def claim_18 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (lam : ℝ),
    IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam → 0 ≤ lam

/-- Proposition 5.4 (prop-sph-1) -/
def claim_19 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Odd k → G.IsHyperpath 3 →
    ∀ lam : ℝ, lam ≠ 1 →
      (IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam ↔
        (lam = 2 ∨ lam = 0) ∨
        (0 < lam ∧ lam < 1 ∧ (lam - 2) * (1 - lam) ^ (k - 1) + 1 = 0 ∧
          ∀ mu : ℝ, (mu - 2) * (1 - mu) ^ (k - 1) + 1 = 0 → mu = lam) ∨
        (0 < lam ∧ lam < 1 ∧ (lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 1 = 0 ∧
          ∀ mu : ℝ, (mu - 2) ^ 2 * (1 - mu) ^ (k - 2) - 1 = 0 → mu = lam) ∨
        (0 < lam ∧ lam < 2 ∧ (lam - 2) ^ 2 * (1 - lam) ^ (k - 1) + 2 * lam - 3 = 0))

/-- Lemma 5.3 (lem-00) -/
def claim_20 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n),
    IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) (G.degree i : ℝ)

/-- Proposition 5.5 (prop-sph-3) -/
def claim_21 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), G.IsCoredHypergraph →
    IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) 1

/-- Corollary 5.1 (prop-sph-5) -/
def claim_22 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (s : ℕ), 3 ≤ s → G.IsHyperpath s →
    IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) 1

/-- Proposition 5.6 (prop-sph-2) -/
def claim_23 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n), Odd k → G.IsHypercycle 3 →
    ∀ lam : ℝ, lam ≠ 1 →
      (IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam ↔
        lam = 2 ∨
        (0 < lam ∧ lam < 1 ∧ (lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 1 = 0 ∧
          ∀ mu : ℝ, (mu - 2) ^ 2 * (1 - mu) ^ (k - 2) - 1 = 0 → mu = lam) ∨
        (0 < lam ∧ lam < 1 ∧
          (lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 2 * (4 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) = 0 ∧
          ∀ mu : ℝ, (mu - 2) ^ 2 * (1 - mu) ^ (k - 2) -
            2 * (4 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) = 0 → mu = lam) ∨
        (0 ≤ lam ∧ lam < 1 ∧
          (((lam - 2) + (Real.sqrt (1 - lam)) ^ (k - 2)) * (2 - lam) + 2 = 0 ∨
           ((lam - 2) + (-(Real.sqrt (1 - lam))) ^ (k - 2)) * (2 - lam) + 2 = 0)))

/-- Corollary 5.2 (prop-sph-4) -/
def claim_24 : Prop :=
  ∀ {k n : ℕ} (G : KUniformHypergraph k n) (s : ℕ), 2 ≤ s → G.IsHypercycle s →
    IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) 1

-- ============================================================================
-- Part 3: Core Tensor, Laplacian, Compactness, and Spectral Lemmas
-- ============================================================================

private def consIdx {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k - 1) → Fin n) : Fin k → Fin n :=
  fun j => if h : j.1 = 0 then i else f ⟨j.1 - 1, by omega⟩

private theorem tensorApply_eq_consIdx {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply hk T x i =
      ∑ f : Fin (k - 1) → Fin n, T (consIdx hk i f) * ∏ r : Fin (k - 1), x (f r) := rfl

private theorem tensorApply_sub {k n : ℕ} (hk : 1 ≤ k) (T1 T2 : Tensor k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply hk (fun idx => T1 idx - T2 idx) x i =
      tensorApply hk T1 x i - tensorApply hk T2 x i := by
  simp only [tensorApply, sub_mul, Finset.sum_sub_distrib]

private theorem tensorApply_add {k n : ℕ} (hk : 1 ≤ k) (T1 T2 : Tensor k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply hk (fun idx => T1 idx + T2 idx) x i =
      tensorApply hk T1 x i + tensorApply hk T2 x i := by
  simp only [tensorApply, add_mul, Finset.sum_add_distrib]

private theorem tensorApply_smul_tensor {k n : ℕ} (hk : 1 ≤ k) (c : ℝ) (T : Tensor k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply hk (fun idx => c * T idx) x i = c * tensorApply hk T x i := by
  simp only [tensorApply, mul_assoc, Finset.mul_sum]

private theorem tensorApply_smul_vec {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n)
    (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    tensorApply hk T (fun j => c * x j) i = c ^ (k - 1) * tensorApply hk T x i := by
  simp only [tensorApply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro f _
  ring

private theorem consIdx_all_eq_iff {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k - 1) → Fin n) :
    (∀ a b : Fin k, consIdx hk i f a = consIdx hk i f b) ↔ f = fun _ => i := by
  constructor
  · intro h
    funext r
    have h1 := h ⟨r.1 + 1, by omega⟩ ⟨0, by omega⟩
    simp only [consIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel] at h1
    exact h1
  · intro h a b
    subst h
    have ha : consIdx hk i (fun _ => i) a = i := by
      simp only [consIdx]
      split_ifs <;> rfl
    have hb : consIdx hk i (fun _ => i) b = i := by
      simp only [consIdx]
      split_ifs <;> rfl
    rw [ha, hb]

private theorem tensorApply_idTensor {k n : ℕ} (hk : 1 ≤ k) (x : Fin n → ℝ) (i : Fin n) :
    tensorApply hk (idTensor k n) x i = (x i) ^ (k - 1) := by
  rw [tensorApply_eq_consIdx]
  simp only [idTensor, consIdx_all_eq_iff, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem tensorApply_degTensor {k n : ℕ} (G : KUniformHypergraph k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply (by have := G.hk; omega) (degTensor G) x i =
      (G.degree i : ℝ) * (x i) ^ (k - 1) := by
  have hk : 1 ≤ k := by have := G.hk; omega
  rw [tensorApply_eq_consIdx]
  have hcons0 : ∀ f : Fin (k - 1) → Fin n,
      consIdx hk i f ⟨0, by have := G.hk; omega⟩ = i := by
    intro f; simp [consIdx]
  simp only [degTensor, hcons0, consIdx_all_eq_iff, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem image_consIdx {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k - 1) → Fin n) :
    Finset.image (consIdx hk i f) Finset.univ = insert i (Finset.image f Finset.univ) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j.1 = 0
    · left; simp [consIdx, hj]
    · right; exact ⟨⟨j.1 - 1, by omega⟩, by simp [consIdx, hj]⟩
  · rintro (rfl | ⟨r, rfl⟩)
    · exact ⟨⟨0, by omega⟩, by simp [consIdx]⟩
    · exact ⟨⟨r.1 + 1, by omega⟩, by simp [consIdx]⟩

private theorem consIdx_image_eq_edge_iff {k n : ℕ} (G : KUniformHypergraph k n)
    (i : Fin n) (e : Finset (Fin n)) (he : e ∈ G.incidentEdges i) (f : Fin (k - 1) → Fin n) :
    Finset.image (consIdx (by have := G.hk; omega) i f) Finset.univ = e ↔
      Function.Injective f ∧ Finset.image f Finset.univ = e.erase i := by
  have hk : 1 ≤ k := by have := G.hk; omega
  have heE : e ∈ G.edges := (Finset.mem_filter.mp he).1
  have hie : i ∈ e := (Finset.mem_filter.mp he).2
  have hcard : e.card = k := G.uniform e heE
  rw [image_consIdx]
  constructor
  · intro h
    have hcard_ins : (insert i (Finset.image f Finset.univ)).card = k := by rw [h, hcard]
    have hcard_le : (Finset.image f Finset.univ).card ≤ k - 1 := by
      calc (Finset.image f Finset.univ).card ≤ (Finset.univ : Finset (Fin (k - 1))).card :=
            Finset.card_image_le
        _ = k - 1 := by simp
    have hi_not : i ∉ Finset.image f Finset.univ := by
      intro hmem
      rw [Finset.insert_eq_of_mem hmem] at hcard_ins
      omega
    have hcard_img : (Finset.image f Finset.univ).card = k - 1 := by
      rw [Finset.card_insert_of_notMem hi_not] at hcard_ins
      omega
    have hinj : Function.Injective f := by
      have := Finset.card_image_iff (s := (Finset.univ : Finset (Fin (k - 1)))) (f := f)
      have hcard' : (Finset.image f Finset.univ).card = (Finset.univ : Finset (Fin (k - 1))).card := by
        simp [hcard_img]
      intro a b hab
      exact this.mp hcard' (Finset.mem_univ a) (Finset.mem_univ b) hab
    refine ⟨hinj, ?_⟩
    rw [← h, Finset.erase_insert hi_not]
  · rintro ⟨_, himg⟩
    rw [himg, Finset.insert_erase hie]

private theorem card_bij_to_finset {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m) :
    (Finset.univ.filter (fun f : Fin m → Fin n =>
      Function.Injective f ∧ Finset.image f Finset.univ = s)).card = Nat.factorial m := by
  let S := Finset.univ.filter (fun f : Fin m → Fin n =>
    Function.Injective f ∧ Finset.image f Finset.univ = s)
  have hcard_sub : Fintype.card {x : Fin n // x ∈ s} = m := by
    rw [Fintype.card_coe, hs]
  let e0 : Fin m ≃ {x : Fin n // x ∈ s} :=
    (Fintype.equivFinOfCardEq hcard_sub).symm
  have hbij : S.card = Fintype.card (Fin m ≃ {x : Fin n // x ∈ s}) := by
    refine Finset.card_bij (fun f hf =>
      Equiv.ofBijective
        (fun r => ⟨f r, by
          have h := (Finset.mem_filter.mp hf).2
          rw [← h.2]
          exact Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
        ⟨fun a b hab => by
            have hinj := (Finset.mem_filter.mp hf).2.1
            exact hinj (congrArg Subtype.val hab),
         fun ⟨v, hv⟩ => by
            have himg := (Finset.mem_filter.mp hf).2.2
            rw [← himg] at hv
            rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
            exact ⟨r, rfl⟩⟩) ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro f1 _ f2 _ h
      funext r
      have := congrArg (fun (e : Fin m ≃ {x : Fin n // x ∈ s}) => (e r).1) h
      exact this
    · intro eqv _
      refine ⟨fun r => (eqv r).1, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun a b hab => eqv.injective (Subtype.ext hab), ?_⟩
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩; exact (eqv r).2
        · intro hv; exact ⟨eqv.symm ⟨v, hv⟩, by simp⟩
      · ext r; rfl
  rw [hbij]
  have heq : Fintype.card (Fin m ≃ {x : Fin n // x ∈ s}) = Fintype.card (Equiv.Perm (Fin m)) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) e0.symm)
  rw [heq, Fintype.card_perm, Fintype.card_fin]

private theorem tensorApply_adjTensor {k n : ℕ} (G : KUniformHypergraph k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply (by have := G.hk; omega) (adjTensor G) x i =
      ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s := by
  have hk : 1 ≤ k := by have := G.hk; omega
  rw [tensorApply_eq_consIdx]
  let P : (Fin (k - 1) → Fin n) → Prop :=
    fun f => Finset.image (consIdx hk i f) Finset.univ ∈ G.edges
  have hstep1 :
      ∑ f : Fin (k - 1) → Fin n, adjTensor G (consIdx hk i f) * ∏ r : Fin (k - 1), x (f r) =
      ∑ f ∈ Finset.univ.filter P,
        ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro f _
    simp only [adjTensor, P]
    split_ifs <;> ring
  rw [hstep1]
  have hmaps : ∀ f ∈ Finset.univ.filter P,
      Finset.image (consIdx hk i f) Finset.univ ∈ G.incidentEdges i := by
    intro f hf
    simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter]
    refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
    rw [image_consIdx]
    exact Finset.mem_insert_self i _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl ?_
  intro e he
  have hfib :
      (Finset.univ.filter P).filter (fun f => Finset.image (consIdx hk i f) Finset.univ = e) =
      Finset.univ.filter (fun f : Fin (k - 1) → Fin n =>
        Function.Injective f ∧ Finset.image f Finset.univ = e.erase i) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    rw [← consIdx_image_eq_edge_iff G i e he f]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact (Finset.mem_filter.mp he).1
  rw [hfib]
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin (k - 1) → Fin n =>
      Function.Injective f ∧ Finset.image f Finset.univ = e.erase i),
      ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ r : Fin (k - 1), x (f r) =
      ((1 : ℝ) / ((Nat.factorial (k - 1) : ℕ) : ℝ)) * ∏ s ∈ e.erase i, x s := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, himg⟩
    congr 1
    rw [← himg, Finset.prod_image (fun a _ b _ hab => hinj hab)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const]
  have hcard_erase : (e.erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
      G.uniform e (Finset.mem_filter.mp he).1]
  rw [card_bij_to_finset (e.erase i) hcard_erase, nsmul_eq_mul]
  have hfac : ((Nat.factorial (k - 1) : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

private theorem tensorApply_laplacian {k n : ℕ} (G : KUniformHypergraph k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply (by have := G.hk; omega) (laplacianTensor G) x i =
      (G.degree i : ℝ) * (x i) ^ (k - 1) - ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s := by
  change tensorApply _ (fun idx => degTensor G idx - adjTensor G idx) x i = _
  rw [tensorApply_sub, tensorApply_degTensor, tensorApply_adjTensor]

private theorem tensorApply_signless {k n : ℕ} (G : KUniformHypergraph k n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorApply (by have := G.hk; omega) (signlessLaplacianTensor G) x i =
      (G.degree i : ℝ) * (x i) ^ (k - 1) + ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s := by
  change tensorApply _ (fun idx => degTensor G idx + adjTensor G idx) x i = _
  rw [tensorApply_add, tensorApply_degTensor, tensorApply_adjTensor]

private theorem isHEigenpair_iff_eq {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n)
    (lam : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk T lam x ↔
      x ≠ 0 ∧ ∀ i : Fin n, lam * (x i) ^ (k - 1) = tensorApply hk T x i := by
  simp only [IsHEigenpair, tensorApply_sub, tensorApply_smul_tensor, tensorApply_idTensor,
    sub_eq_zero]

private theorem isHEigenpair_laplacian_iff {k n : ℕ} (G : KUniformHypergraph k n)
    (lam : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x ↔
      x ≠ 0 ∧ ∀ i : Fin n,
        (lam - (G.degree i : ℝ)) * (x i) ^ (k - 1) =
          - ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s := by
  rw [isHEigenpair_iff_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ?_⟩
    have hi := h i
    rw [tensorApply_laplacian] at hi
    linarith
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ?_⟩
    rw [tensorApply_laplacian]
    have hi := h i
    linarith

private theorem isHEigenpair_signless_iff {k n : ℕ} (G : KUniformHypergraph k n)
    (lam : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G) lam x ↔
      x ≠ 0 ∧ ∀ i : Fin n,
        (lam - (G.degree i : ℝ)) * (x i) ^ (k - 1) =
          ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s := by
  rw [isHEigenpair_iff_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ?_⟩
    have hi := h i
    rw [tensorApply_signless] at hi
    linarith
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i => ?_⟩
    rw [tensorApply_signless]
    have hi := h i
    linarith

private theorem isHEigenpair_smul {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n)
    (lam c : ℝ) (hc : c ≠ 0) (x : Fin n → ℝ) (hx : IsHEigenpair hk T lam x) :
    IsHEigenpair hk T lam (fun i => c * x i) := by
  rw [isHEigenpair_iff_eq] at hx ⊢
  refine ⟨?_, ?_⟩
  · intro h0
    apply hx.1
    funext i
    have hi := congrFun h0 i
    simp only [Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc
  · intro i
    rw [tensorApply_smul_vec, mul_pow, ← hx.2 i]
    ring

private theorem degree_le_maxDegree {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n) :
    G.degree i ≤ G.maxDegree :=
  Finset.le_sup (f := fun j => G.degree j) (Finset.mem_univ i)

private theorem exists_vertex_maxDegree {k n : ℕ} (G : KUniformHypergraph k n) :
    ∃ i : Fin n, G.degree i = G.maxDegree := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have hn : 0 < n := by have := G.hk; have := G.hn; omega
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j => G.degree j)
  exact ⟨i, hi.symm⟩

private theorem one_le_maxDegree {k n : ℕ} (G : KUniformHypergraph k n) :
    1 ≤ G.maxDegree := by
  obtain ⟨e, he⟩ := G.nonempty_edges
  have hene : e.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := G.uniform e he
    rw [hemp, Finset.card_empty] at this
    have := G.hk
    omega
  obtain ⟨i, hi⟩ := hene
  have hdi : 1 ≤ G.degree i := by
    unfold KUniformHypergraph.degree KUniformHypergraph.incidentEdges
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hi⟩⟩
  exact le_trans hdi (degree_le_maxDegree G i)

private theorem incidentEdges_of_cored {k n : ℕ} (G : KUniformHypergraph k n)
    {e : Finset (Fin n)} (he : e ∈ G.edges) {i : Fin n} (hie : i ∈ e)
    (hcored : G.IsCoredVertex i) :
    G.incidentEdges i = {e} := by
  have hmem : e ∈ G.incidentEdges i := Finset.mem_filter.mpr ⟨he, hie⟩
  have hcard : (G.incidentEdges i).card = 1 := hcored
  obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hcard
  rw [he'] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

private theorem cored_eq_laplacian {k n : ℕ} (G : KUniformHypergraph k n)
    {lam : ℝ} {x : Fin n → ℝ}
    (hpair : IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x)
    {e : Finset (Fin n)} (he : e ∈ G.edges) {i : Fin n} (hie : i ∈ e)
    (hcored : G.IsCoredVertex i) :
    (lam - 1) * (x i) ^ (k - 1) = - ∏ s ∈ e.erase i, x s := by
  have hi := ((isHEigenpair_laplacian_iff G lam x).mp hpair).2 i
  rw [hcored, incidentEdges_of_cored G he hie hcored, Finset.sum_singleton] at hi
  simpa using hi

private theorem heigenvalue_degree_laplacian {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n) :
    IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) (G.degree i : ℝ) := by
  let x : Fin n → ℝ := fun j => if j = i then 1 else 0
  refine ⟨x, (isHEigenpair_laplacian_iff G (G.degree i : ℝ) x).mpr ⟨?_, ?_⟩⟩
  · intro h0
    have := congrFun h0 i
    simp [x] at this
  · intro j
    by_cases hji : j = i
    · subst hji
      simp only [sub_self, zero_mul]
      symm
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero ?_
      intro e he
      have hcard : (e.erase j).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
          G.uniform e (Finset.mem_filter.mp he).1]
      have hpos : 0 < (e.erase j).card := by have := G.hk; omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      refine Finset.prod_eq_zero hs ?_
      have hsne : s ≠ j := (Finset.mem_erase.mp hs).1
      simp [x, hsne]
    · have hxj : x j = 0 := by simp [x, hji]
      have hk1 : k - 1 ≠ 0 := by have := G.hk; omega
      rw [hxj, zero_pow hk1, mul_zero]
      symm
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero ?_
      intro e he
      have hcard : (e.erase j).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
          G.uniform e (Finset.mem_filter.mp he).1]
      have h2 : 2 ≤ (e.erase j).card := by have := G.hk; omega
      obtain ⟨s, hs, hsne⟩ : ∃ s ∈ e.erase j, s ≠ i := by
        by_contra h
        push_neg at h
        have hsub : e.erase j ⊆ {i} := fun s hs => Finset.mem_singleton.mpr (h s hs)
        have := Finset.card_le_card hsub
        simp at this
        omega
      refine Finset.prod_eq_zero hs ?_
      simp [x, hsne]

private theorem heigenvalue_degree_signless {k n : ℕ} (G : KUniformHypergraph k n) (i : Fin n) :
    IsHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) (G.degree i : ℝ) := by
  let x : Fin n → ℝ := fun j => if j = i then 1 else 0
  refine ⟨x, (isHEigenpair_signless_iff G (G.degree i : ℝ) x).mpr ⟨?_, ?_⟩⟩
  · intro h0
    have := congrFun h0 i
    simp [x] at this
  · intro j
    by_cases hji : j = i
    · subst hji
      simp only [sub_self, zero_mul]
      symm
      refine Finset.sum_eq_zero ?_
      intro e he
      have hcard : (e.erase j).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
          G.uniform e (Finset.mem_filter.mp he).1]
      have hpos : 0 < (e.erase j).card := by have := G.hk; omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      refine Finset.prod_eq_zero hs ?_
      simp [x, (Finset.mem_erase.mp hs).1]
    · have hxj : x j = 0 := by simp [x, hji]
      have hk1 : k - 1 ≠ 0 := by have := G.hk; omega
      rw [hxj, zero_pow hk1, mul_zero]
      symm
      refine Finset.sum_eq_zero ?_
      intro e he
      have hcard : (e.erase j).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
          G.uniform e (Finset.mem_filter.mp he).1]
      have h2 : 2 ≤ (e.erase j).card := by have := G.hk; omega
      obtain ⟨s, hs, hsne⟩ : ∃ s ∈ e.erase j, s ≠ i := by
        by_contra h
        push_neg at h
        have hsub : e.erase j ⊆ {i} := fun s hs => Finset.mem_singleton.mpr (h s hs)
        have := Finset.card_le_card hsub
        simp at this
        omega
      refine Finset.prod_eq_zero hs ?_
      simp [x, hsne]

private theorem gershgorin_bound {k n : ℕ} (G : KUniformHypergraph k n)
    (lam : ℝ) (x : Fin n → ℝ) (hx : x ≠ 0)
    (heq : ∀ i : Fin n, |(lam - (G.degree i : ℝ)) * (x i) ^ (k - 1)| =
      |∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s|) :
    0 ≤ lam ∧ lam ≤ 2 * (G.maxDegree : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have hn : 0 < n := by have := G.hk; have := G.hn; omega
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) hne
  have hpos : 0 < |x i0| := by
    by_contra hle
    push_neg at hle
    apply hx
    funext j
    have hj : |x j| ≤ 0 := le_trans (hi0 j (Finset.mem_univ j)) hle
    exact abs_nonpos_iff.mp hj
  have hpow_pos : 0 < |x i0| ^ (k - 1) := pow_pos hpos (k - 1)
  have h1 : |lam - (G.degree i0 : ℝ)| * |x i0| ^ (k - 1) ≤
      (G.degree i0 : ℝ) * |x i0| ^ (k - 1) := by
    calc |lam - (G.degree i0 : ℝ)| * |x i0| ^ (k - 1)
        = |(lam - (G.degree i0 : ℝ)) * (x i0) ^ (k - 1)| := by rw [abs_mul, abs_pow]
      _ = |∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, x s| := heq i0
      _ ≤ ∑ e ∈ G.incidentEdges i0, |∏ s ∈ e.erase i0, x s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, |x s| := by
            refine Finset.sum_congr rfl fun e _ => Finset.abs_prod _ _
      _ ≤ ∑ e ∈ G.incidentEdges i0, ∏ _s ∈ e.erase i0, |x i0| := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hple : ∀ t : Finset (Fin n), ∏ s ∈ t, |x s| ≤ ∏ _s ∈ t, |x i0| := by
              intro t
              induction t using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.prod_cons]
                exact mul_le_mul (hi0 a (Finset.mem_univ a)) ih
                  (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
            exact hple (e.erase i0)
      _ = ∑ e ∈ G.incidentEdges i0, |x i0| ^ (k - 1) := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
              G.uniform e (Finset.mem_filter.mp he).1]
      _ = (G.degree i0 : ℝ) * |x i0| ^ (k - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have habs : |lam - (G.degree i0 : ℝ)| ≤ (G.degree i0 : ℝ) :=
    le_of_mul_le_mul_right h1 hpow_pos
  have hbounds := abs_le.mp habs
  have hdm : (G.degree i0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (degree_le_maxDegree G i0)
  constructor <;> linarith

private theorem heigenvalue_bounds_laplacian {k n : ℕ} (G : KUniformHypergraph k n)
    {lam : ℝ} (h : IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam) :
    0 ≤ lam ∧ lam ≤ 2 * (G.maxDegree : ℝ) := by
  obtain ⟨x, hx⟩ := h
  rw [isHEigenpair_laplacian_iff] at hx
  refine gershgorin_bound G lam x hx.1 (fun i => ?_)
  rw [hx.2 i, abs_neg]

private theorem heigenvalue_bounds_signless {k n : ℕ} (G : KUniformHypergraph k n)
    {lam : ℝ} (h : IsHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) lam) :
    0 ≤ lam ∧ lam ≤ 2 * (G.maxDegree : ℝ) := by
  obtain ⟨x, hx⟩ := h
  rw [isHEigenpair_signless_iff] at hx
  refine gershgorin_bound G lam x hx.1 (fun i => ?_)
  rw [hx.2 i]

private theorem continuous_tensorApply {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => tensorApply hk T x i) := by
  unfold tensorApply
  fun_prop

private theorem isCompact_heigenvalues {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) (B : ℝ)
    (hb : ∀ lam, IsHEigenvalue hk T lam → 0 ≤ lam ∧ lam ≤ B) :
    IsCompact {lam : ℝ | IsHEigenvalue hk T lam} := by
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) B ∧ ‖p.2‖ = 1 ∧
      ∀ i : Fin n, p.1 * (p.2 i) ^ (k - 1) = tensorApply hk T p.2 i}
  have hclosed : IsClosed S := by
    have h1 : IsClosed {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) B} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × (Fin n → ℝ) | ‖p.2‖ = 1} :=
      isClosed_eq (continuous_norm.comp continuous_snd) continuous_const
    have h3 : IsClosed {p : ℝ × (Fin n → ℝ) |
        ∀ i : Fin n, p.1 * (p.2 i) ^ (k - 1) = tensorApply hk T p.2 i} := by
      have : {p : ℝ × (Fin n → ℝ) |
          ∀ i : Fin n, p.1 * (p.2 i) ^ (k - 1) = tensorApply hk T p.2 i} =
          ⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) |
            p.1 * (p.2 i) ^ (k - 1) = tensorApply hk T p.2 i} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_eq ?_ ?_
      · exact continuous_fst.mul (((continuous_apply i).comp continuous_snd).pow (k - 1))
      · exact (continuous_tensorApply hk T i).comp continuous_snd
    exact h1.inter (h2.inter h3)
  have hsub : S ⊆ Set.Icc (0 : ℝ) B ×ˢ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    rintro ⟨lam, x⟩ ⟨hlam, hnorm, _⟩
    refine ⟨hlam, ?_⟩
    simp [Metric.mem_closedBall, dist_zero_right, hnorm]
  have hcompS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Fin n → ℝ) 1)).of_isClosed_subset hclosed hsub
  have heq : Prod.fst '' S = {lam : ℝ | IsHEigenvalue hk T lam} := by
    ext lam
    simp only [Set.mem_image, Set.mem_setOf_eq, Prod.exists]
    constructor
    · rintro ⟨lam', x, ⟨_, hnorm, heqs⟩, rfl⟩
      refine ⟨x, (isHEigenpair_iff_eq hk T lam' x).mpr ⟨?_, heqs⟩⟩
      intro hx0
      rw [hx0, norm_zero] at hnorm
      norm_num at hnorm
    · intro hlam
      obtain ⟨x, hx⟩ := hlam
      have hne : x ≠ 0 := ((isHEigenpair_iff_eq hk T lam x).mp hx).1
      have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
      let c : ℝ := ‖x‖⁻¹
      have hc : c ≠ 0 := inv_ne_zero (ne_of_gt hnpos)
      have hpair' := isHEigenpair_smul hk T lam c hc x hx
      refine ⟨lam, fun i => c * x i, ⟨hb lam ⟨x, hx⟩, ?_, ((isHEigenpair_iff_eq hk T lam _).mp hpair').2⟩, rfl⟩
      have hsmul : (fun i => c * x i) = c • x := rfl
      rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (ne_of_gt hnpos)]
  rw [← heq]
  exact hcompS.image continuous_fst

private theorem largestHEigenvalue_mem_laplacian {k n : ℕ} (G : KUniformHypergraph k n) :
    IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G)
      (largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)) := by
  have hk : 1 ≤ k := by have := G.hk; omega
  have hcomp := isCompact_heigenvalues hk (laplacianTensor G) (2 * (G.maxDegree : ℝ))
    (fun _ h => heigenvalue_bounds_laplacian G h)
  have hn : 0 < n := by have := G.hk; have := G.hn; omega
  have hne : {lam : ℝ | IsHEigenvalue hk (laplacianTensor G) lam}.Nonempty :=
    ⟨(G.degree ⟨0, hn⟩ : ℝ), heigenvalue_degree_laplacian G ⟨0, hn⟩⟩
  exact hcomp.sSup_mem hne

private theorem largestHEigenvalue_mem_signless {k n : ℕ} (G : KUniformHypergraph k n) :
    IsHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G)
      (largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G)) := by
  have hk : 1 ≤ k := by have := G.hk; omega
  have hcomp := isCompact_heigenvalues hk (signlessLaplacianTensor G) (2 * (G.maxDegree : ℝ))
    (fun _ h => heigenvalue_bounds_signless G h)
  have hn : 0 < n := by have := G.hk; have := G.hn; omega
  have hne : {lam : ℝ | IsHEigenvalue hk (signlessLaplacianTensor G) lam}.Nonempty :=
    ⟨(G.degree ⟨0, hn⟩ : ℝ), heigenvalue_degree_signless G ⟨0, hn⟩⟩
  exact hcomp.sSup_mem hne

private theorem le_largestHEigenvalue_laplacian {k n : ℕ} (G : KUniformHypergraph k n)
    {lam : ℝ} (h : IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam) :
    lam ≤ largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) := by
  have hk : 1 ≤ k := by have := G.hk; omega
  have hbdd : BddAbove {mu : ℝ | IsHEigenvalue hk (laplacianTensor G) mu} :=
    ⟨2 * (G.maxDegree : ℝ), fun _ hmu => (heigenvalue_bounds_laplacian G hmu).2⟩
  exact le_csSup hbdd h

private theorem le_largestHEigenvalue_signless {k n : ℕ} (G : KUniformHypergraph k n)
    {lam : ℝ} (h : IsHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) lam) :
    lam ≤ largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) := by
  have hk : 1 ≤ k := by have := G.hk; omega
  have hbdd : BddAbove {mu : ℝ | IsHEigenvalue hk (signlessLaplacianTensor G) mu} :=
    ⟨2 * (G.maxDegree : ℝ), fun _ hmu => (heigenvalue_bounds_signless G hmu).2⟩
  exact le_csSup hbdd h

private theorem largestHEigenvalue_le_laplacian {k n : ℕ} (G : KUniformHypergraph k n)
    {M : ℝ} (hM : ∀ lam, IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam → lam ≤ M) :
    largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) ≤ M :=
  hM _ (largestHEigenvalue_mem_laplacian G)

private theorem largestHEigenvalue_le_signless {k n : ℕ} (G : KUniformHypergraph k n)
    {M : ℝ} (hM : ∀ lam, IsHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) lam → lam ≤ M) :
    largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) ≤ M :=
  hM _ (largestHEigenvalue_mem_signless G)

private theorem collatz_wielandt_signless {k n : ℕ} (G : KUniformHypergraph k n)
    {mu : ℝ} {x : Fin n → ℝ} (hxpos : ∀ i, 0 < x i)
    (hpair : IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G) mu x) :
    largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) = mu := by
  apply le_antisymm
  · apply largestHEigenvalue_le_signless
    rintro lam ⟨y, hy⟩
    have hy' := (isHEigenpair_iff_eq _ _ _ _).mp hy
    have hx' := (isHEigenpair_iff_eq _ _ _ _).mp hpair
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      have hn : 0 < n := by have := G.hk; have := G.hn; omega
      exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun j => |y j| / x j) hne
    let M : ℝ := |y i0| / x i0
    have hMpos : 0 < M := by
      by_contra hle
      push_neg at hle
      apply hy'.1
      funext j
      have hj : |y j| / x j ≤ 0 := le_trans (hi0 j (Finset.mem_univ j)) hle
      have hxj : 0 < x j := hxpos j
      have : |y j| ≤ 0 := by
        have h1 := (div_le_iff₀ hxj).mp hj
        linarith
      exact abs_nonpos_iff.mp this
    have hy_le : ∀ j : Fin n, |y j| ≤ M * x j := by
      intro j
      have hj := hi0 j (Finset.mem_univ j)
      exact (div_le_iff₀ (hxpos j)).mp hj
    have hy_i0 : |y i0| = M * x i0 := (div_mul_cancel₀ _ (ne_of_gt (hxpos i0))).symm
    have hlam_nn : 0 ≤ lam := (heigenvalue_bounds_signless G ⟨y, hy⟩).1
    have hstep : lam * (M * x i0) ^ (k - 1) ≤ mu * (M * x i0) ^ (k - 1) := by
      calc lam * (M * x i0) ^ (k - 1)
          = |lam * (y i0) ^ (k - 1)| := by
              rw [abs_mul, abs_of_nonneg hlam_nn, abs_pow, hy_i0]
        _ = |tensorApply _ (signlessLaplacianTensor G) y i0| := by rw [hy'.2 i0]
        _ = |(G.degree i0 : ℝ) * (y i0) ^ (k - 1) +
              ∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, y s| := by rw [tensorApply_signless]
        _ ≤ |(G.degree i0 : ℝ) * (y i0) ^ (k - 1)| +
              |∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, y s| := abs_add_le _ _
        _ ≤ (G.degree i0 : ℝ) * |y i0| ^ (k - 1) +
              ∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, |y s| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
              gcongr
              calc |∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, y s|
                  ≤ ∑ e ∈ G.incidentEdges i0, |∏ s ∈ e.erase i0, y s| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ = ∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, |y s| :=
                      Finset.sum_congr rfl fun e _ => Finset.abs_prod _ _
        _ ≤ (G.degree i0 : ℝ) * (M * x i0) ^ (k - 1) +
              ∑ e ∈ G.incidentEdges i0, ∏ s ∈ e.erase i0, (M * x s) := by
              rw [hy_i0]
              gcongr with e _ s _
              exact hy_le s
        _ = tensorApply _ (signlessLaplacianTensor G) (fun j => M * x j) i0 := by
              rw [tensorApply_signless]
        _ = M ^ (k - 1) * tensorApply _ (signlessLaplacianTensor G) x i0 :=
              tensorApply_smul_vec _ _ M x i0
        _ = M ^ (k - 1) * (mu * (x i0) ^ (k - 1)) := by rw [hx'.2 i0]
        _ = mu * (M * x i0) ^ (k - 1) := by rw [mul_pow]; ring
    have hdenom : 0 < (M * x i0) ^ (k - 1) := pow_pos (mul_pos hMpos (hxpos i0)) (k - 1)
    exact le_of_mul_le_mul_right hstep hdenom
  · exact le_largestHEigenvalue_signless G ⟨x, hpair⟩

private theorem odd_bipartite_sign_flip {k n : ℕ} (G : KUniformHypergraph k n)
    (heven : Even k) (V1 : Finset (Fin n)) (hodd : ∀ e ∈ G.edges, Odd (e ∩ V1).card)
    (lam : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G) lam x ↔
      IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam
        (fun i => if i ∈ V1 then -x i else x i) := by
  let y : Fin n → ℝ := fun i => if i ∈ V1 then -x i else x i
  have hk1_odd : Odd (k - 1) := by
    rcases heven with ⟨m, hm⟩
    have := G.hk
    exact ⟨m - 1, by omega⟩
  have hprod_flip : ∀ e ∈ G.edges, ∀ i ∈ e,
      ∏ s ∈ e.erase i, y s = (if i ∈ V1 then 1 else -1) * ∏ s ∈ e.erase i, x s := by
    intro e he i hie
    have hfactor : ∀ s ∈ e.erase i, y s = (if s ∈ V1 then -1 else 1) * x s := by
      intro s _
      by_cases hs : s ∈ V1 <;> simp [y, hs]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    have hneg : ∏ s ∈ e.erase i, (if s ∈ V1 then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ ((e.erase i).filter (fun s => s ∈ V1)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hneg]
    have hflt : (e.erase i).filter (fun s => s ∈ V1) = (e ∩ V1).erase i := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
      tauto
    rw [hflt]
    obtain ⟨t, ht⟩ := hodd e he
    by_cases hi : i ∈ V1
    · have hi_inter : i ∈ e ∩ V1 := Finset.mem_inter.mpr ⟨hie, hi⟩
      rw [Finset.card_erase_of_mem hi_inter, ht]
      simp only [hi, ↓reduceIte, Nat.add_sub_cancel]
      exact Even.neg_one_pow ⟨t, by ring⟩
    · have hi_not : i ∉ e ∩ V1 := fun h => hi (Finset.mem_inter.mp h).2
      rw [Finset.erase_eq_of_notMem hi_not, ht]
      simp only [hi, ↓reduceIte]
      exact Odd.neg_one_pow ⟨t, rfl⟩
  have hne_iff : x ≠ 0 ↔ y ≠ 0 := by
    constructor <;> intro h h0 <;> apply h <;> funext i
    · have hi := congrFun h0 i
      by_cases h1 : i ∈ V1 <;> simp [y, h1] at hi ⊢ <;> exact hi
    · have hi := congrFun h0 i
      by_cases h1 : i ∈ V1 <;> simp [y, h1, hi]
  rw [isHEigenpair_signless_iff, isHEigenpair_laplacian_iff]
  constructor
  · rintro ⟨hxne, hxeq⟩
    refine ⟨hne_iff.mp hxne, fun i => ?_⟩
    have hsum : ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, y s =
        (if i ∈ V1 then 1 else -1) * ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      exact hprod_flip e (Finset.mem_filter.mp he).1 i (Finset.mem_filter.mp he).2
    rw [hsum, ← hxeq i]
    by_cases hi : i ∈ V1
    · simp only [y, hi, ↓reduceIte, hk1_odd.neg_pow, one_mul]; ring
    · simp only [y, hi, ↓reduceIte]; ring
  · rintro ⟨hyne, hyeq⟩
    refine ⟨hne_iff.mpr hyne, fun i => ?_⟩
    have hsum : ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, y s =
        (if i ∈ V1 then 1 else -1) * ∑ e ∈ G.incidentEdges i, ∏ s ∈ e.erase i, x s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      exact hprod_flip e (Finset.mem_filter.mp he).1 i (Finset.mem_filter.mp he).2
    have hi_eq := hyeq i
    rw [hsum] at hi_eq
    by_cases hi : i ∈ V1
    · simp only [y, hi, ↓reduceIte, hk1_odd.neg_pow, one_mul] at hi_eq
      linarith
    · simp only [y, hi, ↓reduceIte] at hi_eq
      linarith

-- ============================================================================
-- Part 4: Proofs of Claims 1-10, 19, 21, 22, 23, 25
-- ============================================================================

theorem prove_claim_20 : claim_20 := by
  intro k n G i
  exact heigenvalue_degree_laplacian G i

theorem prove_claim_18 : claim_18 := by
  intro k n G lam h
  exact (heigenvalue_bounds_laplacian G h).1

theorem prove_claim_2 : claim_2 := by
  intro k n G _
  obtain ⟨i, hi⟩ := exists_vertex_maxDegree G
  rw [← hi]
  exact le_largestHEigenvalue_laplacian G (heigenvalue_degree_laplacian G i)

theorem prove_claim_21 : claim_21 := by
  intro k n G hcored
  obtain ⟨e, he⟩ := G.nonempty_edges
  obtain ⟨i, _, hi⟩ := hcored e he
  have h := heigenvalue_degree_laplacian G i
  rw [hi, Nat.cast_one] at h
  exact h

theorem prove_claim_1 : claim_1 := by
  intro k n G _ lam x hpair hne1 e he i hie j hje hci hcj
  have eqi := cored_eq_laplacian G hpair he hie hci
  have eqj := cored_eq_laplacian G hpair he hje hcj
  have hxi : (lam - 1) * (x i) ^ k = - ∏ s ∈ e, x s := by
    have hmul := congrArg (fun t => x i * t) eqi
    have hpow : x i * ((lam - 1) * (x i) ^ (k - 1)) = (lam - 1) * (x i) ^ k := by
      have hk : k - 1 + 1 = k := by have := G.hk; omega
      calc x i * ((lam - 1) * (x i) ^ (k - 1))
          = (lam - 1) * ((x i) ^ (k - 1) * x i) := by ring
        _ = (lam - 1) * (x i) ^ (k - 1 + 1) := by rw [pow_succ]
        _ = (lam - 1) * (x i) ^ k := by rw [hk]
    rw [hpow, mul_neg, Finset.mul_prod_erase e x hie] at hmul
    exact hmul
  have hxj : (lam - 1) * (x j) ^ k = - ∏ s ∈ e, x s := by
    have hmul := congrArg (fun t => x j * t) eqj
    have hpow : x j * ((lam - 1) * (x j) ^ (k - 1)) = (lam - 1) * (x j) ^ k := by
      have hk : k - 1 + 1 = k := by have := G.hk; omega
      calc x j * ((lam - 1) * (x j) ^ (k - 1))
          = (lam - 1) * ((x j) ^ (k - 1) * x j) := by ring
        _ = (lam - 1) * (x j) ^ (k - 1 + 1) := by rw [pow_succ]
        _ = (lam - 1) * (x j) ^ k := by rw [hk]
    rw [hpow, mul_neg, Finset.mul_prod_erase e x hje] at hmul
    exact hmul
  have hpow_eq : (x i) ^ k = (x j) ^ k := by
    have hlam : lam - 1 ≠ 0 := sub_ne_zero.mpr hne1
    exact mul_left_cancel₀ hlam (hxi.trans hxj.symm)
  have hkpos : k ≠ 0 := by have := G.hk; omega
  have habs : |x i| = |x j| := by
    have h1 : |x i| ^ k = |x j| ^ k := by
      rw [← abs_pow, ← abs_pow, hpow_eq]
    exact (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hkpos).mp h1
  refine ⟨habs, fun hodd => ?_⟩
  exact hodd.pow_inj.mp hpow_eq

theorem prove_claim_3 : claim_3 := by
  intro k n G hcored lam x hpair hlam
  constructor
  · intro heven e he
    obtain ⟨i, hie, hci⟩ := hcored e he
    have eqi := cored_eq_laplacian G hpair he hie hci
    have hmul := congrArg (fun t => x i * t) eqi
    have hpow : x i * ((lam - 1) * (x i) ^ (k - 1)) = (lam - 1) * (x i) ^ k := by
      have hk : k - 1 + 1 = k := by have := G.hk; omega
      calc x i * ((lam - 1) * (x i) ^ (k - 1))
          = (lam - 1) * ((x i) ^ (k - 1) * x i) := by ring
        _ = (lam - 1) * (x i) ^ (k - 1 + 1) := by rw [pow_succ]
        _ = (lam - 1) * (x i) ^ k := by rw [hk]
    rw [hpow, mul_neg, Finset.mul_prod_erase e x hie] at hmul
    have hnn : 0 ≤ (lam - 1) * (x i) ^ k :=
      mul_nonneg (by linarith) (heven.pow_nonneg (x i))
    linarith
  · intro hodd e he i hie hci
    have eqi := cored_eq_laplacian G hpair he hie hci
    have hk1_even : Even (k - 1) := by
      rcases hodd with ⟨m, hm⟩
      have := G.hk
      exact ⟨m, by omega⟩
    have hnn : 0 ≤ (lam - 1) * (x i) ^ (k - 1) :=
      mul_nonneg (by linarith) (hk1_even.pow_nonneg (x i))
    linarith

theorem prove_claim_4 : claim_4 := by
  intro k n G hcored x hpair
  have h1 : (1 : ℝ) ≤ largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) := by
    have hd : (1 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.one_le_cast.mpr (one_le_maxDegree G)
    exact le_trans hd (prove_claim_2 G (one_le_maxDegree G))
  exact prove_claim_3 G hcored _ x hpair h1

private theorem cored_choice_inter_card_one {k n : ℕ} (G : KUniformHypergraph k n)
    (c : Finset (Fin n) → Fin n) (hc : ∀ e ∈ G.edges, c e ∈ e ∧ G.IsCoredVertex (c e))
    {e : Finset (Fin n)} (he : e ∈ G.edges) :
    e ∩ G.edges.image c = {c e} := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨hve, ⟨e', he', rfl⟩⟩
    have hinc := incidentEdges_of_cored G he' (hc e' he').1 (hc e' he').2
    have hmem : e ∈ G.incidentEdges (c e') := Finset.mem_filter.mpr ⟨he, hve⟩
    rw [hinc, Finset.mem_singleton] at hmem
    rw [hmem]
  · rintro rfl
    exact ⟨(hc e he).1, ⟨e, he, rfl⟩⟩

theorem prove_claim_5 : claim_5 := by
  intro k n G heven hcored
  classical
  let c : Finset (Fin n) → Fin n := fun e =>
    if h : e ∈ G.edges then Classical.choose (hcored e h) else ⟨0, by have := G.hk; have := G.hn; omega⟩
  have hc : ∀ e ∈ G.edges, c e ∈ e ∧ G.IsCoredVertex (c e) := by
    intro e he
    simp only [c, he, ↓reduceDIte]
    exact Classical.choose_spec (hcored e he)
  let V1 : Finset (Fin n) := G.edges.image c
  let V2 : Finset (Fin n) := Finset.univ \ V1
  have hodd : ∀ e ∈ G.edges, Odd (e ∩ V1).card := by
    intro e he
    rw [cored_choice_inter_card_one G c hc he, Finset.card_singleton]
    exact ⟨0, rfl⟩
  have hV1ne : V1.Nonempty := G.nonempty_edges.image c
  have hV2ne : V2.Nonempty := by
    obtain ⟨e, he⟩ := G.nonempty_edges
    have hcard : (e.erase (c e)).card = k - 1 := by
      rw [Finset.card_erase_of_mem (hc e he).1, G.uniform e he]
    have hpos : 0 < (e.erase (c e)).card := by have := G.hk; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    intro hv1
    have hv_inter : v ∈ e ∩ V1 := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hv).2, hv1⟩
    rw [cored_choice_inter_card_one G c hc he, Finset.mem_singleton] at hv_inter
    exact (Finset.mem_erase.mp hv).1 hv_inter
  refine ⟨⟨heven, Or.inr ⟨V1, V2, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ V1),
    hV1ne, hV2ne, hodd⟩⟩, ?_⟩
  have hspec : {lam : ℝ | IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam} =
      {lam : ℝ | IsHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) lam} := by
    ext lam
    simp only [Set.mem_setOf_eq, IsHEigenvalue]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun i => if i ∈ V1 then -y i else y i, ?_⟩
      rw [odd_bipartite_sign_flip G heven V1 hodd]
      have heq : (fun i => if i ∈ V1 then -(if i ∈ V1 then -y i else y i)
          else if i ∈ V1 then -y i else y i) = y := by
        funext i; by_cases hi : i ∈ V1 <;> simp [hi]
      rw [heq]
      exact hy
    · rintro ⟨x, hx⟩
      exact ⟨fun i => if i ∈ V1 then -x i else x i,
        (odd_bipartite_sign_flip G heven V1 hodd lam x).mp hx⟩
  simp only [largestHEigenvalue, hspec]

private theorem two_le_largestHEigenvalue_even {k n : ℕ} (G : KUniformHypergraph k n)
    (heven : Even k) (hcored : G.IsCoredHypergraph) :
    (2 : ℝ) ≤ largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) := by
  by_cases h2 : 2 ≤ G.maxDegree
  · calc (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast h2
      _ ≤ largestHEigenvalue _ (laplacianTensor G) := prove_claim_2 G (by omega)
  · have hmax1 : G.maxDegree = 1 := by
      have h1 := one_le_maxDegree G
      omega
    have heqLQ := (prove_claim_5 G heven hcored).2
    rw [heqLQ]
    obtain ⟨e0, he0⟩ := G.nonempty_edges
    let x : Fin n → ℝ := fun i => if i ∈ e0 then 1 else 0
    have hpair : IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G) 2 x := by
      rw [isHEigenpair_signless_iff]
      refine ⟨?_, ?_⟩
      · intro h0
        have hene : e0.Nonempty := Finset.card_pos.mp (by rw [G.uniform e0 he0]; have := G.hk; omega)
        obtain ⟨i, hi⟩ := hene
        have := congrFun h0 i
        simp [x, hi] at this
      · intro i
        by_cases hi : i ∈ e0
        · have hdi : G.degree i = 1 := by
            have hle := degree_le_maxDegree G i
            have hge : 1 ≤ G.degree i := Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0, hi⟩⟩
            omega
          rw [hdi, incidentEdges_of_cored G he0 hi hdi, Finset.sum_singleton]
          simp only [x, hi, ↓reduceIte, one_pow, Nat.cast_one]
          have hprod : ∏ s ∈ e0.erase i, (if s ∈ e0 then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun s hs => by simp [(Finset.mem_erase.mp hs).2]
          rw [hprod]; ring
        · have hxi : x i = 0 := by simp [x, hi]
          have hk1 : k - 1 ≠ 0 := by have := G.hk; omega
          rw [hxi, zero_pow hk1, mul_zero]
          symm
          refine Finset.sum_eq_zero fun e he => ?_
          have heE : e ∈ G.edges := (Finset.mem_filter.mp he).1
          have hie : i ∈ e := (Finset.mem_filter.mp he).2
          have hdisj : Disjoint e e0 := by
            rw [Finset.disjoint_left]
            intro v hve hve0
            have hdv : G.degree v ≤ 1 := by have := degree_le_maxDegree G v; omega
            have hinc := incidentEdges_of_cored G he0 hve0 (by
              show G.degree v = 1
              have hge : 1 ≤ G.degree v := Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0, hve0⟩⟩
              omega)
            have hmem : e ∈ G.incidentEdges v := Finset.mem_filter.mpr ⟨heE, hve⟩
            rw [hinc, Finset.mem_singleton] at hmem
            subst hmem
            exact hi hie
          have hpos : 0 < (e.erase i).card := by
            rw [Finset.card_erase_of_mem hie, G.uniform e heE]; have := G.hk; omega
          obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
          refine Finset.prod_eq_zero hs ?_
          have hsnot : s ∉ e0 := Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hs).2
          simp [x, hsnot]
    exact le_largestHEigenvalue_signless G ⟨x, hpair⟩

theorem prove_claim_6 : claim_6 := by
  intro k n G heven hcored c hc
  have hLQ := (prove_claim_5 G heven hcored).2
  let V1 : Finset (Fin n) := G.edges.image c
  have hodd : ∀ e ∈ G.edges, Odd (e ∩ V1).card := by
    intro e he
    rw [cored_choice_inter_card_one G c hc he, Finset.card_singleton]
    exact ⟨0, rfl⟩
  constructor
  · intro x _ hx
    rw [hLQ]
    exact (odd_bipartite_sign_flip G heven V1 hodd _ x).mp hx
  · intro x hx
    rw [← hLQ]
    let lam := largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)
    have hlam2 : (2 : ℝ) ≤ lam := two_le_largestHEigenvalue_even G heven hcored
    have hprop := (prove_claim_4 G hcored x hx).1 heven
    have hxeq := (isHEigenpair_laplacian_iff G lam x).mp hx
    rw [isHEigenpair_signless_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      apply hxeq.1
      funext i
      have hi := congrFun h0 i
      exact abs_eq_zero.mp hi
    · intro j
      have hk1_odd : Odd (k - 1) := by
        rcases heven with ⟨m, hm⟩
        have := G.hk
        exact ⟨m - 1, by omega⟩
      by_cases hxj : x j = 0
      · have hk1 : k - 1 ≠ 0 := by have := G.hk; omega
        rw [hxj, abs_zero, zero_pow hk1, mul_zero]
        symm
        refine Finset.sum_eq_zero fun e he => ?_
        have heE := (Finset.mem_filter.mp he).1
        have hje := (Finset.mem_filter.mp he).2
        obtain ⟨ie, hiee, hcie⟩ := hcored e heE
        by_cases hjeq : ie = j
        · subst hjeq
          have heq_ie := cored_eq_laplacian G hx heE hiee hcie
          rw [hxj, zero_pow hk1, mul_zero] at heq_ie
          have hprod0 : ∏ s ∈ e.erase ie, x s = 0 := by linarith
          rw [← Finset.abs_prod, hprod0, abs_zero]
        · have heq_ie := cored_eq_laplacian G hx heE hiee hcie
          have hprod0 : ∏ s ∈ e.erase ie, x s = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hjeq, hje⟩) hxj
          rw [hprod0, neg_zero] at heq_ie
          have hxie0 : x ie = 0 := by
            have hpow0 : (x ie) ^ (k - 1) = 0 := (mul_eq_zero.mp heq_ie).resolve_left (by linarith)
            exact eq_zero_of_pow_eq_zero hpow0
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjeq, hiee⟩) ?_
          rw [hxie0, abs_zero]
      · rcases lt_or_gt_of_ne hxj with hneg | hpos
        · have hterms : ∀ e ∈ G.incidentEdges j,
              ∏ s ∈ e.erase j, |x s| = ∏ s ∈ e.erase j, x s := by
            intro e he
            have heE := (Finset.mem_filter.mp he).1
            have hje := (Finset.mem_filter.mp he).2
            have hpe : x j * ∏ s ∈ e.erase j, x s ≤ 0 := by
              rw [Finset.mul_prod_erase e x hje]
              exact hprop e heE
            have hnn : 0 ≤ ∏ s ∈ e.erase j, x s := nonneg_of_mul_nonpos_right hpe hneg
            rw [← Finset.abs_prod, abs_of_nonneg hnn]
          rw [Finset.sum_congr rfl hterms]
          have hj_eq := hxeq.2 j
          have habs_j : |x j| ^ (k - 1) = -(x j) ^ (k - 1) := by
            rw [abs_of_neg hneg, hk1_odd.neg_pow]
          rw [habs_j]
          linarith
        · have hterms : ∀ e ∈ G.incidentEdges j,
              ∏ s ∈ e.erase j, |x s| = - ∏ s ∈ e.erase j, x s := by
            intro e he
            have heE := (Finset.mem_filter.mp he).1
            have hje := (Finset.mem_filter.mp he).2
            have hpe : x j * ∏ s ∈ e.erase j, x s ≤ 0 := by
              rw [Finset.mul_prod_erase e x hje]
              exact hprop e heE
            have hnp : ∏ s ∈ e.erase j, x s ≤ 0 := nonpos_of_mul_nonpos_right hpe hpos
            rw [← Finset.abs_prod, abs_of_nonpos hnp]
          rw [Finset.sum_congr rfl hterms, Finset.sum_neg_distrib, abs_of_pos hpos]
          exact hxeq.2 j

-- Helpers for Sunflower (Propositions 3.4 and 3.5)

private def sfCenter {k n : ℕ} (hk : 3 ≤ k) (f : Option (Fin (k - 1) × Fin k) ≃ Fin n) :
    Finset (Fin n) :=
  insert (f none) (Finset.univ.image (fun j : Fin (k - 1) => f (some (j, ⟨0, by omega⟩))))

private def sfPetal {k n : ℕ} (f : Option (Fin (k - 1) × Fin k) ≃ Fin n) (j : Fin (k - 1)) :
    Finset (Fin n) :=
  Finset.univ.image (fun s : Fin k => f (some (j, s)))

private theorem sf_mem_center_iff {k n : ℕ} (hk : 3 ≤ k)
    (f : Option (Fin (k - 1) × Fin k) ≃ Fin n) (u : Option (Fin (k - 1) × Fin k)) :
    f u ∈ sfCenter hk f ↔ u = none ∨ ∃ j : Fin (k - 1), u = some (j, ⟨0, by omega⟩) := by
  simp only [sfCenter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Equiv.apply_eq_iff_eq]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · left; rfl
    · right; exact ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · left; rfl
    · right; exact ⟨j, rfl⟩

private theorem sf_mem_petal_iff {k n : ℕ}
    (f : Option (Fin (k - 1) × Fin k) ≃ Fin n) (j : Fin (k - 1))
    (u : Option (Fin (k - 1) × Fin k)) :
    f u ∈ sfPetal f j ↔ ∃ s : Fin k, u = some (j, s) := by
  simp only [sfPetal, Finset.mem_image, Finset.mem_univ, true_and, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨s, rfl⟩

private theorem sf_incident_none {k n : ℕ} (G : KUniformHypergraph k n)
    (f : Option (Fin (k - 1) × Fin k) ≃ Fin n)
    (hE : G.edges = insert (sfCenter G.hk f) (Finset.univ.image (sfPetal f))) :
    G.incidentEdges (f none) = {sfCenter G.hk f} := by
  ext e
  simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨j, rfl⟩, hmem⟩
    · rfl
    · rw [sf_mem_petal_iff] at hmem
      rcases hmem with ⟨s, hs⟩
      simp at hs
  · rintro rfl
    exact ⟨Or.inl rfl, (sf_mem_center_iff G.hk f none).mpr (Or.inl rfl)⟩

private theorem sf_incident_inter {k n : ℕ} (G : KUniformHypergraph k n)
    (f : Option (Fin (k - 1) × Fin k) ≃ Fin n)
    (hE : G.edges = insert (sfCenter G.hk f) (Finset.univ.image (sfPetal f)))
    (j : Fin (k - 1)) :
    G.incidentEdges (f (some (j, ⟨0, by have := G.hk; omega⟩))) =
      {sfCenter G.hk f, sfPetal f j} := by
  ext e
  simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨j', rfl⟩, hmem⟩
    · left; rfl
    · right
      rw [sf_mem_petal_iff] at hmem
      rcases hmem with ⟨s, hs⟩
      have hj : j = j' := by simpa using congrArg Prod.fst (Option.some.inj hs)
      rw [hj]
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, (sf_mem_center_iff G.hk f _).mpr (Or.inr ⟨j, rfl⟩)⟩
    · exact ⟨Or.inr ⟨j, rfl⟩, (sf_mem_petal_iff f j _).mpr ⟨⟨0, by have := G.hk; omega⟩, rfl⟩⟩

private theorem sf_center_ne_petal {k n : ℕ} (hk : 3 ≤ k)
    (f : Option (Fin (k - 1) × Fin k) ≃ Fin n) (j : Fin (k - 1)) :
    sfCenter hk f ≠ sfPetal f j := by
  intro h
  have hmem : f none ∈ sfCenter hk f := (sf_mem_center_iff hk f none).mpr (Or.inl rfl)
  rw [h, sf_mem_petal_iff] at hmem
  rcases hmem with ⟨s, hs⟩
  simp at hs

private theorem sf_incident_pendant {k n : ℕ} (G : KUniformHypergraph k n)
    (f : Option (Fin (k - 1) × Fin k) ≃ Fin n)
    (hE : G.edges = insert (sfCenter G.hk f) (Finset.univ.image (sfPetal f)))
    (j : Fin (k - 1)) (s : Fin k) (hs : s.1 ≠ 0) :
    G.incidentEdges (f (some (j, s))) = {sfPetal f j} := by
  ext e
  simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨j', rfl⟩, hmem⟩
    · rw [sf_mem_center_iff] at hmem
      rcases hmem with h1 | ⟨j', h2⟩
      · simp at h1
      · have hs0 : s = ⟨0, by have := G.hk; omega⟩ := by
          simpa using congrArg Prod.snd (Option.some.inj h2)
        exact absurd (congrArg Fin.val hs0) hs
    · rw [sf_mem_petal_iff] at hmem
      rcases hmem with ⟨s', hs'⟩
      have hj : j = j' := by simpa using congrArg Prod.fst (Option.some.inj hs')
      rw [hj]
  · rintro rfl
    exact ⟨Or.inr ⟨j, rfl⟩, (sf_mem_petal_iff f j _).mpr ⟨s, rfl⟩⟩

private theorem sunflower_isCored {k n : ℕ} (G : KUniformHypergraph k n) (hsf : G.IsSunflower) :
    G.IsCoredHypergraph := by
  rcases hsf with ⟨f, hE⟩
  intro e he
  rw [hE] at he
  rcases Finset.mem_insert.mp he with rfl | hp
  · refine ⟨f none, (sf_mem_center_iff G.hk f none).mpr (Or.inl rfl), ?_⟩
    unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
    rw [sf_incident_none G f hE, Finset.card_singleton]
  · rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    let s1 : Fin k := ⟨1, by have := G.hk; omega⟩
    refine ⟨f (some (j, s1)), (sf_mem_petal_iff f j _).mpr ⟨s1, rfl⟩, ?_⟩
    unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
    rw [sf_incident_pendant G f hE j s1 (by simp [s1]), Finset.card_singleton]

theorem prove_claim_7 : claim_7 := by
  intro k n G heven hsf
  have hcored := sunflower_isCored G hsf
  have h5 := prove_claim_5 G heven hcored
  refine ⟨h5.1, ?_⟩
  rcases hsf with ⟨f, hE⟩
  let g : ℝ → ℝ := fun mu =>
    (mu - 2) - (1 / (mu - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) - (1 / (mu - 1)) ^ (k - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast G.hk
    linarith
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) - 1) := div_pos zero_lt_one hk1_pos
  have hg_strict : StrictMonoOn g (Set.Ioi 1) := by
    intro a ha b hb hab
    have ha1 : (0 : ℝ) < a - 1 := sub_pos.mpr ha
    have hb1 : (0 : ℝ) < b - 1 := sub_pos.mpr hb
    have hinv_lt : 1 / (b - 1) < 1 / (a - 1) := by
      exact one_div_lt_one_div_of_lt ha1 (by linarith)
    have hinv_nn : 0 ≤ 1 / (b - 1) := le_of_lt (div_pos zero_lt_one hb1)
    have h1 : (1 / (b - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) <
        (1 / (a - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) :=
      Real.rpow_lt_rpow hinv_nn hinv_lt hexp_pos
    have h2 : (1 / (b - 1)) ^ (k - 1) < (1 / (a - 1)) ^ (k - 1) :=
      pow_lt_pow_left₀ hinv_lt hinv_nn (by have := G.hk; omega)
    dsimp only [g]
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 2 4) := by
    have hsub : ContinuousOn (fun mu : ℝ => 1 / (mu - 1)) (Set.Icc 2 4) := by
      refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
      intro mu hmu
      have : (2 : ℝ) ≤ mu := hmu.1
      have hgt : (1 : ℝ) < mu := by linarith
      exact sub_ne_zero.mpr (ne_of_gt hgt)
    have hne0 : ∀ mu ∈ Set.Icc (2 : ℝ) 4, 1 / (mu - 1) ≠ 0 := by
      intro mu hmu
      have : (2 : ℝ) ≤ mu := hmu.1
      exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (ne_of_gt (by linarith)))
    refine ((continuousOn_id.sub continuousOn_const).sub
      (ContinuousOn.rpow hsub continuousOn_const (fun mu hmu => Or.inl (hne0 mu hmu)))).sub
      (hsub.pow (k - 1))
  have hg2 : g 2 < 0 := by
    dsimp only [g]
    norm_num
  have hg4 : 0 < g 4 := by
    dsimp only [g]
    have h3 : (1 : ℝ) / (4 - 1) = 1 / 3 := by norm_num
    rw [h3]
    have h1 : ((1 : ℝ) / 3) ^ ((1 : ℝ) / ((k : ℝ) - 1)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
    have h2 : ((1 : ℝ) / 3) ^ (k - 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by have := G.hk; omega)
    linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 2) (g 4) := ⟨le_of_lt hg2, le_of_lt hg4⟩
  obtain ⟨mu0, hmu0_mem, hmu0_eq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 4) hg_cont hmem0
  have hmu0_gt2 : 2 < mu0 := by
    rcases lt_or_eq_of_le hmu0_mem.1 with h | rfl
    · exact h
    · linarith
  have hmu0_lt4 : mu0 < 4 := by
    rcases lt_or_eq_of_le hmu0_mem.2 with h | rfl
    · exact h
    · linarith
  have hmu0_sub1_pos : (0 : ℝ) < mu0 - 1 := by linarith
  let alpha : ℝ := (1 / (mu0 - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1))
  let gamma : ℝ := 1 / (mu0 - 1)
  have halpha_pos : 0 < alpha := Real.rpow_pos_of_pos (div_pos zero_lt_one hmu0_sub1_pos) _
  have hgamma_pos : 0 < gamma := div_pos zero_lt_one hmu0_sub1_pos
  have halpha_pow : alpha ^ (k - 1) = gamma := by
    dsimp only [alpha, gamma]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos zero_lt_one hmu0_sub1_pos))]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by have := G.hk; omega)
    rw [hcast, one_div_mul_cancel (ne_of_gt hk1_pos), Real.rpow_one]
  let x : Fin n → ℝ := fun v =>
    match f.symm v with
    | none => alpha
    | some (_, s) => if s.1 = 0 then 1 else gamma
  have hxpos : ∀ v : Fin n, 0 < x v := by
    intro v
    rcases h : f.symm v with _ | ⟨j, s⟩
    · simp only [x, h]; exact halpha_pos
    · simp only [x, h]
      split_ifs
      · exact zero_lt_one
      · exact hgamma_pos
  have hpairQ : IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G) mu0 x := by
    rw [isHEigenpair_signless_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrFun h0 (f none)
      have hpos := hxpos (f none)
      simp only [Pi.zero_apply] at this
      linarith
    · intro v
      have hv_eq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hv_eq]
      cases hu : f.symm v with
      | none =>
        have hinc := sf_incident_none G f hE
        have hdeg : G.degree (f none) = 1 := by
          unfold KUniformHypergraph.degree; rw [hinc, Finset.card_singleton]
        rw [hdeg, hinc, Finset.sum_singleton]
        have hx0 : x (f none) = alpha := by simp [x]
        rw [hx0, Nat.cast_one, halpha_pow]
        have hprod : ∏ s ∈ (sfCenter G.hk f).erase (f none), x s = 1 := by
          refine Finset.prod_eq_one fun w hw => ?_
          have hw_ne := (Finset.mem_erase.mp hw).1
          have hw_mem := (Finset.mem_erase.mp hw).2
          have hw_eq : w = f (f.symm w) := (f.apply_symm_apply w).symm
          rw [hw_eq] at hw_mem hw_ne ⊢
          rw [sf_mem_center_iff] at hw_mem
          rcases hw_mem with h1 | ⟨j, h2⟩
          · exact absurd (congrArg f h1) hw_ne
          · simp [x, h2]
        rw [hprod]
        dsimp only [gamma]
        field_simp [ne_of_gt hmu0_sub1_pos]
      | some js =>
        rcases js with ⟨j, s⟩
        by_cases hs0 : s.1 = 0
        · have hs_eq : s = ⟨0, by have := G.hk; omega⟩ := Fin.ext hs0
          rw [hs_eq]
          have hinc := sf_incident_inter G f hE j
          have hne_cp := sf_center_ne_petal G.hk f j
          have hdeg : G.degree (f (some (j, ⟨0, by have := G.hk; omega⟩))) = 2 := by
            unfold KUniformHypergraph.degree
            rw [hinc, Finset.card_pair hne_cp]
          rw [hdeg, hinc, Finset.sum_pair hne_cp]
          have hxv : x (f (some (j, ⟨0, by have := G.hk; omega⟩))) = 1 := by simp [x]
          rw [hxv, one_pow, mul_one]
          have hprod_c : ∏ w ∈ (sfCenter G.hk f).erase (f (some (j, ⟨0, by have := G.hk; omega⟩))), x w = alpha := by
            have hnone_mem : f none ∈ (sfCenter G.hk f).erase (f (some (j, ⟨0, by have := G.hk; omega⟩))) := by
              refine Finset.mem_erase.mpr ⟨by simp, (sf_mem_center_iff G.hk f none).mpr (Or.inl rfl)⟩
            rw [← Finset.mul_prod_erase _ x hnone_mem]
            have hxnone : x (f none) = alpha := by simp [x]
            rw [hxnone]
            have hrest : ∏ w ∈ ((sfCenter G.hk f).erase (f (some (j, ⟨0, by have := G.hk; omega⟩)))).erase (f none), x w = 1 := by
              refine Finset.prod_eq_one fun w hw => ?_
              have hw1 := (Finset.mem_erase.mp hw).1
              have hw2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
              have hw_eq : w = f (f.symm w) := (f.apply_symm_apply w).symm
              rw [hw_eq] at hw1 hw2 ⊢
              rw [sf_mem_center_iff] at hw2
              rcases hw2 with h1 | ⟨j', h2⟩
              · exact absurd (congrArg f h1) hw1
              · simp [x, h2]
            rw [hrest, mul_one]
          have hprod_p : ∏ w ∈ (sfPetal f j).erase (f (some (j, ⟨0, by have := G.hk; omega⟩))), x w = gamma ^ (k - 1) := by
            have hval : ∀ w ∈ (sfPetal f j).erase (f (some (j, ⟨0, by have := G.hk; omega⟩))), x w = gamma := by
              intro w hw
              have hw_ne := (Finset.mem_erase.mp hw).1
              have hw_mem := (Finset.mem_erase.mp hw).2
              have hw_eq : w = f (f.symm w) := (f.apply_symm_apply w).symm
              rw [hw_eq] at hw_ne hw_mem ⊢
              rw [sf_mem_petal_iff] at hw_mem
              rcases hw_mem with ⟨t, ht⟩
              have ht0 : t.1 ≠ 0 := by
                intro ht0
                apply hw_ne
                rw [ht]
                exact congrArg f (congrArg Option.some (Prod.ext rfl (Fin.ext ht0)))
              simp [x, ht, ht0]
            rw [Finset.prod_congr rfl hval, Finset.prod_const]
            have hcard : ((sfPetal f j).erase (f (some (j, ⟨0, by have := G.hk; omega⟩)))).card = k - 1 := by
              have hmem_p : sfPetal f j ∈ G.edges := by
                rw [hE]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
              rw [Finset.card_erase_of_mem ((sf_mem_petal_iff f j _).mpr ⟨⟨0, by have := G.hk; omega⟩, rfl⟩),
                G.uniform _ hmem_p]
            rw [hcard]
          rw [hprod_c, hprod_p]
          have hg0 : (mu0 - 2) - alpha - gamma ^ (k - 1) = 0 := hmu0_eq
          push_cast
          linarith
        · have hinc := sf_incident_pendant G f hE j s hs0
          have hdeg : G.degree (f (some (j, s))) = 1 := by
            unfold KUniformHypergraph.degree; rw [hinc, Finset.card_singleton]
          rw [hdeg, hinc, Finset.sum_singleton]
          have hxv : x (f (some (j, s))) = gamma := by simp [x, hs0]
          rw [hxv, Nat.cast_one]
          let v0 := f (some (j, ⟨0, by have := G.hk; omega⟩))
          have hv0_mem : v0 ∈ (sfPetal f j).erase (f (some (j, s))) := by
            refine Finset.mem_erase.mpr ⟨?_, (sf_mem_petal_iff f j _).mpr ⟨⟨0, by have := G.hk; omega⟩, rfl⟩⟩
            intro heq
            have := congrArg (fun p : Fin (k - 1) × Fin k => p.2.1) (Option.some.inj (f.injective heq))
            exact hs0 this.symm
          rw [← Finset.mul_prod_erase _ x hv0_mem]
          have hxv0 : x v0 = 1 := by simp [v0, x]
          rw [hxv0, one_mul]
          have hrest : ∀ w ∈ ((sfPetal f j).erase (f (some (j, s)))).erase v0, x w = gamma := by
            intro w hw
            have hw_ne0 := (Finset.mem_erase.mp hw).1
            have hw_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
            have hw_eq : w = f (f.symm w) := (f.apply_symm_apply w).symm
            rw [hw_eq] at hw_ne0 hw_mem ⊢
            rw [sf_mem_petal_iff] at hw_mem
            rcases hw_mem with ⟨t, ht⟩
            have ht0 : t.1 ≠ 0 := by
              intro ht0
              apply hw_ne0
              rw [ht]
              exact congrArg f (congrArg Option.some (Prod.ext rfl (Fin.ext ht0)))
            simp [x, ht, ht0]
          rw [Finset.prod_congr rfl hrest, Finset.prod_const]
          have hcard2 : (((sfPetal f j).erase (f (some (j, s)))).erase v0).card = k - 2 := by
            have hmem_p : sfPetal f j ∈ G.edges := by
              rw [hE]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            rw [Finset.card_erase_of_mem hv0_mem,
              Finset.card_erase_of_mem ((sf_mem_petal_iff f j _).mpr ⟨s, rfl⟩),
              G.uniform _ hmem_p]
            have := G.hk; omega
          rw [hcard2]
          have hk_split : k - 1 = (k - 2) + 1 := by have := G.hk; omega
          rw [hk_split, pow_succ]
          dsimp only [gamma]
          field_simp [ne_of_gt hmu0_sub1_pos]
  have hlam_eq : largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) = mu0 := by
    rw [h5.2]
    exact collatz_wielandt_signless G hxpos hpairQ
  refine ⟨?_, ?_⟩
  · rw [hlam_eq]
    exact ⟨hmu0_gt2, hmu0_lt4, hmu0_eq⟩
  · intro mu hmu2 hmu4 hmu_eq
    rw [hlam_eq]
    exact hg_strict.injOn (by simp; linarith) (by simp; linarith) (hmu_eq.trans hmu0_eq.symm)

theorem prove_claim_8 : claim_8 := by
  intro k n G hodd hsf
  have hcored := sunflower_isCored G hsf
  rcases hsf with ⟨f, hE⟩
  have hge2 : (2 : ℝ) ≤ largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) := by
    let j0 : Fin (k - 1) := ⟨0, by have := G.hk; omega⟩
    let v0 := f (some (j0, ⟨0, by have := G.hk; omega⟩))
    have hdeg : G.degree v0 = 2 := by
      unfold KUniformHypergraph.degree
      rw [sf_incident_inter G f hE j0, Finset.card_pair (sf_center_ne_petal G.hk f j0)]
    have hev := heigenvalue_degree_laplacian G v0
    rw [hdeg, Nat.cast_ofNat] at hev
    exact le_largestHEigenvalue_laplacian G hev
  apply le_antisymm _ hge2
  apply largestHEigenvalue_le_laplacian
  intro lam ⟨w, hw⟩
  by_contra hgt
  push_neg at hgt
  have hne1 : lam ≠ 1 := by linarith
  have hk1_even : Even (k - 1) := by
    rcases hodd with ⟨m, hm⟩
    have := G.hk
    exact ⟨m, by omega⟩
  let x : ℝ := w (f none)
  let y : Fin (k - 1) → ℝ := fun j => w (f (some (j, ⟨0, by have := G.hk; omega⟩)))
  let s1 : Fin k := ⟨1, by have := G.hk; omega⟩
  let z : Fin (k - 1) → ℝ := fun j => w (f (some (j, s1)))
  have hz_eq : ∀ (j : Fin (k - 1)) (s : Fin k), s.1 ≠ 0 → w (f (some (j, s))) = z j := by
    intro j s hs0
    have hmem_p : sfPetal f j ∈ G.edges := by
      rw [hE]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hcs : G.IsCoredVertex (f (some (j, s))) := by
      unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
      rw [sf_incident_pendant G f hE j s hs0, Finset.card_singleton]
    have hc1 : G.IsCoredVertex (f (some (j, s1))) := by
      unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
      rw [sf_incident_pendant G f hE j s1 (by simp [s1]), Finset.card_singleton]
    exact (prove_claim_1 G hcored lam w hw hne1 (sfPetal f j) hmem_p
      (f (some (j, s))) ((sf_mem_petal_iff f j _).mpr ⟨s, rfl⟩)
      (f (some (j, s1))) ((sf_mem_petal_iff f j _).mpr ⟨s1, rfl⟩) hcs hc1).2 hodd
  have hweq := (isHEigenpair_laplacian_iff G lam w).mp hw
  have heq_x : (lam - 1) * x ^ (k - 1) = - ∏ j : Fin (k - 1), y j := by
    have h := hweq.2 (f none)
    have hinc := sf_incident_none G f hE
    have hdeg : G.degree (f none) = 1 := by
      unfold KUniformHypergraph.degree; rw [hinc, Finset.card_singleton]
    rw [hdeg, hinc, Finset.sum_singleton, Nat.cast_one] at h
    have herase : (sfCenter G.hk f).erase (f none) =
        Finset.univ.image (fun j : Fin (k - 1) => f (some (j, ⟨0, by have := G.hk; omega⟩))) := by
      ext v
      simp only [sfCenter, Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hne, rfl | ⟨j, rfl⟩⟩
        · exact absurd rfl hne
        · exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨by simp, Or.inr ⟨j, rfl⟩⟩
    rw [herase, Finset.prod_image (fun a _ b _ hab => by
      simpa using congrArg Prod.fst (Option.some.inj (f.injective hab)))] at h
    exact h
  have heq_y : ∀ j : Fin (k - 1),
      (lam - 2) * (y j) ^ (k - 1) + (z j) ^ (k - 1) =
        - x * ∏ t ∈ Finset.univ.erase j, y t := by
    intro j
    let vj := f (some (j, ⟨0, by have := G.hk; omega⟩))
    have h := hweq.2 vj
    have hinc := sf_incident_inter G f hE j
    have hne_cp := sf_center_ne_petal G.hk f j
    have hdeg : G.degree vj = 2 := by
      unfold KUniformHypergraph.degree; rw [hinc, Finset.card_pair hne_cp]
    rw [hdeg, hinc, Finset.sum_pair hne_cp] at h
    have hprod_c : ∏ v ∈ (sfCenter G.hk f).erase vj, w v = x * ∏ t ∈ Finset.univ.erase j, y t := by
      have hnone_mem : f none ∈ (sfCenter G.hk f).erase vj :=
        Finset.mem_erase.mpr ⟨by simp [vj], (sf_mem_center_iff G.hk f none).mpr (Or.inl rfl)⟩
      rw [← Finset.mul_prod_erase _ w hnone_mem]
      congr 1
      have hset : ((sfCenter G.hk f).erase vj).erase (f none) =
          (Finset.univ.erase j).image (fun t : Fin (k - 1) => f (some (t, ⟨0, by have := G.hk; omega⟩))) := by
        ext v
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hne_none, hne_vj, hmem⟩
          have hv_eq : v = f (f.symm v) := (f.apply_symm_apply v).symm
          rw [hv_eq] at hne_none hne_vj hmem ⊢
          rw [sf_mem_center_iff] at hmem
          rcases hmem with h1 | ⟨t, h2⟩
          · exact absurd (congrArg f h1) hne_none
          · refine ⟨t, ?_, ?_⟩
            · intro htj; apply hne_vj; rw [h2, htj]
            · rw [h2]
        · rintro ⟨t, htj, rfl⟩
          refine ⟨by simp, ?_, (sf_mem_center_iff G.hk f _).mpr (Or.inr ⟨t, rfl⟩)⟩
          intro heq
          exact htj (by simpa using congrArg Prod.fst (Option.some.inj (f.injective heq)))
      rw [hset, Finset.prod_image (fun a _ b _ hab => by
        simpa using congrArg Prod.fst (Option.some.inj (f.injective hab)))]
    have hprod_p : ∏ v ∈ (sfPetal f j).erase vj, w v = (z j) ^ (k - 1) := by
      have hval : ∀ v ∈ (sfPetal f j).erase vj, w v = z j := by
        intro v hv
        have hv_ne := (Finset.mem_erase.mp hv).1
        have hv_mem := (Finset.mem_erase.mp hv).2
        have hv_eq : v = f (f.symm v) := (f.apply_symm_apply v).symm
        rw [hv_eq] at hv_ne hv_mem ⊢
        rw [sf_mem_petal_iff] at hv_mem
        rcases hv_mem with ⟨t, ht⟩
        have ht0 : t.1 ≠ 0 := by
          intro ht0; apply hv_ne; rw [ht]
          exact congrArg f (congrArg Option.some (Prod.ext rfl (Fin.ext ht0)))
        rw [ht]
        exact hz_eq j t ht0
      rw [Finset.prod_congr rfl hval, Finset.prod_const]
      have hmem_p : sfPetal f j ∈ G.edges := by
        rw [hE]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [Finset.card_erase_of_mem ((sf_mem_petal_iff f j _).mpr ⟨⟨0, by have := G.hk; omega⟩, rfl⟩),
        G.uniform _ hmem_p]
    rw [hprod_c, hprod_p] at h
    push_cast at h
    linarith
  by_cases hzero : ∃ j0 : Fin (k - 1), y j0 = 0
  · rcases hzero with ⟨j0, hj0⟩
    have hprod0 : ∏ j : Fin (k - 1), y j = 0 := Finset.prod_eq_zero (Finset.mem_univ j0) hj0
    rw [hprod0, neg_zero] at heq_x
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq_x).resolve_left (by linarith))
    have hyz0 : ∀ j : Fin (k - 1), y j = 0 ∧ z j = 0 := by
      intro j
      have hj := heq_y j
      rw [hx0, neg_zero, zero_mul] at hj
      have h1 : 0 ≤ (lam - 2) * (y j) ^ (k - 1) := mul_nonneg (by linarith) (hk1_even.pow_nonneg _)
      have h2 : 0 ≤ (z j) ^ (k - 1) := hk1_even.pow_nonneg _
      have hy0 : (lam - 2) * (y j) ^ (k - 1) = 0 := by linarith
      have hz0 : (z j) ^ (k - 1) = 0 := by linarith
      exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy0).resolve_left (by linarith)), eq_zero_of_pow_eq_zero hz0⟩
    apply hweq.1
    funext v
    have hv_eq : v = f (f.symm v) := (f.apply_symm_apply v).symm
    rw [hv_eq]
    cases hu : f.symm v with
    | none => exact hx0
    | some js =>
      rcases js with ⟨j, s⟩
      by_cases hs0 : s.1 = 0
      · have hs_eq : s = ⟨0, by have := G.hk; omega⟩ := Fin.ext hs0
        rw [hs_eq]
        exact (hyz0 j).1
      · rw [hz_eq j s hs0]
        exact (hyz0 j).2
  · push_neg at hzero
    have hpos_j : ∀ j : Fin (k - 1), 0 < - x * ∏ t ∈ Finset.univ.erase j, y t := by
      intro j
      rw [← heq_y j]
      have hypos : 0 < (y j) ^ (k - 1) := by
        rcases hk1_even with ⟨m, hm⟩
        have h2m : k - 1 = 2 * m := by omega
        rw [h2m, pow_mul]
        exact pow_pos (sq_pos_of_ne_zero (hzero j)) m
      have hz_nn : 0 ≤ (z j) ^ (k - 1) := hk1_even.pow_nonneg _
      have h1 : 0 < (lam - 2) * (y j) ^ (k - 1) := mul_pos (by linarith) hypos
      linarith
    let P : ℝ := - x * ∏ t : Fin (k - 1), y t
    have hPy : ∀ j : Fin (k - 1), 0 < P * y j := by
      intro j
      have hsplit : P * y j = (- x * ∏ t ∈ Finset.univ.erase j, y t) * (y j) ^ 2 := by
        dsimp only [P]
        rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ j)]
        ring
      rw [hsplit]
      exact mul_pos (hpos_j j) (sq_pos_of_ne_zero (hzero j))
    have hPne : P ≠ 0 := by
      let j0 : Fin (k - 1) := ⟨0, by have := G.hk; omega⟩
      intro hP0
      have := hPy j0
      rw [hP0, zero_mul] at this
      exact lt_irrefl 0 this
    have hprod_pos : 0 < ∏ j : Fin (k - 1), y j := by
      rcases lt_or_gt_of_ne hPne with hPneg | hPpos
      · have hyneg : ∀ j : Fin (k - 1), y j < 0 := fun j =>
          neg_of_mul_pos_right (hPy j) (le_of_lt hPneg)
        have h1 : ∏ j : Fin (k - 1), y j =
            (-1 : ℝ) ^ (k - 1) * ∏ j : Fin (k - 1), (-y j) := by
          have : (∏ j : Fin (k - 1), (-y j)) = (-1 : ℝ) ^ (k - 1) * ∏ j : Fin (k - 1), y j := by
            simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
          rw [this, ← mul_assoc, ← sq, hk1_even.neg_one_pow]
          ring
        rw [h1, hk1_even.neg_one_pow, one_mul]
        exact Finset.prod_pos fun j _ => neg_pos.mpr (hyneg j)
      · have hypos : ∀ j : Fin (k - 1), 0 < y j := fun j =>
          pos_of_mul_pos_right (hPy j) (le_of_lt hPpos)
        exact Finset.prod_pos fun j _ => hypos j
    have hnn : 0 ≤ (lam - 1) * x ^ (k - 1) := mul_nonneg (by linarith) (hk1_even.pow_nonneg x)
    linarith

theorem prove_claim_9 : claim_9 := by
  intro k n G hodd hpow lam x hpair hne1 e he
  have hcored : G.IsCoredHypergraph := by
    rcases hpow with ⟨V0, E0, add, hE0, hadd, hdisj, hcov, hGedges⟩
    intro e' he'
    rw [hGedges] at he'
    rcases Finset.mem_image.mp he' with ⟨e0, he0, rfl⟩
    have hpos : 0 < (add e0).card := by rw [(hadd e0 he0).2]; have := G.hk; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    refine ⟨v, Finset.mem_union_right e0 hv, ?_⟩
    unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
    have hinc : G.incidentEdges v = {e0 ∪ add e0} := by
      ext e''
      simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hGedges, Finset.mem_image,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨e1, he1, rfl⟩, hmem⟩
        rcases Finset.mem_union.mp hmem with hv1 | hv1
        · exact absurd ((hE0 e1 he1).1 hv1) (Finset.disjoint_left.mp (hadd e0 he0).1 hv)
        · by_cases heq : e1 = e0
          · rw [heq]
          · exact absurd hv1 (Finset.disjoint_left.mp (hdisj e0 he0 e1 he1 (Ne.symm heq)) hv)
      · rintro rfl
        exact ⟨⟨e0, he0, rfl⟩, Finset.mem_union_right e0 hv⟩
    rw [hinc, Finset.card_singleton]
  have hdeg_ge1 : ∀ v ∈ e, 1 ≤ G.degree v := fun v hv =>
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
  constructor
  · intro i hie honly s hse hcs hxs
    have hsi : s ≠ i := by
      intro h; subst h
      have hi_inter : G.IsIntersectionalVertex s := (honly s hse).mpr rfl
      unfold KUniformHypergraph.IsIntersectionalVertex at hi_inter
      unfold KUniformHypergraph.IsCoredVertex at hcs
      omega
    have hother : ∀ t ∈ (e.erase s).erase i, x t = x s := by
      intro t ht
      have hti := (Finset.mem_erase.mp ht).1
      have hte := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
      have hct : G.IsCoredVertex t := by
        have hnot : ¬ G.IsIntersectionalVertex t := fun h => hti ((honly t hte).mp h)
        have hge := hdeg_ge1 t hte
        unfold KUniformHypergraph.IsIntersectionalVertex at hnot
        unfold KUniformHypergraph.IsCoredVertex
        omega
      exact (prove_claim_1 G hcored lam x hpair hne1 e he t hte s hse hct hcs).2 hodd
    have eqs := cored_eq_laplacian G hpair he hse hcs
    have hi_mem : i ∈ e.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsi, hie⟩
    rw [← Finset.mul_prod_erase (e.erase s) x hi_mem, Finset.prod_congr rfl hother,
      Finset.prod_const] at eqs
    have hcard : ((e.erase s).erase i).card = k - 2 := by
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem hse, G.uniform e he]
      have := G.hk; omega
    rw [hcard] at eqs
    have hk_split : k - 1 = (k - 2) + 1 := by have := G.hk; omega
    rw [hk_split, pow_succ] at eqs
    have hpow_ne : (x s) ^ (k - 2) ≠ 0 := pow_ne_zero (k - 2) hxs
    have hlin : ((1 - lam) * x s - x i) * (x s) ^ (k - 2) = 0 := by linarith
    have := (mul_eq_zero.mp hlin).resolve_right hpow_ne
    linarith
  · intro i hie j hje hij htwo s hse hcs hxs
    have hsi : s ≠ i := by
      intro h; subst h
      have hi_inter : G.IsIntersectionalVertex s := (htwo s hse).mpr (Or.inl rfl)
      unfold KUniformHypergraph.IsIntersectionalVertex at hi_inter
      unfold KUniformHypergraph.IsCoredVertex at hcs
      omega
    have hsj : s ≠ j := by
      intro h; subst h
      have hj_inter : G.IsIntersectionalVertex s := (htwo s hse).mpr (Or.inr rfl)
      unfold KUniformHypergraph.IsIntersectionalVertex at hj_inter
      unfold KUniformHypergraph.IsCoredVertex at hcs
      omega
    have hother : ∀ t ∈ ((e.erase s).erase i).erase j, x t = x s := by
      intro t ht
      have htj := (Finset.mem_erase.mp ht).1
      have hti := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have hte := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).2
      have hct : G.IsCoredVertex t := by
        have hnot : ¬ G.IsIntersectionalVertex t := fun h => by
          rcases (htwo t hte).mp h with rfl | rfl
          · exact hti rfl
          · exact htj rfl
        have hge := hdeg_ge1 t hte
        unfold KUniformHypergraph.IsIntersectionalVertex at hnot
        unfold KUniformHypergraph.IsCoredVertex
        omega
      exact (prove_claim_1 G hcored lam x hpair hne1 e he t hte s hse hct hcs).2 hodd
    have eqs := cored_eq_laplacian G hpair he hse hcs
    have hi_mem : i ∈ e.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsi, hie⟩
    have hj_mem : j ∈ (e.erase s).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_erase.mpr ⟨Ne.symm hsj, hje⟩⟩
    rw [← Finset.mul_prod_erase (e.erase s) x hi_mem,
      ← Finset.mul_prod_erase ((e.erase s).erase i) x hj_mem,
      Finset.prod_congr rfl hother, Finset.prod_const] at eqs
    have hcard : (((e.erase s).erase i).erase j).card = k - 3 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem hi_mem,
        Finset.card_erase_of_mem hse, G.uniform e he]
      have := G.hk; omega
    rw [hcard] at eqs
    have hk_split : k - 1 = (k - 3) + 2 := by have := G.hk; omega
    rw [hk_split, pow_add] at eqs
    have hpow_ne : (x s) ^ (k - 3) ≠ 0 := pow_ne_zero (k - 3) hxs
    have hlin : (x i * x j - (1 - lam) * (x s) ^ 2) * (x s) ^ (k - 3) = 0 := by linarith
    have := (mul_eq_zero.mp hlin).resolve_right hpow_ne
    linarith

theorem prove_claim_10 : claim_10 := by
  intro k n G hodd hpow lam x hpair hlam e he
  have h9 := prove_claim_9 G hodd hpow lam x hpair (ne_of_gt hlam) e he
  constructor
  · intro i hie honly s hse hcs hxs
    have eq1 := h9.1 i hie honly s hse hcs hxs
    rw [← eq1]
    have : (1 - lam) * x s * x s = (1 - lam) * (x s) ^ 2 := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hxs)
  · intro i hie j hje hij htwo s hse hcs hxs
    have eq2 := h9.2 i hie j hje hij htwo s hse hcs hxs
    rw [eq2]
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hxs)

private theorem hyperpath_isCored {k n : ℕ} (G : KUniformHypergraph k n) (s : ℕ)
    (hpath : G.IsHyperpath s) : G.IsCoredHypergraph := by
  rcases hpath with ⟨hs, f, hE⟩
  intro e he
  rw [hE] at he
  rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
  let j1 : Fin k := ⟨1, by have := G.hk; omega⟩
  let v := f ⟨r.1 * (k - 1) + 1, hp_idx_lt G.hk r.2 (by have := G.hk; omega)⟩
  refine ⟨v, Finset.mem_image_of_mem _ (Finset.mem_univ j1), ?_⟩
  unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
  have hinc : G.incidentEdges v =
      {Finset.univ.image (fun j : Fin k =>
        f ⟨r.1 * (k - 1) + j.1, hp_idx_lt G.hk r.2 j.2⟩)} := by
    ext e'
    simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨r', rfl⟩, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
      have hval : r'.1 * (k - 1) + j'.1 = r.1 * (k - 1) + 1 := by
        simpa [v] using congrArg Fin.val (f.injective hj')
      have hr : r' = r := by
        apply Fin.ext
        have hj'lt := j'.2
        have hk := G.hk
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (r'.1 + 1) * (k - 1) ≤ r.1 * (k - 1) := Nat.mul_le_mul_right _ hlt
          have h2 : r'.1 * (k - 1) + (k - 1) = (r'.1 + 1) * (k - 1) := by ring
          omega
        · have h1 : (r.1 + 1) * (k - 1) ≤ r'.1 * (k - 1) := Nat.mul_le_mul_right _ hgt
          have h2 : r.1 * (k - 1) + (k - 1) = (r.1 + 1) * (k - 1) := by ring
          omega
      rw [hr]
    · rintro rfl
      exact ⟨⟨r, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j1)⟩
  rw [hinc, Finset.card_singleton]

theorem prove_claim_22 : claim_22 := by
  intro k n G s _ hpath
  exact prove_claim_21 G (hyperpath_isCored G s hpath)

private theorem hypercycle_isCored {k n : ℕ} (G : KUniformHypergraph k n) (s : ℕ)
    (hcyc : G.IsHypercycle s) : G.IsCoredHypergraph := by
  rcases hcyc with ⟨hs, f, hE⟩
  intro e he
  rw [hE] at he
  rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
  let j1 : Fin (k - 1) := ⟨1, by have := G.hk; omega⟩
  let v := f (r, j1)
  refine ⟨v, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j1)), ?_⟩
  unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
  have hinc : G.incidentEdges v =
      {insert (f (⟨(r.1 + 1) % s, Nat.mod_lt _ hs⟩, ⟨0, by have := G.hk; omega⟩))
        (Finset.univ.image (fun j : Fin (k - 1) => f (r, j)))} := by
    ext e'
    simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨⟨r', rfl⟩, hmem⟩
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h1 | ⟨j', hj'⟩
      · have := congrArg (fun p : Fin s × Fin (k - 1) => p.2.1) (f.injective h1)
        simp [v, j1] at this
      · have hr : r' = r := congrArg Prod.fst (f.injective hj')
        rw [hr]
    · rintro rfl
      refine ⟨⟨r, rfl⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨j1, rfl⟩
  rw [hinc, Finset.card_singleton]

theorem prove_claim_24 : claim_24 := by
  intro k n G s _ hcyc
  exact prove_claim_21 G (hypercycle_isCored G s hcyc)

-- ============================================================================
-- Part 5: Propositions 4.1, 4.2, and 4.3 (claims 11, 12, 13, 14)
-- ============================================================================

private theorem alt_sum_telescope {m : ℕ} (a c : ℕ → ℝ)
    (heq : ∀ s < m, a s = - c s - c (s + 1))
    (hbdry : c 0 = (-1 : ℝ) ^ m * c m) :
    ∑ s ∈ Finset.range m, (-1 : ℝ) ^ s * a s = 0 := by
  have hterm : ∀ s ∈ Finset.range m,
      (-1 : ℝ) ^ s * a s = - ((-1 : ℝ) ^ s * c s - (-1 : ℝ) ^ (s + 1) * c (s + 1)) := by
    intro s hs
    rw [heq s (Finset.mem_range.mp hs), pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    Finset.sum_range_sub' (fun s => (-1 : ℝ) ^ s * c s) m]
  simp only [pow_zero, one_mul, hbdry, sub_self, neg_zero]

private theorem alt_sum_ne_zero {m : ℕ} (hm : 0 < m) (a y : ℕ → ℝ)
    (hy0 : y 0 ≠ 0)
    (halt : ∀ s, s + 1 < m → y s * y (s + 1) < 0)
    (hsgn : ∀ s < m, 0 < a s * y s) :
    ∑ s ∈ Finset.range m, (-1 : ℝ) ^ s * a s ≠ 0 := by
  have hysign : ∀ s < m, 0 < (-1 : ℝ) ^ s * y s * y 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      exact mul_self_pos.mpr hy0
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hne : y s ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_mul] at hprev
        exact lt_irrefl 0 hprev
      have hstep := halt s hs
      have hprod_pos : 0 < (-(y s * y (s + 1))) * ((-1 : ℝ) ^ s * y s * y 0) :=
        mul_pos (neg_pos.mpr hstep) hprev
      have hrew : (-(y s * y (s + 1))) * ((-1 : ℝ) ^ s * y s * y 0) =
          ((-1 : ℝ) ^ (s + 1) * y (s + 1) * y 0) * (y s) ^ 2 := by
        rw [pow_succ]; ring
      rw [hrew] at hprod_pos
      exact pos_of_mul_pos_left hprod_pos (sq_nonneg (y s))
  have hterm_pos : ∀ s ∈ Finset.range m, 0 < ((-1 : ℝ) ^ s * a s) * y 0 := by
    intro s hs
    have hsm := Finset.mem_range.mp hs
    have h1 := hsgn s hsm
    have h2 := hysign s hsm
    have hne : y s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact lt_irrefl 0 h1
    have hprod : 0 < (a s * y s) * ((-1 : ℝ) ^ s * y s * y 0) := mul_pos h1 h2
    have hrew : (a s * y s) * ((-1 : ℝ) ^ s * y s * y 0) =
        (((-1 : ℝ) ^ s * a s) * y 0) * (y s) ^ 2 := by ring
    rw [hrew] at hprod
    exact pos_of_mul_pos_left hprod (sq_nonneg (y s))
  have hsum_pos : 0 < (∑ s ∈ Finset.range m, (-1 : ℝ) ^ s * a s) * y 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_pos hterm_pos (Finset.nonempty_range_iff.mpr (by omega))
  intro h0
  rw [h0, zero_mul] at hsum_pos
  exact lt_irrefl 0 hsum_pos

-- Helpers for Hypercycle

private def hcEdge {k n d : ℕ} (hk : 3 ≤ k) (hd : 0 < d) (f : Fin d × Fin (k - 1) ≃ Fin n)
    (r : Fin d) : Finset (Fin n) :=
  insert (f (⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩))
    (Finset.univ.image (fun j : Fin (k - 1) => f (r, j)))

private theorem hc_mem_edge_iff {k n d : ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (f : Fin d × Fin (k - 1) ≃ Fin n) (r : Fin d) (p : Fin d × Fin (k - 1)) :
    f p ∈ hcEdge hk hd f r ↔
      (p.1.1 = (r.1 + 1) % d ∧ p.2.1 = 0) ∨ p.1 = r := by
  simp only [hcEdge, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Equiv.apply_eq_iff_eq]
  constructor
  · rintro (h1 | ⟨j, h2⟩)
    · left
      exact ⟨congrArg (fun q : Fin d × Fin (k - 1) => q.1.1) h1,
             congrArg (fun q : Fin d × Fin (k - 1) => q.2.1) h1⟩
    · right; exact (congrArg Prod.fst h2).symm
  · rintro (⟨h1, h2⟩ | h1)
    · left; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · right; exact ⟨p.2, Prod.ext h1.symm rfl⟩

private theorem hc_edge_inj {k n d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d)
    (f : Fin d × Fin (k - 1) ≃ Fin n) :
    Function.Injective (hcEdge hk (by omega : 0 < d) f) := by
  intro r1 r2 h
  have hmem : f (r1, ⟨1, by omega⟩) ∈ hcEdge hk (by omega) f r2 := by
    rw [← h, hc_mem_edge_iff]
    exact Or.inr rfl
  rw [hc_mem_edge_iff] at hmem
  rcases hmem with ⟨_, h0⟩ | heq
  · simp at h0
  · exact heq

private theorem hc_incident_inter {k n d : ℕ} (G : KUniformHypergraph k n) (hd : 2 ≤ d)
    (f : Fin d × Fin (k - 1) ≃ Fin n)
    (hE : G.edges = Finset.univ.image (hcEdge G.hk (by omega : 0 < d) f)) (r : Fin d) :
    G.incidentEdges (f (r, ⟨0, by have := G.hk; omega⟩)) =
      {hcEdge G.hk (by omega) f ⟨(r.1 + d - 1) % d, Nat.mod_lt _ (by omega)⟩,
       hcEdge G.hk (by omega) f r} := by
  let rprev : Fin d := ⟨(r.1 + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : (rprev.1 + 1) % d = r.1 := by
    dsimp only [rprev]
    have hr := r.2
    by_cases h0 : r.1 = 0
    · rw [h0]; simp only [zero_add]
      have : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have : (r.1 + d - 1) % d = r.1 - 1 := by
        have h1 : r.1 + d - 1 = (r.1 - 1) + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hr]
  ext e
  simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨r', rfl⟩, hmem⟩
    rw [hc_mem_edge_iff] at hmem
    dsimp only at hmem
    rcases hmem with ⟨hsucc, _⟩ | heq
    · left
      congr 1
      apply Fin.ext
      dsimp only [rprev]
      have hr := r.2
      have hr' := r'.2
      by_cases h1 : r'.1 + 1 < d
      · rw [Nat.mod_eq_of_lt h1] at hsucc
        have : r.1 + d - 1 = r'.1 + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr']
      · have hr'last : r'.1 = d - 1 := by omega
        rw [hr'last, Nat.sub_add_cancel (by omega), Nat.mod_self] at hsucc
        rw [hsucc, zero_add, Nat.mod_eq_of_lt (by omega), hr'last]
    · right; rw [heq]
  · rintro (rfl | rfl)
    · exact ⟨⟨rprev, rfl⟩, (hc_mem_edge_iff G.hk (by omega) f rprev _).mpr (Or.inl ⟨hprev_succ.symm, rfl⟩)⟩
    · exact ⟨⟨r, rfl⟩, (hc_mem_edge_iff G.hk (by omega) f r _).mpr (Or.inr rfl)⟩

private theorem hc_incident_cored {k n d : ℕ} (G : KUniformHypergraph k n) (hd : 2 ≤ d)
    (f : Fin d × Fin (k - 1) ≃ Fin n)
    (hE : G.edges = Finset.univ.image (hcEdge G.hk (by omega : 0 < d) f))
    (r : Fin d) (j : Fin (k - 1)) (hj : j.1 ≠ 0) :
    G.incidentEdges (f (r, j)) = {hcEdge G.hk (by omega) f r} := by
  ext e
  simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨r', rfl⟩, hmem⟩
    rw [hc_mem_edge_iff] at hmem
    dsimp only at hmem
    rcases hmem with ⟨_, h0⟩ | heq
    · exact absurd h0 hj
    · rw [heq]
  · rintro rfl
    exact ⟨⟨r, rfl⟩, (hc_mem_edge_iff G.hk (by omega) f r _).mpr (Or.inr rfl)⟩

private theorem hc_prod_erase_inter_left {k n d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d)
    (f : Fin d × Fin (k - 1) ≃ Fin n) (w : Fin n → ℝ) (r : Fin d)
    (hconst : ∀ j : Fin (k - 1), j.1 ≠ 0 → w (f (r, j)) = w (f (r, ⟨1, by omega⟩))) :
    ∏ v ∈ (hcEdge hk (by omega) f r).erase (f (r, ⟨0, by omega⟩)), w v =
      w (f (⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)) *
      (w (f (r, ⟨1, by omega⟩))) ^ (k - 2) := by
  let vnext := f (⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)
  let v0 := f (r, ⟨0, by omega⟩)
  have hne : vnext ≠ v0 := by
    intro h
    have h1 := congrArg (fun p : Fin d × Fin (k - 1) => p.1.1) (f.injective h)
    dsimp only at h1
    have hr := r.2
    by_cases hlt : r.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : r.1 = d - 1 := by omega
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1
      omega
  have hvnext_mem : vnext ∈ (hcEdge hk (by omega) f r).erase v0 :=
    Finset.mem_erase.mpr ⟨hne, (hc_mem_edge_iff hk (by omega) f r _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  rw [← Finset.mul_prod_erase _ w hvnext_mem]
  congr 1
  have hrest : ∀ v ∈ ((hcEdge hk (by omega) f r).erase v0).erase vnext,
      w v = w (f (r, ⟨1, by omega⟩)) := by
    intro v hv
    have hv_ne1 := (Finset.mem_erase.mp hv).1
    have hv_ne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hv_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
    rw [hveq] at hv_ne1 hv_ne0 hv_mem ⊢
    rw [hc_mem_edge_iff] at hv_mem
    rcases hv_mem with ⟨h1, h2⟩ | h1
    · exfalso; apply hv_ne1; congr 1; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · have hj0 : (f.symm v).2.1 ≠ 0 := by
        intro h0; apply hv_ne0; congr 1; exact Prod.ext h1 (Fin.ext h0)
      have hpair : f.symm v = (r, (f.symm v).2) := Prod.ext h1 rfl
      rw [hpair]
      exact hconst _ hj0
  rw [Finset.prod_congr rfl hrest, Finset.prod_const]
  have hcard : (((hcEdge hk (by omega) f r).erase v0).erase vnext).card = k - 2 := by
    have hce : (hcEdge hk (by omega) f r).card = k := by
      unfold hcEdge
      have hnot : vnext ∉ Finset.univ.image (fun j : Fin (k - 1) => f (r, j)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have h1 := congrArg (fun p : Fin d × Fin (k - 1) => p.1.1) (f.injective hj)
        dsimp only [vnext] at h1
        have hr := r.2
        by_cases hlt : r.1 + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have : r.1 = d - 1 := by omega
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1; omega
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd (f.injective hab)),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.card_erase_of_mem hvnext_mem,
      Finset.card_erase_of_mem ((hc_mem_edge_iff hk (by omega) f r _).mpr (Or.inr rfl)), hce]
    omega
  rw [hcard]

private theorem hc_prod_erase_inter_right {k n d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d)
    (f : Fin d × Fin (k - 1) ≃ Fin n) (w : Fin n → ℝ) (r : Fin d)
    (hconst : ∀ j : Fin (k - 1), j.1 ≠ 0 → w (f (r, j)) = w (f (r, ⟨1, by omega⟩))) :
    ∏ v ∈ (hcEdge hk (by omega) f r).erase
        (f (⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)), w v =
      w (f (r, ⟨0, by omega⟩)) * (w (f (r, ⟨1, by omega⟩))) ^ (k - 2) := by
  let vnext := f (⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)
  let v0 := f (r, ⟨0, by omega⟩)
  have hne : v0 ≠ vnext := by
    intro h
    have h1 := congrArg (fun p : Fin d × Fin (k - 1) => p.1.1) (f.injective h)
    dsimp only at h1
    have hr := r.2
    by_cases hlt : r.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : r.1 = d - 1 := by omega
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1; omega
  have hv0_mem : v0 ∈ (hcEdge hk (by omega) f r).erase vnext :=
    Finset.mem_erase.mpr ⟨hne, (hc_mem_edge_iff hk (by omega) f r _).mpr (Or.inr rfl)⟩
  rw [← Finset.mul_prod_erase _ w hv0_mem]
  congr 1
  have hrest : ∀ v ∈ ((hcEdge hk (by omega) f r).erase vnext).erase v0,
      w v = w (f (r, ⟨1, by omega⟩)) := by
    intro v hv
    have hv_ne0 := (Finset.mem_erase.mp hv).1
    have hv_ne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hv_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
    rw [hveq] at hv_ne0 hv_ne1 hv_mem ⊢
    rw [hc_mem_edge_iff] at hv_mem
    rcases hv_mem with ⟨h1, h2⟩ | h1
    · exfalso; apply hv_ne1; congr 1; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · have hj0 : (f.symm v).2.1 ≠ 0 := by
        intro h0; apply hv_ne0; congr 1; exact Prod.ext h1 (Fin.ext h0)
      have hpair : f.symm v = (r, (f.symm v).2) := Prod.ext h1 rfl
      rw [hpair]
      exact hconst _ hj0
  rw [Finset.prod_congr rfl hrest, Finset.prod_const]
  have hcard : (((hcEdge hk (by omega) f r).erase vnext).erase v0).card = k - 2 := by
    have hce : (hcEdge hk (by omega) f r).card = k := by
      unfold hcEdge
      have hnot : vnext ∉ Finset.univ.image (fun j : Fin (k - 1) => f (r, j)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have h1 := congrArg (fun p : Fin d × Fin (k - 1) => p.1.1) (f.injective hj)
        dsimp only [vnext] at h1
        have hr := r.2
        by_cases hlt : r.1 + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have : r.1 = d - 1 := by omega
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1; omega
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd (f.injective hab)),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.card_erase_of_mem hv0_mem,
      Finset.card_erase_of_mem ((hc_mem_edge_iff hk (by omega) f r _).mpr (Or.inl ⟨rfl, rfl⟩)), hce]
    omega
  rw [hcard]

private theorem hc_prod_erase_cored {k n d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d)
    (f : Fin d × Fin (k - 1) ≃ Fin n) (w : Fin n → ℝ) (r : Fin d)
    (j : Fin (k - 1)) (hj : j.1 ≠ 0)
    (hconst : ∀ j' : Fin (k - 1), j'.1 ≠ 0 → w (f (r, j')) = w (f (r, ⟨1, by omega⟩))) :
    ∏ v ∈ (hcEdge hk (by omega) f r).erase (f (r, j)), w v =
      w (f (r, ⟨0, by omega⟩)) *
      w (f (⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)) *
      (w (f (r, ⟨1, by omega⟩))) ^ (k - 3) := by
  let vnext := f (⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)
  let v0 := f (r, ⟨0, by omega⟩)
  let vj := f (r, j)
  have hne0j : v0 ≠ vj := by
    intro h; exact hj (congrArg (fun p : Fin d × Fin (k - 1) => p.2.1) (f.injective h)).symm
  have hne1j : vnext ≠ vj := by
    intro h; exact hj (congrArg (fun p : Fin d × Fin (k - 1) => p.2.1) (f.injective h)).symm
  have hne10 : vnext ≠ v0 := by
    intro h
    have h1 := congrArg (fun p : Fin d × Fin (k - 1) => p.1.1) (f.injective h)
    dsimp only at h1
    have hr := r.2
    by_cases hlt : r.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : r.1 = d - 1 := by omega
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1; omega
  have hv0_mem : v0 ∈ (hcEdge hk (by omega) f r).erase vj :=
    Finset.mem_erase.mpr ⟨hne0j, (hc_mem_edge_iff hk (by omega) f r _).mpr (Or.inr rfl)⟩
  have hv1_mem : vnext ∈ ((hcEdge hk (by omega) f r).erase vj).erase v0 :=
    Finset.mem_erase.mpr ⟨hne10, Finset.mem_erase.mpr ⟨hne1j,
      (hc_mem_edge_iff hk (by omega) f r _).mpr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  rw [← Finset.mul_prod_erase _ w hv0_mem, ← Finset.mul_prod_erase _ w hv1_mem, ← mul_assoc]
  congr 1
  have hrest : ∀ v ∈ (((hcEdge hk (by omega) f r).erase vj).erase v0).erase vnext,
      w v = w (f (r, ⟨1, by omega⟩)) := by
    intro v hv
    have hv_ne1 := (Finset.mem_erase.mp hv).1
    have hv_ne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hv_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
    have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
    rw [hveq] at hv_ne1 hv_ne0 hv_mem ⊢
    rw [hc_mem_edge_iff] at hv_mem
    rcases hv_mem with ⟨h1, h2⟩ | h1
    · exfalso; apply hv_ne1; congr 1; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · have hj0 : (f.symm v).2.1 ≠ 0 := by
        intro h0; apply hv_ne0; congr 1; exact Prod.ext h1 (Fin.ext h0)
      have hpair : f.symm v = (r, (f.symm v).2) := Prod.ext h1 rfl
      rw [hpair]
      exact hconst _ hj0
  rw [Finset.prod_congr rfl hrest, Finset.prod_const]
  have hcard : ((((hcEdge hk (by omega) f r).erase vj).erase v0).erase vnext).card = k - 3 := by
    have hce : (hcEdge hk (by omega) f r).card = k := by
      unfold hcEdge
      have hnot : vnext ∉ Finset.univ.image (fun j' : Fin (k - 1) => f (r, j')) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j' hj'
        have h1 := congrArg (fun p : Fin d × Fin (k - 1) => p.1.1) (f.injective hj')
        dsimp only [vnext] at h1
        have hr := r.2
        by_cases hlt : r.1 + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have : r.1 = d - 1 := by omega
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1; omega
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd (f.injective hab)),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.card_erase_of_mem hv1_mem, Finset.card_erase_of_mem hv0_mem,
      Finset.card_erase_of_mem ((hc_mem_edge_iff hk (by omega) f r _).mpr (Or.inr rfl)), hce]
    omega
  rw [hcard]

theorem prove_claim_11 : claim_11 := by
  intro k n G d hodd hd hcyc
  have hcored := hypercycle_isCored G d hcyc
  rcases hcyc with ⟨hd0, f, hE⟩
  have hge2 : (2 : ℝ) ≤ largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) := by
    let r0 : Fin d := ⟨0, hd0⟩
    let v0 := f (r0, ⟨0, by have := G.hk; omega⟩)
    have hne_prev : (⟨(r0.1 + d - 1) % d, Nat.mod_lt _ hd0⟩ : Fin d) ≠ r0 := by
      intro h
      have hval := congrArg Fin.val h
      simp only [r0, zero_add] at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
    have hdeg : G.degree v0 = 2 := by
      unfold KUniformHypergraph.degree
      rw [hc_incident_inter G hd f hE r0, Finset.card_pair (fun h => hne_prev (hc_edge_inj G.hk hd f h))]
    have hev := heigenvalue_degree_laplacian G v0
    rw [hdeg, Nat.cast_ofNat] at hev
    exact le_largestHEigenvalue_laplacian G hev
  apply le_antisymm _ hge2
  apply largestHEigenvalue_le_laplacian
  intro lam ⟨w, hw⟩
  by_contra hgt
  push_neg at hgt
  have hne1 : lam ≠ 1 := by linarith
  have hk1_even : Even (k - 1) := by
    rcases hodd with ⟨m, hm⟩; have := G.hk; exact ⟨m, by omega⟩
  let y : ℕ → ℝ := fun s => w (f (⟨s % d, Nat.mod_lt _ hd0⟩, ⟨0, by have := G.hk; omega⟩))
  let x : ℕ → ℝ := fun s => w (f (⟨s % d, Nat.mod_lt _ hd0⟩, ⟨1, by have := G.hk; omega⟩))
  have hx_const : ∀ (r : Fin d) (j : Fin (k - 1)), j.1 ≠ 0 →
      w (f (r, j)) = w (f (r, ⟨1, by have := G.hk; omega⟩)) := by
    intro r j hj
    have hmemE : hcEdge G.hk hd0 f r ∈ G.edges := by
      rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hcj : G.IsCoredVertex (f (r, j)) := by
      unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
      rw [hc_incident_cored G hd f hE r j hj, Finset.card_singleton]
    have hc1 : G.IsCoredVertex (f (r, ⟨1, by have := G.hk; omega⟩)) := by
      unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
      rw [hc_incident_cored G hd f hE r ⟨1, by have := G.hk; omega⟩ (by simp), Finset.card_singleton]
    exact (prove_claim_1 G hcored lam w hw hne1 _ hmemE
      _ ((hc_mem_edge_iff G.hk hd0 f r _).mpr (Or.inr rfl))
      _ ((hc_mem_edge_iff G.hk hd0 f r _).mpr (Or.inr rfl)) hcj hc1).2 hodd
  have hweq := (isHEigenpair_laplacian_iff G lam w).mp hw
  have hsign_edge : ∀ s : ℕ, x s ≠ 0 → y s * y (s + 1) < 0 := by
    intro s hxs
    let r : Fin d := ⟨s % d, Nat.mod_lt _ hd0⟩
    have heq := hweq.2 (f (r, ⟨1, by have := G.hk; omega⟩))
    have hinc := hc_incident_cored G hd f hE r ⟨1, by have := G.hk; omega⟩ (by simp)
    have hdeg : G.degree (f (r, ⟨1, by have := G.hk; omega⟩)) = 1 := by
      unfold KUniformHypergraph.degree; rw [hinc, Finset.card_singleton]
    rw [hdeg, hinc, Finset.sum_singleton, Nat.cast_one,
      hc_prod_erase_cored G.hk hd f w r ⟨1, by have := G.hk; omega⟩ (by simp) (hx_const r)] at heq
    have hmod : (r.1 + 1) % d = (s + 1) % d := by
      dsimp only [r]; rw [Nat.mod_add_mod]
    have hys : w (f (r, ⟨0, by have := G.hk; omega⟩)) = y s := rfl
    have hys1 : w (f (⟨(r.1 + 1) % d, Nat.mod_lt _ hd0⟩, ⟨0, by have := G.hk; omega⟩)) = y (s + 1) := by
      simp only [y, hmod]
    have hxs_eq : w (f (r, ⟨1, by have := G.hk; omega⟩)) = x s := rfl
    rw [hys, hys1, hxs_eq] at heq
    have hk_split : k - 1 = (k - 3) + 2 := by have := G.hk; omega
    rw [hk_split, pow_add] at heq
    have hpow_ne : (x s) ^ (k - 3) ≠ 0 := pow_ne_zero (k - 3) hxs
    have hlin : (y s * y (s + 1) + (lam - 1) * (x s) ^ 2) * (x s) ^ (k - 3) = 0 := by linarith
    have hxy : y s * y (s + 1) = - (lam - 1) * (x s) ^ 2 := by
      have := (mul_eq_zero.mp hlin).resolve_right hpow_ne
      linarith
    rw [hxy]
    have hpos : 0 < (lam - 1) * (x s) ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hxs)
    linarith
  have hvertex_eq : ∀ s : ℕ,
      (lam - 2) * (y (s + 1)) ^ k =
        - ((x s) ^ (k - 2) * y s * y (s + 1)) - ((x (s + 1)) ^ (k - 2) * y (s + 1) * y (s + 2)) := by
    intro s
    let r : Fin d := ⟨(s + 1) % d, Nat.mod_lt _ hd0⟩
    let rprev : Fin d := ⟨(r.1 + d - 1) % d, Nat.mod_lt _ hd0⟩
    have hrprev_eq : rprev = ⟨s % d, Nat.mod_lt _ hd0⟩ := by
      apply Fin.ext
      dsimp only [rprev, r]
      have hlt := Nat.mod_lt s hd0
      by_cases hlast : s % d + 1 < d
      · have hs1 : (s + 1) % d = s % d + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt hlast]
        rw [hs1]
        have hrew : s % d + 1 + d - 1 = s % d + d := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      · have hs_last : s % d = d - 1 := by omega
        have hs1 : (s + 1) % d = 0 := by
          rw [Nat.add_mod, hs_last, Nat.mod_eq_of_lt (by omega : 1 < d),
            Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hs1, zero_add, Nat.mod_eq_of_lt (by omega), hs_last]
    have hne_prev : rprev ≠ r := by
      intro h
      have hval := congrArg Fin.val h
      rw [hrprev_eq] at hval
      dsimp only [r] at hval
      have hlt := Nat.mod_lt s hd0
      by_cases hlast : s % d + 1 < d
      · have : (s + 1) % d = s % d + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt hlast]
        rw [this] at hval; omega
      · have hs_last : s % d = d - 1 := by omega
        have : (s + 1) % d = 0 := by
          rw [Nat.add_mod, hs_last, Nat.mod_eq_of_lt (by omega : 1 < d),
            Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [this, hs_last] at hval; omega
    have heq := hweq.2 (f (r, ⟨0, by have := G.hk; omega⟩))
    have hinc := hc_incident_inter G hd f hE r
    have hdeg : G.degree (f (r, ⟨0, by have := G.hk; omega⟩)) = 2 := by
      unfold KUniformHypergraph.degree
      rw [hinc, Finset.card_pair (fun h => hne_prev (hc_edge_inj G.hk hd f h))]
    rw [hdeg, hinc, Finset.sum_pair (fun h => hne_prev (hc_edge_inj G.hk hd f h))] at heq
    have hprev_succ : (⟨(rprev.1 + 1) % d, Nat.mod_lt _ hd0⟩ : Fin d) = r := by
      apply Fin.ext; rw [hrprev_eq]; dsimp only [r]; exact Nat.mod_add_mod _ _ _
    have hterm1 : ∏ v ∈ (hcEdge G.hk hd0 f rprev).erase (f (r, ⟨0, by have := G.hk; omega⟩)), w v =
        y s * (x s) ^ (k - 2) := by
      rw [← hprev_succ, hc_prod_erase_inter_right G.hk hd f w rprev (hx_const rprev), hrprev_eq]
    have hterm2 : ∏ v ∈ (hcEdge G.hk hd0 f r).erase (f (r, ⟨0, by have := G.hk; omega⟩)), w v =
        y (s + 2) * (x (s + 1)) ^ (k - 2) := by
      rw [hc_prod_erase_inter_left G.hk hd f w r (hx_const r)]
      have hmod2 : (r.1 + 1) % d = (s + 2) % d := by
        dsimp only [r]; rw [Nat.mod_add_mod]
      simp only [y, x, r, hmod2]
    rw [hterm1, hterm2] at heq
    have hyr : w (f (r, ⟨0, by have := G.hk; omega⟩)) = y (s + 1) := rfl
    rw [hyr] at heq
    push_cast at heq
    have hk_pow : (y (s + 1)) ^ k = y (s + 1) * (y (s + 1)) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by have := G.hk; omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    rw [hk_pow]
    have hmul := congrArg (fun t => y (s + 1) * t) heq
    linarith
  by_cases hall_zero : ∀ s : ℕ, x s = 0
  · apply hweq.1
    funext v
    have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
    rw [hveq]
    rcases hpair : f.symm v with ⟨r, j⟩
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by have := G.hk; omega⟩ := Fin.ext hj0
      rw [hj_eq]
      have heq := hvertex_eq (r.1 + d - 1)
      have hmod : (r.1 + d - 1 + 1) % d = r.1 := by
        have hr := r.2
        have : r.1 + d - 1 + 1 = r.1 + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have hx1 : x (r.1 + d - 1) = 0 := hall_zero _
      have hx2 : x (r.1 + d - 1 + 1) = 0 := hall_zero _
      rw [hx1, hx2, zero_pow (by have := G.hk; omega)] at heq
      simp only [zero_mul, sub_zero, neg_zero] at heq
      have hy0 : y (r.1 + d - 1 + 1) = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left (by linarith))
      simp only [y, hmod] at hy0
      exact hy0
    · rw [hx_const r j hj0]
      have := hall_zero r.1
      simp only [x, Nat.mod_eq_of_lt r.2] at this
      exact this
  · push_neg at hall_zero
    by_cases hall_nz : ∀ s : ℕ, x s ≠ 0
    · by_cases hd_even : Even d
      · have hy0_ne : y 0 ≠ 0 := by
          have h := hsign_edge 0 (hall_nz 0)
          intro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
        let a : ℕ → ℝ := fun s => (lam - 2) * (y s) ^ k
        let c : ℕ → ℝ := fun s => (x (s + d - 1)) ^ (k - 2) * y (s + d - 1) * y s
        have htele : ∑ s ∈ Finset.range d, (-1 : ℝ) ^ s * a s = 0 := by
          refine alt_sum_telescope a c ?_ ?_
          · intro s _
            have h := hvertex_eq (s + d - 1)
            have hmod1 : (s + d - 1 + 1) % d = s % d := by
              have : s + d - 1 + 1 = s + d := by omega
              rw [this, Nat.add_mod_right]
            have hmod2 : (s + d - 1 + 2) % d = (s + 1) % d := by
              have : s + d - 1 + 2 = (s + 1) + d := by omega
              rw [this, Nat.add_mod_right]
            have hy1 : y (s + d - 1 + 1) = y s := by simp only [y, hmod1]
            have hx1 : x (s + d - 1 + 1) = x s := by simp only [x, hmod1]
            have hy2 : y (s + d - 1 + 2) = y (s + 1) := by simp only [y, hmod2]
            have hmod3 : (s + 1 + d - 1) % d = s % d := by
              have : s + 1 + d - 1 = s + d := by omega
              rw [this, Nat.add_mod_right]
            have hx3 : x (s + 1 + d - 1) = x s := by simp only [x, hmod3]
            have hy3 : y (s + 1 + d - 1) = y s := by simp only [y, hmod3]
            dsimp only [a, c]
            rw [hy1, hx1, hy2] at h
            rw [hx3, hy3]
            exact h
          · dsimp only [c]
            rw [hd_even.neg_one_pow, one_mul]
            have hmod1 : (d + d - 1) % d = (0 + d - 1) % d := by
              have : d + d - 1 = (d - 1) + d := by omega
              rw [this, Nat.add_mod_right, zero_add]
            have hmod2 : d % d = 0 % d := by simp
            simp only [x, y, hmod1, hmod2]
        have hne : ∑ s ∈ Finset.range d, (-1 : ℝ) ^ s * a s ≠ 0 := by
          refine alt_sum_ne_zero hd0 a y hy0_ne (fun s _ => hsign_edge s (hall_nz s)) (fun s _ => ?_)
          dsimp only [a]
          have hys_ne : y s ≠ 0 := by
            have h := hsign_edge s (hall_nz s)
            intro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
          have hk_even : Even (k + 1) := by
            rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          have hpow : (lam - 2) * (y s) ^ k * y s = (lam - 2) * (y s) ^ (k + 1) := by
            rw [pow_succ]; ring
          rw [hpow]
          rcases hk_even with ⟨t, ht⟩
          have h2t : k + 1 = 2 * t := by omega
          rw [h2t, pow_mul]
          exact mul_pos (by linarith) (pow_pos (sq_pos_of_ne_zero hys_ne) t)
        exact hne htele
      · have hd_odd : Odd d := Nat.not_even_iff_odd.mp hd_even
        have hprod_neg : ∏ s ∈ Finset.range d, (y s * y (s + 1)) < 0 := by
          have h1 : ∏ s ∈ Finset.range d, (y s * y (s + 1)) =
              (-1 : ℝ) ^ d * ∏ s ∈ Finset.range d, (-(y s * y (s + 1))) := by
            have : ∏ s ∈ Finset.range d, (-(y s * y (s + 1))) =
                (-1 : ℝ) ^ d * ∏ s ∈ Finset.range d, (y s * y (s + 1)) := by
              simp only [Finset.prod_neg, Finset.card_range]
            rw [this, ← mul_assoc, ← sq, hd_odd.neg_one_pow]
            ring
          rw [h1, hd_odd.neg_one_pow]
          have hpos : 0 < ∏ s ∈ Finset.range d, (-(y s * y (s + 1))) :=
            Finset.prod_pos fun s _ => neg_pos.mpr (hsign_edge s (hall_nz s))
          linarith
        have hprod_sq : ∏ s ∈ Finset.range d, (y s * y (s + 1)) =
            (∏ s ∈ Finset.range d, y s) ^ 2 := by
          rw [Finset.prod_mul_distrib, sq]
          congr 1
          have hshift : ∏ s ∈ Finset.range d, y (s + 1) = ∏ s ∈ Finset.range d, y s := by
            obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
            rw [hd']
            conv_lhs => rw [Finset.prod_range_succ]
            conv_rhs => rw [Finset.prod_range_succ']
            have h0 : y (d' + 1) = y 0 := by
              rw [show d' + 1 = d by omega]
              simp only [y, Nat.mod_self, Nat.zero_mod]
            rw [h0]
          exact hshift
        rw [hprod_sq] at hprod_neg
        linarith [sq_nonneg (∏ s ∈ Finset.range d, y s)]
    · push_neg at hall_nz
      rcases hall_nz with ⟨s0, hs0⟩
      rcases hall_zero with ⟨s1, hs1⟩
      -- Find a boundary where x (t) = 0 and x (t + 1) != 0
      have hex_start : ∃ t : ℕ, x t = 0 ∧ x (t + 1) ≠ 0 := by
        have hex_k : ∃ m : ℕ, x (s0 + m) ≠ 0 := by
          refine ⟨(s1 + d - s0 % d) % d, ?_⟩
          have hmod : (s0 + (s1 + d - s0 % d) % d) % d = s1 % d := by
            have hlt := Nat.mod_lt s0 hd0
            rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
              show s0 % d + (s1 + d - s0 % d) = s1 + d by omega, Nat.add_mod_right]
          have hxeq : x (s0 + (s1 + d - s0 % d) % d) = x s1 := by simp only [x, hmod]
          rw [hxeq]
          exact hs1
        let m := Nat.find hex_k
        have hm_nz : x (s0 + m) ≠ 0 := Nat.find_spec hex_k
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, add_zero] at hm_nz
          exact hm_nz hs0
        refine ⟨s0 + (m - 1), ?_, ?_⟩
        · have hmin := Nat.find_min hex_k (by omega : m - 1 < m)
          push_neg at hmin
          exact hmin
        · have : s0 + (m - 1) + 1 = s0 + m := by omega
          rw [this]
          exact hm_nz
      rcases hex_start with ⟨t, ht0, ht1⟩
      -- Find the first m >= 1 such that x (t + 1 + m) = 0
      have hex_end : ∃ m : ℕ, 1 ≤ m ∧ x (t + 1 + m) = 0 := by
        refine ⟨d - 1, by omega, ?_⟩
        have hmod : (t + 1 + (d - 1)) % d = t % d := by
          have : t + 1 + (d - 1) = t + d := by omega
          rw [this, Nat.add_mod_right]
        have hxeq : x (t + 1 + (d - 1)) = x t := by simp only [x, hmod]
        rw [hxeq]
        exact ht0
      let L := Nat.find hex_end
      have hL_spec := Nat.find_spec hex_end
      have hL_ge1 : 1 ≤ L := hL_spec.1
      have hL_zero : x (t + 1 + L) = 0 := hL_spec.2
      have hL_run : ∀ j < L, x (t + 1 + j) ≠ 0 := by
        intro j hj
        by_cases hj0 : j = 0
        · rw [hj0, add_zero]; exact ht1
        · intro h0
          exact Nat.find_min hex_end hj ⟨by omega, h0⟩
      let a : ℕ → ℝ := fun j => (lam - 2) * (y (t + 1 + j)) ^ k
      let c : ℕ → ℝ := fun j =>
        if j = 0 ∨ j = L + 1 then 0
        else (x (t + j)) ^ (k - 2) * y (t + j) * y (t + 1 + j)
      have htele : ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j * a j = 0 := by
        refine alt_sum_telescope a c ?_ ?_
        · intro j hj
          have hv := hvertex_eq (t + j)
          have h1 : t + j + 1 = t + 1 + j := by omega
          have h2 : t + j + 2 = t + 1 + (j + 1) := by omega
          rw [h1, h2] at hv
          dsimp only [a, c]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [true_or, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and,
              false_or, add_zero, zero_add] at hv ⊢
            rw [ht0, zero_pow (by have := G.hk; omega)] at hv
            by_cases hL1 : 1 = L + 1
            · omega
            · simp only [hL1, ↓reduceIte]
              have h3 : t + 1 = t + 1 + 0 := by omega
              have h4 : t + 1 + 1 = t + 1 + 1 := rfl
              simp only [zero_mul, sub_zero, neg_zero] at hv
              linarith
          · by_cases hjL : j = L
            · subst hjL
              have hne1 : L ≠ L + 1 := by omega
              simp only [hj0, hne1, or_self, ↓reduceIte, or_true]
              rw [hL_zero, zero_pow (by have := G.hk; omega)] at hv
              simp only [zero_mul, sub_zero] at hv
              linarith
            · have hne1 : j ≠ L + 1 := by omega
              have hne2 : j + 1 ≠ 0 := by omega
              have hne3 : j + 1 ≠ L + 1 := by omega
              simp only [hj0, hne1, hne2, hne3, or_self, ↓reduceIte]
              have h5 : t + (j + 1) = t + 1 + j := by omega
              rw [h5]
              exact hv
        · simp only [c, true_or, or_true, ↓reduceIte, mul_zero]
      have hy0_ne : y (t + 1 + 0) ≠ 0 := by
        have h := hsign_edge (t + 1) ht1
        intro h0; rw [add_zero] at h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
      have hne : ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j * a j ≠ 0 := by
        refine alt_sum_ne_zero (by omega) a (fun j => y (t + 1 + j)) hy0_ne ?_ ?_
        · intro j hj
          have h := hsign_edge (t + 1 + j) (hL_run j (by omega))
          have h1 : t + 1 + j + 1 = t + 1 + (j + 1) := by omega
          rw [h1] at h
          exact h
        · intro j hj
          dsimp only [a]
          have hynz : y (t + 1 + j) ≠ 0 := by
            by_cases hjL : j < L
            · have h := hsign_edge (t + 1 + j) (hL_run j hjL)
              intro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
            · have hj_eq : j = L := by omega
              subst hj_eq
              have h := hsign_edge (t + 1 + (L - 1)) (hL_run (L - 1) (by omega))
              have h1 : t + 1 + (L - 1) + 1 = t + 1 + L := by omega
              rw [h1] at h
              intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
          have hk_even : Even (k + 1) := by
            rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          have hpow : (lam - 2) * (y (t + 1 + j)) ^ k * y (t + 1 + j) =
              (lam - 2) * (y (t + 1 + j)) ^ (k + 1) := by
            rw [pow_succ]; ring
          rw [hpow]
          rcases hk_even with ⟨m, hm⟩
          have h2m : k + 1 = 2 * m := by omega
          rw [h2m, pow_mul]
          exact mul_pos (by linarith) (pow_pos (sq_pos_of_ne_zero hynz) m)
      exact hne htele

-- Helpers for Hyperpath (Proposition 4.2 / claim_12)

private def hpEdge {k n d : ℕ} (hk : 3 ≤ k) (f : Fin (d * (k - 1) + 1) ≃ Fin n) (r : Fin d) :
    Finset (Fin n) :=
  Finset.univ.image (fun j : Fin k =>
    f ⟨r.1 * (k - 1) + j.1, hp_idx_lt hk r.2 j.2⟩)

private theorem hp_mem_edge_iff {k n d : ℕ} (hk : 3 ≤ k) (f : Fin (d * (k - 1) + 1) ≃ Fin n)
    (r : Fin d) (idx : Fin (d * (k - 1) + 1)) :
    f idx ∈ hpEdge hk f r ↔ r.1 * (k - 1) ≤ idx.1 ∧ idx.1 ≤ r.1 * (k - 1) + (k - 1) := by
  simp only [hpEdge, Finset.mem_image, Finset.mem_univ, true_and, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨j, hj⟩
    have hval := congrArg Fin.val hj
    dsimp only at hval
    have hjlt := j.2
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨idx.1 - r.1 * (k - 1), by omega⟩, Fin.ext (by dsimp only; omega)⟩

private theorem hp_edge_inj {k n d : ℕ} (hk : 3 ≤ k) (f : Fin (d * (k - 1) + 1) ≃ Fin n) :
    Function.Injective (hpEdge hk f) := by
  intro r1 r2 h
  let idx : Fin (d * (k - 1) + 1) := ⟨r1.1 * (k - 1) + 1, hp_idx_lt hk r1.2 (by omega)⟩
  have hmem : f idx ∈ hpEdge hk f r2 := by
    rw [← h, hp_mem_edge_iff]
    dsimp only [idx]; omega
  rw [hp_mem_edge_iff] at hmem
  dsimp only [idx] at hmem
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (r1.1 + 1) * (k - 1) ≤ r2.1 * (k - 1) := Nat.mul_le_mul_right _ hlt
    have h2 : r1.1 * (k - 1) + (k - 1) = (r1.1 + 1) * (k - 1) := by ring
    omega
  · have h1 : (r2.1 + 1) * (k - 1) ≤ r1.1 * (k - 1) := Nat.mul_le_mul_right _ hgt
    have h2 : r2.1 * (k - 1) + (k - 1) = (r2.1 + 1) * (k - 1) := by ring
    omega

private theorem hp_incident_inter {k n d : ℕ} (G : KUniformHypergraph k n)
    (f : Fin (d * (k - 1) + 1) ≃ Fin n)
    (hE : G.edges = Finset.univ.image (hpEdge G.hk f))
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s < d) :
    G.incidentEdges (f ⟨s * (k - 1), hp_mul_lt hs2⟩) =
      {hpEdge G.hk f ⟨s - 1, by omega⟩, hpEdge G.hk f ⟨s, hs2⟩} := by
  ext e
  simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨r, rfl⟩, hmem⟩
    rw [hp_mem_edge_iff] at hmem
    dsimp only at hmem
    have hk := G.hk
    have hcases : r.1 = s - 1 ∨ r.1 = s := by
      by_contra hnot
      push_neg at hnot
      by_cases hlt : r.1 < s - 1
      · have h1 : (r.1 + 2) * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : r.1 * (k - 1) + 2 * (k - 1) = (r.1 + 2) * (k - 1) := by ring
        omega
      · have h1 : (s + 1) * (k - 1) ≤ r.1 * (k - 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : s * (k - 1) + (k - 1) = (s + 1) * (k - 1) := by ring
        omega
    rcases hcases with h1 | h2
    · left; congr 1; exact Fin.ext h1
    · right; congr 1; exact Fin.ext h2
  · rintro (rfl | rfl)
    · refine ⟨⟨⟨s - 1, by omega⟩, rfl⟩, (hp_mem_edge_iff G.hk f _ _).mpr ?_⟩
      dsimp only
      have hk := G.hk
      have : (s - 1) * (k - 1) + (k - 1) = s * (k - 1) := by
        calc (s - 1) * (k - 1) + (k - 1) = (s - 1 + 1) * (k - 1) := by ring
          _ = s * (k - 1) := by rw [Nat.sub_add_cancel hs1]
      omega
    · refine ⟨⟨⟨s, hs2⟩, rfl⟩, (hp_mem_edge_iff G.hk f _ _).mpr ?_⟩
      dsimp only; omega

private theorem hp_incident_cored {k n d : ℕ} (G : KUniformHypergraph k n)
    (f : Fin (d * (k - 1) + 1) ≃ Fin n)
    (hE : G.edges = Finset.univ.image (hpEdge G.hk f))
    (r : Fin d) (j : Fin k)
    (hj : (r.1 = 0 ∧ j.1 < k - 1) ∨ (0 < j.1 ∧ j.1 < k - 1) ∨ (r.1 = d - 1 ∧ 0 < j.1)) :
    G.incidentEdges (f ⟨r.1 * (k - 1) + j.1, hp_idx_lt G.hk r.2 j.2⟩) =
      {hpEdge G.hk f r} := by
  ext e
  simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨r', rfl⟩, hmem⟩
    rw [hp_mem_edge_iff] at hmem
    dsimp only at hmem
    have hk := G.hk
    have hr'lt := r'.2
    have hrlt := r.2
    have hjlt := j.2
    have heq : r' = r := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (r'.1 + 1) * (k - 1) ≤ r.1 * (k - 1) := Nat.mul_le_mul_right _ hlt
        have h2 : r'.1 * (k - 1) + (k - 1) = (r'.1 + 1) * (k - 1) := by ring
        rcases hj with ⟨hr0, _⟩ | ⟨hjpos, _⟩ | ⟨_, hjpos⟩ <;> omega
      · have h1 : (r.1 + 1) * (k - 1) ≤ r'.1 * (k - 1) := Nat.mul_le_mul_right _ hgt
        have h2 : r.1 * (k - 1) + (k - 1) = (r.1 + 1) * (k - 1) := by ring
        rcases hj with ⟨_, hjk⟩ | ⟨_, hjk⟩ | ⟨hrlast, _⟩ <;> omega
    rw [heq]
  · rintro rfl
    refine ⟨⟨r, rfl⟩, (hp_mem_edge_iff G.hk f r _).mpr ?_⟩
    dsimp only; have := j.2; omega

theorem prove_claim_12 : claim_12 := by
  intro k n G d hodd hd hpath
  have hcored := hyperpath_isCored G d hpath
  rcases hpath with ⟨hd0, f, hE⟩
  have hge2 : (2 : ℝ) ≤ largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G) := by
    let v1 := f ⟨1 * (k - 1), hp_mul_lt (by omega : 1 < d)⟩
    have hdeg : G.degree v1 = 2 := by
      unfold KUniformHypergraph.degree
      rw [hp_incident_inter G f hE 1 (by omega) (by omega)]
      refine Finset.card_pair ?_
      intro h
      have := congrArg Fin.val (hp_edge_inj G.hk f h)
      simp at this
    have hev := heigenvalue_degree_laplacian G v1
    rw [hdeg, Nat.cast_ofNat] at hev
    exact le_largestHEigenvalue_laplacian G hev
  apply le_antisymm _ hge2
  apply largestHEigenvalue_le_laplacian
  intro lam ⟨w, hw⟩
  by_contra hgt
  push_neg at hgt
  have hne1 : lam ≠ 1 := by linarith
  have hk1_even : Even (k - 1) := by
    rcases hodd with ⟨m, hm⟩; have := G.hk; exact ⟨m, by omega⟩
  have hweq := (isHEigenpair_laplacian_iff G lam w).mp hw
  -- Intersectional vertices: y s for 0 <= s < d - 1 corresponds to index (s + 1) * (k - 1)
  let y : ℕ → ℝ := fun s =>
    if hs : s < d - 1 then w (f ⟨(s + 1) * (k - 1), hp_mul_lt (by omega : s + 1 < d)⟩) else 0
  -- Cored value of edge r (0 <= r < d): x r corresponds to index r * (k - 1) + 1
  let x : ℕ → ℝ := fun r =>
    if hr : r < d then w (f ⟨r * (k - 1) + 1, hp_idx_lt G.hk hr (by have := G.hk; omega)⟩) else 0
  have hx_cored_eq : ∀ (r : Fin d) (j : Fin k),
      ((r.1 = 0 ∧ j.1 < k - 1) ∨ (0 < j.1 ∧ j.1 < k - 1) ∨ (r.1 = d - 1 ∧ 0 < j.1)) →
      w (f ⟨r.1 * (k - 1) + j.1, hp_idx_lt G.hk r.2 j.2⟩) = x r.1 := by
    intro r j hj
    have hmemE : hpEdge G.hk f r ∈ G.edges := by
      rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hcj : G.IsCoredVertex (f ⟨r.1 * (k - 1) + j.1, hp_idx_lt G.hk r.2 j.2⟩) := by
      unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
      rw [hp_incident_cored G f hE r j hj, Finset.card_singleton]
    have hc1 : G.IsCoredVertex (f ⟨r.1 * (k - 1) + 1, hp_idx_lt G.hk r.2 (by have := G.hk; omega)⟩) := by
      unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
      rw [hp_incident_cored G f hE r ⟨1, by have := G.hk; omega⟩ (Or.inr (Or.inl ⟨by dsimp only; omega, by have := G.hk; dsimp only; omega⟩)),
        Finset.card_singleton]
    have heq := (prove_claim_1 G hcored lam w hw hne1 _ hmemE
      _ ((hp_mem_edge_iff G.hk f r _).mpr ⟨by dsimp only; omega, by dsimp only; have := G.hk; have := j.2; omega⟩)
      _ ((hp_mem_edge_iff G.hk f r _).mpr ⟨by dsimp only; omega, by dsimp only; have := G.hk; omega⟩)
      hcj hc1).2 hodd
    simp only [x, r.2, ↓reduceDIte]
    exact heq
  -- Product of edge r erased at one vertex
  have hprod_edge0 : ∏ v ∈ (hpEdge G.hk f ⟨0, hd0⟩).erase
      (f ⟨1 * (k - 1), hp_mul_lt (by omega : 1 < d)⟩), w v = (x 0) ^ (k - 1) := by
    let v1 := f ⟨1 * (k - 1), hp_mul_lt (by omega : 1 < d)⟩
    have hval : ∀ v ∈ (hpEdge G.hk f ⟨0, hd0⟩).erase v1, w v = x 0 := by
      intro v hv
      have hv_ne := (Finset.mem_erase.mp hv).1
      have hv_mem := (Finset.mem_erase.mp hv).2
      have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hveq] at hv_ne hv_mem ⊢
      rw [hp_mem_edge_iff] at hv_mem
      dsimp only at hv_mem
      have hlt : (f.symm v).1 < k - 1 := by
        by_contra hge
        have h1 : (f.symm v).1 = k - 1 := by omega
        apply hv_ne; congr 1; exact Fin.ext (by dsimp only; omega)
      have hidx : f.symm v = ⟨0 * (k - 1) + (f.symm v).1, hp_idx_lt G.hk hd0 (by omega)⟩ :=
        Fin.ext (by simp)
      rw [hidx]
      exact hx_cored_eq ⟨0, hd0⟩ ⟨(f.symm v).1, by omega⟩ (Or.inl ⟨rfl, hlt⟩)
    rw [Finset.prod_congr rfl hval, Finset.prod_const]
    have hmemE : hpEdge G.hk f ⟨0, hd0⟩ ∈ G.edges := by
      rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hv1_mem : v1 ∈ hpEdge G.hk f ⟨0, hd0⟩ :=
      (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; omega)
    rw [Finset.card_erase_of_mem hv1_mem, G.uniform _ hmemE]
  have hprod_edgelast : ∏ v ∈ (hpEdge G.hk f ⟨d - 1, by omega⟩).erase
      (f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩), w v = (x (d - 1)) ^ (k - 1) := by
    let vlast := f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩
    have hval : ∀ v ∈ (hpEdge G.hk f ⟨d - 1, by omega⟩).erase vlast, w v = x (d - 1) := by
      intro v hv
      have hv_ne := (Finset.mem_erase.mp hv).1
      have hv_mem := (Finset.mem_erase.mp hv).2
      have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hveq] at hv_ne hv_mem ⊢
      rw [hp_mem_edge_iff] at hv_mem
      dsimp only at hv_mem
      have hgt : (d - 1) * (k - 1) < (f.symm v).1 := by
        by_contra hle
        have h1 : (f.symm v).1 = (d - 1) * (k - 1) := by omega
        apply hv_ne; congr 1; exact Fin.ext h1
      let jval := (f.symm v).1 - (d - 1) * (k - 1)
      have hidx : f.symm v = ⟨(d - 1) * (k - 1) + jval,
          hp_idx_lt G.hk (by omega : d - 1 < d) (by dsimp only [jval]; omega)⟩ :=
        Fin.ext (by dsimp only [jval]; omega)
      rw [hidx]
      exact hx_cored_eq ⟨d - 1, by omega⟩ ⟨jval, by dsimp only [jval]; omega⟩
        (Or.inr (Or.inr ⟨rfl, by dsimp only [jval]; omega⟩))
    rw [Finset.prod_congr rfl hval, Finset.prod_const]
    have hmemE : hpEdge G.hk f ⟨d - 1, by omega⟩ ∈ G.edges := by
      rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hv_mem : vlast ∈ hpEdge G.hk f ⟨d - 1, by omega⟩ :=
      (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; omega)
    rw [Finset.card_erase_of_mem hv_mem, G.uniform _ hmemE]
  -- Middle edge r (1 <= r < d - 1) connects y (r - 1) at r*(k-1) and y r at (r+1)*(k-1)
  have hprod_mid_left : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hr2 : r < d - 1),
      ∏ v ∈ (hpEdge G.hk f ⟨r, by omega⟩).erase (f ⟨r * (k - 1), hp_mul_lt (by omega : r < d)⟩), w v =
        y r * (x r) ^ (k - 2) := by
    intro r hr1 hr2
    let vl := f ⟨r * (k - 1), hp_mul_lt (by omega : r < d)⟩
    let vr := f ⟨(r + 1) * (k - 1), hp_mul_lt (by omega : r + 1 < d)⟩
    have hr_step : (r + 1) * (k - 1) = r * (k - 1) + (k - 1) := by ring
    have hne : vr ≠ vl := by
      intro h
      have hval := congrArg Fin.val (f.injective h)
      dsimp only at hval
      have := G.hk; omega
    have hvr_mem : vr ∈ (hpEdge G.hk f ⟨r, by omega⟩).erase vl := by
      refine Finset.mem_erase.mpr ⟨hne, (hp_mem_edge_iff G.hk f _ _).mpr ?_⟩
      dsimp only; omega
    rw [← Finset.mul_prod_erase _ w hvr_mem]
    have hyr : w vr = y r := by simp only [y, hr2, ↓reduceDIte, vr]
    rw [hyr]
    congr 1
    have hrest : ∀ v ∈ ((hpEdge G.hk f ⟨r, by omega⟩).erase vl).erase vr, w v = x r := by
      intro v hv
      have hv_ner := (Finset.mem_erase.mp hv).1
      have hv_nel := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have hv_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
      have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hveq] at hv_ner hv_nel hv_mem ⊢
      rw [hp_mem_edge_iff] at hv_mem
      dsimp only at hv_mem
      have hgt : r * (k - 1) < (f.symm v).1 := by
        by_contra hle; apply hv_nel; congr 1; exact Fin.ext (by dsimp only; omega)
      have hlt : (f.symm v).1 < r * (k - 1) + (k - 1) := by
        by_contra hge; apply hv_ner; congr 1; exact Fin.ext (by dsimp only; omega)
      let jval := (f.symm v).1 - r * (k - 1)
      have hidx : f.symm v = ⟨r * (k - 1) + jval,
          hp_idx_lt G.hk (by omega : r < d) (by dsimp only [jval]; omega)⟩ :=
        Fin.ext (by dsimp only [jval]; omega)
      rw [hidx]
      exact hx_cored_eq ⟨r, by omega⟩ ⟨jval, by dsimp only [jval]; omega⟩
        (Or.inr (Or.inl ⟨by dsimp only [jval]; omega, by dsimp only [jval]; omega⟩))
    rw [Finset.prod_congr rfl hrest, Finset.prod_const]
    have hmemE : hpEdge G.hk f ⟨r, by omega⟩ ∈ G.edges := by
      rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hvl_mem : vl ∈ hpEdge G.hk f ⟨r, by omega⟩ :=
      (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; omega)
    rw [Finset.card_erase_of_mem hvr_mem, Finset.card_erase_of_mem hvl_mem, G.uniform _ hmemE]
    rfl
  have hprod_mid_right : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < d - 1),
      ∏ v ∈ (hpEdge G.hk f ⟨r, by omega⟩).erase (f ⟨(r + 1) * (k - 1), hp_mul_lt (by omega : r + 1 < d)⟩), w v =
        y (r - 1) * (x r) ^ (k - 2) := by
    intro r hr1 hr2
    let vl := f ⟨r * (k - 1), hp_mul_lt (by omega : r < d)⟩
    let vr := f ⟨(r + 1) * (k - 1), hp_mul_lt (by omega : r + 1 < d)⟩
    have hr_step : (r + 1) * (k - 1) = r * (k - 1) + (k - 1) := by ring
    have hne : vl ≠ vr := by
      intro h
      have hval := congrArg Fin.val (f.injective h)
      dsimp only at hval
      have := G.hk; omega
    have hvl_mem : vl ∈ (hpEdge G.hk f ⟨r, by omega⟩).erase vr :=
      Finset.mem_erase.mpr ⟨hne, (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; omega)⟩
    rw [← Finset.mul_prod_erase _ w hvl_mem]
    have hyl : w vl = y (r - 1) := by
      simp only [y, show r - 1 < d - 1 by omega, ↓reduceDIte, vl]
      congr 2; exact Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hr1])
    rw [hyl]
    congr 1
    have hrest : ∀ v ∈ ((hpEdge G.hk f ⟨r, by omega⟩).erase vr).erase vl, w v = x r := by
      intro v hv
      have hv_nel := (Finset.mem_erase.mp hv).1
      have hv_ner := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have hv_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
      have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hveq] at hv_ner hv_nel hv_mem ⊢
      rw [hp_mem_edge_iff] at hv_mem
      dsimp only at hv_mem
      have hgt : r * (k - 1) < (f.symm v).1 := by
        by_contra hle; apply hv_nel; congr 1; exact Fin.ext (by dsimp only; omega)
      have hlt : (f.symm v).1 < r * (k - 1) + (k - 1) := by
        by_contra hge; apply hv_ner; congr 1; exact Fin.ext (by dsimp only; omega)
      let jval := (f.symm v).1 - r * (k - 1)
      have hidx : f.symm v = ⟨r * (k - 1) + jval,
          hp_idx_lt G.hk (by omega : r < d) (by dsimp only [jval]; omega)⟩ :=
        Fin.ext (by dsimp only [jval]; omega)
      rw [hidx]
      exact hx_cored_eq ⟨r, by omega⟩ ⟨jval, by dsimp only [jval]; omega⟩
        (Or.inr (Or.inl ⟨by dsimp only [jval]; omega, by dsimp only [jval]; omega⟩))
    rw [Finset.prod_congr rfl hrest, Finset.prod_const]
    have hmemE : hpEdge G.hk f ⟨r, by omega⟩ ∈ G.edges := by
      rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hvr_mem : vr ∈ hpEdge G.hk f ⟨r, by omega⟩ :=
      (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; omega)
    rw [Finset.card_erase_of_mem hvl_mem, Finset.card_erase_of_mem hvr_mem, G.uniform _ hmemE]
    rfl
  have hsign_mid : ∀ r : ℕ, 1 ≤ r → r < d - 1 → x r ≠ 0 → y (r - 1) * y r < 0 := by
    intro r hr1 hr2 hxr
    let vc := f ⟨r * (k - 1) + 1, hp_idx_lt G.hk (by omega : r < d) (by have := G.hk; omega)⟩
    let vl := f ⟨r * (k - 1), hp_mul_lt (by omega : r < d)⟩
    let vr := f ⟨(r + 1) * (k - 1), hp_mul_lt (by omega : r + 1 < d)⟩
    have hr_step : (r + 1) * (k - 1) = r * (k - 1) + (k - 1) := by ring
    have heq := hweq.2 vc
    have hinc := hp_incident_cored G f hE ⟨r, by omega⟩ ⟨1, by have := G.hk; omega⟩
      (Or.inr (Or.inl ⟨by dsimp only; omega, by have := G.hk; dsimp only; omega⟩))
    have hdeg : G.degree vc = 1 := by
      unfold KUniformHypergraph.degree; rw [hinc, Finset.card_singleton]
    rw [hdeg, hinc, Finset.sum_singleton, Nat.cast_one] at heq
    have hne_lc : vl ≠ vc := by
      intro h; have := congrArg Fin.val (f.injective h); dsimp only at this; omega
    have hne_rc : vr ≠ vc := by
      intro h; have := congrArg Fin.val (f.injective h); dsimp only at this; have := G.hk; omega
    have hne_rl : vr ≠ vl := by
      intro h; have := congrArg Fin.val (f.injective h); dsimp only at this; have := G.hk; omega
    have hvl_mem : vl ∈ (hpEdge G.hk f ⟨r, by omega⟩).erase vc :=
      Finset.mem_erase.mpr ⟨hne_lc, (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; omega)⟩
    have hvr_mem : vr ∈ ((hpEdge G.hk f ⟨r, by omega⟩).erase vc).erase vl :=
      Finset.mem_erase.mpr ⟨hne_rl, Finset.mem_erase.mpr ⟨hne_rc,
        (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; omega)⟩⟩
    rw [← Finset.mul_prod_erase _ w hvl_mem, ← Finset.mul_prod_erase _ w hvr_mem] at heq
    have hrest : ∀ v ∈ (((hpEdge G.hk f ⟨r, by omega⟩).erase vc).erase vl).erase vr, w v = x r := by
      intro v hv
      have hv_ner := (Finset.mem_erase.mp hv).1
      have hv_nel := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have hv_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
      have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hveq] at hv_ner hv_nel hv_mem ⊢
      rw [hp_mem_edge_iff] at hv_mem
      dsimp only at hv_mem
      have hgt : r * (k - 1) < (f.symm v).1 := by
        by_contra hle; apply hv_nel; congr 1; exact Fin.ext (by dsimp only; omega)
      have hlt : (f.symm v).1 < r * (k - 1) + (k - 1) := by
        by_contra hge; apply hv_ner; congr 1; exact Fin.ext (by dsimp only; omega)
      let jval := (f.symm v).1 - r * (k - 1)
      have hidx : f.symm v = ⟨r * (k - 1) + jval,
          hp_idx_lt G.hk (by omega : r < d) (by dsimp only [jval]; omega)⟩ :=
        Fin.ext (by dsimp only [jval]; omega)
      rw [hidx]
      exact hx_cored_eq ⟨r, by omega⟩ ⟨jval, by dsimp only [jval]; omega⟩
        (Or.inr (Or.inl ⟨by dsimp only [jval]; omega, by dsimp only [jval]; omega⟩))
    rw [Finset.prod_congr rfl hrest, Finset.prod_const] at heq
    have hmemE : hpEdge G.hk f ⟨r, by omega⟩ ∈ G.edges := by
      rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hvc_mem : vc ∈ hpEdge G.hk f ⟨r, by omega⟩ :=
      (hp_mem_edge_iff G.hk f _ _).mpr (by dsimp only; have := G.hk; omega)
    have hcard : ((((hpEdge G.hk f ⟨r, by omega⟩).erase vc).erase vl).erase vr).card = k - 3 := by
      rw [Finset.card_erase_of_mem hvr_mem, Finset.card_erase_of_mem hvl_mem,
        Finset.card_erase_of_mem hvc_mem, G.uniform _ hmemE]
      have := G.hk; omega
    rw [hcard] at heq
    have hwvc : w vc = x r := by simp only [x, show r < d by omega, ↓reduceDIte, vc]
    have hwvl : w vl = y (r - 1) := by
      simp only [y, show r - 1 < d - 1 by omega, ↓reduceDIte, vl]
      congr 2; exact Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hr1])
    have hwvr : w vr = y r := by simp only [y, hr2, ↓reduceDIte, vr]
    rw [hwvc, hwvl, hwvr] at heq
    have hk_split : k - 1 = (k - 3) + 2 := by have := G.hk; omega
    rw [hk_split, pow_add] at heq
    have hpow_ne : (x r) ^ (k - 3) ≠ 0 := pow_ne_zero (k - 3) hxr
    have hlin : (y (r - 1) * y r + (lam - 1) * (x r) ^ 2) * (x r) ^ (k - 3) = 0 := by linarith
    have hxy : y (r - 1) * y r = - (lam - 1) * (x r) ^ 2 := by
      have := (mul_eq_zero.mp hlin).resolve_right hpow_ne; linarith
    rw [hxy]
    have hpos : 0 < (lam - 1) * (x r) ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hxr)
    linarith
  -- Vertex equation at intersectional vertex s (0 <= s < d - 1)
  let lhs : ℕ → ℝ := fun s =>
    (lam - 2) * (y s) ^ k +
    (if s = 0 then (x 0) ^ (k - 1) * y 0 else 0) +
    (if s = d - 2 then (x (d - 1)) ^ (k - 1) * y (d - 2) else 0)
  let edgeTerm : ℕ → ℝ := fun r =>
    if 1 ≤ r ∧ r < d - 1 then (x r) ^ (k - 2) * y (r - 1) * y r else 0
  have hv_eq : ∀ s < d - 1, lhs s = - edgeTerm s - edgeTerm (s + 1) := by
    intro s hs
    let vs := f ⟨(s + 1) * (k - 1), hp_mul_lt (by omega : s + 1 < d)⟩
    have heq := hweq.2 vs
    have hinc := hp_incident_inter G f hE (s + 1) (by omega) (by omega)
    have hne_e : hpEdge G.hk f ⟨s, by omega⟩ ≠ hpEdge G.hk f ⟨s + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val (hp_edge_inj G.hk f h); simp at this
    have hdeg : G.degree vs = 2 := by
      unfold KUniformHypergraph.degree
      rw [hinc]; simp only [Nat.add_sub_cancel]; exact Finset.card_pair hne_e
    rw [hdeg, hinc] at heq
    simp only [Nat.add_sub_cancel] at heq
    rw [Finset.sum_pair hne_e] at heq
    have hwvs : w vs = y s := by simp only [y, hs, ↓reduceDIte, vs]
    rw [hwvs] at heq
    push_cast at heq
    have hk_pow : (y s) ^ k = y s * (y s) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by have := G.hk; omega
      conv_lhs => rw [hk1, pow_succ]; ring
    have hmul := congrArg (fun t => y s * t) heq
    have hleft_prod : ∏ v ∈ (hpEdge G.hk f ⟨s, by omega⟩).erase vs, w v =
        if s = 0 then (x 0) ^ (k - 1) else y (s - 1) * (x s) ^ (k - 2) := by
      by_cases hs0 : s = 0
      · subst hs0; simp only [↓reduceIte]; exact hprod_edge0
      · simp only [hs0, ↓reduceIte]; exact hprod_mid_right s (by omega) hs
    have hright_prod : ∏ v ∈ (hpEdge G.hk f ⟨s + 1, by omega⟩).erase vs, w v =
        if s = d - 2 then (x (d - 1)) ^ (k - 1) else y (s + 1) * (x (s + 1)) ^ (k - 2) := by
      by_cases hslast : s = d - 2
      · subst hslast
        simp only [↓reduceIte]
        have h1 : d - 2 + 1 = d - 1 := by omega
        have h2 : (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext h1
        have h3 : vs = f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩ := by
          dsimp only [vs]; congr 1; exact Fin.ext (by dsimp only; rw [h1])
        rw [h2, h3]
        exact hprod_edgelast
      · simp only [hslast, ↓reduceIte]
        exact hprod_mid_left (s + 1) (by omega) (by omega)
    rw [hleft_prod, hright_prod] at hmul
    dsimp only [lhs, edgeTerm]
    by_cases hs0 : s = 0 <;> by_cases hslast : s = d - 2
    · omega
    · have h1 : ¬ (1 ≤ s ∧ s < d - 1) := by omega
      have h2 : 1 ≤ s + 1 ∧ s + 1 < d - 1 := by omega
      simp only [if_pos hs0, if_neg hslast, if_neg h1, if_pos h2, Nat.add_sub_cancel] at hmul ⊢
      rw [hk_pow, show y 0 = y s from congrArg y hs0.symm]; linear_combination hmul
    · have h1 : 1 ≤ s ∧ s < d - 1 := by omega
      have h2 : ¬ (1 ≤ s + 1 ∧ s + 1 < d - 1) := by omega
      simp only [if_neg hs0, if_pos hslast, if_pos h1, if_neg h2] at hmul ⊢
      rw [hk_pow, show y (d - 2) = y s from congrArg y hslast.symm]; linear_combination hmul
    · have h1 : 1 ≤ s ∧ s < d - 1 := by omega
      have h2 : 1 ≤ s + 1 ∧ s + 1 < d - 1 := by omega
      simp only [if_neg hs0, if_neg hslast, if_pos h1, if_pos h2, Nat.add_sub_cancel] at hmul ⊢
      rw [hk_pow]; linear_combination hmul
  by_cases hmid_zero : ∀ r : ℕ, 1 ≤ r → r < d - 1 → x r = 0
  · have hy_all0 : ∀ s < d - 1, y s = 0 := by
      intro s hs
      have h := hv_eq s hs
      have he1 : edgeTerm s = 0 := by
        dsimp only [edgeTerm]; split_ifs with h1
        · rw [hmid_zero s h1.1 h1.2, zero_pow (by have := G.hk; omega)]; ring
        · rfl
      have he2 : edgeTerm (s + 1) = 0 := by
        dsimp only [edgeTerm]; split_ifs with h2
        · rw [hmid_zero (s + 1) h2.1 h2.2, zero_pow (by have := G.hk; omega)]; ring
        · rfl
      rw [he1, he2] at h
      dsimp only [lhs] at h
      have hys_eq : y s * ((lam - 2) * (y s) ^ (k - 1) +
          (if s = 0 then (x 0) ^ (k - 1) else 0) +
          (if s = d - 2 then (x (d - 1)) ^ (k - 1) else 0)) = 0 := by
        have hk_pow : (y s) ^ k = y s * (y s) ^ (k - 1) := by
          have hk1 : k = (k - 1) + 1 := by have := G.hk; omega
          conv_lhs => rw [hk1, pow_succ]; ring
        rw [hk_pow] at h
        by_cases h0 : s = 0 <;> by_cases h2 : s = d - 2
        · subst h0; simp only [↓reduceIte, h2] at h ⊢; ring_nf at h ⊢; linarith
        · subst h0; simp only [↓reduceIte, h2] at h ⊢; ring_nf at h ⊢; linarith
        · subst h2; simp only [h0, ↓reduceIte] at h ⊢; ring_nf at h ⊢; linarith
        · simp only [h0, h2, ↓reduceIte] at h ⊢; ring_nf at h ⊢; linarith
      rcases mul_eq_zero.mp hys_eq with h0 | hsum0
      · exact h0
      · have h1 : 0 ≤ (lam - 2) * (y s) ^ (k - 1) := mul_nonneg (by linarith) (hk1_even.pow_nonneg _)
        have h2 : 0 ≤ (if s = 0 then (x 0) ^ (k - 1) else 0) := by
          split_ifs; exact hk1_even.pow_nonneg _; exact le_refl 0
        have h3 : 0 ≤ (if s = d - 2 then (x (d - 1)) ^ (k - 1) else 0) := by
          split_ifs; exact hk1_even.pow_nonneg _; exact le_refl 0
        have : (lam - 2) * (y s) ^ (k - 1) = 0 := by linarith
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by linarith))
    have hx0_zero : x 0 = 0 := by
      have h := hweq.2 (f ⟨1 * (k - 1), hp_mul_lt (by omega : 1 < d)⟩)
      have hinc := hp_incident_inter G f hE 1 (by omega) (by omega)
      have hne_e : hpEdge G.hk f ⟨0, hd0⟩ ≠ hpEdge G.hk f ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val (hp_edge_inj G.hk f h); simp at this
      have hdeg : G.degree (f ⟨1 * (k - 1), hp_mul_lt (by omega : 1 < d)⟩) = 2 := by
        unfold KUniformHypergraph.degree; rw [hinc]; exact Finset.card_pair hne_e
      rw [hdeg, hinc, Finset.sum_pair hne_e, hprod_edge0, hprod_mid_left 1 (by omega) (by omega)] at h
      have hy0 : w (f ⟨1 * (k - 1), hp_mul_lt (by omega : 1 < d)⟩) = 0 := by
        have := hy_all0 0 (by omega); simp only [y, show 0 < d - 1 by omega, ↓reduceDIte] at this; exact this
      rw [hy0, zero_pow (by have := G.hk; omega), mul_zero,
        hmid_zero 1 (by omega) (by omega), zero_pow (by have := G.hk; omega), mul_zero, add_zero] at h
      exact eq_zero_of_pow_eq_zero (by linarith)
    have hxlast_zero : x (d - 1) = 0 := by
      have h := hweq.2 (f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩)
      have hinc := hp_incident_inter G f hE (d - 1) (by omega) (by omega)
      have hne_e : hpEdge G.hk f ⟨d - 2, by omega⟩ ≠ hpEdge G.hk f ⟨d - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val (hp_edge_inj G.hk f h); simp at this; omega
      have hdeg : G.degree (f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩) = 2 := by
        unfold KUniformHypergraph.degree; rw [hinc]; exact Finset.card_pair hne_e
      have hsub : d - 1 - 1 = d - 2 := by omega
      rw [hdeg, hinc] at h
      have hfin : (⟨d - 1 - 1, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ := Fin.ext hsub
      rw [hfin, Finset.sum_pair hne_e, hprod_edgelast] at h
      have hmid_eq : ∏ v ∈ (hpEdge G.hk f ⟨d - 2, by omega⟩).erase
          (f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩), w v =
          y (d - 3) * (x (d - 2)) ^ (k - 2) := by
        have h1 : d - 2 + 1 = d - 1 := by omega
        have h2 : (f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩) =
            f ⟨(d - 2 + 1) * (k - 1), hp_mul_lt (by omega : d - 2 + 1 < d)⟩ := by
          congr 1; exact Fin.ext (by dsimp only; rw [h1])
        rw [h2]
        exact hprod_mid_right (d - 2) (by omega) (by omega)
      rw [hmid_eq] at h
      have hyl : w (f ⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩) = 0 := by
        have := hy_all0 (d - 2) (by omega)
        simp only [y, show d - 2 < d - 1 by omega, ↓reduceDIte] at this
        have h1 : d - 2 + 1 = d - 1 := by omega
        have heq_f : (⟨(d - 1) * (k - 1), hp_mul_lt (by omega : d - 1 < d)⟩ : Fin (d * (k - 1) + 1)) =
            ⟨(d - 2 + 1) * (k - 1), hp_mul_lt (by omega : d - 2 + 1 < d)⟩ :=
          Fin.ext (by dsimp only; rw [h1])
        rw [heq_f]; exact this
      rw [hyl, zero_pow (by have := G.hk; omega), mul_zero,
        hmid_zero (d - 2) (by omega) (by omega), zero_pow (by have := G.hk; omega), mul_zero, zero_add] at h
      exact eq_zero_of_pow_eq_zero (by linarith)
    apply hweq.1
    funext v
    have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
    rw [hveq]
    let idx := f.symm v
    by_cases hdiv : (k - 1) ∣ idx.1 ∧ 0 < idx.1 ∧ idx.1 < d * (k - 1)
    · rcases hdiv with ⟨⟨q, hq⟩, hpos, hlt⟩
      have hq1 : 1 ≤ q := by
        by_contra h
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      have hq2 : q < d := by
        by_contra h
        have hle : d ≤ q := by omega
        have hmul : d * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hle
        have hq' : idx.1 = q * (k - 1) := hq.trans (mul_comm (k - 1) q)
        omega
      have hidx : idx = ⟨(q - 1 + 1) * (k - 1), hp_mul_lt (by omega : q - 1 + 1 < d)⟩ :=
        Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hq1, mul_comm q (k - 1)]; exact hq)
      have hy0 := hy_all0 (q - 1) (by omega)
      simp only [y, show q - 1 < d - 1 by omega, ↓reduceDIte] at hy0
      change w (f idx) = 0
      rw [hidx]
      exact hy0
    · by_cases hlast : idx.1 = d * (k - 1)
      · have hidx : idx = ⟨(d - 1) * (k - 1) + (k - 1),
            hp_idx_lt G.hk (by omega : d - 1 < d) (by have := G.hk; omega)⟩ :=
          Fin.ext (by
            dsimp only
            calc idx.1 = d * (k - 1) := hlast
              _ = (d - 1 + 1) * (k - 1) := by rw [Nat.sub_add_cancel hd0]
              _ = (d - 1) * (k - 1) + (k - 1) := by ring)
        change w (f idx) = 0
        rw [hidx, hx_cored_eq ⟨d - 1, by omega⟩ ⟨k - 1, by have := G.hk; omega⟩
          (Or.inr (Or.inr ⟨rfl, by dsimp only; have := G.hk; omega⟩))]
        exact hxlast_zero
      · have hlt : idx.1 < d * (k - 1) := by have := idx.2; omega
        let q := idx.1 / (k - 1)
        let rem := idx.1 % (k - 1)
        have hqlt : q < d := Nat.div_lt_of_lt_mul (by rw [mul_comm (k - 1) d]; exact hlt)
        have hremlt : rem < k - 1 := Nat.mod_lt _ (by have := G.hk; omega)
        have hidx : idx = ⟨q * (k - 1) + rem, hp_idx_lt G.hk hqlt (by omega)⟩ :=
          Fin.ext (by dsimp only [q, rem]; rw [mul_comm (idx.1 / (k - 1)) (k - 1), Nat.div_add_mod])
        have hjcond : (q = 0 ∧ rem < k - 1) ∨ (0 < rem ∧ rem < k - 1) ∨ (q = d - 1 ∧ 0 < rem) := by
          by_cases hq0 : q = 0
          · exact Or.inl ⟨hq0, hremlt⟩
          · have hrem_pos : 0 < rem := by
              by_contra h0
              have hrem0 : rem = 0 := by omega
              apply hdiv
              refine ⟨⟨q, ?_⟩, ?_, hlt⟩
              · have := Nat.div_add_mod idx.1 (k - 1)
                dsimp only [q, rem] at hrem0 ⊢; omega
              · have hk := G.hk
                have hdivmod := Nat.div_add_mod idx.1 (k - 1)
                have hqpos : 1 ≤ q := Nat.pos_of_ne_zero hq0
                have hmul_pos : 1 * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hqpos
                dsimp only [q, rem] at hrem0 hmul_pos ⊢
                rw [mul_comm (k - 1)] at hdivmod
                omega
            exact Or.inr (Or.inl ⟨hrem_pos, hremlt⟩)
        change w (f idx) = 0
        rw [hidx, hx_cored_eq ⟨q, hqlt⟩ ⟨rem, by omega⟩ hjcond]
        dsimp only
        by_cases hq0 : q = 0
        · rw [hq0]; exact hx0_zero
        · by_cases hql : q = d - 1
          · rw [hql]; exact hxlast_zero
          · exact hmid_zero q (Nat.pos_of_ne_zero hq0) (by omega)
  · push_neg at hmid_zero
    rcases hmid_zero with ⟨r0, hr0_1, hr0_2, hxr0⟩
    -- Find start a of a maximal nonzero run of middle edges
    have hex_start : ∃ a : ℕ, a < d - 2 ∧ x (a + 1) ≠ 0 ∧ (a = 0 ∨ x a = 0) := by
      have hex_m : ∃ m : ℕ, m ≤ r0 - 1 ∧ (r0 - m = 1 ∨ x (r0 - m - 1) = 0) ∧
          ∀ j ≤ m, x (r0 - j) ≠ 0 := by
        -- Let t be the largest index < r0 with x t = 0 (or 0 if none)
        by_cases hall : ∀ t, 1 ≤ t → t ≤ r0 → x t ≠ 0
        · refine ⟨r0 - 1, le_refl _, Or.inl (by omega), fun j hj => hall (r0 - j) (by omega) (by omega)⟩
        · push_neg at hall
          let S := (Finset.range r0).filter (fun t => 1 ≤ t ∧ x t = 0)
          have hSne : S.Nonempty := by
            rcases hall with ⟨t, ht1, ht2, hxt⟩
            have hlt : t < r0 := by
              rcases lt_or_eq_of_le ht2 with h | rfl
              · exact h
              · exact absurd hxt hxr0
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ht1, hxt⟩⟩
          let t := S.max' hSne
          have ht_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
          have ht_lt : t < r0 := Finset.mem_range.mp ht_mem.1
          have ht_zero : x t = 0 := ht_mem.2.2
          refine ⟨r0 - (t + 1), by omega, Or.inr (by have hidx_t : r0 - (r0 - (t + 1)) - 1 = t := by omega
                                                     rw [hidx_t]; exact ht_zero), ?_⟩
          intro j hj h0
          have hmem : r0 - j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            by_cases hj0 : j = 0
            · subst hj0; rw [Nat.sub_zero] at h0; exact absurd h0 hxr0
            · omega), by omega, h0⟩
          have hle := Finset.le_max' S (r0 - j) hmem
          omega
      rcases hex_m with ⟨m, hm1, hm2, hm3⟩
      refine ⟨r0 - m - 1, by omega, ?_, ?_⟩
      · have : r0 - m - 1 + 1 = r0 - m := by omega
        rw [this]; exact hm3 m (le_refl m)
      · rcases hm2 with h1 | h2
        · left; omega
        · right; exact h2
    rcases hex_start with ⟨a, ha_lt, hxa1, ha_bdry⟩
    -- Find length L >= 1 of maximal nonzero run starting at a + 1
    have hex_end : ∃ L : ℕ, 1 ≤ L ∧ (a + 1 + L = d - 1 ∨ (a + 1 + L < d - 1 ∧ x (a + 1 + L) = 0)) :=
      ⟨d - 1 - (a + 1), by omega, Or.inl (by omega)⟩
    let L := Nat.find hex_end
    have hL_spec := Nat.find_spec hex_end
    have hL_ge1 : 1 ≤ L := hL_spec.1
    have hL_le : a + 1 + L ≤ d - 1 := by rcases hL_spec.2 with h | h <;> omega
    have hL_run : ∀ j < L, x (a + 1 + j) ≠ 0 := by
      intro j hj
      by_cases hj0 : j = 0
      · rw [hj0, add_zero]; exact hxa1
      · intro h0
        exact Nat.find_min hex_end hj ⟨by omega, Or.inr ⟨by omega, h0⟩⟩
    let aseq : ℕ → ℝ := fun j => lhs (a + j)
    let cseq : ℕ → ℝ := fun j => edgeTerm (a + j)
    have htele : ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j * aseq j = 0 := by
      refine alt_sum_telescope aseq cseq ?_ ?_
      · intro j hj
        have h := hv_eq (a + j) (by omega)
        have h1 : a + j + 1 = a + (j + 1) := by omega
        rw [h1] at h
        exact h
      · have hc0 : cseq 0 = 0 := by
          dsimp only [cseq, edgeTerm]
          rw [add_zero]
          split_ifs with h1
          · rcases ha_bdry with ha0 | hxa0
            · omega
            · rw [hxa0, zero_pow (by have := G.hk; omega)]; ring
          · rfl
        have hcL : cseq (L + 1) = 0 := by
          dsimp only [cseq, edgeTerm]
          have h1 : a + (L + 1) = a + 1 + L := by omega
          rw [h1]
          split_ifs with h2
          · rcases hL_spec.2 with hlast | ⟨_, hzero⟩
            · omega
            · rw [hzero, zero_pow (by have := G.hk; omega)]; ring
          · rfl
        rw [hc0, hcL, mul_zero]
    have hy0_ne : y (a + 0) ≠ 0 := by
      have h := hsign_mid (a + 1) (by omega) (by omega) hxa1
      simp only [Nat.add_sub_cancel, add_zero] at h ⊢
      intro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
    have hne : ∑ j ∈ Finset.range (L + 1), (-1 : ℝ) ^ j * aseq j ≠ 0 := by
      refine alt_sum_ne_zero (by omega) aseq (fun j => y (a + j)) hy0_ne ?_ ?_
      · intro j hj
        have h := hsign_mid (a + 1 + j) (by omega) (by omega) (hL_run j (by omega))
        have h1 : a + 1 + j - 1 = a + j := by omega
        have h2 : a + 1 + j = a + (j + 1) := by omega
        rw [h1, h2] at h
        exact h
      · intro j hj
        dsimp only [aseq, lhs]
        have hynz : y (a + j) ≠ 0 := by
          by_cases hjL : j < L
          · have h := hsign_mid (a + 1 + j) (by omega) (by omega) (hL_run j hjL)
            have h1 : a + 1 + j - 1 = a + j := by omega
            rw [h1] at h
            intro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
          · have hj_eq : j = L := by omega
            subst hj_eq
            have h := hsign_mid (a + 1 + (L - 1)) (by omega) (by omega) (hL_run (L - 1) (by omega))
            have h1 : a + 1 + (L - 1) = a + L := by omega
            rw [h1] at h
            intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
        have hfactor : ((lam - 2) * (y (a + j)) ^ k +
            (if a + j = 0 then (x 0) ^ (k - 1) * y 0 else 0) +
            (if a + j = d - 2 then (x (d - 1)) ^ (k - 1) * y (d - 2) else 0)) * y (a + j) =
            (y (a + j)) ^ 2 * ((lam - 2) * (y (a + j)) ^ (k - 1) +
            (if a + j = 0 then (x 0) ^ (k - 1) else 0) +
            (if a + j = d - 2 then (x (d - 1)) ^ (k - 1) else 0)) := by
          have hk_pow : (y (a + j)) ^ k * y (a + j) = (y (a + j)) ^ 2 * (y (a + j)) ^ (k - 1) := by
            have hk1 : k + 1 = 2 + (k - 1) := by have := G.hk; omega
            rw [← pow_succ, hk1, pow_add]
          by_cases h1 : a + j = 0 <;> by_cases h2 : a + j = d - 2
          · simp only [if_pos h1, if_pos h2]
            rw [show y 0 = y (a + j) from congrArg y h1.symm,
                show y (d - 2) = y (a + j) from congrArg y h2.symm]
            linear_combination (lam - 2) * hk_pow
          · simp only [if_pos h1, if_neg h2]
            rw [show y 0 = y (a + j) from congrArg y h1.symm]
            linear_combination (lam - 2) * hk_pow
          · simp only [if_neg h1, if_pos h2]
            rw [show y (d - 2) = y (a + j) from congrArg y h2.symm]
            linear_combination (lam - 2) * hk_pow
          · simp only [if_neg h1, if_neg h2]
            linear_combination (lam - 2) * hk_pow
        rw [hfactor]
        refine mul_pos (sq_pos_of_ne_zero hynz) ?_
        have h1 : 0 < (lam - 2) * (y (a + j)) ^ (k - 1) := by
          rcases hk1_even with ⟨m, hm⟩
          have h2m : k - 1 = 2 * m := by omega
          rw [h2m, pow_mul]
          exact mul_pos (by linarith) (pow_pos (sq_pos_of_ne_zero hynz) m)
        have h2 : 0 ≤ (if a + j = 0 then (x 0) ^ (k - 1) else 0) := by
          split_ifs; exact hk1_even.pow_nonneg _; exact le_refl 0
        have h3 : 0 ≤ (if a + j = d - 2 then (x (d - 1)) ^ (k - 1) else 0) := by
          split_ifs; exact hk1_even.pow_nonneg _; exact le_refl 0
        linarith
    exact hne htele

-- Helpers for Hyperstars (Claims 13, 14, 15, 16, 17, 18)

private theorem hyperstar_isCored {k n d : ℕ} (G : KUniformHypergraph k n) (heart : Fin n)
    (hstar : G.IsHyperstar d heart) : G.IsCoredHypergraph := by
  rcases hstar with ⟨hd, leaves, hleaves, hdisj, hcov, hE⟩
  intro e he
  rw [hE] at he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hpos : 0 < (leaves i).card := by rw [(hleaves i).2]; have := G.hk; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  refine ⟨v, Finset.mem_insert_of_mem hv, ?_⟩
  unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
  have hinc : G.incidentEdges v = {insert heart (leaves i)} := by
    ext e'
    simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, hE, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨⟨j, rfl⟩, hmem⟩
      rcases Finset.mem_insert.mp hmem with rfl | hvj
      · exact absurd hv (hleaves i).1
      · by_cases hij : j = i
        · rw [hij]
        · exact absurd hvj (Finset.disjoint_left.mp (hdisj i j (Ne.symm hij)) hv)
    · rintro rfl
      exact ⟨⟨i, rfl⟩, Finset.mem_insert_of_mem hv⟩
  rw [hinc, Finset.card_singleton]

private theorem hyperstar_heart_incident {k n d : ℕ} (G : KUniformHypergraph k n) (heart : Fin n)
    (hstar : G.IsHyperstar d heart) :
    G.incidentEdges heart = G.edges ∧ G.degree heart = d := by
  rcases hstar with ⟨hd, leaves, hleaves, hdisj, hcov, hE⟩
  have hinc : G.incidentEdges heart = G.edges := by
    ext e
    simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, and_iff_left_iff_imp]
    intro he
    rw [hE] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact Finset.mem_insert_self heart _
  refine ⟨hinc, ?_⟩
  unfold KUniformHypergraph.degree
  rw [hinc, hE, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  have hpos : 0 < (leaves i).card := by rw [(hleaves i).2]; have := G.hk; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hv_ins : v ∈ insert heart (leaves j) := by
    dsimp only at hij; rw [← hij]; exact Finset.mem_insert_of_mem hv
  rcases Finset.mem_insert.mp hv_ins with rfl | hvj
  · exact (hleaves i).1 hv
  · exact Finset.disjoint_left.mp (hdisj i j hne) hv hvj

private theorem hyperstar_pendant_incident {k n d : ℕ} (G : KUniformHypergraph k n) (heart : Fin n)
    (hstar : G.IsHyperstar d heart) {v : Fin n} (hv : v ≠ heart) :
    ∃! e : Finset (Fin n), e ∈ G.edges ∧ v ∈ e := by
  rcases hstar with ⟨hd, leaves, hleaves, hdisj, hcov, hE⟩
  rcases hcov v with rfl | ⟨i, hvi⟩
  · exact absurd rfl hv
  · refine ⟨insert heart (leaves i),
      ⟨by rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i), Finset.mem_insert_of_mem hvi⟩,
      ?_⟩
    rintro e ⟨he, hve⟩
    rw [hE] at he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    rcases Finset.mem_insert.mp hve with rfl | hvj
    · exact absurd rfl hv
    · by_cases hij : j = i
      · rw [hij]
      · exact absurd hvj (Finset.disjoint_left.mp (hdisj i j (Ne.symm hij)) hvi)

private theorem hyperstar_pendant_cored {k n d : ℕ} (G : KUniformHypergraph k n) (heart : Fin n)
    (hstar : G.IsHyperstar d heart) {v : Fin n} (hv : v ≠ heart) :
    G.IsCoredVertex v := by
  obtain ⟨e, ⟨he, hve⟩, huniq⟩ := hyperstar_pendant_incident G heart hstar hv
  unfold KUniformHypergraph.IsCoredVertex KUniformHypergraph.degree
  have hinc : G.incidentEdges v = {e} := by
    ext e'
    simp only [KUniformHypergraph.incidentEdges, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => huniq e' h, fun h => by rw [h]; exact ⟨he, hve⟩⟩
  rw [hinc, Finset.card_singleton]

private theorem hyperstar_even_largest_eq {k n d : ℕ} (G : KUniformHypergraph k n) (heart : Fin n)
    (heven : Even k) (hstar : G.IsHyperstar d heart) :
    let lam := largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)
    lam = largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) ∧
    (d : ℝ) < lam ∧
    (lam - 1) ^ (k - 1) * (lam - (d : ℝ)) = (d : ℝ) := by
  have hcored := hyperstar_isCored G heart hstar
  have h5 := prove_claim_5 G heven hcored
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hstar.1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hstar.1
  let g : ℝ → ℝ := fun mu => (mu - 1) ^ (k - 1) * (mu - (d : ℝ)) - (d : ℝ)
  have hg_cont : ContinuousOn g (Set.Icc (d : ℝ) ((d : ℝ) + 2)) :=
    ((continuousOn_id.sub continuousOn_const).pow (k - 1)).mul
      (continuousOn_id.sub continuousOn_const) |>.sub continuousOn_const
  have hgd : g (d : ℝ) < 0 := by dsimp only [g]; linarith
  have hgd2 : 0 < g ((d : ℝ) + 2) := by
    dsimp only [g]
    have h1 : (1 : ℝ) ≤ ((d : ℝ) + 2 - 1) ^ (k - 1) := one_le_pow₀ (by linarith)
    have h2 : ((d : ℝ) + 2 - 1) ^ (k - 1) * 2 ≥ 2 := by linarith
    have hbase : (2 : ℝ) ≤ (d : ℝ) + 2 - 1 := by linarith
    have hpow : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (k - 1) := by
      have hk1 : 1 ≤ k - 1 := by have := G.hk; omega
      calc (d : ℝ) + 1 = ((d : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((d : ℝ) + 1) ^ (k - 1) := pow_le_pow_right₀ (by linarith) hk1
    have hrew : (d : ℝ) + 2 - 1 = (d : ℝ) + 1 := by ring
    have hrew2 : (d : ℝ) + 2 - (d : ℝ) = 2 := by ring
    rw [hrew, hrew2]
    nlinarith
  obtain ⟨mu0, hmu0_mem, hmu0_eq⟩ := intermediate_value_Icc (by linarith : (d : ℝ) ≤ (d : ℝ) + 2)
    hg_cont ⟨le_of_lt hgd, le_of_lt hgd2⟩
  have hmu0_gtd : (d : ℝ) < mu0 := by
    rcases lt_or_eq_of_le hmu0_mem.1 with h | rfl
    · exact h
    · linarith
  have hmu0_gt1 : (1 : ℝ) < mu0 := lt_of_le_of_lt hd_ge1 hmu0_gtd
  have hmu0_root : (mu0 - 1) ^ (k - 1) * (mu0 - (d : ℝ)) = (d : ℝ) := by
    dsimp only [g] at hmu0_eq; linarith
  let x : Fin n → ℝ := fun v => if v = heart then mu0 - 1 else 1
  have hxpos : ∀ v : Fin n, 0 < x v := by
    intro v; dsimp only [x]; split_ifs <;> linarith
  have hpairQ : IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G) mu0 x := by
    rw [isHEigenpair_signless_iff]
    refine ⟨?_, ?_⟩
    · intro h0; have := congrFun h0 heart; simp only [x, ↓reduceIte, Pi.zero_apply] at this; linarith
    · intro v
      by_cases hv : v = heart
      · subst hv
        have hhi := hyperstar_heart_incident G v hstar
        rw [hhi.1, hhi.2]
        simp only [x, ↓reduceIte]
        have hsum : ∑ e ∈ G.edges, ∏ s ∈ e.erase v, (if s = v then mu0 - 1 else 1) = (d : ℝ) := by
          have hterm : ∀ e ∈ G.edges, ∏ s ∈ e.erase v, (if s = v then mu0 - 1 else 1) = 1 := by
            intro e _
            exact Finset.prod_eq_one fun s hs => by simp [(Finset.mem_erase.mp hs).1]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : G.edges.card = d := by rw [← hhi.1]; exact hhi.2
          rw [hcard]
        rw [hsum]
        linarith
      · obtain ⟨e, ⟨he, hve⟩, huniq⟩ := hyperstar_pendant_incident G heart hstar hv
        have hcored_v := hyperstar_pendant_cored G heart hstar hv
        have hinc := incidentEdges_of_cored G he hve hcored_v
        rw [hcored_v, hinc, Finset.sum_singleton, Nat.cast_one]
        simp only [x, hv, ↓reduceIte, one_pow, mul_one]
        have hheart_mem : heart ∈ e.erase v := by
          refine Finset.mem_erase.mpr ⟨Ne.symm hv, ?_⟩
          have hhi := (hyperstar_heart_incident G heart hstar).1
          have : e ∈ G.incidentEdges heart := by rw [hhi]; exact he
          exact (Finset.mem_filter.mp this).2
        rw [← Finset.mul_prod_erase _ _ hheart_mem]
        simp only [↓reduceIte]
        have hrest : ∏ s ∈ (e.erase v).erase heart, (if s = heart then mu0 - 1 else 1) = 1 :=
          Finset.prod_eq_one fun s hs => by simp [(Finset.mem_erase.mp hs).1]
        rw [hrest, mul_one]
  have hlamQ : largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) = mu0 :=
    collatz_wielandt_signless G hxpos hpairQ
  refine ⟨h5.2, ?_, ?_⟩
  · rw [h5.2, hlamQ]; exact hmu0_gtd
  · rw [h5.2, hlamQ]; exact hmu0_root

private theorem hypercycle_even_largest_eq {k n d : ℕ} (G : KUniformHypergraph k n)
    (heven : Even k) (hcyc : G.IsHypercycle d) :
    let lam := largestHEigenvalue (by have := G.hk; omega) (laplacianTensor G)
    lam = largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) ∧
    (2 : ℝ) < lam ∧
    (lam - 2) ^ 2 * (lam - 1) ^ (k - 2) = 4 := by
  have hcored := hypercycle_isCored G d hcyc
  have h5 := prove_claim_5 G heven hcored
  rcases hcyc with ⟨hd0, f, hE⟩
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    let e0 := hcEdge G.hk hd0 f ⟨0, hd0⟩
    have he0 : e0 ∈ G.edges := by rw [hE]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hcard := G.uniform e0 he0
    have hle : e0.card ≤ k - 1 := by
      dsimp only [e0, hcEdge]
      have hmem : f (⟨(0 + 1) % 1, Nat.mod_lt _ hd0⟩, ⟨0, by have := G.hk; omega⟩) ∈
          Finset.univ.image (fun j : Fin (k - 1) => f (⟨0, hd0⟩, j)) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by have := G.hk; omega⟩ : Fin (k - 1)))
      rw [Finset.insert_eq_of_mem hmem]
      calc (Finset.univ.image (fun j : Fin (k - 1) => f (⟨0, hd0⟩, j))).card
          ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
        _ = k - 1 := by simp
    have := G.hk
    omega
  let g : ℝ → ℝ := fun mu => (mu - 2) ^ 2 * (mu - 1) ^ (k - 2) - 4
  have hg_cont : ContinuousOn g (Set.Icc 2 4) :=
    (((continuousOn_id.sub continuousOn_const).pow 2).mul
      ((continuousOn_id.sub continuousOn_const).pow (k - 2))).sub continuousOn_const
  have hg2 : g 2 < 0 := by dsimp only [g]; norm_num
  have hg4 : 0 < g 4 := by
    dsimp only [g]
    have h41 : (4 : ℝ) - 1 = 3 := by norm_num
    rw [h41]
    have h1 : (3 : ℝ) ^ (k - 2) ≥ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) (by
      rcases heven with ⟨m, hm⟩; have := G.hk; omega)
    nlinarith
  obtain ⟨mu0, hmu0_mem, hmu0_eq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 4)
    hg_cont ⟨le_of_lt hg2, le_of_lt hg4⟩
  have hmu0_gt2 : (2 : ℝ) < mu0 := by
    rcases lt_or_eq_of_le hmu0_mem.1 with h | rfl
    · exact h
    · linarith
  have hmu0_root : (mu0 - 2) ^ 2 * (mu0 - 1) ^ (k - 2) = 4 := by
    dsimp only [g] at hmu0_eq; linarith
  let u : ℝ := Real.sqrt (1 / (mu0 - 1))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos zero_lt_one (by linarith))
  have hu_sq : u ^ 2 = 1 / (mu0 - 1) := Real.sq_sqrt (le_of_lt (div_pos zero_lt_one (by linarith)))
  have hu_pow : u ^ (k - 2) = (mu0 - 2) / 2 := by
    rcases heven with ⟨m, hm⟩
    have hk2 : k - 2 = 2 * (m - 1) := by have := G.hk; omega
    have hsq : (u ^ (k - 2)) ^ 2 = ((mu0 - 2) / 2) ^ 2 := by
      have h1 : (u ^ (k - 2)) ^ 2 = (u ^ 2) ^ (k - 2) := by rw [← pow_mul, mul_comm, pow_mul]
      rw [h1, hu_sq, one_div, inv_pow]
      have hne : (mu0 - 1) ^ (k - 2) ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp [hne]
      linarith
    have hpos1 : 0 ≤ u ^ (k - 2) := pow_nonneg (le_of_lt hu_pos) _
    have hpos2 : 0 ≤ (mu0 - 2) / 2 := by linarith
    nlinarith
  let x : Fin n → ℝ := fun v => if (f.symm v).2.1 = 0 then 1 else u
  have hxpos : ∀ v : Fin n, 0 < x v := by
    intro v; dsimp only [x]; split_ifs
    · exact zero_lt_one
    · exact hu_pos
  have hx_const : ∀ (r : Fin d) (j : Fin (k - 1)), j.1 ≠ 0 →
      x (f (r, j)) = x (f (r, ⟨1, by have := G.hk; omega⟩)) := by
    intro r j hj; simp [x, hj]
  have hpairQ : IsHEigenpair (by have := G.hk; omega) (signlessLaplacianTensor G) mu0 x := by
    rw [isHEigenpair_signless_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrFun h0 (f (⟨0, hd0⟩, ⟨0, by have := G.hk; omega⟩))
      simp only [x, Equiv.symm_apply_apply, ↓reduceIte, Pi.zero_apply] at this
      norm_num at this
    · intro v
      have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hveq]
      rcases hpair : f.symm v with ⟨r, j⟩
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by have := G.hk; omega⟩ := Fin.ext hj0
        rw [hj_eq]
        let rprev : Fin d := ⟨(r.1 + d - 1) % d, Nat.mod_lt _ hd0⟩
        have hne_prev : rprev ≠ r := by
          intro h
          have hval := congrArg Fin.val h
          dsimp only [rprev] at hval
          have hr := r.2
          by_cases h0 : r.1 = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · have : (r.1 + d - 1) % d = r.1 - 1 := by
              have h1 : r.1 + d - 1 = (r.1 - 1) + d := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hval; omega
        have hprev_succ : (⟨(rprev.1 + 1) % d, Nat.mod_lt _ hd0⟩ : Fin d) = r := by
          apply Fin.ext; dsimp only [rprev]; have hr := r.2
          by_cases h0 : r.1 = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega), Nat.sub_add_cancel (by omega), Nat.mod_self]
          · have : (r.1 + d - 1) % d = r.1 - 1 := by
              have h1 : r.1 + d - 1 = (r.1 - 1) + d := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hr]
        have hinc := hc_incident_inter G hd2 f hE r
        have hdeg : G.degree (f (r, ⟨0, by have := G.hk; omega⟩)) = 2 := by
          unfold KUniformHypergraph.degree
          rw [hinc, Finset.card_pair (fun h => hne_prev (hc_edge_inj G.hk hd2 f h))]
        rw [hdeg, hinc, Finset.sum_pair (fun h => hne_prev (hc_edge_inj G.hk hd2 f h))]
        have hterm1 : ∏ w ∈ (hcEdge G.hk hd0 f rprev).erase (f (r, ⟨0, by have := G.hk; omega⟩)), x w = u ^ (k - 2) := by
          rw [← hprev_succ, hc_prod_erase_inter_right G.hk hd2 f x rprev (hx_const rprev)]
          simp [x]
        have hterm2 : ∏ w ∈ (hcEdge G.hk hd0 f r).erase (f (r, ⟨0, by have := G.hk; omega⟩)), x w = u ^ (k - 2) := by
          rw [hc_prod_erase_inter_left G.hk hd2 f x r (hx_const r)]
          simp [x]
        rw [hterm1, hterm2, hu_pow]
        simp only [x, Equiv.symm_apply_apply, ↓reduceIte, one_pow, mul_one]
        push_cast; linarith
      · have hinc := hc_incident_cored G hd2 f hE r j hj0
        have hdeg : G.degree (f (r, j)) = 1 := by
          unfold KUniformHypergraph.degree; rw [hinc, Finset.card_singleton]
        rw [hdeg, hinc, Finset.sum_singleton, Nat.cast_one,
          hc_prod_erase_cored G.hk hd2 f x r j hj0 (hx_const r)]
        simp only [x, Equiv.symm_apply_apply, hj0, ↓reduceIte, one_mul, one_ne_zero]
        have hk_split : k - 1 = (k - 3) + 2 := by have := G.hk; omega
        rw [hk_split, pow_add, hu_sq]
        have hne : mu0 - 1 ≠ 0 := by linarith
        field_simp [hne]
  have hlamQ : largestHEigenvalue (by have := G.hk; omega) (signlessLaplacianTensor G) = mu0 :=
    collatz_wielandt_signless G hxpos hpairQ
  refine ⟨h5.2, ?_, ?_⟩
  · rw [h5.2, hlamQ]; exact hmu0_gt2
  · rw [h5.2, hlamQ]; exact hmu0_root

theorem refute_claim_13 : ¬ claim_13 := by
  intro h13
  let G1 : KUniformHypergraph 4 4 := {
    edges := {Finset.univ}
    hk := by omega
    hn := by omega
    uniform := by intro e he; rw [Finset.mem_singleton.mp he]; simp
    nonempty_edges := Finset.singleton_nonempty _
  }
  let G2 : KUniformHypergraph 6 6 := {
    edges := {Finset.univ}
    hk := by omega
    hn := by omega
    uniform := by intro e he; rw [Finset.mem_singleton.mp he]; simp
    nonempty_edges := Finset.singleton_nonempty _
  }
  have hstar1 : G1.IsHyperstar 1 ⟨0, by omega⟩ := by
    refine ⟨by omega, fun _ => Finset.univ.erase ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨Finset.notMem_erase _ _, by simp⟩
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · intro v; by_cases hv : v = ⟨0, by omega⟩
      · exact Or.inl hv
      · exact Or.inr ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
    · change ({Finset.univ} : Finset (Finset (Fin 4))) = _
      ext e
      simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.insert_erase (Finset.mem_univ _), exists_const]
      exact eq_comm
  have hstar2 : G2.IsHyperstar 1 ⟨0, by omega⟩ := by
    refine ⟨by omega, fun _ => Finset.univ.erase ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨Finset.notMem_erase _ _, by simp⟩
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · intro v; by_cases hv : v = ⟨0, by omega⟩
      · exact Or.inl hv
      · exact Or.inr ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
    · change ({Finset.univ} : Finset (Finset (Fin 6))) = _
      ext e
      simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.insert_erase (Finset.mem_univ _), exists_const]
      exact eq_comm
  have hlt := (h13.1 G1 G2 1 ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ (by omega) hstar1 hstar2).2.2
  have h1 := hyperstar_even_largest_eq G1 ⟨0, by omega⟩ ⟨2, rfl⟩ hstar1
  have h2 := hyperstar_even_largest_eq G2 ⟨0, by omega⟩ ⟨3, rfl⟩ hstar2
  -- For d = 1, (lam - 1)^k = 1 and lam > 1 implies lam = 2
  have hlam1 : largestHEigenvalue (by have := G1.hk; omega) (laplacianTensor G1) = 2 := by
    set lam := largestHEigenvalue (by have := G1.hk; omega) (laplacianTensor G1)
    have hgt1 : 1 < lam := by simpa using h1.2.1
    have hpow : (lam - 1) ^ 4 = 1 := by
      have heq := h1.2.2
      norm_num at heq
      have h4 : (lam - 1) ^ 4 = (lam - 1) ^ 3 * (lam - 1) := by ring
      rw [h4]
      exact heq
    have hpos : 0 ≤ lam - 1 := by linarith
    have : lam - 1 = 1 := by
      have h1pow : (1 : ℝ) ^ 4 = 1 := by norm_num
      exact (pow_left_inj₀ hpos (by norm_num) (by omega)).mp (hpow.trans h1pow.symm)
    linarith
  have hlam2 : largestHEigenvalue (by have := G2.hk; omega) (laplacianTensor G2) = 2 := by
    set lam := largestHEigenvalue (by have := G2.hk; omega) (laplacianTensor G2)
    have hgt1 : 1 < lam := by simpa using h2.2.1
    have hpow : (lam - 1) ^ 6 = 1 := by
      have heq := h2.2.2
      norm_num at heq
      have h6 : (lam - 1) ^ 6 = (lam - 1) ^ 5 * (lam - 1) := by ring
      rw [h6]
      exact heq
    have hpos : 0 ≤ lam - 1 := by linarith
    have : lam - 1 = 1 := by
      have h1pow : (1 : ℝ) ^ 6 = 1 := by norm_num
      exact (pow_left_inj₀ hpos (by norm_num) (by omega)).mp (hpow.trans h1pow.symm)
    linarith
  rw [hlam1, hlam2] at hlt
  exact lt_irrefl 2 hlt

-- ============================================================================
-- Part 6: Hyperstar H-Spectra (claims 14-17) and Refutations (claims 19, 23)
-- ============================================================================

private theorem hyperstar_heart_in_edge {k n d : ℕ} (G : KUniformHypergraph k n) (heart : Fin n)
    (hstar : G.IsHyperstar d heart) {e : Finset (Fin n)} (he : e ∈ G.edges) :
    heart ∈ e := by
  have hhi := (hyperstar_heart_incident G heart hstar).1
  have hmem : e ∈ G.incidentEdges heart := by rw [hhi]; exact he
  exact (Finset.mem_filter.mp hmem).2

private theorem hyperstar_edge_pendant_eq {k n d : ℕ} (G : KUniformHypergraph k n) (heart : Fin n)
    (hstar : G.IsHyperstar d heart) {lam : ℝ} {x : Fin n → ℝ}
    (hpair : IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x)
    (hne1 : lam ≠ 1) {e : Finset (Fin n)} (he : e ∈ G.edges) {i j : Fin n}
    (hie : i ∈ e) (hje : j ∈ e) (hi : i ≠ heart) (hj : j ≠ heart) :
    |x i| = |x j| ∧ (Odd k → x i = x j) :=
  prove_claim_1 G (hyperstar_isCored G heart hstar) lam x hpair hne1 e he i hie j hje
    (hyperstar_pendant_cored G heart hstar hi) (hyperstar_pendant_cored G heart hstar hj)

private theorem hyperstar_pendant_heart_rel_odd {k n d : ℕ} (G : KUniformHypergraph k n)
    (heart : Fin n) (hodd : Odd k) (hstar : G.IsHyperstar d heart) {lam : ℝ} {x : Fin n → ℝ}
    (hpair : IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x)
    (hne1 : lam ≠ 1) {j : Fin n} (hj : j ≠ heart) (hxj : x j ≠ 0) :
    x heart = (1 - lam) * x j := by
  obtain ⟨e, ⟨he, hje⟩, _⟩ := hyperstar_pendant_incident G heart hstar hj
  have eqj := cored_eq_laplacian G hpair he hje (hyperstar_pendant_cored G heart hstar hj)
  have hh_mem : heart ∈ e.erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm hj, hyperstar_heart_in_edge G heart hstar he⟩
  rw [← Finset.mul_prod_erase (e.erase j) x hh_mem] at eqj
  have hrest : ∀ s ∈ (e.erase j).erase heart, x s = x j := by
    intro s hs
    have hsh := (Finset.mem_erase.mp hs).1
    have hse := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
    exact (hyperstar_edge_pendant_eq G heart hstar hpair hne1 he hse hje hsh hj).2 hodd
  rw [Finset.prod_congr rfl hrest, Finset.prod_const] at eqj
  have hcard : ((e.erase j).erase heart).card = k - 2 := by
    rw [Finset.card_erase_of_mem hh_mem, Finset.card_erase_of_mem hje, G.uniform e he]
    have := G.hk; omega
  rw [hcard] at eqj
  have hk_split : k - 1 = (k - 2) + 1 := by have := G.hk; omega
  rw [hk_split, pow_succ] at eqj
  have hpow_ne : (x j) ^ (k - 2) ≠ 0 := pow_ne_zero (k - 2) hxj
  have hlin : (x heart - (1 - lam) * x j) * (x j) ^ (k - 2) = 0 := by linarith
  have := (mul_eq_zero.mp hlin).resolve_right hpow_ne
  linarith

private theorem hyperstar_pendant_heart_rel_even {k n d : ℕ} (G : KUniformHypergraph k n)
    (heart : Fin n) (heven : Even k) (hstar : G.IsHyperstar d heart) {lam : ℝ} {x : Fin n → ℝ}
    (hpair : IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x)
    (hne1 : lam ≠ 1) {j : Fin n} (hj : j ≠ heart) (hxj : x j ≠ 0) :
    |x heart| = |1 - lam| * |x j| := by
  obtain ⟨e, ⟨he, hje⟩, _⟩ := hyperstar_pendant_incident G heart hstar hj
  have eqj := cored_eq_laplacian G hpair he hje (hyperstar_pendant_cored G heart hstar hj)
  have hh_mem : heart ∈ e.erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm hj, hyperstar_heart_in_edge G heart hstar he⟩
  rw [← Finset.mul_prod_erase (e.erase j) x hh_mem] at eqj
  have habs_eq := congrArg abs eqj
  rw [abs_mul, abs_pow, abs_neg, abs_mul, Finset.abs_prod] at habs_eq
  have hrest : ∀ s ∈ (e.erase j).erase heart, |x s| = |x j| := by
    intro s hs
    have hsh := (Finset.mem_erase.mp hs).1
    have hse := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
    exact (hyperstar_edge_pendant_eq G heart hstar hpair hne1 he hse hje hsh hj).1
  rw [Finset.prod_congr rfl hrest, Finset.prod_const] at habs_eq
  have hcard : ((e.erase j).erase heart).card = k - 2 := by
    rw [Finset.card_erase_of_mem hh_mem, Finset.card_erase_of_mem hje, G.uniform e he]
    have := G.hk; omega
  rw [hcard] at habs_eq
  have hk_split : k - 1 = (k - 2) + 1 := by have := G.hk; omega
  rw [hk_split, pow_succ] at habs_eq
  have hpow_ne : |x j| ^ (k - 2) ≠ 0 := pow_ne_zero (k - 2) (abs_ne_zero.mpr hxj)
  have hsub : |lam - 1| = |1 - lam| := abs_sub_comm lam 1
  rw [hsub] at habs_eq
  have hlin : (|x heart| - |1 - lam| * |x j|) * |x j| ^ (k - 2) = 0 := by linarith
  have := (mul_eq_zero.mp hlin).resolve_right hpow_ne
  linarith

theorem prove_claim_14 : claim_14 := by
  intro k n G d heart _ hstar lam x hpair hne1
  constructor
  · intro i j hi hj ⟨e, he, hie, hje⟩
    have h := hyperstar_edge_pendant_eq G heart hstar hpair hne1 he hie hje hi hj
    exact ⟨h.2, fun _ => h.1⟩
  · intro i j hi hj hxi hxj
    constructor
    · intro hodd
      have eqi := hyperstar_pendant_heart_rel_odd G heart hodd hstar hpair hne1 hi hxi
      have eqj := hyperstar_pendant_heart_rel_odd G heart hodd hstar hpair hne1 hj hxj
      have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
      exact mul_left_cancel₀ hne (eqi.symm.trans eqj)
    · intro heven
      have eqi := hyperstar_pendant_heart_rel_even G heart heven hstar hpair hne1 hi hxi
      have eqj := hyperstar_pendant_heart_rel_even G heart heven hstar hpair hne1 hj hxj
      have hne : |1 - lam| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne1))
      exact mul_left_cancel₀ hne (eqi.symm.trans eqj)

private theorem hyperstar_construct_odd_eigenpair {k n d : ℕ} (G : KUniformHypergraph k n)
    (heart : Fin n) (hstar : G.IsHyperstar d heart)
    {r : ℕ} {lam c : ℝ} {S : Finset (Finset (Fin n))} {x : Fin n → ℝ}
    (hne1 : lam ≠ 1) (hc : c ≠ 0) (hSsub : S ⊆ G.edges) (hScard : S.card = r)
    (hroot : (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0)
    (hxheart : x heart = c * (1 - lam))
    (hxp : ∀ j : Fin n, j ≠ heart → x j = if ∃ e ∈ S, j ∈ e then c else 0) :
    IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x := by
  rw [isHEigenpair_laplacian_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrFun h0 heart
    rw [hxheart] at this
    exact mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hne1)) this
  · intro v
    by_cases hv : v = heart
    · subst hv
      have hhi := hyperstar_heart_incident G v hstar
      rw [hhi.1, hhi.2, hxheart, mul_pow]
      have hsum : ∑ e ∈ G.edges, ∏ s ∈ e.erase v, x s = (r : ℝ) * c ^ (k - 1) := by
        have hterm : ∀ e ∈ G.edges, ∏ s ∈ e.erase v, x s = if e ∈ S then c ^ (k - 1) else 0 := by
          intro e he
          by_cases heS : e ∈ S
          · simp only [heS, ↓reduceIte]
            have hval : ∀ s ∈ e.erase v, x s = c := by
              intro s hs
              rw [hxp s (Finset.mem_erase.mp hs).1]
              have hex : ∃ e' ∈ S, s ∈ e' := ⟨e, heS, (Finset.mem_erase.mp hs).2⟩
              simp [hex]
            rw [Finset.prod_congr rfl hval, Finset.prod_const,
              Finset.card_erase_of_mem (hyperstar_heart_in_edge G v hstar he), G.uniform e he]
          · simp only [heS, ↓reduceIte]
            have hcard : (e.erase v).card = k - 1 := by
              rw [Finset.card_erase_of_mem (hyperstar_heart_in_edge G v hstar he), G.uniform e he]
            have hpos : 0 < (e.erase v).card := by have := G.hk; omega
            obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
            refine Finset.prod_eq_zero hs ?_
            have hsne : s ≠ v := (Finset.mem_erase.mp hs).1
            have hse : s ∈ e := (Finset.mem_erase.mp hs).2
            rw [hxp s hsne]
            have hnot : ¬ ∃ e' ∈ S, s ∈ e' := by
              rintro ⟨e', he'S, hse'⟩
              obtain ⟨e0, _, huniq⟩ := hyperstar_pendant_incident G v hstar hsne
              have heq1 : e = e0 := huniq e ⟨he, hse⟩
              have heq2 : e' = e0 := huniq e' ⟨hSsub he'S, hse'⟩
              rw [heq1, ← heq2] at heS
              exact heS he'S
            simp [hnot]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub,
          Finset.sum_const, hScard, nsmul_eq_mul]
      rw [hsum]
      have : (lam - (d : ℝ)) * (c ^ (k - 1) * (1 - lam) ^ (k - 1)) =
          c ^ (k - 1) * ((lam - (d : ℝ)) * (1 - lam) ^ (k - 1)) := by ring
      rw [this]
      have hmul : c ^ (k - 1) * ((lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ)) = 0 := by
        rw [hroot, mul_zero]
      linarith
    · obtain ⟨e, ⟨he, hve⟩, huniq⟩ := hyperstar_pendant_incident G heart hstar hv
      have hcored_v := hyperstar_pendant_cored G heart hstar hv
      rw [hcored_v, incidentEdges_of_cored G he hve hcored_v, Finset.sum_singleton, Nat.cast_one]
      have hh_mem : heart ∈ e.erase v :=
        Finset.mem_erase.mpr ⟨Ne.symm hv, hyperstar_heart_in_edge G heart hstar he⟩
      rw [← Finset.mul_prod_erase (e.erase v) x hh_mem, hxheart]
      have hex_iff : (∃ e' ∈ S, v ∈ e') ↔ e ∈ S := by
        constructor
        · rintro ⟨e', he'S, hve'⟩
          have : e' = e := (huniq e' ⟨hSsub he'S, hve'⟩).trans (huniq e ⟨he, hve⟩).symm
          rwa [← this]
        · intro heS; exact ⟨e, heS, hve⟩
      rw [hxp v hv]
      by_cases heS : e ∈ S
      · simp only [hex_iff, heS, ↓reduceIte]
        have hrest : ∀ s ∈ (e.erase v).erase heart, x s = c := by
          intro s hs
          have hsh := (Finset.mem_erase.mp hs).1
          have hse := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
          rw [hxp s hsh]
          simp only [show ∃ e' ∈ S, s ∈ e' from ⟨e, heS, hse⟩, ↓reduceIte]
        rw [Finset.prod_congr rfl hrest, Finset.prod_const]
        have hcard : ((e.erase v).erase heart).card = k - 2 := by
          rw [Finset.card_erase_of_mem hh_mem, Finset.card_erase_of_mem hve, G.uniform e he]
          have := G.hk; omega
        rw [hcard]
        have hk_split : k - 1 = (k - 2) + 1 := by have := G.hk; omega
        rw [hk_split, pow_succ]; ring
      · simp only [hex_iff, heS, ↓reduceIte]
        rw [zero_pow (by have := G.hk; omega), mul_zero]
        have hcard : ((e.erase v).erase heart).card = k - 2 := by
          rw [Finset.card_erase_of_mem hh_mem, Finset.card_erase_of_mem hve, G.uniform e he]
          have := G.hk; omega
        have hpos : 0 < ((e.erase v).erase heart).card := by have := G.hk; omega
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
        have hsh := (Finset.mem_erase.mp hs).1
        have hse := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
        have hxs0 : x s = 0 := by
          rw [hxp s hsh]
          have hnot : ¬ ∃ e' ∈ S, s ∈ e' := by
            rintro ⟨e', he'S, hse'⟩
            obtain ⟨e0, _, huniq_s⟩ := hyperstar_pendant_incident G heart hstar hsh
            have : e' = e := (huniq_s e' ⟨hSsub he'S, hse'⟩).trans (huniq_s e ⟨he, hse⟩).symm
            rw [this] at he'S; exact heS he'S
          simp [hnot]
        rw [Finset.prod_eq_zero hs hxs0, mul_zero, neg_zero]

private theorem hyperstar_analyze_odd_eigenpair {k n d : ℕ} (G : KUniformHypergraph k n)
    (heart : Fin n) (hodd : Odd k) (hd : 2 ≤ d) (hstar : G.IsHyperstar d heart)
    {lam : ℝ} {x : Fin n → ℝ}
    (hpair : IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x)
    (hne1 : lam ≠ 1) :
    ∃ (r : ℕ) (c : ℝ) (S : Finset (Finset (Fin n))),
      r ≤ d ∧ c ≠ 0 ∧ S ⊆ G.edges ∧ S.card = r ∧
      (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0 ∧
      x heart = c * (1 - lam) ∧
      ∀ j : Fin n, j ≠ heart → x j = if ∃ e ∈ S, j ∈ e then c else 0 := by
  classical
  have h51 := prove_claim_14 G d heart hd hstar lam x hpair hne1
  let S : Finset (Finset (Fin n)) := G.edges.filter (fun e => ∃ v ∈ e.erase heart, x v ≠ 0)
  have hSsub : S ⊆ G.edges := Finset.filter_subset _ _
  have hScard_le : S.card ≤ d := by
    have hhi := hyperstar_heart_incident G heart hstar
    have hGcard : G.edges.card = d := by rw [← hhi.1]; exact hhi.2
    rw [← hGcard]
    exact Finset.card_le_card hSsub
  have hxeq := (isHEigenpair_laplacian_iff G lam x).mp hpair
  by_cases hSemp : S = ∅
  · have hp0 : ∀ j : Fin n, j ≠ heart → x j = 0 := by
      intro j hj
      by_contra hxj
      obtain ⟨e, ⟨he, hje⟩, _⟩ := hyperstar_pendant_incident G heart hstar hj
      have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, ⟨j, Finset.mem_erase.mpr ⟨hj, hje⟩, hxj⟩⟩
      rw [hSemp] at heS
      exact Finset.notMem_empty e heS
    have hxh_ne : x heart ≠ 0 := by
      intro h0
      apply hxeq.1
      funext v
      by_cases hv : v = heart
      · rw [hv]; exact h0
      · exact hp0 v hv
    have heq_h := hxeq.2 heart
    have hhi := hyperstar_heart_incident G heart hstar
    rw [hhi.1, hhi.2] at heq_h
    have hsum0 : ∑ e ∈ G.edges, ∏ s ∈ e.erase heart, x s = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hcard : (e.erase heart).card = k - 1 := by
        rw [Finset.card_erase_of_mem (hyperstar_heart_in_edge G heart hstar he), G.uniform e he]
      have hpos : 0 < (e.erase heart).card := by have := G.hk; omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      exact Finset.prod_eq_zero hs (hp0 s (Finset.mem_erase.mp hs).1)
    rw [hsum0, neg_zero] at heq_h
    have hlam_eq : lam = (d : ℝ) := by
      have := (mul_eq_zero.mp heq_h).resolve_right (pow_ne_zero _ hxh_ne)
      linarith
    let c : ℝ := x heart / (1 - lam)
    have hc : c ≠ 0 := div_ne_zero hxh_ne (sub_ne_zero.mpr (Ne.symm hne1))
    refine ⟨0, c, ∅, by omega, hc, Finset.empty_subset _, Finset.card_empty, ?_, ?_, ?_⟩
    · rw [hlam_eq]; simp
    · dsimp only [c]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hne1))).symm
    · intro j hj; simp [hp0 j hj]
  · obtain ⟨e0, he0S⟩ := Finset.nonempty_iff_ne_empty.mpr hSemp
    obtain ⟨v0, hv0_mem, hxv0⟩ := (Finset.mem_filter.mp he0S).2
    have hv0_ne : v0 ≠ heart := (Finset.mem_erase.mp hv0_mem).1
    let c : ℝ := x v0
    have hc : c ≠ 0 := hxv0
    have hxheart : x heart = c * (1 - lam) := by
      have := hyperstar_pendant_heart_rel_odd G heart hodd hstar hpair hne1 hv0_ne hxv0
      linarith
    have hall_S : ∀ e ∈ S, ∀ j ∈ e.erase heart, x j = c := by
      intro e heS j hj
      obtain ⟨u, hu_mem, hxu⟩ := (Finset.mem_filter.mp heS).2
      have hje := (Finset.mem_erase.mp hj).2
      have hue := (Finset.mem_erase.mp hu_mem).2
      have hjh := (Finset.mem_erase.mp hj).1
      have huh := (Finset.mem_erase.mp hu_mem).1
      have hju : x j = x u :=
        (hyperstar_edge_pendant_eq G heart hstar hpair hne1 (hSsub heS) hje hue hjh huh).2 hodd
      have huv0 : x u = x v0 := (h51.2 u v0 huh hv0_ne hxu hxv0).1 hodd
      exact hju.trans huv0
    have hxp : ∀ j : Fin n, j ≠ heart → x j = if ∃ e ∈ S, j ∈ e then c else 0 := by
      intro j hj
      by_cases hex : ∃ e ∈ S, j ∈ e
      · simp only [hex, ↓reduceIte]
        rcases hex with ⟨e, heS, hje⟩
        exact hall_S e heS j (Finset.mem_erase.mpr ⟨hj, hje⟩)
      · simp only [hex, ↓reduceIte]
        by_contra hxj
        obtain ⟨e, ⟨he, hje⟩, _⟩ := hyperstar_pendant_incident G heart hstar hj
        exact hex ⟨e, Finset.mem_filter.mpr ⟨he, ⟨j, Finset.mem_erase.mpr ⟨hj, hje⟩, hxj⟩⟩, hje⟩
    have heq_h := hxeq.2 heart
    have hhi := hyperstar_heart_incident G heart hstar
    rw [hhi.1, hhi.2, hxheart, mul_pow] at heq_h
    have hsum : ∑ e ∈ G.edges, ∏ s ∈ e.erase heart, x s = (S.card : ℝ) * c ^ (k - 1) := by
      have hterm : ∀ e ∈ G.edges, ∏ s ∈ e.erase heart, x s = if e ∈ S then c ^ (k - 1) else 0 := by
        intro e he
        by_cases heS : e ∈ S
        · simp only [heS, ↓reduceIte]
          rw [Finset.prod_congr rfl (hall_S e heS), Finset.prod_const,
            Finset.card_erase_of_mem (hyperstar_heart_in_edge G heart hstar he), G.uniform e he]
        · simp only [heS, ↓reduceIte]
          have hcard : (e.erase heart).card = k - 1 := by
            rw [Finset.card_erase_of_mem (hyperstar_heart_in_edge G heart hstar he), G.uniform e he]
          have hpos : 0 < (e.erase heart).card := by have := G.hk; omega
          obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
          refine Finset.prod_eq_zero hs ?_
          by_contra hxs
          exact heS (Finset.mem_filter.mpr ⟨he, ⟨s, hs, hxs⟩⟩)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at heq_h
    have hroot : (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (S.card : ℝ) = 0 := by
      have hlin : c ^ (k - 1) * ((lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (S.card : ℝ)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hlin).resolve_left (pow_ne_zero _ hc)
    exact ⟨S.card, c, S, hScard_le, hc, hSsub, rfl, hroot, hxheart, hxp⟩

theorem prove_claim_15 : claim_15 := by
  intro k n G d heart hodd hd hstar
  have hhi := hyperstar_heart_incident G heart hstar
  have hGcard : G.edges.card = d := by rw [← hhi.1]; exact hhi.2
  constructor
  · intro lam hne1
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨r, _, _, hr, _, _, _, hroot, _, _⟩ :=
        hyperstar_analyze_odd_eigenpair G heart hodd hd hstar hx hne1
      exact ⟨r, hr, hroot⟩
    · rintro ⟨r, hr, hroot⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show r ≤ G.edges.card by rw [hGcard]; exact hr)
      classical
      let x : Fin n → ℝ := fun v =>
        if v = heart then 1 - lam else if ∃ e ∈ S, v ∈ e then 1 else 0
      refine ⟨x, hyperstar_construct_odd_eigenpair G heart hstar hne1 one_ne_zero hSsub hScard
        hroot (by simp [x]) (fun j hj => by simp [x, hj])⟩
  · intro r lam hr hne1 hroot x
    constructor
    · intro hpair
      obtain ⟨r', c, S, _, hc, hSsub, hScard, hroot', hxh, hxp⟩ :=
        hyperstar_analyze_odd_eigenpair G heart hodd hd hstar hpair hne1
      have hreq : r' = r := by
        have : (r' : ℝ) = (r : ℝ) := by linarith
        exact Nat.cast_injective this
      rw [hreq] at hScard
      exact ⟨c, S, hc, hSsub, hScard, hxh, hxp⟩
    · rintro ⟨c, S, hc, hSsub, hScard, hxh, hxp⟩
      exact hyperstar_construct_odd_eigenpair G heart hstar hne1 hc hSsub hScard hroot hxh hxp

private theorem prod_pm_one_eq {α : Type*} [DecidableEq α] (s : Finset α) (y : α → ℝ)
    (hpm : ∀ a ∈ s, y a = 1 ∨ y a = -1) :
    ∏ a ∈ s, y a = (-1 : ℝ) ^ (s.filter (fun a => y a = -1)).card := by
  have hrew : ∀ a ∈ s, y a = if y a = -1 then (-1 : ℝ) else 1 := by
    intro a ha
    rcases hpm a ha with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; simp
  rw [Finset.prod_congr rfl hrew, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]

private theorem hyperstar_construct_even_eigenpair {k n d : ℕ} (G : KUniformHypergraph k n)
    (heart : Fin n) (heven : Even k) (hstar : G.IsHyperstar d heart)
    {r : ℕ} {lam c : ℝ} {S : Finset (Finset (Fin n))} {y x : Fin n → ℝ}
    (hne1 : lam ≠ 1) (hc : c ≠ 0) (hSsub : S ⊆ G.edges) (hScard : S.card = r)
    (hroot : (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0)
    (hyheart : y heart = 1 - lam)
    (hyS : ∀ e ∈ S, (∀ j ∈ e.erase heart, y j = 1 ∨ y j = -1) ∧
      Even ((e.erase heart).filter (fun j => y j = -1)).card)
    (hy0 : ∀ j : Fin n, j ≠ heart → (∀ e ∈ S, j ∉ e) → y j = 0)
    (hxy : ∀ v : Fin n, x v = c * y v) :
    IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x := by
  have hxeq_fun : x = fun v => c * y v := funext hxy
  rw [hxeq_fun]
  refine isHEigenpair_smul _ _ lam c hc y ?_
  have hk1_odd : Odd (k - 1) := by
    rcases heven with ⟨m, hm⟩; have := G.hk; exact ⟨m - 1, by omega⟩
  rw [isHEigenpair_laplacian_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrFun h0 heart
    rw [hyheart] at this
    exact sub_ne_zero.mpr (Ne.symm hne1) this
  · intro v
    by_cases hv : v = heart
    · subst hv
      have hhi := hyperstar_heart_incident G v hstar
      rw [hhi.1, hhi.2, hyheart]
      have hsum : ∑ e ∈ G.edges, ∏ s ∈ e.erase v, y s = (r : ℝ) := by
        have hterm : ∀ e ∈ G.edges, ∏ s ∈ e.erase v, y s = if e ∈ S then 1 else 0 := by
          intro e he
          by_cases heS : e ∈ S
          · simp only [heS, ↓reduceIte]
            rw [prod_pm_one_eq (e.erase v) y (hyS e heS).1, (hyS e heS).2.neg_one_pow]
          · simp only [heS, ↓reduceIte]
            have hcard : (e.erase v).card = k - 1 := by
              rw [Finset.card_erase_of_mem (hyperstar_heart_in_edge G v hstar he), G.uniform e he]
            have hpos : 0 < (e.erase v).card := by have := G.hk; omega
            obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
            refine Finset.prod_eq_zero hs (hy0 s (Finset.mem_erase.mp hs).1 ?_)
            intro e' he'S hse'
            obtain ⟨e0, _, huniq⟩ := hyperstar_pendant_incident G v hstar (Finset.mem_erase.mp hs).1
            have : e' = e := (huniq e' ⟨hSsub he'S, hse'⟩).trans (huniq e ⟨he, (Finset.mem_erase.mp hs).2⟩).symm
            rw [this] at he'S; exact heS he'S
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub,
          Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
      rw [hsum]
      linarith
    · obtain ⟨e, ⟨he, hve⟩, huniq⟩ := hyperstar_pendant_incident G heart hstar hv
      have hcored_v := hyperstar_pendant_cored G heart hstar hv
      rw [hcored_v, incidentEdges_of_cored G he hve hcored_v, Finset.sum_singleton, Nat.cast_one]
      have hh_mem : heart ∈ e.erase v :=
        Finset.mem_erase.mpr ⟨Ne.symm hv, hyperstar_heart_in_edge G heart hstar he⟩
      rw [← Finset.mul_prod_erase (e.erase v) y hh_mem, hyheart]
      by_cases heS : e ∈ S
      · have hprod_all : ∏ s ∈ e.erase heart, y s = 1 := by
          rw [prod_pm_one_eq (e.erase heart) y (hyS e heS).1, (hyS e heS).2.neg_one_pow]
        have hv_mem : v ∈ e.erase heart := Finset.mem_erase.mpr ⟨hv, hve⟩
        have hswap : (e.erase v).erase heart = (e.erase heart).erase v := Finset.erase_right_comm
        rw [hswap]
        have hmul := Finset.mul_prod_erase (e.erase heart) y hv_mem
        rw [hprod_all] at hmul
        have hyv_pm := (hyS e heS).1 v hv_mem
        have hyv_sq : (y v) ^ 2 = 1 := by rcases hyv_pm with h | h <;> rw [h] <;> norm_num
        have hyv_pow : (y v) ^ (k - 1) = y v := by
          rcases hyv_pm with h1 | h2
          · rw [h1, one_pow]
          · rw [h2, hk1_odd.neg_one_pow]
        have hprod_rest : ∏ s ∈ (e.erase heart).erase v, y s = y v := by
          have : y v * (y v * ∏ s ∈ (e.erase heart).erase v, y s) = y v * 1 := by rw [hmul]
          have hsq : y v * (y v * ∏ s ∈ (e.erase heart).erase v, y s) =
              (y v) ^ 2 * ∏ s ∈ (e.erase heart).erase v, y s := by ring
          rw [hsq, hyv_sq, one_mul, mul_one] at this
          exact this
        rw [hprod_rest, hyv_pow]
        ring
      · have hyv0 : y v = 0 := by
          refine hy0 v hv fun e' he'S hve' => ?_
          have : e' = e := (huniq e' ⟨hSsub he'S, hve'⟩).trans (huniq e ⟨he, hve⟩).symm
          rw [this] at he'S; exact heS he'S
        rw [hyv0, zero_pow (by have := G.hk; omega), mul_zero]
        have hcard : ((e.erase v).erase heart).card = k - 2 := by
          rw [Finset.card_erase_of_mem hh_mem, Finset.card_erase_of_mem hve, G.uniform e he]
          have := G.hk; omega
        have hpos : 0 < ((e.erase v).erase heart).card := by have := G.hk; omega
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
        have hsh := (Finset.mem_erase.mp hs).1
        have hse := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
        have hys0 : y s = 0 := by
          refine hy0 s hsh fun e' he'S hse' => ?_
          obtain ⟨e0, _, huniq_s⟩ := hyperstar_pendant_incident G heart hstar hsh
          have : e' = e := (huniq_s e' ⟨hSsub he'S, hse'⟩).trans (huniq_s e ⟨he, hse⟩).symm
          rw [this] at he'S; exact heS he'S
        rw [Finset.prod_eq_zero hs hys0, mul_zero, neg_zero]

private theorem hyperstar_analyze_even_eigenpair {k n d : ℕ} (G : KUniformHypergraph k n)
    (heart : Fin n) (heven : Even k) (hd : 2 ≤ d) (hstar : G.IsHyperstar d heart)
    {lam : ℝ} {x : Fin n → ℝ}
    (hpair : IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam x)
    (hne1 : lam ≠ 1) :
    ∃ (r : ℕ) (c : ℝ) (S : Finset (Finset (Fin n))) (y : Fin n → ℝ),
      r ≤ d ∧ c ≠ 0 ∧ S ⊆ G.edges ∧ S.card = r ∧
      (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (r : ℝ) = 0 ∧
      y heart = 1 - lam ∧
      (∀ e ∈ S, (∀ j ∈ e.erase heart, y j = 1 ∨ y j = -1) ∧
        Even ((e.erase heart).filter (fun j => y j = -1)).card) ∧
      (∀ j : Fin n, j ≠ heart → (∀ e ∈ S, j ∉ e) → y j = 0) ∧
      ∀ v : Fin n, x v = c * y v := by
  classical
  have hk1_odd : Odd (k - 1) := by
    rcases heven with ⟨m, hm⟩; have := G.hk; exact ⟨m - 1, by omega⟩
  have h51 := prove_claim_14 G d heart hd hstar lam x hpair hne1
  let S : Finset (Finset (Fin n)) := G.edges.filter (fun e => ∃ v ∈ e.erase heart, x v ≠ 0)
  have hSsub : S ⊆ G.edges := Finset.filter_subset _ _
  have hhi := hyperstar_heart_incident G heart hstar
  have hGcard : G.edges.card = d := by rw [← hhi.1]; exact hhi.2
  have hScard_le : S.card ≤ d := by rw [← hGcard]; exact Finset.card_le_card hSsub
  have hxeq := (isHEigenpair_laplacian_iff G lam x).mp hpair
  by_cases hSemp : S = ∅
  · have hp0 : ∀ j : Fin n, j ≠ heart → x j = 0 := by
      intro j hj
      by_contra hxj
      obtain ⟨e, ⟨he, hje⟩, _⟩ := hyperstar_pendant_incident G heart hstar hj
      have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, ⟨j, Finset.mem_erase.mpr ⟨hj, hje⟩, hxj⟩⟩
      rw [hSemp] at heS
      exact Finset.notMem_empty e heS
    have hxh_ne : x heart ≠ 0 := by
      intro h0
      apply hxeq.1
      funext v
      by_cases hv : v = heart
      · rw [hv]; exact h0
      · exact hp0 v hv
    have heq_h := hxeq.2 heart
    rw [hhi.1, hhi.2] at heq_h
    have hsum0 : ∑ e ∈ G.edges, ∏ s ∈ e.erase heart, x s = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hcard : (e.erase heart).card = k - 1 := by
        rw [Finset.card_erase_of_mem (hyperstar_heart_in_edge G heart hstar he), G.uniform e he]
      have hpos : 0 < (e.erase heart).card := by have := G.hk; omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      exact Finset.prod_eq_zero hs (hp0 s (Finset.mem_erase.mp hs).1)
    rw [hsum0, neg_zero] at heq_h
    have hlam_eq : lam = (d : ℝ) := by
      have := (mul_eq_zero.mp heq_h).resolve_right (pow_ne_zero _ hxh_ne)
      linarith
    let c : ℝ := x heart / (1 - lam)
    have hc : c ≠ 0 := div_ne_zero hxh_ne (sub_ne_zero.mpr (Ne.symm hne1))
    let y : Fin n → ℝ := fun v => if v = heart then 1 - lam else 0
    refine ⟨0, c, ∅, y, by omega, hc, Finset.empty_subset _, Finset.card_empty, ?_, by simp [y],
      by intro e he; exact absurd he (Finset.notMem_empty e), fun j hj _ => by simp [y, hj], ?_⟩
    · rw [hlam_eq]; simp
    · intro v
      by_cases hv : v = heart
      · subst hv; simp only [y, ↓reduceIte, c]
        exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hne1))).symm
      · simp only [y, hv, ↓reduceIte, mul_zero]; exact hp0 v hv
  · obtain ⟨e0, he0S⟩ := Finset.nonempty_iff_ne_empty.mpr hSemp
    obtain ⟨v0, hv0_mem, hxv0⟩ := (Finset.mem_filter.mp he0S).2
    have hv0_ne : v0 ≠ heart := (Finset.mem_erase.mp hv0_mem).1
    have habs_h := hyperstar_pendant_heart_rel_even G heart heven hstar hpair hne1 hv0_ne hxv0
    have hxh_ne : x heart ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at habs_h
      exact mul_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne1))) (abs_ne_zero.mpr hxv0) habs_h.symm
    let c : ℝ := x heart / (1 - lam)
    have hc : c ≠ 0 := div_ne_zero hxh_ne (sub_ne_zero.mpr (Ne.symm hne1))
    have hc_abs : |c| = |x v0| := by
      dsimp only [c]
      rw [abs_div, habs_h, mul_div_cancel_left₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne1)))]
    let y : Fin n → ℝ := fun v => c⁻¹ * x v
    have hpair_y : IsHEigenpair (by have := G.hk; omega) (laplacianTensor G) lam y :=
      isHEigenpair_smul _ _ lam c⁻¹ (inv_ne_zero hc) x hpair
    have hyheart : y heart = 1 - lam := by
      dsimp only [y, c]
      have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
      field_simp [hne, hxh_ne]
    have hxy : ∀ v : Fin n, x v = c * y v := fun v => by
      dsimp only [y]; rw [mul_inv_cancel_left₀ hc]
    have hyS : ∀ e ∈ S, (∀ j ∈ e.erase heart, y j = 1 ∨ y j = -1) ∧
        Even ((e.erase heart).filter (fun j => y j = -1)).card := by
      intro e heS
      obtain ⟨u, hu_mem, hxu⟩ := (Finset.mem_filter.mp heS).2
      have hpm : ∀ j ∈ e.erase heart, y j = 1 ∨ y j = -1 := by
        intro j hj
        have hje := (Finset.mem_erase.mp hj).2
        have hue := (Finset.mem_erase.mp hu_mem).2
        have hjh := (Finset.mem_erase.mp hj).1
        have huh := (Finset.mem_erase.mp hu_mem).1
        have hju : |x j| = |x u| :=
          (hyperstar_edge_pendant_eq G heart hstar hpair hne1 (hSsub heS) hje hue hjh huh).1
        have huv0 : |x u| = |x v0| := (h51.2 u v0 huh hv0_ne hxu hxv0).2 heven
        have hyj_abs : |y j| = 1 := by
          dsimp only [y]
          rw [abs_mul, abs_inv, hju, huv0, ← hc_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hc)]
        exact abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hyj_abs
      refine ⟨hpm, ?_⟩
      -- Use the equation at u to show prod_{s in e \ {heart}} y s = 1
      have huh := (Finset.mem_erase.mp hu_mem).1
      have hue := (Finset.mem_erase.mp hu_mem).2
      have equ := cored_eq_laplacian G hpair_y (hSsub heS) hue (hyperstar_pendant_cored G heart hstar huh)
      have hh_mem : heart ∈ e.erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm huh, hyperstar_heart_in_edge G heart hstar (hSsub heS)⟩
      rw [← Finset.mul_prod_erase (e.erase u) y hh_mem, hyheart] at equ
      have hswap : (e.erase u).erase heart = (e.erase heart).erase u := Finset.erase_right_comm
      rw [hswap] at equ
      have hyu_pm := hpm u hu_mem
      have hyu_pow : (y u) ^ (k - 1) = y u := by
        rcases hyu_pm with h1 | h2
        · rw [h1, one_pow]
        · rw [h2, hk1_odd.neg_one_pow]
      rw [hyu_pow] at equ
      have hne_1l : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
      have hprod_rest : ∏ s ∈ (e.erase heart).erase u, y s = y u := by
        have hlin : (1 - lam) * (∏ s ∈ (e.erase heart).erase u, y s - y u) = 0 := by linarith
        have := (mul_eq_zero.mp hlin).resolve_left hne_1l
        linarith
      have hprod_all : ∏ s ∈ e.erase heart, y s = 1 := by
        rw [← Finset.mul_prod_erase (e.erase heart) y hu_mem, hprod_rest]
        rcases hyu_pm with h | h <;> rw [h] <;> norm_num
      rw [prod_pm_one_eq (e.erase heart) y hpm] at hprod_all
      by_contra hnot_even
      have hodd_cnt := Nat.not_even_iff_odd.mp hnot_even
      rw [hodd_cnt.neg_one_pow] at hprod_all
      norm_num at hprod_all
    have hy0 : ∀ j : Fin n, j ≠ heart → (∀ e ∈ S, j ∉ e) → y j = 0 := by
      intro j hj hnot
      dsimp only [y]
      have hxj0 : x j = 0 := by
        by_contra hxj
        obtain ⟨e, ⟨he, hje⟩, _⟩ := hyperstar_pendant_incident G heart hstar hj
        exact hnot e (Finset.mem_filter.mpr ⟨he, ⟨j, Finset.mem_erase.mpr ⟨hj, hje⟩, hxj⟩⟩) hje
      rw [hxj0, mul_zero]
    have hyeq := ((isHEigenpair_laplacian_iff G lam y).mp hpair_y).2 heart
    rw [hhi.1, hhi.2, hyheart] at hyeq
    have hsum : ∑ e ∈ G.edges, ∏ s ∈ e.erase heart, y s = (S.card : ℝ) := by
      have hterm : ∀ e ∈ G.edges, ∏ s ∈ e.erase heart, y s = if e ∈ S then 1 else 0 := by
        intro e he
        by_cases heS : e ∈ S
        · simp only [heS, ↓reduceIte]
          rw [prod_pm_one_eq (e.erase heart) y (hyS e heS).1, (hyS e heS).2.neg_one_pow]
        · simp only [heS, ↓reduceIte]
          have hcard : (e.erase heart).card = k - 1 := by
            rw [Finset.card_erase_of_mem (hyperstar_heart_in_edge G heart hstar he), G.uniform e he]
          have hpos : 0 < (e.erase heart).card := by have := G.hk; omega
          obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
          refine Finset.prod_eq_zero hs (hy0 s (Finset.mem_erase.mp hs).1 ?_)
          intro e' he'S hse'
          obtain ⟨e1, _, huniq⟩ := hyperstar_pendant_incident G heart hstar (Finset.mem_erase.mp hs).1
          have : e' = e := (huniq e' ⟨hSsub he'S, hse'⟩).trans (huniq e ⟨he, (Finset.mem_erase.mp hs).2⟩).symm
          rw [this] at he'S; exact heS he'S
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum] at hyeq
    have hroot : (lam - (d : ℝ)) * (1 - lam) ^ (k - 1) + (S.card : ℝ) = 0 := by linarith
    exact ⟨S.card, c, S, y, hScard_le, hc, hSsub, rfl, hroot, hyheart, hyS, hy0, hxy⟩

theorem prove_claim_16 : claim_16 := by
  intro k n G d heart heven hd hstar
  have hhi := hyperstar_heart_incident G heart hstar
  have hGcard : G.edges.card = d := by rw [← hhi.1]; exact hhi.2
  constructor
  · intro lam hne1
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨r, _, _, _, hr, _, _, _, hroot, _, _, _, _⟩ :=
        hyperstar_analyze_even_eigenpair G heart heven hd hstar hx hne1
      exact ⟨r, hr, hroot⟩
    · rintro ⟨r, hr, hroot⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show r ≤ G.edges.card by rw [hGcard]; exact hr)
      classical
      let y : Fin n → ℝ := fun v =>
        if v = heart then 1 - lam else if ∃ e ∈ S, v ∈ e then 1 else 0
      refine ⟨y, hyperstar_construct_even_eigenpair (y := y) G heart heven hstar hne1 one_ne_zero
        hSsub hScard hroot (by simp [y]) ?_ ?_ (fun v => by simp)⟩
      · intro e heS
        refine ⟨fun j hj => Or.inl (by
          simp only [y, (Finset.mem_erase.mp hj).1, ↓reduceIte]
          simp [show ∃ e' ∈ S, j ∈ e' from ⟨e, heS, (Finset.mem_erase.mp hj).2⟩]), ?_⟩
        have hemp : (e.erase heart).filter (fun j => y j = -1) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hj
          simp only [y, (Finset.mem_erase.mp hj).1, ↓reduceIte,
            show ∃ e' ∈ S, j ∈ e' from ⟨e, heS, (Finset.mem_erase.mp hj).2⟩]
          norm_num
        rw [hemp, Finset.card_empty]
        exact ⟨0, rfl⟩
      · intro j hj hnot
        simp only [y, hj, ↓reduceIte]
        have hnot' : ¬ ∃ e ∈ S, j ∈ e := by rintro ⟨e, heS, hje⟩; exact hnot e heS hje
        simp [hnot']
  · intro r lam hr hne1 hroot x
    constructor
    · intro hpair
      obtain ⟨r', c, S, y, _, hc, hSsub, hScard, hroot', hyh, hyS, hy0, hxy⟩ :=
        hyperstar_analyze_even_eigenpair G heart heven hd hstar hpair hne1
      have hreq : r' = r := by
        have : (r' : ℝ) = (r : ℝ) := by linarith
        exact Nat.cast_injective this
      rw [hreq] at hScard
      exact ⟨c, S, y, hc, hSsub, hScard, hyh, hyS, hy0, hxy⟩
    · rintro ⟨c, S, y, hc, hSsub, hScard, hyh, hyS, hy0, hxy⟩
      exact hyperstar_construct_even_eigenpair G heart heven hstar hne1 hc hSsub hScard hroot
        hyh hyS hy0 hxy

theorem prove_claim_17 : claim_17 := by
  intro k n G d heart hd hstar x hxne
  have hhi := hyperstar_heart_incident G heart hstar
  rw [isHEigenpair_laplacian_iff]
  constructor
  · rintro ⟨_, heqs⟩
    have hxh0 : x heart = 0 := by
      by_contra hxh
      have hzero_edge : ∀ e ∈ G.edges, ∏ s ∈ e.erase heart, x s = 0 := by
        intro e he
        have hcard : (e.erase heart).card = k - 1 := by
          rw [Finset.card_erase_of_mem (hyperstar_heart_in_edge G heart hstar he), G.uniform e he]
        have hpos : 0 < (e.erase heart).card := by have := G.hk; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        have hjh := (Finset.mem_erase.mp hj).1
        have hje := (Finset.mem_erase.mp hj).2
        have eqj := heqs j
        have hcored_j := hyperstar_pendant_cored G heart hstar hjh
        rw [hcored_j, incidentEdges_of_cored G he hje hcored_j, Finset.sum_singleton,
          Nat.cast_one, sub_self, zero_mul] at eqj
        have hh_mem : heart ∈ e.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjh, hyperstar_heart_in_edge G heart hstar he⟩
        rw [← Finset.mul_prod_erase (e.erase j) x hh_mem] at eqj
        have hprod0 : ∏ s ∈ (e.erase j).erase heart, x s = 0 :=
          (mul_eq_zero.mp (by linarith)).resolve_left hxh
        rw [← Finset.mul_prod_erase (e.erase heart) x hj, ← Finset.erase_right_comm, hprod0,
          mul_zero]
      have heqh := heqs heart
      rw [hhi.1, hhi.2, Finset.sum_eq_zero hzero_edge, neg_zero] at heqh
      have h1d : (1 : ℝ) - (d : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact hxh (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heqh).resolve_left h1d))
    refine ⟨hxh0, ?_⟩
    have heqh := heqs heart
    rw [hhi.1, hhi.2, hxh0, zero_pow (by have := G.hk; omega), mul_zero] at heqh
    linarith
  · rintro ⟨hxh0, hsum0⟩
    refine ⟨hxne, fun v => ?_⟩
    by_cases hv : v = heart
    · subst hv
      rw [hhi.1, hhi.2, hxh0, zero_pow (by have := G.hk; omega), mul_zero, hsum0, neg_zero]
    · obtain ⟨e, ⟨he, hve⟩, _⟩ := hyperstar_pendant_incident G heart hstar hv
      have hcored_v := hyperstar_pendant_cored G heart hstar hv
      rw [hcored_v, incidentEdges_of_cored G he hve hcored_v, Finset.sum_singleton,
        Nat.cast_one, sub_self, zero_mul]
      have hh_mem : heart ∈ e.erase v :=
        Finset.mem_erase.mpr ⟨Ne.symm hv, hyperstar_heart_in_edge G heart hstar he⟩
      rw [Finset.prod_eq_zero hh_mem hxh0, neg_zero]

-- Refutation of Proposition 5.4 (claim_19)

theorem refute_claim_19 : ¬ claim_19 := by
  intro h20
  let f : Fin (3 * (3 - 1) + 1) ≃ Fin 7 := Equiv.refl (Fin 7)
  let G : KUniformHypergraph 3 7 := {
    edges := Finset.univ.image (hpEdge (by omega : 3 ≤ 3) f)
    hk := by omega
    hn := by omega
    uniform := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      unfold hpEdge
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hval := congrArg Fin.val (f.injective hab)
        dsimp only at hval
        exact Fin.ext (by omega)
    nonempty_edges := ⟨hpEdge (by omega) f ⟨0, by omega⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  }
  have hpath : G.IsHyperpath 3 := ⟨by omega, f, rfl⟩
  let g : ℝ → ℝ := fun y => y ^ 6 + y ^ 4 + y ^ 3 - 1
  have hg_cont : ContinuousOn g (Set.Icc (7 / 10 : ℝ) (8 / 10)) := by
    fun_prop
  have hg1 : g (7 / 10) ≤ 0 := by dsimp only [g]; norm_num
  have hg2 : 0 ≤ g (8 / 10) := by dsimp only [g]; norm_num
  obtain ⟨y, hy_mem, hy_root⟩ := intermediate_value_Icc (by norm_num : (7 / 10 : ℝ) ≤ 8 / 10)
    hg_cont ⟨hg1, hg2⟩
  have hy_lo : (7 / 10 : ℝ) ≤ y := hy_mem.1
  have hy_hi : y ≤ (8 / 10 : ℝ) := hy_mem.2
  have hy_pos : 0 < y := by linarith
  have hy_ne : y ≠ 0 := ne_of_gt hy_pos
  have hy_eq : y ^ 6 + y ^ 4 + y ^ 3 = 1 := by dsimp only [g] at hy_root; linarith
  let lam : ℝ := 1 - y ^ 2
  have hlam_ne1 : lam ≠ 1 := by dsimp only [lam]; nlinarith
  let x : Fin 7 → ℝ := fun i =>
    if i.1 = 2 ∨ i.1 = 4 then 1
    else if i.1 = 3 then -1 / y
    else 1 / y ^ 2
  have hev : IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam := by
    refine ⟨x, (isHEigenpair_laplacian_iff G lam x).mpr ⟨?_, ?_⟩⟩
    · intro h0
      have := congrFun h0 ⟨2, by omega⟩
      simp [x] at this
    · intro i
      have hE : G.edges = {{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩},
                           {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩},
                           {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}} := by
        change Finset.univ.image (hpEdge (by omega : 3 ≤ 3) f) = _
        decide
      have hdeg_inc : ∀ v : Fin 7,
          G.incidentEdges v =
            (({{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩},
               {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩},
               {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}} : Finset (Finset (Fin 7))).filter
              (fun e => v ∈ e)) := by
        intro v; unfold KUniformHypergraph.incidentEdges; rw [hE]
      fin_cases i
      · have hinc : G.incidentEdges ⟨0, by omega⟩ = {{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}} := by
          rw [hdeg_inc]; decide
        have hdeg : G.degree ⟨0, by omega⟩ = 1 := by unfold KUniformHypergraph.degree; rw [hinc]; decide
        rw [hdeg, hinc, Finset.sum_singleton]
        have herase : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 7)).erase ⟨0, by omega⟩ =
            {⟨1, by omega⟩, ⟨2, by omega⟩} := by decide
        rw [herase, Finset.prod_pair (by decide)]
        simp only [x, lam, Nat.cast_one]
        norm_num
        field_simp [hy_ne]
      · have hinc : G.incidentEdges ⟨1, by omega⟩ = {{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}} := by
          rw [hdeg_inc]; decide
        have hdeg : G.degree ⟨1, by omega⟩ = 1 := by unfold KUniformHypergraph.degree; rw [hinc]; decide
        rw [hdeg, hinc, Finset.sum_singleton]
        have herase : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 7)).erase ⟨1, by omega⟩ =
            {⟨0, by omega⟩, ⟨2, by omega⟩} := by decide
        rw [herase, Finset.prod_pair (by decide)]
        simp only [x, lam, Nat.cast_one]
        norm_num
        field_simp [hy_ne]
      · have hinc : G.incidentEdges ⟨2, by omega⟩ =
            {{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩},
             {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}} := by
          rw [hdeg_inc]; decide
        have hdeg : G.degree ⟨2, by omega⟩ = 2 := by unfold KUniformHypergraph.degree; rw [hinc]; decide
        rw [hdeg, hinc, Finset.sum_pair (by decide)]
        have he1 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 7)).erase ⟨2, by omega⟩ =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by decide
        have he2 : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin 7)).erase ⟨2, by omega⟩ =
            {⟨3, by omega⟩, ⟨4, by omega⟩} := by decide
        rw [he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
        simp only [x, lam]
        norm_num
        field_simp [hy_ne]
        linarith
      · have hinc : G.incidentEdges ⟨3, by omega⟩ = {{⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}} := by
          rw [hdeg_inc]; decide
        have hdeg : G.degree ⟨3, by omega⟩ = 1 := by unfold KUniformHypergraph.degree; rw [hinc]; decide
        rw [hdeg, hinc, Finset.sum_singleton]
        have herase : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin 7)).erase ⟨3, by omega⟩ =
            {⟨2, by omega⟩, ⟨4, by omega⟩} := by decide
        rw [herase, Finset.prod_pair (by decide)]
        simp only [x, lam, Nat.cast_one]
        norm_num
        field_simp [hy_ne]
      · have hinc : G.incidentEdges ⟨4, by omega⟩ =
            {{⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩},
             {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}} := by
          rw [hdeg_inc]; decide
        have hdeg : G.degree ⟨4, by omega⟩ = 2 := by unfold KUniformHypergraph.degree; rw [hinc]; decide
        rw [hdeg, hinc, Finset.sum_pair (by decide)]
        have he1 : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin 7)).erase ⟨4, by omega⟩ =
            {⟨2, by omega⟩, ⟨3, by omega⟩} := by decide
        have he2 : ({⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 7)).erase ⟨4, by omega⟩ =
            {⟨5, by omega⟩, ⟨6, by omega⟩} := by decide
        rw [he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
        simp only [x, lam]
        norm_num
        field_simp [hy_ne]
        linarith
      · have hinc : G.incidentEdges ⟨5, by omega⟩ = {{⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}} := by
          rw [hdeg_inc]; decide
        have hdeg : G.degree ⟨5, by omega⟩ = 1 := by unfold KUniformHypergraph.degree; rw [hinc]; decide
        rw [hdeg, hinc, Finset.sum_singleton]
        have herase : ({⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 7)).erase ⟨5, by omega⟩ =
            {⟨4, by omega⟩, ⟨6, by omega⟩} := by decide
        rw [herase, Finset.prod_pair (by decide)]
        simp only [x, lam, Nat.cast_one]
        norm_num
        field_simp [hy_ne]
      · have hinc : G.incidentEdges ⟨6, by omega⟩ = {{⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}} := by
          rw [hdeg_inc]; decide
        have hdeg : G.degree ⟨6, by omega⟩ = 1 := by unfold KUniformHypergraph.degree; rw [hinc]; decide
        rw [hdeg, hinc, Finset.sum_singleton]
        have herase : ({⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 7)).erase ⟨6, by omega⟩ =
            {⟨4, by omega⟩, ⟨5, by omega⟩} := by decide
        rw [herase, Finset.prod_pair (by decide)]
        simp only [x, lam, Nat.cast_one]
        norm_num
        field_simp [hy_ne]
  have hcases := (h20 G ⟨1, rfl⟩ hpath lam hlam_ne1).mp hev
  rcases hcases with (h1 | h0) | ⟨_, _, h2, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, h4⟩
  · dsimp only [lam] at h1; nlinarith
  · dsimp only [lam] at h0; nlinarith
  · dsimp only [lam] at h2
    rw [show (3 : ℕ) - 1 = 2 from rfl] at h2
    have hval : (1 - y ^ 2 - 2) * (1 - (1 - y ^ 2)) ^ 2 + 1 = y ^ 3 := by linarith
    have hy3_pos : 0 < y ^ 3 := pow_pos hy_pos 3
    linarith
  · dsimp only [lam] at h3
    rw [show (3 : ℕ) - 2 = 1 from rfl] at h3
    have hval : (1 - y ^ 2 - 2) ^ 2 * (1 - (1 - y ^ 2)) ^ 1 - 1 =
        y ^ 2 * ((y - 1 / 2) ^ 2 + 3 / 4) := by linarith
    have hpos : 0 < y ^ 2 * ((y - 1 / 2) ^ 2 + 3 / 4) :=
      mul_pos (sq_pos_of_pos hy_pos) (by nlinarith)
    linarith
  · dsimp only [lam] at h4
    have hy2_lo : (49 / 100 : ℝ) ≤ y ^ 2 := by nlinarith
    have hy2_hi : y ^ 2 ≤ (64 / 100 : ℝ) := by nlinarith
    have hy4_hi : y ^ 4 ≤ (64 / 100 : ℝ) ^ 2 := by nlinarith
    have h1y2_hi : (1 + y ^ 2) ^ 2 ≤ (164 / 100 : ℝ) ^ 2 := by nlinarith
    have hprod_hi : (1 + y ^ 2) ^ 2 * y ^ 4 ≤ (164 / 100 : ℝ) ^ 2 * (64 / 100 : ℝ) ^ 2 :=
      mul_le_mul h1y2_hi hy4_hi (by positivity) (by positivity)
    have hrew : (1 - y ^ 2 - 2) ^ 2 * (1 - (1 - y ^ 2)) ^ 2 + 2 * (1 - y ^ 2) - 3 =
        (1 + y ^ 2) ^ 2 * y ^ 4 - 2 * y ^ 2 - 1 := by ring
    rw [hrew] at h4
    norm_num at hprod_hi
    linarith

-- Refutation of Proposition 5.6 (claim_23)

theorem refute_claim_23 : ¬ claim_23 := by
  intro h24
  obtain ⟨f⟩ : Nonempty (Fin 3 × Fin 4 ≃ Fin 12) := ⟨finProdFinEquiv⟩
  let edgeFn : Fin 3 → Finset (Fin 12) := hcEdge (by omega : 3 ≤ 5) (by omega : 0 < 3) f
  let G : KUniformHypergraph 5 12 := {
    edges := Finset.univ.image edgeFn
    hk := by omega
    hn := by omega
    uniform := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      dsimp only [edgeFn]
      unfold hcEdge
      have hnot : f (⟨(r.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) ∉
          Finset.univ.image (fun j : Fin 4 => f (r, j)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have h1 := congrArg (fun p : Fin 3 × Fin 4 => p.1.1) (f.injective hj)
        dsimp only at h1
        have hr := r.2
        omega
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd (f.injective hab))]
      simp
    nonempty_edges := ⟨edgeFn ⟨0, by omega⟩, Finset.mem_image_of_mem edgeFn (Finset.mem_univ (⟨0, by omega⟩ : Fin 3))⟩
  }
  have hcyc : G.IsHypercycle 3 := ⟨by omega, f, Finset.image_congr fun _ _ => rfl⟩
  let h : ℝ → ℝ := fun lam => 2 - (lam - 2) ^ 2 * (1 - lam) ^ 3
  have hh_cont : ContinuousOn h (Set.Icc (16 / 100 : ℝ) (161 / 1000)) :=
    continuousOn_const.sub
      (((continuousOn_id.sub continuousOn_const).pow 2).mul
        ((continuousOn_const.sub continuousOn_id).pow 3))
  have hh1 : h (16 / 100) ≤ 0 := by dsimp only [h]; norm_num
  have hh2 : 0 ≤ h (161 / 1000) := by dsimp only [h]; norm_num
  obtain ⟨lam, hlam_mem, hlam_root⟩ :=
    intermediate_value_Icc (by norm_num : (16 / 100 : ℝ) ≤ 161 / 1000) hh_cont ⟨hh1, hh2⟩
  have hlam_lo : (16 / 100 : ℝ) ≤ lam := hlam_mem.1
  have hlam_hi : lam ≤ (161 / 1000 : ℝ) := hlam_mem.2
  have hlam_ne1 : lam ≠ 1 := by linarith
  have hlam_eq : (lam - 2) ^ 2 * (1 - lam) ^ 3 = 2 := by dsimp only [h] at hlam_root; linarith
  let s : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 5)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs_pow5 : s ^ 5 = 1 / 2 := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  let u : ℝ := Real.sqrt (s / (1 - lam))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hs_pos (by linarith))
  have hu_sq : u ^ 2 = s / (1 - lam) := Real.sq_sqrt (le_of_lt (div_pos hs_pos (by linarith)))
  have hu_pow3 : u ^ 3 = (2 - lam) * s ^ 4 := by
    have hsq : (u ^ 3) ^ 2 = ((2 - lam) * s ^ 4) ^ 2 := by
      have h1 : (u ^ 3) ^ 2 = (u ^ 2) ^ 3 := by ring
      rw [h1, hu_sq, div_pow]
      have hne : (1 - lam) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
      rw [div_eq_iff hne]
      have h2 : (2 - lam) ^ 2 * (1 - lam) ^ 3 = 2 := by linear_combination hlam_eq
      calc s ^ 3
          = s ^ 3 * 1 := by ring
        _ = s ^ 3 * (2 * (1 / 2)) := by norm_num
        _ = s ^ 3 * (((2 - lam) ^ 2 * (1 - lam) ^ 3) * s ^ 5) := by rw [h2, hs_pow5]
        _ = ((2 - lam) * s ^ 4) ^ 2 * (1 - lam) ^ 3 := by ring
    have hnn1 : 0 ≤ u ^ 3 := pow_nonneg (le_of_lt hu_pos) 3
    have hnn2 : 0 ≤ (2 - lam) * s ^ 4 := mul_nonneg (by linarith) (pow_nonneg (le_of_lt hs_pos) 4)
    nlinarith
  have h2su3 : 2 * s * u ^ 3 = 2 - lam := by
    rw [hu_pow3]
    calc 2 * s * ((2 - lam) * s ^ 4)
        = 2 * (s ^ 5) * (2 - lam) := by ring
      _ = 2 * (1 / 2) * (2 - lam) := by rw [hs_pow5]
      _ = 2 - lam := by ring
  let x : Fin 12 → ℝ := fun v =>
    let p := f.symm v
    if p.2.1 = 0 then
      if p.1.1 = 1 then 1 else s
    else
      if p.1.1 = 2 then 0 else u
  have hx_const : ∀ (r : Fin 3) (j : Fin 4), j.1 ≠ 0 → x (f (r, j)) = x (f (r, ⟨1, by omega⟩)) := by
    intro r j hj
    simp only [x, Equiv.symm_apply_apply, if_neg hj]
    simp
  have hev : IsHEigenvalue (by have := G.hk; omega) (laplacianTensor G) lam := by
    refine ⟨x, (isHEigenpair_laplacian_iff G lam x).mpr ⟨?_, ?_⟩⟩
    · intro h0
      have := congrFun h0 (f (⟨1, by omega⟩, ⟨0, by omega⟩))
      simp [x] at this
    · intro v
      have hveq : v = f (f.symm v) := (f.apply_symm_apply v).symm
      rw [hveq]
      rcases hpair : f.symm v with ⟨r, j⟩
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]
        have hinc := hc_incident_inter G (by omega : 2 ≤ 3) f rfl r
        let rprev : Fin 3 := ⟨(r.1 + 3 - 1) % 3, Nat.mod_lt _ (by omega)⟩
        have hne_prev : rprev ≠ r := by
          intro h; have h1 := congrArg Fin.val h; dsimp only [rprev] at h1; have := r.2; omega
        have hprev_succ : (⟨(rprev.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = r := by
          apply Fin.ext; dsimp only [rprev]; have := r.2; omega
        have hne_e : hcEdge G.hk (by omega : 0 < 3) f rprev ≠ hcEdge G.hk (by omega : 0 < 3) f r :=
          fun h => hne_prev (hc_edge_inj G.hk (by omega : 2 ≤ 3) f h)
        have hdeg : G.degree (f (r, ⟨0, by omega⟩)) = 2 := by
          unfold KUniformHypergraph.degree
          rw [hinc, Finset.card_pair hne_e]
        rw [hdeg, hinc, Finset.sum_pair hne_e]
        have hterm1 : ∏ w ∈ (hcEdge G.hk (by omega : 0 < 3) f rprev).erase (f (r, ⟨0, by omega⟩)), x w =
            x (f (rprev, ⟨0, by omega⟩)) * (x (f (rprev, ⟨1, by omega⟩))) ^ 3 := by
          rw [← hprev_succ, hc_prod_erase_inter_right G.hk (by omega : 2 ≤ 3) f x rprev (hx_const rprev)]
        have hterm2 : ∏ w ∈ (hcEdge G.hk (by omega : 0 < 3) f r).erase (f (r, ⟨0, by omega⟩)), x w =
            x (f (⟨(r.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)) *
            (x (f (r, ⟨1, by omega⟩))) ^ 3 := by
          rw [hc_prod_erase_inter_left G.hk (by omega : 2 ≤ 3) f x r (hx_const r)]
        rw [hterm1, hterm2]
        fin_cases r
        · simp only [rprev, x, Equiv.symm_apply_apply]
          norm_num
          linarith [hu_pow3]
        · simp only [rprev, x, Equiv.symm_apply_apply]
          norm_num
          linarith [h2su3]
        · simp only [rprev, x, Equiv.symm_apply_apply]
          norm_num
          linarith [hu_pow3]
      · have hinc := hc_incident_cored G (by omega : 2 ≤ 3) f rfl r j hj0
        have hdeg : G.degree (f (r, j)) = 1 := by
          unfold KUniformHypergraph.degree; rw [hinc, Finset.card_singleton]
        rw [hdeg, hinc, Finset.sum_singleton, Nat.cast_one,
          hc_prod_erase_cored G.hk (by omega : 2 ≤ 3) f x r j hj0 (hx_const r)]
        fin_cases r
        · simp only [x, Equiv.symm_apply_apply, hj0, ↓reduceIte]
          norm_num
          have h1 : u ^ 4 = (u ^ 2) ^ 2 := by ring
          rw [h1, hu_sq]
          have hne : 1 - lam ≠ 0 := by linarith
          field_simp [hne]
          try ring
        · simp only [x, Equiv.symm_apply_apply, hj0, ↓reduceIte]
          norm_num
          have h1 : u ^ 4 = (u ^ 2) ^ 2 := by ring
          rw [h1, hu_sq]
          have hne : 1 - lam ≠ 0 := by linarith
          field_simp [hne]
          try ring
        · simp only [x, Equiv.symm_apply_apply, hj0, ↓reduceIte]
          norm_num
  have hcases := (h24 G ⟨2, rfl⟩ hcyc lam hlam_ne1).mp hev
  rcases hcases with h1 | ⟨_, _, h2, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, h4 | h5⟩
  · linarith
  · rw [show (5 : ℕ) - 2 = 3 from rfl] at h2; linarith
  · have h4gt1 : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / (5 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [show (5 : ℕ) - 2 = 3 from rfl] at h3
    norm_num at h3
    linarith
  · rw [show (5 : ℕ) - 2 = 3 from rfl] at h4
    have hsqrt_lo : (9159 / 10000 : ℝ) ≤ Real.sqrt (1 - lam) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      nlinarith
    have hsqrt_pow : (9159 / 10000 : ℝ) ^ 3 ≤ (Real.sqrt (1 - lam)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hsqrt_lo 3
    have hfac1 : (-184 / 100 : ℝ) + (9159 / 10000 : ℝ) ^ 3 ≤ (lam - 2) + (Real.sqrt (1 - lam)) ^ 3 := by
      linarith
    have hfac2 : 2 - lam ≤ (184 / 100 : ℝ) := by linarith
    have hneg_lo : (lam - 2) + (Real.sqrt (1 - lam)) ^ 3 ≤ 0 := by
      have hsqrt_hi : Real.sqrt (1 - lam) ≤ 1 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hpow_hi : (Real.sqrt (1 - lam)) ^ 3 ≤ 1 := by
        calc (Real.sqrt (1 - lam)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_hi 3
          _ = 1 := by norm_num
      linarith
    have hprod_ge : ((-184 / 100 : ℝ) + (9159 / 10000 : ℝ) ^ 3) * (184 / 100 : ℝ) ≤
        ((lam - 2) + (Real.sqrt (1 - lam)) ^ 3) * (2 - lam) := by
      have hnonpos : (-184 / 100 : ℝ) + (9159 / 10000 : ℝ) ^ 3 ≤ 0 := by norm_num
      nlinarith
    norm_num at hprod_ge
    linarith
  · have hsqrt_nn : 0 ≤ Real.sqrt (1 - lam) := Real.sqrt_nonneg _
    have hpow_nn : 0 ≤ (Real.sqrt (1 - lam)) ^ 3 := pow_nonneg hsqrt_nn 3
    have hrew : (-(Real.sqrt (1 - lam))) ^ 3 = -((Real.sqrt (1 - lam)) ^ 3) := by ring
    norm_num at h5
    rw [hrew] at h5
    nlinarith

end Audit.A2916
