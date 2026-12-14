import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465

/-- A graph `G` contains the book graph `B_n^(k)`: `n` copies of `K_{k+1}` sharing a common `K_k`. -/
def containsBook {V : Type*} (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ (S T : Finset V), S.card = k ∧ T.card = n ∧ Disjoint S T ∧
    G.IsClique (S : Set V) ∧ ∀ s ∈ S, ∀ t ∈ T, G.Adj s t

/-- A graph `G` contains a cycle `C_m` of length `m`. -/
def containsCycle {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = m

/-- Every red-blue edge coloring of `K_N` contains either a red `B_n^(k)` or a blue `C_m`. -/
def hasBookCycleRamsey (k n m N : ℕ) : Prop :=
  ∀ R : SimpleGraph (Fin N), containsBook R k n ∨ containsCycle Rᶜ m

/-- Number of ordered pairs (x, y) ∈ X × Y that form an edge of `G` (edges in `X ∩ Y` counted twice). -/
noncomputable def pairEdges {V : Type*} (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  by classical exact ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card

/-- Edge density `d_G(X, Y) = e_G(X, Y) / (|X| |Y|)`. -/
noncomputable def pairDensity {V : Type*} (G : SimpleGraph V) (X Y : Finset V) : ℝ :=
  (pairEdges G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

/-- Degree of vertex `v` into a subset `U`: `d_G(v, U) = |N_G(v) ∩ U|`. -/
noncomputable def degIn {V : Type*} (G : SimpleGraph V) (v : V) (U : Finset V) : ℕ :=
  by classical exact (U.filter (fun u => G.Adj v u)).card

/-- Pair (U, W) of nonempty vertex subsets is `ε`-regular (`ε > 0`). -/
def isEpsRegular {V : Type*} (G : SimpleGraph V) (ε : ℝ) (U W : Finset V) : Prop :=
  0 < ε ∧ U.Nonempty ∧ W.Nonempty ∧
  ∀ X ⊆ U, ∀ Y ⊆ W,
    ε * (U.card : ℝ) ≤ (X.card : ℝ) →
    ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
    |pairDensity G X Y - pairDensity G U W| ≤ ε

/-- Equitable partition of `V` into `m` parts (`||V_i| - |V_j|| ≤ 1`). -/
def isEquitablePartition {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (P : Fin m → Finset V) : Prop :=
  Pairwise (fun i j => Disjoint (P i) (P j)) ∧
  Finset.univ.biUnion P = Finset.univ ∧
  ∀ i j : Fin m, (P i).card ≤ (P j).card + 1

/-- Standard 2-connectedness: at least 3 vertices and deleting any vertex leaves a connected graph. -/
def isTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

/-- A graph is weakly pancyclic if it contains every cycle length between its girth and circumference. -/
def isWeaklyPancyclic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ m₁ m₂ m : ℕ, containsCycle G m₁ → containsCycle G m₂ → m₁ ≤ m → m ≤ m₂ → containsCycle G m

/-- A graph on `n` vertices is pancyclic if it contains cycles of every length from `3` to `n`. -/
def isPancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V → containsCycle G m

/-- A graph is isomorphic to `K_{r, r}` for some `r` with `|V| = 2r`. -/
def isCompleteBalancedBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (A B : Finset V),
    Fintype.card V = 2 * r ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
    A.card = r ∧ B.card = r ∧
    ∀ u v : V, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- The odd girth of `G` equals `g`: shortest odd cycle length is `g`. -/
def hasOddGirth {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  Odd g ∧ containsCycle G g ∧ ∀ m : ℕ, Odd m → containsCycle G m → g ≤ m

/-- `G` consists of three connected components `V₁, V₂, V₃`. -/
def isThreeComponents {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ V₂ V₃ : Finset V) : Prop :=
  Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
  V₁ ∪ V₂ ∪ V₃ = Finset.univ ∧
  (G.induce (V₁ : Set V)).Connected ∧
  (G.induce (V₂ : Set V)).Connected ∧
  (G.induce (V₃ : Set V)).Connected ∧
  (∀ x ∈ V₁, ∀ y ∈ V₂, ¬G.Adj x y) ∧
  (∀ x ∈ V₁, ∀ y ∈ V₃, ¬G.Adj x y) ∧
  (∀ x ∈ V₂, ∀ y ∈ V₃, ¬G.Adj x y)

/-- Number of undirected edges in the induced subgraph `G[B]`. -/
noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V) (B : Finset V) : ℕ :=
  by classical exact (G.induce (B : Set V)).edgeFinset.card

/-- Theorem 1: exact value of `r(B_n, C_m)` for `n ≥ 1000`. -/
def claim_1 : Prop :=
  ∀ n m : ℕ, 1000 ≤ n →
    (((8 : ℝ) * (n : ℝ) / 9 + 112 ≤ (m : ℝ) ∧ m ≤ n) →
      IsLeast {N : ℕ | hasBookCycleRamsey 2 n m N} (3 * m - 2)) ∧
    (m = n + 1 →
      IsLeast {N : ℕ | hasBookCycleRamsey 2 n m N} (3 * n - 1)) ∧
    ((n + 2 ≤ m ∧ (m : ℝ) ≤ (3 * (n : ℝ) + 1) / 2) →
      IsLeast {N : ℕ | hasBookCycleRamsey 2 n m N} (3 * n)) ∧
    (m = Nat.ceil ((3 * (n : ℝ)) / 2) + 1 →
      IsLeast {N : ℕ | hasBookCycleRamsey 2 n m N} (2 * m - 1))

/-- Theorem 2: asymptotic value `r(B_n^(k), C_n) = (k + 1 + o_k(1)) n` for fixed `k ≥ 3`. -/
def claim_2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∃ N : ℕ, IsLeast {M : ℕ | hasBookCycleRamsey k n n M} N ∧
          |(N : ℝ) - ((k : ℝ) + 1) * (n : ℝ)| ≤ ε * (n : ℝ)

/-- Fact 1: large degree subset in an `ε`-regular pair. -/
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ε : ℝ) (U W Y : Finset V),
    isEpsRegular G ε U W →
    Y ⊆ W →
    ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
    ∃ U' ⊆ U, (1 - ε) * (U.card : ℝ) ≤ (U'.card : ℝ) ∧
      ∀ u ∈ U', (pairDensity G U W - ε) * (Y.card : ℝ) ≤ (degIn G u Y : ℝ)

/-- Fact 2: slicing lemma for an `ε`-regular pair. -/
def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ε γ : ℝ) (U W X Y : Finset V),
    isEpsRegular G ε U W →
    ε < γ →
    X ⊆ U → Y ⊆ W →
    γ * (U.card : ℝ) ≤ (X.card : ℝ) →
    γ * (W.card : ℝ) ≤ (Y.card : ℝ) →
    isEpsRegular G (max (ε / γ) (2 * ε)) X Y ∧
    |pairDensity G U W - pairDensity G X Y| ≤ ε

/-- Lemma 1 (Conlon): refined Szemerédi regularity lemma with self-regular subsets `W_i ⊆ V_i`. -/
def claim_5 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∀ (m₀ : ℕ), ∃ (M : ℕ),
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        m₀ ≤ Fintype.card V →
        ∃ (m : ℕ) (P W : Fin m → Finset V),
          m₀ ≤ m ∧ m ≤ M ∧
          isEquitablePartition m P ∧
          (∀ i : Fin m, W i ⊆ P i ∧ isEpsRegular G ε (W i) (W i)) ∧
          by classical
          exact (((Finset.univ : Finset (Fin m)).offDiag.filter fun p =>
            ¬(isEpsRegular G ε (P p.1) (P p.2) ∧
              isEpsRegular G ε (W p.1) (P p.2) ∧
              isEpsRegular G ε (W p.1) (W p.2) ∧
              |pairDensity G (W p.1) (P p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε ∧
              |pairDensity G (W p.1) (W p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε)).card : ℝ)
            ≤ ε * (m : ℝ) ^ 2

/-- Lemma 2 (as printed): counting lemma without disjointness of `U_{k+1}, ..., U_{k+l}`. -/
def claim_6 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (k : ℕ), 1 ≤ k →
    ∃ (η : ℝ), 0 < η ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        (l : ℕ) (U : Fin k → Finset V) (W : Fin l → Finset V),
        (∀ i j : Fin k, i < j → isEpsRegular G η (U i) (U j) ∧ δ ≤ pairDensity G (U i) (U j)) →
        (∀ (i : Fin k) (j : Fin l), isEpsRegular G η (U i) (W j)) →
        ∃ (u : Fin k → V),
          (∀ i : Fin k, u i ∈ U i) ∧
          (∀ i j : Fin k, i ≠ j → G.Adj (u i) (u j)) ∧
          by classical
          exact (∑ j : Fin l, ((∏ i : Fin k, pairDensity G (U i) (W j)) - δ) * ((W j).card : ℝ))
            ≤ (((Finset.univ.biUnion W).filter (fun v => ∀ i : Fin k, G.Adj (u i) v)).card : ℝ)

/-- Lemma 3 (Benevides-Skokan): odd paths of prescribed length in an `ε`-regular bipartite graph. -/
def claim_7 : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (U W : Finset V) (ε : ℝ),
        Disjoint U W → U ∪ W = Finset.univ →
        (∀ x y : V, G.Adj x y → (x ∈ U ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ U)) →
        U.card = n → W.card = n →
        0 < ε → ε < β / 100 →
        isEpsRegular G ε U W → β ≤ pairDensity G U W →
        ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ (n : ℝ) - 5 * ε * (n : ℝ) / β →
          ∀ u ∈ U, ∀ w ∈ W,
            4 * β * (n : ℝ) / 5 ≤ (G.degree u : ℝ) →
            4 * β * (n : ℝ) / 5 ≤ (G.degree w : ℝ) →
            ∃ p : G.Walk u w, p.IsPath ∧ p.length = 2 * l + 1

/-- Lemma 4: finding an edge `xy ∈ E(B)` with high degrees to `A` and `C`. -/
def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B C : Finset V) (ε β : ℝ) (n : ℕ),
    isEpsRegular G ε A B → β ≤ pairDensity G A B →
    isEpsRegular G ε B C → β ≤ pairDensity G B C →
    ε < β / 50 →
    Disjoint A B → Disjoint A C → Disjoint B C →
    A.card = n → C.card = n →
    ((B.card : ℝ) ^ 2) / 5 ≤ (inducedEdgeCount G B : ℝ) →
    ∃ x ∈ B, ∃ y ∈ B, G.Adj x y ∧
      (β - ε) * (n : ℝ) ≤ (degIn G x A : ℝ) ∧
      (β - ε) * (n : ℝ) ≤ (degIn G y C : ℝ)

/-- Lemma 5 (Łuczak): decomposition of graphs without long odd cycles. -/
def claim_9 : Prop :=
  ∀ (δ α : ℝ), 0 < δ → δ < (10 : ℝ)⁻¹ ^ 15 → 2 * δ < α →
    ∀ (n : ℕ), Real.exp (δ⁻¹ ^ 16 / α) ≤ (n : ℝ) →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        (∀ m : ℕ, Odd m → containsCycle G m → (m : ℝ) ≤ α * (n : ℝ)) →
        ∃ (V₁ V₂ : Finset V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
          V₁ ∪ V₂ = Finset.univ ∧ Disjoint V₁ V₂ ∧
          (V₁ = ∅ ∨ α * δ * (n : ℝ) / 2 ≤ (V₁.card : ℝ)) ∧
          (V₂ = ∅ ∨ α * δ * (n : ℝ) / 2 ≤ (V₂.card : ℝ)) ∧
          G₁ ≤ G.induce (V₁ : Set V) ∧
          G₂ ≤ G.induce (V₂ : Set V) ∧
          G₁.IsBipartite ∧
          by classical
          exact ((G₂.edgeFinset.card : ℝ) ≤ α * (n : ℝ) * (V₂.card : ℝ) / 2 ∧
            (G.edgeFinset.card : ℝ) - ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ))
              ≤ δ * (n : ℝ) ^ 2)

/-- Lemma 6 (Dirac): 2-connected graph of order `n` has circumference at least `min(2δ, n)`. -/
def claim_10 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    isTwoConnected G →
    ∃ m : ℕ, min (2 * G.minDegree) (Fintype.card V) ≤ m ∧ containsCycle G m

/-- Lemma 7 (Bondy): `δ(G) ≥ n/2` implies `G` is pancyclic or `K_{r, r}`. -/
def claim_11 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ) →
    isPancyclic G ∨ isCompleteBalancedBipartite G

/-- Lemma 8 (Brandt-Faudree-Goddard): 2-connected nonbipartite graph with `δ ≥ n/4 + 250`. -/
def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    isTwoConnected G →
    ¬G.IsBipartite →
    (Fintype.card V : ℝ) / 4 + 250 ≤ (G.minDegree : ℝ) →
    isWeaklyPancyclic G ∨
      (hasOddGirth G 7 ∧
        ∀ m₂ m : ℕ, containsCycle G m₂ → 4 ≤ m → m ≤ m₂ → m ≠ 5 → containsCycle G m)

/-- Fact 3: `δ(G) ≥ c n` with `n > c^{-2}` implies girth at most `4`. -/
def claim_13 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ),
    0 < c →
    c * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) →
    c⁻¹ ^ 2 < (Fintype.card V : ℝ) →
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 4 ∧ containsCycle G m

/-- Fact 4: complement of a 3-component graph contains `B_n`. -/
def claim_14 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (V₁ V₂ V₃ : Finset V) (n : ℕ),
    isThreeComponents G V₁ V₂ V₃ →
    (n ≤ max (max V₁.card V₂.card) V₃.card → containsBook Gᶜ 2 n) ∧
    ((((∃ x ∈ V₁, ∃ y ∈ V₁, x ≠ y ∧ ¬G.Adj x y) ∧ n ≤ V₂.card + V₃.card) ∨
      ((∃ x ∈ V₂, ∃ y ∈ V₂, x ≠ y ∧ ¬G.Adj x y) ∧ n ≤ V₁.card + V₃.card) ∨
      ((∃ x ∈ V₃, ∃ y ∈ V₃, x ≠ y ∧ ¬G.Adj x y) ∧ n ≤ V₁.card + V₂.card)) →
      containsBook Gᶜ 2 n)

/-- Historical Lead 1: Theorem 1 Part (III) proof step (`B[V₂]` 2-connected implies `C_m` in `B[V₂]`). -/
def claim_15 : Prop :=
  ∀ (n m : ℕ), 1000 ≤ n → n + 2 ≤ m → (m : ℝ) ≤ (3 * (n : ℝ) + 1) / 2 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
      (u : V) (V₁ V₂ : Finset V),
      Fintype.card V = 3 * n →
      n ≤ B.minDegree →
      ¬B.IsBipartite →
      ¬containsBook Bᶜ 2 n →
      u ∉ V₁ → u ∉ V₂ → Disjoint V₁ V₂ →
      V₁ ∪ V₂ = Finset.univ.erase u →
      (B.induce (V₁ : Set V)).Connected →
      (B.induce (V₂ : Set V)).Connected →
      (∀ x ∈ V₁, ∀ y ∈ V₂, ¬B.Adj x y) →
      V₁.card ≤ V₂.card →
      n ≤ V₁.card → V₁.card ≤ m - 1 →
      3 * n - m ≤ V₂.card → V₂.card ≤ 2 * n - 1 →
      ¬(B.induce (V₂ : Set V)).IsBipartite →
      isTwoConnected (B.induce (V₂ : Set V)) →
      containsCycle (B.induce (V₂ : Set V)) m

/-- Historical Lead 2: Theorem 2 Step 2 Subcase 2.2 monotonicity claim for `RHS(d)`. -/
def claim_16 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (ξ ε : ℝ), 0 < ξ → ξ < 1 / 10 →
      0 < ε → ε < (ξ / (20 * ((k : ℝ) + 2) ^ 2)) ^ 2 →
      ∀ (m : ℕ), Nat.ceil ε⁻¹ ≤ m →
        let β : ℝ := ξ / (20 * ((k : ℝ) + 2) ^ 2)
        let m₂ : ℝ := (1 / ((k : ℝ) + 2) - β - Real.sqrt ε) * (m : ℝ)
        let rhs : ℕ → ℝ := fun d =>
          (((k : ℝ) + 1 + ξ / 2) / ((k : ℝ) + 2) - Real.sqrt ε) * (d : ℝ) * (m : ℝ) -
            ((d : ℝ) * ((d : ℝ) - 1)) / 2
        ∀ (d₁ d₂ : ℕ), Even d₁ → Even d₂ →
          m₂ ≤ (d₁ : ℝ) → d₁ ≤ d₂ → d₂ ≤ m →
          rhs d₁ ≤ rhs d₂

/-- Historical Lead 2 alias: Theorem 2 Step 2 edge count of reduced graph `F` at least (1 - ε) m^2. -/
def claim_17 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (ξ ε : ℝ), 0 < ξ → ξ < 1 / 10 →
      0 < ε → ε < (ξ / (20 * ((k : ℝ) + 2) ^ 2)) ^ 2 →
      ∀ (m : ℕ), Nat.ceil ε⁻¹ ≤ m →
        ∀ (F : SimpleGraph (Fin m)) [DecidableRel F.Adj],
          (((Finset.univ : Finset (Fin m)).offDiag.filter fun p => ¬F.Adj p.1 p.2).card : ℝ)
            ≤ ε * (m : ℝ) ^ 2 →
          (1 - ε) * (m : ℝ) ^ 2 ≤ (F.edgeFinset.card : ℝ)

/-- Intended bound for Lead 2: `rhs d ≥ rhs m₂` for all `m₂ ≤ d ≤ m` (by concavity). -/
def claim_18 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (ξ ε : ℝ), 0 < ξ → ξ < 1 / 10 →
      0 < ε → ε < (ξ / (20 * ((k : ℝ) + 2) ^ 2)) ^ 2 →
      ∀ (m : ℕ), Nat.ceil ε⁻¹ ≤ m →
        let β : ℝ := ξ / (20 * ((k : ℝ) + 2) ^ 2)
        let m₂ : ℝ := (1 / ((k : ℝ) + 2) - β - Real.sqrt ε) * (m : ℝ)
        let rhs : ℝ → ℝ := fun d =>
          (((k : ℝ) + 1 + ξ / 2) / ((k : ℝ) + 2) - Real.sqrt ε) * d * (m : ℝ) -
            d * (d - 1) / 2
        ∀ (d : ℝ), m₂ ≤ d → d ≤ (m : ℝ) →
          rhs m₂ ≤ rhs d

/-- Intended fix for Lead 1 boundary case `|V₂| = m - 1`: the full graph `B` contains `C_m`. -/
def claim_19 : Prop :=
  ∀ (n m : ℕ), 1000 ≤ n → n + 2 ≤ m → (m : ℝ) ≤ (3 * (n : ℝ) + 1) / 2 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
      (u : V) (V₁ V₂ : Finset V),
      Fintype.card V = 3 * n →
      n ≤ B.minDegree →
      u ∉ V₁ → u ∉ V₂ → Disjoint V₁ V₂ →
      V₁ ∪ V₂ = Finset.univ.erase u →
      (∀ x ∈ V₁, ∀ y ∈ V₂, ¬B.Adj x y) →
      V₁.card ≤ V₂.card →
      n ≤ V₁.card → V₁.card ≤ m - 1 →
      V₂.card = m - 1 →
      containsCycle B m


-- ===== part1.lean =====

lemma pairEdges_comm {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    pairEdges G X Y = pairEdges G Y X := by
  classical
  unfold pairEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2.symm], rfl⟩

lemma pairDensity_comm {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    pairDensity G X Y = pairDensity G Y X := by
  unfold pairDensity
  rw [pairEdges_comm, mul_comm]

lemma pairEdges_eq_sum_degIn {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    pairEdges G X Y = ∑ x ∈ X, degIn G x Y := by
  classical
  unfold pairEdges degIn
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp [hp.1.1, hp.1.2, hp.2]
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter] at hq
    exact ⟨(q.1, q.2), by simp [hq.1, hq.2.1, hq.2.2], rfl⟩

lemma pairEdges_le_mul {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    pairEdges G X Y ≤ X.card * Y.card := by
  classical
  unfold pairEdges
  calc ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card
      ≤ (X ×ˢ Y).card := Finset.card_filter_le _ _
    _ = X.card * Y.card := Finset.card_product X Y

lemma pairDensity_le_one {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    pairDensity G X Y ≤ 1 := by
  unfold pairDensity
  by_cases h : ((X.card : ℝ) * (Y.card : ℝ)) = 0
  · rw [h, div_zero]; norm_num
  · have hpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    exact_mod_cast pairEdges_le_mul G X Y

lemma pairDensity_nonneg {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    0 ≤ pairDensity G X Y := by
  unfold pairDensity
  positivity

lemma isEpsRegular_symm {V : Type*} (G : SimpleGraph V) (ε : ℝ) (U W : Finset V)
    (h : isEpsRegular G ε U W) : isEpsRegular G ε W U := by
  rcases h with ⟨hε, hU, hW, hreg⟩
  refine ⟨hε, hW, hU, fun Y hY X hX hYc hXc => ?_⟩
  rw [pairDensity_comm G Y X, pairDensity_comm G W U]
  exact hreg X hX Y hY hXc hYc

lemma fact1_strict {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (ε : ℝ) (U W Y : Finset V)
    (hreg : isEpsRegular G ε U W) (hYW : Y ⊆ W)
    (hY : ε * (W.card : ℝ) ≤ (Y.card : ℝ)) :
    ((U.filter fun u => (degIn G u Y : ℝ) < (pairDensity G U W - ε) * (Y.card : ℝ)).card : ℝ)
      < ε * (U.card : ℝ) := by
  classical
  rcases hreg with ⟨hε, hU, hW, hreg⟩
  set B := U.filter (fun u => (degIn G u Y : ℝ) < (pairDensity G U W - ε) * (Y.card : ℝ))
  by_contra hge
  push Not at hge
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (mul_pos hε hUpos) hge
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε hWpos) hY
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBpos)
  have hsum : (pairEdges G B Y : ℝ) < (B.card : ℝ) * ((pairDensity G U W - ε) * (Y.card : ℝ)) := by
    rw [pairEdges_eq_sum_degIn, Nat.cast_sum]
    calc ∑ u ∈ B, (degIn G u Y : ℝ)
        < ∑ _u ∈ B, ((pairDensity G U W - ε) * (Y.card : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty hBne fun u hu => ?_
          exact (Finset.mem_filter.mp hu).2
      _ = (B.card : ℝ) * ((pairDensity G U W - ε) * (Y.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hdens : pairDensity G B Y < pairDensity G U W - ε := by
    change (pairEdges G B Y : ℝ) / ((B.card : ℝ) * (Y.card : ℝ)) < pairDensity G U W - ε
    rw [div_lt_iff₀ (mul_pos hBpos hYpos)]
    linarith
  have habs := hreg B (Finset.filter_subset _ _) Y hYW hge hY
  rw [abs_le] at habs
  linarith

theorem prove_claim_3 : claim_3 := by
  classical
  intro V _ _ G ε U W Y hreg hYW hY
  set B := U.filter (fun u => (degIn G u Y : ℝ) < (pairDensity G U W - ε) * (Y.card : ℝ))
  have hBlt := fact1_strict G ε U W Y hreg hYW hY
  refine ⟨U \ B, Finset.sdiff_subset, ?_, ?_⟩
  · have hsub : B ⊆ U := Finset.filter_subset _ _
    have hcard : (U \ B).card + B.card = U.card := Finset.card_sdiff_add_card_eq_card hsub
    have hcardR : ((U \ B).card : ℝ) + (B.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcard
    linarith
  · intro u hu
    rw [Finset.mem_sdiff] at hu
    by_contra hlt
    push Not at hlt
    exact hu.2 (Finset.mem_filter.mpr ⟨hu.1, hlt⟩)

theorem prove_claim_4 : claim_4 := by
  intro V _ _ G ε γ U W X Y hreg hεγ hXU hYW hX hY
  rcases hreg with ⟨hε, hU, hW, hreg⟩
  have hγpos : 0 < γ := lt_trans hε hεγ
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hXge : ε * (U.card : ℝ) ≤ (X.card : ℝ) := le_trans (by nlinarith) hX
  have hYge : ε * (W.card : ℝ) ≤ (Y.card : ℝ) := le_trans (by nlinarith) hY
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hε hUpos) hXge))
  have hYne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hε hWpos) hYge))
  have hXY : |pairDensity G X Y - pairDensity G U W| ≤ ε := hreg X hXU Y hYW hXge hYge
  refine ⟨⟨lt_max_of_lt_right (by linarith), hXne, hYne, fun X' hX' Y' hY' hX'c hY'c => ?_⟩, ?_⟩
  · have h1 : ε / γ ≤ max (ε / γ) (2 * ε) := le_max_left _ _
    have h2 : 2 * ε ≤ max (ε / γ) (2 * ε) := le_max_right _ _
    have hX'U : ε * (U.card : ℝ) ≤ (X'.card : ℝ) := by
      have ha : (ε / γ) * (X.card : ℝ) ≤ (X'.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) hX'c
      have hb : (ε / γ) * (γ * (U.card : ℝ)) ≤ (ε / γ) * (X.card : ℝ) :=
        mul_le_mul_of_nonneg_left hX (div_nonneg hε.le hγpos.le)
      have hc : (ε / γ) * (γ * (U.card : ℝ)) = ε * (U.card : ℝ) := by field_simp
      linarith
    have hY'W : ε * (W.card : ℝ) ≤ (Y'.card : ℝ) := by
      have ha : (ε / γ) * (Y.card : ℝ) ≤ (Y'.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) hY'c
      have hb : (ε / γ) * (γ * (W.card : ℝ)) ≤ (ε / γ) * (Y.card : ℝ) :=
        mul_le_mul_of_nonneg_left hY (div_nonneg hε.le hγpos.le)
      have hc : (ε / γ) * (γ * (W.card : ℝ)) = ε * (W.card : ℝ) := by field_simp
      linarith
    have hX'Y' : |pairDensity G X' Y' - pairDensity G U W| ≤ ε :=
      hreg X' (hX'.trans hXU) Y' (hY'.trans hYW) hX'U hY'W
    have htri : |pairDensity G X' Y' - pairDensity G X Y|
        ≤ |pairDensity G X' Y' - pairDensity G U W| + |pairDensity G X Y - pairDensity G U W| := by
      have heq : pairDensity G X' Y' - pairDensity G X Y =
          (pairDensity G X' Y' - pairDensity G U W) - (pairDensity G X Y - pairDensity G U W) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  · rw [abs_sub_comm]
    exact hXY

lemma pairDensity_top_disjoint {V : Type*} [DecidableEq V] (X Y : Finset V)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y) :
    pairDensity (⊤ : SimpleGraph V) X Y = 1 := by
  have hcard : pairEdges (⊤ : SimpleGraph V) X Y = X.card * Y.card := by
    unfold pairEdges
    classical
    have hfilt : (X ×ˢ Y).filter (fun p => (⊤ : SimpleGraph V).Adj p.1 p.2) = X ×ˢ Y := by
      rw [Finset.filter_eq_self]
      intro p hp
      rw [Finset.mem_product] at hp
      intro heq
      exact Finset.disjoint_left.mp hdisj hp.1 (heq ▸ hp.2)
    convert (Finset.card_product X Y) using 1
    congr 1
    convert hfilt
  unfold pairDensity
  rw [hcard, Nat.cast_mul]
  have hXpos : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_pos.ne'
  have hYpos : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.card_pos.ne'
  exact div_self (mul_ne_zero hXpos hYpos)

lemma isEpsRegular_top_disjoint {V : Type*} [DecidableEq V] (ε : ℝ) (hε : 0 < ε)
    (U W : Finset V) (hU : U.Nonempty) (hW : W.Nonempty) (hdisj : Disjoint U W) :
    isEpsRegular (⊤ : SimpleGraph V) ε U W := by
  refine ⟨hε, hU, hW, fun X hX Y hY hXc hYc => ?_⟩
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos hε (Nat.cast_pos.mpr hU.card_pos)) hXc))
  have hYne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos hε (Nat.cast_pos.mpr hW.card_pos)) hYc))
  rw [pairDensity_top_disjoint X Y hXne hYne (hdisj.mono hX hY),
      pairDensity_top_disjoint U W hU hW hdisj, sub_self, abs_zero]
  exact hε.le

theorem refute_claim_6 : ¬ claim_6 := by
  classical
  intro h
  obtain ⟨η, hη, hmain⟩ := h (1 / 2) (by norm_num) 2 (by norm_num)
  let U : Fin 2 → Finset (Fin 6) := fun i => if i = 0 then {0} else {1}
  let W : Fin 6 → Finset (Fin 6) := fun j =>
    match j with
    | ⟨0, _⟩ => {2, 3}
    | ⟨1, _⟩ => {2, 4}
    | ⟨2, _⟩ => {2, 5}
    | ⟨3, _⟩ => {3, 4}
    | ⟨4, _⟩ => {3, 5}
    | ⟨5, _⟩ => {4, 5}
  have hU_disj : Disjoint (U 0) (U 1) := by decide
  have hUW_disj : ∀ (i : Fin 2) (j : Fin 6), Disjoint (U i) (W j) := by decide
  have hU_ne : ∀ i : Fin 2, (U i).Nonempty := by decide
  have hW_ne : ∀ j : Fin 6, (W j).Nonempty := by decide
  have hW_card : ∀ j : Fin 6, (W j).card = 2 := by decide
  have h1 : ∀ i j : Fin 2, i < j →
      isEpsRegular (⊤ : SimpleGraph (Fin 6)) η (U i) (U j) ∧
      (1 / 2 : ℝ) ≤ pairDensity (⊤ : SimpleGraph (Fin 6)) (U i) (U j) := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    refine ⟨isEpsRegular_top_disjoint η hη _ _ (hU_ne 0) (hU_ne 1) hU_disj, ?_⟩
    rw [pairDensity_top_disjoint _ _ (hU_ne 0) (hU_ne 1) hU_disj]
    norm_num
  have h2 : ∀ (i : Fin 2) (j : Fin 6),
      isEpsRegular (⊤ : SimpleGraph (Fin 6)) η (U i) (W j) := fun i j =>
    isEpsRegular_top_disjoint η hη _ _ (hU_ne i) (hW_ne j) (hUW_disj i j)
  obtain ⟨u, _, _, hbound⟩ := hmain (Fin 6) (⊤ : SimpleGraph (Fin 6)) 6 U W h1 h2
  have hsum : (∑ j : Fin 6,
      ((∏ i : Fin 2, pairDensity (⊤ : SimpleGraph (Fin 6)) (U i) (W j)) - 1 / 2) *
        ((W j).card : ℝ)) = 6 := by
    have hterm : ∀ j : Fin 6,
        ((∏ i : Fin 2, pairDensity (⊤ : SimpleGraph (Fin 6)) (U i) (W j)) - 1 / 2) *
          ((W j).card : ℝ) = 1 := by
      intro j
      have hp : ∀ i : Fin 2, pairDensity (⊤ : SimpleGraph (Fin 6)) (U i) (W j) = 1 :=
        fun i => pairDensity_top_disjoint _ _ (hU_ne i) (hW_ne j) (hUW_disj i j)
      simp [hp, hW_card j]
      norm_num
    simp_rw [hterm]
    norm_num
  have hunion : (Finset.univ.biUnion W).card = 4 := by decide
  have hle : (((Finset.univ.biUnion W).filter (fun v => ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 6)).Adj (u i) v)).card : ℝ) ≤ 4 := by
    have hleN : ((Finset.univ.biUnion W).filter (fun v => ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 6)).Adj (u i) v)).card
        ≤ (Finset.univ.biUnion W).card := Finset.card_filter_le _ _
    rw [hunion] at hleN
    exact_mod_cast hleN
  have hbound' : (6 : ℝ) ≤ (((Finset.univ.biUnion W).filter (fun v => ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 6)).Adj (u i) v)).card : ℝ) := by
    rw [← hsum]
    convert hbound using 2
    congr 1
    ext v
    simp
  linarith

lemma inducedEdgeCount_eq_half_pairEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (B : Finset V) :
    2 * inducedEdgeCount G B = pairEdges G B B := by
  classical
  unfold inducedEdgeCount pairEdges
  have hhs := (G.induce (B : Set V)).sum_degrees_eq_twice_card_edges
  rw [← hhs]
  have hdeg : ∀ v : B, (G.induce (B : Set V)).degree v = degIn G v.1 B := by
    intro v
    unfold degIn
    rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  calc ∑ v : B, (G.induce (B : Set V)).degree v
      = ∑ v : B, degIn G v.1 B := Finset.sum_congr rfl fun v _ => hdeg v
    _ = ∑ v ∈ B, degIn G v B := Finset.sum_coe_sort B (fun v => degIn G v B)
    _ = pairEdges G B B := (pairEdges_eq_sum_degIn G B B).symm

lemma exists_core {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (B : Finset V) (t : ℝ)
    (hE : (B.card : ℝ) * t < (inducedEdgeCount G B : ℝ)) :
    ∃ H ⊆ B, H.Nonempty ∧ ∀ x ∈ H, t ≤ (degIn G x H : ℝ) := by
  classical
  -- Strong induction on the cardinality of a subset `S ⊆ B` with `|E(S)| > |S| * t`
  suffices ∀ k : ℕ, ∀ S : Finset V, S.card = k → S ⊆ B →
      (S.card : ℝ) * t < (inducedEdgeCount G S : ℝ) →
      ∃ H ⊆ S, H.Nonempty ∧ ∀ x ∈ H, t ≤ (degIn G x H : ℝ) from
    this B.card B rfl Finset.Subset.rfl hE
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard hSB hES
    by_cases hmin : ∀ x ∈ S, t ≤ (degIn G x S : ℝ)
    · have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        subst hemp
        have h0 : inducedEdgeCount G ∅ = 0 := by
          have := inducedEdgeCount_eq_half_pairEdges G ∅
          unfold pairEdges at this
          simp at this
          omega
        simp [h0] at hES
      exact ⟨S, Finset.Subset.rfl, hSne, hmin⟩
    · push Not at hmin
      obtain ⟨v, hvS, hvdeg⟩ := hmin
      set S' := S.erase v
      have hS'card : S'.card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvS
      have hS'sub : S' ⊆ B := (Finset.erase_subset v S).trans hSB
      have hdiff : inducedEdgeCount G S ≤ inducedEdgeCount G S' + degIn G v S := by
        have h1 := inducedEdgeCount_eq_half_pairEdges G S
        have h2 := inducedEdgeCount_eq_half_pairEdges G S'
        have hpe : pairEdges G S S = pairEdges G S' S' + 2 * degIn G v S := by
          have hS_eq : S = insert v S' := (Finset.insert_erase hvS).symm
          have hvnot : v ∉ S' := Finset.notMem_erase v S
          rw [pairEdges_eq_sum_degIn, pairEdges_eq_sum_degIn]
          rw [← Finset.add_sum_erase S (fun u => degIn G u S) hvS]
          have hdeg_step : ∀ u ∈ S', degIn G u S = degIn G u S' + if G.Adj u v then 1 else 0 := by
            intro u _
            unfold degIn
            rw [hS_eq, Finset.filter_insert]
            split_ifs with hadj
            · rw [Finset.card_insert_of_notMem (by simp [hvnot])]
            · simp
          have hsum_step : ∑ u ∈ S', degIn G u S =
              ∑ u ∈ S', degIn G u S' + ∑ u ∈ S', (if G.Adj u v then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl hdeg_step
          change degIn G v S + ∑ u ∈ S', degIn G u S = ∑ u ∈ S', degIn G u S' + 2 * degIn G v S
          rw [hsum_step]
          have hsym_cnt : ∑ u ∈ S', (if G.Adj u v then 1 else 0) = degIn G v S := by
            unfold degIn
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext u
            simp only [Finset.mem_filter, S', Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, huS⟩, huv⟩
              exact ⟨huS, huv.symm⟩
            · rintro ⟨huS, hvu⟩
              exact ⟨⟨(G.ne_of_adj hvu).symm, huS⟩, hvu.symm⟩
          rw [hsym_cnt]
          omega
        omega
      have hES' : (S'.card : ℝ) * t < (inducedEdgeCount G S' : ℝ) := by
        have hc : (S'.card : ℝ) + 1 = (S.card : ℝ) := by
          exact_mod_cast Finset.card_erase_add_one hvS
        have hmul : (S'.card : ℝ) * t + t = (S.card : ℝ) * t := by rw [← hc]; ring
        have hd : (inducedEdgeCount G S : ℝ) ≤ (inducedEdgeCount G S' : ℝ) + (degIn G v S : ℝ) := by
          exact_mod_cast hdiff
        linarith
      obtain ⟨H, hHS', hHne, hHdeg⟩ := ih S'.card hS'card S' rfl hS'sub hES'
      exact ⟨H, hHS'.trans (Finset.erase_subset v S), hHne, hHdeg⟩

theorem prove_claim_8 : claim_8 := by
  classical
  intro V _ _ G A B C ε β n hAB hβAB hBC hβBC hεβ hABd hACd hBCd hAn hCn hEB
  have hε : 0 < ε := hAB.1
  have hBne : B.Nonempty := hAB.2.2.1
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hβle1 : β ≤ 1 := hβAB.trans (pairDensity_le_one G A B)
  have hεlt : ε < 1 / 50 := by linarith
  have hcore_cond : (B.card : ℝ) * (2 * ε * (B.card : ℝ)) < (inducedEdgeCount G B : ℝ) := by
    have hsq : (0 : ℝ) < (B.card : ℝ) ^ 2 := sq_pos_of_pos hBpos
    nlinarith
  obtain ⟨H, hHB, hHne, hHdeg⟩ := exists_core G B (2 * ε * (B.card : ℝ)) hcore_cond
  have hHcard : 2 * ε * (B.card : ℝ) < (H.card : ℝ) := by
    obtain ⟨z, hzH⟩ := hHne
    have hdegz : 2 * ε * (B.card : ℝ) ≤ (degIn G z H : ℝ) := hHdeg z hzH
    have hlt : degIn G z H < H.card := by
      unfold degIn
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨z, hzH, by simp⟩
    have hltR : (degIn G z H : ℝ) < (H.card : ℝ) := by exact_mod_cast hlt
    linarith
  -- Apply Fact 1 (strict form) to (B, A) with Y = A
  have hBA : isEpsRegular G ε B A := isEpsRegular_symm G ε A B hAB
  have hAcond : ε * (A.card : ℝ) ≤ (A.card : ℝ) := by nlinarith
  have hbadA := fact1_strict G ε B A A hBA Finset.Subset.rfl hAcond
  set badA := B.filter (fun u => (degIn G u A : ℝ) < (pairDensity G B A - ε) * (A.card : ℝ))
  have hx_ex : (H \ badA).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : (H.card : ℝ) ≤ (badA.card : ℝ) := by exact_mod_cast Finset.card_le_card hemp
    linarith
  obtain ⟨x, hx⟩ := hx_ex
  rw [Finset.mem_sdiff] at hx
  have hxH : x ∈ H := hx.1
  have hxB : x ∈ B := hHB hxH
  have hdxA : (β - ε) * (n : ℝ) ≤ (degIn G x A : ℝ) := by
    have hnotbad : ¬((degIn G x A : ℝ) < (pairDensity G B A - ε) * (A.card : ℝ)) :=
      fun hlt => hx.2 (Finset.mem_filter.mpr ⟨hxB, hlt⟩)
    push Not at hnotbad
    rw [pairDensity_comm G B A, hAn] at hnotbad
    have : (β - ε) * (n : ℝ) ≤ (pairDensity G A B - ε) * (n : ℝ) := by
      gcongr
    linarith
  -- Apply Fact 1 (strict form) to (B, C) with Y = C
  have hCcond : ε * (C.card : ℝ) ≤ (C.card : ℝ) := by nlinarith
  have hbadC := fact1_strict G ε B C C hBC Finset.Subset.rfl hCcond
  set badC := B.filter (fun u => (degIn G u C : ℝ) < (pairDensity G B C - ε) * (C.card : ℝ))
  set NHx := H.filter (fun y => G.Adj x y)
  have hNHx_card : 2 * ε * (B.card : ℝ) ≤ (NHx.card : ℝ) := hHdeg x hxH
  have hy_ex : (NHx \ badC).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : (NHx.card : ℝ) ≤ (badC.card : ℝ) := by exact_mod_cast Finset.card_le_card hemp
    linarith
  obtain ⟨y, hy⟩ := hy_ex
  rw [Finset.mem_sdiff] at hy
  have hyNHx : y ∈ NHx := hy.1
  have hyH : y ∈ H := (Finset.mem_filter.mp hyNHx).1
  have hxy : G.Adj x y := (Finset.mem_filter.mp hyNHx).2
  have hyB : y ∈ B := hHB hyH
  have hdyC : (β - ε) * (n : ℝ) ≤ (degIn G y C : ℝ) := by
    have hnotbad : ¬((degIn G y C : ℝ) < (pairDensity G B C - ε) * (C.card : ℝ)) :=
      fun hlt => hy.2 (Finset.mem_filter.mpr ⟨hyB, hlt⟩)
    push Not at hnotbad
    rw [hCn] at hnotbad
    have : (β - ε) * (n : ℝ) ≤ (pairDensity G B C - ε) * (n : ℝ) := by
      gcongr
    linarith
  exact ⟨x, hxB, y, hyB, hxy, hdxA, hdyC⟩

lemma cycle3_of_adj {V : Type*} (G : SimpleGraph V) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    containsCycle G 3 := by
  refine ⟨a, SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca .nil)), ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  refine ⟨⟨?_⟩, by simp, ?_⟩
  · simp [SimpleGraph.Walk.edges, hne_ab, hne_bc, hne_ca, hne_ab.symm, hne_ca.symm]
  · simp [hne_bc, hne_ab.symm, hne_ca]

lemma cycle4_of_adj {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    containsCycle G 4 := by
  refine ⟨a, SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
    (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda .nil))), ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hne_da : d ≠ a := G.ne_of_adj hda
  refine ⟨⟨?_⟩, by simp, ?_⟩
  · simp [SimpleGraph.Walk.edges, hne_ab, hne_bc, hne_cd, hne_da,
      hne_ab.symm, hne_da.symm, hac, hac.symm, hbd]
  · simp [hne_bc, hbd, hne_ab.symm, hne_cd, hac.symm, hne_da]

theorem prove_claim_13 : claim_13 := by
  classical
  intro V _ _ G _ c hc hmin hn
  by_contra hno
  push Not at hno
  have hno3 : ¬containsCycle G 3 := fun h => hno 3 (by norm_num) (by norm_num) h
  have hno4 : ¬containsCycle G 4 := fun h => hno 4 (by norm_num) (by norm_num) h
  have hVpos : 0 < Fintype.card V := by
    have : (0 : ℝ) < (Fintype.card V : ℝ) := lt_trans (by positivity) hn
    exact Nat.cast_pos.mp this
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hVpos
  set N1 := G.neighborFinset v
  set S : V → Finset V := fun u => (G.neighborFinset u).erase v
  -- No edges inside N1 (else C3)
  have hN1_indep : ∀ u ∈ N1, ∀ w ∈ N1, ¬G.Adj u w := by
    intro u hu w hw huw
    rw [SimpleGraph.mem_neighborFinset] at hu hw
    exact hno3 (cycle3_of_adj G hu huw hw.symm)
  -- S u disjoint from {v} and N1
  have hSv : ∀ u ∈ N1, v ∉ S u := fun u _ => Finset.notMem_erase v _
  have hSN1 : ∀ u ∈ N1, Disjoint (S u) N1 := by
    intro u hu
    rw [Finset.disjoint_left]
    intro w hwS hwN1
    have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_of_mem_erase hwS)
    exact hN1_indep u hu w hwN1 huw
  -- S u pairwise disjoint for distinct u ∈ N1 (else C4)
  have hS_disj : (N1 : Set V).PairwiseDisjoint S := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have hvu₁ : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp hu₁
    have hvu₂ : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp hu₂
    have hu₁w : G.Adj u₁ w := (SimpleGraph.mem_neighborFinset G u₁ w).mp (Finset.mem_of_mem_erase hw₁)
    have hu₂w : G.Adj u₂ w := (SimpleGraph.mem_neighborFinset G u₂ w).mp (Finset.mem_of_mem_erase hw₂)
    have hvw : v ≠ w := (Finset.ne_of_mem_erase hw₁).symm
    exact hno4 (cycle4_of_adj G hvu₁ hu₁w hu₂w.symm hvu₂.symm hvw hne)
  -- Count vertices in {v} ∪ N1 ∪ biUnion N1 S
  have hdisj1 : Disjoint ({v} : Finset V) N1 := by
    rw [Finset.disjoint_singleton_left, SimpleGraph.mem_neighborFinset]
    exact G.loopless.irrefl v
  have hdisj2 : Disjoint ({v} ∪ N1) (N1.biUnion S) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
      rintro ⟨u, hu, hvS⟩
      exact hSv u hu hvS
    · rw [Finset.disjoint_biUnion_right]
      intro u hu
      exact (hSN1 u hu).symm
  have htot_le : 1 + N1.card + ∑ u ∈ N1, (S u).card ≤ Fintype.card V := by
    have h1 : (({v} ∪ N1) ∪ N1.biUnion S).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton, Finset.card_biUnion hS_disj] at h1
    exact h1
  set δ := G.minDegree
  have hN1_ge : δ ≤ N1.card := G.minDegree_le_degree v
  have hS_ge : ∀ u ∈ N1, δ - 1 ≤ (S u).card := by
    intro u hu
    have hvmem : v ∈ G.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset G u v).mpr ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
    have hdu : δ ≤ (G.neighborFinset u).card := G.minDegree_le_degree u
    have hcard : (S u).card + 1 = (G.neighborFinset u).card := Finset.card_erase_add_one hvmem
    omega
  have hsum_ge : N1.card * (δ - 1) ≤ ∑ u ∈ N1, (S u).card := by
    calc N1.card * (δ - 1) = ∑ _u ∈ N1, (δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ N1, (S u).card := Finset.sum_le_sum hS_ge
  have hδpos : 1 ≤ δ := by
    have hδR : (0 : ℝ) < (δ : ℝ) := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hVpos)) hmin
    exact Nat.cast_pos.mp hδR
  have hquad_nat : 1 + δ * δ ≤ Fintype.card V := by
    have h1 : δ * (δ - 1) ≤ N1.card * (δ - 1) := Nat.mul_le_mul_right _ hN1_ge
    have h2 : δ + δ * (δ - 1) = δ * δ := by
      cases δ with
      | zero => omega
      | succ d => simp [Nat.mul_succ]; ring
    omega
  have hquadR : 1 + (δ : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) := by
    have : (1 + δ * δ : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hquad_nat
    linarith [sq (δ : ℝ)]
  have hc2n : 1 < c ^ 2 * (Fintype.card V : ℝ) := by
    have hci : (c ^ 2)⁻¹ < (Fintype.card V : ℝ) := by simpa [inv_pow] using hn
    have hc2pos : 0 < c ^ 2 := sq_pos_of_pos hc
    calc (1 : ℝ) = c ^ 2 * (c ^ 2)⁻¹ := (mul_inv_cancel₀ hc2pos.ne').symm
      _ < c ^ 2 * (Fintype.card V : ℝ) := mul_lt_mul_of_pos_left hci hc2pos
  have hδsq : c ^ 2 * (Fintype.card V : ℝ) ^ 2 ≤ (δ : ℝ) ^ 2 := by
    have h1 : (c * (Fintype.card V : ℝ)) ^ 2 ≤ (δ : ℝ) ^ 2 := by
      gcongr
    linarith [mul_pow c (Fintype.card V : ℝ) 2]
  have hVge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hVpos
  nlinarith

lemma book2_from_edge_and_pages {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {x y : V} {P : Finset V} {n : ℕ}
    (hxy : G.Adj x y) (hxP : x ∉ P) (hyP : y ∉ P) (hn : n ≤ P.card)
    (hP : ∀ z ∈ P, G.Adj x z ∧ G.Adj y z) :
    containsBook G 2 n := by
  obtain ⟨T, hTP, hTcard⟩ := Finset.exists_subset_card_eq hn
  refine ⟨{x, y}, T, Finset.card_pair (G.ne_of_adj hxy), hTcard, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hxP (hTP hvT)
    · exact hyP (hTP hvT)
  · rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact fun _ => hxy
  · intro s hs t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact (hP t (hTP ht)).1
    · exact (hP t (hTP ht)).2

theorem prove_claim_14 : claim_14 := by
  intro V _ _ G V₁ V₂ V₃ n h3
  rcases h3 with ⟨hd12, hd13, hd23, hunion, hc1, hc2, hc3, hna12, hna13, hna23⟩
  have hne1 : V₁.Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := hc1.nonempty
    exact ⟨x, hx⟩
  have hne2 : V₂.Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := hc2.nonempty
    exact ⟨x, hx⟩
  have hne3 : V₃.Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := hc3.nonempty
    exact ⟨x, hx⟩
  -- Helper for part (i)
  have hpart1 : ∀ A B C : Finset V, Disjoint A B → Disjoint A C → Disjoint B C →
      A.Nonempty → B.Nonempty → n ≤ C.card →
      (∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) →
      (∀ x ∈ A, ∀ z ∈ C, ¬G.Adj x z) →
      (∀ y ∈ B, ∀ z ∈ C, ¬G.Adj y z) →
      containsBook Gᶜ 2 n := by
    intro A B C hAB hAC hBC ⟨x, hxA⟩ ⟨y, hyB⟩ hnC hnaAB hnaAC hnaBC
    have hxy : Gᶜ.Adj x y := ⟨fun heq => Finset.disjoint_left.mp hAB hxA (heq ▸ hyB), hnaAB x hxA y hyB⟩
    have hxC : x ∉ C := Finset.disjoint_left.mp hAC hxA
    have hyC : y ∉ C := Finset.disjoint_left.mp hBC hyB
    refine book2_from_edge_and_pages Gᶜ hxy hxC hyC hnC fun z hzC => ⟨?_, ?_⟩
    · exact ⟨fun heq => hxC (heq ▸ hzC), hnaAC x hxA z hzC⟩
    · exact ⟨fun heq => hyC (heq ▸ hzC), hnaBC y hyB z hzC⟩
  -- Helper for part (ii)
  have hpart2 : ∀ A B C : Finset V, Disjoint A B → Disjoint A C → Disjoint B C →
      (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬G.Adj x y) → n ≤ B.card + C.card →
      (∀ x ∈ A, ∀ z ∈ B, ¬G.Adj x z) →
      (∀ x ∈ A, ∀ z ∈ C, ¬G.Adj x z) →
      containsBook Gᶜ 2 n := by
    intro A B C hAB hAC hBC ⟨x, hxA, y, hyA, hne, hna⟩ hnBC hnaAB hnaAC
    have hxy : Gᶜ.Adj x y := ⟨hne, hna⟩
    have hxBC : x ∉ B ∪ C := by
      rw [Finset.mem_union]; push Not
      exact ⟨Finset.disjoint_left.mp hAB hxA, Finset.disjoint_left.mp hAC hxA⟩
    have hyBC : y ∉ B ∪ C := by
      rw [Finset.mem_union]; push Not
      exact ⟨Finset.disjoint_left.mp hAB hyA, Finset.disjoint_left.mp hAC hyA⟩
    have hcard : n ≤ (B ∪ C).card := by rwa [Finset.card_union_of_disjoint hBC]
    refine book2_from_edge_and_pages Gᶜ hxy hxBC hyBC hcard fun z hz => ?_
    rw [Finset.mem_union] at hz
    rcases hz with hzB | hzC
    · exact ⟨⟨fun heq => hxBC (Finset.mem_union_left C (heq ▸ hzB)), hnaAB x hxA z hzB⟩,
             ⟨fun heq => hyBC (Finset.mem_union_left C (heq ▸ hzB)), hnaAB y hyA z hzB⟩⟩
    · exact ⟨⟨fun heq => hxBC (Finset.mem_union_right B (heq ▸ hzC)), hnaAC x hxA z hzC⟩,
             ⟨fun heq => hyBC (Finset.mem_union_right B (heq ▸ hzC)), hnaAC y hyA z hzC⟩⟩
  refine ⟨fun hmax => ?_, fun hcase => ?_⟩
  · rcases le_max_iff.mp hmax with h12 | h3c
    · rcases le_max_iff.mp h12 with h1c | h2c
      · exact hpart1 V₂ V₃ V₁ hd23 hd12.symm hd13.symm hne2 hne3 h1c hna23
          (fun x hx z hz => fun hadj => hna12 z hz x hx hadj.symm)
          (fun y hy z hz => fun hadj => hna13 z hz y hy hadj.symm)
      · exact hpart1 V₁ V₃ V₂ hd13 hd12 hd23.symm hne1 hne3 h2c hna13 hna12
          (fun y hy z hz => fun hadj => hna23 z hz y hy hadj.symm)
    · exact hpart1 V₁ V₂ V₃ hd12 hd13 hd23 hne1 hne2 h3c hna12 hna13 hna23
  · rcases hcase with ⟨hne, hcard⟩ | ⟨hne, hcard⟩ | ⟨hne, hcard⟩
    · exact hpart2 V₁ V₂ V₃ hd12 hd13 hd23 hne hcard hna12 hna13
    · exact hpart2 V₂ V₁ V₃ hd12.symm hd23 hd13 hne hcard
        (fun x hx z hz => fun hadj => hna12 z hz x hx hadj.symm) hna23
    · exact hpart2 V₃ V₁ V₂ hd13.symm hd23.symm hd12 hne hcard
        (fun x hx z hz => fun hadj => hna13 z hz x hx hadj.symm)
        (fun x hx z hz => fun hadj => hna23 z hz x hx hadj.symm)

lemma cycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (h : containsCycle G m) : m ≤ Fintype.card V := by
  classical
  rcases h with ⟨v, p, hp, rfl⟩
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen : p.support.tail.length = p.length := by
    have h1 := p.length_support
    have h2 : p.support.tail.length = p.support.length - 1 := List.length_tail
    omega
  rw [← hlen]
  calc p.support.tail.length
      = p.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

theorem refute_claim_15 : ¬ claim_15 := by
  classical
  intro h
  -- Counterexample: n = 1001, m = 1502, V = Fin 3003, u = 0,
  -- V₁ = {1..1501} (clique K_1501), V₂ = {1502..3002} (clique K_1501), u adj to all other vertices.
  let B : SimpleGraph (Fin 3003) :=
    { Adj := fun x y => x ≠ y ∧ (x.val = 0 ∨ y.val = 0 ∨ (x.val ≤ 1501 ∧ y.val ≤ 1501) ∨ (1502 ≤ x.val ∧ 1502 ≤ y.val))
      symm := ⟨fun x y ⟨hne, hxy⟩ => ⟨hne.symm, by omega⟩⟩
      loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩ }
  let u : Fin 3003 := ⟨0, by omega⟩
  let V₁ : Finset (Fin 3003) := Finset.univ.filter fun x => 1 ≤ x.val ∧ x.val ≤ 1501
  let V₂ : Finset (Fin 3003) := Finset.univ.filter fun x => 1502 ≤ x.val
  have hV₁_card : V₁.card = 1501 := by
    have hbij : V₁ = (Finset.Icc 1 1501).attach.image (fun i => ⟨i.1, by have := (Finset.mem_Icc.mp i.2).2; omega⟩) := by
      ext x
      simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Finset.mem_Icc, Subtype.exists]
      constructor
      · intro hx; exact ⟨x.val, hx, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hV₂_card : V₂.card = 1501 := by
    have hbij : V₂ = (Finset.Icc 1502 3002).attach.image (fun i => ⟨i.1, by have := (Finset.mem_Icc.mp i.2).2; omega⟩) := by
      ext x
      simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Finset.mem_Icc, Subtype.exists]
      constructor
      · intro hx; exact ⟨x.val, ⟨hx, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha.1
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hmin : 1001 ≤ B.minDegree := by
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_
    by_cases hv0 : v.val = 0
    · have hsub : V₁ ⊆ B.neighborFinset v := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        have hx1 := (Finset.mem_filter.mp hx).2
        exact ⟨by intro heq; subst heq; omega, Or.inl hv0⟩
      calc 1001 ≤ V₁.card := by omega
        _ ≤ (B.neighborFinset v).card := Finset.card_le_card hsub
    · by_cases hv1 : v.val ≤ 1501
      · have hsub : V₁.erase v ⊆ B.neighborFinset v := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          have hne : x ≠ v := Finset.ne_of_mem_erase hx
          have hx1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
          exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨hv1, hx1.2⟩))⟩
        have hvV1 : v ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hv1⟩
        have hce := Finset.card_erase_add_one hvV1
        calc 1001 ≤ (V₁.erase v).card := by omega
          _ ≤ (B.neighborFinset v).card := Finset.card_le_card hsub
      · have hsub : V₂.erase v ⊆ B.neighborFinset v := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          have hne : x ≠ v := Finset.ne_of_mem_erase hx
          have hx2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
          exact ⟨hne.symm, Or.inr (Or.inr (Or.inr ⟨by omega, hx2⟩))⟩
        have hvV2 : v ∈ V₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hce := Finset.card_erase_add_one hvV2
        calc 1001 ≤ (V₂.erase v).card := by omega
          _ ≤ (B.neighborFinset v).card := Finset.card_le_card hsub
  have hnotBip_clique : ∀ (a b c : Fin 3003), B.Adj a b → B.Adj b c → B.Adj a c → ¬B.IsBipartite := by
    intro a b c hab hbc hac ⟨col⟩
    have h1 := col.valid hab
    have h2 := col.valid hbc
    have h3 := col.valid hac
    have ha := (col a).isLt
    have hb := (col b).isLt
    have hc := (col c).isLt
    omega
  have hB_nonbip : ¬B.IsBipartite := by
    refine hnotBip_clique ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ?_ ?_ ?_ <;>
      exact ⟨by decide, by simp⟩
  have hnoBook : ¬containsBook Bᶜ 2 1001 := by
    rintro ⟨S, T, hScard, hTcard, _, hScliq, hST⟩
    obtain ⟨x, hxS, y, hyS, hxyne⟩ : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
      obtain ⟨x, y, hne, hpair⟩ := Finset.card_eq_two.mp hScard
      subst hpair
      exact ⟨x, by simp, y, by simp, hne⟩
    obtain ⟨z, hzT⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    have hxy : Bᶜ.Adj x y := hScliq hxS hyS hxyne
    have hxz : Bᶜ.Adj x z := hST x hxS z hzT
    have hyz : Bᶜ.Adj y z := hST y hyS z hzT
    -- In Bᶜ, every edge connects V₁ and V₂, so Bᶜ is triangle-free!
    have hedge : ∀ p q : Fin 3003, Bᶜ.Adj p q →
        (1 ≤ p.val ∧ p.val ≤ 1501 ∧ 1502 ≤ q.val) ∨ (1502 ≤ p.val ∧ 1 ≤ q.val ∧ q.val ≤ 1501) := by
      intro p q ⟨hne, hnot⟩
      dsimp [B] at hnot
      push Not at hnot
      have := hnot hne
      omega
    have e1 := hedge x y hxy
    have e2 := hedge x z hxz
    have e3 := hedge y z hyz
    omega
  have hV₂_clique : ∀ x y : V₂, x ≠ y → (B.induce (V₂ : Set (Fin 3003))).Adj x y := by
    intro x y hne
    have hx := (Finset.mem_filter.mp x.2).2
    have hy := (Finset.mem_filter.mp y.2).2
    exact ⟨fun heq => hne (Subtype.ext heq), Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))⟩
  have hV₁_conn : (B.induce (V₁ : Set (Fin 3003))).Connected := by
    have : Nonempty (V₁ : Set (Fin 3003)) :=
      ⟨⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by decide⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · have hx := (Finset.mem_filter.mp x.2).2
      have hy := (Finset.mem_filter.mp y.2).2
      exact SimpleGraph.Adj.reachable ⟨fun heq => hxy (Subtype.ext heq), Or.inr (Or.inr (Or.inl ⟨hx.2, hy.2⟩))⟩
  have hV₂_conn : (B.induce (V₂ : Set (Fin 3003))).Connected := by
    have : Nonempty (V₂ : Set (Fin 3003)) :=
      ⟨⟨⟨1502, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hV₂_clique x y hxy)
  have hV₂_nonbip : ¬(B.induce (V₂ : Set (Fin 3003))).IsBipartite := by
    rintro ⟨col⟩
    let a : V₂ := ⟨⟨1502, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
    let b : V₂ := ⟨⟨1503, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
    let c : V₂ := ⟨⟨1504, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
    have h1 := col.valid (hV₂_clique a b (by decide))
    have h2 := col.valid (hV₂_clique b c (by decide))
    have h3 := col.valid (hV₂_clique a c (by decide))
    have ha := (col a).isLt
    have hb := (col b).isLt
    have hc := (col c).isLt
    omega
  have hcardV2_set : Fintype.card (V₂ : Set (Fin 3003)) = 1501 := by
    rw [← hV₂_card]
    convert Fintype.card_coe V₂
  have hV₂_2conn : isTwoConnected (B.induce (V₂ : Set (Fin 3003))) := by
    refine ⟨by rw [hcardV2_set]; omega, fun v => ?_⟩
    have : Nonempty ({v}ᶜ : Set (V₂ : Set (Fin 3003))) := by
      let a : (V₂ : Set (Fin 3003)) := ⟨⟨1502, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      let b : (V₂ : Set (Fin 3003)) := ⟨⟨1503, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      by_cases hva : v = a
      · exact ⟨⟨b, by intro hmem; simp [hva] at hmem; exact absurd hmem (by decide)⟩⟩
      · exact ⟨⟨a, by intro hmem; simp at hmem; exact hva hmem.symm⟩⟩
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hV₂_clique x.1 y.1 (fun heq => hxy (Subtype.ext heq)))
  have hcyc : containsCycle (B.induce (V₂ : Set (Fin 3003))) 1502 :=
    h 1001 1502 (by omega) (by omega) (by norm_num) (Fin 3003) B u V₁ V₂
      (by simp) hmin hB_nonbip hnoBook
      (by simp [V₁, u]) (by simp [V₂, u])
      (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp [V₁, V₂] at hx1 hx2; omega)
      (by ext x; simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]; change (1 ≤ x.val ∧ x.val ≤ 1501) ∨ 1502 ≤ x.val ↔ x.val ≠ 0; omega)
      hV₁_conn hV₂_conn
      (by intro x hx y hy ⟨_, hor⟩; simp [V₁, V₂] at hx hy; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hV₂_nonbip hV₂_2conn
  have hle := cycle_length_le_card hcyc
  rw [hcardV2_set] at hle
  omega

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  -- k = 3, ξ = 1/20, β = 1/10000, ε = (1/20000)^2 = 1/400000000, m = 400000000
  have hspec := h 3 (by omega) (1 / 20 : ℝ) (1 / 400000000 : ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 400000000 (by norm_num)
  dsimp only at hspec
  have hsqrt : Real.sqrt (1 / 400000000 : ℝ) = 1 / 20000 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hmono := hspec 399999998 400000000 ⟨199999999, by omega⟩ ⟨200000000, by omega⟩
    (by rw [hsqrt]; norm_num) (by omega) (by omega)
  rw [hsqrt] at hmono
  norm_num at hmono

lemma twice_card_edges_le_sq {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] :
    2 * F.edgeFinset.card ≤ m * m := by
  have h2 := F.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin m, F.degree v ≤ m * m := by
    calc ∑ v : Fin m, F.degree v
        ≤ ∑ _v : Fin m, m := Finset.sum_le_sum fun v _ => by
          have hlt := F.degree_lt_card_verts v
          rw [Fintype.card_fin] at hlt
          exact Nat.le_of_lt hlt
      _ = m * m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  have hspec := h 3 (by omega) (1 / 20 : ℝ) (1 / 400000000 : ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 400000000 (by norm_num) (⊤ : SimpleGraph (Fin 400000000))
  have hbad : (((Finset.univ : Finset (Fin 400000000)).offDiag.filter
      fun p => ¬(⊤ : SimpleGraph (Fin 400000000)).Adj p.1 p.2).card : ℝ)
      ≤ (1 / 400000000 : ℝ) * (400000000 : ℝ) ^ 2 := by
    have hemp : ((Finset.univ : Finset (Fin 400000000)).offDiag.filter
        fun p => ¬(⊤ : SimpleGraph (Fin 400000000)).Adj p.1 p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rw [Finset.mem_offDiag] at hp
      exact not_not.mpr hp.2.2
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  have hge := hspec hbad
  have hcard : 2 * (⊤ : SimpleGraph (Fin 400000000)).edgeFinset.card ≤ 400000000 * 400000000 :=
    twice_card_edges_le_sq (⊤ : SimpleGraph (Fin 400000000))
  have hcardR : (2 : ℝ) * ((⊤ : SimpleGraph (Fin 400000000)).edgeFinset.card : ℝ)
      ≤ (400000000 : ℝ) * (400000000 : ℝ) := by exact_mod_cast hcard
  linarith

theorem prove_claim_18 : claim_18 := by
  intro k hk ξ ε hξ0 hξ1 hε0 hεlt m hm β m₂ rhs d hd1 hd2
  set K : ℝ := (k : ℝ) + 2
  have hK : (5 : ℝ) ≤ K := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hKpos : 0 < K := by linarith
  set s : ℝ := Real.sqrt ε
  have hs0 : 0 < s := Real.sqrt_pos.mpr hε0
  have hβ_eq : β = ξ / (20 * K ^ 2) := rfl
  have hβ0 : 0 < β := by rw [hβ_eq]; positivity
  have hs_lt_β : s < β := by
    rw [← Real.sqrt_sq hβ0.le]
    exact Real.sqrt_lt_sqrt hε0.le hεlt
  have hm_ge : ε⁻¹ ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (inv_pos.mpr hε0) hm_ge
  set c : ℝ := ((k : ℝ) + 1 + ξ / 2) / K - s
  have hm₂_eq : m₂ = (1 / K - β - s) * (m : ℝ) := rfl
  have hrhs_eq : ∀ x : ℝ, rhs x = c * x * (m : ℝ) - x * (x - 1) / 2 := fun _ => rfl
  rw [hrhs_eq m₂, hrhs_eq d]
  have hfactor : (c * d * (m : ℝ) - d * (d - 1) / 2) - (c * m₂ * (m : ℝ) - m₂ * (m₂ - 1) / 2)
      = (d - m₂) * (c * (m : ℝ) - (d + m₂ - 1) / 2) := by ring
  suffices hpos : 0 ≤ (d - m₂) * (c * (m : ℝ) - (d + m₂ - 1) / 2) by linarith
  refine mul_nonneg (by linarith) ?_
  have hcoef : (1 + (1 / K - β - s)) / 2 ≤ c := by
    have h1 : 2 * c - 1 - (1 / K - β - s) = (K - 3 + ξ) / K + β - s := by
      dsimp only [c, K]
      field_simp
      ring
    have h2 : 0 ≤ (K - 3 + ξ) / K := by
      have : 0 ≤ K - 3 + ξ := by linarith
      positivity
    linarith
  have hm2_le : d + m₂ ≤ (m : ℝ) + m₂ := by linarith
  have hsum_m : (m : ℝ) + m₂ = (1 + (1 / K - β - s)) * (m : ℝ) := by rw [hm₂_eq]; ring
  nlinarith


-- ===== part2_bondy.lean =====

def IsPathVec {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V) : Prop :=
  Function.Injective f ∧ ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)

def IsCycleVec {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V) : Prop :=
  3 ≤ k ∧ Function.Injective f ∧
  ∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

def pathWalkFrom {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hk : 0 < k) : ∀ (t : ℕ) (ht : t < k), G.Walk (f ⟨k - 1 - t, by omega⟩) (f ⟨k - 1, by omega⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | t + 1, ht =>
      have h1 : G.Adj (f ⟨k - 1 - (t + 1), by omega⟩) (f ⟨k - 1 - t, by omega⟩) := by
        have := hadj (k - 1 - (t + 1)) (by omega)
        convert this using 2
        ext; dsimp; omega
      SimpleGraph.Walk.cons h1 (pathWalkFrom G f hadj hk t (by omega))

lemma pathWalkFrom_length {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hk : 0 < k) : ∀ (t : ℕ) (ht : t < k), (pathWalkFrom G f hadj hk t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by
      simp [pathWalkFrom, pathWalkFrom_length G f hadj hk t (by omega)]

lemma pathWalkFrom_support {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hk : 0 < k) : ∀ (t : ℕ) (ht : t < k),
      (pathWalkFrom G f hadj hk t ht).support =
        (List.range (t + 1)).map (fun j => if hj : k - 1 - t + j < k then f ⟨k - 1 - t + j, hj⟩ else f ⟨0, hk⟩)
  | 0, _ => by
      simp only [pathWalkFrom, SimpleGraph.Walk.support_nil, show 0 + 1 = 1 by rfl,
        List.range_one, List.map_cons, List.map_nil, show k - 1 - 0 + 0 < k by omega, ↓reduceDIte]
      rfl
  | t + 1, ht => by
      simp only [pathWalkFrom, SimpleGraph.Walk.support_cons, pathWalkFrom_support G f hadj hk t (by omega)]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp only [Nat.add_zero, show k - 1 - (t + 1) < k by omega, ↓reduceDIte]
      · refine List.map_congr_left fun j hj => ?_
        have hjlt : j < t + 1 := List.mem_range.mp hj
        simp only [Function.comp_apply, show k - 1 - t + j < k by omega,
          show k - 1 - (t + 1) + (j + 1) < k by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega

lemma pathWalkFrom_edges_mem {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hk : 0 < k) : ∀ (t : ℕ) (ht : t < k) (e : Sym2 V),
      e ∈ (pathWalkFrom G f hadj hk t ht).edges →
      ∃ (i : ℕ) (hi : i + 1 < k), e = s(f ⟨i, by omega⟩, f ⟨i + 1, hi⟩)
  | 0, _, _, he => by simp [pathWalkFrom] at he
  | t + 1, ht, e, he => by
      simp only [pathWalkFrom, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · refine ⟨k - 1 - (t + 1), by omega, ?_⟩
        congr 2 <;> (ext; dsimp; omega)
      · exact pathWalkFrom_edges_mem G f hadj hk t (by omega) e he'

lemma containsCycle_of_cycleVec {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : IsCycleVec G f) : containsCycle G k := by
  rcases hf with ⟨hk3, hinj, hadj⟩
  have hk0 : 0 < k := by omega
  have hpathAdj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    have h := hadj ⟨i, by omega⟩
    have hmod : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt hi
    convert h using 2
    ext; dsimp; exact hmod.symm
  let p := pathWalkFrom G f hpathAdj hk0 (k - 1) (by omega)
  have hclose : G.Adj (f ⟨k - 1, by omega⟩) (f ⟨k - 1 - (k - 1), by omega⟩) := by
    have h := hadj ⟨k - 1, by omega⟩
    have hmod : (k - 1 + 1) % k = 0 := by
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    convert h using 2
    ext; dsimp; rw [hmod]; omega
  let q : G.Walk (f ⟨k - 1, by omega⟩) (f ⟨k - 1, by omega⟩) := SimpleGraph.Walk.cons hclose p
  have hpsupp_nodup : p.support.Nodup := by
    rw [pathWalkFrom_support]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have halt : a < k := by have := List.mem_range.mp ha; omega
    have hblt : b < k := by have := List.mem_range.mp hb; omega
    simp only [show k - 1 - (k - 1) + a < k by omega,
      show k - 1 - (k - 1) + b < k by omega, ↓reduceDIte] at hab
    have hval := congrArg Fin.val (hinj hab); dsimp at hval; omega
  have hptrail : p.IsTrail := ⟨SimpleGraph.Walk.edges_nodup_of_support_nodup hpsupp_nodup⟩
  have hnotmem : s(f ⟨k - 1, by omega⟩, f ⟨k - 1 - (k - 1), by omega⟩) ∉ p.edges := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := pathWalkFrom_edges_mem G f hpathAdj hk0 (k - 1) (by omega) _ hmem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (hinj h2); dsimp at this; omega
    · have ha := congrArg Fin.val (hinj h1)
      have hb := congrArg Fin.val (hinj h2)
      dsimp at ha hb
      omega
  refine ⟨f ⟨k - 1, by omega⟩, q, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨(SimpleGraph.Walk.isTrail_cons hclose p).mpr ⟨hptrail, hnotmem⟩,
      by simp [q], by simpa [q] using hpsupp_nodup⟩
  · simp [q, p, pathWalkFrom_length]
    omega

lemma cycleVec_of_containsCycle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hc : containsCycle G k) : ∃ f : Fin k → V, IsCycleVec G f := by
  rcases hc with ⟨v, p, hp, rfl⟩
  have hk3 : 3 ≤ p.length := hp.three_le_length
  let f : Fin p.length → V := fun i => p.getVert i.val
  have hsupp_eq : List.ofFn f = p.support.dropLast := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_ofFn, List.length_dropLast, p.length_support]; omega
    · intro i h1 h2
      rw [List.getElem_ofFn, List.getElem_dropLast]
      have hilt : i ≤ p.length := by rw [List.length_ofFn] at h1; omega
      exact p.getVert_eq_support_getElem hilt
  have hnodup_dl : p.support.dropLast.Nodup := by
    have htail : p.support.tail.Nodup := hp.support_nodup
    have hhead : p.support.head (p.support_ne_nil) = v := p.head_support
    have hlast : p.support.getLast (p.support_ne_nil) = v := p.getLast_support
    have hcons : p.support = v :: p.support.tail :=
      calc p.support = p.support.head p.support_ne_nil :: p.support.tail := (List.cons_head_tail _).symm
        _ = v :: p.support.tail := by rw [hhead]
    have hsnoc : p.support = p.support.dropLast ++ [v] :=
      calc p.support = p.support.dropLast ++ [p.support.getLast p.support_ne_nil] :=
            (List.dropLast_append_getLast p.support_ne_nil).symm
        _ = p.support.dropLast ++ [v] := by rw [hlast]
    have hperm : p.support.dropLast.Perm p.support.tail := by
      have : (v :: p.support.tail).Perm (p.support.dropLast ++ [v]) := by rw [← hcons, ← hsnoc]
      have h2 : (p.support.dropLast ++ [v]).Perm (v :: p.support.dropLast) := List.perm_append_singleton v _
      exact (this.trans h2).cons_inv.symm
    exact hperm.nodup_iff.mpr htail
  have hinj : Function.Injective f := by
    intro a b hab
    have hnd : (List.ofFn f).Nodup := hsupp_eq ▸ hnodup_dl
    have h1 : (List.ofFn f)[a.val]'(by simp) = (List.ofFn f)[b.val]'(by simp) := by
      simpa [List.getElem_ofFn] using hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  refine ⟨f, hk3, hinj, fun i => ?_⟩
  by_cases hi : i.val + 1 < p.length
  · have hmod : (i.val + 1) % p.length = i.val + 1 := Nat.mod_eq_of_lt hi
    have hadj := p.adj_getVert_succ (i := i.val) (by omega)
    simpa [f, hmod] using hadj
  · have hieq : i.val = p.length - 1 := by omega
    have hmod : (i.val + 1) % p.length = 0 := by
      have : i.val + 1 = p.length := by omega
      rw [this, Nat.mod_self]
    have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
    have hlast_eq : p.getVert (p.length - 1 + 1) = p.getVert 0 := by
      have h1 : p.length - 1 + 1 = p.length := by omega
      rw [h1, p.getVert_length, p.getVert_zero]
    rw [hlast_eq] at hadj
    change G.Adj (p.getVert i.val) (p.getVert ((i.val + 1) % p.length))
    rw [hmod, hieq]
    exact hadj

lemma cycleVec_rotate {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : IsCycleVec G f) (r : Fin k) :
    IsCycleVec G (fun i : Fin k => f ⟨(r.val + i.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) := by
  rcases hf with ⟨hk3, hinj, hadj⟩
  refine ⟨hk3, ?_, ?_⟩
  · intro a b hab
    have hval := congrArg Fin.val (hinj hab)
    dsimp at hval
    have : (r.val + a.val) % k = (r.val + b.val) % k := hval
    have ha := a.isLt; have hb := b.isLt; have hr := r.isLt
    ext
    by_cases h1 : r.val + a.val < k <;> by_cases h2 : r.val + b.val < k
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  · intro i
    have h := hadj ⟨(r.val + i.val) % k, Nat.mod_lt _ (by omega)⟩
    convert h using 2
    ext
    dsimp
    rw [Nat.add_mod r.val, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod ((r.val + i.val) % k), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc]

lemma posa_crossover {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {f : Fin k → V} (hf : IsPathVec G f) (hk3 : 3 ≤ k)
    (hdeg : k ≤ (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, by omega⟩) (f i))).card +
                (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨k - 1, by omega⟩) (f i))).card) :
    ∃ g : Fin k → V, IsCycleVec G g ∧ Set.range g = Set.range f := by
  rcases hf with ⟨hinj, hadj⟩
  -- Check if ends are adjacent
  by_cases hend : G.Adj (f ⟨k - 1, by omega⟩) (f ⟨0, by omega⟩)
  · refine ⟨f, ⟨hk3, hinj, fun i => ?_⟩, rfl⟩
    by_cases hi : i.val + 1 < k
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi
      convert hadj i.val hi using 2; ext; dsimp; exact hmod
    · have hieq : i = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
      rw [hieq]
      convert hend using 2; ext; dsimp
      rw [show k - 1 + 1 = k by omega, Nat.mod_self]
  -- Otherwise pigeonhole on Fin (k - 1):
  -- A = {i : Fin (k-1) | G.Adj (f 0) (f (i+1))}, B = {i : Fin (k-1) | G.Adj (f (k-1)) (f i)}
  let A : Finset (Fin (k - 1)) :=
    Finset.univ.filter fun i => G.Adj (f ⟨0, by omega⟩) (f ⟨i.val + 1, by omega⟩)
  let B : Finset (Fin (k - 1)) :=
    Finset.univ.filter fun i => G.Adj (f ⟨k - 1, by omega⟩) (f ⟨i.val, by omega⟩)
  have hA : (Finset.univ.filter (fun j : Fin k => G.Adj (f ⟨0, by omega⟩) (f j))).card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun j => ⟨j.val - 1, by omega⟩) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj0 : j.val ≠ 0 := by
        intro h0
        have heq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [heq] at hj
        exact G.loopless.irrefl _ hj
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hj using 2; ext; dsimp; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have h1 : j₁.val ≠ 0 := by
        intro h0; have : j₁ = ⟨0, by omega⟩ := Fin.ext h0; rw [this] at hj₁; exact G.loopless.irrefl _ hj₁
      have h2 : j₂.val ≠ 0 := by
        intro h0; have : j₂ = ⟨0, by omega⟩ := Fin.ext h0; rw [this] at hj₂; exact G.loopless.irrefl _ hj₂
      have hv := congrArg Fin.val heq; dsimp at hv
      exact Fin.ext (by omega)
  have hB : (Finset.univ.filter (fun j : Fin k => G.Adj (f ⟨k - 1, by omega⟩) (f j))).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun j => ⟨min j.val (k - 2), by omega⟩) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjk : j.val ≠ k - 1 := by
        intro h1
        have heq : j = ⟨k - 1, by omega⟩ := Fin.ext h1
        rw [heq] at hj
        exact G.loopless.irrefl _ hj
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hj using 2; ext; dsimp; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have h1 : j₁.val ≠ k - 1 := by
        intro h0; have : j₁ = ⟨k - 1, by omega⟩ := Fin.ext h0; rw [this] at hj₁; exact G.loopless.irrefl _ hj₁
      have h2 : j₂.val ≠ k - 1 := by
        intro h0; have : j₂ = ⟨k - 1, by omega⟩ := Fin.ext h0; rw [this] at hj₂; exact G.loopless.irrefl _ hj₂
      have hv := congrArg Fin.val heq; dsimp at hv
      exact Fin.ext (by omega)
  have hinter : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (A ∪ B).card ≤ Fintype.card (Fin (k - 1)) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
    omega
  obtain ⟨i, hiAB⟩ := hinter
  rw [Finset.mem_inter] at hiAB
  have hiA : G.Adj (f ⟨0, by omega⟩) (f ⟨i.val + 1, by omega⟩) := (Finset.mem_filter.mp hiAB.1).2
  have hiB : G.Adj (f ⟨k - 1, by omega⟩) (f ⟨i.val, by omega⟩) := (Finset.mem_filter.mp hiAB.2).2
  -- Crossover cycle: f 0, ..., f i, f (k-1), f (k-2), ..., f (i+1)
  let σ : Fin k → Fin k := fun j =>
    if hj : j.val ≤ i.val then ⟨j.val, by omega⟩ else ⟨k + i.val - j.val, by omega⟩
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp only [σ] at hv
    split_ifs at hv with ha hb hb <;> (ext; dsimp at hv; omega)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let g : Fin k → V := f ∘ σ
  refine ⟨g, ⟨hk3, hinj.comp hσ_inj, fun j => ?_⟩, ?_⟩
  · dsimp only [g, Function.comp_apply, σ]
    by_cases h1 : j.val < i.val
    · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [show j.val ≤ i.val by omega, ↓reduceDIte, hmod, show j.val + 1 ≤ i.val by omega]
      exact hadj j.val (by omega)
    · by_cases h2 : j.val = i.val
      · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [show j.val ≤ i.val by omega, ↓reduceDIte, hmod, show ¬(j.val + 1 ≤ i.val) by omega]
        convert hiB.symm using 2 <;> (ext; dsimp; omega)
      · by_cases h3 : j.val + 1 < k
        · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt h3
          simp only [show ¬(j.val ≤ i.val) by omega, ↓reduceDIte, hmod, show ¬(j.val + 1 ≤ i.val) by omega]
          have := hadj (k + i.val - (j.val + 1)) (by omega)
          convert this.symm using 2 <;> (ext; dsimp; omega)
        · have hjeq : j.val = k - 1 := by omega
          have hmod : (j.val + 1) % k = 0 := by
            have : j.val + 1 = k := by omega
            rw [this, Nat.mod_self]
          simp only [show ¬(j.val ≤ i.val) by omega, ↓reduceDIte, hmod, Nat.zero_le]
          convert hiA.symm using 2 <;> (ext; dsimp; omega)
  · ext x
    simp only [Set.mem_range, g, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨σ j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨j', rfl⟩ := hσ_surj j
      exact ⟨j', rfl⟩

lemma connected_of_minDegree_ge_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V)
    (hmin : Fintype.card V ≤ 2 * G.minDegree) : G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v => ?_⟩
  by_contra hnr
  -- Look at connected components of u and v: disjoint, each has size ≥ minDegree + 1
  let Cu : Finset V := Finset.univ.filter fun x => G.Reachable u x
  let Cv : Finset V := Finset.univ.filter fun x => G.Reachable v x
  have hdisj : Disjoint Cu Cv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact hnr ((Finset.mem_filter.mp hxu).2.trans (Finset.mem_filter.mp hxv).2.symm)
  have hCu : G.minDegree + 1 ≤ Cu.card := by
    have hsub : insert u (G.neighborFinset u) ⊆ Cu := by
      intro x hx
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | hadj
      · exact SimpleGraph.Reachable.refl x
      · exact hadj.reachable
    have hnot : u ∉ G.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset]; exact G.loopless.irrefl u
    have hdu := G.minDegree_le_degree u
    rw [SimpleGraph.degree] at hdu
    calc G.minDegree + 1 ≤ (G.neighborFinset u).card + 1 := by omega
      _ = (insert u (G.neighborFinset u)).card := (Finset.card_insert_of_notMem hnot).symm
      _ ≤ Cu.card := Finset.card_le_card hsub
  have hCv : G.minDegree + 1 ≤ Cv.card := by
    have hsub : insert v (G.neighborFinset v) ⊆ Cv := by
      intro x hx
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | hadj
      · exact SimpleGraph.Reachable.refl x
      · exact hadj.reachable
    have hnot : v ∉ G.neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]; exact G.loopless.irrefl v
    have hdv := G.minDegree_le_degree v
    rw [SimpleGraph.degree] at hdv
    calc G.minDegree + 1 ≤ (G.neighborFinset v).card + 1 := by omega
      _ = (insert v (G.neighborFinset v)).card := (Finset.card_insert_of_notMem hnot).symm
      _ ≤ Cv.card := Finset.card_le_card hsub
  have hle : (Cu ∪ Cv).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

lemma dirac_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 3 ≤ Fintype.card V) (hmin : Fintype.card V ≤ 2 * G.minDegree) :
    ∃ f : Fin (Fintype.card V) → V, IsCycleVec G f := by
  classical
  have hconn := connected_of_minDegree_ge_half G (by omega) hmin
  -- Take a maximum-length path vector
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k => ∃ f : Fin k → V, IsPathVec G f
  have hS_ne : S.Nonempty := by
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨fun _ => v, fun a b _ => Subsingleton.elim a b, fun i hi => by omega⟩⟩⟩
  let k := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hk_le : k ≤ Fintype.card V := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    omega
  obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ k' : ℕ, (∃ g : Fin k' → V, IsPathVec G g) → k' ≤ k := by
    intro k' hg
    have hk'le : k' ≤ Fintype.card V := by
      rcases hg with ⟨g, hginj, _⟩
      simpa using Fintype.card_le_of_injective g hginj
    exact Finset.le_max' S k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hg⟩)
  -- Helper: any neighbor of f 0 or f (k-1) must lie in range f (else extend to length k+1!)
  have hkpos : 0 < k := by
    have h1 : 1 ∈ S := by
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨fun _ => v, fun a b _ => Subsingleton.elim a b, fun i hi => by omega⟩⟩
    have := Finset.le_max' S 1 h1
    omega
  have hnb_start : ∀ w : V, G.Adj (f ⟨0, hkpos⟩) w → w ∈ Set.range f := by
    intro w hadj
    by_contra hnot
    let g : Fin (k + 1) → V := fun j => if hj : j.val = 0 then w else f ⟨j.val - 1, by omega⟩
    have hginj : Function.Injective g := by
      intro a b hab
      dsimp [g] at hab
      split_ifs at hab with ha hb hb
      · ext; omega
      · exact absurd ⟨⟨b.val - 1, by omega⟩, hab.symm⟩ hnot
      · exact absurd ⟨⟨a.val - 1, by omega⟩, hab⟩ hnot
      · have := congrArg Fin.val (hf.1 hab); dsimp at this; ext; omega
    have hgadj : ∀ (i : ℕ) (hi : i + 1 < k + 1), G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
      intro i hi
      dsimp only [g]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceDIte, show ¬(1 = 0) by omega]
        exact hadj.symm
      · simp only [hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
        have h := hf.2 (i - 1) (by omega)
        convert h using 2; ext; dsimp; omega
    have := hk_max (k + 1) ⟨g, hginj, hgadj⟩
    omega
  have hnb_end : ∀ w : V, G.Adj (f ⟨k - 1, by omega⟩) w → w ∈ Set.range f := by
    intro w hadj
    by_contra hnot
    let g : Fin (k + 1) → V := fun j => if hj : j.val < k then f ⟨j.val, hj⟩ else w
    have hginj : Function.Injective g := by
      intro a b hab
      dsimp [g] at hab
      split_ifs at hab with ha hb hb
      · have := congrArg Fin.val (hf.1 hab); dsimp at this; ext; omega
      · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hnot
      · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hnot
      · ext; omega
    have hgadj : ∀ (i : ℕ) (hi : i + 1 < k + 1), G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
      intro i hi
      dsimp only [g]
      by_cases hi2 : i + 1 < k
      · simp only [show i < k by omega, hi2, ↓reduceDIte]
        exact hf.2 i hi2
      · simp only [show i < k by omega, hi2, ↓reduceDIte]
        have heq : (⟨i, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
        rw [heq]; exact hadj
    have := hk_max (k + 1) ⟨g, hginj, hgadj⟩
    omega
  -- Count neighbors of f 0 and f (k-1) inside f
  have hcnt_start : G.degree (f ⟨0, hkpos⟩) ≤
      (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, hkpos⟩) (f i))).card := by
    rw [SimpleGraph.degree]
    have himg : G.neighborFinset (f ⟨0, hkpos⟩) ⊆
        (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, hkpos⟩) (f i))).image f := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨i, rfl⟩ := hnb_start w hw
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    calc (G.neighborFinset (f ⟨0, hkpos⟩)).card
        ≤ ((Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, hkpos⟩) (f i))).image f).card :=
          Finset.card_le_card himg
      _ ≤ (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, hkpos⟩) (f i))).card :=
          Finset.card_image_le
  have hcnt_end : G.degree (f ⟨k - 1, by omega⟩) ≤
      (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨k - 1, by omega⟩) (f i))).card := by
    rw [SimpleGraph.degree]
    have himg : G.neighborFinset (f ⟨k - 1, by omega⟩) ⊆
        (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨k - 1, by omega⟩) (f i))).image f := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨i, rfl⟩ := hnb_end w hw
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    calc (G.neighborFinset (f ⟨k - 1, by omega⟩)).card
        ≤ ((Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨k - 1, by omega⟩) (f i))).image f).card :=
          Finset.card_le_card himg
      _ ≤ (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨k - 1, by omega⟩) (f i))).card :=
          Finset.card_image_le
  have hk3 : 3 ≤ k := by
    have h0 := G.minDegree_le_degree (f ⟨0, hkpos⟩)
    have hle_k : (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, hkpos⟩) (f i))).card < k := by
      calc (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, hkpos⟩) (f i))).card
          < (Finset.univ : Finset (Fin k)).card := by
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨⟨0, hkpos⟩, Finset.mem_univ _, by simp [G.loopless.irrefl]⟩
        _ = k := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hdeg_sum : k ≤
      (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨0, by omega⟩) (f i))).card +
      (Finset.univ.filter (fun i : Fin k => G.Adj (f ⟨k - 1, by omega⟩) (f i))).card := by
    have h0 := G.minDegree_le_degree (f ⟨0, hkpos⟩)
    have h1 := G.minDegree_le_degree (f ⟨k - 1, by omega⟩)
    omega
  obtain ⟨g, hg_cyc, hgrange⟩ := posa_crossover hf hk3 hdeg_sum
  -- If k < card V, connectivity gives a vertex outside range g adjacent to some g r -> path of length k+1!
  have hkeq : k = Fintype.card V := by
    by_contra hne
    have hklt : k < Fintype.card V := by omega
    have hex_out : ∃ w : V, w ∉ Set.range g := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective g := hall
      have := Fintype.card_le_of_surjective g hsurj
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨w₀, hw₀⟩ := hex_out
    -- Walk from g 0 to w₀ crosses out of Set.range g at some edge (g r, w)
    obtain ⟨p⟩ := hconn (g ⟨0, by omega⟩) w₀
    have hcross : ∃ (r : Fin k) (w : V), w ∉ Set.range g ∧ G.Adj (g r) w := by
      suffices ∀ (a b : V) (q : G.Walk a b), a ∈ Set.range g → b ∉ Set.range g →
          ∃ (r : Fin k) (w : V), w ∉ Set.range g ∧ G.Adj (g r) w from
        this _ _ p ⟨⟨0, by omega⟩, rfl⟩ hw₀
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha hb
      | @cons x y z hxy q' ih =>
        intro hx hz
        by_cases hy : y ∈ Set.range g
        · exact ih hy hz
        · obtain ⟨r, rfl⟩ := hx
          exact ⟨r, y, hy, hxy⟩
    obtain ⟨r, w, hw_out, hadj_rw⟩ := hcross
    -- Rotate g so g' 0 = g r, then prepend w!
    let g' : Fin k → V := fun i => g ⟨(r.val + i.val) % k, Nat.mod_lt _ (by omega)⟩
    have hg'_cyc : IsCycleVec G g' := cycleVec_rotate hg_cyc r
    have hgrange' : Set.range g' = Set.range g := by
      ext x; simp only [Set.mem_range, g']
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨⟨(k + i.val - r.val) % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
        congr 1; ext; dsimp
        have hi := i.isLt; have hr := r.isLt
        by_cases hle : r.val ≤ i.val
        · have : (k + i.val - r.val) % k = i.val - r.val := by
            have : k + i.val - r.val = (i.val - r.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this, show r.val + (i.val - r.val) = i.val by omega, Nat.mod_eq_of_lt hi]
        · have : (k + i.val - r.val) % k = k + i.val - r.val := Nat.mod_eq_of_lt (by omega)
          rw [this, show r.val + (k + i.val - r.val) = i.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hw_out' : w ∉ Set.range g' := by rwa [hgrange']
    have hadj0 : G.Adj w (g' ⟨0, by omega⟩) := by
      have : g' ⟨0, by omega⟩ = g r := by
        dsimp [g']; congr 1; ext; simp [Nat.mod_eq_of_lt r.isLt]
      rw [this]; exact hadj_rw.symm
    let hvec : Fin (k + 1) → V := fun j => if hj : j.val = 0 then w else g' ⟨j.val - 1, by omega⟩
    have hhinj : Function.Injective hvec := by
      intro a b hab
      dsimp [hvec] at hab
      split_ifs at hab with ha hb hb
      · ext; omega
      · exact absurd ⟨⟨b.val - 1, by omega⟩, hab.symm⟩ hw_out'
      · exact absurd ⟨⟨a.val - 1, by omega⟩, hab⟩ hw_out'
      · have := congrArg Fin.val (hg'_cyc.2.1 hab); dsimp at this; ext; omega
    have hhadj : ∀ (i : ℕ) (hi : i + 1 < k + 1), G.Adj (hvec ⟨i, by omega⟩) (hvec ⟨i + 1, hi⟩) := by
      intro i hi
      dsimp only [hvec]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceDIte, show ¬(1 = 0) by omega]
        exact hadj0
      · simp only [hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
        have h := hg'_cyc.2.2 ⟨i - 1, by omega⟩
        have hmod : (i - 1 + 1) % k = i := by
          have : i - 1 + 1 = i := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        convert h using 2
        ext; dsimp; exact hmod.symm
    have := hk_max (k + 1) ⟨hvec, hhinj, hhadj⟩
    omega
  refine ⟨fun i => g (Fin.cast hkeq.symm i), ?_⟩
  refine ⟨by omega, fun a b hab => Fin.ext (by have hv := congrArg Fin.val (hg_cyc.2.1 hab); simpa using hv), fun i => ?_⟩
  have h := hg_cyc.2.2 (Fin.cast hkeq.symm i)
  have heq : Fin.cast hkeq.symm ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ =
      ⟨((Fin.cast hkeq.symm i).val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    ext; simp [hkeq]
  change G.Adj (g (Fin.cast hkeq.symm i)) (g (Fin.cast hkeq.symm ⟨(i.val + 1) % Fintype.card V, _⟩))
  rw [heq]
  exact h

-- Bondy Case 1: if G has a C_{n-1} and δ(G) ≥ n/2 (n ≥ 4), then G has C_l for all 3 ≤ l ≤ n - 2
lemma bondy_all_shorter_of_pred_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) (hmin : Fintype.card V ≤ 2 * G.minDegree)
    (hpred : ∃ g : Fin (Fintype.card V - 1) → V, IsCycleVec G g) :
    ∀ l : ℕ, 3 ≤ l → l ≤ Fintype.card V - 2 → containsCycle G l := by
  set n := Fintype.card V
  obtain ⟨g, hg3, hginj, hgadj⟩ := hpred
  have hex : ∃ x : V, x ∉ Set.range g := by
    by_contra hall
    push Not at hall
    have := Fintype.card_le_of_surjective g hall
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨x, hxout⟩ := hex
  -- Every neighbor of x must lie in Set.range g (since |range g| = n - 1 and x ∉ range g)
  have hnb_in : ∀ y : V, G.Adj x y → y ∈ Set.range g := by
    intro y hxy
    have hxyne : y ≠ x := (G.ne_of_adj hxy).symm
    by_contra hyout
    have hsub : insert x (insert y (Finset.univ.image g)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    have hyimg : y ∉ Finset.univ.image g := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact hyout
    have hximg : x ∉ insert y (Finset.univ.image g) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      rintro (rfl | ⟨a, ha⟩)
      · exact hxyne rfl
      · exact hxout ⟨a, ha⟩
    rw [Finset.card_insert_of_notMem hximg, Finset.card_insert_of_notMem hyimg,
        Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hle
    have hcard_u : (Finset.univ : Finset V).card = n := Finset.card_univ
    omega
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i => G.Adj x (g i)
  have hScard : G.minDegree ≤ S.card := by
    have hdx := G.minDegree_le_degree x
    rw [SimpleGraph.degree] at hdx
    have himg : G.neighborFinset x ⊆ S.image g := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      obtain ⟨i, rfl⟩ := hnb_in y hy
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    calc G.minDegree ≤ (G.neighborFinset x).card := hdx
      _ ≤ (S.image g).card := Finset.card_le_card himg
      _ ≤ S.card := Finset.card_image_le
  intro l hl3 hlub
  let d := l - 2
  let shift : Fin (n - 1) → Fin (n - 1) := fun i => ⟨(i.val + d) % (n - 1), Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro a b hab
    have hv := congrArg Fin.val hab; dsimp [shift] at hv
    have ha := a.isLt; have hb := b.isLt; have hd : d < n - 1 := by omega
    ext
    by_cases h1 : a.val + d < n - 1 <;> by_cases h2 : b.val + d < n - 1
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  let T : Finset (Fin (n - 1)) := S.image shift
  have hTcard : T.card = S.card := Finset.card_image_of_injective S hshift_inj
  have hinter : (S ∩ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (S ∪ T).card ≤ Fintype.card (Fin (n - 1)) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hTcard, Fintype.card_fin] at hle
    omega
  obtain ⟨j, hj⟩ := hinter
  rw [Finset.mem_inter] at hj
  obtain ⟨i, hiS, hij⟩ := Finset.mem_image.mp hj.2
  have hxi : G.Adj x (g i) := (Finset.mem_filter.mp hiS).2
  have hxj : G.Adj x (g j) := (Finset.mem_filter.mp hj.1).2
  -- Cycle of length l: x, g i, g (i+1), ..., g (i + l - 2) = g j
  let h : Fin l → V := fun r =>
    if r.val = 0 then x else g ⟨(i.val + r.val - 1) % (n - 1), Nat.mod_lt _ (by omega)⟩
  refine containsCycle_of_cycleVec (f := h) ⟨hl3, ?_, ?_⟩
  · intro a b hab
    dsimp [h] at hab
    split_ifs at hab with ha hb hb
    · ext; omega
    · exact absurd ⟨_, hab.symm⟩ hxout
    · exact absurd ⟨_, hab⟩ hxout
    · have hv := congrArg Fin.val (hginj hab); dsimp at hv
      have hlt_a : a.val - 1 < n - 1 := by omega
      have hlt_b : b.val - 1 < n - 1 := by omega
      have hi_lt := i.isLt
      have ha_eq : i.val + a.val - 1 = i.val + (a.val - 1) := by omega
      have hb_eq : i.val + b.val - 1 = i.val + (b.val - 1) := by omega
      rw [ha_eq, hb_eq] at hv
      ext
      by_cases h1 : i.val + (a.val - 1) < n - 1 <;> by_cases h2 : i.val + (b.val - 1) < n - 1
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · intro r
    by_cases hr0 : r.val = 0
    · have hmod : (r.val + 1) % l = 1 := by rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
      have hnext : (⟨(r.val + 1) % l, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩ : Fin l) = ⟨1, by omega⟩ := Fin.ext hmod
      rw [hnext]; dsimp only [h]
      simp only [hr0, ↓reduceIte, show ¬(1 = 0) by omega]
      have heq : (⟨(i.val + 1 - 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = i := by
        ext; dsimp; exact Nat.mod_eq_of_lt i.isLt
      rw [heq]; exact hxi
    · by_cases hrl : r.val + 1 < l
      · have hmod : (r.val + 1) % l = r.val + 1 := Nat.mod_eq_of_lt hrl
        have hnext : (⟨(r.val + 1) % l, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩ : Fin l) = ⟨r.val + 1, hrl⟩ := Fin.ext hmod
        rw [hnext]; dsimp only [h]
        simp only [hr0, ↓reduceIte, show ¬(r.val + 1 = 0) by omega]
        have hstep := hgadj ⟨(i.val + r.val - 1) % (n - 1), Nat.mod_lt _ (by omega)⟩
        have heq : (⟨(i.val + (r.val + 1) - 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) =
            ⟨((i.val + r.val - 1) % (n - 1) + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp; rw [Nat.mod_add_mod]; congr 1; omega
        rw [heq]; exact hstep
      · have hreq : r.val = l - 1 := by omega
        have hmod : (r.val + 1) % l = 0 := by
          have : r.val + 1 = l := by omega
          rw [this, Nat.mod_self]
        have hnext : (⟨(r.val + 1) % l, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [hnext]; dsimp only [h]
        simp only [hr0, ↓reduceIte]
        have heq : (⟨(i.val + r.val - 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = j := by
          rw [← hij]; ext; dsimp [shift, d]; congr 1; omega
        rw [heq]
        exact hxj.symm

-- Bondy Case 2: Hamiltonian cycle f : Fin n → V (n ≥ 4), δ ≥ n/2, NO C_{n-1} ⟹ G ≅ K_{r, r}
lemma bondy_no_pred_cycle_imp_Krr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) (hmin : Fintype.card V ≤ 2 * G.minDegree)
    (f : Fin (Fintype.card V) → V) (hf : IsCycleVec G f)
    (hnopred : ¬containsCycle G (Fintype.card V - 1)) :
    isCompleteBalancedBipartite G := by
  let n := Fintype.card V
  rcases hf with ⟨_, hfinj, hfadj⟩
  have hfsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, Fintype.card_fin n⟩).2
  -- Helper: cycle skipping a single vertex f m when f (m-1) ~ f (m+1)
  have hno_skip : ∀ m : Fin n, ¬G.Adj (f m) (f ⟨(m.val + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro m hadj
    -- Rotate f to start at m, then skip index 1!
    let f' : Fin n → V := fun i => f ⟨(m.val + i.val) % n, Nat.mod_lt _ (by omega)⟩
    have hf' := cycleVec_rotate ⟨by omega, hfinj, hfadj⟩ m
    have h02 : G.Adj (f' ⟨0, by omega⟩) (f' ⟨2, by omega⟩) := by
      dsimp [f']
      convert hadj using 2 <;> (ext; dsimp; simp [Nat.mod_eq_of_lt m.isLt])
    let g : Fin (n - 1) → V := fun j =>
      if j.val = 0 then f' ⟨0, by omega⟩ else f' ⟨j.val + 1, by omega⟩
    refine hnopred (containsCycle_of_cycleVec (f := g) ⟨by omega, ?_, ?_⟩)
    · intro a b hab
      dsimp [g] at hab
      split_ifs at hab with ha hb hb
      · ext; omega
      · have := congrArg Fin.val (hf'.2.1 hab); dsimp at this; omega
      · have := congrArg Fin.val (hf'.2.1 hab); dsimp at this; omega
      · have := congrArg Fin.val (hf'.2.1 hab); dsimp at this; ext; omega
    · intro j
      change G.Adj (g j) (g ⟨(j.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩)
      by_cases hj0 : j.val = 0
      · have hmod : (j.val + 1) % (n - 1) = 1 := by rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
        have hnext : (⟨(j.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := Fin.ext hmod
        rw [hnext]; dsimp only [g]
        simp only [hj0, ↓reduceIte, show ¬(1 = 0) by omega]
        exact h02
      · by_cases hjl : j.val + 1 < n - 1
        · have hmod : (j.val + 1) % (n - 1) = j.val + 1 := Nat.mod_eq_of_lt hjl
          have hnext : (⟨(j.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨j.val + 1, hjl⟩ := Fin.ext hmod
          rw [hnext]; dsimp only [g]
          simp only [hj0, ↓reduceIte, show ¬(j.val + 1 = 0) by omega]
          have h := hf'.2.2 ⟨j.val + 1, by omega⟩
          have heq : (⟨j.val + 1 + 1, by omega⟩ : Fin n) =
              ⟨(j.val + 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
          rw [heq]; exact h
        · have hjeq : j.val = n - 2 := by omega
          have hmod : (j.val + 1) % (n - 1) = 0 := by
            have : j.val + 1 = n - 1 := by omega
            rw [this, Nat.mod_self]
          have hnext : (⟨(j.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [hnext]; dsimp only [g]
          simp only [hj0, ↓reduceIte]
          have h := hf'.2.2 ⟨n - 1, by omega⟩
          have heq1 : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
          have heq2 : (⟨0, by omega⟩ : Fin n) = ⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          rw [heq1, heq2]; exact h
  -- Key crossover obstruction: for all j, t : Fin n, ¬(f j ~ f t ∧ f (j+1) ~ f (t+2))
  have hno_cross : ∀ j t : Fin n,
      ¬(G.Adj (f j) (f t) ∧
        G.Adj (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
              (f ⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩)) := by
    intro j t ⟨h1, h2⟩
    -- Rotate f to start at j!
    let f' : Fin n → V := fun i => f ⟨(j.val + i.val) % n, Nat.mod_lt _ (by omega)⟩
    have hf' := cycleVec_rotate ⟨by omega, hfinj, hfadj⟩ j
    let d := (n + t.val - j.val) % n
    have hd_lt : d < n := Nat.mod_lt _ (by omega)
    have hft : f' ⟨d, hd_lt⟩ = f t := by
      dsimp only [f']; congr 1; ext; dsimp only
      have ht := t.isLt; have hj := j.isLt
      by_cases hle : j.val ≤ t.val
      · have hd_eq : d = t.val - j.val := by
          dsimp only [d]
          rw [show n + t.val - j.val = (t.val - j.val) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hd_eq, show j.val + (t.val - j.val) = t.val by omega, Nat.mod_eq_of_lt ht]
      · have hd_eq : d = n + t.val - j.val := by
          dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
        rw [hd_eq, show j.val + (n + t.val - j.val) = t.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    have hf0 : f' ⟨0, by omega⟩ = f j := by
      dsimp [f']; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
    have hf1 : f' ⟨1, by omega⟩ = f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      dsimp [f']
    have hfd2 : f' ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ =
        f ⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
      have hdt : (j.val + d) % n = t.val := by
        have := congrArg Fin.val (hfinj hft); simpa [f'] using this
      dsimp [f']; congr 1; ext; dsimp
      rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod, hdt]
    have h1' : G.Adj (f' ⟨0, by omega⟩) (f' ⟨d, hd_lt⟩) := by rw [hf0, hft]; exact h1
    have h2' : G.Adj (f' ⟨1, by omega⟩) (f' ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [hf1, hfd2]; exact h2
    -- Eliminate degenerate d ∈ {0, 1, n - 2, n - 1}
    have hd0 : d ≠ 0 := fun h0 => G.loopless.irrefl _ (by
      have : (⟨d, hd_lt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext h0
      rw [this] at h1'; exact h1')
    have hd1 : d ≠ 1 := by
      intro h1e
      have h13 : G.Adj (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
                       (f ⟨(((j.val + 1) % n) + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
        have h3eq : f' ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ =
            f ⟨(((j.val + 1) % n) + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f']; congr 1; ext; dsimp
          rw [h1e, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        rw [← hf1, ← h3eq]; exact h2'
      exact hno_skip ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ h13
    have hdn1 : d ≠ n - 1 := by
      intro h1e
      have : (d + 2) % n = 1 := by
        rw [h1e, show n - 1 + 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have heq : (⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext this
      rw [heq] at h2'
      exact G.loopless.irrefl _ h2'
    have hdn2 : d ≠ n - 2 := by
      intro h1e
      have h_skip : G.Adj (f ⟨(j.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩)
                          (f ⟨(((j.val + (n - 2)) % n) + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
        have hlhs : f' ⟨d, hd_lt⟩ = f ⟨(j.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f']; congr 1; ext; simp [h1e]
        have hrhs : f' ⟨0, by omega⟩ = f ⟨(((j.val + (n - 2)) % n) + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [f']; congr 1; ext; dsimp
          rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show j.val + (n - 2) + 2 = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        rw [← hlhs, ← hrhs]; exact h1'.symm
      exact hno_skip ⟨(j.val + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ h_skip
    -- Now 2 ≤ d ≤ n - 3 (so n ≥ 5). Build C_{n-1} skipping ONLY f' (d + 1):
    -- 0 -> d, d-1, ..., 1 -> d+2, d+3, ..., n-1 -> 0!
    -- Parametrize g : Fin (n - 1) → V:
    --   r = 0             -> 0
    --   1 ≤ r ≤ d         -> d + 1 - r   (goes d, d-1, ..., 1)
    --   d + 1 ≤ r ≤ n - 2 -> r + 1       (goes d+2, d+3, ..., n-1)
    have hd_range : 2 ≤ d ∧ d ≤ n - 3 := by omega
    let g : Fin (n - 1) → V := fun r =>
      if r.val = 0 then f' ⟨0, by omega⟩
      else if r.val ≤ d then f' ⟨d + 1 - r.val, by omega⟩
      else f' ⟨r.val + 1, by omega⟩
    refine hnopred (containsCycle_of_cycleVec (f := g) ⟨by omega, ?_, ?_⟩)
    · intro a b hab
      dsimp [g] at hab
      split_ifs at hab with ha1 ha2 hb1 hb2 hb1 hb2 <;>
        (have := congrArg Fin.val (hf'.2.1 hab); dsimp at this; ext; omega)
    · intro r
      change G.Adj (g r) (g ⟨(r.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩)
      by_cases hr0 : r.val = 0
      · have hmod : (r.val + 1) % (n - 1) = 1 := by rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
        have hnext : (⟨(r.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := Fin.ext hmod
        rw [hnext]; dsimp only [g]
        simp only [hr0, ↓reduceIte, show ¬(1 = 0) by omega, show 1 ≤ d by omega]
        exact h1'
      · by_cases hrd : r.val < d
        · have hmod : (r.val + 1) % (n - 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hnext : (⟨(r.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨r.val + 1, by omega⟩ := Fin.ext hmod
          rw [hnext]; dsimp only [g]
          simp only [hr0, ↓reduceIte, show r.val ≤ d by omega,
            show ¬(r.val + 1 = 0) by omega, show r.val + 1 ≤ d by omega]
          have h := hf'.2.2 ⟨d - r.val, by omega⟩
          have heq1 : (⟨d + 1 - r.val, by omega⟩ : Fin n) =
              ⟨((d - r.val) + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have heq2 : (⟨d + 1 - (r.val + 1), by omega⟩ : Fin n) = ⟨d - r.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1, heq2]; exact h.symm
        · by_cases hreq : r.val = d
          · have hmod : (r.val + 1) % (n - 1) = d + 1 := by rw [hreq]; exact Nat.mod_eq_of_lt (by omega)
            have hnext : (⟨(r.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨d + 1, by omega⟩ := Fin.ext hmod
            rw [hnext]; dsimp only [g]
            simp only [hr0, ↓reduceIte, show r.val ≤ d by omega,
              show ¬(d + 1 = 0) by omega, show ¬(d + 1 ≤ d) by omega]
            have heq1 : (⟨d + 1 - r.val, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            have heq2 : (⟨d + 1 + 1, by omega⟩ : Fin n) =
                ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
            rw [heq1, heq2]; exact h2'
          · by_cases hrl : r.val + 1 < n - 1
            · have hmod : (r.val + 1) % (n - 1) = r.val + 1 := Nat.mod_eq_of_lt hrl
              have hnext : (⟨(r.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨r.val + 1, hrl⟩ := Fin.ext hmod
              rw [hnext]; dsimp only [g]
              simp only [hr0, ↓reduceIte, show ¬(r.val ≤ d) by omega,
                show ¬(r.val + 1 = 0) by omega, show ¬(r.val + 1 ≤ d) by omega]
              have h := hf'.2.2 ⟨r.val + 1, by omega⟩
              have heq : (⟨r.val + 1 + 1, by omega⟩ : Fin n) =
                  ⟨(r.val + 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
                ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
              rw [heq]; exact h
            · have hrn : r.val = n - 2 := by omega
              have hmod : (r.val + 1) % (n - 1) = 0 := by
                have : r.val + 1 = n - 1 := by omega
                rw [this, Nat.mod_self]
              have hnext : (⟨(r.val + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := Fin.ext hmod
              rw [hnext]; dsimp only [g]
              simp only [hr0, ↓reduceIte, show ¬(r.val ≤ d) by omega]
              have h := hf'.2.2 ⟨n - 1, by omega⟩
              have heq1 : (⟨r.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have heq2 : (⟨0, by omega⟩ : Fin n) =
                  ⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
                ext; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
              rw [heq1, heq2]; exact h
  -- Now for each j : Fin n, A_j and B_j are disjoint in Fin n with |A_j| ≥ minDegree and |B_j| ≥ minDegree!
  have hcard_nb : ∀ j : Fin n,
      (Finset.univ.filter fun t : Fin n => G.Adj (f j) (f t)).card = G.degree (f j) := by
    intro j
    rw [SimpleGraph.degree]
    have himg : (Finset.univ.filter fun t : Fin n => G.Adj (f j) (f t)).image f = G.neighborFinset (f j) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hy; obtain ⟨t, rfl⟩ := hfsurj y; exact ⟨t, hy, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hfinj]
  have hshift2_inj : Function.Injective (fun t : Fin n => (⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
    intro a b hab
    have hv := congrArg Fin.val hab; dsimp at hv
    have ha := a.isLt; have hb := b.isLt
    ext
    by_cases h1 : a.val + 2 < n <;> by_cases h2 : b.val + 2 < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hshift2_surj : Function.Surjective (fun t : Fin n => (⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) :=
    Finite.injective_iff_surjective.mp hshift2_inj
  have hAB : ∀ j : Fin n,
      2 * G.minDegree = n ∧ G.degree (f j) = G.minDegree ∧
      ∀ t : Fin n, G.Adj (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
                         (f ⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩) ↔ ¬G.Adj (f j) (f t) := by
    intro j
    let A : Finset (Fin n) := Finset.univ.filter fun t => G.Adj (f j) (f t)
    let B : Finset (Fin n) := Finset.univ.filter fun t =>
      G.Adj (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
            (f ⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro t htA htB
      exact hno_cross j t ⟨(Finset.mem_filter.mp htA).2, (Finset.mem_filter.mp htB).2⟩
    have hAc : A.card = G.degree (f j) := hcard_nb j
    have hBc : B.card = G.degree (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      let sh : Fin n → Fin n := fun t => ⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      have himg : B.image sh = Finset.univ.filter fun s : Fin n =>
          G.Adj (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (f s) := by
        ext s
        simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hs; obtain ⟨t, rfl⟩ := hshift2_surj s; exact ⟨t, hs, rfl⟩
      rw [← hcard_nb, ← himg, Finset.card_image_of_injective B hshift2_inj]
    have hd1 := G.minDegree_le_degree (f j)
    have hd2 := G.minDegree_le_degree (f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
    have hle : (A ∪ B).card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have heq_univ : A ∪ B = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]
      omega
    refine ⟨by omega, by omega, fun t => ?_⟩
    constructor
    · intro htB htA; exact hno_cross j t ⟨htA, htB⟩
    · intro hnotA
      have hmem : t ∈ A ∪ B := heq_univ ▸ Finset.mem_univ t
      rw [Finset.mem_union] at hmem
      rcases hmem with htA | htB
      · exact absurd (Finset.mem_filter.mp htA).2 hnotA
      · exact (Finset.mem_filter.mp htB).2
  set r := G.minDegree
  have hn2r : n = 2 * r := (hAB ⟨0, by omega⟩).1.symm
  -- Symmetry trick: Adj (f (a+1)) (f b) ↔ Adj (f a) (f (b+1))!
  have hshift_symm : ∀ a b : Fin n,
      G.Adj (f ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (f b) ↔
      G.Adj (f a) (f ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro a b
    -- Write a = (j+1)%n and b = (t+1)%n using surjectivity of +1
    let j : Fin n := ⟨(a.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    let t : Fin n := ⟨(b.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hj1 : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a := by
      ext; dsimp [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.val + n - 1 + 1 = a.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    have ht1 : (⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b := by
      ext; dsimp [t]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show b.val + n - 1 + 1 = b.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hj2 : (⟨(j.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.val + n - 1 + 2 = (a.val + 1) + n by omega, Nat.add_mod_right]
    have ht2 : (⟨(t.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp [t]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show b.val + n - 1 + 2 = (b.val + 1) + n by omega, Nat.add_mod_right]
    have h1 := (hAB j).2.2 t
    have h2 := (hAB t).2.2 j
    rw [hj1, ht2] at h1
    rw [ht1, hj2] at h2
    have hsym1 : G.Adj (f j) (f t) ↔ G.Adj (f t) (f j) := ⟨fun h => h.symm, fun h => h.symm⟩
    have hsym2 : G.Adj (f ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (f b) ↔
        G.Adj (f b) (f ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := ⟨fun h => h.symm, fun h => h.symm⟩
    tauto
  -- By induction on step count s, G.Adj (f a) (f b) ↔ G.Adj (f ((a+s)%n)) (f ((b + s*(n-1))%n))
  have hstep_ind : ∀ (s : ℕ) (a b : Fin n),
      G.Adj (f a) (f ⟨(b.val + s) % n, Nat.mod_lt _ (by omega)⟩) ↔
      G.Adj (f ⟨(a.val + s) % n, Nat.mod_lt _ (by omega)⟩) (f b) := by
    intro s
    induction s with
    | zero =>
      intro a b
      simp [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
    | succ s ih =>
      intro a b
      have h1 := hshift_symm a ⟨(b.val + s) % n, Nat.mod_lt _ (by omega)⟩
      have h2 := ih ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ b
      have heq1 : (⟨((b.val + s) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(b.val + (s + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have heq2 : (⟨((a.val + 1) % n + s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(a.val + (s + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [heq1] at h1
      rw [heq2] at h2
      exact h1.symm.trans h2
  -- Therefore whenever a.val % 2 ≠ b.val % 2, G.Adj (f a) (f b)!
  have hodd_adj : ∀ a b : Fin n, a.val % 2 ≠ b.val % 2 → G.Adj (f a) (f b) := by
    intro a b hpar
    -- Since (a + b) is odd, write a + b = 2 * m + 1. Let m' = m % n; then a + b ≡ 2m' + 1 (mod n) since n = 2r is even!
    -- Even simpler: pick c = ((a + b - 1) / 2) % n, s = (n + a - c) % n; then c + s ≡ a and (c+1) - s ≡ b (mod n)!
    -- Actually using hstep_ind: G.Adj (f c) (f (c+1+s)) ↔ G.Adj (f (c+s)) (f (c+1)), wait!
    -- Wait: hstep_ind says Adj (f x) (f (y + s)) ↔ Adj (f (x + s)) (f y) — that shifts x + y by 2s, preserving x - y?
    -- CHECK! (x) + (y + s) = x + y + s, (x + s) + y = x + y + s! YES, SUM IS PRESERVED, DIFFERENCE CHANGES BY 2s!
    -- Starting from x = c, y = (c + 1) % n (sum = 2c + 1, ALWAYS ADJACENT by hfadj c!),
    -- apply hstep_ind with s = (n + a - c) % n,Wait:
    -- LHS of hstep_ind(s, c, y') is Adj (f c) (f (y' + s)) and RHS is Adj (f (c + s)) (f y')!
    -- Put y' = b, and choose c, s so that (c + s) % n = a.val AND (b + s) % n = (c + 1) % n!
    -- Subtracting: (a - b) ≡ (c - (c + 1)) ? No! (c + s) - (b + s) = c - b, and we want (b + s) ≡ c + 1, so c + s ≡ a and c + 1 ≡ b + s => 2c + 1 ≡ a + b (mod n)!
    -- Since a + b is odd, a + b = 2 * q + 1 (in ℕ!), set c = ⟨q % n, _⟩ and s = (n + a.val - c.val) % n!
    have hodd : (a.val + b.val) % 2 = 1 := by omega
    let q := (a.val + b.val) / 2
    let c : Fin n := ⟨q % n, Nat.mod_lt _ (by omega)⟩
    let s := (n + a.val - c.val) % n
    have hcs : (c.val + s) % n = a.val := by
      have hc := c.isLt; have ha := a.isLt
      by_cases hle : c.val ≤ a.val
      · have hs_eq : s = a.val - c.val := by
          dsimp only [s]
          rw [show n + a.val - c.val = (a.val - c.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hs_eq, show c.val + (a.val - c.val) = a.val by omega, Nat.mod_eq_of_lt ha]
      · have hs_eq : s = n + a.val - c.val := by
          dsimp only [s]; exact Nat.mod_eq_of_lt (by omega)
        rw [hs_eq, show c.val + (n + a.val - c.val) = a.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hbs : (b.val + s) % n = (c.val + 1) % n := by
      have h2q : a.val + b.val = 2 * q + 1 := by omega
      have h1 : (c.val + s + b.val) % n = (a.val + b.val) % n := by
        rw [← Nat.mod_add_mod, hcs]
      have h2 : (c.val + (c.val + 1)) % n = (2 * q + 1) % n := by
        dsimp only [c]
        have : (q % n + (q % n + 1)) % n = (q + q + 1) % n := by
          rw [Nat.mod_add_mod, ← Nat.add_assoc, ← Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod]
        rw [this]; congr 1; omega
      have h3 : (c.val + (b.val + s)) % n = (c.val + (c.val + 1)) % n := by
        rw [show c.val + (b.val + s) = c.val + s + b.val by omega, h1, h2q, ← h2]
      set x := (b.val + s) % n
      set y := (c.val + 1) % n
      have hx : x < n := Nat.mod_lt _ (by omega)
      have hy : y < n := Nat.mod_lt _ (by omega)
      have h4 : (c.val + x) % n = (c.val + y) % n := by
        rw [Nat.add_mod_mod, h3, ← Nat.add_mod_mod]
      have hc := c.isLt
      by_cases p1 : c.val + x < n <;> by_cases p2 : c.val + y < n
      · rw [Nat.mod_eq_of_lt p1, Nat.mod_eq_of_lt p2] at h4; omega
      · rw [Nat.mod_eq_of_lt p1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h4; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt p2] at h4; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h4; omega
    have hstep := (hstep_ind s c b).mp (by
      have heq : (⟨(b.val + s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(c.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hbs
      rw [heq]; exact hfadj c)
    have heqa : (⟨(c.val + s) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a := Fin.ext hcs
    rw [heqa] at hstep
    exact hstep
  -- Define A = {f i | i even}, B = {f i | i odd}
  let Aidx : Finset (Fin n) := Finset.univ.filter fun i => i.val % 2 = 0
  let Bidx : Finset (Fin n) := Finset.univ.filter fun i => i.val % 2 = 1
  have hAidx_card : Aidx.card = r := by
    have hbij : Aidx = Finset.univ.image (fun j : Fin r => (⟨2 * j.val, by omega⟩ : Fin n)) := by
      ext i
      simp only [Aidx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro a b hab; have := congrArg Fin.val hab; dsimp at this; ext; omega
  have hBidx_card : Bidx.card = r := by
    have hbij : Bidx = Finset.univ.image (fun j : Fin r => (⟨2 * j.val + 1, by omega⟩ : Fin n)) := by
      ext i
      simp only [Bidx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro a b hab; have := congrArg Fin.val hab; dsimp at this; ext; omega
  let A : Finset V := Aidx.image f
  let B : Finset V := Bidx.image f
  have hAcard : A.card = r := by rw [Finset.card_image_of_injective _ hfinj, hAidx_card]
  have hBcard : B.card = r := by rw [Finset.card_image_of_injective _ hfinj, hBidx_card]
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hxB
    have hij := hfinj heq
    subst hij
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    omega
  have hABuniv : A ∪ B = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨i, rfl⟩ := hfsurj x
    by_cases hp : i.val % 2 = 0
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
  refine ⟨r, A, B, hn2r, hABdisj, hABuniv, hAcard, hBcard, fun u v => ?_⟩
  obtain ⟨i, rfl⟩ := hfsurj u
  obtain ⟨j, rfl⟩ := hfsurj v
  have hiA : f i ∈ A ↔ i.val % 2 = 0 := by
    simp only [A, Aidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, heq⟩; rw [← hfinj heq]; exact ha
    · intro hi; exact ⟨i, hi, rfl⟩
  have hiB : f i ∈ B ↔ i.val % 2 = 1 := by
    simp only [B, Bidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, heq⟩; rw [← hfinj heq]; exact ha
    · intro hi; exact ⟨i, hi, rfl⟩
  have hjA : f j ∈ A ↔ j.val % 2 = 0 := by
    simp only [A, Aidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, heq⟩; rw [← hfinj heq]; exact ha
    · intro hj; exact ⟨j, hj, rfl⟩
  have hjB : f j ∈ B ↔ j.val % 2 = 1 := by
    simp only [B, Bidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, heq⟩; rw [← hfinj heq]; exact ha
    · intro hj; exact ⟨j, hj, rfl⟩
  rw [hiA, hiB, hjA, hjB]
  constructor
  · intro hadj
    -- Since degree (f i) = r and f i is already adjacent to all r opposite-parity vertices, no same-parity edges!
    by_contra hsame
    have hpar : i.val % 2 = j.val % 2 := by omega
    let Opp : Finset (Fin n) := Finset.univ.filter fun t => t.val % 2 ≠ i.val % 2
    have hOpp_card : Opp.card = r := by
      by_cases hp : i.val % 2 = 0
      · have : Opp = Bidx := by ext t; simp only [Opp, Bidx, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [this, hBidx_card]
      · have : Opp = Aidx := by ext t; simp only [Opp, Aidx, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [this, hAidx_card]
    have hsub : insert j Opp ⊆ Finset.univ.filter (fun t : Fin n => G.Adj (f i) (f t)) := by
      intro t ht
      rw [Finset.mem_insert] at ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases ht with rfl | htOpp
      · exact hadj
      · exact hodd_adj i t ((Finset.mem_filter.mp htOpp).2).symm
    have hjnot : j ∉ Opp := by simp [Opp, hpar]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hjnot, hOpp_card, hcard_nb i, (hAB i).2.1] at hle
    omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hodd_adj i j (by omega)

theorem prove_claim_11 : claim_11 := by
  intro V _ _ G _ hminR
  have hmin : Fintype.card V ≤ 2 * G.minDegree := by
    have : (Fintype.card V : ℝ) ≤ 2 * (G.minDegree : ℝ) := by linarith
    exact_mod_cast this
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · right
    refine ⟨0, ∅, ∅, by omega, Finset.disjoint_empty_left _, ?_, rfl, rfl, fun u => ?_⟩
    · ext x; exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
    · exact absurd (Fintype.card_pos_iff.mpr ⟨u⟩) (by omega)
  by_cases hn1 : n = 1
  · exfalso
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hlt := G.minDegree_lt_card
    omega
  by_cases hn2 : n = 2
  · right
    have hcard : (Finset.univ : Finset V).card = 2 := by rwa [Finset.card_univ]
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp hcard
    have hadj : G.Adj a b := by
      have ha : 1 ≤ G.degree a := by have := G.minDegree_le_degree a; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp ha
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwmem : w ∈ ({a, b} : Finset V) := by rw [← huniv]; exact Finset.mem_univ w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl
      · exact absurd hw (G.loopless.irrefl w)
      · exact hw
    refine ⟨1, {a}, {b}, by omega, Finset.disjoint_singleton.mpr hab, ?_, by simp, by simp, fun u v => ?_⟩
    · rw [huniv]; ext x; simp
    · have hu : u = a ∨ u = b := by
        have : u ∈ ({a, b} : Finset V) := by rw [← huniv]; exact Finset.mem_univ u
        simpa using this
      have hv : v = a ∨ v = b := by
        have : v ∈ ({a, b} : Finset V) := by rw [← huniv]; exact Finset.mem_univ v
        simpa using this
      simp only [Finset.mem_singleton]
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simp [hab]
      · simp [hadj]
      · simp [hadj.symm]
      · simp [hab.symm]
  by_cases hn3 : n = 3
  · left
    obtain ⟨f, hf⟩ := dirac_hamiltonian G (by omega) hmin
    intro m hm3 hmn
    have hm : m = 3 := by omega
    subst hm
    have hcyc : containsCycle G n := containsCycle_of_cycleVec hf
    rwa [hn3] at hcyc
  -- Main case: n ≥ 4!
  have hn4 : 4 ≤ n := by omega
  obtain ⟨f, hf⟩ := dirac_hamiltonian G (by omega) hmin
  by_cases hpred : containsCycle G (n - 1)
  · left
    intro m hm3 hmn
    by_cases hmeq : m = n
    · subst hmeq; exact containsCycle_of_cycleVec hf
    · by_cases hmp : m = n - 1
      · subst hmp; exact hpred
      · exact bondy_all_shorter_of_pred_cycle G hn4 hmin (cycleVec_of_containsCycle hpred) m hm3 (by omega)
  · right
    exact bondy_no_pred_cycle_imp_Krr G hn4 hmin f hf hpred

-- Ore's Hamiltonian-connectedness from Dirac: for k ≥ 5 and 2 * δ(H) ≥ k + 1,
-- any distinct a, b ∈ V(H) are connected by a Hamiltonian path vector f : Fin k → V(H).
lemma ore_hamiltonian_path {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hk : 5 ≤ Fintype.card V) (hmin : Fintype.card V + 1 ≤ 2 * H.minDegree)
    (a b : V) (hab : a ≠ b) :
    ∃ f : Fin (Fintype.card V) → V, IsPathVec H f ∧
      f ⟨0, by omega⟩ = a ∧ f ⟨Fintype.card V - 1, by omega⟩ = b := by
  classical
  set k := Fintype.card V
  let S : Finset V := Finset.univ.erase a
  have hScard : S.card = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  let H' : SimpleGraph S := H.induce (S : Set V)
  have hH'card : Fintype.card S = k - 1 := by rw [Fintype.card_coe, hScard]
  have hH'min : Fintype.card S ≤ 2 * H'.minDegree := by
    have : Nonempty S := ⟨⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩⟩⟩
    have hle : H.minDegree - 1 ≤ H'.minDegree := by
      refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_
      have hdv := H.minDegree_le_degree v.1
      rw [SimpleGraph.degree] at hdv ⊢
      have hsub : (H.neighborFinset v.1).erase a ⊆ (H'.neighborFinset v).image Subtype.val := by
        intro w hw
        have hwa : w ≠ a := Finset.ne_of_mem_erase hw
        have hvw : H.Adj v.1 w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw)
        have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ w⟩
        exact Finset.mem_image.mpr ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, rfl⟩
      have h1 : (H.neighborFinset v.1).card - 1 ≤ ((H.neighborFinset v.1).erase a).card :=
        Finset.pred_card_le_card_erase
      have h2 := Finset.card_le_card hsub
      have h3 : ((H'.neighborFinset v).image Subtype.val).card ≤ (H'.neighborFinset v).card :=
        Finset.card_image_le
      omega
    omega
  obtain ⟨c0, hc0⟩ := dirac_hamiltonian H' (by omega) hH'min
  -- Reindex c0 to Fin (k - 1) and rotate so index 0 is b!
  let c1 : Fin (k - 1) → V := fun i => (c0 (Fin.cast hH'card.symm i)).1
  have hc1_cyc : IsCycleVec H c1 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i j hij
      have := hc0.2.1 (Subtype.ext hij)
      exact Fin.ext (by have hv := congrArg Fin.val this; simpa using hv)
    · intro i
      have h := hc0.2.2 (Fin.cast hH'card.symm i)
      have heq : Fin.cast hH'card.symm ⟨(i.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ =
          ⟨((Fin.cast hH'card.symm i).val + 1) % Fintype.card S, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp [hH'card]
      change H.Adj (c0 (Fin.cast hH'card.symm i)).1 (c0 (Fin.cast hH'card.symm ⟨(i.val + 1) % (k - 1), _⟩)).1
      rw [heq]
      exact h
  have hc1_mem : ∀ i : Fin (k - 1), c1 i ∈ S := fun i => (c0 (Fin.cast hH'card.symm i)).2
  have hc1_ne_a : ∀ i : Fin (k - 1), c1 i ≠ a := fun i => (Finset.mem_erase.mp (hc1_mem i)).1
  have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hb_range : b ∈ Set.range c1 := by
    have hsurj : Function.Surjective c0 :=
      ((Fintype.bijective_iff_injective_and_card c0).mpr ⟨hc0.2.1, Fintype.card_fin _⟩).2
    obtain ⟨idx, hidx⟩ := hsurj ⟨b, hbS⟩
    refine ⟨Fin.cast hH'card idx, ?_⟩
    dsimp only [c1]
    have : Fin.cast hH'card.symm (Fin.cast hH'card idx) = idx := by ext; simp
    rw [this, hidx]
  obtain ⟨rb, hrb⟩ := hb_range
  let c : Fin (k - 1) → V := fun i => c1 ⟨(rb.val + i.val) % (k - 1), Nat.mod_lt _ (by omega)⟩
  have hc_cyc : IsCycleVec H c := cycleVec_rotate hc1_cyc rb
  have hc0_eq : c ⟨0, by omega⟩ = b := by
    dsimp [c]; rw [← hrb]; congr 1; ext; simp [Nat.mod_eq_of_lt rb.isLt]
  have hc_ne_a : ∀ i : Fin (k - 1), c i ≠ a := fun i => hc1_ne_a _
  -- Every vertex ≠ a is in Set.range c
  have hc_cover : ∀ w : V, w ≠ a → w ∈ Set.range c := by
    intro w hwa
    have hcard_img : (Finset.univ.image c).card = k - 1 := by
      rw [Finset.card_image_of_injective _ hc_cyc.2.1, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image c ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨hc_ne_a i, Finset.mem_univ _⟩
    have heq : Finset.univ.image c = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hwmem : w ∈ Finset.univ.image c := heq ▸ Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ w⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwmem
    exact ⟨i, rfl⟩
  -- Case 1: a ~ c 1 -> path a, c 1, c 2, ..., c (k - 2), c 0 = b
  by_cases ha1 : H.Adj a (c ⟨1, by omega⟩)
  · let f : Fin k → V := fun j =>
      if hj : j.val = 0 then a
      else if hj2 : j.val < k - 1 then c ⟨j.val, hj2⟩
      else c ⟨0, by omega⟩
    refine ⟨f, ⟨?_, ?_⟩, by simp [f], ?_⟩
    · intro x y hxy
      dsimp [f] at hxy
      split_ifs at hxy with hx1 hx2 hy1 hy2 hy1 hy2
      · ext; omega
      · exact absurd hxy.symm (hc_ne_a _)
      · exact absurd hxy.symm (hc_ne_a _)
      · exact absurd hxy (hc_ne_a _)
      · have := congrArg Fin.val (hc_cyc.2.1 hxy); dsimp at this; ext; omega
      · have := congrArg Fin.val (hc_cyc.2.1 hxy); dsimp at this; omega
      · exact absurd hxy (hc_ne_a _)
      · have := congrArg Fin.val (hc_cyc.2.1 hxy); dsimp at this; omega
      · ext; omega
    · intro i hi
      dsimp [f]
      by_cases hi0 : i = 0
      · subst hi0; simp [show ¬(1 = 0) by omega, show 1 < k - 1 by omega]; exact ha1
      · by_cases hi2 : i + 1 < k - 1
        · simp [hi0, show i < k - 1 by omega, show ¬(i + 1 = 0) by omega, hi2]
          have h := hc_cyc.2.2 ⟨i, by omega⟩
          convert h using 2; ext; dsimp; rw [Nat.mod_eq_of_lt hi2]
        · have hieq : i = k - 2 := by omega
          simp [hi0, show i < k - 1 by omega, show ¬(i + 1 = 0) by omega, hi2]
          have h := hc_cyc.2.2 ⟨k - 2, by omega⟩
          convert h using 2
          · ext; omega
          · ext; dsimp; rw [show k - 2 + 1 = k - 1 by omega, Nat.mod_self]
    · change f ⟨k - 1, by omega⟩ = b
      simp only [f, show ¬(k - 1 = 0) by omega, ↓reduceDIte, lt_irrefl]
      exact hc0_eq
  -- Case 2: a ~ c (k - 2) -> path a, c (k-2), c (k-3), ..., c 1, c 0 = b
  by_cases ha2 : H.Adj a (c ⟨k - 2, by omega⟩)
  · let f : Fin k → V := fun j =>
      if hj : j.val = 0 then a else c ⟨k - 1 - j.val, by omega⟩
    refine ⟨f, ⟨?_, ?_⟩, by simp [f], ?_⟩
    · intro x y hxy
      dsimp [f] at hxy
      split_ifs at hxy with hx hy hy
      · ext; omega
      · exact absurd hxy.symm (hc_ne_a _)
      · exact absurd hxy (hc_ne_a _)
      · have := congrArg Fin.val (hc_cyc.2.1 hxy); dsimp at this; ext; omega
    · intro i hi
      dsimp [f]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceDIte, show ¬(1 = 0) by omega]
        have heq : (⟨k - 1 - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact ha2
      · simp only [hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
        have h := hc_cyc.2.2 ⟨k - 1 - (i + 1), by omega⟩
        have heq : (⟨k - 1 - i, by omega⟩ : Fin (k - 1)) =
            ⟨((k - 1 - (i + 1)) + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [heq]; exact h.symm
    · change f ⟨k - 1, by omega⟩ = b
      simp only [f, show ¬(k - 1 = 0) by omega, ↓reduceDIte]
      have heq : (⟨k - 1 - (k - 1), by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hc0_eq
  -- Case 3: ¬(a ~ c 1) and ¬(a ~ c (k - 2)). Pigeonhole on I = {2, ..., k - 3} (size k - 4):
  -- S1 = {i ∈ I | H.Adj a (c i)}, |S1| ≥ d(a) - 1
  -- S2 = {i ∈ I | H.Adj (c 1) (c (i + 1))}, |S2| ≥ d(c 1) - 2
  -- |S1| + |S2| ≥ (k + 1) - 3 = k - 2 > k - 4 = |I|!
  let I : Finset ℕ := Finset.Icc 2 (k - 3)
  have hIcard : I.card = k - 4 := by rw [Nat.card_Icc]; omega
  let S1 : Finset ℕ := I.filter fun i => ∃ hi : i < k - 1, H.Adj a (c ⟨i, hi⟩)
  let S2 : Finset ℕ := I.filter fun i => ∃ hi : i + 1 < k - 1, H.Adj (c ⟨1, by omega⟩) (c ⟨i + 1, hi⟩)
  have hS1 : H.degree a - 1 ≤ S1.card := by
    rw [SimpleGraph.degree]
    have hsub : (H.neighborFinset a).erase b ⊆ S1.image (fun i => if hi : i < k - 1 then c ⟨i, hi⟩ else a) := by
      intro w hw
      have hwb : w ≠ b := Finset.ne_of_mem_erase hw
      have haw : H.Adj a w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw)
      have hwa : w ≠ a := (H.ne_of_adj haw).symm
      obtain ⟨idx, rfl⟩ := hc_cover w hwa
      have hi0 : idx.val ≠ 0 := by intro h0; exact hwb (by rw [show idx = ⟨0, by omega⟩ from Fin.ext h0, hc0_eq])
      have hi1 : idx.val ≠ 1 := by intro h1; exact ha1 (by rw [show idx = ⟨1, by omega⟩ from Fin.ext h1] at haw; exact haw)
      have hi2 : idx.val ≠ k - 2 := by intro h2; exact ha2 (by rw [show idx = ⟨k - 2, by omega⟩ from Fin.ext h2] at haw; exact haw)
      have hiI : idx.val ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine Finset.mem_image.mpr ⟨idx.val, Finset.mem_filter.mpr ⟨hiI, idx.isLt, haw⟩, ?_⟩
      simp [idx.isLt]
    calc (H.neighborFinset a).card - 1
        ≤ ((H.neighborFinset a).erase b).card := Finset.pred_card_le_card_erase
      _ ≤ (S1.image (fun i => if hi : i < k - 1 then c ⟨i, hi⟩ else a)).card := Finset.card_le_card hsub
      _ ≤ S1.card := Finset.card_image_le
  have hS2 : H.degree (c ⟨1, by omega⟩) - 2 ≤ S2.card := by
    rw [SimpleGraph.degree]
    have hsub : ((H.neighborFinset (c ⟨1, by omega⟩)).erase b).erase (c ⟨2, by omega⟩) ⊆
        S2.image (fun i => if hi : i + 1 < k - 1 then c ⟨i + 1, hi⟩ else a) := by
      intro w hw
      have hw2 : w ≠ c ⟨2, by omega⟩ := Finset.ne_of_mem_erase hw
      have hw' := Finset.mem_of_mem_erase hw
      have hwb : w ≠ b := Finset.ne_of_mem_erase hw'
      have h1w : H.Adj (c ⟨1, by omega⟩) w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw')
      have hwa : w ≠ a := by intro h; subst h; exact ha1 h1w.symm
      obtain ⟨idx, rfl⟩ := hc_cover w hwa
      have hi0 : idx.val ≠ 0 := by intro h0; exact hwb (by rw [show idx = ⟨0, by omega⟩ from Fin.ext h0, hc0_eq])
      have hi1 : idx.val ≠ 1 := by intro h1; exact H.loopless.irrefl _ (by rw [show idx = ⟨1, by omega⟩ from Fin.ext h1] at h1w; exact h1w)
      have hi2 : idx.val ≠ 2 := by intro h2; exact hw2 (by rw [show idx = ⟨2, by omega⟩ from Fin.ext h2])
      have hiI : idx.val - 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hmem : idx.val - 1 ∈ S2 := by
        refine Finset.mem_filter.mpr ⟨hiI, by omega, ?_⟩
        convert h1w using 2; ext; dsimp; omega
      refine Finset.mem_image.mpr ⟨idx.val - 1, hmem, ?_⟩
      simp only [show idx.val - 1 + 1 < k - 1 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    have h1 : (H.neighborFinset (c ⟨1, by omega⟩)).card - 1 ≤ ((H.neighborFinset (c ⟨1, by omega⟩)).erase b).card :=
      Finset.pred_card_le_card_erase
    have h2 : ((H.neighborFinset (c ⟨1, by omega⟩)).erase b).card - 1 ≤
        (((H.neighborFinset (c ⟨1, by omega⟩)).erase b).erase (c ⟨2, by omega⟩)).card :=
      Finset.pred_card_le_card_erase
    have h3 := Finset.card_le_card hsub
    have h4 : (S2.image (fun i => if hi : i + 1 < k - 1 then c ⟨i + 1, hi⟩ else a)).card ≤ S2.card :=
      Finset.card_image_le
    omega
  have hinter : (S1 ∩ S2).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (S1 ∪ S2).card ≤ I.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj, hIcard] at hle
    have hda := H.minDegree_le_degree a
    have hdc1 := H.minDegree_le_degree (c ⟨1, by omega⟩)
    omega
  obtain ⟨m, hm⟩ := hinter
  rw [Finset.mem_inter] at hm
  have hmI : 2 ≤ m ∧ m ≤ k - 3 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm.1).1
  obtain ⟨hm_lt, ham⟩ := (Finset.mem_filter.mp hm.1).2
  obtain ⟨hm1_lt, hc1m1⟩ := (Finset.mem_filter.mp hm.2).2
  -- Hamiltonian (a, b)-path:
  -- j = 0           -> a
  -- 1 ≤ j ≤ m       -> c (m + 1 - j)  (c m, c (m-1), ..., c 1)
  -- m + 1 ≤ j < k-1 -> c j            (c (m+1), c (m+2), ..., c (k-2))
  -- j = k - 1       -> c 0 = b
  let f : Fin k → V := fun j =>
    if j.val = 0 then a
    else if j.val ≤ m then c ⟨m + 1 - j.val, by omega⟩
    else if hj : j.val < k - 1 then c ⟨j.val, hj⟩
    else c ⟨0, by omega⟩
  refine ⟨f, ⟨?_, ?_⟩, by simp [f], ?_⟩
  · intro x y hxy
    dsimp [f] at hxy
    split_ifs at hxy with hx1 hx2 hx3 hy1 hy2 hy3 hy1 hy2 hy3 hy1 hy2 hy3 <;>
      first
      | (ext; omega)
      | (exact absurd hxy.symm (hc_ne_a _))
      | (exact absurd hxy (hc_ne_a _))
      | (have := congrArg Fin.val (hc_cyc.2.1 hxy); dsimp at this; ext; omega)
  · intro i hi
    dsimp [f]
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, show ¬(1 = 0) by omega, show 1 ≤ m by omega]
      exact ham
    · by_cases h1 : i < m
      · simp only [h0, ↓reduceIte, show i ≤ m by omega, show ¬(i + 1 = 0) by omega, show i + 1 ≤ m by omega]
        have h := hc_cyc.2.2 ⟨m - i, by omega⟩
        have heq1 : (⟨m + 1 - i, by omega⟩ : Fin (k - 1)) =
            ⟨((m - i) + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have heq2 : (⟨m + 1 - (i + 1), by omega⟩ : Fin (k - 1)) = ⟨m - i, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact h.symm
      · by_cases h2 : i = m
        · subst h2
          simp only [h0, ↓reduceIte, le_refl, show ¬(i + 1 = 0) by omega,
            show ¬(i + 1 ≤ i) by omega, show i + 1 < k - 1 by omega, ↓reduceDIte]
          have heq1 : (⟨i + 1 - i, by omega⟩ : Fin (k - 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1]; exact hc1m1
        · by_cases h3 : i + 1 < k - 1
          · simp only [h0, ↓reduceIte, show ¬(i ≤ m) by omega, show i < k - 1 by omega,
              show ¬(i + 1 = 0) by omega, show ¬(i + 1 ≤ m) by omega, h3, ↓reduceDIte]
            have h := hc_cyc.2.2 ⟨i, by omega⟩
            have heq : (⟨i + 1, h3⟩ : Fin (k - 1)) = ⟨(i + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp; rw [Nat.mod_eq_of_lt h3]
            rw [heq]; exact h
          · have hieq : i = k - 2 := by omega
            simp only [h0, ↓reduceIte, show ¬(i ≤ m) by omega, show i < k - 1 by omega,
              show ¬(i + 1 = 0) by omega, show ¬(i + 1 ≤ m) by omega, h3, ↓reduceDIte]
            have h := hc_cyc.2.2 ⟨k - 2, by omega⟩
            have heq1 : (⟨i, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            have heq2 : (⟨0, by omega⟩ : Fin (k - 1)) =
                ⟨(k - 2 + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp; rw [show k - 2 + 1 = k - 1 by omega, Nat.mod_self]
            rw [heq1, heq2]; exact h
  · change f ⟨k - 1, by omega⟩ = b
    simp only [f, show ¬(k - 1 = 0) by omega, ↓reduceIte, show ¬(k - 1 ≤ m) by omega, lt_irrefl, ↓reduceDIte]
    exact hc0_eq

theorem prove_claim_19 : claim_19 := by
  classical
  intro n m hn hm1 hm2 V _ _ B _ u V₁ V₂ hVcard hmin hu1 hu2 hdisj hunion hnoedge hle12 hn1 hV1ub hV2eq
  have hm2_nat : 2 * m ≤ 3 * n + 1 := by
    have : (2 * m : ℝ) ≤ (3 * n + 1 : ℝ) := by linarith
    exact_mod_cast this
  have hsum_card : V₁.card + V₂.card = 3 * n - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hVcard] at h1
    omega
  have hV1eq : V₁.card = m - 1 := by omega
  -- Helper: if u has ≥ 2 neighbors in a part W (where W has size m - 1 and no edges to the other part),
  -- then B contains C_m!
  have hbuild : ∀ (W W' : Finset V), u ∉ W → Disjoint W W' → W ∪ W' = Finset.univ.erase u →
      (∀ x ∈ W, ∀ y ∈ W', ¬B.Adj x y) → W.card = m - 1 →
      2 ≤ (W.filter fun x => B.Adj u x).card → containsCycle B m := by
    intro W W' huW hWW' hWW'u hnoW hWcard h2nb
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (W.filter fun x => B.Adj u x).card)
    have haW : a ∈ W := (Finset.mem_filter.mp ha).1
    have hua : B.Adj u a := (Finset.mem_filter.mp ha).2
    have hbW : b ∈ W := (Finset.mem_filter.mp hb).1
    have hub : B.Adj u b := (Finset.mem_filter.mp hb).2
    let H : SimpleGraph W := B.induce (W : Set V)
    have hHcard : Fintype.card W = m - 1 := by rw [Fintype.card_coe, hWcard]
    have hHmin : Fintype.card W + 1 ≤ 2 * H.minDegree := by
      have : Nonempty W := ⟨⟨a, haW⟩⟩
      have hge : n - 1 ≤ H.minDegree := by
        refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_
        have hdv := B.minDegree_le_degree v.1
        rw [SimpleGraph.degree] at hdv ⊢
        have hsub : (B.neighborFinset v.1).erase u ⊆ (H.neighborFinset v).image Subtype.val := by
          intro w hw
          have hwu : w ≠ u := Finset.ne_of_mem_erase hw
          have hvw : B.Adj v.1 w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw)
          have hwmem : w ∈ W ∪ W' := by rw [hWW'u]; exact Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
          rw [Finset.mem_union] at hwmem
          have hwW : w ∈ W := hwmem.resolve_right fun hwW' => hnoW v.1 v.2 w hwW' hvw
          exact Finset.mem_image.mpr ⟨⟨w, hwW⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, rfl⟩
        have h1 : (B.neighborFinset v.1).card - 1 ≤ ((B.neighborFinset v.1).erase u).card :=
          Finset.pred_card_le_card_erase
        have h2 := Finset.card_le_card hsub
        have h3 : ((H.neighborFinset v).image Subtype.val).card ≤ (H.neighborFinset v).card :=
          Finset.card_image_le
        omega
      omega
    obtain ⟨p, hp, hp0, hp1⟩ := ore_hamiltonian_path H (by omega) hHmin ⟨a, haW⟩ ⟨b, hbW⟩
      (fun heq => hab (congrArg Subtype.val heq))
    -- Close the Hamiltonian path in W with u to form C_m in B!
    let cyc : Fin m → V := fun j =>
      if j.val = 0 then u else (p ⟨j.val - 1, by omega⟩).1
    refine containsCycle_of_cycleVec (f := cyc) ⟨by omega, ?_, ?_⟩
    · intro x y hxy
      dsimp [cyc] at hxy
      split_ifs at hxy with hx hy hy
      · ext; omega
      · exact absurd hxy (fun heq => huW (heq ▸ (p _).2))
      · exact absurd hxy.symm (fun heq => huW (heq ▸ (p _).2))
      · have := congrArg Fin.val (hp.1 (Subtype.ext hxy)); dsimp at this; ext; omega
    · intro j
      by_cases hj0 : j.val = 0
      · have hmod : (j.val + 1) % m = 1 := by rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
        have hnext : (⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext hmod
        rw [hnext]; dsimp only [cyc]
        simp only [hj0, ↓reduceIte, show ¬(1 = 0) by omega]
        have heq : (⟨1 - 1, by omega⟩ : Fin (Fintype.card W)) = ⟨0, by omega⟩ := Fin.ext rfl
        rw [heq, hp0]; exact hua
      · by_cases hjm : j.val + 1 < m
        · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt hjm
          have hnext : (⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ : Fin m) = ⟨j.val + 1, hjm⟩ := Fin.ext hmod
          rw [hnext]; dsimp only [cyc]
          simp only [hj0, ↓reduceIte, show ¬(j.val + 1 = 0) by omega]
          have h := hp.2 (j.val - 1) (by omega)
          have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin (Fintype.card W)) =
              ⟨j.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact h
        · have hjeq : j.val = m - 1 := by omega
          have hmod : (j.val + 1) % m = 0 := by
            have : j.val + 1 = m := by omega
            rw [this, Nat.mod_self]
          have hnext : (⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [hnext]; dsimp only [cyc]
          simp only [hj0, ↓reduceIte]
          have heq : (⟨j.val - 1, by omega⟩ : Fin (Fintype.card W)) =
              ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hp1]; exact hub.symm
  -- u has degree ≥ n ≥ 1000, all neighbors lie in V₁ ∪ V₂, so at least one of V₁, V₂ has ≥ 2 neighbors of u!
  have hu_sum : (V₁.filter fun x => B.Adj u x).card + (V₂.filter fun x => B.Adj u x).card = B.degree u := by
    rw [SimpleGraph.degree]
    have hun : (V₁.filter fun x => B.Adj u x) ∪ (V₂.filter fun x => B.Adj u x) = B.neighborFinset u := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hux
        have hxne : x ≠ u := (B.ne_of_adj hux).symm
        have hxmem : x ∈ V₁ ∪ V₂ := by rw [hunion]; exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩
        rw [Finset.mem_union] at hxmem
        rcases hxmem with h1 | h2
        · exact Or.inl ⟨h1, hux⟩
        · exact Or.inr ⟨h2, hux⟩
    rw [← hun, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hdu := B.minDegree_le_degree u
  by_cases h1 : 2 ≤ (V₁.filter fun x => B.Adj u x).card
  · exact hbuild V₁ V₂ hu1 hdisj hunion hnoedge hV1eq h1
  · exact hbuild V₂ V₁ hu2 hdisj.symm (by rw [Finset.union_comm]; exact hunion)
      (fun x hx y hy hadj => hnoedge y hy x hx hadj.symm) hV2eq (by omega)


-- ===== part3_conlon.lean =====

-- ============================================================
-- Part 3: Lemma 1 (Conlon's Refined Szemerédi Regularity Lemma)
-- ============================================================

def ramsey2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ + 1 => 1
  | _ + 2, 1 => 1
  | a + 2, b + 2 => ramsey2 (a + 1) (b + 2) + ramsey2 (a + 2) (b + 1)

lemma ramsey2_pos : ∀ r₁ r₂ : ℕ, 1 ≤ r₁ → 1 ≤ r₂ → 1 ≤ ramsey2 r₁ r₂
  | 0, _, h, _ => by omega
  | _, 0, _, h => by omega
  | 1, _ + 1, _, _ => by simp [ramsey2]
  | _ + 2, 1, _, _ => by simp [ramsey2]
  | a + 2, b + 2, _, _ => by
      have h1 := ramsey2_pos (a + 1) (b + 2) (by omega) (by omega)
      simp only [ramsey2]
      omega

lemma ramsey2_exists {α : Type*} [DecidableEq α] (r₁ r₂ : ℕ) :
    ∀ (S : Finset α) (P : α → α → Prop),
      (∀ x y, P x y → P y x) →
      ramsey2 r₁ r₂ ≤ S.card →
      (∃ T ⊆ S, T.card = r₁ ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → P x y) ∨
      (∃ T ⊆ S, T.card = r₂ ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬P x y) := by
  classical
  suffices ∀ s r₁ r₂, r₁ + r₂ = s →
      ∀ (S : Finset α) (P : α → α → Prop),
        (∀ x y, P x y → P y x) →
        ramsey2 r₁ r₂ ≤ S.card →
        (∃ T ⊆ S, T.card = r₁ ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → P x y) ∨
        (∃ T ⊆ S, T.card = r₂ ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬P x y) from
    this (r₁ + r₂) r₁ r₂ rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r₁ r₂ hsum S P hsym hcard
    match r₁, r₂ with
    | 0, _ => exact Or.inl ⟨∅, Finset.empty_subset _, rfl, fun _ hx => by simp at hx⟩
    | _, 0 => exact Or.inr ⟨∅, Finset.empty_subset _, rfl, fun _ hx => by simp at hx⟩
    | 1, b + 1 =>
      have h1 : 1 ≤ ramsey2 1 (b + 1) := ramsey2_pos 1 (b + 1) le_rfl (by omega)
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      exact Or.inl ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x,
        fun a ha b hb hne' => by simp at ha hb; subst ha; subst hb; exact absurd rfl hne'⟩
    | a + 2, 1 =>
      have h1 : 1 ≤ ramsey2 (a + 2) 1 := ramsey2_pos (a + 2) 1 (by omega) le_rfl
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      exact Or.inr ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x,
        fun a ha b hb hne' => by simp at ha hb; subst ha; subst hb; exact absurd rfl hne'⟩
    | a + 2, b + 2 =>
      have hpos : 0 < S.card := by
        have h1 : 1 ≤ ramsey2 (a + 2) (b + 2) := ramsey2_pos (a + 2) (b + 2) (by omega) (by omega)
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      let S' := S.erase x
      let S₁ := S'.filter fun y => P x y
      let S₂ := S'.filter fun y => ¬P x y
      have hsplit : S₁.card + S₂.card = S'.card := by
        have hd : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        rw [← Finset.card_union_of_disjoint hd, Finset.filter_union_filter_not_eq]
      have hS' : S'.card + 1 = S.card := Finset.card_erase_add_one hx
      have hcard' : ramsey2 (a + 1) (b + 2) + ramsey2 (a + 2) (b + 1) ≤ S.card := by
        simpa [ramsey2] using hcard
      by_cases h1 : ramsey2 (a + 1) (b + 2) ≤ S₁.card
      · rcases ih (a + 1 + (b + 2)) (by omega) (a + 1) (b + 2) rfl S₁ P hsym h1 with
          ⟨T, hTS1, hTc, hTP⟩ | ⟨T, hTS1, hTc, hTnP⟩
        · have hxT : x ∉ T := fun hxT => (Finset.notMem_erase x S) ((Finset.filter_subset _ _) (hTS1 hxT))
          refine Or.inl ⟨insert x T, Finset.insert_subset hx (hTS1.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))),
            by rw [Finset.card_insert_of_notMem hxT, hTc], fun u hu v hv huv => ?_⟩
          rw [Finset.mem_insert] at hu hv
          rcases hu with rfl | huT <;> rcases hv with rfl | hvT
          · exact absurd rfl huv
          · exact (Finset.mem_filter.mp (hTS1 hvT)).2
          · exact hsym _ _ (Finset.mem_filter.mp (hTS1 huT)).2
          · exact hTP u huT v hvT huv
        · exact Or.inr ⟨T, hTS1.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hTc, hTnP⟩
      · have h2 : ramsey2 (a + 2) (b + 1) ≤ S₂.card := by omega
        rcases ih (a + 2 + (b + 1)) (by omega) (a + 2) (b + 1) rfl S₂ P hsym h2 with
          ⟨T, hTS2, hTc, hTP⟩ | ⟨T, hTS2, hTc, hTnP⟩
        · exact Or.inl ⟨T, hTS2.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hTc, hTP⟩
        · have hxT : x ∉ T := fun hxT => (Finset.notMem_erase x S) ((Finset.filter_subset _ _) (hTS2 hxT))
          refine Or.inr ⟨insert x T, Finset.insert_subset hx (hTS2.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))),
            by rw [Finset.card_insert_of_notMem hxT, hTc], fun u hu v hv huv => ?_⟩
          rw [Finset.mem_insert] at hu hv
          rcases hu with rfl | huT <;> rcases hv with rfl | hvT
          · exact absurd rfl huv
          · exact (Finset.mem_filter.mp (hTS2 hvT)).2
          · intro hvu; exact (Finset.mem_filter.mp (hTS2 huT)).2 (hsym _ _ hvu)
          · exact hTnP u huT v hvT huv

def ramseyMulti : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, r => r
  | c + 2, r => ramsey2 r (ramseyMulti (c + 1) r)

lemma ramseyMulti_exists {α : Type*} [DecidableEq α] :
    ∀ (c r : ℕ), 1 ≤ c →
      ∀ (S : Finset α) (col : α → α → Fin c),
        (∀ x y, col x y = col y x) →
        ramseyMulti c r ≤ S.card →
        ∃ (c₀ : Fin c) (T : Finset α), T ⊆ S ∧ T.card = r ∧
          ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = c₀ := by
  intro c
  induction c with
  | zero => intro _ h; omega
  | succ c ih =>
    intro r _ S col hsym hcard
    cases c with
    | zero =>
      rw [ramseyMulti] at hcard
      obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨⟨0, by omega⟩, T, hTS, hTc, fun x _ y _ _ => Fin.ext (by omega)⟩
    | succ c' =>
      rw [ramseyMulti] at hcard
      have h2 := ramsey2_exists r (ramseyMulti (c' + 1) r) S
        (fun x y => col x y = ⟨0, by omega⟩)
        (fun x y h => (hsym y x).trans h) hcard
      rcases h2 with ⟨T, hTS, hTc, hT0⟩ | ⟨T, hTS, hTc, hTne0⟩
      · exact ⟨⟨0, by omega⟩, T, hTS, hTc, hT0⟩
      · let col' : α → α → Fin (c' + 1) := fun x y =>
          if h : (col x y).val = 0 then ⟨0, by omega⟩ else ⟨(col x y).val - 1, by have := (col x y).isLt; omega⟩
        have hsym' : ∀ x y, col' x y = col' y x := fun x y => by simp [col', hsym x y]
        obtain ⟨c₀, T', hT'T, hT'c, hT'col⟩ := ih r (by omega) T col' hsym' (by omega)
        refine ⟨⟨c₀.val + 1, by omega⟩, T', hT'T.trans hTS, hT'c, fun x hx y hy hxy => ?_⟩
        have hne0 : (col x y).val ≠ 0 := by
          intro h0
          exact hTne0 x (hT'T hx) y (hT'T hy) hxy (Fin.ext h0)
        have hval := congrArg Fin.val (hT'col x hx y hy hxy)
        dsimp only [col'] at hval
        simp only [hne0, ↓reduceDIte] at hval
        exact Fin.ext (by dsimp; omega)

-- Greedy clique of size R in a graph with few missing edges
lemma exists_dense_clique {α : Type*} [DecidableEq α] (S : Finset α)
    (good : α → α → Prop) [DecidableRel good]
    (hsym : ∀ x y, good x y → good y x)
    (R : ℕ) (hR : 1 ≤ R) (hSt : 4 * R ≤ S.card)
    (hbad : 8 * R * (S.offDiag.filter fun p => ¬good p.1 p.2).card ≤ S.card * S.card) :
    ∃ K ⊆ S, K.card = R ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → good x y := by
  let t := S.card
  let badDeg : α → ℕ := fun x => (S.filter fun y => y ≠ x ∧ ¬good x y).card
  have hsum_bad : ∑ x ∈ S, badDeg x = (S.offDiag.filter fun p => ¬good p.1 p.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun q _ => (q.1, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_offDiag] at hq ⊢
      exact ⟨⟨hq.1, hq.2.1, hq.2.2.1.symm⟩, hq.2.2.2⟩
    · intro q₁ _ q₂ _ h
      cases q₁; cases q₂; simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp.1.1, hp.1.2.1, hp.1.2.2.symm, hp.2], rfl⟩
  let Heavy := S.filter fun x => t ≤ 4 * R * badDeg x
  have hHeavy : 2 * Heavy.card ≤ t := by
    have h1 : Heavy.card * t ≤ ∑ x ∈ Heavy, 4 * R * badDeg x := by
      calc Heavy.card * t = ∑ _x ∈ Heavy, t := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ Heavy, 4 * R * badDeg x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    have h2 : ∑ x ∈ Heavy, 4 * R * badDeg x ≤ 4 * R * ∑ x ∈ S, badDeg x := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [hsum_bad] at h2
    have h3 : 2 * Heavy.card * t ≤ t * t := by
      calc 2 * Heavy.card * t = 2 * (Heavy.card * t) := by ring
        _ ≤ 2 * (4 * R * (S.offDiag.filter fun p => ¬good p.1 p.2).card) := Nat.mul_le_mul_left 2 (h1.trans h2)
        _ = 8 * R * (S.offDiag.filter fun p => ¬good p.1 p.2).card := by ring
        _ ≤ t * t := hbad
    have htpos : 0 < t := by omega
    exact Nat.le_of_mul_le_mul_right h3 htpos
  let S' := S \ Heavy
  have hS'card : t ≤ 2 * S'.card := by
    have hcard : S'.card + Heavy.card = t :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => t ≤ 4 * R * badDeg x) S)
    omega
  have hS'deg : ∀ x ∈ S', 4 * R * badDeg x < t := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    by_contra hge
    push Not at hge
    exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, hge⟩)
  suffices ∀ j : ℕ, j ≤ R → ∃ K ⊆ S', K.card = j ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → good x y by
    obtain ⟨K, hKS', hKc, hKg⟩ := this R le_rfl
    exact ⟨K, hKS'.trans Finset.sdiff_subset, hKc, hKg⟩
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, fun _ hx => by simp at hx⟩
  | succ j ih =>
    intro hjR
    obtain ⟨K, hKS', hKc, hKg⟩ := ih (by omega)
    let Forb : Finset α := K ∪ K.biUnion (fun x => S.filter fun y => y ≠ x ∧ ¬good x y)
    have hForb_le : Forb.card ≤ K.card + ∑ x ∈ K, badDeg x := by
      calc Forb.card ≤ K.card + (K.biUnion fun x => S.filter fun y => y ≠ x ∧ ¬good x y).card :=
            Finset.card_union_le _ _
        _ ≤ K.card + ∑ x ∈ K, badDeg x := Nat.add_le_add_left Finset.card_biUnion_le _
    have hsum_lt : 4 * R * (K.card + ∑ x ∈ K, badDeg x) < 2 * R * t := by
      have h1 : ∑ x ∈ K, 4 * R * badDeg x ≤ K.card * t := by
        calc ∑ x ∈ K, 4 * R * badDeg x ≤ ∑ _x ∈ K, t := Finset.sum_le_sum fun x hx => (hS'deg x (hKS' hx)).le
          _ = K.card * t := by rw [Finset.sum_const, smul_eq_mul]
      rw [← Finset.mul_sum] at h1
      have h2 : 4 * R * K.card ≤ 4 * R * (R - 1) := Nat.mul_le_mul_left _ (by omega)
      have h3 : 4 * R * (R - 1) + K.card * t < 2 * R * t := by
        have ha : 4 * R * R ≤ R * t := by
          calc 4 * R * R = R * (4 * R) := by ring
            _ ≤ R * t := Nat.mul_le_mul_left R hSt
        have hb : K.card * t ≤ (R - 1) * t := Nat.mul_le_mul_right t (by omega)
        have hc : (R - 1) * t + t = R * t := by cases R with | zero => omega | succ r => simp [Nat.succ_mul]
        have hd : 4 * R * (R - 1) + 4 * R = 4 * R * R := by
          cases R with | zero => omega | succ r => simp only [Nat.add_sub_cancel]; ring
        have h2R : 2 * R * t = R * t + R * t := by ring
        omega
      have hmul_add : 4 * R * (K.card + ∑ x ∈ K, badDeg x) = 4 * R * K.card + 4 * R * ∑ x ∈ K, badDeg x :=
        Nat.mul_add _ _ _
      omega
    have hForb_lt : Forb.card < S'.card := by
      have hmul : 4 * R * Forb.card < 4 * R * S'.card := by
        calc 4 * R * Forb.card ≤ 4 * R * (K.card + ∑ x ∈ K, badDeg x) := Nat.mul_le_mul_left _ hForb_le
          _ < 2 * R * t := hsum_lt
          _ ≤ 2 * R * (2 * S'.card) := Nat.mul_le_mul_left _ hS'card
          _ = 4 * R * S'.card := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hex : (S' \ Forb).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact absurd (Finset.card_le_card hemp) (not_le.mpr hForb_lt)
    obtain ⟨y, hy⟩ := hex
    rw [Finset.mem_sdiff] at hy
    have hyS' : y ∈ S' := hy.1
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hyS').1
    have hyNotK : y ∉ K := fun h => hy.2 (Finset.mem_union_left _ h)
    have hgood_xy : ∀ x ∈ K, good x y := by
      intro x hx
      by_contra hng
      have hyne : y ≠ x := fun heq => hyNotK (heq ▸ hx)
      exact hy.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hyS, hyne, hng⟩⟩))
    refine ⟨insert y K, Finset.insert_subset hyS' hKS', by rw [Finset.card_insert_of_notMem hyNotK, hKc],
      fun u hu v hv huv => ?_⟩
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | huK <;> rcases hv with rfl | hvK
    · exact absurd rfl huv
    · exact hsym _ _ (hgood_xy v hvK)
    · exact hgood_xy u huK
    · exact hKg u huK v hvK huv

-- Bridge Mathlib's `SimpleGraph.edgeDensity` (ℚ) to our `pairDensity` (ℝ)
lemma pairDensity_eq_mathlib {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    pairDensity G X Y = (G.edgeDensity X Y : ℝ) := by
  have he : (Rel.interedges G.Adj X Y).card = pairEdges G X Y := by
    unfold pairEdges Rel.interedges
    classical
    congr 1
    ext p
    simp
  unfold pairDensity SimpleGraph.edgeDensity Rel.edgeDensity
  rw [he]
  push_cast
  rfl

lemma isEpsRegular_of_isUniform {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {U W : Finset V} (hε : 0 < ε) (hU : U.Nonempty) (hW : W.Nonempty)
    (hunif : G.IsUniform ε U W) :
    isEpsRegular G ε U W := by
  refine ⟨hε, hU, hW, fun X hX Y hY hXc hYc => ?_⟩
  rw [pairDensity_eq_mathlib G X Y, pairDensity_eq_mathlib G U W]
  exact (hunif hX hY (by linarith) (by linarith)).le

-- Decompose pairEdges over disjoint unions
lemma pairEdges_biUnion_left {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (I : Finset ι) (f : ι → Finset V) (Y : Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    pairEdges G (I.biUnion f) Y = ∑ i ∈ I, pairEdges G (f i) Y := by
  classical
  unfold pairEdges
  have hprod : ((I.biUnion f) ×ˢ Y).filter (fun p => G.Adj p.1 p.2) =
      I.biUnion fun i => (f i ×ˢ Y).filter (fun p => G.Adj p.1 p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨⟨i, hi, hxf⟩, hy⟩, hadj⟩; exact ⟨i, hi, ⟨hxf, hy⟩, hadj⟩
    · rintro ⟨i, hi, ⟨hxf, hy⟩, hadj⟩; exact ⟨⟨⟨i, hi, hxf⟩, hy⟩, hadj⟩
  rw [hprod, Finset.card_biUnion]
  intro i hi j hj hij
  rw [Function.onFun, Finset.disjoint_left]
  intro ⟨x, y⟩ h1 h2
  simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
  exact Finset.disjoint_left.mp (hdisj hi hj hij) h1.1.1 h2.1.1

lemma pairEdges_biUnion_right {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (X : Finset V) (I : Finset ι) (f : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    pairEdges G X (I.biUnion f) = ∑ i ∈ I, pairEdges G X (f i) := by
  rw [pairEdges_comm, pairEdges_biUnion_left G I f X hdisj]
  exact Finset.sum_congr rfl fun i _ => pairEdges_comm G (f i) X

-- Key regularity averaging lemma: union of r equitable pairwise ε_in-regular parts with density in [d₀, d₀ + δ]
-- is ε-regular on itself!
lemma self_regular_of_monochromatic_union {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (ε ε_in d₀ δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεin0 : 0 < ε_in) (hεin_le : ε_in ≤ ε ^ 2 / 16)
    (hd0_nn : 0 ≤ d₀) (hd0_le : d₀ ≤ 1)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ε / 8)
    (K : Finset (Finset V))
    (hKr : 16 / ε ^ 2 ≤ (K.card : ℝ))
    (hKdisj : (K : Set (Finset V)).PairwiseDisjoint id)
    (hKne : ∀ U ∈ K, U.Nonempty)
    (hKeq : ∀ U ∈ K, ∀ U' ∈ K, U.card ≤ U'.card + 1)
    (hKreg : ∀ U ∈ K, ∀ U' ∈ K, U ≠ U' →
      isEpsRegular G ε_in U U' ∧ |pairDensity G U U' - d₀| ≤ δ) :
    isEpsRegular G ε (K.biUnion id) (K.biUnion id) := by
  classical
  set W := K.biUnion id
  have hKpos : 0 < K.card := by
    have : (0 : ℝ) < (K.card : ℝ) := lt_of_lt_of_le (by positivity) hKr
    exact Nat.cast_pos.mp this
  have hWne : W.Nonempty := by
    obtain ⟨U, hUK⟩ := Finset.card_pos.mp hKpos
    obtain ⟨x, hx⟩ := hKne U hUK
    exact ⟨x, Finset.mem_biUnion.mpr ⟨U, hUK, hx⟩⟩
  have hWcard : W.card = ∑ U ∈ K, U.card := Finset.card_biUnion hKdisj
  -- Max part size bound: ∀ U ∈ K, r * U.card ≤ 2 * W.card (since every U' ∈ K has U'.card ≥ 1 and U.card ≤ U'.card + 1 ≤ 2 * U'.card!)
  have hU_le_2avg : ∀ U ∈ K, (K.card : ℝ) * (U.card : ℝ) ≤ 2 * (W.card : ℝ) := by
    intro U hUK
    have hnat : K.card * U.card ≤ 2 * W.card := by
      rw [hWcard, Finset.mul_sum]
      calc K.card * U.card = ∑ _U' ∈ K, U.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ U' ∈ K, 2 * U'.card := Finset.sum_le_sum fun U' hU'K => by
            have h1 := hKeq U hUK U' hU'K
            have h2 := (hKne U' hU'K).card_pos
            omega
    exact_mod_cast hnat
  -- Core estimate: for ANY X, Y ⊆ W with |X| ≥ ε|W| and |Y| ≥ ε|W|, |pairDensity G X Y - d₀| ≤ ε / 2
  have hclose : ∀ X ⊆ W, ∀ Y ⊆ W, ε * (W.card : ℝ) ≤ (X.card : ℝ) → ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
      |pairDensity G X Y - d₀| ≤ ε / 2 := by
    intro X hXW Y hYW hXc hYc
    have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
    have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hWpos) hXc
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hWpos) hYc
    have hXYpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXpos hYpos
    let Xp : Finset V → Finset V := fun U => X ∩ U
    let Yp : Finset V → Finset V := fun U => Y ∩ U
    have hX_eq : X = K.biUnion Xp := by
      ext x; simp only [Finset.mem_biUnion, Xp, Finset.mem_inter]
      constructor
      · intro hx; obtain ⟨U, hUK, hxU⟩ := Finset.mem_biUnion.mp (hXW hx); exact ⟨U, hUK, hx, hxU⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hY_eq : Y = K.biUnion Yp := by
      ext y; simp only [Finset.mem_biUnion, Yp, Finset.mem_inter]
      constructor
      · intro hy; obtain ⟨U, hUK, hyU⟩ := Finset.mem_biUnion.mp (hYW hy); exact ⟨U, hUK, hy, hyU⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    have hXp_disj : (K : Set (Finset V)).PairwiseDisjoint Xp := fun U hU U' hU' hne =>
      (hKdisj hU hU' hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hYp_disj : (K : Set (Finset V)).PairwiseDisjoint Yp := fun U hU U' hU' hne =>
      (hKdisj hU hU' hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hXcard_sum : (X.card : ℝ) = ∑ U ∈ K, ((Xp U).card : ℝ) := by
      have : X.card = ∑ U ∈ K, (Xp U).card := by conv_lhs => rw [hX_eq]; exact Finset.card_biUnion hXp_disj
      exact_mod_cast this
    have hYcard_sum : (Y.card : ℝ) = ∑ U ∈ K, ((Yp U).card : ℝ) := by
      have : Y.card = ∑ U ∈ K, (Yp U).card := by conv_lhs => rw [hY_eq]; exact Finset.card_biUnion hYp_disj
      exact_mod_cast this
    have hE_sum : (pairEdges G X Y : ℝ) = ∑ U ∈ K, ∑ U' ∈ K, (pairEdges G (Xp U) (Yp U') : ℝ) := by
      have h1 : pairEdges G X Y = ∑ U ∈ K, ∑ U' ∈ K, pairEdges G (Xp U) (Yp U') := by
        conv_lhs => rw [hX_eq]
        rw [pairEdges_biUnion_left G K Xp Y hXp_disj]
        refine Finset.sum_congr rfl fun U _ => ?_
        conv_lhs => rw [hY_eq]
        exact pairEdges_biUnion_right G (Xp U) K Yp hYp_disj
      exact_mod_cast h1
    have hM_sum : (X.card : ℝ) * (Y.card : ℝ) = ∑ U ∈ K, ∑ U' ∈ K, ((Xp U).card : ℝ) * ((Yp U').card : ℝ) := by
      rw [hXcard_sum, hYcard_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U _ => Finset.mul_sum _ _ _
    -- Pointwise bound on each block (U, U')
    have hblk : ∀ U ∈ K, ∀ U' ∈ K,
        |(pairEdges G (Xp U) (Yp U') : ℝ) - d₀ * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))|
          ≤ (if U = U' then ((Xp U).card : ℝ) * (U.card : ℝ) else 0)
            + (if ((Xp U).card : ℝ) < ε_in * (U.card : ℝ) then ε_in * (U.card : ℝ) * ((Yp U').card : ℝ) else 0)
            + (if ((Yp U').card : ℝ) < ε_in * (U'.card : ℝ) then ((Xp U).card : ℝ) * (ε_in * (U'.card : ℝ)) else 0)
            + (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ)) := by
      intro U hUK U' hU'K
      have htriv : |(pairEdges G (Xp U) (Yp U') : ℝ) - d₀ * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))|
          ≤ ((Xp U).card : ℝ) * ((Yp U').card : ℝ) := by
        have he_le : (pairEdges G (Xp U) (Yp U') : ℝ) ≤ ((Xp U).card : ℝ) * ((Yp U').card : ℝ) := by
          exact_mod_cast pairEdges_le_mul G (Xp U) (Yp U')
        have he_nn : (0 : ℝ) ≤ (pairEdges G (Xp U) (Yp U') : ℝ) := Nat.cast_nonneg _
        have hm_nn : (0 : ℝ) ≤ ((Xp U).card : ℝ) * ((Yp U').card : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [abs_le]
        constructor <;> nlinarith
      by_cases heq : U = U'
      · subst heq
        have hYle : ((Yp U).card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have h1 : ((Xp U).card : ℝ) * ((Yp U).card : ℝ) ≤ ((Xp U).card : ℝ) * (U.card : ℝ) :=
          mul_le_mul_of_nonneg_left hYle (Nat.cast_nonneg _)
        have hnn2 : (0 : ℝ) ≤ if ((Xp U).card : ℝ) < ε_in * (U.card : ℝ) then ε_in * (U.card : ℝ) * ((Yp U).card : ℝ) else 0 := by
          split_ifs
          · exact mul_nonneg (mul_nonneg hεin0.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          · exact le_rfl
        have hnn3 : (0 : ℝ) ≤ if ((Yp U).card : ℝ) < ε_in * (U.card : ℝ) then ((Xp U).card : ℝ) * (ε_in * (U.card : ℝ)) else 0 := by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hεin0.le (Nat.cast_nonneg _))
          · exact le_rfl
        have hnn4 : (0 : ℝ) ≤ (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U).card : ℝ)) :=
          mul_nonneg (add_nonneg hεin0.le hδ_nn) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        rw [if_pos rfl]
        linarith
      · by_cases hxsm : ((Xp U).card : ℝ) < ε_in * (U.card : ℝ)
        · have h1 : ((Xp U).card : ℝ) * ((Yp U').card : ℝ) ≤ ε_in * (U.card : ℝ) * ((Yp U').card : ℝ) :=
            mul_le_mul_of_nonneg_right hxsm.le (Nat.cast_nonneg _)
          have hnn3 : (0 : ℝ) ≤ if ((Yp U').card : ℝ) < ε_in * (U'.card : ℝ) then ((Xp U).card : ℝ) * (ε_in * (U'.card : ℝ)) else 0 := by
            split_ifs
            · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hεin0.le (Nat.cast_nonneg _))
            · exact le_rfl
          have hnn4 : (0 : ℝ) ≤ (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ)) :=
            mul_nonneg (add_nonneg hεin0.le hδ_nn) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          rw [if_neg heq, if_pos hxsm]
          linarith
        · by_cases hysm : ((Yp U').card : ℝ) < ε_in * (U'.card : ℝ)
          · have h1 : ((Xp U).card : ℝ) * ((Yp U').card : ℝ) ≤ ((Xp U).card : ℝ) * (ε_in * (U'.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hysm.le (Nat.cast_nonneg _)
            have hnn4 : (0 : ℝ) ≤ (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ)) :=
              mul_nonneg (add_nonneg hεin0.le hδ_nn) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            rw [if_neg heq, if_neg hxsm, if_pos hysm]
            linarith
          · push Not at hxsm hysm
            obtain ⟨hregU, hdensU⟩ := hKreg U hUK U' hU'K heq
            have hreg_xy := hregU.2.2.2 (Xp U) Finset.inter_subset_right (Yp U') Finset.inter_subset_right hxsm hysm
            have hXp_pos : (0 : ℝ) < ((Xp U).card : ℝ) :=
              lt_of_lt_of_le (mul_pos hεin0 (Nat.cast_pos.mpr (hKne U hUK).card_pos)) hxsm
            have hYp_pos : (0 : ℝ) < ((Yp U').card : ℝ) :=
              lt_of_lt_of_le (mul_pos hεin0 (Nat.cast_pos.mpr (hKne U' hU'K).card_pos)) hysm
            have hprod_pos : (0 : ℝ) < ((Xp U).card : ℝ) * ((Yp U').card : ℝ) := mul_pos hXp_pos hYp_pos
            have hdtri : |pairDensity G (Xp U) (Yp U') - d₀| ≤ ε_in + δ := by
              have : pairDensity G (Xp U) (Yp U') - d₀ =
                  (pairDensity G (Xp U) (Yp U') - pairDensity G U U') + (pairDensity G U U' - d₀) := by ring
              rw [this]
              exact (abs_add_le _ _).trans (add_le_add hreg_xy hdensU)
            have he_eq : (pairEdges G (Xp U) (Yp U') : ℝ) - d₀ * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))
                = (pairDensity G (Xp U) (Yp U') - d₀) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ)) := by
              unfold pairDensity
              rw [sub_mul, div_mul_cancel₀ _ hprod_pos.ne']
            rw [he_eq, abs_mul, abs_of_pos hprod_pos, if_neg heq,
              if_neg (show ¬(((Xp U).card : ℝ) < ε_in * (U.card : ℝ)) by linarith),
              if_neg (show ¬(((Yp U').card : ℝ) < ε_in * (U'.card : ℝ)) by linarith)]
            have h0 : 0 + 0 + 0 + (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))
                = (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ)) := by ring
            rw [h0]
            exact mul_le_mul_of_nonneg_right hdtri hprod_pos.le
    -- Sum hblk over U, U' ∈ K!
    have hdiff_le : |(pairEdges G X Y : ℝ) - d₀ * ((X.card : ℝ) * (Y.card : ℝ))|
        ≤ (∑ U ∈ K, ((Xp U).card : ℝ) * (U.card : ℝ))
          + ε_in * (W.card : ℝ) * (Y.card : ℝ)
          + (X.card : ℝ) * (ε_in * (W.card : ℝ))
          + (ε_in + δ) * ((X.card : ℝ) * (Y.card : ℝ)) := by
      have hrew : (pairEdges G X Y : ℝ) - d₀ * ((X.card : ℝ) * (Y.card : ℝ)) =
          ∑ U ∈ K, ∑ U' ∈ K, ((pairEdges G (Xp U) (Yp U') : ℝ) - d₀ * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))) := by
        rw [hE_sum, hM_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hrew]
      calc |∑ U ∈ K, ∑ U' ∈ K, ((pairEdges G (Xp U) (Yp U') : ℝ) - d₀ * (((Xp U).card : ℝ) * ((Yp U').card : ℝ)))|
          ≤ ∑ U ∈ K, |∑ U' ∈ K, ((pairEdges G (Xp U) (Yp U') : ℝ) - d₀ * (((Xp U).card : ℝ) * ((Yp U').card : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ U ∈ K, ∑ U' ∈ K, |(pairEdges G (Xp U) (Yp U') : ℝ) - d₀ * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))| :=
            Finset.sum_le_sum fun U _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ U ∈ K, ∑ U' ∈ K,
              ((if U = U' then ((Xp U).card : ℝ) * (U.card : ℝ) else 0)
               + (if ((Xp U).card : ℝ) < ε_in * (U.card : ℝ) then ε_in * (U.card : ℝ) * ((Yp U').card : ℝ) else 0)
               + (if ((Yp U').card : ℝ) < ε_in * (U'.card : ℝ) then ((Xp U).card : ℝ) * (ε_in * (U'.card : ℝ)) else 0)
               + (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))) :=
            Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun U' hU' => hblk U hU U' hU'
        _ ≤ _ := by
            simp only [Finset.sum_add_distrib]
            have s1 : ∑ U ∈ K, ∑ U' ∈ K, (if U = U' then ((Xp U).card : ℝ) * (U.card : ℝ) else 0)
                = ∑ U ∈ K, ((Xp U).card : ℝ) * (U.card : ℝ) := by
              refine Finset.sum_congr rfl fun U hU => by simp [hU]
            have s2 : ∑ U ∈ K, ∑ U' ∈ K, (if ((Xp U).card : ℝ) < ε_in * (U.card : ℝ) then ε_in * (U.card : ℝ) * ((Yp U').card : ℝ) else 0)
                ≤ ε_in * (W.card : ℝ) * (Y.card : ℝ) := by
              calc _ ≤ ∑ U ∈ K, ∑ U' ∈ K, (ε_in * (U.card : ℝ) * ((Yp U').card : ℝ)) :=
                    Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun U' _ => by
                      split_ifs
                      · exact le_rfl
                      · exact mul_nonneg (mul_nonneg hεin0.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
                _ = (∑ U ∈ K, ε_in * (U.card : ℝ)) * (∑ U' ∈ K, ((Yp U').card : ℝ)) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun U _ => (Finset.mul_sum _ _ _).symm
                _ = ε_in * (W.card : ℝ) * (Y.card : ℝ) := by
                    rw [← Finset.mul_sum, ← hYcard_sum]
                    have : (W.card : ℝ) = ∑ U ∈ K, (U.card : ℝ) := by exact_mod_cast hWcard
                    rw [this]
            have s3 : ∑ U ∈ K, ∑ U' ∈ K, (if ((Yp U').card : ℝ) < ε_in * (U'.card : ℝ) then ((Xp U).card : ℝ) * (ε_in * (U'.card : ℝ)) else 0)
                ≤ (X.card : ℝ) * (ε_in * (W.card : ℝ)) := by
              calc _ ≤ ∑ U ∈ K, ∑ U' ∈ K, (((Xp U).card : ℝ) * (ε_in * (U'.card : ℝ))) :=
                    Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun U' _ => by
                      split_ifs
                      · exact le_rfl
                      · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hεin0.le (Nat.cast_nonneg _))
                _ = (∑ U ∈ K, ((Xp U).card : ℝ)) * (∑ U' ∈ K, ε_in * (U'.card : ℝ)) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun U _ => (Finset.mul_sum _ _ _).symm
                _ = (X.card : ℝ) * (ε_in * (W.card : ℝ)) := by
                    rw [← Finset.mul_sum, ← hXcard_sum]
                    have : (W.card : ℝ) = ∑ U ∈ K, (U.card : ℝ) := by exact_mod_cast hWcard
                    rw [this]
            have s4 : ∑ U ∈ K, ∑ U' ∈ K, (ε_in + δ) * (((Xp U).card : ℝ) * ((Yp U').card : ℝ))
                = (ε_in + δ) * ((X.card : ℝ) * (Y.card : ℝ)) := by
              rw [hM_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun U _ => (Finset.mul_sum _ _ _).symm
            linarith
    -- Bound the diagonal sum: ∑ U ∈ K, |Xp U| * |U| ≤ (2 * |W| / |K|) * |X| ≤ (ε / 8) * |X| * |Y|
    have hdiag_le : ∑ U ∈ K, ((Xp U).card : ℝ) * (U.card : ℝ) ≤ (ε / 8) * ((X.card : ℝ) * (Y.card : ℝ)) := by
      have hKposR : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hKpos
      have hUmax : ∀ U ∈ K, (U.card : ℝ) ≤ (ε / 8) * (Y.card : ℝ) := by
        intro U hUK
        have h1 := hU_le_2avg U hUK
        have h2 : (16 : ℝ) ≤ ε ^ 2 * (K.card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hKr (sq_nonneg ε)
          have heq : ε ^ 2 * (16 / ε ^ 2) = 16 := by field_simp
          linarith
        have h3 : 2 * (W.card : ℝ) ≤ (ε / 8) * (Y.card : ℝ) * (K.card : ℝ) := by
          have : 16 * (W.card : ℝ) ≤ ε ^ 2 * (K.card : ℝ) * (W.card : ℝ) := by nlinarith
          have : ε * (W.card : ℝ) ≤ (Y.card : ℝ) := hYc
          nlinarith
        nlinarith
      calc ∑ U ∈ K, ((Xp U).card : ℝ) * (U.card : ℝ)
          ≤ ∑ U ∈ K, ((Xp U).card : ℝ) * ((ε / 8) * (Y.card : ℝ)) :=
            Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hUmax U hU) (Nat.cast_nonneg _)
        _ = (∑ U ∈ K, ((Xp U).card : ℝ)) * ((ε / 8) * (Y.card : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = (ε / 8) * ((X.card : ℝ) * (Y.card : ℝ)) := by rw [← hXcard_sum]; ring
    have hsm1 : ε_in * (W.card : ℝ) * (Y.card : ℝ) ≤ (ε / 16) * ((X.card : ℝ) * (Y.card : ℝ)) := by
      have : ε_in * (W.card : ℝ) ≤ (ε / 16) * (X.card : ℝ) := by nlinarith
      nlinarith
    have hsm2 : (X.card : ℝ) * (ε_in * (W.card : ℝ)) ≤ (ε / 16) * ((X.card : ℝ) * (Y.card : ℝ)) := by
      have : ε_in * (W.card : ℝ) ≤ (ε / 16) * (Y.card : ℝ) := by nlinarith
      nlinarith
    have hεin_le_e : ε_in ≤ ε / 16 := by nlinarith
    have htot : |(pairEdges G X Y : ℝ) - d₀ * ((X.card : ℝ) * (Y.card : ℝ))|
        ≤ (ε / 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by nlinarith
    have heq_d : |pairDensity G X Y - d₀| =
        |(pairEdges G X Y : ℝ) - d₀ * ((X.card : ℝ) * (Y.card : ℝ))| / ((X.card : ℝ) * (Y.card : ℝ)) := by
      have h1 : pairDensity G X Y - d₀ =
          ((pairEdges G X Y : ℝ) - d₀ * ((X.card : ℝ) * (Y.card : ℝ))) / ((X.card : ℝ) * (Y.card : ℝ)) := by
        unfold pairDensity
        rw [sub_div, mul_div_cancel_right₀ d₀ hXYpos.ne']
      rw [h1, abs_div, abs_of_pos hXYpos]
    rw [heq_d, div_le_iff₀ hXYpos]
    exact htot
  -- Conclude isEpsRegular G ε W W by triangle inequality!
  refine ⟨hε0, hWne, hWne, fun X hXW Y hYW hXc hYc => ?_⟩
  have h1 := hclose X hXW Y hYW hXc hYc
  have h2 := hclose W Finset.Subset.rfl W Finset.Subset.rfl (by nlinarith) (by nlinarith)
  have htri : |pairDensity G X Y - pairDensity G W W|
      ≤ |pairDensity G X Y - d₀| + |pairDensity G W W - d₀| := by
    have : pairDensity G X Y - pairDensity G W W = (pairDensity G X Y - d₀) - (pairDensity G W W - d₀) := by ring
    rw [this]; exact abs_sub _ _
  linarith

-- Inner self-regular subset lemma: for any 0 < ε < 1, there exist γ > 0 and N₀ ∈ ℕ such that
-- every vertex subset U of size ≥ N₀ contains an ε-regular subset W ⊆ U with |W| ≥ γ |U|.
lemma exists_self_regular_subset (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ γ ≤ 1 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
        N₀ ≤ U.card →
        ∃ W ⊆ U, isEpsRegular G ε W W ∧ γ * (U.card : ℝ) ≤ (W.card : ℝ) := by
  let q : ℕ := Nat.ceil (8 / ε) + 1
  have hq_pos : 1 ≤ q := by omega
  have hq_ge : 8 / ε ≤ (q : ℝ) := by
    have : (Nat.ceil (8 / ε) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show Nat.ceil (8 / ε) ≤ q by omega)
    exact (Nat.le_ceil _).trans this
  let r : ℕ := Nat.ceil (16 / ε ^ 2) + 1
  have hr_pos : 1 ≤ r := by omega
  have hr_ge : 16 / ε ^ 2 ≤ (r : ℝ) := by
    have : (Nat.ceil (16 / ε ^ 2) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show Nat.ceil (16 / ε ^ 2) ≤ r by omega)
    exact (Nat.le_ceil _).trans this
  let R : ℕ := max 1 (ramseyMulti (q + 1) r)
  have hR_pos : 1 ≤ R := le_max_left _ _
  let ε_in : ℝ := min (ε ^ 2 / 16) (1 / (8 * (R : ℝ)))
  have hεin0 : 0 < ε_in := lt_min (by positivity) (by positivity)
  let l_in : ℕ := 4 * R
  let T : ℕ := SzemerediRegularity.bound ε_in l_in
  have hT_pos : 0 < T := SzemerediRegularity.bound_pos ε_in l_in
  let N₀ : ℕ := max l_in (2 * T)
  let γ : ℝ := 1 / (2 * (T : ℝ))
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
    dsimp [γ]; rw [div_le_one (by positivity)]; linarith
  refine ⟨γ, N₀, hγ0, hγ1, fun V _ _ G U hUN => ?_⟩
  classical
  -- Apply Mathlib's `szemeredi_regularity` to `G.induce (U : Set V)`!
  let GU : SimpleGraph U := G.induce (U : Set V)
  have hcardU : l_in ≤ Fintype.card U := by rw [Fintype.card_coe]; omega
  obtain ⟨P, hPeq, hPl, hPT, hPunif⟩ := szemeredi_regularity GU hεin0 hcardU
  -- Map parts of P back to Finset V
  let emb : Finset U → Finset V := fun A => A.image Subtype.val
  have hemb_inj : Function.Injective emb := by
    intro A B hAB
    ext x
    have hx : x.1 ∈ emb A ↔ x.1 ∈ emb B := by rw [hAB]
    simpa [emb] using hx
  have hparts_card : P.parts.card ≤ T := hPT
  have hparts_ge : 4 * R ≤ P.parts.card := hPl
  -- Density and regularity transfer between GU on A ⊆ U and G on emb A ⊆ V
  have hdens_emb : ∀ A B : Finset U, pairDensity G (emb A) (emb B) = pairDensity GU A B := by
    intro A B
    unfold pairDensity
    have hAc : (emb A).card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hBc : (emb B).card = B.card := Finset.card_image_of_injective B Subtype.val_injective
    rw [hAc, hBc]
    congr 1
    have he : pairEdges G (emb A) (emb B) = pairEdges GU A B := by
      unfold pairEdges
      refine (Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_).symm
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, emb, Finset.mem_image] at hp ⊢
        exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, emb, Finset.mem_image] at hq
        rcases hq with ⟨⟨⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩, hadj⟩
        refine ⟨(a, b), ?_, Prod.ext haeq hbeq⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, hb⟩, by change G.Adj a.1 b.1; rwa [haeq, hbeq]⟩
    exact_mod_cast he
  have hreg_emb : ∀ A B : Finset U, A.Nonempty → B.Nonempty → GU.IsUniform ε_in A B →
      isEpsRegular G ε_in (emb A) (emb B) := by
    intro A B hA hB hunif
    have hregU := isEpsRegular_of_isUniform GU hεin0 hA hB hunif
    refine ⟨hεin0, hA.image Subtype.val, hB.image Subtype.val, fun X hX Y hY hXc hYc => ?_⟩
    let XA : Finset U := A.filter fun a => a.1 ∈ X
    let YB : Finset U := B.filter fun b => b.1 ∈ Y
    have hXeq : emb XA = X := by
      ext v; simp only [emb, XA, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, haX⟩, rfl⟩; exact haX
      · intro hvX
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (hX hvX)
        exact ⟨a, ⟨haA, hvX⟩, rfl⟩
    have hYeq : emb YB = Y := by
      ext v; simp only [emb, YB, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨b, ⟨_, hbY⟩, rfl⟩; exact hbY
      · intro hvY
        obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp (hY hvY)
        exact ⟨b, ⟨hbB, hvY⟩, rfl⟩
    have hXAc : XA.card = X.card := by rw [← hXeq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hYBc : YB.card = Y.card := by rw [← hYeq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hAc : A.card = (emb A).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    have hBc : B.card = (emb B).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    rw [← hXeq, ← hYeq, hdens_emb XA YB, hdens_emb A B]
    exact hregU.2.2.2 XA (Finset.filter_subset _ _) YB (Finset.filter_subset _ _)
      (by rwa [hXAc, hAc]) (by rwa [hYBc, hBc])
  -- Extract a clique K0 ⊆ P.parts of size R of mutually ε_in-uniform pairs using exists_dense_clique!
  have hbad_bound : 8 * R * (P.parts.offDiag.filter fun p => ¬GU.IsUniform ε_in p.1 p.2).card
      ≤ P.parts.card * P.parts.card := by
    have h1 : ((P.parts.offDiag.filter fun p => ¬GU.IsUniform ε_in p.1 p.2).card : ℝ)
        ≤ (P.parts.card * (P.parts.card - 1) : ℕ) * ε_in := hPunif
    have h2 : (P.parts.card * (P.parts.card - 1) : ℕ) ≤ P.parts.card * P.parts.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h3 : ε_in ≤ 1 / (8 * (R : ℝ)) := min_le_right _ _
    have hRposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
    have hmul : (8 : ℝ) * (R : ℝ) * ((P.parts.offDiag.filter fun p => ¬GU.IsUniform ε_in p.1 p.2).card : ℝ)
        ≤ (P.parts.card : ℝ) * (P.parts.card : ℝ) := by
      have h2R : ((P.parts.card * (P.parts.card - 1) : ℕ) : ℝ) ≤ (P.parts.card : ℝ) * (P.parts.card : ℝ) := by
        exact_mod_cast h2
      have h4 : (8 : ℝ) * (R : ℝ) * ε_in ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 8 * (R : ℝ) by positivity)
        have heq : (8 : ℝ) * (R : ℝ) * (1 / (8 * (R : ℝ))) = 1 := by field_simp
        linarith
      nlinarith
    exact_mod_cast hmul
  obtain ⟨K0, hK0P, hK0c, hK0unif⟩ := exists_dense_clique P.parts (fun A B => GU.IsUniform ε_in A B)
    (fun _ _ h => h.symm) R hR_pos hparts_ge hbad_bound
  -- Color pairs of K0 by density bucket `min q ⌊q * d(A, B)⌋ ∈ Fin (q + 1)`
  let col : Finset U → Finset U → Fin (q + 1) := fun A B =>
    ⟨min q (Nat.floor ((q : ℝ) * pairDensity GU A B)), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hcol_sym : ∀ A B, col A B = col B A := fun A B => by
    ext; dsimp [col]; rw [pairDensity_comm]
  obtain ⟨c0, K1, hK1K0, hK1c, hK1col⟩ := ramseyMulti_exists (q + 1) r (by omega) K0 col hcol_sym
    (by rw [hK0c]; exact le_max_right _ _)
  let K : Finset (Finset V) := K1.image emb
  let d₀ : ℝ := min 1 ((c0.val : ℝ) / (q : ℝ))
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hd0_nn : 0 ≤ d₀ := le_min zero_le_one (by positivity)
  have hd0_le : d₀ ≤ 1 := min_le_left _ _
  have hKcard : K.card = r := by rw [Finset.card_image_of_injective _ hemb_inj, hK1c]
  have hKdisj : (K : Set (Finset V)).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    obtain ⟨A, hAK1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨B, hBK1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    have hAB : A ≠ B := fun heq => hXY (congrArg emb heq)
    have hdisjAB : Disjoint A B := P.supIndep.pairwiseDisjoint (hK0P (hK1K0 hAK1)) (hK0P (hK1K0 hBK1)) hAB
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hvA
    obtain ⟨b, hbB, heq⟩ := Finset.mem_image.mp hvB
    have hab : a = b := Subtype.ext heq.symm
    subst hab
    exact Finset.disjoint_left.mp hdisjAB haA hbB
  have hKne : ∀ X ∈ K, X.Nonempty := by
    intro X hX
    obtain ⟨A, hAK1, rfl⟩ := Finset.mem_image.mp hX
    exact (P.nonempty_of_mem_parts (hK0P (hK1K0 hAK1))).image Subtype.val
  have hKeq : ∀ X ∈ K, ∀ Y ∈ K, X.card ≤ Y.card + 1 := by
    intro X hX Y hY
    obtain ⟨A, hAK1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hBK1, rfl⟩ := Finset.mem_image.mp hY
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
    exact hPeq (hK0P (hK1K0 hAK1)) (hK0P (hK1K0 hBK1))
  have hKreg : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y →
      isEpsRegular G ε_in X Y ∧ |pairDensity G X Y - d₀| ≤ 1 / (q : ℝ) := by
    intro X hX Y hY hXY
    obtain ⟨A, hAK1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hBK1, rfl⟩ := Finset.mem_image.mp hY
    have hAB : A ≠ B := fun heq => hXY (congrArg emb heq)
    have hAne := P.nonempty_of_mem_parts (hK0P (hK1K0 hAK1))
    have hBne := P.nonempty_of_mem_parts (hK0P (hK1K0 hBK1))
    refine ⟨hreg_emb A B hAne hBne (hK0unif A (hK1K0 hAK1) B (hK1K0 hBK1) hAB), ?_⟩
    rw [hdens_emb A B]
    have hcol_eq : min q (Nat.floor ((q : ℝ) * pairDensity GU A B)) = c0.val :=
      congrArg Fin.val (hK1col A hAK1 B hBK1 hAB)
    set d := pairDensity GU A B
    have hd0' : 0 ≤ d := pairDensity_nonneg GU A B
    have hd1' : d ≤ 1 := pairDensity_le_one GU A B
    have hqd_le : (q : ℝ) * d ≤ (q : ℝ) := by nlinarith
    have hfloor_le : Nat.floor ((q : ℝ) * d) ≤ q := Nat.floor_le_of_le (by linarith)
    have hc0_eq : Nat.floor ((q : ℝ) * d) = c0.val := by
      rw [← hcol_eq, Nat.min_eq_right hfloor_le]
    have hc0_le_q : c0.val ≤ q := hc0_eq ▸ hfloor_le
    have hd0_eq : d₀ = (c0.val : ℝ) / (q : ℝ) := by
      dsimp [d₀]
      rw [min_eq_right]
      rw [div_le_one hqposR]
      exact_mod_cast hc0_le_q
    rw [hd0_eq]
    have hfl1 : (c0.val : ℝ) ≤ (q : ℝ) * d := by
      rw [← hc0_eq]; exact Nat.floor_le (by positivity)
    have hfl2 : (q : ℝ) * d < (c0.val : ℝ) + 1 := by
      rw [← hc0_eq]; exact Nat.lt_floor_add_one _
    rw [abs_le]
    have h1 : (c0.val : ℝ) / (q : ℝ) ≤ d := (div_le_iff₀ hqposR).mpr (by linarith)
    have h2 : d - (c0.val : ℝ) / (q : ℝ) ≤ 1 / (q : ℝ) := by
      have : (q : ℝ) * (d - (c0.val : ℝ) / (q : ℝ)) ≤ 1 := by
        have : (q : ℝ) * ((c0.val : ℝ) / (q : ℝ)) = (c0.val : ℝ) := by field_simp
        linarith
      have := (le_div_iff₀' hqposR).mpr this
      linarith
    constructor <;> linarith
  have h1q_le : 1 / (q : ℝ) ≤ ε / 8 := by
    have : 8 ≤ ε * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_ge hε0.le
      have heq : ε * (8 / ε) = 8 := by field_simp
      linarith
    rw [div_le_div_iff₀ hqposR (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hW_reg : isEpsRegular G ε (K.biUnion id) (K.biUnion id) :=
    self_regular_of_monochromatic_union G ε ε_in d₀ (1 / (q : ℝ)) hε0 hε1 hεin0 (min_le_left _ _)
      hd0_nn hd0_le (by positivity) h1q_le K (by rw [hKcard]; exact hr_ge) hKdisj hKne hKeq hKreg
  refine ⟨K.biUnion id, ?_, hW_reg, ?_⟩
  · intro v hv
    obtain ⟨X, hXK, hvX⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hXK
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hvX
    exact a.2
  · -- Size lower bound: each part of P has size ≥ ⌊|U| / |P.parts|⌋ ≥ |U| / (2 T), and |K| = r ≥ 1!
    have hW_card : (K.biUnion id).card = ∑ X ∈ K, X.card := Finset.card_biUnion hKdisj
    obtain ⟨X0, hX0K⟩ := Finset.card_pos.mp (by rw [hKcard]; omega : 0 < K.card)
    obtain ⟨A0, hA0K1, rfl⟩ := Finset.mem_image.mp hX0K
    have hA0_avg : Fintype.card U / P.parts.card ≤ A0.card := by
      have h := hPeq.average_le_card_part (hK0P (hK1K0 hA0K1))
      simpa [Finset.card_univ] using h
    have hU_div : U.card ≤ 2 * T * (U.card / P.parts.card) := by
      have hPpos : 0 < P.parts.card := by omega
      have h1 : P.parts.card * (U.card / P.parts.card) + P.parts.card > U.card := by
        have := Nat.div_add_mod U.card P.parts.card
        have := Nat.mod_lt U.card hPpos
        omega
      have hq_ge1 : 1 ≤ U.card / P.parts.card := by
        have hN0_ge : 2 * T ≤ U.card := (le_max_right l_in (2 * T)).trans hUN
        exact Nat.div_pos (by omega) hPpos
      have h2 : U.card ≤ 2 * P.parts.card * (U.card / P.parts.card) := by
        have hmul1 : P.parts.card ≤ P.parts.card * (U.card / P.parts.card) :=
          Nat.le_mul_of_pos_right _ hq_ge1
        have hmul2 : 2 * P.parts.card * (U.card / P.parts.card) =
            P.parts.card * (U.card / P.parts.card) + P.parts.card * (U.card / P.parts.card) := by ring
        omega
      have h3 : 2 * P.parts.card * (U.card / P.parts.card) ≤ 2 * T * (U.card / P.parts.card) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hPT)
      exact h2.trans h3
    have hX0_ge : U.card / P.parts.card ≤ (emb A0).card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      rw [Fintype.card_coe] at hA0_avg
      exact hA0_avg
    have hW_ge : (emb A0).card ≤ (K.biUnion id).card := by
      rw [hW_card]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hX0K
    have hnat : U.card ≤ 2 * T * (K.biUnion id).card :=
      hU_div.trans (Nat.mul_le_mul_left _ (hX0_ge.trans hW_ge))
    have hreal : (U.card : ℝ) ≤ (2 * (T : ℝ)) * ((K.biUnion id).card : ℝ) := by exact_mod_cast hnat
    dsimp [γ]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith

theorem prove_claim_5 : claim_5 := by
  intro ε hε0 hε1 m₀
  obtain ⟨γ, N₀, hγ0, hγ1, hself⟩ := exists_self_regular_subset ε hε0 hε1
  let ε_out : ℝ := min (ε / 2) (γ * ε / 2)
  have hεout0 : 0 < ε_out := lt_min (by positivity) (by positivity)
  have hεout_lt_γ : ε_out < γ := by
    have h1 : ε_out ≤ γ * ε / 2 := min_le_right _ _
    nlinarith
  have hεout_le_ε : ε_out ≤ ε := le_trans (min_le_left _ _) (by linarith)
  have hεout_div_γ : ε_out / γ ≤ ε := by
    rw [div_le_iff₀ hγ0]
    have h1 : ε_out ≤ γ * ε / 2 := min_le_right _ _
    nlinarith
  have h2εout_le_ε : 2 * ε_out ≤ ε := by
    have h1 : ε_out ≤ ε / 2 := min_le_left _ _
    linarith
  let m₁ : ℕ := max 1 m₀
  let M_out : ℕ := SzemerediRegularity.bound ε_out m₁
  let M : ℕ := max M_out (N₀ * M_out + M_out)
  refine ⟨M, fun V _ _ G hVm0 => ?_⟩
  classical
  -- Small graph case: |V| ≤ M -> singleton partition (works even for |V| = 0!)
  by_cases hsmall : Fintype.card V ≤ M
  · let e := Fintype.equivFin V
    let P : Fin (Fintype.card V) → Finset V := fun i => {e.symm i}
    refine ⟨Fintype.card V, P, P, hVm0, hsmall, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      exact Finset.disjoint_singleton.mpr (fun heq => hij (e.symm.injective heq))
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_singleton, iff_true]
      exact ⟨e x, by simp⟩
    · intro i j; simp [P]
    · intro i
      refine ⟨Finset.Subset.rfl, hε0, Finset.singleton_nonempty _, Finset.singleton_nonempty _,
        fun X hX Y hY hXc hYc => ?_⟩
      have hXne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
        (lt_of_lt_of_le (by simp [P]; exact hε0) hXc))
      have hYne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
        (lt_of_lt_of_le (by simp [P]; exact hε0) hYc))
      have hXeq : X = P i := Finset.eq_of_subset_of_card_le hX (by simp [P]; exact hXne)
      have hYeq : Y = P i := Finset.eq_of_subset_of_card_le hY (by simp [P]; exact hYne)
      rw [hXeq, hYeq, sub_self, abs_zero]
      exact hε0.le
    · have hemp : ((Finset.univ : Finset (Fin (Fintype.card V))).offDiag.filter fun p =>
          ¬(isEpsRegular G ε (P p.1) (P p.2) ∧ isEpsRegular G ε (P p.1) (P p.2) ∧
            isEpsRegular G ε (P p.1) (P p.2) ∧
            |pairDensity G (P p.1) (P p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε ∧
            |pairDensity G (P p.1) (P p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _
        push Not
        have hsing : ∀ a b : Fin (Fintype.card V), isEpsRegular G ε (P a) (P b) := fun a b =>
          ⟨hε0, Finset.singleton_nonempty _, Finset.singleton_nonempty _, fun X hX Y hY hXc hYc => by
            have hXne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
              (lt_of_lt_of_le (by simp [P]; exact hε0) hXc))
            have hYne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
              (lt_of_lt_of_le (by simp [P]; exact hε0) hYc))
            have hXeq : X = P a := Finset.eq_of_subset_of_card_le hX (by simp [P]; exact hXne)
            have hYeq : Y = P b := Finset.eq_of_subset_of_card_le hY (by simp [P]; exact hYne)
            rw [hXeq, hYeq, sub_self, abs_zero]
            exact hε0.le⟩
        refine ⟨hsing p.1 p.2, hsing p.1 p.2, hsing p.1 p.2,
          by simp [hε0.le], by simp [hε0.le]⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Large graph case: M < |V| -> outer szemeredi_regularity + inner exists_self_regular_subset + Fact 2!
  have hVm1 : m₁ ≤ Fintype.card V := by
    have : m₁ ≤ M_out := SzemerediRegularity.le_bound ε_out m₁
    omega
  obtain ⟨Q, hQeq, hQm1, hQMout, hQunif⟩ := szemeredi_regularity G hεout0 hVm1
  set m := Q.parts.card
  let e := Q.parts.equivFin
  let P : Fin m → Finset V := fun i => (e.symm i).1
  have hP_mem : ∀ i : Fin m, P i ∈ Q.parts := fun i => (e.symm i).2
  have hP_inj : Function.Injective P := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hP_eq : isEquitablePartition m P := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact Q.supIndep.pairwiseDisjoint (hP_mem i) (hP_mem j) (fun heq => hij (hP_inj heq))
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      obtain ⟨A, hAQ, hvA⟩ := Q.exists_mem (Finset.mem_univ v)
      refine ⟨e ⟨A, hAQ⟩, ?_⟩
      simpa [P] using hvA
    · intro i j
      exact hQeq (hP_mem i) (hP_mem j)
  -- Every part P i has size ≥ N₀ (since |V| > M ≥ N₀ * M_out + M_out ≥ N₀ * m + m)
  have hP_size : ∀ i : Fin m, N₀ ≤ (P i).card := by
    intro i
    have havg : Fintype.card V / m ≤ (P i).card := by
      have := hQeq.average_le_card_part (hP_mem i)
      simpa [Finset.card_univ] using this
    have hmpos : 0 < m := by omega
    have hdiv : N₀ ≤ Fintype.card V / m := by
      rw [Nat.le_div_iff_mul_le hmpos]
      have h1 : N₀ * m ≤ N₀ * M_out := Nat.mul_le_mul_left N₀ hQMout
      have h2 : N₀ * M_out + M_out ≤ M := le_max_right _ _
      omega
    exact hdiv.trans havg
  -- Choose self-regular subset W i ⊆ P i with |W i| ≥ γ |P i| for each i : Fin m
  have hW_ex : ∀ i : Fin m, ∃ W ⊆ P i, isEpsRegular G ε W W ∧ γ * ((P i).card : ℝ) ≤ (W.card : ℝ) :=
    fun i => hself V G (P i) (hP_size i)
  choose W hWsub hWreg hWsize using hW_ex
  refine ⟨m, P, W, by omega, hQMout.trans (le_max_left _ _), hP_eq, fun i => ⟨hWsub i, hWreg i⟩, ?_⟩
  -- Every ε_out-uniform pair (P i, P j) satisfies all 5 conclusion conditions by Fact 2 (prove_claim_4)!
  have hgood_of_unif : ∀ p : Fin m × Fin m, p ∈ (Finset.univ : Finset (Fin m)).offDiag →
      G.IsUniform ε_out (P p.1) (P p.2) →
      isEpsRegular G ε (P p.1) (P p.2) ∧
      isEpsRegular G ε (W p.1) (P p.2) ∧
      isEpsRegular G ε (W p.1) (W p.2) ∧
      |pairDensity G (W p.1) (P p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε ∧
      |pairDensity G (W p.1) (W p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε := by
    intro p _ hunif
    have hne1 : (P p.1).Nonempty := Q.nonempty_of_mem_parts (hP_mem p.1)
    have hne2 : (P p.2).Nonempty := Q.nonempty_of_mem_parts (hP_mem p.2)
    have hreg_out : isEpsRegular G ε_out (P p.1) (P p.2) :=
      isEpsRegular_of_isUniform G hεout0 hne1 hne2 hunif
    have hmono : ∀ {A B : Finset V} {ε₁ : ℝ}, ε₁ ≤ ε → isEpsRegular G ε₁ A B → isEpsRegular G ε A B := by
      intro A B ε₁ hle ⟨h1, hA, hB, hr⟩
      refine ⟨hε0, hA, hB, fun X hX Y hY hXc hYc => ?_⟩
      exact (hr X hX Y hY (le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hXc)
        (le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hYc)).trans hle
    have hWP := prove_claim_4 V G ε_out γ (P p.1) (P p.2) (W p.1) (P p.2)
      hreg_out hεout_lt_γ (hWsub p.1) Finset.Subset.rfl (hWsize p.1) (by nlinarith)
    have hWW := prove_claim_4 V G ε_out γ (P p.1) (P p.2) (W p.1) (W p.2)
      hreg_out hεout_lt_γ (hWsub p.1) (hWsub p.2) (hWsize p.1) (hWsize p.2)
    have hmax_le : max (ε_out / γ) (2 * ε_out) ≤ ε := max_le hεout_div_γ h2εout_le_ε
    refine ⟨hmono hεout_le_ε hreg_out, hmono hmax_le hWP.1, hmono hmax_le hWW.1, ?_, ?_⟩
    · rw [abs_sub_comm]; exact hWP.2.trans hεout_le_ε
    · rw [abs_sub_comm]; exact hWW.2.trans hεout_le_ε
  -- Bound the bad pairs by Q.nonUniforms G ε_out ≤ m * (m - 1) * ε_out ≤ ε * m^2!
  have hbad_le : ((Finset.univ : Finset (Fin m)).offDiag.filter fun p =>
      ¬(isEpsRegular G ε (P p.1) (P p.2) ∧
        isEpsRegular G ε (W p.1) (P p.2) ∧
        isEpsRegular G ε (W p.1) (W p.2) ∧
        |pairDensity G (W p.1) (P p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε ∧
        |pairDensity G (W p.1) (W p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε)).card
      ≤ (Q.nonUniforms G ε_out).card := by
    refine Finset.card_le_card_of_injOn (fun p => (P p.1, P p.2)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      have hnotunif : ¬G.IsUniform ε_out (P p.1) (P p.2) := fun hu => hp.2 (hgood_of_unif p hp.1 hu)
      simp only [Finset.mem_coe, Finpartition.nonUniforms, Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hP_mem p.1, hP_mem p.2, fun heq => (Finset.mem_offDiag.mp hp.1).2.2 (hP_inj heq)⟩, hnotunif⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hP_inj heq.1) (hP_inj heq.2)
  have hbadR : (((Finset.univ : Finset (Fin m)).offDiag.filter fun p =>
      ¬(isEpsRegular G ε (P p.1) (P p.2) ∧
        isEpsRegular G ε (W p.1) (P p.2) ∧
        isEpsRegular G ε (W p.1) (W p.2) ∧
        |pairDensity G (W p.1) (P p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε ∧
        |pairDensity G (W p.1) (W p.2) - pairDensity G (P p.1) (P p.2)| ≤ ε)).card : ℝ)
      ≤ ((Q.nonUniforms G ε_out).card : ℝ) := by exact_mod_cast hbad_le
  have hQunifR : ((Q.nonUniforms G ε_out).card : ℝ) ≤ (m * (m - 1) : ℕ) * ε_out := hQunif
  have hm_sq : ((m * (m - 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
    have : ((m * (m - 1) : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast this
    linarith [sq (m : ℝ)]
  nlinarith

end Audit.A3465
