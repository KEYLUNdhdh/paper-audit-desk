import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3777

/-! Cells are Fin m × Fin n (row i, column j; 0-indexed, the paper uses 1-indexed [m] × [n]).
A 1-edge is a cell. A 2-edge (i,j;k,l) is an unordered pair of cells s((i,j),(k,l)). -/

/-- Classical C4-cycle formed by 1-edges: two distinct rows and two distinct columns
whose four cells are all in E₁. -/
def hasC4 {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) : Prop :=
  ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
    i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    (i₁, j₁) ∈ E₁ ∧ (i₁, j₂) ∈ E₁ ∧ (i₂, j₁) ∈ E₁ ∧ (i₂, j₂) ∈ E₁

/-- Augmented bipartite graph (Section 2): E₁ is C4-free, a 2-edge never has i = k and
j = l, and the simplicity condition (S): no 2-edge overlaps with a 1-edge or another 2-edge
on a cell. -/
def isAugGraph {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))) : Prop :=
  ¬ hasC4 E₁ ∧
  (∀ e ∈ E₂, ¬ e.IsDiag) ∧
  (∀ e ∈ E₂, ∀ c ∈ e, c ∉ E₁) ∧
  (∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → ∀ c, c ∈ e₁ → c ∉ e₂)

/-- Generalized C4-cycle (Definition 2.1). A cell is occupied if it is in E₁ or is a half
of some 2-edge in E₂. Conditions 1, 2, 3 of Definition 2.1. -/
def hasGenC4 {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))) : Prop :=
  let occupied : Fin m × Fin n → Prop := fun c => c ∈ E₁ ∨ ∃ e ∈ E₂, c ∈ e
  hasC4 E₁ ∨
  (∃ (i k : Fin m) (j l : Fin n),
    i ≠ k ∧ j ≠ l ∧ s((i, j), (k, l)) ∈ E₂ ∧
    occupied (i, l) ∧ occupied (k, j)) ∨
  (∃ (i p k : Fin m) (j q l : Fin n),
    s((i, j), (p, q)) ∈ E₂ ∧
    k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
    occupied (k, l) ∧ occupied (k, j) ∧ occupied (k, q) ∧
    occupied (i, l) ∧ occupied (p, l) ∧
    (i ≠ p ∧ j ≠ q →
      ([(k, l), (k, j), (k, q), (i, l), (p, l)] : List (Fin m × Fin n)).Nodup))

/-- Limited augmented Zarankiewicz number z_L(m,n) (Definition 2.1): the maximum of
|E₁| + |E₂| over augmented bipartite graphs with |E₁| = z(m,n) and no generalized C4-cycle.
z(m,n) is Mathlib's SimpleGraph.zarankiewicz m n 2 2 (max edges of a K_{2,2}-free
bipartite graph with parts of sizes m and n). -/
noncomputable def zL (m n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
    isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m n 2 2 ∧
    ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k }

/-- Augmented Zarankiewicz number z_A(m,n) (Definition 2.1): the maximum of |E₁| + |E₂|
over augmented bipartite graphs with no generalized C4-cycle. -/
noncomputable def zA (m n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
    isAugGraph E₁ E₂ ∧ ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k }

/-- The monomial x_i y_j of a cell (i, j), in variables x_i = X (inl i), y_j = X (inr j). -/
noncomputable def cellMon {m n : ℕ} (c : Fin m × Fin n) : MvPolynomial (Fin m ⊕ Fin n) ℝ :=
  MvPolynomial.X (Sum.inl c.1) * MvPolynomial.X (Sum.inr c.2)

/-- The square (x_i y_j + x_k y_l)^2 of a 2-edge (i,j;k,l). -/
noncomputable def twoEdgeSq {m n : ℕ} (e : Sym2 (Fin m × Fin n)) :
    MvPolynomial (Fin m ⊕ Fin n) ℝ :=
  Sym2.lift ⟨fun c d => (cellMon c + cellMon d) ^ 2, fun c d => by dsimp only; rw [add_comm]⟩ e

/-- Doubly simple biquadratic form P_G of equation (e7):
∑_{(i,j) ∈ E₁} x_i^2 y_j^2 + ∑_{(i,j;k,l) ∈ E₂} (x_i y_j + x_k y_l)^2. -/
noncomputable def PG {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))) :
    MvPolynomial (Fin m ⊕ Fin n) ℝ :=
  ∑ c ∈ E₁, cellMon c ^ 2 + ∑ e ∈ E₂, twoEdgeSq e

/-- The m × n real bilinear form ∑_{i,j} a_{ij} x_i y_j. -/
noncomputable def bilin {m n : ℕ} (a : Fin m → Fin n → ℝ) : MvPolynomial (Fin m ⊕ Fin n) ℝ :=
  ∑ i, ∑ j, MvPolynomial.C (a i j) * cellMon (i, j)

/-- P is a sum of r squares of m × n bilinear forms. -/
def IsSumOfSquaresOfBilin {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ a : Fin r → Fin m → Fin n → ℝ, P = ∑ p, (bilin (a p)) ^ 2

/-- SOS rank sos(P): the smallest r such that P is a sum of r squares of bilinear forms. -/
noncomputable def sosRank {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) ℝ) : ℕ :=
  sInf { r : ℕ | IsSumOfSquaresOfBilin P r }

/-- BSR(m,n): the maximum SOS rank of m × n SOS biquadratic forms. -/
noncomputable def BSR (m n : ℕ) : ℕ :=
  sSup { r : ℕ | ∃ P : MvPolynomial (Fin m ⊕ Fin n) ℝ,
    (∃ s, IsSumOfSquaresOfBilin P s) ∧ sosRank P = r }

/-- Theorem 2.3. -/
def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
      isAugGraph E₁ E₂ → ¬ hasGenC4 E₁ E₂ →
        sosRank (PG E₁ E₂) = E₁.card + E₂.card

/-- Theorem 2.4. -/
def claim_2 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    zA m n ≤ BSR m n ∧ zL m n ≤ zA m n ∧ SimpleGraph.zarankiewicz m n 2 2 ≤ zL m n

/-- Theorem 3.1. -/
def claim_3 : Prop :=
  (∀ m : ℕ, 2 ≤ m → zL m 2 = m + 1) ∧ zL 3 3 = 6 ∧ zL 4 3 = 8

/-- Theorem 4.1. -/
def claim_4 : Prop := zL 4 4 = 10

/-- Theorem 5.1. -/
def claim_5 : Prop := 9 ≤ zL 5 3

/-- Theorem 6.1. -/
def claim_6 : Prop := 12 ≤ zL 5 4

/-- Theorem 7.1. -/
def claim_7 : Prop := 14 ≤ zL 5 5

/-- Remark after Theorem 6.1: without degenerate 2-edges, the maximum of |E₁| + |E₂| for a
limited augmented 5 × 4 bipartite graph with no generalized C4-cycle only can reach 11. -/
def claim_8 : Prop :=
  (∃ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = 11) ∧
  (∀ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      isAugGraph E₁ E₂ → E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 →
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) →
      ¬ hasGenC4 E₁ E₂ → E₁.card + E₂.card ≤ 11)
open Finset

lemma thm3_1_aux1 {m n : ℕ} (x : ℕ) :
    SimpleGraph.zarankiewicz m n 2 2 ≤ x ↔
      ∀ E₁ : Finset (Fin m × Fin n), ¬ hasC4 E₁ → E₁.card ≤ x := by
  classical
  rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin 2) (Fintype.card_fin 2) x]
  constructor
  · intro h E₁ hnotC4
    let G : SimpleGraph (Fin m ⊕ Fin n) :=
      { Adj := fun u v => match u, v with
          | Sum.inl i, Sum.inr j => (i, j) ∈ E₁
          | Sum.inr j, Sum.inl i => (i, j) ∈ E₁
          | _, _ => False
        symm := ⟨fun u v huv => by
          cases u <;> cases v <;> exact huv⟩
        loopless := ⟨fun u hu => by
          cases u <;> exact hu⟩ }
    have hle : G ≤ completeBipartiteGraph (Fin m) (Fin n) := by
      intro u v huv
      cases u <;> cases v
      · exact False.elim huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim huv
    have hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G := by
      rintro ⟨f⟩
      have h00 : G.Adj (f (Sum.inl 0)) (f (Sum.inr 0)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h01 : G.Adj (f (Sum.inl 0)) (f (Sum.inr 1)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h10 : G.Adj (f (Sum.inl 1)) (f (Sum.inr 0)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h11 : G.Adj (f (Sum.inl 1)) (f (Sum.inr 1)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      cases hf00 : f (Sum.inl 0) with
      | inl i₁ =>
        cases hfr0 : f (Sum.inr 0) with
        | inl _ => rw [hf00, hfr0] at h00; exact False.elim h00
        | inr j₁ =>
          cases hfr1 : f (Sum.inr 1) with
          | inl _ => rw [hf00, hfr1] at h01; exact False.elim h01
          | inr j₂ =>
            cases hfl1 : f (Sum.inl 1) with
            | inr _ => rw [hfl1, hfr0] at h10; exact False.elim h10
            | inl i₂ =>
              rw [hf00, hfr0] at h00
              rw [hf00, hfr1] at h01
              rw [hfl1, hfr0] at h10
              rw [hfl1, hfr1] at h11
              have hi : i₁ ≠ i₂ := by
                intro heq
                have := f.injective' (hf00.trans ((congrArg Sum.inl heq).trans hfl1.symm))
                exact absurd this (by decide)
              have hj : j₁ ≠ j₂ := by
                intro heq
                have := f.injective' (hfr0.trans ((congrArg Sum.inr heq).trans hfr1.symm))
                exact absurd this (by decide)
              exact hnotC4 ⟨i₁, i₂, j₁, j₂, hi, hj, h00, h01, h10, h11⟩
      | inr j₁ =>
        cases hfr0 : f (Sum.inr 0) with
        | inr _ => rw [hf00, hfr0] at h00; exact False.elim h00
        | inl i₁ =>
          cases hfr1 : f (Sum.inr 1) with
          | inr _ => rw [hf00, hfr1] at h01; exact False.elim h01
          | inl i₂ =>
            cases hfl1 : f (Sum.inl 1) with
            | inl _ => rw [hfl1, hfr0] at h10; exact False.elim h10
            | inr j₂ =>
              rw [hf00, hfr0] at h00
              rw [hf00, hfr1] at h01
              rw [hfl1, hfr0] at h10
              rw [hfl1, hfr1] at h11
              have hi : i₁ ≠ i₂ := by
                intro heq
                have := f.injective' (hfr0.trans ((congrArg Sum.inl heq).trans hfr1.symm))
                exact absurd this (by decide)
              have hj : j₁ ≠ j₂ := by
                intro heq
                have := f.injective' (hf00.trans ((congrArg Sum.inr heq).trans hfl1.symm))
                exact absurd this (by decide)
              exact hnotC4 ⟨i₁, i₂, j₁, j₂, hi, hj, h00, h10, h01, h11⟩
    have hcard : E₁.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hp
      · intro p₁ _ p₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact absurd h1 (by simp)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          cases u with
          | inl i =>
            cases v with
            | inl _ => exact False.elim he
            | inr j => exact ⟨(i, j), he, rfl⟩
          | inr j =>
            cases v with
            | inl i => exact ⟨(i, j), he, Sym2.eq_swap⟩
            | inr _ => exact False.elim he
    rw [hcard]
    exact h hle hfree
  · intro h G _ hle hfree
    let E₁ : Finset (Fin m × Fin n) :=
      Finset.univ.filter (fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2))
    have hnotC4 : ¬ hasC4 E₁ := by
      rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h12 h21 h22
      let ffun : Fin 2 ⊕ Fin 2 → Fin m ⊕ Fin n :=
        Sum.map (fun a : Fin 2 => if a = 0 then i₁ else i₂)
                (fun b : Fin 2 => if b = 0 then j₁ else j₂)
      have hinj : Function.Injective ffun := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            simp only [ffun, Sum.map_inl, Sum.inl.injEq] at huv
            fin_cases a <;> fin_cases b <;> simp_all
          | inr b => simp [ffun] at huv
        | inr a =>
          cases v with
          | inl b => simp [ffun] at huv
          | inr b =>
            simp only [ffun, Sum.map_inr, Sum.inr.injEq] at huv
            fin_cases a <;> fin_cases b <;> simp_all
      have hrel : ∀ {u v}, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v →
          G.Adj (ffun u) (ffun v) := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b => simp [completeBipartiteGraph] at huv
          | inr b =>
            simp only [ffun, Sum.map_inl, Sum.map_inr]
            fin_cases a <;> fin_cases b <;> simp_all
        | inr a =>
          cases v with
          | inl b =>
            simp only [ffun, Sum.map_inl, Sum.map_inr]
            fin_cases a <;> fin_cases b <;> exact G.symm.symm _ _ (by simp_all)
          | inr b => simp [completeBipartiteGraph] at huv
      exact hfree ⟨⟨⟨ffun, hrel⟩, hinj⟩⟩
    have hcard : G.edgeFinset.card = E₁.card := by
      symm
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hp
      · intro p₁ _ p₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact absurd h1 (by simp)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have hbip := hle he
          cases u with
          | inl i =>
            cases v with
            | inl _ => simp [completeBipartiteGraph] at hbip
            | inr j =>
              refine ⟨(i, j), ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
          | inr j =>
            cases v with
            | inl i =>
              refine ⟨(i, j), ?_, Sym2.eq_swap⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.symm.symm _ _ he⟩
            | inr _ => simp [completeBipartiteGraph] at hbip
    rw [hcard]
    exact h E₁ hnotC4

lemma thm3_1_aux2 {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (h : ¬ hasC4 E₁) :
    ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card.choose 2 ≤ n.choose 2 := by
  let row : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => (i, j) ∈ E₁)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun i => (row i).powersetCard 2) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    rcases Finset.card_eq_two.mp hs₁.2 with ⟨j₁, j₂, hjne, rfl⟩
    have h11 : (i₁, j₁) ∈ E₁ := (Finset.mem_filter.mp (hs₁.1 (by simp))).2
    have h12 : (i₁, j₂) ∈ E₁ := (Finset.mem_filter.mp (hs₁.1 (by simp))).2
    have h21 : (i₂, j₁) ∈ E₁ := (Finset.mem_filter.mp (hs₂.1 (by simp))).2
    have h22 : (i₂, j₂) ∈ E₁ := (Finset.mem_filter.mp (hs₂.1 (by simp))).2
    exact h ⟨i₁, i₂, j₁, j₂, hne, hjne, h11, h12, h21, h22⟩
  calc ∑ i : Fin m, (row i).card.choose 2
      = ∑ i : Fin m, ((row i).powersetCard 2).card := by
          simp_rw [Finset.card_powersetCard]
    _ = (Finset.univ.biUnion (fun i : Fin m => (row i).powersetCard 2)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
          apply Finset.card_le_card
          intro s hs
          rw [Finset.mem_biUnion] at hs
          rcases hs with ⟨i, _, hi⟩
          rw [Finset.mem_powersetCard] at hi ⊢
          exact ⟨Finset.subset_univ _, hi.2⟩
    _ = n.choose 2 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma thm3_1_aux3 {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (h : ¬ hasC4 E₁) :
    E₁.card = ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card ∧
    E₁.card ≤ n.choose 2 + m ∧
    (E₁.card = n.choose 2 + m →
      ∀ i : Fin m,
        (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card = 1 ∨
        (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card = 2) := by
  let row : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => (i, j) ∈ E₁)
  have hcard : E₁.card = ∑ i : Fin m, (row i).card := by
    have h1 : E₁ = Finset.univ.biUnion (fun i : Fin m => (row i).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp [row]
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ =>
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, _, rfl⟩
      rcases hp₂ with ⟨j₂, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hterm : ∀ d : ℕ, d ≤ d.choose 2 + 1 := by
    intro d
    rcases d with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have hch : (k + 3).choose 2 = (k + 3) * (k + 2) / 2 := by
        rw [Nat.choose_two_right]
        rfl
      have hmul : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
      change k + 3 ≤ (k + 3).choose 2 + 1
      omega
  have hterm_eq : ∀ d : ℕ, d = d.choose 2 + 1 → d = 1 ∨ d = 2 := by
    intro d hd
    rcases d with _ | _ | _ | k
    · simp at hd
    · left; rfl
    · right; rfl
    · have hch : (k + 3).choose 2 = (k + 3) * (k + 2) / 2 := by
        rw [Nat.choose_two_right]
        rfl
      have hmul : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
      change k + 3 = (k + 3).choose 2 + 1 at hd
      omega
  have hchoose : ∑ i : Fin m, (row i).card.choose 2 ≤ n.choose 2 :=
    thm3_1_aux2 E₁ h
  have hsum_le : ∑ i : Fin m, (row i).card ≤ ∑ i : Fin m, ((row i).card.choose 2 + 1) :=
    Finset.sum_le_sum (fun i _ => hterm (row i).card)
  have hsum_rhs : ∑ i : Fin m, ((row i).card.choose 2 + 1) =
      (∑ i : Fin m, (row i).card.choose 2) + m := by
    rw [Finset.sum_add_distrib]
    simp
  refine ⟨hcard, by omega, ?_⟩
  intro heq i
  have hsum_eq : ∑ j : Fin m, (row j).card = ∑ j : Fin m, ((row j).card.choose 2 + 1) := by omega
  have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => hterm (row j).card)).mp hsum_eq
  exact hterm_eq (row i).card (hall i (Finset.mem_univ i))

lemma thm3_1_aux4 :
    (∀ m : ℕ, 1 ≤ m → SimpleGraph.zarankiewicz m 2 2 2 = m + 1) ∧
    SimpleGraph.zarankiewicz 3 3 2 2 = 6 ∧
    SimpleGraph.zarankiewicz 4 3 2 2 = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    apply le_antisymm
    · rw [thm3_1_aux1]
      intro E₁ h
      have := (thm3_1_aux3 E₁ h).2.1
      norm_num at this
      omega
    · let z0 : Fin m := ⟨0, by omega⟩
      let E₁ : Finset (Fin m × Fin 2) :=
        insert (z0, 1) (Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))))
      have hnotmem : (z0, (1 : Fin 2)) ∉ Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))) := by
        simp
      have hcard : E₁.card = m + 1 := by
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact (Prod.mk.inj hab).1
      have hnotC4 : ¬ hasC4 E₁ := by
        rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
        fin_cases j₁ <;> fin_cases j₂
        · exact hj rfl
        · simp [E₁] at h12 h22
          exact hi (h12.trans h22.symm)
        · simp [E₁] at h11 h21
          exact hi (h11.trans h21.symm)
        · exact hj rfl
      rw [← hcard]
      exact (thm3_1_aux1 _).mp le_rfl E₁ hnotC4
  · apply le_antisymm
    · rw [thm3_1_aux1]
      intro E₁ h
      have := (thm3_1_aux3 E₁ h).2.1
      norm_num at this
      exact this
    · let E₁ : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      have hcard : E₁.card = 6 := by dsimp only [E₁]; decide
      have hnotC4 : ¬ hasC4 E₁ := by
        dsimp only [E₁, hasC4]
        decide
      rw [← hcard]
      exact (thm3_1_aux1 _).mp le_rfl E₁ hnotC4
  · apply le_antisymm
    · rw [thm3_1_aux1]
      intro E₁ h
      have := (thm3_1_aux3 E₁ h).2.1
      norm_num at this
      exact this
    · let E₁ : Finset (Fin 4 × Fin 3) :=
        {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2), (3, 1), (3, 2)}
      have hcard : E₁.card = 7 := by dsimp only [E₁]; decide
      have hnotC4 : ¬ hasC4 E₁ := by
        dsimp only [E₁, hasC4]
        decide
      rw [← hcard]
      exact (thm3_1_aux1 _).mp le_rfl E₁ hnotC4

lemma thm3_1_aux5 (m n : ℕ) :
    BddAbove { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m n 2 2 ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
  refine ⟨Fintype.card (Fin m × Fin n) + Fintype.card (Sym2 (Fin m × Fin n)), ?_⟩
  rintro k ⟨E₁, E₂, _, _, _, rfl⟩
  exact Nat.add_le_add (Finset.card_le_univ E₁) (Finset.card_le_univ E₂)

lemma thm3_1_aux6 (m : ℕ) (hm : 2 ≤ m) :
    zL m 2 = m + 1 := by
  unfold zL
  have hzar : SimpleGraph.zarankiewicz m 2 2 2 = m + 1 :=
    thm3_1_aux4.1 m (by omega)
  have hmem : m + 1 ∈ { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin 2)) (E₂ : Finset (Sym2 (Fin m × Fin 2))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m 2 2 2 ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
    let z0 : Fin m := ⟨0, by omega⟩
    let E₁ : Finset (Fin m × Fin 2) :=
      insert (z0, 1) (Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))))
    have hnotmem : (z0, (1 : Fin 2)) ∉ Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))) := by
      simp
    have hcard : E₁.card = m + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact (Prod.mk.inj hab).1
    have hnotC4 : ¬ hasC4 E₁ := by
      rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
      fin_cases j₁ <;> fin_cases j₂
      · exact hj rfl
      · simp [E₁] at h12 h22
        exact hi (h12.trans h22.symm)
      · simp [E₁] at h11 h21
        exact hi (h11.trans h21.symm)
      · exact hj rfl
    refine ⟨E₁, ∅, ?_, by omega, ?_, by simp [hcard]⟩
    · refine ⟨hnotC4, by simp, by simp, by simp⟩
    · rintro (hc4 | ⟨i, k, j, l, _, _, h2, _⟩ | ⟨i, p, k, j, q, l, h2, _⟩)
      · exact hnotC4 hc4
      · simp at h2
      · simp at h2
  apply le_antisymm
  · refine csSup_le ⟨m + 1, hmem⟩ ?_
    rintro k ⟨E₁, E₂, haug, hE1, hnoGen, rfl⟩
    have hE1' : E₁.card = m + 1 := by omega
    let row : Fin m → Finset (Fin 2) := fun i => Finset.univ.filter (fun j : Fin 2 => (i, j) ∈ E₁)
    have hcard : E₁.card = ∑ i : Fin m, (row i).card :=
      (thm3_1_aux3 E₁ haug.1).1
    have hdeg : ∀ i : Fin m, (row i).card = 1 ∨ (row i).card = 2 :=
      (thm3_1_aux3 E₁ haug.1).2.2 (by norm_num; omega)
    have hexr : ∃ r : Fin m, (row r).card = 2 := by
      by_contra hall
      push Not at hall
      have hle1 : ∀ i : Fin m, (row i).card ≤ 1 := fun i => by
        rcases hdeg i with h1 | h2
        · omega
        · exact absurd h2 (hall i)
      have hsum : ∑ i : Fin m, (row i).card ≤ m := by
        calc ∑ i : Fin m, (row i).card ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum (fun i _ => hle1 i)
          _ = m := by simp
      omega
    rcases hexr with ⟨r, hr⟩
    have hr_all : ∀ j : Fin 2, (r, j) ∈ E₁ := by
      have hru : row r = Finset.univ := Finset.eq_univ_of_card (row r) (by simpa using hr)
      intro j
      have hj : j ∈ row r := by rw [hru]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    have hother : ∀ i : Fin m, i ≠ r → (row i).card = 1 := by
      intro i hir
      rcases hdeg i with h1 | h2
      · exact h1
      · exfalso
        have hiu : row i = Finset.univ := Finset.eq_univ_of_card (row i) (by simpa using h2)
        have hi_all : ∀ j : Fin 2, (i, j) ∈ E₁ := fun j => by
          have hj : j ∈ row i := by rw [hiu]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2
        exact haug.1 ⟨i, r, 0, 1, hir, by decide, hi_all 0, hi_all 1, hr_all 0, hr_all 1⟩
    have hother_mem : ∀ (i : Fin m) (j l : Fin 2), i ≠ r → (i, j) ∉ E₁ → l ≠ j → (i, l) ∈ E₁ := by
      intro i j l hir hij hlj
      have h1 : (row i).card = 1 := hother i hir
      rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
      have hcmem : c ∈ row i := by rw [hc]; exact Finset.mem_singleton_self c
      have hcE : (i, c) ∈ E₁ := (Finset.mem_filter.mp hcmem).2
      have hcj : c ≠ j := fun h => hij (h ▸ hcE)
      have hcl : c = l := by fin_cases c <;> fin_cases j <;> fin_cases l <;> simp_all
      exact hcl ▸ hcE
    have hE2_empty : E₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with ⟨i, j⟩
        rcases b with ⟨p, q⟩
        have hnd : (i, j) ≠ (p, q) := by
          intro heq
          exact haug.2.1 _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_left _ _)
        have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_right _ _)
        have hir : i ≠ r := fun h => hij (h ▸ hr_all j)
        have hpr : p ≠ r := fun h => hpq (h ▸ hr_all q)
        have hip : i ≠ p := by
          intro h
          subst h
          have hjq : j ≠ q := fun h => hnd (by rw [h])
          exact hpq (hother_mem i j q hir hij hjq.symm)
        by_cases hjq : j = q
        · subst hjq
          let l : Fin 2 := if j = 0 then 1 else 0
          have hlj : l ≠ j := by fin_cases j <;> decide
          apply hnoGen
          right; right
          refine ⟨i, p, r, j, j, l, he, hir.symm, hpr.symm, hlj, hlj,
            Or.inl (hr_all l), Or.inl (hr_all j), Or.inl (hr_all j),
            Or.inl (hother_mem i j l hir hij hlj),
            Or.inl (hother_mem p j l hpr hpq hlj), ?_⟩
          rintro ⟨_, hne⟩
          exact absurd rfl hne
        · apply hnoGen
          right; left
          refine ⟨i, p, j, q, hip, hjq, he,
            Or.inl (hother_mem i j q hir hij (Ne.symm hjq)),
            Or.inl (hother_mem p q j hpr hpq hjq)⟩
    simp [hE1', hE2_empty]
  · exact le_csSup (thm3_1_aux5 m 2) hmem

lemma thm3_1_aux7 : zL 3 3 = 6 := by
  unfold zL
  have hzar : SimpleGraph.zarankiewicz 3 3 2 2 = 6 := thm3_1_aux4.2.1
  have hmem : 6 ∈ { k : ℕ | ∃ (E₁ : Finset (Fin 3 × Fin 3)) (E₂ : Finset (Sym2 (Fin 3 × Fin 3))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz 3 3 2 2 ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
    let E₁ : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hcard : E₁.card = 6 := by dsimp only [E₁]; decide
    have hnotC4 : ¬ hasC4 E₁ := by dsimp only [E₁, hasC4]; decide
    refine ⟨E₁, ∅, ⟨hnotC4, by simp, by simp, by simp⟩, by omega, ?_, by simp [hcard]⟩
    rintro (hc4 | ⟨i, k, j, l, _, _, h2, _⟩ | ⟨i, p, k, j, q, l, h2, _⟩)
    · exact hnotC4 hc4
    · simp at h2
    · simp at h2
  apply le_antisymm
  · refine csSup_le ⟨6, hmem⟩ ?_
    rintro k ⟨E₁, E₂, haug, hE1, hnoGen, rfl⟩
    have hE1' : E₁.card = 6 := by omega
    let row : Fin 3 → Finset (Fin 3) := fun i => Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ E₁)
    have hcard : E₁.card = ∑ i : Fin 3, (row i).card :=
      (thm3_1_aux3 E₁ haug.1).1
    have hdeg : ∀ i : Fin 3, (row i).card = 1 ∨ (row i).card = 2 :=
      (thm3_1_aux3 E₁ haug.1).2.2 (by norm_num; omega)
    have hdeg2 : ∀ i : Fin 3, (row i).card = 2 := by
      have hle2 : ∀ i : Fin 3, (row i).card ≤ 2 := fun i => by
        rcases hdeg i with h1 | h2 <;> omega
      have hsum : ∑ i : Fin 3, (row i).card = ∑ _i : Fin 3, 2 := by
        rw [← hcard, hE1']; simp
      intro i
      exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle2 j)).mp hsum i (Finset.mem_univ i)
    have hmiss : ∀ (i : Fin 3) (j j' : Fin 3), (i, j) ∉ E₁ → j' ≠ j → (i, j') ∈ E₁ := by
      intro i j j' hij hne
      by_contra hij'
      have hsub : row i ⊆ (Finset.univ : Finset (Fin 3)) \ {j, j'} := by
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (rfl | rfl)
        · exact hij (Finset.mem_filter.mp hc).2
        · exact hij' (Finset.mem_filter.mp hc).2
      have hle := Finset.card_le_card hsub
      have hpair : ({j, j'} : Finset (Fin 3)).card = 2 := Finset.card_pair hne.symm
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hpair, hdeg2 i] at hle
      omega
    have hE2_empty : E₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with ⟨i, j⟩
        rcases b with ⟨p, q⟩
        have hnd : (i, j) ≠ (p, q) := fun heq =>
          haug.2.1 _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_left _ _)
        have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_right _ _)
        have hip : i ≠ p := by
          intro h
          subst h
          have hjq : j ≠ q := fun h => hnd (by rw [h])
          exact hpq (hmiss i j q hij hjq.symm)
        have hjq : j ≠ q := by
          intro h
          subst h
          let c₁ : Fin 3 := if j = 0 then 1 else 0
          let c₂ : Fin 3 := if j = 2 then 1 else 2
          have hc12 : c₁ ≠ c₂ := by fin_cases j <;> decide
          have hc1j : c₁ ≠ j := by fin_cases j <;> decide
          have hc2j : c₂ ≠ j := by fin_cases j <;> decide
          exact haug.1 ⟨i, p, c₁, c₂, hip, hc12,
            hmiss i j c₁ hij hc1j, hmiss i j c₂ hij hc2j,
            hmiss p j c₁ hpq hc1j, hmiss p j c₂ hpq hc2j⟩
        apply hnoGen
        right; left
        exact ⟨i, p, j, q, hip, hjq, he,
          Or.inl (hmiss i j q hij hjq.symm), Or.inl (hmiss p q j hpq hjq)⟩
    simp [hE1', hE2_empty]
  · exact le_csSup (thm3_1_aux5 3 3) hmem

lemma thm3_1_aux8 : zL 4 3 = 8 := by
  unfold zL
  have hzar : SimpleGraph.zarankiewicz 4 3 2 2 = 7 := thm3_1_aux4.2.2
  have hmem : 8 ∈ { k : ℕ | ∃ (E₁ : Finset (Fin 4 × Fin 3)) (E₂ : Finset (Sym2 (Fin 4 × Fin 3))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz 4 3 2 2 ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
    let E₁ : Finset (Fin 4 × Fin 3) :=
      {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2), (3, 1), (3, 2)}
    let E₂ : Finset (Sym2 (Fin 4 × Fin 3)) :=
      {s(((0 : Fin 4), (1 : Fin 3)), ((0 : Fin 4), (2 : Fin 3)))}
    have hnotC4 : ¬ hasC4 E₁ := by
      dsimp only [E₁, hasC4]
      decide
    have hcard1 : E₁.card = 7 := by dsimp only [E₁]; decide
    refine ⟨E₁, E₂, ?_, by omega, ?_, ?_⟩
    · refine ⟨hnotC4, ?_, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_singleton] at he
        subst he
        rw [Sym2.mk_isDiag_iff]
        decide
      · intro e he c hc
        rw [Finset.mem_singleton] at he
        subst he
        rw [Sym2.mem_iff] at hc
        rcases hc with rfl | rfl <;> dsimp only [E₁] <;> decide
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.mem_singleton] at he₁ he₂
        exact absurd (he₁.trans he₂.symm) hne
    · rintro (hc4 | ⟨i, k, j, l, hik, hjl, he, _⟩ |
        ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, _, _, _⟩)
      · exact hnotC4 hc4
      · rw [Finset.mem_singleton, Sym2.eq_iff] at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hik ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
        · exact hik ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
      · rw [Finset.mem_singleton, Sym2.eq_iff] at he
        have hnz : ∀ (x : Fin 4) (y : Fin 3), x ≠ 0 →
            ((x, y) ∈ E₁ ∨ ∃ e ∈ E₂, (x, y) ∈ e) → (x, y) ∈ E₁ := by
          intro x y hx hocc
          rcases hocc with h1 | ⟨e, he', hxy⟩
          · exact h1
          · rw [Finset.mem_singleton] at he'
            subst he'
            rw [Sym2.mem_iff] at hxy
            rcases hxy with hxy | hxy
            · exact absurd (Prod.mk.inj hxy).1 hx
            · exact absurd (Prod.mk.inj hxy).1 hx
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have hl0 : l = 0 := by fin_cases l <;> simp_all
          subst hl0
          have hk0 : (k, (0 : Fin 3)) ∈ E₁ := hnz k 0 hki hkl
          have hk1 : (k, (1 : Fin 3)) ∈ E₁ := hnz k 1 hki hkj
          have hk2 : (k, (2 : Fin 3)) ∈ E₁ := hnz k 2 hki hkq
          fin_cases k
          · exact hki rfl
          · exact absurd hk2 (by dsimp only [E₁]; decide)
          · exact absurd hk1 (by dsimp only [E₁]; decide)
          · exact absurd hk0 (by dsimp only [E₁]; decide)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have hl0 : l = 0 := by fin_cases l <;> simp_all
          subst hl0
          have hk0 : (k, (0 : Fin 3)) ∈ E₁ := hnz k 0 hki hkl
          have hk2 : (k, (2 : Fin 3)) ∈ E₁ := hnz k 2 hki hkj
          have hk1 : (k, (1 : Fin 3)) ∈ E₁ := hnz k 1 hki hkq
          fin_cases k
          · exact hki rfl
          · exact absurd hk2 (by dsimp only [E₁]; decide)
          · exact absurd hk1 (by dsimp only [E₁]; decide)
          · exact absurd hk0 (by dsimp only [E₁]; decide)
    · rw [hcard1]; simp [E₂]
  apply le_antisymm
  · refine csSup_le ⟨8, hmem⟩ ?_
    rintro k ⟨E₁, E₂, haug, hE1, hnoGen, rfl⟩
    have hE1' : E₁.card = 7 := by omega
    let row : Fin 4 → Finset (Fin 3) := fun i => Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ E₁)
    have hcard : E₁.card = ∑ i : Fin 4, (row i).card :=
      (thm3_1_aux3 E₁ haug.1).1
    have hdeg : ∀ i : Fin 4, (row i).card = 1 ∨ (row i).card = 2 :=
      (thm3_1_aux3 E₁ haug.1).2.2 (by norm_num; omega)
    have hexr0 : ∃ r₀ : Fin 4, (row r₀).card = 1 := by
      by_contra hall
      push Not at hall
      have h2 : ∀ i : Fin 4, (row i).card = 2 := fun i => by
        rcases hdeg i with h1 | h2
        · exact absurd h1 (hall i)
        · exact h2
      have hsum : ∑ i : Fin 4, (row i).card = 8 := by
        simp [h2]
      omega
    rcases hexr0 with ⟨r₀, hr0⟩
    have hother2 : ∀ i : Fin 4, i ≠ r₀ → (row i).card = 2 := by
      intro i hir0
      rcases hdeg i with h1 | h2
      · exfalso
        have hle2 : ∀ x : Fin 4, (row x).card ≤ 2 := fun x => by
          rcases hdeg x with hx | hx <;> omega
        have hsum : ∑ x : Fin 4, (row x).card ≤ 6 := by
          have hsub : ∑ x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, (row x).card ≤ 4 := by
            calc ∑ x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, (row x).card
                ≤ ∑ _x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, 2 :=
                  Finset.sum_le_sum (fun x _ => hle2 x)
              _ = 4 := by
                  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                    Finset.card_univ, Fintype.card_fin, Finset.card_pair hir0.symm]
                  rfl
          have hsplit : ∑ x : Fin 4, (row x).card =
              (row r₀).card + (row i).card +
              ∑ x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, (row x).card := by
            rw [← Finset.sum_sdiff (Finset.subset_univ ({r₀, i} : Finset (Fin 4)))]
            rw [Finset.sum_pair hir0.symm]
            omega
          omega
        omega
      · exact h2
    have hmiss : ∀ (i : Fin 4) (j j' : Fin 3), i ≠ r₀ → (i, j) ∉ E₁ → j' ≠ j → (i, j') ∈ E₁ := by
      intro i j j' hir0 hij hne
      by_contra hij'
      have hsub : row i ⊆ (Finset.univ : Finset (Fin 3)) \ {j, j'} := by
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (rfl | rfl)
        · exact hij (Finset.mem_filter.mp hc).2
        · exact hij' (Finset.mem_filter.mp hc).2
      have hle := Finset.card_le_card hsub
      have hpair : ({j, j'} : Finset (Fin 3)).card = 2 := Finset.card_pair hne.symm
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hpair, hother2 i hir0] at hle
      omega
    have hdiff_miss : ∀ (i p : Fin 4) (j q : Fin 3),
        i ≠ r₀ → p ≠ r₀ → i ≠ p → (i, j) ∉ E₁ → (p, q) ∉ E₁ → j ≠ q := by
      intro i p j q hir0 hpr0 hip hij hpq h
      subst h
      let c₁ : Fin 3 := if j = 0 then 1 else 0
      let c₂ : Fin 3 := if j = 2 then 1 else 2
      have hc12 : c₁ ≠ c₂ := by fin_cases j <;> decide
      have hc1j : c₁ ≠ j := by fin_cases j <;> decide
      have hc2j : c₂ ≠ j := by fin_cases j <;> decide
      exact haug.1 ⟨i, p, c₁, c₂, hip, hc12,
        hmiss i j c₁ hir0 hij hc1j, hmiss i j c₂ hir0 hij hc2j,
        hmiss p j c₁ hpr0 hpq hc1j, hmiss p j c₂ hpr0 hpq hc2j⟩
    rcases Finset.card_eq_one.mp hr0 with ⟨c₀, hc0⟩
    have hc0_mem : c₀ ∈ row r₀ := by rw [hc0]; exact Finset.mem_singleton_self c₀
    have hc0_in : (r₀, c₀) ∈ E₁ := (Finset.mem_filter.mp hc0_mem).2
    let c₁ : Fin 3 := if c₀ = 0 then 1 else 0
    let c₂ : Fin 3 := if c₀ = 2 then 1 else 2
    have hc10 : c₁ ≠ c₀ := by fin_cases c₀ <;> decide
    have hc20 : c₂ ≠ c₀ := by fin_cases c₀ <;> decide
    have hc12 : c₁ ≠ c₂ := by fin_cases c₀ <;> decide
    have hc_cases : ∀ c : Fin 3, c = c₀ ∨ c = c₁ ∨ c = c₂ := by
      intro c; fin_cases c₀ <;> fin_cases c <;> decide
    have hhit_r0 : ∀ e ∈ E₂, (r₀, c₁) ∈ e ∨ (r₀, c₂) ∈ e := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with ⟨i, j⟩
        rcases b with ⟨p, q⟩
        have hnd : (i, j) ≠ (p, q) := fun heq =>
          haug.2.1 _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_left _ _)
        have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_right _ _)
        by_cases hir0 : i = r₀
        · subst hir0
          have hj0 : j ≠ c₀ := fun h => hij (h ▸ hc0_in)
          rcases hc_cases j with rfl | rfl | rfl
          · exact absurd rfl hj0
          · exact Or.inl (Sym2.mem_mk_left _ _)
          · exact Or.inr (Sym2.mem_mk_left _ _)
        · by_cases hpr0 : p = r₀
          · subst hpr0
            have hq0 : q ≠ c₀ := fun h => hpq (h ▸ hc0_in)
            rcases hc_cases q with rfl | rfl | rfl
            · exact absurd rfl hq0
            · exact Or.inl (Sym2.mem_mk_right _ _)
            · exact Or.inr (Sym2.mem_mk_right _ _)
          · exfalso
            have hip : i ≠ p := by
              intro h; subst h
              have hjq : j ≠ q := fun h => hnd (by rw [h])
              exact hpq (hmiss i j q hir0 hij hjq.symm)
            have hjq : j ≠ q := hdiff_miss i p j q hir0 hpr0 hip hij hpq
            apply hnoGen
            right; left
            exact ⟨i, p, j, q, hip, hjq, he,
              Or.inl (hmiss i j q hir0 hij hjq.symm), Or.inl (hmiss p q j hpr0 hpq hjq)⟩
    have hE2_le : E₂.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      rcases Finset.one_lt_card.mp hgt with ⟨e₁, he₁, e₂, he₂, hne12⟩
      have hdisj12 : ∀ x, x ∈ e₁ → x ∉ e₂ := haug.2.2.2 e₁ he₁ e₂ he₂ hne12
      have hocc_r0 : ∀ c : Fin 3, (r₀, c) ∈ E₁ ∨ ∃ e ∈ E₂, (r₀, c) ∈ e := by
        intro c
        rcases hc_cases c with rfl | rfl | rfl
        · exact Or.inl hc0_in
        · rcases hhit_r0 e₁ he₁ with h1 | h1
          · exact Or.inr ⟨e₁, he₁, h1⟩
          · rcases hhit_r0 e₂ he₂ with h2 | h2
            · exact Or.inr ⟨e₂, he₂, h2⟩
            · exact absurd h2 (hdisj12 _ h1)
        · rcases hhit_r0 e₁ he₁ with h1 | h1
          · rcases hhit_r0 e₂ he₂ with h2 | h2
            · exact absurd h2 (hdisj12 _ h1)
            · exact Or.inr ⟨e₂, he₂, h2⟩
          · exact Or.inr ⟨e₁, he₁, h1⟩
      have hnot_both : ¬ ((r₀, c₁) ∈ e₁ ∧ (r₀, c₂) ∈ e₁) := by
        rintro ⟨h1, h2⟩
        rcases hhit_r0 e₂ he₂ with h3 | h3
        · exact hdisj12 _ h1 h3
        · exact hdisj12 _ h2 h3
      have hex_form : ∃ (j : Fin 3) (p : Fin 4) (q : Fin 3),
          j ≠ c₀ ∧ p ≠ r₀ ∧ e₁ = s((r₀, j), (p, q)) := by
        induction e₁ using Sym2.ind with
        | _ a b =>
          rcases a with ⟨i, j⟩
          rcases b with ⟨p, q⟩
          have hnd : (i, j) ≠ (p, q) := fun heq =>
            haug.2.1 _ he₁ (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
          have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he₁ _ (Sym2.mem_mk_left _ _)
          have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he₁ _ (Sym2.mem_mk_right _ _)
          rcases hhit_r0 _ he₁ with hmem1 | hmem2
          · rw [Sym2.mem_iff] at hmem1
            rcases hmem1 with h1 | h1
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              refine ⟨c₁, p, q, hc10, ?_, rfl⟩
              intro hp; subst hp
              have hq0 : q ≠ c₀ := fun h => hpq (h ▸ hc0_in)
              rcases hc_cases q with rfl | rfl | rfl
              · exact hq0 rfl
              · exact hnd rfl
              · exact hnot_both ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              refine ⟨c₁, i, j, hc10, ?_, Sym2.eq_swap⟩
              intro hi; subst hi
              have hj0 : j ≠ c₀ := fun h => hij (h ▸ hc0_in)
              rcases hc_cases j with rfl | rfl | rfl
              · exact hj0 rfl
              · exact hnd rfl
              · exact hnot_both ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
          · rw [Sym2.mem_iff] at hmem2
            rcases hmem2 with h2 | h2
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              refine ⟨c₂, p, q, hc20, ?_, rfl⟩
              intro hp; subst hp
              have hq0 : q ≠ c₀ := fun h => hpq (h ▸ hc0_in)
              rcases hc_cases q with rfl | rfl | rfl
              · exact hq0 rfl
              · exact hnot_both ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
              · exact hnd rfl
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              refine ⟨c₂, i, j, hc20, ?_, Sym2.eq_swap⟩
              intro hi; subst hi
              have hj0 : j ≠ c₀ := fun h => hij (h ▸ hc0_in)
              rcases hc_cases j with rfl | rfl | rfl
              · exact hj0 rfl
              · exact hnot_both ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
              · exact hnd rfl
      rcases hex_form with ⟨j, p, q, hj0, hpr0, he1_eq⟩
      rw [he1_eq] at he₁
      have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he₁ _ (Sym2.mem_mk_right _ _)
      by_cases hjq : j = q
      · subst hjq
        have hex_c' : ∃ c' : Fin 3, c' ≠ c₀ ∧ c' ≠ j := by
          rcases hc_cases j with rfl | rfl | rfl
          · exact absurd rfl hj0
          · exact ⟨c₂, hc20, hc12.symm⟩
          · exact ⟨c₁, hc10, hc12⟩
        rcases hex_c' with ⟨c', hc'0, hc'j⟩
        have hex_miss : ∀ i : Fin 4, i ≠ r₀ → ∃ c : Fin 3, (i, c) ∉ E₁ := by
          intro i hir0
          by_contra hall
          push Not at hall
          have hru : row i = Finset.univ := by
            ext c; simp [row, hall c]
          have h3 : (row i).card = 3 := by rw [hru]; simp
          have h2 := hother2 i hir0
          omega
        classical
        let f : Fin 4 → Fin 3 := fun i =>
          if hi : i ≠ r₀ then Classical.choose (hex_miss i hi) else 0
        have hf_miss : ∀ i : Fin 4, (hi : i ≠ r₀) → (i, f i) ∉ E₁ := by
          intro i hi
          simp only [f, dif_pos hi]
          exact Classical.choose_spec (hex_miss i hi)
        have hf_inj : Set.InjOn f (↑((Finset.univ : Finset (Fin 4)).erase r₀)) := by
          intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and] at hi₁ hi₂
          by_contra hne
          exact hdiff_miss i₁ i₂ (f i₁) (f i₂) hi₁ hi₂ hne (hf_miss i₁ hi₁) (hf_miss i₂ hi₂) heq
        have himg : ((Finset.univ : Finset (Fin 4)).erase r₀).image f = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        have hc'_mem : c' ∈ ((Finset.univ : Finset (Fin 4)).erase r₀).image f := by
          rw [himg]; exact Finset.mem_univ c'
        rcases Finset.mem_image.mp hc'_mem with ⟨k, hk_er, hfk⟩
        have hkr0 : k ≠ r₀ := (Finset.mem_erase.mp hk_er).1
        have hkc' : (k, c') ∉ E₁ := hfk ▸ hf_miss k hkr0
        have hkp : k ≠ p := by
          intro h; subst h
          exact hpq (hmiss k c' j hkr0 hkc' hc'j.symm)
        apply hnoGen
        right; right
        refine ⟨r₀, p, k, j, j, c₀, he₁, hkr0, hkp, hj0.symm, hj0.symm,
          Or.inl (hmiss k c' c₀ hkr0 hkc' hc'0.symm),
          Or.inl (hmiss k c' j hkr0 hkc' hc'j.symm),
          Or.inl (hmiss k c' j hkr0 hkc' hc'j.symm),
          Or.inl hc0_in,
          Or.inl (hmiss p j c₀ hpr0 hpq hj0.symm), ?_⟩
        rintro ⟨_, hne⟩
        exact absurd rfl hne
      · apply hnoGen
        right; left
        exact ⟨r₀, p, j, q, hpr0.symm, hjq, he₁,
          hocc_r0 q, Or.inl (hmiss p q j hpr0 hpq hjq)⟩
    omega
  · exact le_csSup (thm3_1_aux5 4 3) hmem

theorem thm3_1 :
    (∀ m : ℕ, 2 ≤ m → zL m 2 = m + 1) ∧
    zL 3 3 = 6 ∧
    zL 4 3 = 8 :=
  ⟨thm3_1_aux6, thm3_1_aux7, thm3_1_aux8⟩

theorem prove_claim_3 : claim_3 := thm3_1

lemma zar_two_mul_le {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) (h : ¬ hasC4 E₁) :
    2 * E₁.card ≤ n.choose 2 + 3 * m := by
  have hsum_ch := thm3_1_aux2 E₁ h
  have hcard_eq := (thm3_1_aux3 E₁ h).1
  have hterm : ∀ d : ℕ, 2 * d ≤ d.choose 2 + 3 := by
    intro d
    rcases d with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · change 2 * (k + 4) ≤ (k + 4).choose 2 + 3
      rw [Nat.choose_two_right]
      have hmul : 2 * (2 * k + 5) ≤ (k + 4) * (k + 3) := by nlinarith
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub]
      omega
  have hle : ∑ i : Fin m, 2 * (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card ≤
      ∑ i : Fin m, ((Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card.choose 2 + 3) :=
    Finset.sum_le_sum (fun i _ => hterm _)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hle
  omega

lemma zL_ge {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n)))
    (haug : isAugGraph E₁ E₂) (hc : E₁.card = SimpleGraph.zarankiewicz m n 2 2)
    (hg : ¬ hasGenC4 E₁ E₂) : E₁.card + E₂.card ≤ zL m n :=
  le_csSup (thm3_1_aux5 m n) ⟨E₁, E₂, haug, hc, hg, rfl⟩

lemma zar_ge {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) (h : ¬ hasC4 E₁) :
    E₁.card ≤ SimpleGraph.zarankiewicz m n 2 2 :=
  (thm3_1_aux1 _).mp le_rfl E₁ h

/-- The 5 × 4 graph without degenerate 2-edges with |E₁| = 10, |E₂| = 2. -/
lemma ex54 : ∃ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = 12 := by
  let E₁ : Finset (Fin 5 × Fin 4) :=
    {(0, 1), (0, 3), (1, 0), (1, 3), (2, 1), (2, 2), (3, 0), (3, 2), (4, 0), (4, 1)}
  let E₂ : Finset (Sym2 (Fin 5 × Fin 4)) :=
    {s((0, 0), (1, 2)), s((2, 3), (3, 1))}
  have hcard₁ : E₁.card = 10 := by dsimp only [E₁]; decide
  have hcard₂ : E₂.card = 2 := by dsimp only [E₂]; decide
  have hnotC4 : ¬ hasC4 E₁ := by
    dsimp only [E₁, hasC4]
    decide
  have hzar : SimpleGraph.zarankiewicz 5 4 2 2 = 10 := by
    apply le_antisymm
    · rw [thm3_1_aux1]
      intro F hF
      have := zar_two_mul_le F hF
      rw [show (4 : ℕ).choose 2 = 6 by decide] at this
      omega
    · rw [← hcard₁]
      exact zar_ge E₁ hnotC4
  have haug : isAugGraph E₁ E₂ := by
    refine ⟨hnotC4, ?_, ?_, ?_⟩
    · intro e he
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro e he c hc
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
      · simp only [Sym2.mem_iff] at hc
        rcases hc with rfl | rfl <;> (dsimp only [E₁]; decide)
    · intro e₁ he₁ e₂ he₂ hne c hc₁ hc₂
      dsimp only [E₂] at he₁ he₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · exact hne rfl
  have hnondeg : ∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q := by
    intro i p j q h
    dsimp only [E₂] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
      (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;> decide
  have hnoGenC4 : ¬ hasGenC4 E₁ E₂ := by
    rintro (h1 | ⟨i, k, j, l, _, _, he, hil, hkj⟩ |
      ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩)
    · exact hnotC4 h1
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
      · exact absurd hil (by dsimp only [E₁, E₂]; decide)
      · exact absurd hkj (by dsimp only [E₁, E₂]; decide)
      · exact absurd hkj (by dsimp only [E₁, E₂]; decide)
      · exact absurd hil (by dsimp only [E₁, E₂]; decide)
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
      · fin_cases l <;> fin_cases k <;>
        · first
          | exact hki rfl
          | exact hkp rfl
          | exact hlj rfl
          | exact hlq rfl
          | exact absurd hil (by dsimp only [E₁, E₂]; decide)
          | exact absurd hpl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkq (by dsimp only [E₁, E₂]; decide)
  exact ⟨E₁, E₂, haug, hcard₁.trans hzar.symm, hnondeg, hnoGenC4, by omega⟩

theorem prove_claim_6 : claim_6 := by
  obtain ⟨E₁, E₂, haug, hc, _, hg, hk⟩ := ex54
  have := zL_ge E₁ E₂ haug hc hg
  unfold claim_6
  omega

theorem refute_claim_8 : ¬ claim_8 := by
  rintro ⟨_, h⟩
  obtain ⟨E₁, E₂, haug, hc, hnd, hg, hk⟩ := ex54
  have := h E₁ E₂ haug hc hnd hg
  omega

theorem prove_claim_5 : claim_5 := by
  let E₁ : Finset (Fin 5 × Fin 3) :=
    {(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2), (3, 0), (4, 1)}
  let E₂ : Finset (Sym2 (Fin 5 × Fin 3)) := {s((0, 2), (3, 1))}
  have hcard₁ : E₁.card = 8 := by dsimp only [E₁]; decide
  have hcard₂ : E₂.card = 1 := by dsimp only [E₂]; decide
  have hnotC4 : ¬ hasC4 E₁ := by
    dsimp only [E₁, hasC4]
    decide
  have hzar : SimpleGraph.zarankiewicz 5 3 2 2 = 8 := by
    apply le_antisymm
    · rw [thm3_1_aux1]
      intro F hF
      have := (thm3_1_aux3 F hF).2.1
      norm_num at this
      exact this
    · rw [← hcard₁]
      exact zar_ge E₁ hnotC4
  have haug : isAugGraph E₁ E₂ := by
    refine ⟨hnotC4, ?_, ?_, ?_⟩
    · intro e he
      dsimp only [E₂] at he
      simp only [Finset.mem_singleton] at he
      rcases he with rfl
      decide
    · intro e he c hc
      dsimp only [E₂] at he
      simp only [Finset.mem_singleton] at he
      rcases he with rfl
      simp only [Sym2.mem_iff] at hc
      rcases hc with rfl | rfl <;> (dsimp only [E₁]; decide)
    · intro e₁ he₁ e₂ he₂ hne
      dsimp only [E₂] at he₁ he₂
      simp only [Finset.mem_singleton] at he₁ he₂
      exact absurd (he₁.trans he₂.symm) hne
  have hnoGenC4 : ¬ hasGenC4 E₁ E₂ := by
    rintro (h1 | ⟨i, k, j, l, _, _, he, hil, hkj⟩ |
      ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩)
    · exact hnotC4 h1
    · dsimp only [E₂] at he
      simp only [Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · first
        | exact absurd hil (by dsimp only [E₁, E₂]; decide)
        | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
      · first
        | exact absurd hil (by dsimp only [E₁, E₂]; decide)
        | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
    · dsimp only [E₂] at he
      simp only [Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;>
      · fin_cases l <;> fin_cases k <;>
        · first
          | exact hki rfl
          | exact hkp rfl
          | exact hlj rfl
          | exact hlq rfl
          | exact absurd hil (by dsimp only [E₁, E₂]; decide)
          | exact absurd hpl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkq (by dsimp only [E₁, E₂]; decide)
  have := zL_ge E₁ E₂ haug (hcard₁.trans hzar.symm) hnoGenC4
  unfold claim_5
  omega

theorem prove_claim_7 : claim_7 := by
  let E₁ : Finset (Fin 5 × Fin 5) :=
    {(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 1), (2, 3), (2, 4), (3, 2), (3, 4),
      (4, 0), (4, 4)}
  let E₂ : Finset (Sym2 (Fin 5 × Fin 5)) :=
    {s((0, 3), (4, 1)), s((1, 2), (3, 1))}
  have hcard₁ : E₁.card = 12 := by dsimp only [E₁]; decide
  have hcard₂ : E₂.card = 2 := by dsimp only [E₂]; decide
  have hnotC4 : ¬ hasC4 E₁ := by
    dsimp only [E₁, hasC4]
    decide
  have hzar : SimpleGraph.zarankiewicz 5 5 2 2 = 12 := by
    apply le_antisymm
    · rw [thm3_1_aux1]
      intro F hF
      have := zar_two_mul_le F hF
      rw [show (5 : ℕ).choose 2 = 10 by decide] at this
      omega
    · rw [← hcard₁]
      exact zar_ge E₁ hnotC4
  have haug : isAugGraph E₁ E₂ := by
    refine ⟨hnotC4, ?_, ?_, ?_⟩
    · intro e he
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro e he c hc
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
      · simp only [Sym2.mem_iff] at hc
        rcases hc with rfl | rfl <;> (dsimp only [E₁]; decide)
    · intro e₁ he₁ e₂ he₂ hne c hc₁ hc₂
      dsimp only [E₂] at he₁ he₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · exact hne rfl
  have hnoGenC4 : ¬ hasGenC4 E₁ E₂ := by
    rintro (h1 | ⟨i, k, j, l, _, _, he, hil, hkj⟩ |
      ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩)
    · exact hnotC4 h1
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
      · first
        | exact absurd hil (by dsimp only [E₁, E₂]; decide)
        | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
      · fin_cases l <;> fin_cases k <;>
        · first
          | exact hki rfl
          | exact hkp rfl
          | exact hlj rfl
          | exact hlq rfl
          | exact absurd hil (by dsimp only [E₁, E₂]; decide)
          | exact absurd hpl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkq (by dsimp only [E₁, E₂]; decide)
  have := zL_ge E₁ E₂ haug (hcard₁.trans hzar.symm) hnoGenC4
  unfold claim_7
  omega

end Audit.A3777
