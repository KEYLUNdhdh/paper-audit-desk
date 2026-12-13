import Mathlib

set_option autoImplicit false

namespace Audit.A3036

open Matrix Finset
universe u

/-- Triangulation step adjacency: old vertices keep their adjacencies, a new vertex is joined to both vertices of its edge, and new vertices have no adjacencies among themselves. -/
def oneStepAdj {β : Type u} (H : SimpleGraph β) : β ⊕ {e : Sym2 β // e ∈ H.edgeSet} → β ⊕ {e : Sym2 β // e ∈ H.edgeSet} → Prop
  | Sum.inl a, Sum.inl b => H.Adj a b
  | Sum.inl a, Sum.inr e => a ∈ e.1
  | Sum.inr e, Sum.inl a => a ∈ e.1
  | Sum.inr _, Sum.inr _ => False

def oneStep {β : Type u} (H : SimpleGraph β) : SimpleGraph (β ⊕ {e : Sym2 β // e ∈ H.edgeSet}) where
  Adj := oneStepAdj H
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp_all [oneStepAdj, SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro a h
    cases a <;> simp_all [oneStepAdj]⟩

/-- Successive triangulation graphs as a sigma type over the vertex type. -/
def triSeq {α : Type u} (G : SimpleGraph α) : ℕ → Σ β : Type u, SimpleGraph β
  | 0 => ⟨α, G⟩
  | n+1 => ⟨(triSeq G n).1 ⊕ {e : Sym2 (triSeq G n).1 // e ∈ (triSeq G n).2.edgeSet}, oneStep (triSeq G n).2⟩

def triType {α : Type u} (G : SimpleGraph α) (n : ℕ) : Type u := (triSeq G n).1

def triGraph {α : Type u} (G : SimpleGraph α) (n : ℕ) : SimpleGraph (triType G n) := (triSeq G n).2


noncomputable instance triGraphDecRel {α : Type u} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (n : ℕ) : DecidableRel (triGraph G n).Adj := by
  induction n with
  | zero => exact inferInstanceAs (DecidableRel G.Adj)
  | succ n ih =>
    haveI := ih
    classical
    exact inferInstanceAs (DecidableRel (oneStep (triGraph G n)).Adj)

/-- Normalized Laplacian I - P, where P i j is the adjacency entry divided by the square root of the product of the two degrees. -/
noncomputable def normLap {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => (if i = j then 1 else 0) - (if G.Adj i j then (Real.sqrt (((G.degree i * G.degree j : ℕ) : ℝ)))⁻¹ else 0)

theorem normLap_apply {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    normLap G i j = (if i = j then 1 else 0) - (if G.Adj i j then (Real.sqrt (((G.degree i * G.degree j : ℕ) : ℝ)))⁻¹ else 0) := rfl

theorem normLap_isSymm {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : (normLap G).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp only [Matrix.transpose_apply, normLap_apply]
  by_cases h : G.Adj i j
  · have h2 : G.Adj j i := (G.adj_comm i j).mp h
    by_cases heq : i = j
    · subst heq; simp
    · simp [h, h2, heq, Ne.symm heq, mul_comm]
  · have h2 : ¬ G.Adj j i := by
      intro hh; exact h ((G.adj_comm j i).mp hh)
    by_cases heq : i = j
    · subst heq; simp
    · simp [h, h2, heq, Ne.symm heq]

theorem normLap_hermitian {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : (normLap G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (normLap_isSymm G)

/-- Eigenvalues of the normalized Laplacian, indexed by vertices. -/
noncomputable def specEig {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (normLap_hermitian G).eigenvalues

noncomputable def specMult {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℕ :=
  (Finset.univ.filter fun i => specEig G i = lam).card

noncomputable def specMS {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  Finset.univ.val.map (specEig G)

def hasEig {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : Prop :=
  ∃ i, specEig G i = lam

/-- Spectral Kemeny sum: sum of reciprocals of normalized Laplacian eigenvalues, with the reciprocal of zero read as zero. -/
noncomputable def kemenyVal {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i, (specEig G i)⁻¹

noncomputable def edgeCardVal {V : Type u} (G : SimpleGraph V) : ℕ := Nat.card ↥G.edgeSet

noncomputable def kfStarVal {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  2 * (edgeCardVal G : ℝ) * kemenyVal G

/-- Number of spanning subgraphs that are trees. -/
noncomputable def treeCount {V : Type u} (G : SimpleGraph V) : ℕ :=
  Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree}
noncomputable instance triTypeFintype {α : Type u} [Fintype α] (G : SimpleGraph α) (n : ℕ) : Fintype (triType G n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype α)
  | succ n ih =>
    haveI := ih
    classical
    exact inferInstanceAs (Fintype ((triType G n) ⊕ {e : Sym2 (triType G n) // e ∈ (triGraph G n).edgeSet}))

noncomputable instance triTypeDecEq {α : Type u} [DecidableEq α] (G : SimpleGraph α) (n : ℕ) : DecidableEq (triType G n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq α)
  | succ n ih =>
    haveI := ih
    classical
    exact inferInstanceAs (DecidableEq ((triType G n) ⊕ {e : Sym2 (triType G n) // e ∈ (triGraph G n).edgeSet}))

def claim_1 : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → Nontrivial α → ∀ (n : ℕ) (lam : ℝ),
      hasEig (triGraph G (n+1)) lam → lam ≠ 1 → lam ≠ 3/2 →
      (hasEig (triGraph G n) (2*lam) ∧ specMult (triGraph G (n+1)) lam = specMult (triGraph G n) (2*lam)) ∧
      specMult (triGraph G (n+1)) (3/2) = Nat.card (triType G n)

def claim_2 : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → Nontrivial α → ∀ (n : ℕ) (lam : ℝ),
      hasEig (triGraph G n) lam → lam ≠ 2 →
      hasEig (triGraph G (n+1)) (lam/2) ∧ specMult (triGraph G (n+1)) (lam/2) = specMult (triGraph G n) lam

def claim_3 : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → Nontrivial α →
    (specMS (triGraph G 1) = Multiset.map (fun x => x/2) ((specMS G).filter fun x => x ≠ 2) +
      Multiset.replicate (Nat.card α) (3/2) + Multiset.replicate ((edgeCardVal G + specMult G 2) - Nat.card α) 1) ∧
    (∀ k : ℕ, 1 ≤ k → specMS (triGraph G (k+1)) = Multiset.map (fun x => x/2) (specMS (triGraph G k)) +
      Multiset.replicate (Nat.card (triType G k)) (3/2) +
      Multiset.replicate ((((3^k+1)/2) * edgeCardVal G) - Nat.card α) 1)

def claim_4 : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → Nontrivial α →
    (∀ k : ℕ, kfStarVal (triGraph G (k+1)) = 6 * kfStarVal (triGraph G k) - 2 * (3^k : ℝ) * (Nat.card α : ℝ) * (edgeCardVal G : ℝ) +
      (5 * (3^(2*k) : ℝ) + (3^k : ℝ)) * (edgeCardVal G : ℝ)^2) ∧
    (∀ k : ℕ, kfStarVal (triGraph G (k+1)) = (6^(k+1) : ℝ) * kfStarVal G +
      (2 * (3^k : ℝ) - 4 * (6^k : ℝ)) * (Nat.card α : ℝ) * (edgeCardVal G : ℝ) +
      (5 * (3^(2*k+1) : ℝ) - 8 * (6^k : ℝ) - (3^k : ℝ)) * (edgeCardVal G : ℝ)^2)

def claim_5 : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → Nontrivial α → ∀ k : ℕ,
    (kemenyVal (triGraph G (k+1)) = 2 * kemenyVal (triGraph G k) - (Nat.card α : ℝ)/3 +
      (((5 : ℝ)^k + 1)/6) * (edgeCardVal G : ℝ)) ∧
    (kemenyVal (triGraph G (k+1)) = (2^(k+1) : ℝ) * kemenyVal G +
      ((1 - (2^(k+1) : ℝ))/3) * (Nat.card α : ℝ) +
      (((5 * (3^(k+1) : ℝ)) - (2^(k+3) : ℝ) - 1)/6) * (edgeCardVal G : ℝ))

def claim_6 : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → Nontrivial α → ∀ k : ℕ,
    (treeCount (triGraph G (k+1)) : ℚ) =
      (3 : ℚ)^((∑ i ∈ Finset.range (k+1), Nat.card (triType G i)) - (k+1)) *
      (2 : ℚ)^((∑ i ∈ Finset.range (k+1), (Nat.card (triType G i) : ℤ)) - ((k+1 : ℕ) : ℤ) * (2 * (Nat.card α : ℤ) - (edgeCardVal G : ℤ) - 1)) *
      (treeCount G : ℚ)
def claim_7 : Prop :=
  ∀ (Kf : ℕ → ℝ) (N0 E0 : ℝ),
    (∀ k : ℕ, Kf (k+1) = 6 * Kf k - 2 * (3^k : ℝ) * N0 * E0 + (5 * (3^(2*k) : ℝ) + (3^k : ℝ)) * E0^2) →
    ∀ k : ℕ, Kf (k+1) = (6^(k+1) : ℝ) * Kf 0 + (2 * (3^k : ℝ) - 4 * (6^k : ℝ)) * N0 * E0 +
      (5 * (3^(2*k+1) : ℝ) - 8 * (6^k : ℝ) - (3^k : ℝ)) * E0^2

theorem prove_claim_7 : claim_7 := by
  intro Kf N0 E0 hrec k
  induction k with
  | zero =>
    rw [hrec 0]
    norm_num
    ring
  | succ k ih =>
    have h3 : (3 : ℝ)^(2*(k+1)) = 9 * (3 : ℝ)^(2*k) := by
      rw [show 2*(k+1) = 2*k+2 by ring, pow_add]; ring
    have h6 : (6 : ℝ)^(k+1+1) = 36 * (6 : ℝ)^k := by
      rw [show k+1+1 = k+2 by ring, pow_add]; ring
    rw [hrec (k+1), ih, h3, h6]
    simp only [pow_succ]
    ring

def claim_8 : Prop :=
  ∀ (K : ℕ → ℝ) (N0 E0 : ℝ),
    (∀ k : ℕ, K (k+1) = 2 * K k - N0/3 + (((5 : ℝ) * (3^k : ℝ) + 1)/6) * E0) →
    ∀ k : ℕ, K (k+1) = (2^(k+1) : ℝ) * K 0 + ((1 - (2^(k+1) : ℝ))/3) * N0 +
      (((5 * (3^(k+1) : ℝ)) - (2^(k+3) : ℝ) - 1)/6) * E0

theorem prove_claim_8 : claim_8 := by
  intro K N0 E0 hrec k
  induction k with
  | zero =>
    rw [hrec 0]; norm_num; ring
  | succ k ih =>
    have h2a : (2 : ℝ)^(k+1+1) = 4 * (2 : ℝ)^k := by
      rw [show k+1+1 = k+2 by ring, pow_add]; ring
    have h2b : (2 : ℝ)^(k+1+3) = 16 * (2 : ℝ)^k := by
      rw [show k+1+3 = k+4 by ring, pow_add]; ring
    rw [hrec (k+1), ih, h2a, h2b]
    simp only [pow_succ]
    ring

def claim_9 : Prop :=
  ∀ (a b N0 E0 : ℝ), b = 2*a - N0/3 + E0/3 → b = 2*a + E0 → N0 + 2*E0 = 0

theorem prove_claim_9 : claim_9 := by
  intro a b N0 E0 h1 h2
  linarith

def claim_10 : Prop :=
  ∀ (N0 E0 : ℝ) (n : ℕ),
    (∑ i ∈ Finset.range n, (N0 + (((3 : ℝ)^i - 1)/2) * E0)) =
      (((3 : ℝ)^n - 1)/4) * E0 + (n : ℝ) * (N0 - E0/2)

theorem prove_claim_10 : claim_10 := by
  intro N0 E0 n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    ring

def claim_11 : Prop :=
  ∀ (lam psi S : ℝ), lam ≠ 3/2 → (1-lam)^2 * psi = psi/4 + ((3-2*lam)/4) * S → (1-2*lam) * psi = S

theorem prove_claim_11 : claim_11 := by
  intro lam psi S hlam h
  have h0 : ((3-2*lam)/4) * ((1-2*lam) * psi - S) = 0 := by
    have hid : ((3-2*lam)/4) * ((1-2*lam) * psi - S) = (1-lam)^2 * psi - psi/4 - ((3-2*lam)/4) * S := by ring
    rw [hid, h]; ring
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exfalso; apply hlam; linarith
  · linarith

def claim_12 : Prop :=
  ∀ (N0 E0 : ℝ) (k : ℕ),
    2 * (N0 + (((3 : ℝ)^k - 1)/2) * E0) + ((((3 : ℝ)^k + 1)/2) * E0 - N0) =
      N0 + (((3 : ℝ)^(k+1) - 1)/2) * E0

theorem prove_claim_12 : claim_12 := by
  intro N0 E0 k
  rw [pow_succ]; ring

def claim_13 : Prop :=
  ∀ (P : ℝ) (N : ℕ), (3/2 : ℝ)^N * (P / (2 : ℝ)^(N-1)) = (3 : ℝ)^N / (2 : ℝ)^(2*N-1) * P

theorem prove_claim_13 : claim_13 := by
  intro P N
  cases N with
  | zero => simp
  | succ N =>
    have h2 : (2 : ℝ)^(2*(N+1)-1) = (2 : ℝ)^N * (2 : ℝ)^(N+1) := by
      rw [← pow_add]; congr 2; omega
    rw [show N+1-1 = N by omega, h2, div_pow]
    field_simp

def claim_14 : Prop :=
  ∀ {β : Type u} (H : SimpleGraph β) (a b : β) (e : {x : Sym2 β // x ∈ H.edgeSet}),
    ((oneStep H).Adj (Sum.inl a) (Sum.inl b) ↔ H.Adj a b) ∧
    ((oneStep H).Adj (Sum.inl a) (Sum.inr e) ↔ a ∈ e.1) ∧
    ((oneStep H).Adj (Sum.inr e) (Sum.inl a) ↔ a ∈ e.1) ∧
    (∀ e1 e2 : {x : Sym2 β // x ∈ H.edgeSet}, ¬ (oneStep H).Adj (Sum.inr e1) (Sum.inr e2))

theorem prove_claim_14 : claim_14 := by
  intro β H a b e
  refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, ?_⟩
  intro e1 e2 h
  exact h

def claim_15 : Prop :=
  ∀ {β : Type u} [Finite β] (H : SimpleGraph β), Nat.card (β ⊕ {x : Sym2 β // x ∈ H.edgeSet}) = Nat.card β + edgeCardVal H

theorem prove_claim_15 : claim_15 := by
  intro β _inst H
  rw [Nat.card_sum]
  rfl
theorem refute_claim_5 : ¬claim_5.{u} := by
  intro h
  have hconn : (SimpleGraph.completeGraph (ULift.{u} (Fin 2))).Connected := by simp
  have hcard : Nat.card (ULift.{u} (Fin 2)) = 2 := by simp [Nat.card_eq_fintype_card, Fintype.card_ulift]
  have hedge : edgeCardVal (SimpleGraph.completeGraph (ULift.{u} (Fin 2))) = 1 := by
    rw [edgeCardVal, Nat.card_eq_fintype_card]
    decide
  obtain ⟨h1, h2⟩ := h (SimpleGraph.completeGraph (ULift.{u} (Fin 2))) hconn inferInstance 0
  have hK0 : kemenyVal (triGraph (SimpleGraph.completeGraph (ULift.{u} (Fin 2))) 0) = kemenyVal (SimpleGraph.completeGraph (ULift.{u} (Fin 2))) := rfl
  rw [hK0] at h1
  rw [hcard, hedge] at h1 h2
  norm_num at h1 h2
  linarith

end Audit.A3036
