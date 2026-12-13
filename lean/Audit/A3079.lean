import Mathlib

set_option autoImplicit false

namespace Audit.A3079

open Classical

def HasDiameter {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ u v : V, G.dist u v ≤ d) ∧ (∃ u v : V, G.dist u v = d)

noncomputable def IsDistanceRegular {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) (b c : ℕ → ℕ) : Prop :=
  G.Connected ∧ HasDiameter G d ∧
  (∀ i ≤ d, ∀ u v : V, G.dist u v = i →
    (Finset.univ.filter (fun w : V => G.Adj v w ∧ G.dist u w = i + 1)).card = b i) ∧
  (∀ i, 1 ≤ i → i ≤ d → ∀ u v : V, G.dist u v = i →
    (Finset.univ.filter (fun w : V => G.Adj v w ∧ G.dist u w = i - 1)).card = c i)

def IsAssociationScheme {n d : ℕ} (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i a b, A i a b = 0 ∨ A i a b = 1) ∧
  A 0 = 1 ∧
  (∀ i, (A i).transpose = A i) ∧
  (∑ k : Fin (d + 1), A k = Matrix.of (fun _ _ => (1 : ℂ))) ∧
  (∀ i j : Fin (d + 1), ∃ p : Fin (d + 1) → ℤ, A i * A j = ∑ k, (p k : ℂ) • A k)

def BelongsToScheme {n d : ℕ} (X : SimpleGraph (Fin n))
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsAssociationScheme A ∧
  ∃ coeffs : Fin (d + 1) → ℂ, X.adjMatrix ℂ = ∑ k, coeffs k • A k

noncomputable def transitionMatrix {n : ℕ} (X : SimpleGraph (Fin n)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • X.adjMatrix ℂ)

def HasPSTAt {n : ℕ} (X : SimpleGraph (Fin n)) (τ : ℝ) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ ∃ lam : ℂ,
    (transitionMatrix X τ).mulVec (Pi.single u 1) = lam • Pi.single v 1

def IsFixedPointFreeInvolutionMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ u, σ u ≠ u) ∧
    (∀ u, σ (σ u) = u) ∧
    (∀ u v, T u v = if σ u = v then 1 else 0)

noncomputable def distMatrix {n : ℕ} (X : SimpleGraph (Fin n)) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun u v => if X.dist u v = k then (1 : ℂ) else 0)

def IsRFoldCoverOfComplete {V : Type*} [Fintype V] (X : SimpleGraph V) (n r : ℕ) : Prop :=
  ∃ π : V → Fin n,
    (∀ i : Fin n, (Finset.univ.filter (fun v => π v = i)).card = r) ∧
    (∀ u v : V, π u = π v → ¬ X.Adj u v) ∧
    (∀ i j : Fin n, i ≠ j →
      ∀ u : V, π u = i → ∃! v : V, π v = j ∧ X.Adj u v)

def distTwoGraph {V : Type*} (X : SimpleGraph V) : SimpleGraph V where
  Adj u v := X.dist u v = 2
  symm := ⟨fun _ _ h => by rw [SimpleGraph.dist_comm]; exact h⟩
  loopless := ⟨fun u h => by simp at h⟩

def IsPermutationMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, M i j = if σ i = j then 1 else 0

def claim_1 : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) (b c : ℕ → ℕ),
    1 ≤ d →
    IsDistanceRegular G d b c →
    b 1 < b 0 ∧
    (∀ i, 1 ≤ i → i + 1 < d → b (i + 1) ≤ b i) ∧
    0 < b (d - 1) ∧
    c 1 = 1 ∧
    (∀ i, 1 ≤ i → i < d → c i ≤ c (i + 1)) ∧
    c d ≤ b 0

def claim_2 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n)) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) (τ : ℝ),
    BelongsToScheme X A →
    HasPSTAt X τ →
    ∃ (T : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ),
      IsFixedPointFreeInvolutionMatrix T ∧
      transitionMatrix X τ = lam • T ∧
      (∃ k : Fin (d + 1), T = A k) ∧
      (∀ (b c : ℕ → ℕ), IsDistanceRegular X d b c →
        (∀ u : Fin n, ∃! v : Fin n, X.dist u v = d) ∧ T = distMatrix X d)

noncomputable def IsDRCoverOfComplete {V : Type*} [Fintype V]
    (X : SimpleGraph V) (n r c : ℕ) : Prop :=
  IsRFoldCoverOfComplete X n r ∧
  IsDistanceRegular X 3
    (fun i => match i with | 0 => n - 1 | 1 => (r - 1) * c | 2 => 1 | _ => 0)
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => c | 3 => n - 1 | _ => 0)

def claim_3 : Prop :=
  ∀ (m n c : ℕ) (X : SimpleGraph (Fin m)),
    IsDRCoverOfComplete X n 2 c →
    ∃ c' : ℕ,
      IsDRCoverOfComplete (distTwoGraph X) n 2 c' ∧
      ((n : ℤ) - 2 * (c' : ℤ) - 2) = -((n : ℤ) - 2 * (c : ℤ) - 2)

def claim_4 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    M.transpose = M →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    (∀ i j : Fin n, 0 ≤ M i j) →
    (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' M) μ → μ = 1 ∨ μ = -1) →
    IsPermutationMatrix M

-- ========================
-- Helper lemmas for distance-regular graphs & Proof of claim_1 (Proposition 3.1)
-- ========================

theorem dist_eq_zero_iff_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} : G.dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    exact (SimpleGraph.Reachable.dist_eq_zero_iff (hconn u v)).mp h
  · rintro rfl
    exact SimpleGraph.dist_self

theorem dist_eq_one_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    G.dist u v = 1 ↔ G.Adj u v :=
  SimpleGraph.dist_eq_one_iff_adj

theorem dist_triangle_of_connected {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  calc G.dist u w ≤ (p.append q).length := SimpleGraph.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

theorem exists_step_closer {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {k : ℕ} (hk : 1 ≤ k) (hdist : G.dist u v = k) :
    ∃ w : V, G.Adj u w ∧ G.dist w v = k - 1 := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [hdist] at hp
  cases p with
  | nil => simp at hp; omega
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, ?_⟩
    have hq_len : q.length = k - 1 := by simp at hp; omega
    have hle : G.dist w v ≤ k - 1 := hq_len ▸ SimpleGraph.dist_le q
    have htri : G.dist u v ≤ G.dist u w + G.dist w v :=
      dist_triangle_of_connected hconn u w v
    have huw : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega

theorem exists_pair_of_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {d : ℕ} (hd : HasDiameter G d) :
    ∀ i ≤ d, ∃ u v : V, G.dist u v = i := by
  intro i hi
  obtain ⟨u, v, huv⟩ := hd.2
  have hwalk : ∀ (k : ℕ) (x y : V), G.dist x y = k → ∀ j ≤ k, ∃ z : V, G.dist z y = j := by
    intro k
    induction k with
    | zero =>
      intro x y hxy j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨y, SimpleGraph.dist_self⟩
    | succ k ih =>
      intro x y hxy j hj
      by_cases hjk : j = k + 1
      · subst hjk; exact ⟨x, hxy⟩
      · obtain ⟨w, _, hwy⟩ := exists_step_closer hconn (by omega) hxy
        exact ih w y (by simpa using hwy) j (by omega)
  obtain ⟨z, hz⟩ := hwalk d u v huv i hi
  exact ⟨z, v, hz⟩

theorem dist_le_succ_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x y z : V} (hadj : G.Adj y z) : G.dist x z ≤ G.dist x y + 1 := by
  have htri := dist_triangle_of_connected hconn x y z
  have hyz : G.dist y z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  omega

theorem dist_ge_pred_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x y z : V} (hadj : G.Adj y z) : G.dist x y ≤ G.dist x z + 1 := by
  exact dist_le_succ_of_adj hconn hadj.symm

theorem prove_claim_1 : claim_1 := by
  intro n d G b c hd1 hdrg
  rcases hdrg with ⟨hconn, hdiam, hb, hc⟩
  have hb_step : ∀ i, 1 ≤ i → i ≤ d → b i ≤ b (i - 1) := by
    intro i hi1 hid
    obtain ⟨u, v, huv⟩ := exists_pair_of_dist_le hconn hdiam i hid
    obtain ⟨w, huw, hwv⟩ := exists_step_closer hconn hi1 huv
    rw [← hb i hid u v huv, ← hb (i - 1) (by omega) w v hwv]
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 : G.dist w x ≤ G.dist w v + 1 := dist_le_succ_of_adj hconn hx.1
    have h2 : G.dist u x ≤ G.dist u w + G.dist w x :=
      dist_triangle_of_connected hconn u w x
    have huw1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw
    omega
  have hb1_lt_b0 : b 1 < b 0 := by
    obtain ⟨u, v, huv⟩ := exists_pair_of_dist_le hconn hdiam 1 hd1
    have hu_adj : G.Adj v u := (SimpleGraph.dist_eq_one_iff_adj.mp huv).symm
    rw [← hb 1 hd1 u v huv, ← hb 0 (Nat.zero_le d) v v SimpleGraph.dist_self]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, SimpleGraph.dist_eq_one_iff_adj.mpr hx.1⟩
    · intro heq
      have hu_in : u ∈ Finset.univ.filter (fun w : Fin n => G.Adj v w ∧ G.dist v w = 0 + 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hu_adj, SimpleGraph.dist_eq_one_iff_adj.mpr hu_adj⟩
      rw [← heq] at hu_in
      have hdist_u := (Finset.mem_filter.mp hu_in).2.2
      simp at hdist_u
  have hb_last_pos : 0 < b (d - 1) := by
    obtain ⟨u, v, huv⟩ := hdiam.2
    obtain ⟨w, hvw, hwu⟩ := exists_step_closer hconn hd1 (by rw [SimpleGraph.dist_comm]; exact huv)
    have huw : G.dist u w = d - 1 := by rw [SimpleGraph.dist_comm]; exact hwu
    rw [← hb (d - 1) (by omega) u w huw]
    refine Finset.card_pos.mpr ⟨v, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hvw.symm, by omega⟩
  have hc1_eq : c 1 = 1 := by
    obtain ⟨u, v, huv⟩ := exists_pair_of_dist_le hconn hdiam 1 hd1
    rw [← hc 1 le_rfl hd1 u v huv]
    have hset : Finset.univ.filter (fun w : Fin n => G.Adj v w ∧ G.dist u w = 1 - 1) = {u} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.sub_self]
      constructor
      · intro h; exact ((dist_eq_zero_iff_of_connected hconn).mp h.2).symm
      · rintro rfl; exact ⟨(SimpleGraph.dist_eq_one_iff_adj.mp huv).symm, SimpleGraph.dist_self⟩
    rw [hset, Finset.card_singleton]
  have hc_step : ∀ i, 1 ≤ i → i < d → c i ≤ c (i + 1) := by
    intro i hi1 hid
    obtain ⟨u, v, huv⟩ := exists_pair_of_dist_le hconn hdiam (i + 1) (by omega)
    obtain ⟨w, huw, hwv⟩ := exists_step_closer hconn (by omega) huv
    have hwv' : G.dist w v = i := by simpa using hwv
    rw [← hc i hi1 (by omega) w v hwv', ← hc (i + 1) (by omega) (by omega) u v huv]
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 : G.dist u x ≤ G.dist u w + G.dist w x :=
      dist_triangle_of_connected hconn u w x
    have huw1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw
    have h2 : G.dist u v ≤ G.dist u x + 1 := dist_ge_pred_of_adj hconn hx.1
    omega
  have hcd_le_b0 : c d ≤ b 0 := by
    obtain ⟨u, v, huv⟩ := hdiam.2
    rw [← hc d hd1 le_rfl u v huv, ← hb 0 (Nat.zero_le d) v v SimpleGraph.dist_self]
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, SimpleGraph.dist_eq_one_iff_adj.mpr hx.1⟩
  refine ⟨hb1_lt_b0, ?_, hb_last_pos, hc1_eq, hc_step, hcd_le_b0⟩
  intro i hi1 hid
  have := hb_step (i + 1) (by omega) (by omega)
  simpa using this

-- ========================
-- Proof of claim_2 (Theorem 4.1)
-- ========================

theorem scheme_disjoint_support {n d : ℕ} {A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hsch : IsAssociationScheme A) (a b : Fin n) :
    ∃! k : Fin (d + 1), A k a b = 1 := by
  rcases hsch with ⟨h01, _, _, hsum, _⟩
  have hsum_ab : ∑ k : Fin (d + 1), A k a b = 1 := by
    have := congrFun (congrFun hsum a) b
    simpa [Matrix.sum_apply] using this
  have hex : ∃ k : Fin (d + 1), A k a b = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ k : Fin (d + 1), A k a b = 0 := fun k => by
      rcases h01 k a b with h0 | h1
      · exact h0
      · exact absurd h1 (hnone k)
    simp [hzero] at hsum_ab
  obtain ⟨k0, hk0⟩ := hex
  refine ⟨k0, hk0, ?_⟩
  intro k hk
  by_contra hne
  have hre : (∑ j : Fin (d + 1), (A j a b).re) = 1 := by
    have := congrArg Complex.re hsum_ab
    simpa using this
  have hnonneg : ∀ j : Fin (d + 1), 0 ≤ (A j a b).re := fun j => by
    rcases h01 j a b with h | h <;> simp [h]
  have hpair : (A k0 a b).re + (A k a b).re ≤ ∑ j : Fin (d + 1), (A j a b).re := by
    have hsub : ({k0, k} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnonneg j)
    rw [Finset.sum_pair (Ne.symm hne)] at hle
    exact hle
  rw [hk0, hk, hre] at hpair
  norm_num at hpair

theorem scheme_const_row_sum {n d : ℕ} {A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hsch : IsAssociationScheme A) (i : Fin (d + 1)) (a b : Fin n) :
    ∑ w : Fin n, A i a w = ∑ w : Fin n, A i b w := by
  have hJ : Matrix.of (fun _ _ : Fin n => (1 : ℂ)) = ∑ j : Fin (d + 1), A j := hsch.2.2.2.1.symm
  have hmul : ∃ c : Fin (d + 1) → ℂ, A i * Matrix.of (fun _ _ : Fin n => (1 : ℂ)) = ∑ k, c k • A k := by
    choose p hp using hsch.2.2.2.2 i
    refine ⟨fun k => ∑ j : Fin (d + 1), (p j k : ℂ), ?_⟩
    rw [hJ, Finset.mul_sum]
    calc ∑ j : Fin (d + 1), A i * A j
        = ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), (p j k : ℂ) • A k := by
          refine Finset.sum_congr rfl fun j _ => hp j
      _ = ∑ k : Fin (d + 1), ∑ j : Fin (d + 1), (p j k : ℂ) • A k := Finset.sum_comm
      _ = ∑ k : Fin (d + 1), (∑ j : Fin (d + 1), (p j k : ℂ)) • A k := by
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_smul ..).symm
  obtain ⟨c, hc⟩ := hmul
  have hdiag : ∀ x : Fin n, ∑ w : Fin n, A i x w = c 0 := by
    intro x
    have h1 : (A i * Matrix.of (fun _ _ : Fin n => (1 : ℂ))) x x = ∑ w : Fin n, A i x w := by
      simp [Matrix.mul_apply]
    rw [← h1, hc]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hA0 : A 0 x x = 1 := by rw [hsch.2.1]; simp
    have hAk : ∀ k : Fin (d + 1), k ≠ 0 → A k x x = 0 := by
      intro k hk
      rcases hsch.1 k x x with h0 | h1'
      · exact h0
      · exact absurd ((scheme_disjoint_support hsch x x).unique h1' hA0) hk
    rw [Finset.sum_eq_single 0]
    · rw [hA0, mul_one]
    · intro k _ hk; rw [hAk k hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hdiag a, hdiag b]

theorem bose_mesner_exp_mem {n d : ℕ} {A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hsch : IsAssociationScheme A) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∃ coeffs : Fin (d + 1) → ℂ, M = ∑ k, coeffs k • A k) :
    ∃ coeffs : Fin (d + 1) → ℂ, NormedSpace.exp M = ∑ k, coeffs k • A k := by
  let S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := Submodule.span ℂ (Set.range A)
  have hmem_span : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      X ∈ S ↔ ∃ coeffs : Fin (d + 1) → ℂ, X = ∑ k, coeffs k • A k := by
    intro X
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩
    · rintro ⟨f, hf⟩; exact ⟨f, hf.symm⟩
  let Alg : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := {
    carrier := S
    one_mem' := (hmem_span 1).mpr ⟨Pi.single 0 1, by simp [hsch.2.1]⟩
    mul_mem' := fun {X Y} hX hY => by
      obtain ⟨fx, rfl⟩ := (hmem_span X).mp hX
      obtain ⟨fy, rfl⟩ := (hmem_span Y).mp hY
      rw [Finset.sum_mul]
      refine S.sum_mem fun i _ => ?_
      rw [Finset.mul_sum]
      refine S.sum_mem fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul]
      refine S.smul_mem _ (S.smul_mem _ ?_)
      obtain ⟨p, hp⟩ := hsch.2.2.2.2 i j
      exact (hmem_span _).mpr ⟨fun k => (p k : ℂ), hp⟩
    zero_mem' := S.zero_mem
    add_mem' := fun hx hy => S.add_mem hx hy
    algebraMap_mem' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem r ((hmem_span 1).mpr ⟨Pi.single 0 1, by simp [hsch.2.1]⟩)
  }
  have hclosed : IsClosed (Alg : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    Submodule.closed_of_finiteDimensional S
  have hexp : NormedSpace.exp M ∈ Alg :=
    NormedSpace.exp_mem (s := Alg) hclosed ((hmem_span M).mpr hM)
  exact (hmem_span _).mp hexp

theorem transitionMatrix_unitary {n : ℕ} (X : SimpleGraph (Fin n)) (t : ℝ) :
    (transitionMatrix X t).conjTranspose * transitionMatrix X t = 1 ∧
    (transitionMatrix X t).transpose = transitionMatrix X t := by
  let B : Matrix (Fin n) (Fin n) ℂ := (Complex.I * (t : ℂ)) • X.adjMatrix ℂ
  have hsymm : B.transpose = B := by
    ext u v
    simp [B, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hconj : B.conjTranspose = -B := by
    ext u v
    simp only [B, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, SimpleGraph.adjMatrix_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
    by_cases h : X.Adj v u
    · simp [h, h.symm]
    · have h' : ¬ X.Adj u v := fun h1 => h h1.symm
      simp [h, h']
  constructor
  · unfold transitionMatrix
    change (NormedSpace.exp B).conjTranspose * NormedSpace.exp B = 1
    rw [← Matrix.exp_conjTranspose, hconj]
    have hcomm : Commute (-B) B := Commute.neg_left (Commute.refl B)
    rw [← Matrix.exp_add_of_commute (-B) B hcomm, neg_add_cancel, NormedSpace.exp_zero]
  · unfold transitionMatrix
    change (NormedSpace.exp B).transpose = NormedSpace.exp B
    rw [← Matrix.exp_transpose, hsymm]

theorem drg_exists_dist_eq {n : ℕ} {G : SimpleGraph (Fin n)} {d : ℕ} {b c : ℕ → ℕ}
    (hdrg : IsDistanceRegular G d b c) (hd1 : 1 ≤ d) (u : Fin n) :
    ∀ i ≤ d, ∃ v : Fin n, G.dist u v = i := by
  have hb_pos : ∀ j < d, 0 < b j := by
    have hc1 := prove_claim_1 n d G b c hd1 hdrg
    have hmono : ∀ j, j < d → b (d - 1) ≤ b j := by
      intro j hj
      have hdesc : ∀ k, k ≤ d - 1 - j → b (j + k) ≤ b j := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hstep : b (j + k + 1) ≤ b (j + k) := by
            by_cases h0 : j + k = 0
            · rw [h0]; exact le_of_lt hc1.1
            · exact hc1.2.1 (j + k) (by omega) (by omega)
          exact hstep.trans (ih (by omega))
      have := hdesc (d - 1 - j) le_rfl
      rw [show j + (d - 1 - j) = d - 1 by omega] at this
      exact this
    intro j hj
    exact lt_of_lt_of_le hc1.2.2.1 (hmono j hj)
  intro i
  induction i with
  | zero => intro _; exact ⟨u, SimpleGraph.dist_self⟩
  | succ i ih =>
    intro hid
    obtain ⟨w, hwu⟩ := ih (by omega)
    have hcard : (Finset.univ.filter (fun z : Fin n => G.Adj w z ∧ G.dist u z = i + 1)).card = b i :=
      hdrg.2.2.1 i (by omega) u w hwu
    have hne : (Finset.univ.filter (fun z : Fin n => G.Adj w z ∧ G.dist u z = i + 1)).Nonempty :=
      Finset.card_pos.mp (hcard.symm ▸ hb_pos i (by omega))
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (Finset.mem_filter.mp hz).2.2⟩

theorem drg_dist_scheme {n d : ℕ} (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ)
    (hdrg : IsDistanceRegular X d b c) :
    IsAssociationScheme (fun k : Fin (d + 1) => distMatrix X k.val) := by
  rcases hdrg with ⟨hconn, hdiam, hb, hc⟩
  let A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k => distMatrix X k.val
  have hA_01 : ∀ i a b, A i a b = 0 ∨ A i a b = 1 := by
    intro i a b; dsimp [A, distMatrix]; split_ifs <;> simp
  have hA_0 : A 0 = 1 := by
    ext a b
    simp only [A, distMatrix, Matrix.of_apply, Fin.val_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : X.dist a b ≠ 0 := fun h => hab ((dist_eq_zero_iff_of_connected hconn).mp h)
      simp [hab, hne]
  have hA_symm : ∀ i, (A i).transpose = A i := by
    intro i; ext a b
    simp only [A, distMatrix, Matrix.transpose_apply, Matrix.of_apply, SimpleGraph.dist_comm]
  have hA_sum : ∑ k : Fin (d + 1), A k = Matrix.of (fun _ _ => (1 : ℂ)) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.of_apply, A, distMatrix]
    let k0 : Fin (d + 1) := ⟨X.dist a b, Nat.lt_succ_of_le (hdiam.1 a b)⟩
    rw [Finset.sum_eq_single k0]
    · simp [k0]
    · intro k _ hk
      have hne : X.dist a b ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hA1_mul : ∀ i : Fin (d + 1),
      ∃ p : Fin (d + 1) → ℤ,
        X.adjMatrix ℂ * A i = ∑ k, (p k : ℂ) • A k := by
    intro i
    let a_val : ℕ → ℕ := fun k => b 0 - b k - (if k = 0 then 0 else c k)
    have ha_count : ∀ k ≤ d, ∀ u v : Fin n, X.dist u v = k →
        (Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k)).card = a_val k := by
      intro k hk u v huv
      have hdeg : (Finset.univ.filter (fun w : Fin n => X.Adj v w)).card = b 0 := by
        have := hb 0 (Nat.zero_le d) v v SimpleGraph.dist_self
        convert this using 2
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add,
          SimpleGraph.dist_eq_one_iff_adj, and_self]
      have hpart : Finset.univ.filter (fun w : Fin n => X.Adj v w) =
          Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k + 1) ∪
          (Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k) ∪
           if k = 0 then ∅ else Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k - 1)) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hadj
          have h1 := dist_le_succ_of_adj hconn (x := u) hadj
          have h2 := dist_ge_pred_of_adj hconn (x := u) hadj
          by_cases hk0 : k = 0
          · subst hk0
            have huv_eq : u = v := (dist_eq_zero_iff_of_connected hconn).mp huv
            subst huv_eq
            have : X.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            left; exact ⟨hadj, this⟩
          · simp only [hk0, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
            have hcases : X.dist u w = k + 1 ∨ X.dist u w = k ∨ X.dist u w = k - 1 := by omega
            rcases hcases with h | h | h
            · exact Or.inl ⟨hadj, h⟩
            · exact Or.inr (Or.inl ⟨hadj, h⟩)
            · exact Or.inr (Or.inr ⟨hadj, h⟩)
        · rintro (h | h | h)
          · exact h.1
          · exact h.1
          · split_ifs at h with hk0
            · exact absurd h (Finset.notMem_empty w)
            · exact (Finset.mem_filter.mp h).2.1
      have hdisj1 : Disjoint
          (Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k + 1))
          (Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k) ∪
           if k = 0 then ∅ else Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k - 1)) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hd1 := (Finset.mem_filter.mp hw1).2.2
        rcases Finset.mem_union.mp hw2 with hw2a | hw2b
        · have := (Finset.mem_filter.mp hw2a).2.2; omega
        · split_ifs at hw2b with hk0
          · exact Finset.notMem_empty w hw2b
          · have := (Finset.mem_filter.mp hw2b).2.2; omega
      have hdisj2 : Disjoint
          (Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k))
          (if k = 0 then ∅ else Finset.univ.filter (fun w : Fin n => X.Adj v w ∧ X.dist u w = k - 1)) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hd1 := (Finset.mem_filter.mp hw1).2.2
        split_ifs at hw2 with hk0
        · exact Finset.notMem_empty w hw2
        · have := (Finset.mem_filter.mp hw2).2.2; omega
      rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
          hb k hk u v huv] at hdeg
      by_cases hk0 : k = 0
      · subst hk0; simp [a_val] at hdeg ⊢; omega
      · simp only [hk0, ite_false] at hdeg ⊢
        rw [hc k (by omega) hk u v huv] at hdeg
        dsimp [a_val]; simp only [hk0, ite_false]; omega
    let p : Fin (d + 1) → ℤ := fun k =>
      if k.val = i.val + 1 then (c (i.val + 1) : ℤ)
      else if k.val = i.val then (a_val i.val : ℤ)
      else if k.val + 1 = i.val then (b (i.val - 1) : ℤ)
      else 0
    refine ⟨p, ?_⟩
    ext u v
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.adjMatrix_apply, A, distMatrix, Matrix.of_apply]
    let k0 : Fin (d + 1) := ⟨X.dist u v, Nat.lt_succ_of_le (hdiam.1 u v)⟩
    rw [Finset.sum_eq_single k0]
    · have hsum_lhs : ∑ w : Fin n, (if X.Adj u w then (1 : ℂ) else 0) * (if X.dist w v = i.val then 1 else 0) =
          ((Finset.univ.filter (fun w : Fin n => X.Adj u w ∧ X.dist v w = i.val)).card : ℂ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [SimpleGraph.dist_comm (u := w) (v := v)]
        split_ifs <;> simp_all
      rw [hsum_lhs]
      simp only [k0, ite_true, mul_one, p]
      have hvu : X.dist v u = X.dist u v := SimpleGraph.dist_comm
      by_cases h1 : X.dist u v = i.val + 1
      · simp only [h1, ite_true]
        have := hc (i.val + 1) (by omega) (by have := hdiam.1 u v; omega) v u (by omega)
        have hsub : i.val + 1 - 1 = i.val := by omega
        rw [hsub] at this
        rw [this]; push_cast; rfl
      · by_cases h2 : X.dist u v = i.val
        · simp only [h1, h2, ite_false, ite_true]
          have := ha_count i.val (Nat.lt_succ_iff.mp i.isLt) v u (by omega)
          rw [this, if_neg (by omega)]; push_cast; rfl
        · by_cases h3 : X.dist u v + 1 = i.val
          · simp only [h1, h2, h3, ite_false, ite_true]
            have := hb (i.val - 1) (by omega) v u (by omega)
            have hadd : i.val - 1 + 1 = i.val := by omega
            rw [hadd] at this
            rw [this]; push_cast; rfl
          · simp only [h1, h2, h3, ite_false, Int.cast_zero]
            have hempty : Finset.univ.filter (fun w : Fin n => X.Adj u w ∧ X.dist v w = i.val) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hle1 := dist_le_succ_of_adj hconn (x := v) hw.1
              have hle2 := dist_ge_pred_of_adj hconn (x := v) hw.1
              omega
            rw [hempty, Finset.card_empty, Nat.cast_zero]
    · intro k _ hk
      have hne : X.dist u v ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k0) h
  -- Now prove every A i is a rational polynomial in X.adjMatrix (actually integer linear combinations of products!)
  -- Even simpler: prove by induction on i that A i * A j is an integer linear combination of A k!
  -- Wait: use rational coeffs first? Actually p_{ij}^k are integers because A_i A_j is an integer matrix with disjoint 0-1 support!
  have hmul_int : ∀ i j : Fin (d + 1), ∃ p : Fin (d + 1) → ℤ, A i * A j = ∑ k, (p k : ℂ) • A k := by
    -- First show A i is in the ℚ-algebra generated by X.adjMatrix (hence commutes and stays in ℚ-span of A)!
    -- Actually prove by strong induction on i.val that A i * A j is in the ℚ-span of A, then extract integer p k!
    have hqspan : ∀ (m : ℕ) (hm : m ≤ d) (j : Fin (d + 1)),
        ∃ q : Fin (d + 1) → ℚ, A ⟨m, Nat.lt_succ_of_le hm⟩ * A j = ∑ k, (q k : ℂ) • A k := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm j
        cases m with
        | zero =>
          refine ⟨fun k => if k = j then 1 else 0, ?_⟩
          have h0 : A ⟨0, Nat.lt_succ_of_le hm⟩ = 1 := hA_0
          rw [h0, one_mul, Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ j) h
        | succ m' =>
          cases m' with
          | zero =>
            have hA1 : A ⟨1, Nat.lt_succ_of_le hm⟩ = X.adjMatrix ℂ := by
              ext u v; simp [A, distMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.dist_eq_one_iff_adj]
            rw [hA1]
            obtain ⟨p, hp⟩ := hA1_mul j
            exact ⟨fun k => (p k : ℚ), by simpa using hp⟩
          | succ m'' =>
            -- Use X.adjMatrix * A (m'' + 1) = c_{m''+2} A_{m''+2} + a_{m''+1} A_{m''+1} + b_{m''} A_{m''}
            have hcm : 0 < c (m'' + 2) := by
              have hd1 : 1 ≤ d := by omega
              have hc1 := prove_claim_1 n d X b c hd1 ⟨hconn, hdiam, hb, hc⟩
              have hmono : ∀ r, 1 ≤ r → r ≤ d → c 1 ≤ c r := by
                intro r hr1 hrd
                induction r with
                | zero => omega
                | succ r ih' =>
                  by_cases hr0 : r = 0
                  · subst hr0; exact le_rfl
                  · exact (ih' (by omega) (by omega)).trans (hc1.2.2.2.2.1 r (by omega) (by omega))
              have := hmono (m'' + 2) (by omega) hm
              omega
            obtain ⟨p1, hp1⟩ := hA1_mul ⟨m'' + 1, by omega⟩
            -- Check what p1 gives: we need the exact coefficient of A (m'' + 2) in X.adjMatrix * A (m'' + 1)!
            -- Better: prove the exact 3-term recurrence directly!
            let idx1 : Fin (d + 1) := ⟨m'' + 1, by omega⟩
            let idx2 : Fin (d + 1) := ⟨m'' + 2, Nat.lt_succ_of_le hm⟩
            let idx0 : Fin (d + 1) := ⟨m'', by omega⟩
            -- Extract A idx2 = (1 / c_{m''+2}) * (X.adjMatrix * A idx1 - ∑ k ≠ idx2, p1 k • A k)
            -- Check p1 idx2 = c (m'' + 2) by evaluating at a pair (u, v) with dist u v = m'' + 2!
            obtain ⟨u0, v0, huv0⟩ := exists_pair_of_dist_le hconn hdiam (m'' + 2) hm
            have hp1_val : (p1 idx2 : ℂ) = (c (m'' + 2) : ℂ) := by
              have hev := congrFun (congrFun hp1 u0) v0
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A, distMatrix, Matrix.of_apply] at hev
              rw [Finset.sum_eq_single idx2] at hev
              · simp only [idx2, huv0, ite_true, mul_one] at hev
                rw [← hev, Matrix.mul_apply]
                simp only [Matrix.of_apply]
                have hsum_lhs : ∑ w : Fin n, X.adjMatrix ℂ u0 w * (if X.dist w v0 = m'' + 1 then (1 : ℂ) else 0) =
                    ((Finset.univ.filter (fun w : Fin n => X.Adj u0 w ∧ X.dist v0 w = m'' + 1)).card : ℂ) := by
                  rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [SimpleGraph.dist_comm (u := w) (v := v0), SimpleGraph.adjMatrix_apply]
                  split_ifs <;> simp_all
                rw [hsum_lhs]
                have hcard := hc (m'' + 2) (by omega) hm v0 u0 (by rw [SimpleGraph.dist_comm]; exact huv0)
                have hsub : m'' + 2 - 1 = m'' + 1 := by omega
                rw [hsub] at hcard
                rw [hcard]
              · intro k _ hk
                have hne : X.dist u0 v0 ≠ k.val := fun h => hk (Fin.ext (by dsimp [idx2]; omega))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ idx2) h
            have hp1_zero_gt : ∀ k : Fin (d + 1), m'' + 2 < k.val → p1 k = 0 := by
              intro k hk
              obtain ⟨u1, v1, huv1⟩ := exists_pair_of_dist_le hconn hdiam k.val (Nat.lt_succ_iff.mp k.isLt)
              have hev := congrFun (congrFun hp1 u1) v1
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A, distMatrix, Matrix.of_apply] at hev
              rw [Finset.sum_eq_single k] at hev
              · simp only [huv1, ite_true, mul_one] at hev
                have hlhs : (X.adjMatrix ℂ * Matrix.of (fun u v => if X.dist u v = m'' + 1 then (1 : ℂ) else 0)) u1 v1 = 0 := by
                  rw [Matrix.mul_apply]
                  refine Finset.sum_eq_zero fun w _ => ?_
                  rw [SimpleGraph.adjMatrix_apply, Matrix.of_apply]
                  split_ifs with hadj hdw
                  · have htri := dist_ge_pred_of_adj hconn (x := v1) hadj
                    rw [SimpleGraph.dist_comm (u := v1) (v := u1),
                        SimpleGraph.dist_comm (u := v1) (v := w)] at htri
                    omega
                  · simp
                  · simp
                  · simp
                rw [hlhs] at hev
                exact Int.cast_eq_zero.mp hev.symm
              · intro k' _ hk'
                have hne : X.dist u1 v1 ≠ k'.val := fun h => hk' (Fin.ext (by omega))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ k) h
            have hAidx2 : (c (m'' + 2) : ℂ) • A idx2 =
                X.adjMatrix ℂ * A idx1 - ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k.val < m'' + 2), (p1 k : ℂ) • A k := by
              rw [hp1]
              have hsplit : ∑ k : Fin (d + 1), (p1 k : ℂ) • A k =
                  (p1 idx2 : ℂ) • A idx2 +
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k.val < m'' + 2), (p1 k : ℂ) • A k := by
                have hunion : (Finset.univ : Finset (Fin (d + 1))) =
                    insert idx2 (Finset.univ.filter (fun k : Fin (d + 1) => k.val < m'' + 2)) ∪
                    Finset.univ.filter (fun k : Fin (d + 1) => m'' + 2 < k.val) := by
                  ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_filter, true_and, true_iff]
                  by_cases hlt : k.val < m'' + 2
                  · exact Or.inl (Or.inr hlt)
                  · by_cases heq : k.val = m'' + 2
                    · exact Or.inl (Or.inl (Fin.ext heq))
                    · exact Or.inr (by omega)
                have hdisj1 : Disjoint
                    (insert idx2 (Finset.univ.filter (fun k : Fin (d + 1) => k.val < m'' + 2)))
                    (Finset.univ.filter (fun k : Fin (d + 1) => m'' + 2 < k.val)) := by
                  rw [Finset.disjoint_left]
                  intro k hk1 hk2
                  have hgt := (Finset.mem_filter.mp hk2).2
                  rcases Finset.mem_insert.mp hk1 with rfl | hlt
                  · simp [idx2] at hgt
                  · have := (Finset.mem_filter.mp hlt).2; omega
                have hnotmem : idx2 ∉ Finset.univ.filter (fun k : Fin (d + 1) => k.val < m'' + 2) := by
                  simp [idx2]
                conv_lhs => rw [hunion]
                rw [Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
                have hzero_gt : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => m'' + 2 < k.val), (p1 k : ℂ) • A k = 0 :=
                  Finset.sum_eq_zero fun k hk => by rw [hp1_zero_gt k (Finset.mem_filter.mp hk).2]; simp
                rw [hzero_gt, add_zero]
              rw [hsplit, hp1_val, add_sub_cancel_right]
            -- Now multiply both sides on the right by A j!
            obtain ⟨q1, hq1⟩ := ih (m'' + 1) (by omega) (by omega) j
            have hX_mul : ∃ qX : Fin (d + 1) → ℚ, X.adjMatrix ℂ * (A idx1 * A j) = ∑ k, (qX k : ℂ) • A k := by
              rw [hq1, Finset.mul_sum]
              choose pk hpk using hA1_mul
              refine ⟨fun r => ∑ k : Fin (d + 1), q1 k * (pk k r : ℚ), ?_⟩
              calc ∑ k : Fin (d + 1), X.adjMatrix ℂ * ((q1 k : ℂ) • A k)
                  = ∑ k : Fin (d + 1), (q1 k : ℂ) • (X.adjMatrix ℂ * A k) := by
                    refine Finset.sum_congr rfl fun k _ => Matrix.mul_smul _ _ _
                _ = ∑ k : Fin (d + 1), (q1 k : ℂ) • ∑ r : Fin (d + 1), (pk k r : ℂ) • A r := by
                    refine Finset.sum_congr rfl fun k _ => by rw [hpk k]
                _ = ∑ k : Fin (d + 1), ∑ r : Fin (d + 1), ((q1 k * (pk k r : ℚ) : ℚ) : ℂ) • A r := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Finset.smul_sum]
                    refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]; push_cast; rfl
                _ = ∑ r : Fin (d + 1), ∑ k : Fin (d + 1), ((q1 k * (pk k r : ℚ) : ℚ) : ℂ) • A r := Finset.sum_comm
                _ = ∑ r : Fin (d + 1), ((∑ k : Fin (d + 1), q1 k * (pk k r : ℚ) : ℚ) : ℂ) • A r := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [← Finset.sum_smul]; push_cast; rfl
            obtain ⟨qX, hqX⟩ := hX_mul
            have hlt_mul : ∀ k : Fin (d + 1), k.val < m'' + 2 →
                ∃ qk : Fin (d + 1) → ℚ, A k * A j = ∑ r, (qk r : ℂ) • A r := by
              intro k hk
              exact ih k.val hk (by omega) j
            let Slt := Finset.univ.filter (fun k : Fin (d + 1) => k.val < m'' + 2)
            have hsum_lt : ∃ qS : Fin (d + 1) → ℚ,
                (∑ k ∈ Slt, (p1 k : ℂ) • A k) * A j = ∑ r, (qS r : ℂ) • A r := by
              rw [Finset.sum_mul]
              have hterm : ∀ k ∈ Slt, ∃ qk : Fin (d + 1) → ℚ, ((p1 k : ℂ) • A k) * A j = ∑ r, (qk r : ℂ) • A r := by
                intro k hk
                obtain ⟨qk, hqk⟩ := hlt_mul k (Finset.mem_filter.mp hk).2
                refine ⟨fun r => (p1 k : ℚ) * qk r, ?_⟩
                rw [Matrix.smul_mul, hqk, Finset.smul_sum]
                refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]; push_cast; rfl
              have hterm_all : ∀ k : Fin (d + 1),
                  ∃ qk : Fin (d + 1) → ℚ, k ∈ Slt → ((p1 k : ℂ) • A k) * A j = ∑ r, (qk r : ℂ) • A r := by
                intro k
                by_cases hk : k ∈ Slt
                · obtain ⟨qk, hqk⟩ := hterm k hk
                  exact ⟨qk, fun _ => hqk⟩
                · exact ⟨fun _ => 0, fun h => absurd h hk⟩
              choose qk hqk using hterm_all
              refine ⟨fun r => ∑ k ∈ Slt, qk k r, ?_⟩
              calc ∑ k ∈ Slt, ((p1 k : ℂ) • A k) * A j
                  = ∑ k ∈ Slt, ∑ r : Fin (d + 1), (qk k r : ℂ) • A r :=
                    Finset.sum_congr rfl fun k hk => hqk k hk
                _ = ∑ r : Fin (d + 1), ∑ k ∈ Slt, (qk k r : ℂ) • A r := Finset.sum_comm
                _ = ∑ r : Fin (d + 1), ((∑ k ∈ Slt, qk k r : ℚ) : ℂ) • A r := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [← Finset.sum_smul]; push_cast; rfl
            obtain ⟨qS, hqS⟩ := hsum_lt
            have hmul_eq : (c (m'' + 2) : ℂ) • (A idx2 * A j) =
                ∑ r : Fin (d + 1), ((qX r - qS r : ℚ) : ℂ) • A r := by
              rw [← Matrix.smul_mul, hAidx2, sub_mul, Matrix.mul_assoc, hqX, hqS, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by rw [← sub_smul]; push_cast; rfl
            have hcne : (c (m'' + 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            refine ⟨fun r => (qX r - qS r) / (c (m'' + 2) : ℚ), ?_⟩
            calc A idx2 * A j
                = (c (m'' + 2) : ℂ)⁻¹ • ((c (m'' + 2) : ℂ) • (A idx2 * A j)) := by
                  rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
              _ = (c (m'' + 2) : ℂ)⁻¹ • ∑ r, ((qX r - qS r : ℚ) : ℂ) • A r := by rw [hmul_eq]
              _ = ∑ r, (((qX r - qS r) / (c (m'' + 2) : ℚ) : ℚ) : ℂ) • A r := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [smul_smul]; push_cast; ring_nf
    intro i j
    obtain ⟨q, hq⟩ := hqspan i.val (Nat.lt_succ_iff.mp i.isLt) j
    have hq_int : ∀ k : Fin (d + 1), ∃ p : ℤ, (q k : ℂ) = (p : ℂ) ∨ A k = 0 := by
      intro k
      by_cases hAk : A k = 0
      · exact ⟨0, Or.inr hAk⟩
      · obtain ⟨u, v, huv⟩ : ∃ u v : Fin n, A k u v ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hAk (Matrix.ext hnone)
        have hAuv : A k u v = 1 := by
          rcases hA_01 k u v with h0 | h1
          · exact absurd h0 huv
          · exact h1
        have hev := congrFun (congrFun hq u) v
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hev
        have hother : ∀ r : Fin (d + 1), r ≠ k → A r u v = 0 := by
          intro r hr
          rcases hA_01 r u v with h0 | h1
          · exact h0
          · have hunique : ∃! l : Fin (d + 1), A l u v = 1 := by
              have hsum_uv : ∑ l : Fin (d + 1), A l u v = 1 := by
                have := congrFun (congrFun hA_sum u) v
                simpa [Matrix.sum_apply] using this
              refine ⟨k, hAuv, ?_⟩
              intro l hl
              by_contra hlk
              have hre : (∑ m : Fin (d + 1), (A m u v).re) = 1 := by
                have := congrArg Complex.re hsum_uv; simpa using this
              have hnn : ∀ m, 0 ≤ (A m u v).re := fun m => by rcases hA_01 m u v with h | h <;> simp [h]
              have hpair := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ ({k, l} : Finset (Fin (d + 1)))) (fun m _ _ => hnn m)
              rw [Finset.sum_pair (Ne.symm hlk), hAuv, hl, hre] at hpair
              norm_num at hpair
            exact absurd (hunique.unique h1 hAuv) hr
        rw [Finset.sum_eq_single k] at hev
        · rw [hAuv, mul_one] at hev
          have hcnt : (A i * A j) u v =
              ((Finset.univ.filter (fun w : Fin n => X.dist u w = i.val ∧ X.dist w v = j.val)).card : ℂ) := by
            rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp [A, distMatrix]; split_ifs <;> simp_all
          rw [hcnt] at hev
          exact ⟨((Finset.univ.filter (fun w : Fin n => X.dist u w = i.val ∧ X.dist w v = j.val)).card : ℤ),
            Or.inl (by simpa using hev.symm)⟩
        · intro r _ hr; rw [hother r hr, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
    choose p hp using hq_int
    refine ⟨p, ?_⟩
    rw [hq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hp k with heq | hzero
    · rw [heq]
    · rw [hzero, smul_zero, smul_zero]
  exact ⟨hA_01, hA_0, hA_symm, hA_sum, hmul_int⟩

theorem pst_gives_involution_class {n d : ℕ} {X : SimpleGraph (Fin n)}
    {A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ} {τ : ℝ}
    (hbel : BelongsToScheme X A) (hpst : HasPSTAt X τ) :
    ∃ (k0 : Fin (d + 1)) (lam : ℂ),
      IsFixedPointFreeInvolutionMatrix (A k0) ∧
      transitionMatrix X τ = lam • A k0 ∧
      lam ≠ 0 := by
  obtain ⟨hsch, coeffs, hXadj⟩ := hbel
  obtain ⟨u, v, huv, lam, hUuv⟩ := hpst
  have hM_span : ∃ c : Fin (d + 1) → ℂ, (Complex.I * (τ : ℂ)) • X.adjMatrix ℂ = ∑ k, c k • A k := by
    refine ⟨fun k => (Complex.I * (τ : ℂ)) * coeffs k, ?_⟩
    rw [hXadj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  obtain ⟨α, hU_span⟩ := bose_mesner_exp_mem hsch hM_span
  change transitionMatrix X τ = ∑ k, α k • A k at hU_span
  have hunit := transitionMatrix_unitary X τ
  have hcol : ∀ w : Fin n, transitionMatrix X τ w u = if w = v then lam else 0 := by
    intro w
    have h1 := congrFun hUuv w
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul] at h1
    simpa [eq_comm] using h1
  have hrow : ∀ w : Fin n, transitionMatrix X τ u w = if w = v then lam else 0 := by
    intro w
    have htr := congrFun (congrFun hunit.2 w) u
    simp only [Matrix.transpose_apply] at htr
    rw [htr]
    exact hcol w
  have hlam_norm : ‖lam‖ = 1 := by
    have h1 := congrFun (congrFun hunit.1 u) u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single v] at h1
    · rw [hcol v, if_pos rfl] at h1
      have hnsq : (‖lam‖ : ℝ) ^ 2 = 1 := by
        have hre := congrArg Complex.re h1
        have hcc : star lam * lam = ((Complex.normSq lam : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hcc, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
        exact hre
      have hnn : 0 ≤ ‖lam‖ := norm_nonneg lam
      nlinarith
    · intro w _ hwv; rw [hcol w, if_neg hwv]; simp
    · intro h; exact absurd (Finset.mem_univ v) h
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam_norm; norm_num at hlam_norm
  obtain ⟨k0, hk0_one, hk0_uniq⟩ := scheme_disjoint_support hsch u v
  have hα_k0 : α k0 = lam := by
    have hev := congrFun (congrFun hU_span u) v
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hev
    rw [Finset.sum_eq_single k0] at hev
    · rw [hk0_one, mul_one] at hev
      have hr := hrow v
      simp only [ite_true] at hr
      rw [hr] at hev
      exact hev.symm
    · intro k _ hk
      have hzero : A k u v = 0 := by
        rcases hsch.1 k u v with h0 | h1
        · exact h0
        · exact absurd (hk0_uniq k h1) hk
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hα_other : ∀ k : Fin (d + 1), k ≠ k0 → α k • A k = 0 := by
    intro k hk
    by_cases hAk0 : A k = 0
    · rw [hAk0, smul_zero]
    · obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, A k a b ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hAk0 (Matrix.ext hnone)
      have hrow_a_ne : ∑ w : Fin n, A k a w ≠ 0 := by
        intro hsum0
        have hre : (∑ w : Fin n, (A k a w).re) = 0 := by
          have := congrArg Complex.re hsum0; simpa using this
        have hnn : ∀ w, 0 ≤ (A k a w).re := fun w => by rcases hsch.1 k a w with h | h <;> simp [h]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hnn w)).mp hre b (Finset.mem_univ b)
        rcases hsch.1 k a b with h | h
        · exact hab h
        · rw [h] at h0; norm_num at h0
      have hrow_u_ne : ∑ w : Fin n, A k u w ≠ 0 := by
        rw [scheme_const_row_sum hsch k u a]; exact hrow_a_ne
      obtain ⟨w, hw⟩ : ∃ w : Fin n, A k u w = 1 := by
        by_contra hnone; push Not at hnone
        apply hrow_u_ne
        refine Finset.sum_eq_zero fun w _ => ?_
        rcases hsch.1 k u w with h0 | h1
        · exact h0
        · exact absurd h1 (hnone w)
      have hwv : w ≠ v := fun h => hk (hk0_uniq k (h ▸ hw))
      have hαk : α k = 0 := by
        have hev := congrFun (congrFun hU_span u) w
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hev
        rw [Finset.sum_eq_single k] at hev
        · rw [hw, mul_one] at hev
          have hr := hrow w
          rw [if_neg hwv] at hr
          rw [hr] at hev
          exact hev.symm
        · intro r _ hr
          rcases hsch.1 r u w with h0 | h1
          · rw [h0, mul_zero]
          · exact absurd ((scheme_disjoint_support hsch u w).unique h1 hw) hr
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hαk, zero_smul]
  have hU_eq : transitionMatrix X τ = lam • A k0 := by
    rw [hU_span]
    rw [Finset.sum_eq_single k0]
    · rw [hα_k0]
    · intro k _ hk; exact hα_other k hk
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hrow_sum_u : ∑ w : Fin n, A k0 u w = 1 := by
    have hmul_sum : lam * ∑ w : Fin n, A k0 u w = lam := by
      rw [Finset.mul_sum]
      calc ∑ w : Fin n, lam * A k0 u w
          = ∑ w : Fin n, transitionMatrix X τ u w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            have := congrFun (congrFun hU_eq u) w
            simpa using this.symm
        _ = ∑ w : Fin n, if w = v then lam else 0 := Finset.sum_congr rfl fun w _ => hrow w
        _ = lam := by simp
    exact mul_left_cancel₀ hlam_ne (by simpa using hmul_sum)
  have hrow_sum : ∀ a : Fin n, ∑ w : Fin n, A k0 a w = 1 := fun a => by
    rw [scheme_const_row_sum hsch k0 a u, hrow_sum_u]
  have huniq : ∀ a : Fin n, ∃! w : Fin n, A k0 a w = 1 := by
    intro a
    have hsum := hrow_sum a
    have hex : ∃ w : Fin n, A k0 a w = 1 := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ w : Fin n, A k0 a w = 0 := Finset.sum_eq_zero fun w _ => by
        rcases hsch.1 k0 a w with h | h
        · exact h
        · exact absurd h (hnone w)
      rw [h0] at hsum; norm_num at hsum
    obtain ⟨w0, hw0⟩ := hex
    refine ⟨w0, hw0, ?_⟩
    intro w hw
    by_contra hne
    have hre : (∑ x : Fin n, (A k0 a x).re) = 1 := by
      have := congrArg Complex.re hsum; simpa using this
    have hnn : ∀ x, 0 ≤ (A k0 a x).re := fun x => by rcases hsch.1 k0 a x with h | h <;> simp [h]
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({w0, w} : Finset (Fin n))) (fun x _ _ => hnn x)
    rw [Finset.sum_pair (Ne.symm hne), hw0, hw, hre] at hpair
    norm_num at hpair
  choose σ hσ_one hσ_uniq using huniq
  have hσ_invol : ∀ a : Fin n, σ (σ a) = a := by
    intro a
    have hsym : A k0 (σ a) a = 1 := by
      have htr := congrFun (congrFun (hsch.2.2.1 k0) a) (σ a)
      simp only [Matrix.transpose_apply] at htr
      rw [htr]
      exact hσ_one a
    exact (hσ_uniq (σ a) a hsym).symm
  let perm : Equiv.Perm (Fin n) := {
    toFun := σ
    invFun := σ
    left_inv := hσ_invol
    right_inv := hσ_invol
  }
  have hk0_ne0 : k0 ≠ 0 := by
    intro h0
    subst h0
    rw [hsch.2.1] at hk0_one
    simp [Matrix.one_apply, huv] at hk0_one
  have hfpfree : ∀ a : Fin n, perm a ≠ a := by
    intro a ha
    have ha' : σ a = a := ha
    have hdiag1 : A k0 a a = 1 := by
      have h1 := hσ_one a
      rw [ha'] at h1
      exact h1
    have hdiag0 : A 0 a a = 1 := by rw [hsch.2.1]; simp
    exact hk0_ne0 ((scheme_disjoint_support hsch a a).unique hdiag1 hdiag0)
  have hT_eq : ∀ a b : Fin n, A k0 a b = if perm a = b then 1 else 0 := by
    intro a b
    by_cases h : perm a = b
    · rw [if_pos h, ← h]; exact hσ_one a
    · rw [if_neg h]
      rcases hsch.1 k0 a b with h0 | h1
      · exact h0
      · exact absurd (hσ_uniq a b h1).symm h
  exact ⟨k0, lam, ⟨perm, hfpfree, hσ_invol, hT_eq⟩, hU_eq, hlam_ne⟩

theorem prove_claim_2 : claim_2 := by
  intro n d X A τ hbel hpst
  obtain ⟨k0, lam, hinv, hUeq, hlam_ne⟩ := pst_gives_involution_class hbel hpst
  refine ⟨A k0, lam, hinv, hUeq, ⟨k0, rfl⟩, ?_⟩
  intro b c hdrg
  have hd1 : 1 ≤ d := by
    obtain ⟨u, v, huv, _, _⟩ := hpst
    have hpos : 0 < X.dist u v := Nat.pos_of_ne_zero fun h => huv ((dist_eq_zero_iff_of_connected hdrg.1).mp h)
    have hle := hdrg.2.1.1 u v
    omega
  have hdsch : IsAssociationScheme (fun k : Fin (d + 1) => distMatrix X k.val) :=
    drg_dist_scheme X b c hdrg
  have hdbel : BelongsToScheme X (fun k : Fin (d + 1) => distMatrix X k.val) := by
    refine ⟨hdsch, Pi.single ⟨1, by omega⟩ 1, ?_⟩
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp only [Pi.single_eq_same, one_smul]
      ext u v
      simp [SimpleGraph.adjMatrix_apply, distMatrix, SimpleGraph.dist_eq_one_iff_adj]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨kd, lam', hinv', hUeq', hlam'_ne⟩ := pst_gives_involution_class hdbel hpst
  have hT_eq_kd : A k0 = distMatrix X kd.val := by
    ext u v
    have heq := congrFun (congrFun (hUeq.symm.trans hUeq') u) v
    simp only [Matrix.smul_apply, smul_eq_mul] at heq
    have hA1 : A k0 u v = 0 ∨ A k0 u v = 1 := hbel.1.1 k0 u v
    have hB1 : distMatrix X kd.val u v = 0 ∨ distMatrix X kd.val u v = 1 := hdsch.1 kd u v
    rcases hA1 with h0 | h1 <;> rcases hB1 with g0 | g1
    · rw [h0, g0]
    · rw [h0, g1, mul_zero, mul_one] at heq; exact absurd heq.symm hlam'_ne
    · rw [h1, g0, mul_one, mul_zero] at heq; exact absurd heq hlam_ne
    · rw [h1, g1]
  -- Prove kd.val = d!
  have hkd_pos : 1 ≤ kd.val := by
    rcases hinv' with ⟨σ, hfp, _, hmat⟩
    obtain ⟨u, _, _, _, _⟩ := hpst
    have h1 : distMatrix X kd.val u (σ u) = 1 := by rw [hmat]; simp
    dsimp [distMatrix] at h1
    split_ifs at h1 with hdist
    · have hne : X.dist u (σ u) ≠ 0 := fun h => (hfp u).symm ((dist_eq_zero_iff_of_connected hdrg.1).mp h)
      omega
    · norm_num at h1
  have hkd_eq_d : kd.val = d := by
    by_contra hne
    have hlt : kd.val < d := by have := kd.isLt; omega
    have hd2 : 2 ≤ d := by omega
    obtain ⟨u, _, _, _, _⟩ := hpst
    rcases hinv' with ⟨σ, hfp, _, hmat⟩
    have huniq_kd : ∀ w : Fin n, X.dist u w = kd.val ↔ w = σ u := by
      intro w
      have hmw := hmat u w
      dsimp [distMatrix] at hmw
      constructor
      · intro hdw
        rw [if_pos hdw] at hmw
        by_contra hne'
        rw [if_neg (Ne.symm hne')] at hmw
        norm_num at hmw
      · rintro rfl
        rw [if_pos rfl] at hmw
        by_contra hdw
        rw [if_neg hdw] at hmw
        norm_num at hmw
    have hdist_u_su : X.dist u (σ u) = kd.val := (huniq_kd (σ u)).mpr rfl
    obtain ⟨w, hw_adj, hw_dist⟩ := exists_step_closer hdrg.1 hkd_pos
      (by rw [SimpleGraph.dist_comm]; exact hdist_u_su)
    have huw : X.dist u w = kd.val - 1 := by rw [SimpleGraph.dist_comm]; exact hw_dist
    have hb_pred : b (kd.val - 1) = 1 := by
      rw [← hdrg.2.2.1 (kd.val - 1) (by omega) u w huw]
      have hset : Finset.univ.filter (fun z : Fin n => X.Adj w z ∧ X.dist u z = kd.val - 1 + 1) = {σ u} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hadd : kd.val - 1 + 1 = kd.val := by omega
        rw [hadd]
        constructor
        · intro h; exact (huniq_kd z).mp h.2
        · rintro rfl; exact ⟨hw_adj.symm, hdist_u_su⟩
      rw [hset, Finset.card_singleton]
    have hc1 := prove_claim_1 n d X b c hd1 hdrg
    have hb_ge1 : ∀ j, j < d → 1 ≤ b j := by
      intro j hj
      have hdesc : ∀ r, r ≤ d - 1 - j → b (j + r) ≤ b j := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ihr =>
          intro hr
          have hstep : b (j + r + 1) ≤ b (j + r) := by
            by_cases h0 : j + r = 0
            · rw [h0]; exact le_of_lt hc1.1
            · exact hc1.2.1 (j + r) (by omega) (by omega)
          exact hstep.trans (ihr (by omega))
      have h1 := hdesc (d - 1 - j) le_rfl
      rw [show j + (d - 1 - j) = d - 1 by omega] at h1
      omega
    have hb0_ge2 : 2 ≤ b 0 := by
      have := hb_ge1 1 (by omega)
      have := hc1.1
      omega
    have hkd_ge2 : 2 ≤ kd.val := by
      by_contra h1
      have hkd1 : kd.val = 1 := by omega
      rw [hkd1] at hb_pred
      simp at hb_pred
      omega
    have hb_eq1_tail : ∀ j, kd.val ≤ j → j < d → b j = 1 := by
      intro j hj1 hjd
      have hle : b j ≤ b (kd.val - 1) := by
        have hdesc : ∀ r, r ≤ j - (kd.val - 1) → b (kd.val - 1 + r) ≤ b (kd.val - 1) := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ihr =>
            intro hr
            exact (hc1.2.1 (kd.val - 1 + r) (by omega) (by omega)).trans (ihr (by omega))
        have := hdesc (j - (kd.val - 1)) le_rfl
        rw [show kd.val - 1 + (j - (kd.val - 1)) = j by omega] at this
        exact this
      have hge := hb_ge1 j hjd
      omega
    have hatmost1 : ∀ j, kd.val ≤ j → j ≤ d →
        ∀ x y : Fin n, X.dist u x = j → X.dist u y = j → x = y := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro hj1 hjd x y hx hy
        by_cases hjeq : j + 1 = kd.val
        · rw [hjeq] at hx hy
          rw [(huniq_kd x).mp hx, (huniq_kd y).mp hy]
        · obtain ⟨px, hpx_adj, hpx_dist⟩ := exists_step_closer hdrg.1 (by omega)
            (show X.dist x u = j + 1 by rw [SimpleGraph.dist_comm]; exact hx)
          obtain ⟨py, hpy_adj, hpy_dist⟩ := exists_step_closer hdrg.1 (by omega)
            (show X.dist y u = j + 1 by rw [SimpleGraph.dist_comm]; exact hy)
          have hpxu : X.dist u px = j := by rw [SimpleGraph.dist_comm]; simpa using hpx_dist
          have hpyu : X.dist u py = j := by rw [SimpleGraph.dist_comm]; simpa using hpy_dist
          have hpeq : px = py := ih (by omega) (by omega) px py hpxu hpyu
          subst hpeq
          have hcard : (Finset.univ.filter (fun z : Fin n => X.Adj px z ∧ X.dist u z = j + 1)).card = 1 := by
            rw [hdrg.2.2.1 j (by omega) u px hpxu, hb_eq1_tail j (by omega) (by omega)]
          obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hcard
          have hx_in : x ∈ ({z0} : Finset (Fin n)) := hz0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx_adj.symm, hx⟩
          have hy_in : y ∈ ({z0} : Finset (Fin n)) := hz0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpy_adj.symm, hy⟩
          rw [Finset.mem_singleton.mp hx_in, Finset.mem_singleton.mp hy_in]
    obtain ⟨z, hz⟩ := drg_exists_dist_eq hdrg hd1 u d le_rfl
    obtain ⟨zp, hzp⟩ := drg_exists_dist_eq hdrg hd1 u (d - 1) (by omega)
    have hdeg_z : (Finset.univ.filter (fun y : Fin n => X.Adj z y ∧ X.dist z y = 0 + 1)).card ≤ 1 := by
      have hsub : Finset.univ.filter (fun y : Fin n => X.Adj z y ∧ X.dist z y = 0 + 1) ⊆ {zp} := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_singleton]
        have h1 := dist_ge_pred_of_adj hdrg.1 (x := u) hy.1
        have h2 := hdrg.2.1.1 u y
        have hy_ne_z : y ≠ z := (X.ne_of_adj hy.1).symm
        have hdy_ne_d : X.dist u y ≠ d := fun h => hy_ne_z (hatmost1 d (by omega) le_rfl y z h hz)
        have hdy : X.dist u y = d - 1 := by omega
        exact hatmost1 (d - 1) (by omega) (by omega) y zp hdy hzp
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [hdrg.2.2.1 0 (Nat.zero_le d) z z SimpleGraph.dist_self] at hdeg_z
    omega
  rw [hT_eq_kd, hkd_eq_d]
  refine ⟨?_, rfl⟩
  intro u
  rcases hinv' with ⟨σ, _, _, hmat⟩
  refine ⟨σ u, ?_, ?_⟩
  · have h1 := hmat u (σ u)
    rw [if_pos rfl] at h1
    dsimp [distMatrix] at h1
    split_ifs at h1 with hdist
    · omega
    · norm_num at h1
  · intro v hv
    have h1 := hmat u v
    dsimp [distMatrix] at h1
    rw [if_pos (by omega)] at h1
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h1
    norm_num at h1

-- ========================
-- Proof of ¬ claim_3 (Refutation of Proposition 5.4 via Q_3)
-- ========================

def q3Adj (u v : Fin 8) : Bool :=
  let x := u.val ^^^ v.val
  (x == 1) || (x == 2) || (x == 4)

def q3Graph : SimpleGraph (Fin 8) where
  Adj u v := q3Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

def q3Dist (u v : Fin 8) : ℕ :=
  let x := u.val ^^^ v.val
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2)

theorem q3Graph_dist_eq (u v : Fin 8) : q3Graph.dist u v = q3Dist u v := by
  have h1 : ∀ a b : Fin 8, q3Dist a b = 0 ↔ a = b := by decide
  have h2 : ∀ a b : Fin 8, q3Dist a b = 1 ↔ q3Graph.Adj a b := by
    intro a b; dsimp [q3Graph]; revert a b; decide
  have h3 : ∀ a b : Fin 8, q3Graph.Adj a b → q3Dist a b = 1 := fun a b h => (h2 a b).mpr h
  have htri : ∀ a b c : Fin 8, q3Dist a c ≤ q3Dist a b + q3Dist b c := by decide
  have hle_walk : ∀ (a b : Fin 8) (p : q3Graph.Walk a b), q3Dist a b ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp [q3Dist]
    | @cons x y z hadj q ih =>
      have hxy := h3 x y hadj
      have := htri x y z
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hreach_exact : ∀ (k : ℕ) (a b : Fin 8), q3Dist a b = k →
      ∃ p : q3Graph.Walk a b, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      have heq := (h1 a b).mp hab
      subst heq
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ k ih =>
      intro a b hab
      have hstep : ∀ x y : Fin 8, q3Dist x y = k + 1 →
          ∃ w : Fin 8, q3Graph.Adj x w ∧ q3Dist w y = k := by
        intro x y hxy
        have hfin : ∃ w : Fin 8, q3Adj x w = true ∧ q3Dist w y = k := by
          have hk3 : k < 3 := by
            have hle3 : ∀ i j : Fin 8, q3Dist i j ≤ 3 := by decide
            have := hle3 x y; omega
          interval_cases k
          · revert x y hxy; decide
          · revert x y hxy; decide
          · revert x y hxy; decide
        exact hfin
      obtain ⟨w, hadj, hwy⟩ := hstep a b hab
      obtain ⟨q, hq⟩ := ih w b hwy
      exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩
  obtain ⟨p, hp⟩ := hreach_exact (q3Dist u v) u v rfl
  have hle : q3Graph.dist u v ≤ q3Dist u v := hp ▸ SimpleGraph.dist_le p
  have hreach : q3Graph.Reachable u v := ⟨p⟩
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge : q3Dist u v ≤ q3Graph.dist u v := hq ▸ hle_walk u v q
  omega

theorem refute_claim_3 : ¬ claim_3 := by
  intro hclaim
  let b : ℕ → ℕ := fun i => match i with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
  let c : ℕ → ℕ := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0
  have hconn : q3Graph.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hne : q3Dist u v ≤ 3 := by revert u v; decide
    have hreach : ∀ (k : ℕ) (a b : Fin 8), q3Dist a b = k → q3Graph.Reachable a b := by
      intro k
      induction k with
      | zero =>
        intro a b h
        have : a = b := by revert a b h; decide
        subst this; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro a b h
        have hstep : ∃ w : Fin 8, q3Adj a w = true ∧ q3Dist w b = k := by
          have hk3 : k < 3 := by
            have hle3 : ∀ i j : Fin 8, q3Dist i j ≤ 3 := by decide
            have := hle3 a b; omega
          interval_cases k <;> (revert a b h; decide)
        obtain ⟨w, hadj, hwb⟩ := hstep
        exact (SimpleGraph.Adj.reachable hadj).trans (ih w b hwb)
    exact hreach (q3Dist u v) u v rfl
  have hdrg : IsDistanceRegular q3Graph 3 b c := by
    have hfilter_len : ∀ (P : Fin 8 → Bool),
        (Finset.univ.filter (fun w : Fin 8 => P w = true)).card =
        ((List.finRange 8).filter P).length := by
      intro P
      have hnd : ((List.finRange 8).filter P).Nodup := (List.nodup_finRange 8).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext w
      simp [List.mem_toFinset, List.mem_filter]
    refine ⟨hconn, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro u v; rw [q3Graph_dist_eq]; revert u v; decide
    · exact ⟨0, 7, by rw [q3Graph_dist_eq]; decide⟩
    · intro i hi u v huv
      rw [q3Graph_dist_eq] at huv
      have hcard : (Finset.univ.filter (fun w : Fin 8 => q3Graph.Adj v w ∧ q3Graph.dist u w = i + 1)).card =
          ((List.finRange 8).filter (fun w : Fin 8 => q3Adj v w && (q3Dist u w == i + 1))).length := by
        rw [← hfilter_len]
        apply congrArg Finset.card
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
          q3Graph_dist_eq]
        rfl
      rw [hcard]
      clear hcard
      interval_cases i <;> (dsimp [b]; revert u v huv; decide)
    · intro i hi1 hi3 u v huv
      rw [q3Graph_dist_eq] at huv
      have hcard : (Finset.univ.filter (fun w : Fin 8 => q3Graph.Adj v w ∧ q3Graph.dist u w = i - 1)).card =
          ((List.finRange 8).filter (fun w : Fin 8 => q3Adj v w && (q3Dist u w == i - 1))).length := by
        rw [← hfilter_len]
        apply congrArg Finset.card
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
          q3Graph_dist_eq]
        rfl
      rw [hcard]
      clear hcard
      interval_cases i <;> (dsimp [c]; revert u v huv; decide)
  have hcov : IsRFoldCoverOfComplete q3Graph 4 2 := by
    let π : Fin 8 → Fin 4 := fun v => ⟨min v.val (7 - v.val), by omega⟩
    have hfilter_len : ∀ (P : Fin 8 → Bool),
        (Finset.univ.filter (fun w : Fin 8 => P w = true)).card =
        ((List.finRange 8).filter P).length := by
      intro P
      have hnd : ((List.finRange 8).filter P).Nodup := (List.nodup_finRange 8).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      apply congrArg Finset.card
      ext w; simp
    refine ⟨π, ?_, ?_, ?_⟩
    · intro i
      have hcard : (Finset.univ.filter (fun v : Fin 8 => π v = i)).card =
          ((List.finRange 8).filter (fun v : Fin 8 => π v == i)).length := by
        rw [← hfilter_len]
        apply congrArg Finset.card
        ext v; simp [beq_iff_eq]
      rw [hcard]
      clear hcard
      dsimp [π]; revert i; decide
    · intro u v hpi hadj
      dsimp [q3Graph, π] at hpi hadj
      revert u v hpi hadj; decide
    · intro i j hij u hu
      have hex : ∃ v : Fin 8, π v = j ∧ q3Adj u v = true ∧
          ∀ w : Fin 8, (π w = j ∧ q3Adj u w = true) → w = v := by
        dsimp [π] at hu ⊢
        revert i j hij u hu; decide
      obtain ⟨v, hv1, hv2, hv3⟩ := hex
      exact ⟨v, ⟨hv1, hv2⟩, fun w hw => hv3 w hw⟩
  obtain ⟨c', ⟨_, hdrg2⟩, _⟩ := hclaim 8 4 2 q3Graph ⟨hcov, hdrg⟩
  have hconn2 : (distTwoGraph q3Graph).Connected := hdrg2.1
  have hreach01 : (distTwoGraph q3Graph).Reachable 0 1 := hconn2 0 1
  obtain ⟨p⟩ := hreach01
  have hstep_all : ∀ x y : Fin 8, q3Dist x y = 2 → q3Dist 0 x % 2 = q3Dist 0 y % 2 := by decide
  have hpar : ∀ (a b : Fin 8), (distTwoGraph q3Graph).Walk a b → q3Dist 0 a % 2 = q3Dist 0 b % 2 := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons x y z hadj q ih =>
      have hxy : q3Dist x y = 2 := by
        have : q3Graph.dist x y = 2 := hadj
        rwa [q3Graph_dist_eq] at this
      exact (hstep_all x y hxy).trans ih
  have hcontra := hpar 0 1 p
  have hne : q3Dist 0 0 % 2 ≠ q3Dist 0 1 % 2 := by decide
  exact hne hcontra

-- ========================
-- Proof of claim_4 (Lemma 7.2)
-- ========================

theorem prove_claim_4 : claim_4 := by
  intro n M hsymm hrow hcol hnn heig
  have hHerm : M.IsHermitian := by
    change M.conjTranspose = M
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsymm
  have hMsq : M * M = 1 := by
    let b := hHerm.eigenvectorBasis
    have heig_pm : ∀ k : Fin n, hHerm.eigenvalues k = 1 ∨ hHerm.eigenvalues k = -1 := by
      intro k
      apply heig (hHerm.eigenvalues k)
      rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have hvec : (b k : Fin n → ℝ) ∈ Module.End.eigenspace (Matrix.toLin' M) (hHerm.eigenvalues k) := by
        rw [Module.End.mem_eigenspace_iff]
        have := hHerm.mulVec_eigenvectorBasis k
        simpa [Matrix.toLin'_apply] using this
      rw [hbot, Submodule.mem_bot] at hvec
      have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
      have hb0 : b k = 0 := by
        ext i; exact congrFun hvec i
      rw [hb0, norm_zero] at hnorm
      norm_num at hnorm
    have hmul_b : ∀ k : Fin n, (M * M).mulVec (b k) = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (b k) := by
      intro k
      rw [← Matrix.mulVec_mulVec, hHerm.mulVec_eigenvectorBasis k, Matrix.mulVec_smul,
          hHerm.mulVec_eigenvectorBasis k, smul_smul, Matrix.one_mulVec]
      rcases heig_pm k with h1 | hneg1
      · rw [h1, mul_one, one_smul]
      · rw [hneg1]; norm_num; rfl
    have hmul_all : ∀ x : EuclideanSpace ℝ (Fin n),
        (M * M).mulVec x = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec x := by
      intro x
      have hx := b.sum_repr x
      rw [← hx]
      have hcoe : ((∑ k : Fin n, b.repr x k • b k : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) =
          ∑ k : Fin n, b.repr x k • (b k : Fin n → ℝ) := by
        ext i; simp
      rw [hcoe, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmul_b k]
    ext i j
    have h1 := congrFun (hmul_all (WithLp.toLp 2 (Pi.single j 1))) i
    simpa [Matrix.mulVec_single] using h1
  have h01 : ∀ i j : Fin n, M i j = 0 ∨ M i j = 1 := by
    intro i
    have hsq_sum : ∑ k : Fin n, (M i k) ^ 2 = 1 := by
      have h1 := congrFun (congrFun hMsq i) i
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hki : M k i = M i k := by
        have := congrFun (congrFun hsymm i) k
        simpa [Matrix.transpose_apply] using this
      rw [hki, sq]
    have hle1 : ∀ k : Fin n, M i k ≤ 1 := by
      intro k
      calc M i k ≤ ∑ l : Fin n, M i l :=
            Finset.single_le_sum (fun l _ => hnn i l) (Finset.mem_univ k)
        _ = 1 := hrow i
    have hdiff_nn : ∀ k : Fin n, 0 ≤ M i k - (M i k) ^ 2 := fun k => by
      have h1 := hnn i k; have h2 := hle1 k; nlinarith
    have hdiff_sum : ∑ k : Fin n, (M i k - (M i k) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hrow i, hsq_sum, sub_self]
    intro j
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hdiff_nn k)).mp hdiff_sum j (Finset.mem_univ j)
    have hfac : M i j * (1 - M i j) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hrow_uniq : ∀ i : Fin n, ∃! j : Fin n, M i j = 1 := by
    intro i
    have hex : ∃ j : Fin n, M i j = 1 := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ j : Fin n, M i j = 0 := Finset.sum_eq_zero fun j _ => by
        rcases h01 i j with h | h
        · exact h
        · exact absurd h (hnone j)
      rw [hrow i] at h0; norm_num at h0
    obtain ⟨j0, hj0⟩ := hex
    refine ⟨j0, hj0, ?_⟩
    intro j hj
    by_contra hne
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j0, j} : Finset (Fin n))) (fun k _ _ => hnn i k)
    rw [Finset.sum_pair (Ne.symm hne), hj0, hj, hrow i] at hpair
    norm_num at hpair
  choose σ hσ_one hσ_uniq using hrow_uniq
  have hσ_inj : Function.Injective σ := by
    intro i1 i2 heq
    by_contra hne
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i1, i2} : Finset (Fin n))) (fun k _ _ => hnn k (σ i1))
    have h2 : M i2 (σ i1) = 1 := by rw [heq]; exact hσ_one i2
    rw [Finset.sum_pair hne, hσ_one i1, h2, hcol (σ i1)] at hpair
    norm_num at hpair
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨perm, ?_⟩
  intro i j
  by_cases h : perm i = j
  · rw [if_pos h, ← h]; exact hσ_one i
  · rw [if_neg h]
    rcases h01 i j with h0 | h1
    · exact h0
    · exact absurd (hσ_uniq i j h1).symm h

end Audit.A3079
