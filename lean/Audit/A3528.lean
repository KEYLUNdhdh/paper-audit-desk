import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528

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

def claim_5 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n)) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ),
    BelongsToScheme X A →
    (∃ τ : ℝ, HasPSTAt X τ) →
    ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) μ →
      ∃ k : ℤ, μ = (k : ℂ)

def claim_6 : Prop :=
  ∀ (m n c : ℕ) (X : SimpleGraph (Fin m)),
    IsDRCoverOfComplete X n 2 c →
    (n : ℤ) - 2 * (c : ℤ) - 2 = 0 →
    ∀ τ : ℝ, ¬ HasPSTAt X τ

def claim_7 : Prop :=
  (∀ (m n c : ℕ) (X : SimpleGraph (Fin m)),
    IsDRCoverOfComplete X n 2 c →
    (n : ℤ) - 2 * (c : ℤ) - 2 = -2 →
    HasPSTAt X (Real.pi / Real.sqrt (n : ℝ))) ∧
  (∀ (m n c : ℕ) (X : SimpleGraph (Fin m)),
    IsDRCoverOfComplete X n 2 c →
    (n : ℤ) - 2 * (c : ℤ) - 2 = 2 →
    ((∃ τ : ℝ, HasPSTAt X τ) ↔ 8 ∣ n) ∧
    (8 ∣ n → HasPSTAt X (Real.pi / 2)))

def claim_8 : Prop :=
  ∀ (m n c : ℕ) (X : SimpleGraph (Fin m)),
    IsDRCoverOfComplete X n 2 c →
    IsDRCoverOfComplete (distTwoGraph X) n 2 (n - 2 - c) →
    let δ : ℤ := (n : ℤ) - 2 * (c : ℤ) - 2
    δ ≠ 0 → δ ≠ -2 → δ ≠ 2 →
    (δ ≡ 2 [ZMOD 4] →
      ∃ a : ℤ, Odd a ∧
        (HasPSTAt X (Real.pi / (2 * (a : ℝ))) ∨
         HasPSTAt (distTwoGraph X) (Real.pi / (2 * (a : ℝ))))) ∧
    ((Odd δ ∨ 4 ∣ δ) →
      (∀ τ : ℝ, ¬ HasPSTAt X τ) ∧ (∀ τ : ℝ, ¬ HasPSTAt (distTwoGraph X) τ))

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


-- ========================
-- Shared spectral and exponential helpers & Proof of claim_5 (Lemma 4.2)
-- ========================

theorem adjMatrix_real_isHermitian {n : ℕ} (X : SimpleGraph (Fin n)) :
    (X.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]

theorem adjMatrix_exp_diag {n : ℕ} (X : SimpleGraph (Fin n)) (t : ℝ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, IsUnit U ∧
      transitionMatrix X t =
        U * Matrix.diagonal (fun k =>
          Complex.exp (Complex.I * (t : ℂ) * ((adjMatrix_real_isHermitian X).eigenvalues k : ℂ))) * U⁻¹ := by
  have hHerm := adjMatrix_real_isHermitian X
  let UR : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let U : Matrix (Fin n) (Fin n) ℂ := UR.map Complex.ofReal
  let Ui : Matrix (Fin n) (Fin n) ℂ := (star UR).map Complex.ofReal
  have hU1 : U * Ui = 1 := by
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) (Unitary.coe_mul_star_self hHerm.eigenvectorUnitary)
    rw [map_mul, map_one] at h
    exact h
  have hU2 : Ui * U = 1 := by
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) (Unitary.coe_star_mul_self hHerm.eigenvectorUnitary)
    rw [map_mul, map_one] at h
    exact h
  have hunit : IsUnit U := ⟨⟨U, Ui, hU1, hU2⟩, rfl⟩
  have hinv : U⁻¹ = Ui := Matrix.inv_eq_right_inv hU1
  refine ⟨U, hunit, ?_⟩
  have hA : X.adjMatrix ℂ = U * Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) * U⁻¹ := by
    have hspec : X.adjMatrix ℝ = UR * Matrix.diagonal hHerm.eigenvalues * star UR := by
      simpa [UR, Matrix.mul_assoc] using hHerm.spectral_theorem
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) hspec
    rw [hinv]
    simp only [map_mul] at h
    have hL : (RingHom.mapMatrix Complex.ofRealHom) (X.adjMatrix ℝ) = X.adjMatrix ℂ := by
      ext i j; simp [SimpleGraph.adjMatrix_apply]
    have hD : (RingHom.mapMatrix Complex.ofRealHom) (Matrix.diagonal hHerm.eigenvalues) =
        Matrix.diagonal (fun k => (hHerm.eigenvalues k : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hL, hD] at h
    exact h
  have hB : (Complex.I * (t : ℂ)) • X.adjMatrix ℂ =
      U * Matrix.diagonal (fun k => Complex.I * (t : ℂ) * (hHerm.eigenvalues k : ℂ)) * U⁻¹ := by
    rw [hA, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  unfold transitionMatrix
  rw [hB, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal]
  congr 2
  ext k
  simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]

theorem adjMatrix_hasEigenvalue_eq_real {n : ℕ} (X : SimpleGraph (Fin n)) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) μ) :
    ∃ k : Fin n, μ = ((adjMatrix_real_isHermitian X).eigenvalues k : ℂ) := by
  have hHerm := adjMatrix_real_isHermitian X
  let b := hHerm.eigenvectorBasis
  rw [Module.End.hasEigenvalue_iff] at hμ
  have hex : ∃ v : Fin n → ℂ, v ≠ 0 ∧ (X.adjMatrix ℂ).mulVec v = μ • v := by
    by_contra hnone
    push Not at hnone
    apply hμ
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    by_contra hv0
    exact hnone v hv0 (by simpa [Matrix.toLin'_apply] using hv)
  obtain ⟨v, hv0, hv_eig⟩ := hex
  have hex_k : ∃ k : Fin n, ∑ i : Fin n, (b k i : ℂ) * v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    have hre0 : (WithLp.toLp 2 (fun i : Fin n => (v i).re) : EuclideanSpace ℝ (Fin n)) = 0 := by
      rw [← b.sum_repr (WithLp.toLp 2 (fun i : Fin n => (v i).re))]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hrepr : b.repr (WithLp.toLp 2 (fun i : Fin n => (v i).re)) k = 0 := by
        rw [b.repr_apply_apply]
        have hk := congrArg Complex.re (hall k)
        simp only [map_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.zero_re] at hk
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hk
      rw [hrepr, zero_smul]
    have him0 : (WithLp.toLp 2 (fun i : Fin n => (v i).im) : EuclideanSpace ℝ (Fin n)) = 0 := by
      rw [← b.sum_repr (WithLp.toLp 2 (fun i : Fin n => (v i).im))]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hrepr : b.repr (WithLp.toLp 2 (fun i : Fin n => (v i).im)) k = 0 := by
        rw [b.repr_apply_apply]
        have hk := congrArg Complex.im (hall k)
        simp only [map_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, Complex.zero_im] at hk
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hk
      rw [hrepr, zero_smul]
    funext i
    have hr : (v i).re = 0 := congrFun (congrArg WithLp.ofLp hre0) i
    have hi : (v i).im = 0 := congrFun (congrArg WithLp.ofLp him0) i
    exact Complex.ext hr hi
  obtain ⟨k, hk_ne⟩ := hex_k
  refine ⟨k, ?_⟩
  have hbk_eig : (X.adjMatrix ℂ).mulVec (fun i => (b k i : ℂ)) =
      ((hHerm.eigenvalues k : ℝ) : ℂ) • (fun i => (b k i : ℂ)) := by
    funext i
    have hreal := congrFun (hHerm.mulVec_eigenvectorBasis k) i
    have hcast := congrArg (Complex.ofReal) hreal
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] at hcast ⊢
    convert hcast using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp [b]
  have h1 : μ * (∑ i : Fin n, (b k i : ℂ) * v i) =
      ∑ i : Fin n, (b k i : ℂ) * ((X.adjMatrix ℂ).mulVec v i) := by
    rw [hv_eig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : ∑ i : Fin n, (b k i : ℂ) * ((X.adjMatrix ℂ).mulVec v i) =
      ((hHerm.eigenvalues k : ℝ) : ℂ) * (∑ i : Fin n, (b k i : ℂ) * v i) := by
    calc ∑ i : Fin n, (b k i : ℂ) * ((X.adjMatrix ℂ).mulVec v i)
        = ∑ i : Fin n, ∑ j : Fin n, (b k i : ℂ) * (X.adjMatrix ℂ i j * v j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin n, (X.adjMatrix ℂ j i * (b k i : ℂ)) * v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hsym : X.adjMatrix ℂ i j = X.adjMatrix ℂ j i := by
            simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
          rw [hsym]; ring
      _ = ∑ j : Fin n, ((X.adjMatrix ℂ).mulVec (fun i => (b k i : ℂ)) j) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]; rfl
      _ = ((hHerm.eigenvalues k : ℝ) : ℂ) * (∑ j : Fin n, (b k j : ℂ) * v j) := by
          rw [hbk_eig, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Pi.smul_apply, smul_eq_mul]; ring
  exact mul_right_cancel₀ hk_ne (h1.trans h2)

theorem adjMatrix_charpoly_eq_prod {n : ℕ} (X : SimpleGraph (Fin n)) :
    (X.adjMatrix ℝ).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C ((adjMatrix_real_isHermitian X).eigenvalues k)) := by
  have hHerm := adjMatrix_real_isHermitian X
  have hspec := hHerm.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hHerm.eigenvalues
  have hU_mul : star U * U = 1 := by
    exact Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hA_eq : X.adjMatrix ℝ = U * D * star U := by
    simpa [U, D, Matrix.mul_assoc] using hspec
  conv_lhs => rw [hA_eq]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
      Matrix.charpoly_diagonal]

theorem adjMatrix_charpoly_int_map {n : ℕ} (X : SimpleGraph (Fin n)) :
    ((X.adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) = (X.adjMatrix ℝ).charpoly := by
  have hmat : (X.adjMatrix ℤ).map (Int.castRingHom ℝ) = X.adjMatrix ℝ := by
    ext i j
    simp [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  rw [← hmat]
  exact (Matrix.charpoly_map (X.adjMatrix ℤ) (Int.castRingHom ℝ)).symm

theorem prove_claim_5 : claim_5 := by
  intro n d X A hbel ⟨τ, hpst⟩ μ hμ
  obtain ⟨k0, lam, hinv, hUeq, hlam_ne⟩ := pst_gives_involution_class hbel hpst
  obtain ⟨σ, hfp, hinvol, hTmat⟩ := hinv
  obtain ⟨u0, _, _, _, _⟩ := hpst
  have hτ_ne : τ ≠ 0 := by
    intro h0
    subst h0
    have hU0 : transitionMatrix X 0 = 1 := by
      unfold transitionMatrix; simp [NormedSpace.exp_zero]
    have h1 := congrFun (congrFun (hU0.symm.trans hUeq) u0) u0
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hTmat u0 u0,
      if_neg (hfp u0), mul_zero] at h1
    norm_num at h1
  have hTsq : A k0 * A k0 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · rw [hTmat i (σ i), if_pos rfl, one_mul, hTmat (σ i) j, hinvol i]
    · intro w _ hw
      rw [hTmat i w, if_neg (Ne.symm hw), zero_mul]
    · intro h; exact absurd (Finset.mem_univ (σ i)) h
  have hU2 : transitionMatrix X (2 * τ) = (lam ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold transitionMatrix
    have hadd : (Complex.I * ((2 * τ : ℝ) : ℂ)) • X.adjMatrix ℂ =
        (Complex.I * (τ : ℂ)) • X.adjMatrix ℂ + (Complex.I * (τ : ℂ)) • X.adjMatrix ℂ := by
      push_cast; rw [← add_smul]; congr 1; ring
    rw [hadd, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    change transitionMatrix X τ * transitionMatrix X τ = _
    rw [hUeq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hTsq, sq]
  -- Regularity of X
  let deg : ℕ := (Finset.univ.filter (fun w : Fin n => X.Adj u0 w)).card
  have hreg : ∀ v : Fin n, (Finset.univ.filter (fun w : Fin n => X.Adj v w)).card = deg := by
    intro v
    obtain ⟨hsch, coeffs, hXadj⟩ := hbel
    have hsum_eq : ∑ w : Fin n, X.adjMatrix ℂ v w = ∑ w : Fin n, X.adjMatrix ℂ u0 w := by
      rw [hXadj]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, scheme_const_row_sum hsch k v u0]
    have hcard_fn : ∀ x : Fin n, ∑ w : Fin n, X.adjMatrix ℂ x w =
        ((Finset.univ.filter (fun w : Fin n => X.Adj x w)).card : ℂ) := by
      intro x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply]
    rw [hcard_fn v, hcard_fn u0] at hsum_eq
    exact Nat.cast_injective hsum_eq
  have hHerm := adjMatrix_real_isHermitian X
  let b := hHerm.eigenvectorBasis
  have heig_exp_eq : ∀ k : Fin n,
      Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (hHerm.eigenvalues k : ℂ)) = lam ^ 2 := by
    obtain ⟨U, hunit, hUdiag⟩ := adjMatrix_exp_diag X (2 * τ)
    have hdiag_eq : Matrix.diagonal (fun k : Fin n =>
        Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (hHerm.eigenvalues k : ℂ))) =
        (lam ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have h1 : U * Matrix.diagonal (fun k : Fin n =>
          Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (hHerm.eigenvalues k : ℂ))) * U⁻¹ =
          (lam ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := hUdiag.symm.trans hU2
      have hU_l : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (Matrix.isUnit_iff_isUnit_det U |>.mp hunit)
      have hU_r : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (Matrix.isUnit_iff_isUnit_det U |>.mp hunit)
      calc Matrix.diagonal (fun k : Fin n =>
              Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (hHerm.eigenvalues k : ℂ)))
          = U⁻¹ * (U * Matrix.diagonal (fun k : Fin n =>
              Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (hHerm.eigenvalues k : ℂ))) * U⁻¹) * U := by
            simp only [Matrix.mul_assoc, hU_l, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hU_l, Matrix.one_mul]
        _ = U⁻¹ * ((lam ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ)) * U := by rw [h1]
        _ = (lam ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_l]
    intro k
    have hk := congrFun (congrFun hdiag_eq k) k
    simpa [Matrix.diagonal_apply_eq] using hk
  have h1_eig : (X.adjMatrix ℂ).mulVec (fun _ => (1 : ℂ)) = (deg : ℂ) • (fun _ => (1 : ℂ)) := by
    funext v
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← hreg v, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hdeg_hasEig : Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) (deg : ℂ) := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : (fun _ : Fin n => (1 : ℂ)) ∈ Module.End.eigenspace (Matrix.toLin' (X.adjMatrix ℂ)) (deg : ℂ) := by
      rw [Module.End.mem_eigenspace_iff]
      simpa [Matrix.toLin'_apply] using h1_eig
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem u0
    norm_num at h0
  obtain ⟨k_deg, hk_deg⟩ := adjMatrix_hasEigenvalue_eq_real X (deg : ℂ) hdeg_hasEig
  have hlam2_eq : Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (deg : ℂ)) = lam ^ 2 := by
    rw [hk_deg]; exact heig_exp_eq k_deg
  have heig_le_deg : ∀ k : Fin n, hHerm.eigenvalues k ≤ (deg : ℝ) := by
    intro k
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨u0, Finset.mem_univ u0⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |b k i|) hne
    have hpos : 0 < |b k i0| := by
      by_contra hle
      have h0 : |b k i0| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      have hall0 : b k = 0 := by
        ext i
        have hi := hi0_max i (Finset.mem_univ i)
        rw [h0] at hi
        exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
      have hnorm := b.orthonormal.1 k
      rw [hall0, norm_zero] at hnorm
      norm_num at hnorm
    have hev := congrFun (hHerm.mulVec_eigenvectorBasis k) i0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hev
    have hbound : |hHerm.eigenvalues k| * |b k i0| ≤ (deg : ℝ) * |b k i0| := by
      rw [← abs_mul, ← hev]
      calc |∑ j : Fin n, X.adjMatrix ℝ i0 j * b k j|
          ≤ ∑ j : Fin n, |X.adjMatrix ℝ i0 j * b k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, (if X.Adj i0 j then |b k i0| else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [SimpleGraph.adjMatrix_apply]
          split_ifs
          · rw [one_mul]; exact hi0_max j (Finset.mem_univ j)
          · simp
        _ = (deg : ℝ) * |b k i0| := by
          rw [← hreg i0, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have habs : |hHerm.eigenvalues k| ≤ (deg : ℝ) := le_of_mul_le_mul_right hbound hpos
    exact (le_abs_self _).trans habs
  have heig_period : ∀ k : Fin n, ∃ m : ℤ, τ * ((deg : ℝ) - hHerm.eigenvalues k) = (m : ℝ) * Real.pi := by
    intro k
    have hexp_eq : Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (hHerm.eigenvalues k : ℂ)) =
        Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (deg : ℂ)) :=
      (heig_exp_eq k).trans hlam2_eq.symm
    have hsub1 : Complex.exp (Complex.I * ((2 * τ : ℝ) : ℂ) * (((deg : ℝ) - hHerm.eigenvalues k : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * ((2 * τ : ℝ) : ℂ) * (((deg : ℝ) - hHerm.eigenvalues k : ℝ) : ℂ) =
          Complex.I * ((2 * τ : ℝ) : ℂ) * (deg : ℂ) -
          Complex.I * ((2 * τ : ℝ) : ℂ) * (hHerm.eigenvalues k : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hsub1
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp [Complex.mul_im, Complex.mul_re] at him
    linarith
  obtain ⟨k_mu, hmu_eq⟩ := adjMatrix_hasEigenvalue_eq_real X μ hμ
  set α0 : ℝ := hHerm.eigenvalues k_mu
  have hrat : ∃ r : ℚ, (r : ℝ) = α0 := by
    by_cases hdeg : α0 = (deg : ℝ)
    · exact ⟨deg, by simp [hdeg]⟩
    · have hpos0 : 0 < (deg : ℝ) - α0 := sub_pos.mpr (lt_of_le_of_ne (heig_le_deg k_mu) hdeg)
      let pZ : Polynomial ℤ := (X.adjMatrix ℤ).charpoly
      have hpZ_monic : pZ.Monic := Matrix.charpoly_monic _
      have hpR_eq : pZ.map (Int.castRingHom ℝ) =
          ∏ k : Fin n, (Polynomial.X - Polynomial.C (hHerm.eigenvalues k)) := by
        rw [adjMatrix_charpoly_int_map X, adjMatrix_charpoly_eq_prod X]
      have hpZ_root : Polynomial.aeval α0 pZ = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl,
            hpR_eq, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k_mu) (by simp [α0])
      let pQ : Polynomial ℚ := pZ.map (Int.castRingHom ℚ)
      have hpQ_monic : pQ.Monic := hpZ_monic.map _
      have hpQ_root : Polynomial.aeval α0 pQ = 0 := by
        dsimp [pQ]
        rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
        exact hpZ_root
      have hIntQ : IsIntegral ℚ α0 := ⟨pQ, hpQ_monic, hpQ_root⟩
      let q : Polynomial ℚ := minpoly ℚ α0
      have hq_monic : q.Monic := minpoly.monic hIntQ
      have hq_irred : Irreducible q := minpoly.irreducible hIntQ
      have hq_dvd : q ∣ pQ := minpoly.dvd ℚ α0 hpQ_root
      have hq_eval_deg : q.eval (deg : ℚ) ≠ 0 := by
        intro h0
        have hdvd1 : (Polynomial.X - Polynomial.C (deg : ℚ)) ∣ q := Polynomial.dvd_iff_isRoot.mpr h0
        have hlin_irred : Irreducible (Polynomial.X - Polynomial.C (deg : ℚ)) :=
          Polynomial.irreducible_X_sub_C _
        have hassoc : Associated (Polynomial.X - Polynomial.C (deg : ℚ)) q :=
          hlin_irred.associated_of_dvd hq_irred hdvd1
        have hq_eq : q = Polynomial.X - Polynomial.C (deg : ℚ) :=
          Polynomial.eq_of_monic_of_associated hq_monic (Polynomial.monic_X_sub_C _) hassoc.symm
        have haev : Polynomial.aeval α0 q = 0 := minpoly.aeval ℚ α0
        rw [hq_eq] at haev
        simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast,
          sub_eq_zero] at haev
        exact hdeg haev
      let qR : Polynomial ℝ := q.map (algebraMap ℚ ℝ)
      have hqR_monic : qR.Monic := hq_monic.map _
      have hqR_dvd : qR ∣ ∏ k : Fin n, (Polynomial.X - Polynomial.C (hHerm.eigenvalues k)) := by
        rw [← hpR_eq]
        have hpQ_map : pQ.map (algebraMap ℚ ℝ) = pZ.map (Int.castRingHom ℝ) := by
          rw [Polynomial.map_map]
          rfl
        rw [← hpQ_map]
        exact Polynomial.map_dvd (algebraMap ℚ ℝ) hq_dvd
      have hprod_splits : (∏ k : Fin n, (Polynomial.X - Polynomial.C (hHerm.eigenvalues k))).Splits := by
        refine Polynomial.Splits.prod fun k _ => Polynomial.Splits.X_sub_C _
      have hprod_ne : (∏ k : Fin n, (Polynomial.X - Polynomial.C (hHerm.eigenvalues k))) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _).ne_zero
      have hqR_splits : qR.Splits :=
        hprod_splits.of_dvd hprod_ne hqR_dvd
      have hroot_mem : ∀ α ∈ qR.roots, ∃ k : Fin n, α = hHerm.eigenvalues k := by
        intro α hα
        have hroot_q : qR.IsRoot α := (Polynomial.mem_roots hqR_monic.ne_zero).mp hα
        have hroot_p : (∏ k : Fin n, (Polynomial.X - Polynomial.C (hHerm.eigenvalues k))).IsRoot α :=
          hroot_q.dvd hqR_dvd
        rw [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot_p
        obtain ⟨k, _, hk⟩ := hroot_p
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
        exact ⟨k, hk⟩
      have hroot_ne_deg : ∀ α ∈ qR.roots, α ≠ (deg : ℝ) := by
        intro α hα hEq
        have hroot_q : qR.IsRoot (deg : ℝ) := hEq ▸ (Polynomial.mem_roots hqR_monic.ne_zero).mp hα
        have h1 : ((q.eval (deg : ℚ) : ℚ) : ℝ) = 0 := by
          have := Polynomial.eval_map_apply (algebraMap ℚ ℝ) (deg : ℚ) (p := q)
          simpa [qR, Polynomial.IsRoot] using this.symm.trans hroot_q
        exact hq_eval_deg (Rat.cast_eq_zero.mp h1)
      obtain ⟨m0, hm0⟩ := heig_period k_mu
      have hm0_ne : (m0 : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hm0
        rcases mul_eq_zero.mp hm0 with ht0 | hd0
        · exact hτ_ne ht0
        · linarith
      have hratio : ∀ α ∈ qR.roots, ∃ r : ℚ, 0 < r ∧ (deg : ℝ) - α = (r : ℝ) * ((deg : ℝ) - α0) := by
        intro α hα
        obtain ⟨k, rfl⟩ := hroot_mem α hα
        obtain ⟨mk, hmk⟩ := heig_period k
        have hposk : 0 < (deg : ℝ) - hHerm.eigenvalues k :=
          sub_pos.mpr (lt_of_le_of_ne (heig_le_deg k) (hroot_ne_deg _ hα))
        have hratio_eq : (deg : ℝ) - hHerm.eigenvalues k =
            (((mk : ℚ) / (m0 : ℚ) : ℚ) : ℝ) * ((deg : ℝ) - α0) := by
          push_cast
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have h1 : τ * ((deg : ℝ) - hHerm.eigenvalues k) * (m0 : ℝ) =
              (mk : ℝ) * (τ * ((deg : ℝ) - α0)) := by
            rw [hmk, hm0]; ring
          have h2 : ((deg : ℝ) - hHerm.eigenvalues k) * (m0 : ℝ) =
              (mk : ℝ) * ((deg : ℝ) - α0) := mul_left_cancel₀ hτ_ne (by linarith)
          field_simp [hm0_ne]
          linarith
        have hr_pos : (0 : ℚ) < (mk : ℚ) / (m0 : ℚ) := by
          have hr_real : (0 : ℝ) < (((mk : ℚ) / (m0 : ℚ) : ℚ) : ℝ) := by
            by_contra hle
            have : (((mk : ℚ) / (m0 : ℚ) : ℚ) : ℝ) * ((deg : ℝ) - α0) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hpos0.le
            linarith
          exact_mod_cast hr_real
        exact ⟨(mk : ℚ) / (m0 : ℚ), hr_pos, hratio_eq⟩
      let rfun : ℝ → ℚ := fun α =>
        if h : α ∈ qR.roots then (hratio α h).choose else 0
      have hrfun_pos : ∀ α ∈ qR.roots, (0 : ℚ) < rfun α := by
        intro α hα; simp only [rfun, dif_pos hα]; exact (hratio α hα).choose_spec.1
      have hrfun_eq : ∀ α ∈ qR.roots, (deg : ℝ) - α = (rfun α : ℝ) * ((deg : ℝ) - α0) := by
        intro α hα; simp only [rfun, dif_pos hα]; exact (hratio α hα).choose_spec.2
      have hα0_mem : α0 ∈ qR.roots := by
        rw [Polynomial.mem_roots hqR_monic.ne_zero, Polynomial.IsRoot]
        have haev := minpoly.aeval ℚ α0
        simpa [qR, Polynomial.aeval_def, Polynomial.eval_map] using haev
      have hR_pos : (0 : ℚ) < (qR.roots.map rfun).sum := by
        have hmem_pos : rfun α0 ∈ qR.roots.map rfun := Multiset.mem_map_of_mem rfun hα0_mem
        have hall_nn : ∀ x ∈ qR.roots.map rfun, (0 : ℚ) ≤ x := by
          intro x hx
          rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
          exact (hrfun_pos α hα).le
        have hle_sum : rfun α0 ≤ (qR.roots.map rfun).sum :=
          Multiset.single_le_sum hall_nn _ hmem_pos
        exact lt_of_lt_of_le (hrfun_pos α0 hα0_mem) hle_sum
      have hsum_rhs : (qR.roots.map (fun α => (deg : ℝ) - α)).sum =
          (((qR.roots.map rfun).sum : ℚ) : ℝ) * ((deg : ℝ) - α0) := by
        have hcongr : qR.roots.map (fun α => (deg : ℝ) - α) =
            qR.roots.map (fun α => (rfun α : ℝ) * ((deg : ℝ) - α0)) :=
          Multiset.map_congr rfl fun α hα => hrfun_eq α hα
        rw [hcongr, Multiset.sum_map_mul_right]
        congr 1
        have hcast : ∀ s : Multiset ℚ, (s.map (fun x : ℚ => (x : ℝ))).sum = ((s.sum : ℚ) : ℝ) := by
          intro s
          induction s using Multiset.induction with
          | empty => simp
          | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Rat.cast_add]
        rw [← hcast (qR.roots.map rfun), Multiset.map_map]
        rfl
      have hcard_eq : qR.roots.card = q.natDegree := by
        rw [← Polynomial.Splits.natDegree_eq_card_roots hqR_splits,
            Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
      have hroots_sum : qR.roots.sum = -(q.nextCoeff : ℝ) := by
        have hprod_eq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqR_monic
          (Polynomial.Splits.natDegree_eq_card_roots hqR_splits).symm
        have hnext_prod : ∀ s : Multiset ℝ,
            (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.Monic ∧
            (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.nextCoeff = -s.sum := by
          intro s
          induction s using Multiset.induction with
          | empty =>
            refine ⟨Polynomial.monic_one, ?_⟩
            simp [Polynomial.nextCoeff]
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
            have hm1 := Polynomial.monic_X_sub_C a
            refine ⟨hm1.mul ih.1, ?_⟩
            rw [hm1.nextCoeff_mul ih.1, Polynomial.nextCoeff_X_sub_C, ih.2]
            ring
        have hnext : qR.nextCoeff = -qR.roots.sum := by
          conv_lhs => rw [← hprod_eq]
          exact (hnext_prod qR.roots).2
        have hqR_next : qR.nextCoeff = (q.nextCoeff : ℝ) := by
          simp only [qR, Polynomial.nextCoeff]
          rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
          split_ifs <;> simp [Polynomial.coeff_map]
        linarith
      have hsum_lhs : (qR.roots.map (fun α => (deg : ℝ) - α)).sum =
          ((q.natDegree : ℚ) * (deg : ℚ) + q.nextCoeff : ℝ) := by
        have h1 : (qR.roots.map (fun α => (deg : ℝ) - α)).sum =
            (qR.roots.card : ℝ) * (deg : ℝ) - qR.roots.sum := by
          induction qR.roots using Multiset.induction with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
              Nat.cast_one]
            linarith
        rw [h1, hcard_eq, hroots_sum]
        push_cast; ring
      let R : ℚ := (qR.roots.map rfun).sum
      have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast hR_pos.ne'
      refine ⟨(deg : ℚ) - ((q.natDegree : ℚ) * (deg : ℚ) + q.nextCoeff) / R, ?_⟩
      have heq_main : ((q.natDegree : ℝ) * (deg : ℝ) + (q.nextCoeff : ℝ)) = (R : ℝ) * ((deg : ℝ) - α0) := by
        have h := hsum_lhs.symm.trans hsum_rhs
        simpa [R] using h
      have hstep : (((deg : ℚ) - ((q.natDegree : ℚ) * (deg : ℚ) + q.nextCoeff) / R : ℚ) : ℝ) * (R : ℝ) =
          α0 * (R : ℝ) := by
        push_cast
        have hdiv : ((q.natDegree : ℝ) * (deg : ℝ) + (q.nextCoeff : ℝ)) / (R : ℝ) * (R : ℝ) =
            (q.natDegree : ℝ) * (deg : ℝ) + (q.nextCoeff : ℝ) := div_mul_cancel₀ _ hR_ne
        nlinarith
      exact mul_right_cancel₀ hR_ne hstep
  obtain ⟨r, hr⟩ := hrat
  let pZ : Polynomial ℤ := (X.adjMatrix ℤ).charpoly
  have hpZ_monic : pZ.Monic := Matrix.charpoly_monic _
  have hpZ_zero_R : Polynomial.aeval (r : ℝ) pZ = 0 := by
    rw [hr, Polynomial.aeval_def, ← Polynomial.eval_map,
        show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl,
        adjMatrix_charpoly_int_map X, adjMatrix_charpoly_eq_prod X, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k_mu) (by simp [α0])
  have hpZ_zero_Q : Polynomial.aeval r pZ = 0 := by
    apply (Rat.cast_injective (α := ℝ))
    have hmap := Polynomial.aeval_algebraMap_apply ℝ r pZ
    simpa [hpZ_zero_R] using hmap.symm
  have hIntZ : IsIntegral ℤ r := ⟨pZ, hpZ_monic, hpZ_zero_Q⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hIntZ
  refine ⟨z, ?_⟩
  have hz_eq : (z : ℚ) = r := hz
  rw [hmu_eq, ← hr, ← hz_eq]
  simp

-- ========================
-- Shared spectral machinery for distance-regular covers of K_n
-- ========================

theorem dr_cover_card_dist3 {m n r c : ℕ} {X : SimpleGraph (Fin m)}
    (hcov : IsDRCoverOfComplete X n r c) :
    1 ≤ c ∧ c + 2 ≤ n ∧ 2 ≤ r ∧
    ∀ u : Fin m, (Finset.univ.filter (fun v : Fin m => X.dist u v = 3)).card = r - 1 := by
  rcases hcov with ⟨hrcov, hdrg⟩
  have hc1 := prove_claim_1 m 3 X _ _ (by omega) hdrg
  have hb0_gt_b1 : (r - 1) * c < n - 1 := hc1.1
  have hb2_le_b1 : 1 ≤ (r - 1) * c := hc1.2.1 1 le_rfl (by omega)
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hb2_le_b1
    omega
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r - 1 = 0 := by omega
    rw [hr1, zero_mul] at hb2_le_b1
    omega
  have hcn : c + 2 ≤ n := by
    have h1 : c ≤ (r - 1) * c := Nat.le_mul_of_pos_left c (by omega)
    omega
  refine ⟨hc_pos, hcn, hr_ge2, ?_⟩
  intro u
  let b_fn : ℕ → ℕ := fun i => match i with | 0 => n - 1 | 1 => (r - 1) * c | 2 => 1 | _ => 0
  let c_fn : ℕ → ℕ := fun i => match i with | 0 => 0 | 1 => 1 | 2 => c | 3 => n - 1 | _ => 0
  let D1 := Finset.univ.filter (fun v : Fin m => X.dist u v = 1)
  let D2 := Finset.univ.filter (fun v : Fin m => X.dist u v = 2)
  let D3 := Finset.univ.filter (fun v : Fin m => X.dist u v = 3)
  have hD1_card : D1.card = n - 1 := by
    have h0 := hdrg.2.2.1 0 (by omega) u u SimpleGraph.dist_self
    convert h0 using 2
    ext w
    simp [D1, SimpleGraph.dist_eq_one_iff_adj]
  have hedge_count : ∀ (k : ℕ), 1 ≤ k → k < 3 →
      (Finset.univ.filter (fun v : Fin m => X.dist u v = k)).card * b_fn k =
      (Finset.univ.filter (fun v : Fin m => X.dist u v = k + 1)).card * c_fn (k + 1) := by
    intro k hk1 hk3
    let S1 := Finset.univ.filter (fun v : Fin m => X.dist u v = k)
    let S2 := Finset.univ.filter (fun v : Fin m => X.dist u v = k + 1)
    let E := (S1 ×ˢ S2).filter (fun p => X.Adj p.1 p.2)
    have h1 : E.card = ∑ v ∈ S1, (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = k + 1)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S1)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [E, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.2 ▸ hp.1.2, hp.1.1.2⟩
        · intro p1 hp1 p2 hp2 heq
          have h1' := (Finset.mem_filter.mp hp1).2
          have h2' := (Finset.mem_filter.mp hp2).2
          exact Prod.ext (h1'.trans h2'.symm) heq
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨(v, w), ?_, rfl⟩
          simp only [E, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨⟨(Finset.mem_filter.mp hv).2, hw.2⟩, hw.1⟩, True.intro⟩
        · intro _ _; rfl
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have h2 : E.card = ∑ w ∈ S2, (Finset.univ.filter (fun v : Fin m => X.Adj w v ∧ X.dist u v = (k + 1) - 1)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := S2)]
      · refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [E, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Nat.add_sub_cancel] at hp ⊢
          exact ⟨(hp.2 ▸ hp.1.2).symm, hp.1.1.1⟩
        · intro p1 hp1 p2 hp2 heq
          have h1' := (Finset.mem_filter.mp hp1).2
          have h2' := (Finset.mem_filter.mp hp2).2
          exact Prod.ext heq (h1'.trans h2'.symm)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel] at hv
          refine ⟨(v, w), ?_, rfl⟩
          simp only [E, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨⟨hv.2, (Finset.mem_filter.mp hw).2⟩, hv.1.symm⟩, True.intro⟩
        · intro _ _; rfl
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hsum1 : ∑ v ∈ S1, (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = k + 1)).card =
        S1.card * b_fn k := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun v hv => hdrg.2.2.1 k (by omega) u v (Finset.mem_filter.mp hv).2
    have hsum2 : ∑ w ∈ S2, (Finset.univ.filter (fun v : Fin m => X.Adj w v ∧ X.dist u v = (k + 1) - 1)).card =
        S2.card * c_fn (k + 1) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun w hw => hdrg.2.2.2 (k + 1) (by omega) (by omega) u w (Finset.mem_filter.mp hw).2
    change S1.card * b_fn k = S2.card * c_fn (k + 1)
    rw [← hsum1, ← h1, h2, hsum2]
  have he12 := hedge_count 1 le_rfl (by omega)
  have he23 := hedge_count 2 (by omega) (by omega)
  change D1.card * ((r - 1) * c) = D2.card * c at he12
  change D2.card * 1 = D3.card * (n - 1) at he23
  rw [hD1_card] at he12
  have hD2 : D2.card = (n - 1) * (r - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hc_pos
    calc D2.card * c = (n - 1) * ((r - 1) * c) := he12.symm
      _ = (n - 1) * (r - 1) * c := by ring
  rw [hD2, mul_one] at he23
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n - 1 by omega)
  calc (n - 1) * D3.card = D3.card * (n - 1) := mul_comm _ _
    _ = (n - 1) * (r - 1) := he23.symm

theorem trace_symm_idemp_nat {m : ℕ} (E : Matrix (Fin m) (Fin m) ℝ)
    (hsymm : E.transpose = E) (hidemp : E * E = E) :
    ∃ k : ℕ, E.trace = (k : ℝ) := by
  have hHerm : E.IsHermitian := by
    change E.conjTranspose = E
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsymm
  let U : Matrix (Fin m) (Fin m) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal hHerm.eigenvalues
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hE_eq : E = U * D * star U := by simpa [U, D, Matrix.mul_assoc] using hHerm.spectral_theorem
  have htr : E.trace = ∑ i : Fin m, hHerm.eigenvalues i := by
    conv_lhs => rw [hE_eq]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    simp [D, Matrix.trace_diagonal]
  have h01 : ∀ i : Fin m, hHerm.eigenvalues i = 0 ∨ hHerm.eigenvalues i = 1 := by
    intro i
    let b := hHerm.eigenvectorBasis
    have hmul : (E * E).mulVec (b i) = E.mulVec (b i) := by rw [hidemp]
    rw [← Matrix.mulVec_mulVec, hHerm.mulVec_eigenvectorBasis i, Matrix.mulVec_smul,
        hHerm.mulVec_eigenvectorBasis i, smul_smul] at hmul
    have hne : (b i : Fin m → ℝ) ≠ 0 := by
      intro h0
      have hb0 : b i = 0 := by ext j; exact congrFun h0 j
      have hnorm := b.orthonormal.1 i; rw [hb0, norm_zero] at hnorm; norm_num at hnorm
    have hsq : hHerm.eigenvalues i * hHerm.eigenvalues i = hHerm.eigenvalues i := by
      by_contra hne_l
      apply hne
      funext j
      have hj := congrFun hmul j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      have hfac : (hHerm.eigenvalues i * hHerm.eigenvalues i - hHerm.eigenvalues i) * b i j = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne_l)
    have hfac : hHerm.eigenvalues i * (hHerm.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  refine ⟨(Finset.univ.filter (fun i : Fin m => hHerm.eigenvalues i = 1)).card, ?_⟩
  rw [htr, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h01 i with h0 | h1
  · simp [h0]
  · simp [h1]

theorem quad_idemp_algebra {m : ℕ} (Pm Am : Matrix (Fin m) (Fin m) ℝ)
    (δ nm1 sΔ ρ σ : ℝ)
    (hsΔ_ne : sΔ ≠ 0)
    (hadd : ρ + σ = δ) (hsub : ρ - σ = sΔ) (hmul : ρ * σ = -nm1)
    (hPm_sq : Pm * Pm = Pm) (hAm_Pm : Am * Pm = Am) (hPm_Am : Pm * Am = Am)
    (hAm_sq : Am * Am = δ • Am + nm1 • Pm) :
    let Eρ : Matrix (Fin m) (Fin m) ℝ := (1 / sΔ) • (Am - σ • Pm)
    let Eσ : Matrix (Fin m) (Fin m) ℝ := (1 / sΔ) • (ρ • Pm - Am)
    Eρ + Eσ = Pm ∧ Eρ * Eρ = Eρ ∧ Eσ * Eσ = Eσ ∧ Eρ * Eσ = 0 ∧ Eσ * Eρ = 0 ∧
    Am = ρ • Eρ + σ • Eσ := by
  dsimp only
  have hnm1 : nm1 = -(ρ * σ) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [hsΔ_ne]; rw [← hsub]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hAm_sq, hAm_Pm, hPm_Am, hPm_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsΔ_ne]; rw [← hadd, ← hsub, hnm1]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hAm_sq, hAm_Pm, hPm_Am, hPm_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsΔ_ne]; rw [← hadd, ← hsub, hnm1]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hAm_sq, hAm_Pm, hPm_Am, hPm_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    rw [← hadd, hnm1]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hAm_sq, hAm_Pm, hPm_Am, hPm_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    rw [← hadd, hnm1]; ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [hsΔ_ne]; rw [← hsub]; ring

theorem four_idemp_exp {m : ℕ} (M E0 E2 Eρ Eσ : Matrix (Fin m) (Fin m) ℂ) (c0 c2 cr cs : ℂ)
    (hsum : E0 + E2 + Eρ + Eσ = 1)
    (hM : M = c0 • E0 + c2 • E2 + cr • Eρ + cs • Eσ)
    (h00 : E0 * E0 = E0) (h22 : E2 * E2 = E2) (hrr : Eρ * Eρ = Eρ) (hss : Eσ * Eσ = Eσ)
    (h02 : E0 * E2 = 0) (h20 : E2 * E0 = 0) (h0r : E0 * Eρ = 0) (hr0 : Eρ * E0 = 0)
    (h0s : E0 * Eσ = 0) (hs0 : Eσ * E0 = 0) (h2r : E2 * Eρ = 0) (hr2 : Eρ * E2 = 0)
    (h2s : E2 * Eσ = 0) (hs2 : Eσ * E2 = 0) (hrs : Eρ * Eσ = 0) (hsr : Eσ * Eρ = 0) :
    NormedSpace.exp M =
      Complex.exp c0 • E0 + Complex.exp c2 • E2 + Complex.exp cr • Eρ + Complex.exp cs • Eσ := by
  have hpow : ∀ k : ℕ, M ^ k = c0 ^ k • E0 + c2 ^ k • E2 + cr ^ k • Eρ + cs ^ k • Eσ := by
    intro k
    induction k with
    | zero => simp [hsum]
    | succ k ih =>
      rw [pow_succ, ih, hM]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        h00, h22, hrr, hss, h02, h20, h0r, hr0, h0s, hs0, h2r, hr2, h2s, hs2, hrs, hsr,
        smul_zero, add_zero, zero_add]
      simp only [pow_succ, mul_comm c0 (c0 ^ k), mul_comm c2 (c2 ^ k), mul_comm cr (cr ^ k),
        mul_comm cs (cs ^ k)]
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  have hsmul_sum : ∀ (z : ℂ) (E : Matrix (Fin m) (Fin m) ℂ),
      HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • E) (Complex.exp z • E) := by
    intro z E
    have h0 : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * z ^ k) (Complex.exp z) := by
      have h := NormedSpace.expSeries_div_hasSum_exp z
      rw [← Complex.exp_eq_exp_ℂ] at h
      simpa [div_eq_inv_mul] using h
    have hcont : Continuous (fun w : ℂ => w • E) := continuous_id.smul continuous_const
    let f : ℂ →+ Matrix (Fin m) (Fin m) ℂ :=
      { toFun := fun w => w • E, map_zero' := zero_smul _ _, map_add' := fun a b => add_smul a b E }
    exact h0.map f hcont
  have hsum_rhs := (((hsmul_sum c0 E0).add (hsmul_sum c2 E2)).add (hsmul_sum cr Eρ)).add (hsmul_sum cs Eσ)
  have hfun : (fun k : ℕ => (k.factorial : ℂ)⁻¹ • M ^ k) =
      fun k : ℕ => ((k.factorial : ℂ)⁻¹ * c0 ^ k) • E0 + ((k.factorial : ℂ)⁻¹ * c2 ^ k) • E2 +
        ((k.factorial : ℂ)⁻¹ * cr ^ k) • Eρ + ((k.factorial : ℂ)⁻¹ * cs ^ k) • Eσ := by
    funext k; rw [hpow k, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  rw [hfun]
  exact hsum_rhs.tsum_eq

theorem dr_cover2_spectral {m n c : ℕ} {X : SimpleGraph (Fin m)}
    (hcov : IsDRCoverOfComplete X n 2 c) :
    let δ : ℝ := (n : ℝ) - 2 * (c : ℝ) - 2
    let Δ : ℝ := δ ^ 2 + 4 * ((n : ℝ) - 1)
    let sΔ : ℝ := Real.sqrt Δ
    let ρ : ℝ := (δ + sΔ) / 2
    let σ : ℝ := (δ - sΔ) / 2
    1 ≤ c ∧ c + 2 ≤ n ∧ m = 2 * n ∧ 0 < sΔ ∧
    (∃ mρ mσ : ℕ, ((mσ : ℤ) - (mρ : ℤ) : ℝ) * sΔ = (n : ℝ) * δ) ∧
    (∀ t : ℝ, HasPSTAt X t ↔
      ∃ γ : ℂ,
        Complex.exp (Complex.I * (t : ℂ) * ((n : ℝ) - 1 : ℂ)) = γ ∧
        Complex.exp (Complex.I * (t : ℂ) * (-1 : ℂ)) = γ ∧
        Complex.exp (Complex.I * (t : ℂ) * (ρ : ℂ)) = -γ ∧
        Complex.exp (Complex.I * (t : ℂ) * (σ : ℂ)) = -γ) := by
  dsimp only
  set δ : ℝ := (n : ℝ) - 2 * (c : ℝ) - 2
  set Δ : ℝ := δ ^ 2 + 4 * ((n : ℝ) - 1)
  set sΔ : ℝ := Real.sqrt Δ
  set ρ : ℝ := (δ + sΔ) / 2
  set σ : ℝ := (δ - sΔ) / 2
  have ⟨hc_pos, hcn, _, hcard3⟩ := dr_cover_card_dist3 hcov
  have hm_eq : m = 2 * n := by
    obtain ⟨π, hfib, _, _⟩ := hcov.1
    have hcard : (Finset.univ : Finset (Fin m)).card =
        ∑ i : Fin n, (Finset.univ.filter (fun v : Fin m => π v = i)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)]
      · refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_eq_sum_ones]
      · intro _ _; exact Finset.mem_univ _
    simp only [Finset.card_univ, Fintype.card_fin, hfib, Finset.sum_const, smul_eq_mul] at hcard
    omega
  have hn3 : 3 ≤ n := by omega
  have hΔ_pos : 0 < Δ := by
    have : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    dsimp [Δ]; nlinarith [sq_nonneg δ]
  have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hρ_add_σ : ρ + σ = δ := by dsimp [ρ, σ]; ring
  have hρ_sub_σ : ρ - σ = sΔ := by dsimp [ρ, σ]; ring
  have hρ_mul_σ : ρ * σ = -((n : ℝ) - 1) := by
    dsimp [ρ, σ]
    have : (δ + sΔ) * (δ - sΔ) = δ ^ 2 - sΔ ^ 2 := by ring
    nlinarith [hsΔ_sq, show Δ = δ ^ 2 + 4 * ((n : ℝ) - 1) from rfl]
  have hρ_pos : 0 < ρ := by
    have hlt : |δ| < sΔ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg δ) (by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        dsimp [Δ]; linarith)
    dsimp [ρ]; linarith [neg_le_abs δ]
  have hσ_neg : σ < 0 := by
    have hlt : |δ| < sΔ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg δ) (by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        dsimp [Δ]; linarith)
    dsimp [σ]; linarith [le_abs_self δ]
  -- Unique antipodal involution mate φ
  have huniq3 : ∀ u : Fin m, ∃! v : Fin m, X.dist u v = 3 := by
    intro u
    have hc1 := hcard3 u
    simp only [show (2 : ℕ) - 1 = 1 from rfl] at hc1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
    refine ⟨v, ?_, ?_⟩
    · have : v ∈ Finset.univ.filter (fun w : Fin m => X.dist u w = 3) := by rw [hv]; simp
      exact (Finset.mem_filter.mp this).2
    · intro w hw
      have : w ∈ ({v} : Finset (Fin m)) := hv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
      exact Finset.mem_singleton.mp this
  choose φ hφ_dist hφ_uniq using huniq3
  dsimp only at hφ_dist hφ_uniq
  have hφ_invol : ∀ u : Fin m, φ (φ u) = u := fun u =>
    (hφ_uniq (φ u) u (by rw [SimpleGraph.dist_comm]; exact hφ_dist u)).symm
  have hφ_ne : ∀ u : Fin m, φ u ≠ u := by
    intro u h
    have hd := hφ_dist u
    rw [h, SimpleGraph.dist_self] at hd
    omega
  -- Real matrices A, A2, A3, J
  let A : Matrix (Fin m) (Fin m) ℝ := X.adjMatrix ℝ
  let A2 : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun u v => if X.dist u v = 2 then 1 else 0)
  let A3 : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun u v => if X.dist u v = 3 then 1 else 0)
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun _ _ => 1)
  have hA3_eq : ∀ u v : Fin m, A3 u v = if φ u = v then 1 else 0 := by
    intro u v
    dsimp [A3]
    by_cases h : φ u = v
    · rw [if_pos h, if_pos (h ▸ hφ_dist u)]
    · rw [if_neg h, if_neg (fun hd => h (hφ_uniq u v hd).symm)]
  have hA_symm : A.transpose = A := by
    ext u v; simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hA2_symm : A2.transpose = A2 := by
    ext u v; simp [A2, SimpleGraph.dist_comm]
  have hA3_symm : A3.transpose = A3 := by
    ext u v; simp [A3, SimpleGraph.dist_comm]
  have hJ_symm : J.transpose = J := by ext u v; rfl
  have hA3_sq : A3 * A3 = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (φ u)]
    · rw [hA3_eq u (φ u), if_pos rfl, one_mul, hA3_eq (φ u) v, hφ_invol u]
    · intro w _ hw; rw [hA3_eq u w, if_neg (Ne.symm hw), zero_mul]
    · intro h; exact absurd (Finset.mem_univ (φ u)) h
  have hdeg_all : ∀ u : Fin m, (Finset.univ.filter (fun w : Fin m => X.Adj u w)).card = n - 1 := by
    intro u
    have h0 := hcov.2.2.2.1 0 (by omega) u u SimpleGraph.dist_self
    convert h0 using 2
    ext w; simp [SimpleGraph.dist_eq_one_iff_adj]
  have hadj_phi_iff : ∀ u v : Fin m, X.Adj u (φ v) ↔ X.dist u v = 2 := by
    intro u v
    constructor
    · intro hadj
      have hset : Finset.univ.filter (fun w : Fin m => X.Adj (φ v) w ∧ X.dist v w = 2) =
          Finset.univ.filter (fun w : Fin m => X.Adj (φ v) w) := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
        · have hc3 := hcov.2.2.2.2 3 (by omega) le_rfl v (φ v) (hφ_dist v)
          rw [hdeg_all (φ v)]
          exact hc3.ge
      have hu_in : u ∈ Finset.univ.filter (fun w : Fin m => X.Adj (φ v) w ∧ X.dist v w = 2) := by
        rw [hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.symm⟩
      rw [SimpleGraph.dist_comm]; exact (Finset.mem_filter.mp hu_in).2.2
    · intro hdist
      have hb2 := hcov.2.2.2.1 2 (by omega) v u (by rw [SimpleGraph.dist_comm]; exact hdist)
      change (Finset.univ.filter (fun w : Fin m => X.Adj u w ∧ X.dist v w = 3)).card = 1 at hb2
      have hne : (Finset.univ.filter (fun w : Fin m => X.Adj u w ∧ X.dist v w = 3)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      have hw' := Finset.mem_filter.mp hw
      have hw_eq : w = φ v := hφ_uniq v w hw'.2.2
      exact hw_eq ▸ hw'.2.1
  have hA_A3 : A * A3 = A2 := by
    ext u v
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (φ v)]
    · have h3 : A3 (φ v) v = 1 := by rw [hA3_eq, hφ_invol, if_pos rfl]
      rw [h3, mul_one]
      simp [A, A2, SimpleGraph.adjMatrix_apply, hadj_phi_iff u v]
    · intro w _ hw
      have h3 : A3 w v = 0 := by
        rw [hA3_eq]; exact if_neg (fun heq => hw (by rw [← heq, hφ_invol]))
      rw [h3, mul_zero]
    · intro h; exact absurd (Finset.mem_univ (φ v)) h
  have hA3_A : A3 * A = A2 := by
    have htr := congrArg Matrix.transpose hA_A3
    rw [Matrix.transpose_mul, hA_symm, hA3_symm, hA2_symm] at htr
    exact htr
  have hsum_J : (1 : Matrix (Fin m) (Fin m) ℝ) + A + A2 + A3 = J := by
    ext u v
    simp only [Matrix.add_apply, Matrix.one_apply, A, A2, A3, J, Matrix.of_apply,
      SimpleGraph.adjMatrix_apply]
    have hle := hcov.2.2.1.1 u v
    have h0 : X.dist u v = 0 ↔ u = v := dist_eq_zero_iff_of_connected hcov.2.1
    have h1 : X.dist u v = 1 ↔ X.Adj u v := SimpleGraph.dist_eq_one_iff_adj
    have hd : X.dist u v = 0 ∨ X.dist u v = 1 ∨ X.dist u v = 2 ∨ X.dist u v = 3 := by omega
    rcases hd with h | h | h | h
    · have heq := h0.mp h
      have hna : ¬ X.Adj u v := fun ha => by have := h1.mpr ha; omega
      simp [heq, hna, h]
    · have hadj := h1.mp h
      have hne : u ≠ v := fun he => by have := h0.mpr he; omega
      simp [hne, hadj, h]
    · have hne : u ≠ v := fun he => by have := h0.mpr he; omega
      have hna : ¬ X.Adj u v := fun ha => by have := h1.mpr ha; omega
      simp [hne, hna, h]
    · have hne : u ≠ v := fun he => by have := h0.mpr he; omega
      have hna : ¬ X.Adj u v := fun ha => by have := h1.mpr ha; omega
      simp [hne, hna, h]
  have hA_J : A * J = ((n : ℝ) - 1) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, A, J, Matrix.of_apply, mul_one]
    have h1 : ∑ w : Fin m, X.adjMatrix ℝ u w = ((Finset.univ.filter (fun w : Fin m => X.Adj u w)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply]
    rw [h1, hdeg_all u, Nat.cast_sub (by omega), Nat.cast_one]
  have hJ_A : J * A = ((n : ℝ) - 1) • J := by
    have htr := congrArg Matrix.transpose hA_J
    rw [Matrix.transpose_mul, Matrix.transpose_smul, hA_symm, hJ_symm] at htr
    exact htr
  have hA3_J : A3 * J = J := by
    ext u v
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]
    rw [Finset.sum_eq_single (φ u)]
    · rw [hA3_eq u (φ u), if_pos rfl]
    · intro w _ hw; rw [hA3_eq u w, if_neg (Ne.symm hw)]
    · intro h; exact absurd (Finset.mem_univ (φ u)) h
  have hJ_A3 : J * A3 = J := by
    have htr := congrArg Matrix.transpose hA3_J
    rw [Matrix.transpose_mul, hA3_symm, hJ_symm] at htr
    exact htr
  have hJ_sq : J * J = (2 * (n : ℝ)) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hm_eq]; push_cast; ring
  have hA_sq : A * A = ((n : ℝ) - 1) • (1 : Matrix (Fin m) (Fin m) ℝ) +
      ((n : ℝ) - (c : ℝ) - 2) • A + (c : ℝ) • A2 := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, A, A2, Matrix.of_apply]
    have hcnt : ∑ w : Fin m, X.adjMatrix ℝ u w * X.adjMatrix ℝ w v =
        ((Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.Adj u w)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [SimpleGraph.adjMatrix_apply]
      by_cases h1 : X.Adj u w <;> by_cases h2 : X.Adj v w
      · simp [h1, h2, h2.symm]
      · have h2' : ¬ X.Adj w v := fun h => h2 h.symm
        simp [h1, h2, h2']
      · simp [h1, h2]
      · have h2' : ¬ X.Adj w v := fun h => h2 h.symm
        simp [h1, h2, h2']
    rw [hcnt]
    have hle := hcov.2.2.1.1 u v
    have h0 : X.dist u v = 0 ↔ u = v := dist_eq_zero_iff_of_connected hcov.2.1
    have h1 : X.dist u v = 1 ↔ X.Adj u v := SimpleGraph.dist_eq_one_iff_adj
    have hd : X.dist u v = 0 ∨ X.dist u v = 1 ∨ X.dist u v = 2 ∨ X.dist u v = 3 := by omega
    rcases hd with h | h | h | h
    · have heq := h0.mp h
      subst heq
      have hna : ¬ X.Adj u u := X.loopless.irrefl u
      have hf : Finset.univ.filter (fun w : Fin m => X.Adj u w ∧ X.Adj u w) =
          Finset.univ.filter (fun w : Fin m => X.Adj u w) := by ext w; simp
      rw [hf, hdeg_all u, Nat.cast_sub (by omega), Nat.cast_one]
      simp [SimpleGraph.adjMatrix_apply, hna, h]
    · have hadj := h1.mp h
      have hne : u ≠ v := fun he => by have := h0.mpr he; omega
      have hdeg := hdeg_all v
      have hpart : Finset.univ.filter (fun w : Fin m => X.Adj v w) =
          Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 2) ∪
          (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 1) ∪
           Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 0)) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hw
          have h1' := dist_le_succ_of_adj hcov.2.1 (x := u) hw
          have h2' := dist_ge_pred_of_adj hcov.2.1 (x := u) hw
          have hc3 : X.dist u w = 2 ∨ X.dist u w = 1 ∨ X.dist u w = 0 := by omega
          rcases hc3 with hx | hx | hx
          · exact Or.inl ⟨hw, hx⟩
          · exact Or.inr (Or.inl ⟨hw, hx⟩)
          · exact Or.inr (Or.inr ⟨hw, hx⟩)
        · rintro (hx | hx | hx) <;> exact hx.1
      have hd1 : Disjoint (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 2))
          (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 1) ∪
           Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 0)) := by
        rw [Finset.disjoint_left]; intro w hwa hwb
        have := (Finset.mem_filter.mp hwa).2.2
        rcases Finset.mem_union.mp hwb with h1' | h2'
        · have := (Finset.mem_filter.mp h1').2.2; omega
        · have := (Finset.mem_filter.mp h2').2.2; omega
      have hd2 : Disjoint (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 1))
          (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 0)) := by
        rw [Finset.disjoint_left]; intro w hwa hwb
        have := (Finset.mem_filter.mp hwa).2.2
        have := (Finset.mem_filter.mp hwb).2.2; omega
      rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          hcov.2.2.2.1 1 (by omega) u v h, hcov.2.2.2.2 1 le_rfl (by omega) u v h] at hdeg
      simp only at hdeg
      have heq_f : Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.Adj u w) =
          Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 1) := by
        ext w; simp [SimpleGraph.dist_eq_one_iff_adj]
      rw [heq_f]
      have hcard_a1 : (Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 1)).card = n - 2 - c := by omega
      rw [hcard_a1, show ((n - 2 - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) - 2 by
        have h1 : ((n - 2 - c : ℕ) : ℤ) = (n : ℤ) - (c : ℤ) - 2 := by omega
        exact_mod_cast h1]
      simp [SimpleGraph.adjMatrix_apply, hne, hadj, h]
    · have hne : u ≠ v := fun he => by have := h0.mpr he; omega
      have hna : ¬ X.Adj u v := fun ha => by have := h1.mpr ha; omega
      have heq_f : Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.Adj u w) =
          Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.dist u w = 1) := by
        ext w; simp [SimpleGraph.dist_eq_one_iff_adj]
      rw [heq_f]
      have hc2 := hcov.2.2.2.2 2 (by omega) (by omega) u v h
      dsimp only at hc2
      rw [hc2]
      simp [SimpleGraph.adjMatrix_apply, hne, hna, h]
    · have hne : u ≠ v := fun he => by have := h0.mpr he; omega
      have hna : ¬ X.Adj u v := fun ha => by have := h1.mpr ha; omega
      have hempty : Finset.univ.filter (fun w : Fin m => X.Adj v w ∧ X.Adj u w) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hw' := Finset.mem_filter.mp hw
        have htri := dist_triangle_of_connected hcov.2.1 u w v
        have h1' := SimpleGraph.dist_eq_one_iff_adj.mpr hw'.2.2
        have h2' := SimpleGraph.dist_eq_one_iff_adj.mpr hw'.2.1.symm
        omega
      rw [hempty, Finset.card_empty]
      simp [SimpleGraph.adjMatrix_apply, hne, hna, h]
  -- Four explicit spectral idempotents over ℝ
  let Pp : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (1 + A3)
  let Pm : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (1 - A3)
  let Am : Matrix (Fin m) (Fin m) ℝ := A * Pm
  let E0 : Matrix (Fin m) (Fin m) ℝ := (1 / (2 * (n : ℝ))) • J
  let E2 : Matrix (Fin m) (Fin m) ℝ := Pp - E0
  let Eρ : Matrix (Fin m) (Fin m) ℝ := (1 / sΔ) • (Am - σ • Pm)
  let Eσ : Matrix (Fin m) (Fin m) ℝ := (1 / sΔ) • (ρ • Pm - Am)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h2n_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hsΔ_ne : sΔ ≠ 0 := hsΔ_pos.ne'
  have hPp_sq : Pp * Pp = Pp := by
    dsimp [Pp]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
      Matrix.one_mul, Matrix.mul_one, hA3_sq]
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  have hPm_sq : Pm * Pm = Pm := by
    dsimp [Pm]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hA3_sq]
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  have hPp_Pm : Pp * Pm = 0 := by
    dsimp [Pp, Pm]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hA3_sq]
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  have hPm_Pp : Pm * Pp = 0 := by
    dsimp [Pp, Pm]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_add, mul_add,
      Matrix.one_mul, Matrix.mul_one, hA3_sq]
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  have hPp_add_Pm : Pp + Pm = 1 := by
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hPp_sub_Pm : Pp - Pm = A3 := by
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hA3_Pm : A3 * Pm = -Pm := by
    dsimp [Pm]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_one, hA3_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hA_Pm_comm : A * Pm = Pm * A := by
    dsimp [Pm]; rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, Matrix.mul_one,
      Matrix.one_mul, hA_A3, hA3_A]
  have hA_Pp_comm : A * Pp = Pp * A := by
    dsimp [Pp]; rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one,
      Matrix.one_mul, hA_A3, hA3_A]
  have hPp_E0 : Pp * E0 = E0 := by
    dsimp [Pp, E0]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, Matrix.one_mul, hA3_J]
    ext i j; simp; ring
  have hE0_Pp : E0 * Pp = E0 := by
    dsimp [Pp, E0]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, Matrix.mul_one, hJ_A3]
    ext i j; simp; ring
  have hPm_E0 : Pm * E0 = 0 := by
    dsimp [Pm, E0]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, Matrix.one_mul, hA3_J]
    ext i j; simp
  have hE0_Pm : E0 * Pm = 0 := by
    dsimp [Pm, E0]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, Matrix.mul_one, hJ_A3]
    ext i j; simp
  have hE0_sq : E0 * E0 = E0 := by
    dsimp [E0]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJ_sq, smul_smul]
    congr 1; field_simp [h2n_ne]
  have hE2_sq : E2 * E2 = E2 := by
    dsimp [E2]; rw [sub_mul, mul_sub, mul_sub, hPp_sq, hPp_E0, hE0_Pp, hE0_sq]
    abel
  have hE0_E2 : E0 * E2 = 0 := by dsimp [E2]; rw [mul_sub, hE0_Pp, hE0_sq, sub_self]
  have hE2_E0 : E2 * E0 = 0 := by dsimp [E2]; rw [sub_mul, hPp_E0, hE0_sq, sub_self]
  have hAm_Pm : Am * Pm = Am := by dsimp [Am]; rw [Matrix.mul_assoc, hPm_sq]
  have hPm_Am : Pm * Am = Am := by dsimp [Am]; rw [← Matrix.mul_assoc, ← hA_Pm_comm, Matrix.mul_assoc, hPm_sq]
  have hAm_sq : Am * Am = δ • Am + ((n : ℝ) - 1) • Pm := by
    have h1 : Am * Am = (A * A) * Pm := by
      dsimp [Am]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pm A Pm, ← hA_Pm_comm, Matrix.mul_assoc, hPm_sq, Matrix.mul_assoc]
    have hA2_Pm : A2 * Pm = -Am := by
      rw [← hA_A3, Matrix.mul_assoc, hA3_Pm, Matrix.mul_neg]
    rw [h1, hA_sq, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.one_mul, hA2_Pm]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Am, δ]
    ring
  obtain ⟨hEρ_add_Eσ, hEρ_sq, hEσ_sq, hEρ_Eσ, hEσ_Eρ, hAm_decomp⟩ :=
    quad_idemp_algebra Pm Am δ ((n : ℝ) - 1) sΔ ρ σ hsΔ_ne hρ_add_σ hρ_sub_σ hρ_mul_σ
      hPm_sq hAm_Pm hPm_Am hAm_sq
  have hE0_Am : E0 * Am = 0 := by
    calc E0 * Am = E0 * (A * Pm) := rfl
      _ = E0 * (Pm * A) := by rw [hA_Pm_comm]
      _ = (E0 * Pm) * A := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hE0_Pm, Matrix.zero_mul]
  have hAm_E0 : Am * E0 = 0 := by
    calc Am * E0 = A * (Pm * E0) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hPm_E0, Matrix.mul_zero]
  have hPp_Am : Pp * Am = 0 := by
    calc Pp * Am = Pp * (A * Pm) := rfl
      _ = Pp * (Pm * A) := by rw [hA_Pm_comm]
      _ = (Pp * Pm) * A := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hPp_Pm, Matrix.zero_mul]
  have hAm_Pp : Am * Pp = 0 := by
    calc Am * Pp = A * (Pm * Pp) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hPm_Pp, Matrix.mul_zero]
  have hE0_Eρ : E0 * Eρ = 0 := by
    dsimp [Eρ]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hE0_Am, hE0_Pm, smul_zero, sub_self, smul_zero]
  have hE0_Eσ : E0 * Eσ = 0 := by
    dsimp [Eσ]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hE0_Am, hE0_Pm, smul_zero, sub_self, smul_zero]
  have hEρ_E0 : Eρ * E0 = 0 := by
    dsimp [Eρ]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hAm_E0, hPm_E0, smul_zero, sub_self, smul_zero]
  have hEσ_E0 : Eσ * E0 = 0 := by
    dsimp [Eσ]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hAm_E0, hPm_E0, smul_zero, sub_self, smul_zero]
  have hE2_Eρ : E2 * Eρ = 0 := by
    dsimp [E2]; rw [sub_mul, hE0_Eρ, sub_zero]
    dsimp [Eρ]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hPp_Am, hPp_Pm, smul_zero, sub_self, smul_zero]
  have hE2_Eσ : E2 * Eσ = 0 := by
    dsimp [E2]; rw [sub_mul, hE0_Eσ, sub_zero]
    dsimp [Eσ]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hPp_Am, hPp_Pm, smul_zero, sub_self, smul_zero]
  have hEρ_E2 : Eρ * E2 = 0 := by
    dsimp [E2]; rw [mul_sub, hEρ_E0, sub_zero]
    dsimp [Eρ]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hAm_Pp, hPm_Pp, smul_zero, sub_self, smul_zero]
  have hEσ_E2 : Eσ * E2 = 0 := by
    dsimp [E2]; rw [mul_sub, hEσ_E0, sub_zero]
    dsimp [Eσ]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hAm_Pp, hPm_Pp, smul_zero, sub_self, smul_zero]
  have hsum_E : E0 + E2 + Eρ + Eσ = 1 := by
    calc E0 + E2 + Eρ + Eσ = (E0 + E2) + (Eρ + Eσ) := by abel
      _ = Pp + Pm := by rw [show E0 + E2 = Pp by dsimp [E2]; abel, hEρ_add_Eσ]
      _ = 1 := hPp_add_Pm
  have hA3_decomp : A3 = E0 + E2 - Eρ - Eσ := by
    calc A3 = Pp - Pm := hPp_sub_Pm.symm
      _ = (E0 + E2) - (Eρ + Eσ) := by rw [show E0 + E2 = Pp by dsimp [E2]; abel, hEρ_add_Eσ]
      _ = E0 + E2 - Eρ - Eσ := by abel
  have hA_Pp : A * Pp = ((n : ℝ) - 1) • E0 + (-1 : ℝ) • E2 := by
    have h1 : A * Pp = (1 / 2 : ℝ) • J - Pp := by
      dsimp [Pp]
      rw [Matrix.mul_smul, mul_add, Matrix.mul_one, hA_A3]
      have hsub : A + A2 = J - (1 + A3) := by
        ext i j; have := congrFun (congrFun hsum_J i) j; simp at this ⊢; linarith
      rw [hsub, smul_sub]
    rw [h1]
    dsimp [E0, E2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [h2n_ne]
    ring
  have hA_Pm : A * Pm = ρ • Eρ + σ • Eσ := hAm_decomp
  have hA_decomp : A = ((n : ℝ) - 1) • E0 + (-1 : ℝ) • E2 + ρ • Eρ + σ • Eσ := by
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (Pp + Pm) := by rw [hPp_add_Pm]
      _ = A * Pp + A * Pm := mul_add _ _ _
      _ = ((n : ℝ) - 1) • E0 + (-1 : ℝ) • E2 + (ρ • Eρ + σ • Eσ) := by rw [hA_Pp, hA_Pm]
      _ = ((n : ℝ) - 1) • E0 + (-1 : ℝ) • E2 + ρ • Eρ + σ • Eσ := by abel
  -- Traces & symmetry of E0, E2, Eρ, Eσ
  have hA_tr : A.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, A, SimpleGraph.adjMatrix_apply, X.loopless.irrefl]
  have hA2_tr : A2.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, A2]
  have hA3_tr : A3.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, A3]
  have h1_tr : (1 : Matrix (Fin m) (Fin m) ℝ).trace = 2 * (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hm_eq]
  have hJ_tr : J.trace = 2 * (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, J, hm_eq]
  have hPm_tr : Pm.trace = (n : ℝ) := by
    dsimp [Pm]; rw [Matrix.trace_smul, Matrix.trace_sub, h1_tr, hA3_tr, sub_zero, smul_eq_mul]; ring
  have hPp_tr : Pp.trace = (n : ℝ) := by
    dsimp [Pp]; rw [Matrix.trace_smul, Matrix.trace_add, h1_tr, hA3_tr, add_zero, smul_eq_mul]; ring
  have hAm_tr : Am.trace = 0 := by
    dsimp [Am, Pm]
    rw [Matrix.mul_smul, mul_sub, Matrix.mul_one, hA_A3, Matrix.trace_smul, Matrix.trace_sub,
        hA_tr, hA2_tr, sub_self, smul_zero]
  have hE0_tr : E0.trace = 1 := by
    dsimp [E0]; rw [Matrix.trace_smul, hJ_tr, smul_eq_mul]; field_simp [h2n_ne]
  have hE2_tr : E2.trace = (n : ℝ) - 1 := by
    dsimp [E2]; rw [Matrix.trace_sub, hPp_tr, hE0_tr]
  have hEρ_tr : Eρ.trace = -(n : ℝ) * σ / sΔ := by
    dsimp [Eρ]; rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hAm_tr, hPm_tr, smul_eq_mul, smul_eq_mul]
    ring
  have hEσ_tr : Eσ.trace = (n : ℝ) * ρ / sΔ := by
    dsimp [Eσ]; rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hAm_tr, hPm_tr, smul_eq_mul, smul_eq_mul]
    ring
  have hPm_symm : Pm.transpose = Pm := by
    ext i j
    have h3 := congrFun (congrFun hA3_symm i) j
    simp only [Pm, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply] at h3 ⊢
    by_cases hij : i = j
    · subst hij; simp [h3]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, h3]
  have hAm_symm : Am.transpose = Am := by
    dsimp [Am]; rw [Matrix.transpose_mul, hA_symm, hPm_symm, ← hA_Pm_comm]
  have hEρ_symm : Eρ.transpose = Eρ := by
    ext i j
    have ha := congrFun (congrFun hAm_symm i) j
    have hp := congrFun (congrFun hPm_symm i) j
    simp only [Eρ, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply] at ha hp ⊢
    rw [ha, hp]
  have hEσ_symm : Eσ.transpose = Eσ := by
    ext i j
    have ha := congrFun (congrFun hAm_symm i) j
    have hp := congrFun (congrFun hPm_symm i) j
    simp only [Eσ, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply] at ha hp ⊢
    rw [ha, hp]
  obtain ⟨mρ, hmρ⟩ := trace_symm_idemp_nat Eρ hEρ_symm hEρ_sq
  obtain ⟨mσ, hmσ⟩ := trace_symm_idemp_nat Eσ hEσ_symm hEσ_sq
  have hmult_diff : ((mσ : ℤ) - (mρ : ℤ) : ℝ) * sΔ = (n : ℝ) * δ := by
    have h1 : (mσ : ℝ) = (n : ℝ) * ρ / sΔ := hmσ.symm.trans hEσ_tr
    have h2 : (mρ : ℝ) = -(n : ℝ) * σ / sΔ := hmρ.symm.trans hEρ_tr
    have hcast : (((mσ : ℤ) - (mρ : ℤ) : ℤ) : ℝ) = (mσ : ℝ) - (mρ : ℝ) := by push_cast; ring
    have h1' : ((mσ : ℝ) - (mρ : ℝ)) * sΔ = (n : ℝ) * (ρ + σ) := by
      rw [h1, h2]; field_simp [hsΔ_ne]; ring
    rw [hρ_add_σ] at h1'
    exact h1'
  -- Nonzeroness of complex lifts E0C, E2C, EρC, EσC
  let lift : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let E0C := lift E0
  let E2C := lift E2
  let EρC := lift Eρ
  let EσC := lift Eσ
  have hlift_smul : ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℝ), lift (r • M) = (r : ℂ) • lift M := by
    intro r M; ext i j; simp [lift]
  have hlift_A : lift A = X.adjMatrix ℂ := by
    ext i j; simp [lift, A, SimpleGraph.adjMatrix_apply]
  have hlift_A3 : lift A3 = distMatrix X 3 := by
    ext i j; simp [lift, A3, distMatrix]
  have hE0C_ne : E0C ≠ 0 := by
    intro h0
    have htr0 : E0.trace = 0 := by
      have : E0 = 0 := by ext i j; exact Complex.ofReal_eq_zero.mp (congrFun (congrFun h0 i) j)
      rw [this, Matrix.trace_zero]
    linarith [hE0_tr]
  have hE2C_ne : E2C ≠ 0 := by
    intro h0
    have htr0 : E2.trace = 0 := by
      have : E2 = 0 := by ext i j; exact Complex.ofReal_eq_zero.mp (congrFun (congrFun h0 i) j)
      rw [this, Matrix.trace_zero]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith [hE2_tr]
  have hEρC_ne : EρC ≠ 0 := by
    intro h0
    have htr0 : Eρ.trace = 0 := by
      have : Eρ = 0 := by ext i j; exact Complex.ofReal_eq_zero.mp (congrFun (congrFun h0 i) j)
      rw [this, Matrix.trace_zero]
    have hpos : 0 < -(n : ℝ) * σ / sΔ := div_pos (by nlinarith [show (0 : ℝ) < (n : ℝ) by positivity]) hsΔ_pos
    linarith [hEρ_tr]
  have hEσC_ne : EσC ≠ 0 := by
    intro h0
    have htr0 : Eσ.trace = 0 := by
      have : Eσ = 0 := by ext i j; exact Complex.ofReal_eq_zero.mp (congrFun (congrFun h0 i) j)
      rw [this, Matrix.trace_zero]
    have hpos : 0 < (n : ℝ) * ρ / sΔ := div_pos (mul_pos (by positivity) hρ_pos) hsΔ_pos
    linarith [hEσ_tr]
  -- Spectral expansion of transitionMatrix X t
  have hU_exp : ∀ t : ℝ,
      transitionMatrix X t =
        Complex.exp (Complex.I * (t : ℂ) * ((n : ℝ) - 1 : ℂ)) • E0C +
        Complex.exp (Complex.I * (t : ℂ) * (-1 : ℂ)) • E2C +
        Complex.exp (Complex.I * (t : ℂ) * (ρ : ℂ)) • EρC +
        Complex.exp (Complex.I * (t : ℂ) * (σ : ℂ)) • EσC := by
    intro t
    have hAC : X.adjMatrix ℂ =
        (((n : ℝ) - 1 : ℝ) : ℂ) • E0C + ((-1 : ℝ) : ℂ) • E2C + (ρ : ℂ) • EρC + (σ : ℂ) • EσC := by
      rw [← hlift_A, hA_decomp]
      simp only [map_add, hlift_smul]; rfl
    have hB : (Complex.I * (t : ℂ)) • X.adjMatrix ℂ =
        (Complex.I * (t : ℂ) * ((n : ℝ) - 1 : ℂ)) • E0C +
        (Complex.I * (t : ℂ) * (-1 : ℂ)) • E2C +
        (Complex.I * (t : ℂ) * (ρ : ℂ)) • EρC +
        (Complex.I * (t : ℂ) * (σ : ℂ)) • EσC := by
      rw [hAC, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      simp
    unfold transitionMatrix
    exact four_idemp_exp _ E0C E2C EρC EσC _ _ _ _
      (by change lift E0 + lift E2 + lift Eρ + lift Eσ = 1; rw [← map_add, ← map_add, ← map_add, hsum_E, map_one]) hB
      (by change lift E0 * lift E0 = lift E0; rw [← map_mul, hE0_sq])
      (by change lift E2 * lift E2 = lift E2; rw [← map_mul, hE2_sq])
      (by change lift Eρ * lift Eρ = lift Eρ; rw [← map_mul, hEρ_sq])
      (by change lift Eσ * lift Eσ = lift Eσ; rw [← map_mul, hEσ_sq])
      (by change lift E0 * lift E2 = 0; rw [← map_mul, hE0_E2, map_zero])
      (by change lift E2 * lift E0 = 0; rw [← map_mul, hE2_E0, map_zero])
      (by change lift E0 * lift Eρ = 0; rw [← map_mul, hE0_Eρ, map_zero])
      (by change lift Eρ * lift E0 = 0; rw [← map_mul, hEρ_E0, map_zero])
      (by change lift E0 * lift Eσ = 0; rw [← map_mul, hE0_Eσ, map_zero])
      (by change lift Eσ * lift E0 = 0; rw [← map_mul, hEσ_E0, map_zero])
      (by change lift E2 * lift Eρ = 0; rw [← map_mul, hE2_Eρ, map_zero])
      (by change lift Eρ * lift E2 = 0; rw [← map_mul, hEρ_E2, map_zero])
      (by change lift E2 * lift Eσ = 0; rw [← map_mul, hE2_Eσ, map_zero])
      (by change lift Eσ * lift E2 = 0; rw [← map_mul, hEσ_E2, map_zero])
      (by change lift Eρ * lift Eσ = 0; rw [← map_mul, hEρ_Eσ, map_zero])
      (by change lift Eσ * lift Eρ = 0; rw [← map_mul, hEσ_Eρ, map_zero])
  refine ⟨hc_pos, hcn, hm_eq, hsΔ_pos, ⟨mρ, mσ, hmult_diff⟩, ?_⟩
  intro t
  have hA3C : distMatrix X 3 = E0C + E2C - EρC - EσC := by
    rw [← hlift_A3, hA3_decomp]; simp only [map_add, map_sub]; rfl
  constructor
  · intro hpst
    have hdsch := drg_dist_scheme X _ _ hcov.2
    have hdbel : BelongsToScheme X (fun k : Fin 4 => distMatrix X k.val) := by
      refine ⟨hdsch, Pi.single 1 1, ?_⟩
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · simp only [Pi.single_eq_same, one_smul]
        ext u v; simp [SimpleGraph.adjMatrix_apply, distMatrix, SimpleGraph.dist_eq_one_iff_adj]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨T, γ, _, hUeq, _, hdrg_part⟩ := prove_claim_2 m 3 X _ t hdbel hpst
    obtain ⟨_, hT3⟩ := hdrg_part _ _ hcov.2
    rw [hT3] at hUeq
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · have hmul := congrArg (fun M => M * E0C) (hU_exp t |>.symm.trans hUeq)
      have h00 : E0C * E0C = E0C := by change lift E0 * lift E0 = lift E0; rw [← map_mul, hE0_sq]
      have h20 : E2C * E0C = 0 := by change lift E2 * lift E0 = 0; rw [← map_mul, hE2_E0, map_zero]
      have hr0 : EρC * E0C = 0 := by change lift Eρ * lift E0 = 0; rw [← map_mul, hEρ_E0, map_zero]
      have hs0 : EσC * E0C = 0 := by change lift Eσ * lift E0 = 0; rw [← map_mul, hEσ_E0, map_zero]
      rw [hA3C] at hmul
      simp only [add_mul, sub_mul, Matrix.smul_mul, h00, h20, hr0, hs0, smul_zero, add_zero, sub_zero] at hmul
      by_contra hne
      apply hE0C_ne
      have hsub : (Complex.exp (Complex.I * (t : ℂ) * ((n : ℝ) - 1 : ℂ)) - γ) • E0C = 0 := by
        rw [sub_smul, hmul, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    · have hmul := congrArg (fun M => M * E2C) (hU_exp t |>.symm.trans hUeq)
      have h02 : E0C * E2C = 0 := by change lift E0 * lift E2 = 0; rw [← map_mul, hE0_E2, map_zero]
      have h22 : E2C * E2C = E2C := by change lift E2 * lift E2 = lift E2; rw [← map_mul, hE2_sq]
      have hr2 : EρC * E2C = 0 := by change lift Eρ * lift E2 = 0; rw [← map_mul, hEρ_E2, map_zero]
      have hs2 : EσC * E2C = 0 := by change lift Eσ * lift E2 = 0; rw [← map_mul, hEσ_E2, map_zero]
      rw [hA3C] at hmul
      simp only [add_mul, sub_mul, Matrix.smul_mul, h02, h22, hr2, hs2, smul_zero, add_zero, zero_add, sub_zero] at hmul
      by_contra hne
      apply hE2C_ne
      have hsub : (Complex.exp (Complex.I * (t : ℂ) * (-1 : ℂ)) - γ) • E2C = 0 := by
        rw [sub_smul, hmul, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    · have hmul := congrArg (fun M => M * EρC) (hU_exp t |>.symm.trans hUeq)
      have h0r : E0C * EρC = 0 := by change lift E0 * lift Eρ = 0; rw [← map_mul, hE0_Eρ, map_zero]
      have h2r : E2C * EρC = 0 := by change lift E2 * lift Eρ = 0; rw [← map_mul, hE2_Eρ, map_zero]
      have hrr : EρC * EρC = EρC := by change lift Eρ * lift Eρ = lift Eρ; rw [← map_mul, hEρ_sq]
      have hsr : EσC * EρC = 0 := by change lift Eσ * lift Eρ = 0; rw [← map_mul, hEσ_Eρ, map_zero]
      rw [hA3C] at hmul
      simp only [add_mul, sub_mul, Matrix.smul_mul, h0r, h2r, hrr, hsr, smul_zero, add_zero, zero_add, sub_zero, zero_sub] at hmul
      by_contra hne
      apply hEρC_ne
      have hsub : (Complex.exp (Complex.I * (t : ℂ) * (ρ : ℂ)) - (-γ)) • EρC = 0 := by
        rw [sub_smul, neg_smul, hmul, smul_neg, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    · have hmul := congrArg (fun M => M * EσC) (hU_exp t |>.symm.trans hUeq)
      have h0s : E0C * EσC = 0 := by change lift E0 * lift Eσ = 0; rw [← map_mul, hE0_Eσ, map_zero]
      have h2s : E2C * EσC = 0 := by change lift E2 * lift Eσ = 0; rw [← map_mul, hE2_Eσ, map_zero]
      have hrs : EρC * EσC = 0 := by change lift Eρ * lift Eσ = 0; rw [← map_mul, hEρ_Eσ, map_zero]
      have hss : EσC * EσC = EσC := by change lift Eσ * lift Eσ = lift Eσ; rw [← map_mul, hEσ_sq]
      rw [hA3C] at hmul
      simp only [add_mul, sub_mul, Matrix.smul_mul, h0s, h2s, hrs, hss, smul_zero, add_zero, zero_add, sub_zero, zero_sub] at hmul
      by_contra hne
      apply hEσC_ne
      have hsub : (Complex.exp (Complex.I * (t : ℂ) * (σ : ℂ)) - (-γ)) • EσC = 0 := by
        rw [sub_smul, neg_smul, hmul, smul_neg, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  · rintro ⟨γ, h0, h2, hr, hs⟩
    have hUeq : transitionMatrix X t = γ • distMatrix X 3 := by
      rw [hU_exp t, h0, h2, hr, hs, hA3C]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hm_pos : 0 < m := by omega
    let u0 : Fin m := ⟨0, hm_pos⟩
    refine ⟨u0, φ u0, (hφ_ne u0).symm, γ, ?_⟩
    rw [hUeq, Matrix.smul_mulVec]
    congr 1
    funext w
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, distMatrix, Matrix.of_apply]
    by_cases h : w = φ u0
    · rw [if_pos h, if_pos (by rw [h, SimpleGraph.dist_comm]; exact hφ_dist u0)]
    · rw [if_neg h, if_neg (fun hd => h (hφ_uniq u0 w (by rw [SimpleGraph.dist_comm]; exact hd)))]

-- ========================
-- Proof of claim_6 (Theorem 5.3)
-- ========================

theorem exp_I_mul_eq_neg_one_iff (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = -1 ↔ ∃ k : ℤ, x = (2 * (k : ℝ) + 1) * Real.pi := by
  constructor
  · intro h
    have h1 : Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * ((x - Real.pi : ℝ) : ℂ) = Complex.I * (x : ℂ) - Complex.I * (Real.pi : ℂ) := by
        push_cast; ring
      rw [this, Complex.exp_sub, h, mul_comm Complex.I, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    linarith
  · rintro ⟨k, rfl⟩
    have harg : Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩, one_mul, Complex.exp_pi_mul_I]

theorem exp_I_mul_eq_one_iff (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = 1 ↔ ∃ k : ℤ, x = 2 * (k : ℝ) * Real.pi := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    linarith
  · rintro ⟨k, rfl⟩
    exact Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩

theorem prove_claim_6 : claim_6 := by
  intro m n c X hcov hδ τ hpst
  have hspec := dr_cover2_spectral hcov
  obtain ⟨_, _, _, _, _, hpst_iff⟩ := hspec
  obtain ⟨γ, h0, h2, hr, hs⟩ := (hpst_iff τ).mp hpst
  have hδR : (n : ℝ) - 2 * (c : ℝ) - 2 = 0 := by exact_mod_cast hδ
  have hρ_eq : ((n : ℝ) - 2 * (c : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2 * (c : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1))) / 2 =
      Real.sqrt ((n : ℝ) - 1) := by
    rw [hδR, zero_add, zero_pow (by norm_num), zero_add, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hσ_eq : ((n : ℝ) - 2 * (c : ℝ) - 2 - Real.sqrt (((n : ℝ) - 2 * (c : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1))) / 2 =
      -Real.sqrt ((n : ℝ) - 1) := by
    rw [hδR, zero_sub, zero_pow (by norm_num), zero_add, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [hρ_eq] at hr
  rw [hσ_eq] at hs
  have h1 : Complex.exp (Complex.I * ((τ * (Real.sqrt ((n : ℝ) - 1) + 1) : ℝ) : ℂ)) = -1 := by
    have harg : Complex.I * ((τ * (Real.sqrt ((n : ℝ) - 1) + 1) : ℝ) : ℂ) =
        Complex.I * (τ : ℂ) * (Real.sqrt ((n : ℝ) - 1) : ℂ) - Complex.I * (τ : ℂ) * (-1 : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_sub, hr, h2, neg_div, div_self (h2 ▸ Complex.exp_ne_zero _)]
  have h2' : Complex.exp (Complex.I * ((τ * (1 - Real.sqrt ((n : ℝ) - 1)) : ℝ) : ℂ)) = -1 := by
    have harg : Complex.I * ((τ * (1 - Real.sqrt ((n : ℝ) - 1)) : ℝ) : ℂ) =
        Complex.I * (τ : ℂ) * ((-Real.sqrt ((n : ℝ) - 1) : ℝ) : ℂ) - Complex.I * (τ : ℂ) * (-1 : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_sub, hs, h2, neg_div, div_self (h2 ▸ Complex.exp_ne_zero _)]
  obtain ⟨m1, hm1⟩ := (exp_I_mul_eq_neg_one_iff _).mp h1
  obtain ⟨m2, hm2⟩ := (exp_I_mul_eq_neg_one_iff _).mp h2'
  let M : ℤ := m1 + m2 + 1
  have hτ_eq : τ = (M : ℝ) * Real.pi := by
    have : 2 * τ = 2 * (M : ℝ) * Real.pi := by push_cast [M]; linarith
    linarith
  have hM_ne : M ≠ 0 := by
    intro hM0
    rw [hM0, Int.cast_zero, zero_mul] at hτ_eq
    rw [hτ_eq, zero_mul] at hm1
    have hpi : 0 < Real.pi := Real.pi_pos
    have : (2 * (m1 : ℝ) + 1) = 0 := by nlinarith
    have : (2 * m1 + 1 : ℤ) = 0 := by exact_mod_cast this
    omega
  have hsqrt_rat : (M : ℝ) * Real.sqrt ((n : ℝ) - 1) = ((m1 - m2 : ℤ) : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have : 2 * τ * Real.sqrt ((n : ℝ) - 1) = 2 * ((m1 - m2 : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    rw [hτ_eq] at this
    have : (M : ℝ) * Real.sqrt ((n : ℝ) - 1) * Real.pi = ((m1 - m2 : ℤ) : ℝ) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi this
  have hsq_int : (M : ℤ) ^ 2 * ((n : ℤ) - 1) = (m1 - m2) ^ 2 := by
    have hr_sq : ((M : ℝ) * Real.sqrt ((n : ℝ) - 1)) ^ 2 = ((m1 - m2 : ℤ) : ℝ) ^ 2 := by rw [hsqrt_rat]
    rw [mul_pow, Real.sq_sqrt (by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith)] at hr_sq
    exact_mod_cast hr_sq
  have hrat_sq : (((m1 - m2 : ℤ) : ℚ) / (M : ℚ)) ^ 2 = ((n - 1 : ℕ) : ℚ) := by
    have hM_q : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne
    have h1' : (M : ℚ) ^ 2 * ((n - 1 : ℕ) : ℚ) = ((m1 - m2 : ℤ) : ℚ) ^ 2 := by
      have : (1 : ℕ) ≤ n := by omega
      zify [this]
      exact_mod_cast hsq_int
    field_simp [hM_q]
    linarith
  have his_int : IsIntegral ℤ (((m1 - m2 : ℤ) : ℚ) / (M : ℚ)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((n - 1 : ℕ) : ℤ), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp only [eq_intCast, Int.cast_natCast, sub_eq_zero]
      exact hrat_sq
  obtain ⟨sZ, hsZ⟩ := IsIntegrallyClosed.isIntegral_iff.mp his_int
  have hsZ_eq : (sZ : ℚ) = ((m1 - m2 : ℤ) : ℚ) / (M : ℚ) := hsZ
  have hsZ_sq : sZ ^ 2 = (n : ℤ) - 1 := by
    have h1' : (sZ : ℚ) ^ 2 = ((n - 1 : ℕ) : ℚ) := by rw [hsZ_eq]; exact hrat_sq
    have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hn1] at h1'
    exact_mod_cast h1'
  have hs_abs : Real.sqrt ((n : ℝ) - 1) = (|sZ| : ℝ) := by
    have hsq : ((|sZ| : ℤ) : ℝ) ^ 2 = (n : ℝ) - 1 := by
      have : |sZ| ^ 2 = (n : ℤ) - 1 := by rw [sq_abs]; exact hsZ_sq
      exact_mod_cast this
    have hnn : (0 : ℝ) ≤ ((|sZ| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg sZ
    rw [← hsq, Real.sqrt_sq hnn]
    push_cast; rfl
  rw [hτ_eq, hs_abs] at hm1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm1_eq : M * (|sZ| + 1) = 2 * m1 + 1 := by
    have hreal : ((M * (|sZ| + 1) : ℤ) : ℝ) * Real.pi = ((2 * m1 + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    exact Int.cast_injective (mul_right_cancel₀ hpi hreal)
  have hs_odd : |sZ| % 2 = 1 := by
    have hn_even : (n : ℤ) % 2 = 0 := by omega
    have hsq_odd : (|sZ| ^ 2) % 2 = 1 := by rw [sq_abs, hsZ_sq]; omega
    have : |sZ| % 2 = 0 ∨ |sZ| % 2 = 1 := Int.emod_two_eq_zero_or_one |sZ|
    rcases this with h0 | h1'
    · have : (|sZ| ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
      omega
    · exact h1'
  have heven : (M * (|sZ| + 1)) % 2 = 0 := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, |sZ| + 1 = 2 * q := ⟨(|sZ| + 1) / 2, by omega⟩
    rw [hq, show M * (2 * q) = 2 * (M * q) by ring]; omega
  omega

-- ========================
-- Proof of claim_7 (Theorem 5.6)
-- ========================

theorem prove_claim_7 : claim_7 := by
  constructor
  · -- Part 1: δ = -2
    intro m n c X hcov hδ
    have ⟨hc_pos, hcn, _, hsΔ_pos, ⟨mρ, mσ, hmult⟩, hpst_iff⟩ := dr_cover2_spectral hcov
    have hδR : (n : ℝ) - 2 * (c : ℝ) - 2 = -2 := by exact_mod_cast hδ
    have hsΔ_eq : Real.sqrt (((n : ℝ) - 2 * (c : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1)) = 2 * Real.sqrt (n : ℝ) := by
      rw [hδR]
      have : (-2 : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) = 4 * (n : ℝ) := by ring
      rw [this, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsΔ_eq, hδR] at hmult
    have hn3 : 3 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    set sZ : ℤ := (mρ : ℤ) - (mσ : ℤ)
    have hsq_eq : (sZ : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := by
      have hsZ_cast : (sZ : ℝ) = (mρ : ℝ) - (mσ : ℝ) := by dsimp [sZ]; push_cast; ring
      have hm_cast : ((mσ : ℝ) - (mρ : ℝ)) * (2 * Real.sqrt (n : ℝ)) = (n : ℝ) * (-2) := by
        simpa using hmult
      rw [hsZ_cast]; linarith
    have hsn_eq : Real.sqrt (n : ℝ) = (sZ : ℝ) := by
      have : (sZ : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [hsq_eq, Real.mul_self_sqrt hn_pos.le]
      exact (mul_right_cancel₀ hsn_pos.ne' this).symm
    have hsZ_pos : 0 < sZ := by
      have : (0 : ℝ) < (sZ : ℝ) := by linarith
      exact_mod_cast this
    have hn_sq : (n : ℤ) = sZ ^ 2 := by
      have : (sZ : ℝ) ^ 2 = (n : ℝ) := by rw [← hsn_eq, Real.sq_sqrt hn_pos.le]
      exact_mod_cast this.symm
    have hsZ_even : ∃ k : ℤ, sZ = 2 * k := by
      have hn_even : (n : ℤ) % 2 = 0 := by omega
      have hsq_even : (sZ ^ 2) % 2 = 0 := by rw [← hn_sq]; exact hn_even
      have hrem : sZ % 2 = 0 ∨ sZ % 2 = 1 := Int.emod_two_eq_zero_or_one sZ
      rcases hrem with h0 | h1
      · exact ⟨sZ / 2, by omega⟩
      · have : (sZ ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, h1]; norm_num
        omega
    obtain ⟨k, hk⟩ := hsZ_even
    rw [hpst_iff (Real.pi / Real.sqrt (n : ℝ))]
    refine ⟨Complex.exp (-Complex.I * ((Real.pi / (sZ : ℝ) : ℝ) : ℂ)), ?_, ?_, ?_, ?_⟩
    · -- λ_0 = n - 1 = s^2 - 1
      have harg : Complex.I * ((Real.pi / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((n : ℝ) - 1 : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) + (-Complex.I * ((Real.pi / (sZ : ℝ) : ℝ) : ℂ)) := by
        rw [hsn_eq]
        have hnC : (n : ℂ) = (sZ : ℂ) ^ 2 := by exact_mod_cast hn_sq
        have hsC : (sZ : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk
        have hsne : (sZ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hsZ_pos.ne'
        push_cast
        rw [hnC]
        field_simp [hsne]
        rw [hsC]; ring
      rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩, one_mul]
    · -- λ_2 = -1
      rw [hsn_eq]; congr 1; push_cast; ring
    · -- ρ = s - 1
      rw [hsΔ_eq, hδR, hsn_eq]
      have harg : Complex.I * ((Real.pi / (sZ : ℝ) : ℝ) : ℂ) * (((-2 + 2 * (sZ : ℝ)) / 2 : ℝ) : ℂ) =
          Real.pi * Complex.I + (-Complex.I * ((Real.pi / (sZ : ℝ) : ℝ) : ℂ)) := by
        have hsne : (sZ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hsZ_pos.ne'
        push_cast; field_simp [hsne]; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
    · -- σ = -s - 1
      rw [hsΔ_eq, hδR, hsn_eq]
      have harg : Complex.I * ((Real.pi / (sZ : ℝ) : ℝ) : ℂ) * (((-2 - 2 * (sZ : ℝ)) / 2 : ℝ) : ℂ) =
          (-Real.pi * Complex.I) + (-Complex.I * ((Real.pi / (sZ : ℝ) : ℝ) : ℂ)) := by
        have hsne : (sZ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hsZ_pos.ne'
        push_cast; field_simp [hsne]; ring
      rw [harg, Complex.exp_add, show -Real.pi * Complex.I = -(Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul]
  · -- Part 2: δ = +2
    intro m n c X hcov hδ
    have ⟨hc_pos, hcn, _, hsΔ_pos, ⟨mρ, mσ, hmult⟩, hpst_iff⟩ := dr_cover2_spectral hcov
    have hδR : (n : ℝ) - 2 * (c : ℝ) - 2 = 2 := by exact_mod_cast hδ
    have hsΔ_eq : Real.sqrt (((n : ℝ) - 2 * (c : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1)) = 2 * Real.sqrt (n : ℝ) := by
      rw [hδR]
      have : (2 : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) = 4 * (n : ℝ) := by ring
      rw [this, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsΔ_eq, hδR] at hmult
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    set sZ : ℤ := (mσ : ℤ) - (mρ : ℤ)
    have hsn_eq : Real.sqrt (n : ℝ) = (sZ : ℝ) := by
      have hsZ_cast : (sZ : ℝ) = (mσ : ℝ) - (mρ : ℝ) := by dsimp [sZ]; push_cast; ring
      have hm_cast : ((mσ : ℝ) - (mρ : ℝ)) * (2 * Real.sqrt (n : ℝ)) = (n : ℝ) * 2 := by
        simpa using hmult
      have : (sZ : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [Real.mul_self_sqrt hn_pos.le, hsZ_cast]; linarith
      exact (mul_right_cancel₀ hsn_pos.ne' this).symm
    have hsZ_pos : 0 < sZ := by
      have : (0 : ℝ) < (sZ : ℝ) := by linarith
      exact_mod_cast this
    have hn_sq : (n : ℤ) = sZ ^ 2 := by
      have : (sZ : ℝ) ^ 2 = (n : ℝ) := by rw [← hsn_eq, Real.sq_sqrt hn_pos.le]
      exact_mod_cast this.symm
    have hsZ_even : ∃ k : ℤ, sZ = 2 * k := by
      have hn_even : (n : ℤ) % 2 = 0 := by omega
      have hsq_even : (sZ ^ 2) % 2 = 0 := by rw [← hn_sq]; exact hn_even
      have hrem : sZ % 2 = 0 ∨ sZ % 2 = 1 := Int.emod_two_eq_zero_or_one sZ
      rcases hrem with h0 | h1
      · exact ⟨sZ / 2, by omega⟩
      · have : (sZ ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, h1]; norm_num
        omega
    obtain ⟨k, hk⟩ := hsZ_even
    have h8_iff : 8 ∣ n ↔ 2 ∣ k := by
      constructor
      · rintro ⟨q, hq⟩
        have h1 : 4 * k ^ 2 = 8 * (q : ℤ) := by
          have : (n : ℤ) = 8 * (q : ℤ) := by exact_mod_cast hq
          rw [hn_sq, hk] at this; linarith
        have hk2 : (k ^ 2) % 2 = 0 := by omega
        have hrem : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
        rcases hrem with h0 | h1'
        · exact ⟨k / 2, by omega⟩
        · have : (k ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, h1']; norm_num
          omega
      · rintro ⟨q, hq⟩
        have hn_eq : (n : ℤ) = 8 * (2 * q ^ 2) := by rw [hn_sq, hk, hq]; ring
        have hqnn : 0 ≤ 2 * q ^ 2 := by positivity
        refine ⟨(2 * q ^ 2).toNat, ?_⟩
        zify [hqnn] at hn_eq ⊢
        omega
    have hpi2_of_dvd : 8 ∣ n → HasPSTAt X (Real.pi / 2) := by
      intro h8
      obtain ⟨q, hq⟩ := h8_iff.mp h8
      rw [hpst_iff (Real.pi / 2)]
      refine ⟨-Complex.I, ?_, ?_, ?_, ?_⟩
      · -- λ_0 = 16 q^2 - 1
        have hnR : (n : ℝ) = 16 * (q : ℝ) ^ 2 := by
          have : (n : ℤ) = 16 * q ^ 2 := by rw [hn_sq, hk, hq]; ring
          exact_mod_cast this
        have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((n : ℝ) - 1 : ℂ) =
            ((4 * q ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (-(Real.pi / 2) * Complex.I) := by
          rw [hnR]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨4 * q ^ 2, rfl⟩, one_mul,
            show -(Real.pi / 2 : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      · -- λ_2 = -1
        rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      · -- ρ = 4q + 1
        rw [hsΔ_eq, hδR, hsn_eq]
        have hsR : (sZ : ℝ) = 4 * (q : ℝ) := by
          have : sZ = 4 * q := by rw [hk, hq]; ring
          exact_mod_cast this
        have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((2 + 2 * (sZ : ℝ)) / 2 : ℝ) : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi / 2) * Complex.I := by
          rw [hsR]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨q, rfl⟩, one_mul,
            Complex.exp_pi_div_two_mul_I, neg_neg]
      · -- σ = -4q + 1
        rw [hsΔ_eq, hδR, hsn_eq]
        have hsR : (sZ : ℝ) = 4 * (q : ℝ) := by
          have : sZ = 4 * q := by rw [hk, hq]; ring
          exact_mod_cast this
        have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((2 - 2 * (sZ : ℝ)) / 2 : ℝ) : ℂ) =
            ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi / 2) * Complex.I := by
          rw [hsR]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨-q, rfl⟩, one_mul,
            Complex.exp_pi_div_two_mul_I, neg_neg]
    refine ⟨⟨?_, fun h8 => ⟨Real.pi / 2, hpi2_of_dvd h8⟩⟩, hpi2_of_dvd⟩
    rintro ⟨τ, hpst⟩
    rw [h8_iff]
    obtain ⟨γ, h0, h2, hr, hs⟩ := (hpst_iff τ).mp hpst
    rw [hsΔ_eq, hδR, hsn_eq] at hr hs
    have heq1 : Complex.exp (Complex.I * ((τ * ((sZ : ℝ) + 2) : ℝ) : ℂ)) = -1 := by
      have harg : Complex.I * ((τ * ((sZ : ℝ) + 2) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (((2 + 2 * (sZ : ℝ)) / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ) * (-1 : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, hr, h2, neg_div, div_self (h2 ▸ Complex.exp_ne_zero _)]
    have heq2 : Complex.exp (Complex.I * ((τ * (2 - (sZ : ℝ)) : ℝ) : ℂ)) = -1 := by
      have harg : Complex.I * ((τ * (2 - (sZ : ℝ)) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (((2 - 2 * (sZ : ℝ)) / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ) * (-1 : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, hs, h2, neg_div, div_self (h2 ▸ Complex.exp_ne_zero _)]
    obtain ⟨b, hb⟩ := (exp_I_mul_eq_neg_one_iff _).mp heq1
    obtain ⟨d, hd⟩ := (exp_I_mul_eq_neg_one_iff _).mp heq2
    let M : ℤ := b + d + 1
    have hτ_eq : 2 * τ = (M : ℝ) * Real.pi := by
      have : 4 * τ = 2 * (M : ℝ) * Real.pi := by push_cast [M]; linarith
      linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpar : M * (k + 1) = 2 * b + 1 := by
      have hsR : (sZ : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
      have hreal : ((M * (k + 1) : ℤ) : ℝ) * Real.pi = ((2 * b + 1 : ℤ) : ℝ) * Real.pi := by
        rw [hsR] at hb; push_cast; nlinarith
      exact Int.cast_injective (mul_right_cancel₀ hpi hreal)
    have hrem : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
    rcases hrem with h0' | h1'
    · exact ⟨k / 2, by omega⟩
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, k + 1 = 2 * q := ⟨(k + 1) / 2, by omega⟩
      have : (M * (k + 1)) % 2 = 0 := by rw [hq, show M * (2 * q) = 2 * (M * q) by ring]; omega
      omega

-- ========================
-- Proof of claim_8 (Theorem 5.7)
-- ========================

theorem prove_claim_8 : claim_8 := by
  intro m n c X hcov1 hcov2 δ hδ0 hδm2 hδp2
  have ⟨hc_pos, hcn, _, hsΔ_pos, ⟨mρ, mσ, hmult⟩, hpst1_iff⟩ := dr_cover2_spectral hcov1
  have ⟨_, _, _, _, _, hpst2_iff⟩ := dr_cover2_spectral hcov2
  have hδR : (n : ℝ) - 2 * (c : ℝ) - 2 = (δ : ℝ) := by dsimp [δ]; push_cast; ring
  have hc2_cast : ((n - 2 - c : ℕ) : ℝ) = (n : ℝ) - 2 - (c : ℝ) := by
    have h1 : ((n - 2 - c : ℕ) : ℤ) = (n : ℤ) - 2 - (c : ℤ) := by omega
    exact_mod_cast h1
  have hδ2R : (n : ℝ) - 2 * ((n - 2 - c : ℕ) : ℝ) - 2 = -(δ : ℝ) := by
    rw [hc2_cast]; dsimp [δ]; push_cast; ring
  -- Δ = δ^2 + 4(n-1) is a perfect square u^2 with u = 2t + δ, t ≥ 1
  set ΔZ : ℤ := δ ^ 2 + 4 * ((n : ℤ) - 1)
  have hΔR : ((n : ℝ) - 2 * (c : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) = (ΔZ : ℝ) := by
    rw [hδR]; dsimp [ΔZ]; push_cast; ring
  have hΔ2R : ((n : ℝ) - 2 * ((n - 2 - c : ℕ) : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1) = (ΔZ : ℝ) := by
    rw [hδ2R]; dsimp [ΔZ]; push_cast; ring
  set dZ : ℤ := (mσ : ℤ) - (mρ : ℤ)
  have hmult' : (dZ : ℝ) * Real.sqrt (ΔZ : ℝ) = (n : ℝ) * (δ : ℝ) := by
    have hd : (dZ : ℝ) = (mσ : ℝ) - (mρ : ℝ) := by dsimp [dZ]; push_cast; ring
    rw [hΔR, hδR] at hmult
    have hm : ((mσ : ℝ) - (mρ : ℝ)) * Real.sqrt (ΔZ : ℝ) = (n : ℝ) * (δ : ℝ) := by
      simpa using hmult
    rw [hd]; exact hm
  have hdiff_ne : dZ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul] at hmult'
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hδ_ne : (δ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hδ0
    exact mul_ne_zero hn_ne hδ_ne hmult'.symm
  let rΔ : ℚ := ((n : ℤ) * δ : ℚ) / (dZ : ℚ)
  have hsΔ_rat : Real.sqrt (ΔZ : ℝ) = (rΔ : ℝ) := by
    have hne : (dZ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdiff_ne
    dsimp [rΔ]; push_cast; field_simp [hne]; linarith
  have hΔZ_pos : 0 < ΔZ := by
    have : (0 : ℝ) < (ΔZ : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      dsimp [ΔZ]; push_cast; nlinarith [sq_nonneg (δ : ℝ)]
    exact_mod_cast this
  have hrat_sq : rΔ ^ 2 = (ΔZ : ℚ) := by
    have h1 : (rΔ : ℝ) ^ 2 = (ΔZ : ℝ) := by
      rw [← hsΔ_rat, Real.sq_sqrt (by exact_mod_cast hΔZ_pos.le)]
    exact_mod_cast h1
  have his_int : IsIntegral ℤ rΔ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ΔZ, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    simp only [eq_intCast, sub_eq_zero]
    exact hrat_sq
  obtain ⟨uZ, huZ⟩ := IsIntegrallyClosed.isIntegral_iff.mp his_int
  have huZ_eq : (uZ : ℚ) = rΔ := huZ
  have huZ_pos : 0 < uZ := by
    have h1 : (uZ : ℝ) = Real.sqrt (ΔZ : ℝ) := by rw [hsΔ_rat]; exact_mod_cast huZ_eq
    have h2 : (0 : ℝ) < (uZ : ℝ) := by rw [h1]; exact Real.sqrt_pos.mpr (by exact_mod_cast hΔZ_pos)
    exact_mod_cast h2
  have huZ_sq : uZ ^ 2 = ΔZ := by
    have : (uZ : ℚ) ^ 2 = (ΔZ : ℚ) := by rw [huZ_eq]; exact hrat_sq
    exact_mod_cast this
  have hsΔ_eq_u : Real.sqrt (ΔZ : ℝ) = (uZ : ℝ) := by
    rw [← huZ_sq]; push_cast; exact Real.sqrt_sq (by exact_mod_cast huZ_pos.le)
  have hu_parity : (uZ - δ) % 2 = 0 := by
    have hmod : (uZ ^ 2 - δ ^ 2) % 2 = 0 := by
      rw [huZ_sq]; dsimp [ΔZ]; omega
    have h1 : uZ % 2 = 0 ∨ uZ % 2 = 1 := Int.emod_two_eq_zero_or_one uZ
    have h2 : δ % 2 = 0 ∨ δ % 2 = 1 := Int.emod_two_eq_zero_or_one δ
    rcases h1 with hu0 | hu1 <;> rcases h2 with hd0 | hd1
    · omega
    · have : (uZ ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, hu0]; norm_num
      have : (δ ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hd1]; norm_num
      omega
    · have : (uZ ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hu1]; norm_num
      have : (δ ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, hd0]; norm_num
      omega
    · omega
  let t : ℤ := (uZ - δ) / 2
  have hu_eq : uZ = 2 * t + δ := by omega
  have hn_param : (n : ℤ) = 1 + t ^ 2 + t * δ := by
    have h1 : (2 * t + δ) ^ 2 = δ ^ 2 + 4 * ((n : ℤ) - 1) := by rw [← hu_eq, huZ_sq]
    linarith
  -- Eigenvalues of X and X_2 in terms of t and δ
  have hρ1 : ((n : ℝ) - 2 * (c : ℝ) - 2 + Real.sqrt (((n : ℝ) - 2 * (c : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1))) / 2 =
      ((t + δ : ℤ) : ℝ) := by
    rw [hΔR, hδR, hsΔ_eq_u, hu_eq]; push_cast; ring
  have hσ1 : ((n : ℝ) - 2 * (c : ℝ) - 2 - Real.sqrt (((n : ℝ) - 2 * (c : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1))) / 2 =
      ((-t : ℤ) : ℝ) := by
    rw [hΔR, hδR, hsΔ_eq_u, hu_eq]; push_cast; ring
  have hρ2 : ((n : ℝ) - 2 * ((n - 2 - c : ℕ) : ℝ) - 2 +
      Real.sqrt (((n : ℝ) - 2 * ((n - 2 - c : ℕ) : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1))) / 2 = (t : ℝ) := by
    rw [hΔ2R, hδ2R, hsΔ_eq_u, hu_eq]; push_cast; ring
  have hσ2 : ((n : ℝ) - 2 * ((n - 2 - c : ℕ) : ℝ) - 2 -
      Real.sqrt (((n : ℝ) - 2 * ((n - 2 - c : ℕ) : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) - 1))) / 2 =
      ((-(t + δ) : ℤ) : ℝ) := by
    rw [hΔ2R, hδ2R, hsΔ_eq_u, hu_eq]; push_cast; ring
  -- Helper: PST at time π/2 when n ≡ 0 (mod 4) and both ρ', σ' ≡ 1 (mod 4)
  have hpst_pi2 : ∀ {Y : SimpleGraph (Fin m)} {ρZ σZ : ℤ},
      (HasPSTAt Y (Real.pi / 2) ↔
        ∃ γ : ℂ,
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((n : ℝ) - 1 : ℂ)) = γ ∧
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ)) = γ ∧
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ρZ : ℂ)) = -γ ∧
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (σZ : ℂ)) = -γ) →
      (n : ℤ) % 4 = 0 → ρZ % 4 = 1 → σZ % 4 = 1 → HasPSTAt Y (Real.pi / 2) := by
    intro Y ρZ σZ hiff hn4 hρ4 hσ4
    rw [hiff]
    refine ⟨-Complex.I, ?_, ?_, ?_, ?_⟩
    · have hq : (n : ℤ) = 4 * ((n : ℤ) / 4) := by omega
      have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((n : ℝ) - 1 : ℂ) =
          (((n : ℤ) / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (-(Real.pi / 2) * Complex.I) := by
        have hnR : (n : ℝ) = 4 * (((n : ℤ) / 4 : ℤ) : ℝ) := by exact_mod_cast hq
        rw [hnR]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨(n : ℤ) / 4, rfl⟩, one_mul,
          show -(Real.pi / 2 : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · have hq : ρZ = 4 * (ρZ / 4) + 1 := by omega
      have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (ρZ : ℂ) =
          ((ρZ / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi / 2) * Complex.I := by
        have : (ρZ : ℂ) = 4 * ((ρZ / 4 : ℤ) : ℂ) + 1 := by exact_mod_cast hq
        rw [this]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨ρZ / 4, rfl⟩, one_mul,
          Complex.exp_pi_div_two_mul_I, neg_neg]
    · have hq : σZ = 4 * (σZ / 4) + 1 := by omega
      have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (σZ : ℂ) =
          ((σZ / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi / 2) * Complex.I := by
        have : (σZ : ℂ) = 4 * ((σZ / 4 : ℤ) : ℂ) + 1 := by exact_mod_cast hq
        rw [this]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨σZ / 4, rfl⟩, one_mul,
          Complex.exp_pi_div_two_mul_I, neg_neg]
  -- Helper: no PST when either n is odd, or n ≡ 2 (mod 4) and some odd-parity eigenvalue is odd
  have hno_pst : ∀ {Y : SimpleGraph (Fin m)} {ρZ σZ : ℤ} {τ : ℝ},
      (HasPSTAt Y τ ↔
        ∃ γ : ℂ,
          Complex.exp (Complex.I * (τ : ℂ) * ((n : ℝ) - 1 : ℂ)) = γ ∧
          Complex.exp (Complex.I * (τ : ℂ) * (-1 : ℂ)) = γ ∧
          Complex.exp (Complex.I * (τ : ℂ) * (ρZ : ℂ)) = -γ ∧
          Complex.exp (Complex.I * (τ : ℂ) * (σZ : ℂ)) = -γ) →
      ((n : ℤ) % 2 = 1 ∨ ((n : ℤ) % 4 = 2 ∧ (ρZ % 2 = 1 ∨ σZ % 2 = 1))) →
      ¬ HasPSTAt Y τ := by
    intro Y ρZ σZ τ hiff hcond hpst
    obtain ⟨γ, h0, h2, hr, hs⟩ := hiff.mp hpst
    have h1n : Complex.exp (Complex.I * ((τ * (n : ℝ) : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * ((τ * (n : ℝ) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * ((n : ℝ) - 1 : ℂ) - Complex.I * (τ : ℂ) * (-1 : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_sub, h0, h2, div_self (h2 ▸ Complex.exp_ne_zero _)]
    have h1r : Complex.exp (Complex.I * ((τ * ((ρZ + 1 : ℤ) : ℝ) : ℝ) : ℂ)) = -1 := by
      have harg : Complex.I * ((τ * ((ρZ + 1 : ℤ) : ℝ) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (ρZ : ℂ) - Complex.I * (τ : ℂ) * (-1 : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_sub, hr, h2, neg_div, div_self (h2 ▸ Complex.exp_ne_zero _)]
    have h1s : Complex.exp (Complex.I * ((τ * ((σZ + 1 : ℤ) : ℝ) : ℝ) : ℂ)) = -1 := by
      have harg : Complex.I * ((τ * ((σZ + 1 : ℤ) : ℝ) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (σZ : ℂ) - Complex.I * (τ : ℂ) * (-1 : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_sub, hs, h2, neg_div, div_self (h2 ▸ Complex.exp_ne_zero _)]
    obtain ⟨kn, hkn⟩ := (exp_I_mul_eq_one_iff _).mp h1n
    obtain ⟨kr, hkr⟩ := (exp_I_mul_eq_neg_one_iff _).mp h1r
    obtain ⟨ks, hks⟩ := (exp_I_mul_eq_neg_one_iff _).mp h1s
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcross_r : 2 * kn * (ρZ + 1) = (2 * kr + 1) * (n : ℤ) := by
      have hr1 : ((2 * kn * (ρZ + 1) : ℤ) : ℝ) * Real.pi = (((2 * kr + 1) * (n : ℤ) : ℤ) : ℝ) * Real.pi := by
        have h1 : τ * (n : ℝ) * ((ρZ + 1 : ℤ) : ℝ) = τ * ((ρZ + 1 : ℤ) : ℝ) * (n : ℝ) := by ring
        rw [hkn, hkr] at h1; push_cast at h1 ⊢; linear_combination h1
      exact Int.cast_injective (mul_right_cancel₀ hpi hr1)
    have hcross_s : 2 * kn * (σZ + 1) = (2 * ks + 1) * (n : ℤ) := by
      have hr1 : ((2 * kn * (σZ + 1) : ℤ) : ℝ) * Real.pi = (((2 * ks + 1) * (n : ℤ) : ℤ) : ℝ) * Real.pi := by
        have h1 : τ * (n : ℝ) * ((σZ + 1 : ℤ) : ℝ) = τ * ((σZ + 1 : ℤ) : ℝ) * (n : ℝ) := by ring
        rw [hkn, hks] at h1; push_cast at h1 ⊢; linear_combination h1
      exact Int.cast_injective (mul_right_cancel₀ hpi hr1)
    rcases hcond with hn_odd | ⟨hn4, hr_odd | hs_odd⟩
    · have hev : (2 * kn * (ρZ + 1)) % 2 = 0 := by
        rw [show 2 * kn * (ρZ + 1) = 2 * (kn * (ρZ + 1)) by ring]; omega
      have hodd : ((2 * kr + 1) * (n : ℤ)) % 2 = 1 := by
        rw [Int.mul_emod, hn_odd]; omega
      omega
    · have h1 : (2 * kn * (ρZ + 1)) % 4 = 0 := by
        obtain ⟨q, hq⟩ : ∃ q : ℤ, ρZ + 1 = 2 * q := ⟨(ρZ + 1) / 2, by omega⟩
        rw [hq, show 2 * kn * (2 * q) = 4 * (kn * q) by ring]; omega
      have h2' : ((2 * kr + 1) * (n : ℤ)) % 4 = 2 := by
        rw [Int.mul_emod, hn4]
        have : (2 * kr + 1) % 4 = 1 ∨ (2 * kr + 1) % 4 = 3 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num
      omega
    · have h1 : (2 * kn * (σZ + 1)) % 4 = 0 := by
        obtain ⟨q, hq⟩ : ∃ q : ℤ, σZ + 1 = 2 * q := ⟨(σZ + 1) / 2, by omega⟩
        rw [hq, show 2 * kn * (2 * q) = 4 * (kn * q) by ring]; omega
      have h2' : ((2 * ks + 1) * (n : ℤ)) % 4 = 2 := by
        rw [Int.mul_emod, hn4]
        have : (2 * ks + 1) % 4 = 1 ∨ (2 * ks + 1) % 4 = 3 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num
      omega
  have hiff1 : ∀ τ : ℝ, HasPSTAt X τ ↔
      ∃ γ : ℂ,
        Complex.exp (Complex.I * (τ : ℂ) * ((n : ℝ) - 1 : ℂ)) = γ ∧
        Complex.exp (Complex.I * (τ : ℂ) * (-1 : ℂ)) = γ ∧
        Complex.exp (Complex.I * (τ : ℂ) * ((t + δ : ℤ) : ℂ)) = -γ ∧
        Complex.exp (Complex.I * (τ : ℂ) * ((-t : ℤ) : ℂ)) = -γ := by
    intro τ
    have h := hpst1_iff τ
    rw [hρ1, hσ1] at h
    exact h
  have hiff2 : ∀ τ : ℝ, HasPSTAt (distTwoGraph X) τ ↔
      ∃ γ : ℂ,
        Complex.exp (Complex.I * (τ : ℂ) * ((n : ℝ) - 1 : ℂ)) = γ ∧
        Complex.exp (Complex.I * (τ : ℂ) * (-1 : ℂ)) = γ ∧
        Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) = -γ ∧
        Complex.exp (Complex.I * (τ : ℂ) * ((-(t + δ) : ℤ) : ℂ)) = -γ := by
    intro τ
    have h := hpst2_iff τ
    rw [hρ2, hσ2] at h
    exact h
  constructor
  · -- Case 1: δ ≡ 2 [ZMOD 4]
    intro hmod
    have hδ4 : δ % 4 = 2 := by
      have := hmod.eq; simpa using this
    have hn_even : (n : ℤ) % 2 = 0 := by dsimp [δ] at hδ4; omega
    have ht_odd : t % 2 = 1 := by
      have hrem : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
      rcases hrem with h0 | h1
      · have ht2 : (t ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
        have htd : (t * δ) % 2 = 0 := by rw [Int.mul_emod, h0]; norm_num
        omega
      · exact h1
    refine ⟨1, odd_one, ?_⟩
    have hpi_eq : Real.pi / (2 * ((1 : ℤ) : ℝ)) = Real.pi / 2 := by norm_num
    rw [hpi_eq]
    have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases ht4 with ht1 | ht3
    · right
      have hn4 : (n : ℤ) % 4 = 0 := by
        obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 4 * q + 1 := ⟨t / 4, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r : ℤ, δ = 4 * r + 2 := ⟨δ / 4, by omega⟩
        rw [hn_param, hq, hr,
            show 1 + (4 * q + 1) ^ 2 + (4 * q + 1) * (4 * r + 2) =
              4 * (4 * q ^ 2 + 4 * q + 4 * q * r + r + 1) by ring]
        omega
      exact hpst_pi2 (hiff2 (Real.pi / 2)) hn4 ht1 (by omega)
    · left
      have hn4 : (n : ℤ) % 4 = 0 := by
        obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 4 * q + 3 := ⟨t / 4, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r : ℤ, δ = 4 * r + 2 := ⟨δ / 4, by omega⟩
        rw [hn_param, hq, hr,
            show 1 + (4 * q + 3) ^ 2 + (4 * q + 3) * (4 * r + 2) =
              4 * (4 * q ^ 2 + 8 * q + 4 * q * r + 3 * r + 4) by ring]
        omega
      exact hpst_pi2 (hiff1 (Real.pi / 2)) hn4 (by omega) (by omega)
  · -- Case 2: Odd δ ∨ 4 ∣ δ
    intro hcond
    rcases hcond with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hn_odd : (n : ℤ) % 2 = 1 := by dsimp [δ] at hk; omega
      exact ⟨fun τ => hno_pst (hiff1 τ) (Or.inl hn_odd),
             fun τ => hno_pst (hiff2 τ) (Or.inl hn_odd)⟩
    · have ht_cases : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
      rcases ht_cases with ht0 | ht1
      · have hn_odd : (n : ℤ) % 2 = 1 := by
          obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q := ⟨t / 2, by omega⟩
          rw [hn_param, hq, hk,
              show 1 + (2 * q) ^ 2 + 2 * q * (4 * k) = 2 * (2 * q ^ 2 + 4 * q * k) + 1 by ring]
          omega
        exact ⟨fun τ => hno_pst (hiff1 τ) (Or.inl hn_odd),
               fun τ => hno_pst (hiff2 τ) (Or.inl hn_odd)⟩
      · have hn4 : (n : ℤ) % 4 = 2 := by
          obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q + 1 := ⟨t / 2, by omega⟩
          rw [hn_param, hq, hk,
              show 1 + (2 * q + 1) ^ 2 + (2 * q + 1) * (4 * k) =
                4 * (q ^ 2 + q + 2 * q * k + k) + 2 by ring]
          omega
        exact ⟨fun τ => hno_pst (hiff1 τ) (Or.inr ⟨hn4, Or.inr (by omega)⟩),
               fun τ => hno_pst (hiff2 τ) (Or.inr ⟨hn4, Or.inl ht1⟩)⟩


-- ========================
-- Additional definitions and statements: Corollary 4.5, Corollary 5.1, Theorem 6.1
-- ========================

noncomputable def ord2 (x : ℤ) : WithTop ℕ :=
  if x = 0 then ⊤ else (x.natAbs.factorization 2 : WithTop ℕ)

def IsAntipodalSizeTwo {n : ℕ} (X : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ u : Fin n, ∃! v : Fin n, v ≠ u ∧ X.dist u v = d

def disjointUnionK2 (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩

def bipartiteDouble {V : Type*} (X : SimpleGraph V) : SimpleGraph (V × Fin 2) where
  Adj p q := X.Adj p.1 q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩

noncomputable def transitionMatrixOn {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • X.adjMatrix ℂ)

def HasPSTBetweenAt {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) (u v : V) (τ : ℝ) : Prop :=
  u ≠ v ∧ ∃ lam : ℂ,
    (transitionMatrixOn X τ).mulVec (Pi.single u 1) = lam • Pi.single v 1

def claim_9 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ)
    (lam : Fin (d + 1) → ℝ) (t : ℝ),
    IsDistanceRegular X d b c →
    StrictAnti lam →
    (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) μ ↔
      ∃ k : Fin (d + 1), μ = (lam k : ℂ)) →
    (HasPSTAt X t ↔
      IsAntipodalSizeTwo X d ∧
      ∃ lamZ : Fin (d + 1) → ℤ,
        (∀ k : Fin (d + 1), (lamZ k : ℝ) = lam k) ∧
        let α : ℕ := Finset.univ.gcd (fun k : Fin (d + 1) => (lamZ 0 - lamZ k).natAbs)
        (∀ j : Fin (d + 1), Even j.val → ord2 (α : ℤ) < ord2 (lamZ 0 - lamZ j)) ∧
        (∀ l : Fin (d + 1), Odd l.val → ord2 (lamZ 0 - lamZ l) = ord2 (α : ℤ)) ∧
        (∃ m : ℤ, Odd m ∧ t = (m : ℝ) * (Real.pi / (α : ℝ))))

def claim_10 : Prop :=
  ∀ (n : ℕ) (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ),
    IsDistanceRegular X 2 b c →
    ((∃ τ : ℝ, HasPSTAt X τ) ↔
      ∃ m : ℕ, Even m ∧ Nonempty (SimpleGraph.Iso X (disjointUnionK2 m)ᶜ)) ∧
    ((∃ m : ℕ, Even m ∧ Nonempty (SimpleGraph.Iso X (disjointUnionK2 m)ᶜ)) →
      HasPSTAt X (Real.pi / 2))

def claim_11 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ)
    (θ : Fin (d + 1) → ℝ) (f : Fin (d + 1) → ℕ) (m : Fin (d + 1) → ℤ),
    IsDistanceRegular X d b c →
    StrictAnti θ →
    (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) μ ↔
      ∃ i : Fin (d + 1), μ = (θ i : ℂ)) →
    (∀ i : Fin (d + 1), Odd (m i)) →
    (∀ i : Fin (d + 1), θ i = (((2 : ℤ) ^ f i * m i : ℤ) : ℝ)) →
    ∀ u : Fin n,
      ((∃ τ : ℝ, HasPSTBetweenAt (bipartiteDouble X) (u, 0) (u, 1) τ) ↔
        ((∃ a : ℕ, ∀ i : Fin (d + 1), f i = a) ∧
         (∀ i j : Fin (d + 1), m i ≡ m j [ZMOD 4]))) ∧
      (((∃ a : ℕ, ∀ i : Fin (d + 1), f i = a) ∧
        (∀ i j : Fin (d + 1), m i ≡ m j [ZMOD 4])) →
        let g : ℕ := Finset.univ.gcd (fun i : Fin (d + 1) => ((2 : ℤ) ^ f i * m i).natAbs)
        HasPSTBetweenAt (bipartiteDouble X) (u, 0) (u, 1) (Real.pi / (2 * (g : ℝ))))

-- ========================
-- Proof of claim_10 (Corollary 5.1)
-- ========================

theorem cocktail_transition_formula {n : ℕ} (X : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (hn : 4 ≤ n)
    (hfp : ∀ u, σ u ≠ u) (hinv : ∀ u, σ (σ u) = u)
    (hadj : ∀ u v, X.Adj u v ↔ u ≠ v ∧ v ≠ σ u) (τ : ℝ) :
    let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun _ _ => (1 : ℂ))
    let T : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun u v => if σ u = v then (1 : ℂ) else 0)
    let E0 : Matrix (Fin n) (Fin n) ℂ := ((n : ℂ)⁻¹) • J
    let E1 : Matrix (Fin n) (Fin n) ℂ := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin n) (Fin n) ℂ) - T)
    let E2 : Matrix (Fin n) (Fin n) ℂ :=
      ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin n) (Fin n) ℂ) + T) - ((n : ℂ)⁻¹) • J
    transitionMatrix X τ =
      Complex.exp (Complex.I * (τ : ℂ) * ((n : ℂ) - 2)) • E0 +
      (1 : ℂ) • E1 +
      Complex.exp (Complex.I * (τ : ℂ) * (-2 : ℂ)) • E2 := by
  intro J T E0 E1 E2
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  have hTT : T * T = 1 := by
    ext u v
    simp only [T, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ u)]
    · simp only [↓reduceIte, one_mul, hinv u]
    · intro w _ hw
      have hne : σ u ≠ w := Ne.symm hw
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJT : J * T = J := by
    ext u v
    simp only [J, T, Matrix.mul_apply, Matrix.of_apply, one_mul]
    rw [Finset.sum_eq_single (σ v)]
    · simp [hinv v]
    · intro w _ hw
      have hne : σ w ≠ v := fun h => hw (by rw [← h, hinv w])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTJ : T * J = J := by
    ext u v
    simp only [J, T, Matrix.mul_apply, Matrix.of_apply, mul_one]
    rw [Finset.sum_eq_single (σ u)]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJJ : J * J = (n : ℂ) • J := by
    ext u v
    simp [J, Matrix.mul_apply, Matrix.smul_apply]
  have hA : X.adjMatrix ℂ = J - 1 - T := by
    ext u v
    simp only [SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, J, T]
    by_cases huv : u = v
    · subst huv
      have hnot : ¬ X.Adj u u := X.loopless.irrefl u
      have hne : σ u ≠ u := hfp u
      simp [hnot, hne]
    · by_cases hv : σ u = v
      · have hnot : ¬ X.Adj u v := by
          rw [hadj]; intro h; exact h.2 hv.symm
        simp [hnot, huv, hv]
      · have hyes : X.Adj u v := (hadj u v).mpr ⟨huv, Ne.symm hv⟩
        simp [hyes, huv, hv]
  have hsum : E0 + E1 + E2 + 0 = 1 := by
    ext u v
    simp only [E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hM : (Complex.I * (τ : ℂ)) • X.adjMatrix ℂ =
      (Complex.I * (τ : ℂ) * ((n : ℂ) - 2)) • E0 +
      (0 : ℂ) • E1 +
      (Complex.I * (τ : ℂ) * (-2 : ℂ)) • E2 +
      (0 : ℂ) • (0 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hA]
    ext u v
    simp only [E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, zero_mul, add_zero]
    field_simp [hn0, h20]
    ring
  have h00 : E0 * E0 = E0 := by
    dsimp only [E0]
    rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
    congr 1; field_simp [hn0]
  have h11 : E1 * E1 = E1 := by
    dsimp only [E1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, one_mul, mul_one, hTT]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h22 : E2 * E2 = E2 := by
    dsimp only [E2]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hTT, hJT, hTJ, hJJ]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hn0, h20]; ring
  have h01 : E0 * E1 = 0 := by
    dsimp only [E0, E1]
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_sub, mul_one, hJT, sub_self, smul_zero, smul_zero]
  have h10 : E1 * E0 = 0 := by
    dsimp only [E0, E1]
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, one_mul, hTJ, sub_self, smul_zero, smul_zero]
  have h02 : E0 * E2 = 0 := by
    dsimp only [E0, E2]
    simp only [mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, hJT, hJJ]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    field_simp [hn0, h20]; ring
  have h20' : E2 * E0 = 0 := by
    dsimp only [E0, E2]
    simp only [sub_mul, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, hTJ, hJJ]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    field_simp [hn0, h20]; ring
  have h12 : E1 * E2 = 0 := by
    dsimp only [E1, E2]
    simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hTT, hTJ]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have h21 : E2 * E1 = 0 := by
    dsimp only [E1, E2]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hTT, hJT]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hexp := four_idemp_exp ((Complex.I * (τ : ℂ)) • X.adjMatrix ℂ) E0 E1 E2 0
    (Complex.I * (τ : ℂ) * ((n : ℂ) - 2)) 0 (Complex.I * (τ : ℂ) * (-2 : ℂ)) 0
    hsum hM h00 h11 h22 (mul_zero 0)
    h01 h10 h02 h20' (mul_zero _) (zero_mul _) h12 h21 (mul_zero _) (zero_mul _)
    (mul_zero _) (zero_mul _)
  unfold transitionMatrix
  simpa [Complex.exp_zero] using hexp

theorem cocktail_iso_of_involution {n : ℕ} (X : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (hfp : ∀ u, σ u ≠ u) (hinv : ∀ u, σ (σ u) = u)
    (hadj : ∀ u v, X.Adj u v ↔ u ≠ v ∧ v ≠ σ u) :
    ∃ m : ℕ, n = 2 * m ∧ Nonempty (SimpleGraph.Iso X (disjointUnionK2 m)ᶜ) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun u => u < σ u)
  let m : ℕ := S.card
  let eS : {u // u ∈ S} ≃ Fin m := S.equivFin
  have hmem_iff : ∀ u : Fin n, u ∈ S ↔ u < σ u := by
    intro u; simp [S]
  have hsigma_mem : ∀ u : Fin n, u ∉ S → σ u ∈ S := by
    intro u hu
    rw [hmem_iff] at hu ⊢
    rw [hinv u]
    have hne : σ u ≠ u := hfp u
    exact lt_of_le_of_ne (not_lt.mp hu) hne
  have hsigma_not_mem : ∀ u : Fin n, u ∈ S → σ u ∉ S := by
    intro u hu hsu
    rw [hmem_iff] at hu hsu
    rw [hinv u] at hsu
    exact lt_asymm hu hsu
  let toF : Fin n → Fin m × Fin 2 := fun u =>
    if h : u ∈ S then (eS ⟨u, h⟩, 0) else (eS ⟨σ u, hsigma_mem u h⟩, 1)
  let invF : Fin m × Fin 2 → Fin n := fun p =>
    if p.2 = 0 then (eS.symm p.1).1 else σ (eS.symm p.1).1
  have hleft : Function.LeftInverse invF toF := by
    intro u
    by_cases h : u ∈ S
    · simp [toF, invF, h]
    · simp [toF, invF, h, hinv u]
  have hright : Function.RightInverse invF toF := by
    rintro ⟨k, b⟩
    fin_cases b
    · have hmem : (eS.symm k).1 ∈ S := (eS.symm k).2
      simp [toF, invF, hmem]
    · have hmem : (eS.symm k).1 ∈ S := (eS.symm k).2
      have hnot : σ (eS.symm k).1 ∉ S := hsigma_not_mem _ hmem
      simp [toF, invF, hnot, hinv]
  let eqv : Fin n ≃ Fin m × Fin 2 := ⟨toF, invF, hleft, hright⟩
  have hcard : n = 2 * m := by
    have h1 := Fintype.card_congr eqv
    simp only [Fintype.card_fin, Fintype.card_prod] at h1
    omega
  have hfirst : ∀ u v : Fin n, (eqv u).1 = (eqv v).1 ↔ v = u ∨ v = σ u := by
    intro u v
    constructor
    · intro h
      dsimp only [eqv, Equiv.coe_fn_mk, toF] at h
      split_ifs at h with hu hv hv
      · have := eS.injective h
        exact Or.inl (congrArg Subtype.val this).symm
      · have := eS.injective h
        have h1 : u = σ v := congrArg Subtype.val this
        exact Or.inr (by rw [h1, hinv v])
      · have := eS.injective h
        exact Or.inr (congrArg Subtype.val this).symm
      · have := eS.injective h
        have h1 : σ u = σ v := congrArg Subtype.val this
        exact Or.inl (σ.injective h1).symm
    · rintro (rfl | rfl)
      · rfl
      · dsimp only [eqv, Equiv.coe_fn_mk, toF]
        by_cases hu : u ∈ S
        · have hnot : σ u ∉ S := hsigma_not_mem u hu
          simp [hu, hnot, hinv u]
        · have hmem : σ u ∈ S := hsigma_mem u hu
          simp [hu, hmem]
  refine ⟨m, hcard, ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩⟩
  intro u v
  change ((disjointUnionK2 m)ᶜ.Adj (eqv u) (eqv v)) ↔ X.Adj u v
  rw [SimpleGraph.compl_adj, hadj]
  simp only [disjointUnionK2, ne_eq]
  constructor
  · rintro ⟨hne, hnot⟩
    have h1 : (eqv u).1 ≠ (eqv v).1 := by
      intro hfst
      apply hnot
      refine ⟨hfst, ?_⟩
      intro hsnd
      apply hne
      exact Prod.ext hfst hsnd
    rw [ne_eq, hfirst] at h1
    push Not at h1
    exact ⟨Ne.symm h1.1, h1.2⟩
  · rintro ⟨huv, hvs⟩
    have h1 : (eqv u).1 ≠ (eqv v).1 := by
      intro hfst
      rcases (hfirst u v).mp hfst with rfl | rfl
      · exact huv rfl
      · exact hvs rfl
    refine ⟨fun heq => h1 (congrArg Prod.fst heq), fun ⟨hfst, _⟩ => h1 hfst⟩

theorem drg_diam2_card_ge_four {n : ℕ} {X : SimpleGraph (Fin n)} {b c : ℕ → ℕ}
    (hdrg : IsDistanceRegular X 2 b c)
    (σ : Equiv.Perm (Fin n)) (hfp : ∀ u, σ u ≠ u) (hinv : ∀ u, σ (σ u) = u)
    (hdist2 : ∀ u v, X.dist u v = 2 ↔ σ u = v) :
    4 ≤ n := by
  rcases hdrg with ⟨hconn, hdiam, _, _⟩
  obtain ⟨u, v, huv⟩ := hdiam.2
  have hv_eq : σ u = v := (hdist2 u v).mp huv
  obtain ⟨w, huw, hwv⟩ := exists_step_closer hconn (by omega) huv
  have hwu_ne : w ≠ u := huw.ne.symm
  have hwv_ne : w ≠ v := by
    intro h; subst h; rw [SimpleGraph.dist_self] at hwv; norm_num at hwv
  have huv_ne : u ≠ v := by rw [← hv_eq]; exact (hfp u).symm
  have hsw_ne_w : σ w ≠ w := hfp w
  have hsw_ne_u : σ w ≠ u := by
    intro h; apply hwv_ne; rw [← hv_eq, ← h, hinv w]
  have hsw_ne_v : σ w ≠ v := by
    intro h; apply hwu_ne; rw [← hv_eq] at h; exact σ.injective h
  have hcard : ({u, v, w, σ w} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hsw_ne_w.symm]
    · simp [hwv_ne.symm, hsw_ne_v.symm]
    · simp [huv_ne, hwu_ne.symm, hsw_ne_u.symm]
  calc 4 = ({u, v, w, σ w} : Finset (Fin n)).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem prove_claim_10 : claim_10 := by
  intro n X b c hdrg
  have hrev : (∃ m : ℕ, Even m ∧ Nonempty (SimpleGraph.Iso X (disjointUnionK2 m)ᶜ)) →
      HasPSTAt X (Real.pi / 2) := by
    rintro ⟨m, ⟨k, hm⟩, ⟨e⟩⟩
    have hn_eq : n = 2 * m := by
      have h := Fintype.card_congr e.toEquiv
      simp only [Fintype.card_fin, Fintype.card_prod] at h
      omega
    let flip : Fin 2 → Fin 2 := fun a => if a = 0 then 1 else 0
    have hflip_ne : ∀ a : Fin 2, flip a ≠ a := by intro a; fin_cases a <;> decide
    have hflip_inv : ∀ a : Fin 2, flip (flip a) = a := by intro a; fin_cases a <;> decide
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun u => e.symm ((e u).1, flip (e u).2)
        invFun := fun u => e.symm ((e u).1, flip (e u).2)
        left_inv := fun u => by simp [hflip_inv]
        right_inv := fun u => by simp [hflip_inv] }
    have hfp : ∀ u, σ u ≠ u := by
      intro u h
      have h1 : (e (σ u)).2 = (e u).2 := congrArg (fun x => (e x).2) h
      have h2 : e (σ u) = ((e u).1, flip (e u).2) := by
        dsimp only [σ, Equiv.coe_fn_mk]
        exact e.toEquiv.apply_symm_apply _
      rw [h2] at h1
      exact hflip_ne (e u).2 h1
    have hinv : ∀ u, σ (σ u) = u := fun u => by
      dsimp only [σ, Equiv.coe_fn_mk]
      have h2 : e (e.symm ((e u).1, flip (e u).2)) = ((e u).1, flip (e u).2) :=
        e.toEquiv.apply_symm_apply _
      rw [h2, hflip_inv]
      exact e.toEquiv.symm_apply_apply u
    have hadj : ∀ u v, X.Adj u v ↔ u ≠ v ∧ v ≠ σ u := by
      intro u v
      rw [← e.map_rel_iff, SimpleGraph.compl_adj]
      simp only [disjointUnionK2, ne_eq]
      constructor
      · rintro ⟨hne, hnot⟩
        have h1 : (e u).1 ≠ (e v).1 := by
          intro hfst
          apply hnot; refine ⟨hfst, fun hsnd => hne (Prod.ext hfst hsnd)⟩
        refine ⟨fun huv => h1 (by rw [huv]), fun hvs => h1 ?_⟩
        rw [hvs]
        have h2 : e (σ u) = ((e u).1, flip (e u).2) := e.toEquiv.apply_symm_apply _
        rw [h2]
      · rintro ⟨huv, hvs⟩
        have h1 : (e u).1 ≠ (e v).1 := by
          intro hfst
          have h2 : (e v).2 = (e u).2 ∨ (e v).2 = flip (e u).2 := by
            have hall : ∀ a b : Fin 2, b = a ∨ b = flip a := by
              rintro ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · omega
              · exact Or.inr rfl
              · exact Or.inl rfl
              · omega
              · omega
              · omega
              · omega
            exact hall (e u).2 (e v).2
          rcases h2 with hsame | hdiff
          · apply huv; exact e.injective (Prod.ext hfst hsame.symm)
          · apply hvs; apply e.injective
            have h3 : e (σ u) = ((e u).1, flip (e u).2) := e.toEquiv.apply_symm_apply _
            rw [h3]
            exact Prod.ext hfst.symm hdiff
        exact ⟨fun heq => h1 (congrArg Prod.fst heq), fun ⟨hfst, _⟩ => h1 hfst⟩
    have hdist2 : ∀ u v, X.dist u v = 2 ↔ σ u = v := by
      intro u v
      rcases hdrg with ⟨hconn, hdiam, _, _⟩
      constructor
      · intro h2
        have huv : u ≠ v := by intro h; subst h; simp at h2
        have hna : ¬ X.Adj u v := by
          intro ha; have := SimpleGraph.dist_eq_one_iff_adj.mpr ha; omega
        by_contra hne
        exact hna ((hadj u v).mpr ⟨huv, Ne.symm hne⟩)
      · rintro rfl
        have hle : X.dist u (σ u) ≤ 2 := hdiam.1 u (σ u)
        have hne0 : X.dist u (σ u) ≠ 0 := by
          intro h0; exact (hfp u).symm ((dist_eq_zero_iff_of_connected hconn).mp h0)
        have hne1 : X.dist u (σ u) ≠ 1 := by
          intro h1
          have ha : X.Adj u (σ u) := SimpleGraph.dist_eq_one_iff_adj.mp h1
          exact ((hadj u (σ u)).mp ha).2 rfl
        omega
    have hn4 : 4 ≤ n := drg_diam2_card_ge_four hdrg σ hfp hinv hdist2
    have htrans := cocktail_transition_formula X σ hn4 hfp hinv hadj (Real.pi / 2)
    dsimp only at htrans
    have hc2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-2 : ℂ)) = -1 := by
      have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-2 : ℂ) = -(Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hc0 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((n : ℂ) - 2)) = -1 := by
      have hk1 : 1 ≤ k := by omega
      have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((n : ℂ) - 2) =
          (((k - 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) + Real.pi * Complex.I := by
        have hnC : (n : ℂ) = 4 * (k : ℂ) := by
          have : n = 4 * k := by omega
          exact_mod_cast this
        have hkC : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
          rw [Nat.cast_sub hk1]; simp
        rw [hnC, hkC]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        Complex.exp_pi_mul_I]
    rw [hc0, hc2] at htrans
    have hnegT : transitionMatrix X (Real.pi / 2) =
        -(Matrix.of (fun u v => if σ u = v then (1 : ℂ) else 0)) := by
      rw [htrans]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
      ring
    let u0 : Fin n := ⟨0, by omega⟩
    refine ⟨u0, σ u0, (hfp u0).symm, -1, ?_⟩
    rw [hnegT]
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.neg_apply, Matrix.of_apply]
    have hsym : (σ x = u0) ↔ (x = σ u0) := by
      constructor
      · intro h; rw [← h, hinv x]
      · rintro rfl; exact hinv u0
    by_cases hx : x = σ u0
    · simp [hx, hinv u0]
    · have hsx : σ x ≠ u0 := fun h => hx (hsym.mp h)
      simp [hx, hsx]
  refine ⟨⟨?_, fun h => ⟨Real.pi / 2, hrev h⟩⟩, hrev⟩
  rintro ⟨τ, hpst⟩
  have hsch := drg_dist_scheme X b c hdrg
  have hbel : BelongsToScheme X (fun k : Fin 3 => distMatrix X k.val) := by
    refine ⟨hsch, fun k => if k.val = 1 then 1 else 0, ?_⟩
    rw [Fin.sum_univ_three]
    ext u v
    simp only [SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.smul_apply, distMatrix,
      Matrix.of_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
    by_cases ha : X.Adj u v
    · simp [ha, SimpleGraph.dist_eq_one_iff_adj.mpr ha]
    · have hd1 : X.dist u v ≠ 1 := fun h => ha (SimpleGraph.dist_eq_one_iff_adj.mp h)
      simp [ha, hd1]
  obtain ⟨T, lam, hTinv, hU_eq, _, hanti⟩ := prove_claim_2 n 2 X (fun k => distMatrix X k.val) τ hbel hpst
  obtain ⟨_, hT_eq⟩ := hanti b c hdrg
  obtain ⟨σ, hfp, hinv, hT_ent⟩ := hTinv
  have hdist2 : ∀ u v, X.dist u v = 2 ↔ σ u = v := by
    intro u v
    have hent := congrFun (congrFun hT_eq u) v
    rw [hT_ent u v] at hent
    simp only [distMatrix, Matrix.of_apply] at hent
    by_cases h1 : σ u = v <;> by_cases h2 : X.dist u v = 2 <;> simp_all
  have hadj : ∀ u v, X.Adj u v ↔ u ≠ v ∧ v ≠ σ u := by
    intro u v
    rcases hdrg with ⟨hconn, hdiam, _, _⟩
    constructor
    · intro ha
      have hd1 : X.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha
      refine ⟨ha.ne, ?_⟩
      intro hvs
      have hd2 : X.dist u v = 2 := (hdist2 u v).mpr hvs.symm
      omega
    · rintro ⟨huv, hvs⟩
      have hle : X.dist u v ≤ 2 := hdiam.1 u v
      have hne0 : X.dist u v ≠ 0 := fun h0 => huv ((dist_eq_zero_iff_of_connected hconn).mp h0)
      have hne2 : X.dist u v ≠ 2 := fun h2 => hvs ((hdist2 u v).mp h2).symm
      exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hn4 : 4 ≤ n := drg_diam2_card_ge_four hdrg σ hfp hinv hdist2
  obtain ⟨m, hm_card, hiso⟩ := cocktail_iso_of_involution X σ hfp hinv hadj
  refine ⟨m, ?_, hiso⟩
  have htrans := cocktail_transition_formula X σ hn4 hfp hinv hadj τ
  dsimp only at htrans
  have hT_def : T = Matrix.of (fun u v => if σ u = v then (1 : ℂ) else 0) := by
    ext u v; exact hT_ent u v
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun _ _ => (1 : ℂ))
  let E0 : Matrix (Fin n) (Fin n) ℂ := ((n : ℂ)⁻¹) • J
  let E1 : Matrix (Fin n) (Fin n) ℂ := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin n) (Fin n) ℂ) - T)
  let E2 : Matrix (Fin n) (Fin n) ℂ :=
    ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin n) (Fin n) ℂ) + T) - ((n : ℂ)⁻¹) • J
  have hcomb :
      Complex.exp (Complex.I * (τ : ℂ) * ((n : ℂ) - 2)) • E0 +
      (1 : ℂ) • E1 +
      Complex.exp (Complex.I * (τ : ℂ) * (-2 : ℂ)) • E2 = lam • T := by
    rw [← hT_def] at htrans
    rw [← hU_eq, htrans]
  have hT_decomp : T = E0 - E1 + E2 := by
    ext u v; simp only [E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  have hTT : T * T = 1 := by
    rw [hT_def]; ext u v
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ u)]
    · simp [hinv u]
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJT : J * T = J := by
    rw [hT_def]; ext u v
    simp only [J, Matrix.mul_apply, Matrix.of_apply, one_mul]
    rw [Finset.sum_eq_single (σ v)]
    · simp [hinv v]
    · intro w _ hw
      have : σ w ≠ v := fun h => hw (by rw [← h, hinv w])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTJ : T * J = J := by
    rw [hT_def]; ext u v
    simp only [J, Matrix.mul_apply, Matrix.of_apply, mul_one]
    rw [Finset.sum_eq_single (σ u)]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJJ : J * J = (n : ℂ) • J := by ext u v; simp [J, Matrix.mul_apply, Matrix.smul_apply]
  have h00 : E0 * E0 = E0 := by
    dsimp only [E0]; rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
    congr 1; field_simp [hn0]
  have h11 : E1 * E1 = E1 := by
    dsimp only [E1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, one_mul, mul_one, hTT]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h22 : E2 * E2 = E2 := by
    dsimp only [E2]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hTT, hJT, hTJ, hJJ]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hn0, h20]; ring
  have h01 : E0 * E1 = 0 := by
    dsimp only [E0, E1]; rw [Matrix.smul_mul, Matrix.mul_smul, mul_sub, mul_one, hJT, sub_self, smul_zero, smul_zero]
  have h10 : E1 * E0 = 0 := by
    dsimp only [E0, E1]; rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, one_mul, hTJ, sub_self, smul_zero, smul_zero]
  have h02 : E0 * E2 = 0 := by
    dsimp only [E0, E2]; simp only [mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, hJT, hJJ]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    field_simp [hn0, h20]; ring
  have h20' : E2 * E0 = 0 := by
    dsimp only [E0, E2]; simp only [sub_mul, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, hTJ, hJJ]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    field_simp [hn0, h20]; ring
  have h12 : E1 * E2 = 0 := by
    dsimp only [E1, E2]; simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hTT, hTJ]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have h21 : E2 * E1 = 0 := by
    dsimp only [E1, E2]; simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hTT, hJT]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  let u0 : Fin n := ⟨0, by omega⟩
  have hTu0 : T u0 u0 = 0 := by rw [hT_ent]; simp [hfp u0]
  have hE0_ne : E0 u0 u0 ≠ 0 := by simp [E0, J, hn0]
  have hE1_ne : E1 u0 u0 ≠ 0 := by simp [E1, hTu0]
  have hE2_ne : E2 u0 u0 ≠ 0 := by
    simp only [E2, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, hTu0, add_zero, smul_eq_mul, mul_one]
    intro h
    have h1 : (2 : ℂ)⁻¹ = (n : ℂ)⁻¹ := sub_eq_zero.mp h
    have h2 : (n : ℂ) = 2 := by
      have := congrArg Inv.inv h1
      simpa using this.symm
    have h3 : (n : ℕ) = 2 := Nat.cast_injective (show (n : ℂ) = ((2 : ℕ) : ℂ) by simpa using h2)
    omega
  have hc0_eq : Complex.exp (Complex.I * (τ : ℂ) * ((n : ℂ) - 2)) = lam := by
    have hmul := congrArg (fun M => (M * E0) u0 u0) hcomb
    rw [hT_decomp] at hmul
    simp only [add_mul, sub_mul, Matrix.smul_mul, h00, h10, h20', smul_zero, add_zero, sub_zero,
      Matrix.smul_apply, smul_eq_mul] at hmul
    exact mul_right_cancel₀ hE0_ne hmul
  have hlam_eq : lam = -1 := by
    have hmul := congrArg (fun M => (M * E1) u0 u0) hcomb
    rw [hT_decomp] at hmul
    simp only [add_mul, sub_mul, Matrix.smul_mul, h01, h11, h21, smul_zero, add_zero, zero_add,
      zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, one_mul, smul_neg] at hmul
    have h1 : (1 + lam) * E1 u0 u0 = 0 := by linear_combination hmul
    have h2 : 1 + lam = 0 := (mul_eq_zero.mp h1).resolve_right hE1_ne
    linear_combination h2
  have hc2_eq : Complex.exp (Complex.I * (τ : ℂ) * (-2 : ℂ)) = -1 := by
    have hmul := congrArg (fun M => (M * E2) u0 u0) hcomb
    rw [hT_decomp] at hmul
    simp only [add_mul, sub_mul, Matrix.smul_mul, h02, h12, h22, smul_zero, add_zero, zero_add,
      sub_zero, Matrix.smul_apply, smul_eq_mul] at hmul
    rw [hlam_eq] at hmul
    exact mul_right_cancel₀ hE2_ne hmul
  have hc0_neg1 : Complex.exp (Complex.I * (τ : ℂ) * ((n : ℂ) - 2)) = -1 := hc0_eq.trans hlam_eq
  have hpos2 : Complex.exp (Complex.I * (τ : ℂ) * 2) = -1 := by
    have hneg : Complex.I * (τ : ℂ) * 2 = -(Complex.I * (τ : ℂ) * (-2 : ℂ)) := by ring
    rw [hneg, Complex.exp_neg, hc2_eq]; norm_num
  have hpow : (-1 : ℂ) ^ (m - 1) = -1 := by
    have harg : Complex.I * (τ : ℂ) * ((n : ℂ) - 2) =
        ((m - 1 : ℕ) : ℂ) * (Complex.I * (τ : ℂ) * 2) := by
      have hm1 : 1 ≤ m := by omega
      have hnC : (n : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hm_card
      rw [hnC, Nat.cast_sub hm1]; push_cast; ring
    rw [harg, Complex.exp_nat_mul, hpos2] at hc0_neg1
    exact hc0_neg1
  rcases Nat.even_or_odd m with hev | ⟨r, hr⟩
  · exact hev
  · exfalso
    have hm1 : m - 1 = 2 * r := by omega
    rw [hm1, pow_mul] at hpow
    norm_num at hpow

-- ========================
-- Proof of claim_11 (Theorem 6.1)
-- ========================

theorem aeval_conj_diagonal {n : ℕ} (U Ui : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (h1 : U * Ui = 1) (h2 : Ui * U = 1) (p : Polynomial ℂ) :
    Polynomial.aeval (U * Matrix.diagonal d * Ui) p =
      U * Matrix.diagonal (fun j => p.eval (d j)) * Ui := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    have hdiag : Matrix.diagonal (fun j => (p + q).eval (d j)) =
        Matrix.diagonal (fun j => p.eval (d j)) + Matrix.diagonal (fun j => q.eval (d j)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, mul_add, add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial]
    have hpow : ∀ m : ℕ, (U * Matrix.diagonal d * Ui) ^ m =
        U * Matrix.diagonal (fun j => d j ^ m) * Ui := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero]
        have h1d : Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) = 1 := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
        rw [h1d, mul_one, h1]
      | succ m ihm =>
        rw [pow_succ, ihm]
        calc U * Matrix.diagonal (fun j => d j ^ m) * Ui * (U * Matrix.diagonal d * Ui)
            = U * Matrix.diagonal (fun j => d j ^ m) * (Ui * U) * Matrix.diagonal d * Ui := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun j => d j ^ m) * Matrix.diagonal d) * Ui := by
              rw [h2, mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun j => d j ^ (m + 1)) * Ui := by
              rw [Matrix.diagonal_mul_diagonal]
              rfl
    rw [hpow k, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply, Polynomial.eval_monomial]
    · simp [Matrix.diagonal_apply, hij]

theorem scheme_aeval_mem {n d : ℕ} {A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hsch : IsAssociationScheme A) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∃ c : Fin (d + 1) → ℂ, M = ∑ k, c k • A k) (p : Polynomial ℂ) :
    ∃ c : Fin (d + 1) → ℂ, Polynomial.aeval M p = ∑ k, c k • A k := by
  have hmul_closed : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (∃ cx : Fin (d + 1) → ℂ, X = ∑ k, cx k • A k) →
      (∃ cy : Fin (d + 1) → ℂ, Y = ∑ k, cy k • A k) →
      ∃ cz : Fin (d + 1) → ℂ, X * Y = ∑ k, cz k • A k := by
    rintro X Y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    choose q hq using hsch.2.2.2.2
    refine ⟨fun k => ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), cx i * cy j * (q i j k : ℂ), ?_⟩
    rw [Finset.sum_mul]
    calc ∑ i : Fin (d + 1), (cx i • A i) * ∑ j : Fin (d + 1), cy j • A j
        = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (cx i * cy j) • (A i * A j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
            (cx i * cy j * (q i j k : ℂ)) • A k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hq i j, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
      _ = ∑ k : Fin (d + 1), (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            cx i * cy j * (q i j k : ℂ)) • A k := by
          calc ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
                (cx i * cy j * (q i j k : ℂ)) • A k
              = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), ∑ j : Fin (d + 1),
                (cx i * cy j * (q i j k : ℂ)) • A k :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k : Fin (d + 1), ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
                (cx i * cy j * (q i j k : ℂ)) • A k := Finset.sum_comm
            _ = ∑ k : Fin (d + 1), (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
                cx i * cy j * (q i j k : ℂ)) • A k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Finset.sum_smul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨cp, hcp⟩ := hp
    obtain ⟨cq, hcq⟩ := hq
    refine ⟨fun k => cp k + cq k, ?_⟩
    rw [map_add, hcp, hcq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (add_smul _ _ _).symm
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
    have hpow : ∀ r : ℕ, ∃ c : Fin (d + 1) → ℂ, M ^ r = ∑ j, c j • A j := by
      intro r
      induction r with
      | zero =>
        refine ⟨fun j => if j = 0 then 1 else 0, ?_⟩
        rw [pow_zero, Finset.sum_eq_single 0]
        · simp [hsch.2.1]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ r ihr =>
        rw [pow_succ]
        exact hmul_closed _ _ ihr hM
    obtain ⟨c, hc⟩ := hpow k
    refine ⟨fun j => a * c j, ?_⟩
    rw [hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _

theorem bipartiteDouble_transition_formula {n : ℕ} (X : SimpleGraph (Fin n)) (τ : ℝ) :
    let hHerm := adjMatrix_real_isHermitian X
    let UR : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let U : Matrix (Fin n) (Fin n) ℂ := UR.map Complex.ofReal
    let Ui : Matrix (Fin n) (Fin n) ℂ := (star UR).map Complex.ofReal
    let ev : Fin n → ℝ := hHerm.eigenvalues
    ∀ x u : Fin n,
      transitionMatrixOn (bipartiteDouble X) τ (x, 0) (u, 0) =
        ∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) +
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ))))) ∧
      transitionMatrixOn (bipartiteDouble X) τ (x, 1) (u, 0) =
        ∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ))))) := by
  intro hHerm UR U Ui ev
  have hU1 : U * Ui = 1 := by
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) (Unitary.coe_mul_star_self hHerm.eigenvectorUnitary)
    rw [map_mul, map_one] at h; exact h
  have hU2 : Ui * U = 1 := by
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) (Unitary.coe_star_mul_self hHerm.eigenvectorUnitary)
    rw [map_mul, map_one] at h; exact h
  have hA : X.adjMatrix ℂ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Ui := by
    have hspec : X.adjMatrix ℝ = UR * Matrix.diagonal ev * star UR := by
      simpa [UR, ev, Matrix.mul_assoc] using hHerm.spectral_theorem
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) hspec
    simp only [map_mul] at h
    have hL : (RingHom.mapMatrix Complex.ofRealHom) (X.adjMatrix ℝ) = X.adjMatrix ℂ := by
      ext i j; simp [SimpleGraph.adjMatrix_apply]
    have hD : (RingHom.mapMatrix Complex.ofRealHom) (Matrix.diagonal ev) =
        Matrix.diagonal (fun k => (ev k : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hL, hD] at h; exact h
  let H2 : Fin 2 → Fin 2 → ℂ := fun a b => if a = 1 ∧ b = 1 then -1 else 1
  let H2i : Fin 2 → Fin 2 → ℂ := fun a b => (2 : ℂ)⁻¹ * H2 a b
  let W : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    Matrix.of (fun p q => U p.1 q.1 * H2 p.2 q.2)
  let Wi : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    Matrix.of (fun p q => Ui p.1 q.1 * H2i p.2 q.2)
  have hH1 : ∀ a c : Fin 2, ∑ b : Fin 2, H2 a b * H2i b c = if a = c then 1 else 0 := by
    intro a c; fin_cases a <;> fin_cases c <;> simp [H2, H2i, Fin.sum_univ_two] <;> ring
  have hH2 : ∀ a c : Fin 2, ∑ b : Fin 2, H2i a b * H2 b c = if a = c then 1 else 0 := by
    intro a c; fin_cases a <;> fin_cases c <;> simp [H2, H2i, Fin.sum_univ_two] <;> ring
  have hHsign : ∀ a c : Fin 2,
      ∑ b : Fin 2, H2 a b * (if b = 0 then (1 : ℂ) else -1) * H2i b c =
        if a ≠ c then 1 else 0 := by
    intro a c; fin_cases a <;> fin_cases c <;> simp [H2, H2i, Fin.sum_univ_two] <;> ring
  have hW1 : W * Wi = 1 := by
    ext ⟨x, a⟩ ⟨y, c⟩
    simp only [W, Wi, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hfac : ∑ k : Fin n, ∑ b : Fin 2, (U x k * H2 a b) * (Ui k y * H2i b c) =
        (∑ k : Fin n, U x k * Ui k y) * (∑ b : Fin 2, H2 a b * H2i b c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfac, hH1 a c]
    have hxy : ∑ k : Fin n, U x k * Ui k y = if x = y then 1 else 0 := by
      have := congrFun (congrFun hU1 x) y
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    rw [hxy]
    by_cases h1 : x = y <;> by_cases h2 : a = c <;> simp [h1, h2]
  have hW2 : Wi * W = 1 := by
    ext ⟨k, a⟩ ⟨j, c⟩
    simp only [W, Wi, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hfac : ∑ x : Fin n, ∑ b : Fin 2, (Ui k x * H2i a b) * (U x j * H2 b c) =
        (∑ x : Fin n, Ui k x * U x j) * (∑ b : Fin 2, H2i a b * H2 b c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfac, hH2 a c]
    have hkj : ∑ x : Fin n, Ui k x * U x j = if k = j then 1 else 0 := by
      have := congrFun (congrFun hU2 k) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    rw [hkj]
    by_cases h1 : k = j <;> by_cases h2 : a = c <;> simp [h1, h2]
  have hWunit : IsUnit W := ⟨⟨W, Wi, hW1, hW2⟩, rfl⟩
  have hWinv : W⁻¹ = Wi := Matrix.inv_eq_right_inv hW1
  let dVec : Fin n × Fin 2 → ℂ := fun p => if p.2 = 0 then (ev p.1 : ℂ) else -(ev p.1 : ℂ)
  have hAbip : (bipartiteDouble X).adjMatrix ℂ = W * Matrix.diagonal dVec * W⁻¹ := by
    rw [hWinv]
    ext ⟨x, a⟩ ⟨y, c⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Fintype.sum_prod_type, W, Wi, Matrix.of_apply]
    have hfac : ∑ k : Fin n, ∑ b : Fin 2, U x k * H2 a b * dVec (k, b) * (Ui k y * H2i b c) =
        (∑ k : Fin n, U x k * (ev k : ℂ) * Ui k y) *
          (∑ b : Fin 2, H2 a b * (if b = 0 then (1 : ℂ) else -1) * H2i b c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [dVec]
      fin_cases b <;> simp <;> ring
    rw [hfac, hHsign a c]
    have hAxy : ∑ k : Fin n, U x k * (ev k : ℂ) * Ui k y = X.adjMatrix ℂ x y := by
      have hxy := congrFun (congrFun hA x) y
      rw [Matrix.mul_apply] at hxy
      simp only [Matrix.mul_diagonal] at hxy
      exact hxy.symm
    rw [hAxy]
    simp only [SimpleGraph.adjMatrix_apply]
    have hiff : (bipartiteDouble X).Adj (x, a) (y, c) ↔ X.Adj x y ∧ a ≠ c := Iff.rfl
    by_cases h1 : X.Adj x y <;> by_cases h2 : a ≠ c <;> simp [hiff, h1, h2]
  have hB : (Complex.I * (τ : ℂ)) • (bipartiteDouble X).adjMatrix ℂ =
      W * Matrix.diagonal (fun p => Complex.I * (τ : ℂ) * dVec p) * W⁻¹ := by
    rw [hAbip, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq]
  have hexp : transitionMatrixOn (bipartiteDouble X) τ =
      W * Matrix.diagonal (fun p => Complex.exp (Complex.I * (τ : ℂ) * dVec p)) * Wi := by
    unfold transitionMatrixOn
    rw [hB, Matrix.exp_conj W _ hWunit, Matrix.exp_diagonal, hWinv]
    congr 2; ext p; simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  intro x u
  constructor
  · have h := congrFun (congrFun hexp (x, 0)) (u, 0)
    rw [h, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Fintype.sum_prod_type, W, Wi,
      Matrix.of_apply, Fin.sum_univ_two, H2, H2i, dVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp; ring
  · have h := congrFun (congrFun hexp (x, 1)) (u, 0)
    rw [h, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Fintype.sum_prod_type, W, Wi,
      Matrix.of_apply, Fin.sum_univ_two, H2, H2i, dVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp; ring

theorem prove_claim_11 : claim_11 := by
  intro n d X b c θ f m hdrg hstrict heig hodd hθ u
  have hHerm := adjMatrix_real_isHermitian X
  let UR : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let U : Matrix (Fin n) (Fin n) ℂ := UR.map Complex.ofReal
  let Ui : Matrix (Fin n) (Fin n) ℂ := (star UR).map Complex.ofReal
  let ev : Fin n → ℝ := hHerm.eigenvalues
  have hU1 : U * Ui = 1 := by
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) (Unitary.coe_mul_star_self hHerm.eigenvectorUnitary)
    rw [map_mul, map_one] at h; exact h
  have hU2 : Ui * U = 1 := by
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) (Unitary.coe_star_mul_self hHerm.eigenvectorUnitary)
    rw [map_mul, map_one] at h; exact h
  have hA : X.adjMatrix ℂ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Ui := by
    have hspec : X.adjMatrix ℝ = UR * Matrix.diagonal ev * star UR := by
      simpa [UR, ev, Matrix.mul_assoc] using hHerm.spectral_theorem
    have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) hspec
    simp only [map_mul] at h
    have hL : (RingHom.mapMatrix Complex.ofRealHom) (X.adjMatrix ℝ) = X.adjMatrix ℂ := by
      ext i j; simp [SimpleGraph.adjMatrix_apply]
    have hD : (RingHom.mapMatrix Complex.ofRealHom) (Matrix.diagonal ev) =
        Matrix.diagonal (fun k => (ev k : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hL, hD] at h; exact h
  -- Every ev k is one of the θ i
  have hev_in_θ : ∀ k : Fin n, ∃ i : Fin (d + 1), ev k = θ i := by
    intro k
    have hhas : Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) (ev k : ℂ) := by
      rw [Module.End.hasEigenvalue_iff]
      intro hbot
      let v : Fin n → ℂ := fun x => U x k
      have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' (X.adjMatrix ℂ)) (ev k : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]
        ext x
        simp only [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul]
        have hAU : X.adjMatrix ℂ * U = U * Matrix.diagonal (fun j => (ev j : ℂ)) := by
          rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hU2, mul_one]
        have hx := congrFun (congrFun hAU x) k
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hx
        simpa [Matrix.mulVec, dotProduct, v, mul_comm] using hx
      rw [hbot] at hv_mem
      have hv0 : v = 0 := hv_mem
      have h1 := congrFun (congrFun hU2 k) k
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have h0 : ∑ x : Fin n, Ui k x * U x k = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have : U x k = 0 := congrFun hv0 x
          rw [this, mul_zero]
      rw [h0] at h1; exact zero_ne_one h1
    obtain ⟨i, hi⟩ := (heig (ev k : ℂ)).mp hhas
    exact ⟨i, Complex.ofReal_injective hi⟩
  -- For every i, θ i = ev k for some k with Ui k u ≠ 0
  have hd1 : 1 ≤ d := by
    by_contra hd0
    push Not at hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have h0eig : Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) (0 : ℂ) := by
      rw [Module.End.hasEigenvalue_iff]
      intro hbot
      let v : Fin n → ℂ := fun _ => 1
      have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' (X.adjMatrix ℂ)) (0 : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]
        ext x
        simp only [Matrix.toLin'_apply, zero_smul, Pi.zero_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hxy : x = y := by
          have h0 : X.dist x y = 0 := Nat.eq_zero_of_le_zero (hdrg.2.1.1 x y)
          exact (dist_eq_zero_iff_of_connected hdrg.1).mp h0
        subst hxy
        simp [SimpleGraph.adjMatrix_apply, X.loopless.irrefl x]
      rw [hbot] at hv_mem
      have : (1 : ℂ) = 0 := congrFun hv_mem u
      exact one_ne_zero this
    obtain ⟨i, hi⟩ := (heig 0).mp h0eig
    have hθ0 : θ i = 0 := (Complex.ofReal_injective hi).symm
    rw [hθ i] at hθ0
    have hZ0 : (2 : ℤ) ^ f i * m i = 0 := by exact_mod_cast hθ0
    rcases mul_eq_zero.mp hZ0 with hp | hm0
    · exact absurd hp (by positivity)
    · rcases hodd i with ⟨r, hr⟩; omega
  have hex_eig_u : ∀ i : Fin (d + 1), ∃ k : Fin n, ev k = θ i ∧ Ui k u ≠ 0 := by
    intro i
    let S : Finset (Fin n) := Finset.univ.filter (fun k => ev k = θ i)
    have hS_ne : S.Nonempty := by
      have hhas : Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) (θ i : ℂ) :=
        (heig (θ i : ℂ)).mpr ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := adjMatrix_hasEigenvalue_eq_real X (θ i : ℂ) hhas
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Complex.ofReal_injective hk).symm⟩⟩
    let p : Polynomial ℂ :=
      ∏ r ∈ Finset.univ.erase i,
        Polynomial.C (((θ i : ℂ) - (θ r : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (θ r : ℂ))
    have hp_eval : ∀ k : Fin n, p.eval (ev k : ℂ) = if ev k = θ i then 1 else 0 := by
      intro k
      obtain ⟨j, hj⟩ := hev_in_θ k
      rw [hj]
      simp only [p, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun r hr => ?_
        have hri : r ≠ j := (Finset.mem_erase.mp hr).1
        have hne : (θ j : ℂ) - (θ r : ℂ) ≠ 0 := by
          intro h0
          have heq : θ j = θ r := Complex.ofReal_injective (sub_eq_zero.mp h0)
          exact hri (hstrict.injective heq).symm
        exact inv_mul_cancel₀ hne
      · have hne : θ j ≠ θ i := fun heq => hji (hstrict.injective heq)
        simp only [hne, ↓reduceIte]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
        simp
    let P : Matrix (Fin n) (Fin n) ℂ := Polynomial.aeval (X.adjMatrix ℂ) p
    have hP_entry : ∀ x y : Fin n, P x y = ∑ k ∈ S, U x k * Ui k y := by
      intro x y
      have hconj : P = U * Matrix.diagonal (fun k => p.eval (ev k : ℂ)) * Ui := by
        dsimp only [P]; rw [hA]; exact aeval_conj_diagonal U Ui (fun k => (ev k : ℂ)) hU1 hU2 p
      rw [hconj]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hp_eval k]
      split_ifs <;> ring
    have hsch := drg_dist_scheme X b c hdrg
    have hA_in : ∃ coeff : Fin (d + 1) → ℂ, X.adjMatrix ℂ = ∑ r, coeff r • distMatrix X r.val := by
      let idx1 : Fin (d + 1) := ⟨1, by omega⟩
      refine ⟨fun r => if r = idx1 then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single idx1]
      · simp only [↓reduceIte, one_smul]
        ext x y
        simp only [SimpleGraph.adjMatrix_apply, distMatrix, Matrix.of_apply, idx1]
        by_cases ha : X.Adj x y
        · simp [ha, SimpleGraph.dist_eq_one_iff_adj.mpr ha]
        · have hdne : X.dist x y ≠ 1 := fun h => ha (SimpleGraph.dist_eq_one_iff_adj.mp h)
          simp [ha, hdne]
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨coeff, hP_sch⟩ := scheme_aeval_mem hsch hA_in p
    have hP_diag : ∀ x : Fin n, P x x = coeff 0 := by
      intro x
      dsimp only [P]
      rw [hP_sch]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, distMatrix, Matrix.of_apply]
      rw [Finset.sum_eq_single 0]
      · simp [SimpleGraph.dist_self]
      · intro r _ hr
        have hne : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
        simp [SimpleGraph.dist_self, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr : ∑ x : Fin n, P x x = (S.card : ℂ) := by
      calc ∑ x : Fin n, P x x
          = ∑ x : Fin n, ∑ k ∈ S, U x k * Ui k x := Finset.sum_congr rfl fun x _ => hP_entry x x
        _ = ∑ k ∈ S, ∑ x : Fin n, Ui k x * U x k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = ∑ k ∈ S, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have h := congrFun (congrFun hU2 k) k
            simpa [Matrix.mul_apply, Matrix.one_apply_eq] using h
        _ = (S.card : ℂ) := by simp
    have hPuu_ne : P u u ≠ 0 := by
      intro h0
      have hc0 : coeff 0 = 0 := by rw [← hP_diag u, h0]
      have hsum0 : ∑ x : Fin n, P x x = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hP_diag x, hc0]
      rw [hsum0] at htr
      have hSempty : S = ∅ := by simpa using htr.symm
      exact hS_ne.ne_empty hSempty
    rw [hP_entry u u] at hPuu_ne
    by_contra hall
    push Not at hall
    apply hPuu_ne
    refine Finset.sum_eq_zero fun k hk => ?_
    have hevk : ev k = θ i := (Finset.mem_filter.mp hk).2
    rw [hall k hevk, mul_zero]
  -- Sufficient direction: (i) ∧ (ii) → PST at π / (2 * g)
  have hsuff : ((∃ a : ℕ, ∀ i : Fin (d + 1), f i = a) ∧
      (∀ i j : Fin (d + 1), m i ≡ m j [ZMOD 4])) →
      let g : ℕ := Finset.univ.gcd (fun i : Fin (d + 1) => ((2 : ℤ) ^ f i * m i).natAbs)
      HasPSTBetweenAt (bipartiteDouble X) (u, 0) (u, 1) (Real.pi / (2 * (g : ℝ))) := by
    rintro ⟨⟨a, ha⟩, hmod⟩
    dsimp only
    let g : ℕ := Finset.univ.gcd (fun i : Fin (d + 1) => ((2 : ℤ) ^ f i * m i).natAbs)
    let g_odd : ℕ := Finset.univ.gcd (fun i : Fin (d + 1) => (m i).natAbs)
    have hg_eq : g = 2 ^ a * g_odd := by
      have hfun : (fun i : Fin (d + 1) => ((2 : ℤ) ^ f i * m i).natAbs) =
          (fun i : Fin (d + 1) => 2 ^ a * (m i).natAbs) := by
        funext i
        rw [ha i, Int.natAbs_mul, Int.natAbs_pow]; simp
      dsimp only [g, g_odd]
      rw [hfun, Finset.gcd_mul_left]
      simp [normalize_eq]
    have hg_odd_dvd : ∀ i : Fin (d + 1), g_odd ∣ (m i).natAbs :=
      fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have hg_odd_pos : 0 < g_odd := by
      by_contra h0
      have hge0 : g_odd = 0 := by omega
      have hdvd0 := hg_odd_dvd 0
      rw [hge0, zero_dvd_iff] at hdvd0
      have hm0 : m 0 = 0 := Int.natAbs_eq_zero.mp hdvd0
      rcases hodd 0 with ⟨r, hr⟩; omega
    have hg_odd_odd : Odd (g_odd : ℤ) := by
      have hdvd0 : (g_odd : ℤ) ∣ m 0 := Int.natCast_dvd.mpr (hg_odd_dvd 0)
      rcases hdvd0 with ⟨q, hq⟩
      rcases Int.even_or_odd (g_odd : ℤ) with ⟨s, hs⟩ | ho
      · exfalso
        have hev : Even (m 0) := ⟨s * q, by rw [hq, hs]; ring⟩
        exact (Int.not_even_iff_odd.mpr (hodd 0)) hev
      · exact ho
    have hg_pos : (0 : ℝ) < (g : ℝ) := by
      have : 0 < g := by rw [hg_eq]; positivity
      exact_mod_cast this
    let τ : ℝ := Real.pi / (2 * (g : ℝ))
    have hr_exists : ∀ i : Fin (d + 1), ∃ r : ℤ, m i = (g_odd : ℤ) * r ∧ Odd r ∧
        r ≡ (m 0 / (g_odd : ℤ)) [ZMOD 4] := by
      intro i
      have hdvd : (g_odd : ℤ) ∣ m i := Int.natCast_dvd.mpr (hg_odd_dvd i)
      obtain ⟨r, hr⟩ := hdvd
      have hr_odd : Odd r := by
        rcases Int.even_or_odd r with ⟨s, hs⟩ | ho
        · exfalso
          have hev : Even (m i) := ⟨(g_odd : ℤ) * s, by rw [hr, hs]; ring⟩
          exact (Int.not_even_iff_odd.mpr (hodd i)) hev
        · exact ho
      have hdvd0 : (g_odd : ℤ) ∣ m 0 := Int.natCast_dvd.mpr (hg_odd_dvd 0)
      obtain ⟨r0, hr0⟩ := hdvd0
      have hr0_eq : m 0 / (g_odd : ℤ) = r0 := by
        rw [hr0, Int.mul_ediv_cancel_left _ (by positivity)]
      have hrmod : r ≡ r0 [ZMOD 4] := by
        have h1 : (g_odd : ℤ) * r ≡ (g_odd : ℤ) * r0 [ZMOD 4] := by
          rw [← hr, ← hr0]; exact hmod i 0
        have h4 : (4 : ℤ) ∣ (g_odd : ℤ) * (r - r0) := by
          have := (Int.modEq_iff_dvd.mp h1.symm)
          simpa [mul_sub] using this
        have hcop : IsCoprime (4 : ℤ) (g_odd : ℤ) := by
          rcases hg_odd_odd with ⟨t, ht⟩
          have h2 : IsCoprime (2 : ℤ) (g_odd : ℤ) := ⟨-t, 1, by linarith⟩
          have h4eq : (4 : ℤ) = 2 ^ 2 := by norm_num
          rw [h4eq]
          exact h2.pow_left
        exact (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left h4)).symm
      exact ⟨r, hr, hr_odd, hr0_eq ▸ hrmod⟩
    let r0 : ℤ := m 0 / (g_odd : ℤ)
    let γ : ℂ := Complex.exp (Complex.I * (Real.pi / 2 : ℂ) * (r0 : ℂ))
    have hval : ∀ i : Fin (d + 1),
        Complex.exp (Complex.I * (τ : ℂ) * (θ i : ℂ)) = γ ∧
        Complex.exp (Complex.I * (τ : ℂ) * (-(θ i : ℂ))) = -γ := by
      intro i
      obtain ⟨r, hr, hr_odd, hrmod⟩ := hr_exists i
      have harg : Complex.I * (τ : ℂ) * (θ i : ℂ) =
          Complex.I * (Real.pi / 2 : ℂ) * (r : ℂ) := by
        rw [hθ i, ha i, hr]
        dsimp only [τ]
        rw [hg_eq]
        have h2a : ((2 : ℂ) ^ a) ≠ 0 := pow_ne_zero a (by norm_num)
        have hgo : ((g_odd : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_odd_pos.ne'
        push_cast
        field_simp [h2a, hgo]
      have hpos : Complex.exp (Complex.I * (τ : ℂ) * (θ i : ℂ)) = γ := by
        rw [harg]
        obtain ⟨q, hq⟩ : ∃ q : ℤ, r - r0 = 4 * q := Int.modEq_iff_dvd.mp hrmod.symm
        have hdiff : Complex.I * (Real.pi / 2 : ℂ) * (r : ℂ) =
            Complex.I * (Real.pi / 2 : ℂ) * (r0 : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
          have hrC : (r : ℂ) = (r0 : ℂ) + 4 * (q : ℂ) := by exact_mod_cast (by linarith : r = r0 + 4 * q)
          rw [hrC]; ring
        rw [hdiff, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨q, rfl⟩, mul_one]
      have hneg : Complex.exp (Complex.I * (τ : ℂ) * (-(θ i : ℂ))) = -γ := by
        have hneg_arg : Complex.I * (τ : ℂ) * (-(θ i : ℂ)) =
            Complex.I * (τ : ℂ) * (θ i : ℂ) - Complex.I * (Real.pi : ℂ) * (r : ℂ) := by
          rw [mul_neg, harg]; ring
        rw [hneg_arg, Complex.exp_sub, hpos]
        rcases hr_odd with ⟨s, hs⟩
        have hodd_exp : Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ)) = -1 := by
          have h1 : Complex.I * (Real.pi : ℂ) * (r : ℂ) =
              (s : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
            have hrC : (r : ℂ) = 2 * (s : ℂ) + 1 := by exact_mod_cast hs
            rw [hrC]; ring
          rw [h1, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨s, rfl⟩, one_mul, Complex.exp_pi_mul_I]
        rw [hodd_exp, div_neg, div_one]
      exact ⟨hpos, hneg⟩
    refine ⟨by simp, γ, ?_⟩
    ext ⟨x, b2⟩
    have hmul : ((transitionMatrixOn (bipartiteDouble X) τ).mulVec (Pi.single (u, 0) 1)) (x, b2) =
        transitionMatrixOn (bipartiteDouble X) τ (x, b2) (u, 0) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    rw [hmul]
    have hb2 : b2 = 0 ∨ b2 = 1 := by
      rcases b2 with ⟨_ | _ | _, h⟩
      · left; rfl
      · right; rfl
      · omega
    rcases hb2 with rfl | rfl
    · rw [(bipartiteDouble_transition_formula X τ x u).1]
      have hrhs : (γ • (Pi.single (u, 1) (1 : ℂ) : Fin n × Fin 2 → ℂ)) (x, 0) = 0 := by
        simp [Pi.single_apply]
      rw [hrhs]
      refine Finset.sum_eq_zero fun k _ => ?_
      obtain ⟨i, hi⟩ := hev_in_θ k
      change U x k * Ui k u * (2⁻¹ * (Complex.exp (Complex.I * ↑τ * ↑(ev k)) +
        Complex.exp (Complex.I * ↑τ * -↑(ev k)))) = 0
      rw [hi, (hval i).1, (hval i).2]
      ring
    · rw [(bipartiteDouble_transition_formula X τ x u).2]
      have hsum : ∑ k : Fin n, U x k * Ui k u *
            ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
              Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ))))) =
          γ * ∑ k : Fin n, U x k * Ui k u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        obtain ⟨i, hi⟩ := hev_in_θ k
        rw [hi, (hval i).1, (hval i).2]
        ring
      change ∑ k : Fin n, U x k * Ui k u *
            ((2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
              Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ))))) = _
      rw [hsum]
      have hxu : ∑ k : Fin n, U x k * Ui k u = if x = u then 1 else 0 := by
        have := congrFun (congrFun hU1 x) u
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      rw [hxu]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq, and_true]
  refine ⟨⟨?_, fun h => ⟨_, hsuff h⟩⟩, hsuff⟩
  -- Necessary direction
  rintro ⟨τ, _, lam, hpst⟩
  have hrow0 : ∀ x : Fin n,
      ∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) +
         Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ))))) = 0 := by
    intro x
    have hx := congrFun hpst (x, 0)
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Prod.mk.injEq, zero_ne_one, and_false, ↓reduceIte] at hx
    rw [← (bipartiteDouble_transition_formula X τ x u).1]
    exact hx
  have hrow1 : ∀ x : Fin n,
      ∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
         Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ))))) =
      if x = u then lam else 0 := by
    intro x
    have hx := congrFun hpst (x, 1)
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Prod.mk.injEq, and_true] at hx
    rw [← (bipartiteDouble_transition_formula X τ x u).2]
    simpa [mul_ite] using hx
  have heig_eq : ∀ j : Fin n, Ui j u ≠ 0 →
      Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) = lam ∧
      Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ))) = -lam := by
    intro j hj
    have hsum0 : Ui j u * ((2 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) +
         Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ))))) = 0 := by
      have h0 : ∑ x : Fin n, Ui j x * (∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) +
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hrow0 x, mul_zero]
      have hswap : ∑ x : Fin n, Ui j x * (∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) +
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) =
          ∑ k : Fin n, (∑ x : Fin n, Ui j x * U x k) * (Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) +
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hswap] at h0
      have hcoll : ∑ k : Fin n, (∑ x : Fin n, Ui j x * U x k) * (Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) +
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) =
          Ui j u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) +
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ))))) := by
        rw [Finset.sum_eq_single j]
        · have h := congrFun (congrFun hU2 j) j
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
          rw [h, one_mul]
        · intro k _ hkj
          have h := congrFun (congrFun hU2 j) k
          simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hkj)] at h
          rw [h, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hcoll]; exact h0
    have hsum1 : Ui j u * ((2 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) -
         Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ))))) = Ui j u * lam := by
      have h1 : ∑ x : Fin n, Ui j x * (∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) = Ui j u * lam := by
        calc ∑ x : Fin n, Ui j x * (∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
              (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
               Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ))))))
            = ∑ x : Fin n, Ui j x * (if x = u then lam else 0) :=
              Finset.sum_congr rfl fun x _ => by rw [hrow1 x]
          _ = Ui j u * lam := by simp [mul_ite]
      have hswap : ∑ x : Fin n, Ui j x * (∑ k : Fin n, U x k * Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) =
          ∑ k : Fin n, (∑ x : Fin n, Ui j x * U x k) * (Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hswap] at h1
      have hcoll : ∑ k : Fin n, (∑ x : Fin n, Ui j x * U x k) * (Ui k u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev k : ℂ)) -
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev k : ℂ)))))) =
          Ui j u * ((2 : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) -
           Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ))))) := by
        rw [Finset.sum_eq_single j]
        · have h := congrFun (congrFun hU2 j) j
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
          rw [h, one_mul]
        · intro k _ hkj
          have h := congrFun (congrFun hU2 j) k
          simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hkj)] at h
          rw [h, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hcoll]; exact h1
    have hp0 : Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) +
        Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ))) = 0 := by
      have h : (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) +
          Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ)))) = 0 :=
        mul_left_cancel₀ hj (hsum0.trans (mul_zero (Ui j u)).symm)
      linear_combination (2 : ℂ) * h
    have hm0 : Complex.exp (Complex.I * (τ : ℂ) * (ev j : ℂ)) -
        Complex.exp (Complex.I * (τ : ℂ) * (-(ev j : ℂ))) = 2 * lam := by
      have h := mul_left_cancel₀ hj hsum1
      linear_combination (2 : ℂ) * h
    constructor
    · linear_combination (hp0 + hm0) / 2
    · linear_combination (hp0 - hm0) / 2
  have hθ_eq : ∀ i : Fin (d + 1),
      Complex.exp (Complex.I * (τ : ℂ) * (θ i : ℂ)) = lam ∧
      Complex.exp (Complex.I * (τ : ℂ) * (-(θ i : ℂ))) = -lam := by
    intro i
    obtain ⟨k, hk, hku⟩ := hex_eig_u i
    rw [← hk]
    exact heig_eq k hku
  have hki : ∀ i : Fin (d + 1), ∃ k : ℤ, 2 * τ * θ i = (2 * (k : ℝ) + 1) * Real.pi := by
    intro i
    obtain ⟨hp, hm⟩ := hθ_eq i
    have hneg1 : Complex.exp (Complex.I * ((2 * τ * θ i : ℝ) : ℂ)) = -1 := by
      have harg : Complex.I * ((2 * τ * θ i : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (θ i : ℂ) - Complex.I * (τ : ℂ) * (-(θ i : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, hp, hm, div_neg, div_self (hp ▸ Complex.exp_ne_zero _)]
    exact (exp_I_mul_eq_neg_one_iff _).mp hneg1
  have hfi_eq : ∀ i : Fin (d + 1), f i = f 0 := by
    intro i
    obtain ⟨ki, hki'⟩ := hki i
    obtain ⟨k0, hk0'⟩ := hki 0
    have hcrossR : ((2 * ki + 1 : ℤ) : ℝ) * θ 0 * Real.pi =
        ((2 * k0 + 1 : ℤ) : ℝ) * θ i * Real.pi := by
      have h1 : 2 * τ * θ i * θ 0 = 2 * τ * θ 0 * θ i := by ring
      rw [hki', hk0'] at h1
      push_cast at h1 ⊢
      linear_combination h1
    have hcrossZ : (2 * ki + 1) * ((2 : ℤ) ^ f 0 * m 0) =
        (2 * k0 + 1) * ((2 : ℤ) ^ f i * m i) := by
      have h1 := mul_right_cancel₀ Real.pi_ne_zero hcrossR
      rw [hθ 0, hθ i] at h1
      exact_mod_cast h1
    have hval2 : ∀ (e : ℕ) (z : ℤ), Odd z → (((2 : ℤ) ^ e * z).natAbs).factorization 2 = e := by
      intro e z hz
      have hz0 : z.natAbs ≠ 0 := by rcases hz with ⟨s, hs⟩; omega
      have h2_ndvd : ¬ 2 ∣ z.natAbs := by
        intro h2
        have : (2 : ℤ) ∣ z := Int.natCast_dvd.mpr h2
        rcases this with ⟨q, hq⟩; rcases hz with ⟨s, hs⟩; omega
      rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl,
        Nat.factorization_mul (by positivity) hz0,
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd h2_ndvd, add_zero]
    have hreord : (2 : ℤ) ^ f 0 * ((2 * ki + 1) * m 0) =
        (2 : ℤ) ^ f i * ((2 * k0 + 1) * m i) := by linarith
    have hoL : Odd ((2 * ki + 1) * m 0) := Odd.mul ⟨ki, rfl⟩ (hodd 0)
    have hoR : Odd ((2 * k0 + 1) * m i) := Odd.mul ⟨k0, rfl⟩ (hodd i)
    have hfac := congrArg (fun x : ℤ => x.natAbs.factorization 2) hreord
    rw [hval2 (f 0) _ hoL, hval2 (f i) _ hoR] at hfac
    exact hfac.symm
  refine ⟨⟨f 0, hfi_eq⟩, ?_⟩
  intro i j
  have h1 : Complex.exp (Complex.I * ((τ * (θ i - θ j) : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((τ * (θ i - θ j) : ℝ) : ℂ) =
        Complex.I * (τ : ℂ) * (θ i : ℂ) - Complex.I * (τ : ℂ) * (θ j : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_sub, (hθ_eq i).1, (hθ_eq j).1,
      div_self ((hθ_eq j).1 ▸ Complex.exp_ne_zero _)]
  obtain ⟨q, hq⟩ := (exp_I_mul_eq_one_iff _).mp h1
  obtain ⟨kj, hkj⟩ := hki j
  have hcrossR : (θ i - θ j) * ((2 * kj + 1 : ℤ) : ℝ) * Real.pi =
      ((4 * q : ℤ) : ℝ) * θ j * Real.pi := by
    have h2 : (τ * (θ i - θ j)) * (2 * θ j) = (2 * τ * θ j) * (θ i - θ j) := by ring
    rw [hq, hkj] at h2
    push_cast at h2 ⊢
    linear_combination -h2
  have hcrossZ : ((2 : ℤ) ^ f i * m i - (2 : ℤ) ^ f j * m j) * (2 * kj + 1) =
      4 * q * ((2 : ℤ) ^ f j * m j) := by
    have h2 := mul_right_cancel₀ Real.pi_ne_zero hcrossR
    rw [hθ i, hθ j] at h2
    exact_mod_cast h2
  rw [hfi_eq i, hfi_eq j] at hcrossZ
  have h2ne : ((2 : ℤ) ^ f 0) ≠ 0 := by positivity
  have hcancel : (m i - m j) * (2 * kj + 1) = 4 * q * m j := by
    apply mul_left_cancel₀ h2ne
    linarith
  have hdvd : (4 : ℤ) ∣ (m i - m j) * (2 * kj + 1) := ⟨q * m j, by linarith⟩
  have hcop : IsCoprime (4 : ℤ) (2 * kj + 1) := by
    have h2 : IsCoprime (2 : ℤ) (2 * kj + 1) := ⟨-kj, 1, by ring⟩
    have h4eq : (4 : ℤ) = 2 ^ 2 := by norm_num
    rw [h4eq]; exact h2.pow_left
  exact (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_right hdvd)).symm


-- ========================
-- Additional definitions and statements: Theorem 3.2, Theorem 4.3, Lemma 4.4,
-- Theorem 5.2, Theorem 5.5, Lemma 7.1, Theorem 7.3
-- ========================

def IsSchemeIdempotents {n d : ℕ}
    (A E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  IsAssociationScheme A ∧
  (∀ j, E j * E j = E j) ∧
  (∀ i j, i ≠ j → E i * E j = 0) ∧
  (∑ j : Fin (d + 1), E j = 1) ∧
  (∀ j, E j ≠ 0) ∧
  (∀ i, A i = ∑ j : Fin (d + 1), (P j i : ℂ) • E j) ∧
  (∀ j, E j = ((n : ℂ)⁻¹) • ∑ i : Fin (d + 1), (Q i j : ℂ) • A i)

def IsMetricScheme {n d : ℕ} (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
    (∀ i j, A i * A j = ∑ k : Fin (d + 1), (p i j k : ℂ) • A k) ∧
    (∀ i j k : Fin (d + 1), p i j k ≠ 0 → k.val ≤ i.val + j.val) ∧
    (∀ i j : Fin (d + 1), (h : i.val + j.val ≤ d) →
      p i j ⟨i.val + j.val, Nat.lt_succ_of_le h⟩ ≠ 0)

def IsPPolynomialPrinted {n d : ℕ} (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
    IsSchemeIdempotents A E P Q ∧
    ∀ k : Fin (d + 1), ∃ poly : Polynomial ℝ,
      poly.natDegree = k.val ∧
      ∀ j : Fin (d + 1), P k j = poly.eval (P j ⟨1, Nat.lt_succ_of_le hd⟩)

def claim_12 : Prop :=
  ∀ (n d : ℕ) (hd : 1 ≤ d) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ),
    IsAssociationScheme A →
    (IsMetricScheme A ↔ IsPPolynomialPrinted hd A) ∧
    (IsPPolynomialPrinted hd A ↔
      ∃ (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ),
        IsDistanceRegular X d b c ∧ ∀ i : Fin (d + 1), distMatrix X i.val = A i)

def claim_13 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n))
    (A E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (lam : Fin (d + 1) → ℝ) (u v : Fin n) (t : ℝ),
    IsSchemeIdempotents A E P Q →
    StrictAnti lam →
    X.adjMatrix ℂ = ∑ j : Fin (d + 1), (lam j : ℂ) • E j →
    (HasPSTBetweenAt X u v t ↔
      ∃ k : Fin (d + 1), A k u v = 1 ∧
        IsFixedPointFreeInvolutionMatrix (A k) ∧
        ∃ lamZ : Fin (d + 1) → ℤ,
          (∀ j : Fin (d + 1), (lamZ j : ℝ) = lam j) ∧
          let α : ℕ := Finset.univ.gcd (fun j : Fin (d + 1) => (lamZ 0 - lamZ j).natAbs)
          (∀ j : Fin (d + 1), A k * E j = E j → ord2 (α : ℤ) < ord2 (lamZ 0 - lamZ j)) ∧
          (∀ l : Fin (d + 1), A k * E l ≠ E l → ord2 (lamZ 0 - lamZ l) = ord2 (α : ℤ)) ∧
          (∃ m : ℤ, Odd m ∧ t = (m : ℝ) * (Real.pi / (α : ℝ))))

def claim_14 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ)
    (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (lam : Fin (d + 1) → ℝ),
    IsDistanceRegular X d b c →
    IsAntipodalSizeTwo X d →
    IsSchemeIdempotents (fun k : Fin (d + 1) => distMatrix X k.val) E P Q →
    StrictAnti lam →
    X.adjMatrix ℂ = ∑ j : Fin (d + 1), (lam j : ℂ) • E j →
    ∀ j : Fin (d + 1), distMatrix X d * E j = ((-1 : ℂ) ^ j.val) • E j

noncomputable def IsFeasibleCoverParams (n r c : ℕ) : Prop :=
  2 ≤ r ∧ 1 ≤ c ∧ (r - 1) * c < n - 1 ∧
  ∃ mρ mσ : ℕ,
    mρ + mσ = (r - 1) * n ∧
    let δ : ℝ := (n : ℝ) - (r : ℝ) * (c : ℝ) - 2
    let Δ : ℝ := δ ^ 2 + 4 * ((n : ℝ) - 1)
    (mρ : ℝ) * ((δ + Real.sqrt Δ) / 2) + (mσ : ℝ) * ((δ - Real.sqrt Δ) / 2) = 0

def claim_15 : Prop :=
  ∀ (r : ℕ) (δ : ℤ), δ ≠ -2 → δ ≠ 0 → δ ≠ 2 →
    Set.Finite {p : ℕ × ℕ |
      ((p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2 = δ) ∧
      IsFeasibleCoverParams p.1 r p.2}

def IsPrintedHadamardMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, H i j = 1 ∨ H i j = -1) ∧
  H * H.transpose = 1 ∧
  H.transpose * H = 1

def HasConstantDiagonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : ℝ, ∀ i : Fin n, H i i = d

def IsAntipodalPairOrdering {m n : ℕ} (X : SimpleGraph (Fin m)) (f : Fin n × Fin 2 ≃ Fin m) : Prop :=
  (∀ i : Fin n, ¬ X.Adj (f (i, 0)) (f (i, 1))) ∧
  (∀ i j : Fin n, i ≠ j →
    (X.Adj (f (i, 0)) (f (j, 0)) ∧ X.Adj (f (i, 1)) (f (j, 1)) ∧
     ¬ X.Adj (f (i, 0)) (f (j, 1)) ∧ ¬ X.Adj (f (i, 1)) (f (j, 0))) ∨
    (X.Adj (f (i, 0)) (f (j, 1)) ∧ X.Adj (f (i, 1)) (f (j, 0)) ∧
     ¬ X.Adj (f (i, 0)) (f (j, 0)) ∧ ¬ X.Adj (f (i, 1)) (f (j, 1))))

noncomputable def pairSignMatrix {m n : ℕ} (X : SimpleGraph (Fin m))
    (f : Fin n × Fin 2 ≃ Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if i = j then 0 else if X.Adj (f (i, 0)) (f (j, 0)) then 1 else -1)

def claim_16 : Prop :=
  (∀ (m n c : ℕ) (X : SimpleGraph (Fin m)) (f : Fin n × Fin 2 ≃ Fin m),
    IsDRCoverOfComplete X n 2 c →
    (n : ℤ) - 2 * (c : ℤ) - 2 = -2 →
    IsAntipodalPairOrdering X f →
    let H := pairSignMatrix X f + 1
    H.transpose = H ∧ IsPrintedHadamardMatrix H ∧ HasConstantDiagonal H) ∧
  (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ),
    H.transpose = H →
    IsPrintedHadamardMatrix H →
    HasConstantDiagonal H →
    ∃ (m : ℕ) (X : SimpleGraph (Fin m)), 2 ∣ n ∧ IsDRCoverOfComplete X n 2 (n / 2))

noncomputable def mixingMatrix {n : ℕ} (X : SimpleGraph (Fin n)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun u v => transitionMatrix X t u v * starRingEnd ℂ (transitionMatrix X t u v))

def claim_17 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ)
    (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (θ : Fin (d + 1) → ℝ) (t : ℝ),
    IsDistanceRegular X d b c →
    IsSchemeIdempotents (fun k : Fin (d + 1) => distMatrix X k.val) E P Q →
    X.adjMatrix ℂ = ∑ r : Fin (d + 1), (θ r : ℂ) • E r →
    ∀ l : Fin (d + 1),
      mixingMatrix X t * E l =
        (∑ k : Fin (d + 1), ((n : ℂ) ^ 2)⁻¹ *
          (∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k r : ℂ)) *
          (∑ j : Fin (d + 1), starRingEnd ℂ (Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ))) * (Q k j : ℂ)) *
          (P l k : ℂ)) • E l

def claim_18 : Prop :=
  ∀ (n d : ℕ) (X : SimpleGraph (Fin n)) (b c : ℕ → ℕ)
    (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (θ : Fin (d + 1) → ℝ) (t : ℝ),
    1 ≤ d →
    IsDistanceRegular X d b c →
    IsSchemeIdempotents (fun k : Fin (d + 1) => distMatrix X k.val) E P Q →
    StrictAnti θ →
    X.adjMatrix ℂ = ∑ r : Fin (d + 1), (θ r : ℂ) • E r →
    (HasPSTAt X t ↔
      ∀ l : Fin (d + 1),
        ((-1 : ℂ) ^ l.val) =
          ∑ k : Fin (d + 1), ((n : ℂ) ^ 2)⁻¹ *
            (∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k r : ℂ)) *
            (∑ j : Fin (d + 1), starRingEnd ℂ (Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ))) * (Q k j : ℂ)) *
            (P l k : ℂ))

-- ========================
-- Shared helper: exponential of finite orthogonal idempotent decomposition
-- ========================

theorem fin_idemp_exp {n d : ℕ} (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (c : Fin (d + 1) → ℂ)
    (hsum : ∑ j : Fin (d + 1), E j = 1)
    (hidem : ∀ j, E j * E j = E j)
    (horth : ∀ i j, i ≠ j → E i * E j = 0) :
    NormedSpace.exp (∑ j : Fin (d + 1), c j • E j) =
      ∑ j : Fin (d + 1), Complex.exp (c j) • E j := by
  have hpow : ∀ k : ℕ, (∑ j : Fin (d + 1), c j • E j) ^ k =
      ∑ j : Fin (d + 1), (c j ^ k) • E j := by
    intro k
    induction k with
    | zero => simp [hsum]
    | succ k ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hidem i, pow_succ]
      · intro j _ hji
        rw [Matrix.smul_mul, Matrix.mul_smul, horth i j (Ne.symm hji), smul_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  have hsmul_sum : ∀ (z : ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
      HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • M) (Complex.exp z • M) := by
    intro z M
    have h0 : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * z ^ k) (Complex.exp z) := by
      have h := NormedSpace.expSeries_div_hasSum_exp z
      rw [← Complex.exp_eq_exp_ℂ] at h
      simpa [div_eq_inv_mul] using h
    have hcont : Continuous (fun w : ℂ => w • M) := continuous_id.smul continuous_const
    let f : ℂ →+ Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun w => w • M, map_zero' := zero_smul _ _, map_add' := fun a b => add_smul a b M }
    exact h0.map f hcont
  have htot : HasSum (fun k : ℕ => ∑ j : Fin (d + 1), ((k.factorial : ℂ)⁻¹ * c j ^ k) • E j)
      (∑ j : Fin (d + 1), Complex.exp (c j) • E j) :=
    hasSum_sum fun j _ => hsmul_sum (c j) (E j)
  have hfun : (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (∑ j : Fin (d + 1), c j • E j) ^ k) =
      fun k : ℕ => ∑ j : Fin (d + 1), ((k.factorial : ℂ)⁻¹ * c j ^ k) • E j := by
    funext k
    rw [hpow k, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  rw [hfun]
  exact htot.tsum_eq

-- ========================
-- Refutation of claim_12 (Theorem 3.2 as printed with L217 k-th row)
-- ========================

theorem refute_claim_12 : ¬ claim_12 := by
  intro hclaim
  let k3A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    if k = 0 then 1 else Matrix.of (fun u v => if u = v then 0 else 1)
  let p : Fin 2 → Fin 2 → Fin 2 → ℤ := fun i j k =>
    if i = 0 then (if k = j then 1 else 0)
    else if j = 0 then (if k = i then 1 else 0)
    else if k = 0 then 2 else 1
  have hmul : ∀ i j : Fin 2, k3A i * k3A j = ∑ k : Fin 2, (p i j k : ℂ) • k3A k := by
    intro i j
    fin_cases i <;> fin_cases j <;> ext a b <;>
    · fin_cases a <;> fin_cases b <;>
        simp [k3A, p, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply] <;>
        norm_num
  have hsch : IsAssociationScheme k3A := by
    refine ⟨?_, rfl, ?_, ?_, fun i j => ⟨p i j, hmul i j⟩⟩
    · intro i a b
      fin_cases i
      · simp [k3A, Matrix.one_apply]; by_cases h : a = b <;> simp [h]
      · simp [k3A]; by_cases h : a = b <;> simp [h]
    · intro i
      fin_cases i <;> ext a b
      · simp [k3A, Matrix.one_apply, eq_comm]
      · simp [k3A, eq_comm]
    · ext a b
      simp only [Fin.sum_univ_two, Matrix.add_apply, k3A, Matrix.one_apply, Matrix.of_apply]
      by_cases h : a = b <;> simp [h]
  have hmet : IsMetricScheme k3A := by
    refine ⟨p, hmul, ?_, ?_⟩
    · intro i j k hne
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [p] at hne ⊢
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have hpp : IsPPolynomialPrinted (le_refl 1) k3A := (hclaim 3 1 (le_refl 1) k3A hsch).1.mp hmet
  obtain ⟨E, P, Q, hid, hpoly⟩ := hpp
  obtain ⟨_, hidem, horth, hsum, hne, hAP, _⟩ := hid
  obtain ⟨poly0, hdeg0, heval0⟩ := hpoly 0
  have hC : poly0 = Polynomial.C (poly0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hP00_eq_P01 : P 0 0 = P 0 1 := by
    have h0 := heval0 0
    have h1 := heval0 1
    rw [hC, Polynomial.eval_C] at h0 h1
    exact h0.trans h1.symm
  have hA0E0 : k3A 0 * E 0 = (P 0 0 : ℂ) • E 0 := by
    rw [hAP 0, Fin.sum_univ_two, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      hidem 0, horth 1 0 (by decide), smul_zero, add_zero]
  have hP00 : P 0 0 = 1 := by
    have h1 : E 0 = (P 0 0 : ℂ) • E 0 := by
      have : k3A 0 = 1 := rfl
      rw [this, one_mul] at hA0E0
      exact hA0E0
    have hsub : ((1 - P 0 0 : ℝ) : ℂ) • E 0 = 0 := by
      push_cast; rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hE
    · have : (1 - P 0 0 : ℝ) = 0 := Complex.ofReal_eq_zero.mp hc
      linarith
    · exact absurd hE (hne 0)
  have hP01 : P 0 1 = 1 := hP00_eq_P01.symm.trans hP00
  have hA1E0 : k3A 1 * E 0 = E 0 := by
    rw [hAP 1, Fin.sum_univ_two, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      hidem 0, horth 1 0 (by decide), smul_zero, add_zero, hP01]
    simp
  have hsq : k3A 1 * k3A 1 = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + k3A 1 := by
    have h := hmul 1 1
    simp only [Fin.sum_univ_two] at h
    simpa [p, k3A] using h
  have hcontra : (2 : ℂ) • E 0 = 0 := by
    have h1 : (k3A 1 * k3A 1) * E 0 = k3A 1 * (k3A 1 * E 0) := Matrix.mul_assoc _ _ _
    rw [hA1E0, hA1E0, hsq, add_mul, Matrix.smul_mul, one_mul, hA1E0] at h1
    have h2 : (2 : ℂ) • E 0 + E 0 - E 0 = E 0 - E 0 := congrArg (fun M => M - E 0) h1
    simpa using h2
  rcases smul_eq_zero.mp hcontra with h20 | hE0
  · norm_num at h20
  · exact hne 0 hE0

-- ========================
-- Proof of claim_13 (Theorem 4.3)
-- ========================

theorem finset_gcd_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ((s.gcd f : ℕ) : ℤ) = ∑ i ∈ s, c i * (f i : ℤ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨cs, hcs⟩ := ih
    let g := s.gcd f
    let ga := Nat.gcdA (f a) g
    let gb := Nat.gcdB (f a) g
    refine ⟨fun i => if i = a then ga else gb * cs i, ?_⟩
    rw [Finset.gcd_insert, Finset.sum_insert ha]
    simp only [↓reduceIte]
    have hbez : (Nat.gcd (f a) g : ℤ) = (f a : ℤ) * ga + (g : ℤ) * gb :=
      Nat.gcd_eq_gcd_ab (f a) g
    have hrest : ∑ i ∈ s, (if i = a then ga else gb * cs i) * (f i : ℤ) =
        gb * ∑ i ∈ s, cs i * (f i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      simp only [hne, ↓reduceIte]; ring
    rw [hrest, ← hcs]
    change (Nat.gcd (f a) g : ℤ) = ga * (f a : ℤ) + gb * (g : ℤ)
    linarith

theorem ord2_nat_factorization_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hdvd : a ∣ b) :
    let q := b / a
    (ord2 (a : ℤ) < ord2 (b : ℤ) ↔ Even (q : ℤ)) ∧
    (ord2 (b : ℤ) = ord2 (a : ℤ) ↔ Odd (q : ℤ)) := by
  intro q
  have hq_mul : a * q = b := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q :=
    Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hq_mul; exact hb.ne' hq_mul.symm)
  have haZ : (a : ℤ) ≠ 0 := by omega
  have hbZ : (b : ℤ) ≠ 0 := by omega
  have hfac : b.factorization 2 = a.factorization 2 + q.factorization 2 := by
    rw [← hq_mul, Nat.factorization_mul ha.ne' hq_pos.ne', Finsupp.add_apply]
  have hord_a : ord2 (a : ℤ) = (a.factorization 2 : WithTop ℕ) := by
    unfold ord2; simp [ha.ne']
  have hord_b : ord2 (b : ℤ) = (b.factorization 2 : WithTop ℕ) := by
    unfold ord2; simp [hb.ne']
  have h2dvd_iff : 2 ∣ q ↔ 0 < q.factorization 2 := by
    constructor
    · intro h2; exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hq_pos.ne' h2
    · intro hpos
      by_contra hndvd
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd] at hpos; omega
  have hlt_coe : ((a.factorization 2 : ℕ) : WithTop ℕ) < ((b.factorization 2 : ℕ) : WithTop ℕ) ↔
      a.factorization 2 < b.factorization 2 := by norm_cast
  have heq_coe : ((b.factorization 2 : ℕ) : WithTop ℕ) = ((a.factorization 2 : ℕ) : WithTop ℕ) ↔
      b.factorization 2 = a.factorization 2 := by norm_cast
  constructor
  · rw [hord_a, hord_b, hlt_coe, hfac]
    have hgt : a.factorization 2 < a.factorization 2 + q.factorization 2 ↔ 0 < q.factorization 2 := by omega
    rw [hgt, ← h2dvd_iff]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨(r : ℤ), by exact_mod_cast (by omega : q = r + r)⟩
    · rintro ⟨r, hr⟩
      have h2 : (2 : ℤ) ∣ (q : ℤ) := ⟨r, by linarith⟩
      exact Int.natCast_dvd_natCast.mp h2
  · rw [hord_a, hord_b, heq_coe, hfac]
    have heq : a.factorization 2 + q.factorization 2 = a.factorization 2 ↔ q.factorization 2 = 0 := by omega
    rw [heq]
    have h0_iff : q.factorization 2 = 0 ↔ ¬ 2 ∣ q := by
      constructor
      · intro h0 h2; have := h2dvd_iff.mp h2; omega
      · intro hnd; exact Nat.factorization_eq_zero_of_not_dvd hnd
    rw [h0_iff]
    constructor
    · intro hnd
      rcases Int.even_or_odd (q : ℤ) with ⟨r, hr⟩ | ho
      · exfalso
        have h2 : (2 : ℤ) ∣ (q : ℤ) := ⟨r, by linarith⟩
        exact hnd (Int.natCast_dvd_natCast.mp h2)
      · exact ho
    · intro ho h2
      rcases h2 with ⟨r, hr⟩
      rcases ho with ⟨s, hs⟩
      omega

theorem ord2_pst_equiv {d : ℕ} (lamZ : Fin (d + 1) → ℤ) (P : Fin (d + 1) → Prop) (t : ℝ)
    (hstrict : StrictAnti lamZ) (h0P : P 0) (hl_ex : ∃ l : Fin (d + 1), ¬ P l) :
    let α : ℕ := Finset.univ.gcd (fun j : Fin (d + 1) => (lamZ 0 - lamZ j).natAbs)
    (∃ γ : ℂ,
      (∀ j : Fin (d + 1), P j → Complex.exp (Complex.I * (t : ℂ) * (lamZ j : ℂ)) = γ) ∧
      (∀ l : Fin (d + 1), ¬ P l → Complex.exp (Complex.I * (t : ℂ) * (lamZ l : ℂ)) = -γ)) ↔
    ((∀ j : Fin (d + 1), P j → ord2 (α : ℤ) < ord2 (lamZ 0 - lamZ j)) ∧
     (∀ l : Fin (d + 1), ¬ P l → ord2 (lamZ 0 - lamZ l) = ord2 (α : ℤ)) ∧
     (∃ m : ℤ, Odd m ∧ t = (m : ℝ) * (Real.pi / (α : ℝ)))) := by
  intro α
  obtain ⟨l0, hl0⟩ := hl_ex
  have hl0_ne : l0 ≠ 0 := fun h => hl0 (h ▸ h0P)
  have hdiff_nonneg : ∀ j : Fin (d + 1), 0 ≤ lamZ 0 - lamZ j := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · have hlt : (0 : Fin (d + 1)) < j := Fin.pos_of_ne_zero hj
      have := hstrict hlt; linarith
  have hdiff_cast : ∀ j : Fin (d + 1), (((lamZ 0 - lamZ j).natAbs : ℕ) : ℤ) = lamZ 0 - lamZ j :=
    fun j => Int.natAbs_of_nonneg (hdiff_nonneg j)
  have hα_dvd : ∀ j : Fin (d + 1), α ∣ (lamZ 0 - lamZ j).natAbs :=
    fun j => Finset.gcd_dvd (Finset.mem_univ j)
  have hα_pos : 0 < α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    have hd := hα_dvd l0
    rw [hα0, zero_dvd_iff] at hd
    have hlt : (0 : Fin (d + 1)) < l0 := Fin.pos_of_ne_zero hl0_ne
    have hlt' := hstrict hlt
    have h0eq := hdiff_cast l0
    rw [hd] at h0eq
    simp only [Nat.cast_zero] at h0eq
    linarith
  have hαR_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα_pos.ne'
  constructor
  · rintro ⟨γ, hP, hN⟩
    have hγ : γ = Complex.exp (Complex.I * (t : ℂ) * (lamZ 0 : ℂ)) := (hP 0 h0P).symm
    have hP_int : ∀ j : Fin (d + 1), P j →
        ∃ k : ℤ, t * ((lamZ 0 - lamZ j : ℤ) : ℝ) = 2 * (k : ℝ) * Real.pi := by
      intro j hj
      have h1 : Complex.exp (Complex.I * ((t * ((lamZ 0 - lamZ j : ℤ) : ℝ) : ℝ) : ℂ)) = 1 := by
        have harg : Complex.I * ((t * ((lamZ 0 - lamZ j : ℤ) : ℝ) : ℝ) : ℂ) =
            Complex.I * (t : ℂ) * (lamZ 0 : ℂ) - Complex.I * (t : ℂ) * (lamZ j : ℂ) := by
          push_cast; ring
        rw [harg, Complex.exp_sub, ← hγ, hP j hj, div_self (hγ ▸ Complex.exp_ne_zero _)]
      exact (exp_I_mul_eq_one_iff _).mp h1
    have hN_int : ∀ l : Fin (d + 1), ¬ P l →
        ∃ k : ℤ, t * ((lamZ 0 - lamZ l : ℤ) : ℝ) = (2 * (k : ℝ) + 1) * Real.pi := by
      intro l hl
      have h1 : Complex.exp (Complex.I * ((t * ((lamZ 0 - lamZ l : ℤ) : ℝ) : ℝ) : ℂ)) = -1 := by
        have harg : Complex.I * ((t * ((lamZ 0 - lamZ l : ℤ) : ℝ) : ℝ) : ℂ) =
            Complex.I * (t : ℂ) * (lamZ 0 : ℂ) - Complex.I * (t : ℂ) * (lamZ l : ℂ) := by
          push_cast; ring
        rw [harg, Complex.exp_sub, ← hγ, hN l hl, div_neg, div_self (hγ ▸ Complex.exp_ne_zero _)]
      exact (exp_I_mul_eq_neg_one_iff _).mp h1
    have hall_int : ∀ j : Fin (d + 1), ∃ s : ℤ, t * ((lamZ 0 - lamZ j : ℤ) : ℝ) = (s : ℝ) * Real.pi := by
      intro j
      by_cases hj : P j
      · obtain ⟨k, hk⟩ := hP_int j hj; exact ⟨2 * k, by rw [hk]; push_cast; ring⟩
      · obtain ⟨k, hk⟩ := hN_int j hj; exact ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩
    choose s hs using hall_int
    obtain ⟨c, hc⟩ := finset_gcd_bezout Finset.univ (fun j : Fin (d + 1) => (lamZ 0 - lamZ j).natAbs)
    let m : ℤ := ∑ j : Fin (d + 1), c j * s j
    have ht_eq : t = (m : ℝ) * (Real.pi / (α : ℝ)) := by
      have h1 : t * (α : ℝ) = (m : ℝ) * Real.pi := by
        have hαC : (α : ℝ) = ∑ j : Fin (d + 1), (c j : ℝ) * ((lamZ 0 - lamZ j : ℤ) : ℝ) := by
          have hc' : (α : ℤ) = ∑ j : Fin (d + 1), c j * (lamZ 0 - lamZ j) := by
            rw [hc]; refine Finset.sum_congr rfl fun j _ => by rw [hdiff_cast j]
          exact_mod_cast hc'
        rw [hαC, Finset.mul_sum]
        have hsum : ∑ j : Fin (d + 1), t * ((c j : ℝ) * ((lamZ 0 - lamZ j : ℤ) : ℝ)) =
            ∑ j : Fin (d + 1), (c j : ℝ) * ((s j : ℝ) * Real.pi) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hs j]; ring
        rw [hsum]
        dsimp only [m]
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      field_simp [hαR_ne]
      linarith
    have hq_prod : ∀ j : Fin (d + 1),
        let q := (lamZ 0 - lamZ j).natAbs / α
        m * (q : ℤ) = s j := by
      intro j q
      have hq_mul : (α : ℤ) * (q : ℤ) = lamZ 0 - lamZ j := by
        have h := Nat.mul_div_cancel' (hα_dvd j)
        have h' : ((α * q : ℕ) : ℤ) = ((lamZ 0 - lamZ j).natAbs : ℤ) := by exact_mod_cast h
        rw [hdiff_cast j] at h'; push_cast at h'; exact h'
      have hR : ((m * (q : ℤ) : ℤ) : ℝ) * Real.pi = (s j : ℝ) * Real.pi := by
        rw [← hs j, ht_eq]
        have hqR : ((lamZ 0 - lamZ j : ℤ) : ℝ) = (α : ℝ) * (q : ℝ) := by exact_mod_cast hq_mul.symm
        rw [hqR]; push_cast; field_simp [hαR_ne]
      exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hR)
    have hm_odd : Odd m := by
      obtain ⟨k0, hk0⟩ := hN_int l0 hl0
      have hs0 : s l0 = 2 * k0 + 1 := by
        have h1 : (s l0 : ℝ) * Real.pi = ((2 * k0 + 1 : ℤ) : ℝ) * Real.pi := by
          rw [← hs l0, hk0]; push_cast; ring
        exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
      have hmq := hq_prod l0
      rw [hs0] at hmq
      rcases Int.even_or_odd m with ⟨r, hr⟩ | ho
      · exfalso
        have : 2 * (r * (((lamZ 0 - lamZ l0).natAbs / α : ℕ) : ℤ)) = 2 * k0 + 1 := by
          rw [← hmq, hr]; ring
        omega
      · exact ho
    refine ⟨?_, ?_, ⟨m, hm_odd, ht_eq⟩⟩
    · intro j hj
      by_cases h0 : lamZ 0 - lamZ j = 0
      · rw [h0]
        have hαZ : (α : ℤ) ≠ 0 := by omega
        unfold ord2
        simp only [hαZ, ↓reduceIte]
        exact WithTop.coe_lt_top _
      · have hpos : 0 < (lamZ 0 - lamZ j).natAbs := Int.natAbs_pos.mpr h0
        have heq_abs : ord2 (lamZ 0 - lamZ j) = ord2 ((lamZ 0 - lamZ j).natAbs : ℤ) := by
          rw [hdiff_cast j]
        rw [heq_abs, (ord2_nat_factorization_pos hα_pos hpos (hα_dvd j)).1]
        obtain ⟨kj, hkj⟩ := hP_int j hj
        have hsj : s j = 2 * kj := by
          have h1 : (s j : ℝ) * Real.pi = ((2 * kj : ℤ) : ℝ) * Real.pi := by
            rw [← hs j, hkj]; push_cast; ring
          exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
        have hmq := hq_prod j
        dsimp only at hmq
        rw [hsj] at hmq
        rcases Int.even_or_odd (((lamZ 0 - lamZ j).natAbs / α : ℕ) : ℤ) with hev | ⟨r, hr⟩
        · exact hev
        · exfalso
          rcases hm_odd with ⟨u, hu⟩
          rw [hu, hr] at hmq
          have : 2 * (2 * u * r + u + r) + 1 = 2 * kj := by linarith
          omega
    · intro l hl
      have hl_ne : l ≠ 0 := fun h => hl (h ▸ h0P)
      have hpos : 0 < (lamZ 0 - lamZ l).natAbs := by
        have hlt := hstrict (Fin.pos_of_ne_zero hl_ne)
        have := hdiff_cast l; omega
      have heq_abs : ord2 (lamZ 0 - lamZ l) = ord2 ((lamZ 0 - lamZ l).natAbs : ℤ) := by
        rw [hdiff_cast l]
      rw [heq_abs, (ord2_nat_factorization_pos hα_pos hpos (hα_dvd l)).2]
      obtain ⟨kl, hkl⟩ := hN_int l hl
      have hsl : s l = 2 * kl + 1 := by
        have h1 : (s l : ℝ) * Real.pi = ((2 * kl + 1 : ℤ) : ℝ) * Real.pi := by
          rw [← hs l, hkl]; push_cast; ring
        exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
      have hmq := hq_prod l
      rw [hsl] at hmq
      rcases Int.even_or_odd (((lamZ 0 - lamZ l).natAbs / α : ℕ) : ℤ) with ⟨r, hr⟩ | ho
      · exfalso
        have : 2 * (m * r) = 2 * kl + 1 := by rw [← hmq, hr]; ring
        omega
      · exact ho
  · rintro ⟨hP_ord, hN_ord, ⟨m, hm_odd, ht_eq⟩⟩
    let γ : ℂ := Complex.exp (Complex.I * (t : ℂ) * (lamZ 0 : ℂ))
    refine ⟨γ, ?_, ?_⟩
    · intro j hj
      by_cases h0 : lamZ 0 - lamZ j = 0
      · have heq : lamZ j = lamZ 0 := by omega
        rw [heq]
      · have hpos : 0 < (lamZ 0 - lamZ j).natAbs := Int.natAbs_pos.mpr h0
        have hord := hP_ord j hj
        rw [← hdiff_cast j] at hord
        have hev : Even (((lamZ 0 - lamZ j).natAbs / α : ℕ) : ℤ) :=
          (ord2_nat_factorization_pos hα_pos hpos (hα_dvd j)).1.mp hord
        rcases hev with ⟨r, hr⟩
        have hq_mul : (α : ℤ) * (2 * r) = lamZ 0 - lamZ j := by
          have h := Nat.mul_div_cancel' (hα_dvd j)
          have h' : ((α : ℤ) * (((lamZ 0 - lamZ j).natAbs / α : ℕ) : ℤ)) = lamZ 0 - lamZ j := by
            rw [← hdiff_cast j]; exact_mod_cast h
          rw [hr] at h'; linarith
        have h1 : Complex.exp (Complex.I * ((t * ((lamZ 0 - lamZ j : ℤ) : ℝ) : ℝ) : ℂ)) = 1 := by
          rw [exp_I_mul_eq_one_iff]
          refine ⟨m * r, ?_⟩
          rw [ht_eq]
          have hR : ((lamZ 0 - lamZ j : ℤ) : ℝ) = (α : ℝ) * (2 * (r : ℝ)) := by exact_mod_cast hq_mul.symm
          rw [hR]; push_cast; field_simp [hαR_ne]
        have harg : Complex.I * (t : ℂ) * (lamZ j : ℂ) =
            Complex.I * (t : ℂ) * (lamZ 0 : ℂ) -
            Complex.I * ((t * ((lamZ 0 - lamZ j : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [harg, Complex.exp_sub, h1, div_one]
    · intro l hl
      have hl_ne : l ≠ 0 := fun h => hl (h ▸ h0P)
      have hpos : 0 < (lamZ 0 - lamZ l).natAbs := by
        have hlt := hstrict (Fin.pos_of_ne_zero hl_ne)
        have := hdiff_cast l; omega
      have hord := hN_ord l hl
      rw [← hdiff_cast l] at hord
      set q : ℕ := (lamZ 0 - lamZ l).natAbs / α
      have hodd_q : Odd (q : ℤ) :=
        (ord2_nat_factorization_pos hα_pos hpos (hα_dvd l)).2.mp hord
      obtain ⟨k, hk⟩ := Odd.mul hm_odd hodd_q
      have hq_mul : (α : ℤ) * (q : ℤ) = lamZ 0 - lamZ l := by
        have h : α * q = (lamZ 0 - lamZ l).natAbs := Nat.mul_div_cancel' (hα_dvd l)
        rw [← hdiff_cast l]; exact_mod_cast h
      have h1 : Complex.exp (Complex.I * ((t * ((lamZ 0 - lamZ l : ℤ) : ℝ) : ℝ) : ℂ)) = -1 := by
        rw [exp_I_mul_eq_neg_one_iff]
        refine ⟨k, ?_⟩
        rw [ht_eq]
        have hR : ((lamZ 0 - lamZ l : ℤ) : ℝ) = (α : ℝ) * (q : ℝ) := by
          rw [← hq_mul]; push_cast; rfl
        have hkR : (m : ℝ) * (q : ℝ) = 2 * (k : ℝ) + 1 := by
          have := congrArg (Int.cast (R := ℝ)) hk
          simpa using this
        rw [hR]
        calc (m : ℝ) * (Real.pi / (α : ℝ)) * ((α : ℝ) * (q : ℝ))
            = ((m : ℝ) * (q : ℝ)) * Real.pi := by field_simp [hαR_ne]
          _ = (2 * (k : ℝ) + 1) * Real.pi := by rw [hkR]
      have harg : Complex.I * (t : ℂ) * (lamZ l : ℂ) =
          Complex.I * (t : ℂ) * (lamZ 0 : ℂ) -
          Complex.I * ((t * ((lamZ 0 - lamZ l : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_sub, h1, div_neg, div_one]

theorem prove_claim_13 : claim_13 := by
  intro n d X A E P Q lam u v t hid hstrict hA_spec
  obtain ⟨hsch, hidem, horth, hsum, hne, hAP, hEQ⟩ := hid
  have hbel : BelongsToScheme X A := by
    refine ⟨hsch, fun i => ∑ j : Fin (d + 1), (lam j : ℂ) * ((n : ℂ)⁻¹ * (Q i j : ℂ)), ?_⟩
    rw [hA_spec]
    calc ∑ j : Fin (d + 1), (lam j : ℂ) • E j
        = ∑ j : Fin (d + 1), (lam j : ℂ) • (((n : ℂ)⁻¹) • ∑ i : Fin (d + 1), (Q i j : ℂ) • A i) :=
          Finset.sum_congr rfl fun j _ => by rw [hEQ j]
      _ = ∑ j : Fin (d + 1), ∑ i : Fin (d + 1), ((lam j : ℂ) * ((n : ℂ)⁻¹ * (Q i j : ℂ))) • A i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; ring_nf
      _ = ∑ i : Fin (d + 1), (∑ j : Fin (d + 1), (lam j : ℂ) * ((n : ℂ)⁻¹ * (Q i j : ℂ))) • A i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
  have hU_exp : transitionMatrixOn X t =
      ∑ j : Fin (d + 1), Complex.exp (Complex.I * (t : ℂ) * (lam j : ℂ)) • E j := by
    unfold transitionMatrixOn
    have hM : (Complex.I * (t : ℂ)) • X.adjMatrix ℂ =
        ∑ j : Fin (d + 1), (Complex.I * (t : ℂ) * (lam j : ℂ)) • E j := by
      rw [hA_spec, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
    rw [hM]
    exact fin_idemp_exp E (fun j => Complex.I * (t : ℂ) * (lam j : ℂ)) hsum hidem horth
  have hAE : ∀ j : Fin (d + 1), X.adjMatrix ℂ * E j = (lam j : ℂ) • E j := by
    intro j
    rw [hA_spec, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, hidem j]
    · intro i _ hij; rw [Matrix.smul_mul, horth i j hij, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAkE : ∀ (k j : Fin (d + 1)), A k * E j = (P j k : ℂ) • E j := by
    intro k j
    rw [hAP k, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, hidem j]
    · intro i _ hij; rw [Matrix.smul_mul, horth i j hij, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT_pm : ∀ (k : Fin (d + 1)), IsFixedPointFreeInvolutionMatrix (A k) →
      ∀ j : Fin (d + 1), A k * E j = E j ∨ A k * E j = -E j := by
    intro k ⟨σ, _, hinv, hAk⟩ j
    have hsq : A k * A k = 1 := by
      ext a b
      simp only [Matrix.mul_apply, hAk, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ a)]
      · simp [hinv a]
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : ((P j k : ℂ) ^ 2 - 1) • E j = 0 := by
      have h2 : A k * (A k * E j) = E j := by rw [← Matrix.mul_assoc, hsq, one_mul]
      rw [hAkE k j, Matrix.mul_smul, hAkE k j, smul_smul, ← sq] at h2
      rw [sub_smul, one_smul, h2, sub_self]
    rcases smul_eq_zero.mp h1 with hc | hE0
    · have hsq1 : (P j k : ℂ) ^ 2 = 1 := sub_eq_zero.mp hc
      rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
      · left; rw [hAkE k j, hpos, one_smul]
      · right; rw [hAkE k j, hneg, neg_one_smul]
    · exact absurd hE0 (hne j)
  -- Show 0 ∈ I_T^+ for any fixed-point-free involution class A k
  have h0_plus : ∀ (k : Fin (d + 1)), IsFixedPointFreeInvolutionMatrix (A k) → A k * E 0 = E 0 := by
    intro k hT
    obtain ⟨σ, hfp, hinv, hAk⟩ := hT
    -- X has constant degree r
    let r : ℝ := ∑ y : Fin n, X.adjMatrix ℝ u y
    have hconst_row : ∀ x : Fin n, ∑ y : Fin n, X.adjMatrix ℂ x y = (r : ℂ) := by
      obtain ⟨_, coeffs, hX⟩ := hbel
      have hsame : ∀ x : Fin n, ∑ y : Fin n, X.adjMatrix ℂ x y = ∑ y : Fin n, X.adjMatrix ℂ u y := by
        intro x
        rw [hX]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        calc ∑ y : Fin n, ∑ m : Fin (d + 1), coeffs m * A m x y
            = ∑ m : Fin (d + 1), ∑ y : Fin n, coeffs m * A m x y := Finset.sum_comm
          _ = ∑ m : Fin (d + 1), coeffs m * ∑ y : Fin n, A m x y :=
              Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
          _ = ∑ m : Fin (d + 1), coeffs m * ∑ y : Fin n, A m u y :=
              Finset.sum_congr rfl fun m _ => by rw [scheme_const_row_sum hsch m x u]
          _ = ∑ m : Fin (d + 1), ∑ y : Fin n, coeffs m * A m u y :=
              Finset.sum_congr rfl fun m _ => Finset.mul_sum ..
          _ = ∑ y : Fin n, ∑ m : Fin (d + 1), coeffs m * A m u y := Finset.sum_comm
      intro x
      rw [hsame x]
      dsimp only [r]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases ha : X.Adj u y <;> simp [SimpleGraph.adjMatrix_apply, ha]
    have hA1 : (X.adjMatrix ℂ).mulVec (fun _ => (1 : ℂ)) = (r : ℂ) • (fun _ => (1 : ℂ)) := by
      ext x
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
      exact hconst_row x
    -- Every lam j satisfies |lam j| ≤ r
    have hlam_le_r : ∀ j : Fin (d + 1), lam j ≤ r := by
      intro j
      have hex : ∃ a b : Fin n, E j a b ≠ 0 := by
        by_contra hall; push Not at hall; apply hne j; ext a b; exact hall a b
      obtain ⟨a, b, hab⟩ := hex
      let w : Fin n → ℂ := fun x => E j x b
      obtain ⟨x0, _, hx0_max⟩ := Finset.exists_max_image Finset.univ (fun x : Fin n => ‖w x‖) ⟨a, Finset.mem_univ a⟩
      have hw0 : 0 < ‖w x0‖ := lt_of_lt_of_le (norm_pos_iff.mpr hab) (hx0_max a (Finset.mem_univ a))
      have hAw : (X.adjMatrix ℂ).mulVec w = (lam j : ℂ) • w := by
        ext x
        have h := congrFun (congrFun (hAE j) x) b
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, w] using h
      have hnorm : ‖(lam j : ℂ)‖ * ‖w x0‖ ≤ r * ‖w x0‖ := by
        have h1 : ‖(lam j : ℂ)‖ * ‖w x0‖ = ‖∑ y : Fin n, X.adjMatrix ℂ x0 y * w y‖ := by
          have hx := congrFun hAw x0
          simpa [Matrix.mulVec, dotProduct, norm_mul] using congrArg norm hx.symm
        rw [h1]
        have hle1 : ‖∑ y : Fin n, X.adjMatrix ℂ x0 y * w y‖ ≤
            ∑ y : Fin n, ‖X.adjMatrix ℂ x0 y‖ * ‖w y‖ := by
          calc ‖∑ y : Fin n, X.adjMatrix ℂ x0 y * w y‖
              ≤ ∑ y : Fin n, ‖X.adjMatrix ℂ x0 y * w y‖ := norm_sum_le _ _
            _ = ∑ y : Fin n, ‖X.adjMatrix ℂ x0 y‖ * ‖w y‖ :=
                Finset.sum_congr rfl fun y _ => norm_mul _ _
        have hle2 : ∑ y : Fin n, ‖X.adjMatrix ℂ x0 y‖ * ‖w y‖ ≤
            ∑ y : Fin n, X.adjMatrix ℝ x0 y * ‖w x0‖ := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hA_eq : ‖X.adjMatrix ℂ x0 y‖ = X.adjMatrix ℝ x0 y := by
            by_cases ha : X.Adj x0 y <;> simp [SimpleGraph.adjMatrix_apply, ha]
          rw [hA_eq]
          have hnn : 0 ≤ X.adjMatrix ℝ x0 y := by
            by_cases ha : X.Adj x0 y <;> simp [SimpleGraph.adjMatrix_apply, ha]
          exact mul_le_mul_of_nonneg_left (hx0_max y (Finset.mem_univ y)) hnn
        have hr_eq : ∑ y : Fin n, X.adjMatrix ℝ x0 y = r := by
          have hC := hconst_row x0
          have hC' : ((∑ y : Fin n, X.adjMatrix ℝ x0 y : ℝ) : ℂ) = (r : ℂ) := by
            rw [← hC]; push_cast
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases ha : X.Adj x0 y <;> simp [SimpleGraph.adjMatrix_apply, ha]
          exact Complex.ofReal_injective hC'
        calc ‖∑ y : Fin n, X.adjMatrix ℂ x0 y * w y‖
            ≤ ∑ y : Fin n, ‖X.adjMatrix ℂ x0 y‖ * ‖w y‖ := hle1
          _ ≤ ∑ y : Fin n, X.adjMatrix ℝ x0 y * ‖w x0‖ := hle2
          _ = (∑ y : Fin n, X.adjMatrix ℝ x0 y) * ‖w x0‖ := (Finset.sum_mul ..).symm
          _ = r * ‖w x0‖ := by rw [hr_eq]
      have habs : |lam j| ≤ r := by
        have h1 : |lam j| * ‖w x0‖ ≤ r * ‖w x0‖ := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
        exact le_of_mul_le_mul_right h1 hw0
      exact le_trans (le_abs_self _) habs
    -- r is one of the lam j, so r = lam 0
    have hEj1 : ∀ j : Fin (d + 1), (lam j : ℂ) • ((E j).mulVec (fun _ => (1 : ℂ))) =
        (r : ℂ) • ((E j).mulVec (fun _ => (1 : ℂ))) := by
      intro j
      have hcomm : E j * X.adjMatrix ℂ = (lam j : ℂ) • E j := by
        rw [hA_spec, Finset.mul_sum, Finset.sum_eq_single j]
        · rw [Matrix.mul_smul, hidem j]
        · intro i _ hij; rw [Matrix.mul_smul, horth j i (Ne.symm hij), smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc (lam j : ℂ) • ((E j).mulVec (fun _ => (1 : ℂ)))
          = ((lam j : ℂ) • E j).mulVec (fun _ => (1 : ℂ)) := (Matrix.smul_mulVec ..).symm
        _ = (E j * X.adjMatrix ℂ).mulVec (fun _ => (1 : ℂ)) := by rw [hcomm]
        _ = (E j).mulVec ((X.adjMatrix ℂ).mulVec (fun _ => (1 : ℂ))) := (Matrix.mulVec_mulVec ..).symm
        _ = (E j).mulVec ((r : ℂ) • (fun _ => (1 : ℂ))) := by rw [hA1]
        _ = (r : ℂ) • ((E j).mulVec (fun _ => (1 : ℂ))) := Matrix.mulVec_smul ..
    have hex_j : ∃ j : Fin (d + 1), (E j).mulVec (fun _ => (1 : ℂ)) ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : (fun _ : Fin n => (1 : ℂ)) = 0 := by
        calc (fun _ : Fin n => (1 : ℂ))
            = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec (fun _ => (1 : ℂ)) := (Matrix.one_mulVec _).symm
          _ = (∑ j : Fin (d + 1), E j).mulVec (fun _ => (1 : ℂ)) := by rw [hsum]
          _ = ∑ j : Fin (d + 1), (E j).mulVec (fun _ => (1 : ℂ)) := by
              ext x
              simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, mul_one]
              exact Finset.sum_comm
          _ = 0 := Finset.sum_eq_zero fun j _ => hall j
      exact one_ne_zero (congrFun h1 u)
    obtain ⟨j0, hj0⟩ := hex_j
    have hr_eq_lam0 : r = lam 0 := by
      have hlamj0 : lam j0 = r := by
        have hsub : ((lam j0 - r : ℝ) : ℂ) • ((E j0).mulVec (fun _ => (1 : ℂ))) = 0 := by
          push_cast; rw [sub_smul, hEj1 j0, sub_self]
        rcases smul_eq_zero.mp hsub with hc | hv
        · linarith [Complex.ofReal_eq_zero.mp hc]
        · exact absurd hv hj0
      have hle1 : lam 0 ≤ r := hlam_le_r 0
      have hle2 : r ≤ lam 0 := by
        rw [← hlamj0]
        by_cases hj : j0 = 0
        · rw [hj]
        · exact le_of_lt (hstrict (Fin.pos_of_ne_zero hj))
      linarith
    have hE0_one : (E 0).mulVec (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := by
      have hother : ∀ j : Fin (d + 1), j ≠ 0 → (E j).mulVec (fun _ => (1 : ℂ)) = 0 := by
        intro j hj
        have hsub : ((lam j - lam 0 : ℝ) : ℂ) • ((E j).mulVec (fun _ => (1 : ℂ))) = 0 := by
          push_cast; rw [sub_smul, ← hr_eq_lam0, hEj1 j, sub_self]
        rcases smul_eq_zero.mp hsub with hc | hv
        · exfalso
          have hlt := hstrict (Fin.pos_of_ne_zero hj)
          linarith [Complex.ofReal_eq_zero.mp hc]
        · exact hv
      calc (E 0).mulVec (fun _ => (1 : ℂ))
          = ∑ j : Fin (d + 1), (E j).mulVec (fun _ => (1 : ℂ)) := by
            rw [Finset.sum_eq_single 0]
            · intro j _ hj; exact hother j hj
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (∑ j : Fin (d + 1), E j).mulVec (fun _ => (1 : ℂ)) := by
            ext x
            simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, mul_one]
            exact Finset.sum_comm
        _ = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec (fun _ => (1 : ℂ)) := by rw [hsum]
        _ = fun _ => (1 : ℂ) := Matrix.one_mulVec _
    have hT_one : (A k).mulVec (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := by
      ext x
      simp only [Matrix.mulVec, dotProduct, hAk, mul_one]
      rw [Finset.sum_eq_single (σ x)]
      · simp
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    rcases hT_pm k ⟨σ, hfp, hinv, hAk⟩ 0 with hpos | hneg
    · exact hpos
    · exfalso
      have h1 : (A k * E 0).mulVec (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := by
        rw [← Matrix.mulVec_mulVec, hE0_one, hT_one]
      rw [hneg, Matrix.neg_mulVec, hE0_one] at h1
      have hu := congrFun h1 u
      simp only [Pi.neg_apply] at hu
      norm_num at hu
  have hl_minus : ∀ (k : Fin (d + 1)), IsFixedPointFreeInvolutionMatrix (A k) →
      ∃ l : Fin (d + 1), A k * E l ≠ E l := by
    intro k ⟨σ, hfp, _, hAk⟩
    by_contra hall
    push Not at hall
    have hAk1 : A k = 1 := by
      calc A k = A k * 1 := (mul_one _).symm
        _ = A k * ∑ j : Fin (d + 1), E j := by rw [hsum]
        _ = ∑ j : Fin (d + 1), A k * E j := Finset.mul_sum ..
        _ = ∑ j : Fin (d + 1), E j := Finset.sum_congr rfl fun j _ => hall j
        _ = 1 := hsum
    have huu := congrFun (congrFun hAk1 u) u
    rw [hAk u u] at huu
    simp [hfp u] at huu
  constructor
  · -- (→)
    rintro ⟨huv, γ, hpst⟩
    have hlam_int : ∀ j : Fin (d + 1), ∃ z : ℤ, (lam j : ℂ) = (z : ℂ) := by
      intro j
      have heig : Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) (lam j : ℂ) := by
        rw [Module.End.hasEigenvalue_iff]
        intro hbot
        have hex : ∃ a b : Fin n, E j a b ≠ 0 := by
          by_contra hall; push Not at hall; apply hne j; ext a b; exact hall a b
        obtain ⟨a, b, hab⟩ := hex
        let w : Fin n → ℂ := fun x => E j x b
        have hw_mem : w ∈ Module.End.eigenspace (Matrix.toLin' (X.adjMatrix ℂ)) (lam j : ℂ) := by
          rw [Module.End.mem_eigenspace_iff]
          ext x
          have h := congrFun (congrFun (hAE j) x) b
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, w] using h
        rw [hbot] at hw_mem
        exact hab (congrFun hw_mem a)
      exact prove_claim_5 n d X A hbel ⟨t, ⟨u, v, huv, γ, hpst⟩⟩ (lam j : ℂ) heig
    choose lamZ hlamZ_C using hlam_int
    have hlamZ : ∀ j : Fin (d + 1), (lamZ j : ℝ) = lam j := fun j =>
      Complex.ofReal_injective (hlamZ_C j).symm
    -- Use pst_gives_involution_class on HasPSTAt X t
    obtain ⟨k0, γ', hAk0_inv, hU_eq, hγ'_ne⟩ :=
      pst_gives_involution_class hbel ⟨u, v, huv, γ, hpst⟩
    have hU_eq' : transitionMatrixOn X t = γ' • A k0 := hU_eq
    have hAk0_uv : A k0 u v = 1 := by
      have hv := congrFun hpst v
      rw [hU_eq'] at hv
      simp only [Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply] at hv
      have hγ_ne : γ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hpst
        have hunit := (transitionMatrix_unitary X t).1
        have h1 : (transitionMatrix X t).conjTranspose.mulVec ((transitionMatrix X t).mulVec (Pi.single u 1)) =
            Pi.single u 1 := by rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
        change (transitionMatrix X t).mulVec (Pi.single u 1) = 0 at hpst
        rw [hpst, Matrix.mulVec_zero] at h1
        exact (zero_ne_one (α := ℂ)) (by simpa using congrFun h1 u)
      have hsymm : A k0 u v = A k0 v u := by
        have := congrFun (congrFun (hsch.2.2.1 k0) v) u
        simpa [Matrix.transpose_apply] using this
      rw [hsymm]
      rcases hsch.1 k0 v u with h0 | h1
      · rw [h0, mul_zero] at hv; exact absurd hv.symm hγ_ne
      · exact h1
    have h0_in := h0_plus k0 hAk0_inv
    have hl_in := hl_minus k0 hAk0_inv
    have hstrictZ : StrictAnti lamZ := by
      intro i j hij
      have hR := hstrict hij
      rw [← hlamZ i, ← hlamZ j] at hR
      exact_mod_cast hR
    have hspec_match :
        (∀ j : Fin (d + 1), A k0 * E j = E j →
          Complex.exp (Complex.I * (t : ℂ) * (lamZ j : ℂ)) = γ') ∧
        (∀ l : Fin (d + 1), A k0 * E l ≠ E l →
          Complex.exp (Complex.I * (t : ℂ) * (lamZ l : ℂ)) = -γ') := by
      have hmulE : ∀ j : Fin (d + 1),
          Complex.exp (Complex.I * (t : ℂ) * (lam j : ℂ)) • E j = γ' • (A k0 * E j) := by
        intro j
        have h := congrArg (fun M => M * E j) (hU_exp.symm.trans hU_eq')
        rw [Finset.sum_mul, Finset.sum_eq_single j] at h
        · rw [Matrix.smul_mul, hidem j, Matrix.smul_mul] at h; exact h
        · intro i _ hij; rw [Matrix.smul_mul, horth i j hij, smul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      constructor
      · intro j hj
        have h := hmulE j
        rw [hj, hlamZ_C j] at h
        have hsub : (Complex.exp (Complex.I * (t : ℂ) * (lamZ j : ℂ)) - γ') • E j = 0 := by
          rw [sub_smul, h, sub_self]
        rcases smul_eq_zero.mp hsub with hc | hE0
        · exact sub_eq_zero.mp hc
        · exact absurd hE0 (hne j)
      · intro l hl
        have hneg : A k0 * E l = -E l := (hT_pm k0 hAk0_inv l).resolve_left hl
        have h := hmulE l
        rw [hneg, smul_neg, ← neg_smul, hlamZ_C l] at h
        have hsub : (Complex.exp (Complex.I * (t : ℂ) * (lamZ l : ℂ)) - (-γ')) • E l = 0 := by
          rw [sub_smul, h, sub_self]
        rcases smul_eq_zero.mp hsub with hc | hE0
        · exact sub_eq_zero.mp hc
        · exact absurd hE0 (hne l)
    have hiff := ord2_pst_equiv lamZ (fun j => A k0 * E j = E j) t hstrictZ h0_in hl_in
    obtain ⟨h1, h2, h3⟩ := hiff.mp ⟨γ', hspec_match⟩
    exact ⟨k0, hAk0_uv, hAk0_inv, lamZ, hlamZ, h1, h2, h3⟩
  · -- (←)
    rintro ⟨k0, hAk0_uv, hAk0_inv, lamZ, hlamZ, h1, h2, h3⟩
    have h0_in := h0_plus k0 hAk0_inv
    have hl_in := hl_minus k0 hAk0_inv
    have hstrictZ : StrictAnti lamZ := by
      intro i j hij
      have hR := hstrict hij
      rw [← hlamZ i, ← hlamZ j] at hR
      exact_mod_cast hR
    have hiff := ord2_pst_equiv lamZ (fun j => A k0 * E j = E j) t hstrictZ h0_in hl_in
    obtain ⟨γ, hP, hN⟩ := hiff.mpr ⟨h1, h2, h3⟩
    have hU_eq : transitionMatrixOn X t = γ • A k0 := by
      rw [hU_exp]
      calc ∑ j : Fin (d + 1), Complex.exp (Complex.I * (t : ℂ) * (lam j : ℂ)) • E j
          = ∑ j : Fin (d + 1), γ • (A k0 * E j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← hlamZ j, Complex.ofReal_intCast]
            by_cases hj : A k0 * E j = E j
            · rw [hj, hP j hj]
            · have hneg : A k0 * E j = -E j := (hT_pm k0 hAk0_inv j).resolve_left hj
              rw [hneg, hN j hj, smul_neg, neg_smul]
        _ = γ • ∑ j : Fin (d + 1), A k0 * E j := (Finset.smul_sum ..).symm
        _ = γ • (A k0 * ∑ j : Fin (d + 1), E j) := by rw [← Finset.mul_sum]
        _ = γ • A k0 := by rw [hsum, mul_one]
    obtain ⟨σ, hfp, hinv, hAk0⟩ := hAk0_inv
    have hσu : σ u = v := by
      rw [hAk0 u v] at hAk0_uv
      by_contra hne'
      simp [hne'] at hAk0_uv
    refine ⟨by rw [← hσu]; exact (hfp u).symm, γ, ?_⟩
    rw [hU_eq]
    ext x
    simp only [Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, hAk0]
    have hsym : (σ x = u) ↔ (x = v) := by
      constructor
      · intro h; rw [← hσu, ← h, hinv x]
      · rintro rfl; rw [← hσu, hinv u]
    have hσv : σ v = u := by rw [← hσu, hinv u]
    by_cases hx : x = v
    · simp [hx, hσv]
    · simp [hx, mt hsym.mp hx]

-- ========================
-- Proof of claim_15 (Theorem 5.2, Godsil-Hensel Theorem 3.6)
-- ========================

theorem prove_claim_15 : claim_15 := by
  intro r δ hδm2 hδ0 hδ2
  let M : ℕ := (((r : ℤ) - 1) * δ * (δ ^ 2 - 4)).natAbs
  let B : ℕ := M ^ 2 + 1
  have hsub : {p : ℕ × ℕ | ((p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2 = δ) ∧
      IsFeasibleCoverParams p.1 r p.2} ⊆
      ((Finset.range (B + 1) ×ˢ Finset.range (B + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨n, c⟩ ⟨hδ_eq, hr2, hc1, hrc_lt, mρ, mσ, hm_sum, htr⟩
    dsimp only at hδ_eq hr2 hc1 hrc_lt hm_sum htr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    have hn3 : 3 ≤ n := by
      have h1 : 1 ≤ r - 1 := by omega
      have h2 : 1 * 1 ≤ (r - 1) * c := Nat.mul_le_mul h1 hc1
      simp only [one_mul] at h2
      omega
    have hc_le_n : c ≤ n := by
      have h1 : 1 ≤ r - 1 := by omega
      have h2 : 1 * c ≤ (r - 1) * c := Nat.mul_le_mul_right c h1
      simp only [one_mul] at h2
      omega
    have hδR : (n : ℝ) - (r : ℝ) * (c : ℝ) - 2 = (δ : ℝ) := by exact_mod_cast hδ_eq
    rw [hδR] at htr
    let ΔZ : ℤ := δ ^ 2 + 4 * ((n : ℤ) - 1)
    have hΔZ_pos : 0 < ΔZ := by dsimp only [ΔZ]; nlinarith
    let Δ : ℕ := ΔZ.toNat
    have hΔ_cast : (Δ : ℤ) = ΔZ := Int.toNat_of_nonneg (le_of_lt hΔZ_pos)
    have hΔR : (δ : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) = (Δ : ℝ) := by
      have : ((Δ : ℤ) : ℝ) = (ΔZ : ℝ) := by exact_mod_cast hΔ_cast
      push_cast [ΔZ] at this; linarith
    rw [hΔR] at htr
    let k : ℤ := (mσ : ℤ) - (mρ : ℤ)
    have hk_sqrt : (k : ℝ) * Real.sqrt (Δ : ℝ) = (((r : ℤ) - 1) * (n : ℤ) * δ : ℝ) := by
      have hmR : (mρ : ℝ) + (mσ : ℝ) = ((r : ℝ) - 1) * (n : ℝ) := by
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub (by omega)
        have h : ((mρ + mσ : ℕ) : ℝ) = (((r - 1) * n : ℕ) : ℝ) := by exact_mod_cast hm_sum
        push_cast at h; rw [hr1] at h; linarith
      dsimp only [k]; push_cast
      linear_combination -2 * htr + (δ : ℝ) * hmR
    have hsqR : ((k ^ 2 * (Δ : ℤ) : ℤ) : ℝ) = ((((r : ℤ) - 1) * (n : ℤ) * δ) ^ 2 : ℝ) := by
      have hsq := congrArg (fun x : ℝ => x ^ 2) hk_sqrt
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)] at hsq
      push_cast; exact hsq
    have hsqZ : k ^ 2 * (Δ : ℤ) = (((r : ℤ) - 1) * (n : ℤ) * δ) ^ 2 := by exact_mod_cast hsqR
    have hsqN : k.natAbs ^ 2 * Δ = (((r : ℤ) - 1) * (n : ℤ) * δ).natAbs ^ 2 := by
      have h := congrArg Int.natAbs hsqZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hrnd_ne : ((r : ℤ) - 1) * (n : ℤ) * δ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by omega) (by omega)) hδ0
    have hk_ne : k.natAbs ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), zero_mul] at hsqN
      have h1 : (((r : ℤ) - 1) * (n : ℤ) * δ).natAbs = 0 := by
        have hsq0 : (((r : ℤ) - 1) * (n : ℤ) * δ).natAbs * (((r : ℤ) - 1) * (n : ℤ) * δ).natAbs = 0 := by
          simpa [sq] using hsqN.symm
        rcases mul_eq_zero.mp hsq0 with h | h <;> exact h
      exact hrnd_ne (Int.natAbs_eq_zero.mp h1)
    have hdvd_sq : k.natAbs ^ 2 ∣ (((r : ℤ) - 1) * (n : ℤ) * δ).natAbs ^ 2 := ⟨Δ, hsqN.symm⟩
    have hdvd_k : k.natAbs ∣ (((r : ℤ) - 1) * (n : ℤ) * δ).natAbs :=
      (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd_sq
    obtain ⟨s, hs⟩ := hdvd_k
    have hΔ_eq : Δ = s ^ 2 := by
      rw [hs, mul_pow] at hsqN
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hk_ne) 2) hsqN
    have hs_dvd_Z : (s : ℤ) ∣ ((r : ℤ) - 1) * (n : ℤ) * δ := by
      have : s ∣ (((r : ℤ) - 1) * (n : ℤ) * δ).natAbs := ⟨k.natAbs, by rw [hs, mul_comm]⟩
      exact Int.natCast_dvd.mpr this
    have hs_dvd_4 : (s : ℤ) ∣ ((r : ℤ) - 1) * (4 * (n : ℤ)) * δ := by
      obtain ⟨q, hq⟩ := hs_dvd_Z
      exact ⟨4 * q, by linarith⟩
    have h4n : 4 * (n : ℤ) = (s : ℤ) ^ 2 - δ ^ 2 + 4 := by
      have h1 : (s : ℤ) ^ 2 = ΔZ := by rw [← hΔ_cast, hΔ_eq]; push_cast; rfl
      dsimp only [ΔZ] at h1; linarith
    have hs_dvd_M : (s : ℤ) ∣ ((r : ℤ) - 1) * δ * (δ ^ 2 - 4) := by
      rw [h4n] at hs_dvd_4
      obtain ⟨q, hq⟩ := hs_dvd_4
      refine ⟨((r : ℤ) - 1) * (s : ℤ) * δ - q, ?_⟩
      linarith
    have hs_dvd_MN : s ∣ M := Int.natCast_dvd.mp hs_dvd_M
    have hM_pos : 0 < M := by
      apply Int.natAbs_pos.mpr
      have hδ2_ne : δ ^ 2 - 4 ≠ 0 := by
        intro h0
        have : (δ - 2) * (δ + 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hδ2 (by linarith)
        · exact hδm2 (by linarith)
      exact mul_ne_zero (mul_ne_zero (by omega) hδ0) hδ2_ne
    have hs_le : s ≤ M := Nat.le_of_dvd hM_pos hs_dvd_MN
    have hn_le : n ≤ B := by
      have h1 : 4 * ((n : ℤ) - 1) ≤ (s : ℤ) ^ 2 := by
        have h2 : (s : ℤ) ^ 2 = ΔZ := by rw [← hΔ_cast, hΔ_eq]; push_cast; rfl
        dsimp only [ΔZ] at h2
        nlinarith
      have h2 : (s : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by
        have hsZ : (s : ℤ) ≤ (M : ℤ) := by exact_mod_cast hs_le
        nlinarith
      have h3 : (n : ℤ) ≤ (B : ℤ) := by dsimp only [B]; push_cast; linarith
      exact_mod_cast h3
    exact ⟨by omega, by omega⟩
  exact (Finset.finite_toSet _).subset hsub

-- ========================
-- Refutation of claim_16 (Theorem 5.5 as printed)
-- ========================

theorem refute_claim_16 : ¬ claim_16 := by
  intro hclaim
  have hconv := hclaim.2 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.transpose_one
    ⟨fun i j => by left; fin_cases i; fin_cases j; simp,
     by simp, by simp⟩
    ⟨1, fun i => by fin_cases i; simp⟩
  obtain ⟨_, _, h2dvd, _⟩ := hconv
  omega

-- ========================
-- Proof of claim_17 (Lemma 7.1)
-- ========================

theorem prove_claim_17 : claim_17 := by
  intro n d X b c E P Q θ t hdrg hid hA_spec l
  obtain ⟨hsch, hidem, horth, hsum, _, hAP, hEQ⟩ := hid
  let A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ := fun k => distMatrix X k.val
  have hU_exp : transitionMatrix X t =
      ∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) • E r := by
    unfold transitionMatrix
    have hM : (Complex.I * (t : ℂ)) • X.adjMatrix ℂ =
        ∑ r : Fin (d + 1), (Complex.I * (θ r : ℂ) * (t : ℂ)) • E r := by
      rw [hA_spec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul]; congr 1; ring
    rw [hM]
    exact fin_idemp_exp E (fun r => Complex.I * (θ r : ℂ) * (t : ℂ)) hsum hidem horth
  have hU_in_A : transitionMatrix X t =
      ∑ k : Fin (d + 1),
        (((n : ℂ)⁻¹) * ∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k r : ℂ)) •
        A k := by
    rw [hU_exp]
    calc ∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) • E r
        = ∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) •
            (((n : ℂ)⁻¹) • ∑ k : Fin (d + 1), (Q k r : ℂ) • A k) :=
          Finset.sum_congr rfl fun r _ => by rw [hEQ r]
      _ = ∑ r : Fin (d + 1), ∑ k : Fin (d + 1),
            (((n : ℂ)⁻¹) * (Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k r : ℂ))) • A k := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [smul_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]; congr 1; ring
      _ = ∑ k : Fin (d + 1),
            (((n : ℂ)⁻¹) * ∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k r : ℂ)) •
            A k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_smul]
  have hM_in_A : mixingMatrix X t =
      ∑ k : Fin (d + 1),
        (((n : ℂ) ^ 2)⁻¹ *
          (∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k r : ℂ)) *
          (∑ j : Fin (d + 1), starRingEnd ℂ (Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ))) * (Q k j : ℂ))) •
        A k := by
    ext u v
    obtain ⟨k0, hk0, hk0_uniq⟩ := scheme_disjoint_support hsch u v
    change A k0 u v = 1 at hk0
    have hAk_zero : ∀ k : Fin (d + 1), k ≠ k0 → A k u v = 0 := by
      intro k hk
      rcases hsch.1 k u v with h0 | h1
      · exact h0
      · exact absurd (hk0_uniq k h1) hk
    have hUuv : transitionMatrix X t u v =
        ((n : ℂ)⁻¹) * ∑ r : Fin (d + 1), Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k0 r : ℂ) := by
      rw [hU_in_A]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k0]
      · rw [hk0, mul_one]
      · intro k _ hk; rw [hAk_zero k hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hUuv_conj : starRingEnd ℂ (transitionMatrix X t u v) =
        ((n : ℂ)⁻¹) *
          ∑ j : Fin (d + 1), starRingEnd ℂ (Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ))) * (Q k0 j : ℂ) := by
      rw [hUuv, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal]
    simp only [mixingMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k0]
    · rw [hk0, mul_one, hUuv_conj, hUuv]
      rw [sq, mul_inv]
      ring
    · intro k _ hk; rw [hAk_zero k hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hM_in_A, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hAE_l : A k * E l = (P l k : ℂ) • E l := by
    have hAPk : A k = ∑ m : Fin (d + 1), (P m k : ℂ) • E m := hAP k
    rw [hAPk, Finset.sum_mul, Finset.sum_eq_single l]
    · rw [Matrix.smul_mul, hidem l]
    · intro m _ hml; rw [Matrix.smul_mul, horth m l hml, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.smul_mul, hAE_l, smul_smul]

end Audit.A3528
