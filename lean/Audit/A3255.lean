import Mathlib

set_option autoImplicit false

namespace Audit.A3255

open scoped BigOperators

/-! ### Shared graph definitions and double-counting lemmas -/

def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) : ℕ :=
  (S.filter (fun u => G.Adj v u)).card

def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def edgesIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)

def IsMatching {V : Type*} (M : SimpleGraph V) : Prop :=
  ∀ u v w : V, M.Adj u v → M.Adj u w → v = w

def IsGraphDecomp {V : Type*} {m : ℕ} (G : SimpleGraph V) (M : Fin m → SimpleGraph V) : Prop :=
  (∀ i, M i ≤ G) ∧
  (∀ u v, G.Adj u v ↔ ∃ i, (M i).Adj u v) ∧
  (∀ i j u v, (M i).Adj u v → (M j).Adj u v → i = j)

noncomputable def bipDensity {A B : Type*} [DecidableEq A] [DecidableEq B]
    (adj : A → B → Prop) [DecidableRel adj] (A' : Finset A) (B' : Finset B) : ℝ :=
  (((A' ×ˢ B').filter (fun p => adj p.1 p.2)).card : ℝ) / ((A'.card : ℝ) * (B'.card : ℝ))

def IsBipSuperRegular {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (adj : A → B → Prop) [DecidableRel adj] (η d : ℝ) : Prop :=
  (∀ (A' : Finset A) (B' : Finset B),
    η * (Fintype.card A : ℝ) ≤ (A'.card : ℝ) →
    η * (Fintype.card B : ℝ) ≤ (B'.card : ℝ) →
    |bipDensity adj A' B' - bipDensity adj Finset.univ Finset.univ| < η) ∧
  (∀ a : A,
    (d - η) * (Fintype.card B : ℝ) ≤ ((Finset.univ.filter (fun b => adj a b)).card : ℝ) ∧
    ((Finset.univ.filter (fun b => adj a b)).card : ℝ) ≤ (d + η) * (Fintype.card B : ℝ)) ∧
  (∀ b : B,
    (d - η) * (Fintype.card A : ℝ) ≤ ((Finset.univ.filter (fun a => adj a b)).card : ℝ) ∧
    ((Finset.univ.filter (fun a => adj a b)).card : ℝ) ≤ (d + η) * (Fintype.card A : ℝ))

def IsFourPartition {V : Type*} [Fintype V] [DecidableEq V]
    (A A0 B B0 : Finset V) : Prop :=
  Disjoint A A0 ∧ Disjoint A B ∧ Disjoint A B0 ∧
  Disjoint A0 B ∧ Disjoint A0 B0 ∧ Disjoint B B0 ∧
  A ∪ A0 ∪ B ∪ B0 = Finset.univ

def IsBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (A A0 B B0 : Finset V) (D : ℤ) : Prop :=
  ((edgesIn H (A0 ∪ A)).card : ℝ) - ((edgesIn H (B0 ∪ B)).card : ℝ) =
    (((A0 ∪ A).card : ℝ) - ((B0 ∪ B).card : ℝ)) * (D : ℝ) / 2 ∧
  ∀ v ∈ A0 ∪ B0, (H.degree v : ℤ) = D

def IsPreFramework {V : Type*} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (A A0 B B0 : Finset V) (ε ε' : ℝ) (K : ℕ) (D : ℤ) : Prop :=
  G ≤ F ∧
  IsFourPartition A A0 B B0 ∧
  IsBalanced G A A0 B B0 D ∧
  ((edgesIn G (A0 ∪ A)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
  ((edgesIn G (B0 ∪ B)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
  A.card = B.card ∧ K ∣ A.card ∧
  ((A0.card + B0.card : ℕ) : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
  (∀ v ∈ A, (degIn F v (A0 ∪ A) : ℝ) ≤ ε' * (Fintype.card V : ℝ)) ∧
  (∀ v ∈ B, (degIn F v (B0 ∪ B) : ℝ) ≤ ε' * (Fintype.card V : ℝ))

lemma crossEdges_eq_sum_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    crossEdges G S T = ∑ u ∈ S, degIn G u T := by
  unfold crossEdges degIn
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]

lemma crossEdges_eq_sum_right {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    crossEdges G S T = ∑ v ∈ T, degIn G v S := by
  unfold crossEdges degIn
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => by simp [G.adj_comm]

lemma crossEdges_comm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  rw [crossEdges_eq_sum_left, crossEdges_eq_sum_right]

lemma degIn_union {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {S T : Finset V} (hST : Disjoint S T) :
    degIn G v (S ∪ T) = degIn G v S + degIn G v T := by
  unfold degIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hST

lemma degIn_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    degIn G v Finset.univ = G.degree v := by
  unfold degIn
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]

lemma degIn_add_compl {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    degIn G v S + degIn Gᶜ v S = S.card - 1 := by
  classical
  have h1 : S.filter (fun u => G.Adj v u) = (S.erase v).filter (fun u => G.Adj v u) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hu, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩, fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩⟩
  have h2 : S.filter (fun u => Gᶜ.Adj v u) = (S.erase v).filter (fun u => ¬ G.Adj v u) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro ⟨hu, hne, hna⟩; exact ⟨⟨hne.symm, hu⟩, hna⟩
    · rintro ⟨⟨hne, hu⟩, hna⟩; exact ⟨hu, hne.symm, hna⟩
  unfold degIn
  rw [h1, h2, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]

lemma sum_degIn_eq_twice_edgesIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, degIn G v S = 2 * (edgesIn G S).card := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  have hhs := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : S, H.degree v = ∑ v ∈ S, degIn G v S := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← H.card_neighborFinset_eq_degree]
    unfold degIn
    refine Finset.card_bij (fun (u : S) _ => u.1) ?_ ?_ ?_
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_filter.mpr ⟨u.2, hu⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, huS⟩, by simp [SimpleGraph.mem_neighborFinset, H, hadj], rfl⟩
  have hedge : H.edgeFinset.card = (edgesIn G S).card := by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      unfold edgesIn
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨?_, ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact he
      · intro u hu
        rw [Sym2.mem_map] at hu
        obtain ⟨x, _, rfl⟩ := hu
        exact x.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      unfold edgesIn at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ S := he.2 a (Sym2.mem_mk_left a b)
        have hb : b ∈ S := he.2 b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact he.1
  rw [← hdeg, hhs, hedge]

lemma edgesIn_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * ((edgesIn G S).card + (edgesIn Gᶜ S).card) = S.card * (S.card - 1) := by
  classical
  rw [mul_add, ← sum_degIn_eq_twice_edgesIn G S, ← sum_degIn_eq_twice_edgesIn Gᶜ S,
    ← Finset.sum_add_distrib]
  calc ∑ v ∈ S, (degIn G v S + degIn Gᶜ v S)
      = ∑ _v ∈ S, (S.card - 1) := Finset.sum_congr rfl fun v hv => degIn_add_compl G hv
    _ = S.card * (S.card - 1) := by simp [Finset.sum_const]

lemma sum_deg_eq_twice_edgesIn_add_crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (hdisj : Disjoint S T) (huniv : S ∪ T = Finset.univ) :
    ∑ v ∈ S, G.degree v = 2 * (edgesIn G S).card + crossEdges G S T := by
  have hdeg : ∀ v ∈ S, G.degree v = degIn G v S + degIn G v T := fun v _ => by
    rw [← degIn_univ G v, ← huniv, degIn_union G v hdisj]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib,
    sum_degIn_eq_twice_edgesIn, crossEdges_eq_sum_left]

lemma degIn_sub {V : Type*} [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G \ H).Adj] [DecidableRel (G ⊓ H).Adj]
    (v : V) (S : Finset V) :
    degIn (G \ H) v S + degIn (G ⊓ H) v S = degIn G v S := by
  unfold degIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter,
      SimpleGraph.sdiff_adj, SimpleGraph.inf_adj]
    tauto
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_filter, SimpleGraph.sdiff_adj, SimpleGraph.inf_adj] at h1 h2
    exact h1.2.2 h2.2.2

lemma edgesIn_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G \ H).Adj] [DecidableRel (G ⊓ H).Adj] (S : Finset V) :
    (edgesIn (G \ H) S).card + (edgesIn (G ⊓ H) S).card = (edgesIn G S).card := by
  have h2 := sum_degIn_eq_twice_edgesIn (G \ H) S
  have h3 := sum_degIn_eq_twice_edgesIn (G ⊓ H) S
  have h4 := sum_degIn_eq_twice_edgesIn G S
  have hsum : ∑ v ∈ S, degIn (G \ H) v S + ∑ v ∈ S, degIn (G ⊓ H) v S = ∑ v ∈ S, degIn G v S := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => degIn_sub v S
  omega

lemma degree_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G \ H).Adj] [DecidableRel (G ⊓ H).Adj] (v : V) :
    (G \ H).degree v + (G ⊓ H).degree v = G.degree v := by
  rw [← degIn_univ, ← degIn_univ, ← degIn_univ]
  exact degIn_sub v Finset.univ

lemma card_fin_lt (r m : ℕ) (hm : m ≤ r) :
    (Finset.univ.filter (fun j : Fin r => j.val < m)).card = m := by
  conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin r) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro k _; exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩, by simp [k.isLt], by ext; rfl⟩

lemma card_fin_le (r m : ℕ) (hm : m < r) :
    (Finset.univ.filter (fun j : Fin r => j.val ≤ m)).card = m + 1 := by
  have h : Finset.univ.filter (fun j : Fin r => j.val ≤ m) =
      Finset.univ.filter (fun j : Fin r => j.val < m + 1) := by
    ext j; simp
  rw [h]; exact card_fin_lt r (m + 1) hm

lemma card_fin_ge (r m : ℕ) (hm : m ≤ r) :
    (Finset.univ.filter (fun j : Fin r => m ≤ j.val)).card = r - m := by
  have h1 := card_fin_lt r m hm
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (fun j : Fin r => j.val < m)
  have heq : Finset.univ.filter (fun j : Fin r => m ≤ j.val) =
      Finset.univ.filter (fun j : Fin r => ¬ j.val < m) := by ext j; simp [not_lt]
  rw [heq]; rw [Finset.card_univ, Fintype.card_fin, h1] at h2; omega

lemma card_fin_Ico (r a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) :
    (Finset.univ.filter (fun j : Fin r => a ≤ j.val ∧ j.val < b)).card = b - a := by
  rw [← Fintype.card_fin (b - a), ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin r) hj =>
      (⟨j.val - a, by have h := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (b - a))) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ h₁ j₂ h₂ h
    have ha1 := (Finset.mem_filter.mp h₁).2.1
    have ha2 := (Finset.mem_filter.mp h₂).2.1
    have hv : j₁.val - a = j₂.val - a := by simpa using congr_arg Fin.val h
    exact Fin.ext (by omega)
  · intro k _
    refine ⟨⟨a + k.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · ext; dsimp; omega

lemma mod_add_eq_ite {x k m : ℕ} (hx : x < m) (hk : k < m) :
    (x + k) % m = if x + k < m then x + k else x + k - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma card_edgeFinset_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; convert rfl

/-! ### Claim 1: Proposition 1.3.1 (bestposs) -/

def claim_1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let Dstar : ℕ := n / 2 - 1
    let d : ℕ := if Odd Dstar ∧ Odd n then Dstar - 1 else Dstar
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), ¬ G.Connected ∧ G.IsRegularOfDegree d

theorem prove_claim_1 : claim_1 := by
  intro n hn
  dsimp only
  classical
  have hdisconn_split : ∀ (a : ℕ), 0 < a → a < n → ∀ (G : SimpleGraph (Fin n)),
      (∀ u v : Fin n, G.Adj u v → (u.val < a ↔ v.val < a)) → ¬ G.Connected := by
    intro a ha0 han G hsplit hconn
    have hreach := hconn ⟨0, by omega⟩ ⟨a, han⟩
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {u v : Fin n} (w : G.Walk u v), u.val < a → v.val < a := by
      intro u v w
      induction w with
      | nil => exact id
      | cons hadj _ ih => intro hu; exact ih ((hsplit _ _ hadj).mp hu)
    have hlt := hstay p ha0
    exact lt_irrefl a hlt
  by_cases hpar : n % 2 = 0
  · have hnotodd : ¬ Odd n := by rw [Nat.not_odd_iff_even]; exact Nat.even_iff.mpr hpar
    rw [if_neg (fun (h : Odd (n / 2 - 1) ∧ Odd n) => hnotodd h.2)]
    let k : ℕ := n / 2
    have hk : 2 * k = n := by omega
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v => u ≠ v ∧ ((u.val < k ∧ v.val < k) ∨ (k ≤ u.val ∧ k ≤ v.val))
        symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)
          (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩)⟩⟩
        loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩ }
    letI : DecidableRel G.Adj := Classical.decRel _
    refine ⟨G, inferInstance, hdisconn_split k (by omega) (by omega) G ?_, ?_⟩
    · intro u v ⟨_, h⟩
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨fun _ => hb, fun _ => ha⟩
      · exact ⟨fun hu => by omega, fun hv => by omega⟩
    · intro v
      rw [← G.card_neighborFinset_eq_degree]
      by_cases hv : v.val < k
      · have hset : G.neighborFinset v = (Finset.univ.filter (fun u : Fin n => u.val < k)).erase v := by
          ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and, G]
          constructor
          · rintro ⟨hne, ⟨_, hu⟩ | ⟨hge, _⟩⟩
            · exact ⟨hne.symm, hu⟩
            · omega
          · rintro ⟨hne, hu⟩; exact ⟨hne.symm, Or.inl ⟨hv, hu⟩⟩
        rw [hset, Finset.card_erase_of_mem (by simp [hv]), card_fin_lt n k (by omega)]
      · have hvge : k ≤ v.val := Nat.le_of_not_lt hv
        have hset : G.neighborFinset v = (Finset.univ.filter (fun u : Fin n => k ≤ u.val)).erase v := by
          ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and, G]
          constructor
          · rintro ⟨hne, ⟨hlt, _⟩ | ⟨_, hu⟩⟩
            · omega
            · exact ⟨hne.symm, hu⟩
          · rintro ⟨hne, hu⟩; exact ⟨hne.symm, Or.inr ⟨hvge, hu⟩⟩
        rw [hset, Finset.card_erase_of_mem (by simp [hvge]), card_fin_ge n k (by omega)]
        omega
  · by_cases hmod4 : n % 4 = 3
    · have hDeven : ¬ Odd (n / 2 - 1) := by
        rw [Nat.not_odd_iff_even, Nat.even_iff]; omega
      rw [if_neg (fun (h : Odd (n / 2 - 1) ∧ Odd n) => hDeven h.1)]
      let a : ℕ := n / 2
      let m : ℕ := a + 1
      have hmn : a + m = n := by omega
      have hmeven : m % 2 = 0 := by omega
      let halfm : ℕ := m / 2
      have h2h : 2 * halfm = m := by omega
      have hhm_lt : halfm < m := by omega
      let G : SimpleGraph (Fin n) :=
        { Adj := fun u v => u ≠ v ∧
            ((u.val < a ∧ v.val < a) ∨
             (a ≤ u.val ∧ a ≤ v.val ∧ (u.val - a + halfm) % m ≠ v.val - a))
          symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
            (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h2, h1, by
              intro heq; apply h3
              have h1' : u.val - a < m := by omega
              have h2' : v.val - a < m := by omega
              rw [mod_add_eq_ite h2' hhm_lt] at heq
              rw [mod_add_eq_ite h1' hhm_lt]
              split_ifs at heq ⊢ <;> omega⟩)⟩⟩
          loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩ }
      letI : DecidableRel G.Adj := Classical.decRel _
      refine ⟨G, inferInstance, hdisconn_split a (by omega) (by omega) G ?_, ?_⟩
      · intro u v ⟨_, h⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact ⟨fun hu => by omega, fun hv => by omega⟩
      · intro v
        rw [← G.card_neighborFinset_eq_degree]
        by_cases hv : v.val < a
        · have hset : G.neighborFinset v = (Finset.univ.filter (fun u : Fin n => u.val < a)).erase v := by
            ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, G]
            constructor
            · rintro ⟨hne, ⟨_, hu⟩ | ⟨hge, _, _⟩⟩
              · exact ⟨hne.symm, hu⟩
              · omega
            · rintro ⟨hne, hu⟩; exact ⟨hne.symm, Or.inl ⟨hv, hu⟩⟩
          rw [hset, Finset.card_erase_of_mem (by simp [hv]), card_fin_lt n a (by omega)]
        · have hvge : a ≤ v.val := Nat.le_of_not_lt hv
          have hvlt : v.val - a < m := by omega
          let partner : Fin n := ⟨a + (v.val - a + halfm) % m, by
            have : (v.val - a + halfm) % m < m := Nat.mod_lt _ (by omega)
            omega⟩
          have hne_p : partner ≠ v := by
            intro heq
            have hval : a + (v.val - a + halfm) % m = v.val := congr_arg Fin.val heq
            rw [mod_add_eq_ite hvlt hhm_lt] at hval
            split_ifs at hval <;> omega
          have hset : G.neighborFinset v =
              ((Finset.univ.filter (fun u : Fin n => a ≤ u.val)).erase v).erase partner := by
            ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, G]
            constructor
            · rintro ⟨hne, ⟨hlt, _⟩ | ⟨_, hu, hnp⟩⟩
              · omega
              · refine ⟨?_, hne.symm, hu⟩
                intro hup; apply hnp
                have hval : u.val = a + (v.val - a + halfm) % m := congr_arg Fin.val hup
                omega
            · rintro ⟨hup, hne, hu⟩
              refine ⟨hne.symm, Or.inr ⟨hvge, hu, ?_⟩⟩
              intro heq; apply hup
              exact Fin.ext (by dsimp [partner]; omega)
          have hp_mem : partner ∈ (Finset.univ.filter (fun u : Fin n => a ≤ u.val)).erase v := by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hne_p, by dsimp [partner]; omega⟩
          rw [hset, Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (by simp [hvge]),
            card_fin_ge n a (by omega)]
          omega
    · have hmod4_1 : n % 4 = 1 := by omega
      have hboth : Odd (n / 2 - 1) ∧ Odd n := by
        constructor <;> rw [Nat.odd_iff] <;> omega
      rw [if_pos hboth]
      let a : ℕ := n / 2 - 1
      let m : ℕ := n / 2 + 2
      have hmn : a + m = n := by omega
      have hmeven : m % 2 = 0 := by omega
      have hmge6 : 6 ≤ m := by omega
      let halfm : ℕ := m / 2
      have h2h : 2 * halfm = m := by omega
      have hhm_lt : halfm < m := by omega
      let G : SimpleGraph (Fin n) :=
        { Adj := fun u v => u ≠ v ∧
            ((u.val < a ∧ v.val < a) ∨
             (a ≤ u.val ∧ a ≤ v.val ∧
              (u.val - a + 1) % m ≠ v.val - a ∧
              (v.val - a + 1) % m ≠ u.val - a ∧
              (u.val - a + halfm) % m ≠ v.val - a))
          symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
            (fun ⟨h1, h2, h3, h4, h5⟩ => Or.inr ⟨h2, h1, h4, h3, by
              intro heq; apply h5
              have h1' : u.val - a < m := by omega
              have h2' : v.val - a < m := by omega
              rw [mod_add_eq_ite h2' hhm_lt] at heq
              rw [mod_add_eq_ite h1' hhm_lt]
              split_ifs at heq ⊢ <;> omega⟩)⟩⟩
          loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩ }
      letI : DecidableRel G.Adj := Classical.decRel _
      refine ⟨G, inferInstance, hdisconn_split a (by omega) (by omega) G ?_, ?_⟩
      · intro u v ⟨_, h⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, _, _, _⟩
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact ⟨fun hu => by omega, fun hv => by omega⟩
      · intro v
        rw [← G.card_neighborFinset_eq_degree]
        by_cases hv : v.val < a
        · have hset : G.neighborFinset v = (Finset.univ.filter (fun u : Fin n => u.val < a)).erase v := by
            ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, G]
            constructor
            · rintro ⟨hne, ⟨_, hu⟩ | ⟨hge, _, _, _, _⟩⟩
              · exact ⟨hne.symm, hu⟩
              · omega
            · rintro ⟨hne, hu⟩; exact ⟨hne.symm, Or.inl ⟨hv, hu⟩⟩
          rw [hset, Finset.card_erase_of_mem (by simp [hv]), card_fin_lt n a (by omega)]
        · have hvge : a ≤ v.val := Nat.le_of_not_lt hv
          have hvlt : v.val - a < m := by omega
          let p1 : Fin n := ⟨a + (v.val - a + 1) % m, by
            have := Nat.mod_lt (v.val - a + 1) (by omega : 0 < m); omega⟩
          let p2 : Fin n := ⟨a + (v.val - a + (m - 1)) % m, by
            have := Nat.mod_lt (v.val - a + (m - 1)) (by omega : 0 < m); omega⟩
          let p3 : Fin n := ⟨a + (v.val - a + halfm) % m, by
            have := Nat.mod_lt (v.val - a + halfm) (by omega : 0 < m); omega⟩
          have hp1_val : p1.val = a + if v.val - a + 1 < m then v.val - a + 1 else v.val - a + 1 - m :=
            congr_arg (a + ·) (mod_add_eq_ite hvlt (by omega))
          have hp2_val : p2.val = a + if v.val - a + (m - 1) < m then v.val - a + (m - 1) else v.val - a + (m - 1) - m :=
            congr_arg (a + ·) (mod_add_eq_ite hvlt (by omega))
          have hp3_val : p3.val = a + if v.val - a + halfm < m then v.val - a + halfm else v.val - a + halfm - m :=
            congr_arg (a + ·) (mod_add_eq_ite hvlt hhm_lt)
          have hp1_ne_v : p1 ≠ v := by intro h; have := congr_arg Fin.val h; rw [hp1_val] at this; split_ifs at this <;> omega
          have hp2_ne_v : p2 ≠ v := by intro h; have := congr_arg Fin.val h; rw [hp2_val] at this; split_ifs at this <;> omega
          have hp3_ne_v : p3 ≠ v := by intro h; have := congr_arg Fin.val h; rw [hp3_val] at this; split_ifs at this <;> omega
          have hp2_ne_p1 : p2 ≠ p1 := by intro h; have := congr_arg Fin.val h; rw [hp1_val, hp2_val] at this; split_ifs at this <;> omega
          have hp3_ne_p1 : p3 ≠ p1 := by intro h; have := congr_arg Fin.val h; rw [hp1_val, hp3_val] at this; split_ifs at this <;> omega
          have hp3_ne_p2 : p3 ≠ p2 := by intro h; have := congr_arg Fin.val h; rw [hp2_val, hp3_val] at this; split_ifs at this <;> omega
          have hset : G.neighborFinset v =
              ((((Finset.univ.filter (fun u : Fin n => a ≤ u.val)).erase v).erase p1).erase p2).erase p3 := by
            ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, G]
            constructor
            · rintro ⟨hne, ⟨hlt, _⟩ | ⟨_, hu, h1, h2, h3⟩⟩
              · omega
              · have hult : u.val - a < m := by omega
                refine ⟨?_, ?_, ?_, hne.symm, hu⟩
                · intro h; apply h3; have := congr_arg Fin.val h; dsimp [p3] at this; omega
                · intro h; apply h2
                  have hval := congr_arg Fin.val h; rw [hp2_val] at hval
                  rw [mod_add_eq_ite hult (by omega)]
                  split_ifs at hval ⊢ <;> omega
                · intro h; apply h1; have := congr_arg Fin.val h; dsimp [p1] at this; omega
            · rintro ⟨hu3, hu2, hu1, hne, hu⟩
              have hult : u.val - a < m := by omega
              refine ⟨hne.symm, Or.inr ⟨hvge, hu, ?_, ?_, ?_⟩⟩
              · intro heq; apply hu1; exact Fin.ext (by dsimp [p1]; omega)
              · intro heq; apply hu2
                rw [mod_add_eq_ite hult (by omega)] at heq
                exact Fin.ext (by rw [hp2_val]; split_ifs at heq ⊢ <;> omega)
              · intro heq; apply hu3; exact Fin.ext (by dsimp [p3]; omega)
          have hmem1 : p1 ∈ (Finset.univ.filter (fun u : Fin n => a ≤ u.val)).erase v := by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp1_ne_v, by dsimp [p1]; omega⟩
          have hmem2 : p2 ∈ ((Finset.univ.filter (fun u : Fin n => a ≤ u.val)).erase v).erase p1 := by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp2_ne_p1, hp2_ne_v, by dsimp [p2]; omega⟩
          have hmem3 : p3 ∈ (((Finset.univ.filter (fun u : Fin n => a ≤ u.val)).erase v).erase p1).erase p2 := by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp3_ne_p2, hp3_ne_p1, hp3_ne_v, by dsimp [p3]; omega⟩
          rw [hset, Finset.card_erase_of_mem hmem3, Finset.card_erase_of_mem hmem2,
            Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (by simp [hvge]),
            card_fin_ge n a (by omega)]
          omega

/-! ### Claim 2: Fact 1.4.3 (simplefact) -/

def claim_2 : Prop :=
  ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (n : ℕ), Fintype.card A = n → Fintype.card B = n →
    ∀ (ε : ℝ), 0 < ε →
    ∀ (adj : A → B → Prop) [DecidableRel adj],
      (∀ a : A, (1 - ε) * (n : ℝ) ≤ ((Finset.univ.filter (fun b => adj a b)).card : ℝ)) →
      (∀ b : B, (1 - ε) * (n : ℝ) ≤ ((Finset.univ.filter (fun a => adj a b)).card : ℝ)) →
      IsBipSuperRegular adj (Real.sqrt ε) 1

theorem prove_claim_2 : claim_2 := by
  intro A B _ _ _ _ n hA hB ε hε adj _ hda hdb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
    haveI : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
    refine ⟨fun A' B' _ _ => ?_, fun a => isEmptyElim a, fun b => isEmptyElim b⟩
    have hA' : A' = Finset.univ := Subsingleton.elim _ _
    have hB' : B' = Finset.univ := Subsingleton.elim _ _
    rw [hA', hB', sub_self, abs_zero]
    exact Real.sqrt_pos.mpr hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hdeg_le_a : ∀ a : A, ((Finset.univ.filter (fun b => adj a b)).card : ℝ) ≤ (n : ℝ) := fun a => by
    have : (Finset.univ.filter (fun b => adj a b)).card ≤ Fintype.card B :=
      Finset.card_le_univ _
    rw [hB] at this; exact_mod_cast this
  have hdeg_le_b : ∀ b : B, ((Finset.univ.filter (fun a => adj a b)).card : ℝ) ≤ (n : ℝ) := fun b => by
    have : (Finset.univ.filter (fun a => adj a b)).card ≤ Fintype.card A :=
      Finset.card_le_univ _
    rw [hA] at this; exact_mod_cast this
  have hdeg_ge : ∀ (x : ℝ), 0 ≤ x → (1 - ε) * (n : ℝ) ≤ x → (1 - Real.sqrt ε) * (n : ℝ) ≤ x := by
    intro x hx h1
    by_cases hε1 : ε ≤ 1
    · have hle : ε ≤ Real.sqrt ε := by
        have hsqle : Real.sqrt ε ≤ 1 := by
          rw [Real.sqrt_le_one]; exact hε1
        nlinarith
      nlinarith
    · push_neg at hε1
      have hgt : 1 < Real.sqrt ε := by
        rw [Real.lt_sqrt zero_le_one]; linarith
      nlinarith
  refine ⟨?_, fun a => ⟨?_, ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · intro A' B' hA' hB'
    rw [hA] at hA'; rw [hB] at hB'
    by_cases hε1 : 1 < ε
    · have hgt : 1 < Real.sqrt ε := by rw [Real.lt_sqrt zero_le_one]; linarith
      have hAle : (A'.card : ℝ) ≤ (n : ℝ) := by
        have := Finset.card_le_univ A'; rw [hA] at this; exact_mod_cast this
      nlinarith
    · push_neg at hε1
      by_cases hεeq : ε = 1
      · subst hεeq
        simp only [Real.sqrt_one, one_mul] at hA' hB' ⊢
        have hAeq : A' = Finset.univ := Finset.eq_univ_of_card A' (by
          have h1 := Finset.card_le_univ A'
          have h2 : n ≤ A'.card := by exact_mod_cast hA'
          omega)
        have hBeq : B' = Finset.univ := Finset.eq_univ_of_card B' (by
          have h1 := Finset.card_le_univ B'
          have h2 : n ≤ B'.card := by exact_mod_cast hB'
          omega)
        rw [hAeq, hBeq, sub_self, abs_zero]; exact zero_lt_one
      · have hεlt : ε < 1 := lt_of_le_of_ne hε1 hεeq
        have hε_lt_sq : ε < Real.sqrt ε := by
          have hsqlt : Real.sqrt ε < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hεlt
          nlinarith
        have hA'pos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (mul_pos hsq_pos hn_pos) hA'
        have hB'pos : (0 : ℝ) < (B'.card : ℝ) := lt_of_lt_of_le (mul_pos hsq_pos hn_pos) hB'
        have hd_le1 : ∀ (S : Finset A) (T : Finset B), bipDensity adj S T ≤ 1 := fun S T => by
          unfold bipDensity
          by_cases hST : (S.card : ℝ) * (T.card : ℝ) = 0
          · rw [hST, div_zero]; exact zero_le_one
          · have hpos : 0 < (S.card : ℝ) * (T.card : ℝ) :=
              lt_of_le_of_ne (by positivity) (Ne.symm hST)
            rw [div_le_one hpos]
            have hle : ((S ×ˢ T).filter (fun p => adj p.1 p.2)).card ≤ (S ×ˢ T).card :=
              Finset.card_filter_le _ _
            rw [Finset.card_product] at hle
            exact_mod_cast hle
        have hmiss_eq : ∀ (S : Finset A) (T : Finset B),
            (((S ×ˢ T).filter (fun p => adj p.1 p.2)).card : ℝ) +
            (((S ×ˢ T).filter (fun p => ¬ adj p.1 p.2)).card : ℝ) = (S.card : ℝ) * (T.card : ℝ) := by
          intro S T
          have h := Finset.card_filter_add_card_filter_not (s := S ×ˢ T) (fun p => adj p.1 p.2)
          rw [Finset.card_product] at h
          exact_mod_cast h
        have hmiss_bd : ∀ (S : Finset A) (T : Finset B),
            (((S ×ˢ T).filter (fun p => ¬ adj p.1 p.2)).card : ℝ) ≤ ε * (n : ℝ) * (S.card : ℝ) := by
          intro S T
          have hle : ((S ×ˢ T).filter (fun p => ¬ adj p.1 p.2)).card ≤
              ((S ×ˢ (Finset.univ : Finset B)).filter (fun p => ¬ adj p.1 p.2)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.product_subset_product (Finset.Subset.refl S) (Finset.subset_univ T)))
          have hsum : ((S ×ˢ (Finset.univ : Finset B)).filter (fun p => ¬ adj p.1 p.2)).card =
              ∑ a ∈ S, ((Finset.univ : Finset B).filter (fun b => ¬ adj a b)).card := by
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
          have hle_r : (((S ×ˢ T).filter (fun p => ¬ adj p.1 p.2)).card : ℝ) ≤
              ∑ a ∈ S, (((Finset.univ : Finset B).filter (fun b => ¬ adj a b)).card : ℝ) := by
            have h1 : (((S ×ˢ T).filter (fun p => ¬ adj p.1 p.2)).card : ℝ) ≤
                (((S ×ˢ (Finset.univ : Finset B)).filter (fun p => ¬ adj p.1 p.2)).card : ℝ) := by
              exact_mod_cast hle
            rw [hsum, Nat.cast_sum] at h1; exact h1
          refine hle_r.trans ?_
          calc ∑ a ∈ S, (((Finset.univ : Finset B).filter (fun b => ¬ adj a b)).card : ℝ)
              ≤ ∑ _a ∈ S, (ε * (n : ℝ)) := by
                refine Finset.sum_le_sum fun a _ => ?_
                have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B))
                  (fun b => adj a b)
                rw [Finset.card_univ, hB] at htot
                have htot_r : (((Finset.univ : Finset B).filter (fun b => adj a b)).card : ℝ) +
                    (((Finset.univ : Finset B).filter (fun b => ¬ adj a b)).card : ℝ) = (n : ℝ) := by
                  exact_mod_cast htot
                linarith [hda a]
            _ = ε * (n : ℝ) * (S.card : ℝ) := by simp [Finset.sum_const, mul_comm]
        have hd_all_ge : 1 - ε ≤ bipDensity adj Finset.univ Finset.univ := by
          unfold bipDensity
          rw [Finset.card_univ, Finset.card_univ, hA, hB]
          have hpos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := mul_pos hn_pos hn_pos
          rw [le_div_iff₀ hpos]
          have hm := hmiss_bd Finset.univ Finset.univ
          have heq := hmiss_eq Finset.univ Finset.univ
          rw [Finset.card_univ, hA] at hm
          rw [Finset.card_univ, Finset.card_univ, hA, hB] at heq
          nlinarith
        have hd_sub_ge : 1 - Real.sqrt ε ≤ bipDensity adj A' B' := by
          unfold bipDensity
          rw [le_div_iff₀ (mul_pos hA'pos hB'pos)]
          have hm := hmiss_bd A' B'
          have heq := hmiss_eq A' B'
          have h1 : ε * (n : ℝ) ≤ Real.sqrt ε * (B'.card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hB' hsq_pos.le
            nlinarith
          have h2 : ε * (n : ℝ) * (A'.card : ℝ) ≤ Real.sqrt ε * (B'.card : ℝ) * (A'.card : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hA'pos.le
          nlinarith
        rw [abs_lt]
        constructor
        · by_cases hzero : ((A' ×ˢ B').filter (fun p => ¬ adj p.1 p.2)).card = 0
          · have hd1 : bipDensity adj A' B' = 1 := by
              unfold bipDensity
              have heq := hmiss_eq A' B'
              rw [hzero, Nat.cast_zero, add_zero] at heq
              rw [heq, div_self (mul_pos hA'pos hB'pos).ne']
            linarith [hd_le1 Finset.univ Finset.univ]
          · have hpos_miss : 0 < ((Finset.univ ×ˢ Finset.univ : Finset (A × B)).filter
                (fun p => ¬ adj p.1 p.2)).card := by
              have hsub := Finset.card_le_card (Finset.filter_subset_filter (fun p => ¬ adj p.1 p.2)
                (Finset.product_subset_product (Finset.subset_univ A') (Finset.subset_univ B')))
              omega
            have hd_all_lt1 : bipDensity adj Finset.univ Finset.univ < 1 := by
              unfold bipDensity
              rw [Finset.card_univ, Finset.card_univ, hA, hB]
              rw [div_lt_one (mul_pos hn_pos hn_pos)]
              have heq := hmiss_eq Finset.univ Finset.univ
              rw [Finset.card_univ, Finset.card_univ, hA, hB] at heq
              have hpos_r : (0 : ℝ) < (((Finset.univ ×ˢ Finset.univ : Finset (A × B)).filter
                  (fun p => ¬ adj p.1 p.2)).card : ℝ) := Nat.cast_pos.mpr hpos_miss
              linarith
            linarith
        · linarith [hd_le1 A' B']
  · rw [hB]; exact hdeg_ge _ (Nat.cast_nonneg _) (hda a)
  · rw [hB]; linarith [hdeg_le_a a, mul_pos hsq_pos hn_pos]
  · rw [hA]; exact hdeg_ge _ (Nat.cast_nonneg _) (hdb b)
  · rw [hA]; linarith [hdeg_le_b b, mul_pos hsq_pos hn_pos]

/-! ### Claim 3: Proposition 1.4.5 (prop:matchingdecomposition) -/

lemma matching_edges_in_comp_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (hM : IsMatching M) (S : Finset V) :
    2 * (edgesIn M S).card ≤ S.card := by
  rw [← sum_degIn_eq_twice_edgesIn M S]
  calc ∑ v ∈ S, degIn M v S
      ≤ ∑ _v ∈ S, 1 := by
        refine Finset.sum_le_sum fun v _ => ?_
        unfold degIn
        exact Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ =>
          hM v u₁ u₂ (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
    _ = S.card := by simp

lemma connected_comp_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (C : H.ConnectedComponent) :
    (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C)).card ≤
      (edgesIn H (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C))).card + 1 := by
  classical
  let S : Finset V := Finset.univ.filter (fun v : V => H.connectedComponentMk v = C)
  have hSconn : (H.induce (S : Set V)).Connected := by
    haveI : Nonempty S := by
      obtain ⟨v, hv⟩ := C.exists_rep
      exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
    have huC : H.connectedComponentMk u = C := (Finset.mem_filter.mp hu).2
    have hvC : H.connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
    have hreach : H.Reachable u v :=
      SimpleGraph.ConnectedComponent.exact (huC.trans hvC.symm)
    obtain ⟨w⟩ := hreach
    have hlift : ∀ {x y : V} (p : H.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
        (H.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y p
      induction p with
      | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj p ih =>
        intro ha hc
        have hb : b ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have haC : H.connectedComponentMk a = C := (Finset.mem_filter.mp ha).2
          exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans haC
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (show (H.induce (S : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hadj))
          (ih hb hc)
    exact hlift w hu hv
  obtain ⟨T, hTle, hTtree⟩ := hSconn.exists_isTree_le
  have hTcard := hTtree.card_edgeFinset
  have hTle_card : T.edgeFinset.card ≤ (H.induce (S : Set V)).edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hTle)
  have hedge_eq : (H.induce (S : Set V)).edgeFinset.card = (edgesIn H S).card := by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      unfold edgesIn
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨?_, ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact he
      · intro u hu; rw [Sym2.mem_map] at hu; obtain ⟨x, _, rfl⟩ := hu; exact x.2
    · intro e₁ _ e₂ _ heq; exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      unfold edgesIn at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ S := he.2 a (Sym2.mem_mk_left a b)
        have hb : b ∈ S := he.2 b (Sym2.mem_mk_right a b)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by rw [SimpleGraph.mem_edgeFinset]; exact he.1, rfl⟩
  have hS_eq : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  change S.card ≤ (edgesIn H S).card + 1
  omega

def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ),
    (∃ M : Fin m → SimpleGraph V, IsGraphDecomp G M ∧ ∀ i, IsMatching (M i)) →
    ∃ (M : Fin m → SimpleGraph V) (_ : ∀ i, DecidableRel (M i).Adj),
      IsGraphDecomp G M ∧ (∀ i, IsMatching (M i)) ∧
      ∀ i j : Fin m, |((M i).edgeFinset.card : ℤ) - ((M j).edgeFinset.card : ℤ)| ≤ 1

theorem prove_claim_3 : claim_3 := by
  intro V _ _ G _ m ⟨M0, hdec0, hmat0⟩
  classical
  suffices h : ∀ (K : ℕ) (M : Fin m → SimpleGraph V),
      IsGraphDecomp G M → (∀ i, IsMatching (M i)) →
      (∑ i : Fin m, (M i).edgeFinset.card ^ 2) ≤ K →
      ∃ M' : Fin m → SimpleGraph V,
        IsGraphDecomp G M' ∧ (∀ i, IsMatching (M' i)) ∧
        ∀ i j : Fin m, |((M' i).edgeFinset.card : ℤ) - ((M' j).edgeFinset.card : ℤ)| ≤ 1 by
    obtain ⟨M', hdec', hmat', hbal'⟩ := h (∑ i : Fin m, (M0 i).edgeFinset.card ^ 2) M0 hdec0 hmat0 (le_refl _)
    exact ⟨M', fun _ => Classical.decRel _, hdec', hmat', hbal'⟩
  intro K
  induction K with
  | zero =>
    intro M hdec hmat hK
    refine ⟨M, hdec, hmat, fun i j => ?_⟩
    have hi : (M i).edgeFinset.card ^ 2 = 0 :=
      Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hK)
    have hj : (M j).edgeFinset.card ^ 2 = 0 :=
      Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK)
    have hi0 : (M i).edgeFinset.card = 0 := by nlinarith
    have hj0 : (M j).edgeFinset.card = 0 := by nlinarith
    simp [hi0, hj0]
  | succ K ih =>
    intro M hdec hmat hK
    by_cases hbal : ∀ i j : Fin m, |((M i).edgeFinset.card : ℤ) - ((M j).edgeFinset.card : ℤ)| ≤ 1
    · exact ⟨M, hdec, hmat, hbal⟩
    · push_neg at hbal
      obtain ⟨i₀, j₀, hgt⟩ := hbal
      have hpair : ∃ i j : Fin m, i ≠ j ∧ (M j).edgeFinset.card + 2 ≤ (M i).edgeFinset.card := by
        rcases lt_or_ge ((M i₀).edgeFinset.card : ℤ) ((M j₀).edgeFinset.card : ℤ) with hlt | hge
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hgt
          refine ⟨j₀, i₀, fun h => by subst h; omega, by omega⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hgt
          refine ⟨i₀, j₀, fun h => by subst h; omega, by omega⟩
      obtain ⟨i, j, hij, hdiff⟩ := hpair
      let H : SimpleGraph V := M i ⊔ M j
      have hcomp_split : ∀ (M' : SimpleGraph V) [DecidableRel M'.Adj], M' ≤ H →
          M'.edgeFinset.card = ∑ C : H.ConnectedComponent,
            (edgesIn M' (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C))).card := by
        intro M' _ hM'le
        have hbi : M'.edgeFinset = Finset.univ.biUnion (fun C : H.ConnectedComponent =>
            edgesIn M' (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C))) := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, edgesIn, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset]
          constructor
          · intro he
            induction e using Sym2.ind with
            | _ u v =>
              refine ⟨H.connectedComponentMk u, he, fun w hw => ?_⟩
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · rfl
              · exact (SimpleGraph.ConnectedComponent.sound (hM'le he).reachable).symm
          · rintro ⟨_, he, _⟩; exact he
        rw [hbi, Finset.card_biUnion]
        intro C₁ _ C₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        unfold edgesIn at h1 h2
        rw [Finset.mem_filter] at h1 h2
        induction e using Sym2.ind with
        | _ u v =>
          have hu1 := (Finset.mem_filter.mp (h1.2 u (Sym2.mem_mk_left u v))).2
          have hu2 := (Finset.mem_filter.mp (h2.2 u (Sym2.mem_mk_left u v))).2
          exact hne (hu1.symm.trans hu2)
      have hsum_i := hcomp_split (M i) le_sup_left
      have hsum_j := hcomp_split (M j) le_sup_right
      have hexC : ∃ C : H.ConnectedComponent,
          (edgesIn (M j) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C))).card <
          (edgesIn (M i) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C))).card := by
        by_contra hno
        push_neg at hno
        have hle : ∑ C : H.ConnectedComponent,
            (edgesIn (M i) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C))).card ≤
          ∑ C : H.ConnectedComponent,
            (edgesIn (M j) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C))).card :=
          Finset.sum_le_sum fun C _ => hno C
        omega
      obtain ⟨C, hCgt⟩ := hexC
      let S : Finset V := Finset.univ.filter (fun v : V => H.connectedComponentMk v = C)
      have hHe_eq : (edgesIn H S).card = (edgesIn (M i) S).card + (edgesIn (M j) S).card := by
        have hU : edgesIn H S = edgesIn (M i) S ∪ edgesIn (M j) S := by
          ext e; unfold edgesIn
          simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ u v =>
            simp only [H, SimpleGraph.sup_adj]
            constructor
            · rintro ⟨h1 | h2, hmem⟩
              · exact Or.inl ⟨h1, hmem⟩
              · exact Or.inr ⟨h2, hmem⟩
            · rintro (⟨h1, hmem⟩ | ⟨h2, hmem⟩)
              · exact ⟨Or.inl h1, hmem⟩
              · exact ⟨Or.inr h2, hmem⟩
        rw [hU, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro e h1 h2
        unfold edgesIn at h1 h2
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at h1 h2
        induction e using Sym2.ind with
        | _ u v => exact hij (hdec.2.2 i j u v h1.1 h2.1)
      have hC_ge := connected_comp_edges_ge H C
      change S.card ≤ (edgesIn H S).card + 1 at hC_ge
      change (edgesIn (M j) S).card < (edgesIn (M i) S).card at hCgt
      have hMi_le := matching_edges_in_comp_le (M i) (hmat i) S
      have hC_diff1 : (edgesIn (M i) S).card = (edgesIn (M j) S).card + 1 := by omega
      let Mi' : SimpleGraph V :=
        { Adj := fun u v =>
            if H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C then (M j).Adj u v
            else (M i).Adj u v
          symm := ⟨fun u v h => by
            by_cases hu : H.connectedComponentMk u = C <;> by_cases hv : H.connectedComponentMk v = C <;>
              simp_all [(M i).adj_comm, (M j).adj_comm]⟩
          loopless := ⟨fun u h => by
            split_ifs at h
            · exact (M j).loopless.irrefl u h
            · exact (M i).loopless.irrefl u h⟩ }
      let Mj' : SimpleGraph V :=
        { Adj := fun u v =>
            if H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C then (M i).Adj u v
            else (M j).Adj u v
          symm := ⟨fun u v h => by
            by_cases hu : H.connectedComponentMk u = C <;> by_cases hv : H.connectedComponentMk v = C <;>
              simp_all [(M i).adj_comm, (M j).adj_comm]⟩
          loopless := ⟨fun u h => by
            split_ifs at h
            · exact (M i).loopless.irrefl u h
            · exact (M j).loopless.irrefl u h⟩ }
      let M' : Fin m → SimpleGraph V := fun k =>
        if k = i then Mi' else if k = j then Mj' else M k
      have hsame_comp : ∀ u v : V, ((M i).Adj u v ∨ (M j).Adj u v) →
          (H.connectedComponentMk u = C ↔ H.connectedComponentMk v = C) := by
        intro u v huv
        have hH : H.Adj u v := huv
        have heq := SimpleGraph.ConnectedComponent.sound hH.reachable
        exact ⟨fun h => heq.symm.trans h, fun h => heq.trans h⟩
      have hdec' : IsGraphDecomp G M' := by
        refine ⟨?_, ?_, ?_⟩
        · intro k u v huv
          dsimp [M'] at huv
          split_ifs at huv with hki hkj
          · dsimp [Mi'] at huv; split_ifs at huv
            · exact hdec.1 j huv
            · exact hdec.1 i huv
          · dsimp [Mj'] at huv; split_ifs at huv
            · exact hdec.1 i huv
            · exact hdec.1 j huv
          · exact hdec.1 k huv
        · intro u v
          rw [hdec.2.1]
          constructor
          · rintro ⟨k, hk⟩
            by_cases hki : k = i
            · rw [hki] at hk
              by_cases huC : H.connectedComponentMk u = C
              · have hvC : H.connectedComponentMk v = C := (hsame_comp u v (Or.inl hk)).mp huC
                refine ⟨j, ?_⟩
                dsimp [M']; rw [if_neg hij.symm, if_pos rfl]
                dsimp [Mj']; rw [if_pos ⟨huC, hvC⟩]; exact hk
              · refine ⟨i, ?_⟩
                dsimp [M']; rw [if_pos rfl]
                dsimp [Mi']; rw [if_neg (fun h => huC h.1)]; exact hk
            · by_cases hkj : k = j
              · rw [hkj] at hk
                by_cases huC : H.connectedComponentMk u = C
                · have hvC : H.connectedComponentMk v = C := (hsame_comp u v (Or.inr hk)).mp huC
                  refine ⟨i, ?_⟩
                  dsimp [M']; rw [if_pos rfl]
                  dsimp [Mi']; rw [if_pos ⟨huC, hvC⟩]; exact hk
                · refine ⟨j, ?_⟩
                  dsimp [M']; rw [if_neg hij.symm, if_pos rfl]
                  dsimp [Mj']; rw [if_neg (fun h => huC h.1)]; exact hk
              · exact ⟨k, by dsimp [M']; rw [if_neg hki, if_neg hkj]; exact hk⟩
          · rintro ⟨k, hk⟩
            dsimp [M'] at hk
            split_ifs at hk with hki hkj
            · dsimp [Mi'] at hk; split_ifs at hk
              · exact ⟨j, hk⟩
              · exact ⟨i, hk⟩
            · dsimp [Mj'] at hk; split_ifs at hk
              · exact ⟨i, hk⟩
              · exact ⟨j, hk⟩
            · exact ⟨k, hk⟩
        · intro k₁ k₂ u v h1 h2
          have h1' : (k₁ = i ∧ ((H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C ∧ (M j).Adj u v) ∨
              (¬ (H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C) ∧ (M i).Adj u v))) ∨
              (k₁ = j ∧ ((H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C ∧ (M i).Adj u v) ∨
              (¬ (H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C) ∧ (M j).Adj u v))) ∨
              (k₁ ≠ i ∧ k₁ ≠ j ∧ (M k₁).Adj u v) := by
            dsimp [M'] at h1
            split_ifs at h1 with ha hb
            · left; refine ⟨ha, ?_⟩; dsimp [Mi'] at h1; split_ifs at h1 with hc
              · exact Or.inl ⟨hc.1, hc.2, h1⟩
              · exact Or.inr ⟨hc, h1⟩
            · right; left; refine ⟨hb, ?_⟩; dsimp [Mj'] at h1; split_ifs at h1 with hc
              · exact Or.inl ⟨hc.1, hc.2, h1⟩
              · exact Or.inr ⟨hc, h1⟩
            · exact Or.inr (Or.inr ⟨ha, hb, h1⟩)
          have h2' : (k₂ = i ∧ ((H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C ∧ (M j).Adj u v) ∨
              (¬ (H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C) ∧ (M i).Adj u v))) ∨
              (k₂ = j ∧ ((H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C ∧ (M i).Adj u v) ∨
              (¬ (H.connectedComponentMk u = C ∧ H.connectedComponentMk v = C) ∧ (M j).Adj u v))) ∨
              (k₂ ≠ i ∧ k₂ ≠ j ∧ (M k₂).Adj u v) := by
            dsimp [M'] at h2
            split_ifs at h2 with ha hb
            · left; refine ⟨ha, ?_⟩; dsimp [Mi'] at h2; split_ifs at h2 with hc
              · exact Or.inl ⟨hc.1, hc.2, h2⟩
              · exact Or.inr ⟨hc, h2⟩
            · right; left; refine ⟨hb, ?_⟩; dsimp [Mj'] at h2; split_ifs at h2 with hc
              · exact Or.inl ⟨hc.1, hc.2, h2⟩
              · exact Or.inr ⟨hc, h2⟩
            · exact Or.inr (Or.inr ⟨ha, hb, h2⟩)
          rcases h1' with ⟨hk1, ⟨hc1, hc2, hm1⟩ | ⟨hnc, hm1⟩⟩ | ⟨hk1, ⟨hc1, hc2, hm1⟩ | ⟨hnc, hm1⟩⟩ | ⟨hne1i, hne1j, hm1⟩ <;>
          rcases h2' with ⟨hk2, ⟨hc1', hc2', hm2⟩ | ⟨hnc', hm2⟩⟩ | ⟨hk2, ⟨hc1', hc2', hm2⟩ | ⟨hnc', hm2⟩⟩ | ⟨hne2i, hne2j, hm2⟩
          · exact hk1.trans hk2.symm
          · exact absurd ⟨hc1, hc2⟩ hnc'
          · exact absurd (hdec.2.2 j i u v hm1 hm2) hij.symm
          · exact absurd ⟨hc1, hc2⟩ hnc'
          · exact absurd (hdec.2.2 j k₂ u v hm1 hm2) (Ne.symm hne2j)
          · exact absurd ⟨hc1', hc2'⟩ hnc
          · exact hk1.trans hk2.symm
          · exact absurd ⟨hc1', hc2'⟩ hnc
          · exact absurd (hdec.2.2 i j u v hm1 hm2) hij
          · exact absurd (hdec.2.2 i k₂ u v hm1 hm2) (Ne.symm hne2i)
          · exact absurd (hdec.2.2 i j u v hm1 hm2) hij
          · exact absurd ⟨hc1, hc2⟩ hnc'
          · exact hk1.trans hk2.symm
          · exact absurd ⟨hc1, hc2⟩ hnc'
          · exact absurd (hdec.2.2 i k₂ u v hm1 hm2) (Ne.symm hne2i)
          · exact absurd ⟨hc1', hc2'⟩ hnc
          · exact absurd (hdec.2.2 j i u v hm1 hm2) hij.symm
          · exact absurd ⟨hc1', hc2'⟩ hnc
          · exact hk1.trans hk2.symm
          · exact absurd (hdec.2.2 j k₂ u v hm1 hm2) (Ne.symm hne2j)
          · exact absurd (hdec.2.2 k₁ j u v hm1 hm2) hne1j
          · exact absurd (hdec.2.2 k₁ i u v hm1 hm2) hne1i
          · exact absurd (hdec.2.2 k₁ i u v hm1 hm2) hne1i
          · exact absurd (hdec.2.2 k₁ j u v hm1 hm2) hne1j
          · exact hdec.2.2 k₁ k₂ u v hm1 hm2
      have hmat' : ∀ k, IsMatching (M' k) := by
        intro k u v w huv huw
        dsimp [M'] at huv huw
        split_ifs at huv huw with hki hkj
        · dsimp [Mi'] at huv huw
          by_cases huC : H.connectedComponentMk u = C
          · have hvC : H.connectedComponentMk v = C := by
              split_ifs at huv with h1
              · exact h1.2
              · exact (hsame_comp u v (Or.inl huv)).mp huC
            have hwC : H.connectedComponentMk w = C := by
              split_ifs at huw with h1
              · exact h1.2
              · exact (hsame_comp u w (Or.inl huw)).mp huC
            rw [if_pos ⟨huC, hvC⟩] at huv; rw [if_pos ⟨huC, hwC⟩] at huw
            exact hmat j u v w huv huw
          · rw [if_neg (fun h => huC h.1)] at huv huw
            exact hmat i u v w huv huw
        · dsimp [Mj'] at huv huw
          by_cases huC : H.connectedComponentMk u = C
          · have hvC : H.connectedComponentMk v = C := by
              split_ifs at huv with h1
              · exact h1.2
              · exact (hsame_comp u v (Or.inr huv)).mp huC
            have hwC : H.connectedComponentMk w = C := by
              split_ifs at huw with h1
              · exact h1.2
              · exact (hsame_comp u w (Or.inr huw)).mp huC
            rw [if_pos ⟨huC, hvC⟩] at huv; rw [if_pos ⟨huC, hwC⟩] at huw
            exact hmat i u v w huv huw
          · rw [if_neg (fun h => huC h.1)] at huv huw
            exact hmat j u v w huv huw
        · exact hmat k u v w huv huw
      have hMi'_le : Mi' ≤ H := by
        intro u v h; dsimp [Mi'] at h; split_ifs at h
        · exact Or.inr h
        · exact Or.inl h
      have hMj'_le : Mj' ≤ H := by
        intro u v h; dsimp [Mj'] at h; split_ifs at h
        · exact Or.inl h
        · exact Or.inr h
      have hMi'_card : Mi'.edgeFinset.card + 1 = (M i).edgeFinset.card := by
        rw [hcomp_split Mi' hMi'_le, hsum_i,
          ← Finset.add_sum_erase Finset.univ (fun D => (edgesIn Mi' (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card) (Finset.mem_univ C),
          ← Finset.add_sum_erase Finset.univ (fun D => (edgesIn (M i) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card) (Finset.mem_univ C)]
        have hC_eq : edgesIn Mi' S = edgesIn (M j) S := by
          ext e; unfold edgesIn; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨h1, h2⟩
              have hu := (Finset.mem_filter.mp (h2 u (Sym2.mem_mk_left u v))).2
              have hv := (Finset.mem_filter.mp (h2 v (Sym2.mem_mk_right u v))).2
              dsimp [Mi'] at h1; rw [if_pos ⟨hu, hv⟩] at h1; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              have hu := (Finset.mem_filter.mp (h2 u (Sym2.mem_mk_left u v))).2
              have hv := (Finset.mem_filter.mp (h2 v (Sym2.mem_mk_right u v))).2
              refine ⟨?_, h2⟩; dsimp [Mi']; rw [if_pos ⟨hu, hv⟩]; exact h1
        have hrest : ∑ D ∈ Finset.univ.erase C,
              (edgesIn Mi' (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card =
            ∑ D ∈ Finset.univ.erase C,
              (edgesIn (M i) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card := by
          refine Finset.sum_congr rfl fun D hD => congr_arg Finset.card ?_
          have hne : D ≠ C := (Finset.mem_erase.mp hD).1
          ext e; unfold edgesIn; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨h1, h2⟩
              have hu := (h2 u (Sym2.mem_mk_left u v)).2
              dsimp [Mi'] at h1; rw [if_neg (fun h => hne (hu.symm.trans h.1))] at h1; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              have hu := (h2 u (Sym2.mem_mk_left u v)).2
              refine ⟨?_, h2⟩; dsimp [Mi']; rw [if_neg (fun h => hne (hu.symm.trans h.1))]; exact h1
        change (edgesIn Mi' S).card + _ + 1 = (edgesIn (M i) S).card + _
        rw [hC_eq, hrest]; omega
      have hMj'_card : Mj'.edgeFinset.card = (M j).edgeFinset.card + 1 := by
        rw [hcomp_split Mj' hMj'_le, hsum_j,
          ← Finset.add_sum_erase Finset.univ (fun D => (edgesIn Mj' (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card) (Finset.mem_univ C),
          ← Finset.add_sum_erase Finset.univ (fun D => (edgesIn (M j) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card) (Finset.mem_univ C)]
        have hC_eq : edgesIn Mj' S = edgesIn (M i) S := by
          ext e; unfold edgesIn; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨h1, h2⟩
              have hu := (Finset.mem_filter.mp (h2 u (Sym2.mem_mk_left u v))).2
              have hv := (Finset.mem_filter.mp (h2 v (Sym2.mem_mk_right u v))).2
              dsimp [Mj'] at h1; rw [if_pos ⟨hu, hv⟩] at h1; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              have hu := (Finset.mem_filter.mp (h2 u (Sym2.mem_mk_left u v))).2
              have hv := (Finset.mem_filter.mp (h2 v (Sym2.mem_mk_right u v))).2
              refine ⟨?_, h2⟩; dsimp [Mj']; rw [if_pos ⟨hu, hv⟩]; exact h1
        have hrest : ∑ D ∈ Finset.univ.erase C,
              (edgesIn Mj' (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card =
            ∑ D ∈ Finset.univ.erase C,
              (edgesIn (M j) (Finset.univ.filter (fun v : V => H.connectedComponentMk v = D))).card := by
          refine Finset.sum_congr rfl fun D hD => congr_arg Finset.card ?_
          have hne : D ≠ C := (Finset.mem_erase.mp hD).1
          ext e; unfold edgesIn; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨h1, h2⟩
              have hu := (h2 u (Sym2.mem_mk_left u v)).2
              dsimp [Mj'] at h1; rw [if_neg (fun h => hne (hu.symm.trans h.1))] at h1; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              have hu := (h2 u (Sym2.mem_mk_left u v)).2
              refine ⟨?_, h2⟩; dsimp [Mj']; rw [if_neg (fun h => hne (hu.symm.trans h.1))]; exact h1
        change (edgesIn Mj' S).card + _ = (edgesIn (M j) S).card + _ + 1
        rw [hC_eq, hrest]; omega
      have hpot : ∑ k : Fin m, (M' k).edgeFinset.card ^ 2 < ∑ k : Fin m, (M k).edgeFinset.card ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k => (M' k).edgeFinset.card ^ 2) (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun k => (M k).edgeFinset.card ^ 2) (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k => (M' k).edgeFinset.card ^ 2) hj_mem,
            ← Finset.add_sum_erase (Finset.univ.erase i) (fun k => (M k).edgeFinset.card ^ 2) hj_mem]
        have hrest_eq : ∑ k ∈ (Finset.univ.erase i).erase j, (M' k).edgeFinset.card ^ 2 =
            ∑ k ∈ (Finset.univ.erase i).erase j, (M k).edgeFinset.card ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hMk : M' k = M k := by dsimp [M']; rw [if_neg hki, if_neg hkj]
          rw [card_edgeFinset_eq_of_eq hMk]
        have hM'i : (M' i).edgeFinset.card = Mi'.edgeFinset.card :=
          card_edgeFinset_eq_of_eq (by dsimp [M']; rw [if_pos rfl])
        have hM'j : (M' j).edgeFinset.card = Mj'.edgeFinset.card :=
          card_edgeFinset_eq_of_eq (by dsimp [M']; rw [if_neg hij.symm, if_pos rfl])
        rw [hrest_eq, hM'i, hM'j]
        have hsq : Mi'.edgeFinset.card ^ 2 + Mj'.edgeFinset.card ^ 2 <
            (M i).edgeFinset.card ^ 2 + (M j).edgeFinset.card ^ 2 := by
          have h1 : (Mi'.edgeFinset.card : ℤ) + 1 = ((M i).edgeFinset.card : ℤ) := by exact_mod_cast hMi'_card
          have h2 : (Mj'.edgeFinset.card : ℤ) = ((M j).edgeFinset.card : ℤ) + 1 := by exact_mod_cast hMj'_card
          have h3 : ((M j).edgeFinset.card : ℤ) + 2 ≤ ((M i).edgeFinset.card : ℤ) := by exact_mod_cast hdiff
          have hlt : (Mi'.edgeFinset.card : ℤ) ^ 2 + (Mj'.edgeFinset.card : ℤ) ^ 2 <
              ((M i).edgeFinset.card : ℤ) ^ 2 + ((M j).edgeFinset.card : ℤ) ^ 2 := by nlinarith
          exact_mod_cast hlt
        omega
      exact ih M' hdec' hmat' (by omega)

/-! ### Claim 4: Proposition 2.2.1 (prp:e(A',B')) -/

def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    (∀ v : V, D ≤ G.degree v) →
    ∀ (A' B' : Finset V), Disjoint A' B' → A' ∪ B' = Finset.univ → A'.Nonempty → B'.Nonempty →
      (((D : ℤ) - (B'.card : ℤ) + 1) * (B'.card : ℤ) ≤ (crossEdges G A' B' : ℤ)) ∧
      ((Fintype.card V : ℤ) - 2 * ((Fintype.card V / 4 : ℕ) : ℤ) - 1 ≤ (D : ℤ) →
        D ≤ crossEdges G A' B' ∨
        (Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1 ∧
         A'.card = Fintype.card V / 2 ∧ B'.card = Fintype.card V / 2))

theorem prove_claim_4 : claim_4 := by
  intro V _ _ G _ D hD A' B' hdisj huniv hAne hBne
  have hpart1 : ∀ (S T : Finset V), Disjoint S T → S ∪ T = Finset.univ →
      ((D : ℤ) - (T.card : ℤ) + 1) * (T.card : ℤ) ≤ (crossEdges G S T : ℤ) := by
    intro S T hST hSTu
    rw [crossEdges_eq_sum_right, Nat.cast_sum]
    calc ((D : ℤ) - (T.card : ℤ) + 1) * (T.card : ℤ)
        = ∑ _v ∈ T, ((D : ℤ) - (T.card : ℤ) + 1) := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v ∈ T, (degIn G v S : ℤ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hdeg : G.degree v = degIn G v S + degIn G v T := by
            rw [← degIn_univ G v, ← hSTu, degIn_union G v hST]
          have hleT : degIn G v T + 1 ≤ T.card := by
            have h1 := degIn_add_compl G hv
            have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hv⟩
            omega
          have hDv : D ≤ G.degree v := hD v
          omega
  refine ⟨hpart1 A' B' hdisj huniv, fun hDge => ?_⟩
  have hsum : A'.card + B'.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hquad : ∀ (S T : Finset V), Disjoint S T → S ∪ T = Finset.univ →
      T.Nonempty → T.card ≤ S.card →
      D ≤ crossEdges G S T ∨
      (Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1 ∧
       S.card = Fintype.card V / 2 ∧ T.card = Fintype.card V / 2) := by
    intro S T hST hSTu hTne hTleS
    have hSTcard : S.card + T.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hST, hSTu, Finset.card_univ]
    have h1 := hpart1 S T hST hSTu
    have hTpos : 1 ≤ T.card := hTne.card_pos
    by_cases hT1 : T.card = 1
    · left; rw [hT1] at h1; omega
    · have hTge2 : 2 ≤ T.card := by omega
      by_cases hDT : T.card ≤ D
      · left
        have hmul : (D : ℤ) ≤ ((D : ℤ) - (T.card : ℤ) + 1) * (T.card : ℤ) := by
          have : ((D : ℤ) - (T.card : ℤ) + 1) * (T.card : ℤ) - (D : ℤ) =
              ((T.card : ℤ) - 1) * ((D : ℤ) - (T.card : ℤ)) := by ring
          have hnn : 0 ≤ ((T.card : ℤ) - 1) * ((D : ℤ) - (T.card : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          linarith
        omega
      · right
        omega
  rcases le_or_gt B'.card A'.card with hBA | hAB
  · exact hquad A' B' hdisj huniv hBne hBA
  · have hres := hquad B' A' hdisj.symm (by rw [Finset.union_comm]; exact huniv) hAne hAB.le
    rw [crossEdges_comm] at hres
    rcases hres with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h4, h3⟩

/-! ### Claim 5: Proposition 2.2.2 (prp:e(A',B')parity) -/

def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    G.IsRegularOfDegree D →
    ∀ (A' B' : Finset V), Disjoint A' B' → A' ∪ B' = Finset.univ →
      (Odd (crossEdges G A' B') ↔ Odd A'.card ∧ Odd D) ∧
      ((crossEdges G A' B' : ℝ) =
        ((edgesIn Gᶜ A').card : ℝ) + ((edgesIn Gᶜ B').card : ℝ) +
        ((2 * (D : ℝ) + 2 - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) / 4 -
        (((A'.card : ℝ) - (B'.card : ℝ)) ^ 2) / 4)

theorem prove_claim_5 : claim_5 := by
  intro V _ _ G _ D hreg A' B' hdisj huniv
  classical
  have hsumA := sum_deg_eq_twice_edgesIn_add_crossEdges G hdisj huniv
  have hsumB := sum_deg_eq_twice_edgesIn_add_crossEdges G hdisj.symm (by rw [Finset.union_comm]; exact huniv)
  rw [crossEdges_comm] at hsumB
  have hregA : ∑ v ∈ A', G.degree v = A'.card * D := by
    calc ∑ v ∈ A', G.degree v = ∑ _v ∈ A', D := Finset.sum_congr rfl fun v _ => hreg v
      _ = A'.card * D := by simp [Finset.sum_const]
  have hregB : ∑ v ∈ B', G.degree v = B'.card * D := by
    calc ∑ v ∈ B', G.degree v = ∑ _v ∈ B', D := Finset.sum_congr rfl fun v _ => hreg v
      _ = B'.card * D := by simp [Finset.sum_const]
  rw [hregA] at hsumA; rw [hregB] at hsumB
  constructor
  · have hpar : crossEdges G A' B' % 2 = (A'.card * D) % 2 := by omega
    rw [Nat.odd_iff, hpar, ← Nat.odd_iff, Nat.odd_mul]
  · have hcomplA := edgesIn_add_compl G A'
    have hcomplB := edgesIn_add_compl G B'
    have hcard : A'.card + B'.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
    have hA_sq : (A'.card : ℝ) * ((A'.card : ℝ) - 1) = ((A'.card * (A'.card - 1) : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos A'.card with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos]; simp
    have hB_sq : (B'.card : ℝ) * ((B'.card : ℝ) - 1) = ((B'.card * (B'.card - 1) : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos B'.card with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos]; simp
    have h1 : (A'.card : ℝ) * (D : ℝ) = 2 * ((edgesIn G A').card : ℝ) + (crossEdges G A' B' : ℝ) := by
      exact_mod_cast hsumA
    have h2 : (B'.card : ℝ) * (D : ℝ) = 2 * ((edgesIn G B').card : ℝ) + (crossEdges G A' B' : ℝ) := by
      exact_mod_cast hsumB
    have h3 : 2 * (((edgesIn G A').card : ℝ) + ((edgesIn Gᶜ A').card : ℝ)) =
        (A'.card : ℝ) * ((A'.card : ℝ) - 1) := by
      rw [hA_sq]; exact_mod_cast hcomplA
    have h4 : 2 * (((edgesIn G B').card : ℝ) + ((edgesIn Gᶜ B').card : ℝ)) =
        (B'.card : ℝ) * ((B'.card : ℝ) - 1) := by
      rw [hB_sq]; exact_mod_cast hcomplB
    have h5 : (A'.card : ℝ) + (B'.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard
    nlinarith

/-! ### Claim 6: Proposition 2.2.3 (prp:e(A',B')2) -/

def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    G.IsRegularOfDegree D → Fintype.card V / 2 ≤ D →
    ∀ (A' B' : Finset V), Disjoint A' B' → A' ∪ B' = Finset.univ →
      (D : ℝ) / 2 ≤ (A'.card : ℝ) → (D : ℝ) / 2 ≤ (B'.card : ℝ) →
      (∀ v ∈ A', (degIn G v B' : ℝ) ≤ (D : ℝ) / 2) →
      (∀ v ∈ B', (degIn G v A' : ℝ) ≤ (D : ℝ) / 2) →
      ∀ U : Finset V, U.card ≤ 3 →
        (((Fintype.card V : ℝ) / 2 ≤ (D : ℝ)) →
          (D : ℝ) - 28 ≤ (crossEdges G (A' \ U) (B' \ U) : ℝ)) ∧
        (((D : ℝ) = ((Fintype.card V : ℝ) - 1) / 2) →
          (D : ℝ) / 2 - 28 ≤ (crossEdges G (A' \ U) (B' \ U) : ℝ))

lemma sum_degIn_subset_le_edgesIn_add_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S W : Finset V} (hWS : W ⊆ S) :
    ∑ u ∈ W, degIn G u S ≤ (edgesIn G S).card + (edgesIn G W).card := by
  have h1 : ∀ u ∈ W, degIn G u S = degIn G u W + degIn G u (S \ W) := fun u _ => by
    have hu : S = W ∪ (S \ W) := (Finset.union_sdiff_of_subset hWS).symm
    conv_lhs => rw [hu]
    exact degIn_union G u Finset.disjoint_sdiff
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    sum_degIn_eq_twice_edgesIn G W, ← crossEdges_eq_sum_left]
  have hpart : (edgesIn G W).card + crossEdges G W (S \ W) ≤ (edgesIn G S).card := by
    have hsub1 : edgesIn G W ⊆ edgesIn G S := by
      intro e he; unfold edgesIn at he ⊢; rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, fun u hu => hWS (he.2 u hu)⟩
    let C : Finset (Sym2 V) := ((W ×ˢ (S \ W)).filter (fun p => G.Adj p.1 p.2)).image (fun p => s(p.1, p.2))
    have hCcard : C.card = crossEdges G W (S \ W) := by
      unfold crossEdges
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_sdiff] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [← h2] at hp₂; exact absurd hp₂.1.1 hp₁.1.2.2
    have hCsub : C ⊆ edgesIn G S := by
      intro e he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hab
      unfold edgesIn
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨hab.2, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hWS hab.1.1
      · exact hab.1.2.1
    have hCdisj : Disjoint (edgesIn G W) C := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hab
      unfold edgesIn at h1
      exact hab.1.2.2 ((Finset.mem_filter.mp h1).2 b (Sym2.mem_mk_right a b))
    rw [← hCcard, ← Finset.card_union_of_disjoint hCdisj]
    exact Finset.card_le_card (Finset.union_subset hsub1 hCsub)
  omega

theorem prove_claim_6 : claim_6 := by
  intro V _ _ G _ D hreg hD A' B' hdisj huniv hA_ge hB_ge hΔA hΔB U hU
  classical
  have hmain : ∀ (S T : Finset V), Disjoint S T → S ∪ T = Finset.univ →
      T.card ≤ S.card → (D : ℝ) / 2 ≤ (T.card : ℝ) →
      (∀ v ∈ S, (degIn G v T : ℝ) ≤ (D : ℝ) / 2) →
      (∀ v ∈ T, (degIn G v S : ℝ) ≤ (D : ℝ) / 2) →
      (((Fintype.card V : ℝ) / 2 ≤ (D : ℝ)) →
        (D : ℝ) - 28 ≤ (crossEdges G (S \ U) (T \ U) : ℝ)) ∧
      (((D : ℝ) = ((Fintype.card V : ℝ) - 1) / 2) →
        (D : ℝ) / 2 - 28 ≤ (crossEdges G (S \ U) (T \ U) : ℝ)) := by
    intro S T hST hSTu hTleS hT_ge hΔS hΔT
    by_cases hD8 : D < 8
    · have hD8r : (D : ℝ) < 8 := by exact_mod_cast hD8
      constructor <;> intro _ <;> linarith [show (0 : ℝ) ≤ (crossEdges G (S \ U) (T \ U) : ℝ) from Nat.cast_nonneg _]
    · push_neg at hD8
      have hcard_sum : S.card + T.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hST, hSTu, Finset.card_univ]
      have hremove : crossEdges G S T ≤
          crossEdges G (S \ U) (T \ U) + ∑ u ∈ U ∩ S, degIn G u T + ∑ u ∈ U ∩ T, degIn G u S := by
        have hsub : (S ×ˢ T).filter (fun p => G.Adj p.1 p.2) ⊆
            ((S \ U) ×ˢ (T \ U)).filter (fun p => G.Adj p.1 p.2) ∪
            (((U ∩ S) ×ˢ T).filter (fun p => G.Adj p.1 p.2) ∪
             (S ×ˢ (U ∩ T)).filter (fun p => G.Adj p.1 p.2)) := by
          intro ⟨a, b⟩ hab
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_inter] at hab ⊢
          by_cases ha : a ∈ U
          · exact Or.inr (Or.inl ⟨⟨⟨ha, hab.1.1⟩, hab.1.2⟩, hab.2⟩)
          · by_cases hb : b ∈ U
            · exact Or.inr (Or.inr ⟨⟨hab.1.1, ⟨hb, hab.1.2⟩⟩, hab.2⟩)
            · exact Or.inl ⟨⟨⟨hab.1.1, ha⟩, ⟨hab.1.2, hb⟩⟩, hab.2⟩
        have hc := Finset.card_le_card hsub
        have hc1 := Finset.card_union_le
          (((S \ U) ×ˢ (T \ U)).filter (fun p => G.Adj p.1 p.2))
          ((((U ∩ S) ×ˢ T).filter (fun p => G.Adj p.1 p.2)) ∪
            ((S ×ˢ (U ∩ T)).filter (fun p => G.Adj p.1 p.2)))
        have hc2 := Finset.card_union_le
          (((U ∩ S) ×ˢ T).filter (fun p => G.Adj p.1 p.2))
          ((S ×ˢ (U ∩ T)).filter (fun p => G.Adj p.1 p.2))
        have he1 : (((U ∩ S) ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card = ∑ u ∈ U ∩ S, degIn G u T := by
          rw [← crossEdges_eq_sum_left]; rfl
        have he2 : ((S ×ˢ (U ∩ T)).filter (fun p => G.Adj p.1 p.2)).card = ∑ u ∈ U ∩ T, degIn G u S := by
          rw [← crossEdges_eq_sum_right]; rfl
        unfold crossEdges at *
        omega
      by_cases hTsmall : T.card + 4 ≤ D
      · have hpart1 : ((D : ℤ) - (T.card : ℤ) + 1) * (T.card : ℤ) ≤ (crossEdges G S T : ℤ) := by
          have hTn : T.Nonempty := Finset.card_pos.mp (by
            have : (4 : ℝ) ≤ (T.card : ℝ) := by linarith [show (8 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD8]
            have : 4 ≤ T.card := by exact_mod_cast this
            omega)
          have hSn : S.Nonempty := Finset.card_pos.mp (by have := hTn.card_pos; omega)
          exact (prove_claim_4 V G D (fun v => (hreg v).ge) S T hST hSTu hSn hTn).1
        have he_ge : 5 * (D : ℝ) / 2 ≤ (crossEdges G S T : ℝ) := by
          have h1 : ((D : ℝ) - (T.card : ℝ) + 1) * (T.card : ℝ) ≤ (crossEdges G S T : ℝ) := by
            exact_mod_cast hpart1
          have hTle : (T.card : ℝ) ≤ (D : ℝ) - 4 := by
            have : (T.card : ℝ) + 4 ≤ (D : ℝ) := by exact_mod_cast hTsmall
            linarith
          have hD8r : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD8
          have hquad : 5 * (D : ℝ) / 2 ≤ ((D : ℝ) - (T.card : ℝ) + 1) * (T.card : ℝ) := by
            have h1' : 0 ≤ ((D : ℝ) - 4 - (T.card : ℝ)) * ((T.card : ℝ) - (D : ℝ) / 2) :=
              mul_nonneg (by linarith) (by linarith)
            have h2' : 0 ≤ ((D : ℝ) - 4 - (T.card : ℝ)) * ((D : ℝ) / 2) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith
          linarith
        have hUsum : ((∑ u ∈ U ∩ S, degIn G u T + ∑ u ∈ U ∩ T, degIn G u S : ℕ) : ℝ) ≤
            3 * ((D : ℝ) / 2) := by
          rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
          have h1 : ∑ u ∈ U ∩ S, (degIn G u T : ℝ) ≤ ((U ∩ S).card : ℝ) * ((D : ℝ) / 2) := by
            calc ∑ u ∈ U ∩ S, (degIn G u T : ℝ)
                ≤ ∑ _u ∈ U ∩ S, ((D : ℝ) / 2) :=
                  Finset.sum_le_sum fun u hu => hΔS u (Finset.mem_inter.mp hu).2
              _ = ((U ∩ S).card : ℝ) * ((D : ℝ) / 2) := by simp [Finset.sum_const]
          have h2 : ∑ u ∈ U ∩ T, (degIn G u S : ℝ) ≤ ((U ∩ T).card : ℝ) * ((D : ℝ) / 2) := by
            calc ∑ u ∈ U ∩ T, (degIn G u S : ℝ)
                ≤ ∑ _u ∈ U ∩ T, ((D : ℝ) / 2) :=
                  Finset.sum_le_sum fun u hu => hΔT u (Finset.mem_inter.mp hu).2
              _ = ((U ∩ T).card : ℝ) * ((D : ℝ) / 2) := by simp [Finset.sum_const]
          have hUcard : (U ∩ S).card + (U ∩ T).card ≤ 3 := by
            have hd : Disjoint (U ∩ S) (U ∩ T) :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hST
            rw [← Finset.card_union_of_disjoint hd]
            exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
              Finset.inter_subset_left)).trans hU
          have hUcard_r : ((U ∩ S).card : ℝ) + ((U ∩ T).card : ℝ) ≤ 3 := by exact_mod_cast hUcard
          have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
          nlinarith
        have hrem_r : (crossEdges G S T : ℝ) ≤ (crossEdges G (S \ U) (T \ U) : ℝ) +
            ((∑ u ∈ U ∩ S, degIn G u T + ∑ u ∈ U ∩ T, degIn G u S : ℕ) : ℝ) := by
          rw [add_assoc] at hremove
          exact_mod_cast hremove
        have hD8r : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD8
        constructor <;> intro _ <;> linarith [hUsum, hrem_r, he_ge, hD8r]
      · push_neg at hTsmall
        have hTge : D ≤ T.card + 3 := by omega
        have hSge : D ≤ S.card + 3 := by omega
        have hdeg_S : ∀ u ∈ U ∩ S, degIn G u T ≤ degIn Gᶜ u S + 4 := by
          intro u hu
          have huS : u ∈ S := (Finset.mem_inter.mp hu).2
          have h1 : G.degree u = degIn G u S + degIn G u T := by
            rw [← degIn_univ G u, ← hSTu, degIn_union G u hST]
          have h2 := degIn_add_compl G huS
          have h3 := hreg u
          omega
        have hdeg_T : ∀ u ∈ U ∩ T, degIn G u S ≤ degIn Gᶜ u T + 4 := by
          intro u hu
          have huT : u ∈ T := (Finset.mem_inter.mp hu).2
          have h1 : G.degree u = degIn G u S + degIn G u T := by
            rw [← degIn_univ G u, ← hSTu, degIn_union G u hST]
          have h2 := degIn_add_compl G huT
          have h3 := hreg u
          omega
        have hsumS := sum_degIn_subset_le_edgesIn_add_choose Gᶜ (Finset.inter_subset_right : U ∩ S ⊆ S)
        have hsumT := sum_degIn_subset_le_edgesIn_add_choose Gᶜ (Finset.inter_subset_right : U ∩ T ⊆ T)
        have hUS_card : (U ∩ S).card + (U ∩ T).card ≤ 3 := by
          have hd : Disjoint (U ∩ S) (U ∩ T) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hST
          rw [← Finset.card_union_of_disjoint hd]
          exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
            Finset.inter_subset_left)).trans hU
        have heUS : 2 * (edgesIn Gᶜ (U ∩ S)).card ≤ (U ∩ S).card * ((U ∩ S).card - 1) := by
          have := edgesIn_add_compl G (U ∩ S); omega
        have heUT : 2 * (edgesIn Gᶜ (U ∩ T)).card ≤ (U ∩ T).card * ((U ∩ T).card - 1) := by
          have := edgesIn_add_compl G (U ∩ T); omega
        have heU_sum : (edgesIn Gᶜ (U ∩ S)).card + (edgesIn Gᶜ (U ∩ T)).card ≤ 3 := by
          have h1 : (U ∩ S).card * ((U ∩ S).card - 1) + (U ∩ T).card * ((U ∩ T).card - 1) ≤ 6 := by
            have hS3 : (U ∩ S).card ≤ 3 := by omega
            have hT3 : (U ∩ T).card ≤ 3 := by omega
            interval_cases (U ∩ S).card <;> interval_cases (U ∩ T).card <;> omega
          omega
        have hsum_bd : ∑ u ∈ U ∩ S, degIn G u T + ∑ u ∈ U ∩ T, degIn G u S ≤
            15 + (edgesIn Gᶜ S).card + (edgesIn Gᶜ T).card := by
          have h1 : ∑ u ∈ U ∩ S, degIn G u T ≤ ∑ u ∈ U ∩ S, (degIn Gᶜ u S + 4) :=
            Finset.sum_le_sum hdeg_S
          have h2 : ∑ u ∈ U ∩ T, degIn G u S ≤ ∑ u ∈ U ∩ T, (degIn Gᶜ u T + 4) :=
            Finset.sum_le_sum hdeg_T
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1 h2
          omega
        have hpar := (prove_claim_5 V G D hreg S T hST hSTu).2
        have hdiff_ST : S.card - T.card ≤ 7 := by omega
        have hdiff_r : ((S.card : ℝ) - (T.card : ℝ)) ^ 2 ≤ 49 := by
          have h0 : (0 : ℝ) ≤ (S.card : ℝ) - (T.card : ℝ) := by
            have : (T.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hTleS
            linarith
          have h7 : (S.card : ℝ) - (T.card : ℝ) ≤ 7 := by
            have : (S.card : ℝ) ≤ (T.card : ℝ) + 7 := by exact_mod_cast (show S.card ≤ T.card + 7 by omega)
            linarith
          nlinarith
        have hrem_r : (crossEdges G S T : ℝ) ≤ (crossEdges G (S \ U) (T \ U) : ℝ) +
            15 + ((edgesIn Gᶜ S).card : ℝ) + ((edgesIn Gᶜ T).card : ℝ) := by
          have : crossEdges G S T ≤ crossEdges G (S \ U) (T \ U) +
              15 + (edgesIn Gᶜ S).card + (edgesIn Gᶜ T).card := by omega
          exact_mod_cast this
        have hlower : ((2 * (D : ℝ) + 2 - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) / 4 - 28 ≤
            (crossEdges G (S \ U) (T \ U) : ℝ) := by
          linarith
        constructor
        · intro hDhalf
          have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
            have : 8 ≤ Fintype.card V := by omega
            exact_mod_cast (show 2 ≤ Fintype.card V by omega)
          have hge : (D : ℝ) ≤ ((2 * (D : ℝ) + 2 - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) / 4 := by
            nlinarith
          linarith
        · intro hDeq
          have hge : (D : ℝ) / 2 ≤ ((2 * (D : ℝ) + 2 - (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) / 4 := by
            nlinarith
          linarith
  rcases le_or_gt B'.card A'.card with hBA | hAB
  · exact hmain A' B' hdisj huniv hBA hB_ge hΔA hΔB
  · have hres := hmain B' A' hdisj.symm (by rw [Finset.union_comm]; exact huniv) hAB.le hA_ge hΔB hΔA
    rw [crossEdges_comm] at hres
    exact hres

/-! ### Claim 7: Proposition 2.2.4 (prp:e(A',B')3) -/

def claim_7 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V % 4 = 0 →
    G.IsRegularOfDegree (Fintype.card V / 2 - 1) →
    ∀ (A' B' : Finset V), Disjoint A' B' → A' ∪ B' = Finset.univ →
      A'.card = Fintype.card V / 2 → B'.card = Fintype.card V / 2 →
      (∀ X : Finset V, X ⊆ A' →
        (crossEdges G X B' : ℤ) - (X.card : ℤ) * ((X.card : ℤ) - 1) ≤
          (crossEdges G (A' \ X) B' : ℤ)) ∧
      ((∀ v ∈ A', 2 * degIn G v B' ≤ crossEdges G A' B') ∧
       (∀ v ∈ B', 2 * degIn G v A' ≤ crossEdges G A' B'))

theorem prove_claim_7 : claim_7 := by
  intro V _ _ G _ hmod4 hreg A' B' hdisj huniv hAcard hBcard
  classical
  have hmain : ∀ (S T : Finset V), Disjoint S T → S ∪ T = Finset.univ →
      S.card = Fintype.card V / 2 →
      ∀ X : Finset V, X ⊆ S →
        (crossEdges G X T : ℤ) - (X.card : ℤ) * ((X.card : ℤ) - 1) ≤
          (crossEdges G (S \ X) T : ℤ) := by
    intro S T hST hSTu hScard X hXS
    have hdeg_eq : ∀ v ∈ S, degIn G v T = degIn Gᶜ v S := by
      intro v hv
      have h1 : G.degree v = degIn G v S + degIn G v T := by
        rw [← degIn_univ G v, ← hSTu, degIn_union G v hST]
      have h2 := degIn_add_compl G hv
      have h3 := hreg v
      omega
    have he_eq : crossEdges G S T = 2 * (edgesIn Gᶜ S).card := by
      rw [crossEdges_eq_sum_left, Finset.sum_congr rfl hdeg_eq, sum_degIn_eq_twice_edgesIn]
    have hsumX := sum_degIn_subset_le_edgesIn_add_choose Gᶜ hXS
    have hX_edges : 2 * (edgesIn Gᶜ X).card ≤ X.card * (X.card - 1) := by
      have := edgesIn_add_compl G X; omega
    have hX_cross : crossEdges G X T = ∑ x ∈ X, degIn Gᶜ x S := by
      rw [crossEdges_eq_sum_left]
      exact Finset.sum_congr rfl fun x hx => hdeg_eq x (hXS hx)
    have hsplit : crossEdges G S T = crossEdges G X T + crossEdges G (S \ X) T := by
      rw [crossEdges_eq_sum_left, crossEdges_eq_sum_left, crossEdges_eq_sum_left,
        ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXS]
    have hXmul : ((X.card * (X.card - 1) : ℕ) : ℤ) = (X.card : ℤ) * ((X.card : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos X.card with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos]; simp
    have hineq : 2 * crossEdges G X T ≤ crossEdges G S T + X.card * (X.card - 1) := by omega
    have hineq_z : 2 * (crossEdges G X T : ℤ) ≤
        (crossEdges G S T : ℤ) + ((X.card * (X.card - 1) : ℕ) : ℤ) := by exact_mod_cast hineq
    have hsplit_z : (crossEdges G S T : ℤ) = (crossEdges G X T : ℤ) + (crossEdges G (S \ X) T : ℤ) := by
      exact_mod_cast hsplit
    rw [hXmul] at hineq_z
    linarith
  refine ⟨hmain A' B' hdisj huniv hAcard, ?_, ?_⟩
  · intro v hv
    have h1 := hmain A' B' hdisj huniv hAcard {v} (Finset.singleton_subset_iff.mpr hv)
    have hsplit : crossEdges G A' B' = crossEdges G {v} B' + crossEdges G (A' \ {v}) B' := by
      rw [crossEdges_eq_sum_left, crossEdges_eq_sum_left, crossEdges_eq_sum_left,
        ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv)]
    have hsing : crossEdges G {v} B' = degIn G v B' := by
      rw [crossEdges_eq_sum_left, Finset.sum_singleton]
    simp only [Finset.card_singleton, Nat.cast_one, sub_self, mul_zero, sub_zero] at h1
    omega
  · intro v hv
    have h1 := hmain B' A' hdisj.symm (by rw [Finset.union_comm]; exact huniv) hBcard
      {v} (Finset.singleton_subset_iff.mpr hv)
    have hsplit : crossEdges G B' A' = crossEdges G {v} A' + crossEdges G (B' \ {v}) A' := by
      rw [crossEdges_eq_sum_left, crossEdges_eq_sum_left, crossEdges_eq_sum_left,
        ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv)]
    have hsing : crossEdges G {v} A' = degIn G v A' := by
      rw [crossEdges_eq_sum_left, Finset.sum_singleton]
    rw [crossEdges_comm] at hsplit
    simp only [Finset.card_singleton, Nat.cast_one, sub_self, mul_zero, sub_zero] at h1
    omega

/-! ### Claim 8: Proposition 2.10.2 (Dupper) -/

def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (ε : ℝ),
    G.IsRegularOfDegree D →
    (∃ B : Finset V, B.card = Fintype.card V / 2 ∧
      (crossEdges G B (Finset.univ \ B) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2) →
    (D : ℝ) ≤ (1 / 2 + 4 * ε) * (Fintype.card V : ℝ)

theorem prove_claim_8 : claim_8 := by
  intro V _ _ _ G _ D ε hreg ⟨B, hBcard, hclose⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hε : 0 ≤ ε := by
    have hnn : (0 : ℝ) ≤ (crossEdges G B (Finset.univ \ B) : ℝ) := Nat.cast_nonneg _
    have hsq : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    nlinarith
  rcases Nat.eq_zero_or_pos (Fintype.card V / 2) with h0 | hpos
  · have hn1 : Fintype.card V = 1 := by
      have := Fintype.card_pos (α := V); omega
    obtain ⟨v⟩ := ‹Nonempty V›
    have hD0 : D = 0 := by
      have := hreg v
      have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
      omega
    rw [hD0, hn1]; simp; linarith
  · let A : Finset V := Finset.univ \ B
    have hdisj : Disjoint A B := Finset.sdiff_disjoint
    have huniv : A ∪ B = Finset.univ := by
      rw [Finset.union_comm, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hAne : A.Nonempty := by
      have hcard : A.card + B.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
      exact Finset.card_pos.mp (by omega)
    have h1 := (prove_claim_4 V G D (fun v => (hreg v).ge) A B hdisj huniv hAne hBne).1
    rw [crossEdges_comm] at h1
    have h1r : ((D : ℝ) - (B.card : ℝ) + 1) * (B.card : ℝ) ≤ (crossEdges G B A : ℝ) := by
      exact_mod_cast h1
    have hB_le : (B.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have : 2 * B.card ≤ Fintype.card V := by omega
      have : (2 : ℝ) * (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast this
      linarith
    have hB_ge : (Fintype.card V : ℝ) / 3 ≤ (B.card : ℝ) := by
      have hn2 : 2 ≤ Fintype.card V := by omega
      have : Fintype.card V ≤ 3 * B.card := by omega
      have : (Fintype.card V : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    by_contra hgt
    push_neg at hgt
    have hdiff : 4 * ε * (Fintype.card V : ℝ) + 1 < (D : ℝ) - (B.card : ℝ) + 1 := by linarith
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    have hmul : (4 * ε * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) / 3) <
        ((D : ℝ) - (B.card : ℝ) + 1) * (B.card : ℝ) := by
      have hpos1 : 0 < 4 * ε * (Fintype.card V : ℝ) + 1 := by positivity
      calc (4 * ε * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) / 3)
          ≤ (4 * ε * (Fintype.card V : ℝ) + 1) * (B.card : ℝ) :=
            mul_le_mul_of_nonneg_left hB_ge hpos1.le
        _ < ((D : ℝ) - (B.card : ℝ) + 1) * (B.card : ℝ) :=
            mul_lt_mul_of_pos_right hdiff hBpos
    nlinarith

/-! ### Claim 9: Lemma 3.3.2 (matrix) -/

def claim_9 : Prop :=
  ∀ (q r : ℕ) (η : ℝ), 1 ≤ q → q ≤ 3 → 0 ≤ η → η < 1 →
    ∀ (er : ℕ), (er : ℝ) = η * (r : ℝ) →
    ∀ (a : Fin q → ℕ) (c : Fin r → ℕ),
      (∀ j, c j ≤ 2) →
      (Antitone c ∧ ∀ j₁ j₂ : Fin r, c j₁ ≤ c j₂ + 1) →
      ((∑ i : Fin q, a i) + (∑ j : Fin r, c j) : ℝ) = 2 * (1 + η) * (r : ℝ) →
      (∀ i : Fin q, 31 * (r : ℝ) / 60 ≤ (a i : ℝ) ∧
        (if i.val < 2 then (a i : ℝ) ≤ (r : ℝ) else (a i : ℝ) ≤ 31 * (r : ℝ) / 30)) →
      ∃ M : Fin q → Fin r → ℕ,
        (∀ i j, M i j ≤ 2) ∧
        (∀ i, ∑ j : Fin r, M i j = a i) ∧
        (∀ j : Fin r, c j + ∑ i : Fin q, M i j = if j.val < er then 4 else 2) ∧
        (∀ j : Fin r, 2 - c j ≤ (Finset.univ.filter (fun i : Fin q => M i j = 1)).card)

lemma matrix_greedy_step (r er : ℕ) (her : er ≤ r) (cur : Fin r → ℕ) (A rem : ℕ)
    (hbeta : ∀ j, cur j ≤ 4) (hanti : Antitone cur)
    (hgamma : ∑ j : Fin r, cur j < 2 * r → ∀ j₁ j₂, cur j₁ ≤ cur j₂ + 1)
    (hdelta : 2 * r ≤ ∑ j : Fin r, cur j →
      (∀ j : Fin r, j.val < er → 2 ≤ cur j) ∧ (∀ j : Fin r, er ≤ j.val → cur j = 2))
    (htot : (∑ j : Fin r, cur j) + A + rem = 2 * r + 2 * er)
    (hA_le_sum : 2 * r ≤ (∑ j : Fin r, cur j) + A → ∑ j : Fin r, cur j < 2 * r →
      A ≤ ∑ j : Fin r, cur j)
    (hA_le_r : (∑ j : Fin r, cur j) + A < 2 * r → A ≤ r) :
    ∃ row : Fin r → ℕ,
      (∀ j, row j ≤ 2) ∧
      (∑ j : Fin r, row j = A) ∧
      (∀ j, cur j + row j ≤ 4) ∧
      Antitone (fun j => cur j + row j) ∧
      (∑ j : Fin r, (cur j + row j) < 2 * r → ∀ j₁ j₂, cur j₁ + row j₁ ≤ cur j₂ + row j₂ + 1) ∧
      (2 * r ≤ ∑ j : Fin r, (cur j + row j) →
        (∀ j : Fin r, j.val < er → 2 ≤ cur j + row j) ∧
        (∀ j : Fin r, er ≤ j.val → cur j + row j = 2)) ∧
      (∀ j, cur j < 2 → row j ≤ 1) := by
  by_cases hcase1 : 2 * r ≤ ∑ j : Fin r, cur j
  · obtain ⟨hd1, hd2⟩ := hdelta hcase1
    have hcap_ge : A ≤ ∑ j : Fin r, (4 - cur j) := by
      have hsum_ge : ∑ j : Fin r, cur j + ∑ j : Fin r, (if j.val < er then 4 - cur j else 0) =
          2 * r + 2 * er := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ j : Fin r, cur j + (if j.val < er then 4 - cur j else 0) =
            if j.val < er then 4 else 2 := by
          intro j; split_ifs with hj
          · have := hbeta j; omega
          · exact hd2 j (Nat.le_of_not_lt hj)
        rw [Finset.sum_congr rfl fun j _ => hpt j]
        have hcnt : (Finset.univ.filter (fun j : Fin r => j.val < er)).card = er :=
          card_fin_lt r er her
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hcomp : (Finset.univ.filter (fun j : Fin r => ¬ j.val < er)).card = r - er := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
            (fun j : Fin r => j.val < er)
          rw [Finset.card_univ, Fintype.card_fin, hcnt] at this; omega
        rw [hcnt, hcomp]; omega
      have hle : ∑ j : Fin r, (if j.val < er then 4 - cur j else 0) ≤ ∑ j : Fin r, (4 - cur j) :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> omega
      omega
    have hgreed : ∀ (m : ℕ) (hm : m ≤ r) (cap : Fin r → ℕ) (B : ℕ),
        (∀ j, cap j ≤ 2) → B ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), cap j →
        ∃ row : Fin r → ℕ,
          (∀ j, row j ≤ cap j) ∧
          (∀ j : Fin r, m ≤ j.val → row j = 0) ∧
          (∑ j : Fin r, row j = B) ∧
          (∀ j₁ j₂ : Fin r, j₁ < j₂ → 0 < row j₂ → row j₁ = cap j₁) := by
      intro m
      induction m with
      | zero =>
        intro _ cap B _ hB
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Nat.le_zero] at hB
        subst hB
        exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp,
          fun _ _ _ h => absurd h (lt_irrefl 0)⟩
      | succ m ihm =>
        intro hm cap B hcap hB
        let jm : Fin r := ⟨m, hm⟩
        have hsplit : Finset.univ.filter (fun j : Fin r => j.val < m + 1) =
            insert jm (Finset.univ.filter (fun j : Fin r => j.val < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jm,
            Fin.ext_iff]
          omega
        have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin r => j.val < m) := by simp [jm]
        rw [hsplit, Finset.sum_insert hnotmem] at hB
        let pref := ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), cap j
        by_cases hBle : B ≤ pref
        · obtain ⟨row, h1, h2, h3, h4⟩ := ihm (Nat.le_of_succ_le hm) cap B hcap hBle
          exact ⟨row, h1, fun j hj => h2 j (by omega), h3, h4⟩
        · push_neg at hBle
          let take := B - pref
          have htake : take ≤ cap jm := by omega
          let row : Fin r → ℕ := fun j => if j.val < m then cap j else if j = jm then take else 0
          refine ⟨row, ?_, ?_, ?_, ?_⟩
          · intro j; dsimp [row]; split_ifs with h1 h2
            · exact le_refl _
            · rw [h2]; exact htake
            · exact Nat.zero_le _
          · intro j hj; dsimp [row]; rw [if_neg (by omega), if_neg (by intro h; subst h; simp [jm] at hj)]
          · have hsum : ∑ j : Fin r, row j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), cap j + take := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => j.val < m)]
              have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), row j =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m), cap j :=
                Finset.sum_congr rfl fun j hj => by dsimp [row]; rw [if_pos (Finset.mem_filter.mp hj).2]
              have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val < m), row j = take := by
                rw [Finset.sum_eq_single jm]
                · dsimp [row]; rw [if_neg (by simp [jm]), if_pos rfl]
                · intro j hj hne
                  have hge : ¬ j.val < m := (Finset.mem_filter.mp hj).2
                  dsimp [row]; rw [if_neg hge, if_neg hne]
                · intro hnm; exfalso; apply hnm; simp [jm]
              rw [h1, h2]
            rw [hsum]; omega
          · intro j₁ j₂ hlt hpos
            dsimp [row] at hpos ⊢
            split_ifs at hpos with h2m h2j
            · rw [if_pos (by omega)]
            · subst h2j; rw [if_pos (show j₁.val < m from hlt)]
            · omega
    have hcap_er : A ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < er), (4 - cur j) := by
      have hsum_er : ∑ j : Fin r, cur j + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < er), (4 - cur j) =
          2 * r + 2 * er := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        have hpt : ∀ j : Fin r, cur j + (if j.val < er then 4 - cur j else 0) =
            if j.val < er then 4 else 2 := by
          intro j; split_ifs with hj
          · have := hbeta j; omega
          · exact hd2 j (Nat.le_of_not_lt hj)
        rw [Finset.sum_congr rfl fun j _ => hpt j]
        have hcnt : (Finset.univ.filter (fun j : Fin r => j.val < er)).card = er :=
          card_fin_lt r er her
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hcomp : (Finset.univ.filter (fun j : Fin r => ¬ j.val < er)).card = r - er := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
            (fun j : Fin r => j.val < er)
          rw [Finset.card_univ, Fintype.card_fin, hcnt] at this; omega
        rw [hcnt, hcomp]; omega
      omega
    obtain ⟨row, hle_cap, hzero_ge, hsum_row, hfull⟩ :=
      hgreed er her (fun j => 4 - cur j) A (fun j => by
        by_cases hj : j.val < er
        · have := hd1 j hj; omega
        · have := hd2 j (Nat.le_of_not_lt hj); omega) hcap_er
    refine ⟨row, fun j => ?_, hsum_row, fun j => by have := hle_cap j; have := hbeta j; omega, ?_,
      fun hlt => by rw [Finset.sum_add_distrib] at hlt; omega, ?_, fun j hj => ?_⟩
    · have := hle_cap j
      by_cases hj : j.val < er
      · have := hd1 j hj; omega
      · have := hzero_ge j (Nat.le_of_not_lt hj); omega
    · intro j₁ j₂ hle
      dsimp only
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_refl _
      · by_cases hpos : 0 < row j₂
        · have hf := hfull j₁ j₂ hlt hpos
          have hb1 := hbeta j₁; have hb2 := hbeta j₂; have hc2 := hle_cap j₂
          omega
        · have h0 : row j₂ = 0 := by omega
          have ha := hanti hlt.le
          omega
    · intro _
      refine ⟨fun j hj => by have := hd1 j hj; omega, fun j hj => by
        have := hd2 j hj; have := hzero_ge j hj; omega⟩
    · by_cases hje : j.val < er
      · have := hd1 j hje; omega
      · have := hd2 j (Nat.le_of_not_lt hje); omega
  · push_neg at hcase1
    by_cases hcase2 : 2 * r ≤ (∑ j : Fin r, cur j) + A
    · have hA_le := hA_le_sum hcase2 hcase1
      have hcur_ge_r : r ≤ ∑ j : Fin r, cur j := by omega
      have hgam := hgamma hcase1
      have hcur_12 : ∀ j : Fin r, 1 ≤ cur j ∧ cur j ≤ 2 := by
        intro j
        constructor
        · by_contra h0
          have hj0 : cur j = 0 := by omega
          have hall : ∀ j' : Fin r, cur j' ≤ 1 := fun j' => by have := hgam j' j; omega
          have hsum_le : ∑ j' : Fin r, cur j' ≤ r - 1 := by
            have h1 := Finset.sum_le_sum (s := Finset.univ.erase j) (fun j' _ => hall j')
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj0, zero_add]
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
            exact h1
          omega
        · by_contra h3
          have hj3 : 3 ≤ cur j := by omega
          have hall : ∀ j' : Fin r, 2 ≤ cur j' := fun j' => by have := hgam j j'; omega
          have hsum_ge : 2 * r ≤ ∑ j' : Fin r, cur j' := by
            calc 2 * r = ∑ _j' : Fin r, 2 := by simp [Finset.sum_const, mul_comm]
              _ ≤ ∑ j' : Fin r, cur j' := Finset.sum_le_sum fun j' _ => hall j'
          omega
      let r' : ℕ := (Finset.univ.filter (fun j : Fin r => cur j = 2)).card
      have hr'_lt : r' < r := by
        by_contra hge
        have hr'_le : r' ≤ r := by
          calc r' ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
            _ = r := Fintype.card_fin r
        have hall2 : ∀ j : Fin r, cur j = 2 := by
          have heq := Finset.eq_univ_of_card (Finset.univ.filter (fun j : Fin r => cur j = 2))
            (by change r' = Fintype.card (Fin r); rw [Fintype.card_fin]; omega)
          intro j
          have hj : j ∈ Finset.univ.filter (fun j : Fin r => cur j = 2) := by
            rw [heq]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2
        have hsum2 : ∑ j : Fin r, cur j = 2 * r := by
          calc ∑ j : Fin r, cur j = ∑ _j : Fin r, 2 := Finset.sum_congr rfl fun j _ => hall2 j
            _ = 2 * r := by simp [Finset.sum_const, mul_comm]
        omega
      have hcur_eq : ∀ j : Fin r, cur j = if j.val < r' then 2 else 1 := by
        have hset : Finset.univ.filter (fun j : Fin r => cur j = 2) =
            Finset.univ.filter (fun j : Fin r => j.val < r') := by
          have hcard2 : (Finset.univ.filter (fun j : Fin r => j.val < r')).card = r' :=
            card_fin_lt r r' hr'_lt.le
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard2])
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; push_neg at hge
          have hsub : Finset.univ.filter (fun k : Fin r => k.val ≤ j.val) ⊆
              Finset.univ.filter (fun k : Fin r => cur k = 2) := by
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            have ha := hanti (show k ≤ j from hk.2)
            have hc := hcur_12 k
            exact ⟨Finset.mem_univ _, by omega⟩
          have hc1 : (Finset.univ.filter (fun k : Fin r => k.val ≤ j.val)).card = j.val + 1 :=
            card_fin_le r j.val j.isLt
          have hle := Finset.card_le_card hsub
          rw [hc1] at hle
          change j.val + 1 ≤ r' at hle
          omega
        intro j
        by_cases hj : j.val < r'
        · rw [if_pos hj]
          have hmem : j ∈ Finset.univ.filter (fun k : Fin r => k.val < r') := by simp [hj]
          rw [← hset] at hmem; exact (Finset.mem_filter.mp hmem).2
        · rw [if_neg hj]
          have hnot : j ∉ Finset.univ.filter (fun k : Fin r => k.val < r') := by simp [hj]
          rw [← hset] at hnot
          have hne2 : cur j ≠ 2 := fun h => hnot (by simp [h])
          have := hcur_12 j; omega
      have hsum_cur : ∑ j : Fin r, cur j = r + r' := by
        rw [Finset.sum_congr rfl fun j _ => hcur_eq j, Finset.sum_ite,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hcnt : (Finset.univ.filter (fun j : Fin r => j.val < r')).card = r' :=
          card_fin_lt r r' hr'_lt.le
        have hcomp : (Finset.univ.filter (fun j : Fin r => ¬ j.val < r')).card = r - r' := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
            (fun j : Fin r => j.val < r')
          rw [Finset.card_univ, Fintype.card_fin, hcnt] at this; omega
        rw [hcnt, hcomp]; omega
      let extra : ℕ := A - (r - r')
      have hextra_le : extra ≤ 2 * r' := by omega
      have hextra_le_er : extra ≤ 2 * er := by omega
      let q2 : ℕ := extra / 2
      let rem2 : ℕ := extra % 2
      let row : Fin r → ℕ := fun j =>
        if r' ≤ j.val then 1
        else if j.val < q2 then 2
        else if j.val = q2 then rem2
        else 0
      have hsum_row : ∑ j : Fin r, row j = A := by
        have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => r' ≤ j.val), row j = r - r' := by
          have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin r => r' ≤ j.val), row j =
              ∑ _j ∈ Finset.univ.filter (fun j : Fin r => r' ≤ j.val), 1 :=
            Finset.sum_congr rfl fun j hj => by dsimp [row]; rw [if_pos (Finset.mem_filter.mp hj).2]
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one, card_fin_ge r r' hr'_lt.le]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ r' ≤ j.val), row j = extra := by
          have hlt_eq : Finset.univ.filter (fun j : Fin r => ¬ r' ≤ j.val) =
              Finset.univ.filter (fun j : Fin r => j.val < r') := by ext j; simp
          rw [hlt_eq]
          have hq2_le : q2 ≤ r' := by omega
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin r => j.val < q2)]
          have ha : ∑ j ∈ (Finset.univ.filter (fun j : Fin r => j.val < r')).filter
              (fun j : Fin r => j.val < q2), row j = 2 * q2 := by
            have hf : (Finset.univ.filter (fun j : Fin r => j.val < r')).filter
                (fun j : Fin r => j.val < q2) = Finset.univ.filter (fun j : Fin r => j.val < q2) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hf]
            have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < q2), row j =
                ∑ _j ∈ Finset.univ.filter (fun j : Fin r => j.val < q2), 2 :=
              Finset.sum_congr rfl fun j hj => by
                have hlt : j.val < q2 := (Finset.mem_filter.mp hj).2
                dsimp [row]; rw [if_neg (by omega), if_pos hlt]
            rw [hcongr, Finset.sum_const, smul_eq_mul, card_fin_lt r q2 (by omega)]
            ring
          have hb : ∑ j ∈ (Finset.univ.filter (fun j : Fin r => j.val < r')).filter
              (fun j : Fin r => ¬ j.val < q2), row j = rem2 := by
            by_cases hrem0 : rem2 = 0
            · rw [hrem0]
              refine Finset.sum_eq_zero fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              dsimp [row]; rw [if_neg (by omega), if_neg hj.2]; split_ifs <;> omega
            · have hq2_lt : q2 < r' := by omega
              let jq : Fin r := ⟨q2, by omega⟩
              rw [Finset.sum_eq_single jq]
              · dsimp [row]; rw [if_neg (by simp [jq]; omega), if_neg (by simp [jq]), if_pos rfl]
              · intro j hj hne
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                dsimp [row]
                rw [if_neg (by omega), if_neg hj.2, if_neg (fun h => hne (Fin.ext h))]
              · intro hnm; exfalso; apply hnm; simp [jq, hq2_lt]
          rw [ha, hb]; omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => r' ≤ j.val), h1, h2]
        omega
      refine ⟨row, fun j => by dsimp [row]; split_ifs <;> omega, hsum_row,
        fun j => by rw [hcur_eq j]; dsimp [row]; split_ifs <;> omega, ?_,
        fun hlt => by rw [Finset.sum_add_distrib, hsum_row] at hlt; omega, ?_,
        fun j hj => by rw [hcur_eq j] at hj; dsimp [row]; split_ifs at hj ⊢ <;> omega⟩
      · intro j₁ j₂ hle
        dsimp only; rw [hcur_eq j₁, hcur_eq j₂]; dsimp [row]; split_ifs <;> omega
      · intro _
        refine ⟨fun j _ => by rw [hcur_eq j]; dsimp [row]; split_ifs <;> omega, fun j hj => ?_⟩
        rw [hcur_eq j]; dsimp [row]
        split_ifs <;> omega
    · push_neg at hcase2
      have hA_le := hA_le_r hcase2
      have hgam := hgamma hcase1
      have hex_lo : ∃ cmin : ℕ, cmin ≤ 1 ∧ ∀ j : Fin r, cur j = cmin ∨ cur j = cmin + 1 := by
        by_cases h0 : ∃ j : Fin r, cur j = 0
        · obtain ⟨j₀, hj₀⟩ := h0
          refine ⟨0, Nat.zero_le 1, fun j => ?_⟩
          have := hgam j j₀; omega
        · push_neg at h0
          by_cases h1 : ∃ j : Fin r, cur j = 1
          · obtain ⟨j₁, hj₁⟩ := h1
            refine ⟨1, le_refl 1, fun j => ?_⟩
            have := hgam j j₁; have := h0 j; omega
          · push_neg at h1
            have hall2 : ∀ j : Fin r, 2 ≤ cur j := fun j => by
              have := h0 j; have := h1 j; omega
            have hsum_ge : 2 * r ≤ ∑ j : Fin r, cur j := by
              calc 2 * r = ∑ _j : Fin r, 2 := by simp [Finset.sum_const, mul_comm]
                _ ≤ ∑ j : Fin r, cur j := Finset.sum_le_sum fun j _ => hall2 j
            omega
      obtain ⟨cmin, hcmin1, hcur_vals⟩ := hex_lo
      let k : ℕ := (Finset.univ.filter (fun j : Fin r => cur j = cmin + 1)).card
      have hk_le : k ≤ r := by
        calc k ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
          _ = r := Fintype.card_fin r
      have hcur_eq : ∀ j : Fin r, cur j = if j.val < k then cmin + 1 else cmin := by
        have hset : Finset.univ.filter (fun j : Fin r => cur j = cmin + 1) =
            Finset.univ.filter (fun j : Fin r => j.val < k) := by
          have hcardk : (Finset.univ.filter (fun j : Fin r => j.val < k)).card = k :=
            card_fin_lt r k hk_le
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcardk])
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; push_neg at hge
          have hsub : Finset.univ.filter (fun u : Fin r => u.val ≤ j.val) ⊆
              Finset.univ.filter (fun u : Fin r => cur u = cmin + 1) := by
            intro u hu
            rw [Finset.mem_filter] at hu ⊢
            have ha := hanti (show u ≤ j from hu.2)
            rcases hcur_vals u with h | h <;> exact ⟨Finset.mem_univ _, by omega⟩
          have hc1 : (Finset.univ.filter (fun u : Fin r => u.val ≤ j.val)).card = j.val + 1 :=
            card_fin_le r j.val j.isLt
          have hle := Finset.card_le_card hsub
          rw [hc1] at hle
          change j.val + 1 ≤ k at hle
          omega
        intro j
        by_cases hj : j.val < k
        · rw [if_pos hj]
          have hmem : j ∈ Finset.univ.filter (fun u : Fin r => u.val < k) := by simp [hj]
          rw [← hset] at hmem; exact (Finset.mem_filter.mp hmem).2
        · rw [if_neg hj]
          have hnot : j ∉ Finset.univ.filter (fun u : Fin r => u.val < k) := by simp [hj]
          rw [← hset] at hnot
          have hne : cur j ≠ cmin + 1 := fun h => hnot (by simp [h])
          rcases hcur_vals j with h | h
          · exact h
          · exact absurd h hne
      let row : Fin r → ℕ := fun j =>
        if A ≤ r - k then
          if k ≤ j.val ∧ j.val < k + A then 1 else 0
        else
          if k ≤ j.val ∨ j.val < A - (r - k) then 1 else 0
      have hsum_row : ∑ j : Fin r, row j = A := by
        dsimp [row]
        split_ifs with hAle
        · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
            card_fin_Ico r k (k + A) (by omega) (by omega)]
          omega
        · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
          have hcard_lt : (Finset.univ.filter (fun j : Fin r => j.val < A - (r - k))).card = A - (r - k) :=
            card_fin_lt r (A - (r - k)) (by omega)
          have hcard_ge : (Finset.univ.filter (fun j : Fin r => k ≤ j.val)).card = r - k :=
            card_fin_ge r k hk_le
          have hU : Finset.univ.filter (fun j : Fin r => k ≤ j.val ∨ j.val < A - (r - k)) =
              Finset.univ.filter (fun j : Fin r => k ≤ j.val) ∪
              Finset.univ.filter (fun j : Fin r => j.val < A - (r - k)) := by
            ext j; simp
          rw [hU, Finset.card_union_of_disjoint]
          · rw [hcard_ge, hcard_lt]; omega
          · rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      refine ⟨row, fun j => by dsimp [row]; split_ifs <;> omega, hsum_row,
        fun j => by rw [hcur_eq j]; dsimp [row]; split_ifs <;> omega, ?_, ?_,
        fun hge => by rw [Finset.sum_add_distrib, hsum_row] at hge; omega,
        fun j _ => by dsimp [row]; split_ifs <;> omega⟩
      · intro j₁ j₂ hle
        dsimp only; rw [hcur_eq j₁, hcur_eq j₂]; dsimp [row]; split_ifs <;> omega
      · intro _ j₁ j₂
        rw [hcur_eq j₁, hcur_eq j₂]; dsimp [row]; split_ifs <;> omega

theorem prove_claim_9 : claim_9 := by
  intro q r η hq1 hq3 hη0 hη1 er her a c hc2 ⟨hc_anti, hc_diff⟩ htot ha_bd
  have her_le : er ≤ r := by
    have : (er : ℝ) ≤ (r : ℝ) := by rw [her]; nlinarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
    exact_mod_cast this
  have htot_nat : (∑ i : Fin q, a i) + (∑ j : Fin r, c j) = 2 * r + 2 * er := by
    have h1 : (((∑ i : Fin q, a i) + (∑ j : Fin r, c j) : ℕ) : ℝ) = ((2 * r + 2 * er : ℕ) : ℝ) := by
      push_cast at htot ⊢
      rw [her]
      linarith
    exact_mod_cast h1
  have ha_le_r : ∀ i : Fin q, i.val < 2 → a i ≤ r := fun i hi => by
    have h := (ha_bd i).2; rw [if_pos hi] at h; exact_mod_cast h
  have hstep_all : ∀ (k : ℕ) (hk : k ≤ q),
      ∃ M : Fin k → Fin r → ℕ,
        (∀ i j, M i j ≤ 2) ∧
        (∀ i : Fin k, ∑ j : Fin r, M i j = a ⟨i.val, by omega⟩) ∧
        (∀ j : Fin r, c j + ∑ i : Fin k, M i j ≤ 4) ∧
        Antitone (fun j => c j + ∑ i : Fin k, M i j) ∧
        (∑ j : Fin r, (c j + ∑ i : Fin k, M i j) < 2 * r →
          ∀ j₁ j₂, c j₁ + ∑ i : Fin k, M i j₁ ≤ c j₂ + ∑ i : Fin k, M i j₂ + 1) ∧
        (2 * r ≤ ∑ j : Fin r, (c j + ∑ i : Fin k, M i j) →
          (∀ j : Fin r, j.val < er → 2 ≤ c j + ∑ i : Fin k, M i j) ∧
          (∀ j : Fin r, er ≤ j.val → c j + ∑ i : Fin k, M i j = 2)) ∧
        (∀ (i : Fin k) (j : Fin r),
          c j + ∑ i' ∈ Finset.univ.filter (fun i' : Fin k => i'.val < i.val), M i' j < 2 →
          M i j ≤ 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun j => by simp; have := hc2 j; omega,
        fun j₁ j₂ h => by simp; exact hc_anti h,
        fun _ j₁ j₂ => by simp; exact hc_diff j₁ j₂,
        fun hge => ?_, fun i => i.elim0⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hge ⊢
      have hall2 : ∀ j : Fin r, c j = 2 := by
        by_contra hne; push_neg at hne
        obtain ⟨j₀, hj₀⟩ := hne
        have hlt : c j₀ < 2 := by have := hc2 j₀; omega
        have hsum_lt : ∑ j : Fin r, c j < 2 * r := by
          calc ∑ j : Fin r, c j = c j₀ + ∑ j ∈ Finset.univ.erase j₀, c j :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
            _ < 2 + ∑ _j ∈ Finset.univ.erase j₀, 2 := by
                have hle := Finset.sum_le_sum (s := Finset.univ.erase j₀) fun j _ => hc2 j
                omega
            _ = 2 * r := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                have hrpos : 1 ≤ r := by
                  have := j₀.isLt; omega
                omega
        omega
      exact ⟨fun j _ => by rw [hall2 j], fun j _ => hall2 j⟩
    | succ k ihk =>
      intro hk
      obtain ⟨Mprev, hM2, hMsum, hbeta, hanti, hgamma, hdelta, hrho⟩ := ihk (Nat.le_of_succ_le hk)
      let cur : Fin r → ℕ := fun j => c j + ∑ i : Fin k, Mprev i j
      let ik : Fin q := ⟨k, hk⟩
      have hsum_cur : ∑ j : Fin r, cur j = ∑ j : Fin r, c j + ∑ i : Fin k, a ⟨i.val, by omega⟩ := by
        dsimp [cur]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun i _ => hMsum i
      have hrem_eq : ∃ rem, (∑ j : Fin r, cur j) + a ik + rem = 2 * r + 2 * er := by
        have hsum_le : ∑ i : Fin k, a ⟨i.val, by omega⟩ + a ik ≤ ∑ i : Fin q, a i := by
          have hsub : Finset.univ.filter (fun i : Fin q => i.val < k + 1) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset hsub (f := a)
          have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val < k + 1), a i =
              ∑ i : Fin k, a ⟨i.val, by omega⟩ + a ik := by
            have hU : Finset.univ.filter (fun i : Fin q => i.val < k + 1) =
                insert ik (Finset.univ.filter (fun i : Fin q => i.val < k)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                ik, Fin.ext_iff]; omega
            rw [hU, Finset.sum_insert (by simp [ik]), add_comm]
            congr 1
            refine Finset.sum_bij (fun (i : Fin q) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
            · intro i _; exact ⟨⟨i.val, by omega⟩, by simp [i.isLt], by ext; rfl⟩
            · intro i _; rfl
          rw [hsplit] at hle; exact hle
        exact ⟨∑ i : Fin q, a i - (∑ i : Fin k, a ⟨i.val, by omega⟩ + a ik), by omega⟩
      obtain ⟨rem, hrem⟩ := hrem_eq
      have hA_le_sum : 2 * r ≤ (∑ j : Fin r, cur j) + a ik → ∑ j : Fin r, cur j < 2 * r →
          a ik ≤ ∑ j : Fin r, cur j := by
        intro hge hlt
        by_cases hk2 : k < 2
        · have har := ha_le_r ik hk2
          omega
        · have hk_eq : k = 2 := by omega
          have h0 : (0 : ℕ) < q := by omega
          have h1 : (1 : ℕ) < q := by omega
          have hsum2 : a ⟨0, h0⟩ + a ⟨1, h1⟩ ≤ ∑ i : Fin k, a ⟨i.val, by omega⟩ := by
            have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset hsub (f := fun i : Fin k => a ⟨i.val, by omega⟩)
            rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)] at hle
            exact hle
          have hb0 := (ha_bd ⟨0, h0⟩).1
          have hb1 := (ha_bd ⟨1, h1⟩).1
          have hb2 := (ha_bd ik).2
          rw [if_neg (by dsimp [ik]; omega)] at hb2
          have h2le : (a ik : ℝ) ≤ (a ⟨0, h0⟩ : ℝ) + (a ⟨1, h1⟩ : ℝ) := by linarith
          have h2nat : a ik ≤ a ⟨0, h0⟩ + a ⟨1, h1⟩ := by exact_mod_cast h2le
          omega
      have hA_le_r : (∑ j : Fin r, cur j) + a ik < 2 * r → a ik ≤ r := by
        intro hlt
        have hklt : k + 1 < q := by
          by_contra hge
          have hkq : k + 1 = q := by omega
          have hU : Finset.univ.filter (fun i : Fin q => i.val < k + 1) = Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have := i.isLt; omega
          have hU2 : Finset.univ.filter (fun i : Fin q => i.val < k + 1) =
              insert ik (Finset.univ.filter (fun i : Fin q => i.val < k)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              ik, Fin.ext_iff]; omega
          have hsum_eq : ∑ i : Fin k, a ⟨i.val, by omega⟩ + a ik = ∑ i : Fin q, a i := by
            rw [← hU, hU2, Finset.sum_insert (by simp [ik]), add_comm]
            congr 1
            refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_ ?_
            · intro i _; simp [i.isLt]
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
            · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
            · intro i _; rfl
          omega
        exact ha_le_r ik (by dsimp [ik]; omega)
      obtain ⟨row, hrow2, hrowsum, hbeta', hanti', hgamma', hdelta', hrho'⟩ :=
        matrix_greedy_step r er her_le cur (a ik) rem hbeta hanti hgamma hdelta hrem hA_le_sum hA_le_r
      let Mnew : Fin (k + 1) → Fin r → ℕ := fun i =>
        if hi : i.val < k then Mprev ⟨i.val, hi⟩ else row
      have hsum_new : ∀ j : Fin r, c j + ∑ i : Fin (k + 1), Mnew i j = cur j + row j := by
        intro j
        rw [Fin.sum_univ_castSucc]
        have hprev : ∑ i : Fin k, Mnew i.castSucc j = ∑ i : Fin k, Mprev i j :=
          Finset.sum_congr rfl fun i _ => by
            dsimp [Mnew]; split_ifs with hi
            · rfl
            · exact absurd i.isLt hi
        have hlast : Mnew (Fin.last k) j = row j := by
          dsimp [Mnew]; split_ifs with hi
          · simp at hi
          · rfl
        rw [hprev, hlast]; dsimp [cur]; omega
      refine ⟨Mnew, ?_, ?_, fun j => by rw [hsum_new j]; exact hbeta' j,
        fun j₁ j₂ h => by dsimp only; rw [hsum_new j₁, hsum_new j₂]; exact hanti' h,
        fun hlt j₁ j₂ => by
          simp_rw [hsum_new] at hlt ⊢; exact hgamma' hlt j₁ j₂,
        fun hge => by
          simp_rw [hsum_new] at hge ⊢; exact hdelta' hge, ?_⟩
      · intro i j; dsimp [Mnew]; split_ifs with hi
        · exact hM2 ⟨i.val, hi⟩ j
        · exact hrow2 j
      · intro i; dsimp [Mnew]; split_ifs with hi
        · exact hMsum ⟨i.val, hi⟩
        · have heq : i.val = k := by omega
          have : (⟨i.val, by omega⟩ : Fin q) = ik := Fin.ext heq
          rw [this]; exact hrowsum
      · intro i j hlt
        by_cases hi : i.val < k
        · have hprev_sum : ∑ i' ∈ Finset.univ.filter (fun i' : Fin (k + 1) => i'.val < i.val), Mnew i' j =
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin k => i'.val < i.val), Mprev i' j := by
            refine Finset.sum_bij (fun (i' : Fin (k + 1)) h =>
              (⟨i'.val, by have := (Finset.mem_filter.mp h).2; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
            · intro i' hi'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢; exact hi'
            · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
            · intro i' hi'
              exact ⟨⟨i'.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢; exact hi',
                by ext; rfl⟩
            · intro i' hi'
              have hlt' : i'.val < k := by have := (Finset.mem_filter.mp hi').2; omega
              dsimp [Mnew]; rw [dif_pos hlt']
          rw [hprev_sum] at hlt
          dsimp [Mnew]; rw [dif_pos hi]
          exact hrho ⟨i.val, hi⟩ j hlt
        · have hik : i.val = k := by omega
          have hprev_sum : ∑ i' ∈ Finset.univ.filter (fun i' : Fin (k + 1) => i'.val < i.val), Mnew i' j =
              ∑ i' : Fin k, Mprev i' j := by
            refine Finset.sum_bij (fun (i' : Fin (k + 1)) h =>
              (⟨i'.val, by have := (Finset.mem_filter.mp h).2; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
            · intro i' _
              exact ⟨⟨i'.val, by omega⟩, by simp [hik, i'.isLt], by ext; rfl⟩
            · intro i' hi'
              have hlt' : i'.val < k := by have := (Finset.mem_filter.mp hi').2; omega
              dsimp [Mnew]; rw [dif_pos hlt']
          rw [hprev_sum] at hlt
          dsimp [Mnew]; rw [dif_neg hi]
          exact hrho' j hlt
  obtain ⟨M, hM2, hMsum, hbeta, _, _, hdelta, hrho⟩ := hstep_all q (le_refl q)
  have hsum_all : ∑ j : Fin r, (c j + ∑ i : Fin q, M i j) = 2 * r + 2 * er := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ => hMsum i]
    simp only [Fin.eta]
    omega
  obtain ⟨hd1, hd2⟩ := hdelta (by omega)
  have hcol_eq : ∀ j : Fin r, c j + ∑ i : Fin q, M i j = if j.val < er then 4 else 2 := by
    have hle_tar : ∀ j : Fin r, c j + ∑ i : Fin q, M i j ≤ if j.val < er then 4 else 2 := by
      intro j; split_ifs with hj
      · exact hbeta j
      · exact (hd2 j (Nat.le_of_not_lt hj)).le
    have hsum_tar : ∑ j : Fin r, (if j.val < er then 4 else 2) = 2 * r + 2 * er := by
      have hcnt : (Finset.univ.filter (fun j : Fin r => j.val < er)).card = er :=
        card_fin_lt r er her_le
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hcomp : (Finset.univ.filter (fun j : Fin r => ¬ j.val < er)).card = r - er := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
          (fun j : Fin r => j.val < er)
        rw [Finset.card_univ, Fintype.card_fin, hcnt] at this; omega
      rw [hcnt, hcomp]; omega
    intro j
    by_contra hne
    have hlt : c j + ∑ i : Fin q, M i j < if j.val < er then 4 else 2 :=
      lt_of_le_of_ne (hle_tar j) hne
    have hsum_lt : ∑ j' : Fin r, (c j' + ∑ i : Fin q, M i j') <
        ∑ j' : Fin r, (if j'.val < er then 4 else 2) :=
      Finset.sum_lt_sum (fun j' _ => hle_tar j') ⟨j, Finset.mem_univ j, hlt⟩
    omega
  refine ⟨M, hM2, hMsum, hcol_eq, fun j => ?_⟩
  have hge2 : 2 ≤ c j + ∑ i : Fin q, M i j := by
    rw [hcol_eq j]; split_ifs <;> omega
  have hgrow : ∀ (k : ℕ) (hk : k ≤ q),
      min 2 (c j + ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val < k), M i j) ≤
      c j + (Finset.univ.filter (fun i : Fin q => i.val < k ∧ M i j = 1)).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      let ik : Fin q := ⟨k, hk⟩
      have hU1 : Finset.univ.filter (fun i : Fin q => i.val < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin q => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          ik, Fin.ext_iff]; omega
      rw [hU1, Finset.sum_insert (by simp [ik])]
      have hih := ih (Nat.le_of_succ_le hk)
      by_cases hlt2 : c j + ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val < k), M i j < 2
      · have hle1 : M ik j ≤ 1 := hrho ik j hlt2
        by_cases hM1 : M ik j = 1
        · have hU2 : Finset.univ.filter (fun i : Fin q => i.val < k + 1 ∧ M i j = 1) =
              insert ik (Finset.univ.filter (fun i : Fin q => i.val < k ∧ M i j = 1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              ik, Fin.ext_iff]
            constructor
            · rintro ⟨hlt, hm⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
              · exact Or.inr ⟨h, hm⟩
              · exact Or.inl h
            · rintro (h | ⟨hlt, hm⟩)
              · exact ⟨by omega, by have : i = ik := Fin.ext h; rw [this]; exact hM1⟩
              · exact ⟨by omega, hm⟩
          rw [hU2, Finset.card_insert_of_notMem (by simp [ik])]
          omega
        · have hM0 : M ik j = 0 := by omega
          have hsub : Finset.univ.filter (fun i : Fin q => i.val < k ∧ M i j = 1) ⊆
              Finset.univ.filter (fun i : Fin q => i.val < k + 1 ∧ M i j = 1) := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨by omega, hi.2⟩
          have hc := Finset.card_le_card hsub
          omega
      · have hsub : Finset.univ.filter (fun i : Fin q => i.val < k ∧ M i j = 1) ⊆
            Finset.univ.filter (fun i : Fin q => i.val < k + 1 ∧ M i j = 1) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨by omega, hi.2⟩
        have hc := Finset.card_le_card hsub
        omega
  have hgq := hgrow q (le_refl q)
  have hf1 : Finset.univ.filter (fun i : Fin q => i.val < q) = Finset.univ := by
    ext i; simp [i.isLt]
  have hf2 : Finset.univ.filter (fun i : Fin q => i.val < q ∧ M i j = 1) =
      Finset.univ.filter (fun i : Fin q => M i j = 1) := by
    ext i; simp [i.isLt]
  rw [hf1, hf2] at hgq
  omega

/-! ### Claim 10: Proposition 4.2.1 (edge_number) -/

def claim_10 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A A0 B B0 : Finset V) (D D' : ℕ),
    IsFourPartition A A0 B B0 →
    A.card = B.card →
    (∀ v ∈ A0 ∪ B0, H.degree v = D) →
    (∀ v ∈ A ∪ B, H.degree v = D') →
    ((edgesIn H (A0 ∪ A)).card : ℝ) - ((edgesIn H (B0 ∪ B)).card : ℝ) =
      (((A0 ∪ A).card : ℝ) - ((B0 ∪ B).card : ℝ)) * (D : ℝ) / 2

theorem prove_claim_10 : claim_10 := by
  intro V _ _ H _ A A0 B B0 D D' ⟨hAA0, hAB, hAB0, hA0B, hA0B0, hBB0, huniv⟩ hcard hdeg0 hdeg1
  let A' : Finset V := A0 ∪ A
  let B' : Finset V := B0 ∪ B
  have hdisj : Disjoint A' B' := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hA0B0, hA0B⟩, ⟨hAB0, hAB⟩⟩
  have hA'B' : A' ∪ B' = Finset.univ := by
    rw [← huniv]; ext v; simp only [A', B', Finset.mem_union]; tauto
  have hsumA := sum_deg_eq_twice_edgesIn_add_crossEdges H hdisj hA'B'
  have hsumB := sum_deg_eq_twice_edgesIn_add_crossEdges H hdisj.symm (by rw [Finset.union_comm]; exact hA'B')
  rw [crossEdges_comm] at hsumB
  have hvalA : ∑ v ∈ A', H.degree v = A0.card * D + A.card * D' := by
    dsimp [A']
    rw [Finset.sum_union hAA0.symm]
    have h1 : ∑ v ∈ A0, H.degree v = A0.card * D := by
      calc ∑ v ∈ A0, H.degree v = ∑ _v ∈ A0, D :=
            Finset.sum_congr rfl fun v hv => hdeg0 v (Finset.mem_union_left B0 hv)
        _ = A0.card * D := by simp [Finset.sum_const]
    have h2 : ∑ v ∈ A, H.degree v = A.card * D' := by
      calc ∑ v ∈ A, H.degree v = ∑ _v ∈ A, D' :=
            Finset.sum_congr rfl fun v hv => hdeg1 v (Finset.mem_union_left B hv)
        _ = A.card * D' := by simp [Finset.sum_const]
    rw [h1, h2]
  have hvalB : ∑ v ∈ B', H.degree v = B0.card * D + B.card * D' := by
    dsimp [B']
    rw [Finset.sum_union hBB0.symm]
    have h1 : ∑ v ∈ B0, H.degree v = B0.card * D := by
      calc ∑ v ∈ B0, H.degree v = ∑ _v ∈ B0, D :=
            Finset.sum_congr rfl fun v hv => hdeg0 v (Finset.mem_union_right A0 hv)
        _ = B0.card * D := by simp [Finset.sum_const]
    have h2 : ∑ v ∈ B, H.degree v = B.card * D' := by
      calc ∑ v ∈ B, H.degree v = ∑ _v ∈ B, D' :=
            Finset.sum_congr rfl fun v hv => hdeg1 v (Finset.mem_union_right A hv)
        _ = B.card * D' := by simp [Finset.sum_const]
    rw [h1, h2]
  have hA'c : A'.card = A0.card + A.card := Finset.card_union_of_disjoint hAA0.symm
  have hB'c : B'.card = B0.card + B.card := Finset.card_union_of_disjoint hBB0.symm
  have h1 : (A0.card : ℝ) * (D : ℝ) + (A.card : ℝ) * (D' : ℝ) =
      2 * ((edgesIn H A').card : ℝ) + (crossEdges H A' B' : ℝ) := by
    rw [hvalA] at hsumA; exact_mod_cast hsumA
  have h2 : (B0.card : ℝ) * (D : ℝ) + (B.card : ℝ) * (D' : ℝ) =
      2 * ((edgesIn H B').card : ℝ) + (crossEdges H A' B' : ℝ) := by
    rw [hvalB] at hsumB; exact_mod_cast hsumB
  have h3 : (A'.card : ℝ) = (A0.card : ℝ) + (A.card : ℝ) := by exact_mod_cast hA'c
  have h4 : (B'.card : ℝ) = (B0.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hB'c
  have h5 : (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hcard
  nlinarith

/-! ### Claim 11: Proposition 4.2.2 (keepbalance) -/

def claim_11 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A A0 B B0 A0' B0' : Finset V) (D : ℤ),
    IsFourPartition A A0 B B0 →
    Disjoint A0' B0' → A0' ∪ B0' = A0 ∪ B0 →
    IsBalanced H A A0 B B0 D →
    IsBalanced H A A0' B B0' D

lemma edgesIn_insert_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {v : V} (hv : v ∉ S) :
    (edgesIn H (insert v S)).card = (edgesIn H S).card + degIn H v S := by
  have hU : edgesIn H (insert v S) =
      edgesIn H S ∪ (S.filter (fun u => H.Adj v u)).image (fun u => s(v, u)) := by
    ext e; unfold edgesIn
    simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨hadj, hmem⟩
        have ha := hmem a (Sym2.mem_mk_left a b)
        have hb := hmem b (Sym2.mem_mk_right a b)
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | haS
        · rcases hb with rfl | hbS
          · exact absurd hadj (H.loopless.irrefl _)
          · exact Or.inr ⟨b, ⟨hbS, hadj⟩, rfl⟩
        · rcases hb with rfl | hbS
          · exact Or.inr ⟨a, ⟨haS, (H.adj_comm a b).mp hadj⟩, Sym2.eq_swap⟩
          · refine Or.inl ⟨hadj, fun u hu => ?_⟩
            rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      · rintro (⟨hadj, hmem⟩ | ⟨u, ⟨huS, hadj⟩, heq⟩)
        · exact ⟨hadj, fun u hu => Finset.mem_insert_of_mem (hmem u hu)⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hadj, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem huS
          · refine ⟨(H.adj_comm v u).mp hadj, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Finset.mem_insert_of_mem huS
            · exact Finset.mem_insert_self _ _
  have hdisj : Disjoint (edgesIn H S) ((S.filter (fun u => H.Adj v u)).image (fun u => s(v, u))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
    unfold edgesIn at h1
    exact hv ((Finset.mem_filter.mp h1).2 v (Sym2.mem_mk_left v u))
  have hinj : ((S.filter (fun u => H.Adj v u)).image (fun u => s(v, u))).card = degIn H v S := by
    unfold degIn
    refine Finset.card_image_of_injOn fun u₁ _ u₂ _ heq => ?_
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  rw [hU, Finset.card_union_of_disjoint hdisj, hinj]

theorem prove_claim_11 : claim_11 := by
  intro V _ _ H _ A A0 B B0 A0' B0' D hpart hdisj' hunion' hbal
  have hstep : ∀ (X Y : Finset V) (v : V),
      IsFourPartition A X B Y → v ∈ Y → IsBalanced H A X B Y D →
      IsBalanced H A (insert v X) B (Y.erase v) D := by
    intro X Y v ⟨hAX, hAB, hAY, hXB, hXY, hBY, huniv⟩ hvY ⟨hB1, hB2⟩
    have hvX : v ∉ X := Finset.disjoint_right.mp hXY hvY
    have hvA : v ∉ A := Finset.disjoint_right.mp hAY hvY
    have hvB : v ∉ B := Finset.disjoint_right.mp hBY hvY
    have hvXA : v ∉ X ∪ A := by simp [hvX, hvA]
    have hvYB : v ∉ Y.erase v ∪ B := by simp [hvB]
    have hins1 : insert v X ∪ A = insert v (X ∪ A) := by ext u; simp
    have hins2 : Y ∪ B = insert v (Y.erase v ∪ B) := by
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases huv : u = v
      · subst huv; simp [hvY]
      · simp [huv]
    have he1 := edgesIn_insert_eq H hvXA
    have he2 := edgesIn_insert_eq H hvYB
    have hdisj_all : Disjoint (X ∪ A) (Y ∪ B) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hXY, hXB⟩, ⟨hAY, hAB⟩⟩
    have huniv_all : (X ∪ A) ∪ (Y ∪ B) = Finset.univ := by
      rw [← huniv]; ext u; simp only [Finset.mem_union]; tauto
    have hdeg_split : H.degree v = degIn H v (X ∪ A) + degIn H v (Y.erase v ∪ B) := by
      have h1 : H.degree v = degIn H v (X ∪ A) + degIn H v (Y ∪ B) := by
        rw [← degIn_univ H v, ← huniv_all, degIn_union H v hdisj_all]
      have h2 : degIn H v (Y ∪ B) = degIn H v (Y.erase v ∪ B) := by
        unfold degIn; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨hu, hadj⟩
          have hne : u ≠ v := (H.ne_of_adj hadj).symm
          exact ⟨hu.elim (fun h => Or.inl ⟨hne, h⟩) Or.inr, hadj⟩
        · rintro ⟨hu, hadj⟩
          exact ⟨hu.elim (fun h => Or.inl h.2) Or.inr, hadj⟩
      rw [h1, h2]
    have hvdeg : (H.degree v : ℤ) = D := hB2 v (Finset.mem_union_right X hvY)
    have hdeg_r : (degIn H v (X ∪ A) : ℝ) + (degIn H v (Y.erase v ∪ B) : ℝ) = (D : ℝ) := by
      have h1 : ((degIn H v (X ∪ A) + degIn H v (Y.erase v ∪ B) : ℕ) : ℤ) = D := by
        rw [← hdeg_split]; exact hvdeg
      exact_mod_cast h1
    have he1_r : ((edgesIn H (insert v X ∪ A)).card : ℝ) =
        ((edgesIn H (X ∪ A)).card : ℝ) + (degIn H v (X ∪ A) : ℝ) := by
      rw [hins1]; exact_mod_cast he1
    have he2_r : ((edgesIn H (Y ∪ B)).card : ℝ) =
        ((edgesIn H (Y.erase v ∪ B)).card : ℝ) + (degIn H v (Y.erase v ∪ B) : ℝ) := by
      rw [hins2]; exact_mod_cast he2
    have hc1_r : ((insert v X ∪ A).card : ℝ) = ((X ∪ A).card : ℝ) + 1 := by
      rw [hins1, Finset.card_insert_of_notMem hvXA]; push_cast; rfl
    have hc2_r : ((Y ∪ B).card : ℝ) = ((Y.erase v ∪ B).card : ℝ) + 1 := by
      rw [hins2, Finset.card_insert_of_notMem hvYB]; push_cast; rfl
    constructor
    · nlinarith
    · intro u hu
      apply hB2 u
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hu ⊢
      rcases hu with (rfl | hX) | ⟨_, hY⟩
      · exact Or.inr hvY
      · exact Or.inl hX
      · exact Or.inr hY
  have hsym : ∀ (X Y : Finset V), IsFourPartition A X B Y →
      IsBalanced H A X B Y D → IsBalanced H B Y A X D := by
    intro X Y _ ⟨hB1, hB2⟩
    refine ⟨by linarith, fun v hv => hB2 v (by rw [Finset.union_comm]; exact hv)⟩
  have hmove_set : ∀ (S : Finset V) (X Y : Finset V), S ⊆ Y →
      IsFourPartition A X B Y → IsBalanced H A X B Y D →
      IsBalanced H A (X ∪ S) B (Y \ S) D := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro X Y _ _ h; simpa using h
    | insert v S hvS ih =>
      intro X Y hsub hp hb
      have hvY : v ∈ Y := hsub (Finset.mem_insert_self v S)
      have hSsub : S ⊆ Y.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun heq => hvS (heq ▸ hu), hsub (Finset.mem_insert_of_mem hu)⟩
      have hb1 := hstep X Y v hp hvY hb
      have hp1 : IsFourPartition A (insert v X) B (Y.erase v) := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
        have hvA : v ∉ A := Finset.disjoint_right.mp h3 hvY
        have hvB : v ∉ B := Finset.disjoint_right.mp h6 hvY
        refine ⟨Finset.disjoint_insert_right.mpr ⟨hvA, h1⟩, h2,
          Finset.disjoint_of_subset_right (Finset.erase_subset v Y) h3,
          Finset.disjoint_insert_left.mpr ⟨hvB, h4⟩,
          Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase v Y,
            Finset.disjoint_of_subset_right (Finset.erase_subset v Y) h5⟩,
          Finset.disjoint_of_subset_right (Finset.erase_subset v Y) h6, ?_⟩
        rw [← h7]; ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases huv : u = v
        · subst huv; simp [hvY]
        · simp [huv]
      have hb2 := ih (insert v X) (Y.erase v) hSsub hp1 hb1
      have heq1 : insert v X ∪ S = X ∪ insert v S := by
        ext u; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have heq2 : Y.erase v \ S = Y \ insert v S := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [heq1, heq2] at hb2
      exact hb2
  have hS1 : A0' ∩ B0 ⊆ B0 := Finset.inter_subset_right
  have hb_mid := hmove_set (A0' ∩ B0) A0 B0 hS1 hpart hbal
  have hp_mid : IsFourPartition A (A0 ∪ (A0' ∩ B0)) B (B0 \ (A0' ∩ B0)) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpart
    refine ⟨Finset.disjoint_union_right.mpr ⟨h1, Finset.disjoint_of_subset_right hS1 h3⟩, h2,
      Finset.disjoint_of_subset_right Finset.sdiff_subset h3,
      Finset.disjoint_union_left.mpr ⟨h4, Finset.disjoint_of_subset_left hS1 h6.symm⟩,
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset h5,
        Finset.disjoint_sdiff⟩,
      Finset.disjoint_of_subset_right Finset.sdiff_subset h6, ?_⟩
    rw [← h7]; ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hu : u ∈ A0' <;> by_cases hb : u ∈ B0 <;> tauto
  have hpart_sw : IsFourPartition B (B0 \ (A0' ∩ B0)) A (A0 ∪ (A0' ∩ B0)) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp_mid
    refine ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1, ?_⟩
    rw [← h7]; ext u; simp only [Finset.mem_union]; tauto
  have hS2 : B0' ∩ A0 ⊆ A0 ∪ (A0' ∩ B0) := Finset.inter_subset_right.trans Finset.subset_union_left
  have hb_sw := hsym _ _ hp_mid hb_mid
  have hmove_set' : ∀ (S : Finset V) (X Y : Finset V), S ⊆ Y →
      IsFourPartition B X A Y → IsBalanced H B X A Y D →
      IsBalanced H B (X ∪ S) A (Y \ S) D := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro X Y _ _ h; simpa using h
    | insert v S hvS ih =>
      intro X Y hsub hp hb
      have hps : IsFourPartition A Y B X := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
        refine ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1, ?_⟩
        rw [← h7]; ext u; simp only [Finset.mem_union]; tauto
      have hvY : v ∈ Y := hsub (Finset.mem_insert_self v S)
      have hvX : v ∉ X := Finset.disjoint_right.mp hp.2.2.2.2.1 hvY
      have hvA : v ∉ A := Finset.disjoint_right.mp hp.2.2.2.2.2.1 hvY
      have hvB : v ∉ B := Finset.disjoint_right.mp hp.2.2.1 hvY
      have hstep_b : IsBalanced H B (insert v X) A (Y.erase v) D := by
        obtain ⟨hB1, hB2⟩ := hb
        have hvXB : v ∉ X ∪ B := by simp [hvX, hvB]
        have hvYA : v ∉ Y.erase v ∪ A := by simp [hvA]
        have hins1 : insert v X ∪ B = insert v (X ∪ B) := by ext u; simp
        have hins2 : Y ∪ A = insert v (Y.erase v ∪ A) := by
          ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases huv : u = v
          · subst huv; simp [hvY]
          · simp [huv]
        have he1 := edgesIn_insert_eq H hvXB
        have he2 := edgesIn_insert_eq H hvYA
        have hdisj_all : Disjoint (X ∪ B) (Y ∪ A) := by
          obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hp
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨h5, h4⟩, ⟨h3, h2⟩⟩
        have huniv_all : (X ∪ B) ∪ (Y ∪ A) = Finset.univ := by
          rw [← hp.2.2.2.2.2.2]; ext u; simp only [Finset.mem_union]; tauto
        have hdeg_split : H.degree v = degIn H v (X ∪ B) + degIn H v (Y.erase v ∪ A) := by
          have h1 : H.degree v = degIn H v (X ∪ B) + degIn H v (Y ∪ A) := by
            rw [← degIn_univ H v, ← huniv_all, degIn_union H v hdisj_all]
          have h2 : degIn H v (Y ∪ A) = degIn H v (Y.erase v ∪ A) := by
            unfold degIn; congr 1; ext u
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro ⟨hu, hadj⟩
              exact ⟨hu.elim (fun h => Or.inl ⟨(H.ne_of_adj hadj).symm, h⟩) Or.inr, hadj⟩
            · rintro ⟨hu, hadj⟩
              exact ⟨hu.elim (fun h => Or.inl h.2) Or.inr, hadj⟩
          rw [h1, h2]
        have hvdeg : (H.degree v : ℤ) = D := hB2 v (Finset.mem_union_right X hvY)
        have hdeg_r : (degIn H v (X ∪ B) : ℝ) + (degIn H v (Y.erase v ∪ A) : ℝ) = (D : ℝ) := by
          have h1 : ((degIn H v (X ∪ B) + degIn H v (Y.erase v ∪ A) : ℕ) : ℤ) = D := by
            rw [← hdeg_split]; exact hvdeg
          exact_mod_cast h1
        have he1_r : ((edgesIn H (insert v X ∪ B)).card : ℝ) =
            ((edgesIn H (X ∪ B)).card : ℝ) + (degIn H v (X ∪ B) : ℝ) := by
          rw [hins1]; exact_mod_cast he1
        have he2_r : ((edgesIn H (Y ∪ A)).card : ℝ) =
            ((edgesIn H (Y.erase v ∪ A)).card : ℝ) + (degIn H v (Y.erase v ∪ A) : ℝ) := by
          rw [hins2]; exact_mod_cast he2
        have hc1_r : ((insert v X ∪ B).card : ℝ) = ((X ∪ B).card : ℝ) + 1 := by
          rw [hins1, Finset.card_insert_of_notMem hvXB]; push_cast; rfl
        have hc2_r : ((Y ∪ A).card : ℝ) = ((Y.erase v ∪ A).card : ℝ) + 1 := by
          rw [hins2, Finset.card_insert_of_notMem hvYA]; push_cast; rfl
        refine ⟨by nlinarith, fun u hu => hB2 u ?_⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hu ⊢
        rcases hu with (rfl | hX) | ⟨_, hY⟩
        · exact Or.inr hvY
        · exact Or.inl hX
        · exact Or.inr hY
      have hp1 : IsFourPartition B (insert v X) A (Y.erase v) := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
        refine ⟨Finset.disjoint_insert_right.mpr ⟨hvB, h1⟩, h2,
          Finset.disjoint_of_subset_right (Finset.erase_subset v Y) h3,
          Finset.disjoint_insert_left.mpr ⟨hvA, h4⟩,
          Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase v Y,
            Finset.disjoint_of_subset_right (Finset.erase_subset v Y) h5⟩,
          Finset.disjoint_of_subset_right (Finset.erase_subset v Y) h6, ?_⟩
        rw [← h7]; ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases huv : u = v
        · subst huv; simp [hvY]
        · simp [huv]
      have hSsub : S ⊆ Y.erase v := fun u hu =>
        Finset.mem_erase.mpr ⟨fun heq => hvS (heq ▸ hu), hsub (Finset.mem_insert_of_mem hu)⟩
      have hb2 := ih (insert v X) (Y.erase v) hSsub hp1 hstep_b
      have heq1 : insert v X ∪ S = X ∪ insert v S := by
        ext u; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have heq2 : Y.erase v \ S = Y \ insert v S := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [heq1, heq2] at hb2
      exact hb2
  have hb_fin_sw := hmove_set' (B0' ∩ A0) (B0 \ (A0' ∩ B0)) (A0 ∪ (A0' ∩ B0)) hS2 hpart_sw hb_sw
  have hB0'_eq : (B0 \ (A0' ∩ B0)) ∪ (B0' ∩ A0) = B0' := by
    ext u; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have hm : u ∈ A0' ∪ B0' ↔ u ∈ A0 ∪ B0 := by rw [hunion']
    simp only [Finset.mem_union] at hm
    have hd1 : ¬ (u ∈ A0' ∧ u ∈ B0') := fun h => Finset.disjoint_left.mp hdisj' h.1 h.2
    have hd2 : ¬ (u ∈ A0 ∧ u ∈ B0) := fun h => Finset.disjoint_left.mp hpart.2.2.2.2.1 h.1 h.2
    tauto
  have hA0'_eq : (A0 ∪ (A0' ∩ B0)) \ (B0' ∩ A0) = A0' := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    have hm : u ∈ A0' ∪ B0' ↔ u ∈ A0 ∪ B0 := by rw [hunion']
    simp only [Finset.mem_union] at hm
    have hd1 : ¬ (u ∈ A0' ∧ u ∈ B0') := fun h => Finset.disjoint_left.mp hdisj' h.1 h.2
    have hd2 : ¬ (u ∈ A0 ∧ u ∈ B0) := fun h => Finset.disjoint_left.mp hpart.2.2.2.2.1 h.1 h.2
    tauto
  rw [hB0'_eq, hA0'_eq] at hb_fin_sw
  obtain ⟨h1, h2⟩ := hb_fin_sw
  exact ⟨by linarith, fun v hv => h2 v (by rw [Finset.union_comm]; exact hv)⟩

/-! ### Claim 12: Proposition 4.2.3 (WFpreserve) -/

def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (F G H : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (F \ H).Adj] [DecidableRel (G \ H).Adj] [DecidableRel (G ⊓ H).Adj]
    (A A0 B B0 : Finset V) (ε ε' : ℝ) (K D_G D_H : ℕ),
    0 < ε → 0 < ε' →
    IsPreFramework F G A A0 B B0 ε ε' K (D_G : ℤ) →
    H ≤ F → H.IsRegularOfDegree D_H →
    IsBalanced (G ⊓ H) A A0 B B0 (D_H : ℤ) →
    IsPreFramework (F \ H) (G \ H) A A0 B B0 ε ε' K ((D_G : ℤ) - (D_H : ℤ))

theorem prove_claim_12 : claim_12 := by
  intro V _ _ F G H _ _ _ _ _ _ A A0 B B0 ε ε' K D_G D_H _ _
    ⟨hGF, hpart, ⟨hGB1, hGB2⟩, hGeA, hGeB, hABcard, hKdiv, hA0B0, hFA, hFB⟩
    _ _ ⟨hHB1, hHB2⟩
  refine ⟨?_, hpart, ⟨?_, ?_⟩, ?_, ?_, hABcard, hKdiv, hA0B0, ?_, ?_⟩
  · intro u v ⟨hGuv, hHuv⟩; exact ⟨hGF hGuv, hHuv⟩
  · have hA := edgesIn_sub (G := G) (H := H) (A0 ∪ A)
    have hB := edgesIn_sub (G := G) (H := H) (B0 ∪ B)
    have hAr : ((edgesIn (G \ H) (A0 ∪ A)).card : ℝ) + ((edgesIn (G ⊓ H) (A0 ∪ A)).card : ℝ) =
        ((edgesIn G (A0 ∪ A)).card : ℝ) := by exact_mod_cast hA
    have hBr : ((edgesIn (G \ H) (B0 ∪ B)).card : ℝ) + ((edgesIn (G ⊓ H) (B0 ∪ B)).card : ℝ) =
        ((edgesIn G (B0 ∪ B)).card : ℝ) := by exact_mod_cast hB
    push_cast at hGB1 hHB1 ⊢; nlinarith
  · intro v hv
    have h1 := degree_sub (G := G) (H := H) v
    have h1z : ((G \ H).degree v : ℤ) + ((G ⊓ H).degree v : ℤ) = (G.degree v : ℤ) := by exact_mod_cast h1
    have h2 := hGB2 v hv
    have h3 := hHB2 v hv
    linarith
  · have hA := edgesIn_sub (G := G) (H := H) (A0 ∪ A)
    have hle : ((edgesIn (G \ H) (A0 ∪ A)).card : ℝ) ≤ ((edgesIn G (A0 ∪ A)).card : ℝ) := by
      exact_mod_cast (show (edgesIn (G \ H) (A0 ∪ A)).card ≤ (edgesIn G (A0 ∪ A)).card by omega)
    linarith
  · have hB := edgesIn_sub (G := G) (H := H) (B0 ∪ B)
    have hle : ((edgesIn (G \ H) (B0 ∪ B)).card : ℝ) ≤ ((edgesIn G (B0 ∪ B)).card : ℝ) := by
      exact_mod_cast (show (edgesIn (G \ H) (B0 ∪ B)).card ≤ (edgesIn G (B0 ∪ B)).card by omega)
    linarith
  · intro v hv
    have hle : degIn (F \ H) v (A0 ∪ A) ≤ degIn F v (A0 ∪ A) := by
      unfold degIn
      exact Finset.card_le_card (by
        intro u hu; simp only [Finset.mem_filter, SimpleGraph.sdiff_adj] at hu ⊢; exact ⟨hu.1, hu.2.1⟩)
    have hler : (degIn (F \ H) v (A0 ∪ A) : ℝ) ≤ (degIn F v (A0 ∪ A) : ℝ) := by exact_mod_cast hle
    exact hler.trans (hFA v hv)
  · intro v hv
    have hle : degIn (F \ H) v (B0 ∪ B) ≤ degIn F v (B0 ∪ B) := by
      unfold degIn
      exact Finset.card_le_card (by
        intro u hu; simp only [Finset.mem_filter, SimpleGraph.sdiff_adj] at hu ⊢; exact ⟨hu.1, hu.2.1⟩)
    have hler : (degIn (F \ H) v (B0 ∪ B) : ℝ) ≤ (degIn F v (B0 ∪ B) : ℝ) := by exact_mod_cast hle
    exact hler.trans (hFB v hv)

/-! ### Claim 13: Proposition 4.2.5 (balpathcheck) -/

def claim_13 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (A A0 B B0 : Finset V) (Q : SimpleGraph V) [DecidableRel Q.Adj],
    IsFourPartition A A0 B B0 →
    A.card = B.card →
    Q.IsAcyclic →
    (∀ v : V, Q.degree v ≤ 2) →
    (∀ v ∈ A0 ∪ B0, Q.degree v = 2) →
    (∀ v ∈ A ∪ B, Q.degree v ≤ 1) →
    (IsBalanced Q A A0 B B0 2 ↔
      (A.filter (fun v => Q.degree v = 1)).card = (B.filter (fun v => Q.degree v = 1)).card)

theorem prove_claim_13 : claim_13 := by
  intro V _ _ A A0 B B0 Q _ ⟨hAA0, hAB, hAB0, hA0B, hA0B0, hBB0, huniv⟩ hcard _ _ hdeg2 hdeg1
  let A' : Finset V := A0 ∪ A
  let B' : Finset V := B0 ∪ B
  have hdisj : Disjoint A' B' := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hA0B0, hA0B⟩, ⟨hAB0, hAB⟩⟩
  have hA'B' : A' ∪ B' = Finset.univ := by
    rw [← huniv]; ext v; simp only [A', B', Finset.mem_union]; tauto
  have hsumA := sum_deg_eq_twice_edgesIn_add_crossEdges Q hdisj hA'B'
  have hsumB := sum_deg_eq_twice_edgesIn_add_crossEdges Q hdisj.symm (by rw [Finset.union_comm]; exact hA'B')
  rw [crossEdges_comm] at hsumB
  have hsumA0 : ∑ v ∈ A0, Q.degree v = 2 * A0.card := by
    calc ∑ v ∈ A0, Q.degree v = ∑ _v ∈ A0, 2 :=
          Finset.sum_congr rfl fun v hv => hdeg2 v (Finset.mem_union_left B0 hv)
      _ = 2 * A0.card := by simp [Finset.sum_const, mul_comm]
  have hsumB0 : ∑ v ∈ B0, Q.degree v = 2 * B0.card := by
    calc ∑ v ∈ B0, Q.degree v = ∑ _v ∈ B0, 2 :=
          Finset.sum_congr rfl fun v hv => hdeg2 v (Finset.mem_union_right A0 hv)
      _ = 2 * B0.card := by simp [Finset.sum_const, mul_comm]
  have hsumA1 : ∑ v ∈ A, Q.degree v = (A.filter (fun v => Q.degree v = 1)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hle := hdeg1 v (Finset.mem_union_left B hv)
    split_ifs with h1 <;> omega
  have hsumB1 : ∑ v ∈ B, Q.degree v = (B.filter (fun v => Q.degree v = 1)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hle := hdeg1 v (Finset.mem_union_right A hv)
    split_ifs with h1 <;> omega
  have hvalA : ∑ v ∈ A', Q.degree v = 2 * A0.card + (A.filter (fun v => Q.degree v = 1)).card := by
    dsimp [A']
    rw [Finset.sum_union hAA0.symm, hsumA0, hsumA1]
  have hvalB : ∑ v ∈ B', Q.degree v = 2 * B0.card + (B.filter (fun v => Q.degree v = 1)).card := by
    dsimp [B']
    rw [Finset.sum_union hBB0.symm, hsumB0, hsumB1]
  have hA'c : A'.card = A0.card + A.card := Finset.card_union_of_disjoint hAA0.symm
  have hB'c : B'.card = B0.card + B.card := Finset.card_union_of_disjoint hBB0.symm
  have h1 : 2 * (A0.card : ℝ) + ((A.filter (fun v => Q.degree v = 1)).card : ℝ) =
      2 * ((edgesIn Q A').card : ℝ) + (crossEdges Q A' B' : ℝ) := by
    rw [hvalA] at hsumA; exact_mod_cast hsumA
  have h2 : 2 * (B0.card : ℝ) + ((B.filter (fun v => Q.degree v = 1)).card : ℝ) =
      2 * ((edgesIn Q B').card : ℝ) + (crossEdges Q A' B' : ℝ) := by
    rw [hvalB] at hsumB; exact_mod_cast hsumB
  have h3 : (A'.card : ℝ) = (A0.card : ℝ) + (A.card : ℝ) := by exact_mod_cast hA'c
  have h4 : (B'.card : ℝ) = (B0.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hB'c
  have h5 : (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hcard
  constructor
  · intro ⟨hB1, _⟩
    have hB1' : ((edgesIn Q A').card : ℝ) - ((edgesIn Q B').card : ℝ) =
        ((A'.card : ℝ) - (B'.card : ℝ)) * (2 : ℝ) / 2 := by
      simpa [A', B'] using hB1
    have heq_r : ((A.filter (fun v => Q.degree v = 1)).card : ℝ) =
        ((B.filter (fun v => Q.degree v = 1)).card : ℝ) := by linarith
    exact_mod_cast heq_r
  · intro heq
    have heq_r : ((A.filter (fun v => Q.degree v = 1)).card : ℝ) =
        ((B.filter (fun v => Q.degree v = 1)).card : ℝ) := by exact_mod_cast heq
    refine ⟨?_, fun v hv => by exact_mod_cast hdeg2 v hv⟩
    change ((edgesIn Q A').card : ℝ) - ((edgesIn Q B').card : ℝ) =
      ((A'.card : ℝ) - (B'.card : ℝ)) * ((2 : ℤ) : ℝ) / 2
    push_cast
    linarith

end Audit.A3255
