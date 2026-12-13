import Mathlib

set_option autoImplicit false

namespace Audit.A2738

noncomputable def ecount {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard

noncomputable def editCard {V : Type*} (G H : SimpleGraph V) : ℕ :=
  ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet)).ncard

def bothIn {V : Type*} [DecidableEq V] (A : Finset V) (e : Sym2 V) : Prop :=
  (Quot.out e).1 ∈ A ∧ (Quot.out e).2 ∈ A

def crossIn {V : Type*} [DecidableEq V] (A : Finset V) (e : Sym2 V) : Prop :=
  ((Quot.out e).1 ∈ A ∧ (Quot.out e).2 ∉ A) ∨ ((Quot.out e).1 ∉ A ∧ (Quot.out e).2 ∈ A)

def samePart {V : Type*} {p : ℕ} (c : V → Fin p) (e : Sym2 V) : Prop :=
  c (Quot.out e).1 = c (Quot.out e).2

noncomputable instance decidableSamePart {V : Type*} {p : ℕ} (c : V → Fin p) (e : Sym2 V) :
    Decidable (samePart c e) :=
  inferInstanceAs (Decidable (c (Quot.out e).1 = c (Quot.out e).2))

theorem exists_pair_eq {V : Type*} (e : Sym2 V) : ∃ u v : V, s(u, v) = e := by
  obtain ⟨⟨u, v⟩, h⟩ := Quot.exists_rep e
  exact ⟨u, v, h⟩

theorem out_cases {V : Type*} (x y : V) :
    (s(x, y)).out = (x, y) ∨ (s(x, y)).out = (y, x) := by
  obtain ⟨⟨a, b⟩, hout⟩ : ∃ p : V × V, p = (s(x, y)).out := ⟨_, rfl⟩
  have h0 := Quot.out_eq s(x, y)
  rw [← hout] at h0
  have h : s(a, b) = s(x, y) := h0
  rw [Sym2.eq, Sym2.rel_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [← hout, h1, h2]
  · right
    rw [← hout, h1, h2]

theorem bothIn_mk {V : Type*} [DecidableEq V] {A : Finset V} {x y : V} :
    bothIn A s(x, y) ↔ x ∈ A ∧ y ∈ A := by
  unfold bothIn
  rcases out_cases x y with h | h <;> rw [h] <;> simp [and_comm]

theorem crossIn_mk {V : Type*} [DecidableEq V] {A : Finset V} {x y : V} :
    crossIn A s(x, y) ↔ (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A) := by
  unfold crossIn
  rcases out_cases x y with h | h <;> rw [h] <;> tauto

theorem samePart_mk {V : Type*} {p : ℕ} {c : V → Fin p} {x y : V} :
    samePart c s(x, y) ↔ c x = c y := by
  unfold samePart
  rcases out_cases x y with h | h <;> rw [h] <;> simp [eq_comm]

def partEdges {p : ℕ} (s : Fin p → ℕ) : ℕ :=
  ∑ i : Fin p, ∑ j : Fin p, if i < j then s i * s j else 0

def sizeTuples (n p : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset (fun _ => Finset.range (n + 1))).filter (fun s => ∑ i, s i = n)

noncomputable def turanEdges (n p : ℕ) : ℕ :=
  (sizeTuples n p).sup partEdges

theorem mem_sizeTuples {p : ℕ} {s : Fin p → ℕ} {n : ℕ} :
    s ∈ sizeTuples n p ↔ (∑ i, s i) = n := by
  unfold sizeTuples
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨fun i => Finset.mem_range.mpr ?_, h⟩
    have hle : s i ≤ ∑ j, s j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
    omega

theorem partEdges_le_turanEdges {p : ℕ} (s : Fin p → ℕ) {n : ℕ} (hs : (∑ i, s i) = n) :
    partEdges s ≤ turanEdges n p := by
  unfold turanEdges
  exact Finset.le_sup (mem_sizeTuples.mpr hs)

theorem partEdges_castSucc_last {p : ℕ} (s : Fin (p + 1) → ℕ) :
    partEdges s = partEdges (fun i : Fin p => s i.castSucc)
      + (∑ i : Fin p, s i.castSucc) * s (Fin.last p) := by
  unfold partEdges
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (p + 1), if Fin.last p < j then s (Fin.last p) * s j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun h => absurd h (not_lt.mpr (Fin.le_last j)))]
  rw [hlast, add_zero]
  have hinner : ∀ i : Fin p,
      (∑ j : Fin (p + 1), if i.castSucc < j then s i.castSucc * s j else 0)
        = (∑ j : Fin p, if i < j then s i.castSucc * s j.castSucc else 0)
          + s i.castSucc * s (Fin.last p) := by
    intro i
    rw [Fin.sum_univ_castSucc, if_pos (Fin.castSucc_lt_last i)]
    congr 1
  rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_add_distrib, ← Finset.sum_mul]

theorem turanEdges_zero_left (p : ℕ) : turanEdges 0 p = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  unfold turanEdges
  apply Finset.sup_le
  intro s hs
  rw [mem_sizeTuples] at hs
  have hz : ∀ i : Fin p, s i = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := s) (fun i _ => Nat.zero_le (s i))).mp hs
    intro i
    exact h i (Finset.mem_univ i)
  simp [partEdges, hz]

theorem exists_partEdges_eq_turanEdges {p : ℕ} (hp : 0 < p) (n : ℕ) :
    ∃ s : Fin p → ℕ, (∑ i, s i) = n ∧ partEdges s = turanEdges n p := by
  have hne : (sizeTuples n p).Nonempty := by
    refine ⟨fun i => if i.val = 0 then n else 0, ?_⟩
    rw [mem_sizeTuples]
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · simp
    · intro i _ hi
      have hne0 : i.val ≠ 0 := by
        intro hv
        apply hi
        exact Fin.ext hv
      simp [hne0]
    · simp
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image (sizeTuples n p) partEdges hne
  refine ⟨s, mem_sizeTuples.mp hs_mem, ?_⟩
  apply le_antisymm (partEdges_le_turanEdges s (mem_sizeTuples.mp hs_mem))
  unfold turanEdges
  exact Finset.sup_le (fun t ht => hs_max t ht)

theorem turanEdges_add_last_ge (a m p : ℕ) (hm : m = 0 ∨ 0 < p) :
    a * m + turanEdges m p ≤ turanEdges (a + m) (p + 1) := by
  rcases hm with rfl | hp
  · simp [turanEdges_zero_left]
  · obtain ⟨s, hs_sum, hs_eq⟩ := exists_partEdges_eq_turanEdges hp m
    let t : Fin (p + 1) → ℕ := fun i => if h : i.val < p then s ⟨i.val, h⟩ else a
    have ht_rest : (fun i : Fin p => t i.castSucc) = s := by
      funext i
      have hv : i.castSucc.val < p := i.isLt
      simp only [t, dif_pos hv]
      congr 1
    have ht_last : t (Fin.last p) = a := by
      have hv : ¬ (Fin.last p).val < p := by simp
      simp only [t, dif_neg hv]
    have ht_sum : (∑ i, t i) = a + m := by
      rw [Fin.sum_univ_castSucc, ht_last]
      have h1 : (∑ i : Fin p, t i.castSucc) = m := by
        rw [ht_rest]
        exact hs_sum
      omega
    have hle := partEdges_le_turanEdges t ht_sum
    rw [partEdges_castSucc_last, ht_rest, ht_last, hs_sum, hs_eq] at hle
    have hcomm : m * a = a * m := Nat.mul_comm m a
    omega

theorem partEdges_two (s : Fin 2 → ℕ) : partEdges s = s 0 * s 1 := by
  simp [partEdges, Fin.sum_univ_two]

theorem turanEdges_eleven_two : turanEdges 11 2 = 30 := by
  apply le_antisymm
  · unfold turanEdges
    apply Finset.sup_le
    intro s hs
    rw [mem_sizeTuples, Fin.sum_univ_two] at hs
    rw [partEdges_two]
    have h0 : s 0 ≤ 11 := by omega
    interval_cases s 0 <;> omega
  · have h := partEdges_le_turanEdges (fun i : Fin 2 => if i = 0 then 5 else 6)
      (n := 11) (by simp [Fin.sum_univ_two])
    rw [partEdges_two] at h
    simpa using h

theorem turanEdges_four_two : turanEdges 4 2 = 4 := by
  apply le_antisymm
  · unfold turanEdges
    apply Finset.sup_le
    intro s hs
    rw [mem_sizeTuples, Fin.sum_univ_two] at hs
    rw [partEdges_two]
    have h0 : s 0 ≤ 4 := by omega
    interval_cases s 0 <;> omega
  · have h := partEdges_le_turanEdges (fun i : Fin 2 => if i = 0 then 2 else 2)
      (n := 11 - 7) (by simp [Fin.sum_univ_two])
    rw [partEdges_two] at h
    simpa using h
def multipartGraph {V : Type*} {p : ℕ} (c : V → Fin p) : SimpleGraph V where
  Adj x y := c x ≠ c y
  symm := ⟨fun _ _ h heq => h heq.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance decidableMultipartAdj {V : Type*} {p : ℕ} (c : V → Fin p) (x y : V) :
    Decidable ((multipartGraph c).Adj x y) :=
  inferInstanceAs (Decidable (c x ≠ c y))

theorem ecount_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ecount G = G.edgeFinset.card := by
  unfold ecount SimpleGraph.edgeFinset
  rw [Set.toFinset_card, Fintype.card_eq_nat_card]
  rfl

theorem editCard_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    editCard G H = (symmDiff G.edgeFinset H.edgeFinset).card := by
  have hset : ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet))
      = ↑(symmDiff G.edgeFinset H.edgeFinset) := by
    ext e
    simp only [Set.mem_union, Set.mem_diff, Finset.mem_coe, Finset.mem_symmDiff,
      SimpleGraph.mem_edgeFinset]
  unfold editCard
  rw [hset]
  show (↑(symmDiff G.edgeFinset H.edgeFinset) : Set (Sym2 V)).encard.toNat = _
  rw [Set.encard_coe_eq_coe_finsetCard]
  simp

noncomputable def internalEdges {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Fin p) : ℕ :=
  (G.edgeFinset.filter (samePart c)).card

def partGraph {V : Type*} {p : ℕ} (G : SimpleGraph V) (c : V → Fin p) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun heq => h.2 heq.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance decidablePartAdj {V : Type*} {p : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin p) (x y : V) :
    Decidable ((partGraph G c).Adj x y) :=
  inferInstanceAs (Decidable (G.Adj x y ∧ c x ≠ c y))

noncomputable instance decidableBothIn {V : Type*} [DecidableEq V] (A : Finset V) (e : Sym2 V) :
    Decidable (bothIn A e) :=
  inferInstanceAs (Decidable ((Quot.out e).1 ∈ A ∧ (Quot.out e).2 ∈ A))

noncomputable instance decidableCrossIn {V : Type*} [DecidableEq V] (A : Finset V) (e : Sym2 V) :
    Decidable (crossIn A e) :=
  inferInstanceAs (Decidable (((Quot.out e).1 ∈ A ∧ (Quot.out e).2 ∉ A)
    ∨ ((Quot.out e).1 ∉ A ∧ (Quot.out e).2 ∈ A)))

theorem adj_out_of_mem_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    G.Adj (Quot.out e).1 (Quot.out e).2 := by
  rw [SimpleGraph.mem_edgeFinset] at he
  rw [show e = s((Quot.out e).1, (Quot.out e).2) from (Quot.out_eq e).symm] at he
  exact (SimpleGraph.mem_edgeSet G).mp he

theorem edgeFinset_partGraph {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin p) :
    (partGraph G c).edgeFinset = G.edgeFinset.filter (fun e => ¬ samePart c e) := by
  ext e
  obtain ⟨u, v, rfl⟩ := exists_pair_eq e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
    samePart_mk]
  show (G.Adj u v ∧ c u ≠ c v) ↔ G.Adj u v ∧ ¬ c u = c v
  exact Iff.rfl

theorem ecount_partGraph_add_internal {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin p) :
    ecount (partGraph G c) + internalEdges G c = ecount G := by
  rw [ecount_eq_card, ecount_eq_card, edgeFinset_partGraph]
  unfold internalEdges
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not (samePart c)

theorem card_filter_bothIn_eq_ecount_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (G.edgeFinset.filter (bothIn A)).card
      = ((G.induce (↑A : Set V)).edgeFinset).card := by
  classical
  apply Finset.card_bij'
    (i := fun e he =>
      s(⟨(Quot.out e).1, (Finset.mem_coe.mpr (Finset.mem_filter.mp he).2.1)⟩,
        ⟨(Quot.out e).2, (Finset.mem_coe.mpr (Finset.mem_filter.mp he).2.2)⟩))
    (j := fun e _ => Sym2.map Subtype.val e)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact adj_out_of_mem_edgeFinset (Finset.mem_filter.mp he).1
  · intro e he
    simp only [Sym2.map_mk]
    exact Quot.out_eq e
  · intro e he
    obtain ⟨x, y, rfl⟩ := exists_pair_eq e
    simp only [Sym2.map_mk]
    rcases out_cases x.val y.val with h | h
    · congr 1
      · apply Subtype.ext
        have h1 : (Quot.out (Sym2.map Subtype.val s(x, y))).1 = x.val := by
          rw [Sym2.map_mk, h]
        exact h1
      · apply Subtype.ext
        have h2 : (Quot.out (Sym2.map Subtype.val s(x, y))).2 = y.val := by
          rw [Sym2.map_mk, h]
        exact h2
    · rw [Sym2.eq_swap]
      congr 1
      · apply Subtype.ext
        have h1 : (Quot.out (Sym2.map Subtype.val s(x, y))).2 = x.val := by
          rw [Sym2.map_mk, h]
        exact h1
      · apply Subtype.ext
        have h2 : (Quot.out (Sym2.map Subtype.val s(x, y))).1 = y.val := by
          rw [Sym2.map_mk, h]
        exact h2
  · intro e he
    obtain ⟨x, y, rfl⟩ := exists_pair_eq e
    have hxA : x.val ∈ A := Finset.mem_coe.mp x.property
    have hyA : y.val ∈ A := Finset.mem_coe.mp y.property
    rw [Sym2.map_mk, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, bothIn_mk]
    refine ⟨?_, hxA, hyA⟩
    have h := SimpleGraph.mem_edgeFinset.mp he
    rw [SimpleGraph.mem_edgeSet] at h
    exact h

theorem card_filter_bothIn_samePart_eq {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (c : V → Fin p) :
    (G.edgeFinset.filter (fun e => bothIn A e ∧ samePart c e)).card
      = internalEdges (G.induce (↑A : Set V)) (fun x : (↑A : Set V) => c x.val) := by
  classical
  unfold internalEdges
  apply Finset.card_bij'
    (i := fun e he =>
      s(⟨(Quot.out e).1, (Finset.mem_coe.mpr (Finset.mem_filter.mp he).2.1.1)⟩,
        ⟨(Quot.out e).2, (Finset.mem_coe.mpr (Finset.mem_filter.mp he).2.1.2)⟩))
    (j := fun e _ => Sym2.map Subtype.val e)
  · intro e he
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact adj_out_of_mem_edgeFinset (Finset.mem_filter.mp he).1
    · have hsp : c (Quot.out e).1 = c (Quot.out e).2 := (Finset.mem_filter.mp he).2.2
      rw [samePart_mk]
      exact hsp
  · intro e he
    simp only [Sym2.map_mk]
    exact Quot.out_eq e
  · intro e he
    obtain ⟨x, y, rfl⟩ := exists_pair_eq e
    simp only [Sym2.map_mk]
    rcases out_cases x.val y.val with h | h
    · congr 1
      · apply Subtype.ext
        have h1 : (Quot.out (Sym2.map Subtype.val s(x, y))).1 = x.val := by
          rw [Sym2.map_mk, h]
        exact h1
      · apply Subtype.ext
        have h2 : (Quot.out (Sym2.map Subtype.val s(x, y))).2 = y.val := by
          rw [Sym2.map_mk, h]
        exact h2
    · rw [Sym2.eq_swap]
      congr 1
      · apply Subtype.ext
        have h1 : (Quot.out (Sym2.map Subtype.val s(x, y))).2 = x.val := by
          rw [Sym2.map_mk, h]
        exact h1
      · apply Subtype.ext
        have h2 : (Quot.out (Sym2.map Subtype.val s(x, y))).1 = y.val := by
          rw [Sym2.map_mk, h]
        exact h2
  · intro e he
    obtain ⟨x, y, rfl⟩ := exists_pair_eq e
    have hxA : x.val ∈ A := Finset.mem_coe.mp x.property
    have hyA : y.val ∈ A := Finset.mem_coe.mp y.property
    rw [Sym2.map_mk, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    refine ⟨?_, ?_, ?_⟩
    · have h := (Finset.mem_filter.mp he).1
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h
      exact h
    · rw [bothIn_mk]
      exact ⟨hxA, hyA⟩
    · have hsp := (Finset.mem_filter.mp he).2
      rw [samePart_mk] at hsp
      rw [samePart_mk]
      exact hsp
theorem sum_degree_eq_two_mul_add_cross {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (∑ v ∈ A, G.degree v)
      = 2 * (G.edgeFinset.filter (bothIn A)).card
        + (G.edgeFinset.filter (crossIn A)).card := by
  classical
  have hsum : (∑ v ∈ A, G.degree v)
      = (Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A)).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ A
      (fun d : G.Dart => d.toProd.1)]
    apply Finset.sum_congr rfl
    intro v _
    exact (SimpleGraph.dart_fst_fiber_card_eq_degree G v).symm
  have hpart : (Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A)).card
      = (Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A ∧ d.toProd.2 ∈ A)).card
        + (Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A ∧ d.toProd.2 ∉ A)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A))
      (fun d : G.Dart => d.toProd.2 ∈ A)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    exact h.symm
  have hboth : (Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A ∧ d.toProd.2 ∈ A)).card
      = 2 * (G.edgeFinset.filter (bothIn A)).card := by
    have hset : (Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A ∧ d.toProd.2 ∈ A))
        = Finset.univ.filter (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (bothIn A)) := by
      ext d
      have he : d.edge = s(d.toProd.1, d.toProd.2) := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, he, bothIn_mk,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => ⟨d.adj, h⟩, fun h => h.2⟩
    rw [hset]
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ
      (G.edgeFinset.filter (bothIn A)) (fun d : G.Dart => d.edge)]
    rw [Finset.sum_congr rfl (g := fun _ : Sym2 V => 2) (fun e he => ?_)]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · have he2 : e ∈ G.edgeSet := by
        have h1 := (Finset.mem_filter.mp he).1
        rwa [SimpleGraph.mem_edgeFinset] at h1
      exact SimpleGraph.dart_edge_fiber_card G e he2
  have hcross2 : 2 * (Finset.univ.filter
        (fun d : G.Dart => d.toProd.1 ∈ A ∧ d.toProd.2 ∉ A)).card
      = 2 * (G.edgeFinset.filter (crossIn A)).card := by
    have hfiber : (Finset.univ.filter
          (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (crossIn A))).card
        = 2 * (G.edgeFinset.filter (crossIn A)).card := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ
        (G.edgeFinset.filter (crossIn A)) (fun d : G.Dart => d.edge)]
      rw [Finset.sum_congr rfl (g := fun _ : Sym2 V => 2) (fun e he => ?_)]
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · have he2 : e ∈ G.edgeSet := by
          have h1 := (Finset.mem_filter.mp he).1
          rwa [SimpleGraph.mem_edgeFinset] at h1
        exact SimpleGraph.dart_edge_fiber_card G e he2
    have hpart2 : (Finset.univ.filter
          (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (crossIn A))).card
        = (Finset.univ.filter
            (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (crossIn A)
              ∧ d.toProd.1 ∈ A)).card
          + (Finset.univ.filter
            (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (crossIn A)
              ∧ d.toProd.1 ∉ A)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter
          (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (crossIn A)))
        (fun d : G.Dart => d.toProd.1 ∈ A)
      rw [Finset.filter_filter, Finset.filter_filter] at h
      exact h.symm
    have hleft : (Finset.univ.filter
          (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (crossIn A)
            ∧ d.toProd.1 ∈ A))
        = Finset.univ.filter (fun d : G.Dart => d.toProd.1 ∈ A ∧ d.toProd.2 ∉ A) := by
      ext d
      have he : d.edge = s(d.toProd.1, d.toProd.2) := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hcross : crossIn A d.edge := h.1.2
        rw [he, crossIn_mk] at hcross
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h.2, h2⟩
        · exact absurd h.2 h1
      · intro h
        refine ⟨?_, h.1⟩
        constructor
        · rw [he, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact d.adj
        · rw [he, crossIn_mk]
          exact Or.inl h
    have hright : (Finset.univ.filter
          (fun d : G.Dart => d.edge ∈ G.edgeFinset.filter (crossIn A)
            ∧ d.toProd.1 ∉ A)).card
        = (Finset.univ.filter
            (fun d : G.Dart => d.toProd.1 ∈ A ∧ d.toProd.2 ∉ A)).card := by
      refine Finset.card_bij'
        (i := fun d _ => ⟨(d.toProd.2, d.toProd.1), d.adj.symm⟩)
        (j := fun d _ => ⟨(d.toProd.2, d.toProd.1), d.adj.symm⟩) ?_ ?_ ?_ ?_
      · intro d hd
        have hd2 := (Finset.mem_filter.mp hd).2
        have he : d.edge = s(d.toProd.1, d.toProd.2) := rfl
        have hcross : crossIn A d.edge := (Finset.mem_filter.mp hd2.1).2
        rw [he, crossIn_mk] at hcross
        have hd1 : d.toProd.2 ∈ A := by
          rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h1 hd2.2
          · exact h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hd1, hd2.2⟩
      · intro d hd
        have hd2 := (Finset.mem_filter.mp hd).2
        have he : d.edge = s(d.toProd.1, d.toProd.2) := rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hd2.2⟩
        constructor
        · show s(d.toProd.2, d.toProd.1) ∈ G.edgeFinset
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact d.adj.symm
        · show crossIn A s(d.toProd.2, d.toProd.1)
          rw [crossIn_mk]
          exact Or.inr ⟨hd2.2, hd2.1⟩
      · intro d _
        obtain ⟨⟨x, y⟩, h⟩ := d
        rfl
      · intro d _
        obtain ⟨⟨x, y⟩, h⟩ := d
        rfl
    have hleftc := congrArg Finset.card hleft
    omega
  omega
theorem two_mul_partEdges {p : ℕ} (s : Fin p → ℕ) :
    2 * partEdges s = ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then s i * s j else 0 := by
  have h1 : (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then s i * s j else 0)
      = (∑ i : Fin p, ∑ j : Fin p, if i < j then s i * s j else 0)
        + (∑ i : Fin p, ∑ j : Fin p, if j < i then s i * s j else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | h | h
    · have hne : i ≠ j := ne_of_lt h
      have hnot : ¬ j < i := not_lt.mpr h.le
      simp [h, hne, hnot]
    · subst h
      simp
    · have hne : i ≠ j := fun heq => (ne_of_lt h) heq.symm
      have hnot : ¬ i < j := not_lt.mpr h.le
      simp [h, hne, hnot]
  have h2 : (∑ i : Fin p, ∑ j : Fin p, if j < i then s i * s j else 0) = partEdges s := by
    unfold partEdges
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [h, mul_comm]
  rw [h1, h2]
  unfold partEdges
  ring

theorem sum_mul_self_eq {p : ℕ} (s : Fin p → ℕ) :
    (∑ i, s i) * (∑ i, s i)
      = (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then s i * s j else 0)
        + ∑ i : Fin p, s i * s i := by
  rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => s i * s j) (Finset.mem_univ i)
  have herase : (∑ j ∈ Finset.univ.erase i, s i * s j)
      = ∑ j : Fin p, if i ≠ j then s i * s j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp [Finset.mem_erase, ne_comm]
  omega

theorem pairCount_eq {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V] (c : V → Fin p) :
    (Finset.univ.filter (fun q : V × V => c q.1 ≠ c q.2)).card
      = ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
          (Finset.univ.filter (fun v => c v = i)).card
            * (Finset.univ.filter (fun v => c v = j)).card else 0 := by
  classical
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
    (fun x _ => Finset.mem_univ (c x))]
  apply Finset.sum_congr rfl
  intro i _
  have hinner : ∀ x ∈ Finset.univ.filter (fun v => c v = i),
      (∑ y : V, if c x ≠ c y then (1 : ℕ) else 0)
        = ∑ j : Fin p, if i ≠ j then (Finset.univ.filter (fun v => c v = j)).card else 0 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun y _ => Finset.mem_univ (c y))]
    apply Finset.sum_congr rfl
    intro j _
    have hconst : ∀ y ∈ Finset.univ.filter (fun v => c v = j),
        (if c x ≠ c y then (1 : ℕ) else 0) = if i ≠ j then 1 else 0 := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [hx.2, hy.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    by_cases h : i ≠ j <;> simp [h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≠ j <;> simp [h]

theorem ecount_multipartGraph {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V] (c : V → Fin p) :
    ecount (multipartGraph c)
      = partEdges (fun i => (Finset.univ.filter (fun v => c v = i)).card) := by
  classical
  rw [ecount_eq_card]
  have h2adj : (Finset.univ.filter (fun q : V × V => (multipartGraph c).Adj q.1 q.2)).card
      = 2 * (multipartGraph c).edgeFinset.card :=
    (SimpleGraph.two_mul_card_edgeFinset (multipartGraph c)).symm
  have hpair := pairCount_eq c
  have hfib : (∑ i : Fin p, (Finset.univ.filter (fun v => c v = i)).card)
      = Fintype.card V := by
    calc (∑ i : Fin p, (Finset.univ.filter (fun v => c v = i)).card)
        = (Finset.univ.filter (fun v : V => c v ∈ Finset.univ)).card := by
          rw [Finset.sum_card_fiberwise_eq_card_filter]
      _ = Fintype.card V := by simp
  have hsq := sum_mul_self_eq (fun i => (Finset.univ.filter (fun v => c v = i)).card)
  rw [hfib] at hsq
  have h2p := two_mul_partEdges (fun i => (Finset.univ.filter (fun v => c v = i)).card)
  have hadj : (Finset.univ.filter (fun q : V × V => c q.1 ≠ c q.2)).card
      = (Finset.univ.filter (fun q : V × V => (multipartGraph c).Adj q.1 q.2)).card := rfl
  omega

theorem ecount_multipartGraph_le_turan {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V]
    (c : V → Fin p) :
    ecount (multipartGraph c) ≤ turanEdges (Fintype.card V) p := by
  rw [ecount_multipartGraph]
  apply partEdges_le_turanEdges
  calc (∑ i : Fin p, (Finset.univ.filter (fun v => c v = i)).card)
      = (Finset.univ.filter (fun v : V => c v ∈ Finset.univ)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
    _ = Fintype.card V := by simp
theorem cliqueFree_induce_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (x : V) :
    G.CliqueFree (p + 2) → (G.induce (↑(G.neighborFinset x) : Set V)).CliqueFree (p + 1) := by
  intro hfree s hs
  classical
  have hclique : G.IsClique ↑(s.image Subtype.val) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    have hne : a ≠ b := fun h => huv (by rw [h])
    have hadj := hs.1 ha hb hne
    exact hadj
  have hcard : (s.image Subtype.val).card = p + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hs.card_eq
  have hxnot : x ∉ s.image Subtype.val := by
    intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, -, hae⟩ := hx
    have hadj : G.Adj x a.val :=
      (SimpleGraph.mem_neighborFinset G x a.val).mp (Finset.mem_coe.mp a.property)
    exact hadj.ne hae.symm
  have hcliqueIns : G.IsClique ↑(insert x (s.image Subtype.val)) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact absurd rfl huv
      · rw [Finset.mem_image] at hv
        obtain ⟨b, -, rfl⟩ := hv
        exact (SimpleGraph.mem_neighborFinset G u b.val).mp (Finset.mem_coe.mp b.property)
    · rcases hv with rfl | hv
      · rw [Finset.mem_image] at hu
        obtain ⟨a, -, rfl⟩ := hu
        exact ((SimpleGraph.mem_neighborFinset G v a.val).mp (Finset.mem_coe.mp a.property)).symm
      · exact hclique hu hv huv
  have hnc : G.IsNClique (p + 2) (insert x (s.image Subtype.val)) := by
    refine ⟨hcliqueIns, ?_⟩
    rw [Finset.card_insert_of_notMem hxnot, hcard]
  exact hfree _ hnc

theorem internalEdges_comp_injective {V : Type*} {p q : ℕ} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin p) (f : Fin p → Fin q)
    (hf : Function.Injective f) :
    internalEdges G (f ∘ c) = internalEdges G c := by
  unfold internalEdges
  congr 1
  apply Finset.filter_congr
  intro e _
  obtain ⟨u, v, rfl⟩ := exists_pair_eq e
  simp [samePart_mk, hf.eq_iff]

theorem exists_partition_internal_add_le :
    ∀ (p : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree (p + 1) →
      ∃ c : W → Fin p, internalEdges H c + ecount H ≤ turanEdges (Fintype.card W) p := by
  intro p
  induction p with
  | zero =>
    intro W _ _ H _ hfree
    haveI : IsEmpty W := ⟨fun v => hfree {v} (SimpleGraph.isNClique_singleton.mpr rfl)⟩
    have hfin : H.edgeFinset = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e _
      obtain ⟨u, -, -⟩ := exists_pair_eq e
      exact IsEmpty.false u
    refine ⟨fun v => (IsEmpty.false v).elim, ?_⟩
    have hec : ecount H = 0 := by rw [ecount_eq_card, hfin]; simp
    simp [internalEdges, hfin, hec]
  | succ p ih =>
    intro W _ _ H _ hfree
    classical
    by_cases hW : Nonempty W
    · obtain ⟨x, -, hxmax⟩ := Finset.exists_max_image Finset.univ (fun v => H.degree v)
        Finset.univ_nonempty
      have hx : ∀ v : W, H.degree v ≤ H.degree x := fun v => hxmax v (Finset.mem_univ v)
      set B := H.neighborFinset x with hBdef
      set A := Bᶜ with hAdef
      have hdegx : H.degree x = B.card := rfl
      have hcardAB : A.card + B.card = Fintype.card W := by
        rw [add_comm]
        exact Finset.card_add_card_compl B
      obtain ⟨cB, hB⟩ := ih (H.induce (↑B : Set W))
        (cliqueFree_induce_neighbor H p x hfree)
      have hcardBcoe : Fintype.card (↑B : Set W) = B.card := by simp
      rw [hcardBcoe] at hB
      set c : W → Fin (p + 1) := fun v =>
        if hv : v ∈ B then Fin.castSucc (cB ⟨v, Finset.mem_coe.mpr hv⟩) else Fin.last p with hcdef
      have hc_def : ∀ v : W, c v
          = if hv : v ∈ B then Fin.castSucc (cB ⟨v, Finset.mem_coe.mpr hv⟩) else Fin.last p :=
        fun v => rfl
      have hne : ∀ i : Fin p, Fin.castSucc i ≠ Fin.last p :=
        fun i => ne_of_lt (Fin.castSucc_lt_last i)
      have hmemB : ∀ u : W, u ∈ B ↔ u ∉ A := by
        intro u
        simp [hAdef, Finset.mem_compl]
      have hsplit : H.edgeFinset.filter (samePart c)
          = (H.edgeFinset.filter (bothIn A))
            ∪ (H.edgeFinset.filter (fun e => bothIn B e ∧ samePart c e)) := by
        ext e
        obtain ⟨u, v, rfl⟩ := exists_pair_eq e
        simp only [Finset.mem_filter, Finset.mem_union, bothIn_mk, samePart_mk]
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
          by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
          simp [hc_def, huA, hvA, huB, hvB, hne, Fin.castSucc_inj, hmemB] <;>
            first
              | exact absurd huA ((hmemB u).mp huB)
              | exact absurd ((hmemB u).mpr huA) huB
              | exact absurd hvA ((hmemB v).mp hvB)
              | exact absurd ((hmemB v).mpr hvA) hvB
              | tauto
      have hdisj : Disjoint (H.edgeFinset.filter (bothIn A))
          (H.edgeFinset.filter (fun e => bothIn B e ∧ samePart c e)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 := (Finset.mem_filter.mp he1).2
        have h2 := (Finset.mem_filter.mp he2).2.1
        unfold bothIn at h1 h2
        have hmem : (Quot.out e).1 ∈ A ∧ (Quot.out e).1 ∈ B := ⟨h1.1, h2.1⟩
        rw [hAdef, Finset.mem_compl] at hmem
        exact hmem.1 hmem.2
      have hfunext : (fun x : (↑B : Set W) => c x.val) = Fin.castSucc ∘ cB := by
        funext x
        have hxB : x.val ∈ B := Finset.mem_coe.mp x.property
        simp [hc_def, hxB]
      have hint : internalEdges H c
          = ecount (H.induce (↑A : Set W)) + internalEdges (H.induce (↑B : Set W)) cB := by
        unfold internalEdges
        rw [hsplit, Finset.card_union_of_disjoint hdisj,
          card_filter_bothIn_eq_ecount_induce, ← ecount_eq_card,
          card_filter_bothIn_samePart_eq, hfunext,
          internalEdges_comp_injective _ _ _
            (Fin.castSucc_injective p)]
        rfl
      have hpart3 : H.edgeFinset.card
          = (H.edgeFinset.filter (bothIn A)).card
            + (H.edgeFinset.filter (crossIn A)).card
            + (H.edgeFinset.filter (bothIn B)).card := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := H.edgeFinset) (bothIn A)
        have hsplit2 : H.edgeFinset.filter (fun e => ¬ bothIn A e)
            = (H.edgeFinset.filter (crossIn A))
              ∪ (H.edgeFinset.filter (bothIn B)) := by
          ext e
          obtain ⟨u, v, rfl⟩ := exists_pair_eq e
          simp only [Finset.mem_filter, Finset.mem_union, bothIn_mk, crossIn_mk]
          by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
            simp [huA, hvA, hmemB]
        have hdisj2 : Disjoint (H.edgeFinset.filter (crossIn A))
            (H.edgeFinset.filter (bothIn B)) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          have h1 := (Finset.mem_filter.mp he1).2
          have h2 := (Finset.mem_filter.mp he2).2
          rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact (hmemB _).mp h2.1 h3
          · exact (hmemB _).mp h2.2 h4
        rw [hsplit2, Finset.card_union_of_disjoint hdisj2] at h1
        omega
      have hec : ecount H = ecount (H.induce (↑A : Set W))
          + (H.edgeFinset.filter (crossIn A)).card
          + ecount (H.induce (↑B : Set W)) := by
        rw [ecount_eq_card, hpart3, card_filter_bothIn_eq_ecount_induce,
          card_filter_bothIn_eq_ecount_induce, ← ecount_eq_card, ← ecount_eq_card]
      have hBothAcard : (H.edgeFinset.filter (bothIn A)).card
          = ecount (H.induce (↑A : Set W)) := by
        rw [ecount_eq_card]
        exact card_filter_bothIn_eq_ecount_induce H A
      have hdegA := sum_degree_eq_two_mul_add_cross H A
      rw [hBothAcard] at hdegA
      have hleA : (∑ v ∈ A, H.degree v) ≤ A.card * B.card := by
        calc (∑ v ∈ A, H.degree v) ≤ ∑ _v ∈ A, B.card := by
              apply Finset.sum_le_sum
              intro v _
              rw [← hdegx]
              exact hx v
          _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
      have hm : B.card = 0 ∨ 0 < p := by
        rcases Nat.eq_zero_or_pos p with hp | hp
        · left
          subst hp
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro v hv
          exact Fin.elim0 (cB ⟨v, Finset.mem_coe.mpr hv⟩)
        · exact Or.inr hp
      have hstep := turanEdges_add_last_ge A.card B.card p hm
      rw [hcardAB] at hstep
      refine ⟨c, ?_⟩
      omega
    · haveI : IsEmpty W := not_nonempty_iff.mp hW
      have hfin : H.edgeFinset = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e _
        obtain ⟨u, -, -⟩ := exists_pair_eq e
        exact IsEmpty.false u
      refine ⟨fun _ => Fin.last p, ?_⟩
      have hec : ecount H = 0 := by rw [ecount_eq_card, hfin]; simp
      have hint0 : internalEdges H (fun _ => Fin.last p) = 0 := by
        unfold internalEdges
        rw [hfin]
        simp
      simp [hint0, hec]
def fiberCard {V : Type*} {p : ℕ} [Fintype V] [DecidableEq V] (c : V → Fin p) (i : Fin p) : ℕ :=
  (Finset.univ.filter (fun v => c v = i)).card

def IsTuranGraph {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ c : V → Fin p, (∀ x y : V, T.Adj x y ↔ c x ≠ c y)
    ∧ ∀ i j : Fin p, ((fiberCard c i : ℤ) - (fiberCard c j : ℤ) ≤ 1)
      ∧ ((fiberCard c j : ℤ) - (fiberCard c i : ℤ) ≤ 1)

noncomputable def exVal (L : Set (Σ m : ℕ, SimpleGraph (Fin m))) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n),
    (∀ F ∈ L, ¬ Nonempty (F.2 ↪g G)) ∧ ecount G = k}

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p n t : ℕ), G.CliqueFree (p + 1) → n = Fintype.card V →
    ecount G + t = turanEdges n p →
    ∃ H0 : SimpleGraph V, (∀ x y : V, H0.Adj x y → G.Adj x y) ∧ H0.Colorable p
      ∧ ecount G ≤ ecount H0 + t

def claim_2 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p t : ℕ), G.CliqueFree (p + 1) →
    turanEdges (Fintype.card V) p ≤ ecount G + t →
    ∃ c : V → Fin p, editCard G (multipartGraph c) ≤ 3 * t

def claim_3 : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (m : ℕ) (F : SimpleGraph (Fin m)),
    ∃ n1 : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n1 < n →
      (¬ Nonempty (F ↪g G)) →
      ∃ H : SimpleGraph (Fin n), (∀ x y : Fin n, H.Adj x y → G.Adj x y)
        ∧ (¬ Nonempty (F ↪g H))
        ∧ ((ecount G : ℝ) - α * (n : ℝ) ^ 2 < (ecount H : ℝ))

def claim_4 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (L : Set (Σ m : ℕ, SimpleGraph (Fin m))) (p : ℕ), 1 ≤ p →
    (∀ F ∈ L, ¬ F.2.Colorable p) → (∃ F ∈ L, F.2.Colorable (p + 1)) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n0 < n →
      (∀ F ∈ L, ¬ Nonempty (F.2 ↪g G)) →
      ((1 - 1 / (p : ℝ)) * ((n.choose 2 : ℕ) : ℝ) - δ * (n : ℝ) ^ 2 ≤ (ecount G : ℝ)) →
      ∃ T : SimpleGraph (Fin n), IsTuranGraph p T ∧ (editCard G T : ℝ) ≤ ε * (n : ℝ) ^ 2

def claim_5 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p n t : ℕ),
    turanEdges n p ≤ ecount G + 2 * t → Fintype.card V = n →
    ∃ T : SimpleGraph V, IsTuranGraph p T ∧ (editCard G T : ℝ) ≤ (n : ℝ) * Real.sqrt ((t : ℝ) / (p : ℝ))

def claim_6 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (p n t : ℕ) (c : V → Fin p),
    Fintype.card V = n → turanEdges n p ≤ ecount (multipartGraph c) + 2 * t →
    (∑ i : Fin p, ((fiberCard c i : ℝ) - (n : ℝ) / (p : ℝ)) ^ 2) ≤ 4 * (t : ℝ)

def claim_7 : Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (F : SimpleGraph V) (H : SimpleGraph W) (s : ℕ),
    (Nonempty (F →g SimpleGraph.completeGraph (Fin s))) ↔ H.Colorable s

def claim_8 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (s : ℕ),
    (Nonempty (F →g SimpleGraph.completeGraph (Fin s))) ↔ F.Colorable s

def claim_9 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
    (∀ v : V, G.degree v ≤ G.degree x) →
    (∑ v ∈ (G.neighborFinset x)ᶜ, G.degree v)
      = 2 * ecount (G.induce (↑((G.neighborFinset x)ᶜ) : Set V))
        + (G.edgeFinset.filter (crossIn ((G.neighborFinset x)ᶜ))).card
    ∧ (∑ v ∈ (G.neighborFinset x)ᶜ, G.degree v)
      ≤ ((G.neighborFinset x)ᶜ).card * G.degree x

def claim_10 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) (x : V), G.CliqueFree (p + 2) →
    (G.induce (↑(G.neighborFinset x) : Set V)).CliqueFree (p + 1)

def claim_11 : Prop :=
  ∀ (a m p : ℕ), m = 0 ∨ 0 < p → a * m + turanEdges m p ≤ turanEdges (a + m) (p + 1)

def claim_12 : Prop :=
  ∀ (L : Set (Σ m : ℕ, SimpleGraph (Fin m))) (p : ℕ), 1 ≤ p →
    (∀ F ∈ L, ¬ F.2.Colorable p) → (∃ F ∈ L, F.2.Colorable (p + 1)) →
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (exVal L n : ℝ) - (1 - 1 / (p : ℝ)) * ((n.choose 2 : ℕ) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 2)

def claim_13 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G H K : SimpleGraph V),
    editCard G K ≤ editCard G H + editCard H K
    ∧ ((∀ x y : V, H.Adj x y → G.Adj x y) → editCard H G + ecount H = ecount G)

def claim_14 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℕ) (α : ℝ), H.CliqueFree (p + 1) →
    (turanEdges (Fintype.card V) p : ℝ) < (ecount H : ℝ) + 2 * α * (Fintype.card V : ℝ) ^ 2 →
    ∃ H0 : SimpleGraph V, (∀ x y : V, H0.Adj x y → H.Adj x y) ∧ H0.Colorable p
      ∧ (turanEdges (Fintype.card V) p : ℝ)
        < (ecount H0 : ℝ) + 4 * α * (Fintype.card V : ℝ) ^ 2

theorem prove_claim_1 : claim_1 := by
  intro V _ _ G _ p n t hfree hn ht
  obtain ⟨c, hc⟩ := exists_partition_internal_add_le p G hfree
  rw [hn] at ht
  have hintle : internalEdges G c ≤ t := by omega
  have hsum := ecount_partGraph_add_internal G c
  refine ⟨partGraph G c, fun _ _ h => h.1, ⟨SimpleGraph.Coloring.mk c (fun h => h.2)⟩, ?_⟩
  omega

theorem prove_claim_8 : claim_8 := by
  intro V _ _ F s
  exact Iff.rfl

theorem prove_claim_10 : claim_10 := by
  intro V _ _ G _ p x hfree
  exact cliqueFree_induce_neighbor G p x hfree

theorem prove_claim_11 : claim_11 := by
  intro a m p hm
  exact turanEdges_add_last_ge a m p hm

theorem prove_claim_9 : claim_9 := by
  intro V _ _ G _ x hx
  constructor
  · have h := sum_degree_eq_two_mul_add_cross G ((G.neighborFinset x)ᶜ)
    rw [card_filter_bothIn_eq_ecount_induce] at h
    rw [← ecount_eq_card] at h
    exact h
  · calc (∑ v ∈ (G.neighborFinset x)ᶜ, G.degree v)
        ≤ ∑ _v ∈ (G.neighborFinset x)ᶜ, G.degree x := by
          apply Finset.sum_le_sum
          intro v _
          exact hx v
      _ = ((G.neighborFinset x)ᶜ).card * G.degree x := by
          rw [Finset.sum_const, smul_eq_mul]

theorem prove_claim_2 : claim_2 := by
  intro V _ _ G _ p t hfree ht
  classical
  obtain ⟨c, hc⟩ := exists_partition_internal_add_le p G hfree
  have hintle : internalEdges G c ≤ t := by omega
  have hKmem : ∀ e : Sym2 V, e ∈ (multipartGraph c).edgeFinset ↔ ¬ samePart c e := by
    intro e
    obtain ⟨u, v, rfl⟩ := exists_pair_eq e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, samePart_mk]
    exact Iff.rfl
  have hsymm : (symmDiff G.edgeFinset (multipartGraph c).edgeFinset).card
      = (G.edgeFinset.filter (samePart c)).card
        + ((multipartGraph c).edgeFinset.filter (fun e => e ∉ G.edgeFinset)).card := by
    have hset : symmDiff G.edgeFinset (multipartGraph c).edgeFinset
        = (G.edgeFinset.filter (samePart c))
          ∪ ((multipartGraph c).edgeFinset.filter (fun e => e ∉ G.edgeFinset)) := by
      ext e
      simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_filter]
      rw [hKmem e]
      tauto
    have hdisj : Disjoint (G.edgeFinset.filter (samePart c))
        ((multipartGraph c).edgeFinset.filter (fun e => e ∉ G.edgeFinset)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).1
    rw [hset, Finset.card_union_of_disjoint hdisj]
  have hmiss : ((multipartGraph c).edgeFinset.filter (fun e => e ∉ G.edgeFinset)).card
      + (G.edgeFinset.filter (fun e => ¬ samePart c e)).card
      = (multipartGraph c).edgeFinset.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (multipartGraph c).edgeFinset) (fun e => e ∈ G.edgeFinset)
    have h2 : (multipartGraph c).edgeFinset.filter (fun e => e ∈ G.edgeFinset)
        = G.edgeFinset.filter (fun e => ¬ samePart c e) := by
      ext e
      simp only [Finset.mem_filter]
      rw [hKmem e]
      tauto
    rw [h2] at h1
    omega
  have hEKle : (multipartGraph c).edgeFinset.card ≤ turanEdges (Fintype.card V) p := by
    have h := ecount_multipartGraph_le_turan c
    rwa [ecount_eq_card] at h
  have hEc : ecount G = G.edgeFinset.card := ecount_eq_card G
  have hfilter := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (samePart c)
  have hintdef : internalEdges G c = (G.edgeFinset.filter (samePart c)).card := rfl
  refine ⟨c, ?_⟩
  rw [editCard_eq_card]
  omega

theorem prove_claim_13 : claim_13 := by
  intro V _ _ G H K
  constructor
  · have hsub : ((G.edgeSet \ K.edgeSet) ∪ (K.edgeSet \ G.edgeSet))
        ⊆ ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet))
          ∪ ((H.edgeSet \ K.edgeSet) ∪ (K.edgeSet \ H.edgeSet)) := by
      intro e he
      simp only [Set.mem_union, Set.mem_sdiff] at he ⊢
      by_cases heH : e ∈ H.edgeSet <;> tauto
    have hfin : ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet)).Finite := Set.toFinite _
    have hfin2 : ((H.edgeSet \ K.edgeSet) ∪ (K.edgeSet \ H.edgeSet)).Finite := Set.toFinite _
    unfold editCard
    calc ((G.edgeSet \ K.edgeSet) ∪ (K.edgeSet \ G.edgeSet)).ncard
        ≤ (((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet))
            ∪ ((H.edgeSet \ K.edgeSet) ∪ (K.edgeSet \ H.edgeSet))).ncard := by
          apply Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet)).ncard
            + ((H.edgeSet \ K.edgeSet) ∪ (K.edgeSet \ H.edgeSet)).ncard :=
          Set.ncard_union_le _ _
  · intro hsubHG
    have hsub : H.edgeSet ⊆ G.edgeSet := by
      intro e he
      obtain ⟨u, v, rfl⟩ := exists_pair_eq e
      rw [SimpleGraph.mem_edgeSet] at he ⊢
      exact hsubHG u v he
    have hdiff : (H.edgeSet \ G.edgeSet) = ∅ := Set.diff_eq_empty.mpr hsub
    unfold editCard ecount
    rw [hdiff, Set.empty_union]
    have h := Set.ncard_diff_add_ncard_of_subset hsub (s := H.edgeSet) (t := G.edgeSet)
    omega

theorem prove_claim_14 : claim_14 := by
  intro V _ _ H _ p α hfree hlt
  classical
  obtain ⟨c, hc⟩ := exists_partition_internal_add_le p H hfree
  have hsum := ecount_partGraph_add_internal H c
  refine ⟨partGraph H c, fun _ _ h => h.1, ⟨SimpleGraph.Coloring.mk c (fun h => h.2)⟩, ?_⟩
  have hcR : (internalEdges H c : ℝ) + (ecount H : ℝ)
      ≤ (turanEdges (Fintype.card V) p : ℝ) := by exact_mod_cast hc
  have hsumR : (ecount (partGraph H c) : ℝ) + (internalEdges H c : ℝ)
      = (ecount H : ℝ) := by exact_mod_cast hsum
  linarith
theorem refute_claim_6 : ¬ claim_6 := by
  intro h6
  have hfiber0 : fiberCard (fun v : Fin 11 => if v.val < 5 then (0 : Fin 2) else 1) 0 = 5 := by
    unfold fiberCard
    decide
  have hfiber1 : fiberCard (fun v : Fin 11 => if v.val < 5 then (0 : Fin 2) else 1) 1 = 6 := by
    unfold fiberCard
    decide
  have hec : ecount (multipartGraph (fun v : Fin 11 => if v.val < 5 then (0 : Fin 2) else 1))
      = 30 := by
    rw [ecount_multipartGraph, partEdges_two]
    show fiberCard (fun v : Fin 11 => if v.val < 5 then (0 : Fin 2) else 1) 0
      * fiberCard (fun v : Fin 11 => if v.val < 5 then (0 : Fin 2) else 1) 1 = 30
    rw [hfiber0, hfiber1]
  have hcard11 : Fintype.card (Fin 11) = 11 := by simp
  have htur6 : turanEdges 11 2
      ≤ ecount (multipartGraph (fun v : Fin 11 => if v.val < 5 then (0 : Fin 2) else 1))
        + 2 * 0 := by
    rw [turanEdges_eleven_two, hec]
  specialize h6 2 11 0 (fun v : Fin 11 => if v.val < 5 then (0 : Fin 2) else 1) hcard11 htur6
  rw [Fin.sum_univ_two, hfiber0, hfiber1] at h6
  norm_num at h6

theorem refute_claim_7 : ¬ claim_7 := by
  intro h7
  have hL : ¬ Nonempty ((SimpleGraph.completeGraph (Fin 2))
      →g SimpleGraph.completeGraph (Fin 1)) := by
    rintro ⟨φ⟩
    have hadj : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1 := by
      show (0 : Fin 2) ≠ 1
      decide
    have h2 := φ.map_rel hadj
    have heq : φ 0 = φ 1 := Subsingleton.elim _ _
    exact h2 heq
  have hR : (⊥ : SimpleGraph (Fin 2)).Colorable 1 := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
    intro v w h
    cases h
  have hiff := h7 (V := Fin 2) (W := Fin 2) (SimpleGraph.completeGraph (Fin 2))
    (⊥ : SimpleGraph (Fin 2)) 1
  exact hL (hiff.mpr hR)

def interGraph {V : Type*} (G H : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ H.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance decidableInterAdj {V : Type*} (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (x y : V) :
    Decidable ((interGraph G H).Adj x y) :=
  inferInstanceAs (Decidable (G.Adj x y ∧ H.Adj x y))

theorem edgeFinset_interGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (interGraph G H).edgeFinset = G.edgeFinset ∩ H.edgeFinset := by
  ext e
  obtain ⟨u, v, rfl⟩ := exists_pair_eq e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_inter]
  exact Iff.rfl

theorem edgeFinset_interGraph_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (interGraph H G).edgeFinset = (interGraph G H).edgeFinset := by
  ext e
  obtain ⟨u, v, rfl⟩ := exists_pair_eq e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact and_comm

theorem refute_claim_5 : ¬ claim_5 := by
  intro h5
  classical
  set c0 : Fin 4 → Fin 2 := fun v => if v = 3 then 1 else 0 with hc0def
  have hf0 : fiberCard c0 0 = 3 := by
    unfold fiberCard
    rw [hc0def]
    decide
  have hf1 : fiberCard c0 1 = 1 := by
    unfold fiberCard
    rw [hc0def]
    decide
  have hecG : ecount (multipartGraph c0) = 3 := by
    rw [ecount_multipartGraph, partEdges_two]
    show fiberCard c0 0 * fiberCard c0 1 = 3
    rw [hf0, hf1]
  have hedgeAll : ∀ A : Finset (Fin 4), A.card = 2 →
      editCard (multipartGraph c0)
        (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)) = 3 := by
    intro A hA
    have hpairG : (Finset.univ.filter
        (fun q : Fin 4 × Fin 4 => (multipartGraph c0).Adj q.1 q.2)).card = 6 := by
      have h := SimpleGraph.two_mul_card_edgeFinset (multipartGraph c0)
      have hEc : (multipartGraph c0).edgeFinset.card = 3 := by
        rw [← ecount_eq_card]
        exact hecG
      rw [hEc] at h
      exact h.symm
    have hfA0 : fiberCard (fun v => if v ∈ A then (0 : Fin 2) else 1) 0 = 2 := by
      unfold fiberCard
      have hfilter : Finset.univ.filter
          (fun v => (fun v => if v ∈ A then (0 : Fin 2) else 1) v = 0) = A := by
        ext v
        by_cases hv : v ∈ A <;> simp [hv]
      rw [hfilter]
      exact hA
    have hfA1 : fiberCard (fun v => if v ∈ A then (0 : Fin 2) else 1) 1 = 2 := by
      unfold fiberCard
      have hfilter : Finset.univ.filter
          (fun v => (fun v => if v ∈ A then (0 : Fin 2) else 1) v = 1) = Aᶜ := by
        ext v
        by_cases hv : v ∈ A <;> simp [hv]
      rw [hfilter, Finset.card_compl, hA]
      simp
    have hecT : ecount (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)) = 4 := by
      rw [ecount_multipartGraph, partEdges_two]
      show fiberCard (fun v => if v ∈ A then (0 : Fin 2) else 1) 0
        * fiberCard (fun v => if v ∈ A then (0 : Fin 2) else 1) 1 = 4
      rw [hfA0, hfA1]
    have hpairT : (Finset.univ.filter
        (fun q : Fin 4 × Fin 4 =>
          (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).Adj q.1 q.2)).card
        = 8 := by
      have h : 2 * ((multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset).card
          = (Finset.univ.filter
            (fun q : Fin 4 × Fin 4 =>
              (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).Adj q.1 q.2)).card :=
        SimpleGraph.two_mul_card_edgeFinset _
      have hEc : (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset.card
          = 4 := by
        rw [← ecount_eq_card]
        exact hecT
      rw [hEc] at h
      exact h.symm
    have hcommonPairs : (Finset.univ.filter
        (fun q : Fin 4 × Fin 4 => (multipartGraph c0).Adj q.1 q.2
          ∧ (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).Adj q.1 q.2)).card
        = 4 := by
      have hall : ∀ A : Finset (Fin 4), A.card = 2 →
          (Finset.univ.filter (fun q : Fin 4 × Fin 4 =>
            (multipartGraph c0).Adj q.1 q.2
            ∧ (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).Adj q.1 q.2)).card
            = 4 := by decide
      exact hall A hA
    have hcommonFin : ((interGraph (multipartGraph c0)
        (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1))).edgeFinset).card
        = 2 := by
      have h := SimpleGraph.two_mul_card_edgeFinset
        (interGraph (multipartGraph c0)
          (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)))
      have hpairEq : (Finset.univ.filter
          (fun q : Fin 4 × Fin 4 =>
            (interGraph (multipartGraph c0)
              (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1))).Adj q.1 q.2)).card
          = (Finset.univ.filter
            (fun q : Fin 4 × Fin 4 => (multipartGraph c0).Adj q.1 q.2
              ∧ (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).Adj q.1 q.2)).card :=
        rfl
      have h2 : 2 * ((interGraph (multipartGraph c0)
            (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1))).edgeFinset).card
          = (Finset.univ.filter
            (fun q : Fin 4 × Fin 4 => (multipartGraph c0).Adj q.1 q.2
              ∧ (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).Adj q.1 q.2)).card :=
        h.trans hpairEq
      omega
    have hsymmAdd : editCard (multipartGraph c0)
          (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1))
        + 2 * ((interGraph (multipartGraph c0)
          (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1))).edgeFinset).card
        = ecount (multipartGraph c0)
          + ecount (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)) := by
      rw [editCard_eq_card, ecount_eq_card, ecount_eq_card]
      have h1 : (symmDiff (multipartGraph c0).edgeFinset
            (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset).card
          = ((multipartGraph c0).edgeFinset.filter
              (fun e => e ∉ (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset)).card
            + ((multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset.filter
              (fun e => e ∉ (multipartGraph c0).edgeFinset)).card := by
        have hset : symmDiff (multipartGraph c0).edgeFinset
              (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset
            = ((multipartGraph c0).edgeFinset.filter
                (fun e => e ∉ (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset))
              ∪ ((multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset.filter
                (fun e => e ∉ (multipartGraph c0).edgeFinset)) := by
          ext e
          simp [Finset.mem_symmDiff]
        rw [hset, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).1
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (multipartGraph c0).edgeFinset)
        (fun e => e ∈ (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset)
      rw [Finset.filter_mem_eq_inter, ← edgeFinset_interGraph] at h2
      have h3 := Finset.card_filter_add_card_filter_not
        (s := (multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1)).edgeFinset)
        (fun e => e ∈ (multipartGraph c0).edgeFinset)
      rw [Finset.filter_mem_eq_inter, Finset.inter_comm, ← edgeFinset_interGraph] at h3
      omega
    omega
  have htur5 : turanEdges 4 2 ≤ ecount (multipartGraph c0) + 2 * 1 := by
    rw [turanEdges_four_two, hecG]
    norm_num
  have hcard4 : Fintype.card (Fin 4) = 4 := by simp
  obtain ⟨T, hTbal, hle⟩ := h5 (multipartGraph c0) 2 4 1 htur5 hcard4
  obtain ⟨cT, hTadj, hTfib⟩ := hTbal
  have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  have hsumfib : fiberCard cT 0 + fiberCard cT 1 = 4 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ (α := Fin 4)) (fun v => cT v = 0)
    have hfilter1 : Finset.univ.filter (fun v => ¬ cT v = 0)
        = Finset.univ.filter (fun v => cT v = 1) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        rcases hfin2 (cT v) with h0 | h1
        · exact absurd h0 h.2
        · exact h1
      · intro h
        refine ⟨h.1, ?_⟩
        rw [h.2]
        decide
    unfold fiberCard
    rw [hfilter1] at h
    simpa using h
  have hfT0 : fiberCard cT 0 = 2 := by
    have h01 := hTfib 0 1
    have h10 := hTfib 1 0
    omega
  have hfT1 : fiberCard cT 1 = 2 := by omega
  set A : Finset (Fin 4) := Finset.univ.filter (fun v => cT v = 0) with hAdef
  have hAcard : A.card = 2 := hfT0
  have hcTA : ∀ v : Fin 4, cT v = if v ∈ A then (0 : Fin 2) else 1 := by
    intro v
    rcases hfin2 (cT v) with hv | hv
    · have hvA : v ∈ A := by
        rw [hAdef]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hv, if_pos hvA]
    · have hvA : v ∉ A := by
        rw [hAdef]
        intro hm
        rw [Finset.mem_filter] at hm
        rw [hv] at hm
        exact (by decide : (1 : Fin 2) ≠ 0) hm.2
      rw [hv, if_neg hvA]
  have hTeq : T = multipartGraph (fun v => if v ∈ A then (0 : Fin 2) else 1) := by
    have hfun : cT = (fun v => if v ∈ A then (0 : Fin 2) else 1) := funext hcTA
    ext x y
    have h := hTadj x y
    rw [hfun] at h
    exact h
  rw [hTeq, hedgeAll A hAcard] at hle
  have hsqrt : Real.sqrt ((1 : ℝ) / (2 : ℝ)) < 3 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h4 : (4 : ℝ) * Real.sqrt ((1 : ℝ) / (2 : ℝ)) < 3 := by
    have hmul := mul_lt_mul_of_pos_left hsqrt (show (0 : ℝ) < 4 by norm_num)
    norm_num at hmul
    linarith
  push_cast at hle
  linarith

end Audit.A2738
