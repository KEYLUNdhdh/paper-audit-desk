import Mathlib

set_option autoImplicit false

namespace Audit.A2866

open Classical

def isDegenerate {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ H : G.Subgraph, H.verts.Nonempty → ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ d

def hasDegeneracy {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  isDegenerate G d ∧ ∀ d' < d, ¬ isDegenerate G d'

noncomputable def commonNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun w => ∀ r ∈ R, G.Adj r w)

inductive OrderedBKReachable {n : ℕ} (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)) :
    Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Prop
  | root : OrderedBKReachable G ord Finset.univ ∅ ∅
  | step {P R X : Finset (Fin n)} {v : Fin n} :
      OrderedBKReachable G ord P R X →
      v ∈ P →
      OrderedBKReachable G ord
        ((P.filter (fun w => ord.symm v ≤ ord.symm w)).filter (G.Adj v))
        (insert v R)
        ((X ∪ P.filter (fun w => ord.symm w < ord.symm v)).filter (G.Adj v))

def IsTomitaPivot {n : ℕ} (G : SimpleGraph (Fin n))
    (pivot : ∀ (P X : Finset (Fin n)), (P ∪ X).Nonempty → Fin n) : Prop :=
  ∀ P X (h : (P ∪ X).Nonempty),
    pivot P X h ∈ P ∪ X ∧
    ∀ w ∈ P ∪ X, (P.filter (G.Adj w)).card ≤ (P.filter (G.Adj (pivot P X h))).card

def IsValidOrder {n : ℕ} (order : Finset (Fin n) → List (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), (order S).Nodup ∧ ∀ v, v ∈ order S ↔ v ∈ S

noncomputable def bkLoop {n : ℕ} (G : SimpleGraph (Fin n))
    (P R : Finset (Fin n))
    (recCall : ∀ (P' : Finset (Fin n)), P'.card < P.card →
      Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n))) :
    List (Fin n) → Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n))
  | [], _, _ => []
  | v :: vs, Pcur, Xcur =>
    if hv : v ∈ Pcur ∧ Pcur ⊆ P then
      let hlt : (Pcur.filter (G.Adj v)).card < P.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨
          (Finset.filter_subset _ _).trans hv.2,
          fun heq => G.loopless.irrefl v (Finset.mem_filter.mp (heq ▸ hv.2 hv.1)).2⟩)
      recCall (Pcur.filter (G.Adj v)) hlt (insert v R) (Xcur.filter (G.Adj v)) ++
      bkLoop G P R recCall vs (Pcur.erase v) (insert v Xcur)
    else
      bkLoop G P R recCall vs Pcur Xcur

noncomputable def bkPivot {n : ℕ} (G : SimpleGraph (Fin n))
    (pivot : ∀ (P X : Finset (Fin n)), (P ∪ X).Nonempty → Fin n)
    (order : Finset (Fin n) → List (Fin n))
    (P R X : Finset (Fin n)) : List (Finset (Fin n)) :=
  if hPX : (P ∪ X).Nonempty then
    let u := pivot P X hPX
    let cands := order (P.filter (fun v => ¬ G.Adj u v))
    bkLoop G P R (fun P' _ R' X' => bkPivot G pivot order P' R' X') cands P X
  else
    [R]
termination_by P.card

def IsDegeneracyOrdering {n : ℕ} (G : SimpleGraph (Fin n))
    (ord : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  hasDegeneracy G d ∧
  ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card ≤ d

noncomputable def bkDegeneracy {n : ℕ} (G : SimpleGraph (Fin n))
    (ord : Equiv.Perm (Fin n))
    (pivot : ∀ (P X : Finset (Fin n)), (P ∪ X).Nonempty → Fin n)
    (order : Finset (Fin n) → List (Fin n)) : List (Finset (Fin n)) :=
  (List.finRange n).flatMap fun i =>
    let v := ord i
    let P := (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj v (ord j))).image ord
    let X := (Finset.univ.filter (fun j : Fin n => j < i ∧ G.Adj v (ord j))).image ord
    bkPivot G pivot order P {v} X

noncomputable def tomitaRHS (T : ℕ → ℝ) (d : ℝ) (p : ℕ) (hp : 0 < p) : ℝ :=
  (Finset.Icc 1 p).sup' (Finset.nonempty_Icc.mpr hp) (fun k => (k : ℝ) * T (p - k)) +
  d * (p : ℝ) ^ 2

def IsMaxClique {n : ℕ} (G : SimpleGraph (Fin n)) (C : Set (Fin n)) : Prop :=
  G.IsClique C ∧ ∀ {T : Set (Fin n)}, G.IsClique T → C ⊆ T → T ⊆ C

noncomputable def numMaxCliques {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {C : Set (Fin n) | IsMaxClique G C}.ncard

def claim_1 : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
    hasDegeneracy G d →
    (G.edgeSet.ncard : ℝ) ≤ (d : ℝ) * ((n : ℝ) - ((d : ℝ) + 1) / 2)

def claim_2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n)) (P R X : Finset (Fin n)),
    OrderedBKReachable G ord P R X →
    (hR : R.Nonempty) →
    Disjoint P X ∧
    P ∪ X = commonNeighbors G R ∧
    P = (commonNeighbors G R).filter (fun w => (R.image ord.symm).max' (hR.image _) < ord.symm w) ∧
    X = (commonNeighbors G R).filter (fun w => ¬ ((R.image ord.symm).max' (hR.image _) < ord.symm w))

def claim_3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (pivot : ∀ (P X : Finset (Fin n)), (P ∪ X).Nonempty → Fin n)
    (order : Finset (Fin n) → List (Fin n)),
    IsTomitaPivot G pivot →
    IsValidOrder order →
    ∀ (P R X : Finset (Fin n)),
      G.IsClique (R : Set (Fin n)) →
      Disjoint R P →
      Disjoint R X →
      Disjoint P X →
      P ∪ X = commonNeighbors G R →
      (bkPivot G pivot order P R X).Nodup ∧
      ∀ C : Finset (Fin n),
        C ∈ bkPivot G pivot order P R X ↔
        (IsMaxClique G (C : Set (Fin n)) ∧ R ⊆ C ∧ C ⊆ R ∪ P ∧ Disjoint C X)

def claim_4 : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n))
    (pivot : ∀ (P X : Finset (Fin n)), (P ∪ X).Nonempty → Fin n)
    (order : Finset (Fin n) → List (Fin n)),
    IsDegeneracyOrdering G ord d →
    IsTomitaPivot G pivot →
    IsValidOrder order →
    (bkDegeneracy G ord pivot order).Nodup ∧
    ∀ C : Finset (Fin n),
      C ∈ bkDegeneracy G ord pivot order ↔ IsMaxClique G (C : Set (Fin n))

def claim_5 : Prop :=
  ∀ (d e : ℝ), 0 < d → 0 < e →
  ∀ (T : ℕ → ℝ),
    T 0 ≤ e →
    (∀ p : ℕ, (hp : 0 < p) → T p ≤ tomitaRHS T d p hp) →
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, (hp : 0 < p) →
      T p ≤ tomitaRHS T d p hp ∧
      tomitaRHS T d p hp ≤ C * (3 : ℝ) ^ ((p : ℝ) / 3)

def claim_6 : Prop :=
  ∀ (n d : ℕ), 3 ∣ d → d + 3 ≤ n →
    (∀ G : SimpleGraph (Fin n), hasDegeneracy G d → numMaxCliques G ≤ (n - d) * 3 ^ (d / 3)) ∧
    (∃ G : SimpleGraph (Fin n), hasDegeneracy G d ∧ numMaxCliques G = (n - d) * 3 ^ (d / 3))

-- ========================
-- Helper lemmas for degeneracy and orderings
-- ========================

theorem isDegenerate_iff_finset {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    isDegenerate G d ↔
    ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ d := by
  constructor
  · intro hdeg S hS
    let H : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set (Fin n))
    have hH : H.verts.Nonempty := by
      simpa [H] using hS
    obtain ⟨v, hv, hcard⟩ := hdeg H hH
    have hvS : v ∈ S := by simpa [H] using hv
    refine ⟨v, hvS, ?_⟩
    have heq : H.neighborSet v = ((S.filter (G.Adj v)) : Set (Fin n)) := by
      ext w
      simp [H, SimpleGraph.Subgraph.neighborSet, SimpleGraph.Subgraph.induce, hvS, and_comm]
    rw [heq, Set.ncard_coe_finset] at hcard
    exact hcard
  · intro hfin H hH
    let S : Finset (Fin n) := H.verts.toFinset
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := hH
      exact ⟨x, Set.mem_toFinset.mpr hx⟩
    obtain ⟨v, hv, hcard⟩ := hfin S hS
    refine ⟨v, Set.mem_toFinset.mp hv, ?_⟩
    have hsub : H.neighborSet v ⊆ ((S.filter (G.Adj v)) : Set (Fin n)) := by
      intro w hw
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, S, Set.mem_toFinset]
      exact ⟨H.edge_vert hw.symm, H.adj_sub hw⟩
    calc (H.neighborSet v).ncard
        ≤ ((S.filter (G.Adj v)) : Set (Fin n)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (S.filter (G.Adj v)).card := Set.ncard_coe_finset _
      _ ≤ d := hcard

def IsDegList {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : List (Fin n) → Prop
  | [] => True
  | v :: vs => (vs.filter (fun w => decide (G.Adj v w))).length ≤ d ∧ IsDegList G d vs

theorem exists_degList {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (hdeg : ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ d) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∃ L : List (Fin n), L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧ IsDegList G d L := by
  intro k
  induction k with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨[], List.nodup_nil, by simp, trivial⟩
  | succ k ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hvdeg⟩ := hdeg S hne
    have hcard' : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hv, hcard]
      omega
    obtain ⟨vs, hvs_nodup, hvs_mem, hvs_deg⟩ := ih (S.erase v) hcard'
    refine ⟨v :: vs, ?_, ?_, ?_, hvs_deg⟩
    · rw [List.nodup_cons]
      refine ⟨?_, hvs_nodup⟩
      intro hvin
      exact (Finset.mem_erase.mp ((hvs_mem v).mp hvin)).1 rfl
    · intro x
      simp only [List.mem_cons, hvs_mem, Finset.mem_erase]
      by_cases hx : x = v
      · subst hx; simp [hv]
      · simp [hx]
    · have hlen : (vs.filter (fun w => decide (G.Adj v w))).length =
          ((S.erase v).filter (G.Adj v)).card := by
        have hnd : (vs.filter (fun w => decide (G.Adj v w))).Nodup := hvs_nodup.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext w
        simp [List.mem_toFinset, List.mem_filter, hvs_mem]
      rw [hlen]
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))).trans hvdeg

theorem exists_degeneracy_ordering_of_isDegenerate {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (hdeg : isDegenerate G d) :
    ∃ ord : Equiv.Perm (Fin n),
      ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card ≤ d := by
  have hfin := (isDegenerate_iff_finset G d).mp hdeg
  obtain ⟨L, hnodup, hmem, hdegL⟩ := exists_degList G d hfin n Finset.univ (by simp)
  have hlen : L.length = n := by
    have h1 := List.toFinset_card_of_nodup hnodup
    have h2 : L.toFinset = Finset.univ := by
      ext x; simp [List.mem_toFinset, hmem]
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  let f : Fin n → Fin n := fun i => L[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext this
  let ord : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨ord, ?_⟩
  intro i
  have hdrop_deg : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < l.length),
      IsDegList G d l →
      ((l.drop (k + 1)).filter (fun w => decide (G.Adj (l[k]'hk) w))).length ≤ d := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a t ih =>
      intro k hk hdl
      cases k with
      | zero =>
        simpa using hdl.1
      | succ k' =>
        exact ih k' (by simpa using hk) hdl.2
  have hbound := hdrop_deg L i.val (by omega) hdegL
  have hcard_eq :
      (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card =
      ((L.drop (i.val + 1)).filter (fun w => decide (G.Adj (L[i.val]'(by omega)) w))).length := by
    have hnd_drop : ((L.drop (i.val + 1)).filter (fun w => decide (G.Adj (L[i.val]'(by omega)) w))).Nodup :=
      hnodup.drop.filter _
    rw [← List.toFinset_card_of_nodup hnd_drop]
    refine Finset.card_bij (fun j _ => ord j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, hj.2⟩
      have hget : L[j.val]'(by omega) = (L.drop (i.val + 1))[j.val - (i.val + 1)]'(by simp; omega) := by
        rw [List.getElem_drop]
        congr 1
        omega
      change L[j.val]'(by omega) ∈ L.drop (i.val + 1)
      rw [hget]
      exact List.getElem_mem _
    · intro j1 _ j2 _ h
      exact ord.injective h
    · intro w hw
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
      obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw.1
      simp only [List.length_drop] at hk
      have hk' : i.val + 1 + k < n := by omega
      refine ⟨⟨i.val + 1 + k, hk'⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [Fin.lt_def]; omega, ?_⟩
        change G.Adj (L[i.val]'(by omega)) (L[i.val + 1 + k]'(by omega))
        have hget : L[i.val + 1 + k]'(by omega) = w := by
          rw [← hkw, List.getElem_drop]
        rw [hget]
        exact hw.2
      · change L[i.val + 1 + k]'(by omega) = w
        rw [← hkw, List.getElem_drop]
  rw [hcard_eq]
  exact hbound

theorem degeneracy_le_pred {n d : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hd : hasDegeneracy G d) : d ≤ n - 1 := by
  by_contra hgt
  push_neg at hgt
  have h1 : isDegenerate G (n - 1) := by
    rw [isDegenerate_iff_finset]
    intro S hS
    obtain ⟨v, hv⟩ := hS
    refine ⟨v, hv, ?_⟩
    have hsub : S.filter (G.Adj v) ⊆ Finset.univ.erase v := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hw.2), Finset.mem_univ w⟩
    calc (S.filter (G.Adj v)).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by simp
  exact hd.2 (n - 1) (by omega) h1

-- ========================
-- Proof of claim_1 (Lemma 1)
-- ========================

theorem prove_claim_1 : claim_1 := by
  intro n d G hdeg
  by_cases hn : n = 0
  · subst hn
    have hd0 : d = 0 := by
      by_contra hdpos
      have h0 : isDegenerate G 0 := by
        intro H hH
        obtain ⟨v, _⟩ := hH
        exact Fin.elim0 v
      exact hdeg.2 0 (Nat.pos_of_ne_zero hdpos) h0
    subst hd0
    have he : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u v => exact Fin.elim0 u
    rw [he, Set.ncard_empty]
    norm_num
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hd_le : d ≤ n - 1 := degeneracy_le_pred G hn_pos hdeg
    obtain ⟨ord, hord⟩ := exists_degeneracy_ordering_of_isDegenerate G d hdeg.1
    have hedge_eq : G.edgeSet.ncard =
        ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
      have hsum : ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj (ord p.1) (ord p.2))).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]
      rw [hsum]
      symm
      refine Finset.card_bij (fun p _ => s(ord p.1, ord p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact G.mem_edgeFinset.mpr hp.2
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (ord.injective h1) (ord.injective h2)
        · have h1' := ord.injective h1
          have h2' := ord.injective h2
          exact absurd (lt_trans hp1.1 (h2'.symm ▸ (h1'.symm ▸ hp2.1))) (lt_irrefl _)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          have hne : u ≠ v := G.ne_of_adj hadj
          let i := ord.symm u
          let j := ord.symm v
          have hij : i ≠ j := fun h => hne (by simpa [i, j] using congrArg ord h)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · refine ⟨(i, j), ?_, ?_⟩
            · simp [i, j, hlt, hadj]
            · simp [i, j]
          · refine ⟨(j, i), ?_, ?_⟩
            · simp [i, j, hgt, hadj.symm]
            · simp [i, j, Sym2.eq_swap]
    have hbound_nat : 2 * G.edgeSet.ncard ≤ d * (2 * n - d - 1) := by
      rw [hedge_eq]
      have hterm : ∀ i : Fin n,
          (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card ≤
          if i.val < n - d then d else n - 1 - i.val := by
        intro i
        split_ifs with hlt
        · exact hord i
        · calc (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card
              ≤ (Finset.univ.filter (fun j : Fin n => i < j)).card :=
                Finset.card_le_card (fun j hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  exact hj.1)
            _ = n - 1 - i.val := by
                have hbij : (Finset.univ.filter (fun j : Fin n => i < j)).card =
                    (Finset.Ioo i.val n).card := by
                  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
                  · intro j hj
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    exact Finset.mem_Ioo.mpr ⟨hj, j.isLt⟩
                  · intro j1 _ j2 _ h; exact Fin.ext h
                  · intro m hm
                    rw [Finset.mem_Ioo] at hm
                    exact ⟨⟨m, hm.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1, rfl⟩
                rw [hbij, Nat.card_Ioo]
                omega
      have hsum_le : ∑ i : Fin n,
          (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card ≤
          ∑ i : Fin n, (if i.val < n - d then d else n - 1 - i.val) :=
        Finset.sum_le_sum fun i _ => hterm i
      have hsum_eval : 2 * ∑ i : Fin n, (if i.val < n - d then d else n - 1 - i.val) =
          d * (2 * n - d - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if k < n - d then d else n - 1 - k)]
        have hsplit : ∑ k ∈ Finset.range n, (if k < n - d then d else n - 1 - k) =
            (∑ k ∈ Finset.range (n - d), d) +
            (∑ k ∈ Finset.Ico (n - d) n, (n - 1 - k)) := by
          have hunion : Finset.range n = Finset.range (n - d) ∪ Finset.Ico (n - d) n := by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range (n - d)) (Finset.Ico (n - d) n) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
            omega
          rw [hunion, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [if_pos (Finset.mem_range.mp hk)]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)]
        rw [hsplit, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have htail : ∑ k ∈ Finset.Ico (n - d) n, (n - 1 - k) = ∑ j ∈ Finset.range d, j := by
          refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            simp only [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h
            simp only [Finset.mem_Ico] at hk1 hk2
            omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k _; rfl
        rw [htail]
        have hgauss : 2 * ∑ j ∈ Finset.range d, j = d * (d - 1) := by
          have := Finset.sum_range_id_mul_two d
          linarith
        have hmul : 2 * ((n - d) * d + ∑ j ∈ Finset.range d, j) =
            2 * (n - d) * d + d * (d - 1) := by
          linarith
        rw [hmul]
        rcases d with _ | d'
        · simp
        · have hdn : d' + 1 ≤ n := by omega
          have hsub1 : d' + 1 - 1 = d' := by omega
          rw [hsub1]
          zify [hdn, show d' + 1 ≤ 2 * n by omega, show 1 ≤ 2 * n - (d' + 1) by omega]
          ring
      omega
    have hcast : (2 : ℝ) * (G.edgeSet.ncard : ℝ) ≤ (d : ℝ) * (2 * (n : ℝ) - (d : ℝ) - 1) := by
      have h1 : ((2 * G.edgeSet.ncard : ℕ) : ℝ) ≤ ((d * (2 * n - d - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hbound_nat
      have h2 : d + 1 ≤ 2 * n := by omega
      push_cast [Nat.cast_sub h2, Nat.cast_sub (show d ≤ 2 * n by omega),
        Nat.cast_sub (show 1 ≤ 2 * n - d by omega)] at h1
      linarith
    linarith

-- ========================
-- Proof of claim_2 (Observation 1)
-- ========================

theorem orderedBK_inv {n : ℕ} (G : SimpleGraph (Fin n)) (ord : Equiv.Perm (Fin n))
    {P R X : Finset (Fin n)} (hreach : OrderedBKReachable G ord P R X) :
    (R = ∅ ∧ P = Finset.univ ∧ X = ∅) ∨
    (∃ hR : R.Nonempty,
      P = (commonNeighbors G R).filter (fun w => (R.image ord.symm).max' (hR.image _) < ord.symm w) ∧
      X = (commonNeighbors G R).filter (fun w => ¬ ((R.image ord.symm).max' (hR.image _) < ord.symm w))) := by
  induction hreach with
  | root =>
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | @step P R X v hprev hv ih =>
    right
    have hR' : (insert v R).Nonempty := Finset.insert_nonempty v R
    refine ⟨hR', ?_, ?_⟩
    · rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨hR, hP, hX⟩
      · have hmax : ((insert v (∅ : Finset (Fin n))).image ord.symm).max' (hR'.image _) = ord.symm v := by
          simp
        rw [hmax]
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, commonNeighbors,
          Finset.mem_insert, Finset.notMem_empty, or_false, forall_eq]
        constructor
        · rintro ⟨hle, hadj⟩
          refine ⟨hadj, lt_of_le_of_ne hle ?_⟩
          intro heq
          exact G.loopless.irrefl v ((ord.symm.injective heq) ▸ hadj)
        · rintro ⟨hadj, hlt⟩
          exact ⟨le_of_lt hlt, hadj⟩
      · have hv_mem : v ∈ (commonNeighbors G R).filter
            (fun w => (R.image ord.symm).max' (hR.image _) < ord.symm w) := hP ▸ hv
        have hv_gt : (R.image ord.symm).max' (hR.image _) < ord.symm v := (Finset.mem_filter.mp hv_mem).2
        have hmax : ((insert v R).image ord.symm).max' (hR'.image _) = ord.symm v := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro idx hidx
            rcases Finset.mem_image.mp hidx with ⟨r, hr, rfl⟩
            rcases Finset.mem_insert.mp hr with rfl | hrR
            · exact le_rfl
            · exact le_of_lt (lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hrR)) hv_gt)
          · exact Finset.le_max' _ (ord.symm v) (Finset.mem_image_of_mem _ (Finset.mem_insert_self v R))
        rw [hmax, hP]
        ext w
        simp only [Finset.mem_filter, commonNeighbors, Finset.mem_univ, true_and,
          Finset.mem_insert, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨⟨hcn, _⟩, hle⟩, hadj⟩
          refine ⟨⟨hadj, hcn⟩, lt_of_le_of_ne hle ?_⟩
          intro heq
          exact G.loopless.irrefl v ((ord.symm.injective heq) ▸ hadj)
        · rintro ⟨⟨hadj, hcn⟩, hlt⟩
          exact ⟨⟨⟨hcn, lt_trans hv_gt hlt⟩, le_of_lt hlt⟩, hadj⟩
    · rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨hR, hP, hX⟩
      · have hmax : ((insert v (∅ : Finset (Fin n))).image ord.symm).max' (hR'.image _) = ord.symm v := by
          simp
        rw [hmax]
        ext w
        simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and,
          commonNeighbors, Finset.mem_insert, Finset.notMem_empty, or_false, forall_eq]
        constructor
        · rintro ⟨hlt, hadj⟩
          exact ⟨hadj, not_lt.mpr (le_of_lt hlt)⟩
        · rintro ⟨hadj, hnlt⟩
          refine ⟨lt_of_le_of_ne (not_lt.mp hnlt) ?_, hadj⟩
          intro heq
          exact G.loopless.irrefl v ((ord.symm.injective heq) ▸ hadj)
      · have hv_mem : v ∈ (commonNeighbors G R).filter
            (fun w => (R.image ord.symm).max' (hR.image _) < ord.symm w) := hP ▸ hv
        have hv_gt : (R.image ord.symm).max' (hR.image _) < ord.symm v := (Finset.mem_filter.mp hv_mem).2
        have hmax : ((insert v R).image ord.symm).max' (hR'.image _) = ord.symm v := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro idx hidx
            rcases Finset.mem_image.mp hidx with ⟨r, hr, rfl⟩
            rcases Finset.mem_insert.mp hr with rfl | hrR
            · exact le_rfl
            · exact le_of_lt (lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hrR)) hv_gt)
          · exact Finset.le_max' _ (ord.symm v) (Finset.mem_image_of_mem _ (Finset.mem_insert_self v R))
        rw [hmax, hP, hX]
        ext w
        simp only [Finset.mem_filter, Finset.mem_union, commonNeighbors, Finset.mem_univ, true_and,
          Finset.mem_insert, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨hcn, hnlt⟩ | ⟨⟨hcn, _⟩, hlt⟩, hadj⟩
          · exact ⟨⟨hadj, hcn⟩, not_lt.mpr (le_of_lt (lt_of_le_of_lt (not_lt.mp hnlt) hv_gt))⟩
          · exact ⟨⟨hadj, hcn⟩, not_lt.mpr (le_of_lt hlt)⟩
        · rintro ⟨⟨hadj, hcn⟩, hnlt⟩
          have hw_lt : ord.symm w < ord.symm v :=
            lt_of_le_of_ne (not_lt.mp hnlt) (fun heq => G.loopless.irrefl v ((ord.symm.injective heq) ▸ hadj))
          by_cases hm : (R.image ord.symm).max' (hR.image _) < ord.symm w
          · exact ⟨Or.inr ⟨⟨hcn, hm⟩, hw_lt⟩, hadj⟩
          · exact ⟨Or.inl ⟨hcn, hm⟩, hadj⟩

theorem prove_claim_2 : claim_2 := by
  intro n G ord P R X hreach hR
  rcases orderedBK_inv G ord hreach with ⟨hRe, _, _⟩ | ⟨hR', hP, hX⟩
  · exact absurd hRe hR.ne_empty
  · have hP' : P = (commonNeighbors G R).filter
        (fun w => (R.image ord.symm).max' (hR.image _) < ord.symm w) := hP
    have hX' : X = (commonNeighbors G R).filter
        (fun w => ¬ ((R.image ord.symm).max' (hR.image _) < ord.symm w)) := hX
    refine ⟨?_, ?_, hP', hX'⟩
    · rw [hP', hX', Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
    · rw [hP', hX']
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto

-- ========================
-- Proof of claim_3 (Lemma 2)
-- ========================

theorem commonNeighbors_insert {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (R : Finset (Fin n)) :
    commonNeighbors G (insert v R) = (commonNeighbors G R).filter (G.Adj v) := by
  ext w
  simp [commonNeighbors, and_comm]

theorem isClique_insert_of_mem_commonNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    {R : Finset (Fin n)} {v : Fin n}
    (hR : G.IsClique (R : Set (Fin n))) (hv : v ∈ commonNeighbors G R) :
    G.IsClique ((insert v R : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
  simp only [commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hx with rfl | hxR <;> rcases hy with rfl | hyR
  · exact absurd rfl hxy
  · exact (hv y hyR).symm
  · exact hv x hxR
  · exact hR hxR hyR hxy

theorem bkLoop_spec {n : ℕ} (G : SimpleGraph (Fin n))
    (P R : Finset (Fin n))
    (recCall : ∀ (P' : Finset (Fin n)), P'.card < P.card →
      Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n)))
    (hrec : ∀ (P' : Finset (Fin n)) (hlt : P'.card < P.card) (v : Fin n) (X' : Finset (Fin n)),
      v ∈ P →
      G.IsClique ((insert v R : Finset (Fin n)) : Set (Fin n)) →
      Disjoint (insert v R) P' →
      Disjoint (insert v R) X' →
      Disjoint P' X' →
      P' ∪ X' = commonNeighbors G (insert v R) →
      (recCall P' hlt (insert v R) X').Nodup ∧
      ∀ C : Finset (Fin n),
        C ∈ recCall P' hlt (insert v R) X' ↔
        (IsMaxClique G (C : Set (Fin n)) ∧ insert v R ⊆ C ∧ C ⊆ insert v R ∪ P' ∧ Disjoint C X'))
    (hR : G.IsClique (R : Set (Fin n)))
    (hRPX : ∀ Pcur Xcur, Pcur ∪ Xcur = commonNeighbors G R → Disjoint R Pcur ∧ Disjoint R Xcur) :
    ∀ (vs : List (Fin n)) (Pcur Xcur : Finset (Fin n)),
      vs.Nodup →
      (∀ v ∈ vs, v ∈ Pcur) →
      Pcur ⊆ P →
      Disjoint Pcur Xcur →
      Pcur ∪ Xcur = commonNeighbors G R →
      (bkLoop G P R recCall vs Pcur Xcur).Nodup ∧
      ∀ C : Finset (Fin n),
        C ∈ bkLoop G P R recCall vs Pcur Xcur ↔
        (IsMaxClique G (C : Set (Fin n)) ∧ R ⊆ C ∧ Disjoint C Xcur ∧ ∃ v ∈ vs, v ∈ C) := by
  intro vs
  induction vs with
  | nil =>
    intro Pcur Xcur _ _ _ _ _
    simp [bkLoop]
  | cons v vs ih =>
    intro Pcur Xcur hnd hsub hPcur hdisj hunion
    rw [List.nodup_cons] at hnd
    have hvPcur : v ∈ Pcur := hsub v (List.mem_cons_self ..)
    have hv_cond : v ∈ Pcur ∧ Pcur ⊆ P := ⟨hvPcur, hPcur⟩
    have hv_cn : v ∈ commonNeighbors G R := by
      rw [← hunion]
      exact Finset.mem_union_left Xcur hvPcur
    have hv_clique : G.IsClique ((insert v R : Finset (Fin n)) : Set (Fin n)) :=
      isClique_insert_of_mem_commonNeighbors G hR hv_cn
    have hdisj_sub : Disjoint (Pcur.filter (G.Adj v)) (Xcur.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hw1).1 (Finset.mem_filter.mp hw2).1
    have hunion_sub : Pcur.filter (G.Adj v) ∪ Xcur.filter (G.Adj v) = commonNeighbors G (insert v R) := by
      rw [← Finset.filter_union, hunion, commonNeighbors_insert]
    have hdisj_ins : Disjoint (insert v R) (Pcur.filter (G.Adj v)) ∧
        Disjoint (insert v R) (Xcur.filter (G.Adj v)) := by
      constructor <;> rw [Finset.disjoint_left] <;> intro w hw1 hw2
      · have hcn' : w ∈ commonNeighbors G (insert v R) := by
          rw [← hunion_sub]; exact Finset.mem_union_left _ hw2
        exact G.loopless.irrefl w ((Finset.mem_filter.mp hcn').2 w hw1)
      · have hcn' : w ∈ commonNeighbors G (insert v R) := by
          rw [← hunion_sub]; exact Finset.mem_union_right _ hw2
        exact G.loopless.irrefl w ((Finset.mem_filter.mp hcn').2 w hw1)
    have hlt : (Pcur.filter (G.Adj v)).card < P.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨
        (Finset.filter_subset _ _).trans hPcur,
        fun heq => G.loopless.irrefl v (Finset.mem_filter.mp (heq ▸ hPcur hvPcur)).2⟩)
    have hhead := hrec (Pcur.filter (G.Adj v)) hlt v (Xcur.filter (G.Adj v))
      (hPcur hvPcur) hv_clique hdisj_ins.1 hdisj_ins.2 hdisj_sub hunion_sub
    have hsub_tail : ∀ w ∈ vs, w ∈ Pcur.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, hsub w (List.mem_cons_of_mem v hw)⟩
      intro heq
      exact hnd.1 (heq ▸ hw)
    have hPcur_tail : Pcur.erase v ⊆ P := (Finset.erase_subset v Pcur).trans hPcur
    have hdisj_tail : Disjoint (Pcur.erase v) (insert v Xcur) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_erase] at hw1
      rcases Finset.mem_insert.mp hw2 with rfl | hwX
      · exact hw1.1 rfl
      · exact Finset.disjoint_left.mp hdisj hw1.2 hwX
    have hunion_tail : Pcur.erase v ∪ insert v Xcur = commonNeighbors G R := by
      rw [← hunion]
      ext w
      by_cases hwv : w = v
      · subst hwv; simp [hvPcur]
      · simp [hwv]
    have htail := ih (Pcur.erase v) (insert v Xcur) hnd.2 hsub_tail hPcur_tail hdisj_tail hunion_tail
    simp only [bkLoop, dif_pos hv_cond]
    have hhead_equiv : ∀ C : Finset (Fin n),
        (IsMaxClique G (C : Set (Fin n)) ∧ insert v R ⊆ C ∧
          C ⊆ insert v R ∪ Pcur.filter (G.Adj v) ∧ Disjoint C (Xcur.filter (G.Adj v))) ↔
        (IsMaxClique G (C : Set (Fin n)) ∧ R ⊆ C ∧ Disjoint C Xcur ∧ v ∈ C) := by
      intro C
      constructor
      · rintro ⟨hmax, hins, _, hdisjCX⟩
        refine ⟨hmax, (Finset.subset_insert v R).trans hins, ?_, hins (Finset.mem_insert_self v R)⟩
        rw [Finset.disjoint_left]
        intro x hxC hxX
        have hxv : x ≠ v := by
          intro heq
          exact Finset.disjoint_left.mp hdisj hvPcur (heq ▸ hxX)
        have hadj : G.Adj v x := hmax.1 (hins (Finset.mem_insert_self v R)) hxC hxv.symm
        exact Finset.disjoint_left.mp hdisjCX hxC (Finset.mem_filter.mpr ⟨hxX, hadj⟩)
      · rintro ⟨hmax, hRC, hdisjCX, hvC⟩
        have hins : insert v R ⊆ C := Finset.insert_subset hvC hRC
        refine ⟨hmax, hins, ?_, ?_⟩
        · intro x hxC
          by_cases hxR : x ∈ insert v R
          · exact Finset.mem_union_left _ hxR
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
            · have hx_cn : x ∈ commonNeighbors G R := by
                simp only [commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
                intro r hr
                have hrx : r ≠ x := fun h => hxR (Finset.mem_insert_of_mem (h ▸ hr))
                exact hmax.1 (hRC hr) hxC hrx
              rw [← hunion] at hx_cn
              rcases Finset.mem_union.mp hx_cn with hxP | hxX
              · exact hxP
              · exact absurd hxX (Finset.disjoint_left.mp hdisjCX hxC)
            · have hvx : v ≠ x := fun h => hxR (h ▸ Finset.mem_insert_self v R)
              exact hmax.1 hvC hxC hvx
        · rw [Finset.disjoint_left]
          intro x hxC hxF
          exact Finset.disjoint_left.mp hdisjCX hxC (Finset.mem_filter.mp hxF).1
    constructor
    · rw [List.nodup_append]
      refine ⟨hhead.1, htail.1, ?_⟩
      intro C hC1 C' hC2 hEq
      subst hEq
      have h1 := (hhead_equiv C).mp ((hhead.2 C).mp hC1)
      have h2 := (htail.2 C).mp hC2
      exact Finset.disjoint_left.mp h2.2.2.1 h1.2.2.2 (Finset.mem_insert_self v Xcur)
    · intro C
      rw [List.mem_append, hhead.2, hhead_equiv, htail.2]
      constructor
      · rintro (⟨hmax, hRC, hdisjCX, hvC⟩ | ⟨hmax, hRC, hdisjCX', ⟨w, hwvs, hwC⟩⟩)
        · exact ⟨hmax, hRC, hdisjCX, ⟨v, List.mem_cons_self .., hvC⟩⟩
        · refine ⟨hmax, hRC, ?_, ⟨w, List.mem_cons_of_mem v hwvs, hwC⟩⟩
          exact hdisjCX'.mono_right (Finset.subset_insert v Xcur)
      · rintro ⟨hmax, hRC, hdisjCX, ⟨w, hwin, hwC⟩⟩
        by_cases hvC : v ∈ C
        · exact Or.inl ⟨hmax, hRC, hdisjCX, hvC⟩
        · right
          rcases List.mem_cons.mp hwin with rfl | hwvs
          · exact absurd hwC hvC
          · refine ⟨hmax, hRC, ?_, ⟨w, hwvs, hwC⟩⟩
            rw [Finset.disjoint_left]
            intro x hxC hxins
            rcases Finset.mem_insert.mp hxins with rfl | hxX
            · exact hvC hxC
            · exact Finset.disjoint_left.mp hdisjCX hxC hxX

theorem bkPivot_spec {n : ℕ} (G : SimpleGraph (Fin n))
    (pivot : ∀ (P X : Finset (Fin n)), (P ∪ X).Nonempty → Fin n)
    (order : Finset (Fin n) → List (Fin n))
    (hpiv : IsTomitaPivot G pivot)
    (hord : IsValidOrder order) :
    ∀ (k : ℕ) (P R X : Finset (Fin n)),
      P.card = k →
      G.IsClique (R : Set (Fin n)) →
      Disjoint R P →
      Disjoint R X →
      Disjoint P X →
      P ∪ X = commonNeighbors G R →
      (bkPivot G pivot order P R X).Nodup ∧
      ∀ C : Finset (Fin n),
        C ∈ bkPivot G pivot order P R X ↔
        (IsMaxClique G (C : Set (Fin n)) ∧ R ⊆ C ∧ C ⊆ R ∪ P ∧ Disjoint C X) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P R X hcard hR hRP hRX hPX hunion
    rw [bkPivot]
    by_cases hne : (P ∪ X).Nonempty
    · rw [dif_pos hne]
      let u := pivot P X hne
      let cands := order (P.filter (fun v => ¬ G.Adj u v))
      have hu_mem : u ∈ P ∪ X := (hpiv P X hne).1
      have hcands_nd : cands.Nodup := (hord _).1
      have hcands_mem : ∀ v, v ∈ cands ↔ v ∈ P ∧ ¬ G.Adj u v := by
        intro v
        rw [(hord _).2, Finset.mem_filter]
      have hloop := bkLoop_spec G P R
        (fun P' _ R' X' => bkPivot G pivot order P' R' X')
        (fun P' hlt v X' _ hvcl h1 h2 h3 h4 =>
          ih P'.card (hcard ▸ hlt) P' (insert v R) X' rfl hvcl h1 h2 h3 h4)
        hR
        (fun Pcur Xcur hu' => by
          constructor <;> rw [Finset.disjoint_left] <;> intro w hw1 hw2
          · have hcn : w ∈ commonNeighbors G R := by rw [← hu']; exact Finset.mem_union_left _ hw2
            exact G.loopless.irrefl w ((Finset.mem_filter.mp hcn).2 w hw1)
          · have hcn : w ∈ commonNeighbors G R := by rw [← hu']; exact Finset.mem_union_right _ hw2
            exact G.loopless.irrefl w ((Finset.mem_filter.mp hcn).2 w hw1))
        cands P X hcands_nd (fun v hv => ((hcands_mem v).mp hv).1) Finset.Subset.rfl hPX hunion
      refine ⟨hloop.1, ?_⟩
      intro C
      rw [hloop.2 C]
      constructor
      · rintro ⟨hmax, hRC, hdisjCX, _⟩
        refine ⟨hmax, hRC, ?_, hdisjCX⟩
        intro x hxC
        by_cases hxR : x ∈ R
        · exact Finset.mem_union_left P hxR
        · refine Finset.mem_union_right R ?_
          have hx_cn : x ∈ commonNeighbors G R := by
            simp only [commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
            intro r hr
            exact hmax.1 (hRC hr) hxC (fun h => hxR (h ▸ hr))
          rw [← hunion] at hx_cn
          rcases Finset.mem_union.mp hx_cn with hxP | hxX
          · exact hxP
          · exact absurd hxX (Finset.disjoint_left.mp hdisjCX hxC)
      · rintro ⟨hmax, hRC, hCRP, hdisjCX⟩
        refine ⟨hmax, hRC, hdisjCX, ?_⟩
        by_contra hnone
        push_neg at hnone
        have hu_cn : u ∈ commonNeighbors G R := hunion ▸ hu_mem
        have hu_not_R : u ∉ R := fun huR =>
          G.loopless.irrefl u ((Finset.mem_filter.mp hu_cn).2 u huR)
        have hu_not_C : u ∉ C := by
          intro huC
          have huP : u ∈ P := by
            rcases Finset.mem_union.mp (hCRP huC) with huR | huP
            · exact absurd huR hu_not_R
            · exact huP
          have hu_cands : u ∈ cands := (hcands_mem u).mpr ⟨huP, G.loopless.irrefl u⟩
          exact hnone u hu_cands huC
        have hcl_ins : G.IsClique (insert u (C : Set (Fin n))) := by
          intro x hx y hy hxy
          rcases Set.mem_insert_iff.mp hx with rfl | hxC <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hyC
          · exact absurd rfl hxy
          · rcases Finset.mem_union.mp (hCRP hyC) with hyR | hyP
            · exact ((Finset.mem_filter.mp hu_cn).2 y hyR).symm
            · by_contra hnadj
              exact hnone y ((hcands_mem y).mpr ⟨hyP, hnadj⟩) hyC
          · rcases Finset.mem_union.mp (hCRP hxC) with hxR | hxP
            · exact (Finset.mem_filter.mp hu_cn).2 x hxR
            · by_contra hnadj
              exact hnone x ((hcands_mem x).mpr ⟨hxP, fun h => hnadj h.symm⟩) hxC
          · exact hmax.1 hxC hyC hxy
        have hsub_ins : (C : Set (Fin n)) ⊆ insert u (C : Set (Fin n)) := Set.subset_insert _ _
        have heq_ins := hmax.2 hcl_ins hsub_ins
        exact hu_not_C (heq_ins (Set.mem_insert u _))
    · rw [dif_neg hne]
      have hPX_empty : P ∪ X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hP_empty : P = ∅ := (Finset.union_eq_empty.mp hPX_empty).1
      have hX_empty : X = ∅ := (Finset.union_eq_empty.mp hPX_empty).2
      have hcn_empty : commonNeighbors G R = ∅ := hunion.symm.trans hPX_empty
      refine ⟨List.nodup_singleton R, ?_⟩
      intro C
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨⟨hR, ?_⟩, Finset.Subset.rfl, by simp [hP_empty], by simp [hX_empty]⟩
        intro T hT hRT x hxT
        by_contra hxR
        have hx_cn : x ∈ commonNeighbors G C := by
          simp only [commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
          intro r hr
          exact hT (hRT hr) hxT (fun h => hxR (h ▸ hr))
        rw [hcn_empty] at hx_cn
        exact Finset.notMem_empty x hx_cn
      · rintro ⟨_, hRC, hCRP, _⟩
        rw [hP_empty, Finset.union_empty] at hCRP
        exact Finset.Subset.antisymm hCRP hRC

theorem prove_claim_3 : claim_3 := by
  intro n G pivot order hpiv hord P R X hR hRP hRX hPX hunion
  exact bkPivot_spec G pivot order hpiv hord P.card P R X rfl hR hRP hRX hPX hunion

-- ========================
-- Proof of claim_4 (Theorem 1 on nonempty graphs n > 0)
-- ========================

theorem prove_claim_4 : claim_4 := by
  intro n d hn G ord pivot order _hdegOrd hpiv hord
  let POf : Fin n → Finset (Fin n) := fun i =>
    (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).image ord
  let XOf : Fin n → Finset (Fin n) := fun i =>
    (Finset.univ.filter (fun j : Fin n => j < i ∧ G.Adj (ord i) (ord j))).image ord
  let LOf : Fin n → List (Finset (Fin n)) := fun i =>
    bkPivot G pivot order (POf i) {ord i} (XOf i)
  have hspec : ∀ i : Fin n, (LOf i).Nodup ∧
      ∀ C : Finset (Fin n), C ∈ LOf i ↔
        (IsMaxClique G (C : Set (Fin n)) ∧ {ord i} ⊆ C ∧ C ⊆ {ord i} ∪ POf i ∧ Disjoint C (XOf i)) := by
    intro i
    apply prove_claim_3 n G pivot order hpiv hord (POf i) {ord i} (XOf i)
    · intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · rw [Finset.disjoint_singleton_left]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
      have hji : j = i := ord.injective hEq
      have hlt := (Finset.mem_filter.mp hj).2.1
      rw [hji] at hlt
      exact lt_irrefl i hlt
    · rw [Finset.disjoint_singleton_left]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
      have hji : j = i := ord.injective hEq
      have hlt := (Finset.mem_filter.mp hj).2.1
      rw [hji] at hlt
      exact lt_irrefl i hlt
    · rw [Finset.disjoint_left]
      intro w hwP hwX
      rcases Finset.mem_image.mp hwP with ⟨j1, hj1, rfl⟩
      rcases Finset.mem_image.mp hwX with ⟨j2, hj2, hEq⟩
      have h12 : j2 = j1 := ord.injective hEq
      have hlt1 := (Finset.mem_filter.mp hj1).2.1
      have hlt2 := (Finset.mem_filter.mp hj2).2.1
      rw [h12] at hlt2
      exact lt_asymm hlt1 hlt2
    · ext w
      simp only [Finset.mem_union, POf, XOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, commonNeighbors, Finset.mem_singleton, forall_eq]
      constructor
      · rintro (⟨j, ⟨_, hadj⟩, rfl⟩ | ⟨j, ⟨_, hadj⟩, rfl⟩) <;> exact hadj
      · intro hadj
        have hne : ord.symm w ≠ i := by
          intro heq
          have hw : w = ord i := by rw [← heq, Equiv.apply_symm_apply]
          rw [hw] at hadj
          exact G.loopless.irrefl (ord i) hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right
          refine ⟨ord.symm w, ⟨hlt, ?_⟩, Equiv.apply_symm_apply ord w⟩
          rwa [Equiv.apply_symm_apply]
        · left
          refine ⟨ord.symm w, ⟨hgt, ?_⟩, Equiv.apply_symm_apply ord w⟩
          rwa [Equiv.apply_symm_apply]
  have hmin : ∀ (i : Fin n) (C : Finset (Fin n)), C ∈ LOf i →
      ord i ∈ C ∧ ∀ w ∈ C, i ≤ ord.symm w := by
    intro i C hC
    rcases (hspec i).2 C |>.mp hC with ⟨_, hsub1, hsub2, _⟩
    refine ⟨hsub1 (Finset.mem_singleton_self _), ?_⟩
    intro w hwC
    rcases Finset.mem_union.mp (hsub2 hwC) with hw1 | hwP
    · rw [Finset.mem_singleton.mp hw1, Equiv.symm_apply_apply]
    · rcases Finset.mem_image.mp hwP with ⟨j, hj, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact le_of_lt (Finset.mem_filter.mp hj).2.1
  have hbk : bkDegeneracy G ord pivot order = (List.finRange n).flatMap LOf := rfl
  rw [hbk]
  constructor
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => (hspec i).1, ?_⟩
    exact (List.nodup_finRange n).imp_of_mem (by
      intro i1 i2 _ _ hne C hC1 hC2
      have h1 := hmin i1 C hC1
      have h2 := hmin i2 C hC2
      have hle1 : i1 ≤ i2 := by simpa using h1.2 (ord i2) h2.1
      have hle2 : i2 ≤ i1 := by simpa using h2.2 (ord i1) h1.1
      exact hne (le_antisymm hle1 hle2))
  · intro C
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hCi⟩
      exact ((hspec i).2 C |>.mp hCi).1
    · intro hmax
      have hCne : C.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        let v0 : Fin n := ⟨0, hn⟩
        have hcl : G.IsClique ({v0} : Set (Fin n)) := by
          intro x hx y hy hxy
          rw [Set.mem_singleton_iff] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        have hsub : (C : Set (Fin n)) ⊆ ({v0} : Set (Fin n)) := by simp [hemp]
        have hback := hmax.2 hcl hsub (Set.mem_singleton v0)
        simp [hemp] at hback
      let i : Fin n := (C.image ord.symm).min' (hCne.image _)
      have hi_mem : i ∈ C.image ord.symm := Finset.min'_mem _ _
      have hi_le : ∀ w ∈ C, i ≤ ord.symm w := fun w hw =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem ord.symm hw)
      have hvi_mem : ord i ∈ C := by
        rcases Finset.mem_image.mp hi_mem with ⟨w, hwC, hwEq⟩
        rw [← hwEq]
        simpa using hwC
      refine ⟨i, List.mem_finRange i, (hspec i).2 C |>.mpr ⟨hmax, ?_, ?_, ?_⟩⟩
      · exact Finset.singleton_subset_iff.mpr hvi_mem
      · intro w hwC
        by_cases hwv : w = ord i
        · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hwv)
        · apply Finset.mem_union_right
          simp only [POf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ord.symm w, ⟨?_, ?_⟩, Equiv.apply_symm_apply ord w⟩
          · have hle := hi_le w hwC
            have hne : i ≠ ord.symm w := fun h => hwv (by rw [h, Equiv.apply_symm_apply])
            exact lt_of_le_of_ne hle hne
          · rw [Equiv.apply_symm_apply]
            exact hmax.1 hvi_mem hwC (Ne.symm hwv)
      · rw [Finset.disjoint_left]
        intro w hwC hwX
        rcases Finset.mem_image.mp hwX with ⟨j, hj, rfl⟩
        have hle := hi_le (ord j) hwC
        rw [Equiv.symm_apply_apply] at hle
        exact not_lt_of_ge hle (Finset.mem_filter.mp hj).2.1

-- ========================
-- Proof of claim_5 (Lemma 5)
-- ========================

theorem nat_cube_mul_nine_le {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≠ 3) :
    k ^ 3 * 9 ≤ 8 * 3 ^ k := by
  have hge4 : ∀ m : ℕ, 4 ≤ m → m ^ 3 * 9 ≤ 8 * 3 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm4 : m < 4
      · have hm3 : m = 3 := by omega
        subst hm3
        norm_num
      · have hm_ge : 4 ≤ m := by omega
        have hih := ih hm_ge
        have hstep : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
          have hm2 : 3 * m ≤ m ^ 2 := by nlinarith
          nlinarith
        calc (m + 1) ^ 3 * 9
            ≤ (3 * m ^ 3) * 9 := by nlinarith
          _ = 3 * (m ^ 3 * 9) := by ring
          _ ≤ 3 * (8 * 3 ^ m) := by nlinarith
          _ = 8 * 3 ^ (m + 1) := by ring
  by_cases hk4 : 4 ≤ k
  · exact hge4 k hk4
  · interval_cases k
    · norm_num
    · norm_num
    · exact absurd rfl hk3

theorem nat_succ_pow_six_le (p : ℕ) : (p + 1) ^ 6 ≤ 216 * 3 ^ p := by
  have hge5 : ∀ m : ℕ, 5 ≤ m → (m + 1) ^ 6 ≤ 216 * 3 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm5 : m < 5
      · have hm4 : m = 4 := by omega
        subst hm4
        norm_num
      · have hm_ge : 5 ≤ m := by omega
        have hih := ih hm_ge
        have hstep : (m + 2) ^ 6 ≤ 3 * (m + 1) ^ 6 := by
          have h1 : 5 * (m + 2) ^ 2 ≤ 7 * (m + 1) ^ 2 := by nlinarith
          have h2 : (5 * (m + 2) ^ 2) ^ 3 ≤ (7 * (m + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
          have h3 : (5 * (m + 2) ^ 2) ^ 3 = 125 * (m + 2) ^ 6 := by ring
          have h4 : (7 * (m + 1) ^ 2) ^ 3 = 343 * (m + 1) ^ 6 := by ring
          omega
        calc (m + 1 + 1) ^ 6
            = (m + 2) ^ 6 := by ring
          _ ≤ 3 * (m + 1) ^ 6 := hstep
          _ ≤ 3 * (216 * 3 ^ m) := by nlinarith
          _ = 216 * 3 ^ (m + 1) := by ring
  by_cases hp5 : 5 ≤ p
  · exact hge5 p hp5
  · interval_cases p <;> norm_num

theorem real_rpow_cube_eq (p : ℕ) :
    ((3 : ℝ) ^ ((p : ℝ) / 3)) ^ 3 = (3 : ℝ) ^ p := by
  rw [← Real.rpow_natCast ((3 : ℝ) ^ ((p : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have h : ((p : ℝ) / 3) * (3 : ℕ) = (p : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

theorem real_k_mul_rpow_le {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≠ 3) :
    (k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3) ≤ 97 / 100 := by
  have hpos : 0 ≤ (k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3) := by positivity
  have hcube : ((k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3)) ^ 3 ≤ (97 / 100 : ℝ) ^ 3 := by
    have hpow : ((3 : ℝ) ^ (-(k : ℝ) / 3)) ^ 3 = ((3 : ℝ) ^ k)⁻¹ := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (-(k : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have h : (-(k : ℝ) / 3) * (3 : ℕ) = -(k : ℝ) := by push_cast; ring
      rw [h, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
    rw [mul_pow, hpow]
    have hnat : ((k ^ 3 * 9 : ℕ) : ℝ) ≤ ((8 * 3 ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (nat_cube_mul_nine_le hk1 hk3)
    push_cast at hnat
    have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    rw [mul_inv_le_iff₀ h3k]
    nlinarith
  nlinarith [sq_nonneg ((k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3) - 97 / 100)]

theorem real_sq_le_six_rpow (p : ℕ) :
    ((p : ℝ) + 1) ^ 2 ≤ 6 * (3 : ℝ) ^ ((p : ℝ) / 3) := by
  have hpos : 0 ≤ (3 : ℝ) ^ ((p : ℝ) / 3) := by positivity
  have hcube : (((p : ℝ) + 1) ^ 2) ^ 3 ≤ (6 * (3 : ℝ) ^ ((p : ℝ) / 3)) ^ 3 := by
    rw [mul_pow, real_rpow_cube_eq]
    have hnat : (((p + 1) ^ 6 : ℕ) : ℝ) ≤ ((216 * 3 ^ p : ℕ) : ℝ) :=
      Nat.cast_le.mpr (nat_succ_pow_six_le p)
    push_cast at hnat
    linarith
  have ha_nn : (0 : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by positivity
  have hb_pos : (0 : ℝ) < 6 * (3 : ℝ) ^ ((p : ℝ) / 3) := by positivity
  have hfact : (6 * (3 : ℝ) ^ ((p : ℝ) / 3)) ^ 3 - (((p : ℝ) + 1) ^ 2) ^ 3 =
      (6 * (3 : ℝ) ^ ((p : ℝ) / 3) - ((p : ℝ) + 1) ^ 2) *
      ((6 * (3 : ℝ) ^ ((p : ℝ) / 3)) ^ 2 + 6 * (3 : ℝ) ^ ((p : ℝ) / 3) * ((p : ℝ) + 1) ^ 2 +
        (((p : ℝ) + 1) ^ 2) ^ 2) := by ring
  have hpos2 : 0 < (6 * (3 : ℝ) ^ ((p : ℝ) / 3)) ^ 2 +
      6 * (3 : ℝ) ^ ((p : ℝ) / 3) * ((p : ℝ) + 1) ^ 2 + (((p : ℝ) + 1) ^ 2) ^ 2 := by positivity
  nlinarith

theorem prove_claim_5 : claim_5 := by
  intro d e hd he T hT0 hTrec
  let Q : ℕ → ℝ := fun p => (d / 2) * (p : ℝ) ^ 2 + (9 * d / 2) * (p : ℝ) + 27 * d / 2
  let C : ℝ := e + 4000 * d
  have hCpos : 0 < C := by positivity
  have hQpos : ∀ p : ℕ, 0 < Q p := fun p => by dsimp [Q]; positivity
  have hmain : ∀ p : ℕ, T p ≤ C * (3 : ℝ) ^ ((p : ℝ) / 3) - Q p := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      cases p with
      | zero =>
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, Q, C]
        linarith
      | succ p' =>
        let p := p' + 1
        have hp : 0 < p := Nat.succ_pos p'
        have hstep : tomitaRHS T d p hp ≤ C * (3 : ℝ) ^ ((p : ℝ) / 3) - Q p := by
          unfold tomitaRHS
          have hsup : (Finset.Icc 1 p).sup' (Finset.nonempty_Icc.mpr hp)
              (fun k => (k : ℝ) * T (p - k)) ≤
              C * (3 : ℝ) ^ ((p : ℝ) / 3) - Q p - d * (p : ℝ) ^ 2 := by
            rw [Finset.sup'_le_iff]
            intro k hk
            rw [Finset.mem_Icc] at hk
            have hk_lt : p - k < p := by omega
            have hih := ih (p - k) hk_lt
            have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have h1 : (k : ℝ) * T (p - k) ≤
                (k : ℝ) * (C * (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3) - Q (p - k)) :=
              mul_le_mul_of_nonneg_left hih hk_pos
            have hsub_cast : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub hk.2
            have hrpow_split : (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3) =
                (3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-(k : ℝ) / 3) := by
              rw [hsub_cast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
              congr 1; ring
            by_cases hk3 : k = 3
            · subst hk3
              have h3p : 3 ≤ p := hk.2
              have h3eq : (3 : ℝ) * (3 : ℝ) ^ (-(3 : ℝ) / 3) = 1 := by
                have hneg : (-(3 : ℝ) / 3) = (-1 : ℝ) := by ring
                rw [hneg, Real.rpow_neg_one]
                norm_num
              have hQid : 3 * Q (p - 3) - Q p = d * (p : ℝ) ^ 2 := by
                dsimp [Q]
                rw [Nat.cast_sub h3p]
                push_cast
                ring
              rw [hrpow_split] at h1
              have h2 : ((3 : ℕ) : ℝ) * (C * ((3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-((3 : ℕ) : ℝ) / 3)) - Q (p - 3)) =
                  C * (3 : ℝ) ^ ((p : ℝ) / 3) - 3 * Q (p - 3) := by
                push_cast
                calc (3 : ℝ) * (C * ((3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-(3 : ℝ) / 3)) - Q (p - 3))
                    = C * (3 : ℝ) ^ ((p : ℝ) / 3) * ((3 : ℝ) * (3 : ℝ) ^ (-(3 : ℝ) / 3)) - 3 * Q (p - 3) := by ring
                  _ = C * (3 : ℝ) ^ ((p : ℝ) / 3) * 1 - 3 * Q (p - 3) := by rw [h3eq]
                  _ = C * (3 : ℝ) ^ ((p : ℝ) / 3) - 3 * Q (p - 3) := by ring
              linarith
            · have hkrpow := real_k_mul_rpow_le hk.1 hk3
              have h3pos : 0 < (3 : ℝ) ^ ((p : ℝ) / 3) := by positivity
              have hQnonneg : 0 ≤ (k : ℝ) * Q (p - k) := mul_nonneg hk_pos (le_of_lt (hQpos (p - k)))
              have h2 : (k : ℝ) * T (p - k) ≤ (97 / 100) * C * (3 : ℝ) ^ ((p : ℝ) / 3) := by
                rw [hrpow_split] at h1
                have h3 : (k : ℝ) * (C * ((3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-(k : ℝ) / 3))) =
                    ((k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3)) * (C * (3 : ℝ) ^ ((p : ℝ) / 3)) := by ring
                have h4 : ((k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3)) * (C * (3 : ℝ) ^ ((p : ℝ) / 3)) ≤
                    (97 / 100) * (C * (3 : ℝ) ^ ((p : ℝ) / 3)) :=
                  mul_le_mul_of_nonneg_right hkrpow (by positivity)
                linarith
              have hsq := real_sq_le_six_rpow p
              have hQp_le : Q p + d * (p : ℝ) ^ 2 ≤ 20 * d * ((p : ℝ) + 1) ^ 2 := by
                dsimp [Q]
                have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
                nlinarith
              have hQp_le2 : Q p + d * (p : ℝ) ^ 2 ≤ 120 * d * (3 : ℝ) ^ ((p : ℝ) / 3) := by
                nlinarith
              have hCgap : 120 * d ≤ (3 / 100) * C := by
                dsimp [C]; linarith
              have hCgap2 : 120 * d * (3 : ℝ) ^ ((p : ℝ) / 3) ≤
                  (3 / 100) * C * (3 : ℝ) ^ ((p : ℝ) / 3) := by nlinarith
              linarith
          linarith
        exact (hTrec p hp).trans hstep
  refine ⟨C, hCpos, ?_⟩
  intro p hp
  refine ⟨hTrec p hp, ?_⟩
  unfold tomitaRHS
  have hsup : (Finset.Icc 1 p).sup' (Finset.nonempty_Icc.mpr hp)
      (fun k => (k : ℝ) * T (p - k)) ≤
      C * (3 : ℝ) ^ ((p : ℝ) / 3) - Q p - d * (p : ℝ) ^ 2 := by
    rw [Finset.sup'_le_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hih := hmain (p - k)
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) * T (p - k) ≤
        (k : ℝ) * (C * (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3) - Q (p - k)) :=
      mul_le_mul_of_nonneg_left hih hk_pos
    have hsub_cast : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub hk.2
    have hrpow_split : (3 : ℝ) ^ (((p - k : ℕ) : ℝ) / 3) =
        (3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-(k : ℝ) / 3) := by
      rw [hsub_cast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1; ring
    by_cases hk3 : k = 3
    · subst hk3
      have h3p : 3 ≤ p := hk.2
      have h3eq : (3 : ℝ) * (3 : ℝ) ^ (-(3 : ℝ) / 3) = 1 := by
        have hneg : (-(3 : ℝ) / 3) = (-1 : ℝ) := by ring
        rw [hneg, Real.rpow_neg_one]
        norm_num
      have hQid : 3 * Q (p - 3) - Q p = d * (p : ℝ) ^ 2 := by
        dsimp [Q]; rw [Nat.cast_sub h3p]; push_cast; ring
      rw [hrpow_split] at h1
      have h2 : ((3 : ℕ) : ℝ) * (C * ((3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-((3 : ℕ) : ℝ) / 3)) - Q (p - 3)) =
          C * (3 : ℝ) ^ ((p : ℝ) / 3) - 3 * Q (p - 3) := by
        push_cast
        calc (3 : ℝ) * (C * ((3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-(3 : ℝ) / 3)) - Q (p - 3))
            = C * (3 : ℝ) ^ ((p : ℝ) / 3) * ((3 : ℝ) * (3 : ℝ) ^ (-(3 : ℝ) / 3)) - 3 * Q (p - 3) := by ring
          _ = C * (3 : ℝ) ^ ((p : ℝ) / 3) * 1 - 3 * Q (p - 3) := by rw [h3eq]
          _ = C * (3 : ℝ) ^ ((p : ℝ) / 3) - 3 * Q (p - 3) := by ring
      linarith
    · have hkrpow := real_k_mul_rpow_le hk.1 hk3
      have h3pos : 0 < (3 : ℝ) ^ ((p : ℝ) / 3) := by positivity
      have hQnonneg : 0 ≤ (k : ℝ) * Q (p - k) := mul_nonneg hk_pos (le_of_lt (hQpos (p - k)))
      have h2 : (k : ℝ) * T (p - k) ≤ (97 / 100) * C * (3 : ℝ) ^ ((p : ℝ) / 3) := by
        rw [hrpow_split] at h1
        have h3 : (k : ℝ) * (C * ((3 : ℝ) ^ ((p : ℝ) / 3) * (3 : ℝ) ^ (-(k : ℝ) / 3))) =
            ((k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3)) * (C * (3 : ℝ) ^ ((p : ℝ) / 3)) := by ring
        have h4 : ((k : ℝ) * (3 : ℝ) ^ (-(k : ℝ) / 3)) * (C * (3 : ℝ) ^ ((p : ℝ) / 3)) ≤
            (97 / 100) * (C * (3 : ℝ) ^ ((p : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hkrpow (by positivity)
        linarith
      have hsq := real_sq_le_six_rpow p
      have hQp_le : Q p + d * (p : ℝ) ^ 2 ≤ 20 * d * ((p : ℝ) + 1) ^ 2 := by
        dsimp [Q]; have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; nlinarith
      have hQp_le2 : Q p + d * (p : ℝ) ^ 2 ≤ 120 * d * (3 : ℝ) ^ ((p : ℝ) / 3) := by nlinarith
      have hCgap : 120 * d ≤ (3 / 100) * C := by dsimp [C]; linarith
      have hCgap2 : 120 * d * (3 : ℝ) ^ ((p : ℝ) / 3) ≤
          (3 / 100) * C * (3 : ℝ) ^ ((p : ℝ) / 3) := by nlinarith
      linarith
  have hQp := hQpos p
  linarith

-- ========================
-- Proof of claim_6 (Theorem 3)
-- ========================

theorem nat_cube_le_three_pow (a : ℕ) : a ^ 3 ≤ 3 ^ a := by
  have hge3 : ∀ m : ℕ, 3 ≤ m → m ^ 3 ≤ 3 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 3
      · have hm2 : m = 2 := by omega
        subst hm2; norm_num
      · have hm_ge : 3 ≤ m := by omega
        have hih := ih hm_ge
        have hstep : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
          have hm2 : 3 * m ≤ m ^ 2 := by nlinarith
          nlinarith
        calc (m + 1) ^ 3 ≤ 3 * m ^ 3 := hstep
          _ ≤ 3 * 3 ^ m := by nlinarith
          _ = 3 ^ (m + 1) := by ring
  by_cases ha3 : 3 ≤ a
  · exact hge3 a ha3
  · interval_cases a <;> norm_num

theorem induced_graph_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∃ H : SimpleGraph (Fin S.card),
      {D : Set (Fin n) | D ⊆ (S : Set (Fin n)) ∧
        G.IsClique D ∧ ∀ T : Set (Fin n), T ⊆ (S : Set (Fin n)) → G.IsClique T → D ⊆ T → T ⊆ D}.ncard =
      numMaxCliques H := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let H : SimpleGraph (Fin S.card) := {
    Adj := fun i j => G.Adj (e.symm i).val (e.symm j).val
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun i h => G.loopless.irrefl _ h⟩
  }
  refine ⟨H, ?_⟩
  unfold numMaxCliques
  refine Set.ncard_congr (fun D _ => {i : Fin S.card | (e.symm i).val ∈ D}) ?_ ?_ ?_
  · intro D ⟨hDS, hDcl, hDmax⟩
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      exact hDcl hi hj (fun h => hij (e.symm.injective (Subtype.ext h)))
    · intro T hT hsub i hiT
      let T' : Set (Fin n) := {v | ∃ j ∈ T, (e.symm j).val = v}
      have hT'S : T' ⊆ (S : Set (Fin n)) := by
        rintro v ⟨j, _, rfl⟩
        exact (e.symm j).property
      have hT'cl : G.IsClique T' := by
        rintro u ⟨j1, hj1, rfl⟩ v ⟨j2, hj2, rfl⟩ huv
        exact hT hj1 hj2 (fun h => huv (by rw [h]))
      have hDT' : D ⊆ T' := by
        intro v hv
        have hvS : v ∈ S := hDS hv
        refine ⟨e ⟨v, hvS⟩, hsub (by simpa using hv), by simp⟩
      exact hDmax T' hT'S hT'cl hDT' ⟨i, hiT, rfl⟩
  · intro D1 D2 hD1 hD2 heq
    ext v
    by_cases hvS : v ∈ S
    · have h1 : e ⟨v, hvS⟩ ∈ {i : Fin S.card | (e.symm i).val ∈ D1} ↔
          e ⟨v, hvS⟩ ∈ {i : Fin S.card | (e.symm i).val ∈ D2} := by
        rw [show {i : Fin S.card | (e.symm i).val ∈ D1} = {i : Fin S.card | (e.symm i).val ∈ D2} from heq]
      simpa using h1
    · constructor
      · intro h; exact absurd (Finset.mem_coe.mp (hD1.1 h)) hvS
      · intro h; exact absurd (Finset.mem_coe.mp (hD2.1 h)) hvS
  · intro K hK
    let D : Set (Fin n) := {v | ∃ i ∈ K, (e.symm i).val = v}
    refine ⟨D, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro v ⟨i, _, rfl⟩
      exact (e.symm i).property
    · rintro u ⟨i, hi, rfl⟩ v ⟨j, hj, rfl⟩ huv
      exact hK.1 hi hj (fun h => huv (by rw [h]))
    · intro T hTS hTcl hDT v hvT
      let T' : Set (Fin S.card) := {i | (e.symm i).val ∈ T}
      have hT'cl : H.IsClique T' := by
        intro i hi j hj hij
        exact hTcl hi hj (fun h => hij (e.symm.injective (Subtype.ext h)))
      have hKT' : K ⊆ T' := fun i hi => hDT ⟨i, hi, rfl⟩
      have hback := hK.2 hT'cl hKT'
      have hvS : v ∈ S := hTS hvT
      exact ⟨e ⟨v, hvS⟩, hback (by simpa [T'] using hvT), by simp⟩
    · ext i
      simp only [Set.mem_setOf_eq, D]
      constructor
      · rintro ⟨j, hj, heq⟩
        have hji : j = i := e.symm.injective (Subtype.ext heq)
        exact hji ▸ hj
      · intro hi
        exact ⟨i, hi, rfl⟩

theorem moon_moser : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (numMaxCliques G) ^ 3 ≤ 3 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G
    by_cases hn : n = 0
    · subst hn
      have hle : numMaxCliques G ≤ 1 := by
        unfold numMaxCliques
        have hsub : {C : Set (Fin 0) | IsMaxClique G C} ⊆ {∅} := by
          intro C _
          simp only [Set.mem_singleton_iff]
          ext x; exact Fin.elim0 x
        calc {C : Set (Fin 0) | IsMaxClique G C}.ncard
            ≤ ({∅} : Set (Set (Fin 0))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      calc (numMaxCliques G) ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left hle 3
        _ = 3 ^ 0 := by norm_num
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ
        (fun x : Fin n => (Finset.univ.filter (G.Adj x)).card) huniv_ne
      let A : Finset (Fin n) := Finset.univ.filter (fun x => ¬ G.Adj v x)
      have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, G.loopless.irrefl v⟩
      have hAne : A.Nonempty := ⟨v, hvA⟩
      have hA_deg : A.card + (Finset.univ.filter (G.Adj v)).card = n := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := G.Adj v)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        dsimp [A]
        omega
      let c_in : Fin n → ℕ := fun x =>
        {C : Set (Fin n) | IsMaxClique G C ∧ x ∈ C}.ncard
      have hcover : {C : Set (Fin n) | IsMaxClique G C} ⊆
          ⋃ x ∈ (A : Set (Fin n)), {C : Set (Fin n) | IsMaxClique G C ∧ x ∈ C} := by
        intro C hC
        simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_setOf_eq]
        by_contra hnone
        push_neg at hnone
        have hv_not_C : v ∉ C := fun hvC => (hnone v hvA) hC hvC
        have hcl : G.IsClique (insert v C) := by
          intro x hx y hy hxy
          rcases Set.mem_insert_iff.mp hx with rfl | hxC <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hyC
          · exact absurd rfl hxy
          · by_contra hnadj
            exact hnone y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnadj⟩) hC hyC
          · by_contra hnadj
            exact hnone x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun h => hnadj h.symm⟩) hC hxC
          · exact hC.1 hxC hyC hxy
        exact hv_not_C (hC.2 hcl (Set.subset_insert v C) (Set.mem_insert v C))
      have hsum_bound : numMaxCliques G ≤ ∑ x ∈ A, c_in x := by
        unfold numMaxCliques
        calc {C : Set (Fin n) | IsMaxClique G C}.ncard
            ≤ (⋃ x ∈ (A : Set (Fin n)), {C : Set (Fin n) | IsMaxClique G C ∧ x ∈ C}).ncard :=
              Set.ncard_le_ncard hcover (Set.toFinite _)
          _ ≤ ∑ x ∈ A, c_in x := by
              clear hcover
              induction A using Finset.induction_on with
              | empty => simp
              | @insert a s has ihs =>
                simp only [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert has]
                calc ({C | IsMaxClique G C ∧ a ∈ C} ∪ ⋃ x ∈ (s : Set (Fin n)), {C | IsMaxClique G C ∧ x ∈ C}).ncard
                    ≤ ({C | IsMaxClique G C ∧ a ∈ C}).ncard +
                      (⋃ x ∈ (s : Set (Fin n)), {C | IsMaxClique G C ∧ x ∈ C}).ncard :=
                      Set.ncard_union_le _ _
                  _ ≤ c_in a + ∑ x ∈ s, c_in x := Nat.add_le_add_left ihs _
      obtain ⟨x0, hx0A, hx0_max⟩ := Finset.exists_max_image A c_in hAne
      have hmul_bound : numMaxCliques G ≤ A.card * c_in x0 := by
        calc numMaxCliques G ≤ ∑ x ∈ A, c_in x := hsum_bound
          _ ≤ ∑ _x ∈ A, c_in x0 := Finset.sum_le_sum fun x hx => hx0_max x hx
          _ = A.card * c_in x0 := by simp
      let Nx0 : Finset (Fin n) := Finset.univ.filter (G.Adj x0)
      have hNx0_le : Nx0.card ≤ n - A.card := by
        have := hv_max x0 (Finset.mem_univ x0)
        dsimp [Nx0]
        omega
      have hNx0_lt : Nx0.card < n := by
        have hApos : 0 < A.card := Finset.card_pos.mpr hAne
        omega
      obtain ⟨H, hHcard⟩ := induced_graph_ncard G Nx0
      have hcin_le : c_in x0 ≤ numMaxCliques H := by
        rw [← hHcard]
        refine Set.ncard_le_ncard_of_injOn (fun C => C \ {x0}) ?_ ?_ (Set.toFinite _)
        · intro C ⟨hCmax, hx0C⟩
          refine ⟨?_, ?_, ?_⟩
          · intro w ⟨hwC, hwx0⟩
            simp only [Finset.mem_coe, Nx0, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hCmax.1 hx0C hwC (Ne.symm hwx0)
          · exact Set.Pairwise.mono Set.sdiff_subset hCmax.1
          · intro T hTN hTcl hsub w hwT
            have hTins : G.IsClique (insert x0 T) := by
              intro a ha b hb hab
              rcases Set.mem_insert_iff.mp ha with rfl | haT <;>
              rcases Set.mem_insert_iff.mp hb with rfl | hbT
              · exact absurd rfl hab
              · exact (Finset.mem_filter.mp (hTN hbT)).2
              · exact (Finset.mem_filter.mp (hTN haT)).2.symm
              · exact hTcl haT hbT hab
            have hCsub : C ⊆ insert x0 T := by
              intro u huC
              by_cases hux0 : u = x0
              · exact hux0 ▸ Set.mem_insert x0 T
              · exact Set.mem_insert_of_mem x0 (hsub ⟨huC, hux0⟩)
            have hwC : w ∈ C := hCmax.2 hTins hCsub (Set.mem_insert_of_mem x0 hwT)
            have hwx0 : w ≠ x0 := fun h => G.loopless.irrefl x0 (h ▸ (Finset.mem_filter.mp (hTN hwT)).2)
            exact ⟨hwC, hwx0⟩
        · intro C1 ⟨_, hx1⟩ C2 ⟨_, hx2⟩ heq
          ext u
          by_cases hu : u = x0
          · subst hu; simp [hx1, hx2]
          · have h1 : u ∈ C1 \ {x0} ↔ u ∈ C2 \ {x0} := by rw [show C1 \ {x0} = C2 \ {x0} from heq]
            simpa [hu] using h1
      have hH_mm : (numMaxCliques H) ^ 3 ≤ 3 ^ Nx0.card := ih Nx0.card hNx0_lt H
      have hA_le : A.card ≤ n := by omega
      calc (numMaxCliques G) ^ 3
          ≤ (A.card * c_in x0) ^ 3 := Nat.pow_le_pow_left hmul_bound 3
        _ = A.card ^ 3 * (c_in x0) ^ 3 := by ring
        _ ≤ 3 ^ A.card * (numMaxCliques H) ^ 3 :=
            Nat.mul_le_mul (nat_cube_le_three_pow A.card) (Nat.pow_le_pow_left hcin_le 3)
        _ ≤ 3 ^ A.card * 3 ^ Nx0.card := Nat.mul_le_mul_left _ hH_mm
        _ ≤ 3 ^ A.card * 3 ^ (n - A.card) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hNx0_le)
        _ = 3 ^ (A.card + (n - A.card)) := (pow_add 3 _ _).symm
        _ = 3 ^ n := by rw [Nat.add_sub_of_le hA_le]

theorem moon_moser_le_pow {n k : ℕ} (G : SimpleGraph (Fin n)) (hn : n ≤ 3 * k) :
    numMaxCliques G ≤ 3 ^ k := by
  have h1 : (numMaxCliques G) ^ 3 ≤ (3 ^ k) ^ 3 := by
    calc (numMaxCliques G) ^ 3 ≤ 3 ^ n := moon_moser n G
      _ ≤ 3 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) hn
      _ = (3 ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
  by_contra hgt
  push_neg at hgt
  have h2 : (3 ^ k) ^ 3 < (numMaxCliques G) ^ 3 := Nat.pow_lt_pow_left hgt (by norm_num)
  omega

def partOf (n d : ℕ) (v : Fin n) : ℕ :=
  if v.val < n - d then 0 else 1 + (v.val - (n - d)) / 3

def turanDegGraph (n d : ℕ) : SimpleGraph (Fin n) where
  Adj u v := partOf n d u ≠ partOf n d v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem prove_claim_6 : claim_6 := by
  intro n d hd3 hnd
  rcases hd3 with ⟨k, rfl⟩
  have hdiv : 3 * k / 3 = k := by omega
  rw [hdiv]
  constructor
  · intro G hdeg
    obtain ⟨ord, hord⟩ := exists_degeneracy_ordering_of_isDegenerate G (3 * k) hdeg.1
    let prefixIdx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < n - 3 * k - 3)
    let tailVerts : Finset (Fin n) :=
      (Finset.univ.filter (fun i : Fin n => n - 3 * k - 3 ≤ i.val)).image ord
    let Mi : Fin n → Set (Set (Fin n)) := fun i =>
      {C : Set (Fin n) | IsMaxClique G C ∧ ord i ∈ C ∧ ∀ j : Fin n, j < i → ord j ∉ C}
    let Mtail : Set (Set (Fin n)) :=
      {C : Set (Fin n) | IsMaxClique G C ∧ C ⊆ (tailVerts : Set (Fin n))}
    have hcover : {C : Set (Fin n) | IsMaxClique G C} ⊆
        (⋃ i ∈ (prefixIdx : Set (Fin n)), Mi i) ∪ Mtail := by
      intro C hC
      have hCne : C.Nonempty := by
        by_contra hCe
        rw [Set.not_nonempty_iff_eq_empty] at hCe
        subst hCe
        let v0 : Fin n := ⟨0, by omega⟩
        have heq := hC.2 (SimpleGraph.isClique_singleton v0) (Set.empty_subset {v0})
        exact Set.notMem_empty v0 (heq (Set.mem_singleton v0))
      let S : Finset (Fin n) := (C.toFinset).image ord.symm
      have hSne : S.Nonempty := (Set.toFinset_nonempty.mpr hCne).image _
      let i := S.min' hSne
      have hiS : i ∈ S := Finset.min'_mem S hSne
      have hiC : ord i ∈ C := by
        rcases Finset.mem_image.mp hiS with ⟨w, hwC, hwi⟩
        have hw' : w ∈ C := Set.mem_toFinset.mp hwC
        simpa [← hwi] using hw'
      have hmin : ∀ j : Fin n, j < i → ord j ∉ C := by
        intro j hji hjC
        have hjS : j ∈ S := Finset.mem_image.mpr ⟨ord j, Set.mem_toFinset.mpr hjC, by simp⟩
        exact not_lt_of_ge (Finset.min'_le S j hjS) hji
      by_cases hi_pre : i.val < n - 3 * k - 3
      · left
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pre⟩) ⟨hC, hiC, hmin⟩
      · right
        refine ⟨hC, ?_⟩
        intro w hwC
        let j := ord.symm w
        have hjS : j ∈ S := Finset.mem_image.mpr ⟨w, Set.mem_toFinset.mpr hwC, rfl⟩
        have hij : i ≤ j := Finset.min'_le S j hjS
        have hj_ge : n - 3 * k - 3 ≤ j.val := by
          have : i.val ≤ j.val := hij
          omega
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ge⟩, by simp [j]⟩)
    have hMi_bound : ∀ i : Fin n, (Mi i).ncard ≤ 3 ^ k := by
      intro i
      let Pi : Finset (Fin n) :=
        (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).image ord
      have hPi_card : Pi.card ≤ 3 * k := by
        calc Pi.card
            ≤ (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (ord i) (ord j))).card :=
              Finset.card_image_le
          _ ≤ 3 * k := hord i
      obtain ⟨H, hHcard⟩ := induced_graph_ncard G Pi
      have hleH : (Mi i).ncard ≤ numMaxCliques H := by
        rw [← hHcard]
        refine Set.ncard_le_ncard_of_injOn (fun C => C \ {ord i}) ?_ ?_ (Set.toFinite _)
        · intro C ⟨hCmax, hiC, hmin⟩
          refine ⟨?_, ?_, ?_⟩
          · intro w ⟨hwC, hwne⟩
            let j := ord.symm w
            have hji : j ≠ i := fun h => hwne (by simpa [j] using congrArg ord h)
            have hij : i < j := by
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · exact absurd (by simpa [j] using hwC) (hmin j hlt)
              · exact hgt
            have hadj : G.Adj (ord i) (ord j) := by
              simpa [j] using hCmax.1 hiC hwC (Ne.symm hwne)
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hadj⟩, by simp [j]⟩)
          · exact Set.Pairwise.mono Set.sdiff_subset hCmax.1
          · intro T hTP hTcl hsub w hwT
            have hTins : G.IsClique (insert (ord i) T) := by
              intro a ha b hb hab
              rcases Set.mem_insert_iff.mp ha with rfl | haT <;>
              rcases Set.mem_insert_iff.mp hb with rfl | hbT
              · exact absurd rfl hab
              · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hTP hbT)) with ⟨j, hj, rfl⟩
                exact (Finset.mem_filter.mp hj).2.2
              · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hTP haT)) with ⟨j, hj, rfl⟩
                exact (Finset.mem_filter.mp hj).2.2.symm
              · exact hTcl haT hbT hab
            have hCsub : C ⊆ insert (ord i) T := by
              intro u huC
              by_cases hu : u = ord i
              · exact hu ▸ Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ (hsub ⟨huC, hu⟩)
            have hwC : w ∈ C := hCmax.2 hTins hCsub (Set.mem_insert_of_mem _ hwT)
            have hwne : w ≠ ord i := by
              rcases Finset.mem_image.mp (Finset.mem_coe.mp (hTP hwT)) with ⟨j, hj, rfl⟩
              exact fun h => (ne_of_gt (Finset.mem_filter.mp hj).2.1) (ord.injective h)
            exact ⟨hwC, hwne⟩
        · intro C1 ⟨_, hi1, _⟩ C2 ⟨_, hi2, _⟩ heq
          ext u
          by_cases hu : u = ord i
          · subst hu; simp [hi1, hi2]
          · have h1 : u ∈ C1 \ {ord i} ↔ u ∈ C2 \ {ord i} := by rw [show C1 \ {ord i} = C2 \ {ord i} from heq]
            simpa [hu] using h1
      exact hleH.trans (moon_moser_le_pow H hPi_card)
    have htail_card : tailVerts.card ≤ 3 * (k + 1) := by
      calc tailVerts.card
          ≤ (Finset.univ.filter (fun i : Fin n => n - 3 * k - 3 ≤ i.val)).card := Finset.card_image_le
        _ = (Finset.Ico (n - 3 * k - 3) n).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
            · intro i1 _ i2 _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_Ico] at hm
              exact ⟨⟨m, hm.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1, rfl⟩
        _ = 3 * (k + 1) := by rw [Nat.card_Ico]; omega
    have hMtail_bound : Mtail.ncard ≤ 3 ^ (k + 1) := by
      obtain ⟨H, hHcard⟩ := induced_graph_ncard G tailVerts
      have hleH : Mtail.ncard ≤ numMaxCliques H := by
        rw [← hHcard]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        intro C ⟨hCmax, hCT⟩
        exact ⟨hCT, hCmax.1, fun T _ hTcl hsub => hCmax.2 hTcl hsub⟩
      exact hleH.trans (moon_moser_le_pow H htail_card)
    have hprefix_card : prefixIdx.card = n - 3 * k - 3 := by
      have hbij : prefixIdx.card = (Finset.range (n - 3 * k - 3)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i1 _ i2 _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [prefixIdx, hm], rfl⟩
      rw [hbij, Finset.card_range]
    have hunion_bound : (⋃ i ∈ (prefixIdx : Set (Fin n)), Mi i).ncard ≤ ∑ i ∈ prefixIdx, (Mi i).ncard := by
      clear hcover hprefix_card
      induction prefixIdx using Finset.induction_on with
      | empty => simp
      | @insert a s has ihs =>
        simp only [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert has]
        calc (Mi a ∪ ⋃ i ∈ (s : Set (Fin n)), Mi i).ncard
            ≤ (Mi a).ncard + (⋃ i ∈ (s : Set (Fin n)), Mi i).ncard := Set.ncard_union_le _ _
          _ ≤ (Mi a).ncard + ∑ i ∈ s, (Mi i).ncard := Nat.add_le_add_left ihs _
    unfold numMaxCliques
    calc {C : Set (Fin n) | IsMaxClique G C}.ncard
        ≤ ((⋃ i ∈ (prefixIdx : Set (Fin n)), Mi i) ∪ Mtail).ncard :=
          Set.ncard_le_ncard hcover (Set.toFinite _)
      _ ≤ (⋃ i ∈ (prefixIdx : Set (Fin n)), Mi i).ncard + Mtail.ncard := Set.ncard_union_le _ _
      _ ≤ (∑ i ∈ prefixIdx, (Mi i).ncard) + 3 ^ (k + 1) := Nat.add_le_add hunion_bound hMtail_bound
      _ ≤ (∑ _i ∈ prefixIdx, 3 ^ k) + 3 ^ (k + 1) :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hMi_bound i) _
      _ = (n - 3 * k - 3) * 3 ^ k + 3 ^ (k + 1) := by
          rw [Finset.sum_const, smul_eq_mul, hprefix_card]
      _ = (n - 3 * k) * 3 ^ k := by
          have h3 : n - 3 * k = (n - 3 * k - 3) + 3 := by omega
          conv_rhs => rw [h3]
          ring
  · refine ⟨turanDegGraph n (3 * k), ?_, ?_⟩
    · constructor
      · rw [isDegenerate_iff_finset]
        intro S hS
        let v := S.min' hS
        refine ⟨v, Finset.min'_mem S hS, ?_⟩
        by_cases hv : v.val < n - 3 * k
        · have hsub : S.filter ((turanDegGraph n (3 * k)).Adj v) ⊆
              Finset.univ.filter (fun w : Fin n => n - 3 * k ≤ w.val) := by
            intro w hw
            simp only [Finset.mem_filter, turanDegGraph, partOf, hv, ite_true] at hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
            by_contra hwlt
            push_neg at hwlt
            simp [hwlt] at hw
          calc (S.filter ((turanDegGraph n (3 * k)).Adj v)).card
              ≤ (Finset.univ.filter (fun w : Fin n => n - 3 * k ≤ w.val)).card := Finset.card_le_card hsub
            _ = (Finset.Ico (n - 3 * k) n).card := by
                refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
                · intro w hw
                  exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hw).2, w.isLt⟩
                · intro w1 _ w2 _ h; exact Fin.ext h
                · intro m hm
                  rw [Finset.mem_Ico] at hm
                  exact ⟨⟨m, hm.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1, rfl⟩
            _ = 3 * k := by rw [Nat.card_Ico]; omega
        · have hvge : n - 3 * k ≤ v.val := by omega
          have hsub : S.filter ((turanDegGraph n (3 * k)).Adj v) ⊆
              Finset.univ.filter (fun w : Fin n => v.val < w.val) := by
            intro w hw
            simp only [Finset.mem_filter] at hw
            have hle : v ≤ w := Finset.min'_le S w hw.1
            have hne : v ≠ w := (turanDegGraph n (3 * k)).ne_of_adj hw.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)⟩
          calc (S.filter ((turanDegGraph n (3 * k)).Adj v)).card
              ≤ (Finset.univ.filter (fun w : Fin n => v.val < w.val)).card := Finset.card_le_card hsub
            _ = (Finset.Ioo v.val n).card := by
                refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
                · intro w hw
                  exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hw).2, w.isLt⟩
                · intro w1 _ w2 _ h; exact Fin.ext h
                · intro m hm
                  rw [Finset.mem_Ioo] at hm
                  exact ⟨⟨m, hm.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1, rfl⟩
            _ ≤ 3 * k := by rw [Nat.card_Ioo]; omega
      · intro d' hd' hdeg'
        rw [isDegenerate_iff_finset] at hdeg'
        obtain ⟨v, _, hvdeg⟩ := hdeg' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hdeg_ge : 3 * k ≤ (Finset.univ.filter ((turanDegGraph n (3 * k)).Adj v)).card := by
          have hcomp : (Finset.univ.filter ((turanDegGraph n (3 * k)).Adj v)).card +
              (Finset.univ.filter (fun w : Fin n => partOf n (3 * k) v = partOf n (3 * k) w)).card = n := by
            have := Finset.card_filter_add_card_filter_not
              (s := Finset.univ) (p := (turanDegGraph n (3 * k)).Adj v)
            simp only [Finset.card_univ, Fintype.card_fin, turanDegGraph, not_not] at this
            exact this
          have hsame_le : (Finset.univ.filter (fun w : Fin n => partOf n (3 * k) v = partOf n (3 * k) w)).card ≤
              n - 3 * k := by
            by_cases hv : v.val < n - 3 * k
            · have heq : Finset.univ.filter (fun w : Fin n => partOf n (3 * k) v = partOf n (3 * k) w) =
                  Finset.univ.filter (fun w : Fin n => w.val < n - 3 * k) := by
                ext w
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, partOf, hv, ite_true]
                split_ifs with hw
                · simp [hw]
                · simp [hw]
                  omega
              rw [heq]
              have hcard : (Finset.univ.filter (fun w : Fin n => w.val < n - 3 * k)).card = n - 3 * k := by
                have hbij : (Finset.univ.filter (fun w : Fin n => w.val < n - 3 * k)).card =
                    (Finset.range (n - 3 * k)).card := by
                  refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
                  · intro w hw; exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
                  · intro w1 _ w2 _ h; exact Fin.ext h
                  · intro m hm
                    rw [Finset.mem_range] at hm
                    exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
                rw [hbij, Finset.card_range]
              omega
            · let q := (v.val - (n - 3 * k)) / 3
              have hsub : Finset.univ.filter (fun w : Fin n => partOf n (3 * k) v = partOf n (3 * k) w) ⊆
                  Finset.univ.filter (fun w : Fin n => n - 3 * k + 3 * q ≤ w.val ∧ w.val < n - 3 * k + 3 * q + 3) := by
                intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, partOf, hv, ite_false] at hw ⊢
                split_ifs at hw with hwlt
                · omega
                · omega
              calc (Finset.univ.filter (fun w : Fin n => partOf n (3 * k) v = partOf n (3 * k) w)).card
                  ≤ (Finset.univ.filter (fun w : Fin n => n - 3 * k + 3 * q ≤ w.val ∧ w.val < n - 3 * k + 3 * q + 3)).card :=
                    Finset.card_le_card hsub
                _ ≤ (Finset.Ico (n - 3 * k + 3 * q) (n - 3 * k + 3 * q + 3)).card := by
                    refine Finset.card_le_card_of_injOn (fun w : Fin n => w.val) ?_ ?_
                    · intro w hw
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hw)
                    · intro w1 _ w2 _ h; exact Fin.ext h
                _ = 3 := by rw [Nat.card_Ico]; omega
                _ ≤ n - 3 * k := by omega
          omega
        omega
    · unfold numMaxCliques
      let Choice := Fin (n - 3 * k) × (Fin k → Fin 3)
      let mkClique : Choice → Set (Fin n) := fun ⟨a, f⟩ =>
        {⟨a.val, by omega⟩} ∪ {v : Fin n | ∃ j : Fin k, v.val = n - 3 * k + 3 * j.val + (f j).val}
      have hpart_val : ∀ v : Fin n, partOf n (3 * k) v < k + 1 := by
        intro v
        unfold partOf
        split_ifs with hv <;> omega
      have hmk_mem : ∀ c : Choice, IsMaxClique (turanDegGraph n (3 * k)) (mkClique c) := by
        rintro ⟨a, f⟩
        have hpart_cl : ∀ p : Fin (k + 1), ∃! v ∈ mkClique (a, f), partOf n (3 * k) v = p.val := by
          intro p
          by_cases hp0 : p.val = 0
          · refine ⟨⟨a.val, by omega⟩, ⟨Or.inl rfl, ?_⟩, ?_⟩
            · simp [partOf, a.isLt, hp0]
            · rintro w ⟨hw, hpw⟩
              rcases hw with rfl | ⟨j, hj⟩
              · rfl
              · simp [partOf, show ¬ w.val < n - 3 * k by omega] at hpw
                omega
          · let j : Fin k := ⟨p.val - 1, by omega⟩
            let w0 : Fin n := ⟨n - 3 * k + 3 * j.val + (f j).val, by have := j.isLt; have := (f j).isLt; omega⟩
            refine ⟨w0, ⟨Or.inr ⟨j, rfl⟩, ?_⟩, ?_⟩
            · simp only [partOf, w0, show ¬ (n - 3 * k + 3 * j.val + (f j).val < n - 3 * k) by omega, ite_false]
              have hfj := (f j).isLt
              have hsub : n - 3 * k + 3 * j.val + (f j).val - (n - 3 * k) = 3 * j.val + (f j).val := by omega
              rw [hsub]
              dsimp [j]
              omega
            · rintro w ⟨hw, hpw⟩
              rcases hw with rfl | ⟨j', hj'⟩
              · simp [partOf, a.isLt] at hpw
                omega
              · simp only [partOf, show ¬ w.val < n - 3 * k by omega, ite_false] at hpw
                have hfj' := (f j').isLt
                have hsub : w.val - (n - 3 * k) = 3 * j'.val + (f j').val := by omega
                rw [hsub] at hpw
                have hjj' : j' = j := Fin.ext (by dsimp [j]; omega)
                subst hjj'
                exact Fin.ext (by omega)
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          intro hpart_eq
          let p : Fin (k + 1) := ⟨partOf n (3 * k) u, hpart_val u⟩
          have hu' := (hpart_cl p).unique ⟨hu, rfl⟩ ⟨hv, hpart_eq.symm⟩
          exact huv hu'
        · intro T hTcl hsub x hxT
          let p : Fin (k + 1) := ⟨partOf n (3 * k) x, hpart_val x⟩
          obtain ⟨v, ⟨hv_cl, hv_part⟩, _⟩ := hpart_cl p
          have hvT : v ∈ T := hsub hv_cl
          by_cases hxv : x = v
          · exact hxv ▸ hv_cl
          · exact absurd hv_part.symm (hTcl hxT hvT hxv)
      have hcard_eq : {C : Set (Fin n) | IsMaxClique (turanDegGraph n (3 * k)) C}.ncard = Fintype.card Choice := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := Choice)]
        symm
        refine Set.ncard_congr (fun c _ => mkClique c) ?_ ?_ ?_
        · intro c _; exact hmk_mem c
        · intro ⟨a1, f1⟩ ⟨a2, f2⟩ _ _ heq
          have ha : a1 = a2 := by
            have hmem : (⟨a1.val, by omega⟩ : Fin n) ∈ mkClique (a2, f2) := by
              rw [← heq]; exact Or.inl rfl
            rcases hmem with h1 | ⟨j, hj⟩
            · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
            · dsimp at hj; have := a1.isLt; omega
          have hf : f1 = f2 := by
            funext j
            let w : Fin n := ⟨n - 3 * k + 3 * j.val + (f1 j).val, by have := j.isLt; have := (f1 j).isLt; omega⟩
            have hmem : w ∈ mkClique (a2, f2) := by
              rw [← heq]; exact Or.inr ⟨j, rfl⟩
            rcases hmem with h1 | ⟨j', hj'⟩
            · have hw : w.val = a2.val := congrArg Fin.val h1
              dsimp [w] at hw
              have := a2.isLt; omega
            · dsimp [w] at hj'
              have h1 := (f1 j).isLt
              have h2 := (f2 j').isLt
              have hjj' : j = j' := Fin.ext (by omega)
              subst hjj'
              exact Fin.ext (by omega)
          exact Prod.ext ha hf
        · intro C hC
          have hex : ∀ p : Fin (k + 1), ∃ v ∈ C, partOf n (3 * k) v = p.val := by
            intro p
            by_contra hnone
            push_neg at hnone
            let x : Fin n :=
              if hp0 : p.val = 0 then ⟨0, by omega⟩
              else ⟨n - 3 * k + 3 * (p.val - 1), by have := p.isLt; omega⟩
            have hpx : partOf n (3 * k) x = p.val := by
              by_cases hp0 : p.val = 0
              · simp [x, hp0, partOf, show 0 < n - 3 * k by omega]
              · simp only [x, hp0, dite_false, partOf,
                  show ¬ (n - 3 * k + 3 * (p.val - 1) < n - 3 * k) by omega, ite_false]
                omega
            have hx_not_C : x ∉ C := fun hxC => hnone x hxC hpx
            have hcl_ins : (turanDegGraph n (3 * k)).IsClique (insert x C) := by
              intro u hu v hv huv
              rcases Set.mem_insert_iff.mp hu with rfl | huC <;>
              rcases Set.mem_insert_iff.mp hv with rfl | hvC
              · exact absurd rfl huv
              · exact fun h => hnone v hvC (h.symm.trans hpx)
              · exact fun h => hnone u huC (h.trans hpx)
              · exact hC.1 huC hvC huv
            exact hx_not_C (hC.2 hcl_ins (Set.subset_insert x C) (Set.mem_insert x C))
          choose v_of hv_mem hv_part using hex
          let a0 : Fin (n - 3 * k) := ⟨(v_of ⟨0, Nat.succ_pos k⟩).val, by
            have hp0 := hv_part ⟨0, Nat.succ_pos k⟩
            dsimp only at hp0
            unfold partOf at hp0
            split_ifs at hp0 with hlt
            · exact hlt
            · omega⟩
          let f0 : Fin k → Fin 3 := fun j =>
            ⟨(v_of ⟨j.val + 1, by omega⟩).val - (n - 3 * k + 3 * j.val), by
              have hpj := hv_part ⟨j.val + 1, by omega⟩
              dsimp only at hpj
              unfold partOf at hpj
              split_ifs at hpj with hlt <;> omega⟩
          refine ⟨(a0, f0), Set.mem_univ _, ?_⟩
          have hsub : mkClique (a0, f0) ⊆ C := by
            intro w hw
            rcases hw with rfl | ⟨j, hj⟩
            · exact hv_mem ⟨0, Nat.succ_pos k⟩
            · have hpj := hv_part ⟨j.val + 1, by omega⟩
              dsimp only at hpj
              unfold partOf at hpj
              have hge : n - 3 * k + 3 * j.val ≤ (v_of ⟨j.val + 1, by omega⟩).val := by
                split_ifs at hpj with hlt <;> omega
              have hweq : w = v_of ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [f0] at hj; omega)
              exact hweq ▸ hv_mem ⟨j.val + 1, by omega⟩
          have hmk_cl := hmk_mem (a0, f0)
          exact Set.Subset.antisymm hsub (hmk_cl.2 hC.1 hsub)
      rw [hcard_eq]
      simp [Choice, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

end Audit.A2866
