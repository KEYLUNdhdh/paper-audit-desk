import Mathlib

set_option autoImplicit false

namespace Audit.A2797

/-!
# Audit of arXiv:1506.07056, Lubell mass and induced partially ordered sets (A. Meroueh)

Definitions and formal statements of the paper's results, together with the conclusions
(proofs or counterexamples) obtained by the audit.
-/

/-! ## Basic notions -/

/-- The Lubell mass l(f) = sum over F in f of 1/C(n,|F|) of a family of subsets of [n]. -/
def LubellMass (n : ℕ) (f : Finset (Finset (Fin n))) : ℚ :=
  ∑ F ∈ f, (1 : ℚ) / (n.choose F.card)

/-- f contains P as an induced subposet (the map is injective and reflects as well as
preserves the order). -/
def ContainsInduced (n : ℕ) (f : Finset (Finset (Fin n))) (P : Type) [PartialOrder P] : Prop :=
  ∃ φ : P → Finset (Fin n), (∀ x, φ x ∈ f) ∧ Function.Injective φ ∧
    ∀ x y : P, φ x ⊆ φ y ↔ x ≤ y

/-- B is a witness for X being an r-pivot of A in the family f. -/
def PivotWitness (n r : ℕ) (f : Finset (Finset (Fin n))) (A X B : Finset (Fin n)) : Prop :=
  X.card = r ∧ X ⊆ A ∧ B ∈ f ∧
    ∃ Y : Finset (Fin n), Y.card = r ∧ Disjoint Y A ∧ B = (A \ X) ∪ Y

/-- B is a witness for Y being an r-anti-pivot of A in the family f. -/
def AntiPivotWitness (n r : ℕ) (f : Finset (Finset (Fin n))) (A Y B : Finset (Fin n)) : Prop :=
  Y.card = r ∧ Disjoint Y A ∧ B ∈ f ∧
    ∃ X : Finset (Fin n), X.card = r ∧ X ⊆ A ∧ B = (A \ X) ∪ Y

/-! ## Lemma 2.1 : universality of the hypercube -/

/-- Lemma 2.1: every finite poset P is an induced subposet of Q_{|P|}^+. -/
def claim_1 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
    ∃ φ : P → Finset P, Function.Injective φ ∧ ∀ x y : P, φ x ⊆ φ y ↔ x ≤ y

theorem prove_claim_1 : claim_1 := by
  classical
  intro P _ _ _
  let ψ : P → Finset P := fun x => Finset.univ.filter (fun z => z ≤ x)
  have hmem : ∀ a b : P, a ∈ ψ b ↔ a ≤ b := by
    intro a b
    simp only [ψ, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨ψ, ?_, ?_⟩
  · intro x y hxy
    have h1 : x ≤ y := (hmem x y).mp (by rw [← hxy]; exact (hmem x x).mpr le_rfl)
    have h2 : y ≤ x := (hmem y x).mp (by rw [hxy]; exact (hmem y y).mpr le_rfl)
    exact le_antisymm h1 h2
  · intro x y
    constructor
    · intro h
      exact (hmem x y).mp (h ((hmem x x).mpr le_rfl))
    · intro hxy z hz
      exact (hmem z y).mpr (le_trans ((hmem z x).mp hz) hxy)

/-! ## Observation 3.1 : pivots and anti-pivots -/

/-- Observation 3.1: an r-pivot X of A is invisible from below, and an r-anti-pivot
Y of A is invisible from above. -/
def claim_2 : Prop :=
  (∀ (n r : ℕ) (f : Finset (Finset (Fin n))) (A X B : Finset (Fin n)),
      PivotWitness n r f A X B → ∀ F : Finset (Fin n), F ⊆ A → (F ⊆ B ↔ Disjoint F X)) ∧
  (∀ (n r : ℕ) (f : Finset (Finset (Fin n))) (A Y B : Finset (Fin n)),
      AntiPivotWitness n r f A Y B → ∀ F : Finset (Fin n), A ⊆ F → (B ⊆ F ↔ Y ⊆ F))

theorem prove_claim_2 : claim_2 := by
  constructor
  · intro n r f A X B h F hFA
    obtain ⟨-, -, -, Y, -, hYA, hBeq⟩ := h
    rw [hBeq]
    constructor
    · intro hF
      rw [Finset.disjoint_left]
      intro x hx hxX
      have hxA : x ∈ A := hFA hx
      have hxB : x ∈ (A \ X) ∪ Y := hF hx
      rcases Finset.mem_union.mp hxB with h' | h'
      · exact absurd hxX (Finset.mem_sdiff.mp h').2
      · exact absurd hxA (Finset.disjoint_left.mp hYA h')
    · intro hd
      intro x hx
      have hxA : x ∈ A := hFA hx
      have hxX : x ∉ X := fun hxX => (Finset.disjoint_left.mp hd hx) hxX
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxX⟩))
  · intro n r f A Y B h F hAF
    obtain ⟨-, hYA, -, X, -, hXA, hBeq⟩ := h
    rw [hBeq]
    constructor
    · intro hB y hy
      exact hB (Finset.mem_union.mpr (Or.inr hy))
    · intro hY x hx
      rcases Finset.mem_union.mp hx with h' | h'
      · exact hAF (Finset.mem_sdiff.mp h').1
      · exact hY h'

/-! ## Lemma 2.2 : dense families contain a full hypercube -/

/-- The i-th layer of the Boolean lattice on [n]. -/
def blayer (n i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = i)

lemma mem_blayer {n i : ℕ} {S : Finset (Fin n)} : S ∈ blayer n i ↔ S.card = i := by
  simp [blayer]

lemma blayer_card (n i : ℕ) : (blayer n i).card = n.choose i := by
  have h : blayer n i = Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
    rw [Finset.powersetCard_eq_filter]
    ext x
    simp [blayer]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The sets of size ≤ m which do not belong to U. -/
def badSet (n m : ℕ) (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ m ∧ S ∉ U)

lemma mem_badSet {n m : ℕ} {U : Finset (Finset (Fin n))} {S : Finset (Fin n)} :
    S ∈ badSet n m U ↔ S.card ≤ m ∧ S ∉ U := by
  simp [badSet]

/-- The number of m-subsets of [n] containing a fixed set S. -/
lemma card_supersets (n m : ℕ) (S : Finset (Fin n)) (hS : S.card ≤ m) :
    ((blayer n m).filter (fun X => S ⊆ X)).card = (n - S.card).choose (m - S.card) := by
  classical
  have hset : (blayer n m).filter (fun X => S ⊆ X) =
      ((Finset.univ \ S).powersetCard (m - S.card)).image (fun Y => S ∪ Y) := by
    ext X
    rw [Finset.mem_filter, mem_blayer, Finset.mem_image]
    constructor
    · rintro ⟨hc, hsub⟩
      refine ⟨X \ S, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx.2⟩
        · rw [Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr hsub, hc]
      · rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset hsub
    · rintro ⟨Y, hY, rfl⟩
      rw [Finset.mem_powersetCard] at hY
      obtain ⟨hYsub, hYcard⟩ := hY
      have hdisj : Disjoint S Y := by
        rw [Finset.disjoint_left]
        intro x hxS hxY
        have := hYsub hxY
        rw [Finset.mem_sdiff] at this
        exact this.2 hxS
      constructor
      · rw [Finset.card_union_of_disjoint hdisj, hYcard]
        omega
      · exact Finset.subset_union_left
  rw [hset, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  intro Y hY Y' hY' heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hY hY'
  have heq' : S ∪ Y = S ∪ Y' := heq
  have hYsub := hY.1
  have hY'sub := hY'.1
  ext x
  constructor
  · intro hx
    have hx1 : x ∈ S ∪ Y := Finset.mem_union_right S hx
    rw [heq'] at hx1
    rcases Finset.mem_union.mp hx1 with h | h
    · exact absurd h (by
        have hxS : x ∉ S := by
          have h2 := hYsub hx
          rw [Finset.mem_sdiff] at h2
          exact h2.2
        exact hxS)
    · exact h
  · intro hx
    have hx1 : x ∈ S ∪ Y' := Finset.mem_union_right S hx
    rw [← heq'] at hx1
    rcases Finset.mem_union.mp hx1 with h | h
    · exact absurd h (by
        have hxS : x ∉ S := by
          have h2 := hY'sub hx
          rw [Finset.mem_sdiff] at h2
          exact h2.2
        exact hxS)
    · exact h

/-- Double counting of the pairs (X, S) with X an m-subset containing the bad set S. -/
lemma double_count (n m : ℕ) (U : Finset (Finset (Fin n))) :
    ∑ X ∈ blayer n m, ((badSet n m U).filter (fun S => S ⊆ X)).card =
      ∑ S ∈ badSet n m U, ((blayer n m).filter (fun X => S ⊆ X)).card := by
  classical
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- U is (1-ε)-dense in every layer of size at most m. -/
def DenseLayers (n m : ℕ) (ε : ℚ) (U : Finset (Finset (Fin n))) : Prop :=
  ∀ i : ℕ, i ≤ m →
    (1 - ε) * ((n.choose i : ℕ) : ℚ) ≤ (((U.filter (fun A => A.card = i)).card : ℕ) : ℚ)

/-- Lemma 2.2, counting step: a family dense in all layers of size at most m contains
X^{(≤ m)} for some m-set X. -/
lemma dense_set_exists (n m : ℕ) (hnm : m ≤ n) (U : Finset (Finset (Fin n)))
    (hdens : DenseLayers n m (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ)) U) :
    ∃ X : Finset (Fin n), X.card = m ∧ ∀ S : Finset (Fin n), S ⊆ X → S ∈ U := by
  classical
  set ε : ℚ := 1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ) with hεdef
  have hTdens : ∀ i : ℕ, i ≤ m →
      (((badSet n m U).filter (fun S => S.card = i)).card : ℚ) ≤ ε * ((n.choose i : ℕ) : ℚ) := by
    intro i hi
    have hpart : (U.filter (fun A => A.card = i)) ∪ ((badSet n m U).filter (fun S => S.card = i))
        = blayer n i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, mem_blayer]
      constructor
      · rintro (h | h)
        · exact h.2
        · exact h.2
      · intro hc
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hxU, hc⟩
        · exact Or.inr ⟨mem_badSet.mpr ⟨by omega, hxU⟩, hc⟩
    have hdisj : Disjoint (U.filter (fun A => A.card = i))
        ((badSet n m U).filter (fun S => S.card = i)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
      have hxT : x ∉ U := (mem_badSet.mp (Finset.mem_filter.mp hx').1).2
      exact hxT hxU
    have hcard : ((U.filter (fun A => A.card = i)).card : ℚ)
        + (((badSet n m U).filter (fun S => S.card = i)).card : ℚ) = ((n.choose i : ℕ) : ℚ) := by
      rw [← blayer_card n i, ← hpart, Finset.card_union_of_disjoint hdisj]
      push_cast
      ring
    have hUi := hdens i hi
    linarith
  have hbound : ∑ S ∈ badSet n m U, ((n - S.card).choose (m - S.card) : ℚ)
      ≤ ε * ((n.choose m : ℕ) : ℚ) * (2 : ℚ) ^ m := by
    have hlayer : badSet n m U
        = (Finset.range (m + 1)).biUnion (fun i => (badSet n m U).filter (fun S => S.card = i)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hx
        exact ⟨x.card, by have h := (mem_badSet.mp hx).1; omega, hx, rfl⟩
      · rintro ⟨i, hi, hx, hc⟩
        exact hx
    have hpd : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
        (fun i => (badSet n m U).filter (fun S => S.card = i)) := by
      intro i _ j _ hij
      change Disjoint ((badSet n m U).filter (fun S => S.card = i))
        ((badSet n m U).filter (fun S => S.card = j))
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter] at hx hx'
      exact hij (by rw [← hx.2, ← hx'.2])
    have hinner : ∀ i ∈ Finset.range (m + 1),
        ∑ S ∈ (badSet n m U).filter (fun S => S.card = i),
            ((n - S.card).choose (m - S.card) : ℚ)
          = (((badSet n m U).filter (fun S => S.card = i)).card : ℚ)
              * ((n - i).choose (m - i) : ℚ) := by
      intro i _
      have hconst : ∀ S ∈ (badSet n m U).filter (fun S => S.card = i),
          ((n - S.card).choose (m - S.card) : ℚ) = ((n - i).choose (m - i) : ℚ) := by
        intro S hS
        rw [(Finset.mem_filter.mp hS).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    calc ∑ S ∈ badSet n m U, ((n - S.card).choose (m - S.card) : ℚ)
        = ∑ i ∈ Finset.range (m + 1),
            (((badSet n m U).filter (fun S => S.card = i)).card : ℚ)
              * ((n - i).choose (m - i) : ℚ) := by
          conv_lhs => rw [hlayer]
          rw [Finset.sum_biUnion hpd]
          exact Finset.sum_congr rfl hinner
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            (ε * ((n.choose i : ℕ) : ℚ)) * ((n - i).choose (m - i) : ℚ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ m := by simpa using hi
          have h1 := hTdens i hi'
          have h2 : (0 : ℚ) ≤ ((n - i).choose (m - i) : ℚ) := by positivity
          exact mul_le_mul_of_nonneg_right h1 h2
      _ = ε * ∑ i ∈ Finset.range (m + 1),
            (((n.choose i : ℕ) : ℚ) * ((n - i).choose (m - i) : ℚ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ε * ∑ i ∈ Finset.range (m + 1),
            (((n.choose m : ℕ) : ℚ) * ((m.choose i : ℕ) : ℚ)) := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ m := by simpa using hi
          have hcm := Nat.choose_mul (n := n) (k := m) (s := i) hi'
          have hcast := congrArg (fun t : ℕ => (t : ℚ)) hcm
          push_cast at hcast
          linarith [hcast]
      _ = ε * (((n.choose m : ℕ) : ℚ) * (2 : ℚ) ^ m) := by
          congr 1
          rw [← Finset.mul_sum]
          congr 1
          have h2m : ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : ℚ) = (2 : ℚ) ^ m := by
            have h := Nat.sum_range_choose m
            have hcast : ((∑ i ∈ Finset.range (m + 1), m.choose i : ℕ) : ℚ) = ((2 ^ m : ℕ) : ℚ) := by
              rw [h]
            rw [Nat.cast_sum] at hcast
            push_cast at hcast ⊢
            exact hcast
          exact h2m
      _ = ε * ((n.choose m : ℕ) : ℚ) * (2 : ℚ) ^ m := by ring
  have hCm : (0 : ℚ) < ((n.choose m : ℕ) : ℚ) := by
    have h : 0 < n.choose m := Nat.choose_pos hnm
    exact_mod_cast h
  have hsmall : ε * (2 : ℚ) ^ m < 1 := by
    rw [hεdef]
    have hB : (0 : ℚ) < (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hB]
    have hlt : (2 : ℕ) ^ m < (2 * m + 2) ^ (m + 1) := by
      have h1 : (2 : ℕ) ^ m < (2 : ℕ) ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2 : (2 : ℕ) ^ (m + 1) ≤ (2 * m + 2) ^ (m + 1) :=
        Nat.pow_le_pow_left (by omega) _
      exact lt_of_lt_of_le h1 h2
    calc (2 : ℚ) ^ m = ((2 ^ m : ℕ) : ℚ) := by push_cast; ring
      _ < (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
  have hsum_eq : ((∑ X ∈ blayer n m, (((badSet n m U).filter (fun S => S ⊆ X)).card) : ℕ) : ℚ)
      = ∑ S ∈ badSet n m U, ((n - S.card).choose (m - S.card) : ℚ) := by
    have hcast : ((∑ X ∈ blayer n m, (((badSet n m U).filter (fun S => S ⊆ X)).card) : ℕ) : ℚ)
        = ((∑ S ∈ badSet n m U, (((blayer n m).filter (fun X => S ⊆ X)).card) : ℕ) : ℚ) := by
      rw [double_count]
    rw [hcast, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [card_supersets n m S (mem_badSet.mp hS).1]
  have hlt : ∑ X ∈ blayer n m, ((badSet n m U).filter (fun S => S ⊆ X)).card
      < (blayer n m).card := by
    have hq : ((∑ X ∈ blayer n m, ((badSet n m U).filter (fun S => S ⊆ X)).card : ℕ) : ℚ)
        < ((n.choose m : ℕ) : ℚ) := by
      rw [hsum_eq]
      calc ∑ S ∈ badSet n m U, ((n - S.card).choose (m - S.card) : ℚ)
          ≤ ε * ((n.choose m : ℕ) : ℚ) * (2 : ℚ) ^ m := hbound
        _ = (ε * (2 : ℚ) ^ m) * ((n.choose m : ℕ) : ℚ) := by ring
        _ < 1 * ((n.choose m : ℕ) : ℚ) := mul_lt_mul_of_pos_right hsmall hCm
        _ = ((n.choose m : ℕ) : ℚ) := by ring
    rw [blayer_card]
    exact_mod_cast hq
  have hlt1 : ∑ X ∈ blayer n m, ((badSet n m U).filter (fun S => S ⊆ X)).card
      < ∑ X ∈ blayer n m, (1 : ℕ) := by
    simpa using hlt
  obtain ⟨X, hX, hX0⟩ := Finset.exists_lt_of_sum_lt hlt1
  refine ⟨X, mem_blayer.mp hX, ?_⟩
  intro S hS
  by_contra hSU
  have hSbad : S ∈ badSet n m U := by
    refine mem_badSet.mpr ⟨?_, hSU⟩
    have h1 : S.card ≤ X.card := Finset.card_le_card hS
    rw [mem_blayer.mp hX] at h1
    exact h1
  have hmem : S ∈ (badSet n m U).filter (fun S => S ⊆ X) := Finset.mem_filter.mpr ⟨hSbad, hS⟩
  have hpos : 0 < ((badSet n m U).filter (fun S => S ⊆ X)).card := Finset.card_pos.mpr ⟨S, hmem⟩
  omega

/-- U(n,m,ε): the induced subfamilies of U(n,m) that are (1-ε)-dense in all layers
of size at most m. -/
def InU (n m : ℕ) (ε : ℚ) (U : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ U, A.card ≤ m) ∧ DenseLayers n m ε U

/-- D(n,m,ε): the induced subfamilies of D(n,m) that are (1-ε)-dense in all layers
of size at most m. -/
def InD (n m : ℕ) (ε : ℚ) (D : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ D, A.card ≤ m) ∧ DenseLayers n m ε D

/-- U contains an induced copy of Q_m^+ (the hypercube on [m] ordered by inclusion). -/
def HasQplus (n m : ℕ) (U : Finset (Finset (Fin n))) : Prop :=
  ∃ φ : Finset (Fin m) → Finset (Fin n), (∀ a, φ a ∈ U) ∧ Function.Injective φ ∧
    ∀ a b : Finset (Fin m), φ a ⊆ φ b ↔ a ⊆ b

/-- D contains an induced copy of Q_m^- (the hypercube on [m] ordered by reverse
inclusion). -/
def HasQminus (n m : ℕ) (D : Finset (Finset (Fin n))) : Prop :=
  ∃ φ : Finset (Fin m) → Finset (Fin n), (∀ a, φ a ∈ D) ∧ Function.Injective φ ∧
    ∀ a b : Finset (Fin m), φ a ⊆ φ b ↔ b ⊆ a

lemma dense_hasQplus (n m : ℕ) (hnm : m ≤ n) (U : Finset (Finset (Fin n)))
    (hdens : DenseLayers n m (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ)) U) :
    HasQplus n m U := by
  classical
  obtain ⟨X, hXcard, hXU⟩ := dense_set_exists n m hnm U hdens
  have hcardX : Fintype.card {x // x ∈ X} = m := by
    rw [Fintype.card_coe, hXcard]
  let e : {x // x ∈ X} ≃ Fin m := Fintype.equivFinOfCardEq hcardX
  let g : Fin m → Fin n := fun i => (e.symm i).1
  have hgX : ∀ i, g i ∈ X := fun i => (e.symm i).2
  have hginj : Function.Injective g := by
    intro i j h
    have h' : e.symm i = e.symm j := Subtype.ext h
    exact e.symm.injective h'
  refine ⟨fun a => a.image g, ?_, ?_, ?_⟩
  · intro a
    refine hXU _ ?_
    rw [Finset.image_subset_iff]
    exact fun x _ => hgX x
  · intro a b hab
    have hab' : a.image g = b.image g := hab
    ext x
    constructor
    · intro hx
      have h1 : g x ∈ a.image g := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [hab'] at h1
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h1
      have hyx' : y = x := hginj hyx
      rw [← hyx']
      exact hy
    · intro hx
      have h1 : g x ∈ b.image g := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [← hab'] at h1
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h1
      have hyx' : y = x := hginj hyx
      rw [← hyx']
      exact hy
  · intro a b
    constructor
    · intro h x hx
      have h1 : g x ∈ a.image g := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have h2 : g x ∈ b.image g := h h1
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
      have hyx' : y = x := hginj hyx
      rw [← hyx']
      exact hy
    · intro h
      exact Finset.image_mono g h

lemma dense_hasQminus (n m : ℕ) (hnm : m ≤ n) (D : Finset (Finset (Fin n)))
    (hdens : DenseLayers n m (1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ)) D) :
    HasQminus n m D := by
  classical
  obtain ⟨X, hXcard, hXU⟩ := dense_set_exists n m hnm D hdens
  have hcardX : Fintype.card {x // x ∈ X} = m := by
    rw [Fintype.card_coe, hXcard]
  let e : {x // x ∈ X} ≃ Fin m := Fintype.equivFinOfCardEq hcardX
  let g : Fin m → Fin n := fun i => (e.symm i).1
  have hgX : ∀ i, g i ∈ X := fun i => (e.symm i).2
  have hginj : Function.Injective g := by
    intro i j h
    have h' : e.symm i = e.symm j := Subtype.ext h
    exact e.symm.injective h'
  have hsub : ∀ a : Finset (Fin m), (a.image g) ⊆ X := by
    intro a
    rw [Finset.image_subset_iff]
    exact fun x _ => hgX x
  refine ⟨fun a => X \ (a.image g), ?_, ?_, ?_⟩
  · intro a
    exact hXU _ Finset.sdiff_subset
  · intro a b hab
    have hab' : X \ (a.image g) = X \ (b.image g) := hab
    have h1 : a.image g = b.image g := by
      calc a.image g = X \ (X \ a.image g) := (sdiff_sdiff_eq_self (hsub a)).symm
        _ = X \ (X \ b.image g) := by rw [hab']
        _ = b.image g := sdiff_sdiff_eq_self (hsub b)
    ext x
    constructor
    · intro hx
      have h2 : g x ∈ a.image g := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [h1] at h2
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
      have hyx' : y = x := hginj hyx
      rw [← hyx']
      exact hy
    · intro hx
      have h2 : g x ∈ b.image g := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [← h1] at h2
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
      have hyx' : y = x := hginj hyx
      rw [← hyx']
      exact hy
  · intro a b
    constructor
    · intro h x hx
      have hxX : g x ∈ X := hgX x
      have hxb : g x ∈ b.image g := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hxa : g x ∈ a.image g := by
        by_contra hcon
        have h1 : g x ∈ X \ a.image g := Finset.mem_sdiff.mpr ⟨hxX, hcon⟩
        have h2 := h h1
        exact (Finset.mem_sdiff.mp h2).2 hxb
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxa
      have hyx' : y = x := hginj hyx
      rw [← hyx']
      exact hy
    · intro h x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hxb => hx.2 (Finset.image_mono g h hxb)⟩

/-- Lemma 2.2: some ε > 0 works for every n ≥ 2m. -/
def claim_3 : Prop :=
  ∀ m : ℕ, ∃ ε : ℚ, 0 < ε ∧ ∀ n : ℕ, 2 * m ≤ n →
    (∀ U : Finset (Finset (Fin n)), InU n m ε U → HasQplus n m U) ∧
    (∀ D : Finset (Finset (Fin n)), InD n m ε D → HasQminus n m D)

theorem prove_claim_3 : claim_3 := by
  intro m
  refine ⟨1 / (((2 * m + 2) ^ (m + 1) : ℕ) : ℚ), ?_, ?_⟩
  · positivity
  · intro n hn
    have hmn : m ≤ n := by omega
    constructor
    · intro U hU
      exact dense_hasQplus n m hmn U hU.2
    · intro D hD
      exact dense_hasQminus n m hmn D hD.2

/-! ## Lemma 4.1 : centred Lubell mass -/

/-- l_{∅,A}(f): the Lubell mass of f inside the interval [∅,A]. -/
def intervalMass (n : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℚ :=
  ∑ F ∈ f.filter (fun F => F ⊆ A), (1 : ℚ) / ((A.card).choose F.card)

/-- l_{B,[n]}(f): the Lubell mass of f inside the interval [B,[n]]. -/
def upperMass (n : ℕ) (f : Finset (Finset (Fin n))) (B : Finset (Fin n)) : ℚ :=
  ∑ F ∈ f.filter (fun F => B ⊆ F), (1 : ℚ) / ((n - B.card).choose (F.card - B.card))

/-- Lemma 4.1: there are A, B ∈ f such that the centred masses are at least l(f). -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (f : Finset (Finset (Fin n))),
    ∃ A ∈ f, ∃ B ∈ f, LubellMass n f ≤ intervalMass n f A ∧ LubellMass n f ≤ upperMass n f B

/-- Lemma 4.1 is false for the empty family, which the printed statement allows. -/
theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  obtain ⟨A, hA, -⟩ := h 0 ∅
  exact absurd hA (Finset.notMem_empty A)

/-! ## Lemma 3.2 : families without flexible sets have bounded Lubell mass -/

/-- X is an r-pivot of A in the family f. -/
def IsPivot (n r : ℕ) (f : Finset (Finset (Fin n))) (A X : Finset (Fin n)) : Prop :=
  ∃ B : Finset (Fin n), PivotWitness n r f A X B

/-- The number of r-pivots of A in f. -/
noncomputable def pivotCount (n r : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℕ := by
  classical
  exact ((A.powersetCard r).filter (fun X => IsPivot n r f A X)).card

/-- f contains a (γ,r)-flexible set. -/
def HasFlexible (n r : ℕ) (γ : ℚ) (f : Finset (Finset (Fin n))) : Prop :=
  ∃ A ∈ f, (1 - γ) * ((A.card.choose r : ℕ) : ℚ) ≤ (pivotCount n r f A : ℚ)

/-- Lemma 3.2: if f has no (γ,r)-flexible set and no set of size more than n/2,
then l(f) ≤ r + 2r²/γ. -/
def claim_5 : Prop :=
  ∀ (n r : ℕ) (γ : ℚ), 0 < γ → γ ≤ 1 → ∀ f : Finset (Finset (Fin n)),
    ¬ HasFlexible n r γ f → (∀ A ∈ f, A.card ≤ n / 2) →
      LubellMass n f ≤ (r : ℚ) + 2 * (r : ℚ) ^ 2 / γ

/-! ## Theorem 1.3 : the main theorem -/

/-- Theorem 1.3: for every poset P there is a constant c(P) bounding the Lubell mass of
every family of subsets of [n] that contains no induced copy of P. -/
def claim_6 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P], ∃ c : ℚ,
    ∀ (n : ℕ) (f : Finset (Finset (Fin n))), ¬ ContainsInduced n f P → LubellMass n f ≤ c

end Audit.A2797
