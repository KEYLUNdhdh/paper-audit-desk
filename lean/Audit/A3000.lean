import Mathlib

set_option autoImplicit false

namespace Audit.A3000

/-- The Lubell mass l(f) = sum over F in f of 1/C(n,|F|), as a real number. -/
noncomputable def LubellMass (n : ℕ) (f : Finset (Finset (Fin n))) : ℝ :=
  ∑ F ∈ f, (1 : ℝ) / ((n.choose F.card : ℕ) : ℝ)

/-- B is a witness for X being an r-pivot of A in the family f. -/
def PivotWitness (n r : ℕ) (f : Finset (Finset (Fin n))) (A X B : Finset (Fin n)) : Prop :=
  X.card = r ∧ X ⊆ A ∧ B ∈ f ∧
    ∃ Y : Finset (Fin n), Y.card = r ∧ Disjoint Y A ∧ B = (A \ X) ∪ Y

/-- X is an r-pivot of A in the family f. -/
def IsPivot (n r : ℕ) (f : Finset (Finset (Fin n))) (A X : Finset (Fin n)) : Prop :=
  ∃ B : Finset (Fin n), PivotWitness n r f A X B

/-- The number of r-pivots of A in f. -/
noncomputable def pivotCount (n r : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℕ := by
  classical
  exact ((A.powersetCard r).filter (fun X => IsPivot n r f A X)).card

/-- f contains a (gamma,r)-flexible set; gamma is a real number as in the paper. -/
def HasFlexible (n r : ℕ) (γ : ℝ) (f : Finset (Finset (Fin n))) : Prop :=
  ∃ A ∈ f, (1 - γ) * ((A.card.choose r : ℕ) : ℝ) ≤ (pivotCount n r f A : ℝ)

/-- The i-th layer of the Boolean lattice on [n]. -/
def blayer (n i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = i)

/-- The sets of size at most m which are not in f. -/
noncomputable def npivA (n r : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (A.powersetCard r).filter (fun X => ¬ IsPivot n r f A X)

/-- The (|A|-r)-subsets C of A for which A \ C is not a pivot of A. -/
noncomputable def npivC (n r : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (A.powersetCard (A.card - r)).filter (fun C => ¬ IsPivot n r f A (A \ C))

/-- The layer-(k-r) pieces C whose degree is counted in the paper's double counting. -/
noncomputable def laySet (n r k : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (blayer n (k - r)).filter (fun C => C ⊆ A ∧ ¬ IsPivot n r f A (A \ C))

/-- The (k-r)-subsets of A whose complement in A is not a pivot of A. -/
noncomputable def npivK (n r k : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (A.powersetCard (k - r)).filter (fun C => ¬ IsPivot n r f A (A \ C))

/-- The members A of f of size k whose C-degree is counted. -/
noncomputable def degSet (n r k : ℕ) (f : Finset (Finset (Fin n))) (C : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (f.filter (fun A => A.card = k)).filter (fun A => C ⊆ A ∧ ¬ IsPivot n r f A (A \ C))

lemma mem_blayer {n i : ℕ} {S : Finset (Fin n)} : S ∈ blayer n i ↔ S.card = i := by
  simp [blayer]

lemma blayer_card (n i : ℕ) : (blayer n i).card = n.choose i := by
  have h : blayer n i = Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
    rw [Finset.powersetCard_eq_filter]
    ext x
    simp [blayer]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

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

lemma nonpivot_card_eq (n r : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (hrA : r ≤ A.card) :
    (npivC n r f A).card = (npivA n r f A).card := by
  classical
  have himg : (npivC n r f A) = (npivA n r f A).image (fun X => A \ X) := by
    ext Z
    constructor
    · intro hZ
      change Z ∈ (A.powersetCard (A.card - r)).filter (fun C => ¬ IsPivot n r f A (A \ C)) at hZ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hZ
      obtain ⟨⟨hZA, hZcard⟩, hZnp⟩ := hZ
      refine Finset.mem_image.mpr ⟨A \ Z, ?_, ?_⟩
      · change A \ Z ∈ (A.powersetCard r).filter (fun X => ¬ IsPivot n r f A X)
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.sdiff_subset, ?_⟩, hZnp⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hZA, hZcard]
        omega
      · exact sdiff_sdiff_eq_self hZA
    · intro hZ
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hZ
      change X ∈ (A.powersetCard r).filter (fun X => ¬ IsPivot n r f A X) at hX
      change A \ X ∈ (A.powersetCard (A.card - r)).filter (fun C => ¬ IsPivot n r f A (A \ C))
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hX ⊢
      obtain ⟨⟨hXA, hXcard⟩, hXnp⟩ := hX
      refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXA, hXcard]
      · rw [sdiff_sdiff_eq_self hXA]
        exact hXnp
  rw [himg, Finset.card_image_of_injOn]
  intro X1 hX1 X2 hX2 heq
  rw [Finset.mem_coe] at hX1 hX2
  have h1 : X1 ⊆ A := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX1).1).1
  have h2 : X2 ⊆ A := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX2).1).1
  have heq' : A \ X1 = A \ X2 := heq
  rw [← sdiff_sdiff_eq_self h1, ← sdiff_sdiff_eq_self h2, heq']

lemma pivot_partition (n r : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    pivotCount n r f A + (npivA n r f A).card = A.card.choose r := by
  classical
  have h1 : (A.powersetCard r).filter (fun X => IsPivot n r f A X)
      ∪ (A.powersetCard r).filter (fun X => ¬ IsPivot n r f A X) = A.powersetCard r := by
    ext X
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have h2 : Disjoint ((A.powersetCard r).filter (fun X => IsPivot n r f A X))
      ((A.powersetCard r).filter (fun X => ¬ IsPivot n r f A X)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hx).2
  have h3 := Finset.card_union_of_disjoint h2
  rw [h1, Finset.card_powersetCard] at h3
  have hpc : pivotCount n r f A
      = ((A.powersetCard r).filter (fun X => IsPivot n r f A X)).card := rfl
  have hnp : (npivA n r f A) = (A.powersetCard r).filter (fun X => ¬ IsPivot n r f A X) := rfl
  rw [hpc, hnp]
  exact h3.symm

lemma lower_bound_layer (n r : ℕ) (γ : ℝ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (hAf : A ∈ f) (hnf : ¬ HasFlexible n r γ f) (hrA : r ≤ A.card) :
    γ * ((A.card.choose r : ℕ) : ℝ) ≤ ((npivC n r f A).card : ℝ) := by
  classical
  have hflex : ¬ ((1 - γ) * ((A.card.choose r : ℕ) : ℝ) ≤ (pivotCount n r f A : ℝ)) := by
    intro hc
    exact hnf ⟨A, hAf, hc⟩
  have hpart := pivot_partition n r f A
  have hcast : (pivotCount n r f A : ℝ) + ((npivA n r f A).card : ℝ)
      = ((A.card.choose r : ℕ) : ℝ) := by
    have h2 := congrArg (fun t : ℕ => (t : ℝ)) hpart
    push_cast at h2
    exact h2
  rw [nonpivot_card_eq n r f A hrA]
  linarith
lemma degree_le (n r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ n) (hrk : r ≤ k)
    (f : Finset (Finset (Fin n))) (C0 : Finset (Fin n)) (hC0 : C0.card = k - r) :
    (degSet n r k f C0).card ≤ 1 + r * ((n - k + r - 1).choose (r - 1)) := by
  classical
  set S := degSet n r k f C0 with hS
  have hSmem : ∀ A ∈ S, A ∈ f ∧ A.card = k ∧ C0 ⊆ A ∧ ¬ IsPivot n r f A (A \ C0) := by
    intro A hA
    have hA' : A ∈ (f.filter (fun A => A.card = k)).filter
        (fun A => C0 ⊆ A ∧ ¬ IsPivot n r f A (A \ C0)) := hA
    obtain ⟨hA1, hA2, hA3⟩ := Finset.mem_filter.mp hA'
    exact ⟨(Finset.mem_filter.mp hA1).1, (Finset.mem_filter.mp hA1).2, hA2, hA3⟩
  by_cases hne : S = ∅
  · rw [hne, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨A0, hA0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hA0f, hA0card, hA0sub, hA0np⟩ := hSmem A0 hA0
    have hkey : ∀ A ∈ S, A ≠ A0 → ∃ x, x ∈ A0 \ C0 ∧ x ∈ A := by
      intro A hA hne'
      obtain ⟨hAf, hAcard, hAsub, hAnp⟩ := hSmem A hA
      by_contra hcon
      simp only [not_exists, not_and] at hcon
      have hinter : A ∩ A0 = C0 := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_inter] at hx
          obtain ⟨hxA, hxA0⟩ := hx
          by_contra hxC
          have hx1 : x ∈ A0 \ C0 := Finset.mem_sdiff.mpr ⟨hxA0, hxC⟩
          exact absurd hxA (hcon x hx1)
        · intro hx
          exact Finset.mem_inter.mpr ⟨hAsub hx, hA0sub hx⟩
      have hYcard : (A \ A0).card = r := by
        rw [Finset.card_sdiff, Finset.inter_comm, hinter, hAcard, hC0]
        omega
      have hXcard : (A0 \ C0).card = r := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA0sub, hA0card, hC0]
        omega
      have hdisj : Disjoint (A \ A0) A0 := by
        rw [disjoint_comm]
        exact Finset.disjoint_sdiff
      have hunion : A = (A0 \ (A0 \ C0)) ∪ (A \ A0) := by
        rw [sdiff_sdiff_eq_self hA0sub]
        ext x
        constructor
        · intro hx
          by_cases hx0 : x ∈ A0
          · refine Finset.mem_union.mpr (Or.inl ?_)
            rw [← hinter]
            exact Finset.mem_inter.mpr ⟨hx, hx0⟩
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hx0⟩))
        · intro hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hAsub h
          · exact (Finset.mem_sdiff.mp h).1
      exact hA0np ⟨A, ⟨hXcard, Finset.sdiff_subset, hAf, A \ A0, hYcard, hdisj, hunion⟩⟩
    set T : Fin n → Finset (Finset (Fin n)) := fun x =>
      (f.filter (fun A => A.card = k)).filter (fun A => C0 ⊆ A ∧ x ∈ A) with hT
    have hTx : ∀ x ∈ A0 \ C0, (T x).card ≤ (n - k + r - 1).choose (r - 1) := by
      intro x hx
      have hxnot : x ∉ C0 := (Finset.mem_sdiff.mp hx).2
      have hCxcard : (C0 ∪ {x}).card = k - r + 1 := by
        rw [Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]
          intro y hy hyx
          rw [Finset.mem_singleton] at hyx
          exact hxnot (hyx ▸ hy))]
        rw [hC0, Finset.card_singleton]
      have hsub2 : T x ⊆ (blayer n k).filter (fun A => C0 ∪ {x} ⊆ A) := by
        intro A hA
        have hA' : A ∈ (f.filter (fun A => A.card = k)).filter
            (fun A => C0 ⊆ A ∧ x ∈ A) := hA
        obtain ⟨hA1, hA2, hA3⟩ := Finset.mem_filter.mp hA'
        rw [Finset.mem_filter, mem_blayer]
        exact ⟨(Finset.mem_filter.mp hA1).2,
          Finset.union_subset hA2 (Finset.singleton_subset_iff.mpr hA3)⟩
      have hcard_le : (C0 ∪ {x}).card ≤ k := by
        rw [hCxcard]
        omega
      calc (T x).card ≤ ((blayer n k).filter (fun A => C0 ∪ {x} ⊆ A)).card :=
            Finset.card_le_card hsub2
        _ = (n - (C0 ∪ {x}).card).choose (k - (C0 ∪ {x}).card) :=
            card_supersets n k (C0 ∪ {x}) hcard_le
        _ = (n - k + r - 1).choose (r - 1) := by
            rw [hCxcard]
            have h1 : n - (k - r + 1) = n - k + r - 1 := by omega
            have h2 : k - (k - r + 1) = r - 1 := by omega
            rw [h1, h2]
    have hcover : S ⊆ insert A0 ((A0 \ C0).biUnion T) := by
      intro A hA
      by_cases hAA0 : A = A0
      · exact Finset.mem_insert.mpr (Or.inl hAA0)
      · obtain ⟨x, hx1, hx2⟩ := hkey A hA hAA0
        refine Finset.mem_insert.mpr (Or.inr ?_)
        refine Finset.mem_biUnion.mpr ⟨x, hx1, ?_⟩
        have hAf' : A ∈ f.filter (fun A => A.card = k) :=
          Finset.mem_filter.mpr ⟨(hSmem A hA).1, (hSmem A hA).2.1⟩
        exact Finset.mem_filter.mpr ⟨hAf', (hSmem A hA).2.2.1, hx2⟩
    have hcard : ((A0 \ C0).biUnion T).card ≤ r * ((n - k + r - 1).choose (r - 1)) := by
      have hAcardr : (A0 \ C0).card = r := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA0sub, hA0card, hC0]
        omega
      calc ((A0 \ C0).biUnion T).card ≤ ∑ x ∈ A0 \ C0, (T x).card := Finset.card_biUnion_le
        _ ≤ ∑ x ∈ A0 \ C0, ((n - k + r - 1).choose (r - 1)) :=
            Finset.sum_le_sum fun x hx => hTx x hx
        _ = (A0 \ C0).card * ((n - k + r - 1).choose (r - 1)) :=
            Finset.sum_const_nat (fun x _ => rfl)
        _ = r * ((n - k + r - 1).choose (r - 1)) := by rw [hAcardr]
    calc S.card ≤ (insert A0 ((A0 \ C0).biUnion T)).card := Finset.card_le_card hcover
      _ ≤ ((A0 \ C0).biUnion T).card + 1 := Finset.card_insert_le A0 _
      _ ≤ r * ((n - k + r - 1).choose (r - 1)) + 1 := by omega
      _ = 1 + r * ((n - k + r - 1).choose (r - 1)) := by omega

lemma filter_layer_eq (n r k : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (hA : A.card = k) : (laySet n r k f A) = npivK n r k f A := by
  classical
  ext C
  constructor
  · intro hC
    have hC' : C ∈ (blayer n (k - r)).filter (fun C => C ⊆ A ∧ ¬ IsPivot n r f A (A \ C)) := hC
    obtain ⟨hC1, hC2, hC3⟩ := Finset.mem_filter.mp hC'
    show C ∈ (A.powersetCard (k - r)).filter (fun C => ¬ IsPivot n r f A (A \ C))
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨hC2, mem_blayer.mp hC1⟩, hC3⟩
  · intro hC
    have hC' : C ∈ (A.powersetCard (k - r)).filter (fun C => ¬ IsPivot n r f A (A \ C)) := hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_filter.mp hC'
    obtain ⟨hCA, hc⟩ := Finset.mem_powersetCard.mp hC1
    show C ∈ (blayer n (k - r)).filter (fun C => C ⊆ A ∧ ¬ IsPivot n r f A (A \ C))
    exact Finset.mem_filter.mpr ⟨mem_blayer.mpr hc, hCA, hC2⟩

lemma double_count_pivot (n r k : ℕ) (f : Finset (Finset (Fin n))) :
    ∑ A ∈ f.filter (fun A => A.card = k), (laySet n r k f A).card
      = ∑ C ∈ blayer n (k - r), (degSet n r k f C).card := by
  classical
  have h1 : ∀ A, A ∈ f.filter (fun A => A.card = k) →
      (laySet n r k f A).card
        = ∑ C ∈ blayer n (k - r), (if C ⊆ A ∧ ¬ IsPivot n r f A (A \ C) then 1 else 0) := by
    intro A hA
    show ((blayer n (k - r)).filter (fun C => C ⊆ A ∧ ¬ IsPivot n r f A (A \ C))).card = _
    rw [Finset.card_filter]
  have h2 : ∀ C, C ∈ blayer n (k - r) →
      (degSet n r k f C).card
        = ∑ A ∈ f.filter (fun A => A.card = k),
            (if C ⊆ A ∧ ¬ IsPivot n r f A (A \ C) then 1 else 0) := by
    intro C hC
    show ((f.filter (fun A => A.card = k)).filter
      (fun A => C ⊆ A ∧ ¬ IsPivot n r f A (A \ C))).card = _
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  exact Finset.sum_comm

lemma mul_choose_eq (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    r * m.choose r = m * (m - 1).choose (r - 1) := by
  have h1 : m.choose r = (m - 1).choose (r - 1) + (m - 1).choose r := by
    have h := Nat.choose_succ_succ (m - 1) (r - 1)
    simp only [Nat.succ_eq_add_one] at h
    rw [show m - 1 + 1 = m from by omega, show r - 1 + 1 = r from by omega] at h
    exact h
  have h2 : (m - 1).choose r * r = (m - 1).choose (r - 1) * (m - r) := by
    have h := Nat.choose_succ_right_eq (m - 1) (r - 1)
    rw [show r - 1 + 1 = r from by omega] at h
    rw [h]
    congr 1
    omega
  calc r * m.choose r = r * ((m - 1).choose (r - 1) + (m - 1).choose r) := by rw [h1]
    _ = r * (m - 1).choose (r - 1) + r * (m - 1).choose r := by ring
    _ = r * (m - 1).choose (r - 1) + (m - 1).choose (r - 1) * (m - r) := by rw [← h2]; ring
    _ = (m - 1).choose (r - 1) * (r + (m - r)) := by ring
    _ = (m - 1).choose (r - 1) * m := by rw [show r + (m - r) = m from by omega]
    _ = m * (m - 1).choose (r - 1) := by ring

lemma choose_mul_symm (n k r : ℕ) (hrk : r ≤ k) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ)
      = ((n.choose (k - r) : ℕ) : ℝ) * (((n - k + r).choose r : ℕ) : ℝ) := by
  have hcm := Nat.choose_mul (n := n) (k := k) (s := k - r) (by omega)
  rw [Nat.choose_symm hrk] at hcm
  rw [show k - (k - r) = r from by omega] at hcm
  rw [show n - (k - r) = n - k + r from by omega] at hcm
  have h := congrArg (fun t : ℕ => (t : ℝ)) hcm
  push_cast at h
  linarith [h]

lemma layer_bound (n r k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hr : 1 ≤ r) (hk : k ≤ n) (hrk : r ≤ k)
    (f : Finset (Finset (Fin n))) (hnf : ¬ HasFlexible n r γ f) :
    γ * ((k.choose r : ℕ) : ℝ) * (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ)
      ≤ ((n.choose (k - r) : ℕ) : ℝ)
          * (1 + (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ)) := by
  classical
  have hlow : γ * ((k.choose r : ℕ) : ℝ) * (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ)
      ≤ ∑ A ∈ f.filter (fun A => A.card = k), ((laySet n r k f A).card : ℝ) := by
    have h1 : ∀ A ∈ f.filter (fun A => A.card = k),
        γ * ((k.choose r : ℕ) : ℝ) ≤ ((laySet n r k f A).card : ℝ) := by
      intro A hA
      have hAcard : A.card = k := (Finset.mem_filter.mp hA).2
      have hlb := lower_bound_layer n r γ f A (Finset.mem_filter.mp hA).1 hnf
        (by rw [hAcard]; exact hrk)
      rw [hAcard] at hlb
      have hl2 : (laySet n r k f A) = (npivC n r f A) := by
        rw [filter_layer_eq n r k f A hAcard]
        rw [show k = A.card from hAcard.symm]
        rfl
      rw [hl2]
      exact hlb
    calc γ * ((k.choose r : ℕ) : ℝ) * (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ)
        = ∑ A ∈ f.filter (fun A => A.card = k), (γ * ((k.choose r : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum h1
  have hup : ∑ A ∈ f.filter (fun A => A.card = k), ((laySet n r k f A).card : ℝ)
      ≤ ((n.choose (k - r) : ℕ) : ℝ)
          * (1 + (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ)) := by
    have hdc : ∑ A ∈ f.filter (fun A => A.card = k), ((laySet n r k f A).card : ℝ)
        = ∑ C ∈ blayer n (k - r), ((degSet n r k f C).card : ℝ) := by
      have h := double_count_pivot n r k f
      have h2 := congrArg (fun t : ℕ => (t : ℝ)) h
      push_cast at h2
      exact h2
    rw [hdc]
    have hstep : ∀ C ∈ blayer n (k - r),
        ((degSet n r k f C).card : ℝ)
          ≤ 1 + (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ) := by
      intro C hC
      have hCcard : C.card = k - r := mem_blayer.mp hC
      have h := degree_le n r k hr hk hrk f C hCcard
      exact_mod_cast h
    calc ∑ C ∈ blayer n (k - r), ((degSet n r k f C).card : ℝ)
        ≤ ∑ _C ∈ blayer n (k - r),
            (1 + (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = ((blayer n (k - r)).card : ℝ)
            * (1 + (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [blayer_card]
  linarith

lemma lubell_layer_sum (n : ℕ) (f : Finset (Finset (Fin n))) :
    LubellMass n f = ∑ k ∈ Finset.range (n + 1),
      (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  classical
  have hpart : f = (Finset.range (n + 1)).biUnion (fun k => f.filter (fun A => A.card = k)) := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hA
      have h := Finset.card_le_univ A
      rw [Fintype.card_fin] at h
      exact ⟨A.card, by omega, hA, rfl⟩
    · rintro ⟨k, hk, hA, hc⟩
      exact hA
  have hpd : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k => f.filter (fun A => A.card = k)) := by
    intro i _ j _ hij
    change Disjoint (f.filter (fun A => A.card = i)) (f.filter (fun A => A.card = j))
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hij (by rw [← (Finset.mem_filter.mp hx).2, ← (Finset.mem_filter.mp hx').2])
  rw [LubellMass]
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hpd]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hconst : ∀ A ∈ f.filter (fun A => A.card = k),
      (1 : ℝ) / ((n.choose A.card : ℕ) : ℝ) = (1 : ℝ) / ((n.choose k : ℕ) : ℝ) := by
    intro A hA
    rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_inv]
  ring

lemma main_ineq (n r k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hr : 1 ≤ r) (hk : k ≤ n) (hrk : r ≤ k)
    (f : Finset (Finset (Fin n))) (hnf : ¬ HasFlexible n r γ f) :
    (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)
      ≤ 2 * (r : ℝ) ^ 2 / (γ * ((n - k + r : ℕ) : ℝ)) := by
  classical
  have hb := layer_bound n r k γ hγ0 hr hk hrk f hnf
  have hCkpos : (0:ℝ) < ((k.choose r : ℕ) : ℝ) := by
    have h : 0 < k.choose r := Nat.choose_pos hrk
    exact_mod_cast h
  have hCnpos : (0:ℝ) < ((n.choose k : ℕ) : ℝ) := by
    have h : 0 < n.choose k := Nat.choose_pos hk
    exact_mod_cast h
  have hmpos : (0:ℝ) < ((n - k + r : ℕ) : ℝ) := by
    have h : 0 < n - k + r := by omega
    exact_mod_cast h
  have hD1 : (1:ℝ) ≤ (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ) := by
    have h : 1 ≤ (n - k + r - 1).choose (r - 1) := Nat.choose_pos (by omega)
    exact_mod_cast h
  have hcastm : ((n - k + r : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + (r : ℝ) := by
    rw [show n - k + r = (n - k) + r from rfl, Nat.cast_add, Nat.cast_sub hk]
  have h1 : ((n.choose k : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ)
      = ((n.choose (k - r) : ℕ) : ℝ) * (((n - k + r).choose r : ℕ) : ℝ) :=
    choose_mul_symm n k r hrk hk
  have h2 : (r : ℝ) * (((n - k + r).choose r : ℕ) : ℝ)
      = ((n : ℝ) - (k : ℝ) + (r : ℝ)) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ) := by
    have h := mul_choose_eq (n - k + r) r hr (by omega)
    have hcast := congrArg (fun t : ℕ => (t : ℝ)) h
    push_cast at hcast
    rw [Nat.cast_sub hk] at hcast
    exact hcast
  have h2m : ((n - k + r : ℕ) : ℝ) = ((n : ℝ) - (k : ℝ) + (r : ℝ)) := hcastm
  have hstep1 : γ * ((k.choose r : ℕ) : ℝ) * (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ)
      ≤ ((n.choose (k - r) : ℕ) : ℝ)
          * (2 * (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ)) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h2' : 1 + (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ)
        ≤ 2 * (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ) := by
      have hDm : (1 : ℝ) ≤ (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ) := by
        nlinarith [hr1, hD1]
      nlinarith [hDm]
    have h3 : (0:ℝ) ≤ ((n.choose (k - r) : ℕ) : ℝ) := by positivity
    nlinarith [hb, h2', h3]
  have hstep2 : γ * ((k.choose r : ℕ) : ℝ) * (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ)
        * ((n - k + r : ℕ) : ℝ)
      ≤ 2 * (r : ℝ) ^ 2 * ((n.choose k : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ) := by
    have hm0 : (0:ℝ) ≤ ((n - k + r : ℕ) : ℝ) := le_of_lt hmpos
    have h := mul_le_mul_of_nonneg_right hstep1 hm0
    have heq : ((n.choose (k - r) : ℕ) : ℝ)
          * (2 * (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ))
          * ((n - k + r : ℕ) : ℝ)
        = 2 * (r : ℝ) ^ 2 * ((n.choose k : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ) := by
      have hDm : ((n - k + r : ℕ) : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ)
          = (r : ℝ) * (((n - k + r).choose r : ℕ) : ℝ) := by
        rw [h2m]
        linarith [h2]
      calc ((n.choose (k - r) : ℕ) : ℝ)
            * (2 * (r : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ))
            * ((n - k + r : ℕ) : ℝ)
          = 2 * (r : ℝ) * (((n.choose (k - r) : ℕ) : ℝ)
              * (((n - k + r : ℕ) : ℝ) * (((n - k + r - 1).choose (r - 1) : ℕ) : ℝ))) := by ring
        _ = 2 * (r : ℝ) * (((n.choose (k - r) : ℕ) : ℝ)
              * ((r : ℝ) * (((n - k + r).choose r : ℕ) : ℝ))) := by rw [hDm]
        _ = 2 * (r : ℝ) ^ 2 * ((((n.choose (k - r) : ℕ) : ℝ)
              * (((n - k + r).choose r : ℕ) : ℝ))) := by ring
        _ = 2 * (r : ℝ) ^ 2 * ((((n.choose k : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ))) := by rw [← h1]
        _ = 2 * (r : ℝ) ^ 2 * ((n.choose k : ℕ) : ℝ) * ((k.choose r : ℕ) : ℝ) := by ring
    rw [heq] at h
    exact h
  have hfin : γ * ((n - k + r : ℕ) : ℝ)
      * (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ)
      ≤ 2 * (r : ℝ) ^ 2 * ((n.choose k : ℕ) : ℝ) := by nlinarith [hstep2, hCkpos]
  have hCn : ((n.choose k : ℕ) : ℝ) ≠ 0 := ne_of_gt hCnpos
  have hgm : (γ * ((n - k + r : ℕ) : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  field_simp
  nlinarith [hfin]
/-- Lemma 3.2: no (gamma,r)-flexible set and no set larger than n/2 forces l(f) <= r + 2r^2/gamma. -/
def claim_5 : Prop :=
  ∀ (n r : ℕ) (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ f : Finset (Finset (Fin n)),
    ¬ HasFlexible n r γ f → (∀ A ∈ f, A.card ≤ n / 2) →
      LubellMass n f ≤ (r : ℝ) + 2 * (r : ℝ) ^ 2 / γ

theorem prove_claim_5 : claim_5 := by
  classical
  intro n r γ hγ0 hγ1 f hnf hsize
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    have hempty : f = ∅ := by
      by_contra hne
      obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      refine hnf ⟨A, hA, ?_⟩
      have hpiv : 0 < pivotCount n 0 f A := by
        have hmem : ∅ ∈ (A.powersetCard 0).filter (fun X => IsPivot n 0 f A X) := by
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.empty_subset A, rfl⟩,
            ⟨A, rfl, Finset.empty_subset A, hA, ∅, rfl, by simp, by simp⟩⟩
        have hpos := Finset.card_pos.mpr ⟨∅, hmem⟩
        simpa [pivotCount] using hpos
      have hone : ((A.card.choose 0 : ℕ) : ℝ) = 1 := by simp
      rw [hone, mul_one]
      have h2 : (1 : ℝ) ≤ (pivotCount n 0 f A : ℝ) := by exact_mod_cast hpiv
      linarith
    rw [hempty]
    simp [LubellMass]
  · rw [lubell_layer_sum]
    have hstepA : ∑ k ∈ Finset.range (n + 1),
        (((f.filter (fun A => A.card = k)).card : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range (n + 1),
            (if (r ≤ k ∧ k ≤ n / 2)
              then 2 * (r : ℝ) ^ 2 / (γ * ((n - k + r : ℕ) : ℝ)) else 0) := by
      refine Finset.sum_le_sum fun k hk => ?_
      by_cases hc : r ≤ k ∧ k ≤ n / 2
      · rw [if_pos hc]
        exact main_ineq n r k γ hγ0 hr (by omega) hc.1 f hnf
      · rw [if_neg hc]
        have hzero : f.filter (fun A => A.card = k) = ∅ := by
          by_contra hne
          obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨hAf, hAc⟩ := Finset.mem_filter.mp hA
          rcases Nat.lt_or_ge k r with hlt | hge
          · refine hnf ⟨A, hAf, ?_⟩
            have hcz : A.card.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hcz]
            simp
          · have hgt : n / 2 < k := by omega
            have := hsize A hAf
            omega
        rw [hzero]
        simp
    have hstepB : ∑ k ∈ Finset.range (n + 1),
        (if (r ≤ k ∧ k ≤ n / 2)
          then 2 * (r : ℝ) ^ 2 / (γ * ((n - k + r : ℕ) : ℝ)) else 0)
        = ∑ k ∈ Finset.Icc r (n / 2),
            2 * (r : ℝ) ^ 2 / (γ * ((n - k + r : ℕ) : ℝ)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have hstepC : ∑ k ∈ Finset.Icc r (n / 2),
        2 * (r : ℝ) ^ 2 / (γ * ((n - k + r : ℕ) : ℝ)) ≤ 2 * (r : ℝ) ^ 2 / γ := by
      have hterm : ∀ k ∈ Finset.Icc r (n / 2),
          2 * (r : ℝ) ^ 2 / (γ * ((n - k + r : ℕ) : ℝ))
            ≤ 2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have h1 : ((n / 2 : ℕ) : ℝ) ≤ ((n - k + r : ℕ) : ℝ) := by
          have h : n / 2 ≤ n - k + r := by omega
          exact_mod_cast h
        have h2 : (0:ℝ) < ((n / 2 : ℕ) : ℝ) := by
          have h : 0 < n / 2 := by omega
          exact_mod_cast h
        have h3 : γ * ((n / 2 : ℕ) : ℝ) ≤ γ * ((n - k + r : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 hγ0.le
        have h4 : (0:ℝ) < γ * ((n / 2 : ℕ) : ℝ) := by positivity
        have h5 : (0:ℝ) ≤ 2 * (r : ℝ) ^ 2 := by positivity
        exact div_le_div_of_nonneg_left h5 h4 h3
      have hcount : ((Finset.Icc r (n / 2)).card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
        have h : (Finset.Icc r (n / 2)).card ≤ n / 2 := by
          have hsub : (Finset.Icc r (n / 2)).image (fun k => k - 1) ⊆ Finset.range (n / 2) := by
            intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_Icc] at hk
            rw [Finset.mem_range]
            omega
          have hinj : ((Finset.Icc r (n / 2)).image (fun k => k - 1)).card
              = (Finset.Icc r (n / 2)).card := by
            apply Finset.card_image_of_injOn
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
            simp only at hab
            omega
          calc
            (Finset.Icc r (n / 2)).card
                = ((Finset.Icc r (n / 2)).image (fun k => k - 1)).card := hinj.symm
            _ ≤ (Finset.range (n / 2)).card := Finset.card_le_card hsub
            _ = n / 2 := Finset.card_range _
        exact_mod_cast h
      have hterm0 : (0:ℝ) ≤ 2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ)) := by positivity
      have hA1 : ∑ k ∈ Finset.Icc r (n / 2),
            2 * (r : ℝ) ^ 2 / (γ * ((n - k + r : ℕ) : ℝ))
          ≤ ∑ _k ∈ Finset.Icc r (n / 2),
            2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
      have hA2 : ∑ _k ∈ Finset.Icc r (n / 2),
            2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ))
          = ((Finset.Icc r (n / 2)).card : ℝ)
              * (2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hA3 : ((Finset.Icc r (n / 2)).card : ℝ)
            * (2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ)))
          ≤ ((n / 2 : ℕ) : ℝ) * (2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hcount hterm0
      have hA4 : ((n / 2 : ℕ) : ℝ) * (2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ)))
          ≤ 2 * (r : ℝ) ^ 2 / γ := by
        rcases Nat.eq_zero_or_pos (n / 2) with h0 | hpos
        · rw [h0]
          simp only [Nat.cast_zero, zero_mul]
          positivity
        · have hs : ((n / 2 : ℕ) : ℝ) ≠ 0 := by
            have hp : (0:ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hpos
            exact ne_of_gt hp
          have hg : γ ≠ 0 := ne_of_gt hγ0
          have heq : ((n / 2 : ℕ) : ℝ) * (2 * (r : ℝ) ^ 2 / (γ * ((n / 2 : ℕ) : ℝ)))
              = 2 * (r : ℝ) ^ 2 / γ := by
            field_simp
          rw [heq]
      linarith [hA1, hA2, hA3, hA4]
    have hstepD : 2 * (r : ℝ) ^ 2 / γ ≤ (r : ℝ) + 2 * (r : ℝ) ^ 2 / γ := by
      have h : (0:ℝ) ≤ (r : ℝ) := by positivity
      linarith
    linarith [hstepA, hstepB, hstepC, hstepD]

def ContainsInduced (n : ℕ) (f : Finset (Finset (Fin n))) (P : Type) [PartialOrder P] : Prop :=
  ∃ φ : P → Finset (Fin n), (∀ x, φ x ∈ f) ∧ Function.Injective φ ∧
    ∀ x y : P, φ x ⊆ φ y ↔ x ≤ y

/-- B is a witness for X being an r-pivot of A in the family f. -/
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

def badSet (n m : ℕ) (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ m ∧ S ∉ U)

lemma mem_badSet {n m : ℕ} {U : Finset (Finset (Fin n))} {S : Finset (Fin n)} :
    S ∈ badSet n m U ↔ S.card ≤ m ∧ S ∉ U := by
  simp [badSet]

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

noncomputable def intervalMass (n : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℝ :=
  ∑ F ∈ f.filter (fun F => F ⊆ A), (1 : ℝ) / ((A.card.choose F.card : ℕ) : ℝ)

noncomputable def upperMass (n : ℕ) (f : Finset (Finset (Fin n))) (B : Finset (Fin n)) : ℝ :=
  ∑ F ∈ f.filter (fun F => B ⊆ F), (1 : ℝ) / (((n - B.card).choose (F.card - B.card) : ℕ) : ℝ)

/-- 引理 4.1 的作者本意：族非空时，存在 A、B 使两个区间 Lubell 质量都不小于全族的 Lubell 质量。
原文的随机极大链证明实际建立的正是这一条（印刷版没有 f ≠ ∅，见 claim_8）。 -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (f : Finset (Finset (Fin n))), f.Nonempty →
    ∃ A ∈ f, ∃ B ∈ f, LubellMass n f ≤ intervalMass n f A ∧ LubellMass n f ≤ upperMass n f B

/-- 引理 4.1 照印刷版：原文没有 f 非空的前提，空族就是反例。 -/
def claim_8 : Prop :=
  ∀ (n : ℕ) (f : Finset (Finset (Fin n))),
    ∃ A ∈ f, ∃ B ∈ f, LubellMass n f ≤ intervalMass n f A ∧ LubellMass n f ≤ upperMass n f B

/-! ## Theorem 1.3 : the main theorem -/

def claim_6 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P], ∃ c : ℝ,
    ∀ (n : ℕ) (f : Finset (Finset (Fin n))), ¬ ContainsInduced n f P → LubellMass n f ≤ c

/-! ## Lemma 5.2 : hypergeometric concentration -/

def claim_7 : Prop :=
  ∀ (ε : ℝ) (r : ℕ), 0 < ε → ε ≤ 1 → ∃ (c η : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < η ∧
    ∀ (n m : ℕ) (T : Finset (Finset (Fin n))),
      m₀ ≤ m → m ≤ n → (∀ S ∈ T, S.card = r) →
      ((T.card : ℝ) ≤ η * ((n.choose r : ℕ) : ℝ)) →
      ((((blayer n m).filter (fun X => ε * ((m.choose r : ℕ) : ℝ) < ((X.powersetCard r ∩ T).card : ℝ))).card : ℝ)
        ≤ Real.exp (-(c * (m : ℝ))) * ((n.choose m : ℕ) : ℝ))


/-! Claim 4 (Lemma 4.1 of arXiv:1506.07056): the centred Lubell mass.

Step (i): for a permutation σ of Fin n, let pref σ k be the set of its first k values
(positions i with i.val < k).  Then #{σ : pref σ k = F} = k! (n-k)!.  We show that all
such fibres have the same size (by gluing a permutation carrying F onto F') and sum the
identity ∑_F #{σ : pref σ k = F} = n!.  -/

/-- The initial segment of positions {i : Fin n | i.val < k}. -/
def initSeg (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < k)

lemma initSeg_card {n k : ℕ} (hk : k ≤ n) : (initSeg n k).card = k := by
  have h : initSeg n k = (Finset.univ : Finset (Fin k)).image (Fin.castLE hk) := by
    ext i
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact j.2
  rw [h, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- The set of the first k values of a permutation. -/
def pref {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (initSeg n k).image σ

lemma pref_card {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k ≤ n) : (pref σ k).card = k := by
  rw [pref, Finset.card_image_of_injective _ σ.injective, initSeg_card hk]

lemma pref_mul {n k : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    pref (τ * σ) k = (pref σ k).image τ := by
  have hfun : (⇑(τ * σ) : Fin n → Fin n) = (⇑τ ∘ ⇑σ) := by
    funext x
    exact Equiv.Perm.mul_apply τ σ x
  unfold pref
  rw [hfun, Finset.image_image]

/-- The permutations whose first k values form F. -/
noncomputable def fib (n k : ℕ) (F : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun σ => pref σ k = F)

lemma mem_fib {n k : ℕ} {F : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ fib n k F ↔ pref σ k = F := by
  classical
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The fibres of σ ↦ pref σ k partition the symmetric group. -/
lemma sum_fib_card (n k : ℕ) (hk : k ≤ n) :
    ∑ F ∈ blayer n k, (fib n k F).card = n.factorial := by
  classical
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), pref σ k ∈ blayer n k := by
    intro σ _
    exact mem_blayer.mpr (pref_card σ hk)
  have h := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : Equiv.Perm (Fin n) => (1 : ℕ))
  have h' : ∑ F ∈ blayer n k, (fib n k F).card
      = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (1 : ℕ) := by
    rw [← h]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.card_eq_sum_ones]
    rfl
  have hcard : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (1 : ℕ) = n.factorial := by
    rw [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact h'.trans hcard

/-- Gluing: two k-subsets are related by a permutation. -/
theorem exists_perm_image (n : ℕ) {F F' : Finset (Fin n)} (h : F.card = F'.card) :
    ∃ τ : Equiv.Perm (Fin n), F.image τ = F' := by
  classical
  have hc1 : Fintype.card ↥F = Fintype.card ↥F' := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  let e1 : ↥F ≃ ↥F' := Fintype.equivOfCardEq hc1
  have hc2 : Fintype.card {a : Fin n // ¬ a ∈ F} = Fintype.card {a : Fin n // ¬ a ∈ F'} := by
    rw [Fintype.card_subtype_compl (fun a : Fin n => a ∈ F),
      Fintype.card_subtype_compl (fun a : Fin n => a ∈ F'), Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fin, h]
  let e2 : {a : Fin n // ¬ a ∈ F} ≃ {a : Fin n // ¬ a ∈ F'} := Fintype.equivOfCardEq hc2
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun x : Fin n => x ∈ F)).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun x : Fin n => x ∈ F')))
  refine ⟨τ, ?_⟩
  have hτ : ∀ (x : Fin n) (hx : x ∈ F), τ x = ((e1 ⟨x, hx⟩ : ↥F') : Fin n) := by
    intro x hx
    have h1 : (Equiv.sumCompl (fun y : Fin n => y ∈ F)).symm x
        = Sum.inl (⟨x, hx⟩ : ↥F) := by
      rw [Equiv.symm_apply_eq]
      show x = (Equiv.sumCompl (fun y : Fin n => y ∈ F)) (Sum.inl (⟨x, hx⟩ : ↥F))
      rw [Equiv.sumCompl_apply_inl]
    show (Equiv.sumCompl (fun y : Fin n => y ∈ F')) ((Equiv.sumCongr e1 e2)
      ((Equiv.sumCompl (fun y : Fin n => y ∈ F)).symm x)) = _
    rw [h1]
    rfl
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy, hτ x hx]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    obtain ⟨z, hz⟩ := e1.surjective ⟨y, hy⟩
    refine Finset.mem_image.mpr ⟨z.1, z.2, ?_⟩
    rw [hτ z.1 z.2]
    exact congrArg Subtype.val hz

/-- All the fibres have the same size. -/
lemma fib_card_eq (n k : ℕ) (F F' : Finset (Fin n)) (hF : F.card = k) (hF' : F'.card = k) :
    (fib n k F).card = (fib n k F').card := by
  classical
  have hcard : F.card = F'.card := by rw [hF, hF']
  obtain ⟨τ, hτ⟩ := exists_perm_image n (F := F) (F' := F') hcard
  have hinv : F'.image (τ⁻¹ : Equiv.Perm (Fin n)) = F := by
    rw [← hτ, Finset.image_image]
    have hid : (⇑(τ⁻¹ : Equiv.Perm (Fin n)) ∘ ⇑τ) = id := by
      funext x
      exact Equiv.symm_apply_apply τ x
    rw [hid]
    simp
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_fib] at hσ ⊢
    rw [pref_mul, hσ, hτ]
  · intro σ1 h1 σ2 h2 heq
    exact mul_left_cancel heq
  · intro σ' hσ'
    refine ⟨τ⁻¹ * σ', ?_, ?_⟩
    · rw [mem_fib] at hσ' ⊢
      rw [pref_mul, hσ', hinv]
    · show τ * (τ⁻¹ * σ') = σ'
      rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Step (i): the fibre size is k! (n-k)!. -/
theorem fib_card_factorial (n k : ℕ) (hk : k ≤ n) (F : Finset (Fin n)) (hF : F.card = k) :
    (fib n k F).card = k.factorial * (n - k).factorial := by
  classical
  have hCpos : 0 < n.choose k := Nat.choose_pos hk
  have hFmem : F ∈ blayer n k := mem_blayer.mpr hF
  have hsum : ∑ F' ∈ blayer n k, (fib n k F').card = n.factorial := sum_fib_card n k hk
  have hall : ∀ F' ∈ blayer n k, (fib n k F').card = (fib n k F).card := by
    intro F' hF'
    exact fib_card_eq n k F' F (mem_blayer.mp hF') hF
  have hconst : ∑ F' ∈ blayer n k, (fib n k F).card = n.factorial := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun F' hF' => (hall F' hF').symm
  rw [Finset.sum_const, smul_eq_mul, blayer_card] at hconst
  have hfac : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
    rw [← Nat.mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hk
  exact Nat.eq_of_mul_eq_mul_left hCpos (hconst.trans hfac.symm)

/-- A permutation fixing the complement of A pointwise and carrying E onto E'
(for E, E' ⊆ A of the same size). -/
theorem exists_perm_fixing (n : ℕ) {A E E' : Finset (Fin n)} (hE : E ⊆ A) (hE' : E' ⊆ A)
    (hcard : E.card = E'.card) :
    ∃ τ : Equiv.Perm (Fin n), (∀ x, x ∉ A → τ x = x) ∧ E.image τ = E' := by
  classical
  have hEc : Fintype.card ↥E = Fintype.card ↥E' := by
    rw [Fintype.card_coe, Fintype.card_coe, hcard]
  let e1 : ↥E ≃ ↥E' := Fintype.equivOfCardEq hEc
  have h2 : (A \ E).card = (A \ E').card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hE,
      Finset.inter_eq_left.mpr hE', hcard]
  let e2 : ↥(A \ E) ≃ ↥(A \ E') :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h2])
  let g : Fin n → Fin n := fun x =>
    if hx : x ∈ A then
      if hxe : x ∈ E then ((e1 ⟨x, hxe⟩ : ↥E') : Fin n)
      else ((e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxe⟩⟩ : ↥(A \ E')) : Fin n)
    else x
  have hgE : ∀ (x : Fin n) (hx : x ∈ E), g x = ((e1 ⟨x, hx⟩ : ↥E') : Fin n) := by
    intro x hx
    simp only [g, dif_pos (hE hx), dif_pos hx]
  have hgA : ∀ (x : Fin n) (hx : x ∈ A) (hxe : x ∉ E), g x =
      ((e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxe⟩⟩ : ↥(A \ E')) : Fin n) := by
    intro x hx hxe
    simp only [g, dif_pos hx, dif_neg hxe]
  have hgOut : ∀ x : Fin n, x ∉ A → g x = x := by
    intro x hx
    simp only [g, dif_neg hx]
  have hsurj : Function.Surjective g := by
    intro y
    by_cases hyA : y ∈ A
    · by_cases hyE : y ∈ E'
      · obtain ⟨z, hz⟩ := e1.surjective ⟨y, hyE⟩
        exact ⟨z.1, by rw [hgE z.1 z.2]; exact congrArg Subtype.val hz⟩
      · obtain ⟨z, hz⟩ := e2.surjective ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyE⟩⟩
        refine ⟨z.1, ?_⟩
        rw [hgA z.1 (Finset.mem_sdiff.mp z.2).1 (Finset.mem_sdiff.mp z.2).2]
        exact congrArg Subtype.val hz
    · exact ⟨y, hgOut y hyA⟩
  have hinj : Function.Injective g := Finite.injective_iff_surjective.mpr hsurj
  have hbij : Function.Bijective g := ⟨hinj, hsurj⟩
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g hbij
  have hτg : ∀ x, τ x = g x := fun x => rfl
  refine ⟨τ, ?_, ?_⟩
  · intro x hx
    rw [hτg, hgOut x hx]
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      rw [hτg] at hxy
      rw [← hxy, hgE x hx]
      exact (e1 ⟨x, hx⟩).2
    · intro hy
      obtain ⟨z, hz⟩ := e1.surjective ⟨y, hy⟩
      refine Finset.mem_image.mpr ⟨z.1, z.2, ?_⟩
      rw [hτg, hgE z.1 z.2]
      exact congrArg Subtype.val hz

/-- Monotonicity of prefixes. -/
lemma pref_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) {k l : ℕ} (h : k ≤ l) : pref σ k ⊆ pref σ l := by
  intro x hx
  rw [pref] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by have := (Finset.mem_filter.mp hy).2; omega⟩, rfl⟩

/-- A is the largest f-element on the chain of σ: A is on the chain, lies in f, and no
f-element strictly containing A is on the chain. -/
noncomputable def maxSet (n : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact (fib n A.card A).filter
    (fun σ => A ∈ f ∧ ∀ B ∈ f, A ⊆ B → A ≠ B → pref σ B.card ≠ B)

lemma mem_maxSet {n : ℕ} {f : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ maxSet n f A ↔
      pref σ A.card = A ∧ (A ∈ f ∧ ∀ B ∈ f, A ⊆ B → A ≠ B → pref σ B.card ≠ B) := by
  classical
  simp only [maxSet, Finset.mem_filter, mem_fib]

/-- maxSet A is invariant under permutations fixing Aᶜ and preserving A. -/
lemma maxSet_perm {n : ℕ} {f : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    {τ : Equiv.Perm (Fin n)} (hfix : ∀ x, x ∉ A → τ x = x) (hA : A.image τ = A)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ maxSet n f A) : (τ * σ) ∈ maxSet n f A := by
  classical
  rw [mem_maxSet] at hσ ⊢
  obtain ⟨h1, h2, h3⟩ := hσ
  have hinv2 : ⇑(τ⁻¹ : Equiv.Perm (Fin n)) ∘ ⇑τ = id := by
    funext x
    exact Equiv.symm_apply_apply τ x
  have hBfix : ∀ B, A ⊆ B → B.image τ = B := by
    intro B hAB
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      by_cases hxA : x ∈ A
      · have hmem : τ x ∈ A := by
          rw [← hA]
          exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
        exact hAB hmem
      · rw [hfix x hxA]
        exact hx
    · intro hy
      by_cases hyA : y ∈ A
      · rw [← hA] at hyA
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hyA
        exact Finset.mem_image.mpr ⟨x, hAB hx, hxy⟩
      · exact Finset.mem_image.mpr ⟨y, hy, hfix y hyA⟩
  refine ⟨?_, h2, ?_⟩
  · rw [pref_mul, h1, hA]
  · intro B hB hAB hne hpref
    rw [pref_mul] at hpref
    have hBfix := hBfix B hAB
    have hpeq : pref σ B.card = B := by
      have h := congrArg (fun S : Finset (Fin n) => S.image (τ⁻¹ : Equiv.Perm (Fin n))) hpref
      rw [Finset.image_image] at h
      rw [hinv2] at h
      simp only [Finset.image_id] at h
      have hB2 : B.image (τ⁻¹ : Equiv.Perm (Fin n)) = B := by
        have hh := congrArg (fun S : Finset (Fin n) => S.image (τ⁻¹ : Equiv.Perm (Fin n))) hBfix
        rw [Finset.image_image, hinv2] at hh
        simp only [Finset.image_id] at hh
        exact hh.symm
      rw [h, hB2]
    exact h3 B hB hAB hne hpeq

/-- Every permutation whose chain meets f has a largest f-element. -/
lemma exists_max (n : ℕ) (f : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (h : ∃ F ∈ f, pref σ F.card = F) : ∃ A, σ ∈ maxSet n f A := by
  classical
  obtain ⟨F₀, hF₀⟩ := h
  have hne : (f.filter (fun F => pref σ F.card = F)).Nonempty :=
    ⟨F₀, Finset.mem_filter.mpr hF₀⟩
  obtain ⟨A, hA, hAmax⟩ := Finset.exists_max_image _ (fun F => F.card) hne
  obtain ⟨hAf, hApref⟩ := Finset.mem_filter.mp hA
  refine ⟨A, ?_⟩
  rw [mem_maxSet]
  refine ⟨hApref, hAf, ?_⟩
  intro B hB hAB hne' hBpref
  have hBmem : B ∈ f.filter (fun F => pref σ F.card = F) := Finset.mem_filter.mpr ⟨hB, hBpref⟩
  have hle : B.card ≤ A.card := hAmax B hBmem
  have hsub : B ⊆ A := by
    rw [← hBpref, ← hApref]
    exact pref_mono σ hle
  exact hne' (le_antisymm hAB hsub)

/-- Two different sets give disjoint maxSets. -/
lemma maxSet_disjoint {n : ℕ} {f : Finset (Finset (Fin n))} {A A' : Finset (Fin n)}
    (h : A ≠ A') : Disjoint (maxSet n f A) (maxSet n f A') := by
  rw [Finset.disjoint_left]
  intro σ h1 h2
  rw [mem_maxSet] at h1 h2
  apply h
  rcases le_total A.card A'.card with hle | hle
  · have hsub : A ⊆ A' := by
      rw [← h1.1, ← h2.1]
      exact pref_mono σ hle
    exact absurd h2.1 (h1.2.2 A' h2.2.1 hsub h)
  · have hsub : A' ⊆ A := by
      rw [← h2.1, ← h1.1]
      exact pref_mono σ hle
    exact absurd h1.1 (h2.2.2 A h1.2.1 hsub (Ne.symm h))

/-- (iii): inside maxSet A, the fibre over F has N_A / C(|A|,|F|) elements. -/
lemma maxSet_fibre_card (n : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) (hA : A ∈ f)
    (F : Finset (Fin n)) (hFA : F ⊆ A) :
    (maxSet n f A ∩ fib n F.card F).card * (A.card.choose F.card) = (maxSet n f A).card := by
  classical
  have hFcard : F.card ≤ A.card := Finset.card_le_card hFA
  have hsub : ∀ σ ∈ maxSet n f A, pref σ F.card ⊆ A := by
    intro σ hσ
    rw [mem_maxSet] at hσ
    calc pref σ F.card ⊆ pref σ A.card := pref_mono σ hFcard
      _ = A := hσ.1
  have hunion : maxSet n f A = (A.powersetCard F.card).biUnion
      (fun E => maxSet n f A ∩ fib n F.card E) := by
    ext σ
    constructor
    · intro hσ
      refine Finset.mem_biUnion.mpr ⟨pref σ F.card, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨hsub σ hσ, ?_⟩
        have h2 : A.card ≤ n := by simpa using Finset.card_le_univ A
        exact pref_card σ (by omega)
      · exact Finset.mem_inter.mpr ⟨hσ, by rw [mem_fib]⟩
    · intro hσ
      obtain ⟨E, -, hE⟩ := Finset.mem_biUnion.mp hσ
      exact (Finset.mem_inter.mp hE).1
  have hdisj : ∀ E ∈ A.powersetCard F.card, ∀ E' ∈ A.powersetCard F.card, E ≠ E' →
      Disjoint (maxSet n f A ∩ fib n F.card E) (maxSet n f A ∩ fib n F.card E') := by
    intro E _ E' _ hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [Finset.mem_inter] at h1 h2
    rw [mem_fib] at h1 h2
    exact hne (by rw [← h1.2, ← h2.2])
  have hsum : ∑ E ∈ A.powersetCard F.card, (maxSet n f A ∩ fib n F.card E).card
      = (maxSet n f A).card := by
    conv_rhs => rw [hunion]
    rw [Finset.card_biUnion hdisj]
  have hconst : ∀ E ∈ A.powersetCard F.card,
      (maxSet n f A ∩ fib n F.card E).card = (maxSet n f A ∩ fib n F.card F).card := by
    intro E hE
    obtain ⟨hEA, hEcard⟩ := Finset.mem_powersetCard.mp hE
    obtain ⟨τ, hτfix, hτE⟩ := exists_perm_fixing n hEA hFA hEcard
    have hinv2 : ∀ x : Fin n, (τ⁻¹ : Equiv.Perm (Fin n)) (τ x) = x := fun x =>
      Equiv.symm_apply_apply τ x
    have hτA : A.image τ = A := by
      have h1 : A.image τ ⊆ A := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_contra hcon
        have hh : τ (τ x) = τ x := hτfix (τ x) hcon
        have h2 : τ x = x := τ.injective hh
        exact hcon (h2.symm ▸ hx)
      refine Finset.Subset.antisymm h1 ?_
      intro x hx
      have hx' : τ⁻¹ x ∈ A := by
        by_contra h
        have hh : τ⁻¹ x = x :=
          (hτfix (τ⁻¹ x) h).symm.trans (Equiv.apply_symm_apply τ x)
        have hx2 : τ⁻¹ x ∈ A := by rw [hh]; exact hx
        exact h hx2
      exact Finset.mem_image.mpr ⟨τ⁻¹ x, hx', Equiv.apply_symm_apply τ x⟩
    have hτinv_fix : ∀ x, x ∉ A → (τ⁻¹ : Equiv.Perm (Fin n)) x = x := by
      intro x hx
      calc (τ⁻¹ : Equiv.Perm (Fin n)) x = τ⁻¹ (τ x) := by rw [hτfix x hx]
        _ = x := Equiv.symm_apply_apply τ x
    have hτinvA : A.image (τ⁻¹ : Equiv.Perm (Fin n)) = A := by
      rw [← hτA, Finset.image_image]
      have hcomp : ⇑(τ⁻¹ : Equiv.Perm (Fin n)) ∘ ⇑τ = id := by
        funext x
        exact hinv2 x
      rw [hcomp]
      simp only [Finset.image_id]
      exact hτA.symm
    have hfinv : F.image (τ⁻¹ : Equiv.Perm (Fin n)) = E := by
      rw [← hτE, Finset.image_image]
      have : ⇑(τ⁻¹ : Equiv.Perm (Fin n)) ∘ ⇑τ = id := by
        funext x
        exact hinv2 x
      rw [this]
      simp
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_inter] at hσ ⊢
      exact ⟨maxSet_perm hτfix hτA hσ.1,
        by rw [mem_fib] at hσ ⊢; rw [pref_mul, hσ.2, hτE]⟩
    · intro σ1 _ σ2 _ heq
      exact mul_left_cancel heq
    · intro σ' hσ'
      rw [Finset.mem_inter] at hσ'
      refine ⟨τ⁻¹ * σ', ?_, ?_⟩
      · rw [Finset.mem_inter]
        exact ⟨maxSet_perm hτinv_fix hτinvA hσ'.1,
          by rw [mem_fib] at hσ' ⊢; rw [pref_mul, hσ'.2, hfinv]⟩
      · show τ * (τ⁻¹ * σ') = σ'
        rw [← mul_assoc, mul_inv_cancel, one_mul]
  rw [← hsum, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Nat.mul_comm]


/-- Regrouping the fibres by their largest f-element. -/
theorem sum_fib_eq_sum_max (n : ℕ) (f : Finset (Finset (Fin n))) :
    ∑ F ∈ f, (fib n F.card F).card
      = ∑ A ∈ f, ∑ F ∈ f.filter (fun F => F ⊆ A), (maxSet n f A ∩ fib n F.card F).card := by
  classical
  have hstep : ∀ F ∈ f, (fib n F.card F).card
      = ∑ A ∈ f, (if F ⊆ A then (maxSet n f A ∩ fib n F.card F).card else 0) := by
    intro F hF
    have hdisj : ∀ A ∈ f.filter (fun A => F ⊆ A), ∀ A' ∈ f.filter (fun A => F ⊆ A), A ≠ A' →
        Disjoint (maxSet n f A ∩ fib n F.card F) (maxSet n f A' ∩ fib n F.card F) := by
      intro A _ A' _ hne
      exact (maxSet_disjoint hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion : fib n F.card F = (f.filter (fun A => F ⊆ A)).biUnion
        (fun A => maxSet n f A ∩ fib n F.card F) := by
      ext σ
      constructor
      · intro hσ
        rw [mem_fib] at hσ
        obtain ⟨A, hAmem⟩ := exists_max n f σ ⟨F, hF, hσ⟩
        have hA := mem_maxSet.mp hAmem
        have hFA : F ⊆ A := by
          rcases le_total F.card A.card with hc | hc
          · rw [← hσ, ← hA.1]
            exact pref_mono σ hc
          · have hsub : A ⊆ F := by
              rw [← hA.1, ← hσ]
              exact pref_mono σ hc
            by_cases hEq : A = F
            · rw [hEq]
            · exact absurd hσ (hA.2.2 F hF hsub hEq)
        exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA.2.1, hFA⟩,
          Finset.mem_inter.mpr ⟨hAmem, mem_fib.mpr hσ⟩⟩
      · intro hσ
        obtain ⟨A, -, hA⟩ := Finset.mem_biUnion.mp hσ
        exact (Finset.mem_inter.mp hA).2
    conv_lhs => rw [hunion]
    rw [Finset.card_biUnion hdisj, Finset.sum_filter]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_filter]

/-- The N_A sum is at most n!. -/
theorem sum_maxSet_le (n : ℕ) (f : Finset (Finset (Fin n))) :
    ∑ A ∈ f, (maxSet n f A).card ≤ n.factorial := by
  classical
  have hdisj : ∀ A ∈ f, ∀ A' ∈ f, A ≠ A' → Disjoint (maxSet n f A) (maxSet n f A') := by
    intro A _ A' _ hne
    exact maxSet_disjoint hne
  rw [← Finset.card_biUnion hdisj]
  calc (f.biUnion (fun A => maxSet n f A)).card
      ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- n! * l(f) is the total number of pairs (permutation, f-element on its chain). -/
theorem fact_mul_lubell (n : ℕ) (f : Finset (Finset (Fin n))) :
    (n.factorial : ℝ) * LubellMass n f = ∑ F ∈ f, ((fib n F.card F).card : ℝ) := by
  classical
  rw [LubellMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hk : F.card ≤ n := by simpa using Finset.card_le_univ F
  have hfac : (n.factorial : ℝ)
      = ((n.choose F.card : ℕ) : ℝ) * ((F.card.factorial : ℝ) * ((n - F.card).factorial : ℝ)) := by
    have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
    push_cast at h
    rw [← h]
    ring
  rw [fib_card_factorial n F.card hk F rfl]
  push_cast
  rw [hfac]
  have hCpos : (0:ℝ) < ((n.choose F.card : ℕ) : ℝ) := by
    have h : 0 < n.choose F.card := Nat.choose_pos hk
    exact_mod_cast h
  field_simp

/-- The Lubell mass is the N_A-weighted average of the centred masses. -/
theorem lubell_eq_weighted (n : ℕ) (f : Finset (Finset (Fin n))) :
    (n.factorial : ℝ) * LubellMass n f
      = ∑ A ∈ f, ((maxSet n f A).card : ℝ) * intervalMass n f A := by
  classical
  rw [fact_mul_lubell]
  have h2 : (∑ F ∈ f, ((fib n F.card F).card : ℝ))
      = ∑ A ∈ f, ∑ F ∈ f.filter (fun F => F ⊆ A),
          ((maxSet n f A ∩ fib n F.card F).card : ℝ) := by
    have h := congrArg (fun t : ℕ => (t : ℝ)) (sum_fib_eq_sum_max n f)
    push_cast at h
    exact h
  rw [h2]
  refine Finset.sum_congr rfl fun A hA => ?_
  show (∑ F ∈ f.filter (fun F => F ⊆ A), ((maxSet n f A ∩ fib n F.card F).card : ℝ))
      = ((maxSet n f A).card : ℝ)
        * ∑ F ∈ f.filter (fun F => F ⊆ A), (1 : ℝ) / ((A.card.choose F.card : ℕ) : ℝ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFA : F ⊆ A := (Finset.mem_filter.mp hF).2
  have hCpos : (0:ℝ) < ((A.card.choose F.card : ℕ) : ℝ) := by
    have h : 0 < A.card.choose F.card := Nat.choose_pos (Finset.card_le_card hFA)
    exact_mod_cast h
  have hprod : ((maxSet n f A ∩ fib n F.card F).card : ℝ) * ((A.card.choose F.card : ℕ) : ℝ)
      = ((maxSet n f A).card : ℝ) := by
    have h := congrArg (fun t : ℕ => (t : ℝ)) (maxSet_fibre_card n f A hA F hFA)
    push_cast at h
    linarith [h]
  have hc : ((maxSet n f A ∩ fib n F.card F).card : ℝ)
      = ((maxSet n f A).card : ℝ) / ((A.card.choose F.card : ℕ) : ℝ) := by
    rw [eq_div_iff hCpos.ne']
    linarith [hprod]
  rw [hc, div_eq_mul_inv, one_div]

/-- Lemma 4.1, first half: some A ∈ f has centred mass at least l(f). -/
theorem lubell_le_interval (n : ℕ) (f : Finset (Finset (Fin n))) (hf : f.Nonempty) :
    ∃ A ∈ f, LubellMass n f ≤ intervalMass n f A := by
  classical
  obtain ⟨A₀, hA₀, hmax⟩ := Finset.exists_max_image f (fun A => intervalMass n f A) hf
  refine ⟨A₀, hA₀, ?_⟩
  have hN : (∑ A ∈ f, ((maxSet n f A).card : ℝ)) ≤ (n.factorial : ℝ) := by
    exact_mod_cast sum_maxSet_le n f
  have hnn : ∀ A ∈ f, (0:ℝ) ≤ ((maxSet n f A).card : ℝ) := fun A _ => by positivity
  have hvnn : (0:ℝ) ≤ intervalMass n f A₀ := by
    show (0:ℝ) ≤ ∑ F ∈ f.filter (fun F => F ⊆ A₀), (1 : ℝ) / ((A₀.card.choose F.card : ℕ) : ℝ)
    positivity
  have h1 : ∑ A ∈ f, ((maxSet n f A).card : ℝ) * intervalMass n f A
      ≤ ∑ A ∈ f, ((maxSet n f A).card : ℝ) * intervalMass n f A₀ := by
    refine Finset.sum_le_sum fun A hA => ?_
    exact mul_le_mul_of_nonneg_left (hmax A hA) (hnn A hA)
  have h2 : ∑ A ∈ f, ((maxSet n f A).card : ℝ) * intervalMass n f A₀
      = (∑ A ∈ f, ((maxSet n f A).card : ℝ)) * intervalMass n f A₀ := by
    rw [Finset.sum_mul]
  have h3 : (∑ A ∈ f, ((maxSet n f A).card : ℝ)) * intervalMass n f A₀
      ≤ (n.factorial : ℝ) * intervalMass n f A₀ :=
    mul_le_mul_of_nonneg_right hN hvnn
  have hkey := lubell_eq_weighted n f
  have hnpos : (0:ℝ) < (n.factorial : ℝ) := by positivity
  nlinarith [hkey, h1, h2, h3, hnpos]

/-- Complementing a family preserves its Lubell mass. -/
theorem lubell_compl (n : ℕ) (f : Finset (Finset (Fin n))) :
    LubellMass n (f.image (fun F => (Fᶜ : Finset (Fin n)))) = LubellMass n f := by
  classical
  have hinj : ∀ F ∈ f, ∀ F' ∈ f, (Fᶜ : Finset (Fin n)) = F'ᶜ → F = F' := by
    intro F _ F' _ h
    have h3 : (Fᶜ : Finset (Fin n))ᶜ = (F'ᶜ : Finset (Fin n))ᶜ := by rw [h]
    simpa using h3
  rw [LubellMass, LubellMass, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hk : F.card ≤ n := by simpa using Finset.card_le_univ F
  rw [Finset.card_compl, Fintype.card_fin, Nat.choose_symm hk]

/-- Complementing turns the upper centred mass into the lower one. -/
theorem interval_compl (n : ℕ) (f : Finset (Finset (Fin n))) (B : Finset (Fin n)) :
    intervalMass n (f.image (fun F => (Fᶜ : Finset (Fin n)))) (Bᶜ) = upperMass n f B := by
  classical
  have hfil : (f.image (fun F => (Fᶜ : Finset (Fin n)))).filter (fun G => G ⊆ Bᶜ)
      = (f.filter (fun F => B ⊆ F)).image (fun F => (Fᶜ : Finset (Fin n))) := by
    ext G
    constructor
    · intro hG
      obtain ⟨hG1, hG2⟩ := Finset.mem_filter.mp hG
      obtain ⟨G', hG', rfl⟩ := Finset.mem_image.mp hG1
      refine Finset.mem_image.mpr ⟨G', ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨hG', by rwa [Finset.compl_subset_compl] at hG2⟩
    · intro hG
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨hF1, hF2⟩ := Finset.mem_filter.mp hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨F, hF1, rfl⟩,
        by rwa [Finset.compl_subset_compl]⟩
  have hinj : ∀ F ∈ f.filter (fun F => B ⊆ F),
      ∀ F' ∈ f.filter (fun F => B ⊆ F), (Fᶜ : Finset (Fin n)) = F'ᶜ → F = F' := by
    intro F _ F' _ h
    have h3 : (Fᶜ : Finset (Fin n))ᶜ = (F'ᶜ : Finset (Fin n))ᶜ := by rw [h]
    simpa using h3
  simp only [intervalMass, upperMass]
  rw [hfil, Finset.sum_image hinj]
  refine Finset.sum_congr rfl ?_
  intro F hF
  rw [Finset.mem_filter] at hF
  obtain ⟨-, hBF⟩ := hF
  have hBc : (Bᶜ : Finset (Fin n)).card = n - B.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hFc : (Fᶜ : Finset (Fin n)).card = n - F.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [hBc, hFc]
  have hle : B.card ≤ F.card := Finset.card_le_card hBF
  have hFn : F.card ≤ n := by simpa using Finset.card_le_univ F
  have e : n - F.card = (n - B.card) - (F.card - B.card) := by omega
  rw [e, Nat.choose_symm (by omega : F.card - B.card ≤ n - B.card)]

/-- Lemma 4.1: the two centred masses reach the Lubell mass. -/
theorem claim4_proof : ∀ (n : ℕ) (f : Finset (Finset (Fin n))), f.Nonempty →
    ∃ A ∈ f, ∃ B ∈ f, LubellMass n f ≤ intervalMass n f A ∧ LubellMass n f ≤ upperMass n f B := by
  intro n f hf
  obtain ⟨A, hA, hAv⟩ := lubell_le_interval n f hf
  have hgne : (f.image (fun F => (Fᶜ : Finset (Fin n)))).Nonempty := hf.image _
  obtain ⟨G, hG, hGv⟩ := lubell_le_interval n (f.image (fun F => (Fᶜ : Finset (Fin n)))) hgne
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hG
  refine ⟨A, hA, B, hB, hAv, ?_⟩
  rw [← lubell_compl n f, ← interval_compl n f B]
  exact hGv

theorem prove_claim_4 : claim_4 := claim4_proof

/-- 引理 4.1 的印刷版不成立：空族时 l(空族) = 0 而「存在 A 属于空族」直接为假。 -/
theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  obtain ⟨A, hA, _⟩ := h 0 (∅ : Finset (Finset (Fin 0)))
  exact absurd hA (Finset.notMem_empty A)

end Audit.A3000
