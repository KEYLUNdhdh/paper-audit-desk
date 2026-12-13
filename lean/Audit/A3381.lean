import Mathlib

set_option autoImplicit false

namespace Audit.A3381

noncomputable def rankOf {n : ℕ} (I : Finset (Fin n) → Prop) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter I).sup Finset.card

def IsMatroidIndep {n : ℕ} (I : Finset (Fin n) → Prop) : Prop :=
  I ∅ ∧
  (∀ S T : Finset (Fin n), I T → S ⊆ T → I S) ∧
  (∀ S T : Finset (Fin n), I S → I T → S.card < T.card →
    ∃ x ∈ T, x ∉ S ∧ I (insert x S))

def RepCharZero {n : ℕ} (I : Finset (Fin n) → Prop) : Prop :=
  ∃ (K : Type) (_ : Field K), ∃ _ : CharZero K, ∃ (d : ℕ) (v : Fin n → (Fin d → K)),
    ∀ S : Finset (Fin n), I S ↔ LinearIndependent K (fun x : S => v x.1)

def IsCircuit {n : ℕ} (I : Finset (Fin n) → Prop) (C : Finset (Fin n)) : Prop :=
  ¬I C ∧ ∀ S : Finset (Fin n), S ⊆ C → S ≠ C → I S

def brokenCirc {n : ℕ} (π : Fin n → ℕ) (C : Finset (Fin n)) : Finset (Fin n) :=
  C.filter (fun x => ∃ y ∈ C, π y < π x)

def BCFace {n : ℕ} (I : Finset (Fin n) → Prop) (π : Fin n → ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ C : Finset (Fin n), IsCircuit I C → ¬ brokenCirc π C ⊆ S

noncomputable def fIN {n : ℕ} (I : Finset (Fin n) → Prop) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (fun S => I S ∧ S.card = i)).card

noncomputable def fBC {n : ℕ} (I : Finset (Fin n) → Prop) (π : Fin n → ℕ) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (fun S => BCFace I π S ∧ S.card = i)).card

def hVec (f : ℕ → ℤ) (d i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (Nat.choose (d - j) (i - j) : ℤ) * f j

def LogConcNN (e : ℕ → ℤ) (d : ℕ) : Prop :=
  (∀ i : ℕ, i ≤ d → 0 ≤ e i) ∧ ∀ i : ℕ, 0 < i → i < d → e (i - 1) * e (i + 1) ≤ (e i) ^ 2

def NoInternalZeros (e : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ i j k : ℕ, i ≤ d → j ≤ d → k ≤ d → i < j → j < k → e i ≠ 0 → e k ≠ 0 → e j ≠ 0

noncomputable def relF {v : ℕ} (G : SimpleGraph (Fin v)) (i : ℕ) : ℕ := by
  classical
  exact (G.edgeFinset.powerset.filter
    (fun S : Finset (Sym2 (Fin v)) => S.card = i ∧ (G.deleteEdges ((S : Set (Sym2 (Fin v))))).Connected)).card

noncomputable def relD {v : ℕ} (G : SimpleGraph (Fin v)) : ℕ := by
  classical
  exact G.edgeFinset.card - (v - 1)

noncomputable def relH {v : ℕ} (G : SimpleGraph (Fin v)) : ℕ → ℤ :=
  hVec (fun i => (relF G i : ℤ)) (relD G)

noncomputable def coloringCount {v : ℕ} (G : SimpleGraph (Fin v)) (q : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Fin v → Fin q // ∀ a b : Fin v, G.Adj a b → f a ≠ f b}

def StrictChrom (v : ℕ) (c : ℕ → ℤ) : Prop :=
  (∀ i : ℕ, i ≤ v → 0 ≤ (-1 : ℤ) ^ i * c i) ∧
  (∀ i : ℕ, 0 < i → i < v → |c (i - 1)| * |c (i + 1)| < (c i) ^ 2) ∧
  NoInternalZeros (fun i => |c i|) v

def StrictChromIntended (v : ℕ) (c : ℕ → ℤ) : Prop :=
  (∀ i : ℕ, i ≤ v → 0 ≤ (-1 : ℤ) ^ i * c i) ∧
  (∀ i : ℕ, 0 < i → i < v → c i ≠ 0 → |c (i - 1)| * |c (i + 1)| < (c i) ^ 2) ∧
  NoInternalZeros (fun i => |c i|) v

def claim_1 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop) (π : Fin n → ℕ), Function.Injective π →
    IsMatroidIndep I → RepCharZero I →
    (LogConcNN (hVec (fun i => (fIN I i : ℤ)) (rankOf I)) (rankOf I) ∧
     NoInternalZeros (hVec (fun i => (fIN I i : ℤ)) (rankOf I)) (rankOf I)) ∧
    (LogConcNN (hVec (fun i => (fBC I π i : ℤ)) (rankOf I)) (rankOf I) ∧
     NoInternalZeros (hVec (fun i => (fBC I π i : ℤ)) (rankOf I)) (rankOf I))

def claim_2 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop) (π : Fin n → ℕ), Function.Injective π →
    IsMatroidIndep I → RepCharZero I →
    ((∀ i : ℕ, 1 ≤ i → i < rankOf I →
      (fIN I (i - 1) : ℤ) * (fIN I (i + 1) : ℤ) < ((fIN I i : ℤ)) ^ 2) ∧
     NoInternalZeros (fun i => (fIN I i : ℤ)) (rankOf I)) ∧
    ((∀ i : ℕ, 1 ≤ i → i < rankOf I →
      (fBC I π (i - 1) : ℤ) * (fBC I π (i + 1) : ℤ) < ((fBC I π i : ℤ)) ^ 2) ∧
     NoInternalZeros (fun i => (fBC I π i : ℤ)) (rankOf I))

def claim_3 : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)), G.Connected →
    LogConcNN (relH G) (relD G) ∧ NoInternalZeros (relH G) (relD G)

def claim_4 : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (c : ℕ → ℤ),
    (∀ q : ℕ, (coloringCount G q : ℤ) =
      ∑ i ∈ Finset.range (v + 1), c i * (q : ℤ) ^ (v - i)) → StrictChrom v c

def claim_5 : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (c : ℕ → ℤ),
    (∀ q : ℕ, (coloringCount G q : ℤ) =
      ∑ i ∈ Finset.range (v + 1), c i * (q : ℤ) ^ (v - i)) → StrictChromIntended v c

def claim_6 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop) (π : Fin n → ℕ) (x : Fin n),
    IsMatroidIndep I → ¬I {x} → ∀ i : ℕ, fBC I π i = 0

def claim_7 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop) (π : Fin n → ℕ) (x : Fin n),
    IsMatroidIndep I → ¬I {x} →
    LogConcNN (hVec (fun i => (fBC I π i : ℤ)) (rankOf I)) (rankOf I) ∧
    NoInternalZeros (hVec (fun i => (fBC I π i : ℤ)) (rankOf I)) (rankOf I)

def claim_8 : Prop :=
  ∀ (f : ℕ → ℤ) (d : ℕ), hVec f d 0 = f 0

def claim_9 : Prop :=
  ∀ (f : ℕ → ℤ) (d : ℕ), hVec f d 1 = f 1 - (d : ℤ) * f 0

def claim_10 : Prop :=
  ∀ (f : ℕ → ℤ) (d : ℕ), hVec f d d =
    ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - j) * f j

def claim_11 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop), IsMatroidIndep I → fIN I 0 = 1

def claim_12 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop) (π : Fin n → ℕ), Function.Injective π →
    IsMatroidIndep I → (∀ x : Fin n, I {x}) → fBC I π 0 = 1

def claim_13 : Prop :=
  ∀ (v q : ℕ) (G : SimpleGraph (Fin v)), (∀ a b : Fin v, ¬G.Adj a b) →
    coloringCount G q = q ^ v

def claim_14 : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)), G.Connected → relF G 0 = 1

def claim_15 : Prop :=
  ∀ (d : ℕ) (e : ℕ → ℤ), (∀ i : ℕ, i ≤ d → e i = 1) →
    LogConcNN e d ∧ NoInternalZeros e d

theorem prove_claim_8 : claim_8 := by
  intro f d
  simp [hVec]

theorem prove_claim_9 : claim_9 := by
  intro f d
  simp [hVec, Finset.sum_range_succ, Nat.choose_one_right]
  ring

theorem prove_claim_10 : claim_10 := by
  intro f d
  rw [hVec]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Nat.choose_self]

theorem prove_claim_15 : claim_15 := by
  intro d e he
  constructor
  · constructor
    · intro i hi
      rw [he i hi]
      norm_num
    · intro i hi0 hid
      rw [he (i - 1) (by omega), he (i + 1) (by omega), he i (by omega)]
      norm_num
  · intro i j k hi hj hk hij hjk hei hek
    rw [he j hj]
    norm_num

theorem loop_fBC_zero {n : ℕ} (I : Finset (Fin n) → Prop) (π : Fin n → ℕ) (x : Fin n)
    (hI : IsMatroidIndep I) (hx : ¬I {x}) (i : ℕ) : fBC I π i = 0 := by
  classical
  have hcirc : IsCircuit I {x} := by
    constructor
    · exact hx
    · intro S hSsub hSne
      rcases Finset.eq_empty_or_nonempty S with h | h
      · rw [h]
        exact hI.1
      · obtain ⟨y, hy⟩ := h
        have hyx : y = x := Finset.mem_singleton.mp (hSsub hy)
        rw [hyx] at hy
        have hSeq : S = {x} :=
          Finset.Subset.antisymm hSsub (Finset.singleton_subset_iff.mpr hy)
        exact absurd hSeq hSne
  have hbroken : brokenCirc π {x} = ∅ := by
    ext y
    simp only [brokenCirc, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    intro hy hz
    obtain ⟨z, hzx, hlt⟩ := hz
    subst hy
    subst hzx
    exact lt_irrefl _ hlt
  unfold fBC
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ hface
  exact hface.1 {x} hcirc (by rw [hbroken]; exact Finset.empty_subset S)

theorem prove_claim_6 : claim_6 := by
  intro n I π x hI hx i
  exact loop_fBC_zero I π x hI hx i

theorem prove_claim_7 : claim_7 := by
  intro n I π x hI hx
  have hz : ∀ i : ℕ, hVec (fun i => (fBC I π i : ℤ)) (rankOf I) i = 0 := by
    intro i
    rw [hVec]
    apply Finset.sum_eq_zero
    intro j _
    rw [loop_fBC_zero I π x hI hx j]
    simp
  constructor
  · constructor
    · intro i _
      rw [hz i]
    · intro i _ _
      rw [hz (i - 1), hz (i + 1), hz i]
      norm_num
  · intro i j k _ _ _ _ _ hei _
    exact fun _ => hei (hz i)

theorem prove_claim_11 : claim_11 := by
  intro n I hI
  classical
  unfold fIN
  have hflt : (Finset.univ.powerset.filter (fun S => I S ∧ S.card = 0)) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_singleton]
    constructor
    · intro h
      exact Finset.card_eq_zero.mp h.2.2
    · intro h
      subst h
      exact ⟨Finset.subset_univ _, hI.1, Finset.card_empty⟩
  rw [hflt]
  simp

theorem prove_claim_12 : claim_12 := by
  intro n I π hπ hI hloop
  classical
  have hface0 : BCFace I π ∅ := by
    intro C hC hsub
    rw [Finset.subset_empty] at hsub
    obtain ⟨hdep, -⟩ := hC
    have hCne : C.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hCe
      subst hCe
      exact hdep hI.1
    obtain ⟨x, hx⟩ := hCne
    have hsing : ∀ y ∈ C, y = x := by
      intro y hy
      by_contra hyx
      have hne : π x ≠ π y := fun h => hyx (hπ h.symm)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hymem : y ∈ brokenCirc π C := by
          simp only [brokenCirc, Finset.mem_filter]
          exact ⟨hy, x, hx, hlt⟩
        rw [hsub] at hymem
        exact (Finset.notMem_empty y) hymem
      · have hxmem : x ∈ brokenCirc π C := by
          simp only [brokenCirc, Finset.mem_filter]
          exact ⟨hx, y, hy, hlt⟩
        rw [hsub] at hxmem
        exact (Finset.notMem_empty x) hxmem
    have hCsing : C = {x} := by
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · intro hy
        exact hsing y hy
      · intro hy
        rw [hy]
        exact hx
    rw [hCsing] at hdep
    exact hdep (hloop x)
  unfold fBC
  have hflt : (Finset.univ.powerset.filter (fun S => BCFace I π S ∧ S.card = 0)) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_singleton]
    constructor
    · intro h
      exact Finset.card_eq_zero.mp h.2.2
    · intro h
      subst h
      exact ⟨Finset.subset_univ _, hface0, Finset.card_empty⟩
  rw [hflt]
  simp

theorem prove_claim_13 : claim_13 := by
  intro v q G hG
  classical
  unfold coloringCount
  have hequiv : {f : Fin v → Fin q // ∀ a b : Fin v, G.Adj a b → f a ≠ f b} ≃ (Fin v → Fin q) :=
    { toFun := fun f => f.1
      invFun := fun f => ⟨f, fun a b hadj => absurd hadj (hG a b)⟩
      left_inv := fun f => Subtype.ext rfl
      right_inv := fun f => rfl }
  rw [Fintype.card_congr hequiv]
  simp

theorem prove_claim_14 : claim_14 := by
  intro v G hG
  classical
  unfold relF
  have hflt : (G.edgeFinset.powerset.filter
      (fun S : Finset (Sym2 (Fin v)) => S.card = 0 ∧
        (G.deleteEdges ((S : Set (Sym2 (Fin v))))).Connected)) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro h
      exact Finset.card_eq_zero.mp h.2.1
    · intro h
      subst h
      refine ⟨Finset.empty_subset _, Finset.card_empty, ?_⟩
      have hcoe : (((∅ : Finset (Sym2 (Fin v))) : Set (Sym2 (Fin v)))) = ∅ := by simp
      rw [hcoe, SimpleGraph.deleteEdges_empty]
      exact hG
  rw [hflt]
  simp

def exI : Finset (Fin 3) → Prop := fun S => (0 : Fin 3) ∉ S

def exV : Fin 3 → (Fin 2 → ℚ) := fun x y => if y.val + 1 = x.val then 1 else 0

theorem exI_matroid : IsMatroidIndep exI := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exI]
  · intro S T hT hST h0S
    exact hT (hST h0S)
  · intro S T hS hT hcard
    have hne : (T \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_sdiff] at hx
    refine ⟨x, hx.1, hx.2, ?_⟩
    intro hmem
    rw [Finset.mem_insert] at hmem
    rcases hmem with h | h
    · apply hT
      rw [h]
      exact hx.1
    · exact hS h

theorem exI_rep : RepCharZero exI := by
  refine ⟨ℚ, inferInstance, inferInstance, 2, exV, ?_⟩
  intro S
  constructor
  · intro hS
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi0 : i.1 ≠ 0 := by
      intro h
      apply hS
      rw [← h]
      exact i.2
    set c : Fin 2 := ⟨i.1.val - 1, by have hlt := i.1.isLt; omega⟩ with hc
    have hpos : 0 < i.1.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
    have hci : c.val + 1 = i.1.val := by
      show i.1.val - 1 + 1 = i.1.val
      omega
    have hcoord := congrFun hg c
    rw [Finset.sum_apply] at hcoord
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    have hterm : ∀ j : S, g j * exV j.1 c = if j = i then g i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [exV, hci]
      · have hne : ¬(c.val + 1 = j.1.val) := by
          rw [hci]
          intro h
          apply hji
          exact Subtype.ext (Fin.ext h).symm
        simp [exV, hne, hji]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)] at hcoord
    rw [Finset.sum_ite_eq' Finset.univ i (fun _ => g i)] at hcoord
    simp at hcoord
    exact hcoord
  · intro hLI h0S
    have hne := hLI.ne_zero (⟨0, h0S⟩ : S)
    apply hne
    funext y
    simp [exV]

theorem exI_rank : rankOf exI = 2 := by
  classical
  unfold rankOf
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    rw [Finset.mem_filter] at hS
    have hsub : S ⊆ {1, 2} := by
      intro x hx
      have hx0 : x ≠ 0 := fun h => hS.2 (by rw [← h]; exact hx)
      have hall : x = (0 : Fin 3) ∨ x = 1 ∨ x = 2 :=
        (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) x
      rcases hall with rfl | rfl | rfl
      · exact absurd rfl hx0
      · simp
      · simp
    calc S.card ≤ ({1, 2} : Finset (Fin 3)).card := Finset.card_le_card hsub
      _ = 2 := by decide
  · have hmem : ({1, 2} : Finset (Fin 3)) ∈ Finset.univ.powerset.filter exI := by
      simp [exI]
    have hle := Finset.le_sup (f := Finset.card) hmem
    have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [hcard] at hle
    exact hle

theorem refute_claim_2 : ¬claim_2 := by
  intro h
  obtain ⟨_, ⟨hstrict, _⟩⟩ :=
    h 3 exI (fun x : Fin 3 => x.val) Fin.val_injective exI_matroid exI_rep
  have h1 := hstrict 1 (by norm_num) (by rw [exI_rank]; norm_num)
  simp only [loop_fBC_zero exI (fun x : Fin 3 => x.val) 0 exI_matroid (by simp [exI])] at h1
  norm_num at h1

def exG : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}

theorem exG_adj {a b : Fin 3} : exG.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  unfold exG
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · intro h
    have heq : s(a, b) = s(0, 1) := by simpa using h.1
    exact Sym2.eq_iff.mp heq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp [Sym2.eq_swap], by decide⟩

theorem exG_coloring (q : ℕ) : coloringCount exG q + q ^ 2 = q ^ 3 := by
  classical
  unfold coloringCount
  have hP : ∀ f : Fin 3 → Fin q, (∀ a b : Fin 3, exG.Adj a b → f a ≠ f b) ↔ f 0 ≠ f 1 := by
    intro f
    constructor
    · intro hf
      apply hf
      rw [exG_adj]
      exact Or.inl ⟨rfl, rfl⟩
    · intro hf a b hab
      rw [exG_adj] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf
      · intro hcontra
        exact hf hcontra.symm
  have hcardne : Fintype.card {f : Fin 3 → Fin q // ∀ a b : Fin 3, exG.Adj a b → f a ≠ f b} =
      Fintype.card {f : Fin 3 → Fin q // f 0 ≠ f 1} :=
    Fintype.card_congr ((Equiv.refl _).subtypeEquiv hP)
  have heqcard : Fintype.card {f : Fin 3 → Fin q // f 0 = f 1} = q ^ 2 := by
    have e1 : {f : Fin 3 → Fin q // f 0 = f 1} ≃ (Fin q × Fin q) :=
      { toFun := fun f => (f.1 0, f.1 2)
        invFun := fun p => ⟨![p.1, p.1, p.2], by simp⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext i
          fin_cases i <;> simp [f.2]
        right_inv := fun p => by simp }
    rw [Fintype.card_congr e1]
    simp [pow_two]
  have hcompl := Fintype.card_subtype_compl (fun f : Fin 3 → Fin q => f 0 = f 1)
  rw [heqcard] at hcompl
  have hcardα : Fintype.card (Fin 3 → Fin q) = q ^ 3 := by simp
  rw [hcardα] at hcompl
  have hle : q ^ 2 ≤ q ^ 3 := by
    cases q with
    | zero => simp
    | succ q => exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [hcardne, hcompl, Nat.sub_add_cancel hle]

theorem refute_claim_4 : ¬claim_4 := by
  intro h
  set c : ℕ → ℤ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0 with hc
  have hident : ∀ q : ℕ, (coloringCount exG q : ℤ) =
      ∑ i ∈ Finset.range (3 + 1), c i * (q : ℤ) ^ (3 - i) := by
    intro q
    have hnat := exG_coloring q
    have hz : (coloringCount exG q : ℤ) = (q : ℤ) ^ 3 - (q : ℤ) ^ 2 := by
      have hcast : (coloringCount exG q : ℤ) + (q : ℤ) ^ 2 = (q : ℤ) ^ 3 := by
        exact_mod_cast hnat
      linarith
    rw [hz]
    have hsum : ∑ i ∈ Finset.range (3 + 1), c i * (q : ℤ) ^ (3 - i) =
        (q : ℤ) ^ 3 - (q : ℤ) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp [hc]
      ring
    rw [hsum]
  obtain ⟨_, hstrict, _⟩ := h 3 exG c hident
  have h2 := hstrict 2 (by norm_num) (by norm_num)
  norm_num [hc] at h2

def claim_16 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop) (π : Fin n → ℕ), Function.Injective π →
    IsMatroidIndep I → RepCharZero I → (∀ x : Fin n, I {x}) →
    ((∀ i : ℕ, 1 ≤ i → i < rankOf I →
      (fIN I (i - 1) : ℤ) * (fIN I (i + 1) : ℤ) < ((fIN I i : ℤ)) ^ 2) ∧
     NoInternalZeros (fun i => (fIN I i : ℤ)) (rankOf I)) ∧
    ((∀ i : ℕ, 1 ≤ i → i < rankOf I →
      (fBC I π (i - 1) : ℤ) * (fBC I π (i + 1) : ℤ) < ((fBC I π i : ℤ)) ^ 2) ∧
     NoInternalZeros (fun i => (fBC I π i : ℤ)) (rankOf I))

end Audit.A3381
