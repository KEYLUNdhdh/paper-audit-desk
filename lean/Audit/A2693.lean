import Mathlib

set_option autoImplicit false

namespace Audit.A2693

/-- Condition (a) from the paper: some coordinate differs by 2, with coordinates read in ZMod 4. -/
def edgeG {ι : Type} (a b : ι → ZMod 4) : Prop :=
  ∃ i, a i - b i = 2

/-- Conditions (a) and (b) from the paper: some coordinate differs by 2, and the vectors differ in two distinct coordinates. -/
def edgeGs {ι : Type} (a b : ι → ZMod 4) : Prop :=
  (∃ i, a i - b i = 2) ∧ ∃ i j, i ≠ j ∧ a i ≠ b i ∧ a j ≠ b j

def cliqueG {ι : Type} (S : Finset (ι → ZMod 4)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ i, a i - b i = 2

def cliqueGs {ι : Type} (S : Finset (ι → ZMod 4)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → edgeGs a b

/-- Values of the five symbols 0, 0prime, 1, 2, 3 in ZMod 4. -/
def symVal : Fin 5 → ZMod 4 := ![0, 0, 1, 2, 3]

def substFun {k : ℕ} (w : Fin 3 → Fin k → ZMod 4) : (Fin 3 × Fin k) → ZMod 4 :=
  fun x => w x.1 x.2

/-- The substituted set formed from pattern set T and block family B. -/
def substSet {k : ℕ} (B : Fin 5 → Finset (Fin k → ZMod 4)) (T : Finset (Fin 3 → Fin 5)) :
    Finset ((Fin 3 × Fin k) → ZMod 4) :=
  T.biUnion (fun p => (Fintype.piFinset (fun i => B (p i))).image substFun)

def setS0 : Finset (Fin 4 → ZMod 4) := {![0, 0, 0, 0], ![0, 0, 1, 2], ![0, 2, 1, 3], ![0, 2, 3, 0], ![0, 3, 3, 2], ![1, 0, 2, 0], ![2, 1, 0, 0], ![2, 1, 1, 2], ![2, 2, 2, 0], ![2, 3, 0, 1], ![2, 3, 2, 2], ![3, 1, 3, 2]}

def setS0p : Finset (Fin 4 → ZMod 4) := {![0, 3, 0, 3], ![1, 0, 1, 1], ![1, 1, 1, 3], ![1, 1, 3, 0], ![1, 3, 2, 3], ![1, 3, 3, 1], ![2, 2, 1, 1], ![3, 0, 0, 1], ![3, 0, 2, 2], ![3, 1, 0, 3], ![3, 2, 2, 3], ![3, 2, 3, 1]}

def setS1 : Finset (Fin 4 → ZMod 4) := {![1, 0, 0, 0], ![1, 0, 1, 2], ![1, 2, 1, 3], ![1, 2, 3, 0], ![1, 3, 3, 2], ![2, 0, 2, 0], ![3, 1, 0, 0], ![3, 1, 1, 2], ![3, 2, 2, 0], ![3, 3, 0, 1], ![3, 3, 2, 2], ![0, 1, 3, 2]}

def setS1p : Finset (Fin 4 → ZMod 4) := {![1, 3, 0, 3], ![2, 0, 1, 1], ![2, 1, 1, 3], ![2, 1, 3, 0], ![2, 3, 2, 3], ![2, 3, 3, 1], ![3, 2, 1, 1], ![0, 0, 0, 1], ![0, 0, 2, 2], ![0, 1, 0, 3], ![0, 2, 2, 3], ![0, 2, 3, 1]}

def setS2 : Finset (Fin 4 → ZMod 4) := {![0, 2, 1, 1], ![1, 1, 3, 2], ![2, 3, 0, 3], ![3, 0, 2, 0]}

def setS3 : Finset (Fin 4 → ZMod 4) := {![1, 2, 1, 1], ![2, 1, 3, 2], ![3, 3, 0, 3], ![0, 0, 2, 0]}

def tableB : Fin 5 → Finset (Fin 4 → ZMod 4) := ![setS0, setS0p, setS1, setS2, setS3]

def tableT : Finset (Fin 3 → Fin 5) := {![0, 0, 0], ![3, 0, 2], ![2, 3, 0], ![0, 2, 3], ![3, 1, 4], ![4, 3, 1], ![1, 4, 3], ![3, 3, 3]}

def tableTval : Finset (Fin 3 → ZMod 4) := {![0, 0, 0], ![2, 0, 1], ![1, 2, 0], ![0, 1, 2], ![2, 0, 3], ![3, 2, 0], ![0, 3, 2], ![2, 2, 2]}

def val6 : Fin 6 → ZMod 4 := ![0, 0, 1, 1, 2, 3]

def block6 : Fin 6 → Finset (Fin 4 → ZMod 4) := ![setS0, setS0p, setS1, setS1p, setS2, setS3]

def pats10 : Finset (Fin 4 → Fin 6) := {![0, 0, 0, 0], ![0, 0, 2, 4], ![0, 4, 2, 5], ![0, 4, 5, 0], ![0, 5, 5, 4], ![2, 0, 4, 0], ![4, 2, 0, 0], ![4, 2, 2, 4], ![4, 4, 4, 0], ![4, 5, 0, 2], ![4, 5, 4, 4], ![5, 2, 5, 4], ![0, 4, 3, 2], ![2, 3, 5, 4], ![4, 5, 1, 5], ![5, 1, 4, 0]}


/-- Ordered symbol pairs whose values differ by 2 in ZMod 4. -/
theorem symValDiff2_cases : ∀ s t : Fin 5, symVal s - symVal t = 2 →
    (s = 0 ∧ t = 3) ∨ (s = 1 ∧ t = 3) ∨ (s = 2 ∧ t = 4) ∨
    (s = 3 ∧ t = 0) ∨ (s = 3 ∧ t = 1) ∨ (s = 4 ∧ t = 2) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem tableT_pattern : ∀ p ∈ tableT, ∀ p' ∈ tableT, p ≠ p' →
    (∃ i, symVal (p i) - symVal (p' i) = 2) ∧
    ∃ i j, i ≠ j ∧ p i ≠ p' i ∧ p j ≠ p' j := by
  unfold tableT
  decide

/-- Claim in the proof of Theorem A: the substituted set is a clique in the starred graph. -/
def claim_1 : Prop :=
  ∀ (k : ℕ) (B : Fin 5 → Finset (Fin k → ZMod 4)),
    (∀ s, cliqueGs (B s)) →
    (∀ s t, s ≠ t → Disjoint (B s) (B t)) →
    cliqueG (B 0 ∪ B 3) → cliqueG (B 1 ∪ B 3) → cliqueG (B 2 ∪ B 4) →
    cliqueGs (substSet B tableT)

theorem prove_claim_1 : claim_1 := by
  intro k B hGs hdisj h03 h13 h24 v hv v' hv' hne
  have hblock_ne : ∀ (s t : Fin 5) (x y : Fin k → ZMod 4),
      x ∈ B s → y ∈ B t → s ≠ t → x ≠ y := by
    intro s t x y hx hy hst hxy
    subst hxy
    exact Finset.disjoint_left.mp (hdisj s t hst) hx hy
  rw [substSet, Finset.mem_biUnion] at hv hv'
  obtain ⟨p, hpT, hw⟩ := hv
  obtain ⟨p', hp'T, hw'⟩ := hv'
  rw [Finset.mem_image] at hw hw'
  obtain ⟨w, hwmem, rfl⟩ := hw
  obtain ⟨w', hw'mem, rfl⟩ := hw'
  rw [Fintype.mem_piFinset] at hwmem hw'mem
  have hwmem' : ∀ i, w i ∈ B (p i) := hwmem
  have hw'mem' : ∀ i, w' i ∈ B (p' i) := hw'mem
  refine ⟨?_, ?_⟩
  · by_cases hpp : p = p'
    · subst hpp
      have hex : ∃ i, w i ≠ w' i := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        apply hne
        funext x
        obtain ⟨i, a⟩ := x
        exact congrFun (hcon i) a
      obtain ⟨i, hi⟩ := hex
      have hedge := hGs (p i) (w i) (hwmem' i) (w' i) (hw'mem' i) hi
      obtain ⟨a, ha⟩ := hedge.1
      exact ⟨(i, a), ha⟩
    · obtain ⟨⟨i0, hi0⟩, i1, j1, hij, hpi, hpj⟩ := tableT_pattern p hpT p' hp'T hpp
      have hpi0ne : p i0 ≠ p' i0 := by
        intro h
        rw [h, sub_self] at hi0
        exact (by decide : (0 : ZMod 4) ≠ 2) hi0
      have hbne0 : w i0 ≠ w' i0 :=
        hblock_ne (p i0) (p' i0) (w i0) (w' i0) (hwmem' i0) (hw'mem' i0) hpi0ne
      have hw0 := hwmem' i0
      have hw'0 := hw'mem' i0
      rcases symValDiff2_cases (p i0) (p' i0) hi0 with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hw0
        rw [h2] at hw'0
        obtain ⟨a, ha⟩ := h03 (w i0) (Finset.mem_union_left _ hw0) (w' i0)
          (Finset.mem_union_right _ hw'0) hbne0
        exact ⟨(i0, a), ha⟩
      · rw [h1] at hw0
        rw [h2] at hw'0
        obtain ⟨a, ha⟩ := h13 (w i0) (Finset.mem_union_left _ hw0) (w' i0)
          (Finset.mem_union_right _ hw'0) hbne0
        exact ⟨(i0, a), ha⟩
      · rw [h1] at hw0
        rw [h2] at hw'0
        obtain ⟨a, ha⟩ := h24 (w i0) (Finset.mem_union_left _ hw0) (w' i0)
          (Finset.mem_union_right _ hw'0) hbne0
        exact ⟨(i0, a), ha⟩
      · rw [h1] at hw0
        rw [h2] at hw'0
        obtain ⟨a, ha⟩ := h03 (w i0) (Finset.mem_union_right _ hw0) (w' i0)
          (Finset.mem_union_left _ hw'0) hbne0
        exact ⟨(i0, a), ha⟩
      · rw [h1] at hw0
        rw [h2] at hw'0
        obtain ⟨a, ha⟩ := h13 (w i0) (Finset.mem_union_right _ hw0) (w' i0)
          (Finset.mem_union_left _ hw'0) hbne0
        exact ⟨(i0, a), ha⟩
      · rw [h1] at hw0
        rw [h2] at hw'0
        obtain ⟨a, ha⟩ := h24 (w i0) (Finset.mem_union_right _ hw0) (w' i0)
          (Finset.mem_union_left _ hw'0) hbne0
        exact ⟨(i0, a), ha⟩
  · by_cases hpp : p = p'
    · subst hpp
      have hex : ∃ i, w i ≠ w' i := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        apply hne
        funext x
        obtain ⟨i, a⟩ := x
        exact congrFun (hcon i) a
      obtain ⟨i, hi⟩ := hex
      have hedge := hGs (p i) (w i) (hwmem' i) (w' i) (hw'mem' i) hi
      obtain ⟨a, b, hab, ha, hb⟩ := hedge.2
      refine ⟨(i, a), (i, b), ?_, ha, hb⟩
      intro h
      exact hab (Prod.ext_iff.mp h).2
    · obtain ⟨⟨i0, hi0⟩, i1, j1, hij, hpi, hpj⟩ := tableT_pattern p hpT p' hp'T hpp
      have hbnei : w i1 ≠ w' i1 :=
        hblock_ne (p i1) (p' i1) (w i1) (w' i1) (hwmem' i1) (hw'mem' i1) hpi
      have hbnej : w j1 ≠ w' j1 :=
        hblock_ne (p j1) (p' j1) (w j1) (w' j1) (hwmem' j1) (hw'mem' j1) hpj
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hbnei
      obtain ⟨b, hb⟩ := Function.ne_iff.mp hbnej
      refine ⟨(i1, a), (j1, b), ?_, ha, hb⟩
      intro h
      exact hij (Prod.ext_iff.mp h).1

/-- Counting formula for the size of the substituted set. -/
def claim_2 : Prop :=
  ∀ (k : ℕ) (B : Fin 5 → Finset (Fin k → ZMod 4)) (a b c d : ℕ),
    (∀ s t, s ≠ t → Disjoint (B s) (B t)) →
    (B 0).card = a → (B 1).card = a → (B 2).card = b →
    (B 3).card = c → (B 4).card = d →
    (substSet B tableT).card = a^3 + 3*a*b*c + 3*a*c*d + c^3

theorem prove_claim_2 : claim_2 := by
  intro k B a b c d hdisj hB0 hB1 hB2 hB3 hB4
  have hblock_ne : ∀ (s t : Fin 5) (x y : Fin k → ZMod 4),
      x ∈ B s → y ∈ B t → s ≠ t → x ≠ y := by
    intro s t x y hx hy hst hxy
    subst hxy
    exact Finset.disjoint_left.mp (hdisj s t hst) hx hy
  have hfibdisj : ∀ p ∈ tableT, ∀ p' ∈ tableT, p ≠ p' →
      Disjoint ((Fintype.piFinset (fun i => B (p i))).image substFun)
        ((Fintype.piFinset (fun i => B (p' i))).image substFun) := by
    intro p hp p' hp' hpp
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [Finset.mem_image] at hv hv'
    obtain ⟨w, hwmem, hwv⟩ := hv
    obtain ⟨w', hw'mem, hwv'⟩ := hv'
    rw [Fintype.mem_piFinset] at hwmem hw'mem
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hpp
    have hbeq : w i0 = w' i0 := by
      funext a
      have h1 := congrFun hwv (i0, a)
      have h2 := congrFun hwv' (i0, a)
      exact h1.trans h2.symm
    exact hblock_ne (p i0) (p' i0) (w i0) (w' i0)
      (hwmem i0) (hw'mem i0) hi0 hbeq
  rw [substSet, Finset.card_biUnion hfibdisj]
  have hfibcard : ∀ p : Fin 3 → Fin 5,
      ((Fintype.piFinset (fun i => B (p i))).image substFun).card =
        ∏ i, (B (p i)).card := by
    intro p
    rw [Finset.card_image_of_injOn, Fintype.card_piFinset]
    intro w _ w' _ h
    funext i
    funext a
    exact congrFun h (i, a)
  rw [Finset.sum_congr rfl (fun p _ => hfibcard p)]
  unfold tableT
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hB0, hB1, hB2, hB3, hB4]
  ring

/-- Arithmetic identity for the size of the substituted set. -/
def claim_3 : Prop :=
  ∀ a b c d k : ℕ, a + c = 2^k → b + d = 2^k →
    a^3 + 3*a*b*c + 3*a*c*d + c^3 = 2^(3*k)

theorem prove_claim_3 : claim_3 := by
  intro a b c d k hac hbd
  have h2 : b + d = a + c := by rw [hbd, hac]
  have h1 : a^3 + 3*a*b*c + 3*a*c*d + c^3 = (a + c)^3 := by
    linear_combination 3*a*c*h2
  rw [h1, hac, ← pow_mul, mul_comm]

/-- Table 2 block conditions (i), (ii), (iii) for the 12-dimensional construction. -/
def claim_4 : Prop :=
  cliqueGs setS0 ∧ cliqueGs setS0p ∧ cliqueGs setS1 ∧ cliqueGs setS2 ∧ cliqueGs setS3 ∧
  (∀ s t : Fin 5, s ≠ t → tableB s ∩ tableB t = ∅) ∧
  cliqueG (setS0 ∪ setS2) ∧ cliqueG (setS0p ∪ setS2) ∧ cliqueG (setS1 ∪ setS3)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem prove_claim_4 : claim_4 := by
  unfold claim_4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cliqueGs edgeGs; decide
  · unfold cliqueGs edgeGs; decide
  · unfold cliqueGs edgeGs; decide
  · unfold cliqueGs edgeGs; decide
  · unfold cliqueGs edgeGs; decide
  · unfold tableB; decide
  · unfold cliqueG; decide
  · unfold cliqueG; decide
  · unfold cliqueG; decide

/-- Table 1: the pattern values form a clique in G_3 and omit exactly three starred edges. -/
def claim_5 : Prop :=
  cliqueG tableTval ∧
  (∀ a ∈ tableTval, ∀ b ∈ tableTval, a ≠ b →
    (∃ i, a i - b i = 2) → ¬ edgeGs a b →
    (a = ![2, 0, 1] ∧ b = ![2, 0, 3]) ∨ (a = ![2, 0, 3] ∧ b = ![2, 0, 1]) ∨
    (a = ![1, 2, 0] ∧ b = ![3, 2, 0]) ∨ (a = ![3, 2, 0] ∧ b = ![1, 2, 0]) ∨
    (a = ![0, 1, 2] ∧ b = ![0, 3, 2]) ∨ (a = ![0, 3, 2] ∧ b = ![0, 1, 2])) ∧
  (edgeG ![2, 0, 1] ![2, 0, 3] ∧ ¬ edgeGs ![2, 0, 1] ![2, 0, 3]) ∧
  (edgeG ![1, 2, 0] ![3, 2, 0] ∧ ¬ edgeGs ![1, 2, 0] ![3, 2, 0]) ∧
  (edgeG ![0, 1, 2] ![0, 3, 2] ∧ ¬ edgeGs ![0, 1, 2] ![0, 3, 2])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem prove_claim_5 : claim_5 := by
  unfold claim_5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cliqueG; decide
  · unfold edgeGs; decide
  · unfold edgeG edgeGs; decide
  · unfold edgeG edgeGs; decide
  · unfold edgeG edgeGs; decide

/-- The 10-dimensional pattern set: a 16-clique in G_4 omitting exactly four starred edges. -/
def claim_6 : Prop :=
  cliqueG (setS0 ∪ setS2) ∧ (setS0 ∪ setS2).card = 16 ∧
  (∀ a ∈ setS0 ∪ setS2, ∀ b ∈ setS0 ∪ setS2, a ≠ b →
    (∃ i, a i - b i = 2) → ¬ edgeGs a b →
    (a = ![0, 2, 1, 3] ∧ b = ![0, 2, 1, 1]) ∨ (a = ![0, 2, 1, 1] ∧ b = ![0, 2, 1, 3]) ∨
    (a = ![3, 1, 3, 2] ∧ b = ![1, 1, 3, 2]) ∨ (a = ![1, 1, 3, 2] ∧ b = ![3, 1, 3, 2]) ∨
    (a = ![2, 3, 0, 1] ∧ b = ![2, 3, 0, 3]) ∨ (a = ![2, 3, 0, 3] ∧ b = ![2, 3, 0, 1]) ∨
    (a = ![1, 0, 2, 0] ∧ b = ![3, 0, 2, 0]) ∨ (a = ![3, 0, 2, 0] ∧ b = ![1, 0, 2, 0])) ∧
  (edgeG ![0, 2, 1, 3] ![0, 2, 1, 1] ∧ ¬ edgeGs ![0, 2, 1, 3] ![0, 2, 1, 1]) ∧
  (edgeG ![3, 1, 3, 2] ![1, 1, 3, 2] ∧ ¬ edgeGs ![3, 1, 3, 2] ![1, 1, 3, 2]) ∧
  (edgeG ![2, 3, 0, 1] ![2, 3, 0, 3] ∧ ¬ edgeGs ![2, 3, 0, 1] ![2, 3, 0, 3]) ∧
  (edgeG ![1, 0, 2, 0] ![3, 0, 2, 0] ∧ ¬ edgeGs ![1, 0, 2, 0] ![3, 0, 2, 0])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem prove_claim_6 : claim_6 := by
  unfold claim_6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cliqueG; decide
  · decide
  · unfold edgeGs; decide
  · unfold edgeG edgeGs; decide
  · unfold edgeG edgeGs; decide
  · unfold edgeG edgeGs; decide
  · unfold edgeG edgeGs; decide

/-- 12-dimensional construction conclusion in clique form. -/
def claim_7 : Prop :=
  cliqueGs (substSet tableB tableT) ∧ (substSet tableB tableT).card = 2^12

theorem prove_claim_7 : claim_7 := by
  have h4 := prove_claim_4
  obtain ⟨hS0, hS0p, hS1, hS2, hS3, hdisj4, h02, h0p2, h13⟩ := h4
  have hGs : ∀ s, cliqueGs (tableB s) := by
    intro s
    fin_cases s
    · exact hS0
    · exact hS0p
    · exact hS1
    · exact hS2
    · exact hS3
  have hdisj : ∀ s t, s ≠ t → Disjoint (tableB s) (tableB t) := by
    intro s t hst
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact hdisj4 s t hst
  have hcard0 : (tableB 0).card = 12 := by decide
  have hcard1 : (tableB 1).card = 12 := by decide
  have hcard2 : (tableB 2).card = 12 := by decide
  have hcard3 : (tableB 3).card = 4 := by decide
  have hcard4 : (tableB 4).card = 4 := by decide
  refine ⟨?_, ?_⟩
  · exact prove_claim_1 4 tableB hGs hdisj h02 h0p2 h13
  · have hcard := prove_claim_2 4 tableB 12 12 4 4 hdisj hcard0 hcard1 hcard2 hcard3 hcard4
    rw [hcard]
    norm_num

def subst10Fun (p : Fin 4 → Fin 6) (w1 w2 : Fin 4 → ZMod 4) : Fin 10 → ZMod 4 :=
  ![val6 (p 0), w1 0, w1 1, w1 2, w1 3, w2 0, w2 1, w2 2, w2 3, val6 (p 3)]

def subst10Set : Finset (Fin 10 → ZMod 4) :=
  pats10.biUnion (fun p => (block6 (p 1) ×ˢ block6 (p 2)).image
    (fun ww => subst10Fun p ww.1 ww.2))

/-- 10-dimensional construction conclusion in clique form. -/
def claim_8 : Prop :=
  cliqueGs subst10Set ∧ subst10Set.card = 2^10

end Audit.A2693
