import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492

noncomputable def harmonicNum (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 1)

theorem harmonicNum_zero : harmonicNum 0 = 0 := by
  simp [harmonicNum]

theorem harmonicNum_succ (k : ℕ) :
    harmonicNum (k + 1) = harmonicNum k + 1 / ((k : ℝ) + 1) := by
  simp [harmonicNum, Finset.sum_range_succ]

theorem harmonicNum_nonneg (k : ℕ) : 0 ≤ harmonicNum k := by
  unfold harmonicNum
  apply Finset.sum_nonneg
  intro i _
  positivity

theorem harmonicNum_one : harmonicNum 1 = 1 := by
  simp [harmonicNum]

theorem harmonicNum_two : harmonicNum 2 = 3 / 2 := by
  simp [harmonicNum, Finset.sum_range_succ]
  norm_num

theorem harmonicNum_three : harmonicNum 3 = 11 / 6 := by
  simp [harmonicNum, Finset.sum_range_succ]
  norm_num

theorem harmonicNum_mono {a b : ℕ} (h : a ≤ b) : harmonicNum a ≤ harmonicNum b := by
  unfold harmonicNum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro i _ _
    positivity

theorem harmonicNum_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ harmonicNum k := by
  calc (1 : ℝ) = harmonicNum 1 := harmonicNum_one.symm
    _ ≤ harmonicNum k := harmonicNum_mono hk

theorem harmonicNum_pos {k : ℕ} (hk : 1 ≤ k) : 0 < harmonicNum k := by
  linarith [harmonicNum_ge_one hk]

theorem harmonicNum_sum_id (m : ℕ) :
    ∑ s ∈ Finset.range m, harmonicNum (s + 1) =
      ((m : ℝ) + 1) * (harmonicNum (m + 1) - 1) := by
  induction m with
  | zero => simp [harmonicNum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, harmonicNum_succ (k + 1)]
    push_cast
    have hpos : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hpos]
    ring

theorem harmonicNum_sub_one_le_sqrt (m : ℕ) :
    harmonicNum (m + 1) - 1 ≤ Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp [harmonicNum]
  | succ k ih =>
    rw [harmonicNum_succ (k + 1)]
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤
        Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
        have h1 : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          apply Real.sqrt_le_sqrt
          push_cast; linarith
        have h2 : 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
          have hsq1 : (Real.sqrt ((k + 1 : ℕ) : ℝ) - 1) ^ 2 ≥ 0 := sq_nonneg _
          have hsq2 : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
            Real.sq_sqrt (by positivity)
          nlinarith
        linarith
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have hsq1 : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hsq2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk1
        push_cast at hsq1 ⊢
        nlinarith
      have hsumpos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by
        have : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; linarith)
        have : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
        linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem harmonicNum_sub_one_le_five_sixths_sqrt (m : ℕ) :
    harmonicNum (m + 1) - 1 ≤ (5 / 6 : ℝ) * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp [harmonicNum]
  | succ k ih =>
    rw [harmonicNum_succ (k + 1)]
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤
        (5 / 6 : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have hsq1 : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hsq2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk1
        push_cast at hsq1 ⊢
        nlinarith
      have hsumpos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by
        have : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; linarith)
        have : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
        linarith
      have hkey : 6 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) ≤
          5 * (((k + 1 : ℕ) : ℝ) + 1) := by
        rcases k with _ | _ | _ | k3
        · norm_num
        · push_cast
          have h2 : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          norm_num at h2 ⊢
          linarith
        · push_cast
          have h3 : Real.sqrt 3 ≤ 18 / 10 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          have h2 : Real.sqrt 2 ≤ 15 / 10 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          norm_num at h3 h2 ⊢
          linarith
        · have h1 : Real.sqrt ((k3 + 3 : ℕ) : ℝ) ≤ Real.sqrt ((k3 + 4 : ℕ) : ℝ) := by
            apply Real.sqrt_le_sqrt; push_cast; linarith
          have h2 : 12 * Real.sqrt ((k3 + 4 : ℕ) : ℝ) ≤ 5 * (((k3 + 4 : ℕ) : ℝ) + 1) := by
            have hsq : (Real.sqrt ((k3 + 4 : ℕ) : ℝ)) ^ 2 = ((k3 + 4 : ℕ) : ℝ) :=
              Real.sq_sqrt (by positivity)
            have hnonneg : (0 : ℝ) ≤ Real.sqrt ((k3 + 4 : ℕ) : ℝ) := Real.sqrt_nonneg _
            have hk3 : (0 : ℝ) ≤ (k3 : ℝ) := Nat.cast_nonneg k3
            push_cast at hsq ⊢
            nlinarith
          push_cast at h1 h2 ⊢
          ring_nf at h1 h2 ⊢; linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem harmonicNum_unbounded (B : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ B ≤ harmonicNum k := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨N, hN⟩ := ht B
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  exact hN (max N 1) (le_max_left _ _)

def absLoss (y yHat : ℝ) : ℝ := |y - yHat|

def sqLoss (y yHat : ℝ) : ℝ := (y - yHat) ^ 2

noncomputable def classLoss (y yHat : ℝ) : ℝ := if y = yHat then 0 else 1

def IsStrictIncInt {T : ℕ} (a : Fin T → ℤ) : Prop :=
  ∀ i j : Fin T, i < j → a i < a j

def IsNonIncReal {T : ℕ} (b : Fin T → ℝ) : Prop :=
  ∀ i j : Fin T, i ≤ j → b j ≤ b i

def seqLoss (ℓ : ℝ → ℝ → ℝ) {T : ℕ} (a : Fin T → ℤ) (b : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, ℓ (a i) (b i)

noncomputable def spread (ℓ : ℝ → ℝ → ℝ) (m : ℝ) : ℕ :=
  sInf {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
    IsStrictIncInt a → IsNonIncReal b → m ≤ seqLoss ℓ a b}

theorem strictIncInt_sub_ge {T : ℕ} {a : Fin T → ℤ} (ha : IsStrictIncInt a)
    {i j : Fin T} (hij : i ≤ j) : (j.1 : ℤ) - (i.1 : ℤ) ≤ a j - a i := by
  have hle : i.1 ≤ j.1 := hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  clear hij hle
  induction d generalizing j with
  | zero =>
    have hEq : j = i := Fin.ext (by omega)
    subst hEq; simp
  | succ d ih =>
    have hj1 : i.1 + d < T := by have := j.2; omega
    let j' : Fin T := ⟨i.1 + d, hj1⟩
    have hlt : j' < j := by show i.1 + d < j.1; omega
    have hstep : a j' + 1 ≤ a j := ha j' j hlt
    have hprev := ih (j := j') rfl
    have hjval : (j.1 : ℤ) = (j'.1 : ℤ) + 1 := by
      show (j.1 : ℤ) = ((i.1 + d : ℕ) : ℤ) + 1
      omega
    linarith

theorem absLoss_pair_lb {T : ℕ} {a : Fin T → ℤ} {b : Fin T → ℝ}
    (ha : IsStrictIncInt a) (hb : IsNonIncReal b) {i j : Fin T} (hij : i ≤ j) :
    ((j.1 : ℝ) - (i.1 : ℝ)) ≤ absLoss (a i) (b i) + absLoss (a j) (b j) := by
  unfold absLoss
  have h1 : ((j.1 : ℝ) - (i.1 : ℝ)) ≤ (a j : ℝ) - (a i : ℝ) := by
    exact_mod_cast strictIncInt_sub_ge ha hij
  have h2 : b j ≤ b i := hb i j hij
  linarith [neg_le_abs ((a i : ℝ) - b i), le_abs_self ((a j : ℝ) - b j)]

theorem sqLoss_pair_lb {T : ℕ} {a : Fin T → ℤ} {b : Fin T → ℝ}
    (ha : IsStrictIncInt a) (hb : IsNonIncReal b) {i j : Fin T} (hij : i ≤ j) :
    ((j.1 : ℝ) - (i.1 : ℝ)) ^ 2 / 2 ≤ sqLoss (a i) (b i) + sqLoss (a j) (b j) := by
  unfold sqLoss
  have h1 : ((j.1 : ℝ) - (i.1 : ℝ)) ≤ (a j : ℝ) - (a i : ℝ) := by
    exact_mod_cast strictIncInt_sub_ge ha hij
  have h2 : b j ≤ b i := hb i j hij
  have hnn : (0 : ℝ) ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
    have : i.1 ≤ j.1 := hij
    have : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr this
    linarith
  have hsum : (j.1 : ℝ) - (i.1 : ℝ) ≤ (b i - (a i : ℝ)) + ((a j : ℝ) - b j) := by linarith
  have hcs : ((b i - (a i : ℝ)) + ((a j : ℝ) - b j)) ^ 2 / 2 ≤
      ((a i : ℝ) - b i) ^ 2 + ((a j : ℝ) - b j) ^ 2 := by
    nlinarith [sq_nonneg ((b i - (a i : ℝ)) - ((a j : ℝ) - b j))]
  nlinarith

theorem sum_fin_odd_pair (n : ℕ) (f : Fin (2 * n + 1) → ℝ) :
    ∑ k : Fin (2 * n + 1), f k =
      f ⟨n, by omega⟩ +
      ∑ i : Fin n, (f ⟨i.1, by omega⟩ + f ⟨2 * n - i.1, by omega⟩) := by
  let g : ℕ → ℝ := fun k => if h : k < 2 * n + 1 then f ⟨k, h⟩ else 0
  have hL : ∑ k : Fin (2 * n + 1), f k = ∑ k ∈ Finset.range (2 * n + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (2 * n + 1)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [g, k.2, ↓reduceDIte]
  have hR : ∑ i : Fin n, (f ⟨i.1, by omega⟩ + f ⟨2 * n - i.1, by omega⟩) =
      ∑ i ∈ Finset.range n, (g i + g (2 * n - i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g i + g (2 * n - i)) n]
    apply Finset.sum_congr rfl
    intro i _
    have hi1 : i.1 < 2 * n + 1 := by omega
    have hi2 : 2 * n - i.1 < 2 * n + 1 := by omega
    simp only [g, hi1, hi2, ↓reduceDIte]
  rw [hL, hR]
  have h1 : Finset.range (2 * n + 1) =
      (Finset.range n ∪ {n}) ∪ (Finset.Ico (n + 1) (2 * n + 1)) := by
    ext x; simp [Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_union, Finset.sum_union]
  · simp only [Finset.sum_singleton]
    have hgn : g n = f ⟨n, by omega⟩ := by simp only [g, show n < 2 * n + 1 by omega, ↓reduceDIte]
    have hright : ∑ x ∈ Finset.Ico (n + 1) (2 * n + 1), g x =
        ∑ i ∈ Finset.range n, g (2 * n - i) := by
      symm
      apply Finset.sum_bij (fun i _ => 2 * n - i)
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ hi₁ i₂ hi₂ hEq
        rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro b hb; rw [Finset.mem_Ico] at hb
        refine ⟨2 * n - b, by rw [Finset.mem_range]; omega, by omega⟩
      · intro i _; rfl
    rw [hgn, hright, Finset.sum_add_distrib]
    ring
  · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx
    rw [Finset.mem_Ico] at hy
    omega

/-- Lemma 3.1 (printed): spread bounds for absolute and squared loss. -/
def claim_5 : Prop :=
  (∀ m : ℕ, 1 ≤ m → (spread absLoss (m : ℝ) : ℝ) ≤ Real.sqrt (5 * (m : ℝ))) ∧
  (∀ m : ℕ, 1 ≤ m → (spread sqLoss (m : ℝ) : ℝ) ≤ (14 * (m : ℝ)) ^ ((1 : ℝ) / 3))

/-- Lemma A.1: For odd T = 2n + 1, A = (0..2n), B = (n..n) minimizes absLoss and sqLoss. -/
def claim_17 : Prop :=
  ∀ n : ℕ,
    let A : Fin (2 * n + 1) → ℤ := fun i => (i.1 : ℤ)
    let B : Fin (2 * n + 1) → ℝ := fun _ => (n : ℝ)
    IsStrictIncInt A ∧ IsNonIncReal B ∧
    (∀ (a : Fin (2 * n + 1) → ℤ) (b : Fin (2 * n + 1) → ℝ),
      IsStrictIncInt a → IsNonIncReal b →
      seqLoss absLoss A B ≤ seqLoss absLoss a b ∧
      seqLoss sqLoss A B ≤ seqLoss sqLoss a b)

theorem prove_claim_17 : claim_17 := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact Int.ofNat_lt.mpr hij
  · intro i j _
    exact le_rfl
  · intro a b ha hb
    constructor
    · unfold seqLoss
      rw [sum_fin_odd_pair n (fun k => absLoss (↑(k.1 : ℤ)) (n : ℝ)),
          sum_fin_odd_pair n (fun k => absLoss (a k) (b k))]
      have hmid : absLoss (↑(n : ℤ)) (n : ℝ) ≤ absLoss (a ⟨n, by omega⟩) (b ⟨n, by omega⟩) := by
        simp [absLoss, abs_nonneg]
      have hpair : ∑ i : Fin n,
          (absLoss (↑(i.1 : ℤ)) (n : ℝ) + absLoss (↑((2 * n - i.1 : ℕ) : ℤ)) (n : ℝ)) ≤
          ∑ i : Fin n,
          (absLoss (a ⟨i.1, by omega⟩) (b ⟨i.1, by omega⟩) +
           absLoss (a ⟨2 * n - i.1, by omega⟩) (b ⟨2 * n - i.1, by omega⟩)) := by
        apply Finset.sum_le_sum
        intro i _
        have hij : (⟨i.1, by omega⟩ : Fin (2 * n + 1)) ≤ ⟨2 * n - i.1, by omega⟩ := by
          show i.1 ≤ 2 * n - i.1; omega
        have hlb := absLoss_pair_lb ha hb hij
        have hlhs : absLoss (↑(i.1 : ℤ)) (n : ℝ) + absLoss (↑((2 * n - i.1 : ℕ) : ℤ)) (n : ℝ) =
            ((2 * n - i.1 : ℕ) : ℝ) - (i.1 : ℝ) := by
          unfold absLoss
          have hi : (i.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          have h2n : (n : ℝ) ≤ ((2 * n - i.1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hsub : ((2 * n - i.1 : ℕ) : ℝ) = 2 * (n : ℝ) - (i.1 : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [abs_of_nonpos (by push_cast; linarith), abs_of_nonneg (by push_cast; linarith)]
          push_cast; linarith
        rw [hlhs]
        exact hlb
      linarith
    · unfold seqLoss
      rw [sum_fin_odd_pair n (fun k => sqLoss (↑(k.1 : ℤ)) (n : ℝ)),
          sum_fin_odd_pair n (fun k => sqLoss (a k) (b k))]
      have hmid : sqLoss (↑(n : ℤ)) (n : ℝ) ≤ sqLoss (a ⟨n, by omega⟩) (b ⟨n, by omega⟩) := by
        simp [sqLoss, sq_nonneg]
      have hpair : ∑ i : Fin n,
          (sqLoss (↑(i.1 : ℤ)) (n : ℝ) + sqLoss (↑((2 * n - i.1 : ℕ) : ℤ)) (n : ℝ)) ≤
          ∑ i : Fin n,
          (sqLoss (a ⟨i.1, by omega⟩) (b ⟨i.1, by omega⟩) +
           sqLoss (a ⟨2 * n - i.1, by omega⟩) (b ⟨2 * n - i.1, by omega⟩)) := by
        apply Finset.sum_le_sum
        intro i _
        have hij : (⟨i.1, by omega⟩ : Fin (2 * n + 1)) ≤ ⟨2 * n - i.1, by omega⟩ := by
          show i.1 ≤ 2 * n - i.1; omega
        have hlb := sqLoss_pair_lb ha hb hij
        have hlhs : sqLoss (↑(i.1 : ℤ)) (n : ℝ) + sqLoss (↑((2 * n - i.1 : ℕ) : ℤ)) (n : ℝ) =
            (((2 * n - i.1 : ℕ) : ℝ) - (i.1 : ℝ)) ^ 2 / 2 := by
          unfold sqLoss
          have hsub : ((2 * n - i.1 : ℕ) : ℝ) = 2 * (n : ℝ) - (i.1 : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast
          rw [hsub]
          ring
        rw [hlhs]
        exact hlb
      linarith

theorem spread_absLoss_nonempty (m : ℝ) :
    {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
      IsStrictIncInt a → IsNonIncReal b → m ≤ seqLoss absLoss a b}.Nonempty := by
  obtain ⟨N, hN⟩ := exists_nat_gt m
  refine ⟨2 * N + 1, fun a b ha hb => ?_⟩
  have hmin := ((prove_claim_17 N).2.2 a b ha hb).1
  have hval : (N : ℝ) ≤ seqLoss absLoss (fun i : Fin (2 * N + 1) => (i.1 : ℤ)) (fun _ => (N : ℝ)) := by
    unfold seqLoss
    rw [sum_fin_odd_pair N]
    have hmid : 0 ≤ absLoss (↑(N : ℤ)) (N : ℝ) := abs_nonneg _
    have hsum : (N : ℝ) ≤ ∑ i : Fin N,
        (absLoss (↑(i.1 : ℤ)) (N : ℝ) + absLoss (↑((2 * N - i.1 : ℕ) : ℤ)) (N : ℝ)) := by
      have hterm : ∀ i : Fin N, (1 : ℝ) ≤
          absLoss (↑(i.1 : ℤ)) (N : ℝ) + absLoss (↑((2 * N - i.1 : ℕ) : ℤ)) (N : ℝ) := by
        intro i
        unfold absLoss
        have hi : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.2
        have h1 : (1 : ℝ) ≤ |(↑(i.1 : ℤ) : ℝ) - (N : ℝ)| := by
          rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
        have h2 : (0 : ℝ) ≤ |(↑((2 * N - i.1 : ℕ) : ℤ) : ℝ) - (N : ℝ)| := abs_nonneg _
        linarith
      calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hterm i)
    linarith
  linarith

theorem refute_claim_5 : ¬ claim_5 := by
  intro ⟨h1, _⟩
  have h3 := h1 3 (by omega)
  have hge4 : 4 ≤ spread absLoss (3 : ℝ) := by
    unfold spread
    apply le_csInf (spread_absLoss_nonempty 3)
    intro T hT
    by_contra hlt
    push Not at hlt
    have hTle : T ≤ 3 := by omega
    let a : Fin T → ℤ := fun i => (i.1 : ℤ)
    let b : Fin T → ℝ := fun _ => (1 : ℝ)
    have ha : IsStrictIncInt a := fun i j hij => Int.ofNat_lt.mpr hij
    have hb : IsNonIncReal b := fun _ _ _ => le_rfl
    have hloss := hT a b ha hb
    have hlt3 : seqLoss absLoss a b < 3 := by
      unfold seqLoss absLoss a b
      interval_cases T
      · simp
      · simp
      · simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_three]; norm_num
    linarith
  have h4r : (4 : ℝ) ≤ (spread absLoss (3 : ℝ) : ℝ) := by exact_mod_cast hge4
  have hsq : (4 : ℝ) ≤ Real.sqrt (5 * (3 : ℝ)) := le_trans h4r h3
  have hlt4 : Real.sqrt (5 * (3 : ℝ)) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem spread_length_le_of_faithful {ℓ : ℝ → ℝ → ℝ}
    (hnn : ∀ x y, 0 ≤ ℓ x y)
    (hfaith : ∀ x y, ℓ x y = 0 → x = y)
    {m : ℝ}
    (hne : {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
      IsStrictIncInt a → IsNonIncReal b → m ≤ seqLoss ℓ a b}.Nonempty)
    {T : ℕ} (hT2 : 2 ≤ T)
    {a : Fin T → ℤ} {b : Fin T → ℝ}
    (ha : IsStrictIncInt a) (hb : IsNonIncReal b)
    (hloss : seqLoss ℓ a b ≤ m) : T ≤ spread ℓ m := by
  by_contra hgt
  push Not at hgt
  set S := spread ℓ m
  have hSmem : ∀ (a' : Fin S → ℤ) (b' : Fin S → ℝ),
      IsStrictIncInt a' → IsNonIncReal b' → m ≤ seqLoss ℓ a' b' :=
    Nat.sInf_mem hne
  have hSle : S + 1 ≤ T := hgt
  let i0 : Fin T := ⟨0, by omega⟩
  let i1 : Fin T := ⟨1, by omega⟩
  have hlt01 : i0 < i1 := by show 0 < 1; omega
  have hne_or : (a i0 : ℝ) ≠ b i0 ∨ (a i1 : ℝ) ≠ b i1 := by
    by_contra hboth
    push Not at hboth
    have ha01 : (a i0 : ℝ) < (a i1 : ℝ) := by exact_mod_cast ha i0 i1 hlt01
    have hb01 : b i1 ≤ b i0 := hb i0 i1 (le_of_lt hlt01)
    linarith
  obtain ⟨j, hjne⟩ : ∃ j : Fin T, (a j : ℝ) ≠ b j := by
    rcases hne_or with h | h
    · exact ⟨i0, h⟩
    · exact ⟨i1, h⟩
  have hposj : 0 < ℓ (a j) (b j) := by
    have h0 := hnn (a j) (b j)
    rcases eq_or_lt_of_le h0 with heq | hlt
    · exact absurd (hfaith _ _ heq.symm) hjne
    · exact hlt
  let f : Fin S → Fin T := fun k =>
    if hk : k.1 < j.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  have hf_strict : ∀ u v : Fin S, u < v → f u < f v := by
    intro u v huv
    dsimp only [f]
    split_ifs with h1 h2 h3
    · exact huv
    · show u.1 < v.1 + 1; have : u.1 < v.1 := huv; omega
    · exfalso; have : u.1 < v.1 := huv; omega
    · show u.1 + 1 < v.1 + 1; have : u.1 < v.1 := huv; omega
  have hf_mono : ∀ u v : Fin S, u ≤ v → f u ≤ f v := by
    intro u v huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hf_strict u v hlt)
  have hf_inj : Function.Injective f := by
    intro u v huv
    rcases lt_trichotomy u v with h | h | h
    · exact absurd huv (ne_of_lt (hf_strict u v h))
    · exact h
    · exact absurd huv.symm (ne_of_lt (hf_strict v u h))
  have hj_not_mem : j ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk
    have hval : (f k).1 = j.1 := congrArg Fin.val hk
    dsimp only [f] at hval
    split_ifs at hval with h1 <;> simp at hval <;> omega
  have hsub_loss : m ≤ seqLoss ℓ (a ∘ f) (b ∘ f) :=
    hSmem (a ∘ f) (b ∘ f)
      (fun u v huv => ha (f u) (f v) (hf_strict u v huv))
      (fun u v huv => hb (f u) (f v) (hf_mono u v huv))
  have hsum_img : seqLoss ℓ (a ∘ f) (b ∘ f) = ∑ x ∈ Finset.univ.image f, ℓ (a x) (b x) := by
    unfold seqLoss
    rw [Finset.sum_image (fun u _ v _ h => hf_inj h)]
    rfl
  have hsum_ins : ∑ x ∈ insert j (Finset.univ.image f), ℓ (a x) (b x) ≤ seqLoss ℓ a b := by
    unfold seqLoss
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro x _ _
    exact hnn _ _
  rw [Finset.sum_insert hj_not_mem, ← hsum_img] at hsum_ins
  linarith

theorem sum_fin_peel_ends (T : ℕ) (f : Fin (T + 2) → ℝ) :
    ∑ i : Fin (T + 2), f i =
      f ⟨0, by omega⟩ + f ⟨T + 1, by omega⟩ +
      ∑ k : Fin T, f ⟨k.1 + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (0 : Fin (T + 2)) = ⟨0, by omega⟩ := rfl
  have hlast : (Fin.last T).succ = (⟨T + 1, by omega⟩ : Fin (T + 2)) := Fin.ext rfl
  have hinner : ∑ x : Fin T, f x.castSucc.succ = ∑ k : Fin T, f ⟨k.1 + 1, by omega⟩ := by
    apply Finset.sum_congr rfl; intro k _; rfl
  rw [h0, hlast, hinner]
  ring

theorem absLoss_seq_lb : ∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
    IsStrictIncInt a → IsNonIncReal b →
    ((T : ℝ) ^ 2 - 1) / 4 ≤ seqLoss absLoss a b := by
  intro T
  induction T using Nat.twoStepInduction with
  | zero =>
    intro a b _ _
    simp [seqLoss]; norm_num
  | one =>
    intro a b _ _
    simp [seqLoss, absLoss, abs_nonneg]
  | more T ih _ =>
    intro a b ha hb
    unfold seqLoss
    rw [sum_fin_peel_ends T (fun i => absLoss (a i) (b i))]
    have houter : ((T + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) ≤
        absLoss (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) +
        absLoss (a ⟨T + 1, by omega⟩) (b ⟨T + 1, by omega⟩) :=
      absLoss_pair_lb (i := (⟨0, by omega⟩ : Fin (T + 2))) (j := (⟨T + 1, by omega⟩ : Fin (T + 2))) ha hb (by show 0 ≤ T + 1; omega)
    let a' : Fin T → ℤ := fun k => a ⟨k.1 + 1, by omega⟩
    let b' : Fin T → ℝ := fun k => b ⟨k.1 + 1, by omega⟩
    have ha' : IsStrictIncInt a' := fun u v huv => ha _ _ (show u.1 + 1 < v.1 + 1 by have : u.1 < v.1 := huv; omega)
    have hb' : IsNonIncReal b' := fun u v huv => hb _ _ (show u.1 + 1 ≤ v.1 + 1 by have : u.1 ≤ v.1 := huv; omega)
    have hinner := ih a' b' ha' hb'
    unfold seqLoss at hinner
    have halg : (((T + 2 : ℕ) : ℝ) ^ 2 - 1) / 4 =
        (((T + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) + ((T : ℝ) ^ 2 - 1) / 4 := by
      push_cast; ring
    have hinner' : ((T : ℝ) ^ 2 - 1) / 4 ≤ ∑ k : Fin T, absLoss (a ⟨k.1 + 1, by omega⟩) (b ⟨k.1 + 1, by omega⟩) := hinner
    change (((T + 2 : ℕ) : ℝ) ^ 2 - 1) / 4 ≤ _
    rw [halg]; exact add_le_add houter hinner'
theorem sqLoss_seq_lb : ∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
    IsStrictIncInt a → IsNonIncReal b →
    ((T : ℝ) ^ 3 - (T : ℝ)) / 12 ≤ seqLoss sqLoss a b := by
  intro T
  induction T using Nat.twoStepInduction with
  | zero =>
    intro a b _ _
    simp [seqLoss]
  | one =>
    intro a b _ _
    simp [seqLoss, sqLoss, sq_nonneg]
  | more T ih _ =>
    intro a b ha hb
    unfold seqLoss
    rw [sum_fin_peel_ends T (fun i => sqLoss (a i) (b i))]
    have houter : (((T + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ^ 2 / 2 ≤
        sqLoss (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) +
        sqLoss (a ⟨T + 1, by omega⟩) (b ⟨T + 1, by omega⟩) :=
      sqLoss_pair_lb (i := (⟨0, by omega⟩ : Fin (T + 2))) (j := (⟨T + 1, by omega⟩ : Fin (T + 2))) ha hb (by show 0 ≤ T + 1; omega)
    let a' : Fin T → ℤ := fun k => a ⟨k.1 + 1, by omega⟩
    let b' : Fin T → ℝ := fun k => b ⟨k.1 + 1, by omega⟩
    have ha' : IsStrictIncInt a' := fun u v huv => ha _ _ (show u.1 + 1 < v.1 + 1 by have : u.1 < v.1 := huv; omega)
    have hb' : IsNonIncReal b' := fun u v huv => hb _ _ (show u.1 + 1 ≤ v.1 + 1 by have : u.1 ≤ v.1 := huv; omega)
    have hinner := ih a' b' ha' hb'
    unfold seqLoss at hinner
    have halg : (((T + 2 : ℕ) : ℝ) ^ 3 - ((T + 2 : ℕ) : ℝ)) / 12 =
        (((T + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ^ 2 / 2 + ((T : ℝ) ^ 3 - (T : ℝ)) / 12 := by
      push_cast; ring
    change (((T + 2 : ℕ) : ℝ) ^ 3 - ((T + 2 : ℕ) : ℝ)) / 12 ≤ _
    linarith
theorem absLoss_gap_lb {L m : ℕ} (hL : 1 ≤ L)
    {a : Fin (L + 1) → ℤ} {b : Fin (L + 1) → ℝ}
    (ha : IsStrictIncInt a) (hb : IsNonIncReal b)
    (hgap : (L : ℤ) + (m : ℤ) ≤ a ⟨L, by omega⟩ - a ⟨0, by omega⟩) :
    (L : ℝ) ^ 2 / 4 + (m : ℝ) ≤ seqLoss absLoss a b := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  unfold seqLoss
  rw [sum_fin_peel_ends L' (fun i => absLoss (a i) (b i))]
  have houter : (L' + 1 : ℝ) + (m : ℝ) ≤
      absLoss (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) +
      absLoss (a ⟨L' + 1, by omega⟩) (b ⟨L' + 1, by omega⟩) := by
    unfold absLoss
    have h1 : (L' + 1 : ℝ) + (m : ℝ) ≤ (a ⟨L' + 1, by omega⟩ : ℝ) - (a ⟨0, by omega⟩ : ℝ) := by
      exact_mod_cast hgap
    have h2 : b ⟨L' + 1, by omega⟩ ≤ b ⟨0, by omega⟩ := hb _ _ (show (0 : ℕ) ≤ L' + 1 by omega)
    linarith [neg_le_abs ((a ⟨0, by omega⟩ : ℝ) - b ⟨0, by omega⟩),
              le_abs_self ((a ⟨L' + 1, by omega⟩ : ℝ) - b ⟨L' + 1, by omega⟩)]
  let a' : Fin L' → ℤ := fun k => a ⟨k.1 + 1, by omega⟩
  let b' : Fin L' → ℝ := fun k => b ⟨k.1 + 1, by omega⟩
  have ha' : IsStrictIncInt a' := fun u v huv => ha _ _ (show u.1 + 1 < v.1 + 1 by have : u.1 < v.1 := huv; omega)
  have hb' : IsNonIncReal b' := fun u v huv => hb _ _ (show u.1 + 1 ≤ v.1 + 1 by have : u.1 ≤ v.1 := huv; omega)
  have hinner := absLoss_seq_lb L' a' b' ha' hb'
  unfold seqLoss at hinner
  push_cast at houter ⊢
  nlinarith

theorem sqLoss_gap_lb {L m : ℕ} (hL : 1 ≤ L)
    {a : Fin (L + 1) → ℤ} {b : Fin (L + 1) → ℝ}
    (ha : IsStrictIncInt a) (hb : IsNonIncReal b)
    (hgap : (L : ℤ) + (m : ℤ) ≤ a ⟨L, by omega⟩ - a ⟨0, by omega⟩) :
    ((L : ℝ) + (m : ℝ)) ^ 2 / 2 + (((L : ℝ) - 1) ^ 3 - ((L : ℝ) - 1)) / 12 ≤
      seqLoss sqLoss a b := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
  unfold seqLoss
  rw [sum_fin_peel_ends L' (fun i => sqLoss (a i) (b i))]
  have houter : ((L' + 1 : ℝ) + (m : ℝ)) ^ 2 / 2 ≤
      sqLoss (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) +
      sqLoss (a ⟨L' + 1, by omega⟩) (b ⟨L' + 1, by omega⟩) := by
    unfold sqLoss
    have h1 : (L' + 1 : ℝ) + (m : ℝ) ≤ (a ⟨L' + 1, by omega⟩ : ℝ) - (a ⟨0, by omega⟩ : ℝ) := by
      exact_mod_cast hgap
    have h2 : b ⟨L' + 1, by omega⟩ ≤ b ⟨0, by omega⟩ := hb _ _ (show (0 : ℕ) ≤ L' + 1 by omega)
    have hnn : (0 : ℝ) ≤ (L' + 1 : ℝ) + (m : ℝ) := by positivity
    have hsum : (L' + 1 : ℝ) + (m : ℝ) ≤
        (b ⟨0, by omega⟩ - (a ⟨0, by omega⟩ : ℝ)) + ((a ⟨L' + 1, by omega⟩ : ℝ) - b ⟨L' + 1, by omega⟩) := by
      linarith
    have hcs : ((b ⟨0, by omega⟩ - (a ⟨0, by omega⟩ : ℝ)) +
        ((a ⟨L' + 1, by omega⟩ : ℝ) - b ⟨L' + 1, by omega⟩)) ^ 2 / 2 ≤
        ((a ⟨0, by omega⟩ : ℝ) - b ⟨0, by omega⟩) ^ 2 +
        ((a ⟨L' + 1, by omega⟩ : ℝ) - b ⟨L' + 1, by omega⟩) ^ 2 := by
      nlinarith [sq_nonneg ((b ⟨0, by omega⟩ - (a ⟨0, by omega⟩ : ℝ)) -
        ((a ⟨L' + 1, by omega⟩ : ℝ) - b ⟨L' + 1, by omega⟩))]
    nlinarith
  let a' : Fin L' → ℤ := fun k => a ⟨k.1 + 1, by omega⟩
  let b' : Fin L' → ℝ := fun k => b ⟨k.1 + 1, by omega⟩
  have ha' : IsStrictIncInt a' := fun u v huv => ha _ _ (show u.1 + 1 < v.1 + 1 by have : u.1 < v.1 := huv; omega)
  have hb' : IsNonIncReal b' := fun u v huv => hb _ _ (show u.1 + 1 ≤ v.1 + 1 by have : u.1 ≤ v.1 := huv; omega)
  have hinner := sqLoss_seq_lb L' a' b' ha' hb'
  unfold seqLoss at hinner
  push_cast at houter ⊢
  nlinarith

theorem shift_inv_monotone_const_consec {ℓ : ℝ → ℝ → ℝ}
    (hshift : ∀ x y c, ℓ (x + c) (y + c) = ℓ x y)
    (hmono : ∀ x y₁ y₂, |x - y₁| ≤ |x - y₂| → ℓ x y₁ ≤ ℓ x y₂)
    {T : ℕ} (hT : 1 ≤ T)
    {a : Fin T → ℤ} {b : Fin T → ℝ}
    (ha : IsStrictIncInt a) (hb : IsNonIncReal b) :
    ∃ bStar : ℝ, seqLoss ℓ (fun i : Fin T => (i.1 : ℤ)) (fun _ => bStar) ≤ seqLoss ℓ a b := by
  by_cases hall_gt : ∀ i : Fin T, b i < (a i : ℝ)
  · refine ⟨b ⟨0, by omega⟩ - (a ⟨0, by omega⟩ : ℝ), ?_⟩
    unfold seqLoss
    apply Finset.sum_le_sum
    intro i _
    have hshift_i : ℓ ((i.1 : ℤ) : ℝ) (b ⟨0, by omega⟩ - (a ⟨0, by omega⟩ : ℝ)) =
        ℓ ((a ⟨0, by omega⟩ : ℝ) + (i.1 : ℝ)) (b ⟨0, by omega⟩) := by
      have := hshift ((i.1 : ℤ) : ℝ) (b ⟨0, by omega⟩ - (a ⟨0, by omega⟩ : ℝ)) (a ⟨0, by omega⟩ : ℝ)
      rw [← this]; congr 1 <;> push_cast <;> ring
    have hshift_i2 : ℓ ((a ⟨0, by omega⟩ : ℝ) + (i.1 : ℝ)) (b ⟨0, by omega⟩) =
        ℓ (a i : ℝ) (b ⟨0, by omega⟩ + ((a i : ℝ) - ((a ⟨0, by omega⟩ : ℝ) + (i.1 : ℝ)))) := by
      have := hshift ((a ⟨0, by omega⟩ : ℝ) + (i.1 : ℝ)) (b ⟨0, by omega⟩)
        ((a i : ℝ) - ((a ⟨0, by omega⟩ : ℝ) + (i.1 : ℝ)))
      rw [← this]; congr 1; ring
    rw [hshift_i, hshift_i2]
    apply hmono
    have hgap : ((i.1 : ℝ) - (0 : ℝ)) ≤ (a i : ℝ) - (a ⟨0, by omega⟩ : ℝ) := by
      exact_mod_cast strictIncInt_sub_ge ha (show (0 : ℕ) ≤ i.1 by omega)
    have hb0 : b i ≤ b ⟨0, by omega⟩ := hb ⟨0, by omega⟩ i (show (0 : ℕ) ≤ i.1 by omega)
    have hlt0 : b ⟨0, by omega⟩ < (a ⟨0, by omega⟩ : ℝ) := hall_gt ⟨0, by omega⟩
    have hlti : b i < (a i : ℝ) := hall_gt i
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · push Not at hall_gt
    let S : Finset (Fin T) := Finset.univ.filter (fun i => (a i : ℝ) ≤ b i)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hall_gt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let iStar : Fin T := S.max' hSne
    have hiStar_mem : (a iStar : ℝ) ≤ b iStar := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    by_cases hlast : iStar.1 + 1 = T
    · refine ⟨b iStar - (a iStar : ℝ) + (iStar.1 : ℝ), ?_⟩
      unfold seqLoss
      apply Finset.sum_le_sum
      intro i _
      have hi_le : i ≤ iStar := by show i.1 ≤ iStar.1; omega
      have hbi : b iStar ≤ b i := hb i iStar hi_le
      have hgap : (iStar.1 : ℝ) - (i.1 : ℝ) ≤ (a iStar : ℝ) - (a i : ℝ) := by
        exact_mod_cast strictIncInt_sub_ge ha hi_le
      have hsh : ℓ ((i.1 : ℤ) : ℝ) (b iStar - (a iStar : ℝ) + (iStar.1 : ℝ)) =
          ℓ (a i : ℝ) ((a i : ℝ) + (b iStar - (a iStar : ℝ) + ((iStar.1 : ℝ) - (i.1 : ℝ)))) := by
        have := hshift ((i.1 : ℤ) : ℝ) (b iStar - (a iStar : ℝ) + (iStar.1 : ℝ))
          ((a i : ℝ) - ((i.1 : ℤ) : ℝ))
        rw [← this]; congr 1 <;> push_cast <;> ring
      rw [hsh]
      apply hmono
      have hi_le_r : (i.1 : ℝ) ≤ (iStar.1 : ℝ) := Nat.cast_le.mpr hi_le
      have h1 : (a i : ℝ) - ((a i : ℝ) + (b iStar - (a iStar : ℝ) + ((iStar.1 : ℝ) - (i.1 : ℝ)))) ≤ 0 := by linarith
      have h2 : (a i : ℝ) - b i ≤ 0 := by linarith
      rw [abs_of_nonpos h1, abs_of_nonpos h2]
      linarith
    · have hnext_lt : iStar.1 + 1 < T := by have := iStar.2; omega
      let iNext : Fin T := ⟨iStar.1 + 1, hnext_lt⟩
      have hiNext_not : iNext ∉ S := by
        intro hmem
        have hle := Finset.le_max' S iNext hmem
        have : iNext.1 ≤ iStar.1 := hle
        dsimp only [iNext] at this; omega
      have hiNext_gt : b iNext < (a iNext : ℝ) := by
        by_contra hle; push Not at hle
        exact hiNext_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      let b0 : ℝ := max (a iStar : ℝ) (b iNext)
      have hb0_ge_a : (a iStar : ℝ) ≤ b0 := le_max_left _ _
      have hb0_ge_bn : b iNext ≤ b0 := le_max_right _ _
      have hb0_le_bs : b0 ≤ b iStar := max_le hiStar_mem (hb iStar iNext (show iStar.1 ≤ iStar.1 + 1 by omega))
      have hb0_le_an : b0 ≤ (a iNext : ℝ) := max_le (by exact_mod_cast le_of_lt (ha iStar iNext (show iStar.1 < iStar.1 + 1 by omega))) (le_of_lt hiNext_gt)
      let c : ℤ := Int.floor b0
      have hc_le : (c : ℝ) ≤ b0 := Int.floor_le b0
      have hc_lt : b0 < (c : ℝ) + 1 := Int.lt_floor_add_one b0
      have ha_le_c : a iStar ≤ c := Int.le_floor.mpr hb0_ge_a
      have hb0_lt_an : b0 < (a iNext : ℝ) := max_lt (by exact_mod_cast ha iStar iNext (show iStar.1 < iStar.1 + 1 by omega)) hiNext_gt
      have hc1_le_an : c + 1 ≤ a iNext := by
        have h1 : (c : ℝ) < (a iNext : ℝ) := lt_of_le_of_lt hc_le hb0_lt_an
        have h2 : c < a iNext := by exact_mod_cast h1
        omega
      refine ⟨b0 - (c : ℝ) + (iStar.1 : ℝ), ?_⟩
      unfold seqLoss
      apply Finset.sum_le_sum
      intro i _
      have hsh : ℓ ((i.1 : ℤ) : ℝ) (b0 - (c : ℝ) + (iStar.1 : ℝ)) =
          ℓ (a i : ℝ) ((a i : ℝ) + (b0 - ((c : ℝ) - (iStar.1 : ℝ) + (i.1 : ℝ)))) := by
        have := hshift ((i.1 : ℤ) : ℝ) (b0 - (c : ℝ) + (iStar.1 : ℝ)) ((a i : ℝ) - ((i.1 : ℤ) : ℝ))
        rw [← this]; congr 1 <;> push_cast <;> ring
      rw [hsh]
      apply hmono
      by_cases hi : i ≤ iStar
      · have hgap : (iStar.1 : ℝ) - (i.1 : ℝ) ≤ (a iStar : ℝ) - (a i : ℝ) := by
          exact_mod_cast strictIncInt_sub_ge ha hi
        have hbi : b iStar ≤ b i := hb i iStar hi
        have hac : (a iStar : ℝ) ≤ (c : ℝ) := by exact_mod_cast ha_le_c
        have hi_le_r : (i.1 : ℝ) ≤ (iStar.1 : ℝ) := Nat.cast_le.mpr hi
        have h1 : (a i : ℝ) - ((a i : ℝ) + (b0 - ((c : ℝ) - (iStar.1 : ℝ) + (i.1 : ℝ)))) ≤ 0 := by linarith
        have h2 : (a i : ℝ) - b i ≤ 0 := by linarith
        rw [abs_of_nonpos h1, abs_of_nonpos h2]
        linarith
      · have hi_ge : iNext ≤ i := by
          show iStar.1 + 1 ≤ i.1
          have : ¬ (i.1 ≤ iStar.1) := hi
          omega
        have hgap : (i.1 : ℝ) - (iNext.1 : ℝ) ≤ (a i : ℝ) - (a iNext : ℝ) := by
          exact_mod_cast strictIncInt_sub_ge ha hi_ge
        have hbi : b i ≤ b iNext := hb iNext i hi_ge
        have hca : (c : ℝ) + 1 ≤ (a iNext : ℝ) := by exact_mod_cast hc1_le_an
        have hinext_val : (iNext.1 : ℝ) = (iStar.1 : ℝ) + 1 := by
          show ((iStar.1 + 1 : ℕ) : ℝ) = (iStar.1 : ℝ) + 1; push_cast; ring
        have hi_ge_r : (iNext.1 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hi_ge
        have h1 : 0 ≤ (a i : ℝ) - ((a i : ℝ) + (b0 - ((c : ℝ) - (iStar.1 : ℝ) + (i.1 : ℝ)))) := by linarith
        have h2 : 0 ≤ (a i : ℝ) - b i := by linarith
        rw [abs_of_nonneg h1, abs_of_nonneg h2]
        linarith

def nextArrival {α : Type} [DecidableEq α] (σ : List α) (i : ℕ) : ℕ :=
  match (List.range σ.length).find? (fun t => decide (i < t ∧ σ[t]? = σ[i]?)) with
  | some t => t
  | none => σ.length

def predError {α : Type} [DecidableEq α] (ℓ : ℝ → ℝ → ℝ) (σ : List α) (h : ℕ → ℝ) : ℝ :=
  ∑ i : Fin σ.length, ℓ (nextArrival σ i.1) (h i.1)

def ValidCacheStep {α : Type} [DecidableEq α] (k : ℕ) (x : α) (C C' : Finset α) : Prop :=
  (x ∈ C ∧ C' = C) ∨
  (x ∉ C ∧ C.card < k ∧ C' = insert x C) ∨
  (x ∉ C ∧ C.card = k ∧ ∃ e ∈ C, C' = insert x (C.erase e))

def ValidCacheTraj {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α)
    (σ : List α) (Cs : Fin (σ.length + 1) → Finset α) : Prop :=
  Cs 0 = C₀ ∧ ∀ i : Fin σ.length, ValidCacheStep k σ[i] (Cs i.castSucc) (Cs i.succ)

def trajCost {α : Type} [DecidableEq α] (σ : List α)
    (Cs : Fin (σ.length + 1) → Finset α) : ℕ :=
  (Finset.univ.filter (fun i : Fin σ.length => σ[i] ∉ Cs i.castSucc)).card

noncomputable def optCost {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α)
    (σ : List α) : ℕ :=
  sInf {c : ℕ | ∃ Cs, ValidCacheTraj k C₀ σ Cs ∧ trajCost σ Cs = c}

theorem validCacheStep_card {α : Type} [DecidableEq α] {k : ℕ} {x : α} {C C' : Finset α}
    (hC : C.card ≤ k) (hstep : ValidCacheStep k x C C') : C'.card ≤ k := by
  rcases hstep with ⟨_, rfl⟩ | ⟨hx, hlt, rfl⟩ | ⟨hx, heq, e, he, rfl⟩
  · exact hC
  · rw [Finset.card_insert_of_notMem hx]; omega
  · have hx' : x ∉ C.erase e := fun h => hx (Finset.mem_of_mem_erase h)
    have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, he⟩
    rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem he]; omega
theorem validCacheStep_exists {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (x : α) {C : Finset α} (hC : C.card ≤ k) :
    ∃ C', ValidCacheStep k x C C' ∧ C'.card ≤ k := by
  by_cases hx : x ∈ C
  · exact ⟨C, Or.inl ⟨hx, rfl⟩, hC⟩
  · by_cases hlt : C.card < k
    · refine ⟨insert x C, Or.inr (Or.inl ⟨hx, hlt, rfl⟩), ?_⟩
      rw [Finset.card_insert_of_notMem hx]; omega
    · have heq : C.card = k := by omega
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      refine ⟨insert x (C.erase e), Or.inr (Or.inr ⟨hx, heq, e, he, rfl⟩), ?_⟩
      have hx' : x ∉ C.erase e := fun h => hx (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem he]; omega

theorem validCacheTraj_exists {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (σ : List α) (C₀ : Finset α), C₀.card ≤ k →
      ∃ Cs, ValidCacheTraj k C₀ σ Cs := by
  intro σ
  induction σ with
  | nil =>
    intro C₀ _
    exact ⟨fun _ => C₀, rfl, fun i => Fin.elim0 i⟩
  | cons x xs ih =>
    intro C₀ hC₀
    obtain ⟨C₁, hstep, hC₁⟩ := validCacheStep_exists hk x hC₀
    obtain ⟨Cs', h0', hsteps'⟩ := ih C₁ hC₁
    refine ⟨Fin.cons C₀ Cs', by simp, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [h0'] using hstep
    · intro j
      simpa using hsteps' j

theorem optCost_le_trajCost {α : Type} [DecidableEq α] {k : ℕ} {C₀ : Finset α}
    {σ : List α} {Cs : Fin (σ.length + 1) → Finset α}
    (h : ValidCacheTraj k C₀ σ Cs) : optCost k C₀ σ ≤ trajCost σ Cs :=
  Nat.sInf_le ⟨Cs, h, rfl⟩

theorem le_optCost {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {C₀ : Finset α} (hC₀ : C₀.card ≤ k) {σ : List α} {m : ℕ}
    (h : ∀ Cs, ValidCacheTraj k C₀ σ Cs → m ≤ trajCost σ Cs) :
    m ≤ optCost k C₀ σ := by
  unfold optCost
  obtain ⟨Cs₀, hCs₀⟩ := validCacheTraj_exists hk σ C₀ hC₀
  have hne : {c : ℕ | ∃ Cs, ValidCacheTraj k C₀ σ Cs ∧ trajCost σ Cs = c}.Nonempty :=
    ⟨trajCost σ Cs₀, Cs₀, hCs₀, rfl⟩
  apply le_csInf hne
  rintro c ⟨Cs, hCs, rfl⟩
  exact h Cs hCs
def phaseStep {α : Type} [DecidableEq α] (k : ℕ) (M S : Finset α) (x : α) :
    Finset α × Finset α × Bool :=
  if x ∈ M then (M, S, false)
  else if M.card = k then ({x}, M, true)
  else (insert x M, S, decide (x ∉ S))

def cleanCountFrom {α : Type} [DecidableEq α] (k : ℕ) :
    Finset α → Finset α → List α → ℕ
  | _, _, [] => 0
  | M, S, x :: xs =>
    let st := phaseStep k M S x
    (if st.2.2 then 1 else 0) + cleanCountFrom k st.1 st.2.1 xs

def cleanCount {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α) (σ : List α) : ℕ :=
  cleanCountFrom k ∅ C₀ σ

theorem card_sdiff_insert_le {α : Type} [DecidableEq α] (A B : Finset α) (x : α) :
    (insert x A \ B).card ≤ (A \ B).card + 1 := by
  by_cases hx : x ∈ B
  · have : insert x A \ B = A \ B := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, hnb⟩
        · exact absurd hx hnb
        · exact ⟨hy, hnb⟩
      · rintro ⟨hy, hnb⟩; exact ⟨Or.inr hy, hnb⟩
    rw [this]; omega
  · have : insert x A \ B = insert x (A \ B) := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, hnb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hnb⟩
      · rintro (rfl | ⟨hy, hnb⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hy, hnb⟩
    rw [this]
    exact Finset.card_insert_le x (A \ B)
theorem card_sdiff_erase_le {α : Type} [DecidableEq α] (A B : Finset α) (e : α) :
    (A \ B.erase e).card ≤ (A \ B).card + 1 := by
  have hsub : A \ B.erase e ⊆ insert e (A \ B) := by
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at hy ⊢
    by_cases hye : y = e
    · exact Or.inl hye
    · exact Or.inr ⟨hy.1, fun hb => hy.2 ⟨hye, hb⟩⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le e (A \ B))

theorem potential_phase_reset {α : Type} [DecidableEq α] {k : ℕ} {M S C : Finset α}
    (hMk : M.card = k) (hCk : C.card ≤ k) :
    (C \ M).card ≤ (C \ (M ∪ S)).card + (M \ C).card := by
  have h1 : (C \ M).card + (C ∩ M).card = C.card := Finset.card_sdiff_add_card_inter C M
  have h2 : (M \ C).card + (M ∩ C).card = M.card := Finset.card_sdiff_add_card_inter M C
  rw [Finset.inter_comm M C] at h2
  omega

theorem potential_step_ineq {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {M S C C' : Finset α} {x : α}
    (hMk : M.card ≤ k) (hCk : C.card ≤ k)
    (hstep : ValidCacheStep k x C C') :
    let st := phaseStep k M S x
    (if st.2.2 then 1 else 0) + ((C' \ (st.1 ∪ st.2.1)).card + (st.1 \ C').card) ≤
      (C \ (M ∪ S)).card + (M \ C).card + 2 * (if x ∉ C then 1 else 0) := by
  have hcore : ∀ (M0 S0 : Finset α), x ∉ M0 →
      (if decide (x ∉ S0) then 1 else 0) +
        ((C' \ (insert x M0 ∪ S0)).card + (insert x M0 \ C').card) ≤
        (C \ (M0 ∪ S0)).card + (M0 \ C).card + 2 * (if x ∉ C then 1 else 0) := by
    intro M0 S0 hxM0
    have hUS : insert x M0 ∪ S0 = insert x (M0 ∪ S0) := Finset.insert_union x M0 S0
    rw [hUS]
    rcases hstep with ⟨hxC, hC'⟩ | ⟨hxC, _, hC'⟩ | ⟨hxC, _, e, _, hC'⟩
    · rw [hC']
      simp only [hxC, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
      have hM_eq : insert x M0 \ C = M0 \ C := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hnc⟩; exact absurd hxC hnc; exact ⟨hy, hnc⟩
        · rintro ⟨hy, hnc⟩; exact ⟨Or.inr hy, hnc⟩
      rw [hM_eq]
      by_cases hxS0 : x ∈ S0
      · simp only [hxS0, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hsub : C \ insert x (M0 ∪ S0) ⊆ C \ (M0 ∪ S0) :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)
        have := Finset.card_le_card hsub
        omega
      · simp only [hxS0, not_false_eq_true, decide_true, ↓reduceIte]
        have hxmem : x ∈ C \ (M0 ∪ S0) := by
          simp [Finset.mem_sdiff, Finset.mem_union, hxC, hxM0, hxS0]
        have heq : C \ insert x (M0 ∪ S0) = (C \ (M0 ∪ S0)).erase x := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hyC, hni⟩
            exact ⟨fun h => hni (Or.inl h), hyC, fun h => hni (Or.inr h)⟩
          · rintro ⟨hne, hyC, hnu⟩
            exact ⟨hyC, by rintro (rfl | h); exact hne rfl; exact hnu h⟩
        rw [heq, Finset.card_erase_of_mem hxmem]
        have hpos : 1 ≤ (C \ (M0 ∪ S0)).card := Finset.one_le_card.mpr ⟨x, hxmem⟩
        omega
    · rw [hC']
      simp only [hxC, not_false_eq_true, ↓reduceIte, mul_one]
      have h1 : insert x C \ insert x (M0 ∪ S0) ⊆ C \ (M0 ∪ S0) := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
        rcases hy with ⟨rfl | hyC, hni⟩
        · exact absurd (Or.inl rfl) hni
        · exact ⟨hyC, fun h => hni (Or.inr h)⟩
      have h2 : insert x M0 \ insert x C ⊆ M0 \ C := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
        rcases hy with ⟨rfl | hyM, hni⟩
        · exact absurd (Or.inl rfl) hni
        · exact ⟨hyM, fun h => hni (Or.inr h)⟩
      have hc1 := Finset.card_le_card h1
      have hc2 := Finset.card_le_card h2
      have hbit : (if decide (x ∉ S0) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    · rw [hC']
      simp only [hxC, not_false_eq_true, ↓reduceIte, mul_one]
      have h1 : insert x (C.erase e) \ insert x (M0 ∪ S0) ⊆ C \ (M0 ∪ S0) := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢
        rcases hy with ⟨rfl | ⟨_, hyC⟩, hni⟩
        · exact absurd (Or.inl rfl) hni
        · exact ⟨hyC, fun h => hni (Or.inr h)⟩
      have h2 : insert x M0 \ insert x (C.erase e) ⊆ M0 \ C.erase e := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
        rcases hy with ⟨rfl | hyM, hni⟩
        · exact absurd (Or.inl rfl) hni
        · exact ⟨hyM, fun h => hni (Or.inr h)⟩
      have hc1 := Finset.card_le_card h1
      have hc2 := le_trans (Finset.card_le_card h2) (card_sdiff_erase_le M0 C e)
      have hbit : (if decide (x ∉ S0) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  by_cases hxM : x ∈ M
  · simp only [phaseStep, hxM, ↓reduceIte, Bool.false_eq_true, zero_add]
    rcases hstep with ⟨_, hC'⟩ | ⟨hxC, _, hC'⟩ | ⟨hxC, _, e, _, hC'⟩
    · rw [hC']; omega
    · rw [hC']
      simp only [hxC, not_false_eq_true, ↓reduceIte, mul_one]
      have h1 : insert x C \ (M ∪ S) = C \ (M ∪ S) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hyC, hnu⟩
          · exact absurd (Or.inl hxM) hnu
          · exact ⟨hyC, hnu⟩
        · rintro ⟨hyC, hnu⟩; exact ⟨Or.inr hyC, hnu⟩
      have h2 : M \ insert x C ⊆ M \ C :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)
      rw [h1]; have := Finset.card_le_card h2; omega
    · rw [hC']
      simp only [hxC, not_false_eq_true, ↓reduceIte, mul_one]
      have h1 : insert x (C.erase e) \ (M ∪ S) ⊆ C \ (M ∪ S) := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_union] at hy ⊢
        rcases hy with ⟨rfl | ⟨_, hyC⟩, hnu⟩
        · exact absurd (Or.inl hxM) hnu
        · exact ⟨hyC, hnu⟩
      have h2 : M \ insert x (C.erase e) ⊆ M \ C.erase e :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)
      have hc1 := Finset.card_le_card h1
      have hc2 := le_trans (Finset.card_le_card h2) (card_sdiff_erase_le M C e)
      omega
  · by_cases hMcard : M.card = k
    · simp only [phaseStep, hxM, hMcard, ↓reduceIte]
      have hreset := potential_phase_reset hMcard hCk (S := S)
      have hstep0 := hcore ∅ M (Finset.notMem_empty x)
      simp only [LawfulSingleton.insert_empty_eq, Finset.empty_union, Finset.empty_sdiff,
        Finset.card_empty, add_zero, hxM, not_false_eq_true, decide_true, ↓reduceIte] at hstep0
      have htmp : ({x} ∪ M : Finset α) = insert x M := by ext y; simp
      rw [htmp] at hstep0 ⊢
      omega
    · simp only [phaseStep, hxM, hMcard, ↓reduceIte]
      exact hcore M S hxM
theorem cleanCountFrom_le_two_trajCost {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (σ : List α) (M S C₀ : Finset α) (Cs : Fin (σ.length + 1) → Finset α),
      M.card ≤ k → C₀.card ≤ k → ValidCacheTraj k C₀ σ Cs →
      cleanCountFrom k M S σ ≤
        (C₀ \ (M ∪ S)).card + (M \ C₀).card + 2 * trajCost σ Cs := by
  intro σ
  induction σ with
  | nil =>
    intro M S C₀ Cs _ _ _
    simp [cleanCountFrom]
  | cons x xs ih =>
    intro M S C₀ Cs hMk hC₀ htraj
    have h0 : Cs 0 = C₀ := htraj.1
    have hstep0 : ValidCacheStep k x C₀ (Cs (0 : Fin (xs.length + 1)).succ) := by
      have h := htraj.2 0
      simpa [h0] using h
    have hC1 : (Cs (0 : Fin (xs.length + 1)).succ).card ≤ k := validCacheStep_card hC₀ hstep0
    let Cs' : Fin (xs.length + 1) → Finset α := fun j => Cs j.succ
    have htraj' : ValidCacheTraj k (Cs (0 : Fin (xs.length + 1)).succ) xs Cs' := by
      refine ⟨rfl, fun j => ?_⟩
      simpa [Cs'] using htraj.2 j.succ
    have hst_card : (phaseStep k M S x).1.card ≤ k := by
      dsimp only [phaseStep]
      split_ifs with h1 h2
      · exact hMk
      · simp; omega
      · rw [Finset.card_insert_of_notMem h1]; omega
    have hih := ih (phaseStep k M S x).1 (phaseStep k M S x).2.1
      (Cs (0 : Fin (xs.length + 1)).succ) Cs' hst_card hC1 htraj'
    have hpot := potential_step_ineq (S := S) hk hMk hC₀ hstep0
    have hcost : trajCost (x :: xs) Cs =
        (if x ∉ C₀ then 1 else 0) + trajCost xs Cs' := by
      unfold trajCost
      rw [Finset.card_filter, Finset.card_filter]
      exact Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => if (x :: xs)[i] ∉ Cs i.castSucc then 1 else 0) |>.trans (by simp [h0, Cs'])
    simp only [cleanCountFrom]
    omega
/-- Claim 1 (Fiat et al. 1991): OPT suffers at least Q / 2 cache misses. -/
def claim_3 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α) (σ : List α),
    1 ≤ k → C₀.card ≤ k →
    (cleanCount k C₀ σ : ℝ) / 2 ≤ (optCost k C₀ σ : ℝ)

theorem prove_claim_3 : claim_3 := by
  intro α _ k C₀ σ hk hC₀
  have hnat : cleanCount k C₀ σ ≤ 2 * optCost k C₀ σ := by
    have hle : (cleanCount k C₀ σ + 1) / 2 ≤ optCost k C₀ σ := by
      apply le_optCost hk hC₀
      intro Cs hCs
      have h := cleanCountFrom_le_two_trajCost hk σ ∅ C₀ C₀ Cs (by simp) hC₀ hCs
      simp only [Finset.empty_union, Finset.sdiff_self, Finset.card_empty,
        Finset.empty_sdiff, zero_add] at h
      unfold cleanCount
      omega
    omega
  have hr : (cleanCount k C₀ σ : ℝ) ≤ 2 * (optCost k C₀ σ : ℝ) := by exact_mod_cast hnat
  linarith

/-- Take the longest initial segment of σ staying in the current phase (keeping |(M ∪ pref)| ≤ k). -/
def takePhase {α : Type} [DecidableEq α] (k : ℕ) :
    Finset α → List α → List α × List α × Finset α
  | M, [] => ([], [], M)
  | M, x :: xs =>
    if x ∈ M then
      let r := takePhase k M xs
      (x :: r.1, r.2.1, r.2.2)
    else if M.card = k then
      ([], x :: xs, M)
    else
      let r := takePhase k (insert x M) xs
      (x :: r.1, r.2.1, r.2.2)

theorem takePhase_append {α : Type} [DecidableEq α] (k : ℕ) :
    ∀ (xs : List α) (M : Finset α),
      (takePhase k M xs).1 ++ (takePhase k M xs).2.1 = xs := by
  intro xs
  induction xs with
  | nil => intro M; rfl
  | cons x xs ih =>
    intro M
    unfold takePhase
    split_ifs
    · simp [ih M]
    · rfl
    · simp [ih (insert x M)]

theorem takePhase_props {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (xs : List α) (M S : Finset α), M.card ≤ k →
      let r := takePhase k M xs
      M ⊆ r.2.2 ∧ r.2.2.card ≤ k ∧
      (∀ x ∈ r.1, x ∈ r.2.2) ∧
      (r.2.1 ≠ [] → r.2.2.card = k) ∧
      cleanCountFrom k M S xs =
        (r.2.2 \ (M ∪ S)).card +
        (match r.2.1 with
         | [] => 0
         | y :: ys => cleanCountFrom k ∅ r.2.2 (y :: ys)) := by
  intro xs
  induction xs with
  | nil =>
    intro M S hMk
    simp only [takePhase, cleanCountFrom]
    refine ⟨Finset.Subset.rfl, hMk, ?_, ?_, ?_⟩
    · intro x hx; cases hx
    · intro h; exact absurd rfl h
    · have hem : M \ (M ∪ S) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
      simp [hem]
  | cons x xs ih =>
    intro M S hMk
    by_cases hxM : x ∈ M
    · have hih := ih M S hMk
      rcases hih with ⟨hsub, hcard, hmem, hrest, hclean⟩
      simp only [takePhase, hxM, ↓reduceIte]
      refine ⟨hsub, hcard, ?_, hrest, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hsub hxM
        · exact hmem y hy
      · rw [cleanCountFrom]
        simp only [phaseStep, hxM, ↓reduceIte, Bool.false_eq_true, zero_add]
        exact hclean
    · by_cases hMcard : M.card = k
      · simp only [takePhase, hxM, hMcard, ↓reduceIte]
        refine ⟨Finset.Subset.rfl, le_rfl, ?_, fun _ => trivial, ?_⟩
        · intro y hy; cases hy
        · have hem : M \ (M ∪ S) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
          rw [hem, Finset.card_empty, zero_add]
          rw [cleanCountFrom, cleanCountFrom]
          have h0ne : (0 : ℕ) ≠ k := by omega
          simp [phaseStep, hxM, hMcard, Finset.notMem_empty, h0ne]
      · have hMk' : (insert x M).card ≤ k := by rw [Finset.card_insert_of_notMem hxM]; omega
        have hih := ih (insert x M) S hMk'
        rcases hih with ⟨hsub, hcard, hmem, hrest, hclean⟩
        simp only [takePhase, hxM, hMcard, ↓reduceIte]
        refine ⟨Finset.Subset.trans (Finset.subset_insert x M) hsub, hcard, ?_, hrest, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hsub (Finset.mem_insert_self _ M)
          · exact hmem y hy
        · rw [cleanCountFrom]
          simp only [phaseStep, hxM, hMcard, ↓reduceIte]
          rw [hclean]
          have hxD : x ∈ (takePhase k (insert x M) xs).2.2 := hsub (Finset.mem_insert_self x M)
          by_cases hxS : x ∈ S
          · simp only [hxS, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
            have heq : insert x M ∪ S = M ∪ S := by
              ext y; simp only [Finset.mem_union, Finset.mem_insert]
              constructor
              · rintro ((rfl | h) | h); exact Or.inr hxS; exact Or.inl h; exact Or.inr h
              · rintro (h | h); exact Or.inl (Or.inr h); exact Or.inr h
            rw [heq]
          · simp only [hxS, not_false_eq_true, decide_true, ↓reduceIte]
            have hx_in : x ∈ (takePhase k (insert x M) xs).2.2 \ (M ∪ S) := by
              simp [Finset.mem_sdiff, Finset.mem_union, hxD, hxM, hxS]
            have heq : (takePhase k (insert x M) xs).2.2 \ (insert x M ∪ S) =
                ((takePhase k (insert x M) xs).2.2 \ (M ∪ S)).erase x := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hyD, hnu⟩
                exact ⟨fun h => hnu (Or.inl (Or.inl h)), hyD,
                  by rintro (h | h); exact hnu (Or.inl (Or.inr h)); exact hnu (Or.inr h)⟩
              · rintro ⟨hne, hyD, hnu⟩
                exact ⟨hyD, by rintro ((rfl | h) | h); exact hne rfl; exact hnu (Or.inl h); exact hnu (Or.inr h)⟩
            rw [heq, Finset.card_erase_of_mem hx_in]
            have hpos : 1 ≤ ((takePhase k (insert x M) xs).2.2 \ (M ∪ S)).card :=
              Finset.one_le_card.mpr ⟨x, hx_in⟩
            omega
theorem lazy_phase_traj {α : Type} [DecidableEq α] {k : ℕ} {D : Finset α}
    (hDk : D.card ≤ k) :
    ∀ (pref : List α) (C₀ : Finset α), C₀.card ≤ k → (∀ x ∈ pref, x ∈ D) →
      ∃ Cs, ValidCacheTraj k C₀ pref Cs ∧
        trajCost pref Cs ≤ (D \ C₀).card ∧
        (∀ y ∈ D ∩ C₀, y ∈ Cs (Fin.last pref.length)) ∧
        (∀ x ∈ pref, x ∈ Cs (Fin.last pref.length)) ∧
        (Cs (Fin.last pref.length)).card ≤ k := by
  intro pref
  induction pref with
  | nil =>
    intro C₀ hC₀ _
    refine ⟨fun _ => C₀, ⟨rfl, fun i => Fin.elim0 i⟩, by simp [trajCost], ?_, ?_, hC₀⟩
    · intro y hy; exact (Finset.mem_inter.mp hy).2
    · intro x hx; cases hx
  | cons x xs ih =>
    intro C₀ hC₀ hpref
    have hxD : x ∈ D := hpref x (List.mem_cons_self ..)
    have hxsD : ∀ y ∈ xs, y ∈ D := fun y hy => hpref y (List.mem_cons_of_mem x hy)
    by_cases hxC : x ∈ C₀
    · obtain ⟨Cs', htraj', hcost', hkeep', hseen', hcard'⟩ := ih C₀ hC₀ hxsD
      let Cs : Fin ((x :: xs).length + 1) → Finset α := Fin.cons C₀ Cs'
      have hstep0 : ValidCacheStep k x C₀ C₀ := Or.inl ⟨hxC, rfl⟩
      refine ⟨Cs, ⟨by simp [Cs], fun i => Fin.cases (by simpa [Cs, htraj'.1] using hstep0) (fun j => by simpa [Cs] using htraj'.2 j) i⟩, ?_, ?_, ?_, ?_⟩
      · have htc : trajCost (x :: xs) Cs = trajCost xs Cs' := by
          unfold trajCost
          rw [Finset.card_filter, Finset.card_filter]
          exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) =>
            if (x :: xs)[i] ∉ Cs i.castSucc then 1 else 0)).trans (by simp [Cs, hxC])
        rw [htc]; exact hcost'
      · intro y hy
        have hlast : Cs (Fin.last (x :: xs).length) = Cs' (Fin.last xs.length) := by simp [Cs]
        rw [hlast]; exact hkeep' y hy
      · intro y hy
        have hlast : Cs (Fin.last (x :: xs).length) = Cs' (Fin.last xs.length) := by simp [Cs]
        rw [hlast]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hkeep' _ (Finset.mem_inter.mpr ⟨hxD, hxC⟩)
        · exact hseen' y hy
      · have hlast : Cs (Fin.last (x :: xs).length) = Cs' (Fin.last xs.length) := by simp [Cs]
        rw [hlast]; exact hcard'
    · have hxDC : x ∈ D \ C₀ := Finset.mem_sdiff.mpr ⟨hxD, hxC⟩
      have hnext : ∃ C₁, ValidCacheStep k x C₀ C₁ ∧ C₁.card ≤ k ∧
          (D ∩ C₀ ⊆ D ∩ C₁) ∧ x ∈ C₁ ∧ (D \ C₁).card + 1 ≤ (D \ C₀).card := by
        by_cases hlt : C₀.card < k
        · refine ⟨insert x C₀, Or.inr (Or.inl ⟨hxC, hlt, rfl⟩), ?_, ?_, Finset.mem_insert_self x C₀, ?_⟩
          · rw [Finset.card_insert_of_notMem hxC]; omega
          · intro y hy; simp only [Finset.mem_inter, Finset.mem_insert] at hy ⊢; exact ⟨hy.1, Or.inr hy.2⟩
          · have heq : D \ insert x C₀ = (D \ C₀).erase x := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hyD, hni⟩; exact ⟨fun h => hni (Or.inl h), hyD, fun h => hni (Or.inr h)⟩
              · rintro ⟨hne, hyD, hnc⟩; exact ⟨hyD, by rintro (rfl | h); exact hne rfl; exact hnc h⟩
            rw [heq, Finset.card_erase_of_mem hxDC]
            have hpos : 1 ≤ (D \ C₀).card := Finset.one_le_card.mpr ⟨x, hxDC⟩
            omega
        · have hCeq : C₀.card = k := by omega
          have hne_ev : (C₀ \ D).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            have hcard_le := Finset.card_le_card (Finset.insert_subset hxD hempty)
            rw [Finset.card_insert_of_notMem hxC, hCeq] at hcard_le
            omega
          obtain ⟨e, he⟩ := hne_ev
          have heC : e ∈ C₀ := (Finset.mem_sdiff.mp he).1
          have heD : e ∉ D := (Finset.mem_sdiff.mp he).2
          refine ⟨insert x (C₀.erase e), Or.inr (Or.inr ⟨hxC, hCeq, e, heC, rfl⟩), ?_, ?_, Finset.mem_insert_self x _, ?_⟩
          · have hx' : x ∉ C₀.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
            have hposC : 1 ≤ C₀.card := Finset.one_le_card.mpr ⟨e, heC⟩
            rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem heC]; omega
          · intro y hy
            rcases Finset.mem_inter.mp hy with ⟨hyD, hyC⟩
            refine Finset.mem_inter.mpr ⟨hyD, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hyC⟩)⟩
            rintro rfl; exact heD hyD
          · have heq : D \ insert x (C₀.erase e) = (D \ C₀).erase x := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hyD, hni⟩
                refine ⟨fun h => hni (Or.inl h), hyD, fun hyC => hni (Or.inr ⟨?_, hyC⟩)⟩
                rintro rfl; exact heD hyD
              · rintro ⟨hne, hyD, hnc⟩
                exact ⟨hyD, by rintro (rfl | ⟨_, h⟩); exact hne rfl; exact hnc h⟩
            rw [heq, Finset.card_erase_of_mem hxDC]
            have hpos : 1 ≤ (D \ C₀).card := Finset.one_le_card.mpr ⟨x, hxDC⟩
            omega
      obtain ⟨C₁, hstep1, hC₁card, hkeep1, hxC₁, hdrop1⟩ := hnext
      obtain ⟨Cs', htraj', hcost', hkeep', hseen', hcard'⟩ := ih C₁ hC₁card hxsD
      let Cs : Fin ((x :: xs).length + 1) → Finset α := Fin.cons C₀ Cs'
      refine ⟨Cs, ⟨by simp [Cs], fun i => Fin.cases (by simpa [Cs, htraj'.1] using hstep1) (fun j => by simpa [Cs] using htraj'.2 j) i⟩, ?_, ?_, ?_, ?_⟩
      · have htc : trajCost (x :: xs) Cs = 1 + trajCost xs Cs' := by
          unfold trajCost
          rw [Finset.card_filter, Finset.card_filter]
          exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) =>
            if (x :: xs)[i] ∉ Cs i.castSucc then 1 else 0)).trans (by simp [Cs, hxC])
        rw [htc]; omega
      · intro y hy
        have hlast : Cs (Fin.last (x :: xs).length) = Cs' (Fin.last xs.length) := by simp [Cs]
        rw [hlast]; exact hkeep' y (hkeep1 hy)
      · intro y hy
        have hlast : Cs (Fin.last (x :: xs).length) = Cs' (Fin.last xs.length) := by simp [Cs]
        rw [hlast]
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hkeep' _ (Finset.mem_inter.mpr ⟨hxD, hxC₁⟩)
        · exact hseen' y hy
      · have hlast : Cs (Fin.last (x :: xs).length) = Cs' (Fin.last xs.length) := by simp [Cs]
        rw [hlast]; exact hcard'
theorem validCacheTraj_append {α : Type} [DecidableEq α] {k : ℕ}
    {C₀ C₁ : Finset α} {xs ys : List α}
    {Cs1 : Fin (xs.length + 1) → Finset α}
    {Cs2 : Fin (ys.length + 1) → Finset α}
    (h1 : ValidCacheTraj k C₀ xs Cs1)
    (hjoin : Cs1 (Fin.last xs.length) = C₁)
    (h2 : ValidCacheTraj k C₁ ys Cs2) :
    ∃ Cs, ValidCacheTraj k C₀ (xs ++ ys) Cs ∧
      trajCost (xs ++ ys) Cs = trajCost xs Cs1 + trajCost ys Cs2 := by
  let Cs : Fin ((xs ++ ys).length + 1) → Finset α := fun i =>
    if hi : i.1 ≤ xs.length then Cs1 ⟨i.1, by omega⟩
    else Cs2 ⟨i.1 - xs.length, by have hi2 := i.2; have hlen : (xs ++ ys).length = xs.length + ys.length := List.length_append; omega⟩
  have hCs_left : ∀ (j : ℕ) (hj : j ≤ xs.length),
      Cs ⟨j, by rw [List.length_append]; omega⟩ = Cs1 ⟨j, by omega⟩ := by
    intro j hj; simp [Cs, hj]
  have hCs_right : ∀ (j : ℕ) (hj : j ≤ ys.length),
      Cs ⟨xs.length + j, by rw [List.length_append]; omega⟩ = Cs2 ⟨j, by omega⟩ := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Cs, add_zero, le_refl, ↓reduceDIte]
      have h0 : (⟨0, by omega⟩ : Fin (ys.length + 1)) = 0 := rfl
      have hlast : (⟨xs.length, by omega⟩ : Fin (xs.length + 1)) = Fin.last xs.length := rfl
      rw [h0, hlast, hjoin, h2.1]
    · simp only [Cs, show ¬ (xs.length + j ≤ xs.length) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  refine ⟨Cs, ⟨?_, ?_⟩, ?_⟩
  · have := hCs_left 0 (Nat.zero_le _); simpa [h1.1] using this
  · intro i
    by_cases hi : i.1 < xs.length
    · have hget : (xs ++ ys)[i] = xs[i.1]'hi := List.getElem_append_left hi
      have ha : Cs i.castSucc = Cs1 ⟨i.1, by omega⟩ := hCs_left i.1 (by omega)
      have hb : Cs i.succ = Cs1 ⟨i.1 + 1, by omega⟩ := hCs_left (i.1 + 1) (by omega)
      rw [hget, ha, hb]
      exact h1.2 ⟨i.1, hi⟩
    · have hge : xs.length ≤ i.1 := by omega
      have hylt : i.1 - xs.length < ys.length := by have hi2 := i.2; have hlen : (xs ++ ys).length = xs.length + ys.length := List.length_append; omega
      have hget : (xs ++ ys)[i] = ys[i.1 - xs.length]'hylt := List.getElem_append_right hge
      have ha : Cs i.castSucc = Cs2 ⟨i.1 - xs.length, by omega⟩ := by
        have := hCs_right (i.1 - xs.length) (by omega)
        convert this using 2; ext; dsimp; omega
      have hb : Cs i.succ = Cs2 ⟨i.1 - xs.length + 1, by omega⟩ := by
        have := hCs_right (i.1 - xs.length + 1) (by omega)
        convert this using 2; ext; dsimp; omega
      rw [hget, ha, hb]
      exact h2.2 ⟨i.1 - xs.length, hylt⟩
  · unfold trajCost
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    have hsplit : ∑ i : Fin (xs ++ ys).length,
        (if (xs ++ ys)[i] ∉ Cs i.castSucc then 1 else 0) =
        ∑ i ∈ Finset.range (xs.length + ys.length),
          (if h : i < (xs ++ ys).length then
            if (xs ++ ys)[i]'h ∉ Cs ⟨i, by omega⟩ then 1 else 0 else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hlen : (xs ++ ys).length = xs.length + ys.length := List.length_append
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
      · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro i _
        have hi : i.1 < (xs ++ ys).length := i.2
        simp only [hi, ↓reduceDIte]
        rfl
    rw [hsplit, Finset.sum_range_add]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.1 < (xs ++ ys).length := by rw [List.length_append]; omega
      simp only [hi, ↓reduceDIte, List.getElem_append_left i.2]
      rw [hCs_left i.1 (by omega)]
      rfl
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      have hi : xs.length + i.1 < (xs ++ ys).length := by rw [List.length_append]; omega
      simp only [hi, ↓reduceDIte, List.getElem_append_right (Nat.le_add_right xs.length i.1),
        Nat.add_sub_cancel_left]
      rw [hCs_right i.1 (by omega)]
      rfl
theorem optCost_le_cleanCount {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (n : ℕ) (σ : List α) (C₀ : Finset α),
      σ.length ≤ n → C₀.card ≤ k → optCost k C₀ σ ≤ cleanCount k C₀ σ := by
  intro n
  induction n with
  | zero =>
    intro σ C₀ hlen _
    have hσ : σ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hσ
    have htr : ValidCacheTraj k C₀ [] (fun _ => C₀) := ⟨rfl, fun i => Fin.elim0 i⟩
    have := optCost_le_trajCost htr
    simp [trajCost, cleanCount, cleanCountFrom] at this ⊢
    exact this
  | succ n ih =>
    intro σ C₀ hlen hC₀
    rcases σ with _ | ⟨x, xs⟩
    · have htr : ValidCacheTraj k C₀ [] (fun _ => C₀) := ⟨rfl, fun i => Fin.elim0 i⟩
      have := optCost_le_trajCost htr
      simp [trajCost, cleanCount, cleanCountFrom] at this ⊢
      exact this
    · set r := takePhase k ∅ (x :: xs)
      have happ : r.1 ++ r.2.1 = x :: xs := takePhase_append k (x :: xs) ∅
      have hprops := takePhase_props hk (x :: xs) ∅ C₀ (by simp)
      rcases hprops with ⟨_, hDcard, hprefD, hrestCard, hclean⟩
      have hpref_ne : r.1 ≠ [] := by
        simp only [r, takePhase, Finset.notMem_empty, ↓reduceIte]
        have h0ne : (0 : ℕ) ≠ k := by omega
        simp [h0ne]
      obtain ⟨Cs1, htr1, hcost1, _, hseen1, hcard1⟩ :=
        lazy_phase_traj hDcard r.1 C₀ hC₀ hprefD
      cases hrest : r.2.1 with
      | nil =>
        have hEq : r.1 = x :: xs := by simpa [hrest] using happ
        have hopt : optCost k C₀ (x :: xs) ≤ trajCost r.1 Cs1 := by
          rw [← hEq]; exact optCost_le_trajCost htr1
        have hcc : cleanCount k C₀ (x :: xs) = (r.2.2 \ C₀).card := by
          unfold cleanCount; rw [hclean]; simp [r, hrest]
        dsimp only [r] at hcc hcost1 hopt
        omega
      | cons y ys =>
        have hDfull : r.2.2.card = k := hrestCard (by rw [hrest]; simp)
        have hDsub : r.2.2 ⊆ Cs1 (Fin.last r.1.length) := by
          have hmem_all : ∀ z ∈ r.2.2, z ∈ r.1 := by
            have hgen : ∀ (l : List α) (M : Finset α),
                ∀ z ∈ (takePhase k M l).2.2, z ∈ M ∨ z ∈ (takePhase k M l).1 := by
              intro l
              induction l with
              | nil => intro M z hz; exact Or.inl hz
              | cons a as iha =>
                intro M z hz
                by_cases haM : a ∈ M
                · simp only [takePhase, haM, ↓reduceIte] at hz ⊢
                  rcases iha M z hz with h | h
                  · exact Or.inl h
                  · exact Or.inr (List.mem_cons_of_mem a h)
                · by_cases hMc : M.card = k
                  · simp only [takePhase, haM, hMc, ↓reduceIte] at hz ⊢
                    exact Or.inl hz
                  · simp only [takePhase, haM, hMc, ↓reduceIte] at hz ⊢
                    rcases iha (insert a M) z hz with h | h
                    · rcases Finset.mem_insert.mp h with rfl | h
                      · exact Or.inr (List.mem_cons_self ..)
                      · exact Or.inl h
                    · exact Or.inr (List.mem_cons_of_mem a h)
            intro z hz
            rcases hgen (x :: xs) ∅ z hz with h | h
            · exact absurd h (Finset.notMem_empty z)
            · exact h
          intro z hz
          exact hseen1 z (hmem_all z hz)
        have hCend_eq : Cs1 (Fin.last r.1.length) = r.2.2 :=
          (Finset.eq_of_subset_of_card_le hDsub (by omega)).symm
        have hlen_rest : (y :: ys).length ≤ n := by
          have h1 : r.1.length + (y :: ys).length = (x :: xs).length := by
            have := congrArg List.length happ
            simpa [hrest] using this
          have hpos : 1 ≤ r.1.length := List.length_pos_of_ne_nil hpref_ne
          simp only [List.length_cons] at hlen h1 ⊢
          omega
        have hih := ih (y :: ys) r.2.2 hlen_rest hDcard
        have hne_s : {c : ℕ | ∃ Cs, ValidCacheTraj k r.2.2 (y :: ys) Cs ∧ trajCost (y :: ys) Cs = c}.Nonempty := by
          obtain ⟨Cs0, hCs0⟩ := validCacheTraj_exists hk (y :: ys) r.2.2 hDcard
          exact ⟨trajCost (y :: ys) Cs0, Cs0, hCs0, rfl⟩
        obtain ⟨Cs2, htr2, hcost2⟩ := Nat.sInf_mem hne_s
        obtain ⟨Cs, htr, hcost⟩ := validCacheTraj_append htr1 hCend_eq htr2
        have hEq : r.1 ++ (y :: ys) = x :: xs := by simpa [hrest] using happ
        have hopt : optCost k C₀ (x :: xs) ≤ trajCost r.1 Cs1 + trajCost (y :: ys) Cs2 := by
          rw [← hEq, ← hcost]
          exact optCost_le_trajCost htr
        have hcc : cleanCount k C₀ (x :: xs) =
            (r.2.2 \ C₀).card + cleanCount k r.2.2 (y :: ys) := by
          unfold cleanCount; rw [hclean]; simp [r, hrest]
        have hopt2 : trajCost (y :: ys) Cs2 = optCost k r.2.2 (y :: ys) := hcost2
        dsimp only [r] at hcc hcost1 hopt hih hopt2
        omega


theorem card_toFinset_le_trajCost {α : Type} [DecidableEq α] {k : ℕ}
    {σ : List α} {Cs : Fin (σ.length + 1) → Finset α}
    (htraj : ValidCacheTraj k ∅ σ Cs) :
    σ.toFinset.card ≤ trajCost σ Cs := by
  have hsub : ∀ (j : ℕ) (hj : j ≤ σ.length),
      ∀ y ∈ Cs ⟨j, by omega⟩, ∃ i : Fin σ.length, i.1 < j ∧ σ[i] = y ∧ σ[i] ∉ Cs i.castSucc := by
    intro j
    induction j with
    | zero =>
      intro hj y hy
      have h0 : Cs ⟨0, by omega⟩ = ∅ := htraj.1
      rw [h0] at hy; exact absurd hy (Finset.notMem_empty y)
    | succ j ih =>
      intro hj y hy
      have hstep := htraj.2 ⟨j, by omega⟩
      have hhy : y ∈ Cs (⟨j, by omega⟩ : Fin σ.length).succ := hy
      rcases hstep with ⟨_, hEq⟩ | ⟨hxC, _, hEq⟩ | ⟨hxC, _, e, _, hEq⟩
      · rw [hEq] at hhy; obtain ⟨i, hi, heq, hm⟩ := ih (by omega) y hhy; exact ⟨i, by omega, heq, hm⟩
      · rw [hEq] at hhy
        rcases Finset.mem_insert.mp hhy with rfl | hyC
        · exact ⟨⟨j, by omega⟩, Nat.lt_succ_self j, rfl, hxC⟩
        · obtain ⟨i, hi, heq, hm⟩ := ih (by omega) y hyC; exact ⟨i, by omega, heq, hm⟩
      · rw [hEq] at hhy
        rcases Finset.mem_insert.mp hhy with rfl | hyC
        · exact ⟨⟨j, by omega⟩, Nat.lt_succ_self j, rfl, hxC⟩
        · obtain ⟨i, hi, heq, hm⟩ := ih (by omega) y (Finset.mem_of_mem_erase hyC)
          exact ⟨i, by omega, heq, hm⟩
  have hcover : σ.toFinset ⊆ (Finset.univ.filter (fun i : Fin σ.length => σ[i] ∉ Cs i.castSucc)).image (fun i => σ[i]) := by
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hy
    let fi : Fin σ.length := ⟨i, hi_lt⟩
    by_cases hm : σ[fi] ∉ Cs fi.castSucc
    · exact Finset.mem_image.mpr ⟨fi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hi_eq⟩
    · push Not at hm
      obtain ⟨j, _, hjEq, hjm⟩ := hsub i (by omega) y (hi_eq ▸ hm)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, hjEq⟩
  exact le_trans (Finset.card_le_card hcover) Finset.card_image_le

def storedPred {α : Type} [DecidableEq α] (σ : List α) (h : ℕ → ℝ) : ℕ → α → ℝ
  | 0 => fun _ => 0
  | i + 1 =>
    match σ[i]? with
    | some x => Function.update (storedPred σ h i) x (h i)
    | none => storedPred σ h i

theorem storedPred_succ_of_lt {α : Type} [DecidableEq α] (σ : List α) (h : ℕ → ℝ)
    {i : ℕ} (hi : i < σ.length) :
    storedPred σ h (i + 1) = Function.update (storedPred σ h i) σ[i] (h i) := by
  simp [storedPred, hi]

def IsBeladyTraj {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α)
    (σ : List α) (h : ℕ → ℝ) (Cs : Fin (σ.length + 1) → Finset α) : Prop :=
  Cs 0 = C₀ ∧ ∀ i : Fin σ.length,
    let x := σ[i]
    let C := Cs i.castSucc
    let C' := Cs i.succ
    let p := storedPred σ h i.1
    (x ∈ C ∧ C' = C) ∨
    (x ∉ C ∧ C.card < k ∧ C' = insert x C) ∨
    (x ∉ C ∧ C.card = k ∧ ∃ e ∈ C, (∀ z ∈ C, p z ≤ p e) ∧ C' = insert x (C.erase e))

def IsWrongTraj {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α)
    (σ : List α) (h : ℕ → ℝ) (Cs : Fin (σ.length + 1) → Finset α) : Prop :=
  Cs 0 = C₀ ∧ ∀ i : Fin σ.length,
    let x := σ[i]
    let C := Cs i.castSucc
    let C' := Cs i.succ
    let p := storedPred σ h i.1
    (x ∈ C ∧ C' = C) ∨
    (x ∉ C ∧ C.card < k ∧ C' = insert x C) ∨
    (x ∉ C ∧ C.card = k ∧ ∃ e ∈ C,
      ((∃ z ∈ C, p z < (i.1 : ℝ)) → p e < (i.1 : ℝ)) ∧
      ((¬ ∃ z ∈ C, p z < (i.1 : ℝ)) → ∀ z ∈ C, p z ≤ p e) ∧
      C' = insert x (C.erase e))

/-- Proposition 3.1: Blind Belady algorithm B has competitive ratio Omega(epsilon). -/
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, ∀ ε : ℝ, ε₀ ≤ ε →
    ∃ (k : ℕ) (σ : List ℕ) (h : ℕ → ℝ),
      1 ≤ k ∧ 0 < optCost k ∅ σ ∧
      predError absLoss σ h ≤ ε * (optCost k ∅ σ : ℝ) ∧
      ∀ Cs, IsBeladyTraj k ∅ σ h Cs →
        c * ε * (optCost k ∅ σ : ℝ) ≤ (trajCost σ Cs : ℝ)

/-- Proposition 3.2: Algorithm W (evicting wrong predictions) has competitive ratio Omega(epsilon). -/
def claim_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, ∀ ε : ℝ, ε₀ ≤ ε →
    ∃ (k : ℕ) (σ : List ℕ) (h : ℕ → ℝ),
      1 ≤ k ∧ 0 < optCost k ∅ σ ∧
      predError absLoss σ h ≤ ε * (optCost k ∅ σ : ℝ) ∧
      ∀ Cs, IsWrongTraj k ∅ σ h Cs →
        c * ε * (optCost k ∅ σ : ℝ) ≤ (trajCost σ Cs : ℝ)

theorem nextArrival_eq_of_first {α : Type} [DecidableEq α] {σ : List α} {i t : ℕ}
    (ht : t < σ.length) (hit : i < t) (heq : σ[t]? = σ[i]?)
    (hmin : ∀ s, i < s → s < t → σ[s]? ≠ σ[i]?) :
    nextArrival σ i = t := by
  unfold nextArrival
  have hmem : t ∈ List.range σ.length := List.mem_range.mpr ht
  have hpred : decide (i < t ∧ σ[t]? = σ[i]?) = true := by simp [hit, heq]
  cases hfind : (List.range σ.length).find? (fun s => decide (i < s ∧ σ[s]? = σ[i]?)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind t hmem
    simp [hpred] at hnone
  | some s =>
    simp only
    obtain ⟨hs_t, idx, hidx_lt, hidx_val, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
    simp only [decide_eq_true_eq] at hs_t
    have hidx_eq : idx = s := by
      have := List.getElem_range hidx_lt; omega
    have hle : s ≤ t := by
      by_contra hgt; push Not at hgt
      have hb := hbefore t (by omega)
      rw [List.getElem_range (by omega)] at hb
      simp [hit, heq] at hb
    by_contra hne
    exact hmin s hs_t.1 (by omega) hs_t.2

theorem nextArrival_eq_length {α : Type} [DecidableEq α] {σ : List α} {i : ℕ}
    (hnone : ∀ s, i < s → s < σ.length → σ[s]? ≠ σ[i]?) :
    nextArrival σ i = σ.length := by
  unfold nextArrival
  have hfind : (List.range σ.length).find? (fun s => decide (i < s ∧ σ[s]? = σ[i]?)) = none := by
    rw [List.find?_eq_none]
    intro s hs
    have hslt : s < σ.length := List.mem_range.mp hs
    simp only [decide_eq_true_eq, not_and]
    intro his
    exact hnone s his hslt
  rw [hfind]

def seqB (m : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (2 * m + 2) =>
    if i.1 = 0 then 0 else if i.1 % 2 = 1 then 2 else 1)

def hB (m : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 2 else if i + 2 < 2 * m + 2 then ((i + 2 : ℕ) : ℝ) else ((2 * m + 2 : ℕ) : ℝ)

theorem seqB_len (m : ℕ) : (seqB m).length = 2 * m + 2 := by
  simp [seqB]

theorem seqB_get (m : ℕ) {i : ℕ} (hi : i < 2 * m + 2) :
    (seqB m)[i]'(by rw [seqB_len]; exact hi) =
      if i = 0 then 0 else if i % 2 = 1 then 2 else 1 := by
  simp only [seqB, List.getElem_ofFn]

theorem seqB_optCost (m : ℕ) (hm : 1 ≤ m) : optCost 2 ∅ (seqB m) = 3 := by
  have hle : optCost 2 ∅ (seqB m) ≤ 3 := by
    let Cs : Fin ((seqB m).length + 1) → Finset ℕ := fun i =>
      if i.1 = 0 then ∅ else if i.1 = 1 then {0} else if i.1 = 2 then {0, 2} else {1, 2}
    have htr : ValidCacheTraj 2 ∅ (seqB m) Cs := by
      refine ⟨by simp [Cs], fun i => ?_⟩
      have hi : i.1 < 2 * m + 2 := by have h2 := i.2; have hl := seqB_len m; omega
      have hval : (seqB m)[i] = if i.1 = 0 then 0 else if i.1 % 2 = 1 then 2 else 1 :=
        seqB_get m hi
      rw [hval]
      rcases i with ⟨idx, hidx⟩
      simp only [Cs, Fin.val_castSucc, Fin.val_succ]
      rcases idx with _ | _ | _ | idx3
      · right; left; simp
      · right; left; refine ⟨by simp, by simp, ?_⟩; ext y; simp; tauto
      · right; right
        refine ⟨by simp, Finset.card_pair (by omega), 0, by simp, ?_⟩
        ext y; simp [or_comm]
      · left
        have h3 : idx3 + 3 ≠ 0 := by omega
        have h3_1 : idx3 + 3 ≠ 1 := by omega
        have h3_2 : idx3 + 3 ≠ 2 := by omega
        have h4_0 : idx3 + 4 ≠ 0 := by omega
        have h4_1 : idx3 + 4 ≠ 1 := by omega
        have h4_2 : idx3 + 4 ≠ 2 := by omega
        simp only [h3, h3_1, h3_2, h4_0, h4_1, h4_2, ↓reduceIte]
        split_ifs <;> simp
    have hcost : trajCost (seqB m) Cs ≤ 3 := by
      unfold trajCost
      have hsub : Finset.univ.filter (fun i : Fin (seqB m).length => (seqB m)[i] ∉ Cs i.castSucc) ⊆
          {⟨0, by rw [seqB_len]; omega⟩, ⟨1, by rw [seqB_len]; omega⟩, ⟨2, by rw [seqB_len]; omega⟩} := by
        intro i hi_f
        have hmiss := (Finset.mem_filter.mp hi_f).2
        have hi : i.1 < 2 * m + 2 := by have h2 := i.2; have hl := seqB_len m; omega
        have hval : (seqB m)[i] = if i.1 = 0 then 0 else if i.1 % 2 = 1 then 2 else 1 := seqB_get m hi
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        have h0 : i.1 ≠ 0 := fun h => hnot.1 (Fin.ext h)
        have h1 : i.1 ≠ 1 := fun h => hnot.2.1 (Fin.ext h)
        have h2 : i.1 ≠ 2 := fun h => hnot.2.2 (Fin.ext h)
        have : (seqB m)[i] ∈ Cs i.castSucc := by
          rw [hval]; simp only [Cs, Fin.val_castSucc, h0, h1, h2, ↓reduceIte]; split_ifs <;> simp
        exact hmiss this
      calc _ ≤ ({⟨0, by rw [seqB_len]; omega⟩, ⟨1, by rw [seqB_len]; omega⟩, ⟨2, by rw [seqB_len]; omega⟩} : Finset (Fin (seqB m).length)).card := Finset.card_le_card hsub
        _ ≤ 3 := by
          have h1 := Finset.card_insert_le (⟨0, by rw [seqB_len]; omega⟩ : Fin (seqB m).length) {⟨1, by rw [seqB_len]; omega⟩, ⟨2, by rw [seqB_len]; omega⟩}
          have h2 := Finset.card_insert_le (⟨1, by rw [seqB_len]; omega⟩ : Fin (seqB m).length) {⟨2, by rw [seqB_len]; omega⟩}
          simp only [Finset.card_singleton] at h2
          omega
    exact le_trans (optCost_le_trajCost htr) hcost
  have hge : 3 ≤ optCost 2 ∅ (seqB m) := by
    apply le_optCost (by omega) (by simp)
    intro Cs hCs
    have hcard := card_toFinset_le_trajCost hCs
    have h3 : ({0, 1, 2} : Finset ℕ) ⊆ (seqB m).toFinset := by
      intro y hy
      rw [List.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · have h0 := seqB_get m (i := 0) (by omega); simp at h0; rw [← h0]; exact List.getElem_mem _
      · have h2 := seqB_get m (i := 2) (by omega); simp at h2; rw [← h2]; exact List.getElem_mem _
      · have h1 := seqB_get m (i := 1) (by omega); simp at h1; rw [← h1]; exact List.getElem_mem _
    have hc3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
    have := Finset.card_le_card h3
    omega
  omega

theorem seqB_predError (m : ℕ) :
    predError absLoss (seqB m) (hB m) = 2 * (m : ℝ) := by
  unfold predError
  have hterm : ∀ i : Fin (seqB m).length,
      absLoss (nextArrival (seqB m) i.1) (hB m i.1) =
      if i = ⟨0, by rw [seqB_len]; omega⟩ then 2 * (m : ℝ) else 0 := by
    intro i
    have hi : i.1 < 2 * m + 2 := by have h2 := i.2; have hl := seqB_len m; omega
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by rw [seqB_len]; omega⟩ := Fin.ext h0
      simp only [hi0, ↓reduceIte, hB, absLoss]
      have hna : nextArrival (seqB m) 0 = 2 * m + 2 := by
        rw [← seqB_len m]
        apply nextArrival_eq_length
        intro s hs0 hslt
        have hslt' : s < 2 * m + 2 := by have hl := seqB_len m; omega
        rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem (by rw [seqB_len]; omega)]
        simp only [Option.some.injEq, ne_eq]
        rw [seqB_get m hslt', seqB_get m (by omega)]
        simp only [show s ≠ 0 by omega, ↓reduceIte]
        split_ifs <;> decide
      rw [hna]; push_cast
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hine : i ≠ ⟨0, by rw [seqB_len]; omega⟩ := fun h => h0 (congrArg Fin.val h)
      simp only [hine, ↓reduceIte]
      by_cases hlt : i.1 + 2 < 2 * m + 2
      · have hna : nextArrival (seqB m) i.1 = i.1 + 2 := by
          have hi2 : i.1 + 2 < (seqB m).length := by have hl := seqB_len m; omega
          apply nextArrival_eq_of_first hi2 (by omega)
          · rw [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem i.2]
            congr 1
            rw [seqB_get m hlt, seqB_get m hi]
            have hmod : (i.1 + 2) % 2 = i.1 % 2 := by omega
            simp [h0, hmod]
          · intro s his hst
            have hslt : s < (seqB m).length := by have hl := seqB_len m; omega
            rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem i.2]
            simp only [Option.some.injEq, ne_eq]
            rw [seqB_get m (by omega), seqB_get m hi]
            have hs_eq : s = i.1 + 1 := by omega
            subst hs_eq
            have hne1 : i.1 + 1 ≠ 0 := by omega
            simp only [h0, hne1, ↓reduceIte]
            split_ifs <;> omega
        simp [hna, hB, h0, hlt, absLoss]
      · have hna : nextArrival (seqB m) i.1 = 2 * m + 2 := by
          rw [← seqB_len m]
          apply nextArrival_eq_length
          intro s his hslt
          have hslt' : s < 2 * m + 2 := by have hl := seqB_len m; omega
          rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem i.2]
          simp only [Option.some.injEq, ne_eq]
          rw [seqB_get m hslt', seqB_get m hi]
          have hs_eq : s = i.1 + 1 := by omega
          subst hs_eq
          have hne1 : i.1 + 1 ≠ 0 := by omega
          simp only [h0, hne1, ↓reduceIte]
          split_ifs <;> omega
        simp [hna, hB, h0, hlt, absLoss]
  calc ∑ i : Fin (seqB m).length, absLoss (nextArrival (seqB m) i.1) (hB m i.1)
      = ∑ i : Fin (seqB m).length, (if i = ⟨0, by rw [seqB_len]; omega⟩ then 2 * (m : ℝ) else 0) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = 2 * (m : ℝ) := by simp

theorem seqB_belady_cost (m : ℕ) (hm : 1 ≤ m) (Cs : Fin ((seqB m).length + 1) → Finset ℕ)
    (hB_tr : IsBeladyTraj 2 ∅ (seqB m) (hB m) Cs) :
    trajCost (seqB m) Cs = 2 * m + 2 := by
  have hinv : ∀ (t : ℕ) (ht : t ≤ 2 * m + 2),
      (t = 0 → Cs ⟨0, by rw [seqB_len]; omega⟩ = ∅) ∧
      (t = 1 → Cs ⟨1, by rw [seqB_len]; omega⟩ = {0} ∧ storedPred (seqB m) (hB m) 1 0 = 2) ∧
      (2 ≤ t → t % 2 = 0 →
        Cs ⟨t, by rw [seqB_len]; omega⟩ = {0, 2} ∧
        storedPred (seqB m) (hB m) t 0 = 2 ∧
        3 ≤ storedPred (seqB m) (hB m) t 2) ∧
      (2 ≤ t → t % 2 = 1 →
        Cs ⟨t, by rw [seqB_len]; omega⟩ = {0, 1} ∧
        storedPred (seqB m) (hB m) t 0 = 2 ∧
        3 ≤ storedPred (seqB m) (hB m) t 1) := by
    intro t
    induction t with
    | zero =>
      intro _; refine ⟨fun _ => hB_tr.1, fun h => by omega, fun h => by omega, fun h => by omega⟩
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hst := hB_tr.2 ⟨t, by rw [seqB_len]; omega⟩
      have hcs_cast : Cs (⟨t, by rw [seqB_len]; omega⟩ : Fin (seqB m).length).castSucc = Cs ⟨t, by rw [seqB_len]; omega⟩ := rfl
      have hcs_succ : Cs (⟨t, by rw [seqB_len]; omega⟩ : Fin (seqB m).length).succ = Cs ⟨t + 1, by rw [seqB_len]; omega⟩ := rfl
      have hget : (seqB m)[t]'(by rw [seqB_len]; omega) =
          if t = 0 then 0 else if t % 2 = 1 then 2 else 1 := seqB_get m (by omega)
      have hget_fin : (seqB m)[(⟨t, by rw [seqB_len]; omega⟩ : Fin (seqB m).length)] =
          (seqB m)[t]'(by rw [seqB_len]; omega) := rfl
      have hupd : storedPred (seqB m) (hB m) (t + 1) =
          Function.update (storedPred (seqB m) (hB m) t)
            ((seqB m)[t]'(by rw [seqB_len]; omega)) (hB m t) :=
        storedPred_succ_of_lt (seqB m) (hB m) (by rw [seqB_len]; omega)
      refine ⟨fun h => by omega, ?_, ?_, ?_⟩
      · intro ht1
        have ht0 : t = 0 := by omega
        subst ht0
        have hC0 : Cs ⟨0, by rw [seqB_len]; omega⟩ = ∅ := hprev.1 rfl
        have hx0 : (seqB m)[0]'(by rw [seqB_len]; omega) = 0 := by simp [hget]
        rw [hcs_cast, hcs_succ, hget_fin, hC0, hx0] at hst
        rcases hst with ⟨hm, _⟩ | ⟨_, _, hEq⟩ | ⟨_, hc, _⟩
        · exact absurd hm (Finset.notMem_empty _)
        · refine ⟨by simpa using hEq, ?_⟩
          rw [hupd, hx0]; simp [hB]
        · simp at hc
      · intro hge hmod
        by_cases ht1 : t = 1
        · subst ht1
          obtain ⟨hC1, hp0⟩ := hprev.2.1 rfl
          have hx1 : (seqB m)[1]'(by rw [seqB_len]; omega) = 2 := by simp [hget]
          rw [hcs_cast, hcs_succ, hget_fin, hC1, hx1] at hst
          rcases hst with ⟨hm, _⟩ | ⟨_, _, hEq⟩ | ⟨_, hc, _⟩
          · simp at hm
          · refine ⟨?_, ?_, ?_⟩
            · rw [hEq]; ext y; simp; omega
            · rw [hupd, hx1]; simp [Function.update, hp0]
            · rw [hupd, hx1]; simp only [Function.update_self, hB, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
              split_ifs <;> norm_cast <;> omega
          · simp at hc
        · have ht_ge2 : 2 ≤ t := by omega
          have ht_odd : t % 2 = 1 := by omega
          obtain ⟨hCt, hp0, hp1⟩ := hprev.2.2.2 ht_ge2 ht_odd
          have hxt : (seqB m)[t]'(by rw [seqB_len]; omega) = 2 := by
            rw [hget]; simp [show t ≠ 0 by omega, ht_odd]
          rw [hcs_cast, hcs_succ, hget_fin, hCt, hxt] at hst
          rcases hst with ⟨hm, _⟩ | ⟨_, hlt, _⟩ | ⟨_, _, e, heC, hmax, hEq⟩
          · simp at hm
          · simp at hlt
          · have he1 : e = 1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at heC
              rcases heC with rfl | rfl
              · have := hmax 1 (by simp); linarith
              · rfl
            subst he1
            refine ⟨?_, ?_, ?_⟩
            · rw [hEq]; ext y; simp; omega
            · rw [hupd, hxt]; simp [Function.update, hp0]
            · rw [hupd, hxt]; simp only [Function.update_self, hB, show t ≠ 0 by omega, ↓reduceIte]
              split_ifs <;> norm_cast <;> omega
      · intro hge hmod
        have ht_ge2 : 2 ≤ t := by omega
        have ht_even : t % 2 = 0 := by omega
        obtain ⟨hCt, hp0, hp2⟩ := hprev.2.2.1 ht_ge2 ht_even
        have hxt : (seqB m)[t]'(by rw [seqB_len]; omega) = 1 := by
          rw [hget]; simp [show t ≠ 0 by omega, show t % 2 ≠ 1 by omega]
        rw [hcs_cast, hcs_succ, hget_fin, hCt, hxt] at hst
        rcases hst with ⟨hm, _⟩ | ⟨_, hlt, _⟩ | ⟨_, _, e, heC, hmax, hEq⟩
        · simp at hm
        · simp at hlt
        · have he2 : e = 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at heC
            rcases heC with rfl | rfl
            · have := hmax 2 (by simp); linarith
            · rfl
          subst he2
          refine ⟨?_, ?_, ?_⟩
          · rw [hEq]; ext y; simp; omega
          · rw [hupd, hxt]; simp [Function.update, hp0]
          · rw [hupd, hxt]; simp only [Function.update_self, hB, show t ≠ 0 by omega, ↓reduceIte]
            split_ifs <;> norm_cast <;> omega
  unfold trajCost
  have hall : ∀ i : Fin (seqB m).length, (seqB m)[i] ∉ Cs i.castSucc := by
    intro i
    have hi : i.1 < 2 * m + 2 := by have h2 := i.2; have hl := seqB_len m; omega
    have hget : (seqB m)[i] = if i.1 = 0 then 0 else if i.1 % 2 = 1 then 2 else 1 := seqB_get m hi
    have hst := hinv i.1 (by omega)
    have hci : Cs i.castSucc = Cs ⟨i.1, by have h2 := i.2; omega⟩ := rfl
    rw [hci, hget]
    by_cases h0 : i.1 = 0
    · have hC : Cs ⟨i.1, by have h2 := i.2; omega⟩ = ∅ := by convert hst.1 h0 using 2; ext; exact h0
      rw [hC]; exact Finset.notMem_empty _
    · by_cases h1 : i.1 = 1
      · have hC : Cs ⟨i.1, by have h2 := i.2; omega⟩ = {0} := by convert (hst.2.1 h1).1 using 2; ext; exact h1
        rw [hC]; simp [h1]
      · by_cases hmod : i.1 % 2 = 0
        · rw [(hst.2.2.1 (by omega) hmod).1]; simp [h0, show i.1 % 2 ≠ 1 by omega]
        · rw [(hst.2.2.2 (by omega) (by omega)).1]; simp [h0, show i.1 % 2 = 1 by omega]
  rw [Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_univ, Fintype.card_fin, seqB_len]
theorem prove_claim_1 : claim_1 := by
  refine ⟨1, by norm_num, 1, fun ε hε => ?_⟩
  let m : ℕ := Nat.floor (3 * ε / 2)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ 3 * ε / 2 := by linarith
    exact Nat.le_floor this
  refine ⟨2, seqB m, hB m, by omega, ?_, ?_, ?_⟩
  · rw [seqB_optCost m hm1]; omega
  · rw [seqB_optCost m hm1, seqB_predError m]
    have hm_le : (m : ℝ) ≤ 3 * ε / 2 := Nat.floor_le (by linarith)
    push_cast
    linarith
  · intro Cs hCs
    rw [seqB_optCost m hm1, seqB_belady_cost m hm1 Cs hCs]
    have hlt : 3 * ε / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (3 * ε / 2)
    push_cast
    linarith

def seqW (m : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (3 * m + 4) =>
    if i.1 = 3 then 3 else if i.1 < 3 then i.1 else (i.1 - 4) % 3)

def hW (m : ℕ) (i : ℕ) : ℝ :=
  if i = 3 then ((3 * m + 4 : ℕ) : ℝ)
  else if i < 3 then ((i + 2 : ℕ) : ℝ)
  else ((i + 1 : ℕ) : ℝ)

theorem seqW_len (m : ℕ) : (seqW m).length = 3 * m + 4 := by
  simp [seqW]

theorem seqW_get (m : ℕ) {i : ℕ} (hi : i < 3 * m + 4) :
    (seqW m)[i]'(by rw [seqW_len]; exact hi) =
      if i = 3 then 3 else if i < 3 then i else (i - 4) % 3 := by
  simp only [seqW, List.getElem_ofFn]

theorem seqW_optCost_bounds (m : ℕ) :
    4 ≤ optCost 3 ∅ (seqW m) ∧ optCost 3 ∅ (seqW m) ≤ 5 := by
  constructor
  · apply le_optCost (by omega) (by simp)
    intro Cs hCs
    have hcard := card_toFinset_le_trajCost hCs
    have h4 : ({0, 1, 2, 3} : Finset ℕ) ⊆ (seqW m).toFinset := by
      intro y hy
      rw [List.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · have h0 := seqW_get m (i := 0) (by omega); simp at h0; rw [← h0]; exact List.getElem_mem _
      · have h1 := seqW_get m (i := 1) (by omega); simp at h1; rw [← h1]; exact List.getElem_mem _
      · have h2 := seqW_get m (i := 2) (by omega); simp at h2; rw [← h2]; exact List.getElem_mem _
      · have h3 := seqW_get m (i := 3) (by omega); simp at h3; rw [← h3]; exact List.getElem_mem _
    have hc4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
    have := Finset.card_le_card h4
    omega
  · let Cs : Fin ((seqW m).length + 1) → Finset ℕ := fun i =>
      if i.1 = 0 then ∅
      else if i.1 = 1 then {0}
      else if i.1 = 2 then {0, 1}
      else if i.1 = 3 then {0, 1, 2}
      else if i.1 ≤ 6 then {0, 1, 3}
      else {0, 1, 2}
    have htr : ValidCacheTraj 3 ∅ (seqW m) Cs := by
      refine ⟨by simp [Cs], fun i => ?_⟩
      have hi : i.1 < 3 * m + 4 := by have h2 := i.2; have hl := seqW_len m; omega
      have hval : (seqW m)[i] = if i.1 = 3 then 3 else if i.1 < 3 then i.1 else (i.1 - 4) % 3 :=
        seqW_get m hi
      rw [hval]
      rcases i with ⟨idx, hidx⟩
      simp only [Cs, Fin.val_castSucc, Fin.val_succ]
      rcases idx with _ | _ | _ | _ | _ | _ | _ | idx7
      · right; left; simp
      · right; left; refine ⟨by simp, by simp, ?_⟩; ext y; simp; tauto
      · right; left; refine ⟨by simp, by simp, ?_⟩; ext y; simp; tauto
      · right; right
        refine ⟨by simp, by simp, 2, by simp, ?_⟩
        ext y; simp; omega
      · left; simp
      · left; simp
      · right; right
        refine ⟨by simp, by simp, 3, by simp, ?_⟩
        ext y; simp; omega
      · left
        have hgt : ¬ (idx7 + 7 ≤ 6) := by omega
        have hgt1 : ¬ (idx7 + 8 ≤ 6) := by omega
        have hne0 : idx7 + 7 ≠ 0 := by omega
        have hne1 : idx7 + 7 ≠ 1 := by omega
        have hne2 : idx7 + 7 ≠ 2 := by omega
        have hne3 : idx7 + 7 ≠ 3 := by omega
        have hlt3 : ¬ (idx7 + 7 < 3) := by omega
        have h8_0 : idx7 + 8 ≠ 0 := by omega
        have h8_1 : idx7 + 8 ≠ 1 := by omega
        have h8_2 : idx7 + 8 ≠ 2 := by omega
        have h8_3 : idx7 + 8 ≠ 3 := by omega
        simp only [hne0, hne1, hne2, hne3, hlt3, hgt, h8_0, h8_1, h8_2, h8_3, hgt1, ↓reduceIte]
        have hmod : (idx7 + 7 - 4) % 3 = 0 ∨ (idx7 + 7 - 4) % 3 = 1 ∨ (idx7 + 7 - 4) % 3 = 2 := by omega
        rcases hmod with h | h | h <;> (rw [h]; simp)
    have hcost : trajCost (seqW m) Cs ≤ 5 := by
      unfold trajCost
      have hsub : Finset.univ.filter (fun i : Fin (seqW m).length => (seqW m)[i] ∉ Cs i.castSucc) ⊆
          Finset.univ.filter (fun i : Fin (seqW m).length => i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 6) := by
        intro i hi_f
        have hmiss := (Finset.mem_filter.mp hi_f).2
        have hi : i.1 < 3 * m + 4 := by have h2 := i.2; have hl := seqW_len m; omega
        have hval : (seqW m)[i] = if i.1 = 3 then 3 else if i.1 < 3 then i.1 else (i.1 - 4) % 3 :=
          seqW_get m hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        push Not at hnot
        have : (seqW m)[i] ∈ Cs i.castSucc := by
          rw [hval]; simp only [Cs, Fin.val_castSucc]
          have h0 := hnot.1; have h1 := hnot.2.1; have h2 := hnot.2.2.1
          have h3 := hnot.2.2.2.1; have h6 := hnot.2.2.2.2
          have hlt3 : ¬ (i.1 < 3) := by omega
          simp only [h0, h1, h2, h3, hlt3, ↓reduceIte]
          by_cases hle6 : i.1 ≤ 6
          · have hi45 : i.1 = 4 ∨ i.1 = 5 := by omega
            rcases hi45 with h4 | h4 <;> simp [h4]
          · simp only [hle6, ↓reduceIte]
            have hmod : (i.1 - 4) % 3 = 0 ∨ (i.1 - 4) % 3 = 1 ∨ (i.1 - 4) % 3 = 2 := by omega
            rcases hmod with h | h | h <;> simp [h]
        exact hmiss this
      have hcard5 : (Finset.univ.filter (fun i : Fin (seqW m).length =>
          i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 6)).card ≤ 5 := by
        have himg : (Finset.univ.filter (fun i : Fin (seqW m).length =>
            i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 6)).image Fin.val ⊆ {0, 1, 2, 3, 6} := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact this
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact le_trans (Finset.card_le_card himg) (by decide)
      exact le_trans (Finset.card_le_card hsub) hcard5
    exact le_trans (optCost_le_trajCost htr) hcost

theorem seqW_predError_le (m : ℕ) :
    predError absLoss (seqW m) (hW m) ≤ 6 * (m : ℝ) + 6 := by
  unfold predError
  have hterm : ∀ i : Fin (seqW m).length,
      absLoss (nextArrival (seqW m) i.1) (hW m i.1) ≤
      if i = ⟨3, by rw [seqW_len]; omega⟩ then 0 else 2 := by
    intro i
    have hi : i.1 < 3 * m + 4 := by have h2 := i.2; have hl := seqW_len m; omega
    by_cases h3 : i.1 = 3
    · have hi3 : i = ⟨3, by rw [seqW_len]; omega⟩ := Fin.ext h3
      simp only [hi3, ↓reduceIte, hW, absLoss]
      have hna : nextArrival (seqW m) 3 = 3 * m + 4 := by
        rw [← seqW_len m]
        apply nextArrival_eq_length
        intro s hs3 hslt
        have hslt' : s < 3 * m + 4 := by have hl := seqW_len m; omega
        rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem (by rw [seqW_len]; omega)]
        simp only [Option.some.injEq, ne_eq]
        rw [seqW_get m hslt', seqW_get m (by omega)]
        simp only [show s ≠ 3 by omega, show ¬ (s < 3) by omega, ↓reduceIte]
        omega
      rw [hna]; simp
    · have hine : i ≠ ⟨3, by rw [seqW_len]; omega⟩ := fun h => h3 (congrArg Fin.val h)
      simp only [hine, ↓reduceIte]
      by_cases hlt3 : i.1 < 3
      · by_cases hm0 : m = 0
        · subst hm0
          have hna : nextArrival (seqW 0) i.1 = 4 := by
            change nextArrival (seqW 0) i.1 = 3 * 0 + 4
            rw [← seqW_len 0]
            apply nextArrival_eq_length
            intro s his hslt
            have hslt' : s < 4 := by have hl := seqW_len 0; omega
            rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem i.2]
            simp only [Option.some.injEq, ne_eq]
            rw [seqW_get 0 hslt', seqW_get 0 hi]
            split_ifs <;> omega
          rw [hna]; simp only [hW, h3, hlt3, ↓reduceIte, absLoss]
          push_cast
          have : (i.1 : ℝ) ≤ 2 := by exact_mod_cast (show i.1 ≤ 2 by omega)
          have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hi4 : i.1 + 4 < (seqW m).length := by have hl := seqW_len m; omega
          have hna : nextArrival (seqW m) i.1 = i.1 + 4 := by
            apply nextArrival_eq_of_first hi4 (by omega)
            · rw [List.getElem?_eq_getElem hi4, List.getElem?_eq_getElem i.2]
              congr 1; rw [seqW_get m (by omega), seqW_get m hi]
              simp only [h3, hlt3, show i.1 + 4 ≠ 3 by omega, show ¬ (i.1 + 4 < 3) by omega, ↓reduceIte]
              omega
            · intro s his hst
              have hslt : s < (seqW m).length := by have hl := seqW_len m; omega
              rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem i.2]
              simp only [Option.some.injEq, ne_eq]
              rw [seqW_get m (by omega), seqW_get m hi]
              simp only [h3, hlt3, ↓reduceIte]
              split_ifs <;> omega
          rw [hna]; simp only [hW, h3, hlt3, ↓reduceIte, absLoss]
          push_cast; rw [abs_of_nonneg (by linarith)]; linarith
      · by_cases hnext : i.1 + 3 < 3 * m + 4
        · have hi3' : i.1 + 3 < (seqW m).length := by have hl := seqW_len m; omega
          have hna : nextArrival (seqW m) i.1 = i.1 + 3 := by
            apply nextArrival_eq_of_first hi3' (by omega)
            · rw [List.getElem?_eq_getElem hi3', List.getElem?_eq_getElem i.2]
              congr 1; rw [seqW_get m (by omega), seqW_get m hi]
              simp only [h3, hlt3, show i.1 + 3 ≠ 3 by omega, show ¬ (i.1 + 3 < 3) by omega, ↓reduceIte]
              omega
            · intro s his hst
              have hslt : s < (seqW m).length := by have hl := seqW_len m; omega
              rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem i.2]
              simp only [Option.some.injEq, ne_eq]
              rw [seqW_get m (by omega), seqW_get m hi]
              simp only [h3, hlt3, show s ≠ 3 by omega, show ¬ (s < 3) by omega, ↓reduceIte]
              omega
          rw [hna]; simp only [hW, h3, hlt3, ↓reduceIte, absLoss]
          push_cast; rw [abs_of_nonneg (by linarith)]; linarith
        · have hna : nextArrival (seqW m) i.1 = 3 * m + 4 := by
            rw [← seqW_len m]
            apply nextArrival_eq_length
            intro s his hslt
            have hslt' : s < 3 * m + 4 := by have hl := seqW_len m; omega
            rw [List.getElem?_eq_getElem hslt, List.getElem?_eq_getElem i.2]
            simp only [Option.some.injEq, ne_eq]
            rw [seqW_get m hslt', seqW_get m hi]
            simp only [h3, hlt3, show s ≠ 3 by omega, show ¬ (s < 3) by omega, ↓reduceIte]
            omega
          rw [hna]; simp only [hW, h3, hlt3, ↓reduceIte, absLoss]
          have h1 : (i.1 : ℝ) + 1 ≤ ((3 * m + 4 : ℕ) : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ 3 * m + 4 by omega)
          have h2 : ((3 * m + 4 : ℕ) : ℝ) - ((i.1 : ℝ) + 1) ≤ 2 := by
            have : 3 * m + 4 ≤ i.1 + 3 := by omega
            have : ((3 * m + 4 : ℕ) : ℝ) ≤ (i.1 : ℝ) + 3 := by exact_mod_cast this
            linarith
          push_cast at h1 h2 ⊢
          rw [abs_of_nonneg (by linarith)]; linarith
  calc ∑ i : Fin (seqW m).length, absLoss (nextArrival (seqW m) i.1) (hW m i.1)
      ≤ ∑ i : Fin (seqW m).length, (if i = ⟨3, by rw [seqW_len]; omega⟩ then (0 : ℝ) else 2) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = 6 * (m : ℝ) + 6 := by
        have hrewrite : ∀ i : Fin (seqW m).length,
            (if i = ⟨3, by rw [seqW_len]; omega⟩ then (0 : ℝ) else 2) =
            2 - (if i = ⟨3, by rw [seqW_len]; omega⟩ then (2 : ℝ) else 0) := by
          intro i; split_ifs <;> ring
        simp_rw [hrewrite]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        have h3sum : ∑ i : Fin (seqW m).length,
            (if i = ⟨3, by rw [seqW_len]; omega⟩ then (2 : ℝ) else 0) = 2 := by simp
        rw [h3sum, seqW_len]; simp only [nsmul_eq_mul]; push_cast; ring

theorem seqW_wrong_cost (m : ℕ) (Cs : Fin ((seqW m).length + 1) → Finset ℕ)
    (hW_tr : IsWrongTraj 3 ∅ (seqW m) (hW m) Cs) :
    trajCost (seqW m) Cs = 3 * m + 4 := by
  have hinv : ∀ (t : ℕ) (ht : t ≤ 3 * m + 4),
      (t = 0 → Cs ⟨0, by rw [seqW_len]; omega⟩ = ∅) ∧
      (t = 1 → Cs ⟨1, by rw [seqW_len]; omega⟩ = {0} ∧ storedPred (seqW m) (hW m) 1 0 = 2) ∧
      (t = 2 → Cs ⟨2, by rw [seqW_len]; omega⟩ = {0, 1} ∧
        storedPred (seqW m) (hW m) 2 0 = 2 ∧ storedPred (seqW m) (hW m) 2 1 = 3) ∧
      (t = 3 → Cs ⟨3, by rw [seqW_len]; omega⟩ = {0, 1, 2} ∧
        storedPred (seqW m) (hW m) 3 0 = 2 ∧ storedPred (seqW m) (hW m) 3 1 = 3 ∧
        storedPred (seqW m) (hW m) 3 2 = 4) ∧
      (4 ≤ t →
        let r := (t - 4) % 3
        Cs ⟨t, by rw [seqW_len]; omega⟩ = {3, (r + 1) % 3, (r + 2) % 3} ∧
        storedPred (seqW m) (hW m) t 3 = ((3 * m + 4 : ℕ) : ℝ) ∧
        storedPred (seqW m) (hW m) t ((r + 1) % 3) = ((t - 1 : ℕ) : ℝ) ∧
        storedPred (seqW m) (hW m) t ((r + 2) % 3) = (t : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => hW_tr.1, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hst := hW_tr.2 ⟨t, by rw [seqW_len]; omega⟩
      have hcs_cast : Cs (⟨t, by rw [seqW_len]; omega⟩ : Fin (seqW m).length).castSucc = Cs ⟨t, by rw [seqW_len]; omega⟩ := rfl
      have hcs_succ : Cs (⟨t, by rw [seqW_len]; omega⟩ : Fin (seqW m).length).succ = Cs ⟨t + 1, by rw [seqW_len]; omega⟩ := rfl
      have hget : (seqW m)[t]'(by rw [seqW_len]; omega) =
          if t = 3 then 3 else if t < 3 then t else (t - 4) % 3 := seqW_get m (by omega)
      have hget_fin : (seqW m)[(⟨t, by rw [seqW_len]; omega⟩ : Fin (seqW m).length)] =
          (seqW m)[t]'(by rw [seqW_len]; omega) := rfl
      have hupd : storedPred (seqW m) (hW m) (t + 1) =
          Function.update (storedPred (seqW m) (hW m) t)
            ((seqW m)[t]'(by rw [seqW_len]; omega)) (hW m t) :=
        storedPred_succ_of_lt (seqW m) (hW m) (by rw [seqW_len]; omega)
      refine ⟨fun h => by omega, ?_, ?_, ?_, ?_⟩
      · intro ht1
        have ht0 : t = 0 := by omega
        subst ht0
        have hC0 := hprev.1 rfl
        have hx0 : (seqW m)[0]'(by rw [seqW_len]; omega) = 0 := by simp [hget]
        rw [hcs_cast, hcs_succ, hget_fin, hC0, hx0] at hst
        rcases hst with ⟨hm, _⟩ | ⟨_, _, hEq⟩ | ⟨_, hc, _⟩
        · exact absurd hm (Finset.notMem_empty _)
        · refine ⟨by simpa using hEq, ?_⟩
          rw [hupd, hx0]; simp [hW]
        · simp at hc
      · intro ht2
        have ht1 : t = 1 := by omega
        subst ht1
        obtain ⟨hC1, hp0⟩ := hprev.2.1 rfl
        have hx1 : (seqW m)[1]'(by rw [seqW_len]; omega) = 1 := by simp [hget]
        rw [hcs_cast, hcs_succ, hget_fin, hC1, hx1] at hst
        rcases hst with ⟨hm, _⟩ | ⟨_, _, hEq⟩ | ⟨_, hc, _⟩
        · simp at hm
        · refine ⟨by rw [hEq]; ext y; simp; omega, ?_, ?_⟩
          · rw [hupd, hx1]; simp [Function.update, hp0]
          · rw [hupd, hx1]; simp [hW]
        · simp at hc
      · intro ht3
        have ht2 : t = 2 := by omega
        subst ht2
        obtain ⟨hC2, hp0, hp1⟩ := hprev.2.2.1 rfl
        have hx2 : (seqW m)[2]'(by rw [seqW_len]; omega) = 2 := by simp [hget]
        rw [hcs_cast, hcs_succ, hget_fin, hC2, hx2] at hst
        rcases hst with ⟨hm, _⟩ | ⟨_, _, hEq⟩ | ⟨_, hc, _⟩
        · simp at hm
        · refine ⟨by rw [hEq]; ext y; simp; omega, ?_, ?_, ?_⟩
          · rw [hupd, hx2]; simp [Function.update, hp0]
          · rw [hupd, hx2]; simp [Function.update, hp1]
          · rw [hupd, hx2]; simp [hW]
        · simp at hc
      · intro ht4
        by_cases ht3 : t = 3
        · subst ht3
          obtain ⟨hC3, hp0, hp1, hp2⟩ := hprev.2.2.2.1 rfl
          have hx3 : (seqW m)[3]'(by rw [seqW_len]; omega) = 3 := by simp [hget]
          rw [hcs_cast, hcs_succ, hget_fin, hC3, hx3] at hst
          rcases hst with ⟨hm, _⟩ | ⟨_, hlt, _⟩ | ⟨_, _, e, heC, hwrong, _, hEq⟩
          · simp at hm
          · simp at hlt
          · have hex : ∃ z ∈ ({0, 1, 2} : Finset ℕ), storedPred (seqW m) (hW m) 3 z < (3 : ℝ) :=
              ⟨0, by simp, by rw [hp0]; norm_num⟩
            have hpe := hwrong hex
            have he0 : e = 0 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at heC
              rcases heC with rfl | rfl | rfl
              · rfl
              · rw [hp1] at hpe; push_cast at hpe; linarith
              · rw [hp2] at hpe; push_cast at hpe; linarith
            subst he0
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hEq]; ext y; simp [or_comm]
            · rw [hupd, hx3]; simp [hW]
            · rw [hupd, hx3]; simp [Function.update, hp1]
            · rw [hupd, hx3]; simp [Function.update, hp2]
        · have ht_ge4 : 4 ≤ t := by omega
          obtain ⟨hCt, hp3, hp1, hp2⟩ := hprev.2.2.2.2 ht_ge4
          set r := (t - 4) % 3
          have hxt : (seqW m)[t]'(by rw [seqW_len]; omega) = r := by
            rw [hget]; simp [show t ≠ 3 by omega, show ¬ (t < 3) by omega, r]
          have hr_not_in : r ∉ ({3, (r + 1) % 3, (r + 2) % 3} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          rw [hcs_cast, hcs_succ, hget_fin, hCt, hxt] at hst
          rcases hst with ⟨hm, _⟩ | ⟨_, hlt, _⟩ | ⟨_, _, e, heC, hwrong, _, hEq⟩
          · exact absurd hm hr_not_in
          · have hc3 : ({3, (r + 1) % 3, (r + 2) % 3} : Finset ℕ).card = 3 := by
              have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
              rcases hr012 with hr | hr | hr <;> simp [hr]
            omega
          · have hex : ∃ z ∈ ({3, (r + 1) % 3, (r + 2) % 3} : Finset ℕ),
                storedPred (seqW m) (hW m) t z < (t : ℝ) := by
              refine ⟨(r + 1) % 3, by simp, ?_⟩
              rw [hp1]
              have : t - 1 < t := by omega
              exact_mod_cast this
            have hpe := hwrong hex
            have he1 : e = (r + 1) % 3 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at heC
              rcases heC with rfl | rfl | rfl
              · rw [hp3] at hpe
                have : (t : ℝ) ≤ ((3 * m + 4 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 3 * m + 4 by omega)
                linarith
              · rfl
              · rw [hp2] at hpe; linarith
            subst he1
            have hr1' : ((t + 1 - 4) % 3 + 1) % 3 = (r + 2) % 3 := by omega
            have hr2' : ((t + 1 - 4) % 3 + 2) % 3 = r := by omega
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hEq, hr1', hr2']
              ext y; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
              have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
              rcases hr012 with hr | hr | hr <;> simp [hr] <;> omega
            · rw [hupd, hxt]; simp [Function.update, show (3 : ℕ) ≠ r by omega, hp3]
            · rw [hr1', hupd, hxt]; simp [Function.update, show (r + 2) % 3 ≠ r by omega, hp2]
            · rw [hr2', hupd, hxt]; simp [Function.update, hW, show t ≠ 3 by omega, show ¬ (t < 3) by omega]
  unfold trajCost
  have hall : ∀ i : Fin (seqW m).length, (seqW m)[i] ∉ Cs i.castSucc := by
    intro i
    have hi : i.1 < 3 * m + 4 := by have h2 := i.2; have hl := seqW_len m; omega
    have hget : (seqW m)[i] = if i.1 = 3 then 3 else if i.1 < 3 then i.1 else (i.1 - 4) % 3 := seqW_get m hi
    have hst := hinv i.1 (by omega)
    have hci : Cs i.castSucc = Cs ⟨i.1, by have h2 := i.2; omega⟩ := rfl
    rw [hci, hget]
    rcases i with ⟨idx, hidx⟩
    dsimp only at *
    rcases idx with _ | _ | _ | _ | idx4
    · rw [hst.1 rfl]; exact Finset.notMem_empty _
    · rw [(hst.2.1 rfl).1]; simp
    · rw [(hst.2.2.1 rfl).1]; simp
    · rw [(hst.2.2.2.1 rfl).1]; simp
    · rw [(hst.2.2.2.2 (by omega)).1]
      simp only [show idx4 + 4 ≠ 3 by omega, show ¬ (idx4 + 4 < 3) by omega, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton]
      omega
  rw [Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_univ, Fintype.card_fin, seqW_len]
theorem prove_claim_2 : claim_2 := by
  refine ⟨1 / 4, by norm_num, 6, fun ε hε => ?_⟩
  let m : ℕ := Nat.floor ((2 * ε - 3) / 3)
  have hm_le : (m : ℝ) ≤ (2 * ε - 3) / 3 := Nat.floor_le (by linarith)
  have hm_gt : (2 * ε - 3) / 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨3, seqW m, hW m, by omega, ?_, ?_, ?_⟩
  · have := (seqW_optCost_bounds m).1; omega
  · have hopt4 : (4 : ℝ) ≤ (optCost 3 ∅ (seqW m) : ℝ) := by exact_mod_cast (seqW_optCost_bounds m).1
    have herr := seqW_predError_le m
    nlinarith
  · intro Cs hCs
    have hopt5 : (optCost 3 ∅ (seqW m) : ℝ) ≤ 5 := by exact_mod_cast (seqW_optCost_bounds m).2
    rw [seqW_wrong_cost m Cs hCs]
    push_cast
    nlinarith

/-- An online deterministic caching algorithm produces a valid eviction choice given
the current cache and request (with arbitrary internal state). -/
structure OnlineCacheAlg (α : Type) [DecidableEq α] (k : ℕ) where
  State : Type
  init : Finset α → State
  step : State → Finset α → α → State × Finset α
  valid : ∀ s C x, C.card ≤ k → ValidCacheStep k x C (step s C x).2

def runAlgAux {α : Type} [DecidableEq α] {k : ℕ} (A : OnlineCacheAlg α k) :
    A.State → Finset α → List α → Finset α × ℕ
  | _, C, [] => (C, 0)
  | s, C, x :: xs =>
    let p := A.step s C x
    let r := runAlgAux A p.1 p.2 xs
    (r.1, (if x ∉ C then 1 else 0) + r.2)

def algCost {α : Type} [DecidableEq α] {k : ℕ} (A : OnlineCacheAlg α k)
    (C₀ : Finset α) (σ : List α) : ℕ :=
  (runAlgAux A (A.init C₀) C₀ σ).2

/-- Lazy reconciliation eviction step: when x ∉ C_alg and cache is full, evict an element of C_alg \ C_target'. -/
noncomputable def lazyReconcileStep {α : Type} [DecidableEq α] (k : ℕ)
    (C_alg C_target' : Finset α) (x : α) : Finset α :=
  if x ∈ C_alg then C_alg
  else if C_alg.card < k then insert x C_alg
  else if hne : (C_alg \ C_target').Nonempty then insert x (C_alg.erase hne.choose)
  else if hne2 : C_alg.Nonempty then insert x (C_alg.erase hne2.choose)
  else C_alg

theorem lazyReconcileStep_valid {α : Type} [DecidableEq α] {k : ℕ}
    {C_alg C_target' : Finset α} {x : α} (hC : C_alg.card ≤ k) (hk : 1 ≤ k) :
    ValidCacheStep k x C_alg (lazyReconcileStep k C_alg C_target' x) := by
  unfold lazyReconcileStep
  by_cases hx : x ∈ C_alg
  · simp only [hx, ↓reduceIte]; exact Or.inl ⟨hx, rfl⟩
  · simp only [hx, ↓reduceIte]
    by_cases hlt : C_alg.card < k
    · simp only [hlt, ↓reduceIte]; exact Or.inr (Or.inl ⟨hx, hlt, rfl⟩)
    · simp only [hlt, ↓reduceIte]
      have hEq : C_alg.card = k := by omega
      by_cases hne : (C_alg \ C_target').Nonempty
      · simp only [hne, ↓reduceDIte]
        exact Or.inr (Or.inr ⟨hx, hEq, hne.choose, (Finset.mem_sdiff.mp hne.choose_spec).1, rfl⟩)
      · simp only [hne, ↓reduceDIte]
        have hne2 : C_alg.Nonempty := Finset.card_pos.mp (by omega)
        simp only [hne2, ↓reduceDIte]
        exact Or.inr (Or.inr ⟨hx, hEq, hne2.choose, hne2.choose_spec, rfl⟩)

theorem lazyReconcileStep_potential {α : Type} [DecidableEq α] {k : ℕ}
    {C_alg C_X C_X' : Finset α} {x : α}
    (hcard_eq : C_alg.card = C_X.card) (hC : C_alg.card ≤ k)
    (hlt_eq : C_alg.card < k → C_alg = C_X)
    (hstepX : ValidCacheStep k x C_X C_X') :
    let C_alg' := lazyReconcileStep k C_alg C_X' x
    C_alg'.card = C_X'.card ∧
    (C_alg'.card < k → C_alg' = C_X') ∧
    (if x ∉ C_alg then 1 else 0) + (C_alg' \ C_X').card ≤
      (C_alg \ C_X).card + (if x ∉ C_X then 1 else 0) := by
  have hxX' : x ∈ C_X' := by
    rcases hstepX with ⟨hx, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact hx
    · exact Finset.mem_insert_self x C_X
    · exact Finset.mem_insert_self x _
  have hX'_card : C_X'.card = if x ∉ C_X ∧ C_X.card < k then C_X.card + 1 else C_X.card := by
    rcases hstepX with ⟨hx, rfl⟩ | ⟨hx, hlt, rfl⟩ | ⟨hx, heq, e, he, rfl⟩
    · simp [hx]
    · simp only [hx, not_false_eq_true, hlt, and_self, ↓reduceIte]
      exact Finset.card_insert_of_notMem hx
    · simp only [hx, not_false_eq_true, heq, lt_self_iff_false, and_false, ↓reduceIte]
      have hx' : x ∉ C_X.erase e := fun h => hx (Finset.mem_of_mem_erase h)
      have hpos : 1 ≤ C_X.card := Finset.one_le_card.mpr ⟨e, he⟩
      rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem he]; omega
  unfold lazyReconcileStep
  by_cases hxA : x ∈ C_alg
  · simp only [hxA, not_true_eq_false, ↓reduceIte, zero_add]
    rcases hstepX with ⟨hxX, rfl⟩ | ⟨hxX, hlt, rfl⟩ | ⟨hxX, heq, e, he, rfl⟩
    · exact ⟨hcard_eq, hlt_eq, by simp [hxX]⟩
    · exfalso
      have heq := hlt_eq (by omega)
      rw [heq] at hxA; exact hxX hxA
    · have hcard' : C_alg.card = (insert x (C_X.erase e)).card := by
        have hx' : x ∉ C_X.erase e := fun h => hxX (Finset.mem_of_mem_erase h)
        have hpos : 1 ≤ C_X.card := Finset.one_le_card.mpr ⟨e, he⟩
        rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem he]; omega
      refine ⟨hcard', fun hlt => by omega, ?_⟩
      simp only [hxX, not_false_eq_true, ↓reduceIte]
      have hsub : C_alg \ insert x (C_X.erase e) ⊆ C_alg \ C_X.erase e :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)
      exact le_trans (Finset.card_le_card hsub) (card_sdiff_erase_le C_alg C_X e)
  · simp only [hxA, not_false_eq_true, ↓reduceIte]
    by_cases hlt : C_alg.card < k
    · simp only [hlt, ↓reduceIte]
      have heq : C_alg = C_X := hlt_eq hlt
      subst heq
      rcases hstepX with ⟨hxX, rfl⟩ | ⟨hxX, _, rfl⟩ | ⟨_, heq, _, _, rfl⟩
      · exact absurd hxX hxA
      · exact ⟨rfl, fun _ => rfl, by simp [hxA]⟩
      · omega
    · simp only [hlt, ↓reduceIte]
      have hCeq : C_alg.card = k := by omega
      have hXeq : C_X.card = k := by omega
      have hX'eq : C_X'.card = k := by rw [hX'_card]; simp [hXeq]
      have hne : (C_alg \ C_X').Nonempty := by
        have h1 : (C_alg \ C_X').card + (C_alg ∩ C_X').card = C_alg.card :=
          Finset.card_sdiff_add_card_inter C_alg C_X'
        have h2 : (C_X' \ C_alg).card + (C_X' ∩ C_alg).card = C_X'.card :=
          Finset.card_sdiff_add_card_inter C_X' C_alg
        rw [Finset.inter_comm C_X' C_alg] at h2
        have hxmem : x ∈ C_X' \ C_alg := Finset.mem_sdiff.mpr ⟨hxX', hxA⟩
        have hpos : 1 ≤ (C_X' \ C_alg).card := Finset.one_le_card.mpr ⟨x, hxmem⟩
        exact Finset.card_pos.mp (by omega)
      simp only [hne, ↓reduceDIte]
      set e := hne.choose
      have he_mem : e ∈ C_alg \ C_X' := hne.choose_spec
      have heA : e ∈ C_alg := (Finset.mem_sdiff.mp he_mem).1
      have heX' : e ∉ C_X' := (Finset.mem_sdiff.mp he_mem).2
      have hcard' : (insert x (C_alg.erase e)).card = C_X'.card := by
        have hx' : x ∉ C_alg.erase e := fun h => hxA (Finset.mem_of_mem_erase h)
        have hpos : 1 ≤ C_alg.card := Finset.one_le_card.mpr ⟨e, heA⟩
        rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem heA]; omega
      refine ⟨hcard', fun hlt' => by omega, ?_⟩
      have heq_sdiff : insert x (C_alg.erase e) \ C_X' = (C_alg \ C_X').erase e := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne_e, hyA⟩, hnyX'⟩
          · exact absurd hxX' hnyX'
          · exact ⟨hne_e, hyA, hnyX'⟩
        · rintro ⟨hne_e, hyA, hnyX'⟩
          exact ⟨Or.inr ⟨hne_e, hyA⟩, hnyX'⟩
      rw [heq_sdiff, Finset.card_erase_of_mem he_mem]
      have hpos_sd : 1 ≤ (C_alg \ C_X').card := Finset.one_le_card.mpr ⟨e, he_mem⟩
      rcases hstepX with ⟨hxX, rfl⟩ | ⟨hxX, hltX, rfl⟩ | ⟨hxX, _, eX, _, rfl⟩
      · simp only [hxX, not_true_eq_false, ↓reduceIte, add_zero]; omega
      · omega
      · simp only [hxX, not_false_eq_true, ↓reduceIte]
        have hsub : C_alg \ insert x (C_X.erase eX) ⊆ C_alg \ C_X.erase eX :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)
        have hle := le_trans (Finset.card_le_card hsub) (card_sdiff_erase_le C_alg C_X eX)
        omega

theorem finset_sdiff_card_triangle {α : Type} [DecidableEq α] (X Y Z : Finset α) :
    (X \ Z).card ≤ (X \ Y).card + (Y \ Z).card := by
  have hsub : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
    intro a ha
    rcases Finset.mem_sdiff.mp ha with ⟨haX, haZ⟩
    by_cases haY : a ∈ Y
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨haY, haZ⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haX, haY⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

theorem cache_diff_step_le {α : Type} [DecidableEq α] {k : ℕ}
    {C_A C_A' C_B C_B' : Finset α} {x : α}
    (hA : ValidCacheStep k x C_A C_A') (hB : ValidCacheStep k x C_B C_B') :
    (C_A' \ C_B').card ≤ (C_A \ C_B).card + (if x ∉ C_A then 1 else 0) + (if x ∉ C_B then 1 else 0) := by
  have hA_sub : C_A' ⊆ insert x C_A := by
    rcases hA with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, e, _, rfl⟩
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl
    · exact Finset.insert_subset_insert x (Finset.erase_subset e C_A)
  have hA_card : (C_A' \ C_B).card ≤ (C_A \ C_B).card + (if x ∉ C_A then 1 else 0) := by
    rcases hA with ⟨hxA, rfl⟩ | ⟨hxA, _, rfl⟩ | ⟨hxA, _, e, _, rfl⟩
    · simp [hxA]
    · simp only [hxA, not_false_eq_true, ↓reduceIte]; exact card_sdiff_insert_le C_A C_B x
    · simp only [hxA, not_false_eq_true, ↓reduceIte]
      exact le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff hA_sub Finset.Subset.rfl))
        (card_sdiff_insert_le C_A C_B x)
  have hB_card : (C_A' \ C_B').card ≤ (C_A' \ C_B).card + (if x ∉ C_B then 1 else 0) := by
    rcases hB with ⟨hxB, rfl⟩ | ⟨hxB, _, rfl⟩ | ⟨hxB, _, e, _, rfl⟩
    · simp [hxB]
    · simp only [hxB, not_false_eq_true, ↓reduceIte]
      have : (C_A' \ insert x C_B).card ≤ (C_A' \ C_B).card := Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert x C_B))
      omega
    · simp only [hxB, not_false_eq_true, ↓reduceIte]
      have hsub : C_A' \ insert x (C_B.erase e) ⊆ C_A' \ C_B.erase e :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)
      exact le_trans (Finset.card_le_card hsub) (card_sdiff_erase_le C_A' C_B e)
  omega

/-- Deterministic black-box combiner state: (mode_is_B, stateA, cacheA, costA, stateB, cacheB, costB). -/
structure BBState (α : Type) [DecidableEq α] (k : ℕ)
    (A B : OnlineCacheAlg α k) where
  followB : Bool
  sA : A.State
  cA_cache : Finset α
  cA_cost : ℕ
  sB : B.State
  cB_cache : Finset α
  cB_cost : ℕ

noncomputable def blackBoxComb {α : Type} [DecidableEq α] (k : ℕ) (hk : 1 ≤ k)
    (A B : OnlineCacheAlg α k) : OnlineCacheAlg α k where
  State := BBState α k A B
  init C₀ := ⟨false, A.init C₀, C₀, 0, B.init C₀, C₀, 0⟩
  step st C_alg x :=
    let pA := A.step st.sA st.cA_cache x
    let pB := B.step st.sB st.cB_cache x
    let cA' := st.cA_cost + if x ∉ st.cA_cache then 1 else 0
    let cB' := st.cB_cost + if x ∉ st.cB_cache then 1 else 0
    let target' := if st.followB then pB.2 else pA.2
    let C_alg' := lazyReconcileStep k C_alg target' x
    let followB' :=
      if !st.followB then decide (cA' ≥ 2 * cB' ∧ 0 < cA')
      else !decide (cB' ≥ 2 * cA' ∧ 0 < cB')
    (⟨followB', pA.1, pA.2, cA', pB.1, pB.2, cB'⟩, C_alg')
  valid _ _ _ hC := lazyReconcileStep_valid hC hk

theorem blackBoxComb_bound {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (A B : OnlineCacheAlg α k) (C₀ : Finset α) (hC₀ : C₀.card ≤ k) (σ : List α) :
    algCost (blackBoxComb k hk A B) C₀ σ ≤ 9 * min (algCost A C₀ σ) (algCost B C₀ σ) := by
  have hmain : ∀ (xs : List α) (st : BBState α k A B) (C_alg : Finset α)
      (costPrev M : ℕ),
      C_alg.card ≤ k →
      C_alg.card = st.cA_cache.card →
      C_alg.card = st.cB_cache.card →
      (C_alg.card < k → C_alg = st.cA_cache ∧ C_alg = st.cB_cache) →
      (st.cA_cache \ st.cB_cache).card ≤ st.cA_cost + st.cB_cost →
      (st.cB_cache \ st.cA_cache).card ≤ st.cA_cost + st.cB_cost →
      (st.cA_cost = 0 → st.cB_cost = 0 ∧ st.cA_cache = st.cB_cache) →
      (st.cB_cost = 0 → st.cA_cost = 0 ∧ st.cA_cache = st.cB_cache) →
      (!st.followB → (st.cA_cost < 2 * st.cB_cost ∨ st.cA_cost = 0) ∧ M ≤ st.cA_cost ∧ 2 * M ≤ st.cB_cost ∧
        costPrev + (C_alg \ st.cA_cache).card ≤ st.cA_cost + 8 * M) →
      (st.followB → (st.cB_cost < 2 * st.cA_cost ∨ st.cB_cost = 0) ∧ M ≤ st.cB_cost ∧ 2 * M ≤ st.cA_cost ∧
        costPrev + (C_alg \ st.cB_cache).card ≤ st.cB_cost + 8 * M) →
      costPrev + (runAlgAux (blackBoxComb k hk A B) st C_alg xs).2 ≤
        9 * min (st.cA_cost + (runAlgAux A st.sA st.cA_cache xs).2)
                (st.cB_cost + (runAlgAux B st.sB st.cB_cache xs).2) := by
    intro xs
    induction xs with
    | nil =>
      intro st C_alg costPrev M _ _ _ _ _ _ _ _ hInvA hInvB
      simp only [runAlgAux, add_zero]
      cases hfb : st.followB
      · obtain ⟨h1, h2, h3, h4⟩ := hInvA (by simp [hfb])
        omega
      · obtain ⟨h1, h2, h3, h4⟩ := hInvB (by simp [hfb])
        omega
    | cons x xs ih =>
      intro st C_alg costPrev M hCk hcardA hcardB hlt_eq hAB hBA hzA hzB hInvA hInvB
      set pA := A.step st.sA st.cA_cache x
      set pB := B.step st.sB st.cB_cache x
      have hstepA : ValidCacheStep k x st.cA_cache pA.2 := A.valid st.sA st.cA_cache x (by omega)
      have hstepB : ValidCacheStep k x st.cB_cache pB.2 := B.valid st.sB st.cB_cache x (by omega)
      set mA : ℕ := if x ∉ st.cA_cache then 1 else 0
      set mB : ℕ := if x ∉ st.cB_cache then 1 else 0
      set mAlg : ℕ := if x ∉ C_alg then 1 else 0
      set cA' := st.cA_cost + mA
      set cB' := st.cB_cost + mB
      have hAB' : (pA.2 \ pB.2).card ≤ cA' + cB' := by
        have := cache_diff_step_le hstepA hstepB
        dsimp only [mA, mB, cA', cB'] at *; omega
      have hBA' : (pB.2 \ pA.2).card ≤ cA' + cB' := by
        have := cache_diff_step_le hstepB hstepA
        dsimp only [mA, mB, cA', cB'] at *; omega
      have hzA' : cA' = 0 → cB' = 0 ∧ pA.2 = pB.2 := by
        intro hc0
        have h0A : st.cA_cost = 0 := by omega
        have hmA0 : mA = 0 := by omega
        have hxA : x ∈ st.cA_cache := by by_contra h; simp [mA, h] at hmA0
        obtain ⟨h0B, hEq⟩ := hzA h0A
        have hxB : x ∈ st.cB_cache := hEq ▸ hxA
        have hmB0 : mB = 0 := by simp [mB, hxB]
        have hpA : pA.2 = st.cA_cache := by rcases hstepA with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd hxA h; exact absurd hxA h]
        have hpB : pB.2 = st.cB_cache := by rcases hstepB with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd hxB h; exact absurd hxB h]
        exact ⟨by omega, by rw [hpA, hpB, hEq]⟩
      have hzB' : cB' = 0 → cA' = 0 ∧ pA.2 = pB.2 := by
        intro hc0
        have h0B : st.cB_cost = 0 := by omega
        have hmB0 : mB = 0 := by omega
        have hxB : x ∈ st.cB_cache := by by_contra h; simp [mB, h] at hmB0
        obtain ⟨h0A, hEq⟩ := hzB h0B
        have hxA : x ∈ st.cA_cache := hEq.symm ▸ hxB
        have hmA0 : mA = 0 := by simp [mA, hxA]
        have hpA : pA.2 = st.cA_cache := by rcases hstepA with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd hxA h; exact absurd hxA h]
        have hpB : pB.2 = st.cB_cache := by rcases hstepB with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact absurd hxB h; exact absurd hxB h]
        exact ⟨by omega, by rw [hpA, hpB, hEq]⟩
      have hcardAB' : pA.2.card = pB.2.card ∧ (pA.2.card < k → pA.2 = pB.2) := by
        by_cases hlt : C_alg.card < k
        · obtain ⟨hEqA, hEqB⟩ := hlt_eq hlt
          have hABeq : st.cA_cache = st.cB_cache := hEqA.symm.trans hEqB
          rcases hstepA with ⟨hxA, h1⟩ | ⟨hxA, hltA, h1⟩ | ⟨_, heqA, _⟩
          · rcases hstepB with ⟨_, h2⟩ | ⟨hxB, _, _⟩ | ⟨_, heqB, _⟩
            · rw [h1, h2, hABeq]; exact ⟨rfl, fun _ => rfl⟩
            · rw [← hABeq] at hxB; exact absurd hxA hxB
            · omega
          · rcases hstepB with ⟨hxB, _⟩ | ⟨_, _, h2⟩ | ⟨_, heqB, _⟩
            · rw [← hABeq] at hxB; exact absurd hxB hxA
            · rw [h1, h2, hABeq]; exact ⟨rfl, fun _ => rfl⟩
            · omega
          · omega
        · have hAeq : st.cA_cache.card = k := by omega
          have hBeq : st.cB_cache.card = k := by omega
          have hpA_c : pA.2.card = k := by
            rcases hstepA with ⟨_, h⟩ | ⟨_, hl, _⟩ | ⟨hx, _, e, he, h⟩
            · rw [h]; exact hAeq
            · omega
            · rw [h]; have hx' : x ∉ st.cA_cache.erase e := fun h0 => hx (Finset.mem_of_mem_erase h0)
              have hpos : 1 ≤ st.cA_cache.card := Finset.one_le_card.mpr ⟨e, he⟩
              rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem he]; omega
          have hpB_c : pB.2.card = k := by
            rcases hstepB with ⟨_, h⟩ | ⟨_, hl, _⟩ | ⟨hx, _, e, he, h⟩
            · rw [h]; exact hBeq
            · omega
            · rw [h]; have hx' : x ∉ st.cB_cache.erase e := fun h0 => hx (Finset.mem_of_mem_erase h0)
              have hpos : 1 ≤ st.cB_cache.card := Finset.one_le_card.mpr ⟨e, he⟩
              rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem he]; omega
          exact ⟨by omega, fun hlt' => by omega⟩
      cases hfb : st.followB
      · obtain ⟨hc_le, hMA, hMB, hpot⟩ := hInvA (by simp [hfb])
        have hrec := lazyReconcileStep_potential hcardA hCk (fun h => (hlt_eq h).1) hstepA
        set C_alg' := lazyReconcileStep k C_alg pA.2 x
        have hCk' : C_alg'.card ≤ k := validCacheStep_card hCk (lazyReconcileStep_valid hCk hk)
        have hcardA' : C_alg'.card = pA.2.card := hrec.1
        have hcardB' : C_alg'.card = pB.2.card := hcardA'.trans hcardAB'.1
        have hlt_eq' : C_alg'.card < k → C_alg' = pA.2 ∧ C_alg' = pB.2 := fun h =>
          ⟨hrec.2.1 h, (hrec.2.1 h).trans (hcardAB'.2 (hcardA' ▸ h))⟩
        have hpot' : (costPrev + mAlg) + (C_alg' \ pA.2).card ≤ cA' + 8 * M := by
          have := hrec.2.2; dsimp only [mAlg, mA, cA'] at *; omega
        have hstep_cost : costPrev + (runAlgAux (blackBoxComb k hk A B) st C_alg (x :: xs)).2 =
            (costPrev + mAlg) + (runAlgAux (blackBoxComb k hk A B)
              ⟨decide (cA' ≥ 2 * cB' ∧ 0 < cA'), pA.1, pA.2, cA', pB.1, pB.2, cB'⟩ C_alg' xs).2 := by
          simp only [runAlgAux, blackBoxComb, hfb, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          dsimp only [pA, pB, cA', cB', mA, mB, mAlg, C_alg']
          omega
        have hcostA_eq : st.cA_cost + (runAlgAux A st.sA st.cA_cache (x :: xs)).2 =
            cA' + (runAlgAux A pA.1 pA.2 xs).2 := by
          simp only [runAlgAux]; dsimp only [pA, cA', mA]; omega
        have hcostB_eq : st.cB_cost + (runAlgAux B st.sB st.cB_cache (x :: xs)).2 =
            cB' + (runAlgAux B pB.1 pB.2 xs).2 := by
          simp only [runAlgAux]; dsimp only [pB, cB', mB]; omega
        rw [hstep_cost, hcostA_eq, hcostB_eq]
        by_cases hsw : cA' ≥ 2 * cB' ∧ 0 < cA'
        · have hBpos : 0 < cB' := by
            by_contra hb0; have : cB' = 0 := by omega
            have := (hzB' this).1; omega
          have hcA_eq : cA' = 2 * cB' := by
            have hmA_le : mA ≤ 1 := by dsimp only [mA]; split_ifs <;> omega
            have hmB_le : mB ≤ 1 := by dsimp only [mB]; split_ifs <;> omega
            rcases hc_le with hltA | hA0
            · omega
            · obtain ⟨hB0, hEq⟩ := hzA hA0
              have hmEq : mA = mB := by dsimp only [mA, mB]; rw [hEq]
              omega
          have htri := finset_sdiff_card_triangle C_alg' pA.2 pB.2
          have hpotB : (costPrev + mAlg) + (C_alg' \ pB.2).card ≤ cB' + 8 * cB' := by omega
          simpa [hsw] using ih ⟨true, pA.1, pA.2, cA', pB.1, pB.2, cB'⟩ C_alg' (costPrev + mAlg) cB'
            hCk' hcardA' hcardB' hlt_eq' hAB' hBA' hzA' hzB'
            (by intro h; simp at h)
            (by intro _; dsimp only; refine ⟨Or.inl (by omega), le_rfl, by omega, hpotB⟩)
        · have hcA_lt : cA' < 2 * cB' ∨ cA' = 0 := by
            by_cases hlt : cA' < 2 * cB'
            · exact Or.inl hlt
            · right; by_contra hc0; exact hsw ⟨by omega, by omega⟩
          simpa [hsw] using ih ⟨false, pA.1, pA.2, cA', pB.1, pB.2, cB'⟩ C_alg' (costPrev + mAlg) M
            hCk' hcardA' hcardB' hlt_eq' hAB' hBA' hzA' hzB'
            (by intro _; dsimp only; refine ⟨hcA_lt, by omega, by omega, hpot'⟩)
            (by intro h; simp at h)
      · obtain ⟨hc_le, hMB, hMA, hpot⟩ := hInvB (by simp [hfb])
        have hrec := lazyReconcileStep_potential hcardB hCk (fun h => (hlt_eq h).2) hstepB
        set C_alg' := lazyReconcileStep k C_alg pB.2 x
        have hCk' : C_alg'.card ≤ k := validCacheStep_card hCk (lazyReconcileStep_valid hCk hk)
        have hcardB' : C_alg'.card = pB.2.card := hrec.1
        have hcardA' : C_alg'.card = pA.2.card := hcardB'.trans hcardAB'.1.symm
        have hlt_eq' : C_alg'.card < k → C_alg' = pA.2 ∧ C_alg' = pB.2 := fun h =>
          ⟨(hrec.2.1 h).trans (hcardAB'.2 (hcardA' ▸ h)).symm, hrec.2.1 h⟩
        have hpot' : (costPrev + mAlg) + (C_alg' \ pB.2).card ≤ cB' + 8 * M := by
          have := hrec.2.2; dsimp only [mAlg, mB, cB'] at *; omega
        have hstep_cost : costPrev + (runAlgAux (blackBoxComb k hk A B) st C_alg (x :: xs)).2 =
            (costPrev + mAlg) + (runAlgAux (blackBoxComb k hk A B)
              ⟨!decide (cB' ≥ 2 * cA' ∧ 0 < cB'), pA.1, pA.2, cA', pB.1, pB.2, cB'⟩ C_alg' xs).2 := by
          simp only [runAlgAux, blackBoxComb, hfb, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
          dsimp only [pA, pB, cA', cB', mA, mB, mAlg, C_alg']
          omega
        have hcostA_eq : st.cA_cost + (runAlgAux A st.sA st.cA_cache (x :: xs)).2 =
            cA' + (runAlgAux A pA.1 pA.2 xs).2 := by
          simp only [runAlgAux]; dsimp only [pA, cA', mA]; omega
        have hcostB_eq : st.cB_cost + (runAlgAux B st.sB st.cB_cache (x :: xs)).2 =
            cB' + (runAlgAux B pB.1 pB.2 xs).2 := by
          simp only [runAlgAux]; dsimp only [pB, cB', mB]; omega
        rw [hstep_cost, hcostA_eq, hcostB_eq]
        by_cases hsw : cB' ≥ 2 * cA' ∧ 0 < cB'
        · have hApos : 0 < cA' := by
            by_contra ha0; have : cA' = 0 := by omega
            have := (hzA' this).1; omega
          have hcB_eq : cB' = 2 * cA' := by
            have hmA_le : mA ≤ 1 := by dsimp only [mA]; split_ifs <;> omega
            have hmB_le : mB ≤ 1 := by dsimp only [mB]; split_ifs <;> omega
            rcases hc_le with hltB | hB0
            · omega
            · obtain ⟨hA0, hEq⟩ := hzB hB0
              have hmEq : mA = mB := by dsimp only [mA, mB]; rw [hEq]
              omega
          have htri := finset_sdiff_card_triangle C_alg' pB.2 pA.2
          have hpotA : (costPrev + mAlg) + (C_alg' \ pA.2).card ≤ cA' + 8 * cA' := by omega
          simpa [hsw] using ih ⟨false, pA.1, pA.2, cA', pB.1, pB.2, cB'⟩ C_alg' (costPrev + mAlg) cA'
            hCk' hcardA' hcardB' hlt_eq' hAB' hBA' hzA' hzB'
            (by intro _; dsimp only; refine ⟨Or.inl (by omega), le_rfl, by omega, hpotA⟩)
            (by intro h; simp at h)
        · have hcB_lt : cB' < 2 * cA' ∨ cB' = 0 := by
            by_cases hlt : cB' < 2 * cA'
            · exact Or.inl hlt
            · right; by_contra hc0; exact hsw ⟨by omega, by omega⟩
          simpa [hsw] using ih ⟨true, pA.1, pA.2, cA', pB.1, pB.2, cB'⟩ C_alg' (costPrev + mAlg) M
            hCk' hcardA' hcardB' hlt_eq' hAB' hBA' hzA' hzB'
            (by intro h; simp at h)
            (by intro _; dsimp only; refine ⟨hcB_lt, by omega, by omega, hpot'⟩)
  simpa [algCost, blackBoxComb] using hmain σ ⟨false, A.init C₀, C₀, 0, B.init C₀, C₀, 0⟩ C₀ 0 0
    hC₀ rfl rfl (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun _ => by simp) (fun h => by simp at h)

/-- A randomized online caching algorithm as a finite probability distribution over deterministic online algorithms. -/
structure RandOnlineCacheAlg (α : Type) [DecidableEq α] (k : ℕ) where
  Seed : Type
  [decEqSeed : DecidableEq Seed]
  seeds : Finset Seed
  weight : Seed → ℝ
  weight_nonneg : ∀ ω ∈ seeds, 0 ≤ weight ω
  weight_sum : ∑ ω ∈ seeds, weight ω = 1
  alg : Seed → OnlineCacheAlg α k

def randAlgCost {α : Type} [DecidableEq α] {k : ℕ}
    (R : RandOnlineCacheAlg α k) (C₀ : Finset α) (σ : List α) : ℝ :=
  ∑ ω ∈ R.seeds, R.weight ω * (algCost (R.alg ω) C₀ σ : ℝ)

/-- Theorem 4.3: Black-box combination of an alpha-robust algorithm A and a gamma-competitive
algorithm B yields an algorithm that is simultaneously 9*alpha-robust and 9*gamma-competitive. -/
def claim_16 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (hk : 1 ≤ k) (C₀ : Finset α) (hC₀ : C₀.card ≤ k)
    (ℓ : ℝ → ℝ → ℝ) (alphaFn : ℝ → ℝ) (γ : ℝ)
    (A : (ℕ → ℝ) → RandOnlineCacheAlg α k) (B : RandOnlineCacheAlg α k),
    (∀ (ε : ℝ) (σ : List α) (h : ℕ → ℝ),
      predError ℓ σ h ≤ ε * (optCost k C₀ σ : ℝ) →
      randAlgCost (A h) C₀ σ ≤ alphaFn ε * (optCost k C₀ σ : ℝ)) →
    (∀ (σ : List α), randAlgCost B C₀ σ ≤ γ * (optCost k C₀ σ : ℝ)) →
    ∃ (ALG : (ℕ → ℝ) → RandOnlineCacheAlg α k),
      (∀ (ε : ℝ) (σ : List α) (h : ℕ → ℝ),
        predError ℓ σ h ≤ ε * (optCost k C₀ σ : ℝ) →
        randAlgCost (ALG h) C₀ σ ≤ (9 * alphaFn ε) * (optCost k C₀ σ : ℝ)) ∧
      (∀ (σ : List α) (h : ℕ → ℝ),
        randAlgCost (ALG h) C₀ σ ≤ (9 * γ) * (optCost k C₀ σ : ℝ))

theorem prove_claim_16 : claim_16 := by
  intro α _ k hk C₀ hC₀ ℓ alphaFn γ A B hA hB
  let ALG : (ℕ → ℝ) → RandOnlineCacheAlg α k := fun h =>
    { Seed := (A h).Seed × B.Seed
      decEqSeed := @instDecidableEqProd _ _ (A h).decEqSeed B.decEqSeed
      seeds := (A h).seeds ×ˢ B.seeds
      weight := fun p => (A h).weight p.1 * B.weight p.2
      weight_nonneg := fun p hp =>
        mul_nonneg ((A h).weight_nonneg p.1 (Finset.mem_product.mp hp).1)
                   (B.weight_nonneg p.2 (Finset.mem_product.mp hp).2)
      weight_sum := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum, (A h).weight_sum, B.weight_sum, one_mul]
      alg := fun p => blackBoxComb k hk ((A h).alg p.1) (B.alg p.2) }
  have hleA : ∀ (σ : List α) (h : ℕ → ℝ), randAlgCost (ALG h) C₀ σ ≤ 9 * randAlgCost (A h) C₀ σ := by
    intro σ h
    unfold randAlgCost
    dsimp only [ALG]
    rw [Finset.sum_product]
    calc ∑ a ∈ (A h).seeds, ∑ b ∈ B.seeds,
            (A h).weight a * B.weight b * (algCost (blackBoxComb k hk ((A h).alg a) (B.alg b)) C₀ σ : ℝ)
        ≤ ∑ a ∈ (A h).seeds, ∑ b ∈ B.seeds,
            (A h).weight a * B.weight b * (9 * (algCost ((A h).alg a) C₀ σ : ℝ)) := by
          apply Finset.sum_le_sum; intro a ha
          apply Finset.sum_le_sum; intro b hb
          have hw : 0 ≤ (A h).weight a * B.weight b :=
            mul_nonneg ((A h).weight_nonneg a ha) (B.weight_nonneg b hb)
          have hbb : (algCost (blackBoxComb k hk ((A h).alg a) (B.alg b)) C₀ σ : ℝ) ≤
              9 * (algCost ((A h).alg a) C₀ σ : ℝ) := by
            have hnat := le_trans (blackBoxComb_bound hk ((A h).alg a) (B.alg b) C₀ hC₀ σ)
              (Nat.mul_le_mul_left 9 (Nat.min_le_left _ _))
            exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_left hbb hw
      _ = 9 * ∑ a ∈ (A h).seeds, (A h).weight a * (algCost ((A h).alg a) C₀ σ : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          have hpull : ∑ b ∈ B.seeds, (A h).weight a * B.weight b * (9 * (algCost ((A h).alg a) C₀ σ : ℝ)) =
              (∑ b ∈ B.seeds, B.weight b) * (9 * ((A h).weight a * (algCost ((A h).alg a) C₀ σ : ℝ))) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b _; ring
          rw [hpull, B.weight_sum, one_mul]
  have hleB : ∀ (σ : List α) (h : ℕ → ℝ), randAlgCost (ALG h) C₀ σ ≤ 9 * randAlgCost B C₀ σ := by
    intro σ h
    unfold randAlgCost
    dsimp only [ALG]
    rw [Finset.sum_product_right]
    calc ∑ b ∈ B.seeds, ∑ a ∈ (A h).seeds,
            (A h).weight a * B.weight b * (algCost (blackBoxComb k hk ((A h).alg a) (B.alg b)) C₀ σ : ℝ)
        ≤ ∑ b ∈ B.seeds, ∑ a ∈ (A h).seeds,
            (A h).weight a * B.weight b * (9 * (algCost (B.alg b) C₀ σ : ℝ)) := by
          apply Finset.sum_le_sum; intro b hb
          apply Finset.sum_le_sum; intro a ha
          have hw : 0 ≤ (A h).weight a * B.weight b :=
            mul_nonneg ((A h).weight_nonneg a ha) (B.weight_nonneg b hb)
          have hbb : (algCost (blackBoxComb k hk ((A h).alg a) (B.alg b)) C₀ σ : ℝ) ≤
              9 * (algCost (B.alg b) C₀ σ : ℝ) := by
            have hnat := le_trans (blackBoxComb_bound hk ((A h).alg a) (B.alg b) C₀ hC₀ σ)
              (Nat.mul_le_mul_left 9 (Nat.min_le_right _ _))
            exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_left hbb hw
      _ = 9 * ∑ b ∈ B.seeds, B.weight b * (algCost (B.alg b) C₀ σ : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          have hpull : ∑ a ∈ (A h).seeds, (A h).weight a * B.weight b * (9 * (algCost (B.alg b) C₀ σ : ℝ)) =
              (∑ a ∈ (A h).seeds, (A h).weight a) * (9 * (B.weight b * (algCost (B.alg b) C₀ σ : ℝ))) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a _; ring
          rw [hpull, (A h).weight_sum, one_mul]
  refine ⟨ALG, ?_, ?_⟩
  · intro ε σ h herr
    have := hleA σ h
    have := hA ε σ h herr
    linarith
  · intro σ h
    have := hleB σ h
    have := hB σ
    linarith

/-- Expected cache misses of Fiat et al.'s classic Marker algorithm from cache C and marked set M. -/
noncomputable def markerExpectedCost {α : Type} [DecidableEq α] (k : ℕ) :
    Finset α → Finset α → List α → ℝ
  | _, _, [] => 0
  | C, M, x :: xs =>
    if x ∈ C then
      markerExpectedCost k C (insert x M) xs
    else if C.card < k then
      1 + markerExpectedCost k (insert x C) (insert x M) xs
    else
      let M₁ := if M.card = k then ∅ else M
      let U := C \ M₁
      1 + ((U.card : ℝ)⁻¹) * ∑ e ∈ U, markerExpectedCost k (insert x (C.erase e)) (insert x M₁) xs

/-- Claim 2 (printed): expected number of cache misses of Marker equals Q * H_k. -/
def claim_4 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α) (σ : List α),
    1 ≤ k → (C₀ = ∅ ∨ C₀.card = k) →
    markerExpectedCost k C₀ ∅ σ = (cleanCount k C₀ σ : ℝ) * harmonicNum k

/-- Claim 2 (intended): expected number of cache misses of Marker is at most Q * H_k. -/
def marker_expected_le_cleanCount_harmonic_prop : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α) (σ : List α),
    1 ≤ k → (C₀ = ∅ ∨ C₀.card = k) →
    markerExpectedCost k C₀ ∅ σ ≤ (cleanCount k C₀ σ : ℝ) * harmonicNum k

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have h1 := h (α := ℕ) 2 {0, 1} [2, 3] (by omega) (Or.inr (by decide))
  have hL : markerExpectedCost 2 {0, 1} ∅ [2, 3] = 2 := by
    rw [markerExpectedCost]
    have h2n : (2 : ℕ) ∉ ({0, 1} : Finset ℕ) := by decide
    have hc2 : ({0, 1} : Finset ℕ).card = 2 := by decide
    have hM0 : (∅ : Finset ℕ).card ≠ 2 := by simp
    have hsing2 : insert (2 : ℕ) (∅ : Finset ℕ) = {2} := rfl
    simp only [h2n, ↓reduceIte, hc2, lt_self_iff_false, hM0, Finset.sdiff_empty, hsing2]
    have hsum : ∑ e ∈ ({0, 1} : Finset ℕ),
        markerExpectedCost 2 (insert 2 (({0, 1} : Finset ℕ).erase e)) {2} [3] = 2 := by
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have he0 : insert 2 (({0, 1} : Finset ℕ).erase 0) = {1, 2} := by decide
      have he1 : insert 2 (({0, 1} : Finset ℕ).erase 1) = {0, 2} := by decide
      rw [he0, he1]
      have hm1 : markerExpectedCost 2 {1, 2} {2} [3] = 1 := by
        simp [markerExpectedCost]
      have hm2 : markerExpectedCost 2 {0, 2} {2} [3] = 1 := by
        simp [markerExpectedCost]
      rw [hm1, hm2]; norm_num
    rw [hsum]; norm_num
  have hQ : cleanCount 2 {0, 1} [2, 3] = 2 := by
    unfold cleanCount cleanCountFrom phaseStep
    decide
  rw [hL, hQ, harmonicNum_two] at h1
  norm_num at h1

noncomputable def exactMarkerCost {α : Type} [DecidableEq α] (k : ℕ) :
    Finset α → Finset α → List α → ℝ
  | _, _, [] => 0
  | M, S, x :: xs =>
    if x ∈ M then
      exactMarkerCost k M S xs
    else if M.card = k then
      1 + exactMarkerCost k {x} M xs
    else if S.card < k then
      1 + exactMarkerCost k (insert x M) S xs
    else if x ∉ S then
      1 + exactMarkerCost k (insert x M) S xs
    else
      ((M \ S).card : ℝ) / ((S \ M).card : ℝ) + exactMarkerCost k (insert x M) S xs

theorem powersetCard_erase_sum {α : Type} [DecidableEq α] (A : Finset α) (r : ℕ)
    (f : Finset α → ℝ) :
    ∑ U ∈ A.powersetCard (r + 1), ∑ e ∈ U, f (U.erase e) =
      (((A.card - r : ℕ) : ℝ)) * ∑ V ∈ A.powersetCard r, f V := by
  have hbij : ∑ U ∈ A.powersetCard (r + 1), ∑ e ∈ U, f (U.erase e) =
      ∑ V ∈ A.powersetCard r, ∑ e ∈ A \ V, f V := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
      rcases hp with ⟨⟨hsub, hcard⟩, heU⟩
      refine ⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hsub, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem heU, hcard]; omega
      · exact Finset.mem_sdiff.mpr ⟨hsub heU, Finset.notMem_erase _ _⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_sigma] at hp₁ hp₂
      have he : p₁.2 = p₂.2 := congrArg Sigma.snd hEq
      have hU : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst hEq
      have h1 : p₁.1 = insert p₁.2 (p₁.1.erase p₁.2) := (Finset.insert_erase hp₁.2).symm
      have h2 : p₂.1 = insert p₂.2 (p₂.1.erase p₂.2) := (Finset.insert_erase hp₂.2).symm
      exact Sigma.ext (by rw [h1, h2, hU, he]) (heq_of_eq he)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq
      rcases hq with ⟨⟨hsub, hcard⟩, heA, heV⟩
      refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset heA hsub, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem heV, hcard]
      · exact Sigma.ext (Finset.erase_insert heV) HEq.rfl
    · intro _ _; rfl
  rw [hbij, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro V hV
  rcases Finset.mem_powersetCard.mp hV with ⟨hsub, hcard⟩
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, hcard]

theorem powersetCard_filter_mem {α : Type} [DecidableEq α] (A : Finset α) (x : α)
    (hx : x ∈ A) (r : ℕ) (f : Finset α → ℝ) :
    ∑ U ∈ (A.powersetCard (r + 1)).filter (fun U => x ∈ U), f (U.erase x) =
      ∑ V ∈ (A.erase x).powersetCard r, f V := by
  refine Finset.sum_bij (fun U _ => U.erase x) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
    rcases hU with ⟨⟨hsub, hcard⟩, hxU⟩
    refine ⟨Finset.erase_subset_erase x hsub, ?_⟩
    rw [Finset.card_erase_of_mem hxU, hcard]; omega
  · intro U₁ hU₁ U₂ hU₂ hEq
    have hx1 := (Finset.mem_filter.mp hU₁).2
    have hx2 := (Finset.mem_filter.mp hU₂).2
    rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, hEq]
  · intro V hV
    rcases Finset.mem_powersetCard.mp hV with ⟨hsub, hcard⟩
    have hxV : x ∉ V := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert x V, ?_, Finset.erase_insert hxV⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hx (Finset.Subset.trans hsub (Finset.erase_subset _ _)), ?_⟩,
      Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hxV, hcard]
  · intro _ _; rfl

theorem powersetCard_filter_notMem {α : Type} [DecidableEq α] (A : Finset α) (x : α) (r : ℕ) :
    (A.powersetCard r).filter (fun U => x ∉ U) = (A.erase x).powersetCard r := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hxU⟩
    refine ⟨fun y hy => Finset.mem_erase.mpr ⟨fun h => hxU (h ▸ hy), hsub hy⟩, hcard⟩
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨Finset.Subset.trans hsub (Finset.erase_subset _ _), hcard⟩,
      fun hxU => (Finset.mem_erase.mp (hsub hxU)).1 rfl⟩

theorem marker_avg_eq_exact {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (σ : List α) (M S : Finset α),
      M.card ≤ k → S.card = k →
      ∑ U ∈ (S \ M).powersetCard (k - M.card), markerExpectedCost k (M ∪ U) M σ =
        (((S \ M).card.choose (k - M.card) : ℕ) : ℝ) * exactMarkerCost k M S σ := by
  intro σ
  induction σ with
  | nil =>
    intro M S _ _
    simp [markerExpectedCost, exactMarkerCost]
  | cons x xs ih =>
    intro M S hMk hSk
    have hdisj : Disjoint M (S \ M) := Finset.disjoint_sdiff
    have hcard_union : ∀ U ∈ (S \ M).powersetCard (k - M.card), (M ∪ U).card = k := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hsub, hcard⟩
      have hd : Disjoint M U := Disjoint.mono_right hsub hdisj
      rw [Finset.card_union_of_disjoint hd, hcard]; omega
    have hsdiff_union : ∀ U ∈ (S \ M).powersetCard (k - M.card), (M ∪ U) \ M = U := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hsub, _⟩
      exact Finset.union_sdiff_cancel_left (Disjoint.mono_right hsub hdisj)
    by_cases hxM : x ∈ M
    · have hterm : ∀ U ∈ (S \ M).powersetCard (k - M.card),
          markerExpectedCost k (M ∪ U) M (x :: xs) = markerExpectedCost k (M ∪ U) M xs := by
        intro U _
        simp only [markerExpectedCost, Finset.mem_union_left U hxM, ↓reduceIte,
          Finset.insert_eq_of_mem hxM]
      rw [Finset.sum_congr rfl hterm, ih M S hMk hSk]
      simp [exactMarkerCost, hxM]
    · by_cases hMcard : M.card = k
      · have hsub0 : k - M.card = 0 := by omega
        rw [hsub0, Finset.powersetCard_zero, Finset.sum_singleton, Finset.union_empty, Nat.choose_zero_right]
        simp only [Nat.cast_one, one_mul, markerExpectedCost, hxM, ↓reduceIte, hMcard,
          lt_self_iff_false, Finset.sdiff_empty, exactMarkerCost]
        have hM1card : ({x} : Finset α).card ≤ k := by simp; omega
        have hih := ih {x} M hM1card hMcard
        have hMsdiff : M \ {x} = M := Finset.sdiff_singleton_eq_erase x M |>.trans (Finset.erase_eq_of_notMem hxM)
        rw [hMsdiff, hMcard] at hih
        have hsum_eq : ∑ e ∈ M, markerExpectedCost k (insert x (M.erase e)) {x} xs =
            ∑ U ∈ M.powersetCard (k - 1), markerExpectedCost k ({x} ∪ U) {x} xs := by
          refine Finset.sum_bij (fun e _ => M.erase e) ?_ ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.erase_subset e M, by rw [Finset.card_erase_of_mem he, hMcard]⟩
          · intro e₁ he₁ e₂ he₂ hEq
            by_contra hne
            have : e₁ ∈ M.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁⟩
            rw [← hEq] at this
            exact (Finset.mem_erase.mp this).1 rfl
          · intro U hU
            rcases Finset.mem_powersetCard.mp hU with ⟨hsub, hcard⟩
            have hne : (M \ U).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hMU : M ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
              have := Finset.card_le_card hMU; omega
            obtain ⟨e, he⟩ := hne
            rcases Finset.mem_sdiff.mp he with ⟨heM, heU⟩
            refine ⟨e, heM, ?_⟩
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro y hy; exact Finset.mem_erase.mpr ⟨fun h => heU (h ▸ hy), hsub hy⟩
            · rw [Finset.card_erase_of_mem heM, hMcard, hcard]
          · intro e _; rw [Finset.singleton_union]
        have hksub : k - ({x} : Finset α).card = k - 1 := by simp
        rw [hksub] at hih
        have hsingx : insert x (∅ : Finset α) = {x} := rfl
        simp only [hsingx]
        rw [hsum_eq, hih]
        have hch : k.choose (k - 1) = k := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
          simp [Nat.choose_succ_self_right]
        rw [hch]
        have hkpos : (k : ℝ) ≠ 0 := by positivity
        field_simp [hkpos]
      · have hMlt : M.card < k := by omega
        have hM1le : (insert x M).card ≤ k := by rw [Finset.card_insert_of_notMem hxM]; omega
        have hSM_ge : k - M.card ≤ (S \ M).card := by
          have h1 := Finset.card_sdiff_add_card_inter S M
          have h2 : (S ∩ M).card ≤ M.card := Finset.card_le_card Finset.inter_subset_right
          omega
        by_cases hxS : x ∈ S
        · have hxSM : x ∈ S \ M := Finset.mem_sdiff.mpr ⟨hxS, hxM⟩
          have hSM_ins : S \ insert x M = (S \ M).erase x := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          have hksub : k - M.card = (k - (insert x M).card) + 1 := by
            rw [Finset.card_insert_of_notMem hxM]; omega
          set r := k - (insert x M).card
          have hsplit := (Finset.sum_filter_add_sum_filter_not ((S \ M).powersetCard (k - M.card))
            (fun U => x ∈ U) (fun U => markerExpectedCost k (M ∪ U) M (x :: xs))).symm
          rw [hsplit]
          have hhit : ∑ U ∈ ((S \ M).powersetCard (k - M.card)).filter (fun U => x ∈ U),
              markerExpectedCost k (M ∪ U) M (x :: xs) =
              ∑ V ∈ (S \ insert x M).powersetCard r,
                markerExpectedCost k (insert x M ∪ V) (insert x M) xs := by
            rw [hksub, hSM_ins]
            have h1 : ∀ U ∈ ((S \ M).powersetCard (r + 1)).filter (fun U => x ∈ U),
                markerExpectedCost k (M ∪ U) M (x :: xs) =
                markerExpectedCost k (insert x M ∪ U.erase x) (insert x M) xs := by
              intro U hU
              have hxU : x ∈ U := (Finset.mem_filter.mp hU).2
              have hxMU : x ∈ M ∪ U := Finset.mem_union_right M hxU
              have heq : M ∪ U = insert x M ∪ U.erase x := by
                ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                by_cases hyx : y = x
                · subst hyx; simp [hxU]
                · simp [hyx]
              rw [markerExpectedCost, if_pos hxMU, heq]
            rw [Finset.sum_congr rfl h1]
            exact powersetCard_filter_mem (S \ M) x hxSM r (fun V => markerExpectedCost k (insert x M ∪ V) (insert x M) xs)
          have hmiss : ∑ U ∈ ((S \ M).powersetCard (k - M.card)).filter (fun U => x ∉ U),
              markerExpectedCost k (M ∪ U) M (x :: xs) =
              ((((S \ M).erase x).card.choose (r + 1) : ℕ) : ℝ) +
              (((r + 1 : ℕ) : ℝ)⁻¹) * ((((S \ M).erase x).card - r : ℕ) : ℝ) *
                ∑ V ∈ (S \ insert x M).powersetCard r,
                  markerExpectedCost k (insert x M ∪ V) (insert x M) xs := by
            rw [powersetCard_filter_notMem, hksub]
            have hterm : ∀ U ∈ ((S \ M).erase x).powersetCard (r + 1),
                markerExpectedCost k (M ∪ U) M (x :: xs) =
                1 + (((r + 1 : ℕ) : ℝ)⁻¹) *
                  ∑ e ∈ U, markerExpectedCost k (insert x M ∪ U.erase e) (insert x M) xs := by
              intro U hU
              have hU_SM : U ∈ (S \ M).powersetCard (k - M.card) := by
                rcases Finset.mem_powersetCard.mp hU with ⟨hsub, hcard⟩
                exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hsub (Finset.erase_subset _ _), by omega⟩
              have hxU : x ∉ U := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU).1 h)).1 rfl
              have hxMU : x ∉ M ∪ U := by simp [hxM, hxU]
              have hc : (M ∪ U).card = k := hcard_union U hU_SM
              have hsd : (M ∪ U) \ M = U := hsdiff_union U hU_SM
              have hUc : U.card = r + 1 := (Finset.mem_powersetCard.mp hU).2
              simp only [markerExpectedCost, hxMU, ↓reduceIte, hc, lt_self_iff_false, hMcard, hsd, hUc]
              congr 2
              apply Finset.sum_congr rfl
              intro e he
              have heM : e ∉ M := (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU_SM).1 he)).2
              have heq : insert x ((M ∪ U).erase e) = insert x M ∪ U.erase e := by
                ext y; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
                constructor
                · rintro (rfl | ⟨hne, hyM | hyU⟩)
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inl (Or.inr hyM)
                  · exact Or.inr ⟨hne, hyU⟩
                · rintro ((rfl | hyM) | ⟨hne, hyU⟩)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨fun h => heM (h ▸ hyM), Or.inl hyM⟩
                  · exact Or.inr ⟨hne, Or.inr hyU⟩
              rw [heq]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_powersetCard, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
              powersetCard_erase_sum _ _ (fun V => markerExpectedCost k (insert x M ∪ V) (insert x M) xs), hSM_ins]
            ring
          rw [hhit, hmiss, ih (insert x M) S hM1le hSk]
          have hcard_er : ((S \ M).erase x).card = (S \ M).card - 1 := Finset.card_erase_of_mem hxSM
          have hSM_pos : 1 ≤ (S \ M).card := Finset.one_le_card.mpr ⟨x, hxSM⟩
          have hms_eq : (M \ S).card = (S \ M).card - (r + 1) := by
            have h1 := Finset.card_sdiff_add_card_inter M S
            have h2 := Finset.card_sdiff_add_card_inter S M
            rw [Finset.inter_comm M S] at h1
            omega
          have hcard_er_sub : (S \ M).card - 1 - r = (M \ S).card := by omega
          have hbin1 : (((S \ M).erase x).card.choose (r + 1) : ℝ) * ((S \ M).card : ℝ) =
              ((M \ S).card : ℝ) * ((S \ M).card.choose (r + 1) : ℝ) := by
            have hnat : ((S \ M).card - 1).choose (r + 1) * (S \ M).card =
                (S \ M).card.choose (r + 1) * (M \ S).card := by
              obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hSM_pos
              have h1 := Nat.choose_mul_succ_eq u' (r + 1)
              have h2 : u' + 1 - (r + 1) = (M \ S).card := by omega
              rw [h2] at h1
              rw [hu', add_tsub_cancel_right]
              exact h1
            rw [hcard_er]; exact_mod_cast (by rw [hnat, Nat.mul_comm] : ((S \ M).card - 1).choose (r + 1) * (S \ M).card = (M \ S).card * (S \ M).card.choose (r + 1))
          have hbin2 : (((S \ M).card - 1).choose r : ℝ) * ((S \ M).card : ℝ) =
              ((S \ M).card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
            have hnat : ((S \ M).card - 1).choose r * (S \ M).card =
                (S \ M).card.choose (r + 1) * (r + 1) := by
              obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hSM_pos
              rw [hu', add_tsub_cancel_right]
              exact (Nat.choose_mul_succ_eq u' r).trans (Nat.choose_succ_right_eq (u' + 1) r).symm
            exact_mod_cast hnat
          simp only [exactMarkerCost, hxM, hMcard, hSk, lt_self_iff_false, hxS, not_true_eq_false, ↓reduceIte]
          rw [hSM_ins, hcard_er, hcard_er_sub, hksub]
          have hr_def : k - (insert x M).card = r := rfl
          rw [hr_def]
          have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hu_ne : ((S \ M).card : ℝ) ≠ 0 := by
            have : (0 : ℝ) < ((S \ M).card : ℝ) := by exact_mod_cast hSM_pos
            linarith
          have hcoeff : ((1 : ℝ) + ((r + 1 : ℕ) : ℝ)⁻¹ * ((M \ S).card : ℝ)) *
              (((S \ M).card - 1).choose r : ℝ) =
              ((S \ M).card.choose (r + 1) : ℝ) := by
            have hsum_mr : ((r + 1 : ℕ) : ℝ) + ((M \ S).card : ℝ) = ((S \ M).card : ℝ) := by
              exact_mod_cast (by omega : r + 1 + (M \ S).card = (S \ M).card)
            field_simp [hr1_ne]
            rw [hsum_mr]
            have := hbin2
            linarith
          have hmiss_term : (((S \ M).card - 1).choose (r + 1) : ℝ) =
              ((S \ M).card.choose (r + 1) : ℝ) * (((M \ S).card : ℝ) / ((S \ M).card : ℝ)) := by
            rw [hcard_er] at hbin1
            field_simp [hu_ne]
            linarith
          calc _ = (((S \ M).card - 1).choose (r + 1) : ℝ) +
                ((1 : ℝ) + ((r + 1 : ℕ) : ℝ)⁻¹ * ((M \ S).card : ℝ)) *
                (((S \ M).card - 1).choose r : ℝ) * exactMarkerCost k (insert x M) S xs := by ring
            _ = ((S \ M).card.choose (r + 1) : ℝ) * (((M \ S).card : ℝ) / ((S \ M).card : ℝ)) +
                ((S \ M).card.choose (r + 1) : ℝ) * exactMarkerCost k (insert x M) S xs := by
                rw [hmiss_term, hcoeff]
            _ = _ := by ring
        · have hSM_ins : S \ insert x M = S \ M := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hyS, hni⟩; exact ⟨hyS, fun hyM => hni (Or.inr hyM)⟩
            · rintro ⟨hyS, hyM⟩; exact ⟨hyS, by rintro (rfl | h); exact hxS hyS; exact hyM h⟩
          have hksub : k - M.card = (k - (insert x M).card) + 1 := by
            rw [Finset.card_insert_of_notMem hxM]; omega
          set r := k - (insert x M).card
          have hterm : ∀ U ∈ (S \ M).powersetCard (r + 1),
              markerExpectedCost k (M ∪ U) M (x :: xs) =
              1 + (((r + 1 : ℕ) : ℝ)⁻¹) *
                ∑ e ∈ U, markerExpectedCost k (insert x M ∪ U.erase e) (insert x M) xs := by
            intro U hU
            have hU_SM : U ∈ (S \ M).powersetCard (k - M.card) := by rwa [hksub]
            have hxU : x ∉ U := fun h => hxS (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU).1 h)).1
            have hxMU : x ∉ M ∪ U := by simp [hxM, hxU]
            have hc : (M ∪ U).card = k := hcard_union U hU_SM
            have hsd : (M ∪ U) \ M = U := hsdiff_union U hU_SM
            have hUc : U.card = r + 1 := (Finset.mem_powersetCard.mp hU).2
            simp only [markerExpectedCost, hxMU, ↓reduceIte, hc, lt_self_iff_false, hMcard, hsd, hUc]
            congr 2
            apply Finset.sum_congr rfl
            intro e he
            have heM : e ∉ M := (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU).1 he)).2
            have heq : insert x ((M ∪ U).erase e) = insert x M ∪ U.erase e := by
              ext y; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
              constructor
              · rintro (rfl | ⟨hne, hyM | hyU⟩)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr hyM)
                · exact Or.inr ⟨hne, hyU⟩
              · rintro ((rfl | hyM) | ⟨hne, hyU⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨fun h => heM (h ▸ hyM), Or.inl hyM⟩
                · exact Or.inr ⟨hne, Or.inr hyU⟩
            rw [heq]
          rw [hksub, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_powersetCard, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
            powersetCard_erase_sum _ _ (fun V => markerExpectedCost k (insert x M ∪ V) (insert x M) xs)]
          have hih := ih (insert x M) S hM1le hSk
          rw [hSM_ins] at hih
          rw [hih]
          simp only [exactMarkerCost, hxM, hMcard, hSk, lt_self_iff_false, hxS, not_false_eq_true, ↓reduceIte]
          have hbin : (((S \ M).card - r : ℕ) : ℝ) * ((S \ M).card.choose r : ℝ) =
              (((r + 1 : ℕ) : ℝ)) * ((S \ M).card.choose (r + 1) : ℝ) := by
            have hnat : ((S \ M).card - r) * (S \ M).card.choose r =
                (r + 1) * (S \ M).card.choose (r + 1) := by
              rw [Nat.mul_comm, ← Nat.choose_succ_right_eq, Nat.mul_comm]
            exact_mod_cast hnat
          have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hr_def : k - (insert x M).card = r := rfl
          rw [hr_def]
          field_simp [hr1_ne]
          linear_combination exactMarkerCost k (insert x M) S xs * hbin

theorem marker_empty_eq_exact {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (σ : List α) (M : Finset α), M.card ≤ k →
      markerExpectedCost k M M σ = exactMarkerCost k M ∅ σ := by
  intro σ
  induction σ with
  | nil => intro M _; simp [markerExpectedCost, exactMarkerCost]
  | cons x xs ih =>
    intro M hMk
    by_cases hxM : x ∈ M
    · simp only [markerExpectedCost, exactMarkerCost, hxM, ↓reduceIte, Finset.insert_eq_of_mem hxM]
      exact ih M hMk
    · by_cases hMcard : M.card = k
      · simp only [markerExpectedCost, exactMarkerCost, hxM, hMcard, lt_self_iff_false,
          ↓reduceIte, Finset.sdiff_empty]
        have hM1le : ({x} : Finset α).card ≤ k := by simp; omega
        have havg := marker_avg_eq_exact hk xs {x} M hM1le hMcard
        have hMsdiff : M \ {x} = M := Finset.sdiff_singleton_eq_erase x M |>.trans (Finset.erase_eq_of_notMem hxM)
        rw [hMsdiff, hMcard] at havg
        have hksub : k - ({x} : Finset α).card = k - 1 := by simp
        rw [hksub] at havg
        have hsum_eq : ∑ e ∈ M, markerExpectedCost k (insert x (M.erase e)) {x} xs =
            ∑ U ∈ M.powersetCard (k - 1), markerExpectedCost k ({x} ∪ U) {x} xs := by
          refine Finset.sum_bij (fun e _ => M.erase e) ?_ ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.erase_subset e M, by rw [Finset.card_erase_of_mem he, hMcard]⟩
          · intro e₁ he₁ e₂ he₂ hEq
            by_contra hne
            have : e₁ ∈ M.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁⟩
            rw [← hEq] at this
            exact (Finset.mem_erase.mp this).1 rfl
          · intro U hU
            rcases Finset.mem_powersetCard.mp hU with ⟨hsub, hcard⟩
            have hne : (M \ U).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
            obtain ⟨e, he⟩ := hne
            rcases Finset.mem_sdiff.mp he with ⟨heM, heU⟩
            refine ⟨e, heM, ?_⟩
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro y hy; exact Finset.mem_erase.mpr ⟨fun h => heU (h ▸ hy), hsub hy⟩
            · rw [Finset.card_erase_of_mem heM, hMcard, hcard]
          · intro e _; rw [Finset.singleton_union]
        have hsingx : insert x (∅ : Finset α) = {x} := rfl
        simp only [hsingx]
        rw [hsum_eq, havg]
        have hch : k.choose (k - 1) = k := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
          simp [Nat.choose_succ_self_right]
        rw [hch]
        have hkpos : (k : ℝ) ≠ 0 := by positivity
        field_simp [hkpos]
      · have hMlt : M.card < k := by omega
        have hM1le : (insert x M).card ≤ k := by rw [Finset.card_insert_of_notMem hxM]; omega
        have h0lt : (∅ : Finset α).card < k := by simp; omega
        simp only [markerExpectedCost, exactMarkerCost, hxM, hMlt, hMcard, h0lt, ↓reduceIte]
        rw [ih (insert x M) hM1le]

theorem exactMarkerCost_phase_le {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (xs : List α) (M S : Finset α),
      M.card ≤ k → (S = ∅ ∨ S.card = k) →
      let r := takePhase k M xs
      let q := (r.2.2 \ S).card
      exactMarkerCost k M S xs ≤
        (r.2.2 \ (M ∪ S)).card +
        (if S.card = k then (q : ℝ) * (harmonicNum (S \ M).card - harmonicNum q) else 0) +
        (match r.2.1 with
         | [] => 0
         | y :: ys => exactMarkerCost k ∅ r.2.2 (y :: ys)) := by
  intro xs
  induction xs with
  | nil =>
    intro M S hMk hS
    simp only [takePhase, exactMarkerCost,
      Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left, Finset.card_empty,
      Nat.cast_zero, zero_add, add_zero]
    split_ifs with hSk
    · have hle : (M \ S).card ≤ (S \ M).card := by
        have h1 := Finset.card_sdiff_add_card_inter M S
        have h2 := Finset.card_sdiff_add_card_inter S M
        rw [Finset.inter_comm M S] at h1; omega
      have hH := harmonicNum_mono hle
      have hnn : (0 : ℝ) ≤ ((M \ S).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · exact le_rfl
  | cons x xs ih =>
    intro M S hMk hS
    by_cases hxM : x ∈ M
    · have hih := ih M S hMk hS
      simpa only [takePhase, exactMarkerCost, hxM, ↓reduceIte] using hih
    · by_cases hMcard : M.card = k
      · have h0ne : (0 : ℕ) ≠ k := by omega
        have hsingx : insert x (∅ : Finset α) = {x} := rfl
        simp only [takePhase, exactMarkerCost, hxM, hMcard, ↓reduceIte,
          Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left,
          Finset.card_empty, Nat.cast_zero, zero_add, Finset.notMem_empty, h0ne,
          lt_self_iff_false, not_false_eq_true, hsingx]
        split_ifs with hSk
        · have hle : (M \ S).card ≤ (S \ M).card := by
            have h1 := Finset.card_sdiff_add_card_inter M S
            have h2 := Finset.card_sdiff_add_card_inter S M
            rw [Finset.inter_comm M S] at h1; omega
          have hH := harmonicNum_mono hle
          have hnn : (0 : ℝ) ≤ ((M \ S).card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · linarith
      · have hMlt : M.card < k := by omega
        have hM1le : (insert x M).card ≤ k := by rw [Finset.card_insert_of_notMem hxM]; omega
        have hih := ih (insert x M) S hM1le hS
        simp only [takePhase, hxM, hMcard, ↓reduceIte]
        set D := (takePhase k (insert x M) xs).2.2
        have hprops := takePhase_props hk xs (insert x M) S hM1le
        have hxD : x ∈ D := hprops.1 (Finset.mem_insert_self x M)
        rcases hS with rfl | hSk
        · have h0lt : (∅ : Finset α).card < k := by simp; omega
          have h0ne : (∅ : Finset α).card ≠ k := by simp; omega
          simp only [exactMarkerCost, hxM, hMcard, h0lt, h0ne, ↓reduceIte, add_zero] at hih ⊢
          have hx_in : x ∈ D \ (M ∪ ∅) := by simp [Finset.mem_sdiff, hxD, hxM]
          have heq : D \ (insert x M ∪ ∅) = (D \ (M ∪ ∅)).erase x := by
            ext y; simp only [Finset.mem_sdiff, Finset.union_empty, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem hx_in] at hih
          have hpos : 1 ≤ (D \ (M ∪ ∅)).card := Finset.one_le_card.mpr ⟨x, hx_in⟩
          have hcast : (((D \ (M ∪ ∅)).card - 1 : ℕ) : ℝ) = ((D \ (M ∪ ∅)).card : ℝ) - 1 := by
            rw [Nat.cast_sub hpos]; simp
          rw [hcast] at hih
          linarith
        · simp only [hSk, ↓reduceIte] at hih ⊢
          by_cases hxS : x ∈ S
          · rw [exactMarkerCost]
            simp only [hxM, hMcard, hSk, lt_self_iff_false, hxS, not_true_eq_false, ↓reduceIte]
            have hUS : insert x M ∪ S = M ∪ S := by
              ext y; simp only [Finset.mem_union, Finset.mem_insert]
              constructor
              · rintro ((rfl | h) | h); exact Or.inr hxS; exact Or.inl h; exact Or.inr h
              · rintro (h | h); exact Or.inl (Or.inr h); exact Or.inr h
            rw [hUS] at hih
            have hxSM : x ∈ S \ M := Finset.mem_sdiff.mpr ⟨hxS, hxM⟩
            have hSM_ins : S \ insert x M = (S \ M).erase x := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
            have hSM_pos : 1 ≤ (S \ M).card := Finset.one_le_card.mpr ⟨x, hxSM⟩
            have hcard_er : (S \ insert x M).card = (S \ M).card - 1 := by
              rw [hSM_ins, Finset.card_erase_of_mem hxSM]
            rw [hcard_er] at hih
            have hHstep : harmonicNum (S \ M).card =
                harmonicNum ((S \ M).card - 1) + 1 / ((S \ M).card : ℝ) := by
              obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hSM_pos
              rw [hu']; simp only [add_tsub_cancel_right, harmonicNum_succ]; push_cast; ring
            have hm_le_q : (M \ S).card ≤ (D \ S).card :=
              Finset.card_le_card (Finset.sdiff_subset_sdiff
                (Finset.Subset.trans (Finset.subset_insert x M) hprops.1) Finset.Subset.rfl)
            have hdiv_le : ((M \ S).card : ℝ) / ((S \ M).card : ℝ) ≤
                ((D \ S).card : ℝ) / ((S \ M).card : ℝ) := by
              apply div_le_div_of_nonneg_right
              · exact_mod_cast hm_le_q
              · positivity
            rw [hHstep]
            have halg : ((D \ S).card : ℝ) * (harmonicNum ((S \ M).card - 1) + 1 / ((S \ M).card : ℝ) - harmonicNum (D \ S).card) =
                ((D \ S).card : ℝ) * (harmonicNum ((S \ M).card - 1) - harmonicNum (D \ S).card) +
                ((D \ S).card : ℝ) / ((S \ M).card : ℝ) := by ring
            rw [halg]
            linarith
          · rw [exactMarkerCost]
            simp only [hxM, hMcard, hSk, lt_self_iff_false, hxS, not_false_eq_true, ↓reduceIte]
            have hSM_ins : S \ insert x M = S \ M := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨hyS, hni⟩; exact ⟨hyS, fun hyM => hni (Or.inr hyM)⟩
              · rintro ⟨hyS, hyM⟩; exact ⟨hyS, by rintro (rfl | h); exact hxS hyS; exact hyM h⟩
            rw [hSM_ins] at hih
            have hx_in : x ∈ D \ (M ∪ S) := by simp [Finset.mem_sdiff, Finset.mem_union, hxD, hxM, hxS]
            have heq : D \ (insert x M ∪ S) = (D \ (M ∪ S)).erase x := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hyD, hnu⟩
                exact ⟨fun h => hnu (Or.inl (Or.inl h)), hyD,
                  by rintro (h | h); exact hnu (Or.inl (Or.inr h)); exact hnu (Or.inr h)⟩
              · rintro ⟨hne, hyD, hnu⟩
                exact ⟨hyD, by rintro ((rfl | h) | h); exact hne rfl; exact hnu (Or.inl h); exact hnu (Or.inr h)⟩
            rw [heq, Finset.card_erase_of_mem hx_in] at hih
            have hpos : 1 ≤ (D \ (M ∪ S)).card := Finset.one_le_card.mpr ⟨x, hx_in⟩
            have hcast : (((D \ (M ∪ S)).card - 1 : ℕ) : ℝ) = ((D \ (M ∪ S)).card : ℝ) - 1 := by
              rw [Nat.cast_sub hpos]; simp
            rw [hcast] at hih
            linarith

theorem exactMarkerCost_le_clean {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    ∀ (n : ℕ) (σ : List α) (S : Finset α),
      σ.length ≤ n → (S = ∅ ∨ S.card = k) →
      exactMarkerCost k ∅ S σ ≤ (cleanCount k S σ : ℝ) * harmonicNum k := by
  intro n
  induction n with
  | zero =>
    intro σ S hlen _
    have hσ : σ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hσ; simp [exactMarkerCost, cleanCount, cleanCountFrom]
  | succ n ih =>
    intro σ S hlen hS
    rcases σ with _ | ⟨x, xs⟩
    · simp [exactMarkerCost, cleanCount, cleanCountFrom]
    · have hph := exactMarkerCost_phase_le hk (x :: xs) ∅ S (by simp) hS
      have hpr := takePhase_props hk (x :: xs) ∅ S (by simp)
      set r := takePhase k ∅ (x :: xs)
      have happ : r.1 ++ r.2.1 = x :: xs := takePhase_append k (x :: xs) ∅
      have hpref_ne : r.1 ≠ [] := by
        simp only [r, takePhase, Finset.notMem_empty, ↓reduceIte]
        have h0ne : (0 : ℕ) ≠ k := by omega
        simp [h0ne]
      have hq_phase : ((r.2.2 \ (∅ ∪ S)).card : ℝ) +
          (if S.card = k then ((r.2.2 \ S).card : ℝ) * (harmonicNum (S \ ∅).card - harmonicNum (r.2.2 \ S).card) else 0) ≤
          ((r.2.2 \ S).card : ℝ) * harmonicNum k := by
        simp only [Finset.empty_union, Finset.sdiff_empty]
        split_ifs with hSk
        · rw [hSk]
          by_cases hq0 : (r.2.2 \ S).card = 0
          · simp [hq0]
          · have hHge1 : 1 ≤ harmonicNum (r.2.2 \ S).card := harmonicNum_ge_one (by omega)
            have hnn : (0 : ℝ) ≤ ((r.2.2 \ S).card : ℝ) := Nat.cast_nonneg _
            nlinarith
        · have hHge1 : 1 ≤ harmonicNum k := harmonicNum_ge_one hk
          have hnn : (0 : ℝ) ≤ ((r.2.2 \ S).card : ℝ) := Nat.cast_nonneg _
          nlinarith
      cases hrest : r.2.1 with
      | nil =>
        have hcc : cleanCount k S (x :: xs) = (r.2.2 \ S).card := by
          unfold cleanCount; rw [hpr.2.2.2.2]; simp [r, hrest]
        rw [hcc]
        simp only [r, hrest, add_zero] at hph
        exact le_trans hph hq_phase
      | cons y ys =>
        have hDcard : r.2.2.card = k := hpr.2.2.2.1 (by rw [hrest]; simp)
        have hlen_rest : (y :: ys).length ≤ n := by
          have h1 : r.1.length + (y :: ys).length = (x :: xs).length := by
            have := congrArg List.length happ; simpa [r, hrest] using this
          have hpos : 1 ≤ r.1.length := List.length_pos_of_ne_nil hpref_ne
          simp only [List.length_cons] at hlen h1 ⊢; omega
        have hih := ih (y :: ys) r.2.2 hlen_rest (Or.inr hDcard)
        have hcc : cleanCount k S (x :: xs) = (r.2.2 \ S).card + cleanCount k r.2.2 (y :: ys) := by
          unfold cleanCount; rw [hpr.2.2.2.2]; simp [r, hrest]
        rw [hcc]; push_cast
        simp only [r, hrest] at hph
        linarith

theorem marker_expected_le_cleanCount_harmonic : marker_expected_le_cleanCount_harmonic_prop := by
  intro α _ k C₀ σ hk hC₀
  rcases hC₀ with rfl | hCk
  · rw [marker_empty_eq_exact hk σ ∅ (by simp)]
    exact exactMarkerCost_le_clean hk σ.length σ ∅ le_rfl (Or.inl rfl)
  · have havg := marker_avg_eq_exact hk σ ∅ C₀ (by simp) hCk
    simp only [Finset.sdiff_empty, Finset.card_empty, Nat.sub_zero, Finset.empty_union] at havg
    rw [← hCk, Finset.powersetCard_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, hCk] at havg
    rw [havg]
    exact exactMarkerCost_le_clean hk σ.length σ C₀ le_rfl (Or.inr hCk)

/-- Rank sum of Harmonic numbers: for any injective map f on a finite set A,
    summing H_{|{y ∈ A | f e < f y}| + 1} over e ∈ A equals (|A| + 1) * (H_{|A|+1} - 1). -/
theorem sum_harmonic_rank {α : Type} [DecidableEq α] :
    ∀ (n : ℕ) (A : Finset α) (f : α → ℕ),
      A.card = n → (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) →
      ∑ e ∈ A, harmonicNum ((A.filter (fun y => f e < f y)).card + 1) =
        ∑ j ∈ Finset.range n, harmonicNum (j + 1) := by
  intro n
  induction n with
  | zero =>
    intro A f hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ n ih =>
    intro A f hcard hinj
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmA, hm_min⟩ := Finset.exists_min_image A f hAne
    have hcard_er : (A.erase m).card = n := by
      rw [Finset.card_erase_of_mem hmA, hcard]; omega
    have hinj_er : ∀ x ∈ A.erase m, ∀ y ∈ A.erase m, f x = f y → x = y := by
      intro x hx y hy
      exact hinj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    have hm_filter : A.filter (fun y => f m < f y) = A.erase m := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hyA, hlt⟩
        exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hyA⟩
      · rintro ⟨hne, hyA⟩
        refine ⟨hyA, ?_⟩
        have hle := hm_min y hyA
        have hne_f : f m ≠ f y := fun h => hne (hinj m hmA y hyA h).symm
        omega
    have hother_filter : ∀ e ∈ A.erase m,
        A.filter (fun y => f e < f y) = (A.erase m).filter (fun y => f e < f y) := by
      intro e he
      have heA : e ∈ A := Finset.mem_of_mem_erase he
      have hle_me : f m ≤ f e := hm_min e heA
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hyA, hlt⟩
        exact ⟨⟨fun h => by subst h; omega, hyA⟩, hlt⟩
      · rintro ⟨⟨_, hyA⟩, hlt⟩
        exact ⟨hyA, hlt⟩
    rw [← Finset.add_sum_erase A _ hmA, hm_filter, hcard_er]
    rw [Finset.sum_congr rfl (fun e he => by rw [hother_filter e he])]
    rw [ih (A.erase m) f hcard_er hinj_er, Finset.sum_range_succ]
    ring

/-- Deterministic initial segment phase of Special Marking (SM) before designation time. -/
def smDetStep {α : Type} [DecidableEq α]
    (arb : Finset α → Finset α → α → List α → α) :
    Finset α → Finset α → List α → Finset α × Finset α
  | C, M, [] => (C, M)
  | C, M, x :: xs =>
    if x ∈ C then
      smDetStep arb C (insert x M) xs
    else
      let e := arb C M x xs
      smDetStep arb (insert x (C.erase e)) (insert x M) xs

/-- Expected special cache misses of Special Marking (SM) after an element s not in C
    is designated special. -/
noncomputable def smExpectedMisses {α : Type} [DecidableEq α]
    (arb : Finset α → Finset α → α → List α → α) :
    Finset α → Finset α → α → List α → ℝ
  | _, _, _, [] => 0
  | C, M, s, x :: xs =>
    if x ∈ C then
      smExpectedMisses arb C (insert x M) s xs
    else if x = s then
      let U := C \ M
      1 + ((U.card : ℝ)⁻¹) * ∑ e ∈ U, smExpectedMisses arb (insert x (C.erase e)) (insert x M) e xs
    else
      let e := arb C M x xs
      smExpectedMisses arb (insert x (C.erase e)) (insert x M) s xs

/-- Expected special cache misses of SM over a single phase split into initial segment and suffix,
    where at the split point the adversary designates s (not in cache) as special. -/
noncomputable def smPhaseExpectedMisses {α : Type} [DecidableEq α]
    (arb : Finset α → Finset α → α → List α → α)
    (C₀ : Finset α) (pref : List α) (s : α) (suff : List α) : ℝ :=
  let st := smDetStep arb C₀ ∅ pref
  if s ∉ st.1 then smExpectedMisses arb st.1 st.2 s suff else 0

/-- Generalized SM recursion where non-special misses may evict according to ANY
    probability distribution over unmarked elements C \ M (needed for multi-chain PM). -/
noncomputable def smGenExpectedMisses {α : Type} [DecidableEq α]
    (dist : Finset α → Finset α → α → List α → α → ℝ) :
    Finset α → Finset α → α → List α → ℝ
  | _, _, _, [] => 0
  | C, M, s, x :: xs =>
    if x ∈ C then
      smGenExpectedMisses dist C (insert x M) s xs
    else if x = s then
      let U := C \ M
      1 + ((U.card : ℝ)⁻¹) * ∑ e ∈ U, smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) e xs
    else
      let U := C \ M
      ∑ e ∈ U, dist C M x xs e * smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) s xs

/-- Validity of a non-special eviction distribution over unmarked elements. -/
def ValidUnmarkedDist {α : Type} [DecidableEq α]
    (dist : Finset α → Finset α → α → List α → α → ℝ) : Prop :=
  ∀ C M x xs, (C \ M).Nonempty →
    (∀ e ∈ C \ M, 0 ≤ dist C M x xs e) ∧ ∑ e ∈ C \ M, dist C M x xs e = 1

theorem smDetStep_invariants {α : Type} [DecidableEq α] {k : ℕ}
    (arb : Finset α → Finset α → α → List α → α)
    (harb : ∀ C M x xs, (C \ M).Nonempty → arb C M x xs ∈ C \ M) :
    ∀ (pref : List α) (C M : Finset α),
      C.card = k → M ⊆ C → (M ∪ pref.toFinset).card ≤ k →
      let st := smDetStep arb C M pref
      st.1.card = k ∧ st.2 ⊆ st.1 ∧ st.2 = M ∪ pref.toFinset := by
  intro pref
  induction pref with
  | nil =>
    intro C M hCk hMC _
    simp [smDetStep, hCk, hMC]
  | cons x xs ih =>
    intro C M hCk hMC hMpref
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    rw [hUnion] at hMpref
    by_cases hxC : x ∈ C
    · have hM1C : insert x M ⊆ C := Finset.insert_subset hxC hMC
      have hih := ih C (insert x M) hCk hM1C hMpref
      simpa only [smDetStep, hxC, ↓reduceIte, hUnion] using hih
    · have hxM : x ∉ M := fun h => hxC (hMC h)
      have hne : (C \ M).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hCM : C = M := Finset.Subset.antisymm hemp hMC
        have hcard : (insert x M).card = k + 1 := by
          rw [Finset.card_insert_of_notMem hxM, ← hCM, hCk]
        have hle : (insert x M).card ≤ (insert x M ∪ xs.toFinset).card :=
          Finset.card_le_card Finset.subset_union_left
        omega
      set e := arb C M x xs
      have heU : e ∈ C \ M := harb C M x xs hne
      have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
      have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
      have hxCe : x ∉ C.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
      have hC1card : (insert x (C.erase e)).card = k := by
        rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
        have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, heC⟩
        omega
      have hM1C1 : insert x M ⊆ insert x (C.erase e) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyM
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
      have hih := ih (insert x (C.erase e)) (insert x M) hC1card hM1C1 hMpref
      simpa only [smDetStep, hxC, ↓reduceIte, hUnion] using hih

theorem smGenExpectedMisses_zero_of_notMem {α : Type} [DecidableEq α] {k : ℕ}
    (dist : Finset α → Finset α → α → List α → α → ℝ)
    (hdist : ValidUnmarkedDist dist) :
    ∀ (xs : List α) (C M : Finset α) (s : α),
      C.card = k → M ⊆ C → s ∉ C → (M ∪ xs.toFinset).card ≤ k → s ∉ xs →
      smGenExpectedMisses dist C M s xs = 0 := by
  intro xs
  induction xs with
  | nil =>
    intro C M s _ _ _ _ _
    simp [smGenExpectedMisses]
  | cons x xs ih =>
    intro C M s hCk hMC hsC hMxs hs_nmem
    have hxs_ne : x ≠ s := fun h => hs_nmem (by subst h; simp)
    have hs_tail : s ∉ xs := fun h => hs_nmem (List.mem_cons_of_mem x h)
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    rw [hUnion] at hMxs
    by_cases hxC : x ∈ C
    · rw [smGenExpectedMisses, if_pos hxC]
      exact ih C (insert x M) s hCk (Finset.insert_subset hxC hMC) hsC hMxs hs_tail
    · rw [smGenExpectedMisses, if_neg hxC, if_neg hxs_ne]
      apply Finset.sum_eq_zero
      intro e heU
      have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
      have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
      have hxCe : x ∉ C.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
      have hC1card : (insert x (C.erase e)).card = k := by
        rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
        have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, heC⟩
        omega
      have hM1C1 : insert x M ⊆ insert x (C.erase e) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyM
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
      have hsC1 : s ∉ insert x (C.erase e) := by
        intro h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hxs_ne h1.symm
        · exact hsC (Finset.mem_of_mem_erase h2)
      rw [ih (insert x (C.erase e)) (insert x M) s hC1card hM1C1 hsC1 hMxs hs_tail, mul_zero]

theorem smGenExpectedMisses_le {α : Type} [DecidableEq α] {k : ℕ}
    (dist : Finset α → Finset α → α → List α → α → ℝ)
    (hdist : ValidUnmarkedDist dist) :
    ∀ (xs : List α) (C M : Finset α) (s : α),
      C.card = k → M ⊆ C → s ∉ C → (M ∪ xs.toFinset).card ≤ k → s ∈ xs →
      smGenExpectedMisses dist C M s xs ≤
        harmonicNum (((C \ M).filter (fun y => y ∈ xs ∧ xs.idxOf s < xs.idxOf y)).card + 1) := by
  intro xs
  induction xs with
  | nil =>
    intro C M s _ _ _ _ hs
    simp at hs
  | cons x xs ih =>
    intro C M s hCk hMC hsC hMxs hs_mem
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    by_cases hxs : x = s
    · subst hxs
      have hxC : x ∉ C := hsC
      have hxM : x ∉ M := fun h => hxC (hMC h)
      rw [smGenExpectedMisses, if_neg hxC, if_pos rfl]
      set U := C \ M
      set A := U.filter (fun y => y ∈ xs)
      have hS_eq : U.filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf x < (x :: xs).idxOf y) = A := by
        ext y
        simp only [Finset.mem_filter, A]
        constructor
        · rintro ⟨hyU, hy_mem, hlt⟩
          have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
          have hyxs : y ∈ xs := (List.mem_cons.mp hy_mem).resolve_left hyx
          exact ⟨hyU, hyxs⟩
        · rintro ⟨hyU, hyxs⟩
          have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
          refine ⟨hyU, List.mem_cons_of_mem x hyxs, ?_⟩
          rw [List.idxOf_cons_eq xs rfl, List.idxOf_cons_ne xs hyx.symm]
          omega
      rw [hS_eq]
      have hU_ge : A.card + 1 ≤ U.card := by
        have hMA_sub : M ∪ A ⊆ (M ∪ (x :: xs).toFinset).erase x := by
          intro y hy
          rcases Finset.mem_union.mp hy with hyM | hyA
          · exact Finset.mem_erase.mpr ⟨fun h => hxM (h ▸ hyM), Finset.mem_union_left _ hyM⟩
          · rcases Finset.mem_filter.mp hyA with ⟨hyU, hyxs⟩
            have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
            exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem x hyxs))⟩
        have hx_in : x ∈ M ∪ (x :: xs).toFinset :=
          Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
        have hdisj_MA : Disjoint M A :=
          Disjoint.mono_right (Finset.filter_subset _ U) Finset.disjoint_sdiff
        have hpos : 1 ≤ (M ∪ (x :: xs).toFinset).card := Finset.one_le_card.mpr ⟨x, hx_in⟩
        have hcard_MA : M.card + A.card ≤ k - 1 := by
          have h1 := Finset.card_le_card hMA_sub
          rw [Finset.card_union_of_disjoint hdisj_MA, Finset.card_erase_of_mem hx_in] at h1
          omega
        have hcard_MU : M.card + U.card = k := by
          rw [Finset.card_sdiff_of_subset hMC, hCk]
          have := Finset.card_le_card hMC; omega
        omega
      have hsum_U_eq_A : ∑ e ∈ U, smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) e xs =
          ∑ e ∈ A, smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) e xs := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ U)
        intro e heU heA
        have he_nxs : e ∉ xs := fun h => heA (Finset.mem_filter.mpr ⟨heU, h⟩)
        have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
        have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
        have hxCe : x ∉ C.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
        have hC1card : (insert x (C.erase e)).card = k := by
          rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
          have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, heC⟩
          omega
        have hM1C1 : insert x M ⊆ insert x (C.erase e) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyM
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
        have heC1 : e ∉ insert x (C.erase e) := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hxC (h1 ▸ heC)
          · exact (Finset.mem_erase.mp h2).1 rfl
        have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
        exact smGenExpectedMisses_zero_of_notMem dist hdist xs (insert x (C.erase e)) (insert x M) e
          hC1card hM1C1 heC1 hM1xs he_nxs
      have hsum_le : ∑ e ∈ A, smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) e xs ≤
          ∑ e ∈ A, harmonicNum ((A.filter (fun y => xs.idxOf e < xs.idxOf y)).card + 1) := by
        apply Finset.sum_le_sum
        intro e heA
        rcases Finset.mem_filter.mp heA with ⟨heU, hexs⟩
        have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
        have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
        have hxCe : x ∉ C.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
        have hC1card : (insert x (C.erase e)).card = k := by
          rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
          have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, heC⟩
          omega
        have hM1C1 : insert x M ⊆ insert x (C.erase e) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyM
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
        have heC1 : e ∉ insert x (C.erase e) := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hxC (h1 ▸ heC)
          · exact (Finset.mem_erase.mp h2).1 rfl
        have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
        have hih := ih (insert x (C.erase e)) (insert x M) e hC1card hM1C1 heC1 hM1xs hexs
        have hfilt_eq : ((insert x (C.erase e) \ insert x M).filter (fun y => y ∈ xs ∧ xs.idxOf e < xs.idxOf y)) =
            A.filter (fun y => xs.idxOf e < xs.idxOf y) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, A, U]
          constructor
          · rintro ⟨⟨rfl | ⟨hne, hyC⟩, hny⟩, hyxs, hlt⟩
            · exact absurd (Or.inl rfl) hny
            · exact ⟨⟨⟨hyC, fun h => hny (Or.inr h)⟩, hyxs⟩, hlt⟩
          · rintro ⟨⟨⟨hyC, hyM⟩, hyxs⟩, hlt⟩
            have hye : y ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
            have hyx : y ≠ x := fun h => hxC (h ▸ hyC)
            exact ⟨⟨Or.inr ⟨hye, hyC⟩, by rintro (h | h); exact hyx h; exact hyM h⟩, hyxs, hlt⟩
        rw [hfilt_eq] at hih
        exact hih
      have hinj : ∀ a ∈ A, ∀ b ∈ A, xs.idxOf a = xs.idxOf b → a = b := by
        intro a ha b hb heq
        have hax : a ∈ xs := (Finset.mem_filter.mp ha).2
        have hbx : b ∈ xs := (Finset.mem_filter.mp hb).2
        have hal : xs.idxOf a < xs.length := List.idxOf_lt_length_of_mem hax
        have hbl : xs.idxOf b < xs.length := List.idxOf_lt_length_of_mem hbx
        have h1 : xs[xs.idxOf a]'hal = a := List.getElem_idxOf hal
        have h2 : xs[xs.idxOf b]'hbl = b := List.getElem_idxOf hbl
        rw [← h1, ← h2]
        congr 1
      have hrank := sum_harmonic_rank A.card A (fun y => xs.idxOf y) rfl hinj
      have hsum_id := harmonicNum_sum_id A.card
      have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
        have : 1 ≤ U.card := by omega
        exact_mod_cast this
      have hA1_pos : (0 : ℝ) < ((A.card + 1 : ℕ) : ℝ) := by positivity
      have hA1_le_U : ((A.card + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_ge
      have hinv_le : (U.card : ℝ)⁻¹ ≤ (((A.card + 1 : ℕ) : ℝ))⁻¹ :=
        inv_anti₀ hA1_pos hA1_le_U
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range A.card, harmonicNum (j + 1) := by
        apply Finset.sum_nonneg
        intro j _
        exact le_trans (by norm_num) (harmonicNum_ge_one (by omega))
      calc 1 + (U.card : ℝ)⁻¹ * ∑ e ∈ U, smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) e xs
          = 1 + (U.card : ℝ)⁻¹ * ∑ e ∈ A, smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) e xs := by
              rw [hsum_U_eq_A]
        _ ≤ 1 + (U.card : ℝ)⁻¹ * ∑ j ∈ Finset.range A.card, harmonicNum (j + 1) := by
              have := mul_le_mul_of_nonneg_left (le_trans hsum_le (le_of_eq hrank)) (inv_nonneg.mpr (le_of_lt hU_pos))
              linarith
        _ ≤ 1 + (((A.card + 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range A.card, harmonicNum (j + 1) := by
              have := mul_le_mul_of_nonneg_right hinv_le hsum_nn
              linarith
        _ = harmonicNum (A.card + 1) := by
              rw [hsum_id]
              have hne : ((A.card + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hA1_pos
              push_cast
              field_simp [hne]
              ring
    · have hs_tail : s ∈ xs := (List.mem_cons.mp hs_mem).resolve_left (Ne.symm hxs)
      have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
      by_cases hxC : x ∈ C
      · rw [smGenExpectedMisses, if_pos hxC]
        have hih := ih C (insert x M) s hCk (Finset.insert_subset hxC hMC) hsC hM1xs hs_tail
        have hsub : (C \ insert x M).filter (fun y => y ∈ xs ∧ xs.idxOf s < xs.idxOf y) ⊆
            (C \ M).filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf s < (x :: xs).idxOf y) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
          rcases hy with ⟨⟨hyC, hny⟩, hyxs, hlt⟩
          have hyx : y ≠ x := fun h => hny (Or.inl h)
          have hyM : y ∉ M := fun h => hny (Or.inr h)
          refine ⟨⟨hyC, hyM⟩, List.mem_cons_of_mem x hyxs, ?_⟩
          rw [List.idxOf_cons_ne xs hxs, List.idxOf_cons_ne xs hyx.symm]
          omega
        exact le_trans hih (harmonicNum_mono (Nat.add_le_add_right (Finset.card_le_card hsub) 1))
      · rw [smGenExpectedMisses, if_neg hxC, if_neg hxs]
        have hxM : x ∉ M := fun h => hxC (hMC h)
        have hUne : (C \ M).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have hCM : C = M := Finset.Subset.antisymm hemp hMC
          have hcard : (insert x M).card = k + 1 := by
            rw [Finset.card_insert_of_notMem hxM, ← hCM, hCk]
          have hle : (insert x M).card ≤ (insert x M ∪ xs.toFinset).card :=
            Finset.card_le_card Finset.subset_union_left
          omega
        obtain ⟨hw_nn, hw_sum⟩ := hdist C M x xs hUne
        set B := harmonicNum (((C \ M).filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf s < (x :: xs).idxOf y)).card + 1)
        calc ∑ e ∈ C \ M, dist C M x xs e * smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) s xs
            ≤ ∑ e ∈ C \ M, dist C M x xs e * B := by
              apply Finset.sum_le_sum
              intro e heU
              have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
              have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
              have hxCe : x ∉ C.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
              have hC1card : (insert x (C.erase e)).card = k := by
                rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
                have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, heC⟩
                omega
              have hM1C1 : insert x M ⊆ insert x (C.erase e) := by
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hyM
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
              have hsC1 : s ∉ insert x (C.erase e) := by
                intro h
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact hxs h1.symm
                · exact hsC (Finset.mem_of_mem_erase h2)
              have hih := ih (insert x (C.erase e)) (insert x M) s hC1card hM1C1 hsC1 hM1xs hs_tail
              have hsub : ((insert x (C.erase e) \ insert x M).filter (fun y => y ∈ xs ∧ xs.idxOf s < xs.idxOf y)) ⊆
                  (C \ M).filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf s < (x :: xs).idxOf y) := by
                intro y hy
                simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢
                rcases hy with ⟨⟨rfl | ⟨_, hyC⟩, hny⟩, hyxs, hlt⟩
                · exact absurd (Or.inl rfl) hny
                · have hyx : y ≠ x := fun h => hny (Or.inl h)
                  have hyM : y ∉ M := fun h => hny (Or.inr h)
                  refine ⟨⟨hyC, hyM⟩, List.mem_cons_of_mem x hyxs, ?_⟩
                  rw [List.idxOf_cons_ne xs hxs, List.idxOf_cons_ne xs hyx.symm]
                  omega
              have hbound : smGenExpectedMisses dist (insert x (C.erase e)) (insert x M) s xs ≤ B :=
                le_trans hih (harmonicNum_mono (Nat.add_le_add_right (Finset.card_le_card hsub) 1))
              exact mul_le_mul_of_nonneg_left hbound (hw_nn e heU)
          _ = (∑ e ∈ C \ M, dist C M x xs e) * B := by rw [Finset.sum_mul]
          _ = B := by rw [hw_sum, one_mul]

theorem smGenExpectedMisses_le_harmonic_active {α : Type} [DecidableEq α] {k : ℕ}
    (dist : Finset α → Finset α → α → List α → α → ℝ)
    (hdist : ValidUnmarkedDist dist)
    (C M : Finset α) (s : α) (xs : List α)
    (hCk : C.card = k) (hMC : M ⊆ C) (hsC : s ∉ C) (hMxs : (M ∪ xs.toFinset).card ≤ k) :
    smGenExpectedMisses dist C M s xs ≤
      harmonicNum (((C \ M) ∩ xs.toFinset).card + 1) := by
  by_cases hs : s ∈ xs
  · have h1 := smGenExpectedMisses_le dist hdist xs C M s hCk hMC hsC hMxs hs
    have hsub : (C \ M).filter (fun y => y ∈ xs ∧ xs.idxOf s < xs.idxOf y) ⊆ (C \ M) ∩ xs.toFinset := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyU, hyxs, _⟩
      exact Finset.mem_inter.mpr ⟨hyU, List.mem_toFinset.mpr hyxs⟩
    exact le_trans h1 (harmonicNum_mono (Nat.add_le_add_right (Finset.card_le_card hsub) 1))
  · rw [smGenExpectedMisses_zero_of_notMem dist hdist xs C M s hCk hMC hsC hMxs hs]
    exact le_trans (by norm_num) (harmonicNum_ge_one (by omega))

theorem smGenExpectedMisses_le_harmonic_k {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (dist : Finset α → Finset α → α → List α → α → ℝ)
    (hdist : ValidUnmarkedDist dist)
    (C M : Finset α) (s : α) (xs : List α)
    (hCk : C.card = k) (hMC : M ⊆ C) (hsC : s ∉ C) (hMxs : (M ∪ xs.toFinset).card ≤ k) :
    smGenExpectedMisses dist C M s xs ≤ harmonicNum k := by
  by_cases hs : s ∈ xs
  · have h1 := smGenExpectedMisses_le_harmonic_active dist hdist C M s xs hCk hMC hsC hMxs
    have hsub : M ∪ ((C \ M) ∩ xs.toFinset) ⊆ (M ∪ xs.toFinset).erase s := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyM | hyA
      · exact Finset.mem_erase.mpr ⟨fun h => hsC (hMC (h ▸ hyM)), Finset.mem_union_left _ hyM⟩
      · rcases Finset.mem_inter.mp hyA with ⟨hyU, hyxs⟩
        exact Finset.mem_erase.mpr ⟨fun h => hsC (h ▸ (Finset.mem_sdiff.mp hyU).1), Finset.mem_union_right _ hyxs⟩
    have hdisj : Disjoint M ((C \ M) ∩ xs.toFinset) :=
      Disjoint.mono_right Finset.inter_subset_left Finset.disjoint_sdiff
    have hs_in : s ∈ M ∪ xs.toFinset := Finset.mem_union_right _ (List.mem_toFinset.mpr hs)
    have hcard_le : ((C \ M) ∩ xs.toFinset).card + 1 ≤ k := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hs_in] at hle
      omega
    exact le_trans h1 (harmonicNum_mono hcard_le)
  · rw [smGenExpectedMisses_zero_of_notMem dist hdist xs C M s hCk hMC hsC hMxs hs]
    exact le_trans (by norm_num) (harmonicNum_ge_one hk)

theorem smExpectedMisses_eq_gen {α : Type} [DecidableEq α] {k : ℕ}
    (arb : Finset α → Finset α → α → List α → α)
    (harb : ∀ C M x xs, (C \ M).Nonempty → arb C M x xs ∈ C \ M) :
    ∀ (xs : List α) (C M : Finset α) (s : α),
      C.card = k → M ⊆ C → s ∉ C → (M ∪ xs.toFinset).card ≤ k →
      smExpectedMisses arb C M s xs =
        smGenExpectedMisses (fun C M x xs e => if e = arb C M x xs then 1 else 0) C M s xs := by
  intro xs
  induction xs with
  | nil => intro C M s _ _ _ _; simp [smExpectedMisses, smGenExpectedMisses]
  | cons x xs ih =>
    intro C M s hCk hMC hsC hMxs
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    by_cases hxC : x ∈ C
    · rw [smExpectedMisses, smGenExpectedMisses, if_pos hxC, if_pos hxC]
      exact ih C (insert x M) s hCk (Finset.insert_subset hxC hMC) hsC hM1xs
    · have hxM : x ∉ M := fun h => hxC (hMC h)
      have hUne : (C \ M).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hCM : C = M := Finset.Subset.antisymm hemp hMC
        have hcard : (insert x M).card = k + 1 := by
          rw [Finset.card_insert_of_notMem hxM, ← hCM, hCk]
        have hle : (insert x M).card ≤ (insert x M ∪ xs.toFinset).card :=
          Finset.card_le_card Finset.subset_union_left
        omega
      by_cases hxs : x = s
      · rw [smExpectedMisses, smGenExpectedMisses, if_neg hxC, if_neg hxC, if_pos hxs, if_pos hxs]
        dsimp only
        congr 2
        apply Finset.sum_congr rfl
        intro e heU
        have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
        have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
        have hxCe : x ∉ C.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
        have hC1card : (insert x (C.erase e)).card = k := by
          rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
          have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, heC⟩
          omega
        have hM1C1 : insert x M ⊆ insert x (C.erase e) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyM
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
        have heC1 : e ∉ insert x (C.erase e) := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hxC (h1 ▸ heC)
          · exact (Finset.mem_erase.mp h2).1 rfl
        exact ih (insert x (C.erase e)) (insert x M) e hC1card hM1C1 heC1 hM1xs
      · rw [smExpectedMisses, smGenExpectedMisses, if_neg hxC, if_neg hxC, if_neg hxs, if_neg hxs]
        have heU : arb C M x xs ∈ C \ M := harb C M x xs hUne
        have heC : arb C M x xs ∈ C := (Finset.mem_sdiff.mp heU).1
        have heM : arb C M x xs ∉ M := (Finset.mem_sdiff.mp heU).2
        have hxCe : x ∉ C.erase (arb C M x xs) := fun h => hxC (Finset.mem_of_mem_erase h)
        have hC1card : (insert x (C.erase (arb C M x xs))).card = k := by
          rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
          have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨arb C M x xs, heC⟩
          omega
        have hM1C1 : insert x M ⊆ insert x (C.erase (arb C M x xs)) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyM
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
        have hsC1 : s ∉ insert x (C.erase (arb C M x xs)) := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hxs h1.symm
          · exact hsC (Finset.mem_of_mem_erase h2)
        rw [Finset.sum_eq_single (arb C M x xs)]
        · simp only [↓reduceIte, one_mul]
          exact ih (insert x (C.erase (arb C M x xs))) (insert x M) s hC1card hM1C1 hsC1 hM1xs
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd heU hnot

/-- Lemma 3.2: Using algorithm SM, in expectation at most H_k special elements cause
    cache misses per phase. -/
def claim_7 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (C₀ : Finset α) (pref suff : List α) (s : α)
    (arb : Finset α → Finset α → α → List α → α),
    1 ≤ k → C₀.card = k → (pref ++ suff).toFinset.card ≤ k →
    (∀ C M x xs, (C \ M).Nonempty → arb C M x xs ∈ C \ M) →
    smPhaseExpectedMisses arb C₀ pref s suff ≤ harmonicNum k

theorem prove_claim_7 : claim_7 := by
  intro α _ k C₀ pref suff s arb hk hCk hphase harb
  unfold smPhaseExpectedMisses
  have hpref_le : (∅ ∪ pref.toFinset).card ≤ k := by
    rw [Finset.empty_union]
    have hsub : pref.toFinset ⊆ (pref ++ suff).toFinset := by
      intro y hy; exact List.mem_toFinset.mpr (List.mem_append_left suff (List.mem_toFinset.mp hy))
    exact le_trans (Finset.card_le_card hsub) hphase
  have hinv := smDetStep_invariants arb harb pref C₀ ∅ hCk (Finset.empty_subset C₀) hpref_le
  set st := smDetStep arb C₀ ∅ pref
  rcases hinv with ⟨hst1, hst2, hst_eq⟩
  dsimp only
  by_cases hsC : s ∉ st.1
  · rw [if_pos hsC]
    have hdist : ValidUnmarkedDist (fun C M x xs e => if e = arb C M x xs then 1 else 0) := by
      intro C M x xs hUne
      refine ⟨fun e _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [Finset.sum_ite_eq' (C \ M) (arb C M x xs)]
      simp [harb C M x xs hUne]
    have hMsuff : (st.2 ∪ suff.toFinset).card ≤ k := by
      rw [hst_eq, Finset.empty_union, ← List.toFinset_append]
      exact hphase
    rw [smExpectedMisses_eq_gen arb harb suff st.1 st.2 s hst1 hst2 hsC hMsuff]
    exact smGenExpectedMisses_le_harmonic_k hk _ hdist st.1 st.2 s suff hst1 hst2 hsC hMsuff
  · rw [if_neg hsC]
    exact le_trans (by norm_num) (harmonicNum_ge_one hk)

/-- Validity of a Belady tie-breaker returning an unmarked element maximizing stored prediction. -/
def ValidBeladyTie {α : Type} [DecidableEq α]
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) : Prop :=
  ∀ (p : α → ℝ) (U : Finset α) (hU : U.Nonempty),
    tie p U hU ∈ U ∧ ∀ z ∈ U, p z ≤ p (tie p U hU)

/-- Auxiliary recursion for Predictive Marker PM(γ) with switching threshold θ. -/
noncomputable def pmExpectedCostAux {α : Type} [DecidableEq α] (k : ℕ) (θ : ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ) :
    ℕ → Finset α → Finset α → Finset α → (α → ℕ) → List α → ℝ
  | _, _, _, _, _, [] => 0
  | t, C, M, S, clen, x :: xs =>
    if x ∈ C then
      pmExpectedCostAux k θ tie σ h (t + 1) C (insert x M) S clen xs
    else if C.card < k then
      1 + pmExpectedCostAux k θ tie σ h (t + 1) (insert x C) (insert x M) S clen xs
    else
      let M₁ := if M.card = k then ∅ else M
      let S₁ := if M.card = k then C else S
      let clen₁ := if M.card = k then (fun _ => 0) else clen
      let U := C \ M₁
      if hU : U.Nonempty then
        let n' := if x ∉ S₁ then 1 else clen₁ x + 1
        let p := storedPred σ h t
        if x ∉ S₁ ∨ (n' : ℝ) ≤ θ then
          let e := tie p U hU
          1 + pmExpectedCostAux k θ tie σ h (t + 1)
            (insert x (C.erase e)) (insert x M₁) S₁ (Function.update clen₁ e n') xs
        else
          1 + ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
            pmExpectedCostAux k θ tie σ h (t + 1)
              (insert x (C.erase e)) (insert x M₁) S₁ (Function.update clen₁ e n') xs
      else 0

/-- Expected cache misses of Predictive Marker PM(γ) starting from an empty cache. -/
noncomputable def pmExpectedCost {α : Type} [DecidableEq α] (k : ℕ) (γ : ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ) : ℝ :=
  pmExpectedCostAux k (γ * harmonicNum k) tie σ h 0 ∅ ∅ ∅ (fun _ => 0) σ

/-- Single-phase expected cost of PM(γ) with fixed stored predictions p on S. -/
noncomputable def pmPhaseExpectedCost {α : Type} [DecidableEq α]
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) :
    Finset α → Finset α → (α → ℕ) → List α → ℝ
  | _, _, _, [] => 0
  | C, M, clen, x :: xs =>
    if x ∈ C then
      pmPhaseExpectedCost θ p tie S C (insert x M) clen xs
    else
      let U := C \ M
      if hU : U.Nonempty then
        let n' := if x ∉ S then 1 else clen x + 1
        if x ∉ S ∨ (n' : ℝ) ≤ θ then
          let e := tie p U hU
          1 + pmPhaseExpectedCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') xs
        else
          1 + ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
            pmPhaseExpectedCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') xs
      else 0

/-- Single-chain expected misses in a phase starting from an active representative s ∈ S \ C. -/
noncomputable def pmChainCost {α : Type} [DecidableEq α]
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) :
    Finset α → Finset α → (α → ℕ) → α → List α → ℝ
  | _, _, _, _, [] => 0
  | C, M, clen, s, x :: xs =>
    if x ∈ C then
      pmChainCost θ p tie S C (insert x M) clen s xs
    else
      let U := C \ M
      if hU : U.Nonempty then
        if x = s then
          let n' := clen x + 1
          if (n' : ℝ) ≤ θ then
            let e := tie p U hU
            1 + pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') e xs
          else
            1 + ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
              pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') e xs
        else
          let n' := if x ∉ S then 1 else clen x + 1
          if x ∉ S ∨ (n' : ℝ) ≤ θ then
            let e := tie p U hU
            pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') s xs
          else
            ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
              pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') s xs
      else 0

/-- Single-chain expected misses in a phase initiated by a future clean element c ∉ S. -/
noncomputable def pmCleanChainCost {α : Type} [DecidableEq α]
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) :
    Finset α → Finset α → (α → ℕ) → α → List α → ℝ
  | _, _, _, _, [] => 0
  | C, M, clen, c, x :: xs =>
    if x ∈ C then
      pmCleanChainCost θ p tie S C (insert x M) clen c xs
    else
      let U := C \ M
      if hU : U.Nonempty then
        if x = c then
          let e := tie p U hU
          1 + pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e 1) e xs
        else
          let n' := if x ∉ S then 1 else clen x + 1
          if x ∉ S ∨ (n' : ℝ) ≤ θ then
            let e := tie p U hU
            pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') c xs
          else
            ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
              pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e n') c xs
      else 0

/-- Expected value of F(chain_err) for an active chain represented by s, tracking its Belady initial segment hist
    and switch flag sw. -/
noncomputable def pmChainExpectedF {α : Type} [DecidableEq α]
    (F : ℝ → ℝ) (err : α → ℝ)
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) :
    Finset α → Finset α → (α → ℕ) → α → List α → Bool → List α → ℝ
  | _, _, _, s, hist, sw, [] =>
    let seq := if sw then hist ++ [s] else hist
    F ((seq.map err).sum)
  | C, M, clen, s, hist, sw, x :: xs =>
    if x ∈ C then
      pmChainExpectedF F err θ p tie S C (insert x M) clen s hist sw xs
    else
      let U := C \ M
      if hU : U.Nonempty then
        if x = s then
          let n' := clen x + 1
          if (n' : ℝ) ≤ θ then
            let e := tie p U hU
            let hist' := if sw then hist else hist ++ [e]
            pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e n') e hist' sw xs
          else
            ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
              pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e n') e hist true xs
        else
          let n' := if x ∉ S then 1 else clen x + 1
          if x ∉ S ∨ (n' : ℝ) ≤ θ then
            let e := tie p U hU
            pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e n') s hist sw xs
          else
            ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
              pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e n') s hist sw xs
      else
        let seq := if sw then hist ++ [s] else hist
        F ((seq.map err).sum)

/-- Expected value of F(chain_err) for a future clean chain initiated by c ∉ S. -/
noncomputable def pmCleanChainExpectedF {α : Type} [DecidableEq α]
    (F : ℝ → ℝ) (err : α → ℝ)
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) :
    Finset α → Finset α → (α → ℕ) → α → List α → ℝ
  | _, _, _, _, [] => 0
  | C, M, clen, c, x :: xs =>
    if x ∈ C then
      pmCleanChainExpectedF F err θ p tie S C (insert x M) clen c xs
    else
      let U := C \ M
      if hU : U.Nonempty then
        if x = c then
          let e := tie p U hU
          pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
            (Function.update clen e 1) e [e] false xs
        else
          let n' := if x ∉ S then 1 else clen x + 1
          if x ∉ S ∨ (n' : ℝ) ≤ θ then
            let e := tie p U hU
            pmCleanChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e n') c xs
          else
            ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
              pmCleanChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e n') c xs
      else 0

/-- Joint phase expectation of ∑_{e ∈ S \ C_final} F(chain_err(e)) across all chains in a phase. -/
noncomputable def pmPhaseExpectedF {α : Type} [DecidableEq α]
    (F : ℝ → ℝ) (err : α → ℝ)
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) :
    Finset α → Finset α → (α → ℕ) → (α → List α) → (α → Bool) → List α → ℝ
  | C, _, _, hist, sw, [] =>
    ∑ e ∈ S \ C, F (((if sw e then hist e ++ [e] else hist e).map err).sum)
  | C, M, clen, hist, sw, x :: xs =>
    if x ∈ C then
      pmPhaseExpectedF F err θ p tie S C (insert x M) clen hist sw xs
    else
      let U := C \ M
      if hU : U.Nonempty then
        let n' := if x ∉ S then 1 else clen x + 1
        if x ∉ S ∨ (n' : ℝ) ≤ θ then
          let e := tie p U hU
          let hist' := Function.update hist e (if x ∉ S then [e] else if sw x then hist x else hist x ++ [e])
          let sw' := Function.update sw e (if x ∉ S then false else sw x)
          pmPhaseExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
            (Function.update clen e n') hist' sw' xs
        else
          ((U.card : ℝ)⁻¹) * ∑ e ∈ U,
            let hist' := Function.update hist e (hist x)
            let sw' := Function.update sw e true
            pmPhaseExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e n') hist' sw' xs
      else
        ∑ e ∈ S \ C, F (((if sw e then hist e ++ [e] else hist e).map err).sum)

theorem cache_evict_invariants {α : Type} [DecidableEq α] {k : ℕ}
    {C M S : Finset α} {x e : α}
    (hCk : C.card = k) (hMC : M ⊆ C) (hCSM : C ⊆ S ∪ M)
    (hxC : x ∉ C) (heU : e ∈ C \ M) :
    (insert x (C.erase e)).card = k ∧
    insert x M ⊆ insert x (C.erase e) ∧
    insert x (C.erase e) ⊆ S ∪ insert x M ∧
    insert x (C.erase e) \ insert x M = (C \ M).erase e ∧
    e ∈ S ∧ e ∉ insert x (C.erase e) := by
  have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
  have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
  have heS : e ∈ S := by
    rcases Finset.mem_union.mp (hCSM heC) with h | h
    · exact h
    · exact absurd h heM
  have hxCe : x ∉ C.erase e := fun h => hxC (Finset.mem_of_mem_erase h)
  have hcard : (insert x (C.erase e)).card = k := by
    rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem heC, hCk]
    have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨e, heC⟩
    omega
  have hM1 : insert x M ⊆ insert x (C.erase e) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyM
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hyM), hMC hyM⟩)
  have hCSM1 : insert x (C.erase e) ⊆ S ∪ insert x M := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyCe
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.mp (hCSM (Finset.mem_of_mem_erase hyCe)) with hS | hM
      · exact Finset.mem_union_left _ hS
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hM)
  have hsdiff : insert x (C.erase e) \ insert x M = (C \ M).erase e := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hne, hyC⟩, hny⟩
      · exact absurd (Or.inl rfl) hny
      · exact ⟨hne, hyC, fun h => hny (Or.inr h)⟩
    · rintro ⟨hne, hyC, hyM⟩
      have hyx : y ≠ x := fun h => hxC (h ▸ hyC)
      exact ⟨Or.inr ⟨hne, hyC⟩, by rintro (h | h); exact hyx h; exact hyM h⟩
  have heC1 : e ∉ insert x (C.erase e) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hxC (h1 ▸ heC)
    · exact (Finset.mem_erase.mp h2).1 rfl
  exact ⟨hcard, hM1, hCSM1, hsdiff, heS, heC1⟩

theorem unmarked_nonempty_of_miss {α : Type} [DecidableEq α] {k : ℕ}
    {C M : Finset α} {x : α} {xs : List α}
    (hCk : C.card = k) (hMC : M ⊆ C) (hxC : x ∉ C)
    (hMxs : (M ∪ (x :: xs).toFinset).card ≤ k) : (C \ M).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hCM : C = M := Finset.Subset.antisymm hemp hMC
  have hxM : x ∉ M := fun h => hxC (hMC h)
  have hsub : insert x M ⊆ M ∪ (x :: xs).toFinset := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyM
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
    · exact Finset.mem_union_left _ hyM
  have h1 := Finset.card_le_card hsub
  have hMk : M.card = k := hCM ▸ hCk
  rw [Finset.card_insert_of_notMem hxM, hMk] at h1
  omega

/-- Post-switch SM bound directly on pmChainCost: once clen s + 1 > θ, future expected misses
    of chain s are at most H_{|(C \ M) ∩ {y ∈ xs | idx s < idx y}| + 1} (and 0 if s ∉ xs). -/
theorem pmChainCost_zero_of_notMem {α : Type} [DecidableEq α] {k : ℕ}
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (s : α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → s ∉ C → (M ∪ xs.toFinset).card ≤ k → s ∉ xs →
      pmChainCost θ p tie S C M clen s xs = 0 := by
  intro xs
  induction xs with
  | nil => intro C M clen s _ _ _ _ _ _; simp [pmChainCost]
  | cons x xs ih =>
    intro C M clen s hCk hMC hCSM hsC hMxs hs_nmem
    have hxs : x ≠ s := fun h => hs_nmem (by subst h; simp)
    have hs_tail : s ∉ xs := fun h => hs_nmem (List.mem_cons_of_mem x h)
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    by_cases hxC : x ∈ C
    · rw [pmChainCost, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      exact ih C (insert x M) clen s hCk (Finset.insert_subset hxC hMC) hCSM1 hsC hM1xs hs_tail
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      rw [pmChainCost, if_neg hxC]
      dsimp only
      rw [dif_pos hU, if_neg hxs]
      by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
      · rw [if_pos hbr]
        have heU : tie p (C \ M) hU ∈ C \ M := (htie p (C \ M) hU).1
        obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        have hsC1 : s ∉ insert x (C.erase (tie p (C \ M) hU)) := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hxs h1.symm
          · exact hsC (Finset.mem_of_mem_erase h2)
        exact ih _ _ _ s hc1 hm1 hcsm1 hsC1 hM1xs hs_tail
      · rw [if_neg hbr]
        have hsum0 : ∑ e ∈ C \ M, pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
            (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s xs = 0 := by
          apply Finset.sum_eq_zero
          intro e heU
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          have hsC1 : s ∉ insert x (C.erase e) := by
            intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hxs h1.symm
            · exact hsC (Finset.mem_of_mem_erase h2)
          exact ih _ _ _ s hc1 hm1 hcsm1 hsC1 hM1xs hs_tail
        rw [hsum0, mul_zero]

theorem pmChainCost_postSwitch_le {α : Type} [DecidableEq α] {k : ℕ}
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (s : α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → s ∉ C → (M ∪ xs.toFinset).card ≤ k →
      θ < ((clen s + 1 : ℕ) : ℝ) → s ∈ xs →
      pmChainCost θ p tie S C M clen s xs ≤
        harmonicNum (((C \ M).filter (fun y => y ∈ xs ∧ xs.idxOf s < xs.idxOf y)).card + 1) := by
  intro xs
  induction xs with
  | nil => intro C M clen s _ _ _ _ _ _ hs; simp at hs
  | cons x xs ih =>
    intro C M clen s hCk hMC hCSM hsC hMxs hsw hs_mem
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    by_cases hxs : x = s
    · subst hxs
      have hxC : x ∉ C := hsC
      have hxM : x ∉ M := fun h => hxC (hMC h)
      have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hnotle : ¬ (((clen x + 1 : ℕ) : ℝ) ≤ θ) := not_le.mpr hsw
      rw [pmChainCost, if_neg hxC]
      dsimp only
      rw [dif_pos hU, if_pos rfl, if_neg hnotle]
      set U := C \ M
      set A := U.filter (fun y => y ∈ xs)
      have hS_eq : U.filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf x < (x :: xs).idxOf y) = A := by
        ext y
        simp only [Finset.mem_filter, A]
        constructor
        · rintro ⟨hyU, hy_mem, _⟩
          have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
          exact ⟨hyU, (List.mem_cons.mp hy_mem).resolve_left hyx⟩
        · rintro ⟨hyU, hyxs⟩
          have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
          refine ⟨hyU, List.mem_cons_of_mem x hyxs, ?_⟩
          rw [List.idxOf_cons_eq xs rfl, List.idxOf_cons_ne xs hyx.symm]; omega
      rw [hS_eq]
      have hU_ge : A.card + 1 ≤ U.card := by
        have hMA_sub : M ∪ A ⊆ (M ∪ (x :: xs).toFinset).erase x := by
          intro y hy
          rcases Finset.mem_union.mp hy with hyM | hyA
          · exact Finset.mem_erase.mpr ⟨fun h => hxM (h ▸ hyM), Finset.mem_union_left _ hyM⟩
          · rcases Finset.mem_filter.mp hyA with ⟨hyU, hyxs⟩
            have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
            exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem x hyxs))⟩
        have hx_in : x ∈ M ∪ (x :: xs).toFinset :=
          Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
        have hdisj_MA : Disjoint M A :=
          Disjoint.mono_right (Finset.filter_subset _ U) Finset.disjoint_sdiff
        have hpos : 1 ≤ (M ∪ (x :: xs).toFinset).card := Finset.one_le_card.mpr ⟨x, hx_in⟩
        have hcard_MA : M.card + A.card ≤ k - 1 := by
          have h1 := Finset.card_le_card hMA_sub
          rw [Finset.card_union_of_disjoint hdisj_MA, Finset.card_erase_of_mem hx_in] at h1
          omega
        have hcard_MU : M.card + U.card = k := by
          rw [Finset.card_sdiff_of_subset hMC, hCk]
          have := Finset.card_le_card hMC; omega
        omega
      have hsum_U_eq_A : ∑ e ∈ U, pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
            (Function.update clen e (clen x + 1)) e xs =
          ∑ e ∈ A, pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
            (Function.update clen e (clen x + 1)) e xs := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ U)
        intro e heU heA
        have he_nxs : e ∉ xs := fun h => heA (Finset.mem_filter.mpr ⟨heU, h⟩)
        obtain ⟨hc1, hm1, hcsm1, _, _, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        exact pmChainCost_zero_of_notMem θ p tie htie S xs _ _ _ e hc1 hm1 hcsm1 heC1 hM1xs he_nxs
      have hsum_le : ∑ e ∈ A, pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
            (Function.update clen e (clen x + 1)) e xs ≤
          ∑ e ∈ A, harmonicNum ((A.filter (fun y => xs.idxOf e < xs.idxOf y)).card + 1) := by
        apply Finset.sum_le_sum
        intro e heA
        rcases Finset.mem_filter.mp heA with ⟨heU, hexs⟩
        obtain ⟨hc1, hm1, hcsm1, hsdiff1, _, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        have hsw1 : θ < ((Function.update clen e (clen x + 1) e + 1 : ℕ) : ℝ) := by
          rw [Function.update_self]
          have : ((clen x + 1 : ℕ) : ℝ) < ((clen x + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith
        have hih := ih _ _ _ e hc1 hm1 hcsm1 heC1 hM1xs hsw1 hexs
        have hfilt_eq : (insert x (C.erase e) \ insert x M).filter (fun y => y ∈ xs ∧ xs.idxOf e < xs.idxOf y) =
            A.filter (fun y => xs.idxOf e < xs.idxOf y) := by
          rw [hsdiff1]
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase, A, U]
          constructor
          · rintro ⟨⟨_, hyU⟩, hyxs, hlt⟩; exact ⟨⟨hyU, hyxs⟩, hlt⟩
          · rintro ⟨⟨hyU, hyxs⟩, hlt⟩
            have hye : y ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
            exact ⟨⟨hye, hyU⟩, hyxs, hlt⟩
        rw [hfilt_eq] at hih
        exact hih
      have hinj : ∀ a ∈ A, ∀ b ∈ A, xs.idxOf a = xs.idxOf b → a = b := by
        intro a ha b hb heq
        have hal := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp ha).2
        have hbl := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hb).2
        have h1 : xs[xs.idxOf a]'hal = a := List.getElem_idxOf hal
        have h2 : xs[xs.idxOf b]'hbl = b := List.getElem_idxOf hbl
        rw [← h1, ← h2]; congr 1
      have hrank := sum_harmonic_rank A.card A (fun y => xs.idxOf y) rfl hinj
      have hsum_id := harmonicNum_sum_id A.card
      have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
        have : 1 ≤ U.card := by omega
        exact_mod_cast this
      have hA1_pos : (0 : ℝ) < ((A.card + 1 : ℕ) : ℝ) := by positivity
      have hinv_le : (U.card : ℝ)⁻¹ ≤ (((A.card + 1 : ℕ) : ℝ))⁻¹ :=
        inv_anti₀ hA1_pos (by exact_mod_cast hU_ge)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range A.card, harmonicNum (j + 1) :=
        Finset.sum_nonneg (fun j _ => le_trans (by norm_num) (harmonicNum_ge_one (by omega)))
      calc 1 + (U.card : ℝ)⁻¹ * ∑ e ∈ U, pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (clen x + 1)) e xs
          = 1 + (U.card : ℝ)⁻¹ * ∑ e ∈ A, pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (clen x + 1)) e xs := by rw [hsum_U_eq_A]
        _ ≤ 1 + (U.card : ℝ)⁻¹ * ∑ j ∈ Finset.range A.card, harmonicNum (j + 1) := by
            have := mul_le_mul_of_nonneg_left (le_trans hsum_le (le_of_eq hrank)) (inv_nonneg.mpr (le_of_lt hU_pos))
            linarith
        _ ≤ 1 + (((A.card + 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range A.card, harmonicNum (j + 1) := by
            have := mul_le_mul_of_nonneg_right hinv_le hsum_nn
            linarith
        _ = harmonicNum (A.card + 1) := by
            rw [hsum_id]
            have hne : ((A.card + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hA1_pos
            push_cast; field_simp [hne]; ring
    · have hs_tail : s ∈ xs := (List.mem_cons.mp hs_mem).resolve_left (Ne.symm hxs)
      by_cases hxC : x ∈ C
      · rw [pmChainCost, if_pos hxC]
        have hCSM1 : C ⊆ S ∪ insert x M :=
          Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
        have hih := ih C (insert x M) clen s hCk (Finset.insert_subset hxC hMC) hCSM1 hsC hM1xs hsw hs_tail
        have hsub : (C \ insert x M).filter (fun y => y ∈ xs ∧ xs.idxOf s < xs.idxOf y) ⊆
            (C \ M).filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf s < (x :: xs).idxOf y) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
          rcases hy with ⟨⟨hyC, hny⟩, hyxs, hlt⟩
          refine ⟨⟨hyC, fun h => hny (Or.inr h)⟩, List.mem_cons_of_mem x hyxs, ?_⟩
          rw [List.idxOf_cons_ne xs hxs, List.idxOf_cons_ne xs (fun h => hny (Or.inl h.symm))]; omega
        exact le_trans hih (harmonicNum_mono (Nat.add_le_add_right (Finset.card_le_card hsub) 1))
      · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
        rw [pmChainCost, if_neg hxC]
        dsimp only
        rw [dif_pos hU, if_neg hxs]
        set B := harmonicNum (((C \ M).filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf s < (x :: xs).idxOf y)).card + 1)
        have hstep : ∀ e ∈ C \ M,
            pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s xs ≤ B := by
          intro e heU
          obtain ⟨hc1, hm1, hcsm1, hsdiff1, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          have hes : s ≠ e := fun h => hsC (h ▸ (Finset.mem_sdiff.mp heU).1)
          have hsC1 : s ∉ insert x (C.erase e) := by
            intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hxs h1.symm
            · exact hsC (Finset.mem_of_mem_erase h2)
          have hsw1 : θ < ((Function.update clen e (if x ∉ S then 1 else clen x + 1) s + 1 : ℕ) : ℝ) := by
            rwa [Function.update_of_ne hes]
          have hih := ih _ _ _ s hc1 hm1 hcsm1 hsC1 hM1xs hsw1 hs_tail
          have hsub : (insert x (C.erase e) \ insert x M).filter (fun y => y ∈ xs ∧ xs.idxOf s < xs.idxOf y) ⊆
              (C \ M).filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf s < (x :: xs).idxOf y) := by
            rw [hsdiff1]
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_erase] at hy ⊢
            rcases hy with ⟨⟨_, hyU⟩, hyxs, hlt⟩
            have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
            refine ⟨hyU, List.mem_cons_of_mem x hyxs, ?_⟩
            rw [List.idxOf_cons_ne xs hxs, List.idxOf_cons_ne xs hyx.symm]; omega
          exact le_trans hih (harmonicNum_mono (Nat.add_le_add_right (Finset.card_le_card hsub) 1))
        by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
        · rw [if_pos hbr]
          exact hstep _ (htie p (C \ M) hU).1
        · rw [if_neg hbr]
          have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
            have : 0 < (C \ M).card := Finset.card_pos.mpr hU
            exact_mod_cast this
          calc ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                  pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
                    (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s xs
              ≤ ((C \ M).card : ℝ)⁻¹ * ∑ _e ∈ C \ M, B := by
                apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (inv_nonneg.mpr (le_of_lt hUpos))
            _ = B := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hne : ((C \ M).card : ℝ) ≠ 0 := ne_of_gt hUpos
                field_simp [hne]

/-- Exact linear decomposition of pmPhaseExpectedCost into active chains + future clean chains. -/
theorem pmPhaseExpectedCost_decomp {α : Type} [DecidableEq α] {k : ℕ}
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      pmPhaseExpectedCost θ p tie S C M clen xs =
        (∑ s ∈ S \ C, pmChainCost θ p tie S C M clen s xs) +
        (∑ c ∈ (xs.toFinset \ M) \ S, pmCleanChainCost θ p tie S C M clen c xs) := by
  intro xs
  induction xs with
  | nil => intro C M clen _ _ _ _; simp [pmPhaseExpectedCost, pmChainCost, pmCleanChainCost]
  | cons x xs ih =>
    intro C M clen hCk hMC hCSM hMxs
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have hclean_eq : ∀ (hx : x ∈ M ∨ x ∈ S),
        ((x :: xs).toFinset \ M) \ S = (xs.toFinset \ insert x M) \ S := by
      intro hx; ext y
      simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
      constructor
      · rintro ⟨⟨rfl | hy, hyM⟩, hyS⟩
        · rcases hx with h | h; exact absurd h hyM; exact absurd h hyS
        · refine ⟨⟨hy, ?_⟩, hyS⟩
          rintro (rfl | h); · rcases hx with h | h; exact hyM h; exact hyS h
          · exact hyM h
      · rintro ⟨⟨hy, hny⟩, hyS⟩
        exact ⟨⟨Or.inr hy, fun h => hny (Or.inr h)⟩, hyS⟩
    by_cases hxC : x ∈ C
    · rw [pmPhaseExpectedCost, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      rw [ih C (insert x M) clen hCk (Finset.insert_subset hxC hMC) hCSM1 hM1xs]
      have hxMS : x ∈ M ∨ x ∈ S := (Finset.mem_union.mp (hCSM hxC)).symm
      rw [hclean_eq hxMS]
      congr 1
      · apply Finset.sum_congr rfl; intro s _; rw [pmChainCost, if_pos hxC]
      · apply Finset.sum_congr rfl; intro c _; rw [pmCleanChainCost, if_pos hxC]
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hxM : x ∉ M := fun h => hxC (hMC h)
      have hstep_clean_eq : ∀ (e : α), e ∈ C \ M →
          S \ insert x (C.erase e) = insert e ((S \ C).erase x) := by
        intro e heU
        obtain ⟨_, _, _, _, heS, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyS, hny⟩
          by_cases hye : y = e
          · exact Or.inl hye
          · refine Or.inr ⟨fun h => hny (Or.inl h), hyS, fun hyC => hny (Or.inr ⟨hye, hyC⟩)⟩
        · rintro (rfl | ⟨hyx, hyS, hyC⟩)
          · refine ⟨heS, ?_⟩
            rintro (h | ⟨hne, _⟩)
            · exact hxC (h ▸ (Finset.mem_sdiff.mp heU).1)
            · exact hne rfl
          · refine ⟨hyS, ?_⟩
            rintro (h | ⟨_, h⟩); exact hyx h; exact hyC h
      by_cases hxS : x ∈ S
      · -- x is STALE: x ∈ S \ C
        have hxSC : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
        have hcleq : ((x :: xs).toFinset \ M) \ S = (xs.toFinset \ insert x M) \ S :=
          hclean_eq (Or.inr hxS)
        have hne_c : ∀ c ∈ (xs.toFinset \ insert x M) \ S, x ≠ c := by
          intro c hc hEq; subst hEq; exact (Finset.mem_sdiff.mp hc).2 hxS
        have hper_e : ∀ e ∈ C \ M,
            1 + ((∑ s ∈ S \ insert x (C.erase e),
                    pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) s xs) +
                 (∑ c ∈ (xs.toFinset \ insert x M) \ S,
                    pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) c xs)) =
            (1 + pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) e xs) +
            (∑ s ∈ (S \ C).erase x,
                pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) s xs) +
            (∑ c ∈ (xs.toFinset \ insert x M) \ S,
                pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) c xs) := by
          intro e heU
          rw [hstep_clean_eq e heU]
          have he_not : e ∉ (S \ C).erase x := by
            intro h; exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (Finset.mem_sdiff.mp heU).1
          rw [Finset.sum_insert he_not]; ring
        rw [pmPhaseExpectedCost, if_neg hxC]
        dsimp only
        rw [dif_pos hU]
        simp only [hxS, not_true_eq_false, false_or, ↓reduceIte]
        rw [hcleq, ← Finset.add_sum_erase (S \ C) _ hxSC]
        by_cases hbr : ((clen x + 1 : ℕ) : ℝ) ≤ θ
        · rw [if_pos hbr]
          set e := tie p (C \ M) hU
          have heU : e ∈ C \ M := (htie p (C \ M) hU).1
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          rw [ih _ _ _ hc1 hm1 hcsm1 hM1xs, hper_e e heU]
          have h1 : pmChainCost θ p tie S C M clen x (x :: xs) =
              1 + pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) e xs := by
            rw [pmChainCost, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos rfl, if_pos hbr]
          have h2 : ∑ s ∈ (S \ C).erase x, pmChainCost θ p tie S C M clen s (x :: xs) =
              ∑ s ∈ (S \ C).erase x,
                pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) s xs := by
            apply Finset.sum_congr rfl; intro s hs
            have hxs' : x ≠ s := (Finset.mem_erase.mp hs).1.symm
            rw [pmChainCost, if_neg hxC]; dsimp only
            rw [dif_pos hU, if_neg hxs']
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]; rfl
          have h3 : ∑ c ∈ (xs.toFinset \ insert x M) \ S, pmCleanChainCost θ p tie S C M clen c (x :: xs) =
              ∑ c ∈ (xs.toFinset \ insert x M) \ S,
                pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) c xs := by
            apply Finset.sum_congr rfl; intro c hc
            rw [pmCleanChainCost, if_neg hxC]; dsimp only
            rw [dif_pos hU, if_neg (hne_c c hc)]
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]; rfl
          rw [h1, h2, h3]
        · rw [if_neg hbr]
          have hih_e : ∀ e ∈ C \ M,
              pmPhaseExpectedCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) xs =
              pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) e xs +
              (∑ s ∈ (S \ C).erase x,
                pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) s xs) +
              (∑ c ∈ (xs.toFinset \ insert x M) \ S,
                pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) c xs) := by
            intro e heU
            obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
            have h0 := ih (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) hc1 hm1 hcsm1 hM1xs
            have hpe := hper_e e heU
            linarith
          rw [Finset.sum_congr rfl hih_e, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_comm (s := C \ M) (t := (S \ C).erase x),
            Finset.sum_comm (s := C \ M) (t := (xs.toFinset \ insert x M) \ S)]
          have h1 : pmChainCost θ p tie S C M clen x (x :: xs) =
              1 + ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) e xs := by
            rw [pmChainCost, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos rfl, if_neg hbr]
          have h2 : ∑ s ∈ (S \ C).erase x, pmChainCost θ p tie S C M clen s (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ s ∈ (S \ C).erase x, ∑ e ∈ C \ M,
                pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) s xs := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s hs
            have hxs' : x ≠ s := (Finset.mem_erase.mp hs).1.symm
            rw [pmChainCost, if_neg hxC]; dsimp only
            rw [dif_pos hU, if_neg hxs']
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]
          have h3 : ∑ c ∈ (xs.toFinset \ insert x M) \ S, pmCleanChainCost θ p tie S C M clen c (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ c ∈ (xs.toFinset \ insert x M) \ S, ∑ e ∈ C \ M,
                pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e (clen x + 1)) c xs := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c hc
            rw [pmCleanChainCost, if_neg hxC]; dsimp only
            rw [dif_pos hU, if_neg (hne_c c hc)]
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]
          rw [h1, h2, h3]; ring
      · -- x is CLEAN: x ∉ S
        have hx_in : x ∈ ((x :: xs).toFinset \ M) \ S := by simp [hxM, hxS]
        have hcleq : (((x :: xs).toFinset \ M) \ S).erase x = (xs.toFinset \ insert x M) \ S := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
          constructor
          · rintro ⟨hyx, ⟨rfl | hy, hyM⟩, hyS⟩
            · exact absurd rfl hyx
            · exact ⟨⟨hy, by rintro (h | h); exact hyx h; exact hyM h⟩, hyS⟩
          · rintro ⟨⟨hy, hny⟩, hyS⟩
            exact ⟨fun h => hny (Or.inl h), ⟨Or.inr hy, fun h => hny (Or.inr h)⟩, hyS⟩
        set e := tie p (C \ M) hU
        have heU : e ∈ C \ M := (htie p (C \ M) hU).1
        obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        rw [pmPhaseExpectedCost, if_neg hxC]
        dsimp only
        rw [dif_pos hU]
        simp only [hxS, not_false_eq_true, true_or, ↓reduceIte]
        rw [ih _ _ _ hc1 hm1 hcsm1 hM1xs]
        rw [hstep_clean_eq e heU]
        have hx_nSC : x ∉ S \ C := fun h => hxS (Finset.mem_sdiff.mp h).1
        rw [Finset.erase_eq_of_notMem hx_nSC]
        have he_nSC : e ∉ S \ C := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp heU).1
        rw [Finset.sum_insert he_nSC, ← Finset.add_sum_erase (((x :: xs).toFinset \ M) \ S) _ hx_in, hcleq]
        have h1 : pmCleanChainCost θ p tie S C M clen x (x :: xs) =
            1 + pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e 1) e xs := by
          rw [pmCleanChainCost, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos rfl]
        have h2 : ∑ s ∈ S \ C, pmChainCost θ p tie S C M clen s (x :: xs) =
            ∑ s ∈ S \ C, pmChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e 1) s xs := by
          apply Finset.sum_congr rfl; intro s hs
          have hxs' : x ≠ s := fun h => hxS (h ▸ (Finset.mem_sdiff.mp hs).1)
          rw [pmChainCost, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxs']
          simp only [hxS, not_false_eq_true, true_or, ↓reduceIte]; rfl
        have h3 : ∑ c ∈ (xs.toFinset \ insert x M) \ S, pmCleanChainCost θ p tie S C M clen c (x :: xs) =
            ∑ c ∈ (xs.toFinset \ insert x M) \ S,
              pmCleanChainCost θ p tie S (insert x (C.erase e)) (insert x M) (Function.update clen e 1) c xs := by
          apply Finset.sum_congr rfl; intro c hc
          have hxc : x ≠ c := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2 (h ▸ Finset.mem_insert_self _ _)
          rw [pmCleanChainCost, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxc]
          simp only [hxS, not_false_eq_true, true_or, ↓reduceIte]; rfl
        rw [h1, h2, h3]; ring

/-- Exact linear decomposition of pmPhaseExpectedF into active chains + future clean chains. -/
theorem pmPhaseExpectedF_decomp {α : Type} [DecidableEq α] {k : ℕ}
    (F : ℝ → ℝ) (err : α → ℝ)
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (hist : α → List α) (sw : α → Bool),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      pmPhaseExpectedF F err θ p tie S C M clen hist sw xs =
        (∑ s ∈ S \ C, pmChainExpectedF F err θ p tie S C M clen s (hist s) (sw s) xs) +
        (∑ c ∈ (xs.toFinset \ M) \ S, pmCleanChainExpectedF F err θ p tie S C M clen c xs) := by
  intro xs
  induction xs with
  | nil =>
    intro C M clen hist sw _ _ _ _
    simp [pmPhaseExpectedF, pmChainExpectedF, pmCleanChainExpectedF]
  | cons x xs ih =>
    intro C M clen hist sw hCk hMC hCSM hMxs
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have hclean_eq : ∀ (hx : x ∈ M ∨ x ∈ S),
        ((x :: xs).toFinset \ M) \ S = (xs.toFinset \ insert x M) \ S := by
      intro hx; ext y
      simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
      constructor
      · rintro ⟨⟨rfl | hy, hyM⟩, hyS⟩
        · rcases hx with h | h; exact absurd h hyM; exact absurd h hyS
        · refine ⟨⟨hy, ?_⟩, hyS⟩
          rintro (rfl | h); · rcases hx with h | h; exact hyM h; exact hyS h
          · exact hyM h
      · rintro ⟨⟨hy, hny⟩, hyS⟩
        exact ⟨⟨Or.inr hy, fun h => hny (Or.inr h)⟩, hyS⟩
    by_cases hxC : x ∈ C
    · rw [pmPhaseExpectedF, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      rw [ih C (insert x M) clen hist sw hCk (Finset.insert_subset hxC hMC) hCSM1 hM1xs]
      have hxMS : x ∈ M ∨ x ∈ S := (Finset.mem_union.mp (hCSM hxC)).symm
      rw [hclean_eq hxMS]
      congr 1
      · apply Finset.sum_congr rfl; intro s _; rw [pmChainExpectedF, if_pos hxC]
      · apply Finset.sum_congr rfl; intro c _; rw [pmCleanChainExpectedF, if_pos hxC]
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hxM : x ∉ M := fun h => hxC (hMC h)
      have hstep_SC : ∀ e ∈ C \ M, S \ insert x (C.erase e) = insert e ((S \ C).erase x) := by
        intro e heU
        obtain ⟨_, _, _, _, heS, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyS, hny⟩
          by_cases hye : y = e
          · exact Or.inl hye
          · exact Or.inr ⟨fun h => hny (Or.inl h), hyS, fun hyC => hny (Or.inr ⟨hye, hyC⟩)⟩
        · rintro (rfl | ⟨hyx, hyS, hyC⟩)
          · exact ⟨heS, by rintro (h | ⟨hne, _⟩); exact hxC (h ▸ (Finset.mem_sdiff.mp heU).1); exact hne rfl⟩
          · exact ⟨hyS, by rintro (h | ⟨_, h⟩); exact hyx h; exact hyC h⟩
      by_cases hxS : x ∈ S
      · have hxSC : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
        have hcleq : ((x :: xs).toFinset \ M) \ S = (xs.toFinset \ insert x M) \ S :=
          hclean_eq (Or.inr hxS)
        have hne_c : ∀ c ∈ (xs.toFinset \ insert x M) \ S, x ≠ c := by
          intro c hc hEq; subst hEq; exact (Finset.mem_sdiff.mp hc).2 hxS
        rw [pmPhaseExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU]
        simp only [hxS, not_true_eq_false, false_or, ↓reduceIte]
        rw [hcleq, ← Finset.add_sum_erase (S \ C) _ hxSC]
        by_cases hbr : ((clen x + 1 : ℕ) : ℝ) ≤ θ
        · rw [if_pos hbr]
          set e := tie p (C \ M) hU
          have heU : e ∈ C \ M := (htie p (C \ M) hU).1
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          rw [ih _ _ _ _ _ hc1 hm1 hcsm1 hM1xs, hstep_SC e heU]
          have he_not : e ∉ (S \ C).erase x := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (Finset.mem_sdiff.mp heU).1
          rw [Finset.sum_insert he_not, Function.update_self, Function.update_self]
          have h1 : pmChainExpectedF F err θ p tie S C M clen x (hist x) (sw x) (x :: xs) =
              pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e (clen x + 1)) e (if sw x then hist x else hist x ++ [e]) (sw x) xs := by
            rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos rfl, if_pos hbr]
          have h2 : ∑ s ∈ (S \ C).erase x, pmChainExpectedF F err θ p tie S C M clen s (hist s) (sw s) (x :: xs) =
              ∑ s ∈ (S \ C).erase x,
                pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) s
                  (Function.update hist e (if sw x then hist x else hist x ++ [e]) s)
                  (Function.update sw e (sw x) s) xs := by
            apply Finset.sum_congr rfl; intro s hs
            have hxs' : x ≠ s := (Finset.mem_erase.mp hs).1.symm
            have hse : s ≠ e := fun h => he_not (h ▸ hs)
            rw [Function.update_of_ne hse, Function.update_of_ne hse]
            rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxs']
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]; rfl
          have h3 : ∑ c ∈ (xs.toFinset \ insert x M) \ S, pmCleanChainExpectedF F err θ p tie S C M clen c (x :: xs) =
              ∑ c ∈ (xs.toFinset \ insert x M) \ S,
                pmCleanChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) c xs := by
            apply Finset.sum_congr rfl; intro c hc
            rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg (hne_c c hc)]
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]; rfl
          rw [h1, h2, h3]
        · rw [if_neg hbr]
          have hih_e : ∀ e ∈ C \ M,
              pmPhaseExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e (clen x + 1)) (Function.update hist e (hist x))
                (Function.update sw e true) xs =
              pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e (clen x + 1)) e (hist x) true xs +
              (∑ s ∈ (S \ C).erase x,
                pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) s (hist s) (sw s) xs) +
              (∑ c ∈ (xs.toFinset \ insert x M) \ S,
                pmCleanChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) c xs) := by
            intro e heU
            obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
            rw [ih _ _ _ _ _ hc1 hm1 hcsm1 hM1xs, hstep_SC e heU]
            have he_not : e ∉ (S \ C).erase x := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (Finset.mem_sdiff.mp heU).1
            rw [Finset.sum_insert he_not, Function.update_self, Function.update_self]
            have hcongr : ∑ s ∈ (S \ C).erase x,
                pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) s (Function.update hist e (hist x) s)
                  (Function.update sw e true s) xs =
                ∑ s ∈ (S \ C).erase x,
                pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) s (hist s) (sw s) xs := by
              apply Finset.sum_congr rfl; intro s hs
              have hse : s ≠ e := fun h => he_not (h ▸ hs)
              rw [Function.update_of_ne hse, Function.update_of_ne hse]
            rw [hcongr]
          rw [Finset.sum_congr rfl hih_e, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_comm (s := C \ M) (t := (S \ C).erase x),
            Finset.sum_comm (s := C \ M) (t := (xs.toFinset \ insert x M) \ S)]
          have h1 : pmChainExpectedF F err θ p tie S C M clen x (hist x) (sw x) (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) e (hist x) true xs := by
            rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos rfl, if_neg hbr]
          have h2 : ∑ s ∈ (S \ C).erase x, pmChainExpectedF F err θ p tie S C M clen s (hist s) (sw s) (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ s ∈ (S \ C).erase x, ∑ e ∈ C \ M,
                pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) s (hist s) (sw s) xs := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s hs
            have hxs' : x ≠ s := (Finset.mem_erase.mp hs).1.symm
            rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxs']
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]
          have h3 : ∑ c ∈ (xs.toFinset \ insert x M) \ S, pmCleanChainExpectedF F err θ p tie S C M clen c (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ c ∈ (xs.toFinset \ insert x M) \ S, ∑ e ∈ C \ M,
                pmCleanChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) c xs := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c hc
            rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg (hne_c c hc)]
            simp only [hxS, not_true_eq_false, false_or, hbr, ↓reduceIte]
          rw [h1, h2, h3]; ring
      · have hx_in : x ∈ ((x :: xs).toFinset \ M) \ S := by simp [hxM, hxS]
        have hcleq : (((x :: xs).toFinset \ M) \ S).erase x = (xs.toFinset \ insert x M) \ S := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
          constructor
          · rintro ⟨hyx, ⟨rfl | hy, hyM⟩, hyS⟩
            · exact absurd rfl hyx
            · exact ⟨⟨hy, by rintro (h | h); exact hyx h; exact hyM h⟩, hyS⟩
          · rintro ⟨⟨hy, hny⟩, hyS⟩
            exact ⟨fun h => hny (Or.inl h), ⟨Or.inr hy, fun h => hny (Or.inr h)⟩, hyS⟩
        set e := tie p (C \ M) hU
        have heU : e ∈ C \ M := (htie p (C \ M) hU).1
        obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        rw [pmPhaseExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU]
        simp only [hxS, not_false_eq_true, true_or, ↓reduceIte]
        rw [ih _ _ _ _ _ hc1 hm1 hcsm1 hM1xs, hstep_SC e heU]
        have hx_nSC : x ∉ S \ C := fun h => hxS (Finset.mem_sdiff.mp h).1
        rw [Finset.erase_eq_of_notMem hx_nSC]
        have he_nSC : e ∉ S \ C := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp heU).1
        rw [Finset.sum_insert he_nSC, Function.update_self, Function.update_self,
          ← Finset.add_sum_erase (((x :: xs).toFinset \ M) \ S) _ hx_in, hcleq]
        have h1 : pmCleanChainExpectedF F err θ p tie S C M clen x (x :: xs) =
            pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e 1) e [e] false xs := by
          rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos rfl]
        have h2 : ∑ s ∈ S \ C, pmChainExpectedF F err θ p tie S C M clen s (hist s) (sw s) (x :: xs) =
            ∑ s ∈ S \ C, pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e 1) s (Function.update hist e [e] s) (Function.update sw e false s) xs := by
          apply Finset.sum_congr rfl; intro s hs
          have hxs' : x ≠ s := fun h => hxS (h ▸ (Finset.mem_sdiff.mp hs).1)
          have hse : s ≠ e := fun h => he_nSC (h ▸ hs)
          rw [Function.update_of_ne hse, Function.update_of_ne hse]
          rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxs']
          simp only [hxS, not_false_eq_true, true_or, ↓reduceIte]; rfl
        have h3 : ∑ c ∈ (xs.toFinset \ insert x M) \ S, pmCleanChainExpectedF F err θ p tie S C M clen c (x :: xs) =
            ∑ c ∈ (xs.toFinset \ insert x M) \ S,
              pmCleanChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e 1) c xs := by
          apply Finset.sum_congr rfl; intro c hc
          have hxc : x ≠ c := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2 (h ▸ Finset.mem_insert_self _ _)
          rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxc]
          simp only [hxS, not_false_eq_true, true_or, ↓reduceIte]; rfl
        rw [h1, h2, h3]; ring

/-- Weighted Jensen's inequality for a concave non-decreasing function on [0, ∞). -/
theorem jensen_concave_weighted {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    {w x : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (hx : ∀ i ∈ I, 0 ≤ x i)
    {B : ℝ} (hW : 0 < ∑ i ∈ I, w i) (hsum : ∑ i ∈ I, w i * x i ≤ B) :
    ∑ i ∈ I, w i * F (x i) ≤ (∑ i ∈ I, w i) * F (B / (∑ i ∈ I, w i)) := by
  set W := ∑ i ∈ I, w i
  have hW_ne : W ≠ 0 := ne_of_gt hW
  have hW_nn : 0 ≤ W := le_of_lt hW
  have hj := hconc.le_map_sum (t := I) (w := fun i => w i / W) (p := x)
    (fun i hi => div_nonneg (hw i hi) hW_nn)
    (by rw [← Finset.sum_div, div_self hW_ne])
    (fun i hi => hx i hi)
  have hdiv_eq : ∑ i ∈ I, (w i / W) • F (x i) = (∑ i ∈ I, w i * F (x i)) / W := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    simp only [smul_eq_mul]; ring
  have harg_eq : ∑ i ∈ I, (w i / W) • x i = (∑ i ∈ I, w i * x i) / W := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    simp only [smul_eq_mul]; ring
  rw [hdiv_eq, harg_eq] at hj
  have hsum_nn : 0 ≤ ∑ i ∈ I, w i * x i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hx i hi))
  have harg_le : (∑ i ∈ I, w i * x i) / W ≤ B / W :=
    div_le_div_of_nonneg_right hsum hW_nn
  have hF_le : F ((∑ i ∈ I, w i * x i) / W) ≤ F (B / W) :=
    hmono (div_nonneg hsum_nn hW_nn) (div_nonneg (le_trans hsum_nn hsum) hW_nn) harg_le
  have hle : (∑ i ∈ I, w i * F (x i)) / W ≤ F (B / W) := le_trans hj hF_le
  exact (div_le_iff₀ hW).mp hle |>.trans_eq (mul_comm _ _)

/-- Uniform Jensen's inequality over a nonempty Finset. -/
theorem jensen_concave_finset {α : Type*} [DecidableEq α] {A : Finset α}
    {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    {x : α → ℝ} (hAne : A.Nonempty) (hx : ∀ a ∈ A, 0 ≤ x a)
    {B : ℝ} (hsum : ∑ a ∈ A, x a ≤ B) :
    ∑ a ∈ A, F (x a) ≤ (A.card : ℝ) * F (B / (A.card : ℝ)) := by
  have hW : (0 : ℝ) < ∑ _a ∈ A, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_pos.mpr hAne
  have hj := jensen_concave_weighted hconc hmono (I := A) (w := fun _ => (1 : ℝ)) (x := x)
    (fun _ _ => zero_le_one) hx hW (by simpa using hsum)
  simpa [Finset.sum_const, nsmul_eq_mul] using hj

/-- Invariant on ghost chain histories ensuring pairwise disjointness of chain error sets. -/
def ValidHistState {α : Type} [DecidableEq α] (S C M : Finset α)
    (hist : α → List α) (sw : α → Bool) : Prop :=
  (∀ s ∈ S \ C, (if sw s then hist s ++ [s] else hist s).Nodup) ∧
  (∀ s ∈ S \ C, ∀ z ∈ (if sw s then hist s ++ [s] else hist s), z ∈ S \ (C \ M)) ∧
  (∀ s₁ ∈ S \ C, ∀ s₂ ∈ S \ C, s₁ ≠ s₂ → ∀ z,
    z ∈ (if sw s₁ then hist s₁ ++ [s₁] else hist s₁) →
    z ∉ (if sw s₂ then hist s₂ ++ [s₂] else hist s₂)) ∧
  (∀ s ∈ S \ C, sw s = true → ∀ z ∈ hist s, z ∈ M) ∧
  (∀ s ∈ S \ C, sw s = false → ∀ z ∈ hist s, z ∈ M ∨ z = s)

theorem validHistState_step_hit {α : Type} [DecidableEq α]
    {S C M : Finset α} {hist : α → List α} {sw : α → Bool} {x : α}
    (hv : ValidHistState S C M hist sw) :
    ValidHistState S C (insert x M) hist sw := by
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, ?_, h3, ?_, ?_⟩
  · intro s hs z hz
    rcases Finset.mem_sdiff.mp (h2 s hs z hz) with ⟨hzS, hnz⟩
    exact Finset.mem_sdiff.mpr ⟨hzS, fun h => hnz (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp h).1, fun hm => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hm)⟩)⟩
  · intro s hs hsw z hz; exact Finset.mem_insert_of_mem (h4 s hs hsw z hz)
  · intro s hs hsw z hz
    rcases h5 s hs hsw z hz with hm | rfl
    · exact Or.inl (Finset.mem_insert_of_mem hm)
    · exact Or.inr rfl

theorem validHistState_step_evict {α : Type} [DecidableEq α] {k : ℕ}
    {S C M : Finset α} {hist : α → List α} {sw : α → Bool} {x e : α}
    (hCk : C.card = k) (hMC : M ⊆ C) (hCSM : C ⊆ S ∪ M) (hxC : x ∉ C) (heU : e ∈ C \ M)
    (hv : ValidHistState S C M hist sw)
    (hnew_list : List α) (hnew_sw : Bool)
    (hcase :
      (x ∉ S ∧ hnew_list = [e] ∧ hnew_sw = false) ∨
      (x ∈ S ∧ sw x = false ∧ hnew_list = hist x ++ [e] ∧ hnew_sw = false) ∨
      (x ∈ S ∧ hnew_list = hist x ∧ hnew_sw = true)) :
    ValidHistState S (insert x (C.erase e)) (insert x M)
      (Function.update hist e hnew_list) (Function.update sw e hnew_sw) := by
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨_, _, _, hsdiff, heS, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
  have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
  have he_nSC : e ∉ S \ C := fun h => (Finset.mem_sdiff.mp h).2 heC
  have he_nseq : ∀ s ∈ S \ C, e ∉ (if sw s then hist s ++ [s] else hist s) :=
    fun s hs hemem => (Finset.mem_sdiff.mp (h2 s hs e hemem)).2 heU
  have hSC1 : S \ insert x (C.erase e) = insert e ((S \ C).erase x) := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hyS, hny⟩
      by_cases hye : y = e
      · exact Or.inl hye
      · exact Or.inr ⟨fun h => hny (Or.inl h), hyS, fun hyC => hny (Or.inr ⟨hye, hyC⟩)⟩
    · rintro (rfl | ⟨hyx, hyS, hyC⟩)
      · exact ⟨heS, by rintro (h | ⟨hne, _⟩); exact hxC (h ▸ heC); exact hne rfl⟩
      · exact ⟨hyS, by rintro (h | ⟨_, h⟩); exact hyx h; exact hyC h⟩
  have hSdiff_mono : ∀ z, z ∈ S \ (C \ M) → z ∈ S \ (insert x (C.erase e) \ insert x M) := by
    intro z hz
    rw [hsdiff]
    rcases Finset.mem_sdiff.mp hz with ⟨hzS, hnz⟩
    exact Finset.mem_sdiff.mpr ⟨hzS, fun h => hnz (Finset.mem_of_mem_erase h)⟩
  have he_in_Sdiff : e ∈ S \ (insert x (C.erase e) \ insert x M) := by
    rw [hsdiff]; exact Finset.mem_sdiff.mpr ⟨heS, Finset.notMem_erase _ _⟩
  have hnew_seq_sub : ∀ z ∈ (if hnew_sw then hnew_list ++ [e] else hnew_list),
      z = e ∨ (∃ hxS : x ∈ S, z ∈ (if sw x then hist x ++ [x] else hist x)) := by
    intro z hz
    rcases hcase with ⟨_, rfl, rfl⟩ | ⟨hxS, hswx, rfl, rfl⟩ | ⟨hxS, rfl, rfl⟩
    · simp at hz; exact Or.inl hz
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact Or.inr ⟨hxS, by simp [hswx, hz]⟩
      · exact Or.inl rfl
    · simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact Or.inr ⟨hxS, by cases hswx : sw x <;> simp [hz]⟩
      · exact Or.inl rfl
  have hnew_nodup : (if hnew_sw then hnew_list ++ [e] else hnew_list).Nodup := by
    rcases hcase with ⟨_, rfl, rfl⟩ | ⟨hxS, hswx, rfl, rfl⟩ | ⟨hxS, rfl, rfl⟩
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hxSC : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
      have hnd := h1 x hxSC; simp [hswx] at hnd
      have he_nh : e ∉ hist x := by
        have := he_nseq x hxSC; simp [hswx] at this; exact this
      exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton e, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; intro hEq; exact he_nh (hEq ▸ ha)⟩
    · simp only [↓reduceIte]
      have hxSC : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
      have hnd : (hist x).Nodup := by
        have := h1 x hxSC
        cases hswx : sw x <;> simp [hswx] at this
        · exact this
        · exact (List.nodup_append.mp this).1
      have he_nh : e ∉ hist x := by
        have := he_nseq x hxSC
        cases hswx : sw x <;> simp [hswx] at this
        · exact this
        · exact this.1
      exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton e, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; intro hEq; exact he_nh (hEq ▸ ha)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [hSC1] at hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · simp only [Function.update_self]; exact hnew_nodup
    · have hse : s ≠ e := fun h => he_nSC (h ▸ Finset.mem_of_mem_erase hs')
      simp only [Function.update_of_ne hse]
      exact h1 s (Finset.mem_of_mem_erase hs')
  · intro s hs z hz
    rw [hSC1] at hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · simp only [Function.update_self] at hz
      rcases hnew_seq_sub z hz with rfl | ⟨hxS, hzx⟩
      · exact he_in_Sdiff
      · exact hSdiff_mono z (h2 x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩) z hzx)
    · have hse : s ≠ e := fun h => he_nSC (h ▸ Finset.mem_of_mem_erase hs')
      simp only [Function.update_of_ne hse] at hz
      exact hSdiff_mono z (h2 s (Finset.mem_of_mem_erase hs') z hz)
  · intro s₁ hs₁ s₂ hs₂ hne z hz₁ hz₂
    rw [hSC1] at hs₁ hs₂
    rcases Finset.mem_insert.mp hs₁ with hs₁e | hs₁'
    · subst s₁
      rcases Finset.mem_insert.mp hs₂ with hs₂e | hs₂'
      · subst s₂; exact hne rfl
      · have hs₂e : s₂ ≠ e := fun h => he_nSC (h ▸ Finset.mem_of_mem_erase hs₂')
        have hs₂x : x ≠ s₂ := (Finset.mem_erase.mp hs₂').1.symm
        simp only [Function.update_self] at hz₁
        simp only [Function.update_of_ne hs₂e] at hz₂
        rcases hnew_seq_sub z hz₁ with rfl | ⟨hxS, hzx⟩
        · exact he_nseq s₂ (Finset.mem_of_mem_erase hs₂') hz₂
        · exact h3 x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩) s₂ (Finset.mem_of_mem_erase hs₂') hs₂x z hzx hz₂
    · have hs₁e : s₁ ≠ e := fun h => he_nSC (h ▸ Finset.mem_of_mem_erase hs₁')
      simp only [Function.update_of_ne hs₁e] at hz₁
      rcases Finset.mem_insert.mp hs₂ with hs₂e | hs₂'
      · subst s₂
        have hs₁x : s₁ ≠ x := (Finset.mem_erase.mp hs₁').1
        simp only [Function.update_self] at hz₂
        rcases hnew_seq_sub z hz₂ with rfl | ⟨hxS, hzx⟩
        · exact he_nseq s₁ (Finset.mem_of_mem_erase hs₁') hz₁
        · exact h3 s₁ (Finset.mem_of_mem_erase hs₁') x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩) hs₁x z hz₁ hzx
      · have hs₂e : s₂ ≠ e := fun h => he_nSC (h ▸ Finset.mem_of_mem_erase hs₂')
        simp only [Function.update_of_ne hs₂e] at hz₂
        exact h3 s₁ (Finset.mem_of_mem_erase hs₁') s₂ (Finset.mem_of_mem_erase hs₂') hne z hz₁ hz₂
  · intro s hs hsws z hz
    rw [hSC1] at hs
    rcases Finset.mem_insert.mp hs with hse | hs'
    · subst s
      simp only [Function.update_self] at hsws hz
      rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨hxS, rfl, rfl⟩
      · simp at hsws
      · simp at hsws
      · have hxSC : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
        cases hswx : sw x
        · rcases h5 x hxSC hswx z hz with hm | rfl
          · exact Finset.mem_insert_of_mem hm
          · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h4 x hxSC hswx z hz)
    · have hse : s ≠ e := fun h => he_nSC (h ▸ Finset.mem_of_mem_erase hs')
      simp only [Function.update_of_ne hse] at hsws hz
      exact Finset.mem_insert_of_mem (h4 s (Finset.mem_of_mem_erase hs') hsws z hz)
  · intro s hs hsws z hz
    rw [hSC1] at hs
    rcases Finset.mem_insert.mp hs with hse | hs'
    · subst s
      simp only [Function.update_self] at hsws hz
      rcases hcase with ⟨_, rfl, rfl⟩ | ⟨hxS, hswx, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · simp at hz; exact Or.inr hz
      · simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · rcases h5 x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩) hswx z hz with hm | rfl
          · exact Or.inl (Finset.mem_insert_of_mem hm)
          · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr rfl
      · simp at hsws
    · have hse : s ≠ e := fun h => he_nSC (h ▸ Finset.mem_of_mem_erase hs')
      simp only [Function.update_of_ne hse] at hsws hz
      rcases h5 s (Finset.mem_of_mem_erase hs') hsws z hz with hm | rfl
      · exact Or.inl (Finset.mem_insert_of_mem hm)
      · exact Or.inr rfl

/-- Upper bound on pmPhaseExpectedF by q * F((∑_{z ∈ S} err z) / q) via leaf disjointness + Jensen. -/
theorem pmPhaseExpectedF_le {α : Type} [DecidableEq α] {k : ℕ}
    {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    {err : α → ℝ} (herr : ∀ z, 0 ≤ err z)
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) (hSk : S.card = k) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (hist : α → List α) (sw : α → Bool),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      ValidHistState S C M hist sw →
      let q := ((M ∪ xs.toFinset) \ S).card
      pmPhaseExpectedF F err θ p tie S C M clen hist sw xs ≤
        if q = 0 then 0 else (q : ℝ) * F ((∑ z ∈ S, err z) / (q : ℝ)) := by
  intro xs
  induction xs with
  | nil =>
    intro C M clen hist sw hCk hMC hCSM _ hv
    simp only [pmPhaseExpectedF, List.toFinset_nil, Finset.union_empty]
    have hq_eq : (S \ C).card = (M \ S).card := by
      have hCS_eq_MS : C \ S = M \ S := by
        ext y; simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hyC, hyS⟩
          rcases Finset.mem_union.mp (hCSM hyC) with h | h
          · exact absurd h hyS
          · exact ⟨h, hyS⟩
        · rintro ⟨hyM, hyS⟩; exact ⟨hMC hyM, hyS⟩
      rw [← hCS_eq_MS]
      have h1 := Finset.card_sdiff_add_card_inter S C
      have h2 := Finset.card_sdiff_add_card_inter C S
      rw [Finset.inter_comm C S] at h2
      omega
    rw [← hq_eq]
    split_ifs with hq0
    · rw [Finset.card_eq_zero.mp hq0, Finset.sum_empty]
    · have hne : (S \ C).Nonempty := Finset.card_pos.mp (by omega)
      have hsum_le : ∑ s ∈ S \ C, (((if sw s then hist s ++ [s] else hist s).map err).sum) ≤
          ∑ z ∈ S, err z := by
        have hlist_to_fin : ∀ s ∈ S \ C,
            (((if sw s then hist s ++ [s] else hist s).map err).sum) =
            ∑ z ∈ (if sw s then hist s ++ [s] else hist s).toFinset, err z := by
          intro s hs
          have hnd := hv.1 s hs
          rw [List.sum_toFinset _ hnd]
        rw [Finset.sum_congr rfl hlist_to_fin]
        rw [← Finset.sum_biUnion]
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro z hz
            rcases Finset.mem_biUnion.mp hz with ⟨s, hs, hzs⟩
            exact (Finset.mem_sdiff.mp (hv.2.1 s hs z (List.mem_toFinset.mp hzs))).1
          · intro z _ _; exact herr z
        · intro s₁ hs₁ s₂ hs₂ hne'
          refine Finset.disjoint_left.mpr ?_
          intro z hz₁ hz₂
          exact hv.2.2.1 s₁ hs₁ s₂ hs₂ hne' z (List.mem_toFinset.mp hz₁) (List.mem_toFinset.mp hz₂)
      exact jensen_concave_finset hconc hmono hne
        (fun s _ => List.sum_nonneg (fun r hr => by
          rcases List.mem_map.mp hr with ⟨z, _, rfl⟩; exact herr z))
        hsum_le
  | cons x xs ih =>
    intro C M clen hist sw hCk hMC hCSM hMxs hv
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    dsimp only
    rw [hUnion]
    by_cases hxC : x ∈ C
    · rw [pmPhaseExpectedF, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      exact ih C (insert x M) clen hist sw hCk (Finset.insert_subset hxC hMC) hCSM1 hM1xs
        (validHistState_step_hit hv)
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      rw [pmPhaseExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU]
      by_cases hxS : x ∈ S
      · simp only [hxS, not_true_eq_false, false_or, ↓reduceIte]
        by_cases hbr : ((clen x + 1 : ℕ) : ℝ) ≤ θ
        · rw [if_pos hbr]
          set e := tie p (C \ M) hU
          have heU : e ∈ C \ M := (htie p (C \ M) hU).1
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          have hv1 : ValidHistState S (insert x (C.erase e)) (insert x M)
              (Function.update hist e (if sw x then hist x else hist x ++ [e]))
              (Function.update sw e (sw x)) := by
            apply validHistState_step_evict hCk hMC hCSM hxC heU hv
            by_cases hswx : sw x = true
            · exact Or.inr (Or.inr ⟨hxS, by simp [hswx], hswx⟩)
            · have hswx' : sw x = false := Bool.eq_false_iff.mpr hswx
              exact Or.inr (Or.inl ⟨hxS, hswx', by simp [hswx'], hswx'⟩)
          exact ih _ _ _ _ _ hc1 hm1 hcsm1 hM1xs hv1
        · rw [if_neg hbr]
          set B := if ((insert x M ∪ xs.toFinset) \ S).card = 0 then (0 : ℝ) else
            (((insert x M ∪ xs.toFinset) \ S).card : ℝ) * F ((∑ z ∈ S, err z) / (((insert x M ∪ xs.toFinset) \ S).card : ℝ))
          have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
            have : 0 < (C \ M).card := Finset.card_pos.mpr hU
            exact_mod_cast this
          calc ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                  pmPhaseExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                    (Function.update clen e (clen x + 1)) (Function.update hist e (hist x))
                    (Function.update sw e true) xs
              ≤ ((C \ M).card : ℝ)⁻¹ * ∑ _e ∈ C \ M, B := by
                apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hUpos))
                apply Finset.sum_le_sum; intro e heU
                obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
                have hv1 := validHistState_step_evict hCk hMC hCSM hxC heU hv (hist x) true
                  (Or.inr (Or.inr ⟨hxS, rfl, rfl⟩))
                exact ih _ _ _ _ _ hc1 hm1 hcsm1 hM1xs hv1
            _ = B := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hne : ((C \ M).card : ℝ) ≠ 0 := ne_of_gt hUpos
                field_simp [hne]
      · simp only [hxS, not_false_eq_true, true_or, ↓reduceIte]
        set e := tie p (C \ M) hU
        have heU : e ∈ C \ M := (htie p (C \ M) hU).1
        obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        have hv1 := validHistState_step_evict hCk hMC hCSM hxC heU hv [e] false
          (Or.inl ⟨hxS, rfl, rfl⟩)
        exact ih _ _ _ _ _ hc1 hm1 hcsm1 hM1xs hv1

/-- Concave Jensen on a single chain's expectation: E[F(err_chain)] ≤ F(E[err_chain]). -/
theorem pmChainExpectedF_le_F_expectedErr {α : Type} [DecidableEq α] {k : ℕ}
    {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F)
    {err : α → ℝ} (herr : ∀ z, 0 ≤ err z)
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (s : α) (hist : List α) (sw : Bool),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      0 ≤ pmChainExpectedF id err θ p tie S C M clen s hist sw xs ∧
      pmChainExpectedF F err θ p tie S C M clen s hist sw xs ≤
        F (pmChainExpectedF id err θ p tie S C M clen s hist sw xs) := by
  intro xs
  induction xs with
  | nil =>
    intro C M clen s hist sw _ _ _ _
    simp only [pmChainExpectedF, id_eq]
    exact ⟨List.sum_nonneg (fun r hr => by rcases List.mem_map.mp hr with ⟨z, _, rfl⟩; exact herr z), le_rfl⟩
  | cons x xs ih =>
    intro C M clen s hist sw hCk hMC hCSM hMxs
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    by_cases hxC : x ∈ C
    · simp only [pmChainExpectedF, hxC, ↓reduceIte]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      exact ih C (insert x M) clen s hist sw hCk (Finset.insert_subset hxC hMC) hCSM1 hM1xs
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
        have : 0 < (C \ M).card := Finset.card_pos.mpr hU
        exact_mod_cast this
      have havg_conc : ∀ (g : α → ℝ) (h : α → ℝ),
          (∀ e ∈ C \ M, 0 ≤ g e ∧ h e ≤ F (g e)) →
          0 ≤ ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M, g e ∧
          ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M, h e ≤ F (((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M, g e) := by
        intro g h hgh
        refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hUpos)) (Finset.sum_nonneg (fun e he => (hgh e he).1)), ?_⟩
        have h1 : ∑ e ∈ C \ M, h e ≤ ∑ e ∈ C \ M, F (g e) :=
          Finset.sum_le_sum (fun e he => (hgh e he).2)
        have h2 := hconc.le_map_sum (t := C \ M) (w := fun _ => ((C \ M).card : ℝ)⁻¹) (p := g)
          (fun _ _ => inv_nonneg.mpr (le_of_lt hUpos))
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hUpos)])
          (fun e he => (hgh e he).1)
        simp only [smul_eq_mul, ← Finset.mul_sum] at h2
        exact le_trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hUpos))) h2
      by_cases hxs : x = s
      · by_cases hbr : ((clen x + 1 : ℕ) : ℝ) ≤ θ
        · have hunf : ∀ G : ℝ → ℝ, pmChainExpectedF G err θ p tie S C M clen s hist sw (x :: xs) =
              pmChainExpectedF G err θ p tie S (insert x (C.erase (tie p (C \ M) hU))) (insert x M)
                (Function.update clen (tie p (C \ M) hU) (clen x + 1)) (tie p (C \ M) hU)
                (if sw then hist else hist ++ [tie p (C \ M) hU]) sw xs := by
            intro G; rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos hxs, if_pos hbr]
          rw [hunf id, hunf F]
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC (htie p (C \ M) hU).1
          exact ih _ _ _ (tie p (C \ M) hU) _ sw hc1 hm1 hcsm1 hM1xs
        · have hunf : ∀ G : ℝ → ℝ, pmChainExpectedF G err θ p tie S C M clen s hist sw (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                pmChainExpectedF G err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) e hist true xs := by
            intro G; rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos hxs, if_neg hbr]
          rw [hunf id, hunf F]
          exact havg_conc _ _ (fun e heU => by
            obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
            exact ih _ _ _ e hist true hc1 hm1 hcsm1 hM1xs)
      · by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
        · have hunf : ∀ G : ℝ → ℝ, pmChainExpectedF G err θ p tie S C M clen s hist sw (x :: xs) =
              pmChainExpectedF G err θ p tie S (insert x (C.erase (tie p (C \ M) hU))) (insert x M)
                (Function.update clen (tie p (C \ M) hU) (if x ∉ S then 1 else clen x + 1)) s hist sw xs := by
            intro G; rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxs, if_pos hbr]
          rw [hunf id, hunf F]
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC (htie p (C \ M) hU).1
          exact ih _ _ _ s hist sw hc1 hm1 hcsm1 hM1xs
        · have hunf : ∀ G : ℝ → ℝ, pmChainExpectedF G err θ p tie S C M clen s hist sw (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                pmChainExpectedF G err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s hist sw xs := by
            intro G; rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxs, if_neg hbr]
          rw [hunf id, hunf F]
          exact havg_conc _ _ (fun e heU => by
            obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
            exact ih _ _ _ s hist sw hc1 hm1 hcsm1 hM1xs)

theorem pmCleanChainExpectedF_le_F_expectedErr {α : Type} [DecidableEq α] {k : ℕ}
    {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F)
    {err : α → ℝ} (herr : ∀ z, 0 ≤ err z)
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (c : α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      c ∈ (xs.toFinset \ M) \ S →
      0 ≤ pmCleanChainExpectedF id err θ p tie S C M clen c xs ∧
      pmCleanChainExpectedF F err θ p tie S C M clen c xs ≤
        F (pmCleanChainExpectedF id err θ p tie S C M clen c xs) := by
  intro xs
  induction xs with
  | nil => intro C M clen c _ _ _ _ hc; simp at hc
  | cons x xs ih =>
    intro C M clen c hCk hMC hCSM hMxs hc
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have hc_notM : c ∉ M := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2
    have hc_notS : c ∉ S := (Finset.mem_sdiff.mp hc).2
    have hc_notC : c ∉ C := fun h => by
      rcases Finset.mem_union.mp (hCSM h) with h1 | h2
      · exact hc_notS h1
      · exact hc_notM h2
    have hc_tail : x ≠ c → c ∈ (xs.toFinset \ insert x M) \ S := by
      intro hxc
      have hmem : c ∈ (x :: xs).toFinset := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).1
      have hmem' : c ∈ xs.toFinset := by
        rw [List.toFinset_cons] at hmem
        exact (Finset.mem_insert.mp hmem).resolve_left hxc.symm
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem', by
        intro h; rcases Finset.mem_insert.mp h with h1 | h2
        · exact hxc h1.symm
        · exact hc_notM h2⟩, hc_notS⟩
    by_cases hxC : x ∈ C
    · have hxc : x ≠ c := fun h => hc_notC (h ▸ hxC)
      simp only [pmCleanChainExpectedF, hxC, ↓reduceIte]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      exact ih C (insert x M) clen c hCk (Finset.insert_subset hxC hMC) hCSM1 hM1xs (hc_tail hxc)
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      by_cases hxc : x = c
      · have hunf : ∀ G : ℝ → ℝ, pmCleanChainExpectedF G err θ p tie S C M clen c (x :: xs) =
            pmChainExpectedF G err θ p tie S (insert x (C.erase (tie p (C \ M) hU))) (insert x M)
              (Function.update clen (tie p (C \ M) hU) 1) (tie p (C \ M) hU) [tie p (C \ M) hU] false xs := by
          intro G; rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos hxc]
        rw [hunf id, hunf F]
        set e := tie p (C \ M) hU
        obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC (htie p (C \ M) hU).1
        exact pmChainExpectedF_le_F_expectedErr hconc herr θ p tie htie S xs _ _ _ e [e] false hc1 hm1 hcsm1 hM1xs
      · by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
        · have hunf : ∀ G : ℝ → ℝ, pmCleanChainExpectedF G err θ p tie S C M clen c (x :: xs) =
              pmCleanChainExpectedF G err θ p tie S (insert x (C.erase (tie p (C \ M) hU))) (insert x M)
                (Function.update clen (tie p (C \ M) hU) (if x ∉ S then 1 else clen x + 1)) c xs := by
            intro G; rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxc, if_pos hbr]
          rw [hunf id, hunf F]
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC (htie p (C \ M) hU).1
          exact ih _ _ _ c hc1 hm1 hcsm1 hM1xs (hc_tail hxc)
        · have hunf : ∀ G : ℝ → ℝ, pmCleanChainExpectedF G err θ p tie S C M clen c (x :: xs) =
              ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                pmCleanChainExpectedF G err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (if x ∉ S then 1 else clen x + 1)) c xs := by
            intro G; rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_neg hxc, if_neg hbr]
          rw [hunf id, hunf F]
          have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
            have : 0 < (C \ M).card := Finset.card_pos.mpr hU
            exact_mod_cast this
          have hgh : ∀ e ∈ C \ M,
              0 ≤ pmCleanChainExpectedF id err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e (if x ∉ S then 1 else clen x + 1)) c xs ∧
              pmCleanChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e (if x ∉ S then 1 else clen x + 1)) c xs ≤
              F (pmCleanChainExpectedF id err θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e (if x ∉ S then 1 else clen x + 1)) c xs) := by
            intro e heU
            obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
            exact ih _ _ _ c hc1 hm1 hcsm1 hM1xs (hc_tail hxc)
          refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hUpos)) (Finset.sum_nonneg (fun e he => (hgh e he).1)), ?_⟩
          have h1 := Finset.sum_le_sum (fun e he => (hgh e he).2)
          have h2 := hconc.le_map_sum (t := C \ M) (w := fun _ => ((C \ M).card : ℝ)⁻¹)
            (fun _ _ => inv_nonneg.mpr (le_of_lt hUpos))
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hUpos)])
            (fun e he => (hgh e he).1)
          simp only [smul_eq_mul, ← Finset.mul_sum] at h2
          exact le_trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hUpos))) h2

/-- Single-chain bound conditions on F(x) for Predictive Marker with threshold θ and loss ℓ. -/
structure ChainBoundCond (ℓ : ℝ → ℝ → ℝ) (k : ℕ) (θ : ℝ) (F : ℝ → ℝ) : Prop where
  one_le : ∀ x, 0 ≤ x → 1 ≤ F x
  no_switch : ∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
    2 ≤ T → (T : ℝ) ≤ θ → T ≤ k →
    IsStrictIncInt a → IsNonIncReal b → (T : ℝ) ≤ F (seqLoss ℓ a b)
  on_switch : ∀ (L m : ℕ) (a : Fin (L + 1) → ℤ) (b : Fin (L + 1) → ℝ),
    1 ≤ L → ((L : ℝ) ≤ θ ∨ L = 1) → θ < ((L + 1 : ℕ) : ℝ) → L + m + 1 ≤ k →
    IsStrictIncInt a → IsNonIncReal b →
    (L : ℤ) + (m : ℤ) ≤ a ⟨L, by omega⟩ - a ⟨0, by omega⟩ →
    (L : ℝ) + harmonicNum (m + 1) ≤ F (seqLoss ℓ a b)

/-- Alignment condition between a phase arrival-time function arr and a remaining suffix xs at offset t. -/
def PhaseArrAlign {α : Type} [DecidableEq α] (S M : Finset α) (arr : α → ℕ)
    (t : ℕ) (xs : List α) : Prop :=
  (∀ y ∈ S, y ∉ M → y ∈ xs → arr y = t + xs.idxOf y) ∧
  (∀ y ∈ S, y ∉ M → y ∉ xs → t + xs.length ≤ arr y)

theorem phaseArrAlign_step {α : Type} [DecidableEq α]
    {S M : Finset α} {arr : α → ℕ} {t : ℕ} {x : α} {xs : List α}
    (hal : PhaseArrAlign S M arr t (x :: xs)) :
    PhaseArrAlign S (insert x M) arr (t + 1) xs := by
  rcases hal with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro y hyS hyM1 hyxs
    have hyx : y ≠ x := fun h => hyM1 (h ▸ Finset.mem_insert_self _ _)
    have hyM : y ∉ M := fun h => hyM1 (Finset.mem_insert_of_mem h)
    have hmem := h1 y hyS hyM (List.mem_cons_of_mem x hyxs)
    rw [List.idxOf_cons_ne xs hyx.symm] at hmem
    omega
  · intro y hyS hyM1 hyxs
    have hyx : y ≠ x := fun h => hyM1 (h ▸ Finset.mem_insert_self _ _)
    have hyM : y ∉ M := fun h => hyM1 (Finset.mem_insert_of_mem h)
    have hnot : y ∉ x :: xs := by
      intro h; rcases List.mem_cons.mp h with rfl | h'
      · exact hyx rfl
      · exact hyxs h'
    have hle := h2 y hyS hyM hnot
    simp only [List.length_cons] at hle
    omega

/-- After switching to random evictions, if every candidate final representative u ∈ (C \ M) \ xs
    satisfies B ≤ F(err(hist ++ [u])), then B ≤ pmChainExpectedF F err ... s hist true xs. -/
theorem pmChainExpectedF_postSwitch_ge {α : Type} [DecidableEq α] {k : ℕ}
    {F : ℝ → ℝ} {err : α → ℝ}
    (θ : ℝ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) (B : ℝ) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (s : α) (hist : List α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → s ∉ C → (M ∪ xs.toFinset).card ≤ k →
      θ < ((clen s + 1 : ℕ) : ℝ) →
      (s ∉ xs → B ≤ F (((hist ++ [s]).map err).sum)) →
      (∀ u ∈ C \ M, u ∉ xs → B ≤ F (((hist ++ [u]).map err).sum)) →
      B ≤ pmChainExpectedF F err θ p tie S C M clen s hist true xs := by
  intro xs
  induction xs with
  | nil =>
    intro C M clen s hist _ _ _ _ _ _ hsB _
    simp only [pmChainExpectedF, ↓reduceIte]
    exact hsB (by simp)
  | cons x xs ih =>
    intro C M clen s hist hCk hMC hCSM hsC hMxs hsw hsB huB
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have huB_tail : ∀ u ∈ C \ M, u ≠ x → u ∉ xs → B ≤ F (((hist ++ [u]).map err).sum) := by
      intro u hu hux huxs
      exact huB u hu (by intro h; rcases List.mem_cons.mp h with rfl | h'; exact hux rfl; exact huxs h')
    by_cases hxC : x ∈ C
    · rw [pmChainExpectedF, if_pos hxC]
      have hxs : x ≠ s := fun h => hsC (h ▸ hxC)
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      refine ih C (insert x M) clen s hist hCk (Finset.insert_subset hxC hMC) hCSM1 hsC hM1xs hsw ?_ ?_
      · intro hs_nxs
        exact hsB (by intro h; rcases List.mem_cons.mp h with rfl | h'; exact hxs rfl; exact hs_nxs h')
      · intro u hu huxs
        have huU : u ∈ C \ M := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hu).1, fun hm => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hm)⟩
        have hux : u ≠ x := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self _ _)
        exact huB_tail u huU hux huxs
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
        have : 0 < (C \ M).card := Finset.card_pos.mpr hU
        exact_mod_cast this
      rw [pmChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU]
      by_cases hxs : x = s
      · subst hxs
        have hnotle : ¬ (((clen x + 1 : ℕ) : ℝ) ≤ θ) := not_le.mpr hsw
        rw [if_pos rfl, if_neg hnotle]
        calc B = ((C \ M).card : ℝ)⁻¹ * ∑ _e ∈ C \ M, B := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hne : ((C \ M).card : ℝ) ≠ 0 := ne_of_gt hUpos
              field_simp [hne]
          _ ≤ ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (clen x + 1)) e hist true xs := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hUpos))
              apply Finset.sum_le_sum; intro e heU
              obtain ⟨hc1, hm1, hcsm1, hsdiff1, _, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
              have hsw1 : θ < ((Function.update clen e (clen x + 1) e + 1 : ℕ) : ℝ) := by
                rw [Function.update_self]; push_cast at hsw ⊢; linarith
              have hex : e ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp heU).1)
              refine ih _ _ _ e hist hc1 hm1 hcsm1 heC1 hM1xs hsw1 ?_ ?_
              · intro he_nxs; exact huB_tail e heU hex he_nxs
              · intro u hu huxs
                rw [hsdiff1] at hu
                have huU : u ∈ C \ M := Finset.mem_of_mem_erase hu
                have hux : u ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp huU).1)
                exact huB_tail u huU hux huxs
      · rw [if_neg hxs]
        have hstep : ∀ e ∈ C \ M,
            B ≤ pmChainExpectedF F err θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s hist true xs := by
          intro e heU
          obtain ⟨hc1, hm1, hcsm1, hsdiff1, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          have hes : s ≠ e := fun h => hsC (h ▸ (Finset.mem_sdiff.mp heU).1)
          have hsC1 : s ∉ insert x (C.erase e) := by
            intro h; rcases Finset.mem_insert.mp h with h1 | h2
            · exact hxs h1.symm
            · exact hsC (Finset.mem_of_mem_erase h2)
          have hsw1 : θ < ((Function.update clen e (if x ∉ S then 1 else clen x + 1) s + 1 : ℕ) : ℝ) := by
            rwa [Function.update_of_ne hes]
          refine ih _ _ _ s hist hc1 hm1 hcsm1 hsC1 hM1xs hsw1 ?_ ?_
          · intro hs_nxs
            exact hsB (by intro h; rcases List.mem_cons.mp h with rfl | h'; exact hxs rfl; exact hs_nxs h')
          · intro u hu huxs
            rw [hsdiff1] at hu
            have huU : u ∈ C \ M := Finset.mem_of_mem_erase hu
            have hux : u ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp huU).1)
            exact huB_tail u huU hux huxs
        by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
        · rw [if_pos hbr]; exact hstep _ (htie p (C \ M) hU).1
        · rw [if_neg hbr]
          calc B = ((C \ M).card : ℝ)⁻¹ * ∑ _e ∈ C \ M, B := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hne : ((C \ M).card : ℝ) ≠ 0 := ne_of_gt hUpos
                field_simp [hne]
            _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (inv_nonneg.mpr (le_of_lt hUpos))

theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Fin.sum_univ_succ]
    rfl

/-- Pre-switch Belady invariant on a single chain's initial segment hist ending at representative s. -/
def ValidBeladyPrefix {α : Type} [DecidableEq α] (S C M : Finset α)
    (arr : α → ℕ) (p : α → ℝ) (t : ℕ) (clen : α → ℕ) (s : α) (hist : List α) : Prop :=
  hist.length = clen s ∧ 1 ≤ hist.length ∧ hist.Nodup ∧
  (∀ z ∈ hist, z ∈ S \ (C \ M)) ∧
  hist.getLast? = some s ∧
  (∀ i : Fin hist.length, i.1 + 1 < hist.length → arr hist[i] < t) ∧
  (∀ i j : Fin hist.length, i < j → j.1 + 1 < hist.length → arr hist[i] < arr hist[j]) ∧
  (∀ i j : Fin hist.length, i ≤ j → p hist[j] ≤ p hist[i]) ∧
  (∀ u ∈ C \ M, p u ≤ p s)

/-- Single-chain master inequality: while not switched, (clen s) + pmChainCost ≤ pmChainExpectedF. -/
theorem pmChainCost_le_expectedF {α : Type} [DecidableEq α] {k : ℕ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    {θ : ℝ} {F : ℝ → ℝ} (hcond : ChainBoundCond ℓ k θ F)
    (arr : α → ℕ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) (hSk : S.card = k) :
    ∀ (xs : List α) (t : ℕ) (C M : Finset α) (clen : α → ℕ) (s : α) (hist : List α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → s ∈ S \ C → (M ∪ xs.toFinset).card ≤ k →
      PhaseArrAlign S M arr t xs →
      ValidBeladyPrefix S C M arr p t clen s hist →
      ((clen s : ℝ) ≤ θ ∨ clen s = 1) →
      (clen s : ℝ) + pmChainCost θ p tie S C M clen s xs ≤
        pmChainExpectedF F (fun z => ℓ (arr z) (p z)) θ p tie S C M clen s hist false xs := by
  intro xs
  induction xs with
  | nil =>
    intro t C M clen s hist hCk hMC hCSM hsSC _ hal hpref hclen_le
    simp only [pmChainCost, add_zero, pmChainExpectedF, Bool.false_eq_true, ↓reduceIte]
    rcases hpref with ⟨hlen, hlen1, hnd, hsub, hlast, hlt_t, hinc_init, hp_dec, _⟩
    have hsS : s ∈ S := (Finset.mem_sdiff.mp hsSC).1
    have hsC : s ∉ C := (Finset.mem_sdiff.mp hsSC).2
    have hsM : s ∉ M := fun h => hsC (hMC h)
    have hst : t ≤ arr s := by simpa using hal.2 s hsS hsM (by simp)
    have hlast_idx : hist[hist.length - 1]'(by omega) = s := by
      have hne : hist ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getLast?_eq_some_getLast hne] at hlast
      have h1 := Option.some.inj hlast
      rw [List.getLast_eq_getElem] at h1
      exact h1
    by_cases hL1 : clen s = 1
    · rw [hL1, Nat.cast_one]
      exact hcond.one_le _ (List.sum_nonneg (fun r hr => by
        rcases List.mem_map.mp hr with ⟨z, _, rfl⟩; exact hℓ_nn _ _))
    · have hL2 : 2 ≤ clen s := by omega
      have hLleθ : (clen s : ℝ) ≤ θ := hclen_le.resolve_right hL1
      have hLk : hist.length ≤ k := by
        rw [← hSk, ← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card (fun z hz => (Finset.mem_sdiff.mp (hsub z (List.mem_toFinset.mp hz))).1)
      let a : Fin hist.length → ℤ := fun i => (arr hist[i] : ℤ)
      let b : Fin hist.length → ℝ := fun i => p hist[i]
      have ha : IsStrictIncInt a := by
        intro i j hij
        show (arr hist[i] : ℤ) < (arr hist[j] : ℤ)
        have hnat : arr hist[i] < arr hist[j] := by
          by_cases hj : j.1 + 1 < hist.length
          · exact hinc_init i j hij hj
          · have hj_eq : j.1 = hist.length - 1 := by omega
            have hi_lt : i.1 + 1 < hist.length := by omega
            have h1 := hlt_t i hi_lt
            have h2 : hist[j] = s := by
              simp only [Fin.getElem_fin, hj_eq]
              exact hlast_idx
            rw [h2]; omega
        exact_mod_cast hnat
      have hb : IsNonIncReal b := fun i j hij => hp_dec i j hij
      have hsum_eq : (hist.map (fun z => ℓ (arr z) (p z))).sum = seqLoss ℓ a b := by
        unfold seqLoss
        rw [list_map_sum_eq_fin_sum]
        rfl
      rw [hsum_eq, ← hlen]
      exact hcond.no_switch hist.length a b (by omega) (by rwa [hlen]) hLk ha hb
  | cons x xs ih =>
    intro t C M clen s hist hCk hMC hCSM hsSC hMxs hal hpref hclen_le
    have hsS : s ∈ S := (Finset.mem_sdiff.mp hsSC).1
    have hsC : s ∉ C := (Finset.mem_sdiff.mp hsSC).2
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have hal1 := phaseArrAlign_step hal
    rcases hpref with ⟨hlen, hlen1, hnd, hsub, hlast, hlt_t, hinc_init, hp_dec, hpu⟩
    by_cases hxC : x ∈ C
    · rw [pmChainCost, if_pos hxC, pmChainExpectedF, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      have hpref1 : ValidBeladyPrefix S C (insert x M) arr p (t + 1) clen s hist := by
        refine ⟨hlen, hlen1, hnd, ?_, hlast, ?_, hinc_init, hp_dec, ?_⟩
        · intro z hz
          rcases Finset.mem_sdiff.mp (hsub z hz) with ⟨hzS, hnz⟩
          exact Finset.mem_sdiff.mpr ⟨hzS, fun h => hnz (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp h).1, fun hm => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hm)⟩)⟩
        · intro i hi; exact Nat.lt_succ_of_lt (hlt_t i hi)
        · intro u hu; exact hpu u (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hu).1, fun hm => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hm)⟩)
      exact ih (t + 1) C (insert x M) clen s hist hCk (Finset.insert_subset hxC hMC) hCSM1 hsSC hM1xs hal1 hpref1 hclen_le
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      by_cases hxs : x = s
      · subst hxs
        have hxM : x ∉ M := fun h => hsC (hMC h)
        have harr_x : arr x = t := by
          have := hal.1 x hsS hxM List.mem_cons_self
          rw [List.idxOf_cons_eq xs rfl] at this; omega
        have hlast_idx : hist[hist.length - 1]'(by omega) = x := by
          have hne : hist ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.getLast?_eq_some_getLast hne] at hlast
          have h1 := Option.some.inj hlast
          rw [List.getLast_eq_getElem] at h1; exact h1
        by_cases hbr : ((clen x + 1 : ℕ) : ℝ) ≤ θ
        · -- Still Belady!
          rw [pmChainCost, if_neg hxC, pmChainExpectedF, if_neg hxC]
          dsimp only
          simp only [dif_pos hU, ↓reduceIte, hbr, Bool.false_eq_true]
          set e := tie p (C \ M) hU
          have heU : e ∈ C \ M := (htie p (C \ M) hU).1
          have he_max : ∀ u ∈ C \ M, p u ≤ p e := (htie p (C \ M) hU).2
          obtain ⟨hc1, hm1, hcsm1, hsdiff1, heS, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          have he_nh : e ∉ hist := fun h => (Finset.mem_sdiff.mp (hsub e h)).2 heU
          have hpref1 : ValidBeladyPrefix S (insert x (C.erase e)) (insert x M) arr p (t + 1)
              (Function.update clen e (clen x + 1)) e (hist ++ [e]) := by
            refine ⟨by simp [hlen], by simp, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
            · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton e, fun a ha b hb => by
                simp only [List.mem_singleton] at hb; subst hb; intro hEq; exact he_nh (hEq ▸ ha)⟩
            · intro z hz
              rw [hsdiff1]
              simp only [List.mem_append, List.mem_singleton] at hz
              rcases hz with hz | rfl
              · rcases Finset.mem_sdiff.mp (hsub z hz) with ⟨hzS, hnz⟩
                exact Finset.mem_sdiff.mpr ⟨hzS, fun h => hnz (Finset.mem_of_mem_erase h)⟩
              · exact Finset.mem_sdiff.mpr ⟨heS, Finset.notMem_erase _ _⟩
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              have hi_lt : i.1 < hist.length := by omega
              simp only [Fin.getElem_fin, List.getElem_append_left hi_lt]
              by_cases hi' : i.1 + 1 < hist.length
              · exact Nat.lt_succ_of_lt (hlt_t ⟨i.1, hi_lt⟩ hi')
              · have hi_eq : i.1 = hist.length - 1 := by omega
                have hget : hist[i.1]'hi_lt = x := by
                  simpa [hi_eq] using hlast_idx
                rw [hget, harr_x]; omega
            · intro i j hij hj
              simp only [List.length_append, List.length_singleton] at hj
              have hi_lt : i.1 < hist.length := by omega
              have hj_lt : j.1 < hist.length := by omega
              simp only [Fin.getElem_fin, List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
              by_cases hj' : j.1 + 1 < hist.length
              · exact hinc_init ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hij hj'
              · have hj_eq : j.1 = hist.length - 1 := by omega
                have hi' : i.1 + 1 < hist.length := by omega
                have hget : hist[j.1]'hj_lt = x := by simpa [hj_eq] using hlast_idx
                rw [hget, harr_x]; exact hlt_t ⟨i.1, hi_lt⟩ hi'
            · intro i j hij
              by_cases hj_lt : j.1 < hist.length
              · have hi_lt : i.1 < hist.length := by omega
                simp only [Fin.getElem_fin, List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
                exact hp_dec ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hij
              · have hj_eq : j.1 = hist.length := by
                  have := j.2; simp only [List.length_append, List.length_singleton] at this; omega
                have hget_j : (hist ++ [e])[j] = e := by
                  simp [Fin.getElem_fin, List.getElem_append_right (by omega : hist.length ≤ j.1), hj_eq]
                rw [hget_j]
                by_cases hi_lt : i.1 < hist.length
                · simp only [Fin.getElem_fin, List.getElem_append_left hi_lt]
                  have hle1 : p x ≤ p hist[i.1] := by
                    have h1 := hp_dec ⟨i.1, hi_lt⟩ ⟨hist.length - 1, by omega⟩ (by show i.1 ≤ hist.length - 1; omega)
                    simpa [hlast_idx] using h1
                  exact le_trans (hpu e heU) hle1
                · have hi_eq : i.1 = hist.length := by
                    have := i.2; simp only [List.length_append, List.length_singleton] at this; omega
                  have hget_i : (hist ++ [e])[i] = e := by
                    simp [Fin.getElem_fin, List.getElem_append_right (by omega : hist.length ≤ i.1), hi_eq]
                  rw [hget_i]
            · intro u hu
              rw [hsdiff1] at hu
              exact he_max u (Finset.mem_of_mem_erase hu)
          have hih := ih (t + 1) _ _ (Function.update clen e (clen x + 1)) e (hist ++ [e])
            hc1 hm1 hcsm1 (Finset.mem_sdiff.mpr ⟨heS, heC1⟩) hM1xs hal1 hpref1
            (Or.inl (by rw [Function.update_self]; exact hbr))
          rw [Function.update_self] at hih
          push_cast at hih ⊢
          linarith
        · -- SWITCH POINT! clen x + 1 > θ
          have hsw : θ < ((clen x + 1 : ℕ) : ℝ) := lt_of_not_ge hbr
          set A := (C \ M).filter (fun y => y ∈ xs)
          have hcost_le : pmChainCost θ p tie S C M clen x (x :: xs) ≤ harmonicNum (A.card + 1) := by
            have h1 := pmChainCost_postSwitch_le θ p tie htie S (x :: xs) C M clen x
              hCk hMC hCSM hsC hMxs hsw List.mem_cons_self
            have hS_eq : (C \ M).filter (fun y => y ∈ x :: xs ∧ (x :: xs).idxOf x < (x :: xs).idxOf y) = A := by
              ext y; simp only [Finset.mem_filter, A]
              constructor
              · rintro ⟨hyU, hy_mem, _⟩
                have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
                exact ⟨hyU, (List.mem_cons.mp hy_mem).resolve_left hyx⟩
              · rintro ⟨hyU, hyxs⟩
                have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
                refine ⟨hyU, List.mem_cons_of_mem x hyxs, ?_⟩
                rw [List.idxOf_cons_eq xs rfl, List.idxOf_cons_ne xs hyx.symm]; omega
            rwa [hS_eq] at h1
          have hU_ge : A.card + 1 ≤ (C \ M).card := by
            have hMA_sub : M ∪ A ⊆ (M ∪ (x :: xs).toFinset).erase x := by
              intro y hy
              rcases Finset.mem_union.mp hy with hyM | hyA
              · exact Finset.mem_erase.mpr ⟨fun h => hxM (h ▸ hyM), Finset.mem_union_left _ hyM⟩
              · rcases Finset.mem_filter.mp hyA with ⟨hyU, hyxs⟩
                have hyx : y ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hyU).1)
                exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem x hyxs))⟩
            have hx_in : x ∈ M ∪ (x :: xs).toFinset :=
              Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
            have hdisj : Disjoint M A :=
              Disjoint.mono_right (Finset.filter_subset _ _) Finset.disjoint_sdiff
            have hpos : 1 ≤ (M ∪ (x :: xs).toFinset).card := Finset.one_le_card.mpr ⟨x, hx_in⟩
            have hcard_MA : M.card + A.card ≤ k - 1 := by
              have h1 := Finset.card_le_card hMA_sub
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hx_in] at h1
              omega
            have hcard_MU : M.card + (C \ M).card = k := by
              rw [Finset.card_sdiff_of_subset hMC, hCk]
              have := Finset.card_le_card hMC; omega
            omega
          have hLmk : clen x + A.card + 1 ≤ k := by
            have hCM_S : C \ M ⊆ S := by
              intro y hy
              rcases Finset.mem_union.mp (hCSM (Finset.mem_sdiff.mp hy).1) with h | h
              · exact h
              · exact absurd h (Finset.mem_sdiff.mp hy).2
            have hdisj_h : hist.toFinset ⊆ S \ (C \ M) := fun z hz => hsub z (List.mem_toFinset.mp hz)
            have hL_le : hist.length ≤ (S \ (C \ M)).card := by
              rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_card hdisj_h
            have hS_split : (S \ (C \ M)).card + (C \ M).card = k := by
              rw [Finset.card_sdiff_of_subset hCM_S, hSk]
              have := Finset.card_le_card hCM_S; omega
            omega
          have hA_len : A.card ≤ xs.length := by
            have hinj_A : ∀ y₁ ∈ A, ∀ y₂ ∈ A, xs.idxOf y₁ = xs.idxOf y₂ → y₁ = y₂ := by
              intro y₁ hy₁ y₂ hy₂ heq
              have h1 := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hy₁).2
              have h2 := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hy₂).2
              have e1 : xs[xs.idxOf y₁]'h1 = y₁ := List.getElem_idxOf h1
              have e2 : xs[xs.idxOf y₂]'h2 = y₂ := List.getElem_idxOf h2
              rw [← e1, ← e2]; congr 1
            have himg : A.image (fun y => xs.idxOf y) ⊆ Finset.range xs.length := by
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨y, hy, rfl⟩
              exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hy).2)
            calc A.card = (A.image (fun y => xs.idxOf y)).card := (Finset.card_image_of_injOn hinj_A).symm
              _ ≤ (Finset.range xs.length).card := Finset.card_le_card himg
              _ = xs.length := Finset.card_range _
          have hB_ge : (clen x : ℝ) + harmonicNum (A.card + 1) ≤
              pmChainExpectedF F (fun z => ℓ (arr z) (p z)) θ p tie S C M clen x hist false (x :: xs) := by
            -- Note: at x :: xs with x = s and ¬ clen x + 1 ≤ θ, pmChainExpectedF ignores `sw`!
            have hsw_eq : pmChainExpectedF F (fun z => ℓ (arr z) (p z)) θ p tie S C M clen x hist false (x :: xs) =
                pmChainExpectedF F (fun z => ℓ (arr z) (p z)) θ p tie S C M clen x hist true (x :: xs) := by
              rw [pmChainExpectedF, if_neg hxC, pmChainExpectedF, if_neg hxC]
              dsimp only
              simp only [dif_pos hU, hbr, ↓reduceIte]
            rw [hsw_eq]
            refine pmChainExpectedF_postSwitch_ge θ p tie htie S ((clen x : ℝ) + harmonicNum (A.card + 1))
              (x :: xs) C M clen x hist hCk hMC hCSM hsC hMxs hsw ?_ ?_
            · intro hnot; exact absurd List.mem_cons_self hnot
            · intro u hu huxs
              have huS : u ∈ S := by
                rcases Finset.mem_union.mp (hCSM (Finset.mem_sdiff.mp hu).1) with h | h
                · exact h
                · exact absurd h (Finset.mem_sdiff.mp hu).2
              have huM : u ∉ M := (Finset.mem_sdiff.mp hu).2
              have harr_u : t + (x :: xs).length ≤ arr u := hal.2 u huS huM huxs
              simp only [List.length_cons] at harr_u
              let L := clen x
              let seq := hist ++ [u]
              have hseq_len : seq.length = L + 1 := by simp [seq, hlen, L]
              have hseq_lt : ∀ m (hm : m < hist.length), seq[m]'(by omega) = hist[m]'hm := fun m hm => by
                simp [seq, List.getElem_append_left hm]
              have hseq_last : seq[hist.length]'(by omega) = u := by
                simp [seq]
              let a : Fin (L + 1) → ℤ := fun i => (arr (seq[i.1]'(by omega)) : ℤ)
              let b : Fin (L + 1) → ℝ := fun i => p (seq[i.1]'(by omega))
              have ha : IsStrictIncInt a := by
                intro i j hij
                show (arr (seq[i.1]'(by omega)) : ℤ) < (arr (seq[j.1]'(by omega)) : ℤ)
                have hnat : arr (seq[i.1]'(by omega)) < arr (seq[j.1]'(by omega)) := by
                  by_cases hj_lt : j.1 < hist.length
                  · have hi_lt : i.1 < hist.length := by omega
                    rw [hseq_lt i.1 hi_lt, hseq_lt j.1 hj_lt]
                    by_cases hj' : j.1 + 1 < hist.length
                    · exact hinc_init ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hij hj'
                    · have hj_eq : j.1 = hist.length - 1 := by omega
                      have hi' : i.1 + 1 < hist.length := by omega
                      have hget : hist[j.1]'hj_lt = x := by simpa [hj_eq] using hlast_idx
                      rw [hget, harr_x]; exact hlt_t ⟨i.1, hi_lt⟩ hi'
                  · have hj_eq : j.1 = hist.length := by omega
                    have hi_lt : i.1 < hist.length := by omega
                    have hgj : seq[j.1]'(by omega) = u := by simpa [hj_eq] using hseq_last
                    rw [hseq_lt i.1 hi_lt, hgj]
                    by_cases hi' : i.1 + 1 < hist.length
                    · have h1 := hlt_t ⟨i.1, hi_lt⟩ hi'; simp only [Fin.getElem_fin] at h1; omega
                    · have hi_eq : i.1 = hist.length - 1 := by omega
                      have hget : hist[i.1]'hi_lt = x := by simpa [hi_eq] using hlast_idx
                      rw [hget, harr_x]; omega
                exact_mod_cast hnat
              have hb : IsNonIncReal b := by
                intro i j hij
                show p (seq[j.1]'(by omega)) ≤ p (seq[i.1]'(by omega))
                by_cases hj_lt : j.1 < hist.length
                · have hi_lt : i.1 < hist.length := by omega
                  rw [hseq_lt i.1 hi_lt, hseq_lt j.1 hj_lt]
                  exact hp_dec ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hij
                · have hj_eq : j.1 = hist.length := by omega
                  have hgj : seq[j.1]'(by omega) = u := by simpa [hj_eq] using hseq_last
                  rw [hgj]
                  by_cases hi_lt : i.1 < hist.length
                  · rw [hseq_lt i.1 hi_lt]
                    have h1 := hp_dec ⟨i.1, hi_lt⟩ ⟨hist.length - 1, by omega⟩ (by show i.1 ≤ hist.length - 1; omega)
                    simp only [Fin.getElem_fin] at h1
                    rw [hlast_idx] at h1
                    exact le_trans (hpu u hu) h1
                  · have hi_eq : i.1 = hist.length := by omega
                    have hgi : seq[i.1]'(by omega) = u := by simpa [hi_eq] using hseq_last
                    rw [hgi]
              have hgap : (L : ℤ) + (A.card : ℤ) ≤ a ⟨L, by omega⟩ - a ⟨0, by omega⟩ := by
                have hdiff1 : (L : ℤ) - 1 ≤ a ⟨L - 1, by omega⟩ - a ⟨0, by omega⟩ := by
                  have h1 := strictIncInt_sub_ge ha (i := ⟨0, by omega⟩) (j := ⟨L - 1, by omega⟩) (by show (0 : ℕ) ≤ L - 1; omega)
                  simp only [Nat.cast_zero, sub_zero] at h1
                  have hcast : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
                  linarith
                have haLm1 : a ⟨L - 1, by omega⟩ = (t : ℤ) := by
                  have hlt : L - 1 < hist.length := by omega
                  show (arr (seq[L - 1]'(by omega)) : ℤ) = (t : ℤ)
                  rw [hseq_lt (L - 1) hlt]
                  have hget : hist[L - 1]'hlt = x := by simpa [hlen, L] using hlast_idx
                  rw [hget, harr_x]
                have haL : (t : ℤ) + (A.card : ℤ) + 1 ≤ a ⟨L, by omega⟩ := by
                  show (t : ℤ) + (A.card : ℤ) + 1 ≤ (arr (seq[L]'(by omega)) : ℤ)
                  have heq : L = hist.length := by omega
                  have hgL : seq[L]'(by omega) = u := by simpa [heq] using hseq_last
                  rw [hgL]
                  omega
                linarith
              have hsum_eq : (seq.map (fun z => ℓ (arr z) (p z))).sum = seqLoss ℓ a b := by
                unfold seqLoss
                rw [list_map_sum_eq_fin_sum]
                refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun i j _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun i _ => rfl)
              rw [hsum_eq]
              exact hcond.on_switch L A.card a b (by omega) hclen_le hsw hLmk ha hb hgap
          linarith
      · -- x ≠ s, non-special miss
        rw [pmChainCost, if_neg hxC, pmChainExpectedF, if_neg hxC]
        dsimp only
        simp only [dif_pos hU, hxs, ↓reduceIte]
        have hstep : ∀ e ∈ C \ M,
            (clen s : ℝ) + pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s xs ≤
            pmChainExpectedF F (fun z => ℓ (arr z) (p z)) θ p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s hist false xs := by
          intro e heU
          obtain ⟨hc1, hm1, hcsm1, hsdiff1, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          have hse : s ≠ e := fun h => hsC (h ▸ (Finset.mem_sdiff.mp heU).1)
          have hsC1 : s ∉ insert x (C.erase e) := by
            intro h; rcases Finset.mem_insert.mp h with h1 | h2
            · exact hxs h1.symm
            · exact hsC (Finset.mem_of_mem_erase h2)
          have hcl1 : Function.update clen e (if x ∉ S then 1 else clen x + 1) s = clen s :=
            Function.update_of_ne hse _ _
          have hpref1 : ValidBeladyPrefix S (insert x (C.erase e)) (insert x M) arr p (t + 1)
              (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s hist := by
            refine ⟨by rw [hcl1]; exact hlen, hlen1, hnd, ?_, hlast, ?_, hinc_init, hp_dec, ?_⟩
            · intro z hz
              rw [hsdiff1]
              rcases Finset.mem_sdiff.mp (hsub z hz) with ⟨hzS, hnz⟩
              exact Finset.mem_sdiff.mpr ⟨hzS, fun h => hnz (Finset.mem_of_mem_erase h)⟩
            · intro i hi; exact Nat.lt_succ_of_lt (hlt_t i hi)
            · intro u hu; rw [hsdiff1] at hu; exact hpu u (Finset.mem_of_mem_erase hu)
          have hih := ih (t + 1) _ _ (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s hist
            hc1 hm1 hcsm1 (Finset.mem_sdiff.mpr ⟨hsS, hsC1⟩) hM1xs hal1 hpref1
            (by rw [hcl1]; exact hclen_le)
          rwa [hcl1] at hih
        by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
        · simp only [hbr, ↓reduceIte]; exact hstep _ (htie p (C \ M) hU).1
        · simp only [hbr, ↓reduceIte]
          have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
            have : 0 < (C \ M).card := Finset.card_pos.mpr hU
            exact_mod_cast this
          have hne : ((C \ M).card : ℝ) ≠ 0 := ne_of_gt hUpos
          have havg : (clen s : ℝ) + ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
              pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
                (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s xs =
              ((C \ M).card : ℝ)⁻¹ * ∑ e ∈ C \ M,
                ((clen s : ℝ) + pmChainCost θ p tie S (insert x (C.erase e)) (insert x M)
                  (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s xs) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
            congr 1; field_simp [hne]
          rw [havg]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (inv_nonneg.mpr (le_of_lt hUpos))

/-- Clean-chain master inequality: pmCleanChainCost ≤ pmCleanChainExpectedF. -/
theorem pmCleanChainCost_le_expectedF {α : Type} [DecidableEq α] {k : ℕ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    {θ : ℝ} {F : ℝ → ℝ} (hcond : ChainBoundCond ℓ k θ F)
    (arr : α → ℕ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) (hSk : S.card = k) :
    ∀ (xs : List α) (t : ℕ) (C M : Finset α) (clen : α → ℕ) (c : α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      PhaseArrAlign S M arr t xs →
      pmCleanChainCost θ p tie S C M clen c xs ≤
        pmCleanChainExpectedF F (fun z => ℓ (arr z) (p z)) θ p tie S C M clen c xs := by
  intro xs
  induction xs with
  | nil => intro t C M clen c _ _ _ _ _; simp [pmCleanChainCost, pmCleanChainExpectedF]
  | cons x xs ih =>
    intro t C M clen c hCk hMC hCSM hMxs hal
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have hal1 := phaseArrAlign_step hal
    by_cases hxC : x ∈ C
    · rw [pmCleanChainCost, if_pos hxC, pmCleanChainExpectedF, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      exact ih (t + 1) C (insert x M) clen c hCk (Finset.insert_subset hxC hMC) hCSM1 hM1xs hal1
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      rw [pmCleanChainCost, if_neg hxC, pmCleanChainExpectedF, if_neg hxC]
      dsimp only
      simp only [dif_pos hU]
      by_cases hxc : x = c
      · subst hxc
        simp only [↓reduceIte]
        set e := tie p (C \ M) hU
        have heU : e ∈ C \ M := (htie p (C \ M) hU).1
        have he_max : ∀ u ∈ C \ M, p u ≤ p e := (htie p (C \ M) hU).2
        obtain ⟨hc1, hm1, hcsm1, hsdiff1, heS, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        have hpref : ValidBeladyPrefix S (insert x (C.erase e)) (insert x M) arr p (t + 1)
            (Function.update clen e 1) e [e] := by
          refine ⟨by simp, by simp, List.nodup_singleton e, ?_, by simp, ?_, ?_, ?_, ?_⟩
          · intro z hz; simp at hz; subst hz; rw [hsdiff1]; exact Finset.mem_sdiff.mpr ⟨heS, Finset.notMem_erase _ _⟩
          · intro i hi; simp at hi
          · intro i j hij hj; simp at hj
          · intro i j _
            have hi0 : i.1 = 0 := Nat.lt_one_iff.mp (by simpa using i.2)
            have hj0 : j.1 = 0 := Nat.lt_one_iff.mp (by simpa using j.2)
            simp [Fin.getElem_fin, hi0, hj0]
          · intro u hu; rw [hsdiff1] at hu; exact he_max u (Finset.mem_of_mem_erase hu)
        have h1 := pmChainCost_le_expectedF hℓ_nn hcond arr p tie htie S hSk xs (t + 1)
          _ _ (Function.update clen e 1) e [e] hc1 hm1 hcsm1 (Finset.mem_sdiff.mpr ⟨heS, heC1⟩)
          hM1xs hal1 hpref (Or.inr (by simp))
        simpa using h1
      · simp only [hxc, ↓reduceIte]
        by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
        · simp only [hbr, ↓reduceIte]
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC (htie p (C \ M) hU).1
          exact ih (t + 1) _ _ _ c hc1 hm1 hcsm1 hM1xs hal1
        · simp only [hbr, ↓reduceIte]
          have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
            have : 0 < (C \ M).card := Finset.card_pos.mpr hU
            exact_mod_cast this
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hUpos))
          apply Finset.sum_le_sum; intro e heU
          obtain ⟨hc1, hm1, hcsm1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
          exact ih (t + 1) _ _ _ c hc1 hm1 hcsm1 hM1xs hal1

/-- Single-phase master theorem for Predictive Marker:
    pmPhaseExpectedCost ≤ q * F((∑_{z ∈ S} err z) / q). -/
theorem pmPhaseExpectedCost_le_F {α : Type} [DecidableEq α] {k : ℕ}
    {ℓ : ℝ → ℝ → ℝ} (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    {θ : ℝ} {F : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    (hcond : ChainBoundCond ℓ k θ F)
    (arr : α → ℕ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) (hSk : S.card = k)
    (t₀ : ℕ) (xs : List α) (hxs_le : xs.toFinset.card ≤ k)
    (hal : PhaseArrAlign S ∅ arr t₀ xs) :
    let q := (xs.toFinset \ S).card
    pmPhaseExpectedCost θ p tie S S ∅ (fun _ => 0) xs ≤
      if q = 0 then 0 else (q : ℝ) * F ((∑ z ∈ S, ℓ (arr z) (p z)) / (q : ℝ)) := by
  have hMxs : (∅ ∪ xs.toFinset).card ≤ k := by simpa using hxs_le
  have h1 := pmPhaseExpectedCost_decomp θ p tie htie S xs S ∅ (fun _ => 0) hSk
    (Finset.empty_subset S) (by simp) hMxs
  have h2 := pmPhaseExpectedF_decomp F (fun z => ℓ (arr z) (p z)) θ p tie htie S xs S ∅
    (fun _ => 0) (fun _ => []) (fun _ => false) hSk (Finset.empty_subset S) (by simp) hMxs
  have hv0 : ValidHistState S S ∅ (fun _ => []) (fun _ => false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro s hs <;> simp at hs
  have h3 := pmPhaseExpectedF_le hconc hmono (fun z => hℓ_nn (arr z) (p z)) θ p tie htie S hSk
    xs S ∅ (fun _ => 0) (fun _ => []) (fun _ => false) hSk (Finset.empty_subset S) (by simp) hMxs hv0
  simp only [Finset.sdiff_self, Finset.sum_empty, zero_add, Finset.sdiff_empty, Finset.empty_union] at h1 h2 h3
  have hcle : ∑ c ∈ xs.toFinset \ S, pmCleanChainCost θ p tie S S ∅ (fun _ => 0) c xs ≤
      ∑ c ∈ xs.toFinset \ S, pmCleanChainExpectedF F (fun z => ℓ (arr z) (p z)) θ p tie S S ∅ (fun _ => 0) c xs := by
    apply Finset.sum_le_sum; intro c _
    exact pmCleanChainCost_le_expectedF hℓ_nn hcond arr p tie htie S hSk xs t₀ S ∅ (fun _ => 0) c
      hSk (Finset.empty_subset S) (by simp) hMxs hal
  linarith

/-- A valid Belady tie-breaker that depends only on predictions of elements in U. -/
def IsBeladyRule {α : Type} [DecidableEq α]
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) : Prop :=
  ValidBeladyTie tie ∧
  ∀ (p₁ p₂ : α → ℝ) (U : Finset α) (hU : U.Nonempty),
    (∀ z ∈ U, p₁ z = p₂ z) → tie p₁ U hU = tie p₂ U hU

theorem exists_isBeladyRule {α : Type} [DecidableEq α] :
    ∃ tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α, IsBeladyRule tie := by
  let maxSet : (α → ℝ) → (U : Finset α) → Finset α :=
    fun p U => U.filter (fun e => ∀ z ∈ U, p z ≤ p e)
  have hne : ∀ (p : α → ℝ) (U : Finset α), U.Nonempty → (maxSet p U).Nonempty := by
    intro p U hU
    obtain ⟨e, heU, hmax⟩ := Finset.exists_max_image U p hU
    exact ⟨e, Finset.mem_filter.mpr ⟨heU, hmax⟩⟩
  let tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α :=
    fun p U hU => (hne p U hU).choose
  refine ⟨tie, ?_, ?_⟩
  · intro p U hU
    have hmem := (hne p U hU).choose_spec
    exact Finset.mem_filter.mp hmem
  · intro p₁ p₂ U hU heq
    have hset : maxSet p₁ U = maxSet p₂ U := by
      ext e
      simp only [maxSet, Finset.mem_filter]
      constructor
      · rintro ⟨heU, hm⟩
        refine ⟨heU, fun z hz => ?_⟩
        rw [← heq z hz, ← heq e heU]; exact hm z hz
      · rintro ⟨heU, hm⟩
        refine ⟨heU, fun z hz => ?_⟩
        rw [heq z hz, heq e heU]; exact hm z hz
    have hch : ∀ {s₁ s₂ : Finset α} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
        s₁ = s₂ → h₁.choose = h₂.choose := by
      rintro s _ h₁ h₂ rfl; rfl
    exact hch _ _ hset

/-- Extra structural properties of takePhase: final set equals M ∪ pref.toFinset, and the head of rest is not in it. -/
theorem takePhase_extra {α : Type} [DecidableEq α] (k : ℕ) :
    ∀ (xs : List α) (M : Finset α),
      let r := takePhase k M xs
      r.2.2 = M ∪ r.1.toFinset ∧
      ∀ y ys, r.2.1 = y :: ys → y ∉ r.2.2 := by
  intro xs
  induction xs with
  | nil => intro M; simp [takePhase]
  | cons x xs ih =>
    intro M
    by_cases hxM : x ∈ M
    · have hih := ih M
      simp only [takePhase, hxM, ↓reduceIte, List.toFinset_cons] at hih ⊢
      refine ⟨?_, hih.2⟩
      rw [hih.1]
      ext z; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (hzM | hz1); exact Or.inl hzM; exact Or.inr (Or.inr hz1)
      · rintro (hzM | (rfl | hz1)); exact Or.inl hzM; exact Or.inl hxM; exact Or.inr hz1
    · by_cases hMcard : M.card = k
      · simp only [takePhase, hxM, hMcard, ↓reduceIte, List.toFinset_nil, Finset.union_empty]
        refine ⟨trivial, ?_⟩
        intro y ys hEq
        have hxy : x = y := (List.cons.inj hEq).1
        rwa [← hxy]
      · have hih := ih (insert x M)
        simp only [takePhase, hxM, hMcard, ↓reduceIte, List.toFinset_cons] at hih ⊢
        refine ⟨?_, hih.2⟩
        rw [hih.1]
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto

/-- Largest index j < t₀ where σ[j]? = some e (or 0 if none). -/
def lastIdx {α : Type} [DecidableEq α] (σ : List α) (t₀ : ℕ) (e : α) : ℕ :=
  match (List.range t₀).reverse.find? (fun j => decide (σ[j]? = some e)) with
  | some j => j
  | none => 0

/-- Error of predictor h on the elements of S (using their last arrival before t₀). -/
def phasePredError {α : Type} [DecidableEq α] (ℓ : ℝ → ℝ → ℝ) (σ : List α) (h : ℕ → ℝ)
    (t₀ : ℕ) (S : Finset α) : ℝ :=
  ∑ e ∈ S, ℓ (nextArrival σ (lastIdx σ t₀ e)) (h (lastIdx σ t₀ e))

theorem lastIdx_props {α : Type} [DecidableEq α] (σ : List α) (t₀ : ℕ) (e : α)
    {t_prev : ℕ} (hex : ∃ j, t_prev ≤ j ∧ j < t₀ ∧ σ[j]? = some e) :
    t_prev ≤ lastIdx σ t₀ e ∧ lastIdx σ t₀ e < t₀ ∧
    σ[lastIdx σ t₀ e]? = some e ∧
    (∀ j, lastIdx σ t₀ e < j → j < t₀ → σ[j]? ≠ some e) := by
  unfold lastIdx
  set L := (List.range t₀).reverse
  have hne_find : ∃ j, L.find? (fun j => decide (σ[j]? = some e)) = some j := by
    rcases hex with ⟨j₀, _, hj₀_lt, hj₀_eq⟩
    have hj₀_mem : j₀ ∈ L := List.mem_reverse.mpr (List.mem_range.mpr hj₀_lt)
    have hpred : (fun j => decide (σ[j]? = some e)) j₀ = true := by simp [hj₀_eq]
    cases hfind : L.find? (fun j => decide (σ[j]? = some e)) with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind j₀ hj₀_mem
      simp [hj₀_eq] at hfalse
    | some j => exact ⟨j, rfl⟩
  rcases hne_find with ⟨j, hj⟩
  rw [hj]
  have hiff := List.find?_eq_some_iff_getElem.mp hj
  rcases hiff with ⟨hpj, idx, hidx, hget, hbefore⟩
  have hj_eq : σ[j]? = some e := of_decide_eq_true hpj
  have hL_len : L.length = t₀ := by simp [L]
  have hidx_lt : idx < t₀ := by omega
  have hj_val : j = t₀ - 1 - idx := by
    have h1 : L[idx]'hidx = (List.range t₀)[t₀ - 1 - idx]'(by simp; omega) := by
      simp only [L, List.getElem_reverse, List.length_range]
    rw [List.getElem_range] at h1
    rw [← hget, h1]
  have hj_lt : j < t₀ := by omega
  have hmax : ∀ m, j < m → m < t₀ → σ[m]? ≠ some e := by
    intro m hjm hmt hmeq
    let idx' := t₀ - 1 - m
    have hidx'_lt : idx' < idx := by omega
    have hget' : L[idx']'(by omega) = m := by
      simp only [L, List.getElem_reverse, List.length_range, List.getElem_range, idx']
      omega
    have hbf := hbefore idx' hidx'_lt
    rw [hget'] at hbf
    simp [hmeq] at hbf
  have hj_ge : t_prev ≤ j := by
    rcases hex with ⟨j₀, hj₀_ge, hj₀_lt, hj₀_eq⟩
    by_contra hlt
    exact hmax j₀ (by omega) hj₀_lt hj₀_eq
  exact ⟨hj_ge, hj_lt, hj_eq, hmax⟩

theorem storedPred_eq_of_lastIdx {α : Type} [DecidableEq α] (σ : List α) (h : ℕ → ℝ)
    {t₀ j : ℕ} {e : α} (hj_lt : j < t₀) (hj_eq : σ[j]? = some e)
    (hmax : ∀ m, j < m → m < t₀ → σ[m]? ≠ some e) :
    storedPred σ h t₀ e = h j := by
  have haux : ∀ d, j + 1 + d ≤ t₀ → storedPred σ h (j + 1 + d) e = h j := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero, storedPred, hj_eq, Function.update_self]
    | succ d ih =>
      intro hle
      have h1 : j + 1 + (d + 1) = (j + 1 + d) + 1 := by omega
      rw [h1, storedPred]
      have hne : σ[j + 1 + d]? ≠ some e := hmax (j + 1 + d) (by omega) (by omega)
      cases hget : σ[j + 1 + d]? with
      | none => dsimp only; exact ih (by omega)
      | some y =>
        dsimp only
        have hey : e ≠ y := fun hEq => hne (by rw [hget, hEq])
        rw [Function.update_of_ne hey]
        exact ih (by omega)
  have hd : j + 1 + (t₀ - (j + 1)) = t₀ := by omega
  rw [← hd]
  exact haux (t₀ - (j + 1)) (by omega)

theorem list_idxOf_le_of_getElem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (y : α), l[i]'hi = y → l.idxOf y ≤ i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a as ih =>
    intro i hi y hy
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hy
      rw [List.idxOf_cons_eq as hy]
    | succ i =>
      simp only [List.getElem_cons_succ] at hy
      by_cases hay : a = y
      · rw [List.idxOf_cons_eq as hay]; exact Nat.zero_le _
      · rw [List.idxOf_cons_ne as hay]
        exact Nat.succ_le_succ (ih i (by simp at hi; omega) y hy)

theorem lastIdx_phaseArrAlign {α : Type} [DecidableEq α] (σ : List α)
    {t_prev t₀ : ℕ} {S : Finset α} {xs rest : List α}
    (ht₀ : t₀ ≤ σ.length)
    (hdrop : σ.drop t₀ = xs ++ rest)
    (hS_prev : ∀ e ∈ S, ∃ j, t_prev ≤ j ∧ j < t₀ ∧ σ[j]? = some e) :
    PhaseArrAlign S ∅ (fun e => nextArrival σ (lastIdx σ t₀ e)) t₀ xs := by
  have hlen_le : t₀ + xs.length ≤ σ.length := by
    have h1 := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append] at h1
    omega
  have hget_xs : ∀ i (hi : i < xs.length), σ[t₀ + i]? = some (xs[i]'hi) := by
    intro i hi
    have h1 : (σ.drop t₀)[i]? = some (xs[i]'hi) := by
      rw [hdrop, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    rwa [List.getElem?_drop] at h1
  refine ⟨?_, ?_⟩
  · intro y hyS _ hyxs
    dsimp only
    obtain ⟨_, hj_lt, hj_eq, hj_max⟩ := lastIdx_props σ t₀ y (hS_prev y hyS)
    have hidx_lt : xs.idxOf y < xs.length := List.idxOf_lt_length_of_mem hyxs
    have ht_lt : t₀ + xs.idxOf y < σ.length := by omega
    apply nextArrival_eq_of_first ht_lt (by omega)
    · rw [hget_xs (xs.idxOf y) hidx_lt, List.getElem_idxOf hidx_lt, hj_eq]
    · intro u hu1 hu2
      by_cases hu_t₀ : u < t₀
      · rw [hj_eq]; exact hj_max u hu1 hu_t₀
      · have hd_lt : u - t₀ < xs.idxOf y := by omega
        have hd_len : u - t₀ < xs.length := by omega
        have hu_eq : t₀ + (u - t₀) = u := by omega
        rw [← hu_eq, hget_xs (u - t₀) hd_len, hj_eq]
        intro hEq
        have hyeq : xs[u - t₀]'hd_len = y := Option.some.inj hEq
        have hle_idx : xs.idxOf y ≤ u - t₀ :=
          list_idxOf_le_of_getElem xs (u - t₀) hd_len y hyeq
        omega
  · intro y hyS _ hyxs
    dsimp only
    obtain ⟨_, hj_lt, hj_eq, hj_max⟩ := lastIdx_props σ t₀ y (hS_prev y hyS)
    unfold nextArrival
    cases hfind : (List.range σ.length).find? (fun t => decide (lastIdx σ t₀ y < t ∧ σ[t]? = σ[lastIdx σ t₀ y]?)) with
    | none => exact hlen_le
    | some u =>
      dsimp only
      have hiff := List.find?_eq_some_iff_getElem.mp hfind
      have hpu : lastIdx σ t₀ y < u ∧ σ[u]? = σ[lastIdx σ t₀ y]? := of_decide_eq_true hiff.1
      rw [hj_eq] at hpu
      by_contra hlt
      by_cases hu_t₀ : u < t₀
      · exact hj_max u hpu.1 hu_t₀ hpu.2
      · have hd_len : u - t₀ < xs.length := by omega
        have hu_eq : t₀ + (u - t₀) = u := by omega
        rw [← hu_eq, hget_xs (u - t₀) hd_len] at hpu
        have hyeq : xs[u - t₀]'hd_len = y := Option.some.inj hpu.2
        exact hyxs (hyeq ▸ List.getElem_mem hd_len)

theorem phasePredError_le_slice {α : Type} [DecidableEq α]
    {ℓ : ℝ → ℝ → ℝ} (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    (σ : List α) (h : ℕ → ℝ) {t_prev t₀ : ℕ} {S : Finset α}
    (hS_prev : ∀ e ∈ S, ∃ j, t_prev ≤ j ∧ j < t₀ ∧ σ[j]? = some e) :
    phasePredError ℓ σ h t₀ S ≤
      ∑ i ∈ Finset.Ico t_prev t₀, ℓ (nextArrival σ i) (h i) := by
  unfold phasePredError
  have hinj : Set.InjOn (fun e => lastIdx σ t₀ e) (S : Set α) := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    obtain ⟨_, _, h1, _⟩ := lastIdx_props σ t₀ e₁ (hS_prev e₁ he₁)
    obtain ⟨_, _, h2, _⟩ := lastIdx_props σ t₀ e₂ (hS_prev e₂ he₂)
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have himg_sub : S.image (fun e => lastIdx σ t₀ e) ⊆ Finset.Ico t_prev t₀ := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨e, heS, rfl⟩
    obtain ⟨h1, h2, _, _⟩ := lastIdx_props σ t₀ e (hS_prev e heS)
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  rw [← Finset.sum_image (f := fun i => ℓ (nextArrival σ i) (h i)) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun i _ _ => hℓ_nn _ _)

noncomputable def pmWarmupRest {α : Type} [DecidableEq α] (k : ℕ) (θ : ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ)
    (t : ℕ) (D : Finset α) : List α → ℝ
  | [] => 0
  | y :: ys => pmExpectedCostAux k θ tie σ h t D D ∅ (fun _ => 0) (y :: ys)

noncomputable def pmPhaseRest {α : Type} [DecidableEq α] (k : ℕ) (θ : ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ)
    (t : ℕ) (D : Finset α) : List α → ℝ
  | [] => 0
  | y :: ys => pmExpectedCostAux k θ tie σ h t D ∅ D (fun _ => 0) (y :: ys)

theorem pmExpectedCostAux_warmup_split {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (θ : ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) :
    ∀ (xs : List α) (t : ℕ) (M : Finset α),
      M.card ≤ k →
      let r := takePhase k M xs
      pmExpectedCostAux k θ tie σ h t M M ∅ (fun _ => 0) xs =
        ((r.2.2 \ M).card : ℝ) + pmWarmupRest k θ tie σ h (t + r.1.length) r.2.2 r.2.1 := by
  intro xs
  induction xs with
  | nil => intro t M _; simp [takePhase, pmExpectedCostAux, pmWarmupRest]
  | cons x xs ih =>
    intro t M hMk
    by_cases hxM : x ∈ M
    · have hih := ih (t + 1) M hMk
      simp only [takePhase, hxM, ↓reduceIte, pmExpectedCostAux, List.length_cons,
        Finset.insert_eq_of_mem hxM] at hih ⊢
      have heq : t + 1 + (takePhase k M xs).1.length = t + ((takePhase k M xs).1.length + 1) := by omega
      simpa only [heq] using hih
    · by_cases hMcard : M.card = k
      · have hr : takePhase k M (x :: xs) = ([], x :: xs, M) := by simp [takePhase, hxM, hMcard]
        dsimp only
        rw [hr]
        simp [pmWarmupRest]
      · have hMlt : M.card < k := by omega
        have hM1le : (insert x M).card ≤ k := by rw [Finset.card_insert_of_notMem hxM]; omega
        have hih := ih (t + 1) (insert x M) hM1le
        have hpr := takePhase_props hk xs (insert x M) ∅ hM1le
        have hxD : x ∈ (takePhase k (insert x M) xs).2.2 := hpr.1 (Finset.mem_insert_self x M)
        have hcard_eq : (((takePhase k (insert x M) xs).2.2 \ M).card : ℝ) =
            1 + (((takePhase k (insert x M) xs).2.2 \ insert x M).card : ℝ) := by
          have hx_in : x ∈ (takePhase k (insert x M) xs).2.2 \ M := Finset.mem_sdiff.mpr ⟨hxD, hxM⟩
          have heq : (takePhase k (insert x M) xs).2.2 \ insert x M =
              ((takePhase k (insert x M) xs).2.2 \ M).erase x := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hx_in]
          have hpos : 1 ≤ ((takePhase k (insert x M) xs).2.2 \ M).card := Finset.one_le_card.mpr ⟨x, hx_in⟩
          rw [Nat.cast_sub hpos]; push_cast; ring
        simp only [takePhase, hxM, hMcard, ↓reduceIte, pmExpectedCostAux, hMlt, List.length_cons]
        have heq_t : t + 1 + (takePhase k (insert x M) xs).1.length =
            t + ((takePhase k (insert x M) xs).1.length + 1) := by omega
        dsimp only at hih
        rw [hcard_eq, hih, heq_t, ← add_assoc]

theorem pmExpectedCostAux_reset_eq {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (θ : ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (t : ℕ) (C S : Finset α) (clen : α → ℕ)
    (y : α) (ys : List α) (hCk : C.card = k) (hyC : y ∉ C) :
    pmExpectedCostAux k θ tie σ h t C C S clen (y :: ys) =
      pmExpectedCostAux k θ tie σ h t C ∅ C (fun _ => 0) (y :: ys) := by
  have h0ne : (∅ : Finset α).card ≠ k := by simp; omega
  rw [pmExpectedCostAux, if_neg hyC, pmExpectedCostAux, if_neg hyC]
  simp only [hCk, lt_self_iff_false, h0ne, ↓reduceIte]

theorem pmExpectedCostAux_phase_split {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (θ : ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : IsBeladyRule tie) (σ : List α) (h : ℕ → ℝ) (t₀ : ℕ) (S : Finset α) :
    ∀ (pref : List α) (rest : List α) (t : ℕ) (C M : Finset α) (clen : α → ℕ),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ pref.toFinset).card ≤ k →
      (rest ≠ [] → (M ∪ pref.toFinset).card = k ∧ ∀ y ys, rest = y :: ys → y ∉ M ∪ pref.toFinset) →
      (∀ z ∈ C \ M, storedPred σ h t z = storedPred σ h t₀ z) →
      (∀ i (hi : i < pref.length), σ[t + i]? = some (pref[i]'hi)) →
      pmExpectedCostAux k θ tie σ h t C M S clen (pref ++ rest) =
        pmPhaseExpectedCost θ (storedPred σ h t₀) tie S C M clen pref +
        pmPhaseRest k θ tie σ h (t + pref.length) (M ∪ pref.toFinset) rest := by
  intro pref
  induction pref with
  | nil =>
    intro rest t C M clen hCk hMC _ _ hrest _ _
    simp only [List.nil_append, pmPhaseExpectedCost, zero_add, List.length_nil, Nat.add_zero,
      List.toFinset_nil, Finset.union_empty]
    cases rest with
    | nil => simp [pmExpectedCostAux, pmPhaseRest]
    | cons y ys =>
      simp only [List.toFinset_nil, Finset.union_empty] at hrest
      obtain ⟨hMk, hyM⟩ := hrest (by simp)
      have hCM : C = M := (Finset.eq_of_subset_of_card_le hMC (by omega)).symm
      rw [hCM, pmPhaseRest]
      exact pmExpectedCostAux_reset_eq hk θ tie σ h t M S clen y ys hMk (hyM y ys rfl)
  | cons x xs ih =>
    intro rest t C M clen hCk hMC hCSM hMxs hrest hpred hmatch
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have hrest1 : rest ≠ [] → (insert x M ∪ xs.toFinset).card = k ∧
        ∀ y ys, rest = y :: ys → y ∉ insert x M ∪ xs.toFinset := by
      rwa [← hUnion]
    have hmatch_head : σ[t]? = some x := by
      have h1 := hmatch 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using h1
    have hmatch_tail : ∀ i (hi : i < xs.length), σ[(t + 1) + i]? = some (xs[i]'hi) := by
      intro i hi
      have h1 := hmatch (i + 1) (by simp; omega)
      have heq : t + (i + 1) = (t + 1) + i := by omega
      simpa only [heq, List.getElem_cons_succ] using h1
    have hpred_step : ∀ z ∈ C \ insert x M, storedPred σ h (t + 1) z = storedPred σ h t₀ z := by
      intro z hz
      have hzx : z ≠ x := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _)
      have hzU : z ∈ C \ M := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hz).1, fun hm => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem hm)⟩
      rw [storedPred, hmatch_head]
      dsimp only
      rw [Function.update_of_ne hzx]
      exact hpred z hzU
    simp only [List.cons_append, List.length_cons]
    have heq_t : (t + 1) + xs.length = t + (xs.length + 1) := by omega
    by_cases hxC : x ∈ C
    · rw [pmExpectedCostAux, if_pos hxC, pmPhaseExpectedCost, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      rw [ih rest (t + 1) C (insert x M) clen hCk (Finset.insert_subset hxC hMC) hCSM1
        hM1xs hrest1 hpred_step hmatch_tail, hUnion, heq_t]
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hMne : M.card ≠ k := by
        intro hMk
        have hCM : C = M := (Finset.eq_of_subset_of_card_le hMC (by omega)).symm
        rw [hCM] at hU; simp at hU
      have htie_eq : tie (storedPred σ h t) (C \ M) hU = tie (storedPred σ h t₀) (C \ M) hU :=
        htie.2 (storedPred σ h t) (storedPred σ h t₀) (C \ M) hU hpred
      rw [pmExpectedCostAux, if_neg hxC, pmPhaseExpectedCost, if_neg hxC]
      simp only [hCk, lt_self_iff_false, hMne, ↓reduceIte, dif_pos hU, htie_eq]
      have hper_e : ∀ e ∈ C \ M,
          pmExpectedCostAux k θ tie σ h (t + 1) (insert x (C.erase e)) (insert x M) S
            (Function.update clen e (if x ∉ S then 1 else clen x + 1)) (xs ++ rest) =
          pmPhaseExpectedCost θ (storedPred σ h t₀) tie S (insert x (C.erase e)) (insert x M)
            (Function.update clen e (if x ∉ S then 1 else clen x + 1)) xs +
          pmPhaseRest k θ tie σ h (t + (xs.length + 1)) (M ∪ (x :: xs).toFinset) rest := by
        intro e heU
        obtain ⟨hc1, hm1, hcsm1, hsdiff1, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
        have hpred1 : ∀ z ∈ insert x (C.erase e) \ insert x M,
            storedPred σ h (t + 1) z = storedPred σ h t₀ z := by
          intro z hz
          rw [hsdiff1] at hz
          have hzU : z ∈ C \ M := Finset.mem_of_mem_erase hz
          have hzx : z ≠ x := fun h => hxC (h ▸ (Finset.mem_sdiff.mp hzU).1)
          rw [storedPred, hmatch_head]
          dsimp only
          rw [Function.update_of_ne hzx]
          exact hpred z hzU
        have h0 := ih rest (t + 1) _ _ (Function.update clen e (if x ∉ S then 1 else clen x + 1))
          hc1 hm1 hcsm1 hM1xs hrest1 hpred1 hmatch_tail
        rw [hUnion, ← heq_t]
        exact h0
      by_cases hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ θ
      · simp only [hbr, ↓reduceIte]
        rw [hper_e _ (htie.1 _ _ hU).1, ← add_assoc]
      · simp only [hbr, ↓reduceIte]
        rw [Finset.sum_congr rfl hper_e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hUpos : (0 : ℝ) < ((C \ M).card : ℝ) := by
          have : 0 < (C \ M).card := Finset.card_pos.mpr hU
          exact_mod_cast this
        have hne : ((C \ M).card : ℝ) ≠ 0 := ne_of_gt hUpos
        have halg : ∀ (u a b : ℝ), u ≠ 0 → 1 + u⁻¹ * (a + u * b) = 1 + u⁻¹ * a + b := fun u a b hu => by
          field_simp [hu]; ring
        exact halg _ _ _ hne

/-- Phase-by-phase sum of q_r * F(η_r / q_r) along takePhase, starting from full cache S at offset t₀. -/
noncomputable def phaseSumAux {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ)
    (σ : List α) (h : ℕ → ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → Finset α → List α → ℝ
  | 0, _, _, _ => 0
  | _, _, _, [] => 0
  | n + 1, t₀, S, x :: xs =>
    let r := takePhase k ∅ (x :: xs)
    let q := (r.2.2 \ S).card
    let term := if q = 0 then 0 else (q : ℝ) * F (phasePredError ℓ σ h t₀ S / (q : ℝ))
    term +
      match r.2.1 with
      | [] => 0
      | y :: ys => phaseSumAux k ℓ σ h F n (t₀ + r.1.length) r.2.2 (y :: ys)

/-- Phase-by-phase locality numerator ∑_r cl(r, σ) * F(η_{ℓ, r}) (for Theorem 4.2). -/
noncomputable def phaseLocalityAux {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ)
    (σ : List α) (h : ℕ → ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → Finset α → List α → ℝ
  | 0, _, _, _ => 0
  | _, _, _, [] => 0
  | n + 1, t₀, S, x :: xs =>
    let r := takePhase k ∅ (x :: xs)
    let q := (r.2.2 \ S).card
    let term := (q : ℝ) * F (phasePredError ℓ σ h t₀ S)
    term +
      match r.2.1 with
      | [] => 0
      | y :: ys => phaseLocalityAux k ℓ σ h F n (t₀ + r.1.length) r.2.2 (y :: ys)

noncomputable def phaseLocalityNum {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ)
    (σ : List α) (h : ℕ → ℝ) (F : ℝ → ℝ) : ℝ :=
  match σ with
  | [] => 0
  | x :: xs =>
    let r := takePhase k ∅ (x :: xs)
    (r.2.2.card : ℝ) * F 0 +
      match r.2.1 with
      | [] => 0
      | y :: ys => phaseLocalityAux k ℓ σ h F (y :: ys).length r.1.length r.2.2 (y :: ys)

/-- Combining two concave weighted terms: w₁ * F(a₁ / w₁) + w₂ * F(a₂ / w₂) ≤ (w₁ + w₂) * F((a₁ + a₂) / (w₁ + w₂)). -/
theorem concave_combine_two {F : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    {w₁ w₂ a₁ a₂ B : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ ≤ B) :
    (if w₁ = 0 then 0 else w₁ * F (a₁ / w₁)) + (if w₂ = 0 then 0 else w₂ * F (a₂ / w₂)) ≤
      if w₁ + w₂ = 0 then 0 else (w₁ + w₂) * F (B / (w₁ + w₂)) := by
  by_cases h1 : w₁ = 0
  · by_cases h2 : w₂ = 0
    · simp [h1, h2]
    · simp only [h1, ↓reduceIte, zero_add, h2]
      have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hw₂ (Ne.symm h2)
      apply mul_le_mul_of_nonneg_left _ hw₂
      exact hmono (div_nonneg ha₂ hw₂) (div_nonneg (by linarith) hw₂)
        (div_le_div_of_nonneg_right (by linarith) hw₂)
  · by_cases h2 : w₂ = 0
    · simp only [h1, h2, ↓reduceIte, add_zero]
      have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm h1)
      apply mul_le_mul_of_nonneg_left _ hw₁
      exact hmono (div_nonneg ha₁ hw₁) (div_nonneg (by linarith) hw₁)
        (div_le_div_of_nonneg_right (by linarith) hw₁)
    · have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm h1)
      have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hw₂ (Ne.symm h2)
      have h12_pos : 0 < w₁ + w₂ := by linarith
      have h12_ne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
      simp only [h1, h2, h12_ne, ↓reduceIte]
      have hconc2 := hconc.2 (div_nonneg ha₁ hw₁) (div_nonneg ha₂ hw₂)
        (div_nonneg hw₁ (le_of_lt h12_pos)) (div_nonneg hw₂ (le_of_lt h12_pos))
        (by field_simp [h12_ne])
      simp only [smul_eq_mul] at hconc2
      have harg : w₁ / (w₁ + w₂) * (a₁ / w₁) + w₂ / (w₁ + w₂) * (a₂ / w₂) = (a₁ + a₂) / (w₁ + w₂) := by
        field_simp [h1, h2, h12_ne]
      rw [harg] at hconc2
      have hF_le : F ((a₁ + a₂) / (w₁ + w₂)) ≤ F (B / (w₁ + w₂)) :=
        hmono (div_nonneg (by linarith) (le_of_lt h12_pos))
          (div_nonneg (by linarith) (le_of_lt h12_pos))
          (div_le_div_of_nonneg_right hsum (le_of_lt h12_pos))
      have hmul := mul_le_mul_of_nonneg_left (le_trans hconc2 hF_le) (le_of_lt h12_pos)
      have hlhs : (w₁ + w₂) * (w₁ / (w₁ + w₂) * F (a₁ / w₁) + w₂ / (w₁ + w₂) * F (a₂ / w₂)) =
          w₁ * F (a₁ / w₁) + w₂ * F (a₂ / w₂) := by
        field_simp [h12_ne]
      linarith

theorem pmExpectedCostAux_le_phaseSum {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℓ : ℝ → ℝ → ℝ} (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    {θ : ℝ} {F : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    (hcond : ChainBoundCond ℓ k θ F)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (htie : IsBeladyRule tie)
    (σ : List α) (h : ℕ → ℝ) :
    ∀ (n : ℕ) (t_prev t₀ : ℕ) (S : Finset α) (xs : List α),
      xs.length ≤ n → S.card = k → t_prev ≤ t₀ → t₀ ≤ σ.length →
      σ.drop t₀ = xs →
      (∀ e ∈ S, ∃ j, t_prev ≤ j ∧ j < t₀ ∧ σ[j]? = some e) →
      pmExpectedCostAux k θ tie σ h t₀ S ∅ S (fun _ => 0) xs ≤
        phaseSumAux k ℓ σ h F n t₀ S xs ∧
      phaseSumAux k ℓ σ h F n t₀ S xs ≤
        (if cleanCount k S xs = 0 then 0 else
          (cleanCount k S xs : ℝ) * F ((∑ i ∈ Finset.Ico t_prev σ.length, ℓ (nextArrival σ i) (h i)) / (cleanCount k S xs : ℝ))) ∧
      phaseSumAux k ℓ σ h F n t₀ S xs ≤ phaseLocalityAux k ℓ σ h F n t₀ S xs := by
  intro n
  induction n with
  | zero =>
    intro t_prev t₀ S xs hlen _ _ _ _ _
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs; simp [pmExpectedCostAux, phaseSumAux, phaseLocalityAux, cleanCount, cleanCountFrom]
  | succ n ih =>
    intro t_prev t₀ S xs hlen hSk htp ht₀ hdrop hS_prev
    rcases xs with _ | ⟨x, xs'⟩
    · simp [pmExpectedCostAux, phaseSumAux, phaseLocalityAux, cleanCount, cleanCountFrom]
    · set r := takePhase k ∅ (x :: xs')
      have hpr := takePhase_props hk (x :: xs') ∅ S (by simp)
      have hex := takePhase_extra k (x :: xs') ∅
      have happ : r.1 ++ r.2.1 = x :: xs' := takePhase_append k (x :: xs') ∅
      have hdrop_app : σ.drop t₀ = r.1 ++ r.2.1 := hdrop.trans happ.symm
      have hr1_ne : r.1 ≠ [] := by
        simp only [r, takePhase, Finset.notMem_empty, ↓reduceIte]
        have h0ne : (0 : ℕ) ≠ k := by omega
        simp [h0ne]
      have hr22_eq : r.2.2 = r.1.toFinset := by simpa only [Finset.empty_union] using hex.1
      have hr1_card : r.1.toFinset.card ≤ k := by rw [← hr22_eq]; exact hpr.2.1
      have hmatch : ∀ i (hi : i < r.1.length), σ[t₀ + i]? = some (r.1[i]'hi) := by
        intro i hi
        have h1 : (σ.drop t₀)[i]? = some (r.1[i]'hi) := by
          rw [hdrop_app, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
        rwa [List.getElem?_drop] at h1
      have hrest_cond : r.2.1 ≠ [] → (∅ ∪ r.1.toFinset).card = k ∧
          ∀ y ys, r.2.1 = y :: ys → y ∉ ∅ ∪ r.1.toFinset := by
        intro hne
        rw [Finset.empty_union, ← hr22_eq]
        exact ⟨hpr.2.2.2.1 hne, hex.2⟩
      have hsplit := pmExpectedCostAux_phase_split hk θ tie htie σ h t₀ S r.1 r.2.1 t₀ S ∅ (fun _ => 0)
        hSk (Finset.empty_subset S) (by simp) (by simpa using hr1_card) hrest_cond
        (fun _ _ => rfl) hmatch
      rw [happ, Finset.empty_union, ← hr22_eq] at hsplit
      have hal := lastIdx_phaseArrAlign σ ht₀ hdrop_app hS_prev
      have hph := pmPhaseExpectedCost_le_F hℓ_nn hconc hmono hcond
        (fun e => nextArrival σ (lastIdx σ t₀ e)) (storedPred σ h t₀) tie htie.1 S hSk t₀ r.1 hr1_card hal
      have herr_eq : ∑ z ∈ S, ℓ (nextArrival σ (lastIdx σ t₀ z)) (storedPred σ h t₀ z) =
          phasePredError ℓ σ h t₀ S := by
        unfold phasePredError
        apply Finset.sum_congr rfl; intro z hz
        obtain ⟨_, hj_lt, hj_eq, hj_max⟩ := lastIdx_props σ t₀ z (hS_prev z hz)
        rw [storedPred_eq_of_lastIdx σ h hj_lt hj_eq hj_max]
      rw [herr_eq, ← hr22_eq] at hph
      have hslice : phasePredError ℓ σ h t₀ S ≤ ∑ i ∈ Finset.Ico t_prev t₀, ℓ (nextArrival σ i) (h i) :=
        phasePredError_le_slice hℓ_nn σ h hS_prev
      have hη_nn : 0 ≤ phasePredError ℓ σ h t₀ S :=
        Finset.sum_nonneg (fun z _ => hℓ_nn _ _)
      have hq_loc : (if (r.2.2 \ S).card = 0 then (0 : ℝ) else
            ((r.2.2 \ S).card : ℝ) * F (phasePredError ℓ σ h t₀ S / ((r.2.2 \ S).card : ℝ))) ≤
          ((r.2.2 \ S).card : ℝ) * F (phasePredError ℓ σ h t₀ S) := by
        split_ifs with hq0
        · simp [hq0]
        · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hq1 : (1 : ℝ) ≤ ((r.2.2 \ S).card : ℝ) := by exact_mod_cast (by omega : 1 ≤ (r.2.2 \ S).card)
          exact hmono (div_nonneg hη_nn (by linarith)) hη_nn (div_le_self hη_nn hq1)
      have hcc_eq : cleanCount k S (x :: xs') = (r.2.2 \ S).card +
          match r.2.1 with
          | [] => 0
          | y :: ys => cleanCount k r.2.2 (y :: ys) := by
        have h1 := hpr.2.2.2.2
        simp only [Finset.empty_union] at h1
        exact h1
      have hps_unf : phaseSumAux k ℓ σ h F (n + 1) t₀ S (x :: xs') =
          (if (r.2.2 \ S).card = 0 then 0 else ((r.2.2 \ S).card : ℝ) * F (phasePredError ℓ σ h t₀ S / ((r.2.2 \ S).card : ℝ))) +
          match r.2.1 with
          | [] => 0
          | y :: ys => phaseSumAux k ℓ σ h F n (t₀ + r.1.length) r.2.2 (y :: ys) := rfl
      have hloc_unf : phaseLocalityAux k ℓ σ h F (n + 1) t₀ S (x :: xs') =
          ((r.2.2 \ S).card : ℝ) * F (phasePredError ℓ σ h t₀ S) +
          match r.2.1 with
          | [] => 0
          | y :: ys => phaseLocalityAux k ℓ σ h F n (t₀ + r.1.length) r.2.2 (y :: ys) := rfl
      cases hrest : r.2.1 with
      | nil =>
        rw [hps_unf, hloc_unf]
        simp only [hrest, pmPhaseRest, add_zero] at hsplit hcc_eq ⊢
        refine ⟨by linarith, ?_, hq_loc⟩
        rw [hcc_eq]
        split_ifs with hq0
        · exact le_rfl
        · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hslice_all : ∑ i ∈ Finset.Ico t_prev t₀, ℓ (nextArrival σ i) (h i) ≤
              ∑ i ∈ Finset.Ico t_prev σ.length, ℓ (nextArrival σ i) (h i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right ht₀) (fun i _ _ => hℓ_nn _ _)
          have htot := le_trans hslice hslice_all
          exact hmono (div_nonneg hη_nn (Nat.cast_nonneg _))
            (div_nonneg (le_trans hη_nn htot) (Nat.cast_nonneg _))
            (div_le_div_of_nonneg_right htot (Nat.cast_nonneg _))
      | cons y ys =>
        have hr22_k : r.2.2.card = k := hpr.2.2.2.1 (by rw [hrest]; simp)
        have hlen_ys : (y :: ys).length ≤ n := by
          have h1 : r.1.length + (y :: ys).length = (x :: xs').length := by
            have := congrArg List.length happ; simpa [hrest] using this
          have hpos : 1 ≤ r.1.length := List.length_pos_of_ne_nil hr1_ne
          simp only [List.length_cons] at hlen h1 ⊢; omega
        have ht1_le : t₀ + r.1.length ≤ σ.length := by
          have h1 := congrArg List.length hdrop_app
          simp only [List.length_drop, List.length_append] at h1; omega
        have hdrop1 : σ.drop (t₀ + r.1.length) = y :: ys := by
          rw [← List.drop_drop, hdrop_app, List.drop_left, hrest]
        have hS1_prev : ∀ e ∈ r.2.2, ∃ j, t₀ ≤ j ∧ j < t₀ + r.1.length ∧ σ[j]? = some e := by
          intro e he
          rw [hr22_eq, List.mem_toFinset] at he
          have hidx_lt : r.1.idxOf e < r.1.length := List.idxOf_lt_length_of_mem he
          refine ⟨t₀ + r.1.idxOf e, by omega, by omega, ?_⟩
          rw [hmatch (r.1.idxOf e) hidx_lt, List.getElem_idxOf hidx_lt]
        have hih := ih t₀ (t₀ + r.1.length) r.2.2 (y :: ys) hlen_ys hr22_k (by omega) ht1_le hdrop1 hS1_prev
        rw [hps_unf, hloc_unf]
        simp only [hrest, pmPhaseRest] at hsplit hcc_eq ⊢
        refine ⟨by linarith [hih.1], ?_, by linarith [hih.2.2]⟩
        have hcomb := concave_combine_two hconc hmono
          (w₁ := ((r.2.2 \ S).card : ℝ)) (w₂ := (cleanCount k r.2.2 (y :: ys) : ℝ))
          (a₁ := phasePredError ℓ σ h t₀ S)
          (a₂ := ∑ i ∈ Finset.Ico t₀ σ.length, ℓ (nextArrival σ i) (h i))
          (B := ∑ i ∈ Finset.Ico t_prev σ.length, ℓ (nextArrival σ i) (h i))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hη_nn
          (Finset.sum_nonneg (fun i _ => hℓ_nn _ _))
          (by
            have hcat := Finset.sum_Ico_consecutive (f := fun i => ℓ (nextArrival σ i) (h i)) htp ht₀
            linarith)
        have hcast_cc : (cleanCount k S (x :: xs') : ℝ) =
            ((r.2.2 \ S).card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ) := by
          rw [hcc_eq]; push_cast; ring
        have hq0_iff : (cleanCount k S (x :: xs') = 0) ↔
            ((r.2.2 \ S).card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ) = 0 := by
          rw [← hcast_cc]; exact Nat.cast_eq_zero.symm
        have h2_if : (if cleanCount k r.2.2 (y :: ys) = 0 then (0 : ℝ) else
              (cleanCount k r.2.2 (y :: ys) : ℝ) * F ((∑ i ∈ Finset.Ico t₀ σ.length, ℓ (nextArrival σ i) (h i)) / (cleanCount k r.2.2 (y :: ys) : ℝ))) =
            (if (cleanCount k r.2.2 (y :: ys) : ℝ) = 0 then (0 : ℝ) else
              (cleanCount k r.2.2 (y :: ys) : ℝ) * F ((∑ i ∈ Finset.Ico t₀ σ.length, ℓ (nextArrival σ i) (h i)) / (cleanCount k r.2.2 (y :: ys) : ℝ))) := by
          simp [Nat.cast_eq_zero]
        have h1_if : (if (r.2.2 \ S).card = 0 then (0 : ℝ) else
              ((r.2.2 \ S).card : ℝ) * F (phasePredError ℓ σ h t₀ S / ((r.2.2 \ S).card : ℝ))) =
            (if ((r.2.2 \ S).card : ℝ) = 0 then (0 : ℝ) else
              ((r.2.2 \ S).card : ℝ) * F (phasePredError ℓ σ h t₀ S / ((r.2.2 \ S).card : ℝ))) := by
          simp [Nat.cast_eq_zero]
        have hrhs_if : (if ((r.2.2 \ S).card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ) = 0 then (0 : ℝ) else
              (((r.2.2 \ S).card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ)) *
                F ((∑ i ∈ Finset.Ico t_prev σ.length, ℓ (nextArrival σ i) (h i)) / (((r.2.2 \ S).card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ)))) =
            (if cleanCount k S (x :: xs') = 0 then (0 : ℝ) else
              (cleanCount k S (x :: xs') : ℝ) *
                F ((∑ i ∈ Finset.Ico t_prev σ.length, ℓ (nextArrival σ i) (h i)) / (cleanCount k S (x :: xs') : ℝ))) := by
          rw [← hcast_cc]; simp [Nat.cast_eq_zero]
        rw [h1_if]
        rw [h2_if] at hih
        rw [hrhs_if] at hcomb
        linarith [hih.2.1, hcomb]

/-- Full-sequence global & locality master theorem for Predictive Marker PM(γ). -/
theorem pmExpectedCost_master {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℓ : ℝ → ℝ → ℝ} (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    {γ : ℝ} {F : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    (hcond : ChainBoundCond ℓ k (γ * harmonicNum k) F)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (htie : IsBeladyRule tie)
    (σ : List α) (h : ℕ → ℝ) :
    pmExpectedCost k γ tie σ h ≤
      (if cleanCount k ∅ σ = 0 then 0 else
        (cleanCount k ∅ σ : ℝ) * F (predError ℓ σ h / (cleanCount k ∅ σ : ℝ))) ∧
    pmExpectedCost k γ tie σ h ≤ phaseLocalityNum k ℓ σ h F := by
  unfold pmExpectedCost
  rcases σ with _ | ⟨x, xs'⟩
  · simp [pmExpectedCostAux, phaseLocalityNum, cleanCount, cleanCountFrom]
  · set σ := x :: xs'
    set r := takePhase k ∅ σ
    have hpr := takePhase_props hk σ ∅ ∅ (by simp)
    have hex := takePhase_extra k σ ∅
    have happ : r.1 ++ r.2.1 = σ := takePhase_append k σ ∅
    have hr22_eq : r.2.2 = r.1.toFinset := by simpa only [Finset.empty_union] using hex.1
    have hwarm : pmExpectedCostAux k (γ * harmonicNum k) tie σ h 0 ∅ ∅ ∅ (fun _ => 0) σ =
        (r.2.2.card : ℝ) + pmWarmupRest k (γ * harmonicNum k) tie σ h r.1.length r.2.2 r.2.1 := by
      have h0 := pmExpectedCostAux_warmup_split hk (γ * harmonicNum k) tie σ h σ 0 ∅ (by simp)
      simpa only [Finset.sdiff_empty, Nat.zero_add] using h0
    have hcc_eq : cleanCount k ∅ σ = r.2.2.card +
        match r.2.1 with
        | [] => 0
        | y :: ys => cleanCount k r.2.2 (y :: ys) := by
      have h1 := hpr.2.2.2.2
      simp only [Finset.union_empty, Finset.sdiff_empty] at h1
      exact h1
    have hloc_unf : phaseLocalityNum k ℓ σ h F =
        (r.2.2.card : ℝ) * F 0 +
        match r.2.1 with | [] => 0 | y :: ys => phaseLocalityAux k ℓ σ h F (y :: ys).length r.1.length r.2.2 (y :: ys) := rfl
    have hF0 : 1 ≤ F 0 := hcond.one_le 0 le_rfl
    have hwarm_le : (r.2.2.card : ℝ) ≤ (r.2.2.card : ℝ) * F 0 := by
      have : (0 : ℝ) ≤ (r.2.2.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpred_eq : ∑ i ∈ Finset.Ico 0 σ.length, ℓ (nextArrival σ i) (h i) = predError ℓ σ h := by
      unfold predError
      rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    rw [hloc_unf]
    cases hrest : r.2.1 with
    | nil =>
      simp only [hrest, pmWarmupRest, add_zero] at hwarm hcc_eq ⊢
      rw [hwarm, hcc_eq]
      refine ⟨?_, hwarm_le⟩
      split_ifs with hq0
      · simp [hq0]
      · have hη_nn : 0 ≤ predError ℓ σ h := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
        have hF_le : F 0 ≤ F (predError ℓ σ h / (r.2.2.card : ℝ)) :=
          hmono (le_rfl : (0 : ℝ) ≤ 0) (div_nonneg hη_nn (Nat.cast_nonneg _)) (div_nonneg hη_nn (Nat.cast_nonneg _))
        exact le_trans hwarm_le (mul_le_mul_of_nonneg_left hF_le (Nat.cast_nonneg _))
    | cons y ys =>
      have hr22_k : r.2.2.card = k := hpr.2.2.2.1 (by rw [hrest]; simp)
      have hy_not : y ∉ r.2.2 := hex.2 y ys hrest
      have hreset := pmExpectedCostAux_reset_eq hk (γ * harmonicNum k) tie σ h r.1.length
        r.2.2 ∅ (fun _ => 0) y ys hr22_k hy_not
      simp only [hrest, pmWarmupRest] at hwarm hcc_eq ⊢
      rw [hwarm, hreset]
      have ht1_le : r.1.length ≤ σ.length := by
        have := congrArg List.length happ; simp only [List.length_append] at this; omega
      have hdrop1 : σ.drop r.1.length = y :: ys := by
        rw [← happ, List.drop_left, hrest]
      have hS1_prev : ∀ e ∈ r.2.2, ∃ j, 0 ≤ j ∧ j < r.1.length ∧ σ[j]? = some e := by
        intro e he
        rw [hr22_eq, List.mem_toFinset] at he
        have hidx_lt : r.1.idxOf e < r.1.length := List.idxOf_lt_length_of_mem he
        refine ⟨r.1.idxOf e, Nat.zero_le _, hidx_lt, ?_⟩
        rw [← happ, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf hidx_lt]
      have htail := pmExpectedCostAux_le_phaseSum hk hℓ_nn hconc hmono hcond tie htie σ h
        (y :: ys).length 0 r.1.length r.2.2 (y :: ys) le_rfl hr22_k (Nat.zero_le _) ht1_le hdrop1 hS1_prev
      rw [hpred_eq] at htail
      refine ⟨?_, by linarith [htail.1, htail.2.2]⟩
      have hcomb := concave_combine_two hconc hmono
        (w₁ := (r.2.2.card : ℝ)) (w₂ := (cleanCount k r.2.2 (y :: ys) : ℝ))
        (a₁ := 0) (a₂ := predError ℓ σ h) (B := predError ℓ σ h)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl
        (Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)) (by linarith)
      have hcast_cc : (cleanCount k ∅ σ : ℝ) = (r.2.2.card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ) := by
        rw [hcc_eq]; push_cast; ring
      have h1_eq : (if (r.2.2.card : ℝ) = 0 then (0 : ℝ) else (r.2.2.card : ℝ) * F (0 / (r.2.2.card : ℝ))) =
          (r.2.2.card : ℝ) * F 0 := by
        split_ifs with h0
        · simp [h0]
        · rw [zero_div]
      have h2_if : (if cleanCount k r.2.2 (y :: ys) = 0 then (0 : ℝ) else
            (cleanCount k r.2.2 (y :: ys) : ℝ) * F (predError ℓ σ h / (cleanCount k r.2.2 (y :: ys) : ℝ))) =
          (if (cleanCount k r.2.2 (y :: ys) : ℝ) = 0 then (0 : ℝ) else
            (cleanCount k r.2.2 (y :: ys) : ℝ) * F (predError ℓ σ h / (cleanCount k r.2.2 (y :: ys) : ℝ))) := by
        simp [Nat.cast_eq_zero]
      have hrhs_if : (if (r.2.2.card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ) = 0 then (0 : ℝ) else
            ((r.2.2.card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ)) *
              F (predError ℓ σ h / ((r.2.2.card : ℝ) + (cleanCount k r.2.2 (y :: ys) : ℝ)))) =
          (if cleanCount k ∅ σ = 0 then (0 : ℝ) else
            (cleanCount k ∅ σ : ℝ) * F (predError ℓ σ h / (cleanCount k ∅ σ : ℝ))) := by
        rw [← hcast_cc]; simp [Nat.cast_eq_zero]
      rw [h1_eq, hrhs_if] at hcomb
      rw [h2_if] at htail
      linarith [htail.1, htail.2.1, hcomb]

/-- Direct competitive-ratio corollary: if predError ≤ ε * OPT and OPT > 0, then
    pmExpectedCost ≤ 2 * F ε * OPT. -/
theorem pmExpectedCost_le_two_opt_F {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℓ : ℝ → ℝ → ℝ} (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    {γ : ℝ} {F : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0))
    (hcond : ChainBoundCond ℓ k (γ * harmonicNum k) F)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (htie : IsBeladyRule tie)
    (σ : List α) (h : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hopt_pos : 0 < optCost k ∅ σ)
    (herr : predError ℓ σ h ≤ ε * (optCost k ∅ σ : ℝ)) :
    pmExpectedCost k γ tie σ h ≤ 2 * F ε * (optCost k ∅ σ : ℝ) := by
  have h1 := (pmExpectedCost_master hk hℓ_nn hconc hmono hcond tie htie σ h).1
  have hopt_le_Q : optCost k ∅ σ ≤ cleanCount k ∅ σ :=
    optCost_le_cleanCount hk σ.length σ ∅ le_rfl (by simp)
  have hQ_le_2opt : (cleanCount k ∅ σ : ℝ) / 2 ≤ (optCost k ∅ σ : ℝ) := by
    have h3 : claim_3 := prove_claim_3
    unfold claim_3 at h3
    exact h3 k ∅ σ hk (by simp)
  have hQ_pos : 0 < cleanCount k ∅ σ := lt_of_lt_of_le hopt_pos hopt_le_Q
  have hQ_ne : cleanCount k ∅ σ ≠ 0 := by omega
  simp only [hQ_ne, ↓reduceIte] at h1
  have hQ_rpos : (0 : ℝ) < (cleanCount k ∅ σ : ℝ) := by exact_mod_cast hQ_pos
  have hη_nn : 0 ≤ predError ℓ σ h := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
  have hdiv_le : predError ℓ σ h / (cleanCount k ∅ σ : ℝ) ≤ ε := by
    rw [div_le_iff₀ hQ_rpos]
    have hopt_le_Qr : (optCost k ∅ σ : ℝ) ≤ (cleanCount k ∅ σ : ℝ) := by exact_mod_cast hopt_le_Q
    nlinarith
  have hF_le : F (predError ℓ σ h / (cleanCount k ∅ σ : ℝ)) ≤ F ε :=
    hmono (div_nonneg hη_nn (le_of_lt hQ_rpos)) hε hdiv_le
  have hF_nn : 0 ≤ F ε := le_trans (by norm_num) (hcond.one_le ε hε)
  have hQF : (cleanCount k ∅ σ : ℝ) * F (predError ℓ σ h / (cleanCount k ∅ σ : ℝ)) ≤
      (cleanCount k ∅ σ : ℝ) * F ε :=
    mul_le_mul_of_nonneg_left hF_le (le_of_lt hQ_rpos)
  nlinarith

/-- Helper: Harmonic number H_n ≤ n for all n : ℕ. -/
theorem harmonicNum_le_self (n : ℕ) : harmonicNum n ≤ (n : ℝ) := by
  induction n with
  | zero => simp [harmonicNum_zero]
  | succ n ih =>
    rw [harmonicNum_succ]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast
    linarith

/-- A loss function ℓ has well-defined (finite) spread if for every m ≥ 0,
    some length T forces seqLoss ℓ a b ≥ m for all strictly increasing a and non-increasing b. -/
def HasFiniteSpread (ℓ : ℝ → ℝ → ℝ) : Prop :=
  ∀ m : ℝ, 0 ≤ m → {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
    IsStrictIncInt a → IsNonIncReal b → m ≤ seqLoss ℓ a b}.Nonempty

/-- Concavity and monotonicity of x ↦ min (a + b * g x) c on [0, ∞). -/
theorem concaveOn_min_affine {g : ℝ → ℝ} {a b c : ℝ}
    (hb : 0 ≤ b) (hconc : ConcaveOn ℝ (Set.Ici 0) g) :
    ConcaveOn ℝ (Set.Ici 0) (fun x => min (a + b * g x) c) := by
  have h1 : ConcaveOn ℝ (Set.Ici 0) (fun x => a + b * g x) := by
    refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv => ?_⟩
    have h0 := hconc.2 hx hy hu hv huv
    simp only [smul_eq_mul] at h0 ⊢
    have hmul := mul_le_mul_of_nonneg_left h0 hb
    calc u * (a + b * g x) + v * (a + b * g y)
        = (u + v) * a + b * (u * g x + v * g y) := by ring
      _ = a + b * (u * g x + v * g y) := by rw [huv, one_mul]
      _ ≤ a + b * g (u * x + v * y) := by linarith
  have h2 : ConcaveOn ℝ (Set.Ici 0) (fun _ : ℝ => c) := concaveOn_const c (convex_Ici 0)
  exact h1.inf h2

theorem monotoneOn_min_affine {g : ℝ → ℝ} {a b c : ℝ}
    (hb : 0 ≤ b) (hmono : MonotoneOn g (Set.Ici 0)) :
    MonotoneOn (fun x => min (a + b * g x) c) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply min_le_min _ le_rfl
  have := hmono hx hy hxy
  nlinarith

/-- Concavity & monotonicity of x ↦ (c * x) ^ p for c ≥ 0 and 0 ≤ p ≤ 1 on [0, ∞). -/
theorem concaveOn_mul_rpow {c p : ℝ} (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => (c * x) ^ p) := by
  have hrp : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ p) := Real.concaveOn_rpow hp0 hp1
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hcomb : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  have h1 := hrp.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  rw [Real.mul_rpow hc hx0, Real.mul_rpow hc hy0, Real.mul_rpow hc hcomb]
  have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc p
  nlinarith

theorem monotoneOn_mul_rpow {c p : ℝ} (hc : 0 ≤ c) (hp0 : 0 ≤ p) :
    MonotoneOn (fun x : ℝ => (c * x) ^ p) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow (mul_nonneg hc hx) (mul_le_mul_of_nonneg_left hxy hc) hp0

/-- ChainBoundCond for standard Predictive Marker (γ = 1) with general faithful loss ℓ and spread bound S_ℓ. -/
theorem chainBoundCond_pm_general {ℓ : ℝ → ℝ → ℝ}
    (hℓ_nn : ∀ y yHat, 0 ≤ ℓ y yHat)
    (hℓ_faith : ∀ y yHat, y ≠ yHat → 0 < ℓ y yHat)
    (hℓ_sp : HasFiniteSpread ℓ)
    {S_ℓ : ℝ → ℝ} (hS_bound : ∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m)
    (hS0 : 0 ≤ S_ℓ 0) (hS_mono : MonotoneOn S_ℓ (Set.Ici 0))
    {k : ℕ} (hk : 1 ≤ k) :
    ChainBoundCond ℓ k (1 * harmonicNum k) (fun x => min (1 + 2 * S_ℓ x) (2 * harmonicNum k)) := by
  have hHk : 1 ≤ harmonicNum k := harmonicNum_ge_one hk
  have hfaith' : ∀ x y, ℓ x y = 0 → x = y := fun x y h0 =>
    by_contra fun hne => ne_of_gt (hℓ_faith x y hne) h0
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply le_min
    · have := hS_mono (le_rfl : (0 : ℝ) ≤ 0) hx hx
      linarith
    · linarith
  · intro T a b hT2 hTθ _ ha hb
    have hnn : 0 ≤ seqLoss ℓ a b := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
    have hsp : T ≤ spread ℓ (seqLoss ℓ a b) :=
      spread_length_le_of_faithful hℓ_nn hfaith' (hℓ_sp _ hnn) hT2 ha hb le_rfl
    have hsp_r : (T : ℝ) ≤ S_ℓ (seqLoss ℓ a b) := le_trans (by exact_mod_cast hsp) (hS_bound _ hnn)
    apply le_min
    · have : (0 : ℝ) ≤ S_ℓ (seqLoss ℓ a b) := le_trans hS0 (hS_mono (le_rfl : (0 : ℝ) ≤ 0) hnn hnn)
      linarith
    · linarith
  · intro L m a b hL1 hLθ hθlt hLmk ha hb _
    have hnn : 0 ≤ seqLoss ℓ a b := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
    have hsp : L + 1 ≤ spread ℓ (seqLoss ℓ a b) :=
      spread_length_le_of_faithful hℓ_nn hfaith' (hℓ_sp _ hnn) (by omega) ha hb le_rfl
    have hsp_r : ((L + 1 : ℕ) : ℝ) ≤ S_ℓ (seqLoss ℓ a b) :=
      le_trans (by exact_mod_cast hsp) (hS_bound _ hnn)
    have hHm_le_Hk : harmonicNum (m + 1) ≤ harmonicNum k := harmonicNum_mono (by omega)
    have hL_le_Hk : (L : ℝ) ≤ harmonicNum k := by
      rcases hLθ with h | rfl
      · linarith
      · simpa using hHk
    apply le_min
    · push_cast at hsp_r hθlt
      linarith
    · linarith

/-- Theorem 3.3: For any faithful non-negative loss ℓ with concave non-decreasing spread upper bound S_ℓ,
    the competitive ratio of ε-assisted Predictive Marker is at most 2 * min(1 + 2 S_ℓ(ε), 2 H_k). -/
theorem concaveOn_nonneg_monotoneOn {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hnn : ∀ x, 0 ≤ x → 0 ≤ f x) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  by_contra hlt
  push Not at hlt
  have hxy_lt : x < y := lt_of_le_of_ne hxy (fun h => by subst h; linarith)
  set δ := f x - f y
  have hδ : 0 < δ := by linarith
  have hdx : 0 < y - x := by linarith
  set z := y + (f x / δ + 1) * (y - x)
  have hfx0 : 0 ≤ f x := hnn x hx
  have hfrac : 0 ≤ f x / δ := div_nonneg hfx0 (le_of_lt hδ)
  have hstep_nn : 0 ≤ (f x / δ + 1) * (y - x) := by nlinarith
  have hz0 : 0 ≤ z := by have hy0 : 0 ≤ y := hy; linarith
  have hzx : 0 < z - x := by linarith
  set b := (y - x) / (z - x)
  set a := 1 - b
  have hb0 : 0 ≤ b := div_nonneg (le_of_lt hdx) (le_of_lt hzx)
  have ha0 : 0 ≤ a := by
    have : b ≤ 1 := (div_le_one hzx).mpr (by linarith)
    linarith
  have hab : a + b = 1 := by ring
  have hcomb : a • x + b • z = y := by
    simp only [smul_eq_mul, a, b]
    field_simp [ne_of_gt hzx]
    ring
  have hc := hconc.2 hx hz0 ha0 hb0 hab
  rw [hcomb] at hc
  simp only [smul_eq_mul, a] at hc
  have hfz : 0 ≤ f z := hnn z hz0
  have h1 : δ ≤ b * (f x - f z) := by linarith
  have h2 : δ * (z - x) ≤ (y - x) * (f x - f z) := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hzx)
    have hbmul : b * (f x - f z) * (z - x) = (y - x) * (f x - f z) := by
      simp only [b]; field_simp [ne_of_gt hzx]
    linarith
  have h3 : δ * (z - x) = (f x + 2 * δ) * (y - x) := by
    simp only [z]; field_simp [ne_of_gt hδ]; ring
  nlinarith

def claim_6 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (ε : ℝ),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    IsBeladyRule tie →
    0 ≤ ε → 0 < optCost k ∅ σ →
    predError ℓ σ h ≤ ε * (optCost k ∅ σ : ℝ) →
    pmExpectedCost k 1 tie σ h ≤
      2 * min (1 + 2 * S_ℓ ε) (2 * harmonicNum k) * (optCost k ∅ σ : ℝ)

theorem prove_claim_6 : claim_6 := by
  intro α _ k ℓ S_ℓ tie σ h ε hk hℓ_nn hℓ_faith hℓ_sp hS_bd hS_conc htie hε hopt herr
  have hS_nn : ∀ m, 0 ≤ m → 0 ≤ S_ℓ m := fun m hm => le_trans (Nat.cast_nonneg _) (hS_bd m hm)
  have hS0 : 0 ≤ S_ℓ 0 := hS_nn 0 le_rfl
  have hS_mono : MonotoneOn S_ℓ (Set.Ici 0) := concaveOn_nonneg_monotoneOn hS_conc hS_nn
  exact pmExpectedCost_le_two_opt_F hk hℓ_nn
    (concaveOn_min_affine (a := 1) (b := 2) (c := 2 * harmonicNum k) (by norm_num) hS_conc)
    (monotoneOn_min_affine (a := 1) (b := 2) (c := 2 * harmonicNum k) (by norm_num) hS_mono)
    (chainBoundCond_pm_general hℓ_nn hℓ_faith hℓ_sp hS_bd hS0 hS_mono hk)
    tie htie σ h hε hopt herr

/-- Deterministic chain evaluation helper: when θ = k (pure Belady, no random switch),
    pmChainExpectedF F = F (pmChainExpectedF id) for any function F. -/
theorem pmChainExpectedF_det_eq {α : Type} [DecidableEq α] {k : ℕ}
    (F : ℝ → ℝ) (err : α → ℝ)
    (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (s : α) (hist : List α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → s ∈ S \ C → (M ∪ xs.toFinset).card ≤ k →
      (∀ z ∈ S \ C, clen z ≤ M.card) →
      pmChainExpectedF F err (k : ℝ) p tie S C M clen s hist false xs =
        F (pmChainExpectedF id err (k : ℝ) p tie S C M clen s hist false xs) := by
  intro xs
  induction xs with
  | nil => intro C M clen s hist _ _ _ _ _ _; simp [pmChainExpectedF]
  | cons x xs ih =>
    intro C M clen s hist hCk hMC hCSM hsSC hMxs hcl
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    by_cases hxC : x ∈ C
    · rw [pmChainExpectedF, if_pos hxC, pmChainExpectedF, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      have hcl1 : ∀ z ∈ S \ C, clen z ≤ (insert x M).card := fun z hz =>
        le_trans (hcl z hz) (Finset.card_le_card (Finset.subset_insert x M))
      exact ih C (insert x M) clen s hist hCk (Finset.insert_subset hxC hMC) hCSM1 hsSC hM1xs hcl1
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hxM : x ∉ M := fun h => hxC (hMC h)
      have hMlt : M.card < k := by
        have h1 : (insert x M).card ≤ (insert x M ∪ xs.toFinset).card :=
          Finset.card_le_card Finset.subset_union_left
        rw [Finset.card_insert_of_notMem hxM] at h1; omega
      have hM1card : (insert x M).card = M.card + 1 := Finset.card_insert_of_notMem hxM
      set e := tie p (C \ M) hU
      have heU : e ∈ C \ M := (htie p (C \ M) hU).1
      obtain ⟨hc1, hm1, hcsm1, _, heS, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
      have hcl_upd : ∀ (n' : ℕ), n' ≤ M.card + 1 →
          ∀ z ∈ S \ insert x (C.erase e), Function.update clen e n' z ≤ (insert x M).card := by
        intro n' hn' z hz
        rw [hM1card]
        by_cases hze : z = e
        · subst hze; rw [Function.update_self]; exact hn'
        · rw [Function.update_of_ne hze]
          have hzSC : z ∈ S \ C := by
            rcases Finset.mem_sdiff.mp hz with ⟨hzS, hnz⟩
            exact Finset.mem_sdiff.mpr ⟨hzS, fun hzC => hnz (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hze, hzC⟩))⟩
          exact le_trans (hcl z hzSC) (Nat.le_succ _)
      by_cases hxs : x = s
      · subst hxs
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hsSC).1
        have hle_m : clen x ≤ M.card := hcl x hsSC
        have hbr : ((clen x + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : clen x + 1 ≤ k)
        have hunf : ∀ G : ℝ → ℝ, pmChainExpectedF G err (k : ℝ) p tie S C M clen x hist false (x :: xs) =
            pmChainExpectedF G err (k : ℝ) p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (clen x + 1)) e (hist ++ [e]) false xs := by
          intro G; rw [pmChainExpectedF, if_neg hxC]; dsimp only
          rw [dif_pos hU, if_pos rfl, if_pos hbr]
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hunf F, hunf id]
        exact ih _ _ _ e (hist ++ [e]) hc1 hm1 hcsm1 (Finset.mem_sdiff.mpr ⟨heS, heC1⟩) hM1xs
          (hcl_upd _ (by omega))
      · have hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          by_cases hxS : x ∈ S
          · right; simp only [hxS, not_true_eq_false, ↓reduceIte]
            have hle := hcl x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩)
            exact_mod_cast (by omega : clen x + 1 ≤ k)
          · exact Or.inl hxS
        have hunf : ∀ G : ℝ → ℝ, pmChainExpectedF G err (k : ℝ) p tie S C M clen s hist false (x :: xs) =
            pmChainExpectedF G err (k : ℝ) p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (if x ∉ S then 1 else clen x + 1)) s hist false xs := by
          intro G; rw [pmChainExpectedF, if_neg hxC]; dsimp only
          rw [dif_pos hU, if_neg hxs, if_pos hbr]
        rw [hunf F, hunf id]
        have hsC1 : s ∉ insert x (C.erase e) := by
          intro h; rcases Finset.mem_insert.mp h with h1 | h2
          · exact hxs h1.symm
          · exact (Finset.mem_sdiff.mp hsSC).2 (Finset.mem_of_mem_erase h2)
        have hn'_le : (if x ∉ S then 1 else clen x + 1) ≤ M.card + 1 := by
          by_cases hxS : x ∈ S
          · simp only [hxS, not_true_eq_false, ↓reduceIte]
            have := hcl x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩); omega
          · simp only [hxS, not_false_eq_true, ↓reduceIte]; omega
        exact ih _ _ _ s hist hc1 hm1 hcsm1
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hsSC).1, hsC1⟩) hM1xs (hcl_upd _ hn'_le)

theorem pmCleanChainExpectedF_det_eq {α : Type} [DecidableEq α] {k : ℕ}
    (F : ℝ → ℝ) (err : α → ℝ)
    (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (htie : ValidBeladyTie tie) (S : Finset α) :
    ∀ (xs : List α) (C M : Finset α) (clen : α → ℕ) (c : α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      (∀ z ∈ S \ C, clen z ≤ M.card) →
      c ∈ (xs.toFinset \ M) \ S →
      pmCleanChainExpectedF F err (k : ℝ) p tie S C M clen c xs =
        F (pmCleanChainExpectedF id err (k : ℝ) p tie S C M clen c xs) := by
  intro xs
  induction xs with
  | nil => intro C M clen c _ _ _ _ _ hc; simp at hc
  | cons x xs ih =>
    intro C M clen c hCk hMC hCSM hMxs hcl hc
    have hUnion : M ∪ (x :: xs).toFinset = insert x M ∪ xs.toFinset := by
      ext y; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rwa [← hUnion]
    have hc_notM : c ∉ M := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2
    have hc_notS : c ∉ S := (Finset.mem_sdiff.mp hc).2
    have hc_notC : c ∉ C := fun h => by
      rcases Finset.mem_union.mp (hCSM h) with h1 | h2
      · exact hc_notS h1
      · exact hc_notM h2
    have hc_tail : x ≠ c → c ∈ (xs.toFinset \ insert x M) \ S := by
      intro hxc
      have hmem : c ∈ (x :: xs).toFinset := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).1
      rw [List.toFinset_cons] at hmem
      have hmem' : c ∈ xs.toFinset := (Finset.mem_insert.mp hmem).resolve_left hxc.symm
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem', by
        intro h; rcases Finset.mem_insert.mp h with h1 | h2
        · exact hxc h1.symm
        · exact hc_notM h2⟩, hc_notS⟩
    by_cases hxC : x ∈ C
    · have hxc : x ≠ c := fun h => hc_notC (h ▸ hxC)
      rw [pmCleanChainExpectedF, if_pos hxC, pmCleanChainExpectedF, if_pos hxC]
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      have hcl1 : ∀ z ∈ S \ C, clen z ≤ (insert x M).card := fun z hz =>
        le_trans (hcl z hz) (Finset.card_le_card (Finset.subset_insert x M))
      exact ih C (insert x M) clen c hCk (Finset.insert_subset hxC hMC) hCSM1 hM1xs hcl1 (hc_tail hxc)
    · have hU : (C \ M).Nonempty := unmarked_nonempty_of_miss hCk hMC hxC hMxs
      have hxM : x ∉ M := fun h => hxC (hMC h)
      have hMlt : M.card < k := by
        have h1 : (insert x M).card ≤ (insert x M ∪ xs.toFinset).card :=
          Finset.card_le_card Finset.subset_union_left
        rw [Finset.card_insert_of_notMem hxM] at h1; omega
      have hM1card : (insert x M).card = M.card + 1 := Finset.card_insert_of_notMem hxM
      set e := tie p (C \ M) hU
      have heU : e ∈ C \ M := (htie p (C \ M) hU).1
      obtain ⟨hc1, hm1, hcsm1, _, heS, heC1⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
      have hcl_upd : ∀ (n' : ℕ), n' ≤ M.card + 1 →
          ∀ z ∈ S \ insert x (C.erase e), Function.update clen e n' z ≤ (insert x M).card := by
        intro n' hn' z hz
        rw [hM1card]
        by_cases hze : z = e
        · subst hze; rw [Function.update_self]; exact hn'
        · rw [Function.update_of_ne hze]
          have hzSC : z ∈ S \ C := by
            rcases Finset.mem_sdiff.mp hz with ⟨hzS, hnz⟩
            exact Finset.mem_sdiff.mpr ⟨hzS, fun hzC => hnz (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hze, hzC⟩))⟩
          exact le_trans (hcl z hzSC) (Nat.le_succ _)
      by_cases hxc : x = c
      · have hunf : ∀ G : ℝ → ℝ, pmCleanChainExpectedF G err (k : ℝ) p tie S C M clen c (x :: xs) =
            pmChainExpectedF G err (k : ℝ) p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e 1) e [e] false xs := by
          intro G; rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only; rw [dif_pos hU, if_pos hxc]
        rw [hunf F, hunf id]
        exact pmChainExpectedF_det_eq F err p tie htie S xs _ _ _ e [e] hc1 hm1 hcsm1
          (Finset.mem_sdiff.mpr ⟨heS, heC1⟩) hM1xs (hcl_upd 1 (by omega))
      · have hbr : x ∉ S ∨ ((if x ∉ S then 1 else clen x + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          by_cases hxS : x ∈ S
          · right; simp only [hxS, not_true_eq_false, ↓reduceIte]
            have hle := hcl x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩)
            exact_mod_cast (by omega : clen x + 1 ≤ k)
          · exact Or.inl hxS
        have hunf : ∀ G : ℝ → ℝ, pmCleanChainExpectedF G err (k : ℝ) p tie S C M clen c (x :: xs) =
            pmCleanChainExpectedF G err (k : ℝ) p tie S (insert x (C.erase e)) (insert x M)
              (Function.update clen e (if x ∉ S then 1 else clen x + 1)) c xs := by
          intro G; rw [pmCleanChainExpectedF, if_neg hxC]; dsimp only
          rw [dif_pos hU, if_neg hxc, if_pos hbr]
        rw [hunf F, hunf id]
        have hn'_le : (if x ∉ S then 1 else clen x + 1) ≤ M.card + 1 := by
          by_cases hxS : x ∈ S
          · simp only [hxS, not_true_eq_false, ↓reduceIte]
            have := hcl x (Finset.mem_sdiff.mpr ⟨hxS, hxC⟩); omega
          · simp only [hxS, not_false_eq_true, ↓reduceIte]; omega
        exact ih _ _ _ c hc1 hm1 hcsm1 hM1xs (hcl_upd _ hn'_le) (hc_tail hxc)

/-- Lemma 3.3 (intended): For a pure Belady chain (without random eviction switch, i.e., θ = k),
    the length of any chain is at most 1 + S_ℓ(η_{r, c}). -/
def pm_belady_chain_bound_prop : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ)
    (arr : α → ℕ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) (t₀ : ℕ) (xs : List α) (c : α),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    ValidBeladyTie tie →
    S.card = k → xs.toFinset.card ≤ k →
    PhaseArrAlign S ∅ arr t₀ xs →
    c ∈ xs.toFinset \ S →
    pmCleanChainCost (k : ℝ) p tie S S ∅ (fun _ => 0) c xs ≤
      1 + (spread ℓ (pmCleanChainExpectedF id (fun z => ℓ (arr z) (p z)) (k : ℝ) p tie S S ∅ (fun _ => 0) c xs) : ℝ)

theorem pm_belady_chain_bound : pm_belady_chain_bound_prop := by
  intro α _ k ℓ arr p tie S t₀ xs c hk hℓ_nn hℓ_faith hℓ_sp htie hSk hxs_le hal hc
  have hfaith' : ∀ x y, ℓ x y = 0 → x = y := fun x y h0 =>
    by_contra fun hne => ne_of_gt (hℓ_faith x y hne) h0
  have hcond : ChainBoundCond ℓ k (k : ℝ) (fun x => 1 + (spread ℓ x : ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x _; have : (0 : ℝ) ≤ (spread ℓ x : ℝ) := Nat.cast_nonneg _; linarith
    · intro T a b hT2 _ _ ha hb
      have hnn : 0 ≤ seqLoss ℓ a b := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
      have hsp := spread_length_le_of_faithful hℓ_nn hfaith' (hℓ_sp _ hnn) hT2 ha hb le_rfl
      have hsp_r : (T : ℝ) ≤ (spread ℓ (seqLoss ℓ a b) : ℝ) := by exact_mod_cast hsp
      linarith
    · intro L m _ _ _ _ hθlt hLmk _ _ _
      exfalso
      have h1 : (k : ℝ) < ((L + 1 : ℕ) : ℝ) := hθlt
      have h2 : k < L + 1 := by exact_mod_cast h1
      omega
  have h1 := pmCleanChainCost_le_expectedF hℓ_nn hcond arr p tie htie S hSk xs t₀ S ∅ (fun _ => 0) c
    hSk (Finset.empty_subset S) (by simp) (by simpa using hxs_le) hal
  have h2 := pmCleanChainExpectedF_det_eq (fun x => 1 + (spread ℓ x : ℝ)) (fun z => ℓ (arr z) (p z))
    p tie htie S xs S ∅ (fun _ => 0) c hSk (Finset.empty_subset S) (by simp) (by simpa using hxs_le)
    (fun z hz => by simp at hz) (by simpa using hc)
  linarith

/-- Lemma 3.4 (intended): For any faithful loss ℓ with concave non-decreasing spread upper bound S_ℓ,
    the expected length of any Predictive Marker chain is at most min(1 + 2 S_ℓ(η_{r,c}), 2 H_k). -/
def pm_chain_bound_harmonic_prop : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (arr : α → ℕ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) (t₀ : ℕ) (xs : List α) (c : α),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    0 ≤ S_ℓ 0 →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    MonotoneOn S_ℓ (Set.Ici 0) →
    ValidBeladyTie tie →
    S.card = k → xs.toFinset.card ≤ k →
    PhaseArrAlign S ∅ arr t₀ xs →
    c ∈ xs.toFinset \ S →
    pmCleanChainCost (harmonicNum k) p tie S S ∅ (fun _ => 0) c xs ≤
      min (1 + 2 * S_ℓ (pmCleanChainExpectedF id (fun z => ℓ (arr z) (p z)) (harmonicNum k) p tie S S ∅ (fun _ => 0) c xs))
        (2 * harmonicNum k)

theorem pm_chain_bound_harmonic : pm_chain_bound_harmonic_prop := by
  intro α _ k ℓ S_ℓ arr p tie S t₀ xs c hk hℓ_nn hℓ_faith hℓ_sp hS_bd hS0 hS_conc hS_mono htie hSk hxs_le hal hc
  have hcond := chainBoundCond_pm_general hℓ_nn hℓ_faith hℓ_sp hS_bd hS0 hS_mono hk
  rw [one_mul] at hcond
  have h1 := pmCleanChainCost_le_expectedF hℓ_nn hcond arr p tie htie S hSk xs t₀ S ∅ (fun _ => 0) c
    hSk (Finset.empty_subset S) (by simp) (by simpa using hxs_le) hal
  have h2 := (pmCleanChainExpectedF_le_F_expectedErr
    (concaveOn_min_affine (a := 1) (b := 2) (c := 2 * harmonicNum k) (by norm_num) hS_conc)
    (fun z => hℓ_nn (arr z) (p z)) (harmonicNum k) p tie htie S xs S ∅ (fun _ => 0) c
    hSk (Finset.empty_subset S) (by simp) (by simpa using hxs_le) (by simpa using hc)).2
  exact le_trans h1 h2

/-- Corollary 1: For absolute loss ℓ₁, the competitive ratio of ε-assisted Predictive Marker
    is at most min(2 + 2√(5ε), 4 H_k). -/
def claim_10 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (ε : ℝ),
    1 ≤ k → IsBeladyRule tie → 0 ≤ ε → 0 < optCost k ∅ σ →
    predError absLoss σ h ≤ ε * (optCost k ∅ σ : ℝ) →
    pmExpectedCost k 1 tie σ h ≤
      min (2 + 2 * Real.sqrt (5 * ε)) (4 * harmonicNum k) * (optCost k ∅ σ : ℝ)

theorem prove_claim_10 : claim_10 := by
  intro α _ k tie σ h ε hk htie hε hopt herr
  let F : ℝ → ℝ := fun x => min (1 + Real.sqrt (5 * x)) (2 * harmonicNum k)
  have hsqrt_eq : (fun x : ℝ => Real.sqrt (5 * x)) = (fun x : ℝ => (5 * x) ^ ((1 : ℝ) / 2)) := by
    ext x; rw [Real.sqrt_eq_rpow]
  have hconc : ConcaveOn ℝ (Set.Ici 0) F := by
    have hg : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => Real.sqrt (5 * x)) := by
      rw [hsqrt_eq]; exact concaveOn_mul_rpow (by norm_num) (by norm_num) (by norm_num)
    simpa [F] using concaveOn_min_affine (a := 1) (b := 1) (c := 2 * harmonicNum k) zero_le_one hg
  have hmono : MonotoneOn F (Set.Ici 0) := by
    have hg : MonotoneOn (fun x : ℝ => Real.sqrt (5 * x)) (Set.Ici 0) := by
      rw [hsqrt_eq]; exact monotoneOn_mul_rpow (by norm_num) (by norm_num)
    simpa [F] using monotoneOn_min_affine (a := 1) (b := 1) (c := 2 * harmonicNum k) zero_le_one hg
  have hHk : 1 ≤ harmonicNum k := harmonicNum_ge_one hk
  have hcond : ChainBoundCond absLoss k (1 * harmonicNum k) F := by
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      apply le_min
      · linarith [Real.sqrt_nonneg (5 * x)]
      · linarith
    · intro T a b hT2 hTθ _ ha hb
      have hlb := absLoss_seq_lb T a b ha hb
      have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      have hsq : ((T : ℝ) - 1) ^ 2 ≤ 5 * seqLoss absLoss a b := by nlinarith
      have hrt : (T : ℝ) - 1 ≤ Real.sqrt (5 * seqLoss absLoss a b) := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (T : ℝ) - 1)]
        exact Real.sqrt_le_sqrt hsq
      apply le_min
      · linarith
      · linarith
    · intro L m a b hL1 hLθ _ hLmk ha hb hgap
      have hlb := absLoss_gap_lb hL1 ha hb hgap
      have hHm := harmonicNum_sub_one_le_sqrt m
      have hHm_le_Hk : harmonicNum (m + 1) ≤ harmonicNum k := harmonicNum_mono (by omega)
      have hL_le_Hk : (L : ℝ) ≤ harmonicNum k := by
        rcases hLθ with h | rfl
        · linarith
        · simpa using hHk
      have hsm_sq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hsq : ((L : ℝ) + Real.sqrt (m : ℝ)) ^ 2 ≤ 5 * seqLoss absLoss a b := by
        have h1 : 0 ≤ ((L : ℝ) / 2 - 2 * Real.sqrt (m : ℝ)) ^ 2 := sq_nonneg _
        nlinarith
      have hrt : (L : ℝ) + Real.sqrt (m : ℝ) ≤ Real.sqrt (5 * seqLoss absLoss a b) := by
        have hnn : 0 ≤ (L : ℝ) + Real.sqrt (m : ℝ) := add_nonneg (Nat.cast_nonneg L) (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hsq
      apply le_min
      · linarith
      · linarith
  have hmain := pmExpectedCost_le_two_opt_F hk (fun _ _ => abs_nonneg _) hconc hmono hcond tie htie σ h hε hopt herr
  have hmin_eq : 2 * F ε = min (2 + 2 * Real.sqrt (5 * ε)) (4 * harmonicNum k) := by
    simp only [F, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  rwa [hmin_eq] at hmain

/-- Corollary 2 (intended): For squared loss ℓ₂, the competitive ratio of ε-assisted Predictive Marker
    is at most min(2 + 2(14ε)^(1/3), 4 H_k). -/
def pm_l2_bound_prop : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (ε : ℝ),
    1 ≤ k → IsBeladyRule tie → 0 ≤ ε → 0 < optCost k ∅ σ →
    predError sqLoss σ h ≤ ε * (optCost k ∅ σ : ℝ) →
    pmExpectedCost k 1 tie σ h ≤
      min (2 + 2 * (14 * ε) ^ ((1 : ℝ) / 3)) (4 * harmonicNum k) * (optCost k ∅ σ : ℝ)

theorem pm_l2_bound : pm_l2_bound_prop := by
  intro α _ k tie σ h ε hk htie hε hopt herr
  let F : ℝ → ℝ := fun x => min (1 + (14 * x) ^ ((1 : ℝ) / 3)) (2 * harmonicNum k)
  have hconc : ConcaveOn ℝ (Set.Ici 0) F := by
    have hg := concaveOn_mul_rpow (c := 14) (p := (1 : ℝ) / 3) (by norm_num) (by norm_num) (by norm_num)
    simpa [F] using concaveOn_min_affine (a := 1) (b := 1) (c := 2 * harmonicNum k) zero_le_one hg
  have hmono : MonotoneOn F (Set.Ici 0) := by
    have hg := monotoneOn_mul_rpow (c := 14) (p := (1 : ℝ) / 3) (by norm_num) (by norm_num)
    simpa [F] using monotoneOn_min_affine (a := 1) (b := 1) (c := 2 * harmonicNum k) zero_le_one hg
  have hHk : 1 ≤ harmonicNum k := harmonicNum_ge_one hk
  have hcbrt_of_cube : ∀ (u v : ℝ), 0 ≤ u → u ^ 3 ≤ v → u ≤ v ^ ((1 : ℝ) / 3) := by
    intro u v hu huv
    have hpow : (u ^ 3) ^ ((1 : ℝ) / 3) = u := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) huv (by norm_num)
  have hcond : ChainBoundCond sqLoss k (1 * harmonicNum k) F := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      apply le_min
      · linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 14 * x) ((1 : ℝ) / 3)]
      · linarith
    · intro T a b hT2 hTθ _ ha hb
      have hlb := sqLoss_seq_lb T a b ha hb
      have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      have hcube : ((T : ℝ) - 1) ^ 3 ≤ 14 * seqLoss sqLoss a b := by
        have hdiff : 0 ≤ ((T : ℝ) - 1) * ((T : ℝ) ^ 2 + 19 * (T : ℝ) - 6) := by nlinarith
        nlinarith
      have hrt := hcbrt_of_cube ((T : ℝ) - 1) (14 * seqLoss sqLoss a b) (by linarith) hcube
      apply le_min
      · linarith
      · linarith
    · intro L m a b hL1 hLθ _ hLmk ha hb hgap
      have hlb := sqLoss_gap_lb hL1 ha hb hgap
      have hHm := harmonicNum_sub_one_le_five_sixths_sqrt m
      have hHm_le_Hk : harmonicNum (m + 1) ≤ harmonicNum k := harmonicNum_mono (by omega)
      have hL_le_Hk : (L : ℝ) ≤ harmonicNum k := by
        rcases hLθ with h | rfl
        · linarith
        · simpa using hHk
      set s : ℝ := Real.sqrt (m : ℝ)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hpart1 : 0 ≤ (L : ℝ) * ((1 / 6 : ℝ) * ((L : ℝ) - (15 / 2 : ℝ) * s) ^ 2 + (61 / 24 : ℝ) * s ^ 2) := by
        positivity
      have hpart2 : 0 ≤ (7 / 2 : ℝ) * (L : ℝ) ^ 2 + (7 / 3 : ℝ) * (L : ℝ) + 7 * s ^ 4 - (125 / 216 : ℝ) * s ^ 3 := by
        by_cases hs1 : s ≤ 1
        · have hs2 : s ^ 2 ≤ 1 := by nlinarith
          have hs3 : s ^ 3 ≤ 1 := by nlinarith [mul_nonneg hs_nn (by linarith : (0 : ℝ) ≤ 1 - s ^ 2)]
          have hs4 : 0 ≤ s ^ 4 := by positivity
          nlinarith
        · push Not at hs1
          have hs3_nn : 0 ≤ s ^ 3 := by positivity
          have h34 : s ^ 3 ≤ s ^ 4 := by nlinarith [mul_nonneg hs3_nn (by linarith : (0 : ℝ) ≤ s - 1)]
          nlinarith
      have hcube : ((L : ℝ) + (5 / 6 : ℝ) * s) ^ 3 ≤ 14 * seqLoss sqLoss a b := by
        have h14 : 7 * ((L : ℝ) + s ^ 2) ^ 2 + (7 / 6 : ℝ) * (((L : ℝ) - 1) ^ 3 - ((L : ℝ) - 1)) ≤
            14 * seqLoss sqLoss a b := by rw [hs_sq]; linarith
        have hid : 7 * ((L : ℝ) + s ^ 2) ^ 2 + (7 / 6 : ℝ) * (((L : ℝ) - 1) ^ 3 - ((L : ℝ) - 1)) -
            ((L : ℝ) + (5 / 6 : ℝ) * s) ^ 3 =
            (L : ℝ) * ((1 / 6 : ℝ) * ((L : ℝ) - (15 / 2 : ℝ) * s) ^ 2 + (61 / 24 : ℝ) * s ^ 2) +
            ((7 / 2 : ℝ) * (L : ℝ) ^ 2 + (7 / 3 : ℝ) * (L : ℝ) + 7 * s ^ 4 - (125 / 216 : ℝ) * s ^ 3) := by ring
        linarith
      have hrt := hcbrt_of_cube ((L : ℝ) + (5 / 6 : ℝ) * s) (14 * seqLoss sqLoss a b) (by positivity) hcube
      apply le_min
      · linarith
      · linarith
  have hmain := pmExpectedCost_le_two_opt_F hk (fun _ _ => sq_nonneg _) hconc hmono hcond tie htie σ h hε hopt herr
  have hmin_eq : 2 * F ε = min (2 + 2 * (14 * ε) ^ ((1 : ℝ) / 3)) (4 * harmonicNum k) := by
    simp only [F, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  rwa [hmin_eq] at hmain

/-- Theorem 3.5: For any faithful loss ℓ with concave non-decreasing spread upper bound S_ℓ
    and a finite-support randomized predictor that is ε-accurate in expectation,
    the expected competitive ratio of Predictive Marker is at most 2 * min(1 + 2 S_ℓ(ε), 2 H_k). -/
def claim_13 : Prop :=
  ∀ {α Ω : Type} [DecidableEq α] [DecidableEq Ω] (k : ℕ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (supp : Finset Ω) (w : Ω → ℝ) (hRand : Ω → ℕ → ℝ) (ε : ℝ),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    IsBeladyRule tie →
    (∀ ω ∈ supp, 0 ≤ w ω) →
    (∑ ω ∈ supp, w ω = 1) →
    0 ≤ ε → 0 < optCost k ∅ σ →
    (∑ ω ∈ supp, w ω * predError ℓ σ (hRand ω)) ≤ ε * (optCost k ∅ σ : ℝ) →
    (∑ ω ∈ supp, w ω * pmExpectedCost k 1 tie σ (hRand ω)) ≤
      2 * min (1 + 2 * S_ℓ ε) (2 * harmonicNum k) * (optCost k ∅ σ : ℝ)

theorem prove_claim_13 : claim_13 := by
  intro α Ω _ _ k ℓ S_ℓ tie σ supp w hRand ε hk hℓ_nn hℓ_faith hℓ_sp hS_bd hS_conc htie hw_nn hw_sum hε hopt herr
  have hS_nn : ∀ m, 0 ≤ m → 0 ≤ S_ℓ m := fun m hm => le_trans (Nat.cast_nonneg _) (hS_bd m hm)
  have hS0 : 0 ≤ S_ℓ 0 := hS_nn 0 le_rfl
  have hS_mono : MonotoneOn S_ℓ (Set.Ici 0) := concaveOn_nonneg_monotoneOn hS_conc hS_nn
  let F : ℝ → ℝ := fun x => min (1 + 2 * S_ℓ x) (2 * harmonicNum k)
  have hconc : ConcaveOn ℝ (Set.Ici 0) F :=
    concaveOn_min_affine (a := 1) (b := 2) (c := 2 * harmonicNum k) (by norm_num) hS_conc
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_min_affine (a := 1) (b := 2) (c := 2 * harmonicNum k) (by norm_num) hS_mono
  have hcond := chainBoundCond_pm_general hℓ_nn hℓ_faith hℓ_sp hS_bd hS0 hS_mono hk
  have hopt_rpos : (0 : ℝ) < (optCost k ∅ σ : ℝ) := by exact_mod_cast hopt
  have hper_ω : ∀ ω ∈ supp,
      w ω * pmExpectedCost k 1 tie σ (hRand ω) ≤
        2 * (optCost k ∅ σ : ℝ) * (w ω * F (predError ℓ σ (hRand ω) / (optCost k ∅ σ : ℝ))) := by
    intro ω hω
    have hη_nn : 0 ≤ predError ℓ σ (hRand ω) := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
    have hdiv_nn : 0 ≤ predError ℓ σ (hRand ω) / (optCost k ∅ σ : ℝ) :=
      div_nonneg hη_nn (le_of_lt hopt_rpos)
    have h1 := pmExpectedCost_le_two_opt_F hk hℓ_nn hconc hmono hcond tie htie σ (hRand ω)
      (ε := predError ℓ σ (hRand ω) / (optCost k ∅ σ : ℝ)) hdiv_nn hopt
      (by rw [div_mul_cancel₀ _ (ne_of_gt hopt_rpos)])
    have hmul := mul_le_mul_of_nonneg_left h1 (hw_nn ω hω)
    linarith
  have hsum_le : ∑ ω ∈ supp, w ω * pmExpectedCost k 1 tie σ (hRand ω) ≤
      2 * (optCost k ∅ σ : ℝ) * ∑ ω ∈ supp, w ω * F (predError ℓ σ (hRand ω) / (optCost k ∅ σ : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hper_ω
  have hj := jensen_concave_weighted hconc hmono (I := supp) (w := w)
    (x := fun ω => predError ℓ σ (hRand ω) / (optCost k ∅ σ : ℝ)) hw_nn
    (fun ω _ => div_nonneg (Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)) (le_of_lt hopt_rpos))
    (by rw [hw_sum]; norm_num)
    (B := ε)
    (by
      have hrew : ∑ ω ∈ supp, w ω * (predError ℓ σ (hRand ω) / (optCost k ∅ σ : ℝ)) =
          (∑ ω ∈ supp, w ω * predError ℓ σ (hRand ω)) / (optCost k ∅ σ : ℝ) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro ω _; ring
      rw [hrew, div_le_iff₀ hopt_rpos]
      exact herr)
  rw [hw_sum, one_mul, div_one] at hj
  have h2opt_nn : 0 ≤ 2 * (optCost k ∅ σ : ℝ) := by positivity
  have hfinal := mul_le_mul_of_nonneg_left hj h2opt_nn
  linarith

/-- Theorem 4.1 (intended): For γ > 0 and faithful loss ℓ with concave non-decreasing spread upper bound S_ℓ,
    the competitive ratio of ε-assisted PM(γ) is at most 2 * min(1 + ((1+γ)/γ) S_ℓ(ε), 1 + (1+γ) H_k, k). -/
def pm_gamma_tradeoff_bound_prop : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (γ : ℝ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (ε : ℝ),
    1 ≤ k → 0 < γ →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    0 ≤ S_ℓ 0 →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    MonotoneOn S_ℓ (Set.Ici 0) →
    IsBeladyRule tie →
    0 ≤ ε → 0 < optCost k ∅ σ →
    predError ℓ σ h ≤ ε * (optCost k ∅ σ : ℝ) →
    pmExpectedCost k γ tie σ h ≤
      2 * min (1 + ((1 + γ) / γ) * S_ℓ ε) (min (1 + (1 + γ) * harmonicNum k) (k : ℝ)) * (optCost k ∅ σ : ℝ)

theorem pm_gamma_tradeoff_bound : pm_gamma_tradeoff_bound_prop := by
  intro α _ k γ ℓ S_ℓ tie σ h ε hk hγ hℓ_nn hℓ_faith hℓ_sp hS_bd hS0 hS_conc hS_mono htie hε hopt herr
  let F : ℝ → ℝ := fun x => min (1 + ((1 + γ) / γ) * S_ℓ x) (min (1 + (1 + γ) * harmonicNum k) (k : ℝ))
  have hcoeff_nn : 0 ≤ (1 + γ) / γ := div_nonneg (by linarith) (le_of_lt hγ)
  have hconc : ConcaveOn ℝ (Set.Ici 0) F := concaveOn_min_affine hcoeff_nn hS_conc
  have hmono : MonotoneOn F (Set.Ici 0) := monotoneOn_min_affine hcoeff_nn hS_mono
  have hHk : 1 ≤ harmonicNum k := harmonicNum_ge_one hk
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfaith' : ∀ x y, ℓ x y = 0 → x = y := fun x y h0 =>
    by_contra fun hne => ne_of_gt (hℓ_faith x y hne) h0
  have hcond : ChainBoundCond ℓ k (γ * harmonicNum k) F := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      apply le_min
      · have : 0 ≤ S_ℓ x := le_trans hS0 (hS_mono (le_rfl : (0 : ℝ) ≤ 0) hx hx)
        nlinarith
      · apply le_min
        · nlinarith
        · exact hkr
    · intro T a b hT2 hTθ hTk ha hb
      have hnn : 0 ≤ seqLoss ℓ a b := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
      have hsp : T ≤ spread ℓ (seqLoss ℓ a b) :=
        spread_length_le_of_faithful hℓ_nn hfaith' (hℓ_sp _ hnn) hT2 ha hb le_rfl
      have hsp_r : (T : ℝ) ≤ S_ℓ (seqLoss ℓ a b) := le_trans (by exact_mod_cast hsp) (hS_bd _ hnn)
      have hS_nn : 0 ≤ S_ℓ (seqLoss ℓ a b) := le_trans hS0 (hS_mono (le_rfl : (0 : ℝ) ≤ 0) hnn hnn)
      have hge1 : 1 ≤ (1 + γ) / γ := by rw [le_div_iff₀ hγ]; linarith
      apply le_min
      · nlinarith
      · apply le_min
        · nlinarith
        · exact_mod_cast hTk
    · intro L m a b hL1 hLθ hθlt hLmk ha hb _
      have hnn : 0 ≤ seqLoss ℓ a b := Finset.sum_nonneg (fun _ _ => hℓ_nn _ _)
      have hsp : L + 1 ≤ spread ℓ (seqLoss ℓ a b) :=
        spread_length_le_of_faithful hℓ_nn hfaith' (hℓ_sp _ hnn) (by omega) ha hb le_rfl
      have hsp_r : ((L + 1 : ℕ) : ℝ) ≤ S_ℓ (seqLoss ℓ a b) :=
        le_trans (by exact_mod_cast hsp) (hS_bd _ hnn)
      have hHm_le_Hk : harmonicNum (m + 1) ≤ harmonicNum k := harmonicNum_mono (by omega)
      have hHm_le_m1 : harmonicNum (m + 1) ≤ ((m + 1 : ℕ) : ℝ) := harmonicNum_le_self (m + 1)
      have hL_le_1gHk : (L : ℝ) ≤ 1 + γ * harmonicNum k := by
        rcases hLθ with h | rfl
        · linarith
        · simp only [Nat.cast_one]; nlinarith
      have hHk_lt : harmonicNum k < ((L + 1 : ℕ) : ℝ) / γ := by
        rw [lt_div_iff₀ hγ]; linarith
      apply le_min
      · have h1 : (L : ℝ) + harmonicNum (m + 1) < ((L + 1 : ℕ) : ℝ) * ((1 + γ) / γ) := by
          have hid : ((L + 1 : ℕ) : ℝ) * ((1 + γ) / γ) = (L : ℝ) + 1 + ((L + 1 : ℕ) : ℝ) / γ := by
            push_cast; field_simp [ne_of_gt hγ]; ring
          linarith
        have h2 : ((L + 1 : ℕ) : ℝ) * ((1 + γ) / γ) ≤ ((1 + γ) / γ) * S_ℓ (seqLoss ℓ a b) := by
          nlinarith
        linarith
      · apply le_min
        · linarith
        · have hLmk_r : (L : ℝ) + ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hLmk
          linarith
  exact pmExpectedCost_le_two_opt_F hk hℓ_nn hconc hmono hcond tie htie σ h hε hopt herr

/-- Theorem 4.2 (intended, locality with factor of 2):
    For any faithful loss ℓ with concave non-decreasing spread upper bound S_ℓ,
    the competitive ratio of PM on σ assisted by h is at most
    2 * (∑_r cl(r, σ) * min(1 + 2 S_ℓ(η_{ℓ, r}), 2 H_k)) / (∑_r cl(r, σ)). -/
def pm_locality_factor_two_prop : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    0 ≤ S_ℓ 0 →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    MonotoneOn S_ℓ (Set.Ici 0) →
    IsBeladyRule tie →
    0 < optCost k ∅ σ →
    pmExpectedCost k 1 tie σ h / (optCost k ∅ σ : ℝ) ≤
      2 * phaseLocalityNum k ℓ σ h (fun x => min (1 + 2 * S_ℓ x) (2 * harmonicNum k)) /
        (cleanCount k ∅ σ : ℝ)

theorem pm_locality_factor_two : pm_locality_factor_two_prop := by
  intro α _ k ℓ S_ℓ tie σ h hk hℓ_nn hℓ_faith hℓ_sp hS_bd hS0 hS_conc hS_mono htie hopt
  let F : ℝ → ℝ := fun x => min (1 + 2 * S_ℓ x) (2 * harmonicNum k)
  have hconc : ConcaveOn ℝ (Set.Ici 0) F :=
    concaveOn_min_affine (a := 1) (b := 2) (c := 2 * harmonicNum k) (by norm_num) hS_conc
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_min_affine (a := 1) (b := 2) (c := 2 * harmonicNum k) (by norm_num) hS_mono
  have hcond := chainBoundCond_pm_general hℓ_nn hℓ_faith hℓ_sp hS_bd hS0 hS_mono hk
  have hloc := (pmExpectedCost_master hk hℓ_nn hconc hmono hcond tie htie σ h).2
  have hopt_le_Q : optCost k ∅ σ ≤ cleanCount k ∅ σ :=
    optCost_le_cleanCount hk σ.length σ ∅ le_rfl (by simp)
  have hQ_le_2opt : (cleanCount k ∅ σ : ℝ) / 2 ≤ (optCost k ∅ σ : ℝ) := by
    have h3 : claim_3 := prove_claim_3
    unfold claim_3 at h3
    exact h3 k ∅ σ hk (by simp)
  have hopt_pos : (0 : ℝ) < (optCost k ∅ σ : ℝ) := by exact_mod_cast hopt
  have hQ_pos : (0 : ℝ) < (cleanCount k ∅ σ : ℝ) := by
    have : 0 < cleanCount k ∅ σ := lt_of_lt_of_le hopt hopt_le_Q
    exact_mod_cast this
  rw [div_le_div_iff₀ hopt_pos hQ_pos]
  have hloc_nn : 0 ≤ phaseLocalityNum k ℓ σ h F := by
    -- Wait: pmExpectedCost ≥ 0 or we can just note Q ≤ 2 * OPT and phaseLocalityNum ≥ pmExpectedCost ≥ 0!
    -- Even better: prove pmExpectedCostAux ≥ 0 in 5 lines or show phaseLocalityNum ≥ 0 directly!
    have hpm_nn : 0 ≤ pmExpectedCost k 1 tie σ h := by
      unfold pmExpectedCost
      have haux : ∀ (xs : List α) (t : ℕ) (C M S : Finset α) (clen : α → ℕ),
          0 ≤ pmExpectedCostAux k (1 * harmonicNum k) tie σ h t C M S clen xs := by
        intro xs
        induction xs with
        | nil => intro _ _ _ _ _; simp [pmExpectedCostAux]
        | cons x xs ih =>
          intro t C M S clen
          rw [pmExpectedCostAux]
          by_cases hxC : x ∈ C
          · rw [if_pos hxC]; exact ih _ _ _ _ _
          · rw [if_neg hxC]
            by_cases hCk : C.card < k
            · rw [if_pos hCk]; linarith [ih (t + 1) (insert x C) (insert x M) S clen]
            · rw [if_neg hCk]; dsimp only
              by_cases hU : (C \ if M.card = k then ∅ else M).Nonempty
              · rw [dif_pos hU]
                by_cases hbr : x ∉ (if M.card = k then C else S) ∨
                    ((if x ∉ (if M.card = k then C else S) then 1 else (if M.card = k then (fun _ => 0) else clen) x + 1 : ℕ) : ℝ) ≤
                    1 * harmonicNum k
                · rw [if_pos hbr]; exact add_nonneg zero_le_one (ih _ _ _ _ _)
                · rw [if_neg hbr]
                  have hsum_nn : 0 ≤ ∑ e ∈ C \ (if M.card = k then ∅ else M),
                      pmExpectedCostAux k (1 * harmonicNum k) tie σ h (t + 1) (insert x (C.erase e))
                        (insert x (if M.card = k then ∅ else M)) (if M.card = k then C else S)
                        (Function.update (if M.card = k then (fun _ => 0) else clen) e
                          (if x ∉ (if M.card = k then C else S) then 1 else (if M.card = k then (fun _ => 0) else clen) x + 1)) xs :=
                    Finset.sum_nonneg (fun _ _ => ih _ _ _ _ _)
                  have hinv_nn : 0 ≤ (((C \ (if M.card = k then ∅ else M)).card : ℝ)⁻¹) :=
                    inv_nonneg.mpr (Nat.cast_nonneg _)
                  nlinarith
              · rw [dif_neg hU]
      exact haux σ 0 ∅ ∅ ∅ (fun _ => 0)
    exact le_trans hpm_nn hloc
  nlinarith


/-- Classification loss properties: non-negative, faithful, finite spread, and spread(m) ≤ m + 2. -/
theorem classLoss_nonneg (y yHat : ℝ) : 0 ≤ classLoss y yHat := by
  unfold classLoss; split_ifs <;> norm_num

theorem classLoss_pos_of_ne {y yHat : ℝ} (hne : y ≠ yHat) : 0 < classLoss y yHat := by
  unfold classLoss; simp [hne]

theorem classLoss_seq_lb {T : ℕ} {a : Fin T → ℤ} {b : Fin T → ℝ}
    (ha : IsStrictIncInt a) (hb : IsNonIncReal b) :
    ((T - 1 : ℕ) : ℝ) ≤ seqLoss classLoss a b := by
  unfold seqLoss
  by_cases hT0 : T = 0
  · subst hT0; simp
  · let eqSet : Finset (Fin T) := Finset.univ.filter (fun i => (a i : ℝ) = b i)
    have heq_le_one : eqSet.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      have hai : (a i : ℝ) = b i := (Finset.mem_filter.mp hi).2
      have haj : (a j : ℝ) = b j := (Finset.mem_filter.mp hj).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have h1 : (a i : ℝ) < (a j : ℝ) := by exact_mod_cast ha i j hij
        have h2 : b j ≤ b i := hb i j (le_of_lt hij)
        linarith
      · have h1 : (a j : ℝ) < (a i : ℝ) := by exact_mod_cast ha j i hji
        have h2 : b i ≤ b j := hb j i (le_of_lt hji)
        linarith
    have hsum_eq : ∑ i : Fin T, classLoss (a i) (b i) = ((Finset.univ \ eqSet).card : ℝ) := by
      have h1 : ∀ i : Fin T, classLoss (a i) (b i) = if i ∈ Finset.univ \ eqSet then (1 : ℝ) else 0 := by
        intro i
        unfold classLoss
        by_cases h : (a i : ℝ) = b i
        · have hm : i ∈ eqSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          simp [h, hm]
        · have hm : i ∉ eqSet := fun h' => h (Finset.mem_filter.mp h').2
          simp [h, hm]
      simp_rw [h1]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have hcard_sdiff : T - 1 ≤ (Finset.univ \ eqSet).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
      omega
    exact_mod_cast hcard_sdiff

theorem hasFiniteSpread_classLoss : HasFiniteSpread classLoss := by
  intro m _
  refine ⟨Nat.ceil m + 1, ?_⟩
  intro a b ha hb
  have h1 := classLoss_seq_lb ha hb
  simp only [add_tsub_cancel_right] at h1
  exact le_trans (Nat.le_ceil m) h1

theorem spread_classLoss_le (m : ℝ) (hm : 0 ≤ m) : (spread classLoss m : ℝ) ≤ m + 2 := by
  have hmem : Nat.ceil m + 1 ∈ {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
      IsStrictIncInt a → IsNonIncReal b → m ≤ seqLoss classLoss a b} := by
    intro a b ha hb
    have h1 := classLoss_seq_lb ha hb
    simp only [add_tsub_cancel_right] at h1
    exact le_trans (Nat.le_ceil m) h1
  have hle : spread classLoss m ≤ Nat.ceil m + 1 := Nat.sInf_le hmem
  have hceil : (Nat.ceil m : ℝ) < m + 1 := Nat.ceil_lt_add_one hm
  have hle_r : (spread classLoss m : ℝ) ≤ (Nat.ceil m : ℝ) + 1 := by exact_mod_cast hle
  linarith

theorem spread_classLoss_zero : spread classLoss 0 = 0 := by
  have h0 : 0 ∈ {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
      IsStrictIncInt a → IsNonIncReal b → (0 : ℝ) ≤ seqLoss classLoss a b} := by
    intro a b _ _; simp [seqLoss]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

theorem spread_classLoss_two : spread classLoss 2 = 3 := by
  have h3 : 3 ∈ {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
      IsStrictIncInt a → IsNonIncReal b → (2 : ℝ) ≤ seqLoss classLoss a b} := by
    intro a b ha hb
    have h1 := classLoss_seq_lb ha hb
    simpa using h1
  have hle3 : spread classLoss 2 ≤ 3 := Nat.sInf_le h3
  have hge3 : 3 ≤ spread classLoss 2 := by
    by_contra hlt
    push Not at hlt
    have hmem : spread classLoss 2 ∈ {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
        IsStrictIncInt a → IsNonIncReal b → (2 : ℝ) ≤ seqLoss classLoss a b} :=
      Nat.sInf_mem (hasFiniteSpread_classLoss 2 (by norm_num))
    set S := spread classLoss 2 with hSdef
    have hS_cases : S = 0 ∨ S = 1 ∨ S = 2 := by omega
    rcases hS_cases with h0 | h1 | h2
    · rw [h0] at hmem
      have hbad := hmem Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      simp [seqLoss] at hbad; linarith
    · rw [h1] at hmem
      have hbad := hmem (fun _ => 0) (fun _ => 0)
        (fun i j hij => by have := i.2; have := j.2; omega) (fun _ _ _ => le_rfl)
      simp [seqLoss, classLoss] at hbad; linarith
    · rw [h2] at hmem
      have hbad := hmem (fun i : Fin 2 => (i.1 : ℤ)) (fun _ => 0)
        (fun i j hij => Int.ofNat_lt.mpr hij) (fun _ _ _ => le_rfl)
      have hsum : seqLoss classLoss (fun i : Fin 2 => (i.1 : ℤ)) (fun _ => 0) = 1 := by
        unfold seqLoss
        rw [Fin.sum_univ_two]
        simp [classLoss]
      linarith
  omega

/-- Lemma 3.3 (printed, without excluding chains that switch to random evictions):
    For Predictive Marker (θ = H_k), claims expected length of any chain is at most 1 + S_ℓ(η_{r,c}). -/
def claim_8 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ)
    (arr : α → ℕ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) (t₀ : ℕ) (xs : List α) (c : α),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    ValidBeladyTie tie →
    S.card = k → xs.toFinset.card ≤ k →
    PhaseArrAlign S ∅ arr t₀ xs →
    c ∈ xs.toFinset \ S →
    pmCleanChainCost (harmonicNum k) p tie S S ∅ (fun _ => 0) c xs ≤
      1 + (spread ℓ (pmCleanChainExpectedF id (fun z => ℓ (arr z) (p z)) (harmonicNum k) p tie S S ∅ (fun _ => 0) c xs) : ℝ)

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  obtain ⟨tie, htie⟩ := exists_isBeladyRule (α := ℕ)
  let S : Finset ℕ := {0, 1, 2, 3, 4, 5}
  let xs : List ℕ := [6, 0, 1, 2, 3, 4]
  let arr : ℕ → ℕ := fun z => if z ≤ 4 then z + 1 else 10
  let p : ℕ → ℝ := fun z => if z = 0 then 100 else if z = 1 then 90 else (arr z : ℝ)
  have hSk : S.card = 6 := by decide
  have hxs_le : xs.toFinset.card ≤ 6 := by decide
  have hc : (6 : ℕ) ∈ xs.toFinset \ S := by decide
  have hal : PhaseArrAlign S ∅ arr 0 xs := by
    refine ⟨?_, ?_⟩
    · intro y hyS _ hyxs
      fin_cases hyS <;> simp [xs, arr] at hyxs ⊢
    · intro y hyS _ hyxs
      fin_cases hyS <;> simp [xs, arr] at hyxs ⊢
  have hinst := h 6 classLoss arr p tie S 0 xs 6 (by omega) classLoss_nonneg
    (fun _ _ hne => classLoss_pos_of_ne hne) hasFiniteSpread_classLoss htie.1 hSk hxs_le hal hc
  have hH6 : harmonicNum 6 = 49 / 20 := by
    simp only [harmonicNum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have htie_max : ∀ (U : Finset ℕ) (hU : U.Nonempty) (e₀ : ℕ),
      e₀ ∈ U → (∀ z ∈ U, z ≠ e₀ → p z < p e₀) → tie p U hU = e₀ := by
    intro U hU e₀ he₀ hstrict
    have hmem := (htie.1 p U hU).1
    have hge := (htie.1 p U hU).2 e₀ he₀
    by_contra hne
    linarith [hstrict (tie p U hU) hmem hne]
  have htie0 : ∀ hU, tie p S hU = 0 := fun hU =>
    htie_max S hU 0 (by decide) (fun z hz hne => by
      fin_cases hz <;> simp [p, arr] at hne ⊢ <;> norm_num)
  have htie1 : ∀ hU, tie p ({1, 2, 3, 4, 5} : Finset ℕ) hU = 1 := fun hU =>
    htie_max _ hU 1 (by decide) (fun z hz hne => by
      fin_cases hz <;> simp [p, arr] at hne ⊢ <;> norm_num)
  have hstep_hit : ∀ (C M : Finset ℕ) (clen : ℕ → ℕ) (s x : ℕ) (rest : List ℕ),
      x ∈ C → pmChainCost (49 / 20) p tie S C M clen s (x :: rest) =
        pmChainCost (49 / 20) p tie S C (insert x M) clen s rest := by
    intro C M clen s x rest hxC; rw [pmChainCost, if_pos hxC]
  have hstep_rand : ∀ (C M : Finset ℕ) (clen : ℕ → ℕ) (s : ℕ) (rest : List ℕ)
      (hU : (C \ M).Nonempty),
      s ∉ C → 3 ≤ clen s + 1 →
      pmChainCost (49 / 20) p tie S C M clen s (s :: rest) =
        1 + (((C \ M).card : ℝ)⁻¹) * ∑ e ∈ C \ M,
          pmChainCost (49 / 20) p tie S (insert s (C.erase e)) (insert s M) (Function.update clen e (clen s + 1)) e rest := by
    intro C M clen s rest hU hsC h3
    rw [pmChainCost, if_neg hsC]; dsimp only
    have hgt : ¬ (((clen s + 1 : ℕ) : ℝ) ≤ 49 / 20) := by
      have : (3 : ℝ) ≤ ((clen s + 1 : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    rw [dif_pos hU, if_pos rfl, if_neg hgt]
  have hval_e4 : ∀ (C : Finset ℕ) (M : Finset ℕ) (clen : ℕ → ℕ),
      C = {6, 0, 1, 2, 3, 5} → M = {6, 0, 1} → 3 ≤ clen 4 + 1 →
      pmChainCost (49 / 20) p tie S C M clen 4 [2, 3, 4] = 1 := by
    intro C M clen rfl rfl h3
    rw [hstep_hit _ _ _ _ 2 _ (by decide), hstep_hit _ _ _ _ 3 _ (by decide)]
    have hM23 : insert 3 (insert 2 ({6, 0, 1} : Finset ℕ)) = {6, 0, 1, 2, 3} := by decide
    rw [hM23, hstep_rand _ _ _ _ _ (by decide) (by decide) h3]
    have hUeq : ({6, 0, 1, 2, 3, 5} : Finset ℕ) \ {6, 0, 1, 2, 3} = {5} := by decide
    rw [hUeq]; simp [pmChainCost]
  have hval_e3 : ∀ (C : Finset ℕ) (M : Finset ℕ) (clen : ℕ → ℕ),
      C = {6, 0, 1, 2, 4, 5} → M = {6, 0, 1} → 3 ≤ clen 3 + 1 →
      pmChainCost (49 / 20) p tie S C M clen 3 [2, 3, 4] = 3 / 2 := by
    intro C M clen rfl rfl h3
    rw [hstep_hit _ _ _ _ 2 _ (by decide)]
    have hM2 : insert 2 ({6, 0, 1} : Finset ℕ) = {6, 0, 1, 2} := by decide
    rw [hM2, hstep_rand _ _ _ _ _ (by decide) (by decide) h3]
    have hUeq : ({6, 0, 1, 2, 4, 5} : Finset ℕ) \ {6, 0, 1, 2} = {4, 5} := by decide
    rw [hUeq, Finset.card_pair (by decide), Finset.sum_pair (by decide)]
    have h4 : pmChainCost (49 / 20) p tie S (insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 4))
        (insert 3 {6, 0, 1, 2}) (Function.update clen 4 (clen 3 + 1)) 4 [4] = 1 := by
      have hC4 : insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 4) = {6, 0, 1, 2, 3, 5} := by decide
      have hM4 : insert 3 ({6, 0, 1, 2} : Finset ℕ) = {6, 0, 1, 2, 3} := by decide
      rw [hC4, hM4, hstep_rand _ _ _ _ _ (by decide) (by decide) (by rw [Function.update_self]; omega)]
      have hU1 : ({6, 0, 1, 2, 3, 5} : Finset ℕ) \ {6, 0, 1, 2, 3} = {5} := by decide
      rw [hU1]; simp [pmChainCost]
    have h5 : pmChainCost (49 / 20) p tie S (insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 5))
        (insert 3 {6, 0, 1, 2}) (Function.update clen 5 (clen 3 + 1)) 5 [4] = 0 := by
      have hC5 : insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 5) = {6, 0, 1, 2, 3, 4} := by decide
      rw [hC5, hstep_hit _ _ _ _ 4 _ (by decide)]; simp [pmChainCost]
    rw [h4, h5]; norm_num
  have hval_e2 : ∀ (C : Finset ℕ) (M : Finset ℕ) (clen : ℕ → ℕ),
      C = {6, 0, 1, 3, 4, 5} → M = {6, 0, 1} → 3 ≤ clen 2 + 1 →
      pmChainCost (49 / 20) p tie S C M clen 2 [2, 3, 4] = 11 / 6 := by
    intro C M clen rfl rfl h3
    rw [hstep_rand _ _ _ _ _ (by decide) (by decide) h3]
    have hUeq : ({6, 0, 1, 3, 4, 5} : Finset ℕ) \ {6, 0, 1} = {3, 4, 5} := by decide
    have hUcard : ({3, 4, 5} : Finset ℕ).card = 3 := by decide
    rw [hUeq, hUcard]
    have hsum3 : ∑ e ∈ ({3, 4, 5} : Finset ℕ),
        pmChainCost (49 / 20) p tie S (insert 2 (({6, 0, 1, 3, 4, 5} : Finset ℕ).erase e))
          (insert 2 {6, 0, 1}) (Function.update clen e (clen 2 + 1)) e [3, 4] = 5 / 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have hm2 : insert 2 ({6, 0, 1} : Finset ℕ) = {6, 0, 1, 2} := by decide
      have ht3 : pmChainCost (49 / 20) p tie S (insert 2 (({6, 0, 1, 3, 4, 5} : Finset ℕ).erase 3))
          (insert 2 {6, 0, 1}) (Function.update clen 3 (clen 2 + 1)) 3 [3, 4] = 3 / 2 := by
        have hC3 : insert 2 (({6, 0, 1, 3, 4, 5} : Finset ℕ).erase 3) = {6, 0, 1, 2, 4, 5} := by decide
        rw [hC3, hm2, hstep_rand _ _ _ _ _ (by decide) (by decide) (by rw [Function.update_self]; omega)]
        have hU2 : ({6, 0, 1, 2, 4, 5} : Finset ℕ) \ {6, 0, 1, 2} = {4, 5} := by decide
        rw [hU2, Finset.card_pair (by decide), Finset.sum_pair (by decide)]
        have h34 : pmChainCost (49 / 20) p tie S (insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 4))
            (insert 3 {6, 0, 1, 2}) (Function.update (Function.update clen 3 (clen 2 + 1)) 4 (Function.update clen 3 (clen 2 + 1) 3 + 1)) 4 [4] = 1 := by
          have hC34 : insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 4) = {6, 0, 1, 2, 3, 5} := by decide
          have hM34 : insert 3 ({6, 0, 1, 2} : Finset ℕ) = {6, 0, 1, 2, 3} := by decide
          rw [hC34, hM34, hstep_rand _ _ _ _ _ (by decide) (by decide) (by rw [Function.update_self, Function.update_self]; omega)]
          have hU34 : ({6, 0, 1, 2, 3, 5} : Finset ℕ) \ {6, 0, 1, 2, 3} = {5} := by decide
          rw [hU34]; simp [pmChainCost]
        have h35 : pmChainCost (49 / 20) p tie S (insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 5))
            (insert 3 {6, 0, 1, 2}) (Function.update (Function.update clen 3 (clen 2 + 1)) 5 (Function.update clen 3 (clen 2 + 1) 3 + 1)) 5 [4] = 0 := by
          have hC35 : insert 3 (({6, 0, 1, 2, 4, 5} : Finset ℕ).erase 5) = {6, 0, 1, 2, 3, 4} := by decide
          rw [hC35, hstep_hit _ _ _ _ 4 _ (by decide)]; simp [pmChainCost]
        rw [h34, h35]; norm_num
      have ht4 : pmChainCost (49 / 20) p tie S (insert 2 (({6, 0, 1, 3, 4, 5} : Finset ℕ).erase 4))
          (insert 2 {6, 0, 1}) (Function.update clen 4 (clen 2 + 1)) 4 [3, 4] = 1 := by
        have hC4 : insert 2 (({6, 0, 1, 3, 4, 5} : Finset ℕ).erase 4) = {6, 0, 1, 2, 3, 5} := by decide
        rw [hC4, hm2, hstep_hit _ _ _ _ 3 _ (by decide)]
        have hM4 : insert 3 ({6, 0, 1, 2} : Finset ℕ) = {6, 0, 1, 2, 3} := by decide
        rw [hM4, hstep_rand _ _ _ _ _ (by decide) (by decide) (by rw [Function.update_self]; omega)]
        have hU4 : ({6, 0, 1, 2, 3, 5} : Finset ℕ) \ {6, 0, 1, 2, 3} = {5} := by decide
        rw [hU4]; simp [pmChainCost]
      have ht5 : pmChainCost (49 / 20) p tie S (insert 2 (({6, 0, 1, 3, 4, 5} : Finset ℕ).erase 5))
          (insert 2 {6, 0, 1}) (Function.update clen 5 (clen 2 + 1)) 5 [3, 4] = 0 := by
        have hC5 : insert 2 (({6, 0, 1, 3, 4, 5} : Finset ℕ).erase 5) = {6, 0, 1, 2, 3, 4} := by decide
        rw [hC5, hstep_hit _ _ _ _ 3 _ (by decide), hstep_hit _ _ _ _ 4 _ (by decide)]; simp [pmChainCost]
      rw [ht3, ht4, ht5]; norm_num
    rw [hsum3]; norm_num
  have hLHS : pmCleanChainCost (harmonicNum 6) p tie S S ∅ (fun _ => 0) 6 xs = 49 / 12 := by
    rw [hH6]
    rw [pmCleanChainCost, if_neg (by decide : (6 : ℕ) ∉ S)]
    dsimp only
    have hU0 : (S \ ∅).Nonempty := by decide
    rw [dif_pos hU0, if_pos rfl]
    have hS0 : S \ ∅ = S := Finset.sdiff_empty
    have he0 : tie p (S \ ∅) hU0 = 0 := by
      simp only [hS0]; exact htie0 _
    rw [he0]
    have hC1 : insert 6 (S.erase 0) = {6, 1, 2, 3, 4, 5} := by decide
    have hM1 : insert (6 : ℕ) ∅ = ({6} : Finset ℕ) := by decide
    rw [hC1, hM1]
    rw [pmChainCost, if_neg (by decide : (0 : ℕ) ∉ ({6, 1, 2, 3, 4, 5} : Finset ℕ))]
    dsimp only
    have hU1 : (({6, 1, 2, 3, 4, 5} : Finset ℕ) \ {6}).Nonempty := by decide
    rw [dif_pos hU1, if_pos rfl]
    have hle2 : (((Function.update (fun _ : ℕ => 0) 0 1 0 + 1 : ℕ) : ℝ)) ≤ 49 / 20 := by
      rw [Function.update_self]; norm_num
    rw [if_pos hle2]
    have hU1_eq : ({6, 1, 2, 3, 4, 5} : Finset ℕ) \ {6} = {1, 2, 3, 4, 5} := by decide
    have he1 : tie p (({6, 1, 2, 3, 4, 5} : Finset ℕ) \ {6}) hU1 = 1 := by
      simp only [hU1_eq]; exact htie1 _
    rw [he1]
    have hC2 : insert 0 (({6, 1, 2, 3, 4, 5} : Finset ℕ).erase 1) = {6, 0, 2, 3, 4, 5} := by decide
    have hM2 : insert 0 ({6} : Finset ℕ) = {6, 0} := by decide
    rw [hC2, hM2]
    set clen2 := Function.update (Function.update (fun _ : ℕ => 0) 0 1) 1 (Function.update (fun _ : ℕ => 0) 0 1 0 + 1)
    have hcl2 : clen2 1 = 2 := by simp [clen2]
    rw [hstep_rand _ _ _ _ _ (by decide) (by decide) (by rw [hcl2])]
    have hU2_eq : ({6, 0, 2, 3, 4, 5} : Finset ℕ) \ {6, 0} = {2, 3, 4, 5} := by decide
    have hU2_card : ({2, 3, 4, 5} : Finset ℕ).card = 4 := by decide
    rw [hU2_eq, hU2_card]
    have hsum4 : ∑ e ∈ ({2, 3, 4, 5} : Finset ℕ),
        pmChainCost (49 / 20) p tie S (insert 1 (({6, 0, 2, 3, 4, 5} : Finset ℕ).erase e))
          (insert 1 {6, 0}) (Function.update clen2 e (clen2 1 + 1)) e [2, 3, 4] = 13 / 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have hM3 : insert 1 ({6, 0} : Finset ℕ) = {6, 0, 1} := by decide
      have hv2 := hval_e2 (insert 1 (({6, 0, 2, 3, 4, 5} : Finset ℕ).erase 2)) (insert 1 ({6, 0} : Finset ℕ)) (Function.update clen2 2 (clen2 1 + 1)) (by decide) hM3 (by rw [Function.update_self, hcl2]; omega)
      have hv3 := hval_e3 (insert 1 (({6, 0, 2, 3, 4, 5} : Finset ℕ).erase 3)) (insert 1 ({6, 0} : Finset ℕ)) (Function.update clen2 3 (clen2 1 + 1)) (by decide) hM3 (by rw [Function.update_self, hcl2]; omega)
      have hv4 := hval_e4 (insert 1 (({6, 0, 2, 3, 4, 5} : Finset ℕ).erase 4)) (insert 1 ({6, 0} : Finset ℕ)) (Function.update clen2 4 (clen2 1 + 1)) (by decide) hM3 (by rw [Function.update_self, hcl2]; omega)
      have hv5 : pmChainCost (49 / 20) p tie S (insert 1 (({6, 0, 2, 3, 4, 5} : Finset ℕ).erase 5))
          (insert 1 {6, 0}) (Function.update clen2 5 (clen2 1 + 1)) 5 [2, 3, 4] = 0 := by
        have hC5 : insert 1 (({6, 0, 2, 3, 4, 5} : Finset ℕ).erase 5) = {6, 0, 1, 2, 3, 4} := by decide
        rw [hC5, hstep_hit _ _ _ _ 2 _ (by decide), hstep_hit _ _ _ _ 3 _ (by decide), hstep_hit _ _ _ _ 4 _ (by decide)]
        simp [pmChainCost]
      rw [hv2, hv3, hv4, hv5]; norm_num
    rw [hsum4]; norm_num
  have herr_le : pmCleanChainExpectedF id (fun z => classLoss (arr z) (p z)) (harmonicNum 6) p tie S S ∅ (fun _ => 0) 6 xs ≤ 2 := by
    have hph := pmPhaseExpectedF_le (k := 6) (F := id) (concaveOn_id (convex_Ici 0)) monotoneOn_id
      (fun z => classLoss_nonneg (arr z) (p z)) (harmonicNum 6) p tie htie.1 S hSk xs S ∅ (fun _ => 0)
      (fun _ => []) (fun _ => false) hSk (Finset.empty_subset S) (by simp) (by simpa using hxs_le)
      (⟨fun s hs => by simp at hs, fun s hs => by simp at hs, fun s hs => by simp at hs,
        fun s hs => by simp at hs, fun s hs => by simp at hs⟩)
    have hdec := pmPhaseExpectedF_decomp id (fun z => classLoss (arr z) (p z)) (harmonicNum 6) p tie htie.1 S
      xs S ∅ (fun _ => 0) (fun _ => []) (fun _ => false) hSk (Finset.empty_subset S) (by simp) (by simpa using hxs_le)
    simp only [Finset.sdiff_self, Finset.sum_empty, zero_add, Finset.sdiff_empty, Finset.empty_union, id_eq] at hph hdec
    have hclean_eq : xs.toFinset \ S = {6} := by decide
    rw [hclean_eq, Finset.sum_singleton] at hdec
    rw [hclean_eq] at hph
    have hcard1 : ({6} : Finset ℕ).card = 1 := rfl
    rw [hcard1] at hph
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul, div_one] at hph
    have hsum2 : ∑ z ∈ S, classLoss (arr z) (p z) = 2 := by
      have : S = {0, 1, 2, 3, 4, 5} := rfl
      rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
      simp only [arr, p, classLoss]
      norm_num
    linarith
  have hsp_le : spread classLoss (pmCleanChainExpectedF id (fun z => classLoss (arr z) (p z)) (harmonicNum 6) p tie S S ∅ (fun _ => 0) 6 xs) ≤ 3 := by
    rw [← spread_classLoss_two]
    apply csInf_le_csInf (OrderBot.bddBelow _) (hasFiniteSpread_classLoss 2 (by norm_num))
    intro T hT a b ha hb
    exact le_trans herr_le (hT a b ha hb)
  have hsp_r : (spread classLoss (pmCleanChainExpectedF id (fun z => classLoss (arr z) (p z)) (harmonicNum 6) p tie S S ∅ (fun _ => 0) 6 xs) : ℝ) ≤ 3 := by
    exact_mod_cast hsp_le
  rw [hLHS] at hinst
  linarith

/-- Lemma 3.4 (printed, using 2 * log k instead of 2 * H_k):
    Claims expected chain length is at most min(1 + 2 S_ℓ(η_{r,c}), 2 log k). -/
def claim_9 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (arr : α → ℕ) (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (S : Finset α) (t₀ : ℕ) (xs : List α) (c : α),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    0 ≤ S_ℓ 0 →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    MonotoneOn S_ℓ (Set.Ici 0) →
    ValidBeladyTie tie →
    S.card = k → xs.toFinset.card ≤ k →
    PhaseArrAlign S ∅ arr t₀ xs →
    c ∈ xs.toFinset \ S →
    pmCleanChainCost (harmonicNum k) p tie S S ∅ (fun _ => 0) c xs ≤
      min (1 + 2 * S_ℓ (pmCleanChainExpectedF id (fun z => ℓ (arr z) (p z)) (harmonicNum k) p tie S S ∅ (fun _ => 0) c xs))
        (2 * Real.log (k : ℝ))

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  obtain ⟨tie, htie⟩ := exists_isBeladyRule (α := ℕ)
  let S : Finset ℕ := {0, 1}
  let xs : List ℕ := [2, 0]
  let arr : ℕ → ℕ := fun z => if z = 0 then 1 else 5
  let p : ℕ → ℝ := fun z => if z = 0 then 100 else 5
  have hS_conc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x + 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ u v _ _ huv => ?_⟩
    simp only [smul_eq_mul]; nlinarith
  have hS_mono : MonotoneOn (fun x : ℝ => x + 2) (Set.Ici 0) := fun x _ y _ hxy => by linarith
  have hal : PhaseArrAlign S ∅ arr 0 xs := by
    refine ⟨?_, ?_⟩
    · intro y hyS _ hyxs; fin_cases hyS <;> simp [xs, arr] at hyxs ⊢
    · intro y hyS _ hyxs; fin_cases hyS <;> simp [xs, arr] at hyxs ⊢
  have hinst := h 2 classLoss (fun x => x + 2) arr p tie S 0 xs 2 (by omega)
    classLoss_nonneg (fun _ _ hne => classLoss_pos_of_ne hne) hasFiniteSpread_classLoss
    spread_classLoss_le (by norm_num) hS_conc hS_mono htie.1 (by decide) (by decide) hal (by decide)
  have hLHS : pmCleanChainCost (harmonicNum 2) p tie S S ∅ (fun _ => 0) 2 xs = 2 := by
    rw [harmonicNum_two, pmCleanChainCost, if_neg (by decide : (2 : ℕ) ∉ S)]
    dsimp only
    have hU0 : (S \ ∅).Nonempty := by decide
    rw [dif_pos hU0, if_pos rfl]
    have he0 : tie p (S \ ∅) hU0 = 0 := by
      have hmem := (htie.1 p (S \ ∅) hU0).1
      have hge := (htie.1 p (S \ ∅) hU0).2 0 (by decide)
      by_contra hne
      have h1 : tie p (S \ ∅) hU0 = 1 := by
        have : tie p (S \ ∅) hU0 ∈ ({0, 1} : Finset ℕ) := by simpa [S] using hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left hne
      rw [h1] at hge; simp [p] at hge; norm_num at hge
    rw [he0]
    have hC1 : insert 2 (S.erase 0) = {1, 2} := by decide
    have hM1 : insert (2 : ℕ) ∅ = ({2} : Finset ℕ) := by decide
    rw [hC1, hM1, pmChainCost, if_neg (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ))]
    dsimp only
    have hU1 : (({1, 2} : Finset ℕ) \ {2}).Nonempty := by decide
    rw [dif_pos hU1, if_pos rfl]
    have hnotle : ¬ (((Function.update (fun _ : ℕ => 0) 0 1 0 + 1 : ℕ) : ℝ) ≤ 3 / 2) := by
      rw [Function.update_self]; norm_num
    rw [if_neg hnotle]
    have hU1_eq : ({1, 2} : Finset ℕ) \ {2} = {1} := by decide
    rw [hU1_eq]; simp [pmChainCost]; norm_num
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hle_log := le_trans (le_of_eq hLHS.symm) (le_trans hinst (min_le_right _ _))
  push_cast at hle_log
  linarith

/-- Theorem 4.1 (printed, with γ * H_k instead of 1 + (1+γ) * H_k in the middle term). -/
def claim_14 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (γ : ℝ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (ε : ℝ),
    1 ≤ k → 0 < γ →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    0 ≤ S_ℓ 0 →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    MonotoneOn S_ℓ (Set.Ici 0) →
    IsBeladyRule tie →
    0 ≤ ε → 0 < optCost k ∅ σ →
    predError ℓ σ h ≤ ε * (optCost k ∅ σ : ℝ) →
    pmExpectedCost k γ tie σ h ≤
      2 * min (1 + ((1 + γ) / γ) * S_ℓ ε) (min (γ * harmonicNum k) (k : ℝ)) * (optCost k ∅ σ : ℝ)

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨tie, htie⟩ := exists_isBeladyRule (α := ℕ)
  have hS_conc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x + 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ u v _ _ huv => ?_⟩
    simp only [smul_eq_mul]; nlinarith
  have hS_mono : MonotoneOn (fun x : ℝ => x + 2) (Set.Ici 0) := fun x _ y _ hxy => by linarith
  have hopt1 : optCost 1 ∅ ([0] : List ℕ) = 1 := by
    apply le_antisymm
    · let Cs : Fin 2 → Finset ℕ := fun i => if i.1 = 0 then ∅ else {0}
      have htr : ValidCacheTraj 1 ∅ ([0] : List ℕ) Cs := by
        refine ⟨rfl, fun i => ?_⟩
        have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
        have : i = ⟨0, by simp⟩ := Fin.ext hi0
        subst this
        right; left; simp [Cs]
      have hle := optCost_le_trajCost htr
      have hcost : trajCost ([0] : List ℕ) Cs = 1 := by
        unfold trajCost; decide
      omega
    · apply le_optCost (by omega) (by simp)
      intro Cs hCs
      have h0 : Cs 0 = ∅ := hCs.1
      have hcost1 : trajCost ([0] : List ℕ) Cs = 1 := by
        unfold trajCost
        have : (Finset.univ.filter (fun i : Fin ([0] : List ℕ).length => ([0] : List ℕ)[i] ∉ Cs i.castSucc)) = {⟨0, by simp⟩} := by
          ext i
          have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
          subst hi
          simp [h0]
        rw [this, Finset.card_singleton]
      omega
  have herr0 : predError classLoss ([0] : List ℕ) (fun _ => 1) = 0 := by
    unfold predError
    change ∑ i : Fin 1, classLoss (nextArrival ([0] : List ℕ) i.1 : ℝ) ((fun _ => (1 : ℝ)) i.1) = 0
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero]
    have hna : nextArrival ([0] : List ℕ) 0 = 1 := by decide
    rw [hna]; simp [classLoss]
  have hinst := h 1 (1 / 4) classLoss (fun x => x + 2) tie [0] (fun _ => 1) 0
    (by omega) (by norm_num) classLoss_nonneg (fun _ _ hne => classLoss_pos_of_ne hne)
    hasFiniteSpread_classLoss spread_classLoss_le (by norm_num) hS_conc hS_mono htie
    le_rfl (by omega) (by rw [herr0]; norm_num)
  have hpm1 : pmExpectedCost 1 (1 / 4) tie ([0] : List ℕ) (fun _ => 1) = 1 := by
    simp [pmExpectedCost, pmExpectedCostAux]
  rw [hpm1, hopt1, harmonicNum_one] at hinst
  have hmin : min (1 + (1 + 1 / 4) / (1 / 4) * ((0 : ℝ) + 2)) (min ((1 / 4 : ℝ) * 1) ((1 : ℕ) : ℝ)) ≤ 1 / 4 := by
    have h1 := min_le_right (1 + (1 + 1 / 4) / (1 / 4) * ((0 : ℝ) + 2)) (min ((1 / 4 : ℝ) * 1) ((1 : ℕ) : ℝ))
    have h2 := min_le_left ((1 / 4 : ℝ) * 1) ((1 : ℕ) : ℝ)
    linarith
  push_cast at hinst
  linarith

/-- Theorem 4.2 (printed, missing the factor of 2 in front of the locality fraction). -/
def claim_15 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ) (ℓ : ℝ → ℝ → ℝ) (S_ℓ : ℝ → ℝ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ),
    1 ≤ k →
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    HasFiniteSpread ℓ →
    (∀ m, 0 ≤ m → (spread ℓ m : ℝ) ≤ S_ℓ m) →
    0 ≤ S_ℓ 0 →
    ConcaveOn ℝ (Set.Ici 0) S_ℓ →
    MonotoneOn S_ℓ (Set.Ici 0) →
    IsBeladyRule tie →
    0 < optCost k ∅ σ →
    pmExpectedCost k 1 tie σ h / (optCost k ∅ σ : ℝ) ≤
      phaseLocalityNum k ℓ σ h (fun x => min (1 + 2 * S_ℓ x) (2 * harmonicNum k)) /
        (cleanCount k ∅ σ : ℝ)

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  obtain ⟨tie, htie⟩ := exists_isBeladyRule (α := ℕ)
  let S_ℓ : ℝ → ℝ := fun x => if x = 0 then 0 else x + 2
  have hS_bd : ∀ m, 0 ≤ m → (spread classLoss m : ℝ) ≤ S_ℓ m := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp [S_ℓ, spread_classLoss_zero]
    · simp only [S_ℓ, hm0, ↓reduceIte]; exact spread_classLoss_le m hm
  have hS0 : 0 ≤ S_ℓ 0 := by simp [S_ℓ]
  have hS_conc : ConcaveOn ℝ (Set.Ici 0) S_ℓ := by
    refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv => ?_⟩
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    simp only [smul_eq_mul, S_ℓ]
    by_cases hx' : x = 0
    · subst hx'
      by_cases hy' : y = 0
      · subst hy'; simp
      · by_cases hv0 : v = 0
        · subst hv0; simp
        · have hvy : v * y ≠ 0 := mul_ne_zero hv0 hy'
          have hvy_eq : u * 0 + v * y = v * y := by ring
          rw [hvy_eq, if_pos rfl, if_neg hy', if_neg hvy]
          have hv1 : v ≤ 1 := by linarith
          nlinarith
    · by_cases hy' : y = 0
      · subst hy'
        by_cases hu0 : u = 0
        · subst hu0; simp
        · have hux : u * x ≠ 0 := mul_ne_zero hu0 hx'
          have hux_eq : u * x + v * 0 = u * x := by ring
          rw [hux_eq, if_neg hx', if_pos rfl, if_neg hux]
          have hu1 : u ≤ 1 := by linarith
          nlinarith
      · have hpos : 0 < u * x + v * y := by
          have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx')
          have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy')
          by_cases hu0 : u = 0
          · have hv1 : v = 1 := by linarith
            nlinarith
          · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
            nlinarith
        rw [if_neg hx', if_neg hy', if_neg (ne_of_gt hpos)]
        nlinarith
  have hS_mono : MonotoneOn S_ℓ (Set.Ici 0) := by
    intro x hx y hy hxy
    simp only [S_ℓ]
    by_cases hx0 : x = 0
    · rw [if_pos hx0]
      by_cases hy0 : y = 0
      · rw [if_pos hy0]
      · rw [if_neg hy0]; have : 0 ≤ y := hy; linarith
    · rw [if_neg hx0]
      have hy0 : y ≠ 0 := by intro h; subst h; have : 0 ≤ x := hx; exact hx0 (by linarith)
      rw [if_neg hy0]; linarith
  -- 9-element sequence σ = [0, 1, 2, 3, 0, 4, 2, 3, 4], k = 3, perfect predictor h i = nextArrival σ i
  let σ : List ℕ := [0, 1, 2, 3, 0, 4, 2, 3, 4]
  let hperf : ℕ → ℝ := fun i => (nextArrival σ i : ℝ)
  -- OPT ≤ 5 (explicit trajectory of cost 5) and OPT ≥ 3 > 0
  have hopt_le5 : optCost 3 ∅ σ ≤ 5 := by
    let Cs : Fin 10 → Finset ℕ := ![
      ∅, {0}, {0, 1}, {0, 1, 2},
      {0, 2, 3}, {0, 2, 3}, {2, 3, 4},
      {2, 3, 4}, {2, 3, 4}, {2, 3, 4}]
    have htr : ValidCacheTraj 3 ∅ σ Cs := by
      refine ⟨rfl, fun i => ?_⟩
      fin_cases i
      · right; left; decide
      · right; left; decide
      · right; left; decide
      · right; right; refine ⟨by decide, by decide, 1, by decide, by decide⟩
      · left; decide
      · right; right; refine ⟨by decide, by decide, 0, by decide, by decide⟩
      · left; decide
      · left; decide
      · left; decide
    have hcost : trajCost σ Cs = 5 := by
      unfold trajCost
      decide
    exact le_trans (optCost_le_trajCost htr) (le_of_eq hcost)
  have hopt_pos : 0 < optCost 3 ∅ σ := by
    apply le_optCost (by omega) (by simp)
    intro Cs hCs
    have h0 : Cs 0 = ∅ := hCs.1
    unfold trajCost
    apply Finset.card_pos.mpr
    refine ⟨⟨0, by decide⟩, ?_⟩
    simp [h0]
  -- Exact nextArrival values on σ
  have hna : ∀ i : Fin 9, nextArrival σ i.1 =
      (![4, 9, 6, 7, 9, 8, 9, 9, 9] : Fin 9 → ℕ) i := by
    intro i; fin_cases i <;> decide
  -- Stored predictions at t = 3 (on {0, 1, 2}) and t = 6 (on {4, 3, 0})
  have hsp3 : storedPred σ hperf 3 0 = 4 ∧ storedPred σ hperf 3 1 = 9 ∧ storedPred σ hperf 3 2 = 6 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [storedPred_eq_of_lastIdx σ hperf (j := 0) (by omega) rfl (fun m h1 h2 => by interval_cases m <;> decide)]
      simp [hperf, hna ⟨0, by omega⟩]
    · rw [storedPred_eq_of_lastIdx σ hperf (j := 1) (by omega) rfl (fun m h1 h2 => by interval_cases m <;> decide)]
      simp [hperf, hna ⟨1, by omega⟩]
    · rw [storedPred_eq_of_lastIdx σ hperf (j := 2) (by omega) rfl (fun m h1 h2 => by interval_cases m <;> decide)]
      simp [hperf, hna ⟨2, by omega⟩]
  have hsp6 : storedPred σ hperf 6 0 = 9 ∧ storedPred σ hperf 6 3 = 7 ∧ storedPred σ hperf 6 4 = 8 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [storedPred_eq_of_lastIdx σ hperf (j := 4) (by omega) rfl (fun m h1 h2 => by interval_cases m <;> decide)]
      simp [hperf, hna ⟨4, by omega⟩]
    · rw [storedPred_eq_of_lastIdx σ hperf (j := 3) (by omega) rfl (fun m h1 h2 => by interval_cases m <;> decide)]
      simp [hperf, hna ⟨3, by omega⟩]
    · rw [storedPred_eq_of_lastIdx σ hperf (j := 5) (by omega) rfl (fun m h1 h2 => by interval_cases m <;> decide)]
      simp [hperf, hna ⟨5, by omega⟩]
  -- Exact PM cost = 6
  have hPM6 : pmExpectedCost 3 1 tie σ hperf = 6 := by
    unfold pmExpectedCost
    -- Step 0, 1, 2: warmup fills {0, 1, 2} (3 misses)
    rw [pmExpectedCostAux, if_neg (by decide), if_pos (by decide)]
    rw [pmExpectedCostAux, if_neg (by decide), if_pos (by decide)]
    rw [pmExpectedCostAux, if_neg (by decide), if_pos (by decide)]
    have hC3 : insert 2 (insert 1 (insert 0 (∅ : Finset ℕ))) = {0, 1, 2} := by decide
    rw [hC3]
    -- Step 3: x = 3 arrives (clean), U = {0, 1, 2}, unique max is 1 (p = 9 > 6 > 4)
    rw [pmExpectedCostAux, if_neg (by decide), if_neg (by decide)]
    have hM3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
    simp only [hM3, ↓reduceIte, Finset.sdiff_empty]
    have hU3 : ({0, 1, 2} : Finset ℕ).Nonempty := by decide
    rw [dif_pos hU3]
    have h3n : (3 : ℕ) ∉ ({0, 1, 2} : Finset ℕ) := by decide
    simp only [h3n, not_false_eq_true, true_or, ↓reduceIte]
    have he3 : tie (storedPred σ hperf 3) {0, 1, 2} hU3 = 1 := by
      have hmem := (htie.1 (storedPred σ hperf 3) {0, 1, 2} hU3).1
      have hge := (htie.1 (storedPred σ hperf 3) {0, 1, 2} hU3).2 1 (by decide)
      by_contra hne
      have hlt : storedPred σ hperf 3 (tie (storedPred σ hperf 3) {0, 1, 2} hU3) < 9 := by
        have hcases : tie (storedPred σ hperf 3) {0, 1, 2} hU3 = 0 ∨ tie (storedPred σ hperf 3) {0, 1, 2} hU3 = 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; tauto
        rcases hcases with heq | heq <;> rw [heq] <;> linarith [hsp3.1, hsp3.2.2]
      linarith [hsp3.2.1]
    rw [he3]
    have hC4 : insert 3 (({0, 1, 2} : Finset ℕ).erase 1) = {3, 0, 2} := by decide
    have hM4 : insert (3 : ℕ) ∅ = ({3} : Finset ℕ) := by decide
    rw [hC4, hM4]
    -- Step 4: x = 0 hits!
    rw [pmExpectedCostAux, if_pos (by decide)]
    have hM5 : insert 0 ({3} : Finset ℕ) = {0, 3} := by decide
    rw [hM5]
    -- Step 5: x = 4 arrives (clean), U = {2} (singleton!)
    rw [pmExpectedCostAux, if_neg (by decide), if_neg (by decide)]
    dsimp only
    have hM5ne : ({0, 3} : Finset ℕ).card ≠ 3 := by decide
    simp only [hM5ne, ↓reduceIte]
    have hU5_eq : ({3, 0, 2} : Finset ℕ) \ {0, 3} = {2} := by decide
    have hU5 : (({3, 0, 2} : Finset ℕ) \ {0, 3}).Nonempty := by decide
    rw [dif_pos hU5]
    have h4n : (4 : ℕ) ∉ ({0, 1, 2} : Finset ℕ) := by decide
    simp only [h4n, not_false_eq_true, true_or, ↓reduceIte]
    have he5 : tie (storedPred σ hperf 5) (({3, 0, 2} : Finset ℕ) \ {0, 3}) hU5 = 2 := by
      have hmem := (htie.1 (storedPred σ hperf 5) (({3, 0, 2} : Finset ℕ) \ {0, 3}) hU5).1
      set e5 := tie (storedPred σ hperf 5) (({3, 0, 2} : Finset ℕ) \ {0, 3}) hU5
      rw [hU5_eq, Finset.mem_singleton] at hmem; exact hmem
    rw [he5]
    have hC6 : insert 4 (({3, 0, 2} : Finset ℕ).erase 2) = {4, 3, 0} := by decide
    have hM6 : insert 4 ({0, 3} : Finset ℕ) = {4, 3, 0} := by decide
    rw [hC6, hM6]
    -- Step 6: x = 2 arrives (clean, phase reset!), U = {4, 3, 0}, unique max is 0 (p = 9 > 8 > 7)
    rw [pmExpectedCostAux, if_neg (by decide), if_neg (by decide)]
    have hM6c : ({4, 3, 0} : Finset ℕ).card = 3 := by decide
    simp only [hM6c, ↓reduceIte, Finset.sdiff_empty]
    have hU6 : ({4, 3, 0} : Finset ℕ).Nonempty := by decide
    rw [dif_pos hU6]
    have h2n : (2 : ℕ) ∉ ({4, 3, 0} : Finset ℕ) := by decide
    simp only [h2n, not_false_eq_true, true_or, ↓reduceIte]
    have he6 : tie (storedPred σ hperf 6) {4, 3, 0} hU6 = 0 := by
      have hmem := (htie.1 (storedPred σ hperf 6) {4, 3, 0} hU6).1
      have hge := (htie.1 (storedPred σ hperf 6) {4, 3, 0} hU6).2 0 (by decide)
      by_contra hne
      have hlt : storedPred σ hperf 6 (tie (storedPred σ hperf 6) {4, 3, 0} hU6) < 9 := by
        have hcases : tie (storedPred σ hperf 6) {4, 3, 0} hU6 = 4 ∨ tie (storedPred σ hperf 6) {4, 3, 0} hU6 = 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; tauto
        rcases hcases with heq | heq <;> rw [heq] <;> linarith [hsp6.2.1, hsp6.2.2]
      linarith [hsp6.1]
    rw [he6]
    have hC7 : insert 2 (({4, 3, 0} : Finset ℕ).erase 0) = {2, 4, 3} := by decide
    rw [hC7]
    -- Step 7 & 8: 3 and 4 hit!
    rw [pmExpectedCostAux, if_pos (by decide), pmExpectedCostAux, if_pos (by decide), pmExpectedCostAux]
    norm_num
  -- Locality RHS = 1 because phasePredError = 0 in every phase and F 0 = 1!
  have hQ6 : cleanCount 3 ∅ σ = 6 := by
    unfold cleanCount cleanCountFrom phaseStep; decide
  have hF0 : min (1 + 2 * S_ℓ 0) (2 * harmonicNum 3) = 1 := by
    rw [harmonicNum_three]; simp [S_ℓ]; norm_num
  have hloc6 : phaseLocalityNum 3 classLoss σ hperf (fun x => min (1 + 2 * S_ℓ x) (2 * harmonicNum 3)) = 6 := by
    have herr_zero : ∀ t₀ S', phasePredError classLoss ([0, 1, 2, 3, 0, 4, 2, 3, 4] : List ℕ) hperf t₀ S' = 0 := by
      intro t₀ S'
      unfold phasePredError
      apply Finset.sum_eq_zero; intro e _
      simp [hperf, σ, classLoss]
    have hr0 : takePhase 3 ∅ ([0, 1, 2, 3, 0, 4, 2, 3, 4] : List ℕ) = ([0, 1, 2], [3, 0, 4, 2, 3, 4], {0, 1, 2}) := by decide
    have hr1 : takePhase 3 ∅ ([3, 0, 4, 2, 3, 4] : List ℕ) = ([3, 0, 4], [2, 3, 4], {3, 0, 4}) := by decide
    have hr2 : takePhase 3 ∅ ([2, 3, 4] : List ℕ) = ([2, 3, 4], [], {2, 3, 4}) := by decide
    dsimp only [phaseLocalityNum, σ]
    rw [hr0]; simp only [List.length_cons, List.length_nil]
    rw [phaseLocalityAux.eq_def]; dsimp only; rw [hr1]; simp only [List.length_cons, List.length_nil]
    rw [phaseLocalityAux.eq_def]; dsimp only; rw [hr2]; dsimp only
    have hc0 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
    have hc1 : (({3, 0, 4} : Finset ℕ) \ {0, 1, 2}).card = 2 := by decide
    have hc2 : (({2, 3, 4} : Finset ℕ) \ {3, 0, 4}).card = 1 := by decide
    rw [hc0, hc1, hc2]
    simp only [herr_zero, zero_div, hF0]
    norm_num
  have hinst := h 3 classLoss S_ℓ tie σ hperf (by omega) classLoss_nonneg
    (fun _ _ hne => classLoss_pos_of_ne hne) hasFiniteSpread_classLoss hS_bd hS0 hS_conc hS_mono
    htie hopt_pos
  rw [hPM6, hloc6, hQ6] at hinst
  have hopt_rpos : (0 : ℝ) < (optCost 3 ∅ σ : ℝ) := by exact_mod_cast hopt_pos
  have hopt_le5r : (optCost 3 ∅ σ : ℝ) ≤ 5 := by exact_mod_cast hopt_le5
  push_cast at hinst
  rw [div_self (by norm_num : (6 : ℝ) ≠ 0), div_le_one hopt_rpos] at hinst
  linarith

/-- Corollary 2 (printed, copy-paste typo using absLoss `ℓ_1` with the `ℓ_2` cube-root bound):
    Claims PM competitive ratio with respect to `ℓ_1` is at most `min(2 + 2*(14*ε)^(1/3), 4*H_k)`. -/
def claim_11 : Prop :=
  ∀ {α : Type} [DecidableEq α] (k : ℕ)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (ε : ℝ),
    1 ≤ k → IsBeladyRule tie → 0 ≤ ε → 0 < optCost k ∅ σ →
    predError absLoss σ h ≤ ε * (optCost k ∅ σ : ℝ) →
    pmExpectedCost k 1 tie σ h ≤
      min (2 + 2 * (14 * ε) ^ ((1 : ℝ) / 3)) (4 * harmonicNum k) * (optCost k ∅ σ : ℝ)

def cor2Elem (k r i : ℕ) : ℕ :=
  if i = 0 then (if r % 2 = 0 then 0 else k) else i

def cor2Phase (k r : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin k => cor2Elem k r i.1)

def cor2Seq (k R : ℕ) : List ℕ :=
  List.ofFn (fun t : Fin ((R + 1) * k) => cor2Elem k (t.1 / k) (t.1 % k))

def cor2PhaseSet (k r : ℕ) : Finset ℕ :=
  insert (cor2Elem k r 0) ((Finset.range k).erase 0)

noncomputable def cor2Pred (k : ℕ) (t : ℕ) : ℝ :=
  let r := t / k
  let i := t % k
  if i = 0 then ((r + 2) * k : ℝ) - 101
  else if i < k - 200 then ((r + 1) * k + i : ℝ)
  else ((r + 2) * k : ℝ) - 100 - ((i - (k - 200) : ℕ) : ℝ) / 400

theorem cor2Elem_zero_not_mem_erase (k r : ℕ) :
    cor2Elem k r 0 ∉ (Finset.range k).erase 0 := by
  unfold cor2Elem
  split_ifs <;> simp

theorem cor2PhaseSet_card {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (cor2PhaseSet k r).card = k := by
  unfold cor2PhaseSet
  rw [Finset.card_insert_of_notMem (cor2Elem_zero_not_mem_erase k r)]
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

theorem cor2Elem_mem_phaseSet {k r i : ℕ} (hi : i < k) :
    cor2Elem k r i ∈ cor2PhaseSet k r := by
  unfold cor2PhaseSet
  by_cases hi0 : i = 0
  · subst hi0; exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    simp [cor2Elem, hi0, hi]

theorem cor2Elem_zero_ne_succ (k r : ℕ) (hk : 1 ≤ k) :
    cor2Elem k (r + 1) 0 ≠ cor2Elem k r 0 := by
  unfold cor2Elem
  simp only [↓reduceIte]
  by_cases hr : r % 2 = 0
  · have hr1 : (r + 1) % 2 ≠ 0 := by omega
    rw [if_pos hr, if_neg hr1]; omega
  · have hr1 : (r + 1) % 2 = 0 := by omega
    rw [if_neg hr, if_pos hr1]; omega

theorem cor2Elem_zero_not_mem_prev {k r : ℕ} (hk : 1 ≤ k) :
    cor2Elem k (r + 1) 0 ∉ cor2PhaseSet k r := by
  unfold cor2PhaseSet
  rw [Finset.mem_insert]
  push Not
  exact ⟨cor2Elem_zero_ne_succ k r hk, cor2Elem_zero_not_mem_erase k (r + 1)⟩

theorem cor2PhaseSet_zero (k : ℕ) (hk : 1 ≤ k) :
    cor2PhaseSet k 0 = Finset.range k := by
  ext x
  simp only [cor2PhaseSet, cor2Elem, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
  simp only [Nat.zero_mod, ↓reduceIte]
  constructor
  · rintro (rfl | ⟨_, hx⟩) <;> omega
  · intro hx; by_cases hx0 : x = 0
    · left; exact hx0
    · right; exact ⟨hx0, hx⟩

theorem cor2PhaseSet_erase_zero_insert {k r : ℕ} (hk : 1 ≤ k) :
    insert (cor2Elem k (r + 1) 0) ((cor2PhaseSet k r).erase (cor2Elem k r 0)) =
      cor2PhaseSet k (r + 1) := by
  unfold cor2PhaseSet
  rw [Finset.erase_insert (cor2Elem_zero_not_mem_erase k r)]

theorem cor2Seq_length (k R : ℕ) : (cor2Seq k R).length = (R + 1) * k := by
  simp [cor2Seq]

theorem cor2Seq_getElem? {k R t : ℕ} (ht : t < (R + 1) * k) :
    (cor2Seq k R)[t]? = some (cor2Elem k (t / k) (t % k)) := by
  simp [cor2Seq, ht]

theorem cor2Phase_length (k r : ℕ) : (cor2Phase k r).length = k := by
  simp [cor2Phase]

theorem cor2Seq_drop_step {k R r : ℕ} (hk : 1 ≤ k) (hr : r ≤ R) :
    (cor2Seq k R).drop (r * k) = cor2Phase k r ++ (cor2Seq k R).drop ((r + 1) * k) := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_drop, List.getElem?_append]
  rw [cor2Phase_length]
  by_cases hn : n < k
  · rw [if_pos hn]
    have hlt : r * k + n < (R + 1) * k := by nlinarith
    rw [cor2Seq_getElem? hlt]
    simp only [cor2Phase, List.getElem?_ofFn, hn, ↓reduceDIte]
    have hdiv : (r * k + n) / k = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hn, zero_add]
    have hmod : (r * k + n) % k = n := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
    rw [hdiv, hmod]
  · rw [if_neg hn, List.getElem?_drop]
    congr 1
    have : (r + 1) * k + (n - k) = r * k + n := by
      have : k ≤ n := Nat.le_of_not_lt hn
      have h1 : (r + 1) * k = r * k + k := by ring
      omega
    rw [this]

theorem cor2Seq_drop_end (k R : ℕ) :
    (cor2Seq k R).drop ((R + 1) * k) = [] := by
  apply List.drop_eq_nil_of_le
  rw [cor2Seq_length]

theorem cor2Phase_drop_step {k r j : ℕ} (hj : j < k) :
    (cor2Phase k r).drop j = cor2Elem k r j :: (cor2Phase k r).drop (j + 1) := by
  apply List.ext_getElem?
  intro n
  cases n with
  | zero =>
    simp [cor2Phase, hj]
  | succ m =>
    simp only [List.getElem?_drop, List.getElem?_cons_succ]
    congr 1; omega

theorem cor2Phase_drop_end (k r : ℕ) : (cor2Phase k r).drop k = [] := by
  apply List.drop_eq_nil_of_le
  rw [cor2Phase_length]

-- Clean count of cor2Seq is k + R
theorem cor2_cleanCount_warmup {k : ℕ} (hk : 1 ≤ k) (rest : List ℕ) :
    ∀ d ≤ k,
      cleanCountFrom k (Finset.range (k - d)) ∅ ((cor2Phase k 0).drop (k - d) ++ rest) =
        d + cleanCountFrom k (Finset.range k) ∅ rest := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [cor2Phase_drop_end]
  | succ d ih =>
    intro hd
    have hj : k - (d + 1) < k := by omega
    rw [cor2Phase_drop_step hj, List.cons_append, cleanCountFrom]
    have helem : cor2Elem k 0 (k - (d + 1)) = k - (d + 1) := by
      unfold cor2Elem; split_ifs <;> omega
    rw [helem]
    have hnotmem : k - (d + 1) ∉ Finset.range (k - (d + 1)) := by simp
    have hcard : (Finset.range (k - (d + 1))).card ≠ k := by rw [Finset.card_range]; omega
    have hps : phaseStep k (Finset.range (k - (d + 1))) ∅ (k - (d + 1)) =
        (Finset.range (k - d), ∅, true) := by
      unfold phaseStep
      rw [if_neg hnotmem, if_neg hcard]
      have hins : insert (k - (d + 1)) (Finset.range (k - (d + 1))) = Finset.range (k - d) := by
        have hkd : k - d = k - (d + 1) + 1 := by omega
        rw [hkd, Finset.range_add_one]
      simp [hins]
    rw [hps]
    simp only [↓reduceIte]
    have hkd : k - (d + 1) + 1 = k - d := by omega
    rw [hkd, ih (by omega)]
    omega

theorem cor2_cleanCount_phase_tail {k r : ℕ} (hk : 1 ≤ k) (rest : List ℕ) :
    ∀ d ≤ k - 1,
      cleanCountFrom k
          (insert (cor2Elem k (r + 1) 0) ((Finset.range (k - d)).erase 0))
          (cor2PhaseSet k r)
          ((cor2Phase k (r + 1)).drop (k - d) ++ rest) =
        cleanCountFrom k (cor2PhaseSet k (r + 1)) (cor2PhaseSet k r) rest := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, cor2Phase_drop_end, List.nil_append]
    rfl
  | succ d ih =>
    intro hd
    have hj_pos : 1 ≤ k - (d + 1) := by omega
    have hj_lt : k - (d + 1) < k := by omega
    rw [cor2Phase_drop_step hj_lt, List.cons_append, cleanCountFrom]
    set j := k - (d + 1)
    have helem : cor2Elem k (r + 1) j = j := by unfold cor2Elem; rw [if_neg (by omega)]
    rw [helem]
    set M := insert (cor2Elem k (r + 1) 0) ((Finset.range j).erase 0)
    have hnotmem : j ∉ M := by
      simp only [M, Finset.mem_insert, Finset.mem_erase, Finset.mem_range, cor2Elem, ↓reduceIte]
      push Not
      refine ⟨by split_ifs <;> omega, fun _ => le_rfl⟩
    have hcard : M.card ≠ k := by
      have h0n : cor2Elem k (r + 1) 0 ∉ (Finset.range j).erase 0 := by
        unfold cor2Elem; split_ifs <;> simp [Finset.mem_range]; omega
      rw [show M.card = ((Finset.range j).erase 0).card + 1 by
        exact Finset.card_insert_of_notMem h0n]
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    have hmemS : j ∈ cor2PhaseSet k r := by
      unfold cor2PhaseSet
      apply Finset.mem_insert_of_mem
      simp only [Finset.mem_erase, Finset.mem_range]
      exact ⟨by omega, hj_lt⟩
    have hins : insert j M = insert (cor2Elem k (r + 1) 0) ((Finset.range (k - d)).erase 0) := by
      ext x
      simp only [M, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro (rfl | hx | ⟨hx0, hxlt⟩)
        · right; exact ⟨by omega, by omega⟩
        · left; exact hx
        · right; exact ⟨hx0, by omega⟩
      · rintro (hx | ⟨hx0, hxlt⟩)
        · right; left; exact hx
        · by_cases hxj : x = j
          · left; exact hxj
          · right; right; exact ⟨hx0, by omega⟩
    have hps : phaseStep k M (cor2PhaseSet k r) j =
        (insert (cor2Elem k (r + 1) 0) ((Finset.range (k - d)).erase 0), cor2PhaseSet k r, false) := by
      unfold phaseStep
      rw [if_neg hnotmem, if_neg hcard, hins]
      simp [hmemS]
    rw [hps]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hkd : j + 1 = k - d := by omega
    rw [hkd]
    exact ih (by omega)

theorem cor2_cleanCount_phase {k r : ℕ} (hk : 1 ≤ k) (S : Finset ℕ) (rest : List ℕ) :
    cleanCountFrom k (cor2PhaseSet k r) S (cor2Phase k (r + 1) ++ rest) =
      1 + cleanCountFrom k (cor2PhaseSet k (r + 1)) (cor2PhaseSet k r) rest := by
  have h0 : cor2Phase k (r + 1) = (cor2Phase k (r + 1)).drop 0 := rfl
  rw [h0, cor2Phase_drop_step (by omega : 0 < k), List.cons_append, cleanCountFrom]
  have hnotmem : cor2Elem k (r + 1) 0 ∉ cor2PhaseSet k r := cor2Elem_zero_not_mem_prev hk
  have hcard : (cor2PhaseSet k r).card = k := cor2PhaseSet_card hk r
  have hps : phaseStep k (cor2PhaseSet k r) S (cor2Elem k (r + 1) 0) =
      ({cor2Elem k (r + 1) 0}, cor2PhaseSet k r, true) := by
    unfold phaseStep
    rw [if_neg hnotmem, if_pos hcard]
  rw [hps]
  simp only [↓reduceIte]
  have hset : ({cor2Elem k (r + 1) 0} : Finset ℕ) =
      insert (cor2Elem k (r + 1) 0) ((Finset.range (k - (k - 1))).erase 0) := by
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hk1]
    have hre : (Finset.range 1).erase 0 = ∅ := by decide
    rw [hre]; simp
  have hdrop : (0 : ℕ) + 1 = k - (k - 1) := by omega
  rw [hset, hdrop, cor2_cleanCount_phase_tail hk rest (k - 1) le_rfl]

theorem cor2_cleanCount_tail {k R : ℕ} (hk : 1 ≤ k) :
    ∀ rem ≤ R, ∀ S : Finset ℕ,
      cleanCountFrom k (cor2PhaseSet k (R - rem)) S ((cor2Seq k R).drop ((R - rem + 1) * k)) = rem := by
  intro rem
  induction rem with
  | zero =>
    intro _ S
    simp [cor2Seq_drop_end, cleanCountFrom]
  | succ rem ih =>
    intro hrem S
    have hle : R - (rem + 1) + 1 ≤ R := by omega
    rw [cor2Seq_drop_step hk hle, cor2_cleanCount_phase hk S]
    have hidx : R - (rem + 1) + 1 = R - rem := by omega
    rw [hidx, ih (by omega)]
    omega

theorem cor2_cleanCount {k R : ℕ} (hk : 1 ≤ k) :
    cleanCount k ∅ (cor2Seq k R) = k + R := by
  unfold cleanCount
  have h0 : cor2Seq k R = (cor2Seq k R).drop (0 * k) := by simp
  rw [h0, cor2Seq_drop_step hk (Nat.zero_le R)]
  have hw := cor2_cleanCount_warmup hk ((cor2Seq k R).drop ((0 + 1) * k)) k le_rfl
  simp only [Nat.sub_self, Finset.range_zero, List.drop_zero] at hw
  rw [hw, ← cor2PhaseSet_zero k hk]
  have ht := cor2_cleanCount_tail (R := R) hk R le_rfl ∅
  simp only [Nat.sub_self] at ht
  rw [ht]

-- OPT upper bound: optCost k ∅ (cor2Seq k R) ≤ k + R
theorem cor2_optCost_le {k R : ℕ} (hk : 1 ≤ k) :
    optCost k ∅ (cor2Seq k R) ≤ k + R := by
  let Cs : Fin ((cor2Seq k R).length + 1) → Finset ℕ := fun t =>
    if t.1 ≤ k then Finset.range t.1 else cor2PhaseSet k ((t.1 - 1) / k)
  have htr : ValidCacheTraj k ∅ (cor2Seq k R) Cs := by
    refine ⟨by simp [Cs], fun i => ?_⟩
    have hi_lt : i.1 < (R + 1) * k := by simpa [cor2Seq_length] using i.2
    have hreq : (cor2Seq k R)[i] = cor2Elem k (i.1 / k) (i.1 % k) :=
      Option.some.inj (by
        change some (cor2Seq k R)[i.1] = some (cor2Elem k (i.1 / k) (i.1 % k))
        rw [← List.getElem?_eq_getElem i.2, cor2Seq_getElem? hi_lt])
    rw [hreq]
    by_cases hik : i.1 < k
    · -- Warmup miss
      right; left
      have hi_div : i.1 / k = 0 := Nat.div_eq_of_lt hik
      have hi_mod : i.1 % k = i.1 := Nat.mod_eq_of_lt hik
      have helem : cor2Elem k (i.1 / k) (i.1 % k) = i.1 := by
        rw [hi_div, hi_mod]; unfold cor2Elem; split_ifs <;> omega
      rw [helem]
      have hCi : Cs i.castSucc = Finset.range i.1 := by simp [Cs, le_of_lt hik]
      have hCi1 : Cs i.succ = Finset.range (i.1 + 1) := by
        simp [Cs, Nat.succ_le_of_lt hik]
      rw [hCi, hCi1]
      refine ⟨by simp, by rw [Finset.card_range]; exact hik, ?_⟩
      rw [Finset.range_add_one]
    · -- Phase r = i.1 / k ≥ 1
      have hr_pos : 1 ≤ i.1 / k := Nat.div_pos (Nat.le_of_not_lt hik) (by omega)
      by_cases hmod : i.1 % k = 0
      · -- First request of phase r: evict cor2Elem k (r - 1) 0
        right; right
        have hCi : Cs i.castSucc = cor2PhaseSet k (i.1 / k - 1) := by
          simp only [Cs, Fin.val_castSucc]
          by_cases hik_eq : i.1 = k
          · rw [if_pos (le_of_eq hik_eq)]
            have hd : i.1 / k - 1 = 0 := by rw [hik_eq, Nat.div_self (by omega)]
            rw [hd, cor2PhaseSet_zero k hk, hik_eq]
          · rw [if_neg (by omega)]
            have hsub : (i.1 - 1) / k = i.1 / k - 1 := by
              have hmul : i.1 = (i.1 / k) * k := by
                have := Nat.div_add_mod i.1 k
                nlinarith
              have h1 : i.1 - 1 = (i.1 / k - 1) * k + (k - 1) := by
                have : (i.1 / k) * k = (i.1 / k - 1) * k + k := by
                  have h' : i.1 / k = (i.1 / k - 1) + 1 := by omega
                  conv_lhs => rw [h']
                  ring
                omega
              rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by omega : k - 1 < k), zero_add]
            rw [hsub]
        have hCi1 : Cs i.succ = cor2PhaseSet k (i.1 / k) := by
          simp only [Cs, Fin.val_succ]
          rw [if_neg (by omega)]
          simp
        rw [hmod, hCi, hCi1]
        have hr_eq : i.1 / k = (i.1 / k - 1) + 1 := by omega
        refine ⟨by rw [hr_eq]; exact cor2Elem_zero_not_mem_prev hk,
          cor2PhaseSet_card hk _, cor2Elem k (i.1 / k - 1) 0,
          cor2Elem_mem_phaseSet (by omega), ?_⟩
        conv_lhs => rw [hr_eq]
        conv_rhs => rw [hr_eq]
        exact (cor2PhaseSet_erase_zero_insert hk).symm
      · -- Hit on 1 ≤ i.1 % k < k
        left
        have hgt : k < i.1 := by
          have : k ≤ i.1 := Nat.le_of_not_lt hik
          by_contra hle
          have heq : i.1 = k := by omega
          rw [heq, Nat.mod_self] at hmod
          exact hmod rfl
        have hsub : (i.1 - 1) / k = i.1 / k := by
          have hdivmod : i.1 = k * (i.1 / k) + i.1 % k := (Nat.div_add_mod i.1 k).symm
          have hmlt : i.1 % k < k := Nat.mod_lt _ (by omega)
          have h1 : i.1 - 1 = (i.1 % k - 1) + k * (i.1 / k) := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : i.1 % k - 1 < k), zero_add]
        have hCi : Cs i.castSucc = cor2PhaseSet k (i.1 / k) := by
          simp only [Cs, Fin.val_castSucc, if_neg (by omega : ¬ i.1 ≤ k), hsub]
        have hCi1 : Cs i.succ = cor2PhaseSet k (i.1 / k) := by
          simp only [Cs, Fin.val_succ, if_neg (by omega : ¬ i.1 + 1 ≤ k), Nat.add_sub_cancel]
        rw [hCi, hCi1]
        exact ⟨cor2Elem_mem_phaseSet (Nat.mod_lt _ (by omega)), rfl⟩
  have hcost_le : trajCost (cor2Seq k R) Cs ≤ k + R := by
    unfold trajCost
    set S_miss := Finset.univ.filter (fun i : Fin (cor2Seq k R).length => (cor2Seq k R)[i] ∉ Cs i.castSucc)
    set A := Finset.univ.filter (fun i : Fin (cor2Seq k R).length => i.1 < k)
    set B := Finset.univ.filter (fun i : Fin (cor2Seq k R).length => k ≤ i.1 ∧ i.1 % k = 0)
    have hsub : S_miss ⊆ A ∪ B := by
      intro i hi
      simp only [S_miss, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hik : i.1 < k
      · left; exact hik
      · right; refine ⟨Nat.le_of_not_lt hik, ?_⟩
        by_contra hmod
        have hgt : k < i.1 := by
          have : k ≤ i.1 := Nat.le_of_not_lt hik
          by_contra hle; have heq : i.1 = k := by omega
          rw [heq, Nat.mod_self] at hmod; exact hmod rfl
        have hdivmod : i.1 = k * (i.1 / k) + i.1 % k := (Nat.div_add_mod i.1 k).symm
        have hmlt : i.1 % k < k := Nat.mod_lt _ (by omega)
        have hsub1 : (i.1 - 1) / k = i.1 / k := by
          have h1 : i.1 - 1 = (i.1 % k - 1) + k * (i.1 / k) := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : i.1 % k - 1 < k), zero_add]
        have hCi : Cs i.castSucc = cor2PhaseSet k (i.1 / k) := by
          simp only [Cs, Fin.val_castSucc, if_neg (by omega : ¬ i.1 ≤ k), hsub1]
        have hilt : i.1 < (R + 1) * k := by simpa [cor2Seq_length] using i.2
        have hreq : (cor2Seq k R)[i] = cor2Elem k (i.1 / k) (i.1 % k) :=
          Option.some.inj (by
            change some (cor2Seq k R)[i.1] = some (cor2Elem k (i.1 / k) (i.1 % k))
            rw [← List.getElem?_eq_getElem i.2, cor2Seq_getElem? hilt])
        rw [hreq, hCi] at hi
        exact hi (cor2Elem_mem_phaseSet (Nat.mod_lt _ (by omega)))
    have hA_card : A.card ≤ k := by
      have hinj : Set.InjOn (fun i : Fin (cor2Seq k R).length => i.1) (A : Set _) :=
        fun _ _ _ _ h => Fin.ext h
      calc A.card = (A.image (fun i : Fin (cor2Seq k R).length => i.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range k).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨i, hi, rfl⟩
            exact Finset.mem_range.mpr hi
        _ = k := Finset.card_range k
    have hB_card : B.card ≤ R := by
      have hinj : Set.InjOn (fun i : Fin (cor2Seq k R).length => i.1 / k - 1) (B : Set _) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        apply Fin.ext
        have ha1 : 1 ≤ a.1 / k := Nat.div_pos ha.1 (by omega)
        have hb1 : 1 ≤ b.1 / k := Nat.div_pos hb.1 (by omega)
        dsimp only at hab
        have hdiv : a.1 / k = b.1 / k := by omega
        have hae : a.1 = k * (a.1 / k) + a.1 % k := (Nat.div_add_mod a.1 k).symm
        have hbe : b.1 = k * (b.1 / k) + b.1 % k := (Nat.div_add_mod b.1 k).symm
        rw [hae, hbe, ha.2, hb.2, hdiv]
      calc B.card = (B.image (fun i : Fin (cor2Seq k R).length => i.1 / k - 1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range R).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨i, ⟨hi1, _⟩, rfl⟩
            have hilt : i.1 < (R + 1) * k := by simpa [cor2Seq_length] using i.2
            have hdivlt : i.1 / k < R + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hilt
            have hdivpos : 1 ≤ i.1 / k := Nat.div_pos hi1 (by omega)
            exact Finset.mem_range.mpr (by omega)
        _ = R := Finset.card_range R
    calc S_miss.card ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ k + R := Nat.add_le_add hA_card hB_card
  exact le_trans (optCost_le_trajCost htr) hcost_le

-- Exact nextArrival values on cor2Seq
theorem cor2_nextArrival_pos {k R r i : ℕ} (hk : 1 ≤ k) (hr : r < R) (hi1 : 1 ≤ i) (hi2 : i < k) :
    nextArrival (cor2Seq k R) (r * k + i) = (r + 1) * k + i := by
  have hlt1 : r * k + i < (R + 1) * k := by nlinarith
  have hlt2 : (r + 1) * k + i < (R + 1) * k := by nlinarith
  apply nextArrival_eq_of_first (by rw [cor2Seq_length]; exact hlt2) (by nlinarith)
  · rw [cor2Seq_getElem? hlt2, cor2Seq_getElem? hlt1]
    have hm1 : (r * k + i) % k = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2]
    have hm2 : ((r + 1) * k + i) % k = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2]
    rw [hm1, hm2]
    simp [cor2Elem, show i ≠ 0 by omega]
  · intro s hs1 hs2
    have hslt : s < (R + 1) * k := lt_trans hs2 hlt2
    rw [cor2Seq_getElem? hslt, cor2Seq_getElem? hlt1]
    have hm1 : (r * k + i) % k = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2]
    rw [hm1]
    simp only [ne_eq, Option.some.injEq]
    intro heq
    have hsi : cor2Elem k (s / k) (s % k) = i := by
      simpa [cor2Elem, show i ≠ 0 by omega] using heq
    have hsm : s % k = i := by
      unfold cor2Elem at hsi
      by_cases hs0 : s % k = 0
      · rw [if_pos hs0] at hsi; split_ifs at hsi <;> omega
      · rw [if_neg hs0] at hsi; exact hsi
    have hdivmod : s = k * (s / k) + s % k := (Nat.div_add_mod s k).symm
    have hdiv_ge : r < s / k := by nlinarith
    have hdiv_lt : s / k < r + 1 := by nlinarith
    omega

theorem cor2_nextArrival_zero {k R r : ℕ} (hk : 1 ≤ k) (hr : r < R) :
    nextArrival (cor2Seq k R) (r * k) = (r + 2) * k := by
  have hlt1 : r * k < (R + 1) * k := by nlinarith
  by_cases hr2 : r + 2 ≤ R
  · have hlt2 : (r + 2) * k < (R + 1) * k := by nlinarith
    apply nextArrival_eq_of_first (by rw [cor2Seq_length]; exact hlt2) (by nlinarith)
    · rw [cor2Seq_getElem? hlt2, cor2Seq_getElem? hlt1]
      rw [Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left,
        Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
      simp [cor2Elem, Nat.add_mod]
    · intro s hs1 hs2
      have hslt : s < (R + 1) * k := lt_trans hs2 hlt2
      rw [cor2Seq_getElem? hslt, cor2Seq_getElem? hlt1]
      rw [Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
      simp only [ne_eq, Option.some.injEq]
      intro heq
      have hs0 : s % k = 0 := by
        by_contra hne
        unfold cor2Elem at heq
        rw [if_neg hne, if_pos rfl] at heq
        have hltm : s % k < k := Nat.mod_lt _ (by omega)
        split_ifs at heq <;> omega
      have hdivmod : s = k * (s / k) + s % k := (Nat.div_add_mod s k).symm
      have hdiv_eq : s / k = r + 1 := by nlinarith
      rw [hs0, hdiv_eq] at heq
      exact cor2Elem_zero_ne_succ k r hk heq
  · have hr_eq : r + 1 = R := by omega
    have hlen : (r + 2) * k = (cor2Seq k R).length := by rw [cor2Seq_length]; nlinarith
    rw [hlen]
    apply nextArrival_eq_length
    intro s hs1 hs2
    have hslt : s < (R + 1) * k := by simpa [cor2Seq_length] using hs2
    rw [cor2Seq_getElem? hslt, cor2Seq_getElem? hlt1]
    rw [Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    simp only [ne_eq, Option.some.injEq]
    intro heq
    have hs0 : s % k = 0 := by
      by_contra hne
      unfold cor2Elem at heq
      rw [if_neg hne, if_pos rfl] at heq
      have hltm : s % k < k := Nat.mod_lt _ (by omega)
      split_ifs at heq <;> omega
    have hdivmod : s = k * (s / k) + s % k := (Nat.div_add_mod s k).symm
    have hdiv_eq : s / k = r + 1 := by nlinarith
    rw [hs0, hdiv_eq] at heq
    exact cor2Elem_zero_ne_succ k r hk heq

theorem cor2_nextArrival_last {k R i : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    nextArrival (cor2Seq k R) (R * k + i) = (R + 1) * k := by
  rw [← cor2Seq_length k R]
  apply nextArrival_eq_length
  intro s hs1 hs2
  have hlt1 : R * k + i < (R + 1) * k := by nlinarith
  have hslt : s < (R + 1) * k := by simpa [cor2Seq_length] using hs2
  rw [cor2Seq_getElem? hslt, cor2Seq_getElem? hlt1]
  have hm1 : (R * k + i) % k = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hd1 : (R * k + i) / k = R := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have hds : s / k = R := by
    have hdivmod : s = k * (s / k) + s % k := (Nat.div_add_mod s k).symm
    have hltm : s % k < k := Nat.mod_lt _ (by omega)
    have hge : R ≤ s / k := by
      by_contra hlt
      have : s / k + 1 ≤ R := by omega
      nlinarith
    have hle : s / k ≤ R := by
      by_contra hgt
      have h1 : R + 1 ≤ s / k := by omega
      have h2 : k * (R + 1) ≤ k * (s / k) := Nat.mul_le_mul_left k h1
      have h3 : (R + 1) * k = k * (R + 1) := Nat.mul_comm _ _
      omega
    omega
  have hms : i < s % k := by
    have hdivmod : s = k * (s / k) + s % k := (Nat.div_add_mod s k).symm
    nlinarith
  have hmslt : s % k < k := Nat.mod_lt _ (by omega)
  rw [hm1, hd1, hds]
  simp only [ne_eq, Option.some.injEq]
  unfold cor2Elem
  rw [if_neg (by omega : s % k ≠ 0)]
  split_ifs <;> omega

-- Prediction error bound: predError absLoss (cor2Seq k R) (cor2Pred k) ≤ 20301 * R + k^2
theorem cor2_predError_le {k R : ℕ} (hk : 202 ≤ k) :
    predError absLoss (cor2Seq k R) (cor2Pred k) ≤ 20301 * (R : ℝ) + (k : ℝ) * (k : ℝ) := by
  unfold predError
  have hlen : (cor2Seq k R).length = (R + 1) * k := cor2Seq_length k R
  have hsum_eq : ∑ i : Fin (cor2Seq k R).length,
      absLoss (nextArrival (cor2Seq k R) i.1 : ℝ) (cor2Pred k i.1) =
      ∑ r ∈ Finset.range (R + 1), ∑ i ∈ Finset.range k,
        absLoss (nextArrival (cor2Seq k R) (r * k + i) : ℝ) (cor2Pred k (r * k + i)) := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_bij (fun p _ => ⟨p.1 * k + p.2, by
      rw [hlen]
      have hp1 : p.1 < R + 1 := Finset.mem_range.mp (Finset.mem_product.mp ‹_›).1
      have hp2 : p.2 < k := Finset.mem_range.mp (Finset.mem_product.mp ‹_›).2
      nlinarith⟩)
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have hval : p₁.1 * k + p₁.2 = p₂.1 * k + p₂.2 := congrArg Fin.val heq
      have h12 : p₁.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
      have h22 : p₂.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
      have hq : p₁.1 = p₂.1 := by nlinarith
      rw [hq] at hval
      exact Prod.ext hq (by omega)
    · intro idx _
      have hlt : idx.1 < (R + 1) * k := hlen ▸ idx.2
      refine ⟨(idx.1 / k, idx.1 % k), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr hlt, Nat.mod_lt _ (by omega)⟩
      · apply Fin.ext; dsimp only; linarith [Nat.div_add_mod idx.1 k]
    · intro p _; rfl
  rw [hsum_eq, Finset.sum_range_succ]
  -- Bound phases r < R
  have hmain : ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range k,
      absLoss (nextArrival (cor2Seq k R) (r * k + i) : ℝ) (cor2Pred k (r * k + i)) ≤
      20301 * (R : ℝ) := by
    calc ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range k,
          absLoss (nextArrival (cor2Seq k R) (r * k + i) : ℝ) (cor2Pred k (r * k + i))
        ≤ ∑ _r ∈ Finset.range R, (20301 : ℝ) := by
          apply Finset.sum_le_sum
          intro r hr
          have hrlt : r < R := Finset.mem_range.mp hr
          have hterm : ∀ i ∈ Finset.range k,
              absLoss (nextArrival (cor2Seq k R) (r * k + i) : ℝ) (cor2Pred k (r * k + i)) ≤
                if i = 0 ∨ k - 200 ≤ i then (101 : ℝ) else 0 := by
            intro i hi
            have hilt : i < k := Finset.mem_range.mp hi
            have hd : (r * k + i) / k = r := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hilt, zero_add]
            have hm : (r * k + i) % k = i := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hilt]
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (Or.inl rfl), add_zero, cor2_nextArrival_zero (by omega) hrlt]
              unfold cor2Pred absLoss
              rw [Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left, if_pos rfl]
              push_cast
              have : ((r : ℝ) + 2) * (k : ℝ) - (((r : ℝ) + 2) * (k : ℝ) - 101) = 101 := by ring
              rw [this, abs_of_nonneg (by norm_num)]
            · rw [cor2_nextArrival_pos (by omega) hrlt (by omega) hilt]
              by_cases hilt200 : i < k - 200
              · rw [if_neg (by omega)]
                unfold cor2Pred absLoss
                rw [hd, hm, if_neg hi0, if_pos hilt200]
                push_cast
                simp
              · rw [if_pos (Or.inr (by omega))]
                unfold cor2Pred absLoss
                rw [hd, hm, if_neg hi0, if_neg hilt200]
                have hj_lt : i - (k - 200) < 200 := by omega
                have hj_nat : i = (k - 200) + (i - (k - 200)) := by omega
                have hj_eq : (i : ℝ) = ((k - 200 : ℕ) : ℝ) + ((i - (k - 200) : ℕ) : ℝ) := by
                  rw [← Nat.cast_add, ← hj_nat]
                have hk_eq : ((k - 200 : ℕ) : ℝ) = (k : ℝ) - 200 := by
                  rw [Nat.cast_sub (by omega)]; norm_num
                set j : ℝ := ((i - (k - 200) : ℕ) : ℝ)
                have hj0 : 0 ≤ j := Nat.cast_nonneg _
                have hj199 : j ≤ 199 := by
                  have h199 : i - (k - 200) ≤ 199 := by omega
                  have hle : ((i - (k - 200) : ℕ) : ℝ) ≤ ((199 : ℕ) : ℝ) := Nat.cast_le.mpr h199
                  rw [Nat.cast_ofNat] at hle
                  exact hle
                push_cast
                rw [hj_eq, hk_eq]
                have hdiff : ((r : ℝ) + 1) * (k : ℝ) + ((k : ℝ) - 200 + j) -
                    (((r : ℝ) + 2) * (k : ℝ) - 100 - j / 400) = j + j / 400 - 100 := by ring
                rw [hdiff, abs_le]
                constructor <;> linarith
          calc ∑ i ∈ Finset.range k,
                absLoss (nextArrival (cor2Seq k R) (r * k + i) : ℝ) (cor2Pred k (r * k + i))
              ≤ ∑ i ∈ Finset.range k, (if i = 0 ∨ k - 200 ≤ i then (101 : ℝ) else 0) :=
                Finset.sum_le_sum hterm
            _ = (((Finset.range k).filter (fun i => i = 0 ∨ k - 200 ≤ i)).card : ℝ) * 101 := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
            _ ≤ 201 * 101 := by
                have hcard : ((Finset.range k).filter (fun i => i = 0 ∨ k - 200 ≤ i)).card ≤ 201 := by
                  have hsub : (Finset.range k).filter (fun i => i = 0 ∨ k - 200 ≤ i) ⊆
                      insert 0 (Finset.Ico (k - 200) k) := by
                    intro x hx
                    simp only [Finset.mem_filter, Finset.mem_range] at hx
                    simp only [Finset.mem_insert, Finset.mem_Ico]
                    rcases hx.2 with rfl | hge
                    · left; rfl
                    · right; exact ⟨hge, hx.1⟩
                  calc ((Finset.range k).filter (fun i => i = 0 ∨ k - 200 ≤ i)).card
                      ≤ (insert 0 (Finset.Ico (k - 200) k)).card := Finset.card_le_card hsub
                    _ ≤ 1 + (Finset.Ico (k - 200) k).card := by
                        have := Finset.card_insert_le 0 (Finset.Ico (k - 200) k); omega
                    _ = 201 := by rw [Nat.card_Ico]; omega
                have hcr : (((Finset.range k).filter (fun i => i = 0 ∨ k - 200 ≤ i)).card : ℝ) ≤ 201 := by
                  exact_mod_cast hcard
                linarith
            _ = 20301 := by norm_num
      _ = 20301 * (R : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Bound final phase r = R
  have hlast : ∑ i ∈ Finset.range k,
      absLoss (nextArrival (cor2Seq k R) (R * k + i) : ℝ) (cor2Pred k (R * k + i)) ≤
      (k : ℝ) * (k : ℝ) := by
    calc ∑ i ∈ Finset.range k,
          absLoss (nextArrival (cor2Seq k R) (R * k + i) : ℝ) (cor2Pred k (R * k + i))
        ≤ ∑ _i ∈ Finset.range k, (k : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hilt : i < k := Finset.mem_range.mp hi
          rw [cor2_nextArrival_last (by omega) hilt]
          have hd : (R * k + i) / k = R := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hilt, zero_add]
          have hm : (R * k + i) % k = i := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hilt]
          unfold cor2Pred absLoss
          rw [hd, hm]
          have hkr : (202 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hir : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hilt
          by_cases hi0 : i = 0
          · rw [if_pos hi0]; push_cast
            have : ((R : ℝ) + 1) * (k : ℝ) - (((R : ℝ) + 2) * (k : ℝ) - 101) = 101 - (k : ℝ) := by ring
            rw [this, abs_le]; constructor <;> linarith
          · rw [if_neg hi0]
            by_cases hilt200 : i < k - 200
            · rw [if_pos hilt200]; push_cast
              have : ((R : ℝ) + 1) * (k : ℝ) - (((R : ℝ) + 1) * (k : ℝ) + (i : ℝ)) = -(i : ℝ) := by ring
              rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact hir
            · rw [if_neg hilt200]
              have hj199 : ((i - (k - 200) : ℕ) : ℝ) ≤ 199 := by
                exact_mod_cast (show i - (k - 200) ≤ 199 by omega)
              have hj0 : (0 : ℝ) ≤ ((i - (k - 200) : ℕ) : ℝ) := Nat.cast_nonneg _
              push_cast
              have : ((R : ℝ) + 1) * (k : ℝ) - (((R : ℝ) + 2) * (k : ℝ) - 100 -
                  ((i - (k - 200) : ℕ) : ℝ) / 400) =
                  100 + ((i - (k - 200) : ℕ) : ℝ) / 400 - (k : ℝ) := by ring
              rw [this, abs_le]; constructor <;> linarith
      _ = (k : ℝ) * (k : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

-- Stored predictions in phase r (1 ≤ r ≤ R) for elements not yet seen in phase r
theorem cor2_storedPred_zero {k R r i : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ R) (hi : i < k) :
    storedPred (cor2Seq k R) (cor2Pred k) (r * k + i) (cor2Elem k (r - 1) 0) =
      cor2Pred k ((r - 1) * k) := by
  have hmul : r * k = (r - 1) * k + k := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq]; ring
  have hlast : (r - 1) * k < r * k + i := by omega
  have hlt_len : (r - 1) * k < (R + 1) * k := by nlinarith
  apply storedPred_eq_of_lastIdx _ _ (j := (r - 1) * k) hlast
  · rw [cor2Seq_getElem? hlt_len, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
  · intro m hm1 hm2
    have hmlt : m < (R + 1) * k := by nlinarith
    rw [cor2Seq_getElem? hmlt]
    simp only [ne_eq, Option.some.injEq]
    intro heq
    have hm0 : m % k = 0 := by
      by_contra hne
      unfold cor2Elem at heq
      rw [if_neg hne, if_pos rfl] at heq
      have hltm : m % k < k := Nat.mod_lt _ (by omega)
      split_ifs at heq <;> omega
    have hdivmod : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
    have hdiv_ge : r ≤ m / k := by
      by_contra hlt
      have : m / k ≤ r - 1 := by omega
      nlinarith
    have hdiv_le : m / k ≤ r := by
      by_contra hgt
      have : r + 1 ≤ m / k := by omega
      nlinarith
    have hdiv_eq : m / k = r := by omega
    rw [hm0, hdiv_eq] at heq
    have hr_eq : r = (r - 1) + 1 := by omega
    rw [hr_eq] at heq
    exact cor2Elem_zero_ne_succ k (r - 1) hk heq

theorem cor2_storedPred_pos {k R r i e : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ R)
    (hi : i < k) (he1 : 1 ≤ e) (he2 : e < k) (hie : i ≤ e) :
    storedPred (cor2Seq k R) (cor2Pred k) (r * k + i) e =
      cor2Pred k ((r - 1) * k + e) := by
  have hlast : (r - 1) * k + e < r * k + i := by
    have : r * k = (r - 1) * k + k := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_eq]; ring
    omega
  have hlt_len : (r - 1) * k + e < (R + 1) * k := by nlinarith
  apply storedPred_eq_of_lastIdx _ _ (j := (r - 1) * k + e) hlast
  · rw [cor2Seq_getElem? hlt_len]
    have hm : ((r - 1) * k + e) % k = e := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he2]
    rw [hm]; unfold cor2Elem; rw [if_neg (by omega)]
  · intro m hm1 hm2
    have hmlt : m < (R + 1) * k := by nlinarith
    rw [cor2Seq_getElem? hmlt]
    simp only [ne_eq, Option.some.injEq]
    intro heq
    have hme : m % k = e := by
      unfold cor2Elem at heq
      by_cases hm0 : m % k = 0
      · rw [if_pos hm0] at heq; split_ifs at heq <;> omega
      · rw [if_neg hm0] at heq; exact heq
    have hdivmod : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
    have hdiv_ge : r - 1 < m / k := by nlinarith
    have hdiv_lt : m / k < r := by nlinarith
    omega

-- Strict ordering of cor2Pred values in phase r'
theorem cor2Pred_val_zero {k r' : ℕ} (hk : 1 ≤ k) :
    cor2Pred k (r' * k) = ((r' + 2) * k : ℝ) - 101 := by
  unfold cor2Pred
  rw [Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left, if_pos rfl]

theorem cor2Pred_val_good {k r' i : ℕ} (hk : 202 ≤ k) (hi1 : 1 ≤ i) (hi2 : i < k - 200) :
    cor2Pred k (r' * k + i) = ((r' + 1) * k + i : ℝ) := by
  unfold cor2Pred
  have hd : (r' * k + i) / k = r' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega : i < k), zero_add]
  have hm : (r' * k + i) % k = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < k)]
  rw [hd, hm, if_neg (by omega), if_pos hi2]

theorem cor2Pred_val_bad {k r' i : ℕ} (hk : 202 ≤ k) (hi1 : k - 200 ≤ i) (hi2 : i < k) :
    cor2Pred k (r' * k + i) = ((r' + 2) * k : ℝ) - 100 - ((i - (k - 200) : ℕ) : ℝ) / 400 := by
  unfold cor2Pred
  have hd : (r' * k + i) / k = r' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi2, zero_add]
  have hm : (r' * k + i) % k = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2]
  rw [hd, hm, if_neg (by omega), if_neg (by omega)]

-- Exact PM cost on cor2Seq: warmup + 201 misses per phase
theorem cor2_pm_warmup {k R : ℕ} (hk : 1 ≤ k)
    (tie : (ℕ → ℝ) → (U : Finset ℕ) → U.Nonempty → ℕ)
    (rest : List ℕ) :
    ∀ d ≤ k,
      pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
        (k - d) (Finset.range (k - d)) (Finset.range (k - d)) ∅ (fun _ => 0)
        ((cor2Phase k 0).drop (k - d) ++ rest) =
      (d : ℝ) + pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
        k (Finset.range k) (Finset.range k) ∅ (fun _ => 0) rest := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [cor2Phase_drop_end]
  | succ d ih =>
    intro hd
    have hj : k - (d + 1) < k := by omega
    rw [cor2Phase_drop_step hj, List.cons_append, pmExpectedCostAux]
    have helem : cor2Elem k 0 (k - (d + 1)) = k - (d + 1) := by
      unfold cor2Elem; split_ifs <;> omega
    rw [helem, if_neg (by simp), if_pos (by rw [Finset.card_range]; exact hj)]
    have hins : insert (k - (d + 1)) (Finset.range (k - (d + 1))) = Finset.range (k - d) := by
      have hkd : k - d = k - (d + 1) + 1 := by omega
      rw [hkd, Finset.range_add_one]
    have hkd : k - (d + 1) + 1 = k - d := by omega
    rw [hins, hkd, ih (by omega)]
    push_cast; ring

theorem cor2_pm_good_hits {k R r : ℕ} (hk : 202 ≤ k)
    (tie : (ℕ → ℝ) → (U : Finset ℕ) → U.Nonempty → ℕ)
    (clen : ℕ → ℕ) (rest : List ℕ) :
    ∀ d ≤ k - 201,
      pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
        (r * k + (k - 200 - d))
        (insert (cor2Elem k r 0) ((cor2PhaseSet k (r - 1)).erase (k - 200)))
        (insert (cor2Elem k r 0) ((Finset.range (k - 200 - d)).erase 0))
        (cor2PhaseSet k (r - 1)) clen
        ((cor2Phase k r).drop (k - 200 - d) ++ rest) =
      pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
        (r * k + (k - 200))
        (insert (cor2Elem k r 0) ((cor2PhaseSet k (r - 1)).erase (k - 200)))
        (insert (cor2Elem k r 0) ((Finset.range (k - 200)).erase 0))
        (cor2PhaseSet k (r - 1)) clen
        ((cor2Phase k r).drop (k - 200) ++ rest) := by
  intro d
  induction d with
  | zero =>
    intro _; simp
  | succ d ih =>
    intro hd
    set j := k - 200 - (d + 1)
    have hj_pos : 1 ≤ j := by omega
    have hj_lt : j < k - 200 := by omega
    rw [cor2Phase_drop_step (by omega : j < k), List.cons_append, pmExpectedCostAux]
    have helem : cor2Elem k r j = j := by unfold cor2Elem; rw [if_neg (by omega)]
    rw [helem]
    have hmemC : j ∈ insert (cor2Elem k r 0) ((cor2PhaseSet k (r - 1)).erase (k - 200)) := by
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_erase]
      refine ⟨by omega, ?_⟩
      unfold cor2PhaseSet
      apply Finset.mem_insert_of_mem
      simp only [Finset.mem_erase, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    rw [if_pos hmemC]
    have hM_ins : insert j (insert (cor2Elem k r 0) ((Finset.range j).erase 0)) =
        insert (cor2Elem k r 0) ((Finset.range (k - 200 - d)).erase 0) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro (rfl | hx | ⟨hx0, hxlt⟩)
        · right; exact ⟨by omega, by omega⟩
        · left; exact hx
        · right; exact ⟨hx0, by omega⟩
      · rintro (hx | ⟨hx0, hxlt⟩)
        · right; left; exact hx
        · by_cases hxj : x = j
          · left; exact hxj
          · right; right; exact ⟨hx0, by omega⟩
    have hstep : r * k + j + 1 = r * k + (k - 200 - d) := by omega
    have hstep2 : j + 1 = k - 200 - d := by omega
    rw [hM_ins, hstep, hstep2]
    exact ih (by omega)

theorem cor2_pm_bad_chain {k R r : ℕ} (hk : 202 ≤ k) (hHk : 202 ≤ harmonicNum k)
    (hr1 : 1 ≤ r) (hr2 : r ≤ R)
    (tie : (ℕ → ℝ) → (U : Finset ℕ) → U.Nonempty → ℕ) (htie : IsBeladyRule tie)
    (rest : List ℕ) :
    ∀ d ≤ 199, ∀ clen : ℕ → ℕ, clen (k - 1 - d) = 200 - d →
      ∃ clen' : ℕ → ℕ,
        pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
          (r * k + (k - 1 - d))
          (insert (cor2Elem k r 0) ((cor2PhaseSet k (r - 1)).erase (k - 1 - d)))
          (insert (cor2Elem k r 0) ((Finset.range (k - 1 - d)).erase 0))
          (cor2PhaseSet k (r - 1)) clen
          ((cor2Phase k r).drop (k - 1 - d) ++ rest) =
        ((d + 1 : ℕ) : ℝ) +
          pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
            ((r + 1) * k) (cor2PhaseSet k r) (cor2PhaseSet k r) (cor2PhaseSet k (r - 1))
            clen' rest := by
  intro d
  induction d with
  | zero =>
    intro _ clen hcl
    simp only [Nat.sub_zero, zero_add] at hcl ⊢
    rw [cor2Phase_drop_step (by omega : k - 1 < k), List.cons_append, pmExpectedCostAux]
    have helem : cor2Elem k r (k - 1) = k - 1 := by unfold cor2Elem; rw [if_neg (by omega)]
    rw [helem]
    set C := insert (cor2Elem k r 0) ((cor2PhaseSet k (r - 1)).erase (k - 1))
    set M := insert (cor2Elem k r 0) ((Finset.range (k - 1)).erase 0)
    have hnotC : k - 1 ∉ C := by
      simp only [C, Finset.mem_insert, Finset.mem_erase, cor2Elem, ↓reduceIte]
      push Not; refine ⟨by split_ifs <;> omega, fun h => absurd rfl h⟩
    have hCcard : C.card = k := by
      have hmem1 : k - 1 ∈ cor2PhaseSet k (r - 1) := by
        unfold cor2PhaseSet; apply Finset.mem_insert_of_mem
        simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨by omega, by omega⟩
      have hnot0 : cor2Elem k r 0 ∉ (cor2PhaseSet k (r - 1)).erase (k - 1) := by
        have hprev : cor2Elem k r 0 ∉ cor2PhaseSet k (r - 1) := by
          have hr_eq : r = (r - 1) + 1 := by omega
          rw [hr_eq]; exact cor2Elem_zero_not_mem_prev (by omega)
        intro h; exact hprev (Finset.mem_of_mem_erase h)
      rw [show C.card = ((cor2PhaseSet k (r - 1)).erase (k - 1)).card + 1 from
        Finset.card_insert_of_notMem hnot0]
      rw [Finset.card_erase_of_mem hmem1, cor2PhaseSet_card (by omega)]
      omega
    have hMne : M.card ≠ k := by
      have h0n : cor2Elem k r 0 ∉ (Finset.range (k - 1)).erase 0 := by
        unfold cor2Elem; by_cases hr : r % 2 = 0 <;> simp [hr]
      rw [show M.card = ((Finset.range (k - 1)).erase 0).card + 1 from
        Finset.card_insert_of_notMem h0n]
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    rw [if_neg hnotC, if_neg (by omega : ¬ C.card < k)]
    dsimp only
    simp only [hMne, ↓reduceIte]
    have hU_eq : C \ M = {cor2Elem k (r - 1) 0} := by
      ext x
      simp only [C, M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_range,
        Finset.mem_singleton, cor2PhaseSet]
      constructor
      · rintro ⟨hx0 | ⟨hxk1, hxp | ⟨hx0', hxk⟩⟩, hnm⟩
        · exact absurd (Or.inl hx0) hnm
        · exact hxp
        · exact absurd (Or.inr ⟨hx0', by omega⟩) hnm
      · rintro rfl
        have hr_eq : r = (r - 1) + 1 := by omega
        refine ⟨Or.inr ⟨?_, Or.inl rfl⟩, ?_⟩
        · unfold cor2Elem; split_ifs <;> omega
        · push Not
          refine ⟨?_, fun hx0 => ?_⟩
          · rw [hr_eq]; exact (cor2Elem_zero_ne_succ k (r - 1) (by omega)).symm
          · unfold cor2Elem at hx0 ⊢; split_ifs at hx0 ⊢ <;> omega
    have hU : (C \ M).Nonempty := by rw [hU_eq]; exact Finset.singleton_nonempty _
    rw [dif_pos hU]
    have hbr : k - 1 ∉ cor2PhaseSet k (r - 1) ∨
        ((if k - 1 ∉ cor2PhaseSet k (r - 1) then 1 else clen (k - 1) + 1 : ℕ) : ℝ) ≤
        1 * harmonicNum k := by
      right
      have hmemS : k - 1 ∈ cor2PhaseSet k (r - 1) := by
        unfold cor2PhaseSet; apply Finset.mem_insert_of_mem
        simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨by omega, by omega⟩
      rw [if_neg (not_not.mpr hmemS), hcl]
      push_cast; linarith
    rw [if_pos hbr]
    have hev : tie (storedPred (cor2Seq k R) (cor2Pred k) (r * k + (k - 1))) (C \ M) hU =
        cor2Elem k (r - 1) 0 := by
      have hmem := (htie.1 (storedPred (cor2Seq k R) (cor2Pred k) (r * k + (k - 1))) (C \ M) hU).1
      set ev := tie (storedPred (cor2Seq k R) (cor2Pred k) (r * k + (k - 1))) (C \ M) hU
      rw [hU_eq, Finset.mem_singleton] at hmem
      exact hmem
    rw [hev]
    have hC_next : insert (k - 1) (C.erase (cor2Elem k (r - 1) 0)) = cor2PhaseSet k r := by
      ext x
      simp only [C, cor2PhaseSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨hne0, hx | ⟨hxk1, hxp | ⟨hx0, hxk⟩⟩⟩)
        · right; exact ⟨by omega, by omega⟩
        · left; exact hx
        · exact absurd hxp hne0
        · right; exact ⟨hx0, hxk⟩
      · rintro (rfl | ⟨hx0, hxk⟩)
        · right; refine ⟨?_, Or.inl rfl⟩
          have hr_eq : r = (r - 1) + 1 := by omega
          rw [hr_eq]; exact cor2Elem_zero_ne_succ k (r - 1) (by omega)
        · by_cases hxk1 : x = k - 1
          · left; exact hxk1
          · right; refine ⟨?_, Or.inr ⟨hxk1, Or.inr ⟨hx0, hxk⟩⟩⟩
            unfold cor2Elem; split_ifs <;> omega
    have hM_next : insert (k - 1) M = cor2PhaseSet k r := by
      ext x
      simp only [M, cor2PhaseSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro (rfl | hx | ⟨hx0, hxk1⟩)
        · right; exact ⟨by omega, by omega⟩
        · left; exact hx
        · right; exact ⟨hx0, by omega⟩
      · rintro (hx | ⟨hx0, hxk⟩)
        · right; left; exact hx
        · by_cases hxk1 : x = k - 1
          · left; exact hxk1
          · right; right; exact ⟨hx0, by omega⟩
    have ht_next : r * k + (k - 1) + 1 = (r + 1) * k := by
      have : (r + 1) * k = r * k + k := by ring
      omega
    have hk_next : k - 1 + 1 = k := by omega
    rw [hC_next, hM_next, ht_next, hk_next, cor2Phase_drop_end, List.nil_append]
    exact ⟨_, by push_cast; rfl⟩
  | succ d ih =>
    intro hd clen hcl
    set j := k - 1 - (d + 1)
    have hj_lo : k - 200 ≤ j := by omega
    have hj_hi : j + 1 < k := by omega
    rw [cor2Phase_drop_step (by omega : j < k), List.cons_append, pmExpectedCostAux]
    have helem : cor2Elem k r j = j := by unfold cor2Elem; rw [if_neg (by omega)]
    rw [helem]
    set C := insert (cor2Elem k r 0) ((cor2PhaseSet k (r - 1)).erase j)
    set M := insert (cor2Elem k r 0) ((Finset.range j).erase 0)
    have hnotC : j ∉ C := by
      simp only [C, Finset.mem_insert, Finset.mem_erase, cor2Elem, ↓reduceIte]
      push Not; refine ⟨by split_ifs <;> omega, fun h => absurd rfl h⟩
    have hCcard : C.card = k := by
      have hmem1 : j ∈ cor2PhaseSet k (r - 1) := by
        unfold cor2PhaseSet; apply Finset.mem_insert_of_mem
        simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨by omega, by omega⟩
      have hnot0 : cor2Elem k r 0 ∉ (cor2PhaseSet k (r - 1)).erase j := by
        have hprev : cor2Elem k r 0 ∉ cor2PhaseSet k (r - 1) := by
          have hr_eq : r = (r - 1) + 1 := by omega
          rw [hr_eq]; exact cor2Elem_zero_not_mem_prev (by omega)
        intro h; exact hprev (Finset.mem_of_mem_erase h)
      rw [show C.card = ((cor2PhaseSet k (r - 1)).erase j).card + 1 from
        Finset.card_insert_of_notMem hnot0]
      rw [Finset.card_erase_of_mem hmem1, cor2PhaseSet_card (by omega)]
      omega
    have hMne : M.card ≠ k := by
      have h0n : cor2Elem k r 0 ∉ (Finset.range j).erase 0 := by
        unfold cor2Elem; by_cases hr : r % 2 = 0 <;> simp [hr] <;> omega
      rw [show M.card = ((Finset.range j).erase 0).card + 1 from
        Finset.card_insert_of_notMem h0n]
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    rw [if_neg hnotC, if_neg (by omega : ¬ C.card < k)]
    dsimp only
    simp only [hMne, ↓reduceIte]
    have hU_mem : j + 1 ∈ C \ M := by
      simp only [C, M, cor2PhaseSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      refine ⟨Or.inr ⟨by omega, Or.inr ⟨by omega, hj_hi⟩⟩, ?_⟩
      push Not
      refine ⟨by unfold cor2Elem; split_ifs <;> omega, fun _ => by omega⟩
    have hU : (C \ M).Nonempty := ⟨j + 1, hU_mem⟩
    rw [dif_pos hU]
    have hmemS : j ∈ cor2PhaseSet k (r - 1) := by
      unfold cor2PhaseSet; apply Finset.mem_insert_of_mem
      simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨by omega, by omega⟩
    have hbr : j ∉ cor2PhaseSet k (r - 1) ∨
        ((if j ∉ cor2PhaseSet k (r - 1) then 1 else clen j + 1 : ℕ) : ℝ) ≤
        1 * harmonicNum k := by
      right
      rw [if_neg (not_not.mpr hmemS), hcl]
      have hle202 : (200 - (d + 1) + 1 : ℕ) ≤ 202 := by omega
      have hle202r : ((200 - (d + 1) + 1 : ℕ) : ℝ) ≤ 202 := by exact_mod_cast hle202
      linarith
    rw [if_pos hbr]
    -- Unique strict maximizer of storedPred on C \ M is j + 1
    have hev : tie (storedPred (cor2Seq k R) (cor2Pred k) (r * k + j)) (C \ M) hU = j + 1 := by
      set ev := tie (storedPred (cor2Seq k R) (cor2Pred k) (r * k + j)) (C \ M) hU
      have hmem : ev ∈ C \ M := (htie.1 (storedPred (cor2Seq k R) (cor2Pred k) (r * k + j)) (C \ M) hU).1
      have hge : storedPred (cor2Seq k R) (cor2Pred k) (r * k + j) (j + 1) ≤
          storedPred (cor2Seq k R) (cor2Pred k) (r * k + j) ev :=
        (htie.1 (storedPred (cor2Seq k R) (cor2Pred k) (r * k + j)) (C \ M) hU).2 (j + 1) hU_mem
      by_contra hne
      have hval_j1 : storedPred (cor2Seq k R) (cor2Pred k) (r * k + j) (j + 1) =
          ((((r - 1 : ℕ) : ℝ) + 2) * (k : ℝ)) - 100 - ((j + 1 - (k - 200) : ℕ) : ℝ) / 400 := by
        rw [cor2_storedPred_pos (by omega) hr1 hr2 (by omega) (by omega) hj_hi (by omega)]
        exact cor2Pred_val_bad hk (by omega) hj_hi
      have hlt : storedPred (cor2Seq k R) (cor2Pred k) (r * k + j) ev <
          storedPred (cor2Seq k R) (cor2Pred k) (r * k + j) (j + 1) := by
        rw [hval_j1]
        simp only [C, M, cor2PhaseSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_range] at hmem
        rcases hmem with ⟨hev0 | ⟨hevj, hevp | ⟨hev0', hevk⟩⟩, hnm⟩
        · exact absurd (Or.inl hev0) hnm
        · rw [hevp, cor2_storedPred_zero (by omega) hr1 hr2 (by omega), cor2Pred_val_zero (by omega)]
          have h199 : ((j + 1 - (k - 200) : ℕ) : ℝ) ≤ 199 := by
            have hle_n : j + 1 - (k - 200) ≤ 199 := by omega
            have h' : ((j + 1 - (k - 200) : ℕ) : ℝ) ≤ ((199 : ℕ) : ℝ) := Nat.cast_le.mpr hle_n
            rw [Nat.cast_ofNat] at h'
            exact h'
          linarith
        · have hev_ge : j ≤ ev := by
            by_contra hltj
            exact hnm (Or.inr ⟨hev0', by omega⟩)
          have hev_gt : j + 1 < ev := by omega
          rw [cor2_storedPred_pos (by omega) hr1 hr2 (by omega) (by omega) hevk (by omega)]
          rw [cor2Pred_val_bad hk (by omega) hevk]
          have hlt_sub : j + 1 - (k - 200) < ev - (k - 200) := by omega
          have hlt_subr : ((j + 1 - (k - 200) : ℕ) : ℝ) < ((ev - (k - 200) : ℕ) : ℝ) :=
            Nat.cast_lt.mpr hlt_sub
          linarith
      linarith
    rw [hev]
    have hC_next : insert j (C.erase (j + 1)) =
        insert (cor2Elem k r 0) ((cor2PhaseSet k (r - 1)).erase (k - 1 - d)) := by
      have hj1 : j + 1 = k - 1 - d := by omega
      rw [hj1]
      ext x
      simp only [C, cor2PhaseSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨hx1, hx0 | ⟨hxj, hxp | ⟨hx0', hxk⟩⟩⟩)
        · right; refine ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        · left; exact hx0
        · right; exact ⟨hx1, Or.inl hxp⟩
        · right; exact ⟨hx1, Or.inr ⟨hx0', hxk⟩⟩
      · rintro (hx0 | ⟨hx1, hxp | ⟨hx0', hxk⟩⟩)
        · right; refine ⟨?_, Or.inl hx0⟩
          rw [hx0]; unfold cor2Elem; split_ifs <;> omega
        · right; refine ⟨hx1, Or.inr ⟨?_, Or.inl hxp⟩⟩
          rw [hxp]; unfold cor2Elem; split_ifs <;> omega
        · by_cases hxj : x = j
          · left; exact hxj
          · right; exact ⟨hx1, Or.inr ⟨hxj, Or.inr ⟨hx0', hxk⟩⟩⟩
    have hM_next : insert j M = insert (cor2Elem k r 0) ((Finset.range (k - 1 - d)).erase 0) := by
      have hj1 : j + 1 = k - 1 - d := by omega
      ext x
      simp only [M, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro (rfl | hx | ⟨hx0, hxj⟩)
        · right; exact ⟨by omega, by omega⟩
        · left; exact hx
        · right; exact ⟨hx0, by omega⟩
      · rintro (hx | ⟨hx0, hxk⟩)
        · right; left; exact hx
        · by_cases hxj : x = j
          · left; exact hxj
          · right; right; exact ⟨hx0, by omega⟩
    have ht_next : r * k + j + 1 = r * k + (k - 1 - d) := by omega
    have hj_next : j + 1 = k - 1 - d := by omega
    rw [hC_next, hM_next, ht_next, hj_next]
    set clen1 := Function.update clen (k - 1 - d) (if j ∉ cor2PhaseSet k (r - 1) then 1 else clen j + 1)
    have hcl1 : clen1 (k - 1 - d) = 200 - d := by
      simp only [clen1, Function.update_self, if_neg (not_not.mpr hmemS), hcl]
      omega
    obtain ⟨clen', hih⟩ := ih (by omega) clen1 hcl1
    refine ⟨clen', ?_⟩
    rw [hih]
    push_cast; ring

theorem cor2_pm_phase {k R r : ℕ} (hk : 202 ≤ k) (hHk : 202 ≤ harmonicNum k)
    (hr1 : 1 ≤ r) (hr2 : r ≤ R)
    (tie : (ℕ → ℝ) → (U : Finset ℕ) → U.Nonempty → ℕ) (htie : IsBeladyRule tie)
    (S : Finset ℕ) (clen : ℕ → ℕ) (rest : List ℕ) :
    ∃ clen' : ℕ → ℕ,
      pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
        (r * k) (cor2PhaseSet k (r - 1)) (cor2PhaseSet k (r - 1)) S clen
        (cor2Phase k r ++ rest) =
      (201 : ℝ) +
        pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
          ((r + 1) * k) (cor2PhaseSet k r) (cor2PhaseSet k r) (cor2PhaseSet k (r - 1))
          clen' rest := by
  have h0 : cor2Phase k r = (cor2Phase k r).drop 0 := rfl
  rw [h0, cor2Phase_drop_step (by omega : 0 < k), List.cons_append, pmExpectedCostAux]
  have hr_eq : r = (r - 1) + 1 := by omega
  have hnotC : cor2Elem k r 0 ∉ cor2PhaseSet k (r - 1) := by
    rw [hr_eq]; exact cor2Elem_zero_not_mem_prev (by omega)
  have hCcard : (cor2PhaseSet k (r - 1)).card = k := cor2PhaseSet_card (by omega) _
  rw [if_neg hnotC, if_neg (by omega : ¬ (cor2PhaseSet k (r - 1)).card < k)]
  dsimp only
  simp only [hCcard, ↓reduceIte, Finset.sdiff_empty]
  have hU_mem : k - 200 ∈ cor2PhaseSet k (r - 1) := by
    unfold cor2PhaseSet; apply Finset.mem_insert_of_mem
    simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨by omega, by omega⟩
  have hU : (cor2PhaseSet k (r - 1)).Nonempty := ⟨k - 200, hU_mem⟩
  rw [dif_pos hU, if_pos (Or.inl hnotC)]
  -- Unique strict maximizer of storedPred at r * k on cor2PhaseSet k (r - 1) is k - 200
  have hev : tie (storedPred (cor2Seq k R) (cor2Pred k) (r * k)) (cor2PhaseSet k (r - 1)) hU = k - 200 := by
    set ev := tie (storedPred (cor2Seq k R) (cor2Pred k) (r * k)) (cor2PhaseSet k (r - 1)) hU
    have hmem : ev ∈ cor2PhaseSet k (r - 1) :=
      (htie.1 (storedPred (cor2Seq k R) (cor2Pred k) (r * k)) (cor2PhaseSet k (r - 1)) hU).1
    have hge : storedPred (cor2Seq k R) (cor2Pred k) (r * k) (k - 200) ≤
        storedPred (cor2Seq k R) (cor2Pred k) (r * k) ev :=
      (htie.1 (storedPred (cor2Seq k R) (cor2Pred k) (r * k)) (cor2PhaseSet k (r - 1)) hU).2 (k - 200) hU_mem
    by_contra hne
    have hval0 : storedPred (cor2Seq k R) (cor2Pred k) (r * k) (k - 200) =
        ((((r - 1 : ℕ) : ℝ) + 2) * (k : ℝ)) - 100 := by
      have := cor2_storedPred_pos (k := k) (R := R) (r := r) (i := 0) (e := k - 200)
        (by omega) hr1 hr2 (by omega) (by omega) (by omega) (by omega)
      rw [add_zero] at this
      rw [this, cor2Pred_val_bad hk le_rfl (by omega)]
      simp
    have hlt : storedPred (cor2Seq k R) (cor2Pred k) (r * k) ev <
        storedPred (cor2Seq k R) (cor2Pred k) (r * k) (k - 200) := by
      rw [hval0]
      unfold cor2PhaseSet at hmem
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range] at hmem
      rcases hmem with hevp | ⟨hev0, hevk⟩
      · have := cor2_storedPred_zero (k := k) (R := R) (r := r) (i := 0) (by omega) hr1 hr2 (by omega)
        rw [add_zero] at this
        rw [hevp, this, cor2Pred_val_zero (by omega)]
        linarith
      · have hsp := cor2_storedPred_pos (k := k) (R := R) (r := r) (i := 0) (e := ev)
          (by omega) hr1 hr2 (by omega) (by omega) hevk (by omega)
        rw [add_zero] at hsp
        rw [hsp]
        by_cases hlt200 : ev < k - 200
        · rw [cor2Pred_val_good hk (by omega) hlt200]
          have hevr : (ev : ℝ) < (k : ℝ) - 200 := by
            have hlt' : (ev : ℝ) < ((k - 200 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt200
            rw [Nat.cast_sub (by omega)] at hlt'
            have h200 : ((200 : ℕ) : ℝ) = 200 := Nat.cast_ofNat
            rw [h200] at hlt'
            exact hlt'
          have hlin : ((((r - 1 : ℕ) : ℝ) + 1) * (k : ℝ) + (ev : ℝ)) <
              ((((r - 1 : ℕ) : ℝ) + 2) * (k : ℝ)) - 100 := by
            have hk_eq : ((((r - 1 : ℕ) : ℝ) + 2) * (k : ℝ)) =
                ((((r - 1 : ℕ) : ℝ) + 1) * (k : ℝ)) + (k : ℝ) := by ring
            linarith
          exact hlin
        · rw [cor2Pred_val_bad hk (by omega) hevk]
          have hpos : 0 < ev - (k - 200) := by omega
          have hposr : (0 : ℝ) < ((ev - (k - 200) : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
          linarith
    linarith
  rw [hev]
  have hM1 : insert (cor2Elem k r 0) (∅ : Finset ℕ) =
      insert (cor2Elem k r 0) ((Finset.range (k - 200 - (k - 201))).erase 0) := by
    have h1 : k - 200 - (k - 201) = 1 := by omega
    rw [h1]
    have hre : (Finset.range 1).erase 0 = ∅ := by decide
    rw [hre]
  have ht1 : r * k + 1 = r * k + (k - 200 - (k - 201)) := by omega
  have hd1 : (0 : ℕ) + 1 = k - 200 - (k - 201) := by omega
  rw [hM1, ht1, hd1]
  rw [cor2_pm_good_hits hk tie _ rest (k - 201) le_rfl]
  have hk200 : k - 200 = k - 1 - 199 := by omega
  rw [hk200]
  simp only [hnotC, not_false_eq_true, ↓reduceIte]
  set clen0 := Function.update (fun _ : ℕ => 0) (k - 1 - 199) 1
  have hcl0 : clen0 (k - 1 - 199) = 200 - 199 := by
    simp only [clen0, Function.update_self]
  obtain ⟨clen', hchain⟩ := cor2_pm_bad_chain hk hHk hr1 hr2 tie htie rest 199 le_rfl clen0 hcl0
  refine ⟨clen', ?_⟩
  rw [hchain]
  norm_num; ring

theorem cor2_pm_tail {k R : ℕ} (hk : 202 ≤ k) (hHk : 202 ≤ harmonicNum k)
    (tie : (ℕ → ℝ) → (U : Finset ℕ) → U.Nonempty → ℕ) (htie : IsBeladyRule tie) :
    ∀ rem ≤ R, ∀ (S : Finset ℕ) (clen : ℕ → ℕ),
      pmExpectedCostAux k (1 * harmonicNum k) tie (cor2Seq k R) (cor2Pred k)
        ((R - rem + 1) * k) (cor2PhaseSet k (R - rem)) (cor2PhaseSet k (R - rem)) S clen
        ((cor2Seq k R).drop ((R - rem + 1) * k)) =
      201 * (rem : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro _ S clen
    simp [cor2Seq_drop_end, pmExpectedCostAux]
  | succ rem ih =>
    intro hrem S clen
    have hle : R - (rem + 1) + 1 ≤ R := by omega
    rw [cor2Seq_drop_step (by omega) hle]
    have hr_sub : R - (rem + 1) + 1 - 1 = R - (rem + 1) := by omega
    obtain ⟨clen', hph⟩ := cor2_pm_phase (k := k) (R := R) (r := R - (rem + 1) + 1)
      hk hHk (by omega) hle tie htie S clen ((cor2Seq k R).drop ((R - (rem + 1) + 1 + 1) * k))
    rw [hr_sub] at hph
    rw [hph]
    have hidx : R - (rem + 1) + 1 = R - rem := by omega
    rw [hidx, ih (by omega) (cor2PhaseSet k (R - (rem + 1))) clen']
    push_cast; ring

theorem cor2_pm_cost {k R : ℕ} (hk : 202 ≤ k) (hHk : 202 ≤ harmonicNum k)
    (tie : (ℕ → ℝ) → (U : Finset ℕ) → U.Nonempty → ℕ) (htie : IsBeladyRule tie) :
    pmExpectedCost k 1 tie (cor2Seq k R) (cor2Pred k) = (k : ℝ) + 201 * (R : ℝ) := by
  unfold pmExpectedCost
  have hxs : cor2Seq k R = cor2Phase k 0 ++ (cor2Seq k R).drop ((0 + 1) * k) := by
    have h0 : cor2Seq k R = (cor2Seq k R).drop (0 * k) := by simp
    conv_lhs => rw [h0]
    exact cor2Seq_drop_step (by omega) (Nat.zero_le R)
  have hw := cor2_pm_warmup (k := k) (R := R) (by omega) tie ((cor2Seq k R).drop ((0 + 1) * k)) k le_rfl
  simp only [Nat.sub_self, Finset.range_zero, List.drop_zero] at hw
  rw [← hxs] at hw
  rw [hw, ← cor2PhaseSet_zero k (by omega)]
  have ht := cor2_pm_tail (k := k) (R := R) hk hHk tie htie R le_rfl ∅ (fun _ => 0)
  simp only [Nat.sub_self, zero_add, one_mul] at ht
  simpa using ht

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  obtain ⟨k, hk1, hHk⟩ := harmonicNum_unbounded 202
  have hk202 : 202 ≤ k := by
    have hle := harmonicNum_le_self k
    have : (202 : ℝ) ≤ (k : ℝ) := le_trans hHk hle
    exact_mod_cast this
  obtain ⟨tie, htie⟩ := exists_isBeladyRule (α := ℕ)
  set R := k * k
  have hclean : cleanCount k ∅ (cor2Seq k R) = k + R := cor2_cleanCount hk1
  have hopt_ge : ((k + R : ℕ) : ℝ) / 2 ≤ (optCost k ∅ (cor2Seq k R) : ℝ) := by
    have h3 : claim_3 := prove_claim_3
    unfold claim_3 at h3
    have := h3 k ∅ (cor2Seq k R) hk1 (by simp)
    rw [hclean] at this
    exact this
  have hopt_le : optCost k ∅ (cor2Seq k R) ≤ k + R := cor2_optCost_le hk1
  have hopt_pos : 0 < optCost k ∅ (cor2Seq k R) := by
    by_contra h0
    have hz : optCost k ∅ (cor2Seq k R) = 0 := by omega
    rw [hz] at hopt_ge
    push_cast at hopt_ge
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    linarith
  have herr_le : predError absLoss (cor2Seq k R) (cor2Pred k) ≤
      (40604 : ℝ) * (optCost k ∅ (cor2Seq k R) : ℝ) := by
    have h1 := cor2_predError_le (k := k) (R := R) hk202
    have hR : (R : ℝ) = (k : ℝ) * (k : ℝ) := by simp [R]
    have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast at hopt_ge
    nlinarith
  have hinst := h k tie (cor2Seq k R) (cor2Pred k) 40604 hk1 htie (by norm_num) hopt_pos herr_le
  rw [cor2_pm_cost hk202 hHk tie htie] at hinst
  have hcbrt : ((14 : ℝ) * 40604) ^ ((1 : ℝ) / 3) ≤ 83 := by
    have h1 : (14 : ℝ) * 40604 ≤ (83 : ℝ) ^ (3 : ℝ) := by norm_num
    calc ((14 : ℝ) * 40604) ^ ((1 : ℝ) / 3)
        ≤ ((83 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      _ = 83 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hmin : min (2 + 2 * (14 * (40604 : ℝ)) ^ ((1 : ℝ) / 3)) (4 * harmonicNum k) ≤ 168 := by
    have := min_le_left (2 + 2 * (14 * (40604 : ℝ)) ^ ((1 : ℝ) / 3)) (4 * harmonicNum k)
    linarith
  have hopt_nn : (0 : ℝ) ≤ (optCost k ∅ (cor2Seq k R) : ℝ) := Nat.cast_nonneg _
  have hopt_ler : (optCost k ∅ (cor2Seq k R) : ℝ) ≤ (k : ℝ) + (R : ℝ) := by exact_mod_cast hopt_le
  have hR_eq : (R : ℝ) = (k : ℝ) * (k : ℝ) := by simp [R]
  have hkr : (202 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk202
  nlinarith

/-- Deterministic online marking algorithm using only the predictor in tie-breaking among unmarked elements. -/
def detMarkCostAux {α : Type} [DecidableEq α] (k : ℕ)
    (evict : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) (t : ℕ) (C M : Finset α) : List α → ℕ
  | [] => 0
  | x :: xs =>
    if x ∈ C then
      detMarkCostAux k evict σ h (t + 1) C (insert x M) xs
    else if C.card < k then
      1 + detMarkCostAux k evict σ h (t + 1) (insert x C) (insert x M) xs
    else
      let M' := if M.card = k then ∅ else M
      let U := C \ M'
      if hU : U.Nonempty then
        let e := evict (storedPred σ h t) U hU
        1 + detMarkCostAux k evict σ h (t + 1) (insert x (C.erase e)) (insert x M') xs
      else 0

def detMarkCost {α : Type} [DecidableEq α] (k : ℕ)
    (evict : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (σ : List α) (h : ℕ → ℝ) : ℕ :=
  detMarkCostAux k evict σ h 0 ∅ ∅ σ

/-- Theorem 3.4 (printed): Any deterministic ε-assisted marking algorithm that only uses the predictor
    in tie-breaking among unmarked elements in a deterministic fashion has competitive ratio
    Ω(min(S_ℓ(ε), k)) for any loss metric ℓ. -/
def claim_12 : Prop :=
  ∀ (ℓ : ℝ → ℝ → ℝ),
    (∀ y yHat, 0 ≤ ℓ y yHat) →
    (∀ y, ℓ y y = 0) →
    (∀ y yHat, y ≠ yHat → 0 < ℓ y yHat) →
    (∀ x y, ℓ x y = ℓ y x) →
    (∀ x y z, ℓ x z ≤ ℓ x y + ℓ y z) →
    HasFiniteSpread ℓ →
    ∀ (evict : (ℕ → ℝ) → (U : Finset ℕ) → U.Nonempty → ℕ),
      (∀ p U hU, evict p U hU ∈ U) →
      ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∃ ε₀ : ℝ,
        ∀ (k : ℕ) (ε : ℝ), k₀ ≤ k → ε₀ ≤ ε →
          ∃ (σ : List ℕ) (h : ℕ → ℝ),
            0 < optCost k ∅ σ ∧
            predError ℓ σ h ≤ ε * (optCost k ∅ σ : ℝ) ∧
            c * min (spread ℓ ε : ℝ) (k : ℝ) * (optCost k ∅ σ : ℝ) ≤
              (detMarkCost k evict σ h : ℝ)

-- Counterexample metric: d(x, y) = |(x + 2^x) - (y + 2^y)|
noncomputable def expPhi (x : ℝ) : ℝ := x + (2 : ℝ) ^ x

noncomputable def expLoss (x y : ℝ) : ℝ := |expPhi x - expPhi y|

theorem expPhi_strictMono : StrictMono expPhi := by
  intro x y hxy
  unfold expPhi
  have h2 : (2 : ℝ) ^ x < (2 : ℝ) ^ y :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hxy
  linarith

theorem absLoss_le_expLoss (x y : ℝ) : absLoss x y ≤ expLoss x y := by
  unfold absLoss expLoss expPhi
  rcases le_total x y with hxy | hyx
  · have h2 : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h2 : (2 : ℝ) ^ y ≤ (2 : ℝ) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hyx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem expLoss_nonneg (x y : ℝ) : 0 ≤ expLoss x y := abs_nonneg _

theorem expLoss_self (x : ℝ) : expLoss x x = 0 := by simp [expLoss]

theorem expLoss_pos_of_ne {x y : ℝ} (hne : x ≠ y) : 0 < expLoss x y := by
  unfold expLoss
  apply abs_pos.mpr
  intro h0
  exact hne (expPhi_strictMono.injective (sub_eq_zero.mp h0))

theorem expLoss_symm (x y : ℝ) : expLoss x y = expLoss y x := by
  unfold expLoss; exact abs_sub_comm _ _

theorem expLoss_triangle (x y z : ℝ) : expLoss x z ≤ expLoss x y + expLoss y z := by
  unfold expLoss
  exact abs_sub_le (expPhi x) (expPhi y) (expPhi z)

theorem hasFiniteSpread_expLoss : HasFiniteSpread expLoss := by
  intro m hm
  refine ⟨2 * (Nat.ceil m + 1), fun a b ha hb => ?_⟩
  have h1 : ∀ i : Fin (Nat.ceil m + 1),
      (1 : ℝ) ≤ absLoss (a ⟨2 * i.1, by omega⟩ : ℝ) (b ⟨2 * i.1, by omega⟩) +
        absLoss (a ⟨2 * i.1 + 1, by omega⟩ : ℝ) (b ⟨2 * i.1 + 1, by omega⟩) := by
    intro i
    unfold absLoss
    have hlt : a ⟨2 * i.1, by omega⟩ < a ⟨2 * i.1 + 1, by omega⟩ :=
      ha ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ (by simp)
    have hgap : (1 : ℝ) ≤ (a ⟨2 * i.1 + 1, by omega⟩ : ℝ) - (a ⟨2 * i.1, by omega⟩ : ℝ) := by
      have : a ⟨2 * i.1, by omega⟩ + 1 ≤ a ⟨2 * i.1 + 1, by omega⟩ := by omega
      have h' : ((a ⟨2 * i.1, by omega⟩ + 1 : ℤ) : ℝ) ≤ (a ⟨2 * i.1 + 1, by omega⟩ : ℝ) :=
        Int.cast_le.mpr this
      push_cast at h'; linarith
    have hble : b ⟨2 * i.1 + 1, by omega⟩ ≤ b ⟨2 * i.1, by omega⟩ :=
      hb ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ (by simp)
    have ha1 : b ⟨2 * i.1, by omega⟩ - (a ⟨2 * i.1, by omega⟩ : ℝ) ≤
        |(a ⟨2 * i.1, by omega⟩ : ℝ) - b ⟨2 * i.1, by omega⟩| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have ha2 : (a ⟨2 * i.1 + 1, by omega⟩ : ℝ) - b ⟨2 * i.1 + 1, by omega⟩ ≤
        |(a ⟨2 * i.1 + 1, by omega⟩ : ℝ) - b ⟨2 * i.1 + 1, by omega⟩| :=
      le_abs_self _
    linarith
  have hsum_abs : ((Nat.ceil m + 1 : ℕ) : ℝ) ≤ seqLoss absLoss a b := by
    unfold seqLoss
    have hpair : ∑ i : Fin (Nat.ceil m + 1),
        (absLoss (a ⟨2 * i.1, by omega⟩ : ℝ) (b ⟨2 * i.1, by omega⟩) +
         absLoss (a ⟨2 * i.1 + 1, by omega⟩ : ℝ) (b ⟨2 * i.1 + 1, by omega⟩)) =
        ∑ j : Fin (2 * (Nat.ceil m + 1)), absLoss (a j : ℝ) (b j) := by
      rw [Finset.sum_add_distrib]
      have hev : ∑ i : Fin (Nat.ceil m + 1), absLoss (a ⟨2 * i.1, by omega⟩ : ℝ) (b ⟨2 * i.1, by omega⟩) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * (Nat.ceil m + 1)) => j.1 % 2 = 0),
            absLoss (a j : ℝ) (b j) := by
        apply Finset.sum_bij (fun i _ => ⟨2 * i.1, by omega⟩)
        · intro i _; simp
        · intro i₁ _ i₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
      have hod : ∑ i : Fin (Nat.ceil m + 1), absLoss (a ⟨2 * i.1 + 1, by omega⟩ : ℝ) (b ⟨2 * i.1 + 1, by omega⟩) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * (Nat.ceil m + 1)) => j.1 % 2 ≠ 0),
            absLoss (a j : ℝ) (b j) := by
        apply Finset.sum_bij (fun i _ => ⟨2 * i.1 + 1, by omega⟩)
        · intro i _; simp
        · intro i₁ _ i₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
      rw [hev, hod, Finset.sum_filter_add_sum_filter_not]
    rw [← hpair]
    calc ((Nat.ceil m + 1 : ℕ) : ℝ) = ∑ _i : Fin (Nat.ceil m + 1), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => h1 i)
  have hle_exp : seqLoss absLoss a b ≤ seqLoss expLoss a b := by
    unfold seqLoss; exact Finset.sum_le_sum (fun i _ => absLoss_le_expLoss _ _)
  have hceil : m ≤ (Nat.ceil m : ℝ) := Nat.le_ceil m
  push_cast at hsum_abs
  linarith

theorem expLoss_inv_pair {k a₁ a₂ : ℕ} {b₁ b₂ : ℝ}
    (hk : k ≤ a₁) (hlt : a₁ < a₂) (hb : b₂ ≤ b₁) :
    (2 : ℝ) ^ k ≤ expLoss (a₁ : ℝ) b₁ + expLoss (a₂ : ℝ) b₂ := by
  unfold expLoss
  have h1 : expPhi b₁ - expPhi (a₁ : ℝ) ≤ |expPhi (a₁ : ℝ) - expPhi b₁| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have h2 : expPhi (a₂ : ℝ) - expPhi b₂ ≤ |expPhi (a₂ : ℝ) - expPhi b₂| :=
    le_abs_self _
  have hpb : expPhi b₂ ≤ expPhi b₁ := expPhi_strictMono.monotone hb
  have hstep : expPhi (a₂ : ℝ) - expPhi (a₁ : ℝ) ≤
      |expPhi (a₁ : ℝ) - expPhi b₁| + |expPhi (a₂ : ℝ) - expPhi b₂| := by linarith
  have hphi_diff : (2 : ℝ) ^ k ≤ expPhi (a₂ : ℝ) - expPhi (a₁ : ℝ) := by
    unfold expPhi
    rw [Real.rpow_natCast, Real.rpow_natCast]
    have ha12 : (a₁ : ℝ) ≤ (a₂ : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
    have hpow_le : (2 : ℝ) ^ (a₁ + 1) ≤ (2 : ℝ) ^ a₂ :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
    have hpow_k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ a₁ :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    have hpow_succ : (2 : ℝ) ^ (a₁ + 1) = (2 : ℝ) ^ a₁ * 2 := pow_succ (2 : ℝ) a₁
    linarith
  exact le_trans hphi_diff hstep

theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast; linarith

theorem sum_two_pow_shift (T : ℕ) :
    ∑ i ∈ Finset.range T, (2 : ℝ) ^ (i + 2) < (2 : ℝ) ^ (T + 2) := by
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hs : (2 : ℝ) ^ (T + 1 + 2) = (2 : ℝ) ^ (T + 2) + (2 : ℝ) ^ (T + 2) := by
      have : T + 1 + 2 = (T + 2) + 1 := by omega
      rw [this, pow_succ]; ring
    linarith

theorem spread_expLoss_ge {k : ℕ} (hk : 16 ≤ k) :
    k / 4 ≤ spread expLoss ((2 : ℝ) ^ (k / 2)) := by
  set T := k / 4
  by_contra hlt
  push Not at hlt
  set S := spread expLoss ((2 : ℝ) ^ (k / 2))
  have hmem : S ∈ {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
      IsStrictIncInt a → IsNonIncReal b → (2 : ℝ) ^ (k / 2) ≤ seqLoss expLoss a b} :=
    Nat.sInf_mem (hasFiniteSpread_expLoss ((2 : ℝ) ^ (k / 2)) (by positivity))
  let a : Fin S → ℤ := fun i => (i.1 : ℤ) + 1
  let b : Fin S → ℝ := fun _ => 1
  have ha : IsStrictIncInt a := fun i j hij => by
    dsimp only [a]; omega
  have hb : IsNonIncReal b := fun _ _ _ => le_rfl
  have hge := hmem a b ha hb
  have hsum_lt : seqLoss expLoss a b < (2 : ℝ) ^ (k / 2) := by
    unfold seqLoss
    have hterm : ∀ i : Fin S, expLoss (a i : ℝ) (b i) ≤ (2 : ℝ) ^ (i.1 + 2) := by
      intro i
      dsimp only [a, b]
      unfold expLoss expPhi
      have hcast : (((i.1 : ℤ) + 1 : ℤ) : ℝ) = ((i.1 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast, Real.rpow_one]
      have hnonneg : (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) + (2 : ℝ) ^ (i.1 + 1) - (1 + 2) := by
        have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i.1 + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        push_cast; linarith
      rw [abs_of_nonneg hnonneg]
      have hle1 : (i.1 : ℝ) ≤ (2 : ℝ) ^ i.1 := nat_le_two_pow i.1
      have hle2 : (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ (i.1 + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hpow2 : (2 : ℝ) ^ (i.1 + 2) = (2 : ℝ) ^ (i.1 + 1) + (2 : ℝ) ^ (i.1 + 1) := by
        have : i.1 + 2 = (i.1 + 1) + 1 := by omega
        rw [this, pow_succ]; ring
      push_cast; linarith
    calc ∑ i : Fin S, expLoss (a i : ℝ) (b i)
        ≤ ∑ i : Fin S, (2 : ℝ) ^ (i.1 + 2) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = ∑ i ∈ Finset.range S, (2 : ℝ) ^ (i + 2) := Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ (i + 2)) S
      _ < (2 : ℝ) ^ (S + 2) := sum_two_pow_shift S
      _ ≤ (2 : ℝ) ^ (k / 2) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  linarith

-- Single-phase fixed-prediction deterministic marking cost
def detPhaseCost {α : Type} [DecidableEq α]
    (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α)
    (C M : Finset α) : List α → ℕ
  | [] => 0
  | x :: xs =>
    if x ∈ C then detPhaseCost p tie C (insert x M) xs
    else
      if hU : (C \ M).Nonempty then
        let e := tie p (C \ M) hU
        1 + detPhaseCost p tie (insert x (C.erase e)) (insert x M) xs
      else 0

-- Potential-function bound for a single deterministic Belady phase starting at time >= k
theorem detPhaseCost_potential {α : Type} [DecidableEq α] {k : ℕ}
    (S : Finset α) (arr : α → ℕ) (harr_k : ∀ z ∈ S, k ≤ arr z)
    (p : α → ℝ) (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (htie : ValidBeladyTie tie) :
    ∀ (xs : List α) (t : ℕ) (C M : Finset α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ xs.toFinset).card ≤ k →
      PhaseArrAlign S M arr t xs →
      (∀ s ∈ S \ C, ∀ u ∈ C \ M, p u ≤ p s) →
      (detPhaseCost p tie C M xs : ℝ) ≤
        ((xs.toFinset \ (S ∪ M)).card : ℝ) +
        (2 / (2 : ℝ) ^ k) * (∑ z ∈ C \ M, expLoss (arr z) (p z)) +
        (1 / (2 : ℝ) ^ k) * (∑ s ∈ S \ C, expLoss (arr s) (p s)) := by
  intro xs
  induction xs with
  | nil =>
    intro t C M _ _ _ _ _ _
    simp only [detPhaseCost, Nat.cast_zero, List.toFinset_nil, Finset.empty_sdiff, Finset.card_empty, zero_add]
    have h1 : 0 ≤ (2 / (2 : ℝ) ^ k) * (∑ z ∈ C \ M, expLoss (arr z) (p z)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => expLoss_nonneg _ _))
    have h2 : 0 ≤ (1 / (2 : ℝ) ^ k) * (∑ s ∈ S \ C, expLoss (arr s) (p s)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => expLoss_nonneg _ _))
    linarith
  | cons x xs ih =>
    intro t C M hCk hMC hCSM hMxs hal hinv
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by
      have : insert x M ∪ xs.toFinset = M ∪ (x :: xs).toFinset := by
        ext z; simp [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
      rw [this]; exact hMxs
    have hal1 : PhaseArrAlign S (insert x M) arr (t + 1) xs := phaseArrAlign_step hal
    rw [detPhaseCost]
    by_cases hxC : x ∈ C
    · -- Hit
      rw [if_pos hxC]
      have hMC1 : insert x M ⊆ C := Finset.insert_subset_iff.mpr ⟨hxC, hMC⟩
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      have hsub_cm : C \ insert x M ⊆ C \ M :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl C) (Finset.subset_insert x M)
      have hinv1 : ∀ s ∈ S \ C, ∀ u ∈ C \ insert x M, p u ≤ p s :=
        fun s hs u hu => hinv s hs u (hsub_cm hu)
      have hih := ih (t + 1) C (insert x M) hCk hMC1 hCSM1 hM1xs hal1 hinv1
      have hsum_le : ∑ z ∈ C \ insert x M, expLoss (arr z) (p z) ≤
          ∑ z ∈ C \ M, expLoss (arr z) (p z) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_cm (fun _ _ _ => expLoss_nonneg _ _)
      have hcl_sub : xs.toFinset \ (S ∪ insert x M) ⊆ (x :: xs).toFinset \ (S ∪ M) := by
        intro z hz
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢
        exact ⟨Or.inr hz.1, fun h => hz.2 (by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2))⟩
      have hcl_le : ((xs.toFinset \ (S ∪ insert x M)).card : ℝ) ≤
          (((x :: xs).toFinset \ (S ∪ M)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hcl_sub)
      have hc2 : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by positivity
      nlinarith
    · -- Miss
      rw [if_neg hxC]
      have hU : (C \ M).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
        have hCM : C = M := Finset.Subset.antisymm hne hMC
        have hsub : insert x M ⊆ M ∪ (x :: xs).toFinset := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_cons] at hz ⊢
          rcases hz with rfl | hz
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hz
        have hcard : (insert x M).card ≤ k := le_trans (Finset.card_le_card hsub) hMxs
        rw [Finset.card_insert_of_notMem (fun h => hxC (hMC h)), ← hCM, hCk] at hcard
        omega
      rw [dif_pos hU]
      set e := tie p (C \ M) hU
      have heU : e ∈ C \ M := (htie p (C \ M) hU).1
      have he_max : ∀ u ∈ C \ M, p u ≤ p e := (htie p (C \ M) hU).2
      have heC : e ∈ C := (Finset.mem_sdiff.mp heU).1
      have heM : e ∉ M := (Finset.mem_sdiff.mp heU).2
      have heS : e ∈ S := by
        rcases Finset.mem_union.mp (hCSM heC) with h | h
        · exact h
        · exact absurd h heM
      have hex : e ≠ x := fun h => hxC (h ▸ heC)
      obtain ⟨hCk1, hMC1, hCSM1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
      set C1 := insert x (C.erase e)
      set M1 := insert x M
      have hCM1_eq : C1 \ M1 = (C \ M).erase e := by
        ext z
        simp only [C1, M1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hzC⟩, hnm⟩
          · exact absurd (Or.inl rfl) hnm
          · exact ⟨hne, hzC, fun hzM => hnm (Or.inr hzM)⟩
        · rintro ⟨hne, hzC, hzM⟩
          refine ⟨Or.inr ⟨hne, hzC⟩, ?_⟩
          rintro (rfl | hzM')
          · exact hxC hzC
          · exact hzM hzM'
      have hinv1 : ∀ s ∈ S \ C1, ∀ u ∈ C1 \ M1, p u ≤ p s := by
        intro s hs u hu
        rw [hCM1_eq] at hu
        have huU : u ∈ C \ M := Finset.mem_of_mem_erase hu
        simp only [C1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hs
        by_cases hse : s = e
        · subst hse; exact he_max u huU
        · have hsC : s ∉ C := fun hsC => hs.2 (Or.inr ⟨hse, hsC⟩)
          exact hinv s (Finset.mem_sdiff.mpr ⟨hs.1, hsC⟩) u huU
      have hih := ih (t + 1) C1 M1 hCk1 hMC1 hCSM1 hM1xs hal1 hinv1
      have hsum_cm : ∑ z ∈ C1 \ M1, expLoss (arr z) (p z) =
          (∑ z ∈ C \ M, expLoss (arr z) (p z)) - expLoss (arr e) (p e) := by
        rw [hCM1_eq, Finset.sum_erase_eq_sub heU]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      by_cases hxS : x ∈ S
      · -- Stale miss: x ∈ S \ C, e ∈ C \ M, so k ≤ arr x < arr e and p e ≤ p x!
        have hxSC : x ∈ S \ C := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
        have hpe_le_px : p e ≤ p x := hinv x hxSC e heU
        have hxM : x ∉ M := fun h => hxC (hMC h)
        have harr_x : arr x = t := by
          have := hal.1 x hxS hxM (List.mem_cons_self)
          simp at this; exact this
        have harr_lt : arr x < arr e := by
          rw [harr_x]
          by_cases hexs : e ∈ xs
          · have := hal.1 e heS heM (List.mem_cons_of_mem x hexs)
            rw [List.idxOf_cons_ne xs hex.symm] at this
            omega
          · have hnot : e ∉ x :: xs := by
              intro h; rcases List.mem_cons.mp h with rfl | h'
              · exact hex rfl
              · exact hexs h'
            have := hal.2 e heS heM hnot
            simp only [List.length_cons] at this
            omega
        have hpair : (2 : ℝ) ^ k ≤ expLoss (arr x) (p x) + expLoss (arr e) (p e) :=
          expLoss_inv_pair (harr_k x hxS) harr_lt hpe_le_px
        have hSC1_eq : S \ C1 = insert e ((S \ C).erase x) := by
          ext z
          simp only [C1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hzS, hnc⟩
            by_cases hze : z = e
            · exact Or.inl hze
            · right
              refine ⟨fun hzx => hnc (Or.inl hzx), hzS, fun hzC => hnc (Or.inr ⟨hze, hzC⟩)⟩
          · rintro (rfl | ⟨hzx, hzS, hzC⟩)
            · refine ⟨heS, ?_⟩
              rintro (h1 | ⟨h2, _⟩)
              · exact hex h1
              · exact h2 rfl
            · refine ⟨hzS, ?_⟩
              rintro (rfl | ⟨_, hzC'⟩)
              · exact hzx rfl
              · exact hzC hzC'
        have he_not_er : e ∉ (S \ C).erase x := by
          intro h; exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 heC
        have hsum_sc : ∑ s ∈ S \ C1, expLoss (arr s) (p s) =
            (∑ s ∈ S \ C, expLoss (arr s) (p s)) - expLoss (arr x) (p x) + expLoss (arr e) (p e) := by
          rw [hSC1_eq, Finset.sum_insert he_not_er, Finset.sum_erase_eq_sub hxSC]
          ring
        have hcl_sub : xs.toFinset \ (S ∪ M1) ⊆ (x :: xs).toFinset \ (S ∪ M) := by
          intro z hz
          simp only [M1, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_union, Finset.mem_insert] at hz ⊢
          exact ⟨Or.inr hz.1, fun h => hz.2 (by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2))⟩
        have hcl_le : ((xs.toFinset \ (S ∪ M1)).card : ℝ) ≤
            (((x :: xs).toFinset \ (S ∪ M)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hcl_sub)
        have hdrop : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ k) * (expLoss (arr x) (p x) + expLoss (arr e) (p e)) := by
          rw [one_div, inv_mul_eq_div, one_le_div hpow_pos]
          exact hpair
        rw [hsum_cm, hsum_sc] at hih
        have halg : (2 / (2 : ℝ) ^ k) * ((∑ z ∈ C \ M, expLoss (arr z) (p z)) - expLoss (arr e) (p e)) +
            (1 / (2 : ℝ) ^ k) * ((∑ s ∈ S \ C, expLoss (arr s) (p s)) - expLoss (arr x) (p x) + expLoss (arr e) (p e)) =
            (2 / (2 : ℝ) ^ k) * (∑ z ∈ C \ M, expLoss (arr z) (p z)) +
            (1 / (2 : ℝ) ^ k) * (∑ s ∈ S \ C, expLoss (arr s) (p s)) -
            (1 / (2 : ℝ) ^ k) * (expLoss (arr x) (p x) + expLoss (arr e) (p e)) := by ring
        push_cast
        linarith
      · -- Clean miss: x ∉ S
        have hSC1_eq : S \ C1 = insert e (S \ C) := by
          ext z
          simp only [C1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hzS, hnc⟩
            by_cases hze : z = e
            · exact Or.inl hze
            · right; exact ⟨hzS, fun hzC => hnc (Or.inr ⟨hze, hzC⟩)⟩
          · rintro (rfl | ⟨hzS, hzC⟩)
            · refine ⟨heS, ?_⟩
              rintro (h1 | ⟨h2, _⟩)
              · exact hex h1
              · exact h2 rfl
            · refine ⟨hzS, ?_⟩
              rintro (rfl | ⟨_, hzC'⟩)
              · exact hxS hzS
              · exact hzC hzC'
        have he_not_sc : e ∉ S \ C := fun h => (Finset.mem_sdiff.mp h).2 heC
        have hsum_sc : ∑ s ∈ S \ C1, expLoss (arr s) (p s) =
            (∑ s ∈ S \ C, expLoss (arr s) (p s)) + expLoss (arr e) (p e) := by
          rw [hSC1_eq, Finset.sum_insert he_not_sc]; ring
        have hcl_eq : (x :: xs).toFinset \ (S ∪ M) = insert x (xs.toFinset \ (S ∪ M1)) := by
          ext z
          simp only [M1, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hz, hnm⟩
            · exact Or.inl rfl
            · by_cases hzx : z = x
              · exact Or.inl hzx
              · right; refine ⟨hz, ?_⟩
                rintro (h1 | rfl | h2)
                · exact hnm (Or.inl h1)
                · exact hzx rfl
                · exact hnm (Or.inr h2)
          · rintro (rfl | ⟨hz, hnm⟩)
            · refine ⟨Or.inl rfl, ?_⟩
              rintro (h1 | h2)
              · exact hxS h1
              · exact hxC (hMC h2)
            · refine ⟨Or.inr hz, ?_⟩
              rintro (h1 | h2)
              · exact hnm (Or.inl h1)
              · exact hnm (Or.inr (Or.inr h2))
        have hx_not_cl : x ∉ xs.toFinset \ (S ∪ M1) := by
          simp [M1]
        have hcl_card : ((x :: xs).toFinset \ (S ∪ M)).card = 1 + (xs.toFinset \ (S ∪ M1)).card := by
          rw [hcl_eq, Finset.card_insert_of_notMem hx_not_cl]; omega
        have he_nn : (0 : ℝ) ≤ (1 / (2 : ℝ) ^ k) * expLoss (arr e) (p e) :=
          mul_nonneg (by positivity) (expLoss_nonneg _ _)
        rw [hsum_cm, hsum_sc] at hih
        have halg : (2 / (2 : ℝ) ^ k) * ((∑ z ∈ C \ M, expLoss (arr z) (p z)) - expLoss (arr e) (p e)) +
            (1 / (2 : ℝ) ^ k) * ((∑ s ∈ S \ C, expLoss (arr s) (p s)) + expLoss (arr e) (p e)) =
            (2 / (2 : ℝ) ^ k) * (∑ z ∈ C \ M, expLoss (arr z) (p z)) +
            (1 / (2 : ℝ) ^ k) * (∑ s ∈ S \ C, expLoss (arr s) (p s)) -
            (1 / (2 : ℝ) ^ k) * expLoss (arr e) (p e) := by ring
        have hcl_r : (((x :: xs).toFinset \ (S ∪ M)).card : ℝ) =
            1 + ((xs.toFinset \ (S ∪ M1)).card : ℝ) := by exact_mod_cast hcl_card
        push_cast
        linarith

-- Warmup & phase splitting for detMarkCostAux
def detWarmupRest {α : Type} [DecidableEq α] (k : ℕ)
    (evict : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ)
    (t : ℕ) (D : Finset α) : List α → ℕ
  | [] => 0
  | y :: ys => detMarkCostAux k evict σ h t D D (y :: ys)

theorem detMarkCostAux_warmup_split {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (evict : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ) :
    ∀ (xs : List α) (t : ℕ) (D : Finset α), D.card ≤ k →
      let r := takePhase k D xs
      detMarkCostAux k evict σ h t D D xs =
        (r.2.2 \ D).card + detWarmupRest k evict σ h (t + r.1.length) r.2.2 r.2.1 := by
  intro xs
  induction xs with
  | nil =>
    intro t D _
    simp [takePhase, detMarkCostAux, detWarmupRest]
  | cons x xs ih =>
    intro t D hDk
    by_cases hxD : x ∈ D
    · have htp : takePhase k D (x :: xs) =
          let r := takePhase k D xs; (x :: r.1, r.2.1, r.2.2) := by
        simp [takePhase, hxD]
      simp only [htp]
      rw [detMarkCostAux, if_pos hxD, Finset.insert_eq_of_mem hxD]
      have hih := ih (t + 1) D hDk
      simp only [List.length_cons]
      have ht1 : t + (takePhase k D xs).1.length + 1 = t + 1 + (takePhase k D xs).1.length := by omega
      rw [show t + ((takePhase k D xs).1.length + 1) = t + 1 + (takePhase k D xs).1.length by omega]
      exact hih
    · by_cases hDk_eq : D.card = k
      · have htp : takePhase k D (x :: xs) = ([], x :: xs, D) := by
          simp [takePhase, hxD, hDk_eq]
        simp [htp, detWarmupRest]
      · have hDk_lt : D.card < k := by omega
        have htp : takePhase k D (x :: xs) =
            let r := takePhase k (insert x D) xs; (x :: r.1, r.2.1, r.2.2) := by
          simp [takePhase, hxD, hDk_eq]
        simp only [htp]
        rw [detMarkCostAux, if_neg hxD, if_pos hDk_lt]
        have hih := ih (t + 1) (insert x D) (by rw [Finset.card_insert_of_notMem hxD]; omega)
        have hsub : insert x D ⊆ (takePhase k (insert x D) xs).2.2 :=
          (takePhase_props hk xs (insert x D) ∅ (by rw [Finset.card_insert_of_notMem hxD]; omega)).1
        have hxR : x ∈ (takePhase k (insert x D) xs).2.2 := hsub (Finset.mem_insert_self _ _)
        have hsdiff : (takePhase k (insert x D) xs).2.2 \ D =
            insert x ((takePhase k (insert x D) xs).2.2 \ insert x D) := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hz1, hz2⟩
            by_cases hzx : z = x
            · exact Or.inl hzx
            · exact Or.inr ⟨hz1, fun h => by rcases h with rfl | h; exact hzx rfl; exact hz2 h⟩
          · rintro (rfl | ⟨hz1, hz2⟩)
            · exact ⟨hxR, hxD⟩
            · exact ⟨hz1, fun h => hz2 (Or.inr h)⟩
        have hxnot : x ∉ (takePhase k (insert x D) xs).2.2 \ insert x D := by simp
        have hcard : ((takePhase k (insert x D) xs).2.2 \ D).card =
            1 + ((takePhase k (insert x D) xs).2.2 \ insert x D).card := by
          rw [hsdiff, Finset.card_insert_of_notMem hxnot]; omega
        simp only [List.length_cons]
        rw [show t + ((takePhase k (insert x D) xs).1.length + 1) =
          t + 1 + (takePhase k (insert x D) xs).1.length by omega, hcard, hih]
        omega

def detPhaseRest {α : Type} [DecidableEq α] (k : ℕ)
    (evict : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ)
    (t : ℕ) (S : Finset α) : List α → ℕ
  | [] => 0
  | y :: ys => detMarkCostAux k evict σ h t S ∅ (y :: ys)

theorem detMarkCostAux_reset_eq {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (evict : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (σ : List α) (h : ℕ → ℝ)
    (t : ℕ) (C : Finset α) (x : α) (xs : List α)
    (hCk : C.card = k) (hxC : x ∉ C) :
    detMarkCostAux k evict σ h t C C (x :: xs) =
      detMarkCostAux k evict σ h t C ∅ (x :: xs) := by
  rw [detMarkCostAux, detMarkCostAux, if_neg hxC, if_neg hxC,
    if_neg (by omega : ¬ C.card < k), if_neg (by omega : ¬ C.card < k)]
  simp only [hCk, ↓reduceIte, Finset.sdiff_empty, Finset.card_empty, show (0 : ℕ) ≠ k by omega]

theorem detMarkCostAux_phase_split {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (htie : IsBeladyRule tie)
    (σ : List α) (h : ℕ → ℝ) (t₀ : ℕ) (S : Finset α) :
    ∀ (pref : List α) (rest : List α) (t : ℕ) (C M : Finset α),
      C.card = k → M ⊆ C → C ⊆ S ∪ M → (M ∪ pref.toFinset).card ≤ k →
      (rest ≠ [] → (M ∪ pref.toFinset).card = k ∧ ∀ y ys, rest = y :: ys → y ∉ M ∪ pref.toFinset) →
      (∀ z ∈ C \ M, storedPred σ h t z = storedPred σ h t₀ z) →
      (∀ i (hi : i < pref.length), σ[t + i]? = some (pref[i]'hi)) →
      detMarkCostAux k tie σ h t C M (pref ++ rest) =
        detPhaseCost (storedPred σ h t₀) tie C M pref +
        detPhaseRest k tie σ h (t + pref.length) (M ∪ pref.toFinset) rest := by
  intro pref
  induction pref with
  | nil =>
    intro rest t C M hCk hMC _ _ hrest _ _
    simp only [List.nil_append, detPhaseCost, zero_add, List.length_nil, Nat.add_zero,
      List.toFinset_nil, Finset.union_empty]
    cases rest with
    | nil => simp [detMarkCostAux, detPhaseRest]
    | cons y ys =>
      simp only [List.toFinset_nil, Finset.union_empty] at hrest
      obtain ⟨hMk, hyM⟩ := hrest (by simp)
      have hCM : C = M := (Finset.eq_of_subset_of_card_le hMC (by omega)).symm
      rw [hCM, detPhaseRest]
      exact detMarkCostAux_reset_eq hk tie σ h t M y ys hMk (hyM y ys rfl)
  | cons x xs ih =>
    intro rest t C M hCk hMC hCSM hMxs hrest hsp hget
    have hunion : insert x M ∪ xs.toFinset = M ∪ (x :: xs).toFinset := by
      ext z; simp [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
    have hM1xs : (insert x M ∪ xs.toFinset).card ≤ k := by rw [hunion]; exact hMxs
    have hrest1 : rest ≠ [] → (insert x M ∪ xs.toFinset).card = k ∧
        ∀ y ys, rest = y :: ys → y ∉ insert x M ∪ xs.toFinset := by
      rw [hunion]; exact hrest
    have hget1 : ∀ i (hi : i < xs.length), σ[t + 1 + i]? = some (xs[i]'hi) := by
      intro i hi
      have h1 := hget (i + 1) (by simp only [List.length_cons]; omega)
      simpa only [show t + (i + 1) = t + 1 + i by omega, List.getElem_cons_succ] using h1
    have hx_get : σ[t]? = some x := by
      have h0 := hget 0 (by simp)
      simpa using h0
    have hsp_step : ∀ z ∈ C \ M, z ≠ x → storedPred σ h (t + 1) z = storedPred σ h t₀ z := by
      intro z hz hzx
      rw [← hsp z hz]
      simp only [storedPred, hx_get, Function.update_of_ne hzx]
    rw [List.cons_append, detMarkCostAux, detPhaseCost]
    by_cases hxC : x ∈ C
    · rw [if_pos hxC, if_pos hxC]
      have hMC1 : insert x M ⊆ C := Finset.insert_subset_iff.mpr ⟨hxC, hMC⟩
      have hCSM1 : C ⊆ S ∪ insert x M :=
        Finset.Subset.trans hCSM (Finset.union_subset_union_right (Finset.subset_insert x M))
      have hsp1 : ∀ z ∈ C \ insert x M, storedPred σ h (t + 1) z = storedPred σ h t₀ z := by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz
        exact hsp_step z (Finset.mem_sdiff.mpr ⟨hz.1, hz.2.2⟩) hz.2.1
      have hih := ih rest (t + 1) C (insert x M) hCk hMC1 hCSM1 hM1xs hrest1 hsp1 hget1
      rw [hunion] at hih
      simp only [List.length_cons]
      rw [show t + (xs.length + 1) = t + 1 + xs.length by omega]
      exact hih
    · rw [if_neg hxC, if_neg hxC, if_neg (by omega : ¬ C.card < k)]
      have hMk_lt : M.card < k := by
        have hsub : insert x M ⊆ M ∪ (x :: xs).toFinset := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_cons] at hz ⊢
          rcases hz with rfl | hz
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hz
        have hle := le_trans (Finset.card_le_card hsub) hMxs
        rw [Finset.card_insert_of_notMem (fun h => hxC (hMC h))] at hle
        omega
      have hMk_ne : M.card ≠ k := by omega
      dsimp only
      simp only [hMk_ne, ↓reduceIte]
      have hU : (C \ M).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
        have hCM : C = M := Finset.Subset.antisymm hne hMC
        rw [hCM] at hCk; omega
      rw [dif_pos hU, dif_pos hU]
      have htie_eq : tie (storedPred σ h t) (C \ M) hU = tie (storedPred σ h t₀) (C \ M) hU :=
        htie.2 (storedPred σ h t) (storedPred σ h t₀) (C \ M) hU hsp
      rw [htie_eq]
      set e := tie (storedPred σ h t₀) (C \ M) hU
      have heU : e ∈ C \ M := (htie.1 (storedPred σ h t₀) (C \ M) hU).1
      obtain ⟨hCk1, hMC1, hCSM1, _, _, _⟩ := cache_evict_invariants hCk hMC hCSM hxC heU
      have hsp1 : ∀ z ∈ insert x (C.erase e) \ insert x M,
          storedPred σ h (t + 1) z = storedPred σ h t₀ z := by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or] at hz
        rcases hz with ⟨rfl | ⟨_, hzC⟩, hzx, hzM⟩
        · exact absurd rfl hzx
        · exact hsp_step z (Finset.mem_sdiff.mpr ⟨hzC, hzM⟩) hzx
      have hih := ih rest (t + 1) (insert x (C.erase e)) (insert x M) hCk1 hMC1 hCSM1 hM1xs hrest1 hsp1 hget1
      rw [hunion] at hih
      simp only [List.length_cons]
      rw [show t + (xs.length + 1) = t + 1 + xs.length by omega, hih]
      omega

-- Multi-phase bound for detPhaseRest starting at t₀ ≥ k
theorem detPhaseRest_expLoss_le {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (htie : IsBeladyRule tie)
    (σ : List α) (h : ℕ → ℝ) :
    ∀ (n : ℕ) (t_prev t₀ : ℕ) (S : Finset α) (rest : List α),
      rest.length ≤ n → k ≤ t₀ → t_prev ≤ t₀ → t₀ ≤ σ.length →
      S.card = k → σ.drop t₀ = rest →
      (∀ e ∈ S, ∃ j, t_prev ≤ j ∧ j < t₀ ∧ σ[j]? = some e) →
      (detPhaseRest k tie σ h t₀ S rest : ℝ) ≤
        (cleanCount k S rest : ℝ) +
        (2 / (2 : ℝ) ^ k) * (∑ i ∈ Finset.Ico t_prev σ.length, expLoss (nextArrival σ i) (h i)) := by
  intro n
  induction n with
  | zero =>
    intro t_prev t₀ S rest hlen _ _ _ _ _ _
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hr
    simp only [detPhaseRest, cleanCount, cleanCountFrom, Nat.cast_zero, zero_add]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => expLoss_nonneg _ _))
  | succ n ih =>
    intro t_prev t₀ S rest hlen ht₀_k htp ht₀ hSk hdrop hS_prev
    cases rest with
    | nil =>
      simp only [detPhaseRest, cleanCount, cleanCountFrom, Nat.cast_zero, zero_add]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => expLoss_nonneg _ _))
    | cons x xs' =>
      set r := takePhase k ∅ (x :: xs')
      have hpr := takePhase_props hk (x :: xs') ∅ S (by simp)
      have hex := takePhase_extra k (x :: xs') ∅
      have happ : r.1 ++ r.2.1 = x :: xs' := takePhase_append k (x :: xs') ∅
      have hr22_eq : r.2.2 = r.1.toFinset := by simpa only [Finset.empty_union] using hex.1
      have hr1_ne : r.1 ≠ [] := by
        have h0ne : ¬ (0 : ℕ) = k := by omega
        have h1 : takePhase k ∅ (x :: xs') =
            let r' := takePhase k {x} xs'; (x :: r'.1, r'.2.1, r'.2.2) := by
          simp [takePhase, h0ne]
        intro hemp
        have : r.1 = x :: (takePhase k {x} xs').1 := by simp [r, h1]
        rw [hemp] at this; exact List.cons_ne_nil _ _ this.symm
      have hdrop_app : σ.drop t₀ = r.1 ++ r.2.1 := by rw [hdrop, happ]
      have hget : ∀ i (hi : i < r.1.length), σ[t₀ + i]? = some (r.1[i]'hi) := by
        intro i hi
        have h1 : (σ.drop t₀)[i]? = some (r.1[i]'hi) := by
          rw [hdrop_app, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
        rwa [List.getElem?_drop] at h1
      have hsplit : detPhaseRest k tie σ h t₀ S (x :: xs') =
          detPhaseCost (storedPred σ h t₀) tie S ∅ r.1 +
          detPhaseRest k tie σ h (t₀ + r.1.length) r.2.2 r.2.1 := by
        rw [detPhaseRest, ← happ]
        have h1 := detMarkCostAux_phase_split hk tie htie σ h t₀ S r.1 r.2.1 t₀ S ∅ hSk
          (Finset.empty_subset S) (by simp)
          (by rw [Finset.empty_union, ← hr22_eq]; exact hpr.2.1)
          (fun hne => by
            rw [Finset.empty_union, ← hr22_eq]
            refine ⟨hpr.2.2.2.1 hne, fun y ys hy => hex.2 y ys hy⟩)
          (fun _ _ => rfl) hget
        simpa only [Finset.empty_union, ← hr22_eq] using h1
      have hal : PhaseArrAlign S ∅ (fun e => nextArrival σ (lastIdx σ t₀ e)) t₀ r.1 :=
        lastIdx_phaseArrAlign σ ht₀ hdrop_app hS_prev
      have harr_k : ∀ z ∈ S, k ≤ nextArrival σ (lastIdx σ t₀ z) := by
        intro z hz
        by_cases hzr : z ∈ r.1
        · have h1 := hal.1 z hz (by simp) hzr
          dsimp only at h1; omega
        · have h1 := hal.2 z hz (by simp) hzr
          dsimp only at h1; omega
      have hph := detPhaseCost_potential S (fun e => nextArrival σ (lastIdx σ t₀ e)) harr_k
        (storedPred σ h t₀) tie htie.1 r.1 t₀ S ∅ hSk (Finset.empty_subset S) (by simp)
        (by rw [Finset.empty_union, ← hr22_eq]; exact hpr.2.1) hal (fun s hs => by simp at hs)
      simp only [Finset.sdiff_empty, Finset.sdiff_self, Finset.sum_empty, mul_zero, add_zero,
        Finset.union_empty, ← hr22_eq] at hph
      have herr_eq : ∑ z ∈ S, expLoss (nextArrival σ (lastIdx σ t₀ z) : ℝ) (storedPred σ h t₀ z) =
          phasePredError expLoss σ h t₀ S := by
        unfold phasePredError
        apply Finset.sum_congr rfl
        intro z hz
        obtain ⟨_, hj_lt, hj_eq, hj_max⟩ := lastIdx_props σ t₀ z (hS_prev z hz)
        rw [storedPred_eq_of_lastIdx σ h hj_lt hj_eq hj_max]
      rw [herr_eq] at hph
      have hslice : phasePredError expLoss σ h t₀ S ≤
          ∑ i ∈ Finset.Ico t_prev t₀, expLoss (nextArrival σ i) (h i) :=
        phasePredError_le_slice expLoss_nonneg σ h hS_prev
      have hcc_eq : cleanCount k S (x :: xs') = (r.2.2 \ S).card +
          match r.2.1 with
          | [] => 0
          | y :: ys => cleanCount k r.2.2 (y :: ys) := by
        have h1 := hpr.2.2.2.2
        simp only [Finset.empty_union] at h1
        exact h1
      have hc2 : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by positivity
      cases hrest : r.2.1 with
      | nil =>
        simp only [hrest, detPhaseRest, add_zero] at hsplit hcc_eq ⊢
        rw [hsplit, hcc_eq]
        have hslice_all : ∑ i ∈ Finset.Ico t_prev t₀, expLoss (nextArrival σ i) (h i) ≤
            ∑ i ∈ Finset.Ico t_prev σ.length, expLoss (nextArrival σ i) (h i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right ht₀)
            (fun _ _ _ => expLoss_nonneg _ _)
        nlinarith
      | cons y ys =>
        have hr22_k : r.2.2.card = k := hpr.2.2.2.1 (by rw [hrest]; simp)
        have hlen_ys : (y :: ys).length ≤ n := by
          have h1 : r.1.length + (y :: ys).length = (x :: xs').length := by
            have := congrArg List.length happ; simpa [hrest] using this
          have hpos : 1 ≤ r.1.length := List.length_pos_of_ne_nil hr1_ne
          simp only [List.length_cons] at hlen h1 ⊢; omega
        have ht1_le : t₀ + r.1.length ≤ σ.length := by
          have h1 := congrArg List.length hdrop_app
          simp only [List.length_drop, List.length_append] at h1; omega
        have hdrop1 : σ.drop (t₀ + r.1.length) = y :: ys := by
          rw [← List.drop_drop, hdrop_app, List.drop_left, hrest]
        have hS1_prev : ∀ e ∈ r.2.2, ∃ j, t₀ ≤ j ∧ j < t₀ + r.1.length ∧ σ[j]? = some e := by
          intro e he
          rw [hr22_eq, List.mem_toFinset] at he
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
          exact ⟨t₀ + i, by omega, by omega, hget i hi⟩
        have hih := ih t₀ (t₀ + r.1.length) r.2.2 (y :: ys) hlen_ys (by omega)
          (by omega) ht1_le hr22_k hdrop1 hS1_prev
        have hico_split : ∑ i ∈ Finset.Ico t_prev t₀, expLoss (nextArrival σ i) (h i) +
            ∑ i ∈ Finset.Ico t₀ σ.length, expLoss (nextArrival σ i) (h i) =
            ∑ i ∈ Finset.Ico t_prev σ.length, expLoss (nextArrival σ i) (h i) :=
          Finset.sum_Ico_consecutive _ htp ht₀
        rw [hsplit, hrest, hcc_eq]
        simp only [hrest]
        push_cast
        nlinarith

-- Full sequence bound for deterministic Belady marking under expLoss
theorem detMarkCost_expLoss_le {α : Type} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (tie : (α → ℝ) → (U : Finset α) → U.Nonempty → α) (htie : IsBeladyRule tie)
    (σ : List α) (h : ℕ → ℝ) :
    (detMarkCost k tie σ h : ℝ) ≤
      (cleanCount k ∅ σ : ℝ) + (2 / (2 : ℝ) ^ k) * predError expLoss σ h := by
  unfold detMarkCost
  rcases σ with _ | ⟨x, xs'⟩
  · simp [detMarkCostAux, cleanCount, cleanCountFrom, predError]
  · set σ := x :: xs'
    set r := takePhase k ∅ σ
    have hpr := takePhase_props hk σ ∅ ∅ (by simp)
    have hex := takePhase_extra k σ ∅
    have happ : r.1 ++ r.2.1 = σ := takePhase_append k σ ∅
    have hr22_eq : r.2.2 = r.1.toFinset := by simpa only [Finset.empty_union] using hex.1
    have hwarm : detMarkCostAux k tie σ h 0 ∅ ∅ σ =
        r.2.2.card + detWarmupRest k tie σ h r.1.length r.2.2 r.2.1 := by
      have h0 := detMarkCostAux_warmup_split hk tie σ h σ 0 ∅ (by simp)
      simpa only [Finset.sdiff_empty, Nat.zero_add] using h0
    have hcc_eq : cleanCount k ∅ σ = r.2.2.card +
        match r.2.1 with
        | [] => 0
        | y :: ys => cleanCount k r.2.2 (y :: ys) := by
      have h1 := hpr.2.2.2.2
      simp only [Finset.empty_union, Finset.sdiff_empty] at h1
      exact h1
    rw [hwarm, hcc_eq]
    cases hrest : r.2.1 with
    | nil =>
      simp only [detWarmupRest, add_zero]
      have hpe_nn : 0 ≤ (2 / (2 : ℝ) ^ k) * predError expLoss σ h :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => expLoss_nonneg _ _))
      linarith
    | cons y ys =>
      have hr22_k : r.2.2.card = k := hpr.2.2.2.1 (by rw [hrest]; simp)
      have hy_not : y ∉ r.2.2 := hex.2 y ys hrest
      have hr1_ge_k : k ≤ r.1.length := by
        rw [← hr22_k, hr22_eq]
        exact List.toFinset_card_le r.1
      have hreset : detWarmupRest k tie σ h r.1.length r.2.2 (y :: ys) =
          detPhaseRest k tie σ h r.1.length r.2.2 (y :: ys) := by
        rw [detWarmupRest, detPhaseRest]
        exact detMarkCostAux_reset_eq hk tie σ h r.1.length r.2.2 y ys hr22_k hy_not
      have ht1_le : r.1.length ≤ σ.length := by
        have h1 := congrArg List.length happ
        simp only [List.length_append] at h1; omega
      have hdrop1 : σ.drop r.1.length = y :: ys := by
        rw [← happ, List.drop_left, hrest]
      have hS0_prev : ∀ e ∈ r.2.2, ∃ j, 0 ≤ j ∧ j < r.1.length ∧ σ[j]? = some e := by
        intro e he
        rw [hr22_eq, List.mem_toFinset] at he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        refine ⟨i, Nat.zero_le i, hi, ?_⟩
        rw [← happ, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      have hrest_le := detPhaseRest_expLoss_le hk tie htie σ h (y :: ys).length 0 r.1.length r.2.2 (y :: ys)
        le_rfl hr1_ge_k (Nat.zero_le _) ht1_le hr22_k hdrop1 hS0_prev
      have hico_eq : ∑ i ∈ Finset.Ico 0 σ.length, expLoss (nextArrival σ i) (h i) =
          predError expLoss σ h := by
        unfold predError
        rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
      rw [hico_eq] at hrest_le
      rw [hreset]
      push_cast
      linarith

theorem refute_claim_12 : ¬ claim_12 := by
  intro hclaim
  obtain ⟨tie, htie⟩ := exists_isBeladyRule (α := ℕ)
  obtain ⟨c, hc, k₀, ε₀, hbound⟩ :=
    hclaim expLoss expLoss_nonneg expLoss_self (fun _ _ hne => expLoss_pos_of_ne hne)
      expLoss_symm expLoss_triangle hasFiniteSpread_expLoss tie (fun p U hU => (htie.1 p U hU).1)
  set N₁ := Nat.ceil (4 / c) + 1
  set N₂ := Nat.ceil (max ε₀ 0) + 1
  set k := max (max k₀ 16) (4 * N₁ + 2 * N₂)
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk16 : 16 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk1 : 1 ≤ k := by omega
  have hε0 : ε₀ ≤ (2 : ℝ) ^ (k / 2) := by
    have h1 : ε₀ ≤ max ε₀ 0 := le_max_left _ _
    have h2 : max ε₀ 0 ≤ (Nat.ceil (max ε₀ 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max ε₀ 0) : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
      have : Nat.ceil (max ε₀ 0) ≤ k / 2 := by
        have hk_ge : 4 * N₁ + 2 * N₂ ≤ k := le_max_right _ _
        omega
      exact Nat.cast_le.mpr this
    have h4 : ((k / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k / 2) := nat_le_two_pow (k / 2)
    linarith
  obtain ⟨σ, h, hopt, herr, hcr⟩ := hbound k ((2 : ℝ) ^ (k / 2)) hk0 hε0
  have hsp : k / 4 ≤ spread expLoss ((2 : ℝ) ^ (k / 2)) := spread_expLoss_ge hk16
  have hmin : ((k / 4 : ℕ) : ℝ) ≤ min (spread expLoss ((2 : ℝ) ^ (k / 2)) : ℝ) (k : ℝ) := by
    apply le_min
    · exact Nat.cast_le.mpr hsp
    · exact Nat.cast_le.mpr (by omega)
  have hk4_ge : 4 / c ≤ ((k / 4 : ℕ) : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 / c) ≤ k / 4 := by
      have hk_ge : 4 * N₁ + 2 * N₂ ≤ k := le_max_right _ _
      omega
    have h3 : (Nat.ceil (4 / c) : ℝ) ≤ ((k / 4 : ℕ) : ℝ) := Nat.cast_le.mpr h2
    linarith
  have hc_min : (4 : ℝ) ≤ c * min (spread expLoss ((2 : ℝ) ^ (k / 2)) : ℝ) (k : ℝ) := by
    have h1 : (4 : ℝ) ≤ c * ((k / 4 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk4_ge (le_of_lt hc)
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    exact le_trans h1 (mul_le_mul_of_nonneg_left hmin (le_of_lt hc))
  have hdet := detMarkCost_expLoss_le hk1 tie htie σ h
  have hQ_le : (cleanCount k ∅ σ : ℝ) ≤ 2 * (optCost k ∅ σ : ℝ) := by
    have h3 : claim_3 := prove_claim_3
    unfold claim_3 at h3
    have := h3 k ∅ σ hk1 (by simp)
    linarith
  have hpow_ratio : (2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k / 2) ≤ 1 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_mul_eq_mul_div, div_le_one hpos]
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (k / 2) = (2 : ℝ) ^ (k / 2 + 1) := by rw [pow_succ]; ring
    rw [h1]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hopt_pos : (0 : ℝ) < (optCost k ∅ σ : ℝ) := Nat.cast_pos.mpr hopt
  have hterm2 : (2 / (2 : ℝ) ^ k) * predError expLoss σ h ≤ (optCost k ∅ σ : ℝ) := by
    calc (2 / (2 : ℝ) ^ k) * predError expLoss σ h
        ≤ (2 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ (k / 2) * (optCost k ∅ σ : ℝ)) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
      _ = ((2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k / 2)) * (optCost k ∅ σ : ℝ) := by ring
      _ ≤ 1 * (optCost k ∅ σ : ℝ) := mul_le_mul_of_nonneg_right hpow_ratio (le_of_lt hopt_pos)
      _ = (optCost k ∅ σ : ℝ) := one_mul _
  have hupper : (detMarkCost k tie σ h : ℝ) ≤ 3 * (optCost k ∅ σ : ℝ) := by linarith
  have hlower : 4 * (optCost k ∅ σ : ℝ) ≤ (detMarkCost k tie σ h : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hc_min (le_of_lt hopt_pos)) hcr
  linarith

end Audit.A3492
