import Mathlib

set_option autoImplicit false

namespace Audit.A3420

open MeasureTheory Filter Topology

def multiSqSum (d n : ℕ) : ℕ :=
  ∑ k ∈ (Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1))).filter
      (fun k => ∑ i, k i = n),
    (n.factorial / ∏ i, (k i).factorial) ^ 2

def claim_1 : Prop :=
  ∀ n : ℕ,
    (∑ x ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
        (fun x => x.1.1 + x.1.2 + x.2 = n),
      (n.factorial / (x.1.1.factorial * x.1.2.factorial * x.2.factorial)) ^ 2) =
    ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 * (2 * j).choose j

def claim_2 : Prop :=
  ∀ n : ℕ,
    (2 * n).choose n *
      (∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.1 + x.2 = n),
        (n.factorial / (x.1.factorial * x.2.factorial)) ^ 2) =
    ((2 * n).choose n) ^ 2

def claim_3 : Prop :=
  ∀ n : ℕ,
    (∑ x ∈ (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)) ×ˢ
        Finset.range (n + 1)).filter (fun x => x.1.1.1 + x.1.1.2 + x.1.2 + x.2 = n),
      (n.factorial /
        (x.1.1.1.factorial * x.1.1.2.factorial * x.1.2.factorial * x.2.factorial)) ^ 2) =
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j)

def claim_4 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ,
    multiSqSum d n = ∑ m ∈ Finset.range (n + 1), (n.choose m) ^ 2 * multiSqSum (d - 1) m

def claim_5 : Prop :=
  ∀ n : ℕ,
    multiSqSum 5 n =
      ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n - k₁ + 1),
        (n.factorial / (k₁.factorial * k₂.factorial * (n - k₁ - k₂).factorial)) ^ 2 *
          (2 * k₁).choose k₁ * (2 * k₂).choose k₂

def claim_6 : Prop :=
  ∀ n : ℕ,
    (2 / Real.pi) * ∫ t in (0 : ℝ)..1, t ^ (2 * n) / Real.sqrt (1 - t ^ 2) =
      (1 / (4 : ℝ) ^ n) * ((2 * n).choose n : ℝ)

def claim_7 : Prop :=
  ∀ z : ℝ, |z| < 1 →
    (1 / Real.pi ^ 3) *
      ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, ∫ k₃ in (0 : ℝ)..Real.pi,
        (1 - z * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹ =
    (∑' n : ℕ,
      ((ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 4 : ℝ)) /
        ((ascPochhammer ℝ n).eval (1 : ℝ) * (n.factorial : ℝ)) * (z ^ 2) ^ n) ^ 2

def claim_8 : Prop :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ =
  (1 / ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.pi ^ 4)) * (Real.Gamma (1 / 4 : ℝ)) ^ 4

def claim_9 : Prop :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃))⁻¹ =
  (9 / (4 * Real.pi ^ 3)) * (Real.Gamma (1 / 3 : ℝ)) ^ 6

def claim_10 : Prop :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - (1 / 4 : ℝ) * (1 + (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃)))⁻¹ =
  (3 / Real.pi ^ 3) * (Real.Gamma (1 / 3 : ℝ)) ^ 6

def claim_11 : Prop :=
  ∀ z : ℝ, |z| < 1 →
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
      (1 - (z / 2) * (Real.cos k₁ + Real.cos k₂))⁻¹ =
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
      (1 - z * (Real.cos k₁ * Real.cos k₂))⁻¹

def claim_12 : Prop :=
  ∀ z : ℝ, |z| < 1 →
    (1 / (2 * Real.pi) ^ 2) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        (1 - (z ^ 2 / 3) * (1 + (2 / 3 : ℝ) * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))))⁻¹ =
    (1 / (2 * Real.pi) ^ 2) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        (1 - (z ^ 2 / 9) * (1 + 4 * Real.cos k₁ ^ 2 + 4 * Real.cos k₁ * Real.cos k₂))⁻¹

def claim_13 : Prop :=
  ∀ n : ℕ,
    (1 / (2 * Real.pi) ^ 2) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ n =
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (-3 : ℝ) ^ (n - j) *
        ((∑ r ∈ Finset.range (j + 1), (j.choose r) ^ 2 * (2 * r).choose r : ℕ) : ℝ)

def claim_14 : Prop :=
  ∀ n : ℕ,
    (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos k₃)) ^ (2 * n) =
      (((2 * n).choose n *
        ∑ x ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
            (fun x => x.1.1 + x.1.2 + x.2 = n),
          (n.factorial / (x.1.1.factorial * x.1.2.factorial * x.2.factorial)) ^ 2 : ℕ) : ℝ) ∧
    (2 * n).choose n *
      (∑ x ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
          (fun x => x.1.1 + x.1.2 + x.2 = n),
        (n.factorial / (x.1.1.factorial * x.1.2.factorial * x.2.factorial)) ^ 2) =
    (2 * n).choose n * ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 * (2 * j).choose j

def claim_15 : Prop :=
  ∀ n : ℕ,
    (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (8 * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃)) ^ (2 * n) =
    (((2 * n).choose n ^ 3 : ℕ) : ℝ)

def claim_16 : Prop :=
  ∀ n : ℕ,
    (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ n =
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (-4 : ℝ) ^ (n - j) *
        ((∑ r ∈ Finset.range (j + 1),
            (j.choose r) ^ 2 * (2 * r).choose r * (2 * j - 2 * r).choose (j - r) : ℕ) : ℝ)

def claim_17 : Prop :=
  ∀ n : ℕ,
    (1 / (2 * Real.pi) ^ 5) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        ∫ k₄ in (-Real.pi)..Real.pi, ∫ k₅ in (-Real.pi)..Real.pi,
          (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos k₃ + Real.cos k₄ + Real.cos k₅)) ^ n =
      (((2 * n).choose n * multiSqSum 5 n : ℕ) : ℝ) ∧
    (2 * n).choose n * multiSqSum 5 n =
      (2 * n).choose n *
        ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n - k₁ + 1),
          (n.factorial / (k₁.factorial * k₂.factorial * (n - k₁ - k₂).factorial)) ^ 2 *
            (2 * k₁).choose k₁ * (2 * k₂).choose k₂

def claim_18 : Prop :=
  ∀ z : ℝ, |z| < 1 / 8 →
    (1 / Real.pi ^ 4) *
      ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi,
        ∫ k₃ in (0 : ℝ)..Real.pi, ∫ k₄ in (0 : ℝ)..Real.pi,
          (1 - z * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃ * Real.cos k₄ +
                    Real.sin k₁ * Real.sin k₂ * Real.sin k₃ * Real.sin k₄))⁻¹ =
    ∑' n : ℕ,
      (((2 * n).choose n *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j) : ℕ) : ℝ) *
        (z ^ 2) ^ n

private lemma factorial_div_mul {a b : ℕ} :
    (a + b).factorial / (a.factorial * b.factorial) = (a + b).choose a := by
  have hpos : 0 < a.factorial * b.factorial := mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    simpa [Nat.add_sub_cancel_left, mul_assoc] using h
  exact Nat.div_eq_of_eq_mul_left hpos hmul.symm

private lemma prod_factorial_dvd_sum_factorial {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ∣ (∑ i ∈ s, f i).factorial := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : (f a).factorial * (∑ i ∈ s, f i).factorial ∣ (f a + ∑ i ∈ s, f i).factorial := by
      refine ⟨(f a + ∑ i ∈ s, f i).choose (f a), ?_⟩
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (f a) (∑ i ∈ s, f i))
      rw [Nat.add_sub_cancel_left] at h
      linarith
    exact dvd_trans (mul_dvd_mul_left _ ih) h1

private lemma nat_div_prod_split {n m a b : ℕ} (hmn : m ≤ n) (h1 : a ∣ m.factorial)
    (h2 : b ∣ (n - m).factorial) :
    n.factorial / (a * b) = n.choose m * (m.factorial / a) * ((n - m).factorial / b) := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hq1; exact Nat.factorial_ne_zero _ hq1)
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hq2; exact Nat.factorial_ne_zero _ hq2)
  have hdiv1 : m.factorial / a = q1 := Nat.div_eq_of_eq_mul_right ha hq1
  have hdiv2 : (n - m).factorial / b = q2 := Nat.div_eq_of_eq_mul_right hb hq2
  rw [hdiv1, hdiv2]
  refine Nat.div_eq_of_eq_mul_left (mul_pos ha hb) ?_
  have hch := Nat.choose_mul_factorial_mul_factorial hmn
  calc n.factorial = n.choose m * m.factorial * (n - m).factorial := hch.symm
    _ = n.choose m * (a * q1) * (b * q2) := by rw [hq1, hq2]
    _ = n.choose m * q1 * q2 * (a * b) := by ring

private lemma sum_pair_sq (n : ℕ) :
    (∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.1 + x.2 = n),
      (n.factorial / (x.1.factorial * x.2.factorial)) ^ 2) = (2 * n).choose n := by
  rw [← Nat.sum_range_choose_sq n]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    exact hx.1.1
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter] at hx₁ hx₂
    ext
    · exact h
    · omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨(j, n - j), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hj, by omega⟩, by omega⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have h := @factorial_div_mul x.1 x.2
    rw [hx.2] at h
    rw [h]

theorem prove_claim_2 : claim_2 := by
  intro n
  rw [sum_pair_sq n, sq]

private lemma multiSqSum_one (n : ℕ) : multiSqSum 1 n = 1 := by
  unfold multiSqSum
  have hfilt : (Fintype.piFinset (fun _ : Fin 1 => Finset.range (n + 1))).filter
      (fun k => ∑ i, k i = n) = {fun _ => n} := by
    ext k
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton,
      Fin.sum_univ_one]
    constructor
    · rintro ⟨_, hk⟩; funext i; fin_cases i; exact hk
    · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self n, rfl⟩
  rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one, Nat.div_self (Nat.factorial_pos n), one_pow]

private lemma multiSqSum_two (n : ℕ) : multiSqSum 2 n = (2 * n).choose n := by
  rw [← sum_pair_sq n]
  unfold multiSqSum
  refine Finset.sum_bij (fun k _ => (k 0, k 1)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
      Finset.mem_product] at hk ⊢
    exact ⟨⟨hk.1 0, hk.1 1⟩, hk.2⟩
  · intro k₁ _ k₂ _ h
    funext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    refine ⟨![x.1, x.2], ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two]
    refine ⟨fun i => by fin_cases i <;> simp [hx.1.1, hx.1.2], hx.2⟩
  · intro k _; simp [Fin.prod_univ_two]

private lemma multiSqSum_add (a b n : ℕ) :
    multiSqSum (a + b) n =
      ∑ m ∈ Finset.range (n + 1), (n.choose m) ^ 2 * multiSqSum a m * multiSqSum b (n - m) := by
  unfold multiSqSum
  let S := (Fintype.piFinset (fun _ : Fin (a + b) => Finset.range (n + 1))).filter
    (fun k => ∑ i, k i = n)
  let fa (k : Fin (a + b) → ℕ) : Fin a → ℕ := fun i => k (Fin.castAdd b i)
  let fb (k : Fin (a + b) → ℕ) : Fin b → ℕ := fun j => k (Fin.natAdd a j)
  have hfiber : ∑ k ∈ S, (n.factorial / ∏ i, (k i).factorial) ^ 2 =
      ∑ m ∈ Finset.range (n + 1),
        ∑ k ∈ S.filter (fun k => ∑ i : Fin a, fa k i = m),
          (n.factorial / ∏ i, (k i).factorial) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => ∑ i : Fin a, fa k i)]
    intro k hk
    simp only [S, Finset.mem_filter] at hk
    simp only [Finset.mem_range]
    have hsplit : (∑ i : Fin a, fa k i) + (∑ j : Fin b, fb k j) = n := by
      rw [← Fin.sum_univ_add]; exact hk.2
    omega
  rw [hfiber]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_range] at hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
  let Sa := (Fintype.piFinset (fun _ : Fin a => Finset.range (m + 1))).filter
    (fun k => ∑ i, k i = m)
  let Sb := (Fintype.piFinset (fun _ : Fin b => Finset.range (n - m + 1))).filter
    (fun k => ∑ j, k j = n - m)
  have hbij : ∑ k ∈ S.filter (fun k => ∑ i : Fin a, fa k i = m),
        (n.factorial / ∏ i, (k i).factorial) ^ 2 =
      ∑ p ∈ Sa ×ˢ Sb,
        ((n.choose m) ^ 2 * (m.factorial / ∏ i, (p.1 i).factorial) ^ 2 *
          ((n - m).factorial / ∏ j, (p.2 j).factorial) ^ 2) := by
    refine Finset.sum_bij (fun k _ => (fa k, fb k)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, S, Fintype.mem_piFinset, Finset.mem_range] at hk
      have hsum_ab : (∑ i : Fin a, fa k i) + (∑ j : Fin b, fb k j) = n := by
        rw [← Fin.sum_univ_add]; exact hk.1.2
      have hsb : ∑ j : Fin b, fb k j = n - m := by omega
      simp only [Finset.mem_product, Sa, Sb, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨⟨fun i => ?_, hk.2⟩, ⟨fun j => ?_, hsb⟩⟩
      · have hle : fa k i ≤ ∑ i' : Fin a, fa k i' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · have hle : fb k j ≤ ∑ j' : Fin b, fb k j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
    · intro k₁ _ k₂ _ heq
      have h1 : fa k₁ = fa k₂ := congrArg Prod.fst heq
      have h2 : fb k₁ = fb k₂ := congrArg Prod.snd heq
      funext i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · exact congrFun h1 i₁
      · exact congrFun h2 i₂
    · intro p hp
      simp only [Finset.mem_product, Sa, Sb, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hp
      refine ⟨Fin.addCases p.1 p.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, S, Fintype.mem_piFinset, Finset.mem_range]
        have hbd : ∀ i : Fin (a + b), Fin.addCases p.1 p.2 i < n + 1 := by
          intro i
          refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · rw [Fin.addCases_left]; have := hp.1.1 i₁; omega
          · rw [Fin.addCases_right]; have := hp.2.1 i₂; omega
        refine ⟨⟨hbd, ?_⟩, ?_⟩
        · rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hp.1.2, hp.2.2]
          omega
        · simp only [fa, Fin.addCases_left, hp.1.2]
      · ext i
        · simp [fa, Fin.addCases_left]
        · simp [fb, Fin.addCases_right]
    · intro k hk
      simp only [Finset.mem_filter, S] at hk
      have hsum_ab : (∑ i : Fin a, fa k i) + (∑ j : Fin b, fb k j) = n := by
        rw [← Fin.sum_univ_add]; exact hk.1.2
      have hsb : ∑ j : Fin b, fb k j = n - m := by omega
      have hprod : ∏ i : Fin (a + b), (k i).factorial =
          (∏ i : Fin a, (fa k i).factorial) * (∏ j : Fin b, (fb k j).factorial) := by
        rw [Fin.prod_univ_add]
      rw [hprod]
      have hd1 : (∏ i : Fin a, (fa k i).factorial) ∣ m.factorial := by
        rw [← hk.2]; exact prod_factorial_dvd_sum_factorial Finset.univ (fa k)
      have hd2 : (∏ j : Fin b, (fb k j).factorial) ∣ (n - m).factorial := by
        rw [← hsb]; exact prod_factorial_dvd_sum_factorial Finset.univ (fb k)
      rw [nat_div_prod_split hmn hd1 hd2]
      ring
  rw [hbij, Finset.sum_product, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring

theorem prove_claim_4 : claim_4 := by
  intro d hd n
  have hdeq : d = d - 1 + 1 := by omega
  conv_lhs => rw [hdeq]
  rw [multiSqSum_add (d - 1) 1 n]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [multiSqSum_one, mul_one]

theorem prove_claim_1 : claim_1 := by
  intro n
  have h3 : multiSqSum 3 n = ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 * (2 * j).choose j := by
    have h := multiSqSum_add 2 1 n
    simpa [multiSqSum_two, multiSqSum_one] using h
  rw [← h3]
  unfold multiSqSum
  refine Finset.sum_bij (fun x _ => ![x.1.1, x.1.2, x.2]) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
      Fin.sum_univ_three] at hx ⊢
    refine ⟨fun i => by fin_cases i <;> simp [hx.1.1.1, hx.1.1.2, hx.1.2], ?_⟩
    simpa [add_assoc] using hx.2
  · intro x₁ _ x₂ _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    ext <;> assumption
  · intro k hk
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_three] at hk
    refine ⟨((k 0, k 1), k 2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hk.1 0, hk.1 1⟩, hk.1 2⟩, by simpa [add_assoc] using hk.2⟩
    · funext i; fin_cases i <;> rfl
  · intro x _; simp [Fin.prod_univ_three, mul_assoc]

theorem prove_claim_3 : claim_3 := by
  intro n
  have h4 : multiSqSum 4 n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j) := by
    have h := multiSqSum_add 2 2 n
    rw [show (2 + 2 : ℕ) = 4 from rfl] at h
    rw [h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [multiSqSum_two, multiSqSum_two, show 2 * (n - j) = 2 * n - 2 * j by omega]
  rw [← h4]
  unfold multiSqSum
  refine Finset.sum_bij (fun x _ => ![x.1.1.1, x.1.1.2, x.1.2, x.2]) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
      Fin.sum_univ_four] at hx ⊢
    refine ⟨fun i => by fin_cases i <;> simp [hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2, hx.1.2], ?_⟩
    simpa [add_assoc] using hx.2
  · intro x₁ _ x₂ _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3
    ext <;> assumption
  · intro k hk
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four] at hk
    refine ⟨(((k 0, k 1), k 2), k 3), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨⟨hk.1 0, hk.1 1⟩, hk.1 2⟩, hk.1 3⟩, by simpa [add_assoc] using hk.2⟩
    · funext i; fin_cases i <;> rfl
  · intro x _; simp [Fin.prod_univ_four, mul_assoc]

theorem prove_claim_5 : claim_5 := by
  intro n
  have h1 : multiSqSum 5 n =
      ∑ k₁ ∈ Finset.range (n + 1), (n.choose k₁) ^ 2 * (2 * k₁).choose k₁ * multiSqSum 3 (n - k₁) := by
    have h := multiSqSum_add 2 3 n
    rw [show (2 + 3 : ℕ) = 5 from rfl] at h
    rw [h]
    refine Finset.sum_congr rfl fun k₁ _ => by rw [multiSqSum_two]
  rw [h1]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  have hk₁n : k₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  have h3 : multiSqSum 3 (n - k₁) =
      ∑ k₂ ∈ Finset.range (n - k₁ + 1), ((n - k₁).choose k₂) ^ 2 * (2 * k₂).choose k₂ := by
    have h := multiSqSum_add 2 1 (n - k₁)
    simpa [multiSqSum_two, multiSqSum_one] using h
  rw [h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  have hk₂n : k₂ ≤ n - k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
  have hdiv : n.factorial / (k₁.factorial * k₂.factorial * (n - k₁ - k₂).factorial) =
      n.choose k₁ * (n - k₁).choose k₂ := by
    have hmul : n.choose k₁ * (n - k₁).choose k₂ *
        (k₁.factorial * k₂.factorial * (n - k₁ - k₂).factorial) = n.factorial := by
      have ha := Nat.choose_mul_factorial_mul_factorial hk₁n
      have hb := Nat.choose_mul_factorial_mul_factorial hk₂n
      calc n.choose k₁ * (n - k₁).choose k₂ * (k₁.factorial * k₂.factorial * (n - k₁ - k₂).factorial)
          = n.choose k₁ * k₁.factorial * ((n - k₁).choose k₂ * k₂.factorial * (n - k₁ - k₂).factorial) := by ring
        _ = n.choose k₁ * k₁.factorial * (n - k₁).factorial := by rw [hb]
        _ = n.factorial := ha
    exact Nat.div_eq_of_eq_mul_left
      (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)) hmul.symm
  rw [hdiv]
  ring

private lemma prod_odd_over_even (n : ℕ) :
    (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2)) =
      (1 / (4 : ℝ) ^ n) * ((2 * n).choose n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hch : ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have h1 : (2 * k + 2).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
          have := Nat.add_one_mul_choose_eq (2 * k + 1) k
          linarith
        have h2 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
          have h3 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
            rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
            congr 1; omega
          rw [← h3]
          have := Nat.add_one_mul_choose_eq (2 * k) k
          linarith
        have hkpos : 0 < k + 1 := Nat.succ_pos k
        apply Nat.eq_of_mul_eq_mul_right hkpos
        calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1)
            = (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, h1]; ring
          _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) := by rw [h2]
          _ = 2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by ring
      exact_mod_cast hnat
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k2 : 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) := by ring
    push_cast at hch ⊢
    rw [pow_succ, h2k2]
    field_simp [hk1]
    linarith

private lemma wallis_integrable (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ (2 * n) / Real.sqrt (1 - t ^ 2)) volume 0 1 := by
  have hdom : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa [sub_zero, sub_self] using (h1.comp_sub_left 1).symm
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ (2 * n) / Real.sqrt (1 - t ^ 2))
      (volume.restrict (Set.uIoc 0 1)) :=
    ((continuous_pow (2 * n)).measurable.div
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable).aestronglyMeasurable
  refine hdom.mono_fun' hmeas ?_
  rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]; simp
  filter_upwards [hne1] with t ht hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have ht0 : 0 < t := hmem.1
  have ht1 : t < 1 := lt_of_le_of_ne hmem.2 ht
  have h1mt : 0 < 1 - t := by linarith
  have h1mt2 : 1 - t ≤ 1 - t ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_le_sqrt h1mt2
  have hsqpos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt
  have hpow : t ^ (2 * n) ≤ 1 := pow_le_one₀ ht0.le ht1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg ht0.le _) (Real.sqrt_nonneg _))]
  calc t ^ (2 * n) / Real.sqrt (1 - t ^ 2)
      ≤ 1 / Real.sqrt (1 - t) := div_le_div₀ zero_le_one hpow hsqpos hsq
    _ = (1 - t) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h1mt.le]; ring_nf

theorem prove_claim_6 : claim_6 := by
  intro n
  have hhalf : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) =
      (Real.pi / 2) * (1 / (4 : ℝ) ^ n) * ((2 * n).choose n : ℝ) := by
    have hfull := integral_sin_pow_even (n := n)
    rw [prod_odd_over_even n] at hfull
    have hsplit : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * n)) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n)) +
        (∫ θ in (Real.pi / 2)..Real.pi, Real.sin θ ^ (2 * n)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((Real.continuous_sin.pow _).intervalIntegrable _ _)
        ((Real.continuous_sin.pow _).intervalIntegrable _ _)).symm
    have hsym : (∫ θ in (Real.pi / 2)..Real.pi, Real.sin θ ^ (2 * n)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun θ => Real.sin θ ^ (2 * n)) Real.pi
        (a := (0 : ℝ)) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] at h1
      exact h1.symm
    rw [hsym] at hsplit
    linarith
  have hsub : ∀ c : ℝ, 0 ≤ c → c < Real.pi / 2 →
      (∫ t in (0 : ℝ)..(Real.sin c), t ^ (2 * n) / Real.sqrt (1 - t ^ 2)) =
        ∫ θ in (0 : ℝ)..c, Real.sin θ ^ (2 * n) := by
    intro c hc0 hc1
    have h := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := c)
      (f := Real.sin) (f' := Real.cos)
      (g := fun t => t ^ (2 * n) / Real.sqrt (1 - t ^ 2))
      (fun θ _ => Real.hasDerivAt_sin θ)
      Real.continuous_cos.continuousOn
      (by
        refine ContinuousOn.div (continuous_pow (2 * n)).continuousOn
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn ?_
        intro t ht
        rcases ht with ⟨θ, hθ, rfl⟩
        rw [Set.uIcc_of_le hc0] at hθ
        have hcos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
        have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, Real.sqrt_sq hcos.le]
        exact hcos.ne')
    rw [Real.sin_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hc0] at hθ
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [Function.comp_apply]
    rw [h1, Real.sqrt_sq hcos.le]
    field_simp [hcos.ne']
  have ht1 : Tendsto (fun c : ℝ => ∫ t in (0 : ℝ)..(Real.sin c), t ^ (2 * n) / Real.sqrt (1 - t ^ 2))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds (∫ t in (0 : ℝ)..1, t ^ (2 * n) / Real.sqrt (1 - t ^ 2))) := by
    have hIcc : IntegrableOn (fun t : ℝ => t ^ (2 * n) / Real.sqrt (1 - t ^ 2)) (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (wallis_integrable n)
    have hcont : ContinuousOn (fun x : ℝ => ∫ t in (0 : ℝ)..x, t ^ (2 * n) / Real.sqrt (1 - t ^ 2))
        (Set.Icc 0 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval hIcc
    have hsin : Tendsto Real.sin (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
        (nhdsWithin 1 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [Real.sin_pi_div_two] using Real.continuous_sin.tendsto (Real.pi / 2) |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by positivity)] with c hc
        exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hc.1.le (by linarith [hc.2, Real.pi_pos]), Real.sin_le_one c⟩
    exact (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hsin
  have ht2 : Tendsto (fun c : ℝ => ∫ θ in (0 : ℝ)..c, Real.sin θ ^ (2 * n))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n))) := by
    have hcont : Continuous (fun c : ℝ => ∫ θ in (0 : ℝ)..c, Real.sin θ ^ (2 * n)) :=
      intervalIntegral.continuous_primitive (fun a b => (Real.continuous_sin.pow _).intervalIntegrable a b) 0
    exact (hcont.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have heq_ev : (fun c : ℝ => ∫ t in (0 : ℝ)..(Real.sin c), t ^ (2 * n) / Real.sqrt (1 - t ^ 2)) =ᶠ[nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))]
      (fun c : ℝ => ∫ θ in (0 : ℝ)..c, Real.sin θ ^ (2 * n)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by positivity)] with c hc
    exact hsub c hc.1.le hc.2
  have hint_eq : (∫ t in (0 : ℝ)..1, t ^ (2 * n) / Real.sqrt (1 - t ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) :=
    tendsto_nhds_unique (ht1.congr' heq_ev) ht2
  rw [hint_eq, hhalf]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma inv_cos_integral_ge_pi {u : ℝ} (hu : |u| < 1) :
    Real.pi ≤ ∫ k in (0 : ℝ)..Real.pi, (1 - u * Real.cos k)⁻¹ := by
  have hcont : Continuous (fun k : ℝ => (1 - u * Real.cos k)⁻¹) := by
    refine Continuous.inv₀ (f := fun k => 1 - u * Real.cos k) (by fun_prop) fun k => ne_of_gt ?_
    have h1 : |u * Real.cos k| ≤ |u| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one k)
    have h2 : u * Real.cos k < 1 := lt_of_le_of_lt (le_trans (le_abs_self _) h1) hu
    linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
  have hsym : (∫ k in (Real.pi / 2)..Real.pi, (1 - u * Real.cos k)⁻¹) =
      ∫ k in (0 : ℝ)..(Real.pi / 2), (1 + u * Real.cos k)⁻¹ := by
    have h := intervalIntegral.integral_comp_sub_left (fun k => (1 - u * Real.cos k)⁻¹) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_sub,
      mul_neg, sub_neg_eq_add] at h
    exact h.symm
  have hcont2 : Continuous (fun k : ℝ => (1 + u * Real.cos k)⁻¹) := by
    refine Continuous.inv₀ (f := fun k => 1 + u * Real.cos k) (by fun_prop) fun k => ne_of_gt ?_
    have h1 : |u * Real.cos k| ≤ |u| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one k)
    have h2 : -(u * Real.cos k) < 1 := lt_of_le_of_lt (le_trans (neg_le_abs _) h1) hu
    linarith
  rw [hsplit, hsym, ← intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hge : ∫ _k in (0 : ℝ)..(Real.pi / 2), (2 : ℝ) ≤
      ∫ k in (0 : ℝ)..(Real.pi / 2), ((1 - u * Real.cos k)⁻¹ + (1 + u * Real.cos k)⁻¹) := by
    refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      ((hcont.intervalIntegrable _ _).add (hcont2.intervalIntegrable _ _)) fun k _ => ?_
    have hab : |u * Real.cos k| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one k)) hu
    have ha1 : 0 < 1 - u * Real.cos k := by linarith [(abs_lt.mp hab).2]
    have ha2 : 0 < 1 + u * Real.cos k := by linarith [(abs_lt.mp hab).1]
    have hsq : 0 ≤ (u * Real.cos k) ^ 2 := sq_nonneg _
    have hcomb : (1 - u * Real.cos k)⁻¹ + (1 + u * Real.cos k)⁻¹ =
        2 / (1 - (u * Real.cos k) ^ 2) := by
      have hden : 1 - (u * Real.cos k) ^ 2 ≠ 0 := by nlinarith
      rw [inv_add_inv ha1.ne' ha2.ne', div_eq_div_iff (mul_ne_zero ha1.ne' ha2.ne') hden]
      ring
    rw [hcomb, le_div_iff₀ (by nlinarith)]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hge
  linarith

private lemma pochhammer_one (n : ℕ) : (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ]
    push_cast; ring

private lemma pochhammer_quarter_bounds (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (1 / 4 : ℝ) ∧
    (ascPochhammer ℝ n).eval (1 / 4 : ℝ) ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.factorial_succ]
    push_cast
    constructor
    · exact mul_pos ih.1 (by positivity)
    · have h1 : (1 / 4 : ℝ) + k ≤ (k : ℝ) + 1 := by linarith
      calc (ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (1 / 4 + k)
          ≤ (k.factorial : ℝ) * ((k : ℝ) + 1) := mul_le_mul ih.2 h1 (by positivity) (by positivity)
        _ = ((k : ℝ) + 1) * (k.factorial : ℝ) := by ring

private lemma pochhammer_neg_quarter_bounds (n : ℕ) (hn : 1 ≤ n) :
    -((1 / 4 : ℝ) * (n.factorial : ℝ)) ≤ (ascPochhammer ℝ n).eval (-1 / 4 : ℝ) ∧
    (ascPochhammer ℝ n).eval (-1 / 4 : ℝ) < 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [ascPochhammer_one]
      norm_num
    | succ m =>
      have ⟨hlo, hhi⟩ := ih (Nat.succ_pos m)
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Nat.factorial_succ]
      push_cast
      have hpos : (0 : ℝ) < -1 / 4 + ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle : -1 / 4 + ((m : ℝ) + 1) ≤ (m : ℝ) + 1 + 1 := by linarith
      constructor
      · nlinarith [Nat.factorial_pos (m + 1)]
      · exact mul_neg_of_neg_of_pos hhi hpos

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have h1 := h (1 / 2 : ℝ) (by norm_num)
  have hlhs : 1 ≤ (1 / Real.pi ^ 3) *
      ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, ∫ k₃ in (0 : ℝ)..Real.pi,
        (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹ := by
    have hden_pos : ∀ k₁ k₂ k₃ : ℝ, 0 < 1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃) := by
      intro k₁ k₂ k₃
      have h1 : |Real.cos k₁ * Real.cos k₂ * Real.cos k₃| ≤ 1 := by
        rw [abs_mul, abs_mul]
        calc |Real.cos k₁| * |Real.cos k₂| * |Real.cos k₃|
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              (abs_nonneg _) zero_le_one) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have h2 := (abs_le.mp h1).2
      linarith
    have hinner : ∀ k₁ k₂ : ℝ, Real.pi ≤
        ∫ k₃ in (0 : ℝ)..Real.pi, (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹ := by
      intro k₁ k₂
      have hu : |(1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂)| < 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h12 : |Real.cos k₁| * |Real.cos k₂| ≤ 1 := by
          calc |Real.cos k₁| * |Real.cos k₂| ≤ 1 * 1 :=
                mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := by norm_num
        linarith
      have := inv_cos_integral_ge_pi hu
      simpa [mul_assoc] using this
    have hmid_cont : ∀ k₁ : ℝ, Continuous (fun k₂ =>
        ∫ k₃ in (0 : ℝ)..Real.pi, (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹) := by
      intro k₁
      have hcur : Continuous (fun q : ℝ × ℝ =>
          (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos q.1 * Real.cos q.2))⁻¹) :=
        Continuous.inv₀ (f := fun q : ℝ × ℝ =>
          1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos q.1 * Real.cos q.2)) (by fun_prop)
          fun q => (hden_pos k₁ q.1 q.2).ne'
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun k₂ k₃ => (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹) hcur 0 Real.pi
    have hmid : ∀ k₁ : ℝ, Real.pi ^ 2 ≤
        ∫ k₂ in (0 : ℝ)..Real.pi, ∫ k₃ in (0 : ℝ)..Real.pi,
          (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹ := by
      intro k₁
      have hle := intervalIntegral.integral_mono_on Real.pi_pos.le (intervalIntegrable_const (μ := volume))
        ((hmid_cont k₁).intervalIntegrable (μ := volume) 0 Real.pi) (fun k₂ _ => hinner k₁ k₂)
      simpa [intervalIntegral.integral_const, sq] using hle
    have hout_cont : Continuous (fun k₁ => ∫ k₂ in (0 : ℝ)..Real.pi,
        ∫ k₃ in (0 : ℝ)..Real.pi, (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹) := by
      have hcur : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          (1 - (1 / 2 : ℝ) * (Real.cos q.1.1 * Real.cos q.1.2 * Real.cos q.2))⁻¹) :=
        Continuous.inv₀ (f := fun q : (ℝ × ℝ) × ℝ =>
          1 - (1 / 2 : ℝ) * (Real.cos q.1.1 * Real.cos q.1.2 * Real.cos q.2)) (by fun_prop)
          fun q => (hden_pos q.1.1 q.1.2 q.2).ne'
      have h2d : Continuous (fun p : ℝ × ℝ =>
          ∫ k₃ in (0 : ℝ)..Real.pi, (1 - (1 / 2 : ℝ) * (Real.cos p.1 * Real.cos p.2 * Real.cos k₃))⁻¹) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) (k₃ : ℝ) => (1 - (1 / 2 : ℝ) * (Real.cos p.1 * Real.cos p.2 * Real.cos k₃))⁻¹)
          hcur 0 Real.pi
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun k₁ k₂ => ∫ k₃ in (0 : ℝ)..Real.pi, (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹)
        h2d 0 Real.pi
    have hout : Real.pi ^ 3 ≤ ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi,
        ∫ k₃ in (0 : ℝ)..Real.pi, (1 - (1 / 2 : ℝ) * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹ := by
      have hle := intervalIntegral.integral_mono_on Real.pi_pos.le (intervalIntegrable_const (μ := volume))
        (hout_cont.intervalIntegrable (μ := volume) 0 Real.pi) (fun k₁ _ => hmid k₁)
      simpa [intervalIntegral.integral_const, pow_succ, mul_comm] using hle
    have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpi3, one_mul]
    exact hout
  let a : ℕ → ℝ := fun n =>
    ((ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 4 : ℝ)) /
      ((ascPochhammer ℝ n).eval (1 : ℝ) * (n.factorial : ℝ)) * ((1 / 2 : ℝ) ^ 2) ^ n
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = -1 / 64 := by simp [a]; norm_num
  have ha_bounds : ∀ n : ℕ, 1 ≤ n → -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n ≤ a n ∧ a n ≤ 0 := by
    intro n hn
    dsimp [a]
    rw [pochhammer_one n, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    have ⟨hp1, hp2⟩ := pochhammer_quarter_bounds n
    have ⟨hn1, hn2⟩ := pochhammer_neg_quarter_bounds n hn
    have hden : 0 < (n.factorial : ℝ) * (n.factorial : ℝ) := by positivity
    constructor
    · have hnum : -((1 / 4 : ℝ) * ((n.factorial : ℝ) * (n.factorial : ℝ))) ≤
          (ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 4 : ℝ) := by
        have : -((ascPochhammer ℝ n).eval (1 / 4 : ℝ) * ((1 / 4 : ℝ) * (n.factorial : ℝ))) ≤
            (ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 4 : ℝ) := by
          nlinarith
        nlinarith
      have hdiv : -(1 / 4 : ℝ) ≤
          (ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 4 : ℝ) /
            ((n.factorial : ℝ) * (n.factorial : ℝ)) := by
        rw [le_div_iff₀ hden]; linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp1.le hn2.le) hden.le)
        (pow_nonneg (by norm_num) n)
  have hsum_geom : Summable (fun n : ℕ => (2 : ℝ) * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_a : Summable a := by
    refine Summable.of_norm_bounded (g := fun n => (2 : ℝ) * (1 / 4 : ℝ) ^ n) hsum_geom fun n => ?_
    cases n with
    | zero => rw [ha0]; norm_num
    | succ k =>
      have ⟨hlo, hhi⟩ := ha_bounds (k + 1) (Nat.succ_pos k)
      rw [Real.norm_eq_abs, abs_of_nonpos hhi]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (k + 1)]
  have htsum_hi : ∑' n, a n ≤ 63 / 64 := by
    have hsplit : ∑' n, a n = a 0 + a 1 + ∑' n, a (n + 2) := by
      have hs1 := hsum_a.tsum_eq_zero_add
      have hs2 := (hsum_a.comp_injective (add_left_injective 1)).tsum_eq_zero_add
      dsimp only [Function.comp_apply] at hs2
      rw [hs1, hs2]
      ring
    have htail : ∑' n, a (n + 2) ≤ 0 :=
      tsum_nonpos fun n => (ha_bounds (n + 2) (by omega)).2
    linarith [ha0, ha1]
  have htsum_lo : 0 ≤ ∑' n, a n := by
    have hsplit : ∑' n, a n = a 0 + ∑' n, a (n + 1) := hsum_a.tsum_eq_zero_add
    have hsum_tail : Summable (fun n => a (n + 1)) := hsum_a.comp_injective (add_left_injective 1)
    have hsum_bd : Summable (fun n => -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _
    have htail_ge : ∑' n, (-(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) ≤ ∑' n, a (n + 1) :=
      hsum_bd.tsum_le_tsum (fun n => (ha_bounds (n + 1) (by omega)).1) hsum_tail
    have hgeom : ∑' n : ℕ, (-(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) = -1 / 12 := by
      have : (fun n : ℕ => -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) =
          fun n => -(1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n := by
        funext n; rw [pow_succ]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith [ha0]
  have hrhs_lt : (∑' n, a n) ^ 2 < 1 := by nlinarith
  change _ = (∑' n, a n) ^ 2 at h1
  linarith

private lemma sin_abs_rpow_integrable_and_bound :
    IntervalIntegrable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ)) volume (-Real.pi) Real.pi ∧
    ∫ x in (-Real.pi)..Real.pi, |Real.sin x| ^ (-2 / 3 : ℝ) ≤
      4 * Real.pi * (2 : ℝ) ^ (1 / 3 : ℝ) := by
  have hpi4 : 0 < Real.pi / 4 := by positivity
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsin_ge_lin : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      (Real.sin (Real.pi / 4) / (Real.pi / 4)) * x ≤ Real.sin x := by
    have hgx : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4), t * Real.cos t - Real.sin t ≤ 0 := by
      have hganti : AntitoneOn (fun t : ℝ => t * Real.cos t - Real.sin t) (Set.Icc 0 (Real.pi / 4)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 4)) (by fun_prop) (by fun_prop) ?_
        intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun t : ℝ => t * Real.cos t - Real.sin t) (-t * Real.sin t) t := by
          have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
          have h2 := Real.hasDerivAt_sin t
          have h3 := h1.sub h2
          change HasDerivAt (fun t : ℝ => t * Real.cos t - Real.sin t) _ t at h3
          convert h3 using 1
          simp only [id]; ring
        rw [hd.deriv]
        have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
        nlinarith [ht.1]
      intro t ht
      have hle := hganti ⟨le_rfl, hpi4.le⟩ ht ht.1
      simpa [Real.sin_zero] using hle
    have hqanti : AntitoneOn (fun t : ℝ => Real.sin t / t) (Set.Ioc 0 (Real.pi / 4)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 4)) ?_ ?_ ?_
      · exact Real.continuous_sin.continuousOn.div continuousOn_id fun t ht => ht.1.ne'
      · intro t ht
        have ht' : t ∈ Set.Ioc 0 (Real.pi / 4) := interior_subset ht
        exact ((Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht'.1.ne').differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioc 0 (Real.pi / 4) := interior_subset ht
        have hd : HasDerivAt (fun t : ℝ => Real.sin t / t) ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
          (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht'.1.ne'
        rw [hd.deriv]
        have hnum : Real.cos t * t - Real.sin t * 1 ≤ 0 := by
          linarith [hgx t ⟨ht'.1.le, ht'.2⟩]
        exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp
    · have hle := hqanti ⟨hxpos, hx.2⟩ ⟨hpi4, le_rfl⟩ hx.2
      exact (le_div_iff₀ hxpos).mp hle
  have h1_dom : IntervalIntegrable (fun x : ℝ =>
      (Real.sin (Real.pi / 4) / (Real.pi / 4)) ^ (-2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ)) volume 0 (Real.pi / 4) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have h1_meas : AEStronglyMeasurable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ))
      (volume.restrict (Set.uIoc 0 (Real.pi / 4))) :=
    (Real.continuous_sin.abs.measurable.pow_const (-2 / 3 : ℝ)).aestronglyMeasurable
  have h1_int : IntervalIntegrable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ)) volume 0 (Real.pi / 4) := by
    refine h1_dom.mono_fun' h1_meas ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hx
    rw [Set.uIoc_of_le hpi4.le] at hx
    have hsp : 0 < Real.sin (Real.pi / 4) := by rw [hsin_pi4]; positivity
    have hlinp : 0 < (Real.sin (Real.pi / 4) / (Real.pi / 4)) * x := mul_pos (div_pos hsp hpi4) hx.1
    have hle := hsin_ge_lin x ⟨hx.1.le, hx.2⟩
    have hsinp : 0 < Real.sin x := lt_of_lt_of_le hlinp hle
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos hsinp,
      ← Real.mul_rpow (div_pos hsp hpi4).le hx.1.le]
    exact Real.rpow_le_rpow_of_nonpos hlinp hle (by norm_num)
  have h1_val : ∫ x in (0 : ℝ)..(Real.pi / 4), |Real.sin x| ^ (-2 / 3 : ℝ) ≤
      (3 * Real.pi / 4) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have hsp : 0 < Real.sin (Real.pi / 4) := by rw [hsin_pi4]; positivity
    have hle : ∫ x in (0 : ℝ)..(Real.pi / 4), |Real.sin x| ^ (-2 / 3 : ℝ) ≤
        ∫ x in (0 : ℝ)..(Real.pi / 4),
          (Real.sin (Real.pi / 4) / (Real.pi / 4)) ^ (-2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict hpi4.le h1_int h1_dom ?_
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with x hx0 hx
      have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hlinp : 0 < (Real.sin (Real.pi / 4) / (Real.pi / 4)) * x := mul_pos (div_pos hsp hpi4) hxpos
      have hle := hsin_ge_lin x ⟨hxpos.le, hx.2⟩
      rw [abs_of_pos (lt_of_lt_of_le hlinp hle), ← Real.mul_rpow (div_pos hsp hpi4).le hxpos.le]
      exact Real.rpow_le_rpow_of_nonpos hlinp hle (by norm_num)
    have hcomp : ∫ x in (0 : ℝ)..(Real.pi / 4),
        (Real.sin (Real.pi / 4) / (Real.pi / 4)) ^ (-2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) =
        (3 * Real.pi / 4) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      rw [show (-2 / 3 : ℝ) + 1 = 1 / 3 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
        Real.div_rpow hsp.le hpi4.le]
      have hsq2 : (Real.sin (Real.pi / 4)) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [hsin_pi4, Real.sqrt_eq_rpow]
        have : (2 : ℝ) ^ (1 / 2 : ℝ) / 2 = (2 : ℝ) ^ (-1 / 2 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; norm_num
        rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; norm_num
      rw [hsq2]
      have hpi4_pow : ((Real.pi / 4) ^ (-2 / 3 : ℝ))⁻¹ * (Real.pi / 4) ^ (1 / 3 : ℝ) = Real.pi / 4 := by
        rw [← Real.rpow_neg hpi4.le, ← Real.rpow_add hpi4]
        norm_num
      calc (2 : ℝ) ^ (1 / 3 : ℝ) / (Real.pi / 4) ^ (-2 / 3 : ℝ) * ((Real.pi / 4) ^ (1 / 3 : ℝ) / (1 / 3))
          = 3 * (((Real.pi / 4) ^ (-2 / 3 : ℝ))⁻¹ * (Real.pi / 4) ^ (1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ) := by ring
        _ = 3 * (Real.pi / 4) * (2 : ℝ) ^ (1 / 3 : ℝ) := by rw [hpi4_pow]
        _ = (3 * Real.pi / 4) * (2 : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith
  have h2_int : IntervalIntegrable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ)) volume (Real.pi / 4) (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const (Real.continuous_sin.abs.continuousOn) fun x hx => Or.inl ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact (abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos])
      (by linarith [hx.2, Real.pi_pos])).ne').ne'
  have h2_val : ∫ x in (Real.pi / 4)..(Real.pi / 2), |Real.sin x| ^ (-2 / 3 : ℝ) ≤
      (Real.pi / 4) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have hsp : 0 < Real.sin (Real.pi / 4) := by rw [hsin_pi4]; positivity
    have hsq2 : (Real.sin (Real.pi / 4)) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [hsin_pi4, Real.sqrt_eq_rpow]
      have : (2 : ℝ) ^ (1 / 2 : ℝ) / 2 = (2 : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; norm_num
      rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; norm_num
    have hle : ∫ x in (Real.pi / 4)..(Real.pi / 2), |Real.sin x| ^ (-2 / 3 : ℝ) ≤
        ∫ _x in (Real.pi / 4)..(Real.pi / 2), (2 : ℝ) ^ (1 / 3 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) h2_int intervalIntegrable_const fun x hx => ?_
      have hge : Real.sin (Real.pi / 4) ≤ Real.sin x :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx.2 hx.1
      rw [abs_of_pos (lt_of_lt_of_le hsp hge), ← hsq2]
      exact Real.rpow_le_rpow_of_nonpos hsp hge (by norm_num)
    simpa [intervalIntegral.integral_const, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] using hle
  have hq_int : IntervalIntegrable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ)) volume 0 (Real.pi / 2) :=
    h1_int.trans h2_int
  have hq_val : ∫ x in (0 : ℝ)..(Real.pi / 2), |Real.sin x| ^ (-2 / 3 : ℝ) ≤
      Real.pi * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int]
    linarith
  have hpi_int_r : IntervalIntegrable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ)) volume (Real.pi / 2) Real.pi := by
    have h := hq_int.comp_sub_left Real.pi
    simpa [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] using h.symm
  have hpi_int : IntervalIntegrable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ)) volume 0 Real.pi :=
    hq_int.trans hpi_int_r
  have hneg_int : IntervalIntegrable (fun x : ℝ => |Real.sin x| ^ (-2 / 3 : ℝ)) volume (-Real.pi) 0 := by
    have h := hpi_int.comp_sub_left 0
    simpa [zero_sub, Real.sin_neg, abs_neg] using h.symm
  have hfull_int := hneg_int.trans hpi_int
  refine ⟨hfull_int, ?_⟩
  have hsym1 : ∫ x in (Real.pi / 2)..Real.pi, |Real.sin x| ^ (-2 / 3 : ℝ) =
      ∫ x in (0 : ℝ)..(Real.pi / 2), |Real.sin x| ^ (-2 / 3 : ℝ) := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => |Real.sin x| ^ (-2 / 3 : ℝ)) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    simpa [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] using h.symm
  have hsym2 : ∫ x in (-Real.pi)..0, |Real.sin x| ^ (-2 / 3 : ℝ) =
      ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| ^ (-2 / 3 : ℝ) := by
    have h := intervalIntegral.integral_comp_neg (fun x => |Real.sin x| ^ (-2 / 3 : ℝ))
      (a := (0 : ℝ)) (b := Real.pi)
    simpa [Real.sin_neg, abs_neg] using h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg_int hpi_int, hsym2,
    ← intervalIntegral.integral_add_adjacent_intervals hq_int hpi_int_r, hsym1]
  linarith

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a * b * c) ^ (1 / 3 : ℝ) ≤ (a + b + c) / 3 := by
  set x := a ^ (1 / 3 : ℝ)
  set y := b ^ (1 / 3 : ℝ)
  set z := c ^ (1 / 3 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hy : 0 ≤ y := Real.rpow_nonneg hb _
  have hz : 0 ≤ z := Real.rpow_nonneg hc _
  have hx3 : x ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hy3 : y ^ 3 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hz3 : z ^ 3 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  have hxyz : (a * b * c) ^ (1 / 3 : ℝ) = x * y * z := by
    rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]
  rw [hxyz, ← hx3, ← hy3, ← hz3]
  have hident : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by ring
  have hnn : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
  linarith

private lemma ae_sin_ne_zero : ∀ᵐ x ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)), Real.sin x ≠ 0 := by
  have hsub : {x : ℝ | Real.sin x = 0} ∩ Set.Icc (-Real.pi) Real.pi ⊆ {-Real.pi, 0, Real.pi} := by
    intro x ⟨hsin, hx⟩
    change Real.sin x = 0 at hsin
    rw [Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    have h1 : (-1 : ℝ) ≤ k := by nlinarith [hx.1, Real.pi_pos]
    have h2 : (k : ℝ) ≤ 1 := by nlinarith [hx.2, Real.pi_pos]
    have hk1 : -1 ≤ k := by exact_mod_cast h1
    have hk2 : k ≤ 1 := by exact_mod_cast h2
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; simp at hk; exact hk.symm
    · right; left; simp at hk; exact hk.symm
    · right; right; simp at hk; exact hk.symm
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hmeas0 : volume ({-Real.pi, 0, Real.pi} : Set ℝ) = 0 :=
    Set.Finite.measure_zero (by simp) volume
  have hnull : volume ({x : ℝ | Real.sin x = 0} ∩ Set.Icc (-Real.pi) Real.pi) = 0 :=
    measure_mono_null hsub hmeas0
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  change ¬ (x ∈ Set.Icc (-Real.pi) Real.pi → Real.sin x ≠ 0) at hx
  push Not at hx
  exact ⟨hx.2, hx.1⟩

private lemma ae_sin_ne_zero_Ioc : ∀ᵐ x ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), Real.sin x ≠ 0 :=
  ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self ae_sin_ne_zero

private lemma bcc_integrand_bound (k₁ k₂ k₃ : ℝ)
    (h1 : Real.sin k₁ ≠ 0) (h2 : Real.sin k₂ ≠ 0) (h3 : Real.sin k₃ ≠ 0) :
    (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ ≤
      2 * |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) * |Real.sin k₃| ^ (-2 / 3 : ℝ) := by
  have hc1 : |Real.cos k₁| ≤ 1 := Real.abs_cos_le_one k₁
  have hc2 : |Real.cos k₂| ≤ 1 := Real.abs_cos_le_one k₂
  have hc3 : |Real.cos k₃| ≤ 1 := Real.abs_cos_le_one k₃
  have hprod : Real.cos k₁ * Real.cos k₂ * Real.cos k₃ ≤
      (|Real.cos k₁| ^ 2 + |Real.cos k₂| ^ 2 + |Real.cos k₃| ^ 2) / 3 := by
    have hle1 : Real.cos k₁ * Real.cos k₂ * Real.cos k₃ ≤ |Real.cos k₁| * |Real.cos k₂| * |Real.cos k₃| := by
      calc Real.cos k₁ * Real.cos k₂ * Real.cos k₃
          ≤ |Real.cos k₁ * Real.cos k₂ * Real.cos k₃| := le_abs_self _
        _ = |Real.cos k₁| * |Real.cos k₂| * |Real.cos k₃| := by rw [abs_mul, abs_mul]
    have hle2 : (|Real.cos k₁| * |Real.cos k₂| * |Real.cos k₃|) ≤
        (|Real.cos k₁| ^ 3 + |Real.cos k₂| ^ 3 + |Real.cos k₃| ^ 3) / 3 := by
      have ha := am_gm_three (pow_nonneg (abs_nonneg (Real.cos k₁)) 3)
        (pow_nonneg (abs_nonneg (Real.cos k₂)) 3) (pow_nonneg (abs_nonneg (Real.cos k₃)) 3)
      have hlhs : ((|Real.cos k₁| ^ 3 * |Real.cos k₂| ^ 3 * |Real.cos k₃| ^ 3) ^ (1 / 3 : ℝ)) =
          |Real.cos k₁| * |Real.cos k₂| * |Real.cos k₃| := by
        rw [show |Real.cos k₁| ^ 3 * |Real.cos k₂| ^ 3 * |Real.cos k₃| ^ 3 =
            (|Real.cos k₁| * |Real.cos k₂| * |Real.cos k₃|) ^ (3 : ℕ) by ring,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hle3 : |Real.cos k₁| ^ 3 ≤ |Real.cos k₁| ^ 2 := by nlinarith [abs_nonneg (Real.cos k₁)]
    have hle4 : |Real.cos k₂| ^ 3 ≤ |Real.cos k₂| ^ 2 := by nlinarith [abs_nonneg (Real.cos k₂)]
    have hle5 : |Real.cos k₃| ^ 3 ≤ |Real.cos k₃| ^ 2 := by nlinarith [abs_nonneg (Real.cos k₃)]
    linarith
  have hden_ge : (Real.sin k₁ ^ 2 + Real.sin k₂ ^ 2 + Real.sin k₃ ^ 2) / 3 ≤
      1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃ := by
    have s1 := Real.sin_sq_add_cos_sq k₁
    have s2 := Real.sin_sq_add_cos_sq k₂
    have s3 := Real.sin_sq_add_cos_sq k₃
    rw [sq_abs, sq_abs, sq_abs] at hprod
    linarith
  have ham := am_gm_three (sq_nonneg (Real.sin k₁)) (sq_nonneg (Real.sin k₂)) (sq_nonneg (Real.sin k₃))
  have hsp1 : 0 < |Real.sin k₁| := abs_pos.mpr h1
  have hsp2 : 0 < |Real.sin k₂| := abs_pos.mpr h2
  have hsp3 : 0 < |Real.sin k₃| := abs_pos.mpr h3
  have hprod_pos : 0 < |Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ) := by
    positivity
  have hge_prod : |Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ) ≤
      1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃ := by
    have hrew : (Real.sin k₁ ^ 2 * Real.sin k₂ ^ 2 * Real.sin k₃ ^ 2) ^ (1 / 3 : ℝ) =
        |Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ) := by
      rw [← sq_abs (Real.sin k₁), ← sq_abs (Real.sin k₂), ← sq_abs (Real.sin k₃),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    linarith
  have hinv := inv_anti₀ hprod_pos hge_prod
  have hrew2 : (|Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ))⁻¹ =
      |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) * |Real.sin k₃| ^ (-2 / 3 : ℝ) := by
    rw [mul_inv, mul_inv, ← Real.rpow_neg hsp1.le, ← Real.rpow_neg hsp2.le, ← Real.rpow_neg hsp3.le]
    ring_nf
  rw [hrew2] at hinv
  have hnn : 0 ≤ |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) * |Real.sin k₃| ^ (-2 / 3 : ℝ) := by
    positivity
  linarith

private lemma fcc_integrand_bound (k₁ k₂ k₃ : ℝ)
    (h1 : Real.sin k₁ ≠ 0) (h2 : Real.sin k₂ ≠ 0) (h3 : Real.sin k₃ ≠ 0) :
    (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
      Real.cos k₁ * Real.cos k₃))⁻¹ ≤
      |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) * |Real.sin k₃| ^ (-2 / 3 : ℝ) := by
  have hden_ge : (Real.sin k₁ ^ 2 + Real.sin k₂ ^ 2 + Real.sin k₃ ^ 2) / 3 ≤
      1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃) := by
    have s1 := Real.sin_sq_add_cos_sq k₁
    have s2 := Real.sin_sq_add_cos_sq k₂
    have s3 := Real.sin_sq_add_cos_sq k₃
    nlinarith [sq_nonneg (Real.cos k₁ - Real.cos k₂), sq_nonneg (Real.cos k₂ - Real.cos k₃),
      sq_nonneg (Real.cos k₁ - Real.cos k₃)]
  have ham := am_gm_three (sq_nonneg (Real.sin k₁)) (sq_nonneg (Real.sin k₂)) (sq_nonneg (Real.sin k₃))
  have hsp1 : 0 < |Real.sin k₁| := abs_pos.mpr h1
  have hsp2 : 0 < |Real.sin k₂| := abs_pos.mpr h2
  have hsp3 : 0 < |Real.sin k₃| := abs_pos.mpr h3
  have hprod_pos : 0 < |Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ) := by
    positivity
  have hge_prod : |Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ) ≤
      1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃) := by
    have hrew : (Real.sin k₁ ^ 2 * Real.sin k₂ ^ 2 * Real.sin k₃ ^ 2) ^ (1 / 3 : ℝ) =
        |Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ) := by
      rw [← sq_abs (Real.sin k₁), ← sq_abs (Real.sin k₂), ← sq_abs (Real.sin k₃),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    linarith
  have hinv := inv_anti₀ hprod_pos hge_prod
  have hrew2 : (|Real.sin k₁| ^ (2 / 3 : ℝ) * |Real.sin k₂| ^ (2 / 3 : ℝ) * |Real.sin k₃| ^ (2 / 3 : ℝ))⁻¹ =
      |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) * |Real.sin k₃| ^ (-2 / 3 : ℝ) := by
    rw [mul_inv, mul_inv, ← Real.rpow_neg hsp1.le, ← Real.rpow_neg hsp2.le, ← Real.rpow_neg hsp3.le]
    ring_nf
  rwa [hrew2] at hinv

private lemma gamma_quarter_le_four : Real.Gamma (1 / 4 : ℝ) ≤ 4 := by
  have hrel : Real.Gamma (5 / 4 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) := by
    have h := Real.Gamma_add_one (show (1 / 4 : ℝ) ≠ 0 by norm_num)
    rwa [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h
  have h54 : Real.Gamma (5 / 4 : ℝ) ≤ 1 := by
    rw [Real.Gamma_eq_integral (by norm_num)]
    have h1 : Real.Gamma (1 : ℝ) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((1 : ℝ) - 1) :=
      Real.Gamma_eq_integral zero_lt_one
    have h2 : Real.Gamma (2 : ℝ) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) :=
      Real.Gamma_eq_integral zero_lt_two
    have hg2 : Real.Gamma (2 : ℝ) = 1 := by
      have h := Real.Gamma_add_one one_ne_zero
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one, mul_one] at h
      exact h
    have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) volume :=
      integrableOn_exp_neg_Ioi (0 : ℝ)
    have hint2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Set.Ioi 0) volume := by
      have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
      exact h.congr_fun (fun x _ => by dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]) measurableSet_Ioi
    have hint54 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1)) (Set.Ioi 0) volume :=
      Real.GammaIntegral_convergent (s := (5 / 4 : ℝ)) (by norm_num)
    have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1) ≤
        (3 / 4 : ℝ) * Real.exp (-x) + (1 / 4 : ℝ) * (Real.exp (-x) * x) := by
      intro x hx
      have hx0 : 0 < x := hx
      have hy : x ^ (1 / 4 : ℝ) ≤ 3 / 4 + (1 / 4 : ℝ) * x := by
        have h4 : (x ^ (1 / 4 : ℝ)) ^ 4 ≤ (3 / 4 + (1 / 4 : ℝ) * x) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          norm_num
          nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2 - 1)]
        by_contra hlt
        push Not at hlt
        have : (3 / 4 + (1 / 4 : ℝ) * x) ^ 4 < (x ^ (1 / 4 : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
        linarith
      rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]
      nlinarith [Real.exp_pos (-x)]
    have hle := setIntegral_mono_on hint54 ((hint1.const_mul (3 / 4)).add (hint2.const_mul (1 / 4)))
      measurableSet_Ioi hpt
    change ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((5 / 4 : ℝ) - 1) ≤
      ∫ x in Set.Ioi (0 : ℝ), ((3 / 4 : ℝ) * Real.exp (-x) + (1 / 4 : ℝ) * (Real.exp (-x) * x)) at hle
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul] at hle
    have hi1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) = 1 := by
      rw [← Real.Gamma_one, h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp
    have hi2 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x = 1 := by
      rw [← hg2, h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hi1, hi2] at hle
    linarith
  linarith

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hG0 : 0 ≤ Real.Gamma (1 / 4 : ℝ) := Real.Gamma_nonneg_of_nonneg (by norm_num)
  have hG4 : Real.Gamma (1 / 4 : ℝ) ≤ 4 := gamma_quarter_le_four
  have h2pow : (16 : ℝ) ≤ (2 : ℝ) ^ (14 / 3 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hrhs_lt : (1 / ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.pi ^ 4)) * (Real.Gamma (1 / 4 : ℝ)) ^ 4 < 1 := by
    have hden : 16 * 81 < (2 : ℝ) ^ (14 / 3 : ℝ) * Real.pi ^ 4 := by
      have hp4 : (81 : ℝ) < Real.pi ^ 4 := by
        have h4 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num : 4 ≠ 0)
        norm_num at h4; exact h4
      nlinarith
    have hnum : (Real.Gamma (1 / 4 : ℝ)) ^ 4 ≤ 256 := by
      calc (Real.Gamma (1 / 4 : ℝ)) ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ hG0 hG4 4
        _ = 256 := by norm_num
    rw [one_div, inv_mul_eq_div, div_lt_one (by positivity)]
    linarith
  have ⟨hsin_int, hsin_bd⟩ := sin_abs_rpow_integrable_and_bound
  set M := ∫ x in (-Real.pi)..Real.pi, |Real.sin x| ^ (-2 / 3 : ℝ)
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have hinner_ge : ∀ k₁ k₂ : ℝ, Real.sin k₁ ≠ 0 → Real.sin k₂ ≠ 0 →
      2 * Real.pi ≤ ∫ k₃ in (-Real.pi)..Real.pi, (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ := by
    intro k₁ k₂ h1 h2
    have hc1 : |Real.cos k₁| < 1 := by
      have := Real.sin_sq_add_cos_sq k₁
      have hs : 0 < Real.sin k₁ ^ 2 := sq_pos_of_ne_zero h1
      rw [← sq_abs (Real.cos k₁)] at this
      nlinarith [abs_nonneg (Real.cos k₁)]
    have hc2 : |Real.cos k₂| < 1 := by
      have := Real.sin_sq_add_cos_sq k₂
      have hs : 0 < Real.sin k₂ ^ 2 := sq_pos_of_ne_zero h2
      rw [← sq_abs (Real.cos k₂)] at this
      nlinarith [abs_nonneg (Real.cos k₂)]
    have hu : |Real.cos k₁ * Real.cos k₂| < 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.cos k₁), abs_nonneg (Real.cos k₂)]
    have hcont : Continuous (fun k₃ => (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹) := by
      refine Continuous.inv₀ (f := fun k₃ => 1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃) (by fun_prop) fun k₃ => ne_of_gt ?_
      have h3 : |Real.cos k₁ * Real.cos k₂ * Real.cos k₃| < 1 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one k₃)) hu
      linarith [(abs_lt.mp h3).2]
    have hsym : ∫ k₃ in (-Real.pi)..0, (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ =
        ∫ k₃ in (0 : ℝ)..Real.pi, (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ := by
      have h := intervalIntegral.integral_comp_neg (fun k₃ => (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹)
        (a := (0 : ℝ)) (b := Real.pi)
      simpa [Real.cos_neg] using h.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi), hsym]
    linarith [inv_cos_integral_ge_pi hu]
  have hinner_le : ∀ k₁ k₂ : ℝ, Real.sin k₁ ≠ 0 → Real.sin k₂ ≠ 0 →
      ∫ k₃ in (-Real.pi)..Real.pi, (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ ≤
        (2 * M) * |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) := by
    intro k₁ k₂ h1 h2
    have hc1 : |Real.cos k₁| < 1 := by
      have := Real.sin_sq_add_cos_sq k₁
      have hs : 0 < Real.sin k₁ ^ 2 := sq_pos_of_ne_zero h1
      rw [← sq_abs (Real.cos k₁)] at this; nlinarith [abs_nonneg (Real.cos k₁)]
    have hc2 : |Real.cos k₂| < 1 := by
      have := Real.sin_sq_add_cos_sq k₂
      have hs : 0 < Real.sin k₂ ^ 2 := sq_pos_of_ne_zero h2
      rw [← sq_abs (Real.cos k₂)] at this; nlinarith [abs_nonneg (Real.cos k₂)]
    have hu : |Real.cos k₁ * Real.cos k₂| < 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.cos k₁), abs_nonneg (Real.cos k₂)]
    have hcont : Continuous (fun k₃ => (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹) := by
      refine Continuous.inv₀ (f := fun k₃ => 1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃) (by fun_prop) fun k₃ => ne_of_gt ?_
      have h3 : |Real.cos k₁ * Real.cos k₂ * Real.cos k₃| < 1 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one k₃)) hu
      linarith [(abs_lt.mp h3).2]
    have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable (-Real.pi) Real.pi)
      (hsin_int.const_mul (2 * |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ)))
      (ae_sin_ne_zero.mono fun k₃ h3 => bcc_integrand_bound k₁ k₂ k₃ h1 h2 h3)
    rw [intervalIntegral.integral_const_mul] at hle
    change _ ≤ 2 * |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) * M at hle
    linarith
  have hmid_meas : ∀ k₁ : ℝ, AEStronglyMeasurable
      (fun k₂ => ∫ k₃ in (-Real.pi)..Real.pi, (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹)
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    intro k₁
    have h2 : Measurable (fun p : ℝ × ℝ => (1 - Real.cos k₁ * Real.cos p.1 * Real.cos p.2)⁻¹) :=
      (measurable_const.sub ((measurable_const.mul (Real.continuous_cos.measurable.comp measurable_fst)).mul
        (Real.continuous_cos.measurable.comp measurable_snd))).inv
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (-Real.pi) Real.pi))).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun k₂ => by
        dsimp only
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])])
  have hmid_int : ∀ k₁ : ℝ, Real.sin k₁ ≠ 0 →
      IntervalIntegrable (fun k₂ => ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹) volume (-Real.pi) Real.pi := by
    intro k₁ h1
    refine (hsin_int.const_mul (2 * M * |Real.sin k₁| ^ (-2 / 3 : ℝ))).mono_fun' (hmid_meas k₁) ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [ae_sin_ne_zero_Ioc] with k₂ h2
    have hge := hinner_ge k₁ k₂ h1 h2
    have hle := hinner_le k₁ k₂ h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.pi_pos])]
    linarith
  have hmid_ge : ∀ k₁ : ℝ, Real.sin k₁ ≠ 0 →
      (2 * Real.pi) ^ 2 ≤ ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ := by
    intro k₁ h1
    have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      intervalIntegrable_const (hmid_int k₁ h1)
      (ae_sin_ne_zero.mono fun k₂ h2 => hinner_ge k₁ k₂ h1 h2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hmid_le : ∀ k₁ : ℝ, Real.sin k₁ ≠ 0 →
      ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ ≤
        (2 * M * M) * |Real.sin k₁| ^ (-2 / 3 : ℝ) := by
    intro k₁ h1
    have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      (hmid_int k₁ h1) (hsin_int.const_mul (2 * M * |Real.sin k₁| ^ (-2 / 3 : ℝ)))
      (ae_sin_ne_zero.mono fun k₂ h2 => hinner_le k₁ k₂ h1 h2)
    rw [intervalIntegral.integral_const_mul] at hle
    change _ ≤ 2 * M * |Real.sin k₁| ^ (-2 / 3 : ℝ) * M at hle
    linarith
  have hout_meas : AEStronglyMeasurable
      (fun k₁ => ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹)
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    have h3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        (1 - Real.cos p.1.1 * Real.cos p.1.2 * Real.cos p.2)⁻¹) :=
      (measurable_const.sub (((Real.continuous_cos.measurable.comp (measurable_fst.comp measurable_fst)).mul
        (Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_fst))).mul
        (Real.continuous_cos.measurable.comp measurable_snd))).inv
    have h2 : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∫ k₃ in Set.Ioc (-Real.pi) Real.pi, (1 - Real.cos p.1 * Real.cos p.2 * Real.cos k₃)⁻¹) :=
      h3.stronglyMeasurable.integral_prod_right'
    exact (h2.integral_prod_right' (ν := volume.restrict (Set.Ioc (-Real.pi) Real.pi))).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun k₁ => by
        simp only [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)])
  have hout_int : IntervalIntegrable
      (fun k₁ => ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹) volume (-Real.pi) Real.pi := by
    refine (hsin_int.const_mul (2 * M * M)).mono_fun' hout_meas ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [ae_sin_ne_zero_Ioc] with k₁ h1
    have hge := hmid_ge k₁ h1
    have hle := hmid_le k₁ h1
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hge)]
    exact hle
  have hout_ge : (2 * Real.pi) ^ 3 ≤
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ := by
    have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      intervalIntegrable_const hout_int
      (ae_sin_ne_zero.mono fun k₁ h1 => hmid_ge k₁ h1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hlhs_ge : 1 ≤ (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ := by
    have hpos : 0 < (2 * Real.pi) ^ 3 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
    exact hout_ge
  unfold claim_8 at h
  linarith

private lemma exp_neg_ge_taylor3 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  let h : ℝ → ℝ := fun x => Real.exp x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hderiv : ∀ x : ℝ, HasDerivAt h (Real.exp x * (-x ^ 3 / 6)) x := by
    intro x
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        change HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) x at h
        convert h using 1; norm_num
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const (2 : ℝ); convert this using 1; ring
      have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
        have := (hasDerivAt_pow 3 x).div_const (6 : ℝ); convert this using 1; ring
      exact (ha.add hb).sub hc
    convert h1.mul h2 using 1
    ring
  have hanti : AntitoneOn h (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        have hx0 : 0 ≤ x := hx.le
        have : -x ^ 3 / 6 ≤ 0 := by nlinarith [pow_nonneg hx0 3]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos x).le this)
  have hle : h t ≤ h 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [h, Real.exp_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, one_mul] at hle
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t)]
  linarith

private lemma gamma_third_gt : (5 / 2 : ℝ) < Real.Gamma (1 / 3 : ℝ) := by
  rw [Real.Gamma_eq_integral (by norm_num)]
  set b : ℝ := (7 / 6 : ℝ) ^ 3
  have hb : 0 < b := by positivity
  have hint_full : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((1 / 3 : ℝ) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (s := (1 / 3 : ℝ)) (by norm_num)
  have hsub : ∫ x in Set.Ioc 0 b, Real.exp (-x) * x ^ ((1 / 3 : ℝ) - 1) ≤
      ∫ x in Set.Ioi 0, Real.exp (-x) * x ^ ((1 / 3 : ℝ) - 1) := by
    refine setIntegral_mono_set hint_full ?_ (Filter.Eventually.of_forall fun _ hx => Set.Ioc_subset_Ioi_self hx)
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  have hp_int : IntervalIntegrable
      (fun x : ℝ => x ^ (-2 / 3 : ℝ) - x ^ (1 / 3 : ℝ) + (1 / 2 : ℝ) * x ^ (4 / 3 : ℝ) -
        (1 / 6 : ℝ) * x ^ (7 / 3 : ℝ)) volume 0 b :=
    (((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)).sub
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
  have hfg_int : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ ((1 / 3 : ℝ) - 1)) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr (hint_full.mono_set Set.Ioc_subset_Ioi_self)
  have hmono : ∫ x in (0 : ℝ)..b,
        (x ^ (-2 / 3 : ℝ) - x ^ (1 / 3 : ℝ) + (1 / 2 : ℝ) * x ^ (4 / 3 : ℝ) -
          (1 / 6 : ℝ) * x ^ (7 / 3 : ℝ)) ≤
      ∫ x in (0 : ℝ)..b, Real.exp (-x) * x ^ ((1 / 3 : ℝ) - 1) := by
    refine intervalIntegral.integral_mono_ae_restrict hb.le hp_int hfg_int ?_
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with x hx0' hx
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0')
    have h1 : x ^ (-2 / 3 : ℝ) - x ^ (1 / 3 : ℝ) + (1 / 2 : ℝ) * x ^ (4 / 3 : ℝ) -
        (1 / 6 : ℝ) * x ^ (7 / 3 : ℝ) =
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6) * x ^ ((1 / 3 : ℝ) - 1) := by
      have ha : x * x ^ (-2 / 3 : ℝ) = x ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_one_add' hx0.le (by norm_num)]; congr 1; norm_num
      have hb1 : x ^ 2 * x ^ (-2 / 3 : ℝ) = x ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; congr 1; norm_num
      have hc : x ^ 3 * x ^ (-2 / 3 : ℝ) = x ^ (7 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; congr 1; norm_num
      rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]
      linear_combination ha - (1 / 2 : ℝ) * hb1 + (1 / 6 : ℝ) * hc
    rw [h1]
    exact mul_le_mul_of_nonneg_right (exp_neg_ge_taylor3 hx0.le) (Real.rpow_nonneg hx0.le _)
  have hval : ∫ x in (0 : ℝ)..b,
      (x ^ (-2 / 3 : ℝ) - x ^ (1 / 3 : ℝ) + (1 / 2 : ℝ) * x ^ (4 / 3 : ℝ) -
        (1 / 6 : ℝ) * x ^ (7 / 3 : ℝ)) =
      3 * (7 / 6 : ℝ) - (3 / 4 : ℝ) * (7 / 6 : ℝ) ^ 4 +
      (3 / 14 : ℝ) * (7 / 6 : ℝ) ^ 7 - (1 / 20 : ℝ) * (7 / 6 : ℝ) ^ 10 := by
    have i1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b) (r := (-2 / 3 : ℝ)) (by norm_num)
    have i2 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b) (r := (1 / 3 : ℝ)) (by norm_num)
    have i3 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b) (r := (4 / 3 : ℝ)) (by norm_num)
    have i4 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b) (r := (7 / 3 : ℝ)) (by norm_num)
    rw [intervalIntegral.integral_sub ((i1.sub i2).add (i3.const_mul _)) (i4.const_mul _),
      intervalIntegral.integral_add (i1.sub i2) (i3.const_mul _),
      intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
      integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
    have hb_pow : ∀ k : ℕ, b ^ ((k : ℝ) / 3) = (7 / 6 : ℝ) ^ k := by
      intro k
      dsimp [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 6)]
      rw [show ((3 : ℕ) : ℝ) * ((k : ℝ) / 3) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h1 : (-2 / 3 : ℝ) + 1 = (1 : ℕ) / 3 := by norm_num
    have h2 : (1 / 3 : ℝ) + 1 = (4 : ℕ) / 3 := by norm_num
    have h3 : (4 / 3 : ℝ) + 1 = (7 : ℕ) / 3 := by norm_num
    have h4 : (7 / 3 : ℝ) + 1 = (10 : ℕ) / 3 := by norm_num
    rw [h1, h2, h3, h4, hb_pow 1, hb_pow 4, hb_pow 7, hb_pow 10]
    simp only [Nat.cast_one, Nat.cast_ofNat, Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0),
      Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0),
      Real.zero_rpow (by norm_num : (7 : ℝ) / 3 ≠ 0),
      Real.zero_rpow (by norm_num : (10 : ℝ) / 3 ≠ 0)]
    ring
  rw [hval, intervalIntegral.integral_of_le hb.le] at hmono
  have hnum : (5 / 2 : ℝ) < 3 * (7 / 6 : ℝ) - (3 / 4 : ℝ) * (7 / 6 : ℝ) ^ 4 +
      (3 / 14 : ℝ) * (7 / 6 : ℝ) ^ 7 - (1 / 20 : ℝ) * (7 / 6 : ℝ) ^ 10 := by norm_num
  linarith

private lemma fcc_lhs_le_16 :
    (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃))⁻¹ ≤ 16 := by
  have ⟨hsin_int, hsin_bd⟩ := sin_abs_rpow_integrable_and_bound
  set M := ∫ x in (-Real.pi)..Real.pi, |Real.sin x| ^ (-2 / 3 : ℝ)
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have hf_nn : ∀ k₁ k₂ k₃ : ℝ,
      0 ≤ (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃))⁻¹ := by
    intro k₁ k₂ k₃
    apply inv_nonneg.mpr
    have s1 := Real.sin_sq_add_cos_sq k₁
    have s2 := Real.sin_sq_add_cos_sq k₂
    have s3 := Real.sin_sq_add_cos_sq k₃
    nlinarith [sq_nonneg (Real.cos k₁ - Real.cos k₂), sq_nonneg (Real.cos k₂ - Real.cos k₃),
      sq_nonneg (Real.cos k₁ - Real.cos k₃), sq_nonneg (Real.sin k₁), sq_nonneg (Real.sin k₂),
      sq_nonneg (Real.sin k₃)]
  have hinner_le : ∀ k₁ k₂ : ℝ, Real.sin k₁ ≠ 0 → Real.sin k₂ ≠ 0 →
      ∫ k₃ in (-Real.pi)..Real.pi, (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ +
        Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃))⁻¹ ≤
        M * |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) := by
    intro k₁ k₂ h1 h2
    have hcont : Continuous (fun k₃ => (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ +
        Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃))⁻¹) := by
      refine Continuous.inv₀ (f := fun k₃ => 1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ +
        Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) (by fun_prop) fun k₃ => ne_of_gt ?_
      have s1 := Real.sin_sq_add_cos_sq k₁
      have s2 := Real.sin_sq_add_cos_sq k₂
      have s3 := Real.sin_sq_add_cos_sq k₃
      have hs1 : 0 < Real.sin k₁ ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (Real.cos k₁ - Real.cos k₂), sq_nonneg (Real.cos k₂ - Real.cos k₃),
        sq_nonneg (Real.cos k₁ - Real.cos k₃), sq_nonneg (Real.sin k₂), sq_nonneg (Real.sin k₃)]
    have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable (-Real.pi) Real.pi)
      (hsin_int.const_mul (|Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ)))
      (ae_sin_ne_zero.mono fun k₃ h3 => fcc_integrand_bound k₁ k₂ k₃ h1 h2 h3)
    rw [intervalIntegral.integral_const_mul] at hle
    change _ ≤ |Real.sin k₁| ^ (-2 / 3 : ℝ) * |Real.sin k₂| ^ (-2 / 3 : ℝ) * M at hle
    linarith
  have hmid_meas : ∀ k₁ : ℝ, AEStronglyMeasurable
      (fun k₂ => ∫ k₃ in (-Real.pi)..Real.pi, (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ +
        Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃))⁻¹)
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    intro k₁
    have h2 : Measurable (fun p : ℝ × ℝ => (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos p.1 +
        Real.cos p.1 * Real.cos p.2 + Real.cos k₁ * Real.cos p.2))⁻¹) :=
      (measurable_const.sub (measurable_const.mul
        (((measurable_const.mul (Real.continuous_cos.measurable.comp measurable_fst)).add
          ((Real.continuous_cos.measurable.comp measurable_fst).mul
           (Real.continuous_cos.measurable.comp measurable_snd))).add
         (measurable_const.mul (Real.continuous_cos.measurable.comp measurable_snd))))).inv
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (-Real.pi) Real.pi))).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun k₂ => by
        dsimp only
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])])
  have hmid_int : ∀ k₁ : ℝ, Real.sin k₁ ≠ 0 →
      IntervalIntegrable (fun k₂ => ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃))⁻¹) volume (-Real.pi) Real.pi := by
    intro k₁ h1
    refine (hsin_int.const_mul (M * |Real.sin k₁| ^ (-2 / 3 : ℝ))).mono_fun' (hmid_meas k₁) ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [ae_sin_ne_zero_Ioc] with k₂ h2
    have hnn : 0 ≤ ∫ k₃ in (-Real.pi)..Real.pi, (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ +
        Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃))⁻¹ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k₃ _ => hf_nn k₁ k₂ k₃
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hinner_le k₁ k₂ h1 h2
  have hmid_le : ∀ k₁ : ℝ, Real.sin k₁ ≠ 0 →
      ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃))⁻¹ ≤ M ^ 2 * |Real.sin k₁| ^ (-2 / 3 : ℝ) := by
    intro k₁ h1
    have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      (hmid_int k₁ h1) (hsin_int.const_mul (M * |Real.sin k₁| ^ (-2 / 3 : ℝ)))
      (ae_sin_ne_zero.mono fun k₂ h2 => hinner_le k₁ k₂ h1 h2)
    rw [intervalIntegral.integral_const_mul] at hle
    change _ ≤ M * |Real.sin k₁| ^ (-2 / 3 : ℝ) * M at hle
    nlinarith
  have hout_meas : AEStronglyMeasurable
      (fun k₁ => ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃))⁻¹)
      (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    have h3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        (1 - (1 / 3 : ℝ) * (Real.cos p.1.1 * Real.cos p.1.2 + Real.cos p.1.2 * Real.cos p.2 +
          Real.cos p.1.1 * Real.cos p.2))⁻¹) :=
      (measurable_const.sub (measurable_const.mul
        ((((Real.continuous_cos.measurable.comp (measurable_fst.comp measurable_fst)).mul
           (Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_fst))).add
          ((Real.continuous_cos.measurable.comp (measurable_snd.comp measurable_fst)).mul
           (Real.continuous_cos.measurable.comp measurable_snd))).add
         ((Real.continuous_cos.measurable.comp (measurable_fst.comp measurable_fst)).mul
          (Real.continuous_cos.measurable.comp measurable_snd))))).inv
    have h2 : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∫ k₃ in Set.Ioc (-Real.pi) Real.pi, (1 - (1 / 3 : ℝ) * (Real.cos p.1 * Real.cos p.2 +
          Real.cos p.2 * Real.cos k₃ + Real.cos p.1 * Real.cos k₃))⁻¹) :=
      h3.stronglyMeasurable.integral_prod_right'
    exact (h2.integral_prod_right' (ν := volume.restrict (Set.Ioc (-Real.pi) Real.pi))).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun k₁ => by
        simp only [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)])
  have hout_int : IntervalIntegrable
      (fun k₁ => ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃))⁻¹) volume (-Real.pi) Real.pi := by
    refine (hsin_int.const_mul (M ^ 2)).mono_fun' hout_meas ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [ae_sin_ne_zero_Ioc] with k₁ h1
    have hnn : 0 ≤ ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃))⁻¹ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k₂ _ =>
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k₃ _ => hf_nn k₁ k₂ k₃
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hmid_le k₁ h1
  have hout_le : ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃))⁻¹ ≤ M ^ 3 := by
    have hle := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      hout_int (hsin_int.const_mul (M ^ 2))
      (ae_sin_ne_zero.mono fun k₁ h1 => hmid_le k₁ h1)
    rw [intervalIntegral.integral_const_mul] at hle
    change _ ≤ M ^ 2 * M at hle
    nlinarith
  have hM3 : M ^ 3 ≤ 16 * (2 * Real.pi) ^ 3 := by
    have h1 : M ^ 3 ≤ (4 * Real.pi * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hM0 hsin_bd 3
    have h2 : (4 * Real.pi * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 16 * (2 * Real.pi) ^ 3 := by
      have h2c : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      calc (4 * Real.pi * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3
          = 64 * Real.pi ^ 3 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = 64 * Real.pi ^ 3 * 2 := by rw [h2c]
        _ = 16 * (2 * Real.pi) ^ 3 := by ring
    linarith
  have hpos : 0 < (2 * Real.pi) ^ 3 := by positivity
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hpos]
  linarith

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have hlhs := fcc_lhs_le_16
  have hG := gamma_third_gt
  have hpi := Real.pi_lt_d2
  have hG6 : (5 / 2 : ℝ) ^ 6 < (Real.Gamma (1 / 3 : ℝ)) ^ 6 :=
    pow_lt_pow_left₀ hG (by norm_num) (by norm_num)
  have hpi3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
  have hrhs : 16 < (9 / (4 * Real.pi ^ 3)) * (Real.Gamma (1 / 3 : ℝ)) ^ 6 := by
    have hden : 0 < 4 * Real.pi ^ 3 := by positivity
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    nlinarith
  unfold claim_9 at h
  linarith

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have hrew : (fun k₁ => ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - (1 / 4 : ℝ) * (1 + (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃)))⁻¹) =
      fun k₁ => (4 / 3 : ℝ) * (∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃))⁻¹) := by
    funext k₁
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k₂ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k₃ _ => ?_
    have halg : 1 - (1 / 4 : ℝ) * (1 + (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃)) =
        (3 / 4 : ℝ) * (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃)) := by ring
    rw [halg, mul_inv]
    norm_num
  have hdiam_eq : (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 4 : ℝ) * (1 + (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃)))⁻¹ =
      (4 / 3 : ℝ) * ((1 / (2 * Real.pi) ^ 3) *
        ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
          (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
            Real.cos k₁ * Real.cos k₃))⁻¹) := by
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  have hlhs : (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (1 - (1 / 4 : ℝ) * (1 + (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
          Real.cos k₁ * Real.cos k₃)))⁻¹ ≤ 64 / 3 := by
    rw [hdiam_eq]; linarith [fcc_lhs_le_16]
  have hG := gamma_third_gt
  have hpi := Real.pi_lt_d2
  have hG6 : (5 / 2 : ℝ) ^ 6 < (Real.Gamma (1 / 3 : ℝ)) ^ 6 :=
    pow_lt_pow_left₀ hG (by norm_num) (by norm_num)
  have hpi3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
  have hrhs : 64 / 3 < (3 / Real.pi ^ 3) * (Real.Gamma (1 / 3 : ℝ)) ^ 6 := by
    have hden : 0 < Real.pi ^ 3 := by positivity
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    nlinarith
  unfold claim_10 at h
  linarith

-- ============================================================================
-- Proofs of claims 11-17 and refutation of claim 18
-- ============================================================================

private lemma intervalIntegral_finset_sum_aux {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [intervalIntegrable_const]
  | insert i s his ih =>
    have hi := hf i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert his]
    exact ⟨hi.add hs.1, by rw [intervalIntegral.integral_add hi hs.1, hs.2]⟩

private lemma intervalIntegral_finset_sum {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x :=
  (intervalIntegral_finset_sum_aux s f a b hf).2

private lemma two_mul_cos_eq_exp (x : ℝ) :
    (2 * (Real.cos x : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
  simp only [neg_mul, h1]
  ring

private lemma continuous_parametric_intervalIntegral {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α]
    {a b : ℝ} (hab : a ≤ b) {f : α → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {C : ℝ} (hbd : ∀ x t, ‖f x t‖ ≤ C) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact continuous_of_dominated
    (fun x => (hf.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun t => hbd x t)
    (integrable_const C)
    (Filter.Eventually.of_forall fun t => hf.comp (Continuous.prodMk_left t))

private lemma norm_intervalIntegral_le_const {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (hbd : ∀ t, ‖f t‖ ≤ C) :
    ‖∫ t in a..b, f t‖ ≤ (b - a) * C := by
  calc ‖∫ t in a..b, f t‖
      ≤ ∫ t in a..b, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in a..b, C := intervalIntegral.integral_mono_on hab
          (hf.norm.intervalIntegrable a b) (continuous_const.intervalIntegrable a b)
          (fun t _ => hbd t)
    _ = (b - a) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegral_add_of_periodic_2pi {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, f (x + c) = ∫ x in (-Real.pi)..Real.pi, f x := by
  rw [intervalIntegral.integral_comp_add_right]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi)
  have heq1 : -Real.pi + c + 2 * Real.pi = Real.pi + c := by ring
  have heq2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rwa [heq1, heq2] at h1

private lemma intervalIntegral_two_mul_of_periodic_2pi {f : ℝ → ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) :
    ∫ x in (-Real.pi)..Real.pi, f (2 * x) = ∫ x in (-Real.pi)..Real.pi, f x := by
  rw [intervalIntegral.integral_comp_mul_left (f := f) (a := -Real.pi) (b := Real.pi) (c := 2) (by norm_num)]
  have hsplit : ∫ x in (2 * (-Real.pi))..(2 * Real.pi), f x =
      (∫ x in (-2 * Real.pi)..0, f x) + (∫ x in (0 : ℝ)..(2 * Real.pi), f x) := by
    have h1 : 2 * (-Real.pi) = -2 * Real.pi := by ring
    rw [h1]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hp1 : ∫ x in (-2 * Real.pi)..0, f x = ∫ x in (-Real.pi)..Real.pi, f x := by
    have h := hper.intervalIntegral_add_eq (-2 * Real.pi) (-Real.pi)
    have e1 : -2 * Real.pi + 2 * Real.pi = 0 := by ring
    have e2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [e1, e2] at h
  have hp2 : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = ∫ x in (-Real.pi)..Real.pi, f x := by
    have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
    have e1 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    have e2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [e1, e2] at h
  rw [hp1, hp2, smul_eq_mul]
  ring

theorem prove_claim_11 : claim_11 := by
  intro z hz
  let F : ℝ → ℝ → ℝ := fun x y => (1 - (z / 2) * (Real.cos x + Real.cos y))⁻¹
  have hF_pos : ∀ x y, 0 < 1 - (z / 2) * (Real.cos x + Real.cos y) := by
    intro x y
    have hsum : |Real.cos x + Real.cos y| ≤ 2 := by
      calc |Real.cos x + Real.cos y| ≤ |Real.cos x| + |Real.cos y| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one y)
        _ = 2 := by norm_num
    have hmul : |(z / 2) * (Real.cos x + Real.cos y)| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg z, abs_nonneg (Real.cos x + Real.cos y)]
    linarith [(abs_lt.mp hmul).2]
  have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 (2 * p.2 - p.1)) := by
    dsimp only [F]
    apply Continuous.inv₀
    · exact continuous_const.sub (continuous_const.mul
        ((Real.continuous_cos.comp continuous_fst).add
         (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).sub continuous_fst))))
    · intro p; exact (hF_pos p.1 (2 * p.2 - p.1)).ne'
  have hstep1 : ∀ k₁ : ℝ, ∫ k₂ in (-Real.pi)..Real.pi, F k₁ k₂ =
      ∫ v in (-Real.pi)..Real.pi, F k₁ (2 * v - k₁) := by
    intro k₁
    have hper : Function.Periodic (F k₁) (2 * Real.pi) := fun y => by
      dsimp only [F]; rw [Real.cos_add_two_pi]
    have hper_shift : Function.Periodic (fun y => F k₁ (y - k₁)) (2 * Real.pi) := fun y => by
      dsimp only
      have : y + 2 * Real.pi - k₁ = (y - k₁) + 2 * Real.pi := by ring
      rw [this, hper]
    have hcont_shift : Continuous (fun y => F k₁ (y - k₁)) := by
      dsimp only [F]
      apply Continuous.inv₀
      · exact continuous_const.sub (continuous_const.mul
          (continuous_const.add (Real.continuous_cos.comp (continuous_id.sub continuous_const))))
      · intro y; exact (hF_pos k₁ (y - k₁)).ne'
    calc ∫ k₂ in (-Real.pi)..Real.pi, F k₁ k₂
        = ∫ y in (-Real.pi)..Real.pi, F k₁ (y + (-k₁)) :=
            (intervalIntegral_add_of_periodic_2pi hper (-k₁)).symm
      _ = ∫ y in (-Real.pi)..Real.pi, F k₁ (y - k₁) := by
            simp only [sub_eq_add_neg]
      _ = ∫ v in (-Real.pi)..Real.pi, F k₁ (2 * v - k₁) :=
            (intervalIntegral_two_mul_of_periodic_2pi hcont_shift hper_shift).symm
  have hswap : ∫ k₁ in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, F k₁ (2 * v - k₁) =
      ∫ v in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, F k₁ (2 * v - k₁) := by
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp only [intervalIntegral.integral_of_le hle]
    have hint : Integrable (Function.uncurry (fun k₁ v => F k₁ (2 * v - k₁)))
        ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
         (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      have hcompact : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
        isCompact_Icc.prod isCompact_Icc
      have hint_icc : IntegrableOn (fun p : ℝ × ℝ => F p.1 (2 * p.2 - p.1))
          (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) (volume.prod volume) :=
        hF_cont.continuousOn.integrableOn_compact hcompact
      have hsub : Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi ⊆
          Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi :=
        Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
      rw [Measure.prod_restrict]
      exact hint_icc.mono_set hsub
    exact MeasureTheory.integral_integral_swap hint
  have hstep3 : ∀ v : ℝ, ∫ k₁ in (-Real.pi)..Real.pi, F k₁ (2 * v - k₁) =
      ∫ u in (-Real.pi)..Real.pi, (1 - z * (Real.cos v * Real.cos u))⁻¹ := by
    intro v
    have hper : Function.Periodic (fun k₁ => F k₁ (2 * v - k₁)) (2 * Real.pi) := fun k₁ => by
      dsimp only [F]
      have h1 : 2 * v - (k₁ + 2 * Real.pi) = (2 * v - k₁) - 2 * Real.pi := by ring
      rw [h1, Real.cos_add_two_pi, Real.cos_sub_two_pi]
    rw [← intervalIntegral_add_of_periodic_2pi hper v]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [F]
    have h1 : 2 * v - (u + v) = v - u := by ring
    have h2 : u + v = v + u := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring_nf
  calc ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, F k₁ k₂
      = ∫ k₁ in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, F k₁ (2 * v - k₁) := by
          refine intervalIntegral.integral_congr fun k₁ _ => hstep1 k₁
    _ = ∫ v in (-Real.pi)..Real.pi, ∫ k₁ in (-Real.pi)..Real.pi, F k₁ (2 * v - k₁) := hswap
    _ = ∫ v in (-Real.pi)..Real.pi, ∫ u in (-Real.pi)..Real.pi,
          (1 - z * (Real.cos v * Real.cos u))⁻¹ := by
          refine intervalIntegral.integral_congr fun v _ => hstep3 v

theorem prove_claim_12 : claim_12 := by
  intro z hz
  apply congrArg ((1 / (2 * Real.pi) ^ 2) * ·)
  let G : ℝ → ℝ → ℝ := fun x y =>
    (1 - (z ^ 2 / 3) * (1 + (2 / 3 : ℝ) * (Real.cos x + Real.cos y + Real.cos (x + y))))⁻¹
  have hG_pos : ∀ x y, 0 < 1 - (z ^ 2 / 3) * (1 + (2 / 3 : ℝ) * (Real.cos x + Real.cos y + Real.cos (x + y))) := by
    intro x y
    have hsq : 0 ≤ (1 + Real.cos x + Real.cos y) ^ 2 + (Real.sin x - Real.sin y) ^ 2 := by positivity
    have hident : (1 + Real.cos x + Real.cos y) ^ 2 + (Real.sin x - Real.sin y) ^ 2 =
        3 + 2 * (Real.cos x + Real.cos y + Real.cos (x + y)) := by
      have hscx := Real.sin_sq_add_cos_sq x
      have hscy := Real.sin_sq_add_cos_sq y
      rw [Real.cos_add]; nlinarith
    have hle9 : 3 + 2 * (Real.cos x + Real.cos y + Real.cos (x + y)) ≤ 9 := by
      linarith [Real.cos_le_one x, Real.cos_le_one y, Real.cos_le_one (x + y)]
    have hz2 : z ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    have hz2_nn : 0 ≤ z ^ 2 := sq_nonneg z
    nlinarith
  have hG_cont : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
    dsimp only [G]
    apply Continuous.inv₀
    · exact continuous_const.sub (continuous_const.mul (continuous_const.add (continuous_const.mul
        (((Real.continuous_cos.comp continuous_fst).add (Real.continuous_cos.comp continuous_snd)).add
         (Real.continuous_cos.comp (continuous_fst.add continuous_snd))))))
    · intro p; exact (hG_pos p.1 p.2).ne'
  have houter_cont : Continuous (fun x => ∫ y in (-Real.pi)..Real.pi, G x y) := by
    have hz2 : z ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    exact continuous_parametric_intervalIntegral (by linarith [Real.pi_pos]) hG_cont
      (C := (1 - z ^ 2)⁻¹) fun x y => by
        have hp := hG_pos x y
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
        have hle9 : 3 + 2 * (Real.cos x + Real.cos y + Real.cos (x + y)) ≤ 9 := by
          linarith [Real.cos_le_one x, Real.cos_le_one y, Real.cos_le_one (x + y)]
        have hden : 1 - z ^ 2 ≤ 1 - (z ^ 2 / 3) * (1 + (2 / 3 : ℝ) * (Real.cos x + Real.cos y + Real.cos (x + y))) := by
          nlinarith [sq_nonneg z]
        exact inv_anti₀ (by linarith) hden
  have houter_per : Function.Periodic (fun x => ∫ y in (-Real.pi)..Real.pi, G x y) (2 * Real.pi) := by
    intro x
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [G]
    have h1 : x + 2 * Real.pi + y = (x + y) + 2 * Real.pi := by ring
    rw [h1, Real.cos_add_two_pi, Real.cos_add_two_pi]
  change ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, G k₁ k₂ = _
  rw [← intervalIntegral_two_mul_of_periodic_2pi houter_cont houter_per]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hinner_per : Function.Periodic (G (2 * u)) (2 * Real.pi) := fun y => by
    dsimp only [G]
    have h1 : 2 * u + (y + 2 * Real.pi) = (2 * u + y) + 2 * Real.pi := by ring
    rw [h1, Real.cos_add_two_pi, Real.cos_add_two_pi]
  rw [← intervalIntegral_add_of_periodic_2pi hinner_per (-u)]
  refine intervalIntegral.integral_congr fun v _ => ?_
  dsimp only [G]
  have h1 : 2 * u + (v + -u) = u + v := by ring
  have h2 : v + -u = v - u := by ring
  rw [h1, h2, Real.cos_two_mul, Real.cos_add, Real.cos_sub]
  apply congrArg Inv.inv; ring

private lemma fourier_ortho (m : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) =
    if m = 0 then 1 else 0 := by
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ite_true, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hsub]
    push_cast
    field_simp [hpi_ne]
  · simp only [if_neg hm]
    have hmI : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => (m : ℂ) * Complex.I * (t : ℂ)) ((m : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * Complex.I)
      have hexp := hlin.cexp.div_const ((m : ℂ) * Complex.I)
      convert hexp using 1
      field_simp [hmI]
    have hcont : Continuous (fun θ : ℝ => Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have heq : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : (m : ℂ) * Complex.I * (Real.pi : ℂ) =
          (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [F, heq, sub_self, mul_zero]

private lemma cos_pow_avg (m : ℕ) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (2 * Real.cos θ) ^ m =
    if Even m then ((m.choose (m / 2) : ℕ) : ℝ) else 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  have hfun : ∀ θ : ℝ, (((2 * Real.cos θ) ^ m : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * Complex.exp (((2 * (r : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
    intro θ
    have h2c : ((2 * Real.cos θ : ℝ) : ℂ) =
        Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact two_mul_cos_eq_exp θ
    rw [Complex.ofReal_pow, h2c, add_pow]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [mul_comm _ (m.choose r : ℂ)]
    congr 2
    rw [Nat.cast_sub (Nat.le_of_lt_succ hr)]
    push_cast
    ring
  simp_rw [hfun]
  rw [intervalIntegral_finset_sum (fun r _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          (m.choose r : ℂ) * Complex.exp (((2 * (r : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
      if 2 * r = m then (m.choose r : ℂ) else 0 := by
    intro r _
    rw [intervalIntegral.integral_const_mul]
    have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; rfl
    rw [hcast, mul_left_comm, fourier_ortho (2 * (r : ℤ) - (m : ℤ))]
    by_cases h2r : 2 * r = m
    · have hz : (2 * (r : ℤ) - (m : ℤ)) = 0 := by omega
      simp [hz, h2r]
    · have hz : (2 * (r : ℤ) - (m : ℤ)) ≠ 0 := by omega
      simp [hz, h2r]
  rw [Finset.sum_congr rfl hterm]
  by_cases hev : Even m
  · obtain ⟨k, hk⟩ := hev
    have hmk : m / 2 = k := by omega
    rw [if_pos ⟨k, hk⟩, hmk]
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp [show 2 * k = m by omega]
    · intro r _ hrk
      rw [if_neg (by omega)]
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg hev]
    simp only [Complex.ofReal_zero]
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg]
    intro h2r
    exact hev ⟨r, by omega⟩

theorem prove_claim_15 : claim_15 := by
  intro n
  have h1 : ∀ k₁ k₂ k₃ : ℝ,
      (8 * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃)) ^ (2 * n) =
      (2 * Real.cos k₁) ^ (2 * n) * ((2 * Real.cos k₂) ^ (2 * n) * (2 * Real.cos k₃) ^ (2 * n)) := by
    intro k₁ k₂ k₃
    have h8 : 8 * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃) =
        (2 * Real.cos k₁) * ((2 * Real.cos k₂) * (2 * Real.cos k₃)) := by ring
    rw [h8, mul_pow, mul_pow (2 * Real.cos k₂)]
  simp_rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have havg := cos_pow_avg (2 * n)
  have hev : Even (2 * n) := even_two_mul n
  have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n two_pos
  rw [if_pos hev, hdiv] at havg
  set I := ∫ k in (-Real.pi)..Real.pi, (2 * Real.cos k) ^ (2 * n)
  have hmul : (1 / (2 * Real.pi) ^ 3) * (I * (I * I)) = ((1 / (2 * Real.pi)) * I) ^ 3 := by
    ring
  rw [hmul, havg]
  push_cast
  rfl

private noncomputable def iterCosInt : ℕ → ℝ → ℕ → ℝ
  | 0, c, m => c ^ m
  | d + 1, c, m => (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, iterCosInt d (c + 2 * Real.cos θ) m

private lemma iterCosInt_poly (d : ℕ) :
    ∀ m : ℕ, ∃ coef : ℕ → ℝ, ∀ c : ℝ,
      iterCosInt d c m = ∑ r ∈ Finset.range (m + 1), coef r * c ^ r := by
  induction d with
  | zero =>
    intro m
    refine ⟨fun r => if r = m then 1 else 0, fun c => ?_⟩
    simp [iterCosInt, Finset.sum_ite_eq']
  | succ d ih =>
    intro m
    obtain ⟨coef, hcoef⟩ := ih m
    have hexp : ∀ c θ : ℝ, iterCosInt d (c + 2 * Real.cos θ) m =
        ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1),
          (coef r * (r.choose j : ℝ) * c ^ j) * (2 * Real.cos θ) ^ (r - j) := by
      intro c θ
      rw [hcoef]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    refine ⟨fun j => ∑ r ∈ (Finset.range (m + 1)).filter (fun r => j ≤ r),
        coef r * (r.choose j : ℝ) *
          (if Even (r - j) then (((r - j).choose ((r - j) / 2) : ℕ) : ℝ) else 0), fun c => ?_⟩
    simp only [iterCosInt, hexp]
    rw [intervalIntegral_finset_sum (fun r _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    have hstep : ∀ r ∈ Finset.range (m + 1),
        (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          ∑ j ∈ Finset.range (r + 1),
            (coef r * (r.choose j : ℝ) * c ^ j) * (2 * Real.cos θ) ^ (r - j) =
        ∑ j ∈ Finset.range (r + 1),
          coef r * (r.choose j : ℝ) *
            (if Even (r - j) then (((r - j).choose ((r - j) / 2) : ℕ) : ℝ) else 0) * c ^ j := by
      intro r _
      rw [intervalIntegral_finset_sum (fun j _ =>
        (by fun_prop : Continuous _).intervalIntegrable _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_left_comm, cos_pow_avg]
      ring
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_mul]
    -- Reindex double sum over 0 ≤ j ≤ r ≤ m
    have hreindex :
        ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1),
          coef r * (r.choose j : ℝ) *
            (if Even (r - j) then (((r - j).choose ((r - j) / 2) : ℕ) : ℝ) else 0) * c ^ j =
        ∑ j ∈ Finset.range (m + 1), ∑ r ∈ (Finset.range (m + 1)).filter (fun r => j ≤ r),
          coef r * (r.choose j : ℝ) *
            (if Even (r - j) then (((r - j).choose ((r - j) / 2) : ℕ) : ℝ) else 0) * c ^ j := by
      have h1 : ∀ r ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (r + 1),
            coef r * (r.choose j : ℝ) *
              (if Even (r - j) then (((r - j).choose ((r - j) / 2) : ℕ) : ℝ) else 0) * c ^ j =
          ∑ j ∈ Finset.range (m + 1),
            if j ≤ r then coef r * (r.choose j : ℝ) *
              (if Even (r - j) then (((r - j).choose ((r - j) / 2) : ℕ) : ℝ) else 0) * c ^ j
            else 0 := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
    exact hreindex

private lemma iterCosInt_shift (d : ℕ) :
    ∀ (a b : ℝ) (m : ℕ),
      iterCosInt d (a + b) m =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a ^ (m - j) * iterCosInt d b j := by
  induction d with
  | zero =>
    intro a b m
    simp only [iterCosInt]
    rw [add_comm a b, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  | succ d ih =>
    intro a b m
    simp only [iterCosInt]
    have hfun : ∀ θ : ℝ, iterCosInt d (a + b + 2 * Real.cos θ) m =
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * a ^ (m - j)) * iterCosInt d (b + 2 * Real.cos θ) j := by
      intro θ
      rw [add_assoc, ih a (b + 2 * Real.cos θ) m]
    simp_rw [hfun]
    have hcont_j : ∀ j : ℕ, Continuous (fun θ : ℝ => iterCosInt d (b + 2 * Real.cos θ) j) := by
      intro j
      obtain ⟨coef, hcoef⟩ := iterCosInt_poly d j
      simp_rw [hcoef]
      fun_prop
    rw [intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro j _
      exact (continuous_const.mul (hcont_j j)).intervalIntegrable _ _

private lemma choose_two_mul_identity (n r : ℕ) (hr : r ≤ n) :
    (2 * n).choose (2 * r) * (2 * r).choose r * (2 * (n - r)).choose (n - r) =
    (2 * n).choose n * (n.choose r) ^ 2 := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 2 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show n - r ≤ 2 * (n - r) by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have h5 := Nat.choose_mul_factorial_mul_factorial hr
  have heq1 : 2 * n - 2 * r = 2 * (n - r) := by omega
  have heq2 : 2 * r - r = r := by omega
  have heq3 : 2 * (n - r) - (n - r) = n - r := by omega
  have heq4 : 2 * n - n = n := by omega
  rw [heq1] at h1; rw [heq2] at h2; rw [heq3] at h3; rw [heq4] at h4
  have hpos : 0 < (r.factorial ^ 2 * (n - r).factorial ^ 2) * ((2 * r).factorial * (2 * (n - r)).factorial) := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (2 * n).choose (2 * r) * (2 * r).choose r * (2 * (n - r)).choose (n - r) *
        (r.factorial ^ 2 * (n - r).factorial ^ 2 * ((2 * r).factorial * (2 * (n - r)).factorial))
      = ((2 * n).choose (2 * r) * (2 * r).factorial * (2 * (n - r)).factorial) *
        ((2 * r).choose r * r.factorial * r.factorial) *
        ((2 * (n - r)).choose (n - r) * (n - r).factorial * (n - r).factorial) := by ring
    _ = (2 * n).factorial * (2 * r).factorial * (2 * (n - r)).factorial := by rw [h1, h2, h3]
    _ = ((2 * n).choose n * n.factorial * n.factorial) * (2 * r).factorial * (2 * (n - r)).factorial := by rw [← h4]
    _ = (2 * n).choose n * ((n.choose r * r.factorial * (n - r).factorial) *
          (n.choose r * r.factorial * (n - r).factorial)) *
        (2 * r).factorial * (2 * (n - r)).factorial := by rw [← h5]; ring
    _ = (2 * n).choose n * n.choose r ^ 2 *
        (r.factorial ^ 2 * (n - r).factorial ^ 2 * ((2 * r).factorial * (2 * (n - r)).factorial)) := by ring

private lemma iterCosInt_zero_eval (d : ℕ) :
    ∀ m : ℕ, iterCosInt d 0 m =
      if Even m then (((m.choose (m / 2) * multiSqSum d (m / 2) : ℕ) : ℝ)) else 0 := by
  induction d with
  | zero =>
    intro m
    by_cases hm : m = 0
    · subst hm
      have hms : multiSqSum 0 0 = 1 := by
        unfold multiSqSum
        simp
      simp [iterCosInt, hms]
    · simp only [iterCosInt, zero_pow hm]
      by_cases hev : Even m
      · rw [if_pos hev]
        have hpos : 0 < m / 2 := by obtain ⟨k, hk⟩ := hev; omega
        have hms : multiSqSum 0 (m / 2) = 0 := by
          unfold multiSqSum
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finset.mem_filter, Finset.univ_eq_empty, Finset.sum_empty] at hk
          omega
        simp [hms]
      · rw [if_neg hev]
  | succ d ih =>
    intro m
    simp only [iterCosInt, zero_add]
    have hfun : ∀ θ : ℝ, iterCosInt d (2 * Real.cos θ) m =
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * iterCosInt d 0 j) * (2 * Real.cos θ) ^ (m - j) := by
      intro θ
      have h := iterCosInt_shift d (2 * Real.cos θ) 0 m
      rw [add_zero] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hfun]
    rw [intervalIntegral_finset_sum (fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          ((m.choose j : ℝ) * iterCosInt d 0 j) * (2 * Real.cos θ) ^ (m - j) =
        (m.choose j : ℝ) * iterCosInt d 0 j *
          (if Even (m - j) then (((m - j).choose ((m - j) / 2) : ℕ) : ℝ) else 0) := by
      intro j _
      rw [intervalIntegral.integral_const_mul, mul_left_comm, cos_pow_avg]
    rw [Finset.sum_congr rfl hterm]
    by_cases hev : Even m
    · obtain ⟨n, hn⟩ := hev
      have hm2n : m = 2 * n := by omega
      subst hm2n
      rw [if_pos (even_two_mul n), Nat.mul_div_right n two_pos]
      have hsum : ∑ j ∈ Finset.range (2 * n + 1),
          ((2 * n).choose j : ℝ) * iterCosInt d 0 j *
            (if Even (2 * n - j) then (((2 * n - j).choose ((2 * n - j) / 2) : ℕ) : ℝ) else 0) =
          ∑ r ∈ Finset.range (n + 1),
            (((2 * n).choose (2 * r) * (2 * r).choose r * (2 * (n - r)).choose (n - r) *
              multiSqSum d r : ℕ) : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * n + 1)) Even]
        have hodd_zero : ∑ j ∈ (Finset.range (2 * n + 1)).filter (fun j => ¬ Even j),
            ((2 * n).choose j : ℝ) * iterCosInt d 0 j *
              (if Even (2 * n - j) then (((2 * n - j).choose ((2 * n - j) / 2) : ℕ) : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [ih j, if_neg hj.2]; ring
        rw [hodd_zero, add_zero]
        symm
        refine Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
          exact ⟨by omega, even_two_mul r⟩
        · intro r₁ _ r₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨r, hr⟩ := hj.2
          exact ⟨r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr
          rw [Finset.mem_range] at hr
          have hsub : 2 * n - 2 * r = 2 * (n - r) := by omega
          rw [ih (2 * r), if_pos (even_two_mul r), Nat.mul_div_right r two_pos,
            hsub, if_pos (even_two_mul (n - r)), Nat.mul_div_right (n - r) two_pos]
          push_cast; ring
      rw [hsum]
      have hstep_nat : ∑ r ∈ Finset.range (n + 1),
          (2 * n).choose (2 * r) * (2 * r).choose r * (2 * (n - r)).choose (n - r) * multiSqSum d r =
          (2 * n).choose n * multiSqSum (d + 1) n := by
        have h1 : ∑ r ∈ Finset.range (n + 1),
            (2 * n).choose (2 * r) * (2 * r).choose r * (2 * (n - r)).choose (n - r) * multiSqSum d r =
            ∑ r ∈ Finset.range (n + 1),
              (2 * n).choose n * ((n.choose r) ^ 2 * multiSqSum d r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          rw [choose_two_mul_identity n r (by omega), mul_assoc]
        rw [h1, ← Finset.mul_sum]
        congr 1
        by_cases hd0 : d = 0
        · subst hd0
          have hms1 : multiSqSum 1 n = 1 := multiSqSum_one n
          rw [hms1]
          rw [Finset.sum_eq_single 0]
          · have hms0 : multiSqSum 0 0 = 1 := by unfold multiSqSum; simp
            simp [hms0]
          · intro r _ hr0
            have hms0 : multiSqSum 0 r = 0 := by
              unfold multiSqSum
              apply Finset.sum_eq_zero
              intro k hk
              simp only [Finset.mem_filter, Finset.univ_eq_empty, Finset.sum_empty] at hk
              omega
            simp [hms0]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
        · have hd2 : 2 ≤ d + 1 := by omega
          have hrec := prove_claim_4 (d + 1) hd2 n
          simp only [Nat.add_sub_cancel] at hrec
          exact hrec.symm
      rw [← Nat.cast_sum, hstep_nat]
    · rw [if_neg hev]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hj_ev : Even j
      · have hsub_odd : ¬ Even (m - j) := by
          obtain ⟨a, ha⟩ := hj_ev
          intro ⟨b, hb⟩
          exact hev ⟨a + b, by omega⟩
        rw [if_neg hsub_odd, mul_zero]
      · rw [ih j, if_neg hj_ev]; ring

theorem prove_claim_14 : claim_14 := by
  intro n
  have hpart2 : (2 * n).choose n *
      (∑ x ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
          (fun x => x.1.1 + x.1.2 + x.2 = n),
        (n.factorial / (x.1.1.factorial * x.1.2.factorial * x.2.factorial)) ^ 2) =
      (2 * n).choose n * ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 * (2 * j).choose j := by
    rw [prove_claim_1 n]
  refine ⟨?_, hpart2⟩
  have hms3 : multiSqSum 3 n =
      ∑ x ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
          (fun x => x.1.1 + x.1.2 + x.2 = n),
        (n.factorial / (x.1.1.factorial * x.1.2.factorial * x.2.factorial)) ^ 2 := by
    rw [prove_claim_1 n]
    have hrec := prove_claim_4 3 (by norm_num) n
    rw [hrec]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [multiSqSum_two]
  have heval := iterCosInt_zero_eval 3 (2 * n)
  rw [if_pos (even_two_mul n), Nat.mul_div_right n two_pos, hms3] at heval
  rw [← heval]
  simp only [iterCosInt]
  simp_rw [intervalIntegral.integral_const_mul]
  have hpull : (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos k₃)) ^ (2 * n) =
      (1 / (2 * Real.pi)) * ((1 / (2 * Real.pi)) * ((1 / (2 * Real.pi)) *
        ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
          (0 + 2 * Real.cos k₁ + 2 * Real.cos k₂ + 2 * Real.cos k₃) ^ (2 * n))) := by
    have heq : ∀ k₁ k₂ k₃ : ℝ, (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos k₃)) ^ (2 * n) =
        (0 + 2 * Real.cos k₁ + 2 * Real.cos k₂ + 2 * Real.cos k₃) ^ (2 * n) := fun k₁ k₂ k₃ => by
      congr 1; ring
    simp_rw [heq]; ring
  exact hpull

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  have h1 := (h 1).1
  have heval := iterCosInt_zero_eval 5 1
  have hodd : ¬ Even (1 : ℕ) := by decide
  rw [if_neg hodd] at heval
  have hlhs :
      (1 / (2 * Real.pi) ^ 5) *
        ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
          ∫ k₄ in (-Real.pi)..Real.pi, ∫ k₅ in (-Real.pi)..Real.pi,
            (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos k₃ + Real.cos k₄ + Real.cos k₅)) ^ 1 = 0 := by
    rw [← heval]
    simp only [iterCosInt]
    simp_rw [intervalIntegral.integral_const_mul]
    have heq : ∀ k₁ k₂ k₃ k₄ k₅ : ℝ,
        (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos k₃ + Real.cos k₄ + Real.cos k₅)) ^ 1 =
          (0 + 2 * Real.cos k₁ + 2 * Real.cos k₂ + 2 * Real.cos k₃ + 2 * Real.cos k₄ + 2 * Real.cos k₅) ^ 1 :=
      fun k₁ k₂ k₃ k₄ k₅ => by congr 1; ring
    simp_rw [heq]; ring
  have hms : multiSqSum 5 1 = 5 := by
    rw [prove_claim_5 1]
    decide
  have hrhs : (2 * 1).choose 1 * multiSqSum 5 1 = 10 := by
    rw [hms]
    decide
  rw [hlhs, hrhs] at h1
  norm_num at h1

private lemma trinom_pow (x y : ℂ) (j : ℕ) :
    (1 + x + y) ^ j =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
        ((j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℕ) : ℂ) *
          x ^ a * y ^ b := by
  have h1 : (1 + x + y) ^ j = (x + (1 + y)) ^ j := by ring
  rw [h1, add_pow]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have h2 : (1 + y) ^ (j - a) = (y + 1) ^ (j - a) := by ring
  rw [h2, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  have hcoef : j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) =
      j.choose a * (j - a).choose b := by
    have hha : a ≤ j := by omega
    have hhb : b ≤ j - a := by omega
    have hc1 := Nat.choose_mul_factorial_mul_factorial hha
    have hc2 := Nat.choose_mul_factorial_mul_factorial hhb
    have hpos : 0 < a.factorial * b.factorial * (j - a - b).factorial := by positivity
    apply Nat.div_eq_of_eq_mul_left hpos
    symm
    calc j.choose a * (j - a).choose b * (a.factorial * b.factorial * (j - a - b).factorial)
        = j.choose a * a.factorial * ((j - a).choose b * b.factorial * (j - a - b).factorial) := by ring
      _ = j.choose a * a.factorial * (j - a).factorial := by rw [hc2]
      _ = j.factorial := hc1
  rw [hcoef]
  push_cast
  ring

private lemma honeycomb_moment (j : ℕ) :
    (1 / (2 * Real.pi) ^ 2) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        (3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ j =
    ((∑ r ∈ Finset.range (j + 1), (j.choose r) ^ 2 * (2 * r).choose r : ℕ) : ℝ) := by
  have hsum_eq :
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
        (j.factorial / (a.factorial * b.factorial * (j - a - b).factorial)) ^ 2 =
      ∑ r ∈ Finset.range (j + 1), (j.choose r) ^ 2 * (2 * r).choose r := by
    rw [← prove_claim_1 j]
    symm
    let S := ((Finset.range (j + 1) ×ˢ Finset.range (j + 1)) ×ˢ Finset.range (j + 1)).filter
      (fun x => x.1.1 + x.1.2 + x.2 = j)
    let T := (Finset.range (j + 1)).sigma (fun a => Finset.range (j - a + 1))
    have hsigma : ∑ p ∈ T,
        (j.factorial / (p.1.factorial * p.2.factorial * (j - p.1 - p.2).factorial)) ^ 2 =
        ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
          (j.factorial / (a.factorial * b.factorial * (j - a - b).factorial)) ^ 2 := by
      simp only [T, Finset.sum_sigma]
    rw [← hsigma]
    refine Finset.sum_bij (fun x _ => ⟨x.1.1, x.1.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [T, Finset.mem_sigma, Finset.mem_range]
      exact ⟨hx.1.1.1, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [S, Finset.mem_filter] at hx₁ hx₂
      have h1 : x₁.1.1 = x₂.1.1 := congrArg Sigma.fst h
      have h2 : x₁.1.2 = x₂.1.2 := by
        have := congrArg Sigma.snd h
        simpa using this
      ext <;> [exact h1; exact h2; omega]
    · intro p hp
      simp only [T, Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨((p.1, p.2), j - p.1 - p.2), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hp.1, by omega⟩, by omega⟩, by omega⟩
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      have h3 : x.2 = j - x.1.1 - x.1.2 := by omega
      rw [h3]
  rw [← hsum_eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp_rw [← intervalIntegral.integral_ofReal]
  have hfac : ∀ k₁ k₂ : ℝ,
      (((3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ j : ℝ) : ℂ) =
      (1 + Complex.exp (Complex.I * (k₁ : ℂ)) + Complex.exp (-(Complex.I * (k₂ : ℂ)))) ^ j *
      (1 + Complex.exp (-(Complex.I * (k₁ : ℂ))) + Complex.exp (Complex.I * (k₂ : ℂ))) ^ j := by
    intro k₁ k₂
    rw [Complex.ofReal_pow, ← mul_pow]
    congr 1
    have hc1 : (2 * (Real.cos k₁ : ℂ)) = Complex.exp (Complex.I * k₁) + Complex.exp (-(Complex.I * k₁)) :=
      two_mul_cos_eq_exp k₁
    have hc2 : (2 * (Real.cos k₂ : ℂ)) = Complex.exp (Complex.I * k₂) + Complex.exp (-(Complex.I * k₂)) :=
      two_mul_cos_eq_exp k₂
    have hc12 : (2 * (Real.cos (k₁ + k₂) : ℂ)) =
        Complex.exp (Complex.I * k₁) * Complex.exp (Complex.I * k₂) +
        Complex.exp (-(Complex.I * k₁)) * Complex.exp (-(Complex.I * k₂)) := by
      rw [two_mul_cos_eq_exp (k₁ + k₂), ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      have e1 : Complex.I * ((k₁ : ℂ) + k₂) = Complex.I * k₁ + Complex.I * k₂ := by ring
      rw [e1, neg_add]
    have hinv1 : Complex.exp (Complex.I * k₁) * Complex.exp (-(Complex.I * k₁)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hinv2 : Complex.exp (Complex.I * k₂) * Complex.exp (-(Complex.I * k₂)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination hc1 + hc2 + hc12 - hinv1 - hinv2
  simp_rw [hfac, trinom_pow]
  let c3 : ℕ → ℕ → ℂ := fun a b => ((j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℕ) : ℂ)
  have hc3_fold : ∀ a b, ((j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℕ) : ℂ) = c3 a b :=
    fun _ _ => rfl
  simp_rw [hc3_fold]
  have hexp : ∀ k₁ k₂ : ℝ,
      (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
        c3 a b * Complex.exp (Complex.I * k₁) ^ a * Complex.exp (-(Complex.I * k₂)) ^ b) *
      (∑ a' ∈ Finset.range (j + 1), ∑ b' ∈ Finset.range (j - a' + 1),
        c3 a' b' * Complex.exp (-(Complex.I * k₁)) ^ a' * Complex.exp (Complex.I * k₂) ^ b') =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
      ∑ a' ∈ Finset.range (j + 1), ∑ b' ∈ Finset.range (j - a' + 1),
        (c3 a b * c3 a' b' * Complex.exp ((((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) * Complex.I * k₁)) *
          Complex.exp ((((b' : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * k₂) := by
    intro k₁ k₂
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1 : Complex.exp (↑a * (Complex.I * ↑k₁)) * Complex.exp (↑a' * -(Complex.I * ↑k₁)) =
        Complex.exp ((((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) * Complex.I * ↑k₁) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (↑b * -(Complex.I * ↑k₂)) * Complex.exp (↑b' * (Complex.I * ↑k₂)) =
        Complex.exp ((((b' : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * ↑k₂) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc c3 a b * Complex.exp (↑a * (Complex.I * ↑k₁)) * Complex.exp (↑b * -(Complex.I * ↑k₂)) *
          (c3 a' b' * Complex.exp (↑a' * -(Complex.I * ↑k₁)) * Complex.exp (↑b' * (Complex.I * ↑k₂)))
        = c3 a b * c3 a' b' *
          (Complex.exp (↑a * (Complex.I * ↑k₁)) * Complex.exp (↑a' * -(Complex.I * ↑k₁))) *
          (Complex.exp (↑b * -(Complex.I * ↑k₂)) * Complex.exp (↑b' * (Complex.I * ↑k₂))) := by ring
      _ = c3 a b * c3 a' b' * Complex.exp ((((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) * Complex.I * ↑k₁) *
          Complex.exp ((((b' : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * ↑k₂) := by rw [h1, h2]
  simp_rw [hexp]
  have hpull : ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) = (1 / (2 * (Real.pi : ℂ))) * (1 / (2 * (Real.pi : ℂ))) := by
    push_cast; ring
  rw [hpull, mul_assoc, ← intervalIntegral.integral_const_mul]
  have hinner : ∀ k₁ : ℝ,
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k₂ in (-Real.pi)..Real.pi,
          ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
          ∑ a' ∈ Finset.range (j + 1), ∑ b' ∈ Finset.range (j - a' + 1),
            (c3 a b * c3 a' b' * Complex.exp ((((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) * Complex.I * k₁)) *
              Complex.exp ((((b' : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * k₂) =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1),
      ∑ a' ∈ Finset.range (j + 1), ∑ b' ∈ Finset.range (j - a' + 1),
        (if b' = b then c3 a b * c3 a' b' else 0) *
          Complex.exp ((((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) * Complex.I * k₁) := by
    intro k₁
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_left_comm, fourier_ortho ((b' : ℤ) - (b : ℤ))]
    by_cases hbb : b' = b
    · subst hbb; simp
    · have hne : (b' : ℤ) - (b : ℤ) ≠ 0 := by omega
      simp [hbb, hne]
  simp_rw [hinner]
  rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  have houter : ∀ a ∈ Finset.range (j + 1),
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k₁ in (-Real.pi)..Real.pi,
          ∑ b ∈ Finset.range (j - a + 1),
          ∑ a' ∈ Finset.range (j + 1), ∑ b' ∈ Finset.range (j - a' + 1),
            (if b' = b then c3 a b * c3 a' b' else 0) *
              Complex.exp ((((a : ℤ) - (a' : ℤ) : ℤ) : ℂ) * Complex.I * k₁) =
      ∑ b ∈ Finset.range (j - a + 1), c3 a b * c3 a b := by
    intro a ha
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single a]
    · rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single b]
      · simp only [ite_true, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
          intervalIntegral.integral_const, Complex.real_smul]
        have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
        have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        rw [hsub]; push_cast; field_simp [hpi_ne]
      · intro b' _ hbb; simp [hbb]
      · intro hnot; exact absurd hb hnot
    · intro a' _ haa
      rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro b' _
      rw [intervalIntegral.integral_const_mul, mul_left_comm, fourier_ortho ((a : ℤ) - (a' : ℤ))]
      have hne : (a : ℤ) - (a' : ℤ) ≠ 0 := by omega
      simp [hne]
    · intro hnot; exact absurd ha hnot
  rw [Finset.sum_congr rfl houter]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only [c3]; push_cast; ring

theorem prove_claim_13 : claim_13 := by
  intro n
  have hexp : ∀ k₁ k₂ : ℝ,
      (2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (-3 : ℝ) ^ (n - j)) *
          (3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ j := by
    intro k₁ k₂
    have h1 : 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂)) =
        (3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) + (-3 : ℝ) := by ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  have hint_inner : ∀ k₁ : ℝ,
      ∫ k₂ in (-Real.pi)..Real.pi,
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (-3 : ℝ) ^ (n - j)) *
            (3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ j =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (-3 : ℝ) ^ (n - j)) *
          ∫ k₂ in (-Real.pi)..Real.pi,
            (3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ j := by
    intro k₁
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  simp_rw [hint_inner]
  rw [intervalIntegral_finset_sum (fun j _ => by
    have hcont : Continuous (fun k₁ : ℝ =>
        ∫ k₂ in (-Real.pi)..Real.pi, (3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))) ^ j) := by
      exact continuous_parametric_intervalIntegral (by linarith [Real.pi_pos]) (by fun_prop)
        (C := (9 : ℝ) ^ j) fun k₁ k₂ => by
          have hb : |3 + 2 * (Real.cos k₁ + Real.cos k₂ + Real.cos (k₁ + k₂))| ≤ 9 := by
            rw [abs_le]; constructor <;> linarith [Real.cos_le_one k₁, Real.cos_le_one k₂,
              Real.cos_le_one (k₁ + k₂), Real.neg_one_le_cos k₁, Real.neg_one_le_cos k₂,
              Real.neg_one_le_cos (k₁ + k₂)]
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hb j
    exact (continuous_const.mul hcont).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_left_comm, honeycomb_moment j]

private lemma quadnom_pow (u v w : ℂ) (j : ℕ) :
    (1 + u + v + w) ^ j =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1), ∑ c ∈ Finset.range (j - a - b + 1),
        ((j.factorial / (a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial) : ℕ) : ℂ) *
          u ^ a * v ^ b * w ^ c := by
  have h1 : (1 + u + v + w) ^ j = (u + (1 + v + w)) ^ j := by ring
  rw [h1, add_pow]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [trinom_pow v w (j - a), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_range] at hc
  have hcoef : j.factorial / (a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial) =
      j.choose a * ((j - a).factorial / (b.factorial * c.factorial * (j - a - b - c).factorial)) := by
    have hha : a ≤ j := by omega
    have hhb : b ≤ j - a := by omega
    have hhc : c ≤ j - a - b := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hha
    have h2 := Nat.choose_mul_factorial_mul_factorial hhb
    have h3 := Nat.choose_mul_factorial_mul_factorial hhc
    have hsub : j - a - b - c = (j - a - b) - c := rfl
    have hpos1 : 0 < b.factorial * c.factorial * (j - a - b - c).factorial := by positivity
    have hpos2 : 0 < a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial := by positivity
    have hq : (j - a).factorial / (b.factorial * c.factorial * (j - a - b - c).factorial) =
        (j - a).choose b * (j - a - b).choose c := by
      apply Nat.div_eq_of_eq_mul_left hpos1
      symm
      calc (j - a).choose b * (j - a - b).choose c * (b.factorial * c.factorial * (j - a - b - c).factorial)
          = (j - a).choose b * b.factorial * ((j - a - b).choose c * c.factorial * (j - a - b - c).factorial) := by ring
        _ = (j - a).choose b * b.factorial * (j - a - b).factorial := by rw [h3]
        _ = (j - a).factorial := h2
    rw [hq]
    apply Nat.div_eq_of_eq_mul_left hpos2
    symm
    calc j.choose a * ((j - a).choose b * (j - a - b).choose c) *
          (a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial)
        = j.choose a * a.factorial * ((j - a).choose b * b.factorial *
            ((j - a - b).choose c * c.factorial * (j - a - b - c).factorial)) := by ring
      _ = j.choose a * a.factorial * ((j - a).choose b * b.factorial * (j - a - b).factorial) := by rw [h3]
      _ = j.choose a * a.factorial * (j - a).factorial := by rw [h2]
      _ = j.factorial := h1
  rw [hcoef]
  push_cast
  ring

private lemma diamond_moment (j : ℕ) :
    (1 / (2 * Real.pi) ^ 3) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j =
    ((∑ r ∈ Finset.range (j + 1),
        (j.choose r) ^ 2 * (2 * r).choose r * (2 * j - 2 * r).choose (j - r) : ℕ) : ℝ) := by
  have hsum_eq :
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1), ∑ c ∈ Finset.range (j - a - b + 1),
        (j.factorial / (a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial)) ^ 2 =
      ∑ r ∈ Finset.range (j + 1),
        (j.choose r) ^ 2 * (2 * r).choose r * (2 * j - 2 * r).choose (j - r) := by
    rw [← prove_claim_3 j]
    symm
    let S := (((Finset.range (j + 1) ×ˢ Finset.range (j + 1)) ×ˢ Finset.range (j + 1)) ×ˢ
      Finset.range (j + 1)).filter (fun x => x.1.1.1 + x.1.1.2 + x.1.2 + x.2 = j)
    let T := ((Finset.range (j + 1)).sigma (fun a => Finset.range (j - a + 1))).sigma
      (fun ab => Finset.range (j - ab.1 - ab.2 + 1))
    have hsigma : ∑ p ∈ T,
        (j.factorial / (p.1.1.factorial * p.1.2.factorial * p.2.factorial * (j - p.1.1 - p.1.2 - p.2).factorial)) ^ 2 =
        ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1), ∑ c ∈ Finset.range (j - a - b + 1),
          (j.factorial / (a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial)) ^ 2 := by
      simp only [T, Finset.sum_sigma]
    rw [← hsigma]
    refine Finset.sum_bij (fun x _ => ⟨⟨x.1.1.1, x.1.1.2⟩, x.1.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [T, Finset.mem_sigma, Finset.mem_range]
      exact ⟨⟨hx.1.1.1.1, by omega⟩, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [S, Finset.mem_filter] at hx₁ hx₂
      have h12 : (⟨x₁.1.1.1, x₁.1.1.2⟩ : Σ _ : ℕ, ℕ) = ⟨x₂.1.1.1, x₂.1.1.2⟩ := congrArg Sigma.fst h
      have h1 : x₁.1.1.1 = x₂.1.1.1 := congrArg Sigma.fst h12
      have h2 : x₁.1.1.2 = x₂.1.1.2 := by simpa using congrArg Sigma.snd h12
      have h3 : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd h
      ext <;> [exact h1; exact h2; exact h3; omega]
    · intro p hp
      simp only [T, Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨(((p.1.1, p.1.2), p.2), j - p.1.1 - p.1.2 - p.2), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨⟨hp.1.1, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      have h4 : x.2 = j - x.1.1.1 - x.1.1.2 - x.1.2 := by omega
      rw [h4]
  rw [← hsum_eq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp_rw [← intervalIntegral.integral_ofReal]
  have hfac : ∀ k₁ k₂ k₃ : ℝ,
      (((4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j : ℝ) : ℂ) =
      (1 + Complex.exp (Complex.I * (k₁ + k₂)) + Complex.exp (Complex.I * (k₂ + k₃)) +
        Complex.exp (Complex.I * (k₁ + k₃))) ^ j *
      (1 + Complex.exp (-(Complex.I * (k₁ + k₂))) + Complex.exp (-(Complex.I * (k₂ + k₃))) +
        Complex.exp (-(Complex.I * (k₁ + k₃)))) ^ j := by
    intro k₁ k₂ k₃
    rw [Complex.ofReal_pow, ← mul_pow]
    congr 1
    have hprod_cos : ∀ a b : ℝ,
        (4 * (Real.cos a : ℂ) * (Real.cos b : ℂ)) =
        Complex.exp (Complex.I * (a + b)) + Complex.exp (-(Complex.I * (a + b))) +
        Complex.exp (Complex.I * (a - b)) + Complex.exp (-(Complex.I * (a - b))) := by
      intro a b
      have ha : (2 * (Real.cos a : ℂ)) = Complex.exp (Complex.I * a) + Complex.exp (-(Complex.I * a)) :=
        two_mul_cos_eq_exp a
      have hb : (2 * (Real.cos b : ℂ)) = Complex.exp (Complex.I * b) + Complex.exp (-(Complex.I * b)) :=
        two_mul_cos_eq_exp b
      have e1 : Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) = Complex.exp (Complex.I * (a + b)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp (-(Complex.I * a)) * Complex.exp (-(Complex.I * b)) = Complex.exp (-(Complex.I * (a + b))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e3 : Complex.exp (Complex.I * a) * Complex.exp (-(Complex.I * b)) = Complex.exp (Complex.I * (a - b)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e4 : Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * b) = Complex.exp (-(Complex.I * (a - b))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc 4 * (Real.cos a : ℂ) * (Real.cos b : ℂ)
          = (2 * (Real.cos a : ℂ)) * (2 * (Real.cos b : ℂ)) := by ring
        _ = (Complex.exp (Complex.I * a) + Complex.exp (-(Complex.I * a))) *
            (Complex.exp (Complex.I * b) + Complex.exp (-(Complex.I * b))) := by rw [ha, hb]
        _ = Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) +
            Complex.exp (-(Complex.I * a)) * Complex.exp (-(Complex.I * b)) +
            Complex.exp (Complex.I * a) * Complex.exp (-(Complex.I * b)) +
            Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * b) := by ring
        _ = _ := by rw [e1, e2, e3, e4]
    have hinv : ∀ t : ℂ, Complex.exp t * Complex.exp (-t) = 1 := fun t => by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hdiff : ∀ x y z : ℝ,
        Complex.exp (Complex.I * (x + y)) * Complex.exp (-(Complex.I * (y + z))) =
        Complex.exp (Complex.I * (x - z)) := fun x y z => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hdiff' : ∀ x y z : ℝ,
        Complex.exp (-(Complex.I * (x + y))) * Complex.exp (Complex.I * (y + z)) =
        Complex.exp (-(Complex.I * (x - z))) := fun x y z => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hc12 := hprod_cos k₁ k₂
    have hc23 := hprod_cos k₂ k₃
    have hc13 := hprod_cos k₁ k₃
    have hd13 := hdiff k₁ k₂ k₃
    have hd13' := hdiff' k₁ k₂ k₃
    have hd12 : Complex.exp (Complex.I * (k₁ + k₃)) * Complex.exp (-(Complex.I * (k₂ + k₃))) =
        Complex.exp (Complex.I * (k₁ - k₂)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hd12' : Complex.exp (-(Complex.I * (k₁ + k₃))) * Complex.exp (Complex.I * (k₂ + k₃)) =
        Complex.exp (-(Complex.I * (k₁ - k₂))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hd23 : Complex.exp (Complex.I * (k₁ + k₂)) * Complex.exp (-(Complex.I * (k₁ + k₃))) =
        Complex.exp (Complex.I * (k₂ - k₃)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hd23' : Complex.exp (-(Complex.I * (k₁ + k₂))) * Complex.exp (Complex.I * (k₁ + k₃)) =
        Complex.exp (-(Complex.I * (k₂ - k₃))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hi1 := hinv (Complex.I * (k₁ + k₂))
    have hi2 := hinv (Complex.I * (k₂ + k₃))
    have hi3 := hinv (Complex.I * (k₁ + k₃))
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination hc12 + hc23 + hc13 - hi1 - hi2 - hi3 - hd13 - hd13' - hd12 - hd12' - hd23 - hd23'
  simp_rw [hfac, quadnom_pow]
  let c4 : ℕ → ℕ → ℕ → ℂ := fun a b c =>
    ((j.factorial / (a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial) : ℕ) : ℂ)
  have hc4_fold : ∀ a b c,
      ((j.factorial / (a.factorial * b.factorial * c.factorial * (j - a - b - c).factorial) : ℕ) : ℂ) = c4 a b c :=
    fun _ _ _ => rfl
  simp_rw [hc4_fold]
  let idxSet := ((Finset.range (j + 1)).sigma (fun a => Finset.range (j - a + 1))).sigma
    (fun ab => Finset.range (j - ab.1 - ab.2 + 1))
  have hrewrite_sum : ∀ (u v w : ℂ),
      (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j - a + 1), ∑ c ∈ Finset.range (j - a - b + 1),
        c4 a b c * u ^ a * v ^ b * w ^ c) =
      ∑ p ∈ idxSet, c4 p.1.1 p.1.2 p.2 * u ^ p.1.1 * v ^ p.1.2 * w ^ p.2 := fun u v w => by
    simp only [idxSet, Finset.sum_sigma]
  simp_rw [hrewrite_sum]
  have hexp : ∀ k₁ k₂ k₃ : ℝ,
      (∑ p ∈ idxSet, c4 p.1.1 p.1.2 p.2 *
        Complex.exp (Complex.I * (k₁ + k₂)) ^ p.1.1 *
        Complex.exp (Complex.I * (k₂ + k₃)) ^ p.1.2 *
        Complex.exp (Complex.I * (k₁ + k₃)) ^ p.2) *
      (∑ q ∈ idxSet, c4 q.1.1 q.1.2 q.2 *
        Complex.exp (-(Complex.I * (k₁ + k₂))) ^ q.1.1 *
        Complex.exp (-(Complex.I * (k₂ + k₃))) ^ q.1.2 *
        Complex.exp (-(Complex.I * (k₁ + k₃))) ^ q.2) =
      ∑ p ∈ idxSet, ∑ q ∈ idxSet,
        (c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2 *
          Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁) *
          Complex.exp (((((p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2)) : ℤ) : ℂ) * Complex.I * k₂)) *
          Complex.exp (((((p.1.2 : ℤ) + p.2 - (q.1.2 + q.2)) : ℤ) : ℂ) * Complex.I * k₃) := by
    intro k₁ k₂ k₃
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp_rw [← Complex.exp_nat_mul]
    have hmul_exp :
        Complex.exp (↑p.1.1 * (Complex.I * (↑k₁ + ↑k₂))) *
        Complex.exp (↑p.1.2 * (Complex.I * (↑k₂ + ↑k₃))) *
        Complex.exp (↑p.2 * (Complex.I * (↑k₁ + ↑k₃))) *
        (Complex.exp (↑q.1.1 * -(Complex.I * (↑k₁ + ↑k₂))) *
         Complex.exp (↑q.1.2 * -(Complex.I * (↑k₂ + ↑k₃))) *
         Complex.exp (↑q.2 * -(Complex.I * (↑k₁ + ↑k₃)))) =
        Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * ↑k₁) *
        Complex.exp (((((p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2)) : ℤ) : ℂ) * Complex.I * ↑k₂) *
        Complex.exp (((((p.1.2 : ℤ) + p.2 - (q.1.2 + q.2)) : ℤ) : ℂ) * Complex.I * ↑k₃) := by
      simp_rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc c4 p.1.1 p.1.2 p.2 * Complex.exp (↑p.1.1 * (Complex.I * (↑k₁ + ↑k₂))) *
          Complex.exp (↑p.1.2 * (Complex.I * (↑k₂ + ↑k₃))) *
          Complex.exp (↑p.2 * (Complex.I * (↑k₁ + ↑k₃))) *
          (c4 q.1.1 q.1.2 q.2 * Complex.exp (↑q.1.1 * -(Complex.I * (↑k₁ + ↑k₂))) *
           Complex.exp (↑q.1.2 * -(Complex.I * (↑k₂ + ↑k₃))) *
           Complex.exp (↑q.2 * -(Complex.I * (↑k₁ + ↑k₃))))
        = c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2 *
          (Complex.exp (↑p.1.1 * (Complex.I * (↑k₁ + ↑k₂))) *
           Complex.exp (↑p.1.2 * (Complex.I * (↑k₂ + ↑k₃))) *
           Complex.exp (↑p.2 * (Complex.I * (↑k₁ + ↑k₃))) *
           (Complex.exp (↑q.1.1 * -(Complex.I * (↑k₁ + ↑k₂))) *
            Complex.exp (↑q.1.2 * -(Complex.I * (↑k₂ + ↑k₃))) *
            Complex.exp (↑q.2 * -(Complex.I * (↑k₁ + ↑k₃))))) := by ring
      _ = _ := by rw [hmul_exp]; ring
  simp_rw [hexp]
  have hpull : ((1 / (2 * Real.pi) ^ 3 : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ((1 / (2 * (Real.pi : ℂ))) * (1 / (2 * (Real.pi : ℂ)))) := by
    push_cast; ring
  have hpull3 : ((1 / (2 * Real.pi) ^ 3 : ℝ) : ℂ) *
      ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        ∑ p ∈ idxSet, ∑ q ∈ idxSet,
          (c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2 *
            Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁) *
            Complex.exp (((((p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2)) : ℤ) : ℂ) * Complex.I * k₂)) *
            Complex.exp (((((p.1.2 : ℤ) + p.2 - (q.1.2 + q.2)) : ℤ) : ℂ) * Complex.I * k₃) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k₁ in (-Real.pi)..Real.pi, (1 / (2 * (Real.pi : ℂ))) *
          ∫ k₂ in (-Real.pi)..Real.pi, (1 / (2 * (Real.pi : ℂ))) *
            ∫ k₃ in (-Real.pi)..Real.pi,
              ∑ p ∈ idxSet, ∑ q ∈ idxSet,
                (c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2 *
                  Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁) *
                  Complex.exp (((((p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2)) : ℤ) : ℂ) * Complex.I * k₂)) *
                  Complex.exp (((((p.1.2 : ℤ) + p.2 - (q.1.2 + q.2)) : ℤ) : ℂ) * Complex.I * k₃) := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [hpull]; ring
  rw [hpull3]
  have hint3 : ∀ k₁ k₂ : ℝ,
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k₃ in (-Real.pi)..Real.pi,
          ∑ p ∈ idxSet, ∑ q ∈ idxSet,
            (c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2 *
              Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁) *
              Complex.exp (((((p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2)) : ℤ) : ℂ) * Complex.I * k₂)) *
              Complex.exp (((((p.1.2 : ℤ) + p.2 - (q.1.2 + q.2)) : ℤ) : ℂ) * Complex.I * k₃) =
      ∑ p ∈ idxSet, ∑ q ∈ idxSet,
        ((if (p.1.2 : ℤ) + p.2 - (q.1.2 + q.2) = 0 then
            c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2 *
              Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁)
          else 0) *
          Complex.exp (((((p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2)) : ℤ) : ℂ) * Complex.I * k₂)) := by
    intro k₁ k₂
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_left_comm, fourier_ortho]
    split_ifs <;> ring
  simp_rw [hint3]
  have hint2 : ∀ k₁ : ℝ,
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k₂ in (-Real.pi)..Real.pi,
          ∑ p ∈ idxSet, ∑ q ∈ idxSet,
            (if (p.1.2 : ℤ) + p.2 - (q.1.2 + q.2) = 0 then
              c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2 *
                Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁)
            else 0) *
            Complex.exp (((((p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2)) : ℤ) : ℂ) * Complex.I * k₂) =
      ∑ p ∈ idxSet, ∑ q ∈ idxSet,
        (if (p.1.2 : ℤ) + p.2 - (q.1.2 + q.2) = 0 ∧ (p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2) = 0 then
            c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2
         else 0) *
          Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁) := by
    intro k₁
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_left_comm, fourier_ortho]
    by_cases h1 : (p.1.2 : ℤ) + p.2 - (q.1.2 + q.2) = 0 <;>
      by_cases h2 : (p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2) = 0 <;>
      simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false] <;> ring
  simp_rw [hint2]
  rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  have hint1 : ∀ p ∈ idxSet,
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k₁ in (-Real.pi)..Real.pi,
          ∑ q ∈ idxSet,
            (if (p.1.2 : ℤ) + p.2 - (q.1.2 + q.2) = 0 ∧ (p.1.1 : ℤ) + p.1.2 - (q.1.1 + q.1.2) = 0 then
              c4 p.1.1 p.1.2 p.2 * c4 q.1.1 q.1.2 q.2
            else 0) *
            Complex.exp (((((p.1.1 : ℤ) + p.2 - (q.1.1 + q.2)) : ℤ) : ℂ) * Complex.I * k₁) =
      c4 p.1.1 p.1.2 p.2 * c4 p.1.1 p.1.2 p.2 := by
    intro p hp
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single p]
    · simp only [sub_self, and_self, ite_true, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
        intervalIntegral.integral_const, Complex.real_smul]
      have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
      have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [hsub]; push_cast; field_simp [hpi_ne]
    · intro q _ hqp
      rw [intervalIntegral.integral_const_mul, mul_left_comm, fourier_ortho]
      split_ifs with h1 h2
      · exfalso
        have heq1 : p.1.1 = q.1.1 := by omega
        have heq2 : p.1.2 = q.1.2 := by omega
        have heq3 : p.2 = q.2 := by omega
        apply hqp
        cases p with | mk p1 p2 =>
        cases q with | mk q1 q2 =>
        cases p1 with | mk pa pb =>
        cases q1 with | mk qa qb =>
        simp only at heq1 heq2 heq3
        subst heq1; subst heq2; subst heq3; rfl
      · ring
      · ring
      · ring
    · intro hnot; exact absurd hp hnot
  rw [Finset.sum_congr rfl hint1]
  simp only [idxSet, Finset.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  dsimp only [c4]; push_cast; ring

theorem prove_claim_16 : claim_16 := by
  intro n
  have hexp : ∀ k₁ k₂ k₃ : ℝ,
      (4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (-4 : ℝ) ^ (n - j)) *
          (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j := by
    intro k₁ k₂ k₃
    have h1 : 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃) =
        (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) + (-4 : ℝ) := by
      ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  have hint3 : ∀ k₁ k₂ : ℝ,
      ∫ k₃ in (-Real.pi)..Real.pi,
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (-4 : ℝ) ^ (n - j)) *
            (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (-4 : ℝ) ^ (n - j)) *
          ∫ k₃ in (-Real.pi)..Real.pi,
            (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j := by
    intro k₁ k₂
    rw [intervalIntegral_finset_sum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  simp_rw [hint3]
  have hbd_k3 : ∀ (j : ℕ) (k₁ k₂ k₃ : ℝ),
      ‖(4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j‖ ≤ (16 : ℝ) ^ j := by
    intro j k₁ k₂ k₃
    have h12 : |Real.cos k₁ * Real.cos k₂| ≤ 1 := by
      rw [abs_mul]; nlinarith [Real.abs_cos_le_one k₁, Real.abs_cos_le_one k₂,
        abs_nonneg (Real.cos k₁), abs_nonneg (Real.cos k₂)]
    have h23 : |Real.cos k₂ * Real.cos k₃| ≤ 1 := by
      rw [abs_mul]; nlinarith [Real.abs_cos_le_one k₂, Real.abs_cos_le_one k₃,
        abs_nonneg (Real.cos k₂), abs_nonneg (Real.cos k₃)]
    have h13 : |Real.cos k₁ * Real.cos k₃| ≤ 1 := by
      rw [abs_mul]; nlinarith [Real.abs_cos_le_one k₁, Real.abs_cos_le_one k₃,
        abs_nonneg (Real.cos k₁), abs_nonneg (Real.cos k₃)]
    have hb : |4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)| ≤ 16 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp h12).1, (abs_le.mp h12).2,
        (abs_le.mp h23).1, (abs_le.mp h23).2, (abs_le.mp h13).1, (abs_le.mp h13).2]
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb j
  have hcont_k2 : ∀ j : ℕ, Continuous (fun p : ℝ × ℝ =>
      ∫ k₃ in (-Real.pi)..Real.pi,
        (4 + 4 * (Real.cos p.1 * Real.cos p.2 + Real.cos p.2 * Real.cos k₃ + Real.cos p.1 * Real.cos k₃)) ^ j) := fun j =>
    continuous_parametric_intervalIntegral (by linarith [Real.pi_pos]) (by fun_prop)
      (fun p k₃ => hbd_k3 j p.1 p.2 k₃)
  have hint2 : ∀ k₁ : ℝ,
      ∫ k₂ in (-Real.pi)..Real.pi,
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (-4 : ℝ) ^ (n - j)) *
            ∫ k₃ in (-Real.pi)..Real.pi,
              (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (-4 : ℝ) ^ (n - j)) *
          ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
            (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j := by
    intro k₁
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    · intro j _
      exact (continuous_const.mul ((hcont_k2 j).comp (Continuous.prodMk_right k₁))).intervalIntegrable _ _
  simp_rw [hint2]
  have hcont_k1 : ∀ j : ℕ, Continuous (fun k₁ : ℝ =>
      ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
        (4 + 4 * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) ^ j) := fun j =>
    continuous_parametric_intervalIntegral (by linarith [Real.pi_pos]) (hcont_k2 j)
      (fun k₁ k₂ => norm_intervalIntegral_le_const (by linarith [Real.pi_pos]) (by fun_prop)
        (fun k₃ => hbd_k3 j k₁ k₂ k₃))
  rw [intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_left_comm, diamond_moment j]
  · intro j _
    exact (continuous_const.mul (hcont_k1 j)).intervalIntegrable _ _

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  have h9 := h (1 / 9 : ℝ) (by norm_num)
  let a : ℕ → ℕ := fun n =>
    (2 * n).choose n *
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j)
  have ha_le : ∀ n : ℕ, (a n : ℝ) ≤ (64 : ℝ) ^ n := by
    intro n
    have hch : ∀ m : ℕ, (2 * m).choose m ≤ 4 ^ m := by
      intro m
      have h1 := Nat.choose_le_two_pow (2 * m) m
      calc (2 * m).choose m ≤ 2 ^ (2 * m) := h1
        _ = (2 ^ 2) ^ m := pow_mul 2 2 m
        _ = 4 ^ m := by norm_num
    have hsum_le : ∑ j ∈ Finset.range (n + 1),
        (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j) ≤
        4 ^ n * (2 * n).choose n := by
      calc ∑ j ∈ Finset.range (n + 1),
            (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j)
          ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 * (4 ^ j * 4 ^ (n - j)) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_range] at hj
            have h2j : (2 * j).choose j ≤ 4 ^ j := hch j
            have h2nj : (2 * n - 2 * j).choose (n - j) ≤ 4 ^ (n - j) := by
              have : 2 * n - 2 * j = 2 * (n - j) := by omega
              rw [this]; exact hch (n - j)
            calc (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j)
                = (n.choose j) ^ 2 * ((2 * j).choose j * (2 * n - 2 * j).choose (n - j)) := by ring
              _ ≤ (n.choose j) ^ 2 * (4 ^ j * 4 ^ (n - j)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul h2j h2nj)
        _ = ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 * 4 ^ n := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ = 4 ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j) ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
        _ = 4 ^ n * (2 * n).choose n := by rw [Nat.sum_range_choose_sq n]
    have hnat : a n ≤ 64 ^ n := by
      calc a n = (2 * n).choose n * ∑ j ∈ Finset.range (n + 1),
              (n.choose j) ^ 2 * (2 * j).choose j * (2 * n - 2 * j).choose (n - j) := rfl
        _ ≤ 4 ^ n * (4 ^ n * 4 ^ n) :=
            Nat.mul_le_mul (hch n) (le_trans hsum_le (Nat.mul_le_mul_left _ (hch n)))
        _ = (4 * (4 * 4)) ^ n := by rw [← mul_pow, ← mul_pow]
        _ = 64 ^ n := by norm_num
    exact_mod_cast hnat
  have hsumm : Summable (fun n : ℕ => (a n : ℝ) * ((1 / 9 : ℝ) ^ 2) ^ n) := by
    have hgeom : Summable (fun n : ℕ => (64 / 81 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    calc (a n : ℝ) * ((1 / 9 : ℝ) ^ 2) ^ n
        ≤ (64 : ℝ) ^ n * (1 / 81 : ℝ) ^ n := by
          have h1 : (1 / 9 : ℝ) ^ 2 = 1 / 81 := by norm_num
          rw [h1]
          exact mul_le_mul_of_nonneg_right (ha_le n) (by positivity)
      _ = (64 * (1 / 81 : ℝ)) ^ n := (mul_pow 64 (1 / 81) n).symm
      _ = (64 / 81 : ℝ) ^ n := by norm_num
  have hrhs_gt : (9 / 8 : ℝ) <
      ∑' n : ℕ, (a n : ℝ) * ((1 / 9 : ℝ) ^ 2) ^ n := by
    have h4 : ∑ n ∈ Finset.range 4, (a n : ℝ) * ((1 / 9 : ℝ) ^ 2) ^ n ≤
        ∑' n : ℕ, (a n : ℝ) * ((1 / 9 : ℝ) ^ 2) ^ n :=
      hsumm.sum_le_tsum (Finset.range 4) (fun n _ => by positivity)
    have ha0 : a 0 = 1 := by decide
    have ha1 : a 1 = 8 := by decide
    have ha2 : a 2 = 168 := by decide
    have ha3 : a 3 = 5120 := by decide
    have hval : ∑ n ∈ Finset.range 4, (a n : ℝ) * ((1 / 9 : ℝ) ^ 2) ^ n = 602657 / 531441 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha0, ha1, ha2, ha3]
      norm_num
    linarith
  have hlam_bound : ∀ k₁ k₂ k₃ k₄ : ℝ,
      |Real.cos k₁ * Real.cos k₂ * Real.cos k₃ * Real.cos k₄ +
       Real.sin k₁ * Real.sin k₂ * Real.sin k₃ * Real.sin k₄| ≤ 1 := by
    intro k₁ k₂ k₃ k₄
    have hcs : (Real.cos k₁ * Real.cos k₂ * Real.cos k₃ * Real.cos k₄ +
        Real.sin k₁ * Real.sin k₂ * Real.sin k₃ * Real.sin k₄) ^ 2 ≤
        ((Real.cos k₁ * Real.cos k₂) ^ 2 + (Real.sin k₁ * Real.sin k₂) ^ 2) *
        ((Real.cos k₃ * Real.cos k₄) ^ 2 + (Real.sin k₃ * Real.sin k₄) ^ 2) := by
      nlinarith [sq_nonneg (Real.cos k₁ * Real.cos k₂ * (Real.sin k₃ * Real.sin k₄) -
        Real.sin k₁ * Real.sin k₂ * (Real.cos k₃ * Real.cos k₄))]
    have h12 : (Real.cos k₁ * Real.cos k₂) ^ 2 + (Real.sin k₁ * Real.sin k₂) ^ 2 ≤ 1 := by
      have h1 := Real.sin_sq_add_cos_sq k₁
      have h2 := Real.sin_sq_add_cos_sq k₂
      nlinarith [sq_nonneg (Real.cos k₁), sq_nonneg (Real.sin k₁),
        sq_nonneg (Real.cos k₂), sq_nonneg (Real.sin k₂)]
    have h34 : (Real.cos k₃ * Real.cos k₄) ^ 2 + (Real.sin k₃ * Real.sin k₄) ^ 2 ≤ 1 := by
      have h3 := Real.sin_sq_add_cos_sq k₃
      have h4 := Real.sin_sq_add_cos_sq k₄
      nlinarith [sq_nonneg (Real.cos k₃), sq_nonneg (Real.sin k₃),
        sq_nonneg (Real.cos k₄), sq_nonneg (Real.sin k₄)]
    have hsq1 : (Real.cos k₁ * Real.cos k₂ * Real.cos k₃ * Real.cos k₄ +
        Real.sin k₁ * Real.sin k₂ * Real.sin k₃ * Real.sin k₄) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (Real.cos k₁ * Real.cos k₂), sq_nonneg (Real.sin k₁ * Real.sin k₂),
        sq_nonneg (Real.cos k₃ * Real.cos k₄), sq_nonneg (Real.sin k₃ * Real.sin k₄)]
    rw [← sq_abs] at hsq1
    nlinarith [abs_nonneg (Real.cos k₁ * Real.cos k₂ * Real.cos k₃ * Real.cos k₄ +
      Real.sin k₁ * Real.sin k₂ * Real.sin k₃ * Real.sin k₄)]
  let g4 : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ := fun p =>
    (1 - (1 / 9 : ℝ) * (Real.cos p.1.1.1 * Real.cos p.1.1.2 * Real.cos p.1.2 * Real.cos p.2 +
      Real.sin p.1.1.1 * Real.sin p.1.1.2 * Real.sin p.1.2 * Real.sin p.2))⁻¹
  have hg4_pos : ∀ p : ((ℝ × ℝ) × ℝ) × ℝ, 8 / 9 ≤ 1 - (1 / 9 : ℝ) *
      (Real.cos p.1.1.1 * Real.cos p.1.1.2 * Real.cos p.1.2 * Real.cos p.2 +
       Real.sin p.1.1.1 * Real.sin p.1.1.2 * Real.sin p.1.2 * Real.sin p.2) := fun p => by
    have hu := abs_le.mp (hlam_bound p.1.1.1 p.1.1.2 p.1.2 p.2)
    linarith
  have hg4_le : ∀ p, g4 p ≤ 9 / 8 := fun p => by
    dsimp only [g4]
    have hp := hg4_pos p
    exact (inv_le_iff_one_le_mul₀' (by linarith)).mpr (by linarith)
  have hg4_nn : ∀ p, 0 ≤ g4 p := fun p => by
    dsimp only [g4]
    have hp := hg4_pos p
    exact inv_nonneg.mpr (by linarith)
  have hg4_norm : ∀ p, ‖g4 p‖ ≤ 9 / 8 := fun p => by
    rw [Real.norm_of_nonneg (hg4_nn p)]; exact hg4_le p
  have hg4_cont : Continuous g4 := by
    dsimp only [g4]
    apply Continuous.inv₀
    · have hc1 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.cos p.1.1.1) :=
        Real.continuous_cos.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
      have hc2 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.cos p.1.1.2) :=
        Real.continuous_cos.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
      have hc3 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.cos p.1.2) :=
        Real.continuous_cos.comp (continuous_snd.comp continuous_fst)
      have hc4 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.cos p.2) :=
        Real.continuous_cos.comp continuous_snd
      have hs1 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.sin p.1.1.1) :=
        Real.continuous_sin.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
      have hs2 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.sin p.1.1.2) :=
        Real.continuous_sin.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
      have hs3 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.sin p.1.2) :=
        Real.continuous_sin.comp (continuous_snd.comp continuous_fst)
      have hs4 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Real.sin p.2) :=
        Real.continuous_sin.comp continuous_snd
      exact continuous_const.sub (continuous_const.mul
        ((((hc1.mul hc2).mul hc3).mul hc4).add (((hs1.mul hs2).mul hs3).mul hs4)))
    · intro p; exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8 / 9) (hg4_pos p)).ne'
  have hpi_nn : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  let g3 : ((ℝ × ℝ) × ℝ) → ℝ := fun p => ∫ k₄ in (0 : ℝ)..Real.pi, g4 (p, k₄)
  have hg3_cont : Continuous g3 :=
    continuous_parametric_intervalIntegral hpi_nn hg4_cont (fun p k₄ => hg4_norm (p, k₄))
  have hg3_norm : ∀ p, ‖g3 p‖ ≤ Real.pi * (9 / 8) := fun p => by
    have h := norm_intervalIntegral_le_const hpi_nn (hg4_cont.comp (Continuous.prodMk_right p))
      (fun k₄ => hg4_norm (p, k₄))
    simpa [g3] using h
  let g2 : (ℝ × ℝ) → ℝ := fun p => ∫ k₃ in (0 : ℝ)..Real.pi, g3 (p, k₃)
  have hg2_cont : Continuous g2 :=
    continuous_parametric_intervalIntegral hpi_nn hg3_cont (fun p k₃ => hg3_norm (p, k₃))
  have hg2_norm : ∀ p, ‖g2 p‖ ≤ Real.pi * (Real.pi * (9 / 8)) := fun p => by
    have h := norm_intervalIntegral_le_const hpi_nn (hg3_cont.comp (Continuous.prodMk_right p))
      (fun k₃ => hg3_norm (p, k₃))
    simpa [g2] using h
  let g1 : ℝ → ℝ := fun k₁ => ∫ k₂ in (0 : ℝ)..Real.pi, g2 (k₁, k₂)
  have hg1_cont : Continuous g1 :=
    continuous_parametric_intervalIntegral hpi_nn hg2_cont (fun k₁ k₂ => hg2_norm (k₁, k₂))
  have hg1_le : ∀ k₁, g1 k₁ ≤ Real.pi ^ 3 * (9 / 8) := fun k₁ => by
    have h := norm_intervalIntegral_le_const hpi_nn (hg2_cont.comp (Continuous.prodMk_right k₁))
      (fun k₂ => hg2_norm (k₁, k₂))
    have hle : g1 k₁ ≤ Real.pi * (Real.pi * (Real.pi * (9 / 8))) :=
      le_trans (le_abs_self _) (by simpa [g1, Real.norm_eq_abs] using h)
    have hpow : Real.pi * (Real.pi * (Real.pi * (9 / 8))) = Real.pi ^ 3 * (9 / 8) := by ring
    linarith
  have hlhs_le : (1 / Real.pi ^ 4) * ∫ k₁ in (0 : ℝ)..Real.pi, g1 k₁ ≤ 9 / 8 := by
    have hint_le : ∫ k₁ in (0 : ℝ)..Real.pi, g1 k₁ ≤ Real.pi ^ 4 * (9 / 8) := by
      calc ∫ k₁ in (0 : ℝ)..Real.pi, g1 k₁
          ≤ ∫ _ in (0 : ℝ)..Real.pi, (Real.pi ^ 3 * (9 / 8) : ℝ) :=
            intervalIntegral.integral_mono_on hpi_nn (hg1_cont.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) (fun k₁ _ => hg1_le k₁)
        _ = Real.pi ^ 4 * (9 / 8) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hpi4 : 0 < Real.pi ^ 4 := by positivity
    calc (1 / Real.pi ^ 4) * ∫ k₁ in (0 : ℝ)..Real.pi, g1 k₁
        ≤ (1 / Real.pi ^ 4) * (Real.pi ^ 4 * (9 / 8)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 9 / 8 := by field_simp [hpi4.ne']
  change (1 / Real.pi ^ 4) * ∫ k₁ in (0 : ℝ)..Real.pi, g1 k₁ =
    ∑' n : ℕ, (a n : ℝ) * ((1 / 9 : ℝ) ^ 2) ^ n at h9
  linarith

end Audit.A3420
