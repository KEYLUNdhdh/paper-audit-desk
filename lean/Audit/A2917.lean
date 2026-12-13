import Mathlib

set_option autoImplicit false

namespace Audit.A2917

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
  ∀ (P Q g₁ g₂ f : ℝ → ℝ),
    ContDiff ℝ 1 P → ContDiff ℝ 1 Q →
    ContDiff ℝ 3 g₁ → ContDiff ℝ 3 g₂ → ContDiff ℝ 3 f →
    LinearIndependent ℝ ![g₁, g₂] →
    (∀ x, deriv (deriv g₁) x + P x * deriv g₁ x + Q x * g₁ x = 0) →
    (∀ x, deriv (deriv g₂) x + P x * deriv g₂ x + Q x * g₂ x = 0) →
    ((∀ x, deriv (deriv (deriv f)) x + 3 * P x * deriv (deriv f) x +
        (2 * P x ^ 2 + deriv P x + 4 * Q x) * deriv f x +
        (4 * P x * Q x + 2 * deriv Q x) * f x = 0) ↔
      ∃ A B C : ℝ, ∀ x, f x = A * g₁ x ^ 2 + B * g₁ x * g₂ x + C * g₂ x ^ 2)

def claim_8 : Prop :=
  ∀ z : ℝ, |z| < 1 →
    (1 / Real.pi ^ 3) *
      ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, ∫ k₃ in (0 : ℝ)..Real.pi,
        (1 - z * (Real.cos k₁ * Real.cos k₂ * Real.cos k₃))⁻¹ =
    (∑' n : ℕ,
      ((ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 4 : ℝ)) /
        ((ascPochhammer ℝ n).eval (1 : ℝ) * (n.factorial : ℝ)) * (z ^ 2) ^ n) ^ 2

def claim_9 : Prop :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - Real.cos k₁ * Real.cos k₂ * Real.cos k₃)⁻¹ =
  (1 / ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.pi ^ 4)) * (Real.Gamma (1 / 4 : ℝ)) ^ 4

def claim_10 : Prop :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃))⁻¹ =
  (9 / (4 * Real.pi ^ 3)) * (Real.Gamma (1 / 3 : ℝ)) ^ 6

def claim_11 : Prop :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
      (1 - (1 / 4 : ℝ) * (1 + (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ +
        Real.cos k₁ * Real.cos k₃)))⁻¹ =
  (3 / Real.pi ^ 3) * (Real.Gamma (1 / 3 : ℝ)) ^ 6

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

private lemma ode3_zero_of_ivp_zero (a b c h : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hh : ContDiff ℝ 3 h)
    (hode : ∀ x, deriv (deriv (deriv h)) x + a x * deriv (deriv h) x + b x * deriv h x + c x * h x = 0)
    (h0 : h 0 = 0) (h1 : deriv h 0 = 0) (h2 : deriv (deriv h) 0 = 0) :
    ∀ x, h x = 0 := by
  have hd1 : ContDiff ℝ 2 (deriv h) := (contDiff_succ_iff_deriv (n := 2)).mp hh |>.2.2
  have hd2 : ContDiff ℝ 1 (deriv (deriv h)) := (contDiff_succ_iff_deriv (n := 1)).mp hd1 |>.2.2
  have dh0 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have dh1 : Differentiable ℝ (deriv h) := hd1.differentiable (by norm_num)
  have dh2 : Differentiable ℝ (deriv (deriv h)) := hd2.differentiable (by norm_num)
  intro x₀
  set R : ℝ := |x₀| + 1
  have hR : 0 < R := by positivity
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) ha.continuousOn
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) hb.continuousOn
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) hc.continuousOn
  set M : ℝ := max 0 (max Ma (max Mb Mc))
  have hM0 : 0 ≤ M := le_max_left _ _
  have habd : ∀ t ∈ Set.Icc (-R) R, |a t| ≤ M ∧ |b t| ≤ M ∧ |c t| ≤ M := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMa t ht)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMb t ht)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMc t ht)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  set E : ℝ → ℝ := fun t => h t ^ 2 + deriv h t ^ 2 + deriv (deriv h) t ^ 2
  have hE_deriv : ∀ t, HasDerivAt E
      (2 * h t * deriv h t + 2 * deriv h t * deriv (deriv h) t +
       2 * deriv (deriv h) t * deriv (deriv (deriv h)) t) t := by
    intro t
    have d0 : HasDerivAt (fun s => h s ^ 2) (2 * h t * deriv h t) t := by
      have := (dh0 t).hasDerivAt.pow 2; convert this using 1; ring
    have d1 : HasDerivAt (fun s => deriv h s ^ 2) (2 * deriv h t * deriv (deriv h) t) t := by
      have := (dh1 t).hasDerivAt.pow 2; convert this using 1; ring
    have d2 : HasDerivAt (fun s => deriv (deriv h) s ^ 2)
        (2 * deriv (deriv h) t * deriv (deriv (deriv h)) t) t := by
      have := (dh2 t).hasDerivAt.pow 2; convert this using 1; ring
    exact (d0.add d1).add d2
  set K : ℝ := 2 + 4 * M
  have hE_bound : ∀ t ∈ Set.Icc (-R) R,
      -(K * E t) ≤ 2 * h t * deriv h t + 2 * deriv h t * deriv (deriv h) t +
        2 * deriv (deriv h) t * deriv (deriv (deriv h)) t ∧
      2 * h t * deriv h t + 2 * deriv h t * deriv (deriv h) t +
        2 * deriv (deriv h) t * deriv (deriv (deriv h)) t ≤ K * E t := by
    intro t ht
    obtain ⟨haM, hbM, hcM⟩ := habd t ht
    have h3 : deriv (deriv (deriv h)) t =
        -(a t * deriv (deriv h) t + b t * deriv h t + c t * h t) := by linarith [hode t]
    rw [h3]
    set u := h t
    set v := deriv h t
    set w := deriv (deriv h) t
    have hE_eq : E t = u ^ 2 + v ^ 2 + w ^ 2 := rfl
    rw [hE_eq]
    have ha_lo : -M ≤ a t := (abs_le.mp haM).1
    have ha_hi : a t ≤ M := (abs_le.mp haM).2
    have hb_lo : -M ≤ b t := (abs_le.mp hbM).1
    have hb_hi : b t ≤ M := (abs_le.mp hbM).2
    have hc_lo : -M ≤ c t := (abs_le.mp hcM).1
    have hc_hi : c t ≤ M := (abs_le.mp hcM).2
    have hbv : |b t * (v * w)| ≤ M * ((v ^ 2 + w ^ 2) / 2) := by
      rw [abs_mul]
      have hvw : |v * w| ≤ (v ^ 2 + w ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v - w), sq_nonneg (v + w)]
      exact mul_le_mul hbM hvw (abs_nonneg _) hM0
    have hcu : |c t * (u * w)| ≤ M * ((u ^ 2 + w ^ 2) / 2) := by
      rw [abs_mul]
      have huw : |u * w| ≤ (u ^ 2 + w ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u - w), sq_nonneg (u + w)]
      exact mul_le_mul hcM huw (abs_nonneg _) hM0
    have hb1 := (abs_le.mp hbv).1
    have hb2 := (abs_le.mp hbv).2
    have hc1 := (abs_le.mp hcu).1
    have hc2 := (abs_le.mp hcu).2
    dsimp only [K]
    constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v), sq_nonneg (v - w),
      sq_nonneg (v + w), sq_nonneg u, sq_nonneg v, sq_nonneg w]
  have hE0 : E 0 = 0 := by simp [E, h0, h1, h2]
  have hE_zero : E x₀ = 0 := by
    have hEnn : 0 ≤ E x₀ := by dsimp [E]; positivity
    rcases le_total 0 x₀ with hxpos | hxneg
    · have hanti : AntitoneOn (fun t => Real.exp (-K * t) * E t) (Set.Icc 0 R) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R) ?_ ?_ ?_
        · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (fun t _ => (hE_deriv t).continuousAt.continuousWithinAt)
        · intro t _
          have hd : HasDerivAt (fun s => Real.exp (-K * s)) (-K * Real.exp (-K * t)) t := by
            have h1 := ((hasDerivAt_id t).const_mul (-K)).exp
            change HasDerivAt (fun s => Real.exp (-K * s)) _ t at h1
            convert h1 using 1; simp only [id]; ring
          exact (hd.mul (hE_deriv t)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (-R) R := by
            have hmem := interior_subset ht
            exact ⟨by linarith [hmem.1, hR], hmem.2⟩
          have hd : HasDerivAt (fun s => Real.exp (-K * s) * E s)
              (Real.exp (-K * t) *
                ((2 * h t * deriv h t + 2 * deriv h t * deriv (deriv h) t +
                  2 * deriv (deriv h) t * deriv (deriv (deriv h)) t) - K * E t)) t := by
            have he : HasDerivAt (fun s => Real.exp (-K * s)) (-K * Real.exp (-K * t)) t := by
              have h1 := ((hasDerivAt_id t).const_mul (-K)).exp
              change HasDerivAt (fun s => Real.exp (-K * s)) _ t at h1
              convert h1 using 1; simp only [id]; ring
            convert he.mul (hE_deriv t) using 1; ring
          rw [hd.deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hE_bound t ht').2])
      have hle := hanti ⟨le_rfl, hR.le⟩ ⟨hxpos, by dsimp [R]; linarith [le_abs_self x₀]⟩ hxpos
      simp only [mul_zero, Real.exp_zero, hE0] at hle
      have : E x₀ ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
      linarith
    · have hmono : MonotoneOn (fun t => Real.exp (K * t) * E t) (Set.Icc (-R) 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-R) 0) ?_ ?_ ?_
        · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (fun t _ => (hE_deriv t).continuousAt.continuousWithinAt)
        · intro t _
          have hd : HasDerivAt (fun s => Real.exp (K * s)) (K * Real.exp (K * t)) t := by
            have h1 := ((hasDerivAt_id t).const_mul K).exp
            change HasDerivAt (fun s => Real.exp (K * s)) _ t at h1
            convert h1 using 1; simp only [id]; ring
          exact (hd.mul (hE_deriv t)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc (-R) R := by
            have hmem := interior_subset ht
            exact ⟨hmem.1, by linarith [hmem.2, hR]⟩
          have hd : HasDerivAt (fun s => Real.exp (K * s) * E s)
              (Real.exp (K * t) *
                ((2 * h t * deriv h t + 2 * deriv h t * deriv (deriv h) t +
                  2 * deriv (deriv h) t * deriv (deriv (deriv h)) t) + K * E t)) t := by
            have he : HasDerivAt (fun s => Real.exp (K * s)) (K * Real.exp (K * t)) t := by
              have h1 := ((hasDerivAt_id t).const_mul K).exp
              change HasDerivAt (fun s => Real.exp (K * s)) _ t at h1
              convert h1 using 1; simp only [id]; ring
            convert he.mul (hE_deriv t) using 1; ring
          rw [hd.deriv]
          exact mul_nonneg (Real.exp_pos _).le (by linarith [(hE_bound t ht').1])
      have hle := hmono ⟨by dsimp [R]; linarith [neg_le_abs x₀], hxneg⟩ ⟨by linarith, le_rfl⟩ hxneg
      simp only [mul_zero, Real.exp_zero, hE0] at hle
      have : E x₀ ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
      linarith
  have hsq0 : h x₀ ^ 2 = 0 := by
    dsimp [E] at hE_zero
    nlinarith [sq_nonneg (h x₀), sq_nonneg (deriv h x₀), sq_nonneg (deriv (deriv h) x₀)]
  exact sq_eq_zero_iff.mp hsq0

private lemma ode2_zero_of_ivp_zero (P Q h : ℝ → ℝ)
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) (hh : ContDiff ℝ 3 h)
    (hode : ∀ x, deriv (deriv h) x + P x * deriv h x + Q x * h x = 0)
    (h0 : h 0 = 0) (h1 : deriv h 0 = 0) :
    ∀ x, h x = 0 := by
  have h2 : deriv (deriv h) 0 = 0 := by
    have := hode 0
    rw [h0, h1, mul_zero, mul_zero, add_zero, add_zero] at this
    exact this
  have hd1 : ContDiff ℝ 2 (deriv h) := (contDiff_succ_iff_deriv (n := 2)).mp hh |>.2.2
  have dh0 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have dh1 : Differentiable ℝ (deriv h) := hd1.differentiable (by norm_num)
  have dP : Differentiable ℝ P := hP.differentiable (by norm_num)
  have dQ : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hP' : Continuous (deriv P) := ((contDiff_succ_iff_deriv (n := 0)).mp hP).2.2.continuous
  have hQ' : Continuous (deriv Q) := ((contDiff_succ_iff_deriv (n := 0)).mp hQ).2.2.continuous
  have hode3 : ∀ x, deriv (deriv (deriv h)) x + P x * deriv (deriv h) x +
      (deriv P x + Q x) * deriv h x + deriv Q x * h x = 0 := by
    intro x
    have hrew : deriv (deriv h) = fun t => -(P t * deriv h t + Q t * h t) := by
      funext t; linarith [hode t]
    rw [hrew]
    have hd : HasDerivAt (fun t => -(P t * deriv h t + Q t * h t))
        (-(deriv P x * deriv h x + P x * deriv (deriv h) x +
          (deriv Q x * h x + Q x * deriv h x))) x := by
      have ha := (dP x).hasDerivAt.mul (dh1 x).hasDerivAt
      have hb := (dQ x).hasDerivAt.mul (dh0 x).hasDerivAt
      have hc := (ha.add hb).neg
      change HasDerivAt (fun t => -(P t * deriv h t + Q t * h t)) _ x at hc
      exact hc
    rw [hd.deriv, ← hrew]
    ring
  exact ode3_zero_of_ivp_zero P (fun t => deriv P t + Q t) (deriv Q) h
    hP.continuous (hP'.add hQ.continuous) hQ' hh hode3 h0 h1 h2

theorem prove_claim_7 : claim_7 := by
  intro P Q g₁ g₂ f hP hQ hg₁ hg₂ hf hlin ode₁ ode₂
  have hcd_d : ∀ (g : ℝ → ℝ), ContDiff ℝ 3 g →
      Differentiable ℝ g ∧ Differentiable ℝ (deriv g) ∧ Differentiable ℝ (deriv (deriv g)) := by
    intro g hg
    have h1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv (n := 2)).mp hg |>.2.2
    have h2 : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv (n := 1)).mp h1 |>.2.2
    exact ⟨hg.differentiable (by norm_num), h1.differentiable (by norm_num), h2.differentiable (by norm_num)⟩
  have ⟨dg1, ddg1, dddg1⟩ := hcd_d g₁ hg₁
  have ⟨dg2, ddg2, dddg2⟩ := hcd_d g₂ hg₂
  have dP : Differentiable ℝ P := hP.differentiable (by norm_num)
  have dQ : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hprod : ∀ (u v : ℝ → ℝ),
      Differentiable ℝ u → Differentiable ℝ (deriv u) → Differentiable ℝ (deriv (deriv u)) →
      Differentiable ℝ v → Differentiable ℝ (deriv v) → Differentiable ℝ (deriv (deriv v)) →
      (∀ t, deriv (deriv u) t + P t * deriv u t + Q t * u t = 0) →
      (∀ t, deriv (deriv v) t + P t * deriv v t + Q t * v t = 0) →
      ∀ x,
      let w : ℝ → ℝ := fun t => u t * v t
      deriv (deriv (deriv w)) x + 3 * P x * deriv (deriv w) x +
        (2 * P x ^ 2 + deriv P x + 4 * Q x) * deriv w x +
        (4 * P x * Q x + 2 * deriv Q x) * w x = 0 := by
    intro u v du ddu dddu dv ddv dddv odeu odev x
    dsimp only
    have hw1 : deriv (fun t => u t * v t) = fun t => deriv u t * v t + u t * deriv v t := by
      funext t; exact deriv_mul (du t) (dv t)
    have hw2 : deriv (deriv (fun t => u t * v t)) =
        fun t => -P t * (deriv u t * v t + u t * deriv v t) - 2 * Q t * (u t * v t) + 2 * (deriv u t * deriv v t) := by
      rw [hw1]
      funext t
      have h := deriv_add ((ddu t).mul (dv t)) ((du t).mul (ddv t))
      rw [deriv_mul (ddu t) (dv t), deriv_mul (du t) (ddv t)] at h
      have hu2 : deriv (deriv u) t = -P t * deriv u t - Q t * u t := by linarith [odeu t]
      have hv2 : deriv (deriv v) t = -P t * deriv v t - Q t * v t := by linarith [odev t]
      change deriv (deriv u * v + u * deriv v) t = _
      rw [h, hu2, hv2]; ring
    have hw3 : deriv (deriv (deriv (fun t => u t * v t))) x =
        (-deriv P x * (deriv u x * v x + u x * deriv v x) +
         -P x * (-P x * (deriv u x * v x + u x * deriv v x) - 2 * Q x * (u x * v x) + 2 * (deriv u x * deriv v x))) -
        (2 * deriv Q x * (u x * v x) + 2 * Q x * (deriv u x * v x + u x * deriv v x)) +
        2 * ((-P x * deriv u x - Q x * u x) * deriv v x + deriv u x * (-P x * deriv v x - Q x * v x)) := by
      rw [hw2]
      have hda : DifferentiableAt ℝ (fun t => deriv u t * v t + u t * deriv v t) x :=
        ((ddu x).mul (dv x)).add ((du x).mul (ddv x))
      have hdb : DifferentiableAt ℝ (fun t => u t * v t) x := (du x).mul (dv x)
      have hdc : DifferentiableAt ℝ (fun t => deriv u t * deriv v t) x := (ddu x).mul (ddv x)
      have h1 : HasDerivAt (fun t => deriv u t * v t + u t * deriv v t)
          (-P x * (deriv u x * v x + u x * deriv v x) - 2 * Q x * (u x * v x) + 2 * (deriv u x * deriv v x)) x := by
        have := congrFun hw2 x
        rw [hw1] at this
        rw [← this]
        exact hda.hasDerivAt
      have h2 : HasDerivAt (fun t => u t * v t) (deriv u x * v x + u x * deriv v x) x := by
        rw [← congrFun hw1 x]; exact hdb.hasDerivAt
      have h3 : HasDerivAt (fun t => deriv u t * deriv v t)
          ((-P x * deriv u x - Q x * u x) * deriv v x + deriv u x * (-P x * deriv v x - Q x * v x)) x := by
        have h := (ddu x).hasDerivAt.mul (ddv x).hasDerivAt
        have hu2 : deriv (deriv u) x = -P x * deriv u x - Q x * u x := by linarith [odeu x]
        have hv2 : deriv (deriv v) x = -P x * deriv v x - Q x * v x := by linarith [odev x]
        rwa [hu2, hv2] at h
      have hP' := (dP x).hasDerivAt.neg
      have hQ' := (dQ x).hasDerivAt.const_mul 2
      have htot := ((hP'.mul h1).sub (hQ'.mul h2)).add (h3.const_mul 2)
      have hfn : (fun t => -P t * (deriv u t * v t + u t * deriv v t) - 2 * Q t * (u t * v t) +
          2 * (deriv u t * deriv v t)) =
          (((-P * fun t => deriv u t * v t + u t * deriv v t) -
            (fun y => 2 * Q y) * fun t => u t * v t) + fun y => 2 * (deriv u y * deriv v y)) := by
        funext t
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
      rw [hfn, htot.deriv]
      simp only [Pi.neg_apply]
    rw [hw3, congrFun hw2 x, congrFun hw1 x]
    ring
  have hcomb_ode : ∀ (A B C : ℝ) (x : ℝ),
      let F : ℝ → ℝ := fun t => A * g₁ t ^ 2 + B * g₁ t * g₂ t + C * g₂ t ^ 2
      deriv (deriv (deriv F)) x + 3 * P x * deriv (deriv F) x +
        (2 * P x ^ 2 + deriv P x + 4 * Q x) * deriv F x +
        (4 * P x * Q x + 2 * deriv Q x) * F x = 0 := by
    intro A B C x
    dsimp only
    let w1 : ℝ → ℝ := fun t => g₁ t * g₁ t
    let w2 : ℝ → ℝ := fun t => g₁ t * g₂ t
    let w3 : ℝ → ℝ := fun t => g₂ t * g₂ t
    have hfeq : (fun t => A * g₁ t ^ 2 + B * g₁ t * g₂ t + C * g₂ t ^ 2) =
        fun t => A * w1 t + B * w2 t + C * w3 t := by funext t; dsimp [w1, w2, w3]; ring
    have hw1cd : ContDiff ℝ 3 w1 := hg₁.mul hg₁
    have hw2cd : ContDiff ℝ 3 w2 := hg₁.mul hg₂
    have hw3cd : ContDiff ℝ 3 w3 := hg₂.mul hg₂
    have ⟨dw1, ddw1, dddw1⟩ := hcd_d w1 hw1cd
    have ⟨dw2, ddw2, dddw2⟩ := hcd_d w2 hw2cd
    have ⟨dw3, ddw3, dddw3⟩ := hcd_d w3 hw3cd
    have hlin1 : ∀ t, deriv (fun s => A * w1 s + B * w2 s + C * w3 s) t =
        A * deriv w1 t + B * deriv w2 t + C * deriv w3 t := by
      intro t
      have h := ((dw1 t).hasDerivAt.const_mul A).add ((dw2 t).hasDerivAt.const_mul B) |>.add ((dw3 t).hasDerivAt.const_mul C)
      exact h.deriv
    have hlin2 : ∀ t, deriv (deriv (fun s => A * w1 s + B * w2 s + C * w3 s)) t =
        A * deriv (deriv w1) t + B * deriv (deriv w2) t + C * deriv (deriv w3) t := by
      intro t
      rw [show deriv (fun s => A * w1 s + B * w2 s + C * w3 s) =
          fun s => A * deriv w1 s + B * deriv w2 s + C * deriv w3 s from funext hlin1]
      have h := ((ddw1 t).hasDerivAt.const_mul A).add ((ddw2 t).hasDerivAt.const_mul B) |>.add ((ddw3 t).hasDerivAt.const_mul C)
      exact h.deriv
    have hlin3 : deriv (deriv (deriv (fun s => A * w1 s + B * w2 s + C * w3 s))) x =
        A * deriv (deriv (deriv w1)) x + B * deriv (deriv (deriv w2)) x + C * deriv (deriv (deriv w3)) x := by
      rw [show deriv (deriv (fun s => A * w1 s + B * w2 s + C * w3 s)) =
          fun s => A * deriv (deriv w1) s + B * deriv (deriv w2) s + C * deriv (deriv w3) s from funext hlin2]
      have h := ((dddw1 x).hasDerivAt.const_mul A).add ((dddw2 x).hasDerivAt.const_mul B) |>.add ((dddw3 x).hasDerivAt.const_mul C)
      exact h.deriv
    rw [hfeq, hlin3, hlin2 x, hlin1 x]
    have e1 := hprod g₁ g₁ dg1 ddg1 dddg1 dg1 ddg1 dddg1 ode₁ ode₁ x
    have e2 := hprod g₁ g₂ dg1 ddg1 dddg1 dg2 ddg2 dddg2 ode₁ ode₂ x
    have e3 := hprod g₂ g₂ dg2 ddg2 dddg2 dg2 ddg2 dddg2 ode₂ ode₂ x
    dsimp only [w1, w2, w3] at e1 e2 e3 ⊢
    linear_combination A * e1 + B * e2 + C * e3
  constructor
  · intro hode_f
    set α := g₁ 0
    set β := deriv g₁ 0
    set γ := g₂ 0
    set δ := deriv g₂ 0
    set W := α * δ - β * γ
    have hW : W ≠ 0 := by
      intro hW0
      have hlin_comb : ∀ c : ℝ, (∀ x, g₂ x - c * g₁ x = 0) → False := by
        intro c hc
        have hzero : ∑ i : Fin 2, (![-c, (1 : ℝ)] i) • (![g₁, g₂] i) = 0 := by
          funext x
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linarith [hc x]
        have h10 := Fintype.linearIndependent_iff.mp hlin ![-c, 1] hzero 1
        norm_num at h10
      have hsub_ode : ∀ c : ℝ,
          ContDiff ℝ 3 (fun x => g₂ x - c * g₁ x) ∧
          (∀ x, deriv (fun t => g₂ t - c * g₁ t) x = deriv g₂ x - c * deriv g₁ x) ∧
          (∀ x, deriv (deriv (fun t => g₂ t - c * g₁ t)) x +
            P x * deriv (fun t => g₂ t - c * g₁ t) x +
            Q x * (g₂ x - c * g₁ x) = 0) := by
        intro c
        have hcd : ContDiff ℝ 3 (fun x => g₂ x - c * g₁ x) := hg₂.sub (contDiff_const.mul hg₁)
        have hd1 : ∀ x, deriv (fun t => g₂ t - c * g₁ t) x = deriv g₂ x - c * deriv g₁ x := by
          intro x; exact ((dg2 x).hasDerivAt.sub ((dg1 x).hasDerivAt.const_mul c)).deriv
        have hd2 : ∀ x, deriv (deriv (fun t => g₂ t - c * g₁ t)) x = deriv (deriv g₂) x - c * deriv (deriv g₁) x := by
          intro x
          rw [show deriv (fun t => g₂ t - c * g₁ t) = fun t => deriv g₂ t - c * deriv g₁ t from funext hd1]
          exact ((ddg2 x).hasDerivAt.sub ((ddg1 x).hasDerivAt.const_mul c)).deriv
        refine ⟨hcd, hd1, fun x => ?_⟩
        rw [hd2 x, hd1 x]
        linear_combination ode₂ x - c * ode₁ x
      by_cases hα : α = 0
      · by_cases hβ : β = 0
        · have hg1_zero : ∀ x, g₁ x = 0 := ode2_zero_of_ivp_zero P Q g₁ hP hQ hg₁ ode₁ hα hβ
          have hne : g₁ ≠ 0 := by
            have := hlin.ne_zero 0
            simpa using this
          exact hne (funext hg1_zero)
        · set c := δ / β
          obtain ⟨hcd, hd1, hode_c⟩ := hsub_ode c
          have h0 : g₂ 0 - c * g₁ 0 = 0 := by
            change γ - (δ / β) * α = 0
            have hbg : β * γ = 0 := by dsimp only [W] at hW0; rw [hα] at hW0; linarith
            have hγ : γ = 0 := (mul_eq_zero.mp hbg).resolve_left hβ
            rw [hα, hγ]; ring
          have h1 : deriv (fun t => g₂ t - c * g₁ t) 0 = 0 := by
            rw [hd1 0]; change δ - (δ / β) * β = 0
            field_simp [hβ]; ring
          exact hlin_comb c (ode2_zero_of_ivp_zero P Q (fun x => g₂ x - c * g₁ x) hP hQ hcd hode_c h0 h1)
      · set c := γ / α
        obtain ⟨hcd, hd1, hode_c⟩ := hsub_ode c
        have h0 : g₂ 0 - c * g₁ 0 = 0 := by
          change γ - (γ / α) * α = 0
          field_simp [hα]; ring
        have h1 : deriv (fun t => g₂ t - c * g₁ t) 0 = 0 := by
          rw [hd1 0]; change δ - (γ / α) * β = 0
          field_simp [hα]; linarith [hW0]
        exact hlin_comb c (ode2_zero_of_ivp_zero P Q (fun x => g₂ x - c * g₁ x) hP hQ hcd hode_c h0 h1)
    set y₀ := f 0
    set y₁ := deriv f 0
    set y₂ := (deriv (deriv f) 0 + P 0 * deriv f 0 + 2 * Q 0 * f 0) / 2
    set A := (δ ^ 2 * y₀ - γ * δ * y₁ + γ ^ 2 * y₂) / W ^ 2
    set B := (-2 * β * δ * y₀ + (α * δ + β * γ) * y₁ - 2 * α * γ * y₂) / W ^ 2
    set C := (β ^ 2 * y₀ - α * β * y₁ + α ^ 2 * y₂) / W ^ 2
    refine ⟨A, B, C, ?_⟩
    let F : ℝ → ℝ := fun t => A * g₁ t ^ 2 + B * g₁ t * g₂ t + C * g₂ t ^ 2
    let h : ℝ → ℝ := fun t => f t - F t
    have hFcd : ContDiff ℝ 3 F :=
      ((contDiff_const.mul (hg₁.pow 2)).add ((contDiff_const.mul hg₁).mul hg₂)).add
        (contDiff_const.mul (hg₂.pow 2))
    have hhcd : ContDiff ℝ 3 h := hf.sub hFcd
    have ⟨df1, ddf1, dddf1⟩ := hcd_d f hf
    have ⟨dF1, ddF1, dddF1⟩ := hcd_d F hFcd
    have hF1 : ∀ t, deriv F t =
        A * (2 * g₁ t * deriv g₁ t) + B * (deriv g₁ t * g₂ t + g₁ t * deriv g₂ t) +
        C * (2 * g₂ t * deriv g₂ t) := by
      intro t
      have ha : HasDerivAt (fun s => A * g₁ s ^ 2) (A * (2 * g₁ t * deriv g₁ t)) t := by
        have := ((dg1 t).hasDerivAt.pow 2).const_mul A; convert this using 1; ring
      have hb : HasDerivAt (fun s => B * g₁ s * g₂ s) (B * (deriv g₁ t * g₂ t + g₁ t * deriv g₂ t)) t := by
        have := (((dg1 t).hasDerivAt.const_mul B).mul (dg2 t).hasDerivAt); convert this using 1; ring
      have hc : HasDerivAt (fun s => C * g₂ s ^ 2) (C * (2 * g₂ t * deriv g₂ t)) t := by
        have := ((dg2 t).hasDerivAt.pow 2).const_mul C; convert this using 1; ring
      exact ((ha.add hb).add hc).deriv
    have hF2 : deriv (deriv F) 0 =
        -P 0 * deriv F 0 - 2 * Q 0 * F 0 +
        2 * (A * β ^ 2 + B * (β * δ) + C * δ ^ 2) := by
      rw [show deriv F = fun t =>
          A * (2 * g₁ t * deriv g₁ t) + B * (deriv g₁ t * g₂ t + g₁ t * deriv g₂ t) +
          C * (2 * g₂ t * deriv g₂ t) from funext hF1]
      have ha : HasDerivAt (fun t => A * (2 * g₁ t * deriv g₁ t))
          (A * (2 * deriv g₁ 0 * deriv g₁ 0 + 2 * g₁ 0 * deriv (deriv g₁) 0)) 0 := by
        have := (((dg1 0).hasDerivAt.const_mul 2).mul (ddg1 0).hasDerivAt).const_mul A
        convert this using 1
      have hb : HasDerivAt (fun t => B * (deriv g₁ t * g₂ t + g₁ t * deriv g₂ t))
          (B * (deriv (deriv g₁) 0 * g₂ 0 + 2 * deriv g₁ 0 * deriv g₂ 0 + g₁ 0 * deriv (deriv g₂) 0)) 0 := by
        have := (((ddg1 0).hasDerivAt.mul (dg2 0).hasDerivAt).add
          ((dg1 0).hasDerivAt.mul (ddg2 0).hasDerivAt)).const_mul B
        convert this using 1; ring
      have hc : HasDerivAt (fun t => C * (2 * g₂ t * deriv g₂ t))
          (C * (2 * deriv g₂ 0 * deriv g₂ 0 + 2 * g₂ 0 * deriv (deriv g₂) 0)) 0 := by
        have := (((dg2 0).hasDerivAt.const_mul 2).mul (ddg2 0).hasDerivAt).const_mul C
        convert this using 1
      have htot := (ha.add hb).add hc
      change HasDerivAt (fun t => A * (2 * g₁ t * deriv g₁ t) +
        B * (deriv g₁ t * g₂ t + g₁ t * deriv g₂ t) + C * (2 * g₂ t * deriv g₂ t)) _ 0 at htot
      rw [htot.deriv]
      have h10 : deriv (deriv g₁) 0 = -P 0 * β - Q 0 * α := by linarith [ode₁ 0]
      have h20 : deriv (deriv g₂) 0 = -P 0 * δ - Q 0 * γ := by linarith [ode₂ 0]
      have hF0' : F 0 = A * α ^ 2 + B * α * γ + C * γ ^ 2 := rfl
      rw [h10, h20, hF0']
      dsimp only [α, β, γ, δ]
      ring
    have hW2 : W ^ 2 ≠ 0 := pow_ne_zero 2 hW
    have hF0_eq : F 0 = y₀ := by
      change A * α ^ 2 + B * α * γ + C * γ ^ 2 = y₀
      dsimp only [A, B, C]
      field_simp [hW2]
      dsimp only [W]; ring
    have hF1_eq : deriv F 0 = y₁ := by
      rw [hF1 0]
      change A * (2 * α * β) + B * (β * γ + α * δ) + C * (2 * γ * δ) = y₁
      dsimp only [A, B, C]
      field_simp [hW2]
      dsimp only [W]; ring
    have hF2_eq : deriv (deriv F) 0 = deriv (deriv f) 0 := by
      rw [hF2, hF1_eq, hF0_eq]
      have hquad : A * β ^ 2 + B * (β * δ) + C * δ ^ 2 = y₂ := by
        dsimp only [A, B, C]
        field_simp [hW2]
        dsimp only [W]; ring
      rw [hquad]
      dsimp only [y₀, y₁, y₂]
      ring
    have hh1 : ∀ t, deriv h t = deriv f t - deriv F t := fun t =>
      ((df1 t).hasDerivAt.sub (dF1 t).hasDerivAt).deriv
    have hh2 : ∀ t, deriv (deriv h) t = deriv (deriv f) t - deriv (deriv F) t := by
      intro t
      rw [show deriv h = fun s => deriv f s - deriv F s from funext hh1]
      exact ((ddf1 t).hasDerivAt.sub (ddF1 t).hasDerivAt).deriv
    have hh3 : ∀ t, deriv (deriv (deriv h)) t = deriv (deriv (deriv f)) t - deriv (deriv (deriv F)) t := by
      intro t
      rw [show deriv (deriv h) = fun s => deriv (deriv f) s - deriv (deriv F) s from funext hh2]
      exact ((dddf1 t).hasDerivAt.sub (dddF1 t).hasDerivAt).deriv
    have hode_h : ∀ x, deriv (deriv (deriv h)) x + (3 * P x) * deriv (deriv h) x +
        (2 * P x ^ 2 + deriv P x + 4 * Q x) * deriv h x +
        (4 * P x * Q x + 2 * deriv Q x) * h x = 0 := by
      intro x
      rw [hh3 x, hh2 x, hh1 x]
      dsimp only [h]
      linear_combination hode_f x - hcomb_ode A B C x
    have hP' : Continuous (deriv P) := ((contDiff_succ_iff_deriv (n := 0)).mp hP).2.2.continuous
    have hQ' : Continuous (deriv Q) := ((contDiff_succ_iff_deriv (n := 0)).mp hQ).2.2.continuous
    have hh_zero : ∀ x, h x = 0 := ode3_zero_of_ivp_zero
      (fun x => 3 * P x)
      (fun x => 2 * P x ^ 2 + deriv P x + 4 * Q x)
      (fun x => 4 * P x * Q x + 2 * deriv Q x)
      h
      (continuous_const.mul hP.continuous)
      (((continuous_const.mul (hP.continuous.pow 2)).add hP').add (continuous_const.mul hQ.continuous))
      (((continuous_const.mul hP.continuous).mul hQ.continuous).add (continuous_const.mul hQ'))
      hhcd hode_h
      (by dsimp [h]; linarith [hF0_eq])
      (by rw [hh1 0]; linarith [hF1_eq])
      (by rw [hh2 0]; linarith [hF2_eq])
    intro x
    have := hh_zero x
    dsimp only [h, F] at this
    linarith
  · rintro ⟨A, B, C, hf_eq⟩ x
    have hfeq : f = fun t => A * g₁ t ^ 2 + B * g₁ t * g₂ t + C * g₂ t ^ 2 := funext hf_eq
    rw [hfeq]
    exact hcomb_ode A B C x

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

theorem refute_claim_8 : ¬ claim_8 := by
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

theorem refute_claim_9 : ¬ claim_9 := by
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
  unfold claim_9 at h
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

theorem refute_claim_10 : ¬ claim_10 := by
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
  unfold claim_10 at h
  linarith

theorem refute_claim_11 : ¬ claim_11 := by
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
  unfold claim_11 at h
  linarith

end Audit.A2917
