import Mathlib

set_option autoImplicit false

namespace Audit.A2601

/-- Denominator set from Definition 2.1. -/
def psiSet (B : ℝ) : Set ℕ := {b | (Nat.totient b : ℝ) ≤ B}

/-- Zero set from Definition 2.1. -/
def fSet (B : ℝ) : Set ℚ :=
  {q | ∃ (b a : ℕ), b ∈ psiSet B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
    q = (a : ℚ) / (b : ℚ)}

/-- Least common multiple of the first n positive integers. -/
def dn (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

/-- Real zeta series at a natural argument. -/
noncomputable def zetaR (k : ℕ) : ℝ := ∑' m : ℕ, (((m : ℝ) + 1) ^ k)⁻¹

/-- Bound for elements of the denominator set. -/
noncomputable def psiBound (B : ℝ) : ℕ := Nat.ceil B * 2 ^ (Nat.ceil B + 1) + 1

/-- Finite version of the denominator set, cut at the bound. -/
noncomputable def psiFinset (B : ℝ) : Finset ℕ :=
  (Finset.range (psiBound B)).filter (fun b => (Nat.totient b : ℝ) ≤ B)

/-- The major arithmetic factor from Definition 2.3. -/
noncomputable def aOne (B : ℝ) (r : ℚ) : ℝ :=
  ∏ b ∈ psiFinset B, (b : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.totient b : ℝ))

/-- The minor arithmetic factor from Definition 2.3. -/
noncomputable def aTwo (B : ℝ) (r : ℚ) : ℝ :=
  ∏ b ∈ psiFinset B, ∏ p ∈ b.primeFactors,
    (p : ℝ) ^ (((2 * (r : ℝ) + 1) * (Nat.totient b : ℝ)) / ((p : ℝ) - 1))

/-- The parameter value in Proposition 4.2 part two. -/
noncomputable def bOf (c : ℝ) (s : ℕ) : ℝ := c * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))

/-- Constant terms in expression 3.1, shifted by k. -/
def cFa (b : ℕ) (w : ℤ) (a k j : ℕ) : ℤ :=
  -(b : ℤ) * w - (b : ℤ) * (k : ℤ) + (a : ℤ) + (b : ℤ) * (j : ℤ)

/-- Polynomial factors in expression 3.1, shifted by k. -/
noncomputable def fPolyAt (b : ℕ) (w : ℤ) (M a k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range M,
    (Polynomial.C (b : ℚ) * Polynomial.X +
      Polynomial.C (((cFa b w a k j) : ℤ) : ℚ))

/-- The modified polynomial in expression 3.1. -/
noncomputable def fTildeAt (b : ℕ) (w : ℤ) (M a k : ℕ) : Polynomial ℚ :=
  if a = b then
    (Polynomial.X + Polynomial.C (-((k : ℤ) + w) : ℚ)) * fPolyAt b w M a k
  else fPolyAt b w M a k

/-- Rational numbers that are images of integers. -/
def isIntQ (x : ℚ) : Prop := ∃ z : ℤ, x = (z : ℚ)

theorem prod_prime_sub_one_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (2 ∈ S → 2 ^ (S.card - 1) ≤ ∏ p ∈ S, (p - 1)) ∧
    (2 ∉ S → 2 ^ S.card ≤ ∏ p ∈ S, (p - 1)) := by
  induction S using Finset.induction with
  | empty => exact ⟨fun h => by simp at h, fun _ => by simp⟩
  | insert a T ha ih =>
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_insert.mpr (Or.inr hp))
    obtain ⟨ih1, ih2⟩ := ih hT
    have haP : a.Prime := hS a (Finset.mem_insert_self a T)
    have ha2 : 2 ≤ a := haP.two_le
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    by_cases haeq : a = 2
    · subst haeq
      constructor
      · intro _
        have h2T : (2 : ℕ) ∉ T := ha
        have := ih2 h2T
        simpa using this
      · intro h
        simp at h
    · have ha3 : 3 ≤ a := by omega
      constructor
      · intro hmem
        have h2T : (2 : ℕ) ∈ T := by
          rw [Finset.mem_insert] at hmem
          rcases hmem with h | h
          · exact (haeq h.symm).elim
          · exact h
        have hcard : 0 < T.card := Finset.card_pos.mpr ⟨2, h2T⟩
        have h1 := ih1 h2T
        have e1 : (T.card + 1) - 1 = T.card := by omega
        rw [e1]
        calc 2 ^ T.card = 2 * 2 ^ (T.card - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hcard]
              rw [pow_succ]
              ring
          _ ≤ (a - 1) * ∏ p ∈ T, (p - 1) := by
              apply Nat.mul_le_mul _ h1
              omega
      · intro hmem
        have h2T : (2 : ℕ) ∉ T := by
          intro h
          exact hmem (Finset.mem_insert.mpr (Or.inr h))
        have h2 := ih2 h2T
        calc 2 ^ (T.card + 1) = 2 * 2 ^ T.card := by rw [pow_succ]; ring
          _ ≤ (a - 1) * ∏ p ∈ T, (p - 1) := by
              apply Nat.mul_le_mul _ h2
              omega

theorem totient_bound {b : ℕ} (hb : b ≠ 0) :
    b ≤ Nat.totient b * 2 ^ (Nat.totient b + 1) := by
  set S := b.primeFactors with hSdef
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨hge1, hge2⟩ := prod_prime_sub_one_ge hSprime
  have hPpos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hSprime p hp).pos)
  have hQpos : 0 < ∏ p ∈ S, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (hSprime p hp).two_le
    omega
  have hφQ : ∏ p ∈ S, (p - 1) ≤ Nat.totient b := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    have hdiv : 0 < b / ∏ p ∈ S, p :=
      Nat.div_pos (Nat.le_of_dvd hbpos (Nat.prod_primeFactors_dvd b)) hPpos
    calc ∏ p ∈ S, (p - 1) = 1 * ∏ p ∈ S, (p - 1) := (one_mul _).symm
      _ ≤ (b / ∏ p ∈ S, p) * ∏ p ∈ S, (p - 1) :=
          Nat.mul_le_mul_right _ hdiv
  have hcard : S.card ≤ Nat.totient b + 1 := by
    by_cases h2 : 2 ∈ S
    · have h1 := hge1 h2
      have hlt : S.card - 1 < 2 ^ (S.card - 1) := Nat.lt_two_pow_self
      omega
    · by_cases hS0 : S.card = 0
      · omega
      · have h2 := hge2 h2
        have hlt : S.card < 2 ^ S.card := Nat.lt_two_pow_self
        omega
  have hPQ : ∏ p ∈ S, p ≤ 2 ^ (Nat.totient b + 1) * ∏ p ∈ S, (p - 1) := by
    have step1 : ∏ p ∈ S, p ≤ ∏ p ∈ S, (2 * (p - 1)) := by
      apply Finset.prod_le_prod'
      intro p hp
      have := (hSprime p hp).two_le
      omega
    have step2 : ∏ p ∈ S, (2 * (p - 1)) = (∏ _p ∈ S, 2) * ∏ p ∈ S, (p - 1) :=
      Finset.prod_mul_distrib
    have step3 : (∏ _p ∈ S, (2 : ℕ)) = 2 ^ S.card := by
      rw [Finset.prod_const]
    have step4 : 2 ^ S.card ≤ 2 ^ (Nat.totient b + 1) :=
      Nat.pow_le_pow_right (by norm_num) hcard
    calc ∏ p ∈ S, p ≤ ∏ p ∈ S, (2 * (p - 1)) := step1
      _ = 2 ^ S.card * ∏ p ∈ S, (p - 1) := by rw [step2, step3]
      _ ≤ 2 ^ (Nat.totient b + 1) * ∏ p ∈ S, (p - 1) :=
          Nat.mul_le_mul_right _ step4
  have hmain : b * ∏ p ∈ S, (p - 1) ≤
      (Nat.totient b * 2 ^ (Nat.totient b + 1)) * ∏ p ∈ S, (p - 1) := by
    have heq := Nat.totient_mul_prod_primeFactors b
    calc b * ∏ p ∈ S, (p - 1) = Nat.totient b * ∏ p ∈ S, p := by
          rw [← heq]
      _ ≤ Nat.totient b * (2 ^ (Nat.totient b + 1) * ∏ p ∈ S, (p - 1)) :=
          Nat.mul_le_mul_left _ hPQ
      _ = (Nat.totient b * 2 ^ (Nat.totient b + 1)) * ∏ p ∈ S, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hQpos

theorem mem_psiFinset {B : ℝ} {b : ℕ} : b ∈ psiFinset B ↔ b ∈ psiSet B := by
  constructor
  · intro hb
    exact (Finset.mem_filter.mp hb).2
  · intro hb
    rw [psiFinset, Finset.mem_filter]
    refine ⟨?_, hb⟩
    by_cases hB : B < 0
    · have hnn : (0 : ℝ) ≤ (Nat.totient b : ℝ) := Nat.cast_nonneg _
      have hb' : (Nat.totient b : ℝ) ≤ B := hb
      linarith
    · have hB0 : 0 ≤ B := le_of_not_gt hB
      set N := Nat.ceil B with hNdef
      have hφN : Nat.totient b ≤ N := by
        have h1 : (Nat.totient b : ℝ) ≤ (N : ℝ) :=
          le_trans hb (Nat.le_ceil B)
        exact_mod_cast h1
      have hbnd : b ≤ N * 2 ^ (N + 1) := by
        by_cases hb0 : b = 0
        · subst hb0
          exact Nat.zero_le _
        · calc b ≤ Nat.totient b * 2 ^ (Nat.totient b + 1) := totient_bound hb0
            _ ≤ N * 2 ^ (N + 1) := by
                apply Nat.mul_le_mul hφN
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt : b < Nat.ceil B * 2 ^ (Nat.ceil B + 1) + 1 := by
        rw [← hNdef]
        omega
      exact Finset.mem_range.mpr hlt


/-- Theorem 1.1: lower bound for the number of irrational odd zeta values. -/
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Odd s →
    ((Real.sqrt
        (4 * (∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
          (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹) /
          (∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹) *
          (1 - Real.log ((Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) - 1) / 2))) - ε) *
      Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
    (Nat.card {i : ℕ | 3 ≤ i ∧ i ≤ s ∧ Odd i ∧
      Irrational (∑' m : ℕ, (((m : ℝ) + 1) ^ i)⁻¹)} : ℝ)

/-- Proposition 2.2 part one: asymptotic card of the denominator set. -/
def claim_2 : Prop :=
  Filter.Tendsto (fun B : ℝ => (Nat.card (psiSet B) : ℝ) / B) Filter.atTop
    (nhds
      ((∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
        (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹) /
        (∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹)))

/-- Proposition 2.2 part two: the fractions k over b lie in the zero set. -/
def claim_3 : Prop :=
  ∀ (B : ℝ) (b : ℕ), b ∈ psiSet B → ∀ k : ℕ, 1 ≤ k → k ≤ b →
    (k : ℚ) / (b : ℚ) ∈ fSet B

/-- Proposition 2.2 part three: card of the zero set at most B squared. -/
def claim_4 : Prop :=
  ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → (Nat.card (fSet B) : ℝ) ≤ B ^ 2

/-- Proposition 4.2 part one: unique positive root and sign pattern. -/
def claim_5 : Prop :=
  ∀ (r : ℚ) (s m : ℕ), 0 < r → 1 ≤ m →
    0 < ((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (m : ℝ) →
    ∃! x₀ : ℝ, 0 < x₀ ∧
      (((x₀ + (2 * (r : ℝ) + 1)) / x₀) ^ m *
        ((x₀ + (r : ℝ)) / (x₀ + (r : ℝ) + 1)) ^ (s + 1) = 1) ∧
      (∀ x : ℝ, 0 < x → x < x₀ → 1 <
        (((x + (2 * (r : ℝ) + 1)) / x) ^ m *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1))) ∧
      (∀ x : ℝ, x₀ < x →
        (((x + (2 * (r : ℝ) + 1)) / x) ^ m *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1)) < 1) ∧
      x₀ < ((r : ℝ) * ((r : ℝ) + 1) * (m : ℝ)) /
        (((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (m : ℝ))

/-- Proposition 6.1 in epsilon form. -/
def claim_6 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ (D : ℕ) (b : Fin D → ℕ),
    D₀ ≤ D → Function.Injective b → (∀ i, 1 ≤ b i) →
    Real.exp
        (((1 / 2 : ℝ) *
            ((∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹) /
              ((∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
                (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹))) - ε) *
          ((D : ℝ) ^ 2 * Real.log (D : ℝ))) ≤
      ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))

/-- Lemma 2.5: linear forms in Hurwitz zeta values. -/
def claim_7 : Prop :=
  ∀ (n s : ℕ) (R : ℝ → ℝ) (a : ℕ → ℕ → ℚ) (θ : ℝ), 0 < θ → θ ≤ 1 →
    (∀ t : ℝ, (∀ k : ℕ, k ≤ n → t + (k : ℝ) ≠ 0) →
      R t = ∑ i ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range (n + 1),
        (a i k : ℝ) / ((t + (k : ℝ)) ^ i)) →
    (∀ i k : ℕ, 1 ≤ i → i ≤ s → k ≤ n → (-1 : ℚ) ^ i * a i k = -a i (n - k)) →
    (∑ k ∈ Finset.range (n + 1), a 1 k) = 0 →
    (∑' m : ℕ, R ((m : ℝ) + 1 + θ)) =
      (-∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.Icc 1 s, (a i k : ℝ) / (((ℓ : ℝ) + θ) ^ i)) +
      ∑ i ∈ (Finset.Icc 3 s).filter Odd,
        (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
          (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹)

/-- Proposition 3.1: valuation of a product of consecutive terms. -/
def claim_8 : Prop :=
  ∀ (L : ℕ) (x0 : ℤ) (b q : ℕ), q.Prime → ¬ q ∣ b →
    ((q : ℤ) ^ (∑' i : ℕ, L / q ^ (i + 1))) ∣
      ∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ))

/-- Proposition 3.2: integrality of coefficients of the modified polynomial. -/
def claim_9 : Prop :=
  ∀ (r : ℚ) (n b a k ℓ M D E : ℕ) (w : ℤ) (e : ℕ → ℕ),
    0 < r → 0 < b → 1 ≤ a → a ≤ b → Nat.Coprime a b →
    r.den = D → 0 < D → D ∣ n → (w : ℚ) = (r : ℚ) * (n : ℚ) →
    (M : ℚ) = (2 * (r : ℚ) + 1) * (n : ℚ) →
    (E : ℚ) = (2 * (r : ℚ) + 1) * (D : ℚ) →
    (∀ p ∈ b.primeFactors, ((p : ℚ) - 1) * (e p : ℚ) =
      (2 * (r : ℚ) + 1) * (n : ℚ)) →
    (∀ (ℓ' : ℕ) (q : ℕ) (J : Finset ℕ), q.Prime →
      J ∈ Finset.powersetCard (M - ℓ') (Finset.range M) →
      E * (Nat.factorial (n / D)).factorization q ≤
        ((∏ p ∈ b.primeFactors, p ^ (e p)) * b ^ ℓ' * (dn n) ^ ℓ' *
          ∏ j ∈ J, (cFa b w a k j).natAbs).factorization q) →
    0 < n →
    ∃ z : ℤ, ((dn n : ℚ) ^ ℓ) *
      ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) /
          (((Nat.factorial (n / D)) ^ E : ℕ) : ℚ)) *
        (fTildeAt b w M a k).coeff ℓ)) = (z : ℚ)

/-- Lemma 3.3 part one: integrality for odd indices at least three. -/
def claim_10 : Prop :=
  ∀ (n s : ℕ) (S : Finset ℚ) (a : ℕ → ℕ → ℚ) (cf : ℚ → ℕ → ℕ → ℚ),
    (∀ θ ∈ S, ∀ ℓ k : ℕ, ∃ z : ℤ, ((dn n : ℚ) ^ ℓ) * (cf θ ℓ k) = (z : ℚ)) →
    (∀ i k : ℕ, 1 ≤ i → i ≤ s → k ≤ n →
      a i k = (((n.choose k : ℕ) : ℚ) ^ (s + 1)) *
        ∑ ℓp ∈ (((S.attach).pi (fun _ => Finset.range (s + 2))) ×ˢ
            (((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach.pi
              (fun _ => Finset.range (s + 2)))).filter
          (fun ℓp => (∑ θ ∈ S.attach, ℓp.1 θ (Finset.mem_univ θ)) +
            (∑ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
              ℓp.2 j (Finset.mem_univ j)) = s + 1 - i),
          (∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
          (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
            (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
              (((s + ℓp.2 j (Finset.mem_univ j)).choose
                (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
              ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                (ℓp.2 j (Finset.mem_univ j))))) →
    ∀ i : ℕ, Odd i → 3 ≤ i → i ≤ s →
      ∃ z : ℤ, ((dn n : ℚ) ^ (s + 1 - i)) *
        (∑ k ∈ Finset.range (n + 1), (a i k : ℚ)) = (z : ℚ)

/-- Lemma 3.3 part two: integrality of the constant coefficient. -/
def claim_11 : Prop :=
  ∀ (n s : ℕ) (a : ℕ → ℕ → ℚ) (θ : ℚ),
    (∀ k ℓ : ℕ, k ≤ n → ℓ ≤ k →
      ∃ z : ℤ, ((dn (n + 1) : ℚ) ^ (s + 1)) *
        (∑ i ∈ Finset.Icc 1 s, (a i k : ℚ) / (((ℓ : ℚ) + θ) ^ i)) = (z : ℚ)) →
    ∃ z : ℤ, ((dn (n + 1) : ℚ) ^ (s + 1)) *
      (-∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.Icc 1 s, (a i k : ℚ) / (((ℓ : ℚ) + θ) ^ i)) = (z : ℚ)

/-- Proposition 4.2 part two: limit of the normalized growth factor. -/
def claim_12 : Prop :=
  ∀ (r : ℚ) (c : ℝ) (x0 : ℕ → ℝ), 0 < r → 0 < c →
    (∀ᶠ s in Filter.atTop, 0 < x0 s ∧
      (((x0 s + (2 * (r : ℝ) + 1)) / x0 s) ^ (Nat.card (fSet (bOf c s))) *
        ((x0 s + (r : ℝ)) / (x0 s + (r : ℝ) + 1)) ^ (s + 1) = 1) ∧
      (∀ x : ℝ, 0 < x → x < x0 s → 1 <
        (((x + (2 * (r : ℝ) + 1)) / x) ^ (Nat.card (fSet (bOf c s))) *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1))) ∧
      (∀ x : ℝ, x0 s < x →
        (((x + (2 * (r : ℝ) + 1)) / x) ^ (Nat.card (fSet (bOf c s))) *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1)) < 1) ∧
      0 < ((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ) ∧
      x0 s < ((r : ℝ) * ((r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ)) /
        (((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) →
    Filter.Tendsto
      (fun s : ℕ => Real.log (aOne (bOf c s) r) /
        ((2 * (r : ℝ) + 1) * (bOf c s) ^ 2 * Real.log (bOf c s)))
      Filter.atTop (nhds ((1 / 2 : ℝ) * ((zetaR 2 * zetaR 3) / zetaR 6))) →
    (∀ᶠ s in Filter.atTop, Real.log (aTwo (bOf c s) r) ≤
      10 * (2 * (r : ℝ) + 1) * (bOf c s) ^ 2 * (Real.log (Real.log (bOf c s))) ^ 2) →
    Filter.Tendsto
      (fun s : ℕ => (Nat.card (fSet (bOf c s)) : ℝ) / (bOf c s) ^ 2)
      Filter.atTop (nhds ((1 / 2 : ℝ) * ((zetaR 2 * zetaR 3) / zetaR 6))) →
    Filter.Tendsto
      (fun s : ℕ =>
        (aOne (bOf c s) r * aTwo (bOf c s) r *
          ((r.den : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
          ((x0 s + (2 * (r : ℝ) + 1)) ^
            ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
          (((x0 s + (r : ℝ)) ^ (r : ℝ) /
            ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1))) ^
          ((1 : ℝ) / ((s : ℝ) + 1)))
      Filter.atTop
      (nhds (Real.exp (((zetaR 2 * zetaR 3) / (4 * zetaR 6)) *
          (2 * (r : ℝ) + 1) * c ^ 2) *
        ((r : ℝ) ^ (r : ℝ) / (((r : ℝ) + 1) ^ ((r : ℝ) + 1)))))
theorem prove_claim_3 : claim_3 := by
  intro B b hb k hk1 hkb
  have hbpos : 0 < b := by omega
  have hbB : (Nat.totient b : ℝ) ≤ B := hb
  have hgpos : 0 < Nat.gcd k b := Nat.gcd_pos_of_pos_left b (by omega)
  have hk_eq : Nat.gcd k b * (k / Nat.gcd k b) = k :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left k b)
  have hb_eq : Nat.gcd k b * (b / Nat.gcd k b) = b :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right k b)
  have hdiv : b / Nat.gcd k b ∣ b :=
    ⟨Nat.gcd k b, by rw [mul_comm (b / Nat.gcd k b) (Nat.gcd k b), hb_eq]⟩
  have htot_le : Nat.totient (b / Nat.gcd k b) ≤ Nat.totient b :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hbpos) (Nat.totient_dvd_of_dvd hdiv)
  have hb'B : b / Nat.gcd k b ∈ psiSet B :=
    le_trans (by exact_mod_cast htot_le) hbB
  have ha1 : 1 ≤ k / Nat.gcd k b := by
    rcases Nat.eq_zero_or_pos (k / Nat.gcd k b) with h | h
    · exfalso
      rw [h, mul_zero] at hk_eq
      omega
    · omega
  have hab' : k / Nat.gcd k b ≤ b / Nat.gcd k b := Nat.div_le_div_right hkb
  have hcop : Nat.Coprime (k / Nat.gcd k b) (b / Nat.gcd k b) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hg_ne : (Nat.gcd k b : ℚ) ≠ 0 := by
    exact_mod_cast hgpos.ne'
  have hk_cast : (k : ℚ) = (Nat.gcd k b : ℚ) * ((k / Nat.gcd k b : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, hk_eq]
  have hb_cast : (b : ℚ) = (Nat.gcd k b : ℚ) * ((b / Nat.gcd k b : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, hb_eq]
  have hq : (k : ℚ) / (b : ℚ) =
      ((k / Nat.gcd k b : ℕ) : ℚ) / ((b / Nat.gcd k b : ℕ) : ℚ) := by
    rw [hk_cast, hb_cast, mul_div_mul_left _ _ hg_ne]
  show ∃ bb aa : ℕ, bb ∈ psiSet B ∧ 1 ≤ aa ∧ aa ≤ bb ∧
    Nat.Coprime aa bb ∧ (k : ℚ) / (b : ℚ) = (aa : ℚ) / (bb : ℚ)
  exact ⟨b / Nat.gcd k b, k / Nat.gcd k b, hb'B, ha1, hab', hcop, hq⟩
theorem valley_existence (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x)
    (hneg : ∀ x, 0 < x → x < c → deriv f x < 0)
    (hpos : ∀ x, c < x → 0 < deriv f x)
    (hzero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htop : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∃ z : ℝ, 0 < z ∧ z < c ∧ f z = 0 ∧
      (∀ x, 0 < x → x < z → 0 < f x) ∧
      (∀ x, z < x → f x < 0) := by
  have hcont : ContinuousOn f (Set.Ioi 0) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn f (Set.Ioc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 c)
    · exact hcont.mono (fun x hx => hx.1)
    · intro x hx
      rw [interior_Ioc] at hx
      exact hneg x hx.1 hx.2
  have hmono : StrictMonoOn f (Set.Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici c)
    · exact hcont.mono (fun x hx => lt_of_lt_of_le hc hx)
    · intro x hx
      rw [interior_Ici] at hx
      exact hpos x hx
  have hle : ∀ y, c ≤ y → f y ≤ 0 := by
    intro y hy
    apply ge_of_tendsto htop
    exact Filter.eventually_atTop.2 ⟨y, fun x hx => hmono.monotoneOn hy (hy.trans hx) hx⟩
  have hlt : ∀ y, c ≤ y → f y < 0 := by
    intro y hy
    exact (hmono hy (by linarith : c ≤ y + 1) (by linarith)).trans_le
      (hle (y + 1) (by linarith))
  have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < x ∧ x < c ∧ 0 < f x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds,
      hzero.eventually (Filter.eventually_gt_atTop 0)] with x hx hxc hfx
    exact ⟨hx, hxc, hfx⟩
  obtain ⟨b, hb, hbc, hfb⟩ := hev.exists
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hbc.le
    (hcont.mono (fun x hx => lt_of_lt_of_le hb hx.1))
    (show (0 : ℝ) ∈ Set.Icc (f c) (f b) from ⟨(hlt c le_rfl).le, hfb.le⟩)
  have hz0 : 0 < z := hb.trans_le hz.1
  have hzc : z < c := lt_of_le_of_ne hz.2 (by
    intro he
    have := hlt c le_rfl
    rw [he] at hfz
    linarith)
  refine ⟨z, hz0, hzc, hfz, ?_, ?_⟩
  · intro x hx hxz
    have := hanti ⟨hx, (hxz.trans hzc).le⟩ ⟨hz0, hzc.le⟩ hxz
    linarith
  · intro x hzx
    by_cases hxc : x ≤ c
    · have := hanti ⟨hz0, hzc.le⟩ ⟨hz0.trans hzx, hxc⟩ hzx
      linarith
    · exact hlt x (le_of_not_ge hxc)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
theorem prove_claim_5 : claim_5 := by
  intro r s m hr hm hd
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let a : ℝ := 2 * (r : ℝ) + 1
  let n : ℝ := (s : ℝ) + 1
  let d : ℝ := n - a * m
  let R : ℝ := (r : ℝ) * ((r : ℝ) + 1)
  let u : ℝ := R * m / d
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hd' : 0 < d := hd
  have hu : 0 < u := div_pos (mul_pos hR hmR) hd'
  have hud : d * u = R * m := by dsimp [u]; field_simp
  let q : ℝ → ℝ := fun x => d * x * (x + a) - a * m * R
  have hq0 : q 0 < 0 := by dsimp [q]; nlinarith [mul_pos (mul_pos ha hmR) hR]
  have hqu : 0 < q u := by
    dsimp [q]
    rw [hud]
    nlinarith [mul_pos (mul_pos hR hmR) hu]
  obtain ⟨c, hc, hqc⟩ := intermediate_value_Icc hu.le
    (show ContinuousOn q (Set.Icc 0 u) by dsimp [q]; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (q 0) (q u) from ⟨hq0.le, hqu.le⟩)
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 (by
    intro he
    rw [← he] at hqc
    linarith)
  have hcu : c < u := lt_of_le_of_ne hc.2 (by
    intro he
    rw [he] at hqc
    linarith)
  have hqdiff : ∀ x, q x - q c = d * (x - c) * (x + c + a) := by
    intro x
    dsimp [q]
    ring
  let f : ℝ → ℝ := fun x =>
    (m : ℝ) * (Real.log (x + a) - Real.log x) +
      n * (Real.log (x + (r : ℝ)) - Real.log (x + (r : ℝ) + 1))
  have hfder : ∀ x, 0 < x → HasDerivAt f
      (q x / (x * (x + a) * (x + (r : ℝ)) * (x + (r : ℝ) + 1))) x := by
    intro x hx
    have hxa : x + a ≠ 0 := ne_of_gt (add_pos hx ha)
    have hxr : x + (r : ℝ) ≠ 0 := ne_of_gt (add_pos hx hrR)
    have hxr1 : x + (r : ℝ) + 1 ≠ 0 := by positivity
    have hh := (((hasDerivAt_id x).add_const a).log hxa |>.sub
      ((hasDerivAt_id x).log hx.ne')).const_mul (m : ℝ)
    have hh' := ((((hasDerivAt_id x).add_const (r : ℝ)).log hxr).sub
      ((((hasDerivAt_id x).add_const (r : ℝ)).add_const 1).log hxr1)).const_mul n
    convert hh.add hh' using 1
    · rfl
    · dsimp only [id_eq]
      dsimp only [q, d]
      field_simp [hx.ne', hxa, hxr, hxr1]
      dsimp [a, R]
      ring
  have htop : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 + a / x) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ => x) Filter.atTop Filter.atTop))
    have h2 : Filter.Tendsto (fun x : ℝ => 1 + 1 / (x + (r : ℝ))) Filter.atTop (nhds 1) := by
      have hi : Filter.Tendsto (fun x : ℝ => 1 / (x + (r : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_mono
          (fun x : ℝ => le_add_of_nonneg_right hrR.le) Filter.tendsto_id)
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hi
    have hh := (h1.log (by norm_num : (1 : ℝ) ≠ 0)).const_mul (m : ℝ)
    have hh' := (h2.log (by norm_num : (1 : ℝ) ≠ 0)).const_mul n
    have heq : f =ᶠ[Filter.atTop] (fun x : ℝ =>
        (m : ℝ) * Real.log (1 + a / x) - n * Real.log (1 + 1 / (x + (r : ℝ)))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hxa : x + a ≠ 0 := ne_of_gt (add_pos hx ha)
      have hxr : x + (r : ℝ) ≠ 0 := ne_of_gt (add_pos hx hrR)
      have hxr1 : x + (r : ℝ) + 1 ≠ 0 := by positivity
      have he1 : 1 + a / x = (x + a) / x := by field_simp
      have he2 : 1 + 1 / (x + (r : ℝ)) = (x + (r : ℝ) + 1) / (x + (r : ℝ)) := by field_simp
      rw [he1, he2, Real.log_div hxa hx.ne', Real.log_div hxr1 hxr]
      dsimp [f]
      ring
    have hhlim : Filter.Tendsto (fun x : ℝ =>
        (m : ℝ) * Real.log (1 + a / x) - n * Real.log (1 + 1 / (x + (r : ℝ))))
        Filter.atTop (nhds 0) := by simpa using hh.sub hh'
    exact hhlim.congr' heq.symm
  have hzero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have ha0 : (0 : ℝ) + a ≠ 0 := by positivity
    have hr0 : (0 : ℝ) + (r : ℝ) ≠ 0 := by positivity
    have hr1 : (0 : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
    have hfinite : ContinuousAt (fun x : ℝ =>
        (m : ℝ) * Real.log (x + a) +
          n * (Real.log (x + (r : ℝ)) - Real.log (x + (r : ℝ) + 1))) 0 := by
      exact (((continuousAt_id.add_const a).log ha0).const_mul _).add
        ((((continuousAt_id.add_const (r : ℝ)).log hr0).sub
          (((continuousAt_id.add_const (r : ℝ)).add_const 1).log hr1)).const_mul n)
    have hh := Filter.Tendsto.mono_left hfinite.tendsto
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hh' := Real.tendsto_log_nhdsGT_zero.const_mul_atBot hmR
    have hh'' := hh.add_atTop (Filter.tendsto_neg_atBot_atTop.comp hh')
    convert hh'' using 1
    funext x
    dsimp [f]
    ring
  obtain ⟨z, hz0, hzc, hfz, hleft, hright⟩ := valley_existence f c hc0
    (fun x hx => (hfder x hx).differentiableAt)
    (by
      intro x hx hxc
      rw [(hfder x hx).deriv]
      apply div_neg_of_neg_of_pos
      · have he := hqdiff x
        rw [hqc, sub_zero] at he
        rw [he]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd' (sub_neg.mpr hxc)) (by linarith)
      · exact mul_pos (mul_pos (mul_pos hx (add_pos hx ha)) (add_pos hx hrR)) (by linarith))
    (by
      intro x hcx
      have hx : 0 < x := hc0.trans hcx
      rw [(hfder x hx).deriv]
      apply div_pos
      · have he := hqdiff x
        rw [hqc, sub_zero] at he
        rw [he]
        exact mul_pos (mul_pos hd' (sub_pos.mpr hcx)) (by linarith)
      · exact mul_pos (mul_pos (mul_pos hx (add_pos hx ha)) (add_pos hx hrR)) (by linarith))
    hzero htop
  let F : ℝ → ℝ := fun x => ((x + a) / x) ^ m *
    ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1)
  have hFpos : ∀ x, 0 < x → 0 < F x := by
    intro x hx
    dsimp [F]
    apply mul_pos <;> apply pow_pos <;> apply div_pos <;> positivity
  have hlog : ∀ x, 0 < x → Real.log (F x) = f x := by
    intro x hx
    have hp : 0 < (x + a) / x := div_pos (add_pos hx ha) hx
    have hp' : 0 < (x + (r : ℝ)) / (x + (r : ℝ) + 1) := by positivity
    dsimp [F, f]
    rw [Real.log_mul (pow_pos hp m).ne' (pow_pos hp' (s + 1)).ne',
      Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) hx.ne', Real.log_div (by positivity) (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hzF : F z = 1 := by
    have he : Real.log (F z) = Real.log 1 := by rw [hlog z hz0, hfz, Real.log_one]
    exact Real.log_injOn_pos (show F z ∈ Set.Ioi 0 from hFpos z hz0)
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) he
  have hl : ∀ x, 0 < x → x < z → 1 < F x := by
    intro x hx hxz
    exact (Real.log_pos_iff (hFpos x hx).le).mp (by rw [hlog x hx]; exact hleft x hx hxz)
  have hr' : ∀ x, z < x → F x < 1 := by
    intro x hzx
    have hx := hz0.trans hzx
    apply (Real.log_lt_log_iff (hFpos x hx) zero_lt_one).mp
    rw [Real.log_one, hlog x hx]
    exact hright x hzx
  refine ⟨z, ⟨hz0, hzF, hl, hr', hzc.trans hcu⟩, ?_⟩
  intro y hy
  change 0 < y ∧ F y = 1 ∧ _ at hy
  rcases lt_trichotomy y z with hyz | hyz | hyz
  · have := hl y hy.1 hyz
    linarith [hy.2.1]
  · exact hyz
  · have := hr' y hyz
    linarith [hy.2.1]

theorem count_dvd_ge (L m : ℕ) (x0 b : ℤ) (hm : 0 < m) (hcop : IsCoprime b (m : ℤ)) :
    L / m ≤ ((Finset.range L).filter (fun j : ℕ => (m : ℤ) ∣ x0 + (j : ℤ) * b)).card := by
  obtain ⟨u, v, huv⟩ := hcop
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  set t : ℤ := (-x0 * u) % (m : ℤ) with htdef
  have ht0 : 0 ≤ t := Int.emod_nonneg _ (ne_of_gt hmZ)
  have htlt : t < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
  set j0 : ℕ := t.toNat with hj0def
  have hj0cast : (j0 : ℤ) = t := Int.toNat_of_nonneg ht0
  have hj0lt : j0 < m := by
    have : (j0 : ℤ) < (m : ℤ) := by rw [hj0cast]; exact htlt
    exact_mod_cast this
  have hmod : t ≡ -x0 * u [ZMOD (m : ℤ)] := by
    show t % (m : ℤ) = (-x0 * u) % (m : ℤ)
    rw [htdef, Int.emod_emod]
  have hdvd0 : (m : ℤ) ∣ x0 + (j0 : ℤ) * b := by
    have h1 : x0 + (j0 : ℤ) * b ≡ x0 + (-x0 * u) * b [ZMOD (m : ℤ)] := by
      apply Int.ModEq.add_left
      rw [hj0cast]
      exact Int.ModEq.mul_right b hmod
    have h2 : x0 + (-x0 * u) * b = x0 * (v * (m : ℤ)) := by
      have : (1 : ℤ) - u * b = v * (m : ℤ) := by linarith
      calc x0 + (-x0 * u) * b = x0 * (1 - u * b) := by ring
        _ = x0 * (v * (m : ℤ)) := by rw [this]
    have h3 : x0 * (v * (m : ℤ)) ≡ 0 [ZMOD (m : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr ⟨x0 * v, by ring⟩
    exact Int.modEq_zero_iff_dvd.mp (h1.trans (h2 ▸ h3))
  rw [← Finset.card_range (L / m)]
  apply Finset.card_le_card_of_injOn (fun t : ℕ => j0 + t * m)
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_range] at ht
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · rw [Finset.mem_range]
      calc j0 + t * m < m + t * m := Nat.add_lt_add_right hj0lt _
        _ = (t + 1) * m := by ring
        _ ≤ (L / m) * m := Nat.mul_le_mul_right m ht
        _ ≤ L := Nat.div_mul_le_self L m
    · have heq : x0 + ((j0 + t * m : ℕ) : ℤ) * b =
          (x0 + (j0 : ℤ) * b) + ((t : ℤ) * b) * (m : ℤ) := by
        push_cast
        ring
      rw [heq]
      exact dvd_add hdvd0 ⟨(t : ℤ) * b, by ring⟩
  · intro x _ y _ h
    simp only [] at h
    have : x * m = y * m := Nat.add_left_cancel h
    exact Nat.mul_right_cancel hm this

theorem factorization_eq_sum_ind {n q B : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hB : n.factorization q ≤ B) :
    n.factorization q =
      ∑ i ∈ Finset.Icc 1 B, (if q ^ i ∣ n then 1 else 0) := by
  set F := n.factorization q with hFdef
  have hdvdF : q ^ F ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr (le_refl F)
  have hterm : ∀ i ∈ Finset.Icc 1 B,
      (if q ^ i ∣ n then (1 : ℕ) else 0) = (if i ≤ F then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hiF : i ≤ F
    · have : q ^ i ∣ n := dvd_trans (pow_dvd_pow q hiF) hdvdF
      simp [this, hiF]
    · have : ¬ q ^ i ∣ n := by
        intro hd
        have := (hq.pow_dvd_iff_le_factorization hn).mp hd
        omega
      simp [this, hiF]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.card_filter]
  have hfilter : (Finset.Icc 1 B).filter (fun i => i ≤ F) = Finset.Icc 1 F := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilter, Nat.card_Icc]
  simp
theorem prove_claim_8 : claim_8 := by
  intro L x0 b q hq hqb
  set S : ℕ := ∑' i : ℕ, L / q ^ (i + 1) with hSdef
  have hq2 : 2 ≤ q := hq.two_le
  by_cases hprod : ∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)) = 0
  · rw [hprod]
    exact dvd_zero _
  have hfac : ∀ j ∈ Finset.range L, x0 + (j : ℤ) * (b : ℤ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod
  have hnatAbsfac : ∀ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)).natAbs ≠ 0 := by
    intro j hj
    exact Int.natAbs_ne_zero.mpr (hfac j hj)
  have hnatprod : (∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)).natAbs) ≠ 0 := by
    rw [← Int.natAbs_prod]
    exact Int.natAbs_ne_zero.mpr hprod
  set F : ℕ → ℕ := fun j => (x0 + (j : ℤ) * (b : ℤ)).natAbs.factorization q with hFdef
  set B : ℕ := (∑ j ∈ Finset.range L, F j) + L + 1 with hBdef
  have hFB : ∀ j ∈ Finset.range L, F j ≤ B := by
    intro j hj
    have hle : F j ≤ ∑ i ∈ Finset.range L, F i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) hj
    omega
  have hSeq : S = ∑ i ∈ Finset.Icc 1 B, L / q ^ i := by
    have htsum : S = ∑ i ∈ Finset.range B, L / q ^ (i + 1) := by
      rw [hSdef]
      apply tsum_eq_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have hi2 : B ≤ i := Nat.le_of_not_lt hi
      have hlt : L < q ^ (i + 1) := by
        calc L < i + 1 := by omega
          _ < 2 ^ (i + 1) := Nat.lt_two_pow_self
          _ ≤ q ^ (i + 1) := Nat.pow_le_pow_left hq2 _
      exact Nat.div_eq_of_lt hlt
    rw [htsum]
    have hIcc : Finset.Icc 1 B = Finset.Ico 1 (B + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm (1 : ℕ) i]
  have hScount : S ≤ ∑ j ∈ Finset.range L, F j := by
    have hcopb : Nat.Coprime b q := ((hq.coprime_iff_not_dvd).mpr hqb).symm
    have hterm : ∀ i ∈ Finset.Icc 1 B,
        L / q ^ i ≤ ∑ j ∈ Finset.range L,
          (if q ^ i ∣ (x0 + (j : ℤ) * (b : ℤ)).natAbs then 1 else 0) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hcopi : IsCoprime ((b : ℤ)) (((q ^ i : ℕ) : ℤ)) := by
        rw [Int.isCoprime_iff_nat_coprime]
        exact hcopb.pow_right i
      have hcard := count_dvd_ge L (q ^ i) x0 (b : ℤ) (pow_pos hq.pos i) hcopi
      rw [Finset.card_filter] at hcard
      refine le_trans hcard (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      by_cases hd : ((q ^ i : ℕ) : ℤ) ∣ x0 + (j : ℤ) * (b : ℤ)
      · have hd2 : q ^ i ∣ (x0 + (j : ℤ) * (b : ℤ)).natAbs :=
          Int.ofNat_dvd_left.mp hd
        rw [if_pos hd, if_pos hd2]
      · have hd2 : ¬ q ^ i ∣ (x0 + (j : ℤ) * (b : ℤ)).natAbs := by
          intro h
          exact hd (Int.ofNat_dvd_left.mpr h)
        rw [if_neg hd, if_neg hd2]
    calc S = ∑ i ∈ Finset.Icc 1 B, L / q ^ i := hSeq
      _ ≤ ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.range L,
            (if q ^ i ∣ (x0 + (j : ℤ) * (b : ℤ)).natAbs then 1 else 0) :=
          Finset.sum_le_sum hterm
      _ = ∑ j ∈ Finset.range L, ∑ i ∈ Finset.Icc 1 B,
            (if q ^ i ∣ (x0 + (j : ℤ) * (b : ℤ)).natAbs then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range L, F j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact (factorization_eq_sum_ind hq (hnatAbsfac j hj) (hFB j hj)).symm
  have hfactprod : (∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)).natAbs).factorization q =
      ∑ j ∈ Finset.range L, F j :=
    Nat.factorization_prod_apply hnatAbsfac
  have hdvd_nat : q ^ S ∣ ∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)).natAbs := by
    have hle : (q ^ S).factorization ≤
        (∏ j ∈ Finset.range L, (x0 + (j : ℤ) * (b : ℤ)).natAbs).factorization := by
      intro p
      by_cases hp : p.Prime
      · by_cases hpq : p = q
        · subst hpq
          rw [Nat.factorization_pow, hfactprod]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [hq.factorization]
          simp [hScount]
        · rw [Nat.factorization_pow]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [hq.factorization]
          simp [Finsupp.single_apply, hpq]
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    exact (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero) hnatprod).mp hle
  have hcast : ((q : ℤ) ^ S) = ((q ^ S : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, Int.ofNat_dvd_left, Int.natAbs_prod]
  exact hdvd_nat
theorem summable_finset_sum_of_forall {α ι : Type} [DecidableEq ι] [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] {s : Finset ι} {f : ι → ℕ → α}
    (h : ∀ i ∈ s, Summable (f i)) : Summable (fun m => ∑ i ∈ s, f i m) := by
  induction s using Finset.induction with
  | empty => simpa using summable_zero
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi)))
    have heq : (fun m => ∑ i ∈ insert a s, f i m) =
        (fun m => f a m + ∑ i ∈ s, f i m) := by
      funext m
      rw [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

theorem prove_claim_7 : claim_7 := by
  intro n s R a θ hθ0 hθ1 hexp hsym hdeg1
  have hsumA0 : (∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ)) = 0 := by
    rw [← Rat.cast_sum, hdeg1]
    simp
  have hs2 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h
    exact hshift.congr (fun m => by rw [Nat.cast_add, Nat.cast_one])
  have hsummC_of : ∀ C : ℝ, Summable (fun m : ℕ => C / ((m : ℝ) + 1) ^ 2) := by
    intro C
    exact (hs2.mul_left C).congr (fun m => mul_one_div C _)
  have hg_summable : ∀ i : ℕ, 2 ≤ i → ∀ k : ℕ,
      Summable (fun m : ℕ => (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹) := by
    intro i hi k
    set C : ℝ := (θ ^ i)⁻¹ + 4 with hCdef
    have hC4 : (4 : ℝ) ≤ C := by
      rw [hCdef]
      have := inv_nonneg.mpr (pow_nonneg hθ0.le i)
      linarith
    apply Summable.of_norm_bounded (hsummC_of C)
    intro m
    set x : ℝ := (m : ℝ) + 1 + θ + (k : ℝ) with hxdef
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hx1 : (1 : ℝ) ≤ x := by rw [hxdef]; linarith
    have hxpos : 0 < x := by linarith
    have hxm : (m : ℝ) + 1 ≤ x := by rw [hxdef]; linarith [hθ0.le]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hxpos i))]
    calc (x ^ i)⁻¹ ≤ (x ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos hxpos 2) (pow_le_pow_right₀ hx1 hi)
      _ ≤ (((m : ℝ) + 1) ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos (by positivity) 2)
            (by
              have hnn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
              exact pow_le_pow_left₀ hnn hxm 2)
      _ ≤ C / ((m : ℝ) + 1) ^ 2 := by
          have hy : (0 : ℝ) ≤ (((m : ℝ) + 1) ^ 2)⁻¹ :=
            inv_nonneg.mpr (by positivity)
          rw [div_eq_mul_one_div, one_div]
          calc (((m : ℝ) + 1) ^ 2)⁻¹ = 1 * (((m : ℝ) + 1) ^ 2)⁻¹ := by ring
            _ ≤ C * (((m : ℝ) + 1) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_trans (by norm_num) hC4) hy
  have hzeta_summable : ∀ i : ℕ, 2 ≤ i →
      Summable (fun ℓ : ℕ => (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
    intro i hi
    set C : ℝ := (θ ^ i)⁻¹ + 4 with hCdef
    have hC4 : (4 : ℝ) ≤ C := by
      rw [hCdef]
      have := inv_nonneg.mpr (pow_nonneg hθ0.le i)
      linarith
    apply Summable.of_norm_bounded (hsummC_of C)
    intro ℓ
    have hpos : (0 : ℝ) < (ℓ : ℝ) + θ := by
      have hnn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hpos i))]
    by_cases hℓ : ℓ = 0
    · subst hℓ
      have e : C / (((0 : ℕ) : ℝ) + 1) ^ 2 = C := by norm_num [hCdef]
      rw [e]
      simp only [Nat.cast_zero, zero_add]
      rw [hCdef]
      have := inv_nonneg.mpr (pow_nonneg hθ0.le i)
      linarith
    · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ
      have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
      have hbase1 : (1 : ℝ) ≤ (ℓ : ℝ) + θ := by linarith [hθ0.le]
      have hbase : ((ℓ : ℝ) + 1) / 2 ≤ (ℓ : ℝ) + θ := by linarith [hθ0.le]
      calc (((ℓ : ℝ) + θ) ^ i)⁻¹ ≤ (((ℓ : ℝ) + θ) ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos hpos 2) (pow_le_pow_right₀ hbase1 hi)
        _ ≤ ((((ℓ : ℝ) + 1) / 2) ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos (by positivity) 2)
              (pow_le_pow_left₀ (by positivity) hbase 2)
        _ = 4 / ((ℓ : ℝ) + 1) ^ 2 := by norm_num [div_pow, inv_div]
        _ ≤ C / ((ℓ : ℝ) + 1) ^ 2 := by
            rw [div_eq_mul_one_div (4 : ℝ) (((ℓ : ℝ) + 1) ^ 2),
              div_eq_mul_one_div C (((ℓ : ℝ) + 1) ^ 2)]
            exact mul_le_mul_of_nonneg_right hC4 (by positivity)
  have hd_summable : ∀ k : ℕ,
      Summable (fun m : ℕ => (((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ -
        (((m : ℝ) + 1 + θ))⁻¹) := by
    intro k
    apply Summable.of_norm_bounded (hsummC_of (k : ℝ))
    intro m
    set c : ℝ := (m : ℝ) + 1 + θ with hcdef
    set x : ℝ := (m : ℝ) + 1 + θ + (k : ℝ) with hxdef
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hc1 : (1 : ℝ) ≤ c := by rw [hcdef]; linarith
    have hcpos : 0 < c := by linarith
    have hxpos : 0 < x := by rw [hxdef]; linarith
    have hxc : x = c + (k : ℝ) := by rw [hxdef, hcdef]
    have heq : x⁻¹ - c⁻¹ = -((k : ℝ) / (x * c)) := by
      rw [hxc]
      have h1 : c + (k : ℝ) ≠ 0 := by positivity
      have h2 : c ≠ 0 := ne_of_gt hcpos
      field_simp
      ring
    have hnorm : ‖x⁻¹ - c⁻¹‖ = (k : ℝ) / (x * c) := by
      rw [heq, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hknn (mul_pos hxpos hcpos).le)]
    have hcm : (m : ℝ) + 1 ≤ c := by rw [hcdef]; linarith [hθ0.le]
    have hxm : (m : ℝ) + 1 ≤ x := by linarith [hknn]
    calc ‖x⁻¹ - c⁻¹‖ = (k : ℝ) / (x * c) := hnorm
      _ ≤ (k : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 1)) := by
          apply div_le_div_of_nonneg_left hknn (by positivity)
          exact mul_le_mul hxm hcm (by positivity) (by linarith)
      _ = (k : ℝ) / ((m : ℝ) + 1) ^ 2 := by rw [pow_two]
  set F : ℕ → ℕ → ℝ := fun i m =>
    ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) * (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹ with hFdef
  have hFapp : ∀ i m, F i m =
      ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) * (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹ :=
    fun i m => rfl
  have hexpm : ∀ m : ℕ, R ((m : ℝ) + 1 + θ) = ∑ i ∈ Finset.Icc 1 s, F i m := by
    intro m
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [hexp _ (fun k _ => ne_of_gt (by
      have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith))]
    apply Finset.sum_congr rfl
    intro i _
    rw [hFapp i m]
    apply Finset.sum_congr rfl
    intro k _
    rw [div_eq_mul_inv,
      show ((m : ℝ) + 1 + θ) + (k : ℝ) = (m : ℝ) + 1 + θ + (k : ℝ) from by ring]
  have hF1_eq : ∀ m : ℕ, F 1 m =
      ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
        ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ - (((m : ℝ) + 1 + θ))⁻¹) := by
    intro m
    rw [hFapp 1 m]
    have hper : ∀ k ∈ Finset.range (n + 1),
        (a 1 k : ℝ) * (((m : ℝ) + 1 + θ + (k : ℝ)) ^ 1)⁻¹ =
          (a 1 k : ℝ) * (((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ :=
      fun k _ => by rw [pow_one]
    rw [Finset.sum_congr rfl hper,
      Finset.sum_congr rfl (fun k _ => mul_sub (a 1 k : ℝ)
        (((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ (((m : ℝ) + 1 + θ))⁻¹),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsumA0]
    simp
  have hF_summable : ∀ i ∈ Finset.Icc 1 s, Summable (F i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hi1 : i = 1
    · subst hi1
      have hFeq : F 1 = fun m : ℕ => ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
          ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ - (((m : ℝ) + 1 + θ))⁻¹) :=
        funext hF1_eq
      rw [hFeq]
      apply summable_finset_sum_of_forall
      intro k _
      exact (hd_summable k).mul_left _
    · have hi2 : 2 ≤ i := by omega
      have hFeq : F i = fun m : ℕ => ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
          (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹ :=
        funext fun m => hFapp i m
      rw [hFeq]
      apply summable_finset_sum_of_forall
      intro k _
      exact (hg_summable i hi2 k).mul_left _
  have hinner_tsum : ∀ k : ℕ,
      (∑' m : ℕ, ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ - (((m : ℝ) + 1 + θ))⁻¹)) =
        -∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹ := by
    intro k
    set g : ℕ → ℝ := fun ℓ => (((ℓ : ℝ) + θ))⁻¹ with hgdef
    have hterm_eq : ∀ m : ℕ, (((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ -
        (((m : ℝ) + 1 + θ))⁻¹ = g (m + k + 1) - g (m + 1) := by
      intro m
      show (((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ - (((m : ℝ) + 1 + θ))⁻¹ =
        ((((m + k + 1 : ℕ) : ℝ) + θ))⁻¹ - ((((m + 1 : ℕ) : ℝ) + θ))⁻¹
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    have hpart_eq : ∀ M : ℕ,
        (∑ m ∈ Finset.range M, ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ -
          (((m : ℝ) + 1 + θ))⁻¹)) =
          (∑ ℓ ∈ Finset.Ico (M + 1) (M + k + 1), g ℓ) -
            (∑ ℓ ∈ Finset.Icc 1 k, g ℓ) := by
      intro M
      have e1 : (∑ m ∈ Finset.range M, g (m + k + 1)) =
          ∑ ℓ ∈ Finset.Ico (k + 1) (M + k + 1), g ℓ := by
        rw [Finset.sum_Ico_eq_sum_range,
          show (M + k + 1) - (k + 1) = M from by omega]
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        omega
      have e2 : (∑ m ∈ Finset.range M, g (m + 1)) =
          ∑ ℓ ∈ Finset.Ico 1 (M + 1), g ℓ := by
        rw [Finset.sum_Ico_eq_sum_range,
          show (M + 1) - 1 = M from by omega]
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        omega
      have hIcck : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      have e3 : (∑ ℓ ∈ Finset.Ico (k + 1) (M + k + 1), g ℓ) -
            (∑ ℓ ∈ Finset.Ico 1 (M + 1), g ℓ) =
          (∑ ℓ ∈ Finset.Ico (M + 1) (M + k + 1), g ℓ) -
            (∑ ℓ ∈ Finset.Icc 1 k, g ℓ) := by
        rw [hIcck,
          Finset.sum_Ico_eq_sub g (show k + 1 ≤ M + k + 1 by omega),
          Finset.sum_Ico_eq_sub g (show 1 ≤ M + 1 by omega),
          Finset.sum_Ico_eq_sub g (show 1 ≤ k + 1 by omega),
          Finset.sum_Ico_eq_sub g (show M + 1 ≤ M + k + 1 by omega)]
        linarith
      rw [Finset.sum_congr rfl (fun m _ => hterm_eq m),
        Finset.sum_sub_distrib, e1, e2]
      exact e3
    have htail_tendsto : Filter.Tendsto
        (fun M : ℕ => ∑ ℓ ∈ Finset.Ico (M + 1) (M + k + 1), g ℓ)
        Filter.atTop (nhds 0) := by
      have htendsto_bound : Filter.Tendsto
          (fun M : ℕ => (k : ℝ) / ((M : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have htop : Filter.Tendsto (fun M : ℕ => ((M : ℝ) + 1))
            Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop htop
      refine squeeze_zero_norm (fun M => ?_) htendsto_bound
      have hcard : (Finset.Ico (M + 1) (M + k + 1)).card = k := by
        rw [Nat.card_Ico]
        omega
      have htermnonneg : ∀ ℓ ∈ Finset.Ico (M + 1) (M + k + 1), 0 ≤ g ℓ := by
        intro ℓ _
        rw [hgdef]
        apply inv_nonneg.mpr
        have hnn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        positivity
      have htermbound : ∀ ℓ ∈ Finset.Ico (M + 1) (M + k + 1),
          g ℓ ≤ ((M : ℝ) + 1)⁻¹ := by
        intro ℓ hℓ
        rw [Finset.mem_Ico] at hℓ
        rw [hgdef]
        apply inv_anti₀ (by positivity)
        have h1 : (M : ℝ) + 1 ≤ (ℓ : ℝ) := by
          have h2 : M + 1 ≤ ℓ := hℓ.1
          exact_mod_cast h2
        linarith [hθ0.le]
      calc ‖∑ ℓ ∈ Finset.Ico (M + 1) (M + k + 1), g ℓ‖ =
            ∑ ℓ ∈ Finset.Ico (M + 1) (M + k + 1), g ℓ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg htermnonneg)]
        _ ≤ ∑ _ℓ ∈ Finset.Ico (M + 1) (M + k + 1), ((M : ℝ) + 1)⁻¹ :=
            Finset.sum_le_sum htermbound
        _ = (k : ℝ) / ((M : ℝ) + 1) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
    have hpart_tendsto := (hd_summable k).hasSum.tendsto_sum_nat
    have hlim2 : Filter.Tendsto
        (fun M : ℕ => ∑ m ∈ Finset.range M, ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ -
          (((m : ℝ) + 1 + θ))⁻¹))
        Filter.atTop (nhds (-∑ ℓ ∈ Finset.Icc 1 k, g ℓ)) := by
      have h := Filter.Tendsto.congr (fun M => (hpart_eq M).symm)
        (htail_tendsto.sub tendsto_const_nhds)
      simpa using h
    exact tendsto_nhds_unique hpart_tendsto hlim2
  have hF1tsum : (∑' m : ℕ, F 1 m) =
      -∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
        ∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹ := by
    calc (∑' m : ℕ, F 1 m) =
          ∑' m : ℕ, ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
            ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ - (((m : ℝ) + 1 + θ))⁻¹) :=
          tsum_congr hF1_eq
      _ = ∑ k ∈ Finset.range (n + 1), ∑' m : ℕ, (a 1 k : ℝ) *
            ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ - (((m : ℝ) + 1 + θ))⁻¹) :=
          Summable.tsum_finsetSum (fun k _ => (hd_summable k).mul_left _)
      _ = ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
            (∑' m : ℕ, ((((m : ℝ) + 1 + θ + (k : ℝ)))⁻¹ -
              (((m : ℝ) + 1 + θ))⁻¹)) :=
          Finset.sum_congr rfl (fun k _ => tsum_mul_left)
      _ = ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
            (-∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹) :=
          Finset.sum_congr rfl (fun k _ => by rw [hinner_tsum k])
      _ = -∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
            ∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹ := by
          rw [Finset.sum_congr rfl (g := fun k => -((a 1 k : ℝ) *
            ∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹))
            (fun k _ => by rw [mul_neg])]
          exact Finset.sum_neg_distrib (fun k => (a 1 k : ℝ) *
            ∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹)
  have hge2_tsum : ∀ i k : ℕ, 2 ≤ i →
      (∑' m : ℕ, (a i k : ℝ) * (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹) =
        (a i k : ℝ) * (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) -
          (a i k : ℝ) * (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
    intro i k hi
    have hterm : ∀ m : ℕ, (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹ =
        (fun ℓ : ℕ => (((ℓ : ℝ) + θ) ^ i)⁻¹) (m + (k + 1)) := by
      intro m
      show (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹ =
        ((((m + (k + 1) : ℕ) : ℝ) + θ) ^ i)⁻¹
      congr 2
      push_cast
      ring
    have hinner : (∑' m : ℕ, (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹) =
        (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) -
          ∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹ := by
      have h := (hzeta_summable i hi).sum_add_tsum_nat_add (k + 1)
      rw [tsum_congr hterm]
      linarith [h]
    rw [tsum_mul_left, hinner]
    ring
  have heven_zero : ∀ i : ℕ, Even i → 1 ≤ i → i ≤ s →
      (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) = 0 := by
    intro i hi_even hi1 his
    have hsymR : ∀ k ∈ Finset.range (n + 1),
        ((a i (n - k) : ℚ) : ℝ) = -((a i k : ℚ) : ℝ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h := hsym i k hi1 his (by omega)
      rw [hi_even.neg_one_pow, one_mul] at h
      have h' : a i (n - k) = -(a i k) := by linarith [h]
      exact_mod_cast h'
    have hrev : (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) =
        ∑ k ∈ Finset.range (n + 1), ((a i (n - k) : ℚ) : ℝ) := by
      have h := Finset.sum_range_reflect (fun k => ((a i k : ℚ) : ℝ)) (n + 1)
      rw [← h]
      apply Finset.sum_congr rfl
      intro j _
      rw [show n + 1 - 1 - j = n - j from by omega]
    have hSS : (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) =
        -(∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) := by
      calc (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) =
            ∑ k ∈ Finset.range (n + 1), ((a i (n - k) : ℚ) : ℝ) := hrev
        _ = ∑ k ∈ Finset.range (n + 1), -((a i k : ℚ) : ℝ) :=
            Finset.sum_congr rfl hsymR
        _ = -(∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) :=
            Finset.sum_neg_distrib (fun k => ((a i k : ℚ) : ℝ))
    linarith [hSS]
  by_cases hs0 : s = 0
  · subst hs0
    have hR0 : ∀ m : ℕ, R ((m : ℝ) + 1 + θ) = 0 := by
      intro m
      have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [hexp _ (fun k _ => ne_of_gt (by
        have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith))]
      have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
        ext x
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hempty]
      simp
    rw [tsum_congr hR0]
    have hempty1 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    have hempty3 : Finset.Icc 3 0 = (∅ : Finset ℕ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty1, hempty3]
    simp
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    have htsumR : (∑' m : ℕ, R ((m : ℝ) + 1 + θ)) =
        ∑ i ∈ Finset.Icc 1 s, (∑' m : ℕ, F i m) := by
      rw [tsum_congr hexpm]
      exact Summable.tsum_finsetSum hF_summable
    have hsplit : ∀ T : ℕ → ℝ,
        (∑ i ∈ Finset.Icc 1 s, T i) = T 1 + ∑ i ∈ Finset.Icc 2 s, T i := by
      intro T
      have hseteq : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hseteq, Finset.sum_insert (by
        simp only [Finset.mem_Icc]
        omega)]
    have hTge2 : ∀ i ∈ Finset.Icc 2 s, (∑' m : ℕ, F i m) =
        (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
            (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) -
          ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
            (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      calc (∑' m : ℕ, F i m) =
            ∑' m : ℕ, ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
              (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹ :=
            tsum_congr (fun m => hFapp i m)
        _ = ∑ k ∈ Finset.range (n + 1), ∑' m : ℕ, (a i k : ℝ) *
              (((m : ℝ) + 1 + θ + (k : ℝ)) ^ i)⁻¹ :=
            Summable.tsum_finsetSum (fun k _ => (hg_summable i hi.1 k).mul_left _)
        _ = ∑ k ∈ Finset.range (n + 1), ((a i k : ℝ) *
              (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) -
              (a i k : ℝ) *
                (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹)) :=
            Finset.sum_congr rfl (fun k _ => hge2_tsum i k hi.1)
        _ = (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
              (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) -
            ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
              (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hodd_eq : (∑ i ∈ Finset.Icc 2 s, (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
          (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹)) =
        ∑ i ∈ (Finset.Icc 3 s).filter Odd, (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
          (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
      have hseteq : (Finset.Icc 3 s).filter Odd = (Finset.Icc 2 s).filter Odd := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h3, hxs⟩, hodd⟩
          exact ⟨⟨by omega, hxs⟩, hodd⟩
        · rintro ⟨⟨h2, hxs⟩, ⟨t, ht⟩⟩
          exact ⟨⟨by omega, hxs⟩, ⟨t, ht⟩⟩
      rw [hseteq]
      have hsplit2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 s) Odd
        (fun i => (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
          (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹))
      have hnot0 : (∑ i ∈ (Finset.Icc 2 s).filter (fun i => ¬Odd i),
          (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
            (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        have hev : Even i := Nat.not_odd_iff_even.mp hi.2
        rw [heven_zero i hev (by omega) hi.1.2]
        simp
      linarith [hsplit2, hnot0]
    have hρ0_eq : (-∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.Icc 1 s, (a i k : ℝ) / (((ℓ : ℝ) + θ) ^ i)) =
        (∑' m : ℕ, F 1 m) -
          ∑ i ∈ Finset.Icc 2 s, ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
            (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
      have hswap : (∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
            ∑ i ∈ Finset.Icc 1 s, (a i k : ℝ) / (((ℓ : ℝ) + θ) ^ i)) =
          ∑ i ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
            (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
        have step1 : (∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
              ∑ i ∈ Finset.Icc 1 s, (a i k : ℝ) / (((ℓ : ℝ) + θ) ^ i)) =
            ∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
              ∑ i ∈ Finset.Icc 1 s, (a i k : ℝ) * (((ℓ : ℝ) + θ) ^ i)⁻¹ := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro ℓ _
          apply Finset.sum_congr rfl
          intro i _
          rw [div_eq_mul_inv]
        rw [step1]
        calc (∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
              ∑ i ∈ Finset.Icc 1 s, (a i k : ℝ) * (((ℓ : ℝ) + θ) ^ i)⁻¹) =
            ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
              ∑ ℓ ∈ Finset.range (k + 1), (a i k : ℝ) * (((ℓ : ℝ) + θ) ^ i)⁻¹ :=
            Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
          _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
              (a i k : ℝ) * (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹) :=
            Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
              (fun i _ => by rw [Finset.mul_sum]))
          _ = ∑ i ∈ Finset.Icc 1 s, ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
              (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹) :=
            Finset.sum_comm
      have hi1eq : (∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
            (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ 1)⁻¹)) =
          ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
            (∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹) := by
        have hper : ∀ k : ℕ, (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ 1)⁻¹) =
            (θ)⁻¹ + ∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹ := by
          intro k
          have e_pow : (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ 1)⁻¹) =
              ∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ))⁻¹ :=
            Finset.sum_congr rfl (fun ℓ _ => by rw [pow_one])
          rw [e_pow]
          have hIcck : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_Ico]
            omega
          have h01 : (∑ ℓ ∈ Finset.Ico (0 : ℕ) 1, (((ℓ : ℝ) + θ))⁻¹) = (θ)⁻¹ := by
            have hset : Finset.Ico (0 : ℕ) 1 = ({0} : Finset ℕ) := by
              ext x
              simp only [Finset.mem_Ico, Finset.mem_singleton]
              omega
            rw [hset]
            simp
          calc (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ))⁻¹) =
                ∑ ℓ ∈ Finset.Ico 0 (k + 1), (((ℓ : ℝ) + θ))⁻¹ := by
                rw [Finset.range_eq_Ico]
            _ = (∑ ℓ ∈ Finset.Ico (0 : ℕ) 1, (((ℓ : ℝ) + θ))⁻¹) +
                (∑ ℓ ∈ Finset.Ico 1 (k + 1), (((ℓ : ℝ) + θ))⁻¹) :=
                (Finset.sum_Ico_consecutive (fun ℓ : ℕ => (((ℓ : ℝ) + θ))⁻¹) (show (0 : ℕ) ≤ 1 by omega) (show 1 ≤ k + 1 by omega)).symm
            _ = (θ)⁻¹ + ∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹ := by
                rw [h01, hIcck]
        calc (∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
              (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ 1)⁻¹)) =
            ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
              ((θ)⁻¹ + ∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹) :=
            Finset.sum_congr rfl (fun k _ => by rw [hper k])
          _ = ∑ k ∈ Finset.range (n + 1), ((a 1 k : ℝ) * (θ)⁻¹ +
              (a 1 k : ℝ) * (∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹)) :=
            Finset.sum_congr rfl (fun k _ => mul_add _ _ _)
          _ = (∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) * (θ)⁻¹) +
              (∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
                (∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹)) :=
            Finset.sum_add_distrib
          _ = ∑ k ∈ Finset.range (n + 1), (a 1 k : ℝ) *
              (∑ ℓ ∈ Finset.Icc 1 k, (((ℓ : ℝ) + θ))⁻¹) := by
              rw [← Finset.sum_mul, hsumA0]
              simp
      rw [hF1tsum, hswap,
        hsplit (fun i => ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
          (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹))]
      linarith [hi1eq]
    calc (∑' m : ℕ, R ((m : ℝ) + 1 + θ)) =
          ∑ i ∈ Finset.Icc 1 s, (∑' m : ℕ, F i m) := htsumR
      _ = (∑' m : ℕ, F 1 m) + ∑ i ∈ Finset.Icc 2 s, (∑' m : ℕ, F i m) :=
          hsplit _
      _ = (∑' m : ℕ, F 1 m) + ∑ i ∈ Finset.Icc 2 s,
            ((∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
              (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) -
            ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
              (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹)) := by
          rw [Finset.sum_congr rfl hTge2]
      _ = (∑' m : ℕ, F 1 m) +
            ((∑ i ∈ Finset.Icc 2 s, (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
              (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹)) -
            (∑ i ∈ Finset.Icc 2 s, ∑ k ∈ Finset.range (n + 1), (a i k : ℝ) *
              (∑ ℓ ∈ Finset.range (k + 1), (((ℓ : ℝ) + θ) ^ i)⁻¹))) := by
          rw [Finset.sum_sub_distrib]
      _ = (-∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
            ∑ i ∈ Finset.Icc 1 s, (a i k : ℝ) / (((ℓ : ℝ) + θ) ^ i)) +
          ∑ i ∈ (Finset.Icc 3 s).filter Odd,
            (∑ k ∈ Finset.range (n + 1), (a i k : ℝ)) *
              (∑' ℓ : ℕ, (((ℓ : ℝ) + θ) ^ i)⁻¹) := by
          linarith [hρ0_eq, hodd_eq]

theorem isIntQ_intCast (z : ℤ) : isIntQ ((z : ℚ)) := ⟨z, rfl⟩

theorem isIntQ_ofNat (m : ℕ) : isIntQ ((m : ℚ)) := ⟨(m : ℤ), by simp⟩

theorem isIntQ_add {x y : ℚ} (hx : isIntQ x) (hy : isIntQ y) : isIntQ (x + y) := by
  obtain ⟨zx, hzx⟩ := hx
  obtain ⟨zy, hzy⟩ := hy
  exact ⟨zx + zy, by rw [hzx, hzy]; push_cast; ring⟩

theorem isIntQ_mul {x y : ℚ} (hx : isIntQ x) (hy : isIntQ y) : isIntQ (x * y) := by
  obtain ⟨zx, hzx⟩ := hx
  obtain ⟨zy, hzy⟩ := hy
  exact ⟨zx * zy, by rw [hzx, hzy]; push_cast; ring⟩

theorem isIntQ_neg {x : ℚ} (hx : isIntQ x) : isIntQ (-x) := by
  obtain ⟨zx, hzx⟩ := hx
  exact ⟨-zx, by rw [hzx]; push_cast; ring⟩

theorem isIntQ_pow {x : ℚ} (hx : isIntQ x) (m : ℕ) : isIntQ (x ^ m) := by
  obtain ⟨zx, hzx⟩ := hx
  exact ⟨zx ^ m, by rw [hzx]; push_cast; ring⟩

theorem isIntQ_sum {ι : Type} [DecidableEq ι] {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, isIntQ (f i)) : isIntQ (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntQ_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi))))

theorem isIntQ_prod {ι : Type} [DecidableEq ι] {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, isIntQ (f i)) : isIntQ (∏ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isIntQ_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi))))

theorem pow_prod_sum_aux {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (a : ℚ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]


theorem prove_claim_11 : claim_11 := by
  intro n s a θ hsprang
  have hterm : ∀ k ∈ Finset.range (n + 1), ∀ ℓ ∈ Finset.range (k + 1),
      isIntQ (((dn (n + 1) : ℚ)) ^ (s + 1) *
        (∑ i ∈ Finset.Icc 1 s, (a i k : ℚ) / (((ℓ : ℚ) + θ) ^ i))) := by
    intro k hk ℓ hℓ
    rw [Finset.mem_range] at hk hℓ
    exact hsprang k ℓ (by omega) (by omega)
  have hmain : isIntQ (((dn (n + 1) : ℚ)) ^ (s + 1) *
      (-∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.Icc 1 s, (a i k : ℚ) / (((ℓ : ℚ) + θ) ^ i))) := by
    have heq : ((dn (n + 1) : ℚ)) ^ (s + 1) *
        (-∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.Icc 1 s, (a i k : ℚ) / (((ℓ : ℚ) + θ) ^ i)) =
        -(∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1),
          ((dn (n + 1) : ℚ)) ^ (s + 1) *
            (∑ i ∈ Finset.Icc 1 s, (a i k : ℚ) / (((ℓ : ℚ) + θ) ^ i))) := by
      rw [mul_neg, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    rw [heq]
    exact isIntQ_neg (isIntQ_sum (fun k hk =>
      isIntQ_sum (fun ℓ hℓ => hterm k hk ℓ hℓ)))
  exact hmain
theorem prove_claim_10 : claim_10 := by
  intro n s S a cf hcf_int hformula i hi_odd hi3 his
  classical
  have h1i : 1 ≤ i := by omega
  have hak : ∀ k ∈ Finset.range (n + 1),
      isIntQ (((dn n : ℚ)) ^ (s + 1 - i) * (a i k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkn : k ≤ n := by omega
    rw [hformula i k h1i his hkn]
    have hfactor : ((dn n : ℚ)) ^ (s + 1 - i) *
        ((((n.choose k : ℕ) : ℚ) ^ (s + 1)) *
          ∑ ℓp ∈ (((S.attach).pi (fun _ => Finset.range (s + 2))) ×ˢ
              (((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach.pi
                (fun _ => Finset.range (s + 2)))).filter
            (fun ℓp => (∑ θ ∈ S.attach, ℓp.1 θ (Finset.mem_univ θ)) +
              (∑ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
                ℓp.2 j (Finset.mem_univ j)) = s + 1 - i),
            (∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
            (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
              (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((s + ℓp.2 j (Finset.mem_univ j)).choose
                  (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                  (ℓp.2 j (Finset.mem_univ j))))) =
        (((n.choose k : ℕ) : ℚ) ^ (s + 1)) *
          ∑ ℓp ∈ (((S.attach).pi (fun _ => Finset.range (s + 2))) ×ˢ
              (((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach.pi
                (fun _ => Finset.range (s + 2)))).filter
            (fun ℓp => (∑ θ ∈ S.attach, ℓp.1 θ (Finset.mem_univ θ)) +
              (∑ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
                ℓp.2 j (Finset.mem_univ j)) = s + 1 - i),
            ((dn n : ℚ)) ^ (s + 1 - i) *
              ((∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
              (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
                (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                  (((s + ℓp.2 j (Finset.mem_univ j)).choose
                    (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                  ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                    (ℓp.2 j (Finset.mem_univ j))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓp _
      ring
    rw [hfactor]
    apply isIntQ_mul (isIntQ_pow (isIntQ_ofNat _) _)
    apply isIntQ_sum
    intro ℓp hℓp
    rw [Finset.mem_filter] at hℓp
    obtain ⟨hmem, hsumℓ⟩ := hℓp
    have hdistrib : ((dn n : ℚ)) ^ (s + 1 - i) *
        ((∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
        (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
          (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
            (((s + ℓp.2 j (Finset.mem_univ j)).choose
              (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
            ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
              (ℓp.2 j (Finset.mem_univ j))))) =
        (∏ θ ∈ S.attach, ((dn n : ℚ)) ^ (ℓp.1 θ (Finset.mem_univ θ)) *
          cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
        (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
          ((dn n : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)) *
            ((-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
              (((s + ℓp.2 j (Finset.mem_univ j)).choose
                (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
              ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                (ℓp.2 j (Finset.mem_univ j))))) := by
      have eθ : (∏ θ ∈ S.attach, ((dn n : ℚ)) ^ (ℓp.1 θ (Finset.mem_univ θ)) *
            cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) =
          (∏ θ ∈ S.attach, ((dn n : ℚ)) ^ (ℓp.1 θ (Finset.mem_univ θ))) *
            (∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) :=
        Finset.prod_mul_distrib
      have ej : (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
            ((dn n : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)) *
              ((-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((s + ℓp.2 j (Finset.mem_univ j)).choose
                  (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                  (ℓp.2 j (Finset.mem_univ j))))) =
          (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
            ((dn n : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j))) *
            (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
              (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((s + ℓp.2 j (Finset.mem_univ j)).choose
                  (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                  (ℓp.2 j (Finset.mem_univ j)))) :=
        Finset.prod_mul_distrib
      calc ((dn n : ℚ)) ^ (s + 1 - i) *
            ((∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
            (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
              (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((s + ℓp.2 j (Finset.mem_univ j)).choose
                  (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                  (ℓp.2 j (Finset.mem_univ j))))) =
            (((dn n : ℚ)) ^ ((∑ θ ∈ S.attach, ℓp.1 θ (Finset.mem_univ θ)) +
              (∑ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
                ℓp.2 j (Finset.mem_univ j)))) *
            ((∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
            (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
              (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((s + ℓp.2 j (Finset.mem_univ j)).choose
                  (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                  (ℓp.2 j (Finset.mem_univ j))))) := by
            rw [← hsumℓ]
        _ = (((∏ θ ∈ S.attach, ((dn n : ℚ)) ^ (ℓp.1 θ (Finset.mem_univ θ))) *
              (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
                ((dn n : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)))) *
            ((∏ θ ∈ S.attach, cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
            (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
              (-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((s + ℓp.2 j (Finset.mem_univ j)).choose
                  (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                  (ℓp.2 j (Finset.mem_univ j)))))) := by
            rw [pow_add, pow_prod_sum_aux, pow_prod_sum_aux]
        _ = (∏ θ ∈ S.attach, ((dn n : ℚ)) ^ (ℓp.1 θ (Finset.mem_univ θ)) *
              cf θ.1 (ℓp.1 θ (Finset.mem_univ θ)) k) *
            (∏ j ∈ ((Finset.range (n + 1)).filter (fun j => j ≠ k)).attach,
              ((dn n : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)) *
                ((-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                  (((s + ℓp.2 j (Finset.mem_univ j)).choose
                    (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                  ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                    (ℓp.2 j (Finset.mem_univ j))))) := by
            rw [eθ, ej]
            ring
    rw [hdistrib]
    apply isIntQ_mul
    · apply isIntQ_prod
      intro θ _
      exact hcf_int θ.1 θ.2 _ k
    · apply isIntQ_prod
      intro j _
      obtain ⟨hjrange, hjk⟩ := Finset.mem_filter.mp j.2
      rw [Finset.mem_range] at hjrange
      have hmem : ((j.1 : ℤ) - (k : ℤ)).natAbs ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        have hjkn : j.1 ≠ k := hjk
        omega
      have hdvd : ((j.1 : ℤ) - (k : ℤ)) ∣ ((dn n : ℕ) : ℤ) := by
        rw [← Int.natAbs_dvd_natAbs]
        exact Finset.dvd_lcm hmem
      obtain ⟨w, hw⟩ := hdvd
      have hneZ : ((j.1 : ℤ) - (k : ℤ)) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hjk)
      have hne : ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ)) ≠ 0 := by
        exact_mod_cast hneZ
      have hwQ : ((dn n : ℕ) : ℚ) = ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ)) * (w : ℚ) := by
        exact_mod_cast hw
      have hdivw : ((dn n : ℕ) : ℚ) / ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ)) = (w : ℚ) := by
        rw [hwQ, mul_div_cancel_left₀ _ hne]
      have heq : ((dn n : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)) *
            ((-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
              (((s + ℓp.2 j (Finset.mem_univ j)).choose
                (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
              ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                (ℓp.2 j (Finset.mem_univ j)))) =
          (((s + ℓp.2 j (Finset.mem_univ j)).choose
              (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) *
            (((-1 : ℚ)) * (w : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)) := by
        calc ((dn n : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)) *
              ((-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((s + ℓp.2 j (Finset.mem_univ j)).choose
                  (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) /
                ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ) ^
                  (ℓp.2 j (Finset.mem_univ j)))) =
            (((s + ℓp.2 j (Finset.mem_univ j)).choose
                (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) *
              ((-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) *
                (((dn n : ℕ) : ℚ) /
                  ((((j.1 : ℤ) - (k : ℤ) : ℤ) : ℚ))) ^
                  (ℓp.2 j (Finset.mem_univ j))) := by
              rw [div_pow]
              ring
          _ = (((s + ℓp.2 j (Finset.mem_univ j)).choose
                (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) *
              ((-1 : ℚ) ^ (ℓp.2 j (Finset.mem_univ j)) * (w : ℚ) ^
                (ℓp.2 j (Finset.mem_univ j))) := by
              rw [hdivw]
          _ = (((s + ℓp.2 j (Finset.mem_univ j)).choose
                (ℓp.2 j (Finset.mem_univ j)) : ℕ) : ℚ) *
              (((-1 : ℚ)) * (w : ℚ)) ^ (ℓp.2 j (Finset.mem_univ j)) := by
              rw [mul_pow]
      rw [heq]
      apply isIntQ_mul (isIntQ_ofNat _)
      apply isIntQ_pow
      have hneg1 : isIntQ (-1 : ℚ) := ⟨-1, by simp⟩
      exact isIntQ_mul hneg1 (isIntQ_intCast w)
  have hfin : isIntQ (((dn n : ℚ)) ^ (s + 1 - i) *
      (∑ k ∈ Finset.range (n + 1), (a i k : ℚ))) := by
    rw [Finset.mul_sum]
    exact isIntQ_sum hak
  obtain ⟨z, hz⟩ := hfin
  exact ⟨z, hz⟩

theorem prove_claim_9 : claim_9 := by
  intro r n b a k ℓ M D E w e hr hbpos ha1 hab hcop hDden hDpos hDvd hw hM hE he hval hnpos
  classical
  set N : ℕ := n / D with hNdef
  set U : ℕ := ∏ p ∈ b.primeFactors, p ^ (e p) with hUdef
  set V : ℕ := (Nat.factorial N) ^ E with hVdef
  have hb0Q : (b : ℚ) ≠ 0 := by
    have hpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hbpos
    exact ne_of_gt hpos
  have hVpos : 0 < V := by
    rw [hVdef]
    exact pow_pos (Nat.factorial_pos N) E
  have hdnn : dn n ≠ 0 := by
    intro hzero
    rw [show dn n = (Finset.Icc 1 n).lcm id from rfl,
      Finset.lcm_eq_zero_iff] at hzero
    obtain ⟨x, hx, hx0⟩ := hzero
    rw [Finset.mem_Icc] at hx
    simp only [id_eq] at hx0
    omega
  have hFint : ∀ ℓ' : ℕ, ∃ z : ℤ, ((dn n : ℚ) ^ ℓ') *
      ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
        (fPolyAt b w M a k).coeff ℓ')) = (z : ℚ) := by
    intro ℓ'
    by_cases hℓM : ℓ' ≤ M
    · have hcoeff : (fPolyAt b w M a k).coeff ℓ' =
          ∑ J ∈ Finset.powersetCard (M - ℓ') (Finset.range M),
            (b : ℚ) ^ ℓ' * ∏ j ∈ J, ((cFa b w a k j : ℤ) : ℚ) := by
        have hfact : fPolyAt b w M a k =
            (∏ j ∈ Finset.range M, Polynomial.C (b : ℚ)) *
              ∏ j ∈ Finset.range M, (Polynomial.X +
                Polynomial.C (((cFa b w a k j : ℤ) : ℚ) / (b : ℚ))) := by
          rw [fPolyAt, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro j _
          rw [mul_add, ← Polynomial.C_mul, mul_div_cancel₀ _ hb0Q]
        rw [hfact]
        have hprodC : (∏ j ∈ Finset.range M, Polynomial.C (b : ℚ)) =
            Polynomial.C ((b : ℚ) ^ M) := by
          rw [Finset.prod_const, Finset.card_range, ← Polynomial.C_pow]
        rw [hprodC, Polynomial.coeff_C_mul,
          Finset.prod_X_add_C_coeff (Finset.range M)
            (fun j => ((cFa b w a k j : ℤ) : ℚ) / (b : ℚ))
            (by simpa using hℓM), Finset.card_range, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro J hJ
        have hcardJ : J.card = M - ℓ' := (Finset.mem_powersetCard.mp hJ).2
        have hepow : (b : ℚ) ^ M = (b : ℚ) ^ ℓ' * (b : ℚ) ^ (M - ℓ') := by
          rw [← pow_add, show ℓ' + (M - ℓ') = M from by omega]
        calc (b : ℚ) ^ M * ∏ j ∈ J, (((cFa b w a k j : ℤ) : ℚ) / (b : ℚ)) =
              ((b : ℚ) ^ ℓ' * (b : ℚ) ^ (M - ℓ')) *
                ((∏ j ∈ J, ((cFa b w a k j : ℤ) : ℚ)) / (b : ℚ) ^ (M - ℓ')) := by
              rw [hepow, Finset.prod_div_distrib, Finset.prod_const, hcardJ]
          _ = (b : ℚ) ^ ℓ' * ∏ j ∈ J, ((cFa b w a k j : ℤ) : ℚ) := by
              rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hb0Q)]
      have hterm : ∀ J ∈ Finset.powersetCard (M - ℓ') (Finset.range M),
          isIntQ (((dn n : ℚ) ^ ℓ') *
            ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
              ((b : ℚ) ^ ℓ' * ∏ j ∈ J, ((cFa b w a k j : ℤ) : ℚ))))) := by
        intro J hJ
        set Pj : ℤ := ∏ j ∈ J, cFa b w a k j with hPjdef
        have hprodcast : ∏ j ∈ J, ((cFa b w a k j : ℤ) : ℚ) = ((Pj : ℤ) : ℚ) := by
          rw [hPjdef, Int.cast_prod]
        have hUcast : ((U : ℕ) : ℚ) = ∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p) := by
          rw [hUdef, Nat.cast_prod]
          apply Finset.prod_congr rfl
          intro p _
          rw [Nat.cast_pow]
        have hdvd : V ∣ U * b ^ ℓ' * (dn n) ^ ℓ' * Pj.natAbs := by
          by_cases hP0 : Pj = 0
          · rw [hP0]
            simp
          · have hUne : U ≠ 0 := by
              rw [hUdef]
              apply ne_of_gt
              apply Finset.prod_pos
              intro p hp
              exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
            have hne2 : (U * b ^ ℓ' * (dn n) ^ ℓ' * Pj.natAbs) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero hUne (pow_ne_zero _ (ne_of_gt hbpos)))
                (pow_ne_zero _ hdnn)) (Int.natAbs_ne_zero.mpr hP0)
            rw [← Nat.factorization_le_iff_dvd (ne_of_gt hVpos) hne2]
            intro q
            by_cases hq : q.Prime
            · have hVfact : V.factorization q =
                  E * (Nat.factorial N).factorization q := by
                rw [hVdef, Nat.factorization_pow]
                simp [Finsupp.smul_apply]
              have hPjnat : Pj.natAbs = ∏ j ∈ J, (cFa b w a k j).natAbs := by
                rw [hPjdef, Int.natAbs_prod]
              have hRHS : ((U * b ^ ℓ' * (dn n) ^ ℓ' * Pj.natAbs).factorization q) =
                  ((∏ p ∈ b.primeFactors, p ^ (e p)) * b ^ ℓ' * (dn n) ^ ℓ' *
                    ∏ j ∈ J, (cFa b w a k j).natAbs).factorization q := by
                rw [hUdef, hPjnat]
              rw [hVfact, hRHS]
              exact hval ℓ' q J hq hJ
            · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
              exact Nat.zero_le _
        obtain ⟨z0, hz0⟩ := hdvd
        have hV0Q : ((V : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hVpos)
        have hz0Q : ((U * b ^ ℓ' * (dn n) ^ ℓ' * Pj.natAbs : ℕ) : ℚ) =
            ((V : ℕ) : ℚ) * (z0 : ℚ) := by exact_mod_cast hz0
        have hterm_eq : ((dn n : ℚ) ^ ℓ') *
              ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
                ((b : ℚ) ^ ℓ' * ∏ j ∈ J, ((cFa b w a k j : ℤ) : ℚ)))) =
            (((U : ℕ) : ℚ) * (b : ℚ) ^ ℓ' * ((dn n : ℕ) : ℚ) ^ ℓ' * ((Pj : ℤ) : ℚ)) /
              ((V : ℕ) : ℚ) := by
          rw [hUcast, hprodcast]
          field_simp
        rw [hterm_eq]
        by_cases hP0 : Pj = 0
        · refine ⟨0, ?_⟩
          rw [hP0]
          simp
        · by_cases hPsign : 0 ≤ Pj
          · have hPcast : ((Pj : ℤ) : ℚ) = ((Pj.natAbs : ℕ) : ℚ) := by
              rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hPsign)]
            refine ⟨(z0 : ℤ), ?_⟩
            rw [hPcast]
            have e1 : (((U : ℕ) : ℚ) * (b : ℚ) ^ ℓ' * ((dn n : ℕ) : ℚ) ^ ℓ' *
                ((Pj.natAbs : ℕ) : ℚ)) / ((V : ℕ) : ℚ) =
                (((U * b ^ ℓ' * (dn n) ^ ℓ' * Pj.natAbs : ℕ) : ℚ)) / ((V : ℕ) : ℚ) := by
              push_cast
              ring
            rw [e1, hz0Q, mul_div_cancel_left₀ _ hV0Q]
            simp
          · have hPcast : ((Pj : ℤ) : ℚ) = -((Pj.natAbs : ℕ) : ℚ) := by
              rw [Nat.cast_natAbs, abs_of_neg (by have hlt : Pj < 0 := lt_of_not_ge hPsign; exact_mod_cast hlt), Int.cast_neg, neg_neg]
            refine ⟨(-(z0 : ℤ)), ?_⟩
            rw [hPcast]
            have e1 : (((U : ℕ) : ℚ) * (b : ℚ) ^ ℓ' * ((dn n : ℕ) : ℚ) ^ ℓ' *
                (-((Pj.natAbs : ℕ) : ℚ))) / ((V : ℕ) : ℚ) =
                -((((U * b ^ ℓ' * (dn n) ^ ℓ' * Pj.natAbs : ℕ) : ℚ)) /
                  ((V : ℕ) : ℚ)) := by
              push_cast
              ring
            rw [e1, hz0Q, mul_div_cancel_left₀ _ hV0Q]
            simp
      have hsum_eq : ((dn n : ℚ) ^ ℓ') *
            ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
              (fPolyAt b w M a k).coeff ℓ')) =
          ∑ J ∈ Finset.powersetCard (M - ℓ') (Finset.range M),
            (((dn n : ℚ) ^ ℓ') *
              ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
                ((b : ℚ) ^ ℓ' * ∏ j ∈ J, ((cFa b w a k j : ℤ) : ℚ))))) := by
        rw [hcoeff, Finset.mul_sum, Finset.mul_sum]
      rw [hsum_eq]
      exact isIntQ_sum hterm
    · have hdeg : (fPolyAt b w M a k).natDegree ≤ M := by
        rw [fPolyAt]
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        calc (∑ j ∈ Finset.range M, (Polynomial.C (b : ℚ) * Polynomial.X +
                Polynomial.C (((cFa b w a k j : ℤ) : ℚ))).natDegree) ≤
              ∑ _j ∈ Finset.range M, 1 := by
              apply Finset.sum_le_sum
              intro j _
              refine le_trans (Polynomial.natDegree_add_le _ _) ?_
              have hX : (Polynomial.C (b : ℚ) * Polynomial.X).natDegree ≤ 1 := by
                refine le_trans Polynomial.natDegree_mul_le ?_
                exact add_le_add (le_of_eq (Polynomial.natDegree_C (b : ℚ)))
                  Polynomial.natDegree_X_le
              have hC : (Polynomial.C (((cFa b w a k j : ℤ) : ℚ))).natDegree ≤ 1 := by
                rw [Polynomial.natDegree_C]
                norm_num
              exact max_le_iff.mpr ⟨hX, hC⟩
          _ = M := by simp
      have hcoeff0 : (fPolyAt b w M a k).coeff ℓ' = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
      refine ⟨0, ?_⟩
      rw [hcoeff0]
      simp
  by_cases hab2 : a = b
  · rw [fTildeAt, if_pos hab2]
    cases ℓ with
    | zero =>
      obtain ⟨z0, hz0⟩ := hFint 0
      refine ⟨(-((k : ℤ) + w)) * z0, ?_⟩
      have hcoeff0 : ((Polynomial.X + Polynomial.C (-((k : ℤ) + w) : ℚ)) *
          fPolyAt b w M a k).coeff 0 =
          (-((k : ℤ) + w) : ℚ) * (fPolyAt b w M a k).coeff 0 := by
        simp [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rw [hcoeff0]
      calc ((dn n : ℚ) ^ 0) *
            ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
              ((-((k : ℤ) + w) : ℚ) * (fPolyAt b w M a k).coeff 0))) =
          (-((k : ℤ) + w) : ℚ) * (((dn n : ℚ) ^ 0) *
            ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
              (fPolyAt b w M a k).coeff 0))) := by ring
        _ = (((-((k : ℤ) + w)) * z0 : ℤ) : ℚ) := by
            rw [hz0]
            push_cast
            ring
    | succ ℓ' =>
      obtain ⟨z1, hz1⟩ := hFint ℓ'
      obtain ⟨z2, hz2⟩ := hFint (ℓ' + 1)
      refine ⟨(dn n : ℤ) * z1 + (-((k : ℤ) + w)) * z2, ?_⟩
      have hcoeffs : ((Polynomial.X + Polynomial.C (-((k : ℤ) + w) : ℚ)) *
          fPolyAt b w M a k).coeff (ℓ' + 1) =
          (fPolyAt b w M a k).coeff ℓ' +
            (-((k : ℤ) + w) : ℚ) * (fPolyAt b w M a k).coeff (ℓ' + 1) := by
        simp [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hcoeffs]
      calc ((dn n : ℚ) ^ (ℓ' + 1)) *
            ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
              ((fPolyAt b w M a k).coeff ℓ' +
                (-((k : ℤ) + w) : ℚ) * (fPolyAt b w M a k).coeff (ℓ' + 1)))) =
          ((dn n : ℕ) : ℚ) * (((dn n : ℚ) ^ ℓ') *
            ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
              (fPolyAt b w M a k).coeff ℓ'))) +
          (-((k : ℤ) + w) : ℚ) * (((dn n : ℚ) ^ (ℓ' + 1)) *
            ((((∏ p ∈ b.primeFactors, (p : ℚ) ^ (e p)) / ((V : ℕ) : ℚ)) *
              (fPolyAt b w M a k).coeff (ℓ' + 1)))) := by
            rw [pow_succ]
            push_cast
            ring
        _ = (((dn n : ℤ) * z1 + (-((k : ℤ) + w)) * z2 : ℤ) : ℚ) := by
            rw [hz1, hz2]
            push_cast
            ring
  · rw [fTildeAt, if_neg hab2]
    exact hFint ℓ

theorem aOne_pos_aux (B : ℝ) (r : ℚ) : 0 < aOne B r := by
  rw [aOne]
  apply Finset.prod_pos
  intro b _
  by_cases hb0 : b = 0
  · subst hb0
    simp [Nat.totient_zero]
  · exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hb0) _

theorem aTwo_ge_one_aux (B : ℝ) {r : ℚ} (hr : 0 < r) : 1 ≤ aTwo B r := by
  have hprodge : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ s, 1 ≤ f i) →
      1 ≤ ∏ i ∈ s, f i := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert.mpr (Or.inr hi))))
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [aTwo]
  apply hprodge
  intro b _
  apply hprodge
  intro p hp
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
  apply Real.one_le_rpow (by linarith)
  apply div_nonneg _ (by linarith)
  apply mul_nonneg _ (Nat.cast_nonneg _)
  linarith

theorem prove_claim_12 : claim_12 := by
  intro r c x0 hr hc hx0h hA1h hA2h hmh
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h2r1pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
  have h2r1ne : (2 * (r : ℝ) + 1) ≠ 0 := ne_of_gt h2r1pos
  have hlogdiv : ∀ n : ℕ, Filter.Tendsto (fun z : ℝ => (Real.log z) ^ n / z)
      Filter.atTop (nhds 0) := by
    intro n
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have hlogs_atTop : Filter.Tendsto (fun s : ℕ => Real.log (s : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev3 : ∀ᶠ s : ℕ in Filter.atTop, 3 ≤ s :=
    Filter.eventually_atTop.mpr ⟨3, fun s hs => hs⟩
  have hBs2 : ∀ s : ℕ, 2 ≤ s → (bOf c s) ^ 2 = c ^ 2 * (s : ℝ) / Real.log (s : ℝ) := by
    intro s hs
    have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hlognn : 0 ≤ Real.log (s : ℝ) :=
      Real.log_nonneg (by linarith)
    rw [bOf, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s),
      Real.sq_sqrt hlognn]
  have hBspos_ev : ∀ᶠ s : ℕ in Filter.atTop, 0 < bOf c s := by
    filter_upwards [hev3] with s hs
    have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hlogpos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
    rw [bOf]
    exact div_pos (mul_pos hc (Real.sqrt_pos.mpr (by linarith)))
      (Real.sqrt_pos.mpr hlogpos)
  have hlogB_ratio : Filter.Tendsto
      (fun s : ℕ => Real.log (bOf c s) / Real.log (s : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have heq : (fun s : ℕ => Real.log (bOf c s) / Real.log (s : ℝ)) =ᶠ[Filter.atTop]
        (fun s : ℕ => Real.log c / Real.log (s : ℝ) + 1 / 2 -
          Real.log (Real.log (s : ℝ)) / (2 * Real.log (s : ℝ))) := by
      filter_upwards [hev3] with s hs
      have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hlogpos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
      have hspos : (0 : ℝ) < (s : ℝ) := by linarith
      have hsqrt1 : (0 : ℝ) < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hspos
      have hsqrt2 : (0 : ℝ) < Real.sqrt (Real.log (s : ℝ)) :=
        Real.sqrt_pos.mpr hlogpos
      rw [bOf, Real.log_div (mul_pos hc hsqrt1).ne' hsqrt2.ne',
        Real.log_mul hc.ne' hsqrt1.ne', Real.log_sqrt hspos.le, Real.log_sqrt hlogpos.le]
      field_simp [hlogpos.ne']
      
    have ht1 : Filter.Tendsto (fun s : ℕ => Real.log c / Real.log (s : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogs_atTop
    have ht2 : Filter.Tendsto (fun s : ℕ => Real.log (Real.log (s : ℝ)) /
        (2 * Real.log (s : ℝ))) Filter.atTop (nhds 0) := by
      have hcomp := (hlogdiv 1).comp hlogs_atTop
      have h2 := hcomp.div_const (2 : ℝ)
      simp only [Function.comp_apply, pow_one, zero_div] at h2
      refine h2.congr (fun s => ?_)
      rw [div_div, mul_comm (Real.log (s : ℝ)) (2 : ℝ)]
    have ht := (ht1.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).sub ht2
    have hlim : Filter.Tendsto (fun s : ℕ => Real.log c / Real.log (s : ℝ) + 1 / 2 -
        Real.log (Real.log (s : ℝ)) / (2 * Real.log (s : ℝ)))
        Filter.atTop (nhds (0 + 1 / 2 - 0)) := ht
    have hlim2 := Filter.Tendsto.congr' heq.symm hlim
    simpa using hlim2
  have hlogB_atTop : Filter.Tendsto (fun s : ℕ => Real.log (bOf c s))
      Filter.atTop Filter.atTop := by
    have hprod := Filter.Tendsto.pos_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      hlogB_ratio hlogs_atTop
    refine hprod.congr' ?_
    filter_upwards [hev3] with s hs
    have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hlogpos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
    exact div_mul_cancel₀ _ hlogpos.ne'
  have hB2_div_s : Filter.Tendsto (fun s : ℕ => (bOf c s) ^ 2 / (s : ℝ))
      Filter.atTop (nhds 0) := by
    have heq : (fun s : ℕ => (bOf c s) ^ 2 / (s : ℝ)) =ᶠ[Filter.atTop]
        (fun s : ℕ => c ^ 2 / Real.log (s : ℝ)) := by
      filter_upwards [hev3] with s hs
      have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hlogpos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
      have hsne : (s : ℝ) ≠ 0 := by linarith
      rw [hBs2 s (by omega)]
      field_simp [hsne, hlogpos.ne']
    have ht : Filter.Tendsto (fun s : ℕ => c ^ 2 / Real.log (s : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogs_atTop
    exact Filter.Tendsto.congr' heq.symm ht
  have hlogBs_div_s : Filter.Tendsto
      (fun s : ℕ => (bOf c s) ^ 2 * Real.log (bOf c s) / (s : ℝ))
      Filter.atTop (nhds (c ^ 2 * (1 / 2 : ℝ))) := by
    have heq : (fun s : ℕ => (bOf c s) ^ 2 * Real.log (bOf c s) / (s : ℝ)) =ᶠ[Filter.atTop]
        (fun s : ℕ => c ^ 2 * (Real.log (bOf c s) / Real.log (s : ℝ))) := by
      filter_upwards [hev3] with s hs
      have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hlogpos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
      have hsne : (s : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (s : ℝ) := by linarith
        exact ne_of_gt this
      rw [hBs2 s (by omega)]
      field_simp [hlogpos.ne', hsne]
    exact Filter.Tendsto.congr' heq.symm
      ((tendsto_const_nhds (x := c ^ 2)).mul hlogB_ratio)
  have hs_div_s1 : Filter.Tendsto (fun s : ℕ => (s : ℝ) / ((s : ℝ) + 1))
      Filter.atTop (nhds 1) := by
    have heq : (fun s : ℕ => (s : ℝ) / ((s : ℝ) + 1)) =ᶠ[Filter.atTop]
        (fun s : ℕ => (1 : ℝ) - 1 / ((s : ℝ) + 1)) := by
      filter_upwards with s
      have hs1ne : ((s : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hs1ne]
      ring
    have ht : Filter.Tendsto (fun s : ℕ => (1 : ℝ) - 1 / ((s : ℝ) + 1))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop))
    have h2 := Filter.Tendsto.congr' heq.symm ht
    simpa using h2
  have hm_div_s : Filter.Tendsto
      (fun s : ℕ => (Nat.card (fSet (bOf c s)) : ℝ) / (s : ℝ))
      Filter.atTop (nhds 0) := by
    have heq : (fun s : ℕ => (Nat.card (fSet (bOf c s)) : ℝ) / (s : ℝ)) =ᶠ[Filter.atTop]
        (fun s : ℕ => ((Nat.card (fSet (bOf c s)) : ℝ) / (bOf c s) ^ 2) *
          ((bOf c s) ^ 2 / (s : ℝ))) := by
      filter_upwards [hev3, hBspos_ev] with s hs hBspos
      have hsne : (s : ℝ) ≠ 0 := by
        have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have : (0 : ℝ) < (s : ℝ) := by linarith
        exact ne_of_gt this
      field_simp [pow_ne_zero 2 hBspos.ne', hsne]
    have h2 := Filter.Tendsto.congr' heq.symm (hmh.mul hB2_div_s)
    simpa using h2
  have hm_div_s1 : Filter.Tendsto
      (fun s : ℕ => (Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have heq : (fun s : ℕ => (Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1)) =ᶠ[Filter.atTop]
        (fun s : ℕ => ((Nat.card (fSet (bOf c s)) : ℝ) / (s : ℝ)) *
          ((s : ℝ) / ((s : ℝ) + 1))) := by
      filter_upwards [hev3] with s hs
      have hsne : (s : ℝ) ≠ 0 := by
        have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have : (0 : ℝ) < (s : ℝ) := by linarith
        exact ne_of_gt this
      have hs1ne : ((s : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hsne, hs1ne]
    have h2 := Filter.Tendsto.congr' heq.symm (hm_div_s.mul hs_div_s1)
    simpa using h2
  have hbound_tendsto : Filter.Tendsto
      (fun s : ℕ => ((r : ℝ) * ((r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ)) /
        (((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ)))
      Filter.atTop (nhds 0) := by
    have heq : (fun s : ℕ => ((r : ℝ) * ((r : ℝ) + 1) *
          (Nat.card (fSet (bOf c s)) : ℝ)) /
          (((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) =ᶠ[Filter.atTop]
        (fun s : ℕ => (((r : ℝ) * ((r : ℝ) + 1)) *
          ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))) /
          (1 - (2 * (r : ℝ) + 1) * ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1)))) := by
      filter_upwards [hx0h] with s hs
      have hdenom : (((s : ℝ) + 1) -
          (2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ)) ≠ 0 :=
        ne_of_gt hs.2.2.2.2.1
      have hs1ne : ((s : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hdenom, hs1ne]
    have ht : Filter.Tendsto
        (fun s : ℕ => (((r : ℝ) * ((r : ℝ) + 1)) *
          ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))) /
          (1 - (2 * (r : ℝ) + 1) * ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))))
        Filter.atTop (nhds 0) := by
      have hnum := (tendsto_const_nhds (x := (r : ℝ) * ((r : ℝ) + 1))).mul hm_div_s1
      have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 * (r : ℝ) + 1))).mul hm_div_s1)
      have hdiv := hnum.div hden (by simp)
      simpa only [Pi.div_def, Pi.mul_apply, Pi.sub_apply, mul_zero, zero_mul, sub_zero, zero_div] using hdiv
    exact Filter.Tendsto.congr' heq.symm ht
  have hx0_tendsto : Filter.Tendsto x0 Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hbound_tendsto ?_ ?_
    · filter_upwards [hx0h] with s hs
      exact hs.1.le
    · filter_upwards [hx0h] with s hs
      exact hs.2.2.2.2.2.le
  have hfactor : Filter.Tendsto
      (fun s : ℕ => (2 * (r : ℝ) + 1) * (bOf c s) ^ 2 * Real.log (bOf c s) / ((s : ℝ) + 1))
      Filter.atTop (nhds (((2 * (r : ℝ) + 1) * (c ^ 2 * (1 / 2 : ℝ))) * 1)) := by
    have heq : (fun s : ℕ => (2 * (r : ℝ) + 1) * (bOf c s) ^ 2 *
          Real.log (bOf c s) / ((s : ℝ) + 1)) =ᶠ[Filter.atTop]
        (fun s : ℕ => (2 * (r : ℝ) + 1) *
          ((bOf c s) ^ 2 * Real.log (bOf c s) / (s : ℝ)) * ((s : ℝ) / ((s : ℝ) + 1))) := by
      filter_upwards [hev3] with s hs
      have hsne : (s : ℝ) ≠ 0 := by
        have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have : (0 : ℝ) < (s : ℝ) := by linarith
        exact ne_of_gt this
      have hs1ne : ((s : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hsne, hs1ne]
    exact Filter.Tendsto.congr' heq.symm
      (((tendsto_const_nhds (x := (2 * (r : ℝ) + 1))).mul hlogBs_div_s).mul hs_div_s1)
  have hA1_term : Filter.Tendsto
      (fun s : ℕ => Real.log (aOne (bOf c s) r) / ((s : ℝ) + 1))
      Filter.atTop (nhds (((1 / 2 : ℝ) * ((zetaR 2 * zetaR 3) / zetaR 6)) *
        (((2 * (r : ℝ) + 1) * (c ^ 2 * (1 / 2 : ℝ))) * 1))) := by
    have heq : (fun s : ℕ => (Real.log (aOne (bOf c s) r) /
          ((2 * (r : ℝ) + 1) * (bOf c s) ^ 2 * Real.log (bOf c s))) *
          ((2 * (r : ℝ) + 1) * (bOf c s) ^ 2 * Real.log (bOf c s) / ((s : ℝ) + 1))) =ᶠ[Filter.atTop]
        (fun s : ℕ => Real.log (aOne (bOf c s) r) / ((s : ℝ) + 1)) := by
      filter_upwards [hev3, hBspos_ev, hlogB_atTop.eventually_gt_atTop 0] with s hs3 hBspos hlogBspos
      have hden1 : (2 * (r : ℝ) + 1) * (bOf c s) ^ 2 * Real.log (bOf c s) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h2r1ne (pow_ne_zero 2 hBspos.ne'))
          (ne_of_gt hlogBspos)
      have hs1ne : ((s : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden1, hs1ne]
    exact Filter.Tendsto.congr' heq (hA1h.mul hfactor)
  have hg_tendsto : Filter.Tendsto
      (fun s : ℕ => 10 * (2 * (r : ℝ) + 1) * (bOf c s) ^ 2 *
        (Real.log (Real.log (bOf c s))) ^ 2 / ((s : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have heq : (fun s : ℕ => 10 * (2 * (r : ℝ) + 1) * (bOf c s) ^ 2 *
          (Real.log (Real.log (bOf c s))) ^ 2 / ((s : ℝ) + 1)) =ᶠ[Filter.atTop]
        (fun s : ℕ => ((10 * (2 * (r : ℝ) + 1)) * c ^ 2) *
          (((Real.log (Real.log (bOf c s))) ^ 2) / Real.log (bOf c s)) *
          (Real.log (bOf c s) / Real.log (s : ℝ)) * ((s : ℝ) / ((s : ℝ) + 1))) := by
      filter_upwards [hev3, hlogB_atTop.eventually_gt_atTop 1] with s hs3 hlogBs1
      have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      have hlogpos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
      have hsne : (s : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (s : ℝ) := by linarith
        exact ne_of_gt this
      have hs1ne : ((s : ℝ) + 1) ≠ 0 := by positivity
      have hlogBsne : Real.log (bOf c s) ≠ 0 := ne_of_gt (by linarith)
      rw [hBs2 s (by omega)]
      field_simp [hlogBsne, hlogpos.ne', hs1ne, hsne]
    have ht1 : Filter.Tendsto
        (fun s : ℕ => ((Real.log (Real.log (bOf c s))) ^ 2) / Real.log (bOf c s))
        Filter.atTop (nhds 0) :=
      (hlogdiv 2).comp hlogB_atTop
    have ht := (((tendsto_const_nhds (x := (10 * (2 * (r : ℝ) + 1)) * c ^ 2)).mul ht1).mul
      hlogB_ratio).mul hs_div_s1
    have ht0 : Filter.Tendsto
        (fun s : ℕ => ((10 * (2 * (r : ℝ) + 1)) * c ^ 2) *
          (((Real.log (Real.log (bOf c s))) ^ 2) / Real.log (bOf c s)) *
          (Real.log (bOf c s) / Real.log (s : ℝ)) * ((s : ℝ) / ((s : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      simpa using ht
    exact Filter.Tendsto.congr' heq.symm ht0
  have hA2_term : Filter.Tendsto
      (fun s : ℕ => Real.log (aTwo (bOf c s) r) / ((s : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto ?_ ?_
    · filter_upwards [hev3] with s hs
      have hs1pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      exact div_nonneg (Real.log_nonneg (aTwo_ge_one_aux _ hr)) hs1pos.le
    · filter_upwards [hA2h] with s hs
      have hs1pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_right hs hs1pos.le
  have hdenpos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hGpos_ev : ∀ᶠ s : ℕ in Filter.atTop,
      0 < aOne (bOf c s) r * aTwo (bOf c s) r *
        ((r.den : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        ((x0 s + (2 * (r : ℝ) + 1)) ^
          ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        (((x0 s + (r : ℝ)) ^ (r : ℝ) /
          ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1)) := by
    filter_upwards [hx0h] with s hs
    have hx0pos := hs.1
    have ha1 := aOne_pos_aux (bOf c s) r
    have ha2 : (0 : ℝ) < aTwo (bOf c s) r :=
      lt_of_lt_of_le (by norm_num) (aTwo_ge_one_aux _ hr)
    have hx1 : (0 : ℝ) < x0 s + (2 * (r : ℝ) + 1) := by linarith [hx0pos]
    have hx2 : (0 : ℝ) < x0 s + (r : ℝ) := by linarith [hx0pos]
    have hx3 : (0 : ℝ) < x0 s + (r : ℝ) + 1 := by linarith [hx0pos]
    exact mul_pos (mul_pos (mul_pos (mul_pos ha1 ha2)
      (Real.rpow_pos_of_pos hdenpos _)) (Real.rpow_pos_of_pos hx1 _))
      (pow_pos (div_pos (Real.rpow_pos_of_pos hx2 _)
        (Real.rpow_pos_of_pos hx3 _)) _)
  have hlogg_eq : (fun s : ℕ => Real.log (aOne (bOf c s) r) / ((s : ℝ) + 1) +
        Real.log (aTwo (bOf c s) r) / ((s : ℝ) + 1) +
        ((2 * (r : ℝ) + 1) * ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))) *
          Real.log ((r.den : ℕ) : ℝ) +
        ((2 * (r : ℝ) + 1) * ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))) *
          Real.log (x0 s + (2 * (r : ℝ) + 1)) +
        ((r : ℝ) * Real.log (x0 s + (r : ℝ)) -
          ((r : ℝ) + 1) * Real.log (x0 s + (r : ℝ) + 1))) =ᶠ[Filter.atTop]
      (fun s : ℕ => Real.log (aOne (bOf c s) r * aTwo (bOf c s) r *
        ((r.den : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        ((x0 s + (2 * (r : ℝ) + 1)) ^
          ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        (((x0 s + (r : ℝ)) ^ (r : ℝ) /
          ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1))) / ((s : ℝ) + 1)) := by
    filter_upwards [hx0h] with s hs
    have hx0pos := hs.1
    have ha1pos := aOne_pos_aux (bOf c s) r
    have ha2pos : (0 : ℝ) < aTwo (bOf c s) r :=
      lt_of_lt_of_le (by norm_num) (aTwo_ge_one_aux _ hr)
    have hx1 : (0 : ℝ) < x0 s + (2 * (r : ℝ) + 1) := by linarith [hx0pos]
    have hx2 : (0 : ℝ) < x0 s + (r : ℝ) := by linarith [hx0pos]
    have hx3 : (0 : ℝ) < x0 s + (r : ℝ) + 1 := by linarith [hx0pos]
    have hDne : ((r.den : ℝ) ^
        ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos hdenpos _).ne'
    have hXne : ((x0 s + (2 * (r : ℝ) + 1)) ^
        ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos hx1 _).ne'
    have hYne : (((x0 s + (r : ℝ)) ^ (r : ℝ) /
        ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1)) ≠ 0 :=
      (pow_pos (div_pos (Real.rpow_pos_of_pos hx2 _)
        (Real.rpow_pos_of_pos hx3 _)) _).ne'
    have hlogG : Real.log (aOne (bOf c s) r * aTwo (bOf c s) r *
          ((r.den : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
          ((x0 s + (2 * (r : ℝ) + 1)) ^
            ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
          (((x0 s + (r : ℝ)) ^ (r : ℝ) /
            ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1))) =
        Real.log (aOne (bOf c s) r) + Real.log (aTwo (bOf c s) r) +
          (2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ) *
            Real.log ((r.den : ℕ) : ℝ) +
          (2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ) *
            Real.log (x0 s + (2 * (r : ℝ) + 1)) +
          ((s : ℝ) + 1) * ((r : ℝ) * Real.log (x0 s + (r : ℝ)) -
            ((r : ℝ) + 1) * Real.log (x0 s + (r : ℝ) + 1)) := by
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1pos.ne' ha2pos.ne')
          hDne) hXne) hYne,
        Real.log_mul (mul_ne_zero (mul_ne_zero ha1pos.ne' ha2pos.ne') hDne) hXne,
        Real.log_mul (mul_ne_zero ha1pos.ne' ha2pos.ne') hDne,
        Real.log_mul ha1pos.ne' ha2pos.ne',
        Real.log_rpow hdenpos, Real.log_rpow hx1,
        Real.log_pow,
        Real.log_div (Real.rpow_pos_of_pos hx2 _).ne'
          (Real.rpow_pos_of_pos hx3 _).ne',
        Real.log_rpow hx2, Real.log_rpow hx3]
      simp only [Nat.cast_add, Nat.cast_one]
    rw [hlogG]
    have hs1ne : ((s : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hs1ne]
  have hterm3 : Filter.Tendsto
      (fun s : ℕ => ((2 * (r : ℝ) + 1) *
        ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))) *
        Real.log ((r.den : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := (2 * (r : ℝ) + 1))).mul hm_div_s1).mul
      (tendsto_const_nhds (x := Real.log ((r.den : ℕ) : ℝ)))
    simpa using h
  have hterm4 : Filter.Tendsto
      (fun s : ℕ => ((2 * (r : ℝ) + 1) *
        ((Nat.card (fSet (bOf c s)) : ℝ) / ((s : ℝ) + 1))) *
        Real.log (x0 s + (2 * (r : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have hloglim : Filter.Tendsto (fun s : ℕ => Real.log (x0 s + (2 * (r : ℝ) + 1)))
        Filter.atTop (nhds (Real.log (2 * (r : ℝ) + 1))) := by
      have hadd : Filter.Tendsto (fun s : ℕ => x0 s + (2 * (r : ℝ) + 1))
          Filter.atTop (nhds (2 * (r : ℝ) + 1)) := by
        simpa using hx0_tendsto.add_const (2 * (r : ℝ) + 1)
      exact (Real.continuousAt_log h2r1ne).tendsto.comp hadd
    have h := ((tendsto_const_nhds (x := (2 * (r : ℝ) + 1))).mul hm_div_s1).mul hloglim
    simpa using h
  have hterm5 : Filter.Tendsto
      (fun s : ℕ => (r : ℝ) * Real.log (x0 s + (r : ℝ)) -
        ((r : ℝ) + 1) * Real.log (x0 s + (r : ℝ) + 1))
      Filter.atTop (nhds ((r : ℝ) * Real.log (r : ℝ) -
        ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) := by
    have hlog1 : Filter.Tendsto (fun s : ℕ => Real.log (x0 s + (r : ℝ)))
        Filter.atTop (nhds (Real.log (r : ℝ))) := by
      have hadd : Filter.Tendsto (fun s : ℕ => x0 s + (r : ℝ))
          Filter.atTop (nhds (r : ℝ)) := by
        simpa using hx0_tendsto.add_const (r : ℝ)
      exact (Real.continuousAt_log (ne_of_gt hrR)).tendsto.comp hadd
    have hlog2 : Filter.Tendsto (fun s : ℕ => Real.log (x0 s + (r : ℝ) + 1))
        Filter.atTop (nhds (Real.log ((r : ℝ) + 1))) := by
      have hadd : Filter.Tendsto (fun s : ℕ => x0 s + (r : ℝ) + 1)
          Filter.atTop (nhds ((r : ℝ) + 1)) := by
        simpa only [add_assoc, zero_add] using hx0_tendsto.add_const ((r : ℝ) + 1)
      exact (Real.continuousAt_log (by linarith : ((r : ℝ) + 1) ≠ 0)).tendsto.comp hadd
    exact (tendsto_const_nhds.mul hlog1).sub (tendsto_const_nhds.mul hlog2)
  have hlogtotal := Filter.Tendsto.congr' hlogg_eq
    ((((hA1_term.add hA2_term).add hterm3).add hterm4).add hterm5)
  have hexp_tendsto := (Real.continuous_exp.tendsto _).comp hlogtotal
  have hgoal_eq : (fun s : ℕ => Real.exp (Real.log (aOne (bOf c s) r *
        aTwo (bOf c s) r *
        ((r.den : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        ((x0 s + (2 * (r : ℝ) + 1)) ^
          ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        (((x0 s + (r : ℝ)) ^ (r : ℝ) /
          ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1))) / ((s : ℝ) + 1))) =ᶠ[Filter.atTop]
      (fun s : ℕ => (aOne (bOf c s) r * aTwo (bOf c s) r *
        ((r.den : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        ((x0 s + (2 * (r : ℝ) + 1)) ^
          ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        (((x0 s + (r : ℝ)) ^ (r : ℝ) /
          ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1))) ^
        ((1 : ℝ) / ((s : ℝ) + 1))) := by
    filter_upwards [hGpos_ev] with s hs
    rw [Real.rpow_def_of_pos hs, mul_one_div]
  have hfinal := Filter.Tendsto.congr' hgoal_eq hexp_tendsto
  have hfinal2 : Filter.Tendsto (fun s : ℕ => (aOne (bOf c s) r * aTwo (bOf c s) r *
        ((r.den : ℝ) ^ ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        ((x0 s + (2 * (r : ℝ) + 1)) ^
          ((2 * (r : ℝ) + 1) * (Nat.card (fSet (bOf c s)) : ℝ))) *
        (((x0 s + (r : ℝ)) ^ (r : ℝ) /
          ((x0 s + (r : ℝ) + 1) ^ ((r : ℝ) + 1))) ^ (s + 1))) ^
        ((1 : ℝ) / ((s : ℝ) + 1)))
      Filter.atTop (nhds (Real.exp (((1 / 2 : ℝ) * ((zetaR 2 * zetaR 3) / zetaR 6)) *
        (((2 * (r : ℝ) + 1) * (c ^ 2 * (1 / 2 : ℝ))) * 1) +
        ((r : ℝ) * Real.log (r : ℝ) - ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))))) := by
    simpa only [add_zero] using hfinal
  have hlimval2 : Real.exp (((1 / 2 : ℝ) * ((zetaR 2 * zetaR 3) / zetaR 6)) *
        (((2 * (r : ℝ) + 1) * (c ^ 2 * (1 / 2 : ℝ))) * 1) +
        ((r : ℝ) * Real.log (r : ℝ) - ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1))) =
      Real.exp (((zetaR 2 * zetaR 3) / (4 * zetaR 6)) * (2 * (r : ℝ) + 1) * c ^ 2) *
        ((r : ℝ) ^ (r : ℝ) / (((r : ℝ) + 1) ^ ((r : ℝ) + 1))) := by
    rw [Real.exp_add, Real.exp_sub,
      mul_comm ((r : ℝ)) (Real.log (r : ℝ)),
      mul_comm ((r : ℝ) + 1) (Real.log ((r : ℝ) + 1)),
      ← Real.rpow_def_of_pos hrR,
      ← Real.rpow_def_of_pos (show (0 : ℝ) < (r : ℝ) + 1 by linarith)]
    congr 1
    congr 1
    have hζ : ((zetaR 2 * zetaR 3) / (4 * zetaR 6)) =
        (1 / 2 : ℝ) * ((zetaR 2 * zetaR 3) / zetaR 6) * (1 / 2) := by
      rw [mul_comm (4 : ℝ) (zetaR 6), ← div_div]
      ring
    rw [hζ]
    ring
  rw [← hlimval2]
  exact hfinal2

end Audit.A2601
