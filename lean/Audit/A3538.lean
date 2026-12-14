import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538

/-- Auxiliary definition: number of decimal digits, with value 0 at 0. -/
def decLen (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- Auxiliary definition: reverse the base b digits of n. -/
def revB (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse

/-- Auxiliary definition: the additive function v, summed over prime factors. -/
def vFun (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    (p + if 1 < n.factorization p then n.factorization p else 0)

/-- Auxiliary predicate: v-palindrome in base b in the sense of Definition 1.4. -/
def isVP (b n : ℕ) : Prop :=
  2 ≤ b ∧ 1 ≤ n ∧ ¬ b ∣ n ∧ n ≠ revB b n ∧ vFun n = vFun (revB b n)

/-- Theorem 1.1: prime v-palindromes in base 10. -/
def claim_1 : Prop :=
  ∀ p : ℕ, (Nat.Prime p ∧ isVP 10 p) ↔
    (Nat.Prime p ∧ ∃ m : ℕ, 4 ≤ m ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 3))

/-- Lemma 2.1: monotonicity of decimal length. -/
def claim_2 : Prop :=
  ∀ m n : ℕ, m ≤ n → decLen m ≤ decLen n

/-- Lemma 2.2: characterization of decimal length. -/
def claim_3 : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ n → 1 ≤ ℓ →
    (decLen n = ℓ ↔ 10 ^ (ℓ - 1) ≤ n ∧ n < 10 ^ ℓ)

/-- Lemma 2.3: decimal length of a product, with the Iverson bracket term. -/
def claim_4 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    decLen (m * n) =
      decLen m + decLen n -
        (if m * n < 10 ^ (decLen m + decLen n - 1) then 1 else 0) ∧
    decLen m + decLen n - 1 ≤ decLen (m * n) ∧
    decLen (m * n) ≤ decLen m + decLen n

/-- Lemma 2.4: decimal length of a finite product. -/
def claim_5 : Prop :=
  ∀ (ι : Type*) (s : Finset ι) (n : ι → ℕ), 1 ≤ s.card →
    (∀ i ∈ s, 1 ≤ n i) →
    (∑ i ∈ s, decLen (n i)) - (s.card - 1) ≤ decLen (∏ i ∈ s, n i)

/-- Lemma 2.5: sum at most product for real numbers at least 2. -/
def claim_6 : Prop :=
  ∀ (ι : Type*) (s : Finset ι) (x : ι → ℝ), (∀ i ∈ s, 2 ≤ x i) →
    (∑ i ∈ s, x i) ≤ ∏ i ∈ s, x i

/-- Lemma 2.6: values of v at prime powers. -/
def claim_7 : Prop :=
  ∀ (p α : ℕ), Nat.Prime p →
    ((α = 0 ∨ α = 1) → vFun (p ^ α) ≤ p ^ α ∧ p ^ α ≤ p + α) ∧
    (1 < α → vFun (p ^ α) = p + α ∧ p + α ≤ p ^ α)

/-- Lemma 2.7: v is at most the identity and does not increase length. -/
def claim_8 : Prop :=
  ∀ n : ℕ, 1 ≤ n → vFun n ≤ n ∧ decLen (vFun n) ≤ decLen n

/-- Lemma 2.8(a): a logarithmic bound. -/
def claim_9 : Prop :=
  ∀ x : ℝ, -1 < x →
    Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < (x + 1) * Real.logb 2 10

/-- Lemma 2.8(b): a power bound for the logarithm of 10. -/
def claim_10 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((n : ℝ) + 1) * Real.logb 2 10 < (10 : ℝ) ^ ((n : ℝ) - 1)

/-- Lemma 3.1 under the paper's standing setup (restated inside the claim):
p is a prime v-palindrome in base 10 with m+1 decimal digits, m >= 4, r(p) > p,
r(p) is composite, r(p) = f * q^beta with q the largest prime factor of r(p) and
q^beta the highest power of q dividing r(p). Part (i) is the double equality
v(f) = p - v(q^beta) = p - q - iota(beta) with iota(beta) = beta if beta > 1 else 0,
part (ii) applies L to it, part (iii) is the lower bound with p - q - beta. -/
def claim_11 : Prop :=
  ∀ (p m f q β : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    vFun f = p - vFun (q ^ β) ∧
    vFun f = p - q - (if 1 < β then β else 0) ∧
    decLen (vFun f) = decLen (p - q - (if 1 < β then β else 0)) ∧
    decLen (vFun f) ≥ decLen (p - q - β)

/-- Lemma 3.2 under the paper's standing setup: beta <= log_2(10^(m+1) - 1)
and log_2(10^(m+1) - 1) < 10^(m-1), with beta read as a real number and L(q) = ell. -/
def claim_12 : Prop :=
  ∀ (p m f q β : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    (β : ℝ) ≤ Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) ∧
    Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) < (10 : ℝ) ^ (m - 1)

/-- Lemma 3.3 under the paper's standing setup, with ell = L(q) and the
case ell <= m - 1: then L(p - q - beta) >= m, L(p - q - iota(beta)) >= m and L(v(f)) >= m. -/
def claim_13 : Prop :=
  ∀ (p m f q β ℓ : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    decLen q = ℓ → ℓ ≤ m - 1 →
    decLen (p - q - β) ≥ m ∧
    decLen (p - q - (if 1 < β then β else 0)) ≥ m ∧
    decLen (vFun f) ≥ m

/-- Lemma 3.4 under the paper's standing setup, with ell = L(q): the two
equalities with the Iverson bracket on r(p), and the bounds (iii) L(q^beta) >= ell,
(iv) L(f) <= m+1, (v) L(f) <= m+2-ell, (vi) L(f) <= m+1-beta*(ell-1),
(vii) L(p - q - beta) <= m+2-ell. -/
def claim_14 : Prop :=
  ∀ (p m f q β ℓ : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    decLen q = ℓ →
    decLen f = m + 1 - decLen (q ^ β) +
      (if revB 10 p < 10 ^ (decLen f + decLen (q ^ β) - 1) then 1 else 0) ∧
    decLen (q ^ β) = m + 1 - decLen f +
      (if revB 10 p < 10 ^ (decLen f + decLen (q ^ β) - 1) then 1 else 0) ∧
    decLen (q ^ β) ≥ ℓ ∧
    decLen f ≤ m + 1 ∧
    decLen f ≤ m + 2 - ℓ ∧
    decLen f ≤ m + 1 - β * (ℓ - 1) ∧
    decLen (p - q - β) ≤ m + 2 - ℓ

theorem prove_claim_2 : claim_2 := by
  intro m n hmn
  exact Nat.le_length_digits_le 10 m n hmn

theorem prove_claim_4 : claim_4 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      10 ^ (decLen n - 1) ≤ n ∧ n < 10 ^ (decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hdecpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ decLen n := by
    intro n hn
    rw [hlen n hn]
    omega
  have hchar : ∀ (x L : ℕ), 1 ≤ x → 1 ≤ L → 10 ^ (L - 1) ≤ x → x < 10 ^ L →
      decLen x = L := by
    intro x L hx _hL h1 h2
    obtain ⟨hd1, hd2⟩ := hbound x hx
    apply le_antisymm
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ L ≤ 10 ^ (decLen x - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ decLen x ≤ 10 ^ (L - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  intro m n hm hn
  obtain ⟨hm1, hm2⟩ := hbound m hm
  obtain ⟨hn1, hn2⟩ := hbound n hn
  have ha : 1 ≤ decLen m := hdecpos m hm
  have hb : 1 ≤ decLen n := hdecpos n hn
  have hmn1 : 1 ≤ m * n := Nat.mul_pos hm hn
  have hprod_low : 10 ^ (decLen m + decLen n - 2) ≤ m * n := by
    have h := Nat.mul_le_mul hm1 hn1
    rw [← pow_add] at h
    have hexp : (decLen m - 1) + (decLen n - 1) =
        decLen m + decLen n - 2 := by omega
    rwa [hexp] at h
  have hprod_high : m * n < 10 ^ (decLen m + decLen n) := by
    rw [pow_add]
    exact mul_lt_mul'' hm2 hn2 (by omega) (by positivity)
  have heq : decLen (m * n) =
      decLen m + decLen n -
        (if m * n < 10 ^ (decLen m + decLen n - 1) then 1 else 0) := by
    by_cases hlt : m * n < 10 ^ (decLen m + decLen n - 1)
    · rw [if_pos hlt]
      have hlow : 10 ^ ((decLen m + decLen n - 1) - 1) ≤ m * n := by
        have hexp : (decLen m + decLen n - 1) - 1 =
            decLen m + decLen n - 2 := by omega
        rw [hexp]
        exact hprod_low
      exact hchar (m * n) (decLen m + decLen n - 1)
        hmn1 (by omega) hlow hlt
    · rw [if_neg hlt]
      have hge : 10 ^ (decLen m + decLen n - 1) ≤ m * n :=
        le_of_not_gt hlt
      have h := hchar (m * n) (decLen m + decLen n)
        hmn1 (by omega) hge hprod_high
      simpa using h
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    split_ifs <;> omega
  · rw [heq]
    split_ifs <;> omega

theorem prove_claim_5 : claim_5 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      10 ^ (decLen n - 1) ≤ n ∧ n < 10 ^ (decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hdecpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ decLen n := by
    intro n hn
    rw [hlen n hn]
    omega
  have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      decLen m + decLen n - 1 ≤ decLen (m * n) := by
    intro m n hm hn
    obtain ⟨hm1, _hm2⟩ := hbound m hm
    obtain ⟨hn1, _hn2⟩ := hbound n hn
    obtain ⟨_hL1, hL2⟩ := hbound (m * n) (Nat.mul_pos hm hn)
    have ha := hdecpos m hm
    have hb := hdecpos n hn
    have hprod_low : 10 ^ (decLen m + decLen n - 2) ≤ m * n := by
      have h := Nat.mul_le_mul hm1 hn1
      rw [← pow_add] at h
      have hexp : (decLen m - 1) + (decLen n - 1) =
          decLen m + decLen n - 2 := by omega
      rwa [hexp] at h
    by_contra hlt
    have hle : decLen (m * n) ≤
        decLen m + decLen n - 2 := by omega
    have hpowle : (10 : ℕ) ^ decLen (m * n) ≤
        10 ^ (decLen m + decLen n - 2) :=
      pow_le_pow_right₀ (by norm_num) hle
    have hlt2 : m * n < 10 ^ (decLen m + decLen n - 2) :=
      lt_of_lt_of_le hL2 hpowle
    omega
  intro ι s n _hs hn
  have haux : ∀ t : Finset ι, (∀ i ∈ t, 1 ≤ n i) →
      (∑ i ∈ t, decLen (n i)) - (t.card - 1) ≤
        decLen (∏ i ∈ t, n i) := by
    intro t
    classical
    induction t using Finset.induction with
    | empty =>
        intro _
        simp
    | insert a t ha ih =>
        intro ht
        have ht' : ∀ i ∈ t, 1 ≤ n i := fun i hi => ht i (Finset.mem_insert_of_mem hi)
        have ha1 : 1 ≤ n a := ht a (Finset.mem_insert_self a t)
        have ih' := ih ht'
        have hprod1 : 1 ≤ ∏ i ∈ t, n i := Finset.prod_pos (f := n) (s := t) (fun i hi => ht' i hi)
        have hlow := hmul (n a) (∏ i ∈ t, n i) ha1 hprod1
        rcases Finset.eq_empty_or_nonempty t with rfl | hne
        · simp
        · have hC : 1 ≤ t.card := Finset.card_pos.mpr hne
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
          omega
  exact haux s hn

theorem prove_claim_7 : claim_7 := by
  intro p α hp
  have hp2 : 2 ≤ p := hp.two_le
  have hfac : (p ^ α).factorization = Finsupp.single p α := hp.factorization_pow
  have hv0 : α = 0 → vFun (p ^ α) = 0 := by
    intro h
    subst h
    simp [vFun]
  have hv1 : α = 1 → vFun (p ^ α) = p := by
    intro h
    subst h
    unfold vFun
    rw [hfac, Finsupp.support_single p (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have hvgt : 1 < α → vFun (p ^ α) = p + α := by
    intro hgt
    have hne : α ≠ 0 := by omega
    unfold vFun
    rw [hfac, Finsupp.support_single p hne]
    simp [hgt]
  have hpow : ∀ k : ℕ, 2 ≤ k → p + k ≤ p ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      rw [pow_two]
      omega
    | succ k hk ih =>
      rw [pow_succ]
      have hge : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp2
      have hpos : 0 < p ^ k := pow_pos (by omega) k
      omega
  constructor
  · intro hα
    rcases hα with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [hv0 rfl]
        simp
      · simp only [pow_zero, add_zero]
        omega
    · refine ⟨?_, ?_⟩
      · rw [hv1 rfl]
        simp
      · simp only [pow_one]
        omega
  · intro hgt
    exact ⟨hvgt hgt, hpow α (by omega)⟩

theorem prove_claim_8 : claim_8 := by
  have hpow : ∀ (p k : ℕ), 2 ≤ p → 2 ≤ k → p + k ≤ p ^ k := by
    intro p k hp hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp
      rw [pow_two]
      omega
    | succ k hk ih =>
      rw [pow_succ]
      have hge : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
      have hpos : 0 < p ^ k := pow_pos (by omega) k
      omega
  have hsumprod : ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.Nonempty →
      (∀ p ∈ s, 2 ≤ f p) → ∑ p ∈ s, f p ≤ ∏ p ∈ s, f p := by
    intro s f
    induction s using Finset.induction with
    | empty =>
      intro hne _
      simp at hne
    | insert a s has ih =>
      intro _ hf
      have hf' : ∀ p ∈ s, 2 ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
      have hfa : 2 ≤ f a := hf a (Finset.mem_insert_self a s)
      rw [Finset.sum_insert has, Finset.prod_insert has]
      rcases Finset.eq_empty_or_nonempty s with rfl | hne
      · simp
      · have ih' := ih hne hf'
        obtain ⟨b, hb⟩ := hne
        have hprodge : f b ≤ ∏ p ∈ s, f p :=
          Finset.single_le_prod (fun p hp => by have h := hf' p hp; omega) hb
        have hP : 2 ≤ ∏ p ∈ s, f p := le_trans (hf' b hb) hprodge
        have hkey : f a + ∏ p ∈ s, f p ≤ f a * ∏ p ∈ s, f p := by
          have step1 : (2 : ℕ) * (∏ p ∈ s, f p - 1) ≤ f a * (∏ p ∈ s, f p - 1) :=
            Nat.mul_le_mul hfa le_rfl
          have step2 : ∏ p ∈ s, f p ≤ 2 * (∏ p ∈ s, f p - 1) := by omega
          have step3 : f a * ∏ p ∈ s, f p = f a * (∏ p ∈ s, f p - 1) + f a := by
            conv_lhs => rw [show ∏ p ∈ s, f p = (∏ p ∈ s, f p - 1) + 1 by omega]
            rw [mul_add, mul_one]
          omega
        omega
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hfirst : vFun n ≤ n := by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [vFun]
    · have hsupp_ne : n.factorization.support.Nonempty := by
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hn1
        refine ⟨p, ?_⟩
        rw [Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hn0⟩
      have hprime : ∀ p ∈ n.factorization.support, p.Prime := by
        intro p hp
        rw [Nat.support_factorization] at hp
        exact Nat.prime_of_mem_primeFactors hp
      have hterm : ∀ p ∈ n.factorization.support,
          (p + if 1 < n.factorization p then n.factorization p else 0) ≤
            p ^ n.factorization p := by
        intro p hp
        have hp_prime := hprime p hp
        have hp2 : 2 ≤ p := hp_prime.two_le
        have hα : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        by_cases h1 : n.factorization p = 1
        · simp [h1]
        · have hgt : 1 < n.factorization p := by omega
          rw [if_pos hgt]
          exact hpow p _ hp2 hgt
      have hge2 : ∀ p ∈ n.factorization.support, 2 ≤ p ^ n.factorization p := by
        intro p hp
        have hp_prime := hprime p hp
        have hp2 : 2 ≤ p := hp_prime.two_le
        have hα : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        have hα1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hα
        calc (2 : ℕ) ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := pow_le_pow_right₀ (by omega) hα1
      have hsum_le : (∑ p ∈ n.factorization.support,
            (p + if 1 < n.factorization p then n.factorization p else 0)) ≤
          ∑ p ∈ n.factorization.support, p ^ n.factorization p :=
        Finset.sum_le_sum hterm
      have hprod_eq : ∏ p ∈ n.factorization.support, p ^ n.factorization p = n := by
        have h := Nat.prod_factorization_pow_eq_self hn0
        rwa [Finsupp.prod] at h
      unfold vFun
      calc (∑ p ∈ n.factorization.support,
              (p + if 1 < n.factorization p then n.factorization p else 0))
          ≤ ∑ p ∈ n.factorization.support, p ^ n.factorization p := hsum_le
        _ ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p :=
          hsumprod _ _ hsupp_ne hge2
        _ = n := hprod_eq
  refine ⟨hfirst, ?_⟩
  unfold decLen
  exact Nat.le_length_digits_le 10 _ _ hfirst

theorem prove_claim_9 : claim_9 := by
  intro x hx
  have hx1 : 0 < x + 1 := by linarith
  have h10 : (1 : ℝ) < (10 : ℝ) ^ (x + 1) := Real.one_lt_rpow (by norm_num) hx1
  have hpos : 0 < (10 : ℝ) ^ (x + 1) - 1 := by linarith
  have hlt : (10 : ℝ) ^ (x + 1) - 1 < (10 : ℝ) ^ (x + 1) := by linarith
  have step1 : Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < Real.logb 2 ((10 : ℝ) ^ (x + 1)) :=
    Real.logb_lt_logb (by norm_num) hpos hlt
  have step2 : Real.logb 2 ((10 : ℝ) ^ (x + 1)) = (x + 1) * Real.logb 2 10 :=
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)
  rw [step2] at step1
  exact step1

theorem prove_claim_10 : claim_10 := by
  have h10lt : (10 : ℝ) < (2 : ℝ) ^ ((10 : ℝ) / 3) := by
    have hcube : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 = 1024 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((10 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (10 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    have hypos : 0 ≤ (2 : ℝ) ^ ((10 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    by_contra hle
    push_neg at hle
    have hle3 : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 ≤ (10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hypos hle 3
    rw [hcube] at hle3
    norm_num at hle3
  have hlog : Real.logb 2 10 < 10 / 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    exact h10lt
  have hnat : ∀ n : ℕ, 2 ≤ n → 10 * (n + 1) ≤ 3 * 10 ^ (n - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 : n + 1 - 1 = n := by omega
      rw [h1]
      have hpowstep : (10 : ℕ) ^ n = 10 ^ (n - 1) * 10 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]
      rw [hpowstep]
      have hge1 : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
  intro n hn
  have hcast : (10 : ℝ) * ((n : ℝ) + 1) ≤ 3 * (10 : ℝ) ^ (n - 1) := by
    have h := hnat n hn
    have h' : ((10 * (n + 1) : ℕ) : ℝ) ≤ ((3 * 10 ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hexp : ((n : ℝ) - 1) = (((n - 1 : ℕ)) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc ((n : ℝ) + 1) * Real.logb 2 10
      < ((n : ℝ) + 1) * (10 / 3) := by
        apply mul_lt_mul_of_pos_left hlog
        positivity
    _ ≤ (10 : ℝ) ^ ((n : ℝ) - 1) := by
        rw [hexp, Real.rpow_natCast]
        linarith [hcast]

theorem prove_claim_3 : claim_3 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n → 10 ^ (decLen n - 1) ≤ n ∧ n < 10 ^ (decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hchar : ∀ (y L : ℕ), 1 ≤ y → 1 ≤ L → 10 ^ (L - 1) ≤ y → y < 10 ^ L → decLen y = L := by
    intro y L hy _hL h1 h2
    obtain ⟨hd1, hd2⟩ := hbound y hy
    apply le_antisymm
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ L ≤ 10 ^ (decLen y - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ decLen y ≤ 10 ^ (L - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  intro n ℓ hn hℓ
  constructor
  · intro h
    rw [← h]
    exact hbound n hn
  · intro h
    exact hchar n ℓ hn hℓ h.1 h.2

theorem prove_claim_6 : claim_6 := by
  intro ι s x hx
  classical
  have main : ∀ (u : Finset ι) (y : ι → ℝ), (∀ i ∈ u, 2 ≤ y i) →
      (∑ i ∈ u, y i) ≤ ∏ i ∈ u, y i := by
    intro u y hy
    induction u using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      have hyt : ∀ i ∈ t, 2 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
      have hya : 2 ≤ y a := hy a (Finset.mem_insert_self a t)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hprod2 : ∀ (w : Finset ι), w.Nonempty → (∀ i ∈ w, 2 ≤ y i) → 2 ≤ ∏ i ∈ w, y i := by
        intro w
        induction w using Finset.induction with
        | empty =>
          intro hne
          rcases hne with ⟨c, hc⟩
          simp at hc
        | insert c u hc ihu =>
          intro _ hu
          rw [Finset.prod_insert hc]
          have hu' : ∀ i ∈ u, 2 ≤ y i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
          have hc2 : 2 ≤ y c := hu c (Finset.mem_insert_self c u)
          rcases Finset.eq_empty_or_nonempty u with h0 | hne
          · subst h0
            simp
            linarith
          · have ih2 := ihu hne hu'
            nlinarith
      rcases Finset.eq_empty_or_nonempty t with h0 | hne
      · subst h0
        simp
      · have hP := hprod2 t hne hyt
        have ih' := ih hyt
        nlinarith
  exact main s x hx

theorem vFun_mul_coprime (a b : ℕ) (hab : Nat.Coprime a b) :
    vFun (a * b) = vFun a + vFun b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Nat.coprime_zero_left] at hab
    subst hab
    simp [vFun]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [Nat.coprime_zero_right] at hab
    subst hab
    simp [vFun]
  have hazero : ∀ p ∈ b.factorization.support, a.factorization p = 0 := by
    intro p hp
    have hmem : p ∈ b.primeFactors := by rw [← Nat.support_factorization]; exact hp
    obtain ⟨hpp, hpdb, -⟩ := Nat.mem_primeFactors.mp hmem
    have hnd : ¬ p ∣ a := by
      intro hpda
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpda hpdb
      rw [hab] at hg
      exact hpp.not_dvd_one hg
    exact Nat.factorization_eq_zero_of_not_dvd hnd
  have hbzero : ∀ p ∈ a.factorization.support, b.factorization p = 0 := by
    intro p hp
    have hmem : p ∈ a.primeFactors := by rw [← Nat.support_factorization]; exact hp
    obtain ⟨hpp, hpda, -⟩ := Nat.mem_primeFactors.mp hmem
    have hnd : ¬ p ∣ b := by
      intro hpdb
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpda hpdb
      rw [hab] at hg
      exact hpp.not_dvd_one hg
    exact Nat.factorization_eq_zero_of_not_dvd hnd
  have hdisj : Disjoint a.factorization.support b.factorization.support := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have h0 := hbzero p hpa
    have hne := Finsupp.mem_support_iff.mp hpb
    exact hne h0
  have hmul := Nat.factorization_mul_of_coprime hab
  unfold vFun
  rw [hmul, Finsupp.support_add_eq hdisj, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl (fun p hp => by rw [Finsupp.add_apply, hbzero p hp, Nat.add_zero])
  · exact Finset.sum_congr rfl (fun p hp => by rw [Finsupp.add_apply, hazero p hp, Nat.zero_add])

theorem prove_claim_11 : claim_11 := by
  intro p m f q β hp hvp hlen h4 hlt hcomp hfac hq hb1 hdvd hmax hall
  obtain ⟨-, -, -, -, hvv⟩ := hvp
  have hpv : vFun p = p := by
    unfold vFun
    rw [hp.factorization, Finsupp.support_single p (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have hqv : vFun (q ^ β) = q + (if 1 < β then β else 0) := by
    unfold vFun
    rw [hq.factorization_pow, Finsupp.support_single q (by omega : β ≠ 0)]
    simp
  have hqndvd : ¬ q ∣ f := by
    intro hd
    obtain ⟨f', hf'⟩ := hd
    apply hmax
    refine ⟨f', ?_⟩
    rw [hfac, hf', pow_succ]
    ring
  have hcopq : Nat.Coprime f q := (hq.coprime_iff_not_dvd.mpr hqndvd).symm
  have hcop : Nat.Coprime f (q ^ β) := hcopq.pow_right β
  have hmul : vFun (f * q ^ β) = vFun f + vFun (q ^ β) := vFun_mul_coprime f (q ^ β) hcop
  have hsum : vFun f + vFun (q ^ β) = p := by
    rw [← hmul, ← hfac, ← hvv, hpv]
  have h1 : vFun f = p - vFun (q ^ β) := by omega
  have h2 : vFun f = p - q - (if 1 < β then β else 0) := by
    rw [h1, hqv, Nat.sub_sub]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2]
  · have hle : p - q - β ≤ vFun f := by
      by_cases hb : 1 < β
      · rw [h2, if_pos hb]
      · have hb1' : β = 1 := by omega
        rw [h2, if_neg hb, hb1']
        omega
    exact Nat.le_length_digits_le 10 (p - q - β) (vFun f) hle

theorem prove_claim_12 : claim_12 := by
  intro p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have hq2 : 2 <= q := hq.two_le
  have hp2 : 2 <= p := hp.two_le
  have hrevpos : 0 < revB 10 p := by omega
  have hqble : q ^ beta <= revB 10 p := Nat.le_of_dvd hrevpos hdvd
  have h2q : 2 ^ beta <= q ^ beta := Nat.pow_le_pow_left hq2 beta
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  have hrevlt : revB 10 p < 10 ^ (m + 1) := by
    show Nat.ofDigits 10 (Nat.digits 10 p).reverse < 10 ^ (m + 1)
    calc Nat.ofDigits 10 (Nat.digits 10 p).reverse
        < 10 ^ (Nat.digits 10 p).reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
      _ = 10 ^ (m + 1) := by rw [hlen]
  have hnat : 2 ^ beta <= 10 ^ (m + 1) - 1 := by
    have h1 : 1 <= 10 ^ (m + 1) := by
      have h0 : 0 < 10 ^ (m + 1) := pow_pos (by norm_num : (0 : ℕ) < 10) (m + 1)
      omega
    omega
  constructor
  . have h10pos : 1 <= 10 ^ (m + 1) := by
      have h0 : 0 < 10 ^ (m + 1) := pow_pos (by norm_num : (0 : ℕ) < 10) (m + 1)
      omega
    have hpos : 0 < (10 : ℝ) ^ (m + 1) - 1 := by
      have hbig : (1 : ℝ) < (10 : ℝ) ^ (m + 1) := by
        have hge : (10 : ℝ) ^ (1 : ℕ) <= (10 : ℝ) ^ (m + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega : 1 <= m + 1)
        have h2 : (10 : ℝ) ^ (1 : ℕ) = 10 := by norm_num
        rw [h2] at hge
        linarith
      linarith
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos]
    calc (2 : ℝ) ^ ((beta : ℝ)) = ((2 ^ beta : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow]
          norm_num
      _ <= ((10 ^ (m + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (10 : ℝ) ^ (m + 1) - 1 := by
          rw [Nat.cast_sub h10pos, Nat.cast_pow]
          norm_num
  . have hmR : (4 : ℝ) <= (m : ℝ) := by exact_mod_cast hm4
    have h9 := prove_claim_9 (m : ℝ) (by linarith)
    have h10 := prove_claim_10 m (by omega)
    have hmain : Real.logb 2 ((10 : ℝ) ^ ((m : ℝ) + 1) - 1) < (10 : ℝ) ^ ((m : ℝ) - 1) := by
      calc Real.logb 2 ((10 : ℝ) ^ ((m : ℝ) + 1) - 1) < ((m : ℝ) + 1) * Real.logb 2 10 := h9
        _ < (10 : ℝ) ^ ((m : ℝ) - 1) := h10
    have hexp1 : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hexp2 : (((m - 1 : ℕ)) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 <= m)]
      norm_num
    rw [← Real.rpow_natCast (10 : ℝ) (m + 1), ← Real.rpow_natCast (10 : ℝ) (m - 1), hexp1, hexp2]
    exact hmain

/-- Auxiliary: a number at least 10^(m-1) has at least m decimal digits. -/
theorem decLen_ge_of_pow (n m : Nat) (hn : 1 <= n) (hm : 1 <= m) (h : 10 ^ (m - 1) <= n) :
    m <= decLen n := by
  have hlen : decLen n = Nat.log 10 n + 1 := by
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hpos : 1 <= decLen n := by omega
  have hb := (prove_claim_3 n (decLen n) hn hpos).mp rfl
  by_contra hcon
  push Not at hcon
  have hle : 10 ^ decLen n <= 10 ^ (m - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  omega

/-- Auxiliary arithmetic: 4 * (m + 1) is below 10^(m-1) once m is at least 4. -/
theorem four_mul_le_pow : forall m : Nat, 4 <= m -> 4 * (m + 1) <= 10 ^ (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 10 ^ (k + 1 - 1) = 10 ^ k := by rw [Nat.add_sub_cancel]
    rw [hstep]
    have hsplit : 4 * (k + 1 + 1) = 4 * (k + 1) + 4 := by ring
    rw [hsplit]
    have hpk : 10 ^ k = 10 ^ (k - 1) * 10 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    omega

theorem prove_claim_13 : claim_13 := by
  intro p m f q beta ell hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hqdec hlell
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  have hrevpos : 0 < revB 10 p := by omega
  have hqble : q ^ beta <= revB 10 p := Nat.le_of_dvd hrevpos hdvd
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  have hrevlt : revB 10 p < 10 ^ (m + 1) := by
    show Nat.ofDigits 10 (Nat.digits 10 p).reverse < 10 ^ (m + 1)
    calc Nat.ofDigits 10 (Nat.digits 10 p).reverse
        < 10 ^ (Nat.digits 10 p).reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
      _ = 10 ^ (m + 1) := by rw [hlen]
  have h2b : 2 ^ beta < 10 ^ (m + 1) := by
    have h1 : 2 ^ beta <= q ^ beta := Nat.pow_le_pow_left hq2 beta
    omega
  have hbeta4 : beta < 4 * (m + 1) := by
    by_contra hcon
    push Not at hcon
    have hmono : 2 ^ (4 * (m + 1)) <= 2 ^ beta :=
      Nat.pow_le_pow_right (by norm_num) hcon
    have heq : 2 ^ (4 * (m + 1)) = 16 ^ (m + 1) := by
      rw [Nat.pow_mul]
    have h16 : 10 ^ (m + 1) <= 16 ^ (m + 1) :=
      Nat.pow_le_pow_left (by norm_num) (m + 1)
    have hbig : 10 ^ (m + 1) <= 2 ^ beta := h16.trans (heq ▸ hmono)
    omega
  have hbeta : beta < 10 ^ (m - 1) := lt_of_lt_of_le hbeta4 (four_mul_le_pow m hm4)
  have hpchars := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
  have hpm : 10 ^ m <= p := by
    simpa using hpchars.1
  have hellpos : 1 <= ell := by
    have hlenq : decLen q = Nat.log 10 q + 1 := by
      unfold decLen
      exact Nat.length_digits 10 q (by norm_num) (by omega)
    omega
  have hqchars := (prove_claim_3 q ell (by omega) hellpos).mp hqdec
  have hqell : q < 10 ^ ell := hqchars.2
  have hpowle : 10 ^ ell <= 10 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hlell
  have hqlt : q < 10 ^ (m - 1) := lt_of_lt_of_le hqell hpowle
  have hpowm : 10 ^ m = 10 ^ (m - 1) * 10 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hA1 : 1 <= 10 ^ (m - 1) := by
    have h0 := pow_pos (by norm_num : (0 : Nat) < 10) (m - 1)
    omega
  have hkey : 10 ^ (m - 1) <= p - q - beta := by omega
  have hkey2 : 10 ^ (m - 1) <= p - q - (if 1 < beta then beta else 0) := by
    split_ifs with hlt
    . exact hkey
    . omega
  have h11 := prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have h1m : 1 <= m := by omega
  refine ⟨?_, ?_, ?_⟩
  . exact decLen_ge_of_pow (p - q - beta) m (by omega) h1m hkey
  . exact decLen_ge_of_pow (p - q - (if 1 < beta then beta else 0)) m (by omega) h1m hkey2
  . calc m <= decLen (p - q - (if 1 < beta then beta else 0)) :=
          decLen_ge_of_pow (p - q - (if 1 < beta then beta else 0)) m (by omega) h1m hkey2
      _ = decLen (vFun f) := h11.2.2.1.symm

/-- Auxiliary: a positive number has at least one decimal digit. -/
theorem decLen_pos (n : Nat) (hn : 1 <= n) : 1 <= decLen n := by
  have hlen : decLen n = Nat.log 10 n + 1 := by
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  omega

/-- Auxiliary: with p < revB 10 p and revB 10 p < 10^(m+1), the reverse has m+1 digits. -/
theorem decLen_revB_eq (p m : Nat) (hdec : decLen p = m + 1)
    (hp2 : 2 <= p) (hplt : p < revB 10 p) (hrevlt : revB 10 p < 10 ^ (m + 1)) :
    decLen (revB 10 p) = m + 1 := by
  have hpchars := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
  have hpm : 10 ^ m <= p := by simpa using hpchars.1
  exact (prove_claim_3 (revB 10 p) (m + 1) (by omega) (by omega)).mpr
    ⟨by omega, hrevlt⟩

theorem prove_claim_14 : claim_14 := by
  intro p m f q beta ell hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hqdec
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  -- revB upper bound, as in the Lemma 3.2/3.3 work
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  have hrevlt : revB 10 p < 10 ^ (m + 1) := by
    show Nat.ofDigits 10 (Nat.digits 10 p).reverse < 10 ^ (m + 1)
    calc Nat.ofDigits 10 (Nat.digits 10 p).reverse
        < 10 ^ (Nat.digits 10 p).reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
      _ = 10 ^ (m + 1) := by rw [hlen]
  have hrevdec : decLen (revB 10 p) = m + 1 :=
    decLen_revB_eq p m hdec hp2 hplt hrevlt
  -- f and q^beta are positive
  have hf1 : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hqb1 : 1 <= q ^ beta := by
    have h : 0 < q ^ beta := pow_pos (by omega : (0 : Nat) < q) beta
    omega
  have hA1 : 1 <= decLen f := decLen_pos f hf1
  have hB1 : 1 <= decLen (q ^ beta) := decLen_pos (q ^ beta) hqb1
  -- Lemma 2.3 applied to r(p) = f * q^beta
  have h23 := prove_claim_4 f (q ^ beta) hf1 hqb1
  have hEq : m + 1 = decLen f + decLen (q ^ beta) -
      (if revB 10 p < 10 ^ (decLen f + decLen (q ^ beta) - 1)
        then (1 : Nat) else 0) := by
    rw [← hrevdec, hfac]
    exact h23.1
  -- (iii) L(q^beta) >= ell, from Lemma 2.1 and q <= q^beta
  have hell1 : 1 <= ell := by
    have hlenq : decLen q = Nat.log 10 q + 1 := by
      unfold decLen
      exact Nat.length_digits 10 q (by norm_num) (by omega)
    omega
  have hqle : q <= q ^ beta :=
    Nat.le_of_dvd (pow_pos (by omega) beta) (dvd_pow_self q (by omega))
  have hBge : ell <= decLen (q ^ beta) := by
    have hmono := prove_claim_2 q (q ^ beta) hqle
    omega
  -- (vi) the sharp Lemma 2.4 bound on L(q^beta)
  have hBge2 : beta * (ell - 1) + 1 <= decLen (q ^ beta) := by
    have hcard : (Finset.range beta).card = beta := Finset.card_range beta
    have h5 := prove_claim_5 Nat (Finset.range beta) (fun _ => q)
      (by rw [hcard]; omega) (fun i _ => by omega)
    rw [hcard] at h5
    have hsum : (∑ i ∈ Finset.range beta, decLen q) = beta * ell := by
      simp [hqdec, hcard]
    have hprod : (∏ i ∈ Finset.range beta, q) = q ^ beta := by
      simp [hcard]
    rw [hsum, hprod] at h5
    have hid : beta * ell - (beta - 1) = beta * (ell - 1) + 1 := by
      have h1 : beta * (ell - 1) + beta = beta * ell := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [hid] at h5
    exact h5
  have h11 := prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
    hdvd hmaxdvd hmaxq
  have h8 := prove_claim_8 f hf1
  have hiii : ell <= decLen (q ^ beta) := hBge
  have hiv : decLen f <= m + 1 := by
    by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hv5 : decLen f <= m + 2 - ell := by
    by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hvi : decLen f <= m + 1 - beta * (ell - 1) := by
    by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hvii : decLen (p - q - beta) <= m + 2 - ell := by
    have h31 := h11.2.2.2
    have h27 := h8.2
    omega
  refine ⟨?_, ?_, hiii, hiv, hv5, hvi, hvii⟩
  · by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq ⊢
      omega
    · simp only [hcond, ite_false] at hEq ⊢
      omega
  · by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq ⊢
      omega
    · simp only [hcond, ite_false] at hEq ⊢
      omega

/-!
# Theorem 1.1 (arXiv 2307.00770), forward direction — Section 4, cases ell = 1, 2 and 3 <= ell <= m-1

WORK IN PROGRESS.  This file is **not** a proof of `claim_1` and must
not be submitted as its `prove`.  It isolates the paper's Sections 3/4 standing
setup (the same hypothesis bundle used by `claim_11` … `claim_14`) and carries out as
much of Section 4.1 (case ell = 1) as is currently done.

Contents
--------
* `c1_claim13`, `c1_claim14`: local copies of the Lemma 3.3 / 3.4 results from
  `proofs/A2450_claim13_prove.lean` and `proofs/A2450_claim14_prove.lean` (both already
  lean-checked ok+compiled), so that this file is self-contained.
* Arithmetic toolkit for Section 4 (`c1_ten_pow_big`, `c1_two_pow_sq_ge`,
  `c1_vFun_prime_pow`, `c1_vFun_two_pow_le`, `c1_eq_two_pow_of_prime_dvd_le_two`).
* `c1_section4_ell_one`: the Section 4.1 reduction.  From the standing assumptions and
  `decLen q = 1` it proves (4.1) `m <= L(f) <= m+1`, (4.2) `L(q^beta) <= 2`,
  (4.4)-style lower bound `10^m - 9 <= v(f)`, `3 <= v(q^beta)`, and eliminates the
  sub-cases q = 2, q = 3 and q = 5, leaving `q = 7`.
* The q = 5 elimination (paper (4.8)-(4.10)): `f = 2^d * 3^g` with 5 not dividing f, so
  `v(f) <= d + g + 5`, hence `d + g >= 10^m - 14` and `r(p) >= 5 * 2^(d+g) >= 10^(m+1)`,
  contradicting `L(r(p)) = m + 1`.
* The q = 7 elimination (paper (4.11)-(4.13)): `f = 2^a * 3^b * 5^c` with 7 not dividing f,
  so `v(f) <= a + b + c + 10`, hence `a + b + c >= 10^m - 19` and
  `r(p) >= 7 * 2^(a+b+c) >= 10^(m+1)`, again contradicting `L(r(p)) = m + 1`.
  This is packaged as `c1_section4_ell_one_contra`: **case ell = 1 of Section 4 is now
  fully contradictory**, exactly as the paper concludes at the close of Section 4.1.
* Toolkit added for the above: `c1_fact_two_pow`/`c1_fact_three_pow`/`c1_fact_five_pow`
  (factorization of prime powers), `c1_vFun_two_three_le`, `c1_vFun_two_three_five_le`
  (the v-bounds (4.8)/(4.11)), `c1_eq_two_pow_mul_three_pow(_mul_five_pow)`
  (2^a*3^b(*5^c) decompositions), `c1_ten_pow_big24`/`c1_five_two_pow_ge` and
  `c1_ten_pow_big29`/`c1_seven_two_pow_ge` (the numeric inequalities (4.10)/(4.13)).

* `c1_section4_ell_two` (Section 4.2, `decLen q = 2`), paper (4.14)-(4.17): Lemma 3.4 (v) gives
  `L(f) <= m`, Lemma 3.3 (iii) gives `L(v(f)) >= m`, Lemma 2.7 links them, so
  `L(f) = L(v(f)) = m` (4.14); Lemma 3.4 (vi) then forces `beta = 1` (4.15); `L(q) = 2` and
  `q` prime give `11 <= q <= 97`, whence `r(p) = f q` with `11 f <= r(p) < 10^(m+1)` (4.16);
  `p = v(f) + q <= f + 97` (4.17) and finally `11 p < 10^(m+1) + 1067`.  Consequence
  `c1_section4_ell_two_contra`: `10^(m+1) + 1067 <= 11 * 10^m`, so `p < 10^m`, contradicting
  `10^m <= p`.  (The paper's `10^(m-100) + 97 = 10^(m-3)` is not an integral identity; the same
  conclusion is obtained here from the integer inequality above, valid for every `m >= 4`.)
* `c1_section4_ell_mid_contra` (Section 4.3, `3 <= ell <= m-1`), paper (4.18): Lemma 3.3 (i)
  gives `m <= L(p - q - beta)` and Lemma 3.4 (vii) gives `L(p - q - beta) <= m + 2 - ell`,
  hence `ell <= 2`, contradiction.

* `c1_section4_ell_m_pre` (Section 4.4, ell = m), paper (4.19)-(4.20): Lemma 3.4 (v) gives
  `L(f) <= 2`, (vi) then forces `beta = 1` (so `r(p) = f q`), `q` is an odd prime, `2 <= f`, and
  Lemma 3.1 (i) gives `v(f) = p - q`, an even number.
* `c1_section4_ell_m_Lf_one_contra` (Section 4.4, `L(f) = 1`), paper (4.21)-(4.22): with the
  paper's `v` one has `v 2 = 2`, `v 4 = 4`, `v 8 = v 9 = v 6 = 5`, `v 3 = 3`, `v 5 = 5`,
  `v 7 = 7`, so `f in {2,4}`; `f = 2` forces `q = 10^m - 1` and `f = 4` forces
  `p in {10^m + 1, 10^m + 3}`, both impossible (`9 | 10^m - 1`; `10^m + 1` is a palindrome,
  against `p < r(p)`).  The paper's (3.1) `p >= 10^m + 3` is not needed: `10^m <= p` suffices.
* `c1_section4_ell_m_Lf_two_contra` (Section 4.4, `L(f) = 2`), paper (4.23)-(4.26): `v(f)` even
  with `10 <= f <= 99` forces `15 <= f`, and `v(f) <= f <= 99` gives `q = p - v(f) >= 10^m - 99`,
  hence `r(p) = f q >= 15 (10^m - 99) >= 10^(m+1)`, against `L(r(p)) = m + 1`.  The paper's table
  of 33 values at (4.23)-(4.24) is not needed; the crude bound `v(f) <= f` replaces it.
* `c1_section4_ell_m_contra`: **Section 4 is now fully contradictory** (cases ell = 1, 2,
  3 <= ell <= m-1 and ell = m).
* Digits used only here: `c1_digits_ten_pow_add` / `c1_revB_ten_pow_add` compute the decimal
  digits and the reversal of `10^m + c` (`1 <= c <= 9`).

* Digits: the whole `Audit.Digits` layer of `leanwork/digits_layer.lean` is inlined above
  (`digitAt`, `digitAt_eq_of_lt`, `digitAt_eq_digits_getD`, `digitAt_revB`, `eq_of_digitAt_eq`, …),
  so this file stays self-contained; the paper's `a_i`/`b_i` are `digitAt 10 p i` / `digitAt 10 q i`.
* `c1_section5_pre` (Section 5, paper (5.1) and the following paragraph), assuming `decLen q = m+1`:
  Lemma 3.4 (v) gives `L(f) = 1`, (vi) gives `beta = 1` (so `r(p) = f q`), `q` is an odd prime,
  `2 <= f`, Lemma 3.1 (i) gives `v(f) = p - q` (even), and the table of `v` on `2..9` gives
  `v(f) = f in {2,4}`; hence `r(p)` is even.  Toolkits: `c1_sub_mod_ten`, `c1_mul_mod_ten`,
  `c1_prime_units_mem`, `c1_s5_f_mem`.
* `c1_s5_digits` (Section 5, paper (5.6)-(5.11)): with `a_i = digitAt 10 p i`, `b_i = digitAt 10 q i`
  and `q = p - v(f)`, it proves `a_m 10^m - 4 <= q < p`, `b_m in {a_m - 1, a_m}` (5.6),
  `f b_m <= a_0` (5.8), `b_0 = (a_0 + 10 - v(f)) % 10` (5.10) and `a_m = (f b_0) % 10` (5.11),
  plus `a_0 <= p % 10^m` and `v(f) <= a_0 -> b_m = a_m`.
* `c1_section5_f_two_digits` (Section 5.1, paper (5.12)-(5.19)): for `f = 2` the digits are forced
  to `a_m = 4`, `a_0 = 9`, `b_m = 4`, `b_0 = 7`; the sub-case `a_m = 2` is contradictory
  ((5.14)-(5.16): `b_0 = 1`, `a_0 = 3`, `b_m = 2`, and then (5.8) reads `2 * 2 <= 3`).
* `c1_section5_f_four_contra` (Section 5.2, paper (5.20)-(5.24)): for `f = 4`, (5.9) gives
  `a_m <= 3`, so `a_m = 2`, then (5.20)/(5.21) force `a_0 = 7`, `b_0 = 3`, hence `b_m = 2` and
  (5.8) reads `4 * 2 <= 7`, a contradiction.
* `c1_section5_digits`: **Section 5 is now closed** — under `decLen q = m + 1` necessarily
  `f = 2`, `p = (4, a_{m-1}, …, a_1, 9)_10`, `q = p - 2 = (4, b_{m-1}, …, b_1, 7)_10`,
  `r(p) = 2 (p - 2)` — the starting point of Section 6.

* `c1_section6` / `c1_section6_p` / `c1_section6_bundle`: **Section 6 is now closed**
  (paper (6.1)-(6.24)): with `a_m = 4`, `a_0 = 9`, `b_m = 4`, `q = p - 2` and `revB 10 p = 2 q`,
the induction on `I` forces `a_i = a_{m-i} = 9` for `1 <= i <= floor(m/2)`, hence
`p = 5 * 10^m - 1`.  The paper's three sub-cases `a_{m-1-i} in {5,7,9}` of (6.11) (and its
five sub-cases `a_{m-1-i} <= 4`) are replaced by the three congruences in `c1_digits_pair`
(the digits at `10^{I+1}` and `10^{m-I-1}`, plus `c1_carry_out` for the carry out of the place
`10^{m-I-1}`), which leave `a_{I+1} = a_{m-I-1} = 9` as the only solution.

Status of the forward direction: `c1_forward_of_five_digits` now proves
`isVP 10 p -> Nat.Prime p -> 5 <= decLen p -> exists m >= 4, p = 5 * 10^m - 1 and
5 * 10^m - 3 prime`.  The last step (`5 * 10^m - 3` prime) needed no extra input: that
number *is* the paper's `q`, the largest prime factor of `r(p)` (Sections 5-6 give
`r(p) = 2 q` and `q = p - 2`).  The only missing input for the forward direction is
therefore the paper's finite check (Section 3): no prime v-palindrome has fewer than 5
decimal digits, i.e. `5 <= decLen p`.
-/

/-! ## 0. Digit layer (inlined from `leanwork/digits_layer.lean`, which compiles standalone)

`Nat.digits b n` is little-endian (units digit first), so `digitAt b n i = (n / b^i) % b`
is the digit in the `b^i` place.  Section 5 writes everything in the digit string, so these
bridges are needed: `digitAt_eq_digits_getD` (Mathlib `Nat.getD_digits`), `digitAt_revB`
(reversing the digits reverses the indices) and `digitAt_eq_of_lt` (no borrow above the top
digit). -/

/-- The digit of `n` in the `b ^ i` place (`i = 0` is the units digit). -/
def digitAt (b n i : Nat) : Nat := (n / b ^ i) % b

@[simp] theorem digitAt_zero (b n : Nat) : digitAt b n 0 = n % b := by
  simp [digitAt]

theorem digitAt_lt {b n i : Nat} (hb : 0 < b) : digitAt b n i < b :=
  Nat.mod_lt _ hb

/-- If `n < b ^ (i + 1)` there is no carry above the `i`-th place. -/
theorem digitAt_eq_of_lt {b n i : Nat} (hb : 0 < b) (h : n < b ^ (i + 1)) :
    digitAt b n i = n / b ^ i := by
  rw [digitAt, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (pow_pos hb i)]
  calc n < b ^ (i + 1) := h
    _ = b * b ^ i := by rw [pow_succ, Nat.mul_comm]

/-- Bridge: the `i`-th digit is the `i`-th entry of the little-endian `Nat.digits` list. -/
theorem digitAt_eq_digits_getD {b n i : Nat} (hb : 2 <= b) :
    digitAt b n i = (Nat.digits b n).getD i 0 := by
  rw [digitAt, <- Nat.getD_digits n i hb]

theorem digitAt_lt_ten (n i : Nat) : digitAt 10 n i < 10 :=
  digitAt_lt (by norm_num)

/-- The head of `Nat.digits` is `n % b` when the list is non-empty. -/
theorem digits_head_eq_mod {b n : Nat} (hb : 2 <= b) (h : Nat.digits b n ≠ []) :
    (Nat.digits b n).head h = n % b := by
  have hlen : 0 < (Nat.digits b n).length := List.length_pos_iff.mpr h
  rw [List.head_eq_getElem_zero h, <- List.getD_eq_getElem (Nat.digits b n) 0 hlen]
  simpa using Nat.getD_digits n 0 hb

/-- Without `b ∣ n` the reversal would start with a zero digit `¬ b ∣ n` holds in `isVP`. -/
theorem digits_head_ne_zero {b n : Nat} (hb : 2 <= b) (hnd : ¬ b ∣ n)
    (h : Nat.digits b n ≠ []) : (Nat.digits b n).head h ≠ 0 := by
  rw [digits_head_eq_mod hb h]
  exact fun hz => hnd (Nat.dvd_iff_mod_eq_zero.mpr hz)

/-- Reversing the digits is `Nat.ofDigits` of the reversed list (`¬ b ∣ n`). -/
theorem digits_revB {b n : Nat} (hb : 2 <= b) (hnd : ¬ b ∣ n) :
    Nat.digits b (revB b n) = (Nat.digits b n).reverse := by
  rw [revB]
  refine Nat.digits_ofDigits b (by omega) _ ?_ ?_
  · intro l hl
    exact Nat.digits_lt_base (by omega) (List.mem_reverse.mp hl)
  · intro hnil
    have hne : Nat.digits b n ≠ [] := fun hd => hnil (by simp [hd])
    rw [List.getLast_reverse]
    exact digits_head_ne_zero hb hnd hne

/-- Under digit reversal the index is reversed. -/
theorem digitAt_revB {b n i : Nat} (hb : 2 <= b) (hnd : ¬ b ∣ n)
    (hi : i < (Nat.digits b n).length) :
    digitAt b (revB b n) i = digitAt b n ((Nat.digits b n).length - 1 - i) := by
  have hL : digitAt b (revB b n) i
      = (Nat.digits b n).getD ((Nat.digits b n).length - 1 - i) 0 := by
    rw [digitAt_eq_digits_getD hb, digits_revB hb hnd, List.getD_reverse (l := Nat.digits b n) i hi]
  rw [hL, digitAt_eq_digits_getD hb]

/-- Equal digit strings (same length, same digits) force equal numbers. -/
theorem eq_of_digitAt_eq {b n m : Nat} (hb : 2 <= b)
    (hlen : (Nat.digits b n).length = (Nat.digits b m).length)
    (h : ∀ i, i < (Nat.digits b n).length → digitAt b n i = digitAt b m i) :
    n = m := by
  have hd : Nat.digits b n = Nat.digits b m := by
    refine List.ext_getElem hlen ?_
    intro i h1 h2
    rw [<- List.getD_eq_getElem (Nat.digits b n) 0 h1,
        <- List.getD_eq_getElem (Nat.digits b m) 0 h2,
        <- digitAt_eq_digits_getD (i := i) hb,
        <- digitAt_eq_digits_getD (n := m) (i := i) hb]
    exact h i h1
  have := congrArg (Nat.ofDigits b) hd
  simpa [Nat.ofDigits_digits] using this

/-! ## 0. Reused pieces: Lemma 3.3 and Lemma 3.4 (copies of the checked proofs) -/

/-- A positive number has at least one decimal digit. -/
theorem c1_decLen_pos (n : Nat) (hn : 1 <= n) : 1 <= decLen n := by
  have hlen : decLen n = Nat.log 10 n + 1 := by
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  omega

/-- A number at least 10^(m-1) has at least m decimal digits. -/
theorem c1_decLen_ge_of_pow (n m : Nat) (hn : 1 <= n) (hm : 1 <= m) (h : 10 ^ (m - 1) <= n) :
    m <= decLen n := by
  have hlen : decLen n = Nat.log 10 n + 1 := by
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hpos : 1 <= decLen n := by omega
  have hb := (prove_claim_3 n (decLen n) hn hpos).mp rfl
  by_contra hcon
  push Not at hcon
  have hle : 10 ^ decLen n <= 10 ^ (m - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  omega

/-- Four times (m+1) stays below 10^(m-1) for m at least 4. -/
theorem c1_four_mul_le_pow : forall m : Nat, 4 <= m -> 4 * (m + 1) <= 10 ^ (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 10 ^ (k + 1 - 1) = 10 ^ k := by rw [Nat.add_sub_cancel]
    rw [hstep]
    have hsplit : 4 * (k + 1 + 1) = 4 * (k + 1) + 4 := by ring
    rw [hsplit]
    have hpk : 10 ^ k = 10 ^ (k - 1) * 10 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    omega

/-- Lemma 3.3 (local copy, as in `proofs/A2450_claim13_prove.lean`). -/
theorem c1_claim13 : claim_13 := by
  intro p m f q beta ell hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hqdec hlell
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  have hrevpos : 0 < revB 10 p := by omega
  have hqble : q ^ beta <= revB 10 p := Nat.le_of_dvd hrevpos hdvd
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  have hrevlt : revB 10 p < 10 ^ (m + 1) := by
    show Nat.ofDigits 10 (Nat.digits 10 p).reverse < 10 ^ (m + 1)
    calc Nat.ofDigits 10 (Nat.digits 10 p).reverse
        < 10 ^ (Nat.digits 10 p).reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
      _ = 10 ^ (m + 1) := by rw [hlen]
  have h2b : 2 ^ beta < 10 ^ (m + 1) := by
    have h1 : 2 ^ beta <= q ^ beta := Nat.pow_le_pow_left hq2 beta
    omega
  have hbeta4 : beta < 4 * (m + 1) := by
    by_contra hcon
    push Not at hcon
    have hmono : 2 ^ (4 * (m + 1)) <= 2 ^ beta :=
      Nat.pow_le_pow_right (by norm_num) hcon
    have heq : 2 ^ (4 * (m + 1)) = 16 ^ (m + 1) := by
      rw [Nat.pow_mul]
    have h16 : 10 ^ (m + 1) <= 16 ^ (m + 1) :=
      Nat.pow_le_pow_left (by norm_num) (m + 1)
    have hbig : 10 ^ (m + 1) <= 2 ^ beta := h16.trans (heq ▸ hmono)
    omega
  have hbeta : beta < 10 ^ (m - 1) := lt_of_lt_of_le hbeta4 (c1_four_mul_le_pow m hm4)
  have hpchars := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
  have hpm : 10 ^ m <= p := by
    simpa using hpchars.1
  have hellpos : 1 <= ell := by
    have hlenq : decLen q = Nat.log 10 q + 1 := by
      unfold decLen
      exact Nat.length_digits 10 q (by norm_num) (by omega)
    omega
  have hqchars := (prove_claim_3 q ell (by omega) hellpos).mp hqdec
  have hqell : q < 10 ^ ell := hqchars.2
  have hpowle : 10 ^ ell <= 10 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hlell
  have hqlt : q < 10 ^ (m - 1) := lt_of_lt_of_le hqell hpowle
  have hpowm : 10 ^ m = 10 ^ (m - 1) * 10 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hA1 : 1 <= 10 ^ (m - 1) := by
    have h0 := pow_pos (by norm_num : (0 : Nat) < 10) (m - 1)
    omega
  have hkey : 10 ^ (m - 1) <= p - q - beta := by omega
  have hkey2 : 10 ^ (m - 1) <= p - q - (if 1 < beta then beta else 0) := by
    split_ifs with hlt
    . exact hkey
    . omega
  have h11 := prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have h1m : 1 <= m := by omega
  refine ⟨?_, ?_, ?_⟩
  . exact c1_decLen_ge_of_pow (p - q - beta) m (by omega) h1m hkey
  . exact c1_decLen_ge_of_pow (p - q - (if 1 < beta then beta else 0)) m (by omega) h1m hkey2
  . calc m <= decLen (p - q - (if 1 < beta then beta else 0)) :=
          c1_decLen_ge_of_pow (p - q - (if 1 < beta then beta else 0)) m (by omega) h1m hkey2
      _ = decLen (vFun f) := h11.2.2.1.symm

/-- `revB 10 p` has at most m+1 digits when p does. -/
theorem c1_revB_lt (p m : Nat) (hdec : decLen p = m + 1) : revB 10 p < 10 ^ (m + 1) := by
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  show Nat.ofDigits 10 (Nat.digits 10 p).reverse < 10 ^ (m + 1)
  calc Nat.ofDigits 10 (Nat.digits 10 p).reverse
      < 10 ^ (Nat.digits 10 p).reverse.length :=
        Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
    _ = 10 ^ (m + 1) := by rw [hlen]

/-- With p < revB 10 p < 10^(m+1), the reversed number also has m+1 digits. -/
theorem c1_decLen_revB_eq (p m : Nat) (hdec : decLen p = m + 1)
    (hp2 : 2 <= p) (hplt : p < revB 10 p) (hrevlt : revB 10 p < 10 ^ (m + 1)) :
    decLen (revB 10 p) = m + 1 := by
  have hpchars := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
  have hpm : 10 ^ m <= p := by simpa using hpchars.1
  exact (prove_claim_3 (revB 10 p) (m + 1) (by omega) (by omega)).mpr
    ⟨by omega, hrevlt⟩

/-- Lemma 3.4 (local copy, as in `proofs/A2450_claim14_prove.lean`). -/
theorem c1_claim14 : claim_14 := by
  intro p m f q beta ell hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hqdec
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  have hrevlt : revB 10 p < 10 ^ (m + 1) := c1_revB_lt p m hdec
  have hrevdec : decLen (revB 10 p) = m + 1 :=
    c1_decLen_revB_eq p m hdec hp2 hplt hrevlt
  have hf1 : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hqb1 : 1 <= q ^ beta := by
    have h : 0 < q ^ beta := pow_pos (by omega : (0 : Nat) < q) beta
    omega
  have hA1 : 1 <= decLen f := c1_decLen_pos f hf1
  have hB1 : 1 <= decLen (q ^ beta) := c1_decLen_pos (q ^ beta) hqb1
  have h23 := prove_claim_4 f (q ^ beta) hf1 hqb1
  have hEq : m + 1 = decLen f + decLen (q ^ beta) -
      (if revB 10 p < 10 ^ (decLen f + decLen (q ^ beta) - 1)
        then (1 : Nat) else 0) := by
    rw [← hrevdec, hfac]
    exact h23.1
  have hell1 : 1 <= ell := by
    have hlenq : decLen q = Nat.log 10 q + 1 := by
      unfold decLen
      exact Nat.length_digits 10 q (by norm_num) (by omega)
    omega
  have hqle : q <= q ^ beta :=
    Nat.le_of_dvd (pow_pos (by omega) beta) (dvd_pow_self q (by omega))
  have hBge : ell <= decLen (q ^ beta) := by
    have hmono := prove_claim_2 q (q ^ beta) hqle
    omega
  have hBge2 : beta * (ell - 1) + 1 <= decLen (q ^ beta) := by
    have hcard : (Finset.range beta).card = beta := Finset.card_range beta
    have h5 := prove_claim_5 Nat (Finset.range beta) (fun _ => q)
      (by rw [hcard]; omega) (fun i _ => by omega)
    rw [hcard] at h5
    have hsum : (∑ i ∈ Finset.range beta, decLen q) = beta * ell := by
      simp [hqdec, hcard]
    have hprod : (∏ i ∈ Finset.range beta, q) = q ^ beta := by
      simp [hcard]
    rw [hsum, hprod] at h5
    have hid : beta * ell - (beta - 1) = beta * (ell - 1) + 1 := by
      have h1 : beta * (ell - 1) + beta = beta * ell := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [hid] at h5
    exact h5
  have h11 := prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have h8 := prove_claim_8 f hf1
  have hiii : ell <= decLen (q ^ beta) := hBge
  have hiv : decLen f <= m + 1 := by
    by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hv5 : decLen f <= m + 2 - ell := by
    by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hvi : decLen f <= m + 1 - beta * (ell - 1) := by
    by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hvii : decLen (p - q - beta) <= m + 2 - ell := by
    have h31 := h11.2.2.2
    have h27 := h8.2
    omega
  refine ⟨?_, ?_, hiii, hiv, hv5, hvi, hvii⟩
  · by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq ⊢
      omega
    · simp only [hcond, ite_false] at hEq ⊢
      omega
  · by_cases hcond : revB 10 p <
        10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq ⊢
      omega
    · simp only [hcond, ite_false] at hEq ⊢
      omega
/-! ## 1. Arithmetic toolkit for Section 4 -/

/-- 10^m grows past 10*m + 21 once m is at least 4. -/
theorem c1_ten_pow_big : forall m : Nat, 4 <= m -> 10 * m + 21 <= 10 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have h1 : (10 * k + 21) * 10 <= 10 ^ k * 10 := Nat.mul_le_mul_right 10 ih
    omega

/-- For m at least 4, 3 * 2^(10^m - 11) still dominates 10^(m+1). -/
theorem c1_two_pow_sq_ge (m : Nat) (hm : 4 <= m) : 10 ^ (m + 1) <= 3 * 2 ^ (10 ^ m - 11) := by
  have h1 : 10 * (m + 1) <= 10 ^ m - 11 := by
    have h2 := c1_ten_pow_big m hm
    omega
  have h3 : 2 ^ (10 * (m + 1)) <= 2 ^ (10 ^ m - 11) :=
    Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ (10 * (m + 1)) = 1024 ^ (m + 1) := by
    rw [Nat.pow_mul]
  have h5 : 10 ^ (m + 1) <= 1024 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) (m + 1)
  have h6 : 10 ^ (m + 1) <= 2 ^ (10 ^ m - 11) := by
    calc 10 ^ (m + 1) <= 1024 ^ (m + 1) := h5
      _ = 2 ^ (10 * (m + 1)) := h4.symm
      _ <= 2 ^ (10 ^ m - 11) := h3
  omega

/-- v of a prime is that prime. -/
theorem c1_vFun_prime (q : Nat) (hq : Nat.Prime q) : vFun q = q := by
  unfold vFun
  rw [hq.factorization, Finsupp.support_single _ (by norm_num : (1 : Nat) ≠ 0)]
  simp

/-- Lemma 2.6: v of a prime power (beta >= 1). -/
theorem c1_vFun_prime_pow (a b : Nat) (ha : Nat.Prime a) (hb : 1 <= b) :
    vFun (a ^ b) = if 1 < b then a + b else a := by
  split_ifs with h
  · exact ((prove_claim_7 a b ha).2 h).1
  · have hb1 : b = 1 := by omega
    rw [hb1, pow_one]
    exact c1_vFun_prime a ha

/-- Lemma 2.6 at the prime 2: v(2^g) <= 2 + g. -/
theorem c1_vFun_two_pow_le (g : Nat) : vFun (2 ^ g) <= 2 + g := by
  rcases Nat.lt_or_ge 1 g with h | h
  · have h7 := ((prove_claim_7 2 g Nat.prime_two).2 h).1
    omega
  · have h7 := (prove_claim_7 2 g Nat.prime_two).1 (by omega : g = 0 ∨ g = 1)
    omega

/-- A positive integer all of whose prime divisors are at most 2 is a power of 2. -/
theorem c1_eq_two_pow_of_prime_dvd_le_two : forall n : Nat, 1 <= n ->
    (forall s : Nat, Nat.Prime s -> s ∣ n -> s <= 2) -> ∃ k : Nat, n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      exact ⟨0, by rw [hn1]; norm_num⟩
    · obtain ⟨s, hs, hsdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hs2 : s = 2 := by
        have h1 := h s hs hsdvd
        have h2 := hs.two_le
        omega
      subst hs2
      obtain ⟨k, hk⟩ := hsdvd
      have hk1 : 1 <= k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, Nat.mul_zero] at hk
          omega
        · exact h0
      have hklt : k < n := by omega
      have hkn : k ∣ n := ⟨2, by rw [hk]; ring⟩
      have hk2 : forall t : Nat, Nat.Prime t -> t ∣ k -> t <= 2 := by
        intro t ht htd
        exact h t ht (dvd_trans htd hkn)
      obtain ⟨j, hj⟩ := ih k hklt hk1 hk2
      exact ⟨j + 1, by rw [hk, hj, pow_succ]; ring⟩

/-- The factorization of a power of 2. -/
theorem c1_fact_two_pow (k : Nat) : (2 ^ k).factorization = Finsupp.single 2 k := by
  rw [Nat.factorization_pow, Nat.Prime.factorization Nat.prime_two, Finsupp.smul_single]
  simp

/-- The factorization of a power of 3. -/
theorem c1_fact_three_pow (k : Nat) : (3 ^ k).factorization = Finsupp.single 3 k := by
  rw [Nat.factorization_pow, Nat.Prime.factorization (by norm_num : Nat.Prime 3),
    Finsupp.smul_single]
  simp

/-- v of 2^d * 3^g is at most 5 + d + g (paper (4.8)). -/
theorem c1_vFun_two_three_le (d g : Nat) : vFun (2 ^ d * 3 ^ g) <= 5 + d + g := by
  have h2 : (2 : Nat) ^ d ≠ 0 := by positivity
  have h3 : (3 : Nat) ^ g ≠ 0 := by positivity
  have hF : (2 ^ d * 3 ^ g).factorization = Finsupp.single 2 d + Finsupp.single 3 g := by
    rw [Nat.factorization_mul h2 h3, c1_fact_two_pow, c1_fact_three_pow]
  set F : Nat →₀ Nat := Finsupp.single 2 d + Finsupp.single 3 g with hFdef
  have hF2 : F 2 = d := by simp [hFdef]
  have hF3 : F 3 = g := by simp [hFdef]
  have hF0 : forall p : Nat, p ≠ 2 -> p ≠ 3 -> F p = 0 := by
    intro p hp2 hp3
    simp [hFdef, Ne.symm hp2, Ne.symm hp3]
  have hsub : F.support ⊆ ({2, 3} : Finset Nat) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    push Not at hcon
    exact (Finsupp.mem_support_iff.mp hp) (hF0 p hcon.1 hcon.2)
  unfold vFun
  rw [hF]
  have hstep1 : (∑ p ∈ F.support, (p + if 1 < F p then F p else 0))
      <= ∑ p ∈ F.support, (p + F p) := by
    apply Finset.sum_le_sum
    intro p hp
    split_ifs with hc <;> omega
  have hstep2 : (∑ p ∈ F.support, (p + F p))
      <= ∑ p ∈ ({2, 3} : Finset Nat), (p + F p) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hps
    have hnn : (0 : Nat) <= F p := by positivity
    omega
  have hval : (∑ p ∈ ({2, 3} : Finset Nat), (p + F p)) = 5 + d + g := by
    rw [Finset.sum_insert (by norm_num : (2 : Nat) ∉ ({3} : Finset Nat)),
      Finset.sum_singleton, hF2, hF3]
    omega
  omega

/-- A positive integer whose prime divisors are all 2 or 3 is 2^d * 3^g. -/
theorem c1_eq_two_pow_mul_three_pow : forall n : Nat, 1 <= n ->
    (forall s : Nat, Nat.Prime s -> s ∣ n -> s = 2 ∨ s = 3) ->
    ∃ d g : Nat, n = 2 ^ d * 3 ^ g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      exact ⟨0, 0, by rw [hn1]; norm_num⟩
    · obtain ⟨s, hs, hsdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hsl : s = 2 ∨ s = 3 := h s hs hsdvd
      rcases hsl with hs2 | hs3
      · subst hs2
        obtain ⟨k, hk⟩ := hsdvd
        have hk1 : 1 <= k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [h0, Nat.mul_zero] at hk
            omega
          · exact h0
        have hklt : k < n := by omega
        have hk2 : forall t : Nat, Nat.Prime t -> t ∣ k -> t = 2 ∨ t = 3 := by
          intro t ht htd
          exact h t ht (dvd_trans htd ⟨2, by rw [hk]; ring⟩)
        obtain ⟨d, g, hdg⟩ := ih k hklt hk1 hk2
        exact ⟨d + 1, g, by rw [hk, hdg, pow_succ]; ring⟩
      · subst hs3
        obtain ⟨k, hk⟩ := hsdvd
        have hk1 : 1 <= k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [h0, Nat.mul_zero] at hk
            omega
          · exact h0
        have hklt : k < n := by omega
        have hk2 : forall t : Nat, Nat.Prime t -> t ∣ k -> t = 2 ∨ t = 3 := by
          intro t ht htd
          exact h t ht (dvd_trans htd ⟨3, by rw [hk]; ring⟩)
        obtain ⟨d, g, hdg⟩ := ih k hklt hk1 hk2
        exact ⟨d, g + 1, by rw [hk, hdg, pow_succ]; ring⟩

/-- 10^m grows past 10*m + 24 once m is at least 4 (for the q = 5 case). -/
theorem c1_ten_pow_big24 : forall m : Nat, 4 <= m -> 10 * m + 24 <= 10 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have h1 : (10 * k + 24) * 10 <= 10 ^ k * 10 := Nat.mul_le_mul_right 10 ih
    omega

/-- For m at least 4, 5 * 2^(10^m - 14) dominates 10^(m+1) (paper (4.10)). -/
theorem c1_five_two_pow_ge (m : Nat) (hm : 4 <= m) :
    10 ^ (m + 1) <= 5 * 2 ^ (10 ^ m - 14) := by
  have h2 := c1_ten_pow_big24 m hm
  have h1 : 10 * (m + 1) <= 10 ^ m - 14 := by omega
  have h3 : 2 ^ (10 * (m + 1)) <= 2 ^ (10 ^ m - 14) :=
    Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ (10 * (m + 1)) = 1024 ^ (m + 1) := by
    rw [Nat.pow_mul]
  have h5 : 10 ^ (m + 1) <= 1024 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) (m + 1)
  have h6 : 10 ^ (m + 1) <= 2 ^ (10 ^ m - 14) := by
    calc 10 ^ (m + 1) <= 1024 ^ (m + 1) := h5
      _ = 2 ^ (10 * (m + 1)) := h4.symm
      _ <= 2 ^ (10 ^ m - 14) := h3
  omega

/-- The factorization of a power of 5. -/
theorem c1_fact_five_pow (k : Nat) : (5 ^ k).factorization = Finsupp.single 5 k := by
  rw [Nat.factorization_pow, Nat.Prime.factorization (by norm_num : Nat.Prime 5),
    Finsupp.smul_single]
  simp

/-- v of 2^a * 3^b * 5^c is at most 10 + a + b + c (paper (4.11)). -/
theorem c1_vFun_two_three_five_le (a b c : Nat) :
    vFun (2 ^ a * 3 ^ b * 5 ^ c) <= 10 + a + b + c := by
  have h2 : (2 : Nat) ^ a ≠ 0 := by positivity
  have h3 : (3 : Nat) ^ b ≠ 0 := by positivity
  have h5 : (5 : Nat) ^ c ≠ 0 := by positivity
  have h23 : (2 ^ a * 3 ^ b) ≠ 0 := by positivity
  have hF : (2 ^ a * 3 ^ b * 5 ^ c).factorization
      = Finsupp.single 2 a + Finsupp.single 3 b + Finsupp.single 5 c := by
    rw [Nat.factorization_mul h23 h5, Nat.factorization_mul h2 h3,
      c1_fact_two_pow, c1_fact_three_pow, c1_fact_five_pow]
  set F : Nat →₀ Nat := Finsupp.single 2 a + Finsupp.single 3 b + Finsupp.single 5 c with hFdef
  have hF2 : F 2 = a := by simp [hFdef]
  have hF3 : F 3 = b := by simp [hFdef]
  have hF5 : F 5 = c := by simp [hFdef]
  have hF0 : forall p : Nat, p ≠ 2 -> p ≠ 3 -> p ≠ 5 -> F p = 0 := by
    intro p hp2 hp3 hp5
    simp [hFdef, Ne.symm hp2, Ne.symm hp3, Ne.symm hp5]
  have hsub : F.support ⊆ ({2, 3, 5} : Finset Nat) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    push Not at hcon
    exact (Finsupp.mem_support_iff.mp hp) (hF0 p hcon.1 hcon.2.1 hcon.2.2)
  unfold vFun
  rw [hF]
  have hstep1 : (∑ p ∈ F.support, (p + if 1 < F p then F p else 0))
      <= ∑ p ∈ F.support, (p + F p) := by
    apply Finset.sum_le_sum
    intro p hp
    split_ifs with hc <;> omega
  have hstep2 : (∑ p ∈ F.support, (p + F p))
      <= ∑ p ∈ ({2, 3, 5} : Finset Nat), (p + F p) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hps
    have hnn : (0 : Nat) <= F p := by positivity
    omega
  have hval : (∑ p ∈ ({2, 3, 5} : Finset Nat), (p + F p)) = 10 + a + b + c := by
    rw [Finset.sum_insert (by norm_num : (2 : Nat) ∉ ({3, 5} : Finset Nat)),
      Finset.sum_insert (by norm_num : (3 : Nat) ∉ ({5} : Finset Nat)), Finset.sum_singleton,
      hF2, hF3, hF5]
    omega
  omega

/-- A positive integer whose prime divisors are all 2, 3 or 5 is 2^a * 3^b * 5^c. -/
theorem c1_eq_two_pow_mul_three_pow_mul_five_pow : forall n : Nat, 1 <= n ->
    (forall s : Nat, Nat.Prime s -> s ∣ n -> s = 2 ∨ s = 3 ∨ s = 5) ->
    ∃ a b c : Nat, n = 2 ^ a * 3 ^ b * 5 ^ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      exact ⟨0, 0, 0, by rw [hn1]; norm_num⟩
    · obtain ⟨s, hs, hsdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hsl : s = 2 ∨ s = 3 ∨ s = 5 := h s hs hsdvd
      rcases hsl with hs2 | hs3 | hs5
      · subst hs2
        obtain ⟨k, hk⟩ := hsdvd
        have hk1 : 1 <= k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [h0, Nat.mul_zero] at hk
            omega
          · exact h0
        have hklt : k < n := by omega
        have hk2 : forall t : Nat, Nat.Prime t -> t ∣ k -> t = 2 ∨ t = 3 ∨ t = 5 := by
          intro t ht htd
          exact h t ht (dvd_trans htd ⟨2, by rw [hk]; ring⟩)
        obtain ⟨a, b, c, habc⟩ := ih k hklt hk1 hk2
        exact ⟨a + 1, b, c, by rw [hk, habc, pow_succ]; ring⟩
      · subst hs3
        obtain ⟨k, hk⟩ := hsdvd
        have hk1 : 1 <= k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [h0, Nat.mul_zero] at hk
            omega
          · exact h0
        have hklt : k < n := by omega
        have hk2 : forall t : Nat, Nat.Prime t -> t ∣ k -> t = 2 ∨ t = 3 ∨ t = 5 := by
          intro t ht htd
          exact h t ht (dvd_trans htd ⟨3, by rw [hk]; ring⟩)
        obtain ⟨a, b, c, habc⟩ := ih k hklt hk1 hk2
        exact ⟨a, b + 1, c, by rw [hk, habc, pow_succ]; ring⟩
      · subst hs5
        obtain ⟨k, hk⟩ := hsdvd
        have hk1 : 1 <= k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [h0, Nat.mul_zero] at hk
            omega
          · exact h0
        have hklt : k < n := by omega
        have hk2 : forall t : Nat, Nat.Prime t -> t ∣ k -> t = 2 ∨ t = 3 ∨ t = 5 := by
          intro t ht htd
          exact h t ht (dvd_trans htd ⟨5, by rw [hk]; ring⟩)
        obtain ⟨a, b, c, habc⟩ := ih k hklt hk1 hk2
        exact ⟨a, b, c + 1, by rw [hk, habc, pow_succ]; ring⟩

/-- 10^m grows past 10*m + 29 once m is at least 4 (for the q = 7 case). -/
theorem c1_ten_pow_big29 : forall m : Nat, 4 <= m -> 10 * m + 29 <= 10 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have h1 : (10 * k + 29) * 10 <= 10 ^ k * 10 := Nat.mul_le_mul_right 10 ih
    omega

/-- For m at least 4, 7 * 2^(10^m - 19) dominates 10^(m+1) (paper (4.13)). -/
theorem c1_seven_two_pow_ge (m : Nat) (hm : 4 <= m) :
    10 ^ (m + 1) <= 7 * 2 ^ (10 ^ m - 19) := by
  have h2 := c1_ten_pow_big29 m hm
  have h1 : 10 * (m + 1) <= 10 ^ m - 19 := by omega
  have h3 : 2 ^ (10 * (m + 1)) <= 2 ^ (10 ^ m - 19) :=
    Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ (10 * (m + 1)) = 1024 ^ (m + 1) := by
    rw [Nat.pow_mul]
  have h5 : 10 ^ (m + 1) <= 1024 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) (m + 1)
  have h6 : 10 ^ (m + 1) <= 2 ^ (10 ^ m - 19) := by
    calc 10 ^ (m + 1) <= 1024 ^ (m + 1) := h5
      _ = 2 ^ (10 * (m + 1)) := h4.symm
      _ <= 2 ^ (10 ^ m - 19) := h3
  omega

/-! ## 2. Section 4.1: the case ell = 1 -/

/-- Section 4.1 reduction, assuming decLen q = 1:
(4.1) m <= L(f) <= m + 1, (4.2) L(q^beta) <= 2, the weakened bound 10^m - 9 <= v(f),
and 3 <= v(q^beta) <= 9.  The sub-cases q = 2, q = 3 and q = 5 are contradictory, so
only q = 7 can survive (which `c1_section4_ell_one_contra` then kills). -/
theorem c1_section4_ell_one (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = 1) :
    (m <= decLen f ∧ decLen f <= m + 1) ∧ decLen (q ^ beta) <= 2 ∧
      (3 <= vFun (q ^ beta) ∧ vFun (q ^ beta) <= 9) ∧
      (10 ^ m - 9 <= vFun f) ∧ (q = 7) := by
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  have hpm : 10 ^ m <= p := by
    have h := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
    simpa using h.1
  have hrevlt : revB 10 p < 10 ^ (m + 1) := c1_revB_lt p m hdec
  have hrevdec : decLen (revB 10 p) = m + 1 :=
    c1_decLen_revB_eq p m hdec hp.two_le hplt hrevlt
  have hf1 : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hqb1 : 1 <= q ^ beta := by
    have h : 0 < q ^ beta := pow_pos (by omega : (0 : Nat) < q) beta
    omega
  have hEq : m + 1 = decLen f + decLen (q ^ beta) -
      (if revB 10 p < 10 ^ (decLen f + decLen (q ^ beta) - 1) then (1 : Nat) else 0) := by
    have h23 := prove_claim_4 f (q ^ beta) hf1 hqb1
    rw [← hrevdec, hfac]
    exact h23.1
  have h13 := c1_claim13 p m f q beta 1 hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq hell (by omega : 1 <= m - 1)
  have hmono : decLen (vFun f) <= decLen f := (prove_claim_8 f hf1).2
  have hLfge : m <= decLen f := le_trans h13.2.2 hmono
  have h14 := c1_claim14 p m f q beta 1 hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq hell
  have hLfle : decLen f <= m + 1 := h14.2.2.2.1
  have hLqb2 : decLen (q ^ beta) <= 2 := by
    by_cases hc : revB 10 p < 10 ^ (decLen f + decLen (q ^ beta) - 1)
    · simp only [hc, ite_true] at hEq
      omega
    · simp only [hc, ite_false] at hEq
      omega
  have hqbchars :=
    (prove_claim_3 (q ^ beta) (decLen (q ^ beta)) hqb1 (c1_decLen_pos _ hqb1)).mp rfl
  have hqb_lt : q ^ beta < 100 := by
    have h2 : 10 ^ decLen (q ^ beta) <= 100 := by
      have h3 : 10 ^ decLen (q ^ beta) <= 10 ^ 2 := Nat.pow_le_pow_right (by norm_num) hLqb2
      simpa using h3
    omega
  have hq_lt : q < 10 := by
    have h := (prove_claim_3 q 1 (by omega) (by norm_num)).mp hell
    simpa using h.2
  have hqcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    have h9 : q <= 9 := by omega
    rcases Nat.lt_or_ge q 4 with h4 | h4
    · have h23 : q = 2 ∨ q = 3 := by omega
      rcases h23 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases Nat.lt_or_ge q 6 with h6 | h6
      · have h45 : q = 4 ∨ q = 5 := by omega
        rcases h45 with h | h
        · rw [h] at hq; exact absurd hq (by norm_num)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases Nat.lt_or_ge q 8 with h8 | h8
        · have h67 : q = 6 ∨ q = 7 := by omega
          rcases h67 with h | h
          · rw [h] at hq; exact absurd hq (by norm_num)
          · exact Or.inr (Or.inr (Or.inr h))
        · have h89 : q = 8 ∨ q = 9 := by omega
          rcases h89 with h | h
          · rw [h] at hq; exact absurd hq (by norm_num)
          · rw [h] at hq; exact absurd hq (by norm_num)
  have hfdvd : f ∣ revB 10 p := ⟨q ^ beta, hfac⟩
  have hq2_false : q = 2 -> False := by
    intro hq2eq
    have hf_eq : f = 1 := by
      rcases Nat.lt_or_ge 1 f with hflt | hfle
      · exfalso
        obtain ⟨s, hs, hsdvd⟩ := Nat.exists_prime_and_dvd (by omega : f ≠ 1)
        have hsle : s <= 2 := by
          have h1 := hmaxq s hs (dvd_trans hsdvd hfdvd)
          omega
        have hs2 : s = 2 := by
          have h2 := hs.two_le
          omega
        subst hs2
        obtain ⟨f', hf'⟩ := hsdvd
        apply hmaxdvd
        refine ⟨f', ?_⟩
        rw [hfac, hq2eq, hf', pow_succ]
        ring
      · omega
    have hrev_eq : revB 10 p = 2 ^ beta := by
      rw [hfac, hq2eq, hf_eq, Nat.one_mul]
    have hrev_lt : revB 10 p < 100 := by
      rw [hrev_eq, ← hq2eq]
      exact hqb_lt
    have hrev_ge : 10 ^ 4 <= revB 10 p := by
      have hchars := (prove_claim_3 (revB 10 p) (m + 1) (by omega) (by omega)).mp hrevdec
      have h1 : 10 ^ m <= revB 10 p := by simpa using hchars.1
      have hpow : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
      omega
    omega
  have hv_bounds : q ≠ 2 -> (3 <= vFun (q ^ beta) ∧ vFun (q ^ beta) <= 9) := by
    intro hne
    rcases hqcases with h2 | h3 | h5 | h7
    · exact absurd h2 hne
    · subst h3
      have hv3 := c1_vFun_prime_pow 3 beta (by norm_num) hb1
      have hb4 : beta <= 4 := by
        by_contra hcon
        push Not at hcon
        have hp5 : 3 ^ 5 <= 3 ^ beta :=
          Nat.pow_le_pow_right (by norm_num) (by omega : 5 <= beta)
        norm_num at hp5
        omega
      constructor <;> (rw [hv3]; split_ifs <;> omega)
    · subst h5
      have hv5 := c1_vFun_prime_pow 5 beta (by norm_num) hb1
      have hb2 : beta <= 2 := by
        by_contra hcon
        push Not at hcon
        have hp3 : 5 ^ 3 <= 5 ^ beta :=
          Nat.pow_le_pow_right (by norm_num) (by omega : 3 <= beta)
        norm_num at hp3
        omega
      constructor <;> (rw [hv5]; split_ifs <;> omega)
    · subst h7
      have hv7 := c1_vFun_prime_pow 7 beta (by norm_num) hb1
      have hb2 : beta <= 2 := by
        by_contra hcon
        push Not at hcon
        have hp3 : 7 ^ 3 <= 7 ^ beta :=
          Nat.pow_le_pow_right (by norm_num) (by omega : 3 <= beta)
        norm_num at hp3
        omega
      constructor <;> (rw [hv7]; split_ifs <;> omega)
  have hqne2 : q ≠ 2 := by
    rintro rfl
    exact hq2_false rfl
  have hvb := hv_bounds hqne2
  have h11 := prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have hvf_low : 10 ^ m - 9 <= vFun f := by
    have h1 := h11.1
    have h2 := hvb.2
    omega
  have hq3_false : q = 3 -> False := by
    intro hq3eq
    have h3f : ¬ 3 ∣ f := by
      intro hd3
      obtain ⟨f', hf'⟩ := hd3
      apply hmaxdvd
      refine ⟨f', ?_⟩
      rw [hfac, hq3eq, hf', pow_succ]
      ring
    have hprime_le : forall s : Nat, Nat.Prime s -> s ∣ f -> s <= 2 := by
      intro s hs hsdf
      have hsle : s <= 3 := by
        have h1 := hmaxq s hs (dvd_trans hsdf hfdvd)
        omega
      have hs2 : 2 <= s := hs.two_le
      have hs23 : s = 2 ∨ s = 3 := by omega
      rcases hs23 with h | h
      · omega
      · exact absurd (h ▸ hsdf) h3f
    obtain ⟨g, hg⟩ := c1_eq_two_pow_of_prime_dvd_le_two f hf1 hprime_le
    have hvf_le : vFun f <= 2 + g := by
      rw [hg]
      exact c1_vFun_two_pow_le g
    have hg_ge : 10 ^ m - 11 <= g := by omega
    have hqpow : revB 10 p = 2 ^ g * 3 ^ beta := by
      rw [hfac, hq3eq, hg]
    have h3b : 3 <= 3 ^ beta := by
      have h := Nat.pow_le_pow_right (by norm_num : 1 <= 3) hb1
      simpa using h
    have hbig : 10 ^ (m + 1) <= revB 10 p := by
      have h1 : 10 ^ (m + 1) <= 3 * 2 ^ (10 ^ m - 11) := c1_two_pow_sq_ge m hm4
      have h2 : 2 ^ (10 ^ m - 11) <= 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg_ge
      have h3 : 3 * 2 ^ (10 ^ m - 11) <= 3 * 2 ^ g := Nat.mul_le_mul_left 3 h2
      have h4 : 3 * 2 ^ g <= 2 ^ g * 3 ^ beta := by
        rw [Nat.mul_comm 3 (2 ^ g)]
        exact Nat.mul_le_mul_left (2 ^ g) h3b
      have h5 : 10 ^ (m + 1) <= 2 ^ g * 3 ^ beta := le_trans (le_trans h1 h3) h4
      exact hqpow.symm ▸ h5
    omega
  have hq5_false : q = 5 -> False := by
    intro hq5eq
    have h5f : ¬ 5 ∣ f := by
      intro hd5
      obtain ⟨f', hf'⟩ := hd5
      apply hmaxdvd
      refine ⟨f', ?_⟩
      rw [hfac, hq5eq, hf', pow_succ]
      ring
    have hprime_le : forall s : Nat, Nat.Prime s -> s ∣ f -> s = 2 ∨ s = 3 := by
      intro s hs hsdf
      have hsle : s <= 5 := by
        have h1 := hmaxq s hs (dvd_trans hsdf hfdvd)
        omega
      have hsne : s ≠ 5 := by
        intro h
        exact h5f (h ▸ hsdf)
      have hs2 : 2 <= s := hs.two_le
      have hs2345 : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs2345 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hs; exact absurd hs (by norm_num)
      · exact absurd h hsne
    obtain ⟨d, g, hdg⟩ := c1_eq_two_pow_mul_three_pow f hf1 hprime_le
    have hvf_le : vFun f <= 5 + d + g := by
      rw [hdg]
      exact c1_vFun_two_three_le d g
    have hdg_ge : 10 ^ m - 14 <= d + g := by omega
    have h5b : 5 <= 5 ^ beta := by
      have h := Nat.pow_le_pow_right (by norm_num : 1 <= 5) hb1
      simpa using h
    have hstep1 : 2 ^ (d + g) <= f := by
      rw [hdg, Nat.pow_add]
      exact Nat.mul_le_mul_left (2 ^ d) (Nat.pow_le_pow_left (by norm_num : (2 : Nat) <= 3) g)
    have hbig : 10 ^ (m + 1) <= revB 10 p := by
      have h1 : 10 ^ (m + 1) <= 5 * 2 ^ (10 ^ m - 14) := c1_five_two_pow_ge m hm4
      have h2 : 2 ^ (10 ^ m - 14) <= 2 ^ (d + g) := Nat.pow_le_pow_right (by norm_num) hdg_ge
      have h3 : 5 * 2 ^ (10 ^ m - 14) <= 5 * 2 ^ (d + g) := Nat.mul_le_mul_left 5 h2
      have h4 : 5 * 2 ^ (d + g) <= revB 10 p := by
        rw [hfac, hq5eq]
        calc 5 * 2 ^ (d + g) = 2 ^ (d + g) * 5 := by ring
          _ <= f * 5 ^ beta := Nat.mul_le_mul hstep1 h5b
      exact le_trans h1 (le_trans h3 h4)
    omega
  have hq7 : q = 7 := by
    rcases hqcases with h2 | h3 | h5 | h7
    · exact absurd h2 hqne2
    · exact absurd h3 hq3_false
    · exact absurd h5 hq5_false
    · exact h7
  exact ⟨⟨hLfge, hLfle⟩, hLqb2, hvb, hvf_low, hq7⟩

/-- Section 4.1 is contradictory: the only surviving sub-case q = 7 also fails
(paper (4.11)-(4.13)), so the whole case ell = 1 is impossible. -/
theorem c1_section4_ell_one_contra (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = 1) : False := by
  have hmain := c1_section4_ell_one p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd
    hmaxdvd hmaxq hell
  obtain ⟨⟨hLfge, hLfle⟩, hLqb2, hvb, hvf_low, hq7⟩ := hmain
  have hrevlt : revB 10 p < 10 ^ (m + 1) := c1_revB_lt p m hdec
  have hf1 : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hfdvd : f ∣ revB 10 p := ⟨q ^ beta, hfac⟩
  have h7f : ¬ 7 ∣ f := by
    intro hd7
    obtain ⟨f', hf'⟩ := hd7
    apply hmaxdvd
    refine ⟨f', ?_⟩
    rw [hfac, hq7, hf', pow_succ]
    ring
  have hprime_le : forall s : Nat, Nat.Prime s -> s ∣ f -> s = 2 ∨ s = 3 ∨ s = 5 := by
    intro s hs hsdf
    have hsle : s <= 7 := by
      have h1 := hmaxq s hs (dvd_trans hsdf hfdvd)
      omega
    have hsne : s ≠ 7 := by
      intro h
      exact h7f (h ▸ hsdf)
    have hs2 : 2 <= s := hs.two_le
    have hs234567 : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
    rcases hs234567 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [h] at hs; exact absurd hs (by norm_num)
    · exact Or.inr (Or.inr h)
    · rw [h] at hs; exact absurd hs (by norm_num)
    · exact absurd h hsne
  obtain ⟨a, b, c, habc⟩ := c1_eq_two_pow_mul_three_pow_mul_five_pow f hf1 hprime_le
  have hvf_le : vFun f <= 10 + a + b + c := by
    rw [habc]
    exact c1_vFun_two_three_five_le a b c
  have habc_ge : 10 ^ m - 19 <= a + b + c := by omega
  have h7b : 7 <= 7 ^ beta := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 <= 7) hb1
    simpa using h
  have hstep1 : 2 ^ (a + b + c) <= 2 ^ a * 3 ^ b * 5 ^ c := by
    have h3b : 2 ^ b <= 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
    have h5c : 2 ^ c <= 5 ^ c := Nat.pow_le_pow_left (by norm_num) c
    have e1 : (2 : Nat) ^ (a + b + c) = 2 ^ a * 2 ^ b * 2 ^ c := by
      rw [Nat.pow_add, Nat.pow_add]
    rw [e1]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ a) h3b) h5c
  have hbig : 10 ^ (m + 1) <= revB 10 p := by
    have h1 : 10 ^ (m + 1) <= 7 * 2 ^ (10 ^ m - 19) := c1_seven_two_pow_ge m hm4
    have h2 : 2 ^ (10 ^ m - 19) <= 2 ^ (a + b + c) := Nat.pow_le_pow_right (by norm_num) habc_ge
    have h3 : 7 * 2 ^ (10 ^ m - 19) <= 7 * 2 ^ (a + b + c) := Nat.mul_le_mul_left 7 h2
    have h4 : 7 * 2 ^ (a + b + c) <= revB 10 p := by
      rw [hfac, hq7, habc]
      calc 7 * 2 ^ (a + b + c) = 2 ^ (a + b + c) * 7 := by ring
        _ <= (2 ^ a * 3 ^ b * 5 ^ c) * 7 ^ beta := Nat.mul_le_mul hstep1 h7b
    exact le_trans h1 (le_trans h3 h4)
  omega

/-! ## 3. Section 4.2: the case ell = 2 -/

/-- Section 4.2 reduction, assuming `decLen q = 2` (paper (4.14)-(4.17)):
(4.14) `L(f) = L(v(f)) = m`, (4.15) `beta = 1`, then `11 <= q <= 97`,
`r(p) = f q` with `11 f <= r(p) < 10^(m+1)`, `p = v(f) + q <= f + 97`, and the
paper's numerical conclusion `11 p < 10^(m+1) + 1067` (which yields `p < 10^m`). -/
theorem c1_section4_ell_two (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = 2) :
    decLen f = m ∧ decLen (vFun f) = m ∧ beta = 1 ∧
      11 <= q ∧ q <= 97 ∧ revB 10 p = f * q ∧
      11 * f <= revB 10 p ∧ p = vFun f + q ∧ p <= f + 97 ∧
      11 * p < 10 ^ (m + 1) + 1067 := by
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  have hf1 : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hpm : 10 ^ m <= p := by
    have h := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
    simpa using h.1
  have hrevlt : revB 10 p < 10 ^ (m + 1) := c1_revB_lt p m hdec
  have h14 := c1_claim14 p m f q beta 2 hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq hell
  have h13 := c1_claim13 p m f q beta 2 hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq hell (by omega : 2 <= m - 1)
  have hLvge : m <= decLen (vFun f) := h13.2.2
  have hmono : decLen (vFun f) <= decLen f := (prove_claim_8 f hf1).2
  have hvle : vFun f <= f := (prove_claim_8 f hf1).1
  have hLfle : decLen f <= m := by
    have hv5 : decLen f <= m + 2 - 2 := h14.2.2.2.2.1
    omega
  have hLfge : m <= decLen f := le_trans hLvge hmono
  have hLf : decLen f = m := by omega
  have hLv : decLen (vFun f) = m := by omega
  have hvi : decLen f <= m + 1 - beta * (2 - 1) := h14.2.2.2.2.2.1
  have hbeta1 : beta = 1 := by
    have h2 : beta * (2 - 1) = beta := by
      rw [show (2 : Nat) - 1 = 1 by norm_num, Nat.mul_one]
    rw [h2] at hvi
    omega
  have hfac' : revB 10 p = f * q := by
    rw [hfac, hbeta1, pow_one]
  have hqchars := (prove_claim_3 q 2 (by omega) (by omega)).mp hell
  have hq10 : 10 <= q := by simpa using hqchars.1
  have hq100 : q < 100 := by simpa using hqchars.2
  have hq11 : 11 <= q := by
    rcases Nat.lt_or_ge q 11 with h | h
    · have hqeq : q = 10 := by omega
      rw [hqeq] at hq
      exact absurd hq (by norm_num)
    · exact h
  have hq97 : q <= 97 := by
    rcases Nat.lt_or_ge q 98 with h | h
    · omega
    · have hqeq : q = 98 ∨ q = 99 := by omega
      rcases hqeq with h' | h'
      · rw [h'] at hq
        exact absurd hq (by norm_num)
      · rw [h'] at hq
        exact absurd hq (by norm_num)
  have h11f : 11 * f <= revB 10 p := by
    calc 11 * f <= q * f := Nat.mul_le_mul_right f hq11
      _ = f * q := Nat.mul_comm q f
      _ = revB 10 p := hfac'.symm
  have h11 := prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq
  have hvfeq : vFun f = p - q := by
    have h := h11.2.1
    rw [hbeta1] at h
    simpa using h
  have hqp : q <= p := by
    have hpow : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
    have hp4 : 10000 <= p := by omega
    omega
  have hp_eq : p = vFun f + q := by omega
  have hpvf : p <= f + 97 := by omega
  have h11p : 11 * p < 10 ^ (m + 1) + 1067 := by
    have h1 : 11 * p <= 11 * (f + 97) := Nat.mul_le_mul_left 11 hpvf
    have h2 : 11 * (f + 97) = 11 * f + 1067 := by ring
    have h3 : 11 * f + 1067 <= revB 10 p + 1067 := Nat.add_le_add_right h11f 1067
    have h4 : revB 10 p + 1067 < 10 ^ (m + 1) + 1067 := Nat.add_lt_add_right hrevlt 1067
    omega
  exact ⟨hLf, hLv, hbeta1, hq11, hq97, hfac', h11f, hp_eq, hpvf, h11p⟩

/-- Section 4.2 is contradictory (paper (4.14)-(4.17)): (4.16) plus `p = v(f) + q` force
`11 p < 10^(m+1) + 1067 <= 11 * 10^m`, i.e. `p < 10^m`, against `10^m <= p`. -/
theorem c1_section4_ell_two_contra (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = 2) : False := by
  have hmain := c1_section4_ell_two p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd
    hmaxdvd hmaxq hell
  obtain ⟨hLf, hLv, hbeta1, hq11, hq97, hfac', h11f, hp_eq, hpvf, h11p⟩ := hmain
  have hp2 : 2 <= p := hp.two_le
  have hpm : 10 ^ m <= p := by
    have h := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
    simpa using h.1
  have hsum : 10 ^ (m + 1) + 1067 <= 11 * 10 ^ m := by
    have hpow : 10 ^ (m + 1) = 10 ^ m * 10 := by rw [pow_succ]
    have hbig : 1067 <= 10 ^ m := by
      have h : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
      omega
    omega
  have hlt : 11 * p < 11 * 10 ^ m := lt_of_lt_of_le h11p hsum
  have hpltm : p < 10 ^ m := by
    by_contra hcon
    push Not at hcon
    have hge : 11 * 10 ^ m <= 11 * p := Nat.mul_le_mul_left 11 (by omega)
    omega
  omega

/-! ## 4. Section 4.3: the case 3 <= ell <= m - 1 -/

/-- Section 4.3 (paper (4.18)): with `3 <= ell <= m - 1`, Lemmas 3.3 (i) and 3.4 (vii)
give `m <= L(p - q - beta) <= m + 2 - ell`, hence `ell <= 2`, contradiction. -/
theorem c1_section4_ell_mid_contra (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hge3 : 3 <= decLen q) (hle : decLen q <= m - 1) : False := by
  have h13 := c1_claim13 p m f q beta (decLen q) hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd
    hmaxdvd hmaxq rfl hle
  have h14 := c1_claim14 p m f q beta (decLen q) hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd
    hmaxdvd hmaxq rfl
  have hge : m <= decLen (p - q - beta) := h13.1
  have hle2 : decLen (p - q - beta) <= m + 2 - decLen q := h14.2.2.2.2.2.2
  omega

/-! ## 5. Section 4.4: the case ell = m -/

/-- L 2 = 1, so q = 2 is incompatible with decLen q = m >= 4. -/
theorem c1_decLen_two : decLen 2 = 1 := by
  unfold decLen
  rw [Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)]
  rfl

/-- 10^m is even for m >= 1. -/
theorem c1_ten_pow_even (m : Nat) (hm : 1 <= m) : Even (10 ^ m) := by
  have h1 : 10 ^ m = 10 ^ (m - 1) * 10 := by
    rw [<- Nat.pow_succ]
    congr 1
    omega
  refine ⟨5 * 10 ^ (m - 1), ?_⟩
  rw [h1]
  ring

/-- 9 divides 10^m - 1 for m >= 1. -/
theorem c1_nine_dvd_ten_pow_sub_one : forall m : Nat, 1 <= m -> 9 ∣ 10 ^ m - 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk1 : 1 <= 10 ^ k := by
      have hp0 := pow_pos (by norm_num : (0 : Nat) < 10) k
      omega
    have h : 10 ^ (k + 1) - 1 = 10 * (10 ^ k - 1) + 9 := by
      rw [pow_succ]
      omega
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih 10) (by norm_num)

/-- 10^m - 1 is never prime for m >= 4 (9 divides it). -/
theorem c1_prime_ten_pow_sub_one_false (m q : Nat) (hm4 : 4 <= m) (hq : Nat.Prime q)
    (hqeq : q = 10 ^ m - 1) : False := by
  have h9 : 9 ∣ q := by
    rw [hqeq]
    exact c1_nine_dvd_ten_pow_sub_one m (by omega)
  have h3 : 3 ∣ q := dvd_trans (by norm_num : (3 : Nat) ∣ 9) h9
  have hbig : 3 < q := by
    rw [hqeq]
    have h4 : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
    omega
  rcases hq.eq_one_or_self_of_dvd 3 h3 with h | h
  · omega
  · omega

/-- The difference of two odd numbers is even. -/
theorem c1_even_sub_of_odd (a b : Nat) (ha : Odd a) (hb : Odd b) : Even (a - b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  rw [hx, hy]
  rcases le_total y x with h | h
  · have hsub : 2 * x + 1 - (2 * y + 1) = x - y + (x - y) := by omega
    rw [hsub]
    exact ⟨x - y, rfl⟩
  · have hsub : 2 * x + 1 - (2 * y + 1) = 0 := by omega
    rw [hsub]
    exact ⟨0, by norm_num⟩

/-! ### 5.1 Digits and reversal of 10^m + c (1 <= c <= 9) -/

/-- Decimal digits (least significant first) of 10^k are k zeros and a one. -/
theorem c1_digits_ten_pow (k : Nat) : Nat.digits 10 (10 ^ k) = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 0 < 10 ^ (k + 1) := by positivity
    rw [Nat.digits_def' (by norm_num : 1 < 10) hpos]
    have hmod : 10 ^ (k + 1) % 10 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨10 ^ k, by rw [pow_succ, Nat.mul_comm]⟩
    have hdiv : 10 ^ (k + 1) / 10 = 10 ^ k := by
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_div_right (10 ^ k) (by norm_num)
    rw [hmod, hdiv, ih, List.replicate_succ, List.cons_append]

/-- Decimal digits (least significant first) of 10^m + c, 1 <= c <= 9, m >= 1. -/
theorem c1_digits_ten_pow_add (m c : Nat) (hm : 1 <= m) (hc : 1 <= c) (hc9 : c <= 9) :
    Nat.digits 10 (10 ^ m + c) = c :: (List.replicate (m - 1) 0 ++ [1]) := by
  have hsplit : 10 ^ m + c = c + 10 * 10 ^ (m - 1) := by
    have h1 : 10 ^ m = 10 ^ (m - 1) * 10 := by
      rw [<- Nat.pow_succ]
      congr 1
      omega
    rw [h1]
    ring
  rw [hsplit, Nat.digits_add 10 (by norm_num) c (10 ^ (m - 1)) (by omega) (Or.inl (by omega)),
    c1_digits_ten_pow (m - 1)]

/-- Nat.ofDigits 10 of k zeros followed by c is c * 10^k. -/
theorem c1_ofDigits_zeros_last (k c : Nat) :
    Nat.ofDigits 10 (List.replicate k 0 ++ [c]) = c * 10 ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, pow_succ]
    ring

/-- Reversing the digits of 10^m + c gives c * 10^m + 1 (1 <= c <= 9, m >= 1). -/
theorem c1_revB_ten_pow_add (m c : Nat) (hm : 1 <= m) (hc : 1 <= c) (hc9 : c <= 9) :
    revB 10 (10 ^ m + c) = c * 10 ^ m + 1 := by
  unfold revB
  rw [c1_digits_ten_pow_add m c hm hc hc9, List.reverse_cons, List.reverse_append,
    List.reverse_replicate, List.reverse_singleton, List.singleton_append, List.cons_append,
    Nat.ofDigits_cons, c1_ofDigits_zeros_last (m - 1) c]
  have h1 : 10 ^ m = 10 ^ (m - 1) * 10 := by
    rw [<- Nat.pow_succ]
    congr 1
    omega
  rw [h1]
  ring

/-! ### 5.2 Values of v on small arguments -/

/-- v 4 = 4. -/
theorem c1_vFun_four : vFun 4 = 4 := by
  have h : (4 : Nat) = 2 ^ 2 := by norm_num
  rw [h, c1_vFun_prime_pow 2 2 Nat.prime_two (by norm_num)]
  norm_num

/-- v 6 = 5. -/
theorem c1_vFun_six : vFun 6 = 5 := by
  have hcop : Nat.Coprime 2 3 := by decide
  have h6 : (6 : Nat) = 2 * 3 := by norm_num
  rw [h6, vFun_mul_coprime 2 3 hcop, c1_vFun_prime 2 Nat.prime_two,
    c1_vFun_prime 3 (by norm_num : Nat.Prime 3)]

/-- v 8 = 5. -/
theorem c1_vFun_eight : vFun 8 = 5 := by
  have h : (8 : Nat) = 2 ^ 3 := by norm_num
  rw [h, c1_vFun_prime_pow 2 3 Nat.prime_two (by norm_num)]
  norm_num

/-- v 9 = 5. -/
theorem c1_vFun_nine : vFun 9 = 5 := by
  have h : (9 : Nat) = 3 ^ 2 := by norm_num
  rw [h, c1_vFun_prime_pow 3 2 (by norm_num : Nat.Prime 3) (by norm_num)]
  norm_num

/-- v 10 = 7. -/
theorem c1_vFun_ten : vFun 10 = 7 := by
  have hcop : Nat.Coprime 2 5 := by decide
  have h10 : (10 : Nat) = 2 * 5 := by norm_num
  rw [h10, vFun_mul_coprime 2 5 hcop, c1_vFun_prime 2 Nat.prime_two,
    c1_vFun_prime 5 (by norm_num : Nat.Prime 5)]

/-- v 12 = 7. -/
theorem c1_vFun_twelve : vFun 12 = 7 := by
  have hcop : Nat.Coprime 4 3 := by decide
  have h12 : (12 : Nat) = 4 * 3 := by norm_num
  rw [h12, vFun_mul_coprime 4 3 hcop, c1_vFun_four,
    c1_vFun_prime 3 (by norm_num : Nat.Prime 3)]

/-- v 14 = 9. -/
theorem c1_vFun_fourteen : vFun 14 = 9 := by
  have hcop : Nat.Coprime 2 7 := by decide
  have h14 : (14 : Nat) = 2 * 7 := by norm_num
  rw [h14, vFun_mul_coprime 2 7 hcop, c1_vFun_prime 2 Nat.prime_two,
    c1_vFun_prime 7 (by norm_num : Nat.Prime 7)]

/-! ### 5.3 Section 4.4 reduction -/

/-- Section 4.4 reduction (paper (4.19), (4.20) and the following paragraph), assuming
decLen q = m: Lemma 3.4 (v) gives L(f) <= 2, Lemma 3.4 (vi) gives beta = 1, hence
r(p) = f q, q is an odd prime, 2 <= f, and Lemma 3.1 (i) gives v(f) = p - q, an even
number (p and q are odd). -/
theorem c1_section4_ell_m_pre (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m) :
    (decLen f = 1 ∨ decLen f = 2) ∧ beta = 1 ∧ revB 10 p = f * q ∧
      2 <= f ∧ 3 <= q ∧ vFun f = p - q ∧ Odd p ∧ Odd q := by
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  have hpm : 10 ^ m <= p := by
    have h := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
    simpa using h.1
  have h14 := c1_claim14 p m f q beta m hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq hell
  have hLfle : decLen f <= 2 := by
    have h := h14.2.2.2.2.1
    omega
  have hf1 : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hLfpos : 1 <= decLen f := c1_decLen_pos f hf1
  have hLf12 : decLen f = 1 ∨ decLen f = 2 := by omega
  have hbetal : beta * (m - 1) <= m := by
    have h := h14.2.2.2.2.2.1
    omega
  have hbeta1 : beta = 1 := by
    rcases Nat.lt_or_ge beta 2 with h | h
    · omega
    · have h2 : 2 * (m - 1) <= beta * (m - 1) := Nat.mul_le_mul_right (m - 1) h
      omega
  have hfac' : revB 10 p = f * q := by
    rw [hfac, hbeta1, pow_one]
  have hf2 : 2 <= f := by
    rcases Nat.lt_or_ge f 2 with h | h
    · have hf1' : f = 1 := by omega
      rw [hf1', Nat.one_mul] at hfac'
      exact absurd (hfac' ▸ hq) hcomp
    · exact h
  have hqne2 : q ≠ 2 := by
    intro h
    rw [h, c1_decLen_two] at hell
    omega
  have hq3 : 3 <= q := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd h hqne2
    · obtain ⟨k, hk⟩ := h
      omega
  have h11 := prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq
  have hvfeq : vFun f = p - q := by
    have h := h11.2.1
    rw [hbeta1] at h
    simpa using h
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · rw [h] at hpm
      have h4 : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
      omega
    · exact h
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd h hqne2
    · exact h
  exact ⟨hLf12, hbeta1, hfac', hf2, hq3, hvfeq, hpodd, hqodd⟩

/-- In the case L(f) = 1 of Section 4.4 (f in {2,4} by (4.21), (4.22)): f = 2 forces
q = 10^m - 1, f = 4 forces p in {10^m + 1, 10^m + 3}; both impossible, the first because
9 divides q, the second because 10^m + 1 is a palindrome and 10^m + 3 again forces
q = 10^m - 1.  The paper uses (3.1) p >= 10^m + 3 here; the same conclusion follows from
10^m <= p alone. -/
theorem c1_section4_ell_m_Lf_one_contra (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m) (hLf : decLen f = 1) : False := by
  obtain ⟨-, -, -, hf2, hq3, hvfeq, hpodd, hqodd⟩ :=
    c1_section4_ell_m_pre p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
      hmaxq hell
  have hp2 : 2 <= p := hp.two_le
  have hveven : Even (vFun f) := by
    rw [hvfeq]
    exact c1_even_sub_of_odd p q hpodd hqodd
  have hpm : 10 ^ m <= p := by
    have h := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
    simpa using h.1
  have hqlt : q < 10 ^ m := by
    have h := (prove_claim_3 q m (by omega) (by omega)).mp hell
    simpa using h.2
  have hteneven : Even (10 ^ m) := c1_ten_pow_even m (by omega)
  have hf10 : f < 10 := by
    have h := (prove_claim_3 f 1 (by omega) (by norm_num)).mp hLf
    simpa using h.2
  have hcases : f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- f = 2 (paper (4.21))
    have hv2 : vFun 2 = 2 := c1_vFun_prime 2 Nat.prime_two
    rw [hv2] at hvfeq
    have hp_le : p <= 10 ^ m + 1 := by
      rcases le_total q p with h | h
      · have hp_eq : p = 2 + q := (Nat.sub_eq_iff_eq_add h).mp hvfeq.symm
        omega
      · omega
    have hpeq : p = 10 ^ m + 1 := by
      obtain ⟨r, hr⟩ := hpodd
      obtain ⟨s, hs⟩ := hteneven
      omega
    have hqeq : q = 10 ^ m - 1 := by omega
    exact c1_prime_ten_pow_sub_one_false m q hm4 hq hqeq
  · -- f = 3: v(f) = 3 is odd
    have hv3 : vFun 3 = 3 := c1_vFun_prime 3 (by norm_num : Nat.Prime 3)
    rw [hv3] at hveven
    obtain ⟨r, hr⟩ := hveven
    omega
  · -- f = 4 (paper (4.22))
    have hv4 : vFun 4 = 4 := c1_vFun_four
    rw [hv4] at hvfeq
    have hp_le : p <= 10 ^ m + 4 := by
      rcases le_total q p with h | h
      · have hp_eq : p = 4 + q := (Nat.sub_eq_iff_eq_add h).mp hvfeq.symm
        omega
      · omega
    have hp_cases : p = 10 ^ m + 1 ∨ p = 10 ^ m + 3 := by
      obtain ⟨r, hr⟩ := hpodd
      obtain ⟨s, hs⟩ := hteneven
      omega
    rcases hp_cases with h1 | h3
    · have hrev : revB 10 (10 ^ m + 1) = 10 ^ m + 1 := by
        rw [c1_revB_ten_pow_add m 1 (by omega) (by norm_num) (by norm_num)]
        ring
      rw [h1] at hplt
      rw [hrev] at hplt
      omega
    · have hqeq : q = 10 ^ m - 1 := by omega
      exact c1_prime_ten_pow_sub_one_false m q hm4 hq hqeq
  · -- f = 5: v(f) = 5 is odd
    have hv5 : vFun 5 = 5 := c1_vFun_prime 5 (by norm_num : Nat.Prime 5)
    rw [hv5] at hveven
    obtain ⟨r, hr⟩ := hveven
    omega
  · -- f = 6: v(f) = 5 is odd
    rw [c1_vFun_six] at hveven
    obtain ⟨r, hr⟩ := hveven
    omega
  · -- f = 7: v(f) = 7 is odd
    have hv7 : vFun 7 = 7 := c1_vFun_prime 7 (by norm_num : Nat.Prime 7)
    rw [hv7] at hveven
    obtain ⟨r, hr⟩ := hveven
    omega
  · -- f = 8: with the paper's v, v(8) = 2 + 3 = 5 is odd
    rw [c1_vFun_eight] at hveven
    obtain ⟨r, hr⟩ := hveven
    omega
  · -- f = 9: v(9) = 3 + 2 = 5 is odd
    rw [c1_vFun_nine] at hveven
    obtain ⟨r, hr⟩ := hveven
    omega

/-- In the case L(f) = 2 of Section 4.4 (paper (4.23)-(4.26)): v(f) even and
10 <= f <= 99 force 15 <= f, while v(f) <= f <= 99, hence q = p - v(f) >= 10^m - 99 and
r(p) = f q >= 15 (10^m - 99) >= 10^(m+1), against L(r(p)) = m + 1.  The paper's table of
33 values is not needed: the crude bound v(f) <= f suffices. -/
theorem c1_section4_ell_m_Lf_two_contra (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m) (hLf : decLen f = 2) : False := by
  obtain ⟨-, hbeta1, hfac', hf2, hq3, hvfeq, hpodd, hqodd⟩ :=
    c1_section4_ell_m_pre p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
      hmaxq hell
  have hp2 : 2 <= p := hp.two_le
  have hveven : Even (vFun f) := by
    rw [hvfeq]
    exact c1_even_sub_of_odd p q hpodd hqodd
  have hpm : 10 ^ m <= p := by
    have h := (prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
    simpa using h.1
  have hchars := (prove_claim_3 f 2 (by omega) (by norm_num)).mp hLf
  have hf10 : 10 <= f := by
    have h := hchars.1
    simpa using h
  have hf99 : f <= 99 := by
    have h := hchars.2
    omega
  have hf15 : 15 <= f := by
    rcases Nat.lt_or_ge f 15 with h | h
    · exfalso
      have hcases : f = 10 ∨ f = 11 ∨ f = 12 ∨ f = 13 ∨ f = 14 := by omega
      rcases hcases with h10 | h11 | h12 | h13 | h14
      · rw [h10, c1_vFun_ten] at hveven
        obtain ⟨r, hr⟩ := hveven
        omega
      · rw [h11] at hveven
        rw [c1_vFun_prime 11 (by norm_num : Nat.Prime 11)] at hveven
        obtain ⟨r, hr⟩ := hveven
        omega
      · rw [h12, c1_vFun_twelve] at hveven
        obtain ⟨r, hr⟩ := hveven
        omega
      · rw [h13] at hveven
        rw [c1_vFun_prime 13 (by norm_num : Nat.Prime 13)] at hveven
        obtain ⟨r, hr⟩ := hveven
        omega
      · rw [h14, c1_vFun_fourteen] at hveven
        obtain ⟨r, hr⟩ := hveven
        omega
    · exact h
  have hvfle : vFun f <= f := (prove_claim_8 f (by omega)).1
  have hvf99 : vFun f <= 99 := by omega
  have hqge : 10 ^ m - 99 <= q := by
    rcases le_total q p with h | h
    · have hp_eq : p = vFun f + q := (Nat.sub_eq_iff_eq_add h).mp hvfeq.symm
      omega
    · omega
  have hbig : 10 ^ (m + 1) <= revB 10 p := by
    rw [hfac']
    have h1 : 15 * (10 ^ m - 99) <= f * q := Nat.mul_le_mul hf15 hqge
    have h2 : 10 ^ (m + 1) <= 15 * (10 ^ m - 99) := by
      have hpow : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [pow_succ, Nat.mul_comm]
      have h4 : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
      omega
    exact le_trans h2 h1
  have hlt := c1_revB_lt p m hdec
  omega

/-- Section 4.4 is contradictory (the paper: this case ell = m is also impossible). -/
theorem c1_section4_ell_m_contra (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m) : False := by
  have hpre := c1_section4_ell_m_pre p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd
    hmaxdvd hmaxq hell
  rcases hpre.1 with h1 | h2
  · exact c1_section4_ell_m_Lf_one_contra p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
      hdvd hmaxdvd hmaxq hell h1
  · exact c1_section4_ell_m_Lf_two_contra p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
      hdvd hmaxdvd hmaxq hell h2

/-! ## 5. Section 5: the case `ell = m + 1` -/

/-- Truncated subtraction against a modulus: for `b <= a` and `b <= 10`, the residue of `a - b`
modulo ten is that of `a % 10 + 10 - b`.  This is the arithmetic content of (5.10)/(5.12):
`q = p - v(f)` with `v(f) in {2,4}` moves the units digit of `p` down by `v(f)`. -/
theorem c1_sub_mod_ten (a b : Nat) (hb : b <= 10) (hba : b <= a) :
    (a - b) % 10 = (a % 10 + 10 - b) % 10 := by
  have hdiv : a = 10 * (a / 10) + a % 10 := by
    have h := Nat.div_add_mod a 10
    omega
  have hr : a % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge (a % 10) b with hlt | hge
  · have hq : 1 <= a / 10 := by omega
    have h1 : a - b = 10 * (a / 10 - 1) + (a % 10 + 10 - b) := by omega
    have h2 : a % 10 + 10 - b < 10 := by omega
    have h3 : 10 * (a / 10 - 1) + (a % 10 + 10 - b)
        = (a % 10 + 10 - b) + (a / 10 - 1) * 10 := by ring
    rw [h1, h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  · have h1 : a - b = 10 * (a / 10) + (a % 10 - b) := by omega
    have h2 : a % 10 - b < 10 := by omega
    have h4 : 10 * (a / 10) + (a % 10 - b) = (a % 10 - b) + (a / 10) * 10 := by ring
    have h5 : a % 10 + 10 - b = (a % 10 - b) + 1 * 10 := by omega
    rw [h1, h4, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2, h5, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h2]

/-- (a * b) % 10 = (a * (b % 10)) % 10, i.e. the units digit of a product only
depends on the units digit of the second factor (used for (5.11)). -/
theorem c1_mul_mod_ten (a b : Nat) : (a * b) % 10 = (a * (b % 10)) % 10 := by
  have hb : b % 10 % 10 = b % 10 := Nat.mod_eq_of_lt (Nat.mod_lt b (by norm_num : 0 < 10))
  rw [Nat.mul_mod a b 10, Nat.mul_mod a (b % 10) 10, hb]

/-- The units digit of a prime at least ten is one of `1, 3, 7, 9` (paper (5.2)). -/
theorem c1_prime_units_mem (p : Nat) (hp : Nat.Prime p) (hbig : 10 <= p) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have hlt : p % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hne2 : p ≠ 2 := by omega
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hne2
    · exact h
  have h2 : (p % 10) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 10)]
    exact Nat.odd_iff.mp hpodd
  have hne5 : p % 10 ≠ 5 := by
    intro h5
    have hmod5 : p % 5 = 0 := by
      rw [<- Nat.mod_mod_of_dvd p (by norm_num : 5 ∣ 10), h5]
    have hdvd : 5 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod5
    rcases hp.eq_one_or_self_of_dvd 5 hdvd with h | h
    · omega
    · omega
  omega

/-- The small values of `v`: an even `v(f)` with `2 <= f < 10` forces `f in {2,4}`
(paper (4.21): `v 2 = 2`, `v 3 = 3`, `v 4 = 4`, `v 5 = 5`, `v 6 = v 8 = v 9 = 5`,
`v 7 = 7`). -/
theorem c1_s5_f_mem (f : Nat) (hf : 2 <= f) (h10 : f < 10) (heven : Even (vFun f)) :
    f = 2 ∨ f = 4 := by
  have h3 : vFun 3 = 3 := c1_vFun_prime 3 (by norm_num)
  have h5 : vFun 5 = 5 := c1_vFun_prime 5 (by norm_num)
  have h7 : vFun 7 = 7 := c1_vFun_prime 7 (by norm_num)
  interval_cases f
  · exact Or.inl rfl
  · rw [h3] at heven; obtain ⟨k, hk⟩ := heven; omega
  · exact Or.inr rfl
  · rw [h5] at heven; obtain ⟨k, hk⟩ := heven; omega
  · rw [c1_vFun_six] at heven; obtain ⟨k, hk⟩ := heven; omega
  · rw [h7] at heven; obtain ⟨k, hk⟩ := heven; omega
  · rw [c1_vFun_eight] at heven; obtain ⟨k, hk⟩ := heven; omega
  · rw [c1_vFun_nine] at heven; obtain ⟨k, hk⟩ := heven; omega

/-- Section 5 reduction (paper (5.1) and the following paragraph), assuming `decLen q = m + 1`:
Lemma 3.4 (v) gives `L(f) = 1`, (vi) gives `beta = 1`, hence `r(p) = f q`; `q` is an odd
prime, `2 <= f`, Lemma 3.1 (i) gives `v(f) = p - q`, which is even, and `v(f) = f in {2,4}`
since `L(f) = 1`; consequently `r(p)` is even. -/
theorem c1_section5_pre (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m + 1) :
    decLen f = 1 ∧ beta = 1 ∧ revB 10 p = f * q ∧ 2 <= f ∧ 3 <= q ∧
      vFun f = p - q ∧ (f = 2 ∨ f = 4) ∧ Even (revB 10 p) := by
  have h14 := c1_claim14 p m f q beta (m + 1) hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd
    hmaxdvd hmaxq hell
  have hp1 : 1 <= p := hp.one_lt.le
  have hpm : 10 ^ m <= p := by
    have h := (prove_claim_3 p (m + 1) hp1 (by omega)).mp hdec
    simpa using h.1
  have hfpos : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hsub2 : m + 2 - (m + 1) = 1 := by
    have h1 : m + 2 = m + 1 + 1 := by omega
    rw [h1, Nat.add_sub_cancel_left]
  have hLf : decLen f = 1 := by
    have hle : decLen f <= m + 2 - (m + 1) := h14.2.2.2.2.1
    rw [hsub2] at hle
    have := c1_decLen_pos f hfpos
    omega
  have hbeta1 : beta = 1 := by
    have hle : decLen f <= m + 1 - beta * (m + 1 - 1) := h14.2.2.2.2.2.1
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub] at hle
    have hLf1 : 1 <= decLen f := by omega
    have hle' : beta * m <= m := by omega
    have hb : beta <= 1 := Nat.le_of_mul_le_mul_right (by omega : beta * m <= 1 * m) (by omega : 0 < m)
    omega
  have hfac' : revB 10 p = f * q := by
    rw [hfac, hbeta1, pow_one]
  have hf2 : 2 <= f := by
    rcases Nat.lt_or_ge f 2 with h | h
    · have hf1' : f = 1 := by omega
      rw [hf1', Nat.one_mul] at hfac'
      exact absurd (hfac' ▸ hq) hcomp
    · exact h
  have hqne2 : q ≠ 2 := by
    intro h
    rw [h, c1_decLen_two] at hell
    omega
  have hq3 : 3 <= q := by
    have h2 : 2 <= q := hq.two_le
    omega
  have hvfeq : vFun f = p - q := by
    have h := (prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
      hmaxq).2.1
    rw [hbeta1] at h
    simpa using h
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · rw [h] at hpm
      have h4 : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
      norm_num at h4
      omega
    · exact h
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd h hqne2
    · exact h
  have hveven : Even (vFun f) := by
    rw [hvfeq]
    exact c1_even_sub_of_odd p q hpodd hqodd
  have hf10 : f < 10 := by
    have h := (prove_claim_3 f 1 (by omega) (by norm_num)).mp hLf
    simpa using h.2
  have hfin : f = 2 ∨ f = 4 := c1_s5_f_mem f hf2 hf10 hveven
  have hreveven : Even (revB 10 p) := by
    rw [hfac']
    rcases hfin with rfl | rfl
    · exact ⟨q, by ring⟩
    · exact ⟨2 * q, by ring⟩
  exact ⟨hLf, hbeta1, hfac', hf2, hq3, hvfeq, hfin, hreveven⟩

/-- Section 5, digit bookkeeping (paper (5.2)-(5.11)).  With a_i = digitAt 10 p i (so
p = (a_m ... a_0)_10 and r(p) = (a_0 ... a_m)_10) and b_i = digitAt 10 q i
(q = (b_m ... b_0)_10), and with q = p - v(f), this records (5.6) a_m 10^m - 4 <= q < p,
the membership b_m in {a_m - 1, a_m}, (5.8) f b_m <= a_0, (5.10)
b_0 = (a_0 + 10 - v(f)) % 10 and (5.11) a_m = (f b_0) % 10, together with the two auxiliary
facts a_0 <= p % 10^m and (v(f) <= a_0 -> b_m = a_m). -/
theorem c1_s5_digits (p m f q : Nat) (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1)
    (hm4 : 4 <= m) (hq : Nat.Prime q) (hell : decLen q = m + 1)
    (hfac : revB 10 p = f * q) (hveq : vFun f = p - q) (hvsmall : vFun f = 2 ∨ vFun f = 4) :
    q = p - vFun f ∧ 1 <= digitAt 10 p m ∧ q < p ∧
      digitAt 10 p m * 10 ^ m - 4 <= q ∧
      (digitAt 10 q m + 1 = digitAt 10 p m ∨ digitAt 10 q m = digitAt 10 p m) ∧
      f * digitAt 10 q m <= digitAt 10 p 0 ∧
      digitAt 10 q 0 = (digitAt 10 p 0 + 10 - vFun f) % 10 ∧
      digitAt 10 p m = (f * digitAt 10 q 0) % 10 ∧
      digitAt 10 p 0 <= p % 10 ^ m ∧
      (vFun f <= digitAt 10 p 0 -> digitAt 10 q m = digitAt 10 p m) := by
  have hp1 : 1 <= p := hp.one_lt.le
  have hq1 : 1 <= q := hq.one_lt.le
  have hpown : 0 < 10 ^ m := by positivity
  have hp3 := (prove_claim_3 p (m + 1) hp1 (by omega)).mp hdec
  have hq3 := (prove_claim_3 q (m + 1) hq1 (by omega)).mp hell
  have hpm : 10 ^ m <= p := hp3.1
  have hplt : p < 10 ^ (m + 1) := hp3.2
  have hqm : 10 ^ m <= q := hq3.1
  have hqlt : q < 10 ^ (m + 1) := hq3.2
  have hvle4 : vFun f <= 4 := by rcases hvsmall with h | h <;> omega
  have hq_lt : q < p := by omega
  have hqeq : q = p - vFun f := by omega
  have hnd : ¬ 10 ∣ p := hv.2.2.1
  have hrevlt : revB 10 p < 10 ^ (m + 1) := c1_revB_lt p m hdec
  have hlen : (Nat.digits 10 p).length = m + 1 := by simpa [decLen] using hdec
  have hlenpos : 0 < (Nat.digits 10 p).length := by omega
  have hrev0 : digitAt 10 (revB 10 p) 0 = digitAt 10 p m := by
    have h := digitAt_revB (b := 10) (n := p) (i := 0) (by norm_num) hnd hlenpos
    rw [h]
    congr 1
    omega
  have hrevm : digitAt 10 (revB 10 p) m = digitAt 10 p 0 := by
    have h := digitAt_revB (b := 10) (n := p) (i := m) (by norm_num) hnd (by omega)
    rw [h]
    congr 1
    omega
  have ha0eq : digitAt 10 p 0 = p % 10 := by simp [digitAt]
  have ham : digitAt 10 p m = p / 10 ^ m := digitAt_eq_of_lt (by norm_num) hplt
  have hbm : digitAt 10 q m = q / 10 ^ m := digitAt_eq_of_lt (by norm_num) hqlt
  have ha0top : digitAt 10 p 0 = revB 10 p / 10 ^ m := by
    rw [<- hrevm]
    exact digitAt_eq_of_lt (by norm_num) hrevlt
  have hpdecomp : p = digitAt 10 p m * 10 ^ m + p % 10 ^ m := by
    rw [ham]
    have h : 10 ^ m * (p / 10 ^ m) + p % 10 ^ m = p := Nat.div_add_mod p (10 ^ m)
    rw [Nat.mul_comm (10 ^ m) (p / 10 ^ m)] at h
    omega
  have hdvd10 : 10 ∣ 10 ^ m := by
    have h : 10 ^ 1 ∣ 10 ^ m := pow_dvd_pow 10 (by omega : 1 <= m)
    simpa using h
  have ha0mod : p % 10 ^ m % 10 = digitAt 10 p 0 := by
    rw [ha0eq]
    exact Nat.mod_mod_of_dvd p hdvd10
  have ha0_le : digitAt 10 p 0 <= p % 10 ^ m := by
    have hsplit : p % 10 ^ m = 10 * (p % 10 ^ m / 10) + p % 10 ^ m % 10 := by
      have h : 10 * (p % 10 ^ m / 10) + p % 10 ^ m % 10 = p % 10 ^ m :=
        Nat.div_add_mod (p % 10 ^ m) 10
      omega
    omega
  have hq_ge : digitAt 10 p m * 10 ^ m - 4 <= q := by
    have h1 : digitAt 10 p m * 10 ^ m <= p := by
      have h := hpdecomp
      omega
    omega
  have ham_pos : 1 <= digitAt 10 p m := by
    rw [ham, Nat.le_div_iff_mul_le hpown]
    simpa using hpm
  have hb_le : digitAt 10 q m <= digitAt 10 p m := by
    rw [hbm, ham]
    exact Nat.div_le_div_right (le_of_lt hq_lt)
  have hpow4 : 4 <= 10 ^ m := by
    have h : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
    norm_num at h
    omega
  have hb_ge : digitAt 10 p m - 1 <= digitAt 10 q m := by
    rw [hbm, Nat.le_div_iff_mul_le hpown]
    have hkey : (digitAt 10 p m - 1) * 10 ^ m = digitAt 10 p m * 10 ^ m - 10 ^ m := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hstep : digitAt 10 p m * 10 ^ m - 10 ^ m <= digitAt 10 p m * 10 ^ m - 4 :=
      Nat.sub_le_sub_left hpow4 _
    rw [hkey]
    omega
  have hbm_mem : digitAt 10 q m + 1 = digitAt 10 p m ∨ digitAt 10 q m = digitAt 10 p m := by
    omega
  have hbm_le : f * digitAt 10 q m <= digitAt 10 p 0 := by
    have hsplit : (q / 10 ^ m) * 10 ^ m <= q := by
      have h : 10 ^ m * (q / 10 ^ m) + q % 10 ^ m = q := Nat.div_add_mod q (10 ^ m)
      rw [Nat.mul_comm (10 ^ m) (q / 10 ^ m)] at h
      omega
    have hkey : f * (q / 10 ^ m) * 10 ^ m <= f * q := by
      calc f * (q / 10 ^ m) * 10 ^ m = f * ((q / 10 ^ m) * 10 ^ m) := by ring
        _ <= f * q := Nat.mul_le_mul_left f hsplit
    rw [hbm, ha0top, hfac, Nat.le_div_iff_mul_le hpown]
    exact hkey
  have hunits : digitAt 10 q 0 = (digitAt 10 p 0 + 10 - vFun f) % 10 := by
    have hvle10 : vFun f <= 10 := by omega
    have hvlep : vFun f <= p := by omega
    rw [show digitAt 10 q 0 = q % 10 from by simp [digitAt],
        show digitAt 10 p 0 = p % 10 from by simp [digitAt], hqeq]
    exact c1_sub_mod_ten p (vFun f) hvle10 hvlep
  have htop_mod : digitAt 10 p m = (f * digitAt 10 q 0) % 10 := by
    have hrevmod : digitAt 10 p m = (revB 10 p) % 10 := by
      rw [<- hrev0]
      simp [digitAt]
    calc digitAt 10 p m = (revB 10 p) % 10 := hrevmod
      _ = (f * q) % 10 := by rw [hfac]
      _ = (f * (q % 10)) % 10 := c1_mul_mod_ten f q
      _ = (f * digitAt 10 q 0) % 10 := by
            rw [show digitAt 10 q 0 = q % 10 from by simp [digitAt]]
  have hbm_eq : vFun f <= digitAt 10 p 0 -> digitAt 10 q m = digitAt 10 p m := by
    intro hvle
    have hge : digitAt 10 p m * 10 ^ m <= q := by
      have hvlep : vFun f <= p := by omega
      omega
    have hge2 : digitAt 10 p m <= digitAt 10 q m := by
      rw [hbm, Nat.le_div_iff_mul_le hpown]
      exact hge
    omega
  exact ⟨hqeq, ham_pos, hq_lt, hq_ge, hbm_mem, hbm_le, hunits, htop_mod, ha0_le, hbm_eq⟩

/-- Section 5.1, case f = 2 (paper (5.12)-(5.19)): the digits are forced to a_m = 4, a_0 = 9,
b_m = 4 and b_0 = 7.  The sub-case a_m = 2 is contradictory (paper (5.14)-(5.16): it forces
b_0 = 1, a_0 = 3, b_m = 2, and then (5.8) reads 2 * 2 <= 3), while a_m = 4 and (5.13) force
b_0 = 7, a_0 = 9 and b_m = 4. -/
theorem c1_section5_f_two_digits (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m + 1) (hf2 : f = 2) :
    digitAt 10 p m = 4 ∧ digitAt 10 p 0 = 9 ∧ digitAt 10 q m = 4 ∧ digitAt 10 q 0 = 7 := by
  subst hf2
  obtain ⟨hLf, hbeta, hfac', hf2', hq3', hvfeq, hfin, hreveven⟩ :=
    c1_section5_pre p m 2 q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  have hv2 : vFun 2 = 2 := c1_vFun_prime 2 Nat.prime_two
  obtain ⟨hqeq, ham_pos, hq_lt, hq_ge, hbm_mem, hbm_le, hunits, htop_mod, ha0_le, hbm_eq⟩ :=
    c1_s5_digits p m 2 q hp hv hdec hm4 hq hell hfac' hvfeq (Or.inl hv2)
  have hpm : 10 ^ m <= p := ((prove_claim_3 p (m + 1) hp.one_lt.le (by omega)).mp hdec).1
  have hbig : 10 <= p := by
    have h4 : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
    norm_num at h4
    omega
  have ha0 : digitAt 10 p 0 = 1 ∨ digitAt 10 p 0 = 3 ∨ digitAt 10 p 0 = 7 ∨
      digitAt 10 p 0 = 9 := by
    have h := c1_prime_units_mem p hp hbig
    rwa [show digitAt 10 p 0 = p % 10 from by simp [digitAt]]
  have ha0_le9 : digitAt 10 p 0 <= 9 := by
    have := digitAt_lt_ten p 0
    omega
  have ham_le : digitAt 10 p m <= 5 := by
    have h1 : digitAt 10 p m - 1 <= digitAt 10 q m := by
      rcases hbm_mem with h | h <;> omega
    have h2 : 2 * (digitAt 10 p m - 1) <= 2 * digitAt 10 q m := Nat.mul_le_mul_left 2 h1
    omega
  have ham_mod : digitAt 10 p m = (revB 10 p) % 10 := by
    have hnd : ¬ 10 ∣ p := hv.2.2.1
    have hlen : (Nat.digits 10 p).length = m + 1 := by simpa [decLen] using hdec
    have hL : m + 1 - 1 - 0 = m := by omega
    have h := digitAt_revB (b := 10) (n := p) (i := 0) (by norm_num) hnd (by omega)
    rw [hlen, hL] at h
    rw [<- h]
    simp [digitAt]
  have h2dvd : 2 ∣ revB 10 p := by
    obtain ⟨k, hk⟩ := hreveven
    exact ⟨k, by omega⟩
  have ham_div2 : 2 ∣ digitAt 10 p m := by
    rw [ham_mod, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.mod_mod_of_dvd (revB 10 p) (by norm_num : 2 ∣ 10)]
    exact Nat.dvd_iff_mod_eq_zero.mp h2dvd
  obtain ⟨c, hc⟩ := ham_div2
  have ham_cases : digitAt 10 p m = 2 ∨ digitAt 10 p m = 4 := by omega
  rcases ham_cases with ham2 | ham4
  · rcases ha0 with h1 | h3 | h7 | h9
    · have hb0 : digitAt 10 q 0 = 9 := by rw [hunits, h1, hv2]
      have hcon : digitAt 10 p m = 8 := by rw [htop_mod, hb0]
      omega
    · have hvle : vFun 2 <= digitAt 10 p 0 := by rw [hv2, h3]; norm_num
      have hbmeq := hbm_eq hvle
      rw [hbmeq] at hbm_le
      omega
    · have hb0 : digitAt 10 q 0 = 5 := by rw [hunits, h7, hv2]
      have hcon : digitAt 10 p m = 0 := by rw [htop_mod, hb0]
      omega
    · have hb0 : digitAt 10 q 0 = 7 := by rw [hunits, h9, hv2]
      have hcon : digitAt 10 p m = 4 := by rw [htop_mod, hb0]
      omega
  · rcases ha0 with h1 | h3 | h7 | h9
    · have hb0 : digitAt 10 q 0 = 9 := by rw [hunits, h1, hv2]
      have hcon : digitAt 10 p m = 8 := by rw [htop_mod, hb0]
      omega
    · have hb0 : digitAt 10 q 0 = 1 := by rw [hunits, h3, hv2]
      have hcon : digitAt 10 p m = 2 := by rw [htop_mod, hb0]
      omega
    · have hb0 : digitAt 10 q 0 = 5 := by rw [hunits, h7, hv2]
      have hcon : digitAt 10 p m = 0 := by rw [htop_mod, hb0]
      omega
    · have hb0 : digitAt 10 q 0 = 7 := by rw [hunits, h9, hv2]
      have hvle : vFun 2 <= digitAt 10 p 0 := by rw [hv2, h9]; norm_num
      have hbmeq := hbm_eq hvle
      exact ⟨ham4, h9, by rw [hbmeq]; exact ham4, hb0⟩

/-- Section 5.2, case f = 4: an immediate contradiction.  By (5.9) `4 (a_m - 1) <= a_0 <= 9`
forces `a_m <= 3`, hence `a_m = 2` (it is even), then (5.21) `a_m = (4 b_0) % 10`
together with (5.20) `b_0 = (a_0 + 6) % 10` forces `a_0 = 7`, `b_0 = 3`; finally `v 4 = 4 <= 7`
gives `b_m = a_m = 2`, and (5.8) reads `4 * 2 <= 7`, which is false. -/
theorem c1_section5_f_four_contra (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m + 1) (hf4 : f = 4) : False := by
  subst hf4
  obtain ⟨hLf, hbeta, hfac', hf4', hq3', hvfeq, hfin, hreveven⟩ :=
    c1_section5_pre p m 4 q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  have hv4 : vFun 4 = 4 := c1_vFun_four
  obtain ⟨hqeq, ham_pos, hq_lt, hq_ge, hbm_mem, hbm_le, hunits, htop_mod, ha0_le, hbm_eq⟩ :=
    c1_s5_digits p m 4 q hp hv hdec hm4 hq hell hfac' hvfeq (Or.inr hv4)
  have hbig : 10 <= p := by
    have h4 : 10 ^ 4 <= 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
    norm_num at h4
    have hpm : 10 ^ m <= p := ((prove_claim_3 p (m + 1) hp.one_lt.le (by omega)).mp hdec).1
    omega
  have ha0 : digitAt 10 p 0 = 1 ∨ digitAt 10 p 0 = 3 ∨ digitAt 10 p 0 = 7 ∨
      digitAt 10 p 0 = 9 := by
    have h := c1_prime_units_mem p hp hbig
    rwa [show digitAt 10 p 0 = p % 10 from by simp [digitAt]]
  have ha0_le9 : digitAt 10 p 0 <= 9 := by
    have := digitAt_lt_ten p 0
    omega
  have ham_le : digitAt 10 p m <= 3 := by
    have h1 : digitAt 10 p m - 1 <= digitAt 10 q m := by
      rcases hbm_mem with h | h <;> omega
    have h2 : 4 * (digitAt 10 p m - 1) <= 4 * digitAt 10 q m := Nat.mul_le_mul_left 4 h1
    omega
  have ham_mod : digitAt 10 p m = (revB 10 p) % 10 := by
    have hnd : ¬ 10 ∣ p := hv.2.2.1
    have hlen : (Nat.digits 10 p).length = m + 1 := by simpa [decLen] using hdec
    have hL : m + 1 - 1 - 0 = m := by omega
    have h := digitAt_revB (b := 10) (n := p) (i := 0) (by norm_num) hnd (by omega)
    rw [hlen, hL] at h
    rw [<- h]
    simp [digitAt]
  have h2dvd : 2 ∣ revB 10 p := by
    obtain ⟨k, hk⟩ := hreveven
    exact ⟨k, by omega⟩
  have ham_div2 : 2 ∣ digitAt 10 p m := by
    rw [ham_mod, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.mod_mod_of_dvd (revB 10 p) (by norm_num : 2 ∣ 10)]
    exact Nat.dvd_iff_mod_eq_zero.mp h2dvd
  obtain ⟨c, hc⟩ := ham_div2
  have ham2 : digitAt 10 p m = 2 := by omega
  rcases ha0 with h1 | h3 | h7 | h9
  · have hb0 : digitAt 10 q 0 = 7 := by rw [hunits, h1, hv4]
    have hcon : digitAt 10 p m = 8 := by rw [htop_mod, hb0]
    omega
  · have hb0 : digitAt 10 q 0 = 9 := by rw [hunits, h3, hv4]
    have hcon : digitAt 10 p m = 6 := by rw [htop_mod, hb0]
    omega
  · have hvle : vFun 4 <= digitAt 10 p 0 := by rw [hv4, h7]; norm_num
    have hbmeq := hbm_eq hvle
    rw [hbmeq] at hbm_le
    omega
  · have hb0 : digitAt 10 q 0 = 5 := by rw [hunits, h9, hv4]
    have hcon : digitAt 10 p m = 0 := by rw [htop_mod, hb0]
    omega

/-- Section 5 conclusion (paper (5.2)-(5.24)): if `decLen q = m + 1`, then `f = 2` and the four
digits are `a_m = 4`, `a_0 = 9`, `b_m = 4`, `b_0 = 7`; this is the starting point of
Section 6 (`p = (4, a_{m-1}, ..., a_1, 9)_10`, `r(p) = 2 (p - 2)`). -/
theorem c1_section5_digits (p m f q beta : Nat)
    (hp : Nat.Prime p) (hv : isVP 10 p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hplt : p < revB 10 p) (hcomp : ¬ Nat.Prime (revB 10 p))
    (hfac : revB 10 p = f * q ^ beta) (hq : Nat.Prime q) (hb1 : 1 <= beta)
    (hdvd : q ^ beta ∣ revB 10 p) (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m + 1) :
    f = 2 ∧ digitAt 10 p m = 4 ∧ digitAt 10 p 0 = 9 ∧ digitAt 10 q m = 4 ∧
      digitAt 10 q 0 = 7 := by
  obtain ⟨hLf, hbeta, hfac', hf2', hq3', hvfeq, hfin, hreveven⟩ :=
    c1_section5_pre p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  rcases hfin with h2 | h4
  · exact ⟨h2, c1_section5_f_two_digits p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd
      hmaxdvd hmaxq hell h2⟩
  · exact absurd (c1_section5_f_four_contra p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
      hdvd hmaxdvd hmaxq hell h4) (by simp)

/-!
# Section 6 (paper (6.1)-(6.24)): every intermediate digit of p is a 9

Standing data: p is prime, decLen p = m + 1 with m >= 4, q = p - 2, revB 10 p = 2 * q,
a_0 = 9, a_m = 4, b_m = 4 (the final step of Section 5).  Writing a_i = digitAt 10 p i, the
paper's induction on I proves a_i = a_{m-i} = 9 for 1 <= i <= m/2, whence p = 5 * 10^m - 1.

The formal proof follows the paper's plan; the three sub-cases a_{m-I-1} in {5,7,9} of (6.11)
are replaced by three congruences for the digits a = a_{I+1}, b = a_{m-I-1} and the carries
c (into the place 10^{m-I-1}) and c' (out of it):
  b  = (2 * a + 1) % 10          paper (6.13), the carry into 10^{I+1} being 1 because
                                 q % 10^{I+1} = 10^{I+1} - 3,
  a  = (2 * b + c) % 10,
  c' = 1  and  c' = 1 <-> 10 <= c + 2 * b.
Together these force a = b = 9 (the only surviving pair is a = b = 9, c = 1); this is
c1_digits_pair, and it rules out the paper's five cases a_{m-I-1} <= 4 at once.
-/

/-- Splitting off the low k digits: n % 10^(k+1) = n % 10^k + a_k * 10^k. -/
theorem c1_mod_pow_succ (n k : Nat) :
    n % 10 ^ (k + 1) = n % 10 ^ k + digitAt 10 n k * 10 ^ k := by
  have hp : 0 < 10 ^ k := by positivity
  have hlt : n % 10 ^ k + digitAt 10 n k * 10 ^ k < 10 ^ (k + 1) := by
    have h1 : digitAt 10 n k < 10 := digitAt_lt_ten n k
    have h2 : n % 10 ^ k < 10 ^ k := Nat.mod_lt _ hp
    rw [pow_succ]
    nlinarith
  have hdiv : n / 10 ^ k / 10 = n / 10 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have hdec : n = 10 ^ (k + 1) * (n / 10 ^ (k + 1)) +
      (n % 10 ^ k + digitAt 10 n k * 10 ^ k) := by
    have h2 : n / 10 ^ k = 10 * (n / 10 ^ (k + 1)) + digitAt 10 n k := by
      rw [<- hdiv, digitAt]
      exact (Nat.div_add_mod (n / 10 ^ k) 10).symm
    calc n = 10 ^ k * (n / 10 ^ k) + n % 10 ^ k := (Nat.div_add_mod n (10 ^ k)).symm
      _ = 10 ^ k * (10 * (n / 10 ^ (k + 1)) + digitAt 10 n k) + n % 10 ^ k := by rw [h2]
      _ = 10 ^ (k + 1) * (n / 10 ^ (k + 1)) + (n % 10 ^ k + digitAt 10 n k * 10 ^ k) := by
            rw [pow_succ]; ring
  calc n % 10 ^ (k + 1)
      = (10 ^ (k + 1) * (n / 10 ^ (k + 1)) +
          (n % 10 ^ k + digitAt 10 n k * 10 ^ k)) % 10 ^ (k + 1) := by rw [<- hdec]
    _ = ((n % 10 ^ k + digitAt 10 n k * 10 ^ k) +
          10 ^ (k + 1) * (n / 10 ^ (k + 1))) % 10 ^ (k + 1) := by rw [Nat.add_comm]
    _ = (n % 10 ^ k + digitAt 10 n k * 10 ^ k) % 10 ^ (k + 1) :=
          Nat.add_mul_mod_self_left _ _ _
    _ = n % 10 ^ k + digitAt 10 n k * 10 ^ k := Nat.mod_eq_of_lt hlt

/-- Doubling carries into the next place: (2n)/10^k = 2 (n/10^k) + carry. -/
theorem c1_two_mul_div (n k : Nat) :
    (2 * n) / 10 ^ k = 2 * (n / 10 ^ k) + (2 * (n % 10 ^ k)) / 10 ^ k := by
  have hp : 0 < 10 ^ k := by positivity
  have hn : n = 10 ^ k * (n / 10 ^ k) + n % 10 ^ k := (Nat.div_add_mod n (10 ^ k)).symm
  have hx : 2 * (n % 10 ^ k) =
      10 ^ k * ((2 * (n % 10 ^ k)) / 10 ^ k) + (2 * (n % 10 ^ k)) % 10 ^ k :=
    (Nat.div_add_mod (2 * (n % 10 ^ k)) (10 ^ k)).symm
  have hs : (2 * (n % 10 ^ k)) % 10 ^ k < 10 ^ k := Nat.mod_lt _ hp
  have h4 : 2 * n = 2 * (10 ^ k * (n / 10 ^ k)) + 2 * (n % 10 ^ k) := by
    nth_rewrite 1 [hn]
    ring
  have h3 : 2 * n = 10 ^ k * (2 * (n / 10 ^ k) + (2 * (n % 10 ^ k)) / 10 ^ k) +
      (2 * (n % 10 ^ k)) % 10 ^ k := by
    nth_rewrite 1 [h4]
    nth_rewrite 1 [hx]
    ring
  calc (2 * n) / 10 ^ k
      = (10 ^ k * (2 * (n / 10 ^ k) + (2 * (n % 10 ^ k)) / 10 ^ k) +
          (2 * (n % 10 ^ k)) % 10 ^ k) / 10 ^ k := by rw [h3]
    _ = (2 * (n / 10 ^ k) + (2 * (n % 10 ^ k)) / 10 ^ k) +
          ((2 * (n % 10 ^ k)) % 10 ^ k) / 10 ^ k := Nat.mul_add_div hp _ _
    _ = 2 * (n / 10 ^ k) + (2 * (n % 10 ^ k)) / 10 ^ k := by
          rw [Nat.div_eq_of_lt hs, Nat.add_zero]

/-- The carry (2 (n % 10^k)) / 10^k is 0 or 1. -/
theorem c1_two_mul_carry_le (n k : Nat) : (2 * (n % 10 ^ k)) / 10 ^ k <= 1 := by
  have hp : 0 < 10 ^ k := by positivity
  have h : 2 * (n % 10 ^ k) < 2 * 10 ^ k := by
    have h0 := Nat.mod_lt n hp
    nlinarith
  have h2 : (2 * (n % 10 ^ k)) / 10 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    exact h
  omega

/-- The units digit of 2 x + c only depends on x % 10. -/
theorem c1_two_mul_digit_mod (x c : Nat) :
    (2 * x + c) % 10 = (2 * (x % 10) + c) % 10 := by
  have h2 : (2 * x) % 10 = (2 * (x % 10)) % 10 := by
    conv_lhs => rw [Nat.mul_mod]
  calc (2 * x + c) % 10 = ((2 * x) % 10 + c % 10) % 10 := Nat.add_mod ..
    _ = ((2 * (x % 10)) % 10 + c % 10) % 10 := by rw [h2]
    _ = (2 * (x % 10) + c) % 10 := by rw [<- Nat.add_mod]

/-- The k-th digit of 2 n is the doubled digit plus the carry. -/
theorem c1_digitAt_two_mul (n k : Nat) :
    digitAt 10 (2 * n) k = (2 * digitAt 10 n k + (2 * (n % 10 ^ k)) / 10 ^ k) % 10 := by
  rw [digitAt, c1_two_mul_div, digitAt]
  exact c1_two_mul_digit_mod (n / 10 ^ k) ((2 * (n % 10 ^ k)) / 10 ^ k)

/-- Carry out of the place 10^J when doubling: it is 1 exactly when the doubled digit plus
the incoming carry reaches ten.  Equivalently, carry_out = 1 forces 10 <= carry_in + 2 a_J. -/
theorem c1_carry_out (q J : Nat)
    (h : (2 * (q % 10 ^ (J + 1))) / 10 ^ (J + 1) = 1) :
    10 <= (2 * (q % 10 ^ J)) / 10 ^ J + 2 * digitAt 10 q J := by
  have hW : 0 < 10 ^ J := pow_pos (by norm_num) J
  set c := (2 * (q % 10 ^ J)) / 10 ^ J with hc
  set s := (2 * (q % 10 ^ J)) % 10 ^ J with hs
  have hslt : s < 10 ^ J := by rw [hs]; exact Nat.mod_lt _ hW
  have hsplit : q % 10 ^ (J + 1) = q % 10 ^ J + digitAt 10 q J * 10 ^ J := c1_mod_pow_succ q J
  have h2r : 2 * (q % 10 ^ J) = 10 ^ J * c + s := by
    rw [hc, hs]
    exact (Nat.div_add_mod (2 * (q % 10 ^ J)) (10 ^ J)).symm
  have hkey : 2 * (q % 10 ^ (J + 1)) = (c + 2 * digitAt 10 q J) * 10 ^ J + s := by
    rw [hsplit]
    have h2 : 2 * (q % 10 ^ J + digitAt 10 q J * 10 ^ J) =
        2 * (q % 10 ^ J) + 2 * digitAt 10 q J * 10 ^ J := by ring
    rw [h2, h2r]
    ring
  by_contra hcon
  have hlt : c + 2 * digitAt 10 q J < 10 := Nat.lt_of_not_le hcon
  have hle9 : c + 2 * digitAt 10 q J <= 9 := by omega
  have hm : (c + 2 * digitAt 10 q J) * 10 ^ J <= 9 * 10 ^ J := Nat.mul_le_mul_right _ hle9
  have hsmall : 2 * (q % 10 ^ (J + 1)) < 10 ^ (J + 1) := by
    rw [hkey]
    calc (c + 2 * digitAt 10 q J) * 10 ^ J + s <= 9 * 10 ^ J + s := Nat.add_le_add_right hm s
      _ < 9 * 10 ^ J + 10 ^ J := by omega
      _ = 10 ^ (J + 1) := by rw [pow_succ]; ring
  have hzero : (2 * (q % 10 ^ (J + 1))) / 10 ^ (J + 1) = 0 := Nat.div_eq_of_lt hsmall
  omega

/-- The digit-level case analysis: b = (2a+1) % 10, a = (2b+c) % 10, c <= 1 and 10 <= 2b+c
force a = b = 9.  (This subsumes the paper's sub-cases a_{m-I-1} in {5,7,9} together with the
five cases a_{m-I-1} <= 4.) -/
theorem c1_digits_pair (a b c : Nat) (ha : a < 10) (hb : b < 10) (hc : c <= 1)
    (h3 : 10 <= 2 * b + c) (h1 : b = (2 * a + 1) % 10) (h2 : a = (2 * b + c) % 10) :
    a = 9 ∧ b = 9 := by
  interval_cases c <;> interval_cases a <;> (norm_num at h1) <;> (rw [h1] at h2) <;>
    (norm_num at h2) <;> omega

/-- q = p - 2 and a_0 = 9: from the second place up the digits of q are those of p. -/
theorem c1_q_digit_eq (p q : Nat) (hq : q = p - 2) (h0 : digitAt 10 p 0 = 9) :
    forall i, 1 <= i -> digitAt 10 q i = digitAt 10 p i := by
  have hpm : p % 10 = 9 := by simpa using h0
  have hp9 : p = 10 * (p / 10) + 9 := by
    have := Nat.div_add_mod p 10
    omega
  have hq7 : q = 10 * (p / 10) + 7 := by omega
  have hqdiv : q / 10 = p / 10 := by
    rw [hq7, Nat.mul_add_div (by norm_num : 0 < 10)]
    norm_num
  intro i hi
  have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hq_i : q / 10 ^ i = q / 10 / 10 ^ (i - 1) := by
    rw [Nat.div_div_eq_div_mul, <- pow_succ', hi1]
  have hp_i : p / 10 ^ i = p / 10 / 10 ^ (i - 1) := by
    rw [Nat.div_div_eq_div_mul, <- pow_succ', hi1]
  rw [digitAt, digitAt, hq_i, hp_i, hqdiv]

/-- The low I + 1 digits of q = p - 2 are 9 ... 9 7, i.e. q % 10^(I+1) = 10^(I+1) - 3. -/
theorem c1_q_mod_pow (p q : Nat) (hq : q = p - 2) (h0 : digitAt 10 p 0 = 9) :
    forall I, (forall i, 1 <= i -> i <= I -> digitAt 10 p i = 9) ->
      q % 10 ^ (I + 1) = 10 ^ (I + 1) - 3 := by
  intro I
  induction I with
  | zero =>
      intro _
      have hpm : p % 10 = 9 := by simpa using h0
      have hp9 : p = 10 * (p / 10) + 9 := by
        have := Nat.div_add_mod p 10
        omega
      have hq7 : q = 10 * (p / 10) + 7 := by omega
      have h7 : q % 10 = 7 := by
        rw [hq7, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by norm_num : 7 < 10)]
      simpa using h7
  | succ I ih =>
      intro hI
      have hprev : q % 10 ^ (I + 1) = 10 ^ (I + 1) - 3 :=
        ih (fun i hi hle => hI i hi (by omega))
      have hdigit : digitAt 10 q (I + 1) = 9 := by
        rw [c1_q_digit_eq p q hq h0 (I + 1) (by omega)]
        exact hI (I + 1) (by omega) (by omega)
      have hstep := c1_mod_pow_succ q (I + 1)
      rw [hprev, hdigit] at hstep
      have hW : 3 <= 10 ^ (I + 1) := by
        have h1 : 10 ^ 1 <= 10 ^ (I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h1
        omega
      rw [hstep, pow_succ]
      omega

/-- One step of Section 6's induction: assuming a_i = a_{m-i} = 9 for 1 <= i <= I
(with I < m/2), also a_{I+1} = a_{m-I-1} = 9. -/
theorem c1_section6_step (p m q I : Nat) (_hp : Nat.Prime p) (hdec : decLen p = m + 1)
    (hm4 : 4 <= m) (hq : q = p - 2) (hrev : revB 10 p = 2 * q)
    (h0 : digitAt 10 p 0 = 9) (_ham : digitAt 10 p m = 4) (hqm : digitAt 10 q m = 4)
    (hIlt : I < m / 2)
    (hIH : forall i, 1 <= i -> i <= I -> digitAt 10 p i = 9 ∧ digitAt 10 p (m - i) = 9) :
    digitAt 10 p (I + 1) = 9 ∧ digitAt 10 p (m - I - 1) = 9 := by
  have hlen : (Nat.digits 10 p).length = m + 1 := by simpa [decLen] using hdec
  have hnd : ¬ 10 ∣ p := by
    intro hd
    have hmod : p % 10 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have h9 : p % 10 = 9 := by simpa using h0
    omega
  set J := m - I - 1 with hJdef
  set c := (2 * (q % 10 ^ (J + 1))) / 10 ^ (J + 1) with hcdef
  have hJ1 : 1 <= J := by
    have hd := Nat.div_add_mod m 2
    have hmod : m % 2 <= 1 := by
      have := Nat.mod_lt m (by norm_num : 0 < 2)
      omega
    omega
  have hlen1 : I + 1 < (Nat.digits 10 p).length := by rw [hlen]; omega
  have hlen2 : J < (Nat.digits 10 p).length := by rw [hlen]; omega
  have hrev1 : digitAt 10 (revB 10 p) (I + 1) = digitAt 10 p J := by
    rw [digitAt_revB (b := 10) (n := p) (i := I + 1) (by norm_num) hnd hlen1, hlen]
    have harg : m + 1 - 1 - (I + 1) = J := by omega
    rw [harg]
  have hrev2 : digitAt 10 (revB 10 p) J = digitAt 10 p (I + 1) := by
    rw [digitAt_revB (b := 10) (n := p) (i := J) (by norm_num) hnd hlen2, hlen]
    have harg : m + 1 - 1 - J = I + 1 := by omega
    rw [harg]
  have hqmod : q % 10 ^ (I + 1) = 10 ^ (I + 1) - 3 :=
    c1_q_mod_pow p q hq h0 I (fun i hi hle => (hIH i hi hle).1)
  have hcarry1 : (2 * (q % 10 ^ (I + 1))) / 10 ^ (I + 1) = 1 := by
    rw [hqmod]
    have hW : 6 <= 10 ^ (I + 1) := by
      have h1 : 10 ^ 1 <= 10 ^ (I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      omega
    have h2 : 2 * (10 ^ (I + 1) - 3) = 2 * 10 ^ (I + 1) - 6 := by omega
    rw [h2]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have heq1 : digitAt 10 p J = (2 * digitAt 10 p (I + 1) + 1) % 10 := by
    have h := c1_digitAt_two_mul q (I + 1)
    rw [<- hrev, hcarry1] at h
    rw [hrev1] at h
    rw [h, c1_q_digit_eq p q hq h0 (I + 1) (by omega)]
  have heq2 : digitAt 10 p (I + 1) =
      (2 * digitAt 10 p J + (2 * (q % 10 ^ J)) / 10 ^ J) % 10 := by
    have h := c1_digitAt_two_mul q J
    rw [<- hrev] at h
    rw [hrev2] at h
    rw [h, c1_q_digit_eq p q hq h0 J hJ1]
  have hLHSJ : digitAt 10 (revB 10 p) (J + 1) = 9 := by
    have hlen3 : J + 1 < (Nat.digits 10 p).length := by rw [hlen]; omega
    rw [digitAt_revB (b := 10) (n := p) (i := J + 1) (by norm_num) hnd hlen3, hlen]
    have harg : m + 1 - 1 - (J + 1) = I := by omega
    rw [harg]
    rcases Nat.eq_zero_or_pos I with hI0 | hIpos
    · subst hI0
      simpa using h0
    · exact (hIH I hIpos le_rfl).1
  have hqdig : digitAt 10 q (J + 1) = 4 ∨ digitAt 10 q (J + 1) = 9 := by
    rcases Nat.eq_zero_or_pos I with hI0 | hIpos
    · left
      have hJm : J + 1 = m := by omega
      rw [hJm]
      exact hqm
    · right
      have hidx : J + 1 = m - I := by omega
      rw [hidx, c1_q_digit_eq p q hq h0 (m - I) (by omega)]
      exact (hIH I hIpos le_rfl).2
  have hdig2 : (2 * digitAt 10 q (J + 1) + c) % 10 = 9 := by
    have h := c1_digitAt_two_mul q (J + 1)
    rw [<- hrev, hLHSJ] at h
    exact h.symm
  have hc2 : c = 1 := by
    have hcl : c <= 1 := by rw [hcdef]; exact c1_two_mul_carry_le q (J + 1)
    rcases hqdig with hq4 | hq9
    · rw [hq4] at hdig2
      interval_cases c
      · norm_num at hdig2
      · rfl
    · rw [hq9] at hdig2
      interval_cases c
      · norm_num at hdig2
      · rfl
  have h3 : 10 <= 2 * digitAt 10 p J + (2 * (q % 10 ^ J)) / 10 ^ J := by
    have hco := c1_carry_out q J (by rw [<- hcdef]; exact hc2)
    rw [c1_q_digit_eq p q hq h0 J hJ1] at hco
    omega
  exact c1_digits_pair (digitAt 10 p (I + 1)) (digitAt 10 p J)
    ((2 * (q % 10 ^ J)) / 10 ^ J) (digitAt_lt_ten p (I + 1))
    (digitAt_lt_ten p J) (c1_two_mul_carry_le q J) h3 heq1 heq2

/-- Section 6, main induction (6.5)-(6.24): a_i = a_{m-i} = 9 for 1 <= i <= floor(m/2). -/
theorem c1_section6 (p m q : Nat) (hp : Nat.Prime p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hq : q = p - 2) (hrev : revB 10 p = 2 * q) (h0 : digitAt 10 p 0 = 9)
    (ham : digitAt 10 p m = 4) (hqm : digitAt 10 q m = 4) :
    forall i, 1 <= i -> i <= m / 2 -> digitAt 10 p i = 9 ∧ digitAt 10 p (m - i) = 9 := by
  have key : forall I, I <= m / 2 -> forall i, 1 <= i -> i <= I ->
      digitAt 10 p i = 9 ∧ digitAt 10 p (m - i) = 9 := by
    intro I
    induction I with
    | zero =>
        intro _ i hi hle
        omega
    | succ I ih =>
        intro hle i hi hile
        rcases Nat.lt_or_ge i (I + 1) with hlt | hge
        · exact ih (by omega) i hi (by omega)
        · have hiI : i = I + 1 := by omega
          subst hiI
          exact c1_section6_step p m q I hp hdec hm4 hq hrev h0 ham hqm (by omega)
            (fun j hj hle' => ih (by omega) j hj hle')
  intro i hi hle
  exact key i hle i hi le_rfl

/-- Section 6, conclusion: p = (4, 9, ..., 9)_10 = 5 * 10^m - 1. -/
theorem c1_section6_p (p m q : Nat) (hp : Nat.Prime p) (hdec : decLen p = m + 1) (hm4 : 4 <= m)
    (hq : q = p - 2) (hrev : revB 10 p = 2 * q) (h0 : digitAt 10 p 0 = 9)
    (ham : digitAt 10 p m = 4) (hqm : digitAt 10 q m = 4) : p = 5 * 10 ^ m - 1 := by
  have hdig := c1_section6 p m q hp hdec hm4 hq hrev h0 ham hqm
  have hall : forall i, i < m -> digitAt 10 p i = 9 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exact h0
    · rcases Nat.lt_or_ge i (m / 2 + 1) with hlt | hge
      · exact (hdig i h (by omega)).1
      · have h2 := (hdig (m - i) (by omega) (by omega)).2
        rwa [Nat.sub_sub_self (by omega)] at h2
  have hmod : forall k, k <= m -> p % 10 ^ k = 10 ^ k - 1 := by
    intro k
    induction k with
    | zero => intro _; simpa using Nat.mod_one p
    | succ k ih =>
        intro hk
        have hstep := c1_mod_pow_succ p k
        rw [ih (by omega), hall k (by omega)] at hstep
        have hW : 1 <= 10 ^ k := by
          have h0 : 0 < 10 ^ k := pow_pos (by norm_num) k
          omega
        rw [hstep, pow_succ]
        omega
  have hpm := hmod m le_rfl
  have hdiv : p / 10 ^ m = 4 := by
    have hp3 := (prove_claim_3 p (m + 1) hp.one_lt.le (by omega)).mp hdec
    have hlt : p < 10 ^ (m + 1) := hp3.2
    rw [<- digitAt_eq_of_lt (by norm_num) hlt]
    exact ham
  have hfin := Nat.div_add_mod p (10 ^ m)
  rw [hdiv, hpm] at hfin
  have hpos : 1 <= 10 ^ m := by
    have h0 : 0 < 10 ^ m := pow_pos (by norm_num) m
    omega
  omega

/-- Section 6 applied to the claim_1 hypothesis bundle: under the standing assumptions of
Section 5 with decLen q = m + 1, necessarily p = 5 * 10^m - 1. -/
theorem c1_section6_bundle (p m f q beta : Nat) (hp : Nat.Prime p) (hv : isVP 10 p)
    (hdec : decLen p = m + 1) (hm4 : 4 <= m) (hplt : p < revB 10 p)
    (hcomp : ¬ Nat.Prime (revB 10 p)) (hfac : revB 10 p = f * q ^ beta)
    (hq : Nat.Prime q) (hb1 : 1 <= beta) (hdvd : q ^ beta ∣ revB 10 p)
    (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m + 1) : p = 5 * 10 ^ m - 1 := by
  obtain ⟨hLf, hbeta1, hfac', hf2, hq3, hvfeq, hfin, hreveven⟩ :=
    c1_section5_pre p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  obtain ⟨hf2eq, ham, ha0, hbm, hb0⟩ :=
    c1_section5_digits p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  have hv2 : vFun 2 = 2 := c1_vFun_prime 2 (by norm_num)
  have hq2 : q = p - 2 := by
    rw [hf2eq, hv2] at hvfeq
    omega
  have hrev2 : revB 10 p = 2 * q := by
    rw [hfac', hf2eq]
  exact c1_section6_p p m q hp hdec hm4 hq2 hrev2 ha0 ham hbm

/-!
# Section 3 setup and the last step of the forward direction

The opening of the paper's Section 3 (right after (3.1)) derives the two extra hypotheses
that Sections 4-6 use throughout, from `p = v p = v(r(p))` and Lemma 2.7:

* if `r(p) < p`, then `v(r(p)) <= r(p) < p = v(r(p))`, impossible, so `r(p) > p`;
* if `r(p)` were prime, then `v(r(p)) = r(p) > p`, again impossible, so `r(p)` is composite.

`c1_section3_setup` formalises exactly these two steps in `claim_1`'s own terms, so the
`hplt` / `hcomp` hypotheses of the Sections 4-6 bundle are no longer extra assumptions.

With those in place the last line of the forward direction is immediate and needs no
further property of `v`: Sections 5-6 give `r(p) = 2 q` with `q = p - 2` and
`p = 5 * 10^m - 1`, hence `5 * 10^m - 3 = q`; and `q` is prime because the Section 3
setup *chooses* `q` as the largest prime factor of `r(p)` (`Nat.Prime q` is a hypothesis of
the whole bundle, e.g. of `claim_11` .. `claim_14`).  In other words the primality of
`5 * 10^m - 3` is not an additional fact about `v` or about `isVP`: it is literally the
primality of the paper's `q`, transported across `q = p - 2`.
-/

/-- `vFun 0 = 0` (the support of the factorization of `0` is empty). -/
theorem c1_vFun_zero : vFun 0 = 0 := by
  simp [vFun]

/-- Section 3 setup: for a prime v-palindrome, `r(p) > p` and `r(p)` is composite. -/
theorem c1_section3_setup (p : Nat) (hp : Nat.Prime p) (hv : isVP 10 p) :
    p < revB 10 p ∧ ¬ Nat.Prime (revB 10 p) := by
  obtain ⟨-, -, -, hne, hvv⟩ := hv
  have hpv : vFun p = p := c1_vFun_prime p hp
  have hrv : vFun (revB 10 p) = p := by rw [<- hvv, hpv]
  have hrne : revB 10 p ≠ 0 := by
    intro h
    rw [h, c1_vFun_zero] at hrv
    have h2 := hp.two_le
    omega
  have hrpos : 1 <= revB 10 p := Nat.one_le_iff_ne_zero.mpr hrne
  have hle : vFun (revB 10 p) <= revB 10 p := (prove_claim_8 (revB 10 p) hrpos).1
  have hlep : p <= revB 10 p := by omega
  have hlt : p < revB 10 p := lt_of_le_of_ne hlep hne
  refine ⟨hlt, ?_⟩
  intro hpr
  have hrv2 : vFun (revB 10 p) = revB 10 p := c1_vFun_prime (revB 10 p) hpr
  have heq : p = revB 10 p := hrv.symm.trans hrv2
  exact hne heq

/-- The last step of the forward direction: under the Sections 5-6 bundle,
`5 * 10^m - 3` is prime.  It equals the bundle's `q`, the largest prime factor of `r(p)`. -/
theorem c1_section6_bundle_prime (p m f q beta : Nat) (hp : Nat.Prime p) (hv : isVP 10 p)
    (hdec : decLen p = m + 1) (hm4 : 4 <= m) (hplt : p < revB 10 p)
    (hcomp : ¬ Nat.Prime (revB 10 p)) (hfac : revB 10 p = f * q ^ beta)
    (hq : Nat.Prime q) (hb1 : 1 <= beta) (hdvd : q ^ beta ∣ revB 10 p)
    (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m + 1) : Nat.Prime (5 * 10 ^ m - 3) := by
  have hp5 : p = 5 * 10 ^ m - 1 :=
    c1_section6_bundle p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  obtain ⟨-, -, -, -, -, hvfeq, -, -⟩ :=
    c1_section5_pre p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  obtain ⟨hf2eq, -, -, -, -⟩ :=
    c1_section5_digits p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell
  have hv2 : vFun 2 = 2 := c1_vFun_prime 2 (by norm_num)
  have hq2 : q = p - 2 := by
    rw [hf2eq, hv2] at hvfeq
    omega
  have h10 : 1 <= 10 ^ m := by
    have h0 : 0 < 10 ^ m := pow_pos (by norm_num) m
    omega
  have hqe : q = 5 * 10 ^ m - 3 := by omega
  rwa [<- hqe]

/-- The forward direction, as far as the Sections 3-6 bundle reaches it: under the bundle,
`p = 5 * 10^m - 1` and `5 * 10^m - 3` is prime. -/
theorem c1_forward_of_bundle (p m f q beta : Nat) (hp : Nat.Prime p) (hv : isVP 10 p)
    (hdec : decLen p = m + 1) (hm4 : 4 <= m) (hplt : p < revB 10 p)
    (hcomp : ¬ Nat.Prime (revB 10 p)) (hfac : revB 10 p = f * q ^ beta)
    (hq : Nat.Prime q) (hb1 : 1 <= beta) (hdvd : q ^ beta ∣ revB 10 p)
    (hmaxdvd : ¬ (q ^ (beta + 1) ∣ revB 10 p))
    (hmaxq : forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q)
    (hell : decLen q = m + 1) :
    ∃ m : Nat, 4 <= m ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 3) :=
  ⟨m, hm4,
    c1_section6_bundle p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hell,
    c1_section6_bundle_prime p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
      hmaxq hell⟩

/-- Section 3 setup, completed: in the setting of (3.2), `r(p) = f * q^beta` where `q`
is the largest prime factor of `r(p)` and `q^beta` is the highest power of `q` dividing
`r(p)`.  `q` is `r(p).maxPrimeFac` and `beta` its exponent in the factorization of `r(p)`. -/
theorem c1_section3_factor (p : Nat) (hp : Nat.Prime p) (hv : isVP 10 p) :
    ∃ f q beta : Nat, revB 10 p = f * q ^ beta ∧ Nat.Prime q ∧ 1 <= beta ∧
      q ^ beta ∣ revB 10 p ∧ ¬ (q ^ (beta + 1) ∣ revB 10 p) ∧
      (forall s : Nat, Nat.Prime s -> s ∣ revB 10 p -> s <= q) := by
  obtain ⟨hplt, -⟩ := c1_section3_setup p hp hv
  have hpr : 2 <= p := hp.two_le
  have h2 : 1 < revB 10 p := by omega
  have h0 : revB 10 p ≠ 0 := by omega
  have hq : Nat.Prime (revB 10 p).maxPrimeFac := Nat.prime_maxPrimeFac_of_one_lt h2
  have hdvd : (revB 10 p).maxPrimeFac ^ (revB 10 p).factorization (revB 10 p).maxPrimeFac ∣
      revB 10 p := (hq.pow_dvd_iff_le_factorization h0).mpr le_rfl
  have hb1 : 1 <= (revB 10 p).factorization (revB 10 p).maxPrimeFac := by
    have h1 : (revB 10 p).maxPrimeFac ^ 1 ∣ revB 10 p := by
      simpa using Nat.maxPrimeFac_dvd (n := revB 10 p)
    simpa using ((hq.pow_dvd_iff_le_factorization h0).mp h1)
  refine ⟨revB 10 p / (revB 10 p).maxPrimeFac ^ (revB 10 p).factorization (revB 10 p).maxPrimeFac,
    (revB 10 p).maxPrimeFac, (revB 10 p).factorization (revB 10 p).maxPrimeFac,
    (Nat.div_mul_cancel hdvd).symm, hq, hb1, hdvd, ?_, ?_⟩
  · intro hcon
    have hle := (hq.pow_dvd_iff_le_factorization h0).mp hcon
    omega
  · intro s hs hsd
    exact Nat.le_maxPrimeFac h0 hs hsd

/-- The decimal length of the paper's `q` is at most `m + 1`: it is a divisor of `r(p)`,
and `r(p)` has `m + 1` digits. -/
theorem c1_decLen_q_le (p m q beta : Nat) (hdec : decLen p = m + 1) (hp2 : 2 <= p)
    (hplt : p < revB 10 p) (hqq : 2 <= q) (hdvd : q ^ beta ∣ revB 10 p) (hb1 : 1 <= beta) :
    decLen q <= m + 1 := by
  have hrevlt : revB 10 p < 10 ^ (m + 1) := c1_revB_lt p m hdec
  have hrpos : 1 <= revB 10 p := by omega
  have hq1 : q <= q ^ beta := by
    have h := Nat.pow_le_pow_right (show 0 < q by omega) hb1
    simpa using h
  have hq2 : q ^ beta <= revB 10 p := Nat.le_of_dvd (by omega) hdvd
  have hqr : q <= revB 10 p := le_trans hq1 hq2
  have hmono : decLen q <= decLen (revB 10 p) := prove_claim_2 q (revB 10 p) hqr
  have hrevdec : decLen (revB 10 p) = m + 1 := c1_decLen_revB_eq p m hdec hp2 hplt hrevlt
  omega

/-- The forward direction of Theorem 1.1, reduced to the paper's finite check: there are no
prime v-palindromes of fewer than 5 decimal digits (Section 3, checked by computer there,
stated here as the hypothesis `5 <= decLen p`).

With `m = decLen p - 1` the Section 3 bundle is fed to Section 4 (`decLen q = 1`, `= 2`,
`3 <= decLen q <= m - 1`, `= m` are all contradictory) and then to Sections 5-6
(`decLen q = m + 1`), which gives `p = 5 * 10^m - 1` and the primality of `5 * 10^m - 3`. -/
theorem c1_forward_of_five_digits (p : Nat) (hp : Nat.Prime p) (hv : isVP 10 p)
    (h5 : 5 <= decLen p) :
    ∃ m : Nat, 4 <= m ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 3) := by
  obtain ⟨hplt, hcomp⟩ := c1_section3_setup p hp hv
  obtain ⟨f, q, beta, hfac, hq, hb1, hdvd, hmaxdvd, hmaxq⟩ := c1_section3_factor p hp hv
  set m := decLen p - 1 with hmdef
  have hdec : decLen p = m + 1 := by omega
  have hm4 : 4 <= m := by omega
  have hqle : decLen q <= m + 1 :=
    c1_decLen_q_le p m q beta hdec hp.two_le hplt hq.two_le hdvd hb1
  have hell : decLen q = m + 1 := by
    rcases Nat.lt_or_ge (decLen q) (m + 1) with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge (decLen q) 1 with h0 | h0
      · -- decLen q = 0 is impossible for a prime q
        have hq0 : q = 0 := by
          by_contra hne
          have hpos := c1_decLen_pos q (by omega)
          omega
        have hq2' := hq.two_le
        omega
      rcases Nat.lt_or_ge (decLen q) 2 with h1 | h1
      · exact c1_section4_ell_one_contra p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
          hdvd hmaxdvd hmaxq (by omega)
      rcases Nat.lt_or_ge (decLen q) 3 with h2 | h2
      · exact c1_section4_ell_two_contra p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
          hdvd hmaxdvd hmaxq (by omega)
      rcases Nat.lt_or_ge (decLen q) m with h3 | h3
      · exact c1_section4_ell_mid_contra p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
          hdvd hmaxdvd hmaxq (by omega) (by omega)
      · exact c1_section4_ell_m_contra p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
          hdvd hmaxdvd hmaxq (by omega)
    · omega
  exact c1_forward_of_bundle p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd
    hmaxq hell

/-! ### A kernel-reducible factorisation / primality / v-value toolkit -/

/-- Least divisor of n in [k, ...) below sqrt n, else n itself.
The recursion is structural on the fuel f, so the kernel can reduce it. -/
def minDivAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, k =>
    if n % k = 0 then k
    else if k * k > n then n
    else minDivAux n f (k + 1)

/-- Kernel-reducible primality test: n ≥ 2 and no divisor is found below sqrt n. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && (minDivAux n n 2 == n)

/-- Prime factor list of n, built by trial division with fuel. -/
def facAux (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | f + 1 =>
    if n < 2 then []
    else minDivAux n n 2 :: facAux (n / minDivAux n n 2) f

/-- Kernel-reducible version of vFun. -/
def vFunC (n : ℕ) : ℕ :=
  let l := facAux n n
  ∑ q ∈ l.toFinset, (q + if 1 < l.count q then l.count q else 0)

/-- Kernel-reducible version of isVP. -/
def isVPb (b n : ℕ) : Bool :=
  decide (2 ≤ b) && decide (1 ≤ n) && decide (¬ b ∣ n) && decide (n ≠ revB b n) &&
    (vFunC n == vFunC (revB b n))

/-- The finite check: no p < N is a prime v-palindrome in base 10. -/
def okBelow (N : ℕ) : Bool := (List.range N).all (fun p => !(isPrimeB p && isVPb 10 p))

/-! ### Correctness of the primality test -/

/-- For n ≥ 2, either minFac n = n (n is prime) or minFac n * minFac n ≤ n. -/
theorem minFac_eq_or_sq_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.minFac n = n ∨ Nat.minFac n * Nat.minFac n ≤ n := by
  have hnpos : 0 < n := by omega
  have hne1 : n ≠ 1 := by omega
  have hmd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hmle : Nat.minFac n ≤ n := Nat.minFac_le hnpos
  rcases lt_or_eq_of_le hmle with hlt | heq
  · right
    have hc : Nat.minFac n * (n / Nat.minFac n) = n := Nat.mul_div_cancel' hmd
    have hpos : 0 < n / Nat.minFac n := by
      rcases Nat.eq_zero_or_pos (n / Nat.minFac n) with h0 | h0
      · rw [h0, Nat.mul_zero] at hc
        omega
      · exact h0
    have hne : n / Nat.minFac n ≠ 1 := by
      intro h1
      rw [h1, Nat.mul_one] at hc
      omega
    have hc2 : 2 ≤ n / Nat.minFac n := by omega
    have hcd : n / Nat.minFac n ∣ n := ⟨Nat.minFac n, by rw [Nat.mul_comm]; exact hc.symm⟩
    have hle : Nat.minFac n ≤ n / Nat.minFac n := Nat.minFac_le_of_dvd hc2 hcd
    calc Nat.minFac n * Nat.minFac n
        ≤ Nat.minFac n * (n / Nat.minFac n) := Nat.mul_le_mul_left _ hle
      _ = n := hc
  · exact Or.inl heq

/-- minDivAux finds the least divisor: the main invariant, by induction on the fuel. -/
theorem minDivAux_spec (n : ℕ) (hn : 2 ≤ n) :
    ∀ fuel k, 2 ≤ k → k ≤ Nat.minFac n → Nat.minFac n - k + 1 ≤ fuel →
      minDivAux n fuel k = Nat.minFac n := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk2 hkle hfuel
    omega
  | succ f ih =>
    intro k hk2 hkle hfuel
    rw [minDivAux]
    by_cases hmod : n % k = 0
    · rw [if_pos hmod]
      have hkd : k ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hle := Nat.minFac_le_of_dvd hk2 hkd
      omega
    · rw [if_neg hmod]
      have hkm : k < Nat.minFac n := by
        rcases lt_or_eq_of_le hkle with h | h
        · exact h
        · exfalso
          apply hmod
          rw [h]
          exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      by_cases hlt : k * k > n
      · rw [if_pos hlt]
        have hsq := minFac_eq_or_sq_le n hn
        have hne : ¬ Nat.minFac n * Nat.minFac n ≤ n := by
          intro hc
          have hkk : k * k < Nat.minFac n * Nat.minFac n := by nlinarith
          omega
        have hmn : Nat.minFac n = n := by
          rcases hsq with h | h
          · exact h
          · exact absurd h hne
        omega
      · rw [if_neg hlt]
        exact ih (k + 1) (by omega) (by omega) (by omega)

/-- minDivAux n n 2 computes Nat.minFac n for n ≥ 2. -/
theorem minDivAux_eq_minFac (n : ℕ) (hn : 2 ≤ n) : minDivAux n n 2 = Nat.minFac n := by
  have hne1 : n ≠ 1 := by omega
  have hm2 : 2 ≤ Nat.minFac n := (Nat.minFac_prime hne1).two_le
  have hmle : Nat.minFac n ≤ n := Nat.minFac_le (by omega)
  exact minDivAux_spec n hn n 2 (by omega) (by omega) (by omega)

/-- The primality test is correct. -/
theorem isPrimeB_spec (n : ℕ) : isPrimeB n = true ↔ Nat.Prime n := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, hEq⟩
    have hspec : minDivAux n n 2 = Nat.minFac n := minDivAux_eq_minFac n h2
    have hmn : Nat.minFac n = n := by
      rw [← hspec]
      exact beq_iff_eq.mp hEq
    exact Nat.prime_def_minFac.mpr ⟨h2, hmn⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    have hspec : minDivAux n n 2 = Nat.minFac n := minDivAux_eq_minFac n hp.two_le
    rw [hspec, hp.minFac_eq]
    exact beq_iff_eq.mpr rfl

/-! ### Correctness of the factorisation -/

theorem facAux_spec_aux : ∀ (fuel n : ℕ), n ≤ fuel + 1 → facAux n fuel = Nat.primeFactorsList n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h1 : n ≤ 1 := by omega
    interval_cases n
    · rw [facAux, Nat.primeFactorsList_zero]
    · rw [facAux, Nat.primeFactorsList_one]
  | succ f ih =>
    intro n hn
    by_cases hn2 : n < 2
    · have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with h | h
      · subst h
        rw [facAux, if_pos (by omega : 0 < 2), Nat.primeFactorsList_zero]
      · subst h
        rw [facAux, if_pos (by omega : 1 < 2), Nat.primeFactorsList_one]
    · have hn2' : 2 ≤ n := by omega
      have hfac : minDivAux n n 2 = Nat.minFac n := minDivAux_eq_minFac n hn2'
      rw [facAux, if_neg hn2, hfac]
      rcases n with _ | _ | k
      · omega
      · omega
      · rw [Nat.primeFactorsList_add_two k]
        have hne1 : k + 2 ≠ 1 := by omega
        have hm1 : 1 < Nat.minFac (k + 2) := (Nat.minFac_prime hne1).one_lt
        have hlt : (k + 2) / Nat.minFac (k + 2) < k + 2 := Nat.div_lt_self (by omega) hm1
        congr 1
        exact ih ((k + 2) / Nat.minFac (k + 2)) (by omega)

theorem facAux_spec (n : ℕ) : facAux n n = Nat.primeFactorsList n :=
  facAux_spec_aux n n (by omega)

/-- The computed v function agrees with the module's vFun. -/
theorem vFunC_eq (n : ℕ) : vFunC n = vFun n := by
  unfold vFunC vFun
  rw [facAux_spec n, Nat.support_factorization]
  simp only [Nat.primeFactors]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [Nat.primeFactorsList_count_eq]

/-- The Boolean predicate agrees with isVP. -/
theorem isVPb_spec (b n : ℕ) : isVPb b n = true ↔ isVP b n := by
  unfold isVPb isVP
  simp only [Bool.and_eq_true, decide_eq_true_eq, vFunC_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- The finite check, unpacked. -/
theorem okBelow_spec (N : ℕ) (h : okBelow N = true) :
    ∀ p, p < N → Nat.Prime p → ¬ isVP 10 p := by
  intro p hp hprime hv
  have hall := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  have h1 : isPrimeB p = true := (isPrimeB_spec p).mpr hprime
  have h2 : isVPb 10 p = true := (isVPb_spec 10 p).mpr hv
  simpa only [h1, h2, Bool.true_and, Bool.not_true, Bool.false_eq_true] using hall

-- Section 3 of the paper, done by explicit computation: there are no prime
-- v-palindromes in base 10 with fewer than five decimal digits.
theorem c1_no_short_vp : ∀ p, p < 10000 → Nat.Prime p → ¬ isVP 10 p :=
  okBelow_spec 10000 (by decide +kernel)

/-- Consequence used by the forward direction: a prime v-palindrome has at least
five decimal digits. -/
theorem c1_five_le_decLen (p : ℕ) (hp : Nat.Prime p) (hv : isVP 10 p) : 5 ≤ decLen p := by
  by_contra hcon
  have h4 : decLen p ≤ 4 := by omega
  have hlt : p < 10 ^ decLen p := Nat.lt_base_pow_length_digits (by norm_num)
  have hpow : 10 ^ decLen p ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) h4
  have hp10 : p < 10000 := by
    calc p < 10 ^ decLen p := hlt
      _ ≤ 10 ^ 4 := hpow
      _ = 10000 := by norm_num
  exact c1_no_short_vp p hp10 hp hv

-- Converse half of Theorem 1.1 (paper 2307.00770 Section 7):
-- if p = 5*10^m - 1 and p - 2 = 5*10^m - 3 are both prime for some m >= 4,
-- then p is a prime v-palindrome in base 10.
--
-- NOTE: this is only the one direction of claim_1: from the
-- right-hand side to isVP. The forward direction of Theorem 1.1 (paper
-- Sections 3 to 6) is not proved here, so this file must NOT be submitted
-- as a prove of claim_1.

/-- ofDigits 10 of m nines is 10^m - 1. -/
theorem c1_ofDigits_nines (m : ℕ) : Nat.ofDigits 10 (List.replicate m 9) = 10 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have hpos : 0 < 10 ^ k := by positivity
    omega

/-- Decimal digits of 5*10^m - 1 (least significant first): m nines then a 4. -/
theorem c1_digits_five (m : ℕ) :
    Nat.digits 10 (5 * 10 ^ m - 1) = List.replicate m 9 ++ [4] := by
  induction m with
  | zero =>
    have h4 : 5 * 10 ^ 0 - 1 = 4 := by norm_num
    rw [h4, Nat.digits_of_lt 10 4 (by norm_num) (by norm_num)]
    simp
  | succ k ih =>
    have hsplit : 5 * 10 ^ (k + 1) - 1 = 9 + 10 * (5 * 10 ^ k - 1) := by
      have hpos : 0 < 5 * 10 ^ k := by positivity
      rw [pow_succ]
      omega
    rw [hsplit,
      Nat.digits_add 10 (by norm_num) 9 (5 * 10 ^ k - 1) (by norm_num) (Or.inl (by norm_num)),
      ih, List.replicate_succ]
    rfl

/-- Reversing the digits of 5*10^m - 1 gives 2*(5*10^m - 3) (paper (7.1)). -/
theorem c1_revB_five (m : ℕ) :
    revB 10 (5 * 10 ^ m - 1) = 2 * (5 * 10 ^ m - 3) := by
  unfold revB
  rw [c1_digits_five, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, Nat.ofDigits_cons, c1_ofDigits_nines]
  have hpos : 0 < 10 ^ m := by positivity
  omega
/-- The converse direction of Theorem 1.1: primes of the form 5*10^m - 1 with
5*10^m - 3 prime (m >= 4) are prime v-palindromes in base 10. -/
theorem c1_converse :
    ∀ p : ℕ,
      (Nat.Prime p ∧ ∃ m : ℕ, 4 ≤ m ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 3)) →
        Nat.Prime p ∧ isVP 10 p := by
  intro p hp
  obtain ⟨hpp, m, hm4, hp_eq, hq_prime⟩ := hp
  subst hp_eq
  have hpow : 10 ^ 4 ≤ 10 ^ m := by
    have h : 10 ^ m = 10 ^ 4 * 10 ^ (m - 4) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h]
    have h1 : 1 ≤ 10 ^ (m - 4) := by
      have h2 : 0 < 10 ^ (m - 4) := pow_pos (by norm_num) _
      omega
    calc 10 ^ 4 = 10 ^ 4 * 1 := (Nat.mul_one _).symm
      _ ≤ 10 ^ 4 * 10 ^ (m - 4) := Nat.mul_le_mul_left _ h1
  have hq_ne_two : 5 * 10 ^ m - 3 ≠ 2 := by omega
  have hq_odd : Odd (5 * 10 ^ m - 3) := by
    rcases hq_prime.eq_two_or_odd' with h | h
    · exact absurd h hq_ne_two
    · exact h
  have hcop : Nat.Coprime 2 (5 * 10 ^ m - 3) :=
    (Nat.coprime_two_left (n := 5 * 10 ^ m - 3)).mpr hq_odd
  have hpv : vFun (5 * 10 ^ m - 1) = 5 * 10 ^ m - 1 := by
    unfold vFun
    rw [hpp.factorization, Finsupp.support_single _ (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have hqv : vFun (5 * 10 ^ m - 3) = 5 * 10 ^ m - 3 := by
    unfold vFun
    rw [hq_prime.factorization, Finsupp.support_single _ (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have h2v : vFun 2 = 2 := by
    unfold vFun
    rw [Nat.prime_two.factorization, Finsupp.support_single _ (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have h2qv : vFun (2 * (5 * 10 ^ m - 3)) = 2 + (5 * 10 ^ m - 3) := by
    rw [vFun_mul_coprime 2 (5 * 10 ^ m - 3) hcop, h2v, hqv]
  have hveq :
      vFun (5 * 10 ^ m - 1)
        = vFun (revB 10 (5 * 10 ^ m - 1)) := by
    rw [c1_revB_five, h2qv, hpv]
    omega
  have hp_odd : Odd (5 * 10 ^ m - 1) := by
    rcases hpp.eq_two_or_odd' with h | h
    · omega
    · exact h
  have h2nd : ¬ 2 ∣ 5 * 10 ^ m - 1 := by
    obtain ⟨k, hk⟩ := hp_odd
    intro hdvd
    obtain ⟨k', hk'⟩ := hdvd
    omega
  have h10nd : ¬ 10 ∣ 5 * 10 ^ m - 1 := by
    intro h10
    exact h2nd (dvd_trans (by norm_num : (2 : ℕ) ∣ 10) h10)
  have hne : 5 * 10 ^ m - 1 ≠ revB 10 (5 * 10 ^ m - 1) := by
    rw [c1_revB_five]
    omega
  refine ⟨hpp, ?_⟩
  unfold isVP
  exact ⟨by norm_num, by omega, h10nd, hne, hveq⟩

-- Section 3 finite verification plus the paper's Sections 4-7 give Theorem 1.1.
theorem prove_claim_1 : claim_1 := by
  intro p
  constructor
  . rintro ⟨hprime, hv⟩
    exact ⟨hprime, c1_forward_of_five_digits p hprime hv (c1_five_le_decLen p hprime hv)⟩
  . rintro ⟨hprime, hm⟩
    exact c1_converse p ⟨hprime, hm⟩

end Audit.A3538
