import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3567

noncomputable def repAvg (n : ℕ) (mu k : ℝ) : ℝ := (1 / k) * (1 + k / ((n : ℝ) * mu) * Real.log k)

noncomputable def mdsAvg (n : ℕ) (mu k : ℝ) : ℝ :=
  (1 / k) * (1 + (1 / mu) * Real.log ((n : ℝ) / ((n : ℝ) - k)))

noncomputable def uncodedRate (q s : ℝ) : ℝ := q * (1 - s / q)

noncomputable def pOfR (N s q : ℝ) : ℝ := (s - q / N) / (q - q / N)

noncomputable def pOf (n : ℕ) (s q : ℝ) : ℝ := (s - q / (n : ℝ)) / (q - q / (n : ℝ))

noncomputable def codedRate (n : ℕ) (q p : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 n,
    (n.choose i : ℝ) * (q / (n : ℝ)) * (((i : ℝ) - 1) / (n : ℝ)) * p ^ (i - 2) *
      (1 - p) ^ (n - (i - 1))

noncomputable def codedRateClosed (n : ℕ) (q p : ℝ) : ℝ :=
  q / ((n : ℝ) * p) ^ 2 *
    ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2)

def claim_1 : Prop :=
  ∀ (n l : ℕ) (T : Fin l → ℝ), 1 ≤ l → l ≤ n → (∀ i, 1 / (l : ℝ) ≤ T i) →
    ∀ (s : Finset (Fin l)), s.Nonempty → ∀ m : ℝ, (∀ i ∈ s, T i ≤ m) → 1 / (n : ℝ) ≤ m

theorem prove_claim_1 : claim_1 := by
  intro n l T hl hln hT s hs m hm
  obtain ⟨i, hi⟩ := hs
  have h3 : 1 / (n : ℝ) ≤ 1 / (l : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hl) (by exact_mod_cast hln)
  have h2 : T i ≤ m := hm i hi
  linarith [hT i]

lemma log_ge_one_sub_inv (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (x := x⁻¹) (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  simp only [one_div]
  linarith

lemma repAvg_eq (n : ℕ) (mu k : ℝ) (hk : 0 < k) :
    repAvg n mu k = 1 / k + Real.log k / ((n : ℝ) * mu) := by
  unfold repAvg
  have hkne : k ≠ 0 := ne_of_gt hk
  field_simp

def claim_2 : Prop :=
  (∀ (n : ℕ) (mu k : ℝ), 1 ≤ n → 1 ≤ mu → 0 < k → k ≤ (n : ℝ) → repAvg n mu n ≤ repAvg n mu k)
  ∧ (∀ (n v : ℕ) (k : ℝ), 2 ≤ v → 2 ≤ n → 0 < k → k ≤ (n : ℝ) →
      repAvg n (1 / (v : ℝ)) ((1 / (v : ℝ)) * (n : ℝ)) ≤ repAvg n (1 / (v : ℝ)) k
      ∧ repAvg n (1 / (v : ℝ)) ((1 / (v : ℝ)) * (n : ℝ))
          = 1 / ((n : ℝ) * (1 / (v : ℝ))) * (1 + Real.log ((n : ℝ) * (1 / (v : ℝ)))))

theorem prove_claim_2 : claim_2 := by
  constructor
  · intro n mu k hn1 hmu hk hkn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hmu0 : (0 : ℝ) < mu := by linarith
    have hnmu : (0 : ℝ) < (n : ℝ) * mu := by positivity
    rw [repAvg_eq n mu (n : ℝ) hn0, repAvg_eq n mu k hk]
    have hlog : Real.log ((n : ℝ) / k) ≤ (n : ℝ) / k - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log ((n : ℝ) / k) = Real.log (n : ℝ) - Real.log k :=
      Real.log_div (ne_of_gt hn0) (ne_of_gt hk)
    have h1 : Real.log (n : ℝ) - Real.log k ≤ (n : ℝ) / k - 1 := by
      rw [← hsplit]
      exact hlog
    have hpos : (0 : ℝ) ≤ (n : ℝ) / k - 1 := by
      have hr : (1 : ℝ) ≤ (n : ℝ) / k := by
        rw [one_le_div hk]
        exact hkn
      linarith
    have hkey : (Real.log (n : ℝ) - Real.log k) / ((n : ℝ) * mu) ≤ 1 / k - 1 / (n : ℝ) := by
      rw [div_le_iff₀ hnmu]
      have h2 : (1 / k - 1 / (n : ℝ)) * ((n : ℝ) * mu) = mu * ((n : ℝ) / k - 1) := by
        field_simp
      rw [h2]
      linarith [mul_le_mul_of_nonneg_left hmu hpos]
    have e3 : Real.log (n : ℝ) / ((n : ℝ) * mu) - Real.log k / ((n : ℝ) * mu)
        = (Real.log (n : ℝ) - Real.log k) / ((n : ℝ) * mu) := by ring
    linarith
  · intro n v k hv hn hk hkn
    have hv0 : (0 : ℝ) < (v : ℝ) := by
      have h : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    set mu : ℝ := 1 / (v : ℝ) with hmu_def
    set k0 : ℝ := mu * (n : ℝ) with hk0_def
    have hk0pos : (0 : ℝ) < k0 := by rw [hk0_def]; positivity
    have hk0C : k0 = (n : ℝ) * mu := by rw [hk0_def]; ring
    have hlog : Real.log (k0 / k) ≤ k0 / k - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsp : Real.log (k0 / k) = Real.log k0 - Real.log k :=
      Real.log_div (ne_of_gt hk0pos) (ne_of_gt hk)
    constructor
    · rw [repAvg_eq n mu k0 hk0pos, repAvg_eq n mu k hk]
      have hkey : (Real.log k0 - Real.log k) / ((n : ℝ) * mu) ≤ 1 / k - 1 / k0 := by
        rw [← hk0C]
        rw [div_le_iff₀ hk0pos]
        have h2 : (1 / k - 1 / k0) * k0 = k0 / k - 1 := by
          field_simp
        rw [h2, ← hsp]
        exact hlog
      have e3 : Real.log k0 / ((n : ℝ) * mu) - Real.log k / ((n : ℝ) * mu)
          = (Real.log k0 - Real.log k) / ((n : ℝ) * mu) := by ring
      linarith
    · rw [repAvg_eq n mu k0 hk0pos, hk0C]
      field_simp

def claim_3 : Prop :=
  ∀ (n : ℕ) (mu w : ℝ), 2 ≤ n → 0 < mu → w ≤ -1 → w * Real.exp w = -Real.exp (-(mu + 1)) →
    (∀ k : ℝ, 0 < k → k < (n : ℝ) → mdsAvg n mu ((1 + 1 / w) * (n : ℝ)) ≤ mdsAvg n mu k)
    ∧ mdsAvg n mu ((1 + 1 / w) * (n : ℝ)) = -w / (mu * (n : ℝ))

theorem prove_claim_3 : claim_3 := by
  intro n mu w hn hmu hw1 hw2
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set beta : ℝ := -w with hbeta
  have hbetapos : (0 : ℝ) < beta := by rw [hbeta]; linarith
  have hlogbeta : beta - Real.log beta = mu + 1 := by
    have h2 : beta * Real.exp w = Real.exp (-(mu + 1)) := by
      rw [hbeta]
      rw [show -w * Real.exp w = -(w * Real.exp w) by ring, hw2]
      ring
    have h3 := congrArg Real.log h2
    rw [Real.log_mul (ne_of_gt hbetapos) (Real.exp_ne_zero w)] at h3
    simp only [Real.log_exp] at h3
    have hw : w = -beta := by linarith
    linarith
  have hb1 : (1 : ℝ) < beta := by
    have hge : 1 ≤ beta := by rw [hbeta]; linarith
    rcases lt_or_eq_of_le hge with h | h
    · exact h
    · exfalso
      have hlog1 : Real.log beta = 0 := by rw [← h]; simp
      linarith
  have hcw : 1 + 1 / w = 1 - 1 / beta := by
    rw [hbeta]
    field_simp <;> ring
  have hcn : (1 + 1 / w) * (n : ℝ) = (1 - 1 / beta) * (n : ℝ) := by rw [hcw]
  have hratio : (n : ℝ) / ((n : ℝ) - (1 - 1 / beta) * (n : ℝ)) = beta := by
    have hden : (n : ℝ) - (1 - 1 / beta) * (n : ℝ) = (n : ℝ) / beta := by
      field_simp
      ring
    rw [hden]
    field_simp
  have keyB : mdsAvg n mu ((1 + 1 / w) * (n : ℝ)) = beta / (mu * (n : ℝ)) := by
    unfold mdsAvg
    rw [hcn, hratio]
    have hmul : mu + Real.log beta = beta - 1 := by linarith
    have h1 : 1 + 1 / mu * Real.log beta = (mu + Real.log beta) / mu := by
      field_simp <;> ring
    rw [h1, hmul]
    have hc : 1 - 1 / beta = (beta - 1) / beta := by
      field_simp <;> ring
    rw [hc]
    field_simp <;> ring
  constructor
  · intro k hk hkn
    set alpha : ℝ := k / (n : ℝ) with halpha
    have halphapos : (0 : ℝ) < alpha := by rw [halpha]; positivity
    have halpha1 : alpha < 1 := by
      rw [halpha, div_lt_one hn0]
      exact hkn
    have hken : k = alpha * (n : ℝ) := by
      rw [halpha]
      field_simp <;> ring
    have h1a : (0 : ℝ) < 1 - alpha := by linarith
    have hu : (n : ℝ) / ((n : ℝ) - k) = (1 - alpha)⁻¹ := by
      rw [hken]
      field_simp <;> ring
    have eR : mdsAvg n mu k = (mu - Real.log (1 - alpha)) / (alpha * (n : ℝ) * mu) := by
      unfold mdsAvg
      rw [hu, Real.log_inv, hken]
      field_simp <;> ring
    rw [keyB, eR]
    have hkey : beta * alpha ≤ mu - Real.log (1 - alpha) := by
      have hx : (0 : ℝ) < 1 / ((1 - alpha) * beta) := by positivity
      have h := log_ge_one_sub_inv (1 / ((1 - alpha) * beta)) hx
      have e1 : 1 / (1 / ((1 - alpha) * beta)) = (1 - alpha) * beta := by field_simp <;> ring
      have e2 : Real.log (1 / ((1 - alpha) * beta))
          = -Real.log (1 - alpha) - Real.log beta := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt h1a) (ne_of_gt hbetapos)]
        ring
      rw [e1, e2] at h
      linarith
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < mu * (n : ℝ))
      (by positivity : (0 : ℝ) < alpha * (n : ℝ) * mu)]
    have h2 : (0 : ℝ) < (n : ℝ) * mu := by positivity
    have h3 : beta * alpha * ((n : ℝ) * mu) ≤ (mu - Real.log (1 - alpha)) * ((n : ℝ) * mu) :=
      mul_le_mul_of_nonneg_right hkey h2.le
    calc beta * (alpha * (n : ℝ) * mu) = beta * alpha * ((n : ℝ) * mu) := by ring
      _ ≤ (mu - Real.log (1 - alpha)) * ((n : ℝ) * mu) := h3
      _ = (mu - Real.log (1 - alpha)) * (mu * (n : ℝ)) := by ring
  · have hwb : beta = -w := by linarith
    rw [keyB, hwb]

def claim_4 : Prop :=
  ∀ (n : ℕ) (s q : ℝ), 2 ≤ n → pOf n s q ≠ 0 →
    codedRate n q (pOf n s q) = codedRateClosed n q (pOf n s q)

def claim_5 : Prop :=
  ∀ (n : ℕ) (s q : ℝ), 2 ≤ n → 1 ≤ q → s = q / (n : ℝ) →
    codedRate n q (pOf n s q) = uncodedRate q s / 2

theorem prove_claim_5 : claim_5 := by
  intro n s q hn hq hs
  subst hs
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hp : pOf n (q / (n : ℝ)) q = 0 := by
    unfold pOf
    rw [sub_self, zero_div]
  rw [hp]
  have hval : codedRate n q 0 = q * ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    unfold codedRate
    rw [Finset.sum_eq_single 2]
    · have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
      rw [hc2]
      norm_num
      field_simp <;> ring
    · intro i hi hne
      obtain ⟨h2i, hin⟩ := Finset.mem_Icc.mp hi
      have hpos : 0 < i - 2 := by omega
      rw [zero_pow (Nat.ne_of_gt hpos)]
      ring
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hmem
  rw [hval]
  have hrhs : uncodedRate q (q / (n : ℝ)) / 2 = q * ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    unfold uncodedRate
    field_simp <;> ring
  rw [hrhs]

def claim_6 : Prop :=
  ∀ (n : ℕ → ℕ) (s q : ℕ → ℝ),
    Filter.Tendsto (fun j => (n j : ℝ)) Filter.atTop Filter.atTop →
    (∀ j, 2 ≤ n j) →
    (∀ j, 0 < q j) →
    Filter.Tendsto (fun j => (n j : ℝ) / q j) Filter.atTop (nhds 0) →
    (∀ j, 1 / (n j : ℝ) ≤ s j / q j ∧ s j / q j ≤ 1) →
    (∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun j => s j / q j) Filter.atTop (nhds c)) →
    Filter.Tendsto (fun j => codedRateClosed (n j) (q j) (pOfR (n j) (s j) (q j)) *
      ((n j : ℝ) * (s j / q j)) / (q j * (1 - s j / q j))) Filter.atTop (nhds 1)

lemma binom_two (N : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) = 1 := by
  have h := add_pow p (1 - p) N
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  exact (Finset.sum_congr rfl (fun i _ => by ring)).trans h.symm

lemma binom_mean (n : ℕ) (p : ℝ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p := by
  have hn1 : n - 1 + 1 = n := by omega
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, add_zero]
  have hterm : ∀ k ∈ Finset.range n,
      (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)))
        = (n : ℝ) * p * (((n - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k)) := by
    intro k hk
    have hchoose : (((k + 1 : ℕ) : ℝ)) * (n.choose (k + 1) : ℝ)
        = (n : ℝ) * ((n - 1).choose k : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) k
      rw [hn1] at h
      have h2 := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at h2 ⊢
      linarith [h2]
    have hexp : n - (k + 1) = n - 1 - k := by omega
    rw [hchoose, pow_succ, hexp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ k ∈ Finset.range n, ((n - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k) = 1 := by
    have h := binom_two (n - 1) p
    rwa [hn1] at h
  rw [hbin, mul_one]

lemma sum_range_split2 (f : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), f i = f 0 + f 1 + ∑ i ∈ Finset.Icc 2 n, f i := by
  have hstep : ∑ k ∈ Finset.range n, f (k + 1)
      = f 1 + ∑ k ∈ Finset.range (n - 1), f (k + 1 + 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ']
    ring
  have hIcc : ∑ k ∈ Finset.range (n - 1), f (k + 1 + 1) = ∑ i ∈ Finset.Icc 2 n, f i := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one]
    have h2 : n + 1 - 2 = n - 1 := by omega
    simp_rw [h2]
    exact Finset.sum_congr rfl (fun k _ => by congr 1; omega)
  rw [Finset.sum_range_succ', hstep, hIcc]
  ring

lemma core_sum (n : ℕ) (p : ℝ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p - 1 + (1 - p) ^ n := by
  have hmean : ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p := binom_mean n p (by omega)
  have hbin : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) = 1 :=
    binom_two n p
  have hF : ∑ i ∈ Finset.range (n + 1),
      ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) = (n : ℝ) * p - 1 := by
    have e : ∀ i ∈ Finset.range (n + 1),
        ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
          = (i : ℝ) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
            - (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
      intro i hi
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, hmean, hbin]
  have hsplit : ∑ i ∈ Finset.range (n + 1),
      ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = ((0 : ℝ) - 1) * (n.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (n - 0)
        + ((1 : ℝ) - 1) * (n.choose 1 : ℝ) * p ^ 1 * (1 - p) ^ (n - 1)
        + ∑ i ∈ Finset.Icc 2 n, ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
    rw [sum_range_split2 (fun i => ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)) n hn]
    norm_num
  rw [hF] at hsplit
  have h0 : ((0 : ℝ) - 1) * (n.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (n - 0) = -((1 - p) ^ n) := by
    simp
  have h1 : ((1 : ℝ) - 1) * (n.choose 1 : ℝ) * p ^ 1 * (1 - p) ^ (n - 1) = 0 := by
    simp
  rw [h0, h1] at hsplit
  have h2 : ∑ i ∈ Finset.Icc 2 n,
      ((i : ℝ) - 1) * (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = (n : ℝ) * p - 1 + (1 - p) ^ n := by
    linarith
  rw [← h2]
  exact Finset.sum_congr rfl (fun i hi => by ring)

theorem prove_claim_4 : claim_4 := by
  intro n s q hn hp
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set p : ℝ := pOf n s q with hpdef
  have hpp : p ≠ 0 := by rw [hpdef]; exact hp
  have hc1 : codedRate n q p = (q / (n : ℝ) ^ 2) *
      ∑ i ∈ Finset.Icc 2 n,
        (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ (i - 2) * (1 - p) ^ (n - (i - 1)) := by
    unfold codedRate
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by ring)
  have hcore : ∑ i ∈ Finset.Icc 2 n,
      (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ (i - 2) * (1 - p) ^ (n - (i - 1))
      = ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2) / p ^ 2 := by
    have e2 : ∀ i ∈ Finset.Icc 2 n,
        (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ (i - 2) * (1 - p) ^ (n - (i - 1))
          = (1 / p ^ 2) *
            ((n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n + 1 - i)) := by
      intro i hi
      obtain ⟨h2i, hin⟩ := Finset.mem_Icc.mp hi
      have hexp2 : n - (i - 1) = n + 1 - i := by omega
      have hp2 : p ^ i = p ^ (i - 2) * p ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp2, hp2]
      field_simp
    have h1 : ∑ i ∈ Finset.Icc 2 n,
        (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n + 1 - i)
        = (1 - p) * ((n : ℝ) * p - 1 + (1 - p) ^ n) := by
      have e3 : ∀ i ∈ Finset.Icc 2 n,
          (n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n + 1 - i)
            = (1 - p) * ((n.choose i : ℝ) * ((i : ℝ) - 1) * p ^ i * (1 - p) ^ (n - i)) := by
        intro i hi
        obtain ⟨h2i, hin⟩ := Finset.mem_Icc.mp hi
        have h3 : n + 1 - i = (n - i) + 1 := by omega
        rw [h3, pow_succ]
        ring
      rw [Finset.sum_congr rfl e3, ← Finset.mul_sum, core_sum n p hn]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, h1]
    field_simp
    rw [pow_succ]
    ring
  rw [hc1, hcore]
  unfold codedRateClosed
  field_simp

end Audit.A3567
