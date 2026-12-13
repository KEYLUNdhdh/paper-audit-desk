import Mathlib

set_option autoImplicit false

namespace Audit.A2908

-- Helper definitions matching the generating functions of arXiv:1604.05601v1

noncomputable def egf_coeff (n : ℕ) (f : PowerSeries ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n f

noncomputable def F_y1 (k : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  ((k.factorial : ℂ)⁻¹) • (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ k

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  egf_coeff n (F_y1 k lam)

noncomputable def F_S (v : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  ((v.factorial : ℂ)⁻¹) • (PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ v

noncomputable def S2 (n v : ℕ) (lam : ℂ) : ℂ :=
  egf_coeff n (F_S v lam)

noncomputable def F_A (x : ℂ) (v : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  F_S v lam * PowerSeries.rescale x (PowerSeries.exp ℂ)

noncomputable def S_arr (n v : ℕ) (x lam : ℂ) : ℂ :=
  egf_coeff n (F_A x v lam)

noncomputable def B_nk (n k : ℕ) : ℂ :=
  (k.factorial : ℂ) * y1 n k 1

noncomputable def F_y2 (k : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  (((2 * k).factorial : ℂ)⁻¹) •
    (PowerSeries.C lam * PowerSeries.exp ℂ +
      PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2) ^ k

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  egf_coeff n (F_y2 k lam)

noncomputable def F_C (k : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  (((2 * k).factorial : ℂ)⁻¹) •
    (PowerSeries.C lam * PowerSeries.exp ℂ +
      PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) - 2) ^ k

noncomputable def T_nk (n k : ℕ) : ℂ :=
  egf_coeff (2 * n) (F_C k 1)

noncomputable def F_L (k : ℕ) (a b : ℂ) : PowerSeries ℂ :=
  (PowerSeries.rescale a (PowerSeries.exp ℂ) + PowerSeries.rescale b (PowerSeries.exp ℂ)) ^ k

noncomputable def L_nk (n k : ℕ) (a b : ℂ) : ℂ :=
  egf_coeff n (F_L k a b)

noncomputable def fib_int (m : ℤ) (a b : ℝ) : ℝ :=
  (a ^ m - b ^ m) / (a - b)

noncomputable def moment_Sn (n r : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (k : ℝ) ^ r * x ^ k * (1 - x) ^ (n - k)

noncomputable def G_E_neg (k : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  (PowerSeries.C (2 : ℂ)⁻¹ * (PowerSeries.C lam * PowerSeries.exp ℂ + 1)) ^ k

noncomputable def E_neg (n k : ℕ) (lam : ℂ) : ℂ :=
  egf_coeff n (G_E_neg k lam)

noncomputable def F_P1_neg (x : ℂ) (k : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  G_E_neg k lam * PowerSeries.rescale x (PowerSeries.exp ℂ)

noncomputable def E_neg_poly (n k : ℕ) (x lam : ℂ) : ℂ :=
  egf_coeff n (F_P1_neg x k lam)

noncomputable def F_N_neg (k : ℕ) (lam : ℂ) : PowerSeries ℂ :=
  (PowerSeries.C (2 : ℂ)⁻¹ *
    (PowerSeries.C lam * PowerSeries.exp ℂ +
      PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))) ^ k

noncomputable def E_star_neg (n k : ℕ) (lam : ℂ) : ℂ :=
  egf_coeff n (F_N_neg k lam)

-- Claims (faithful as printed)

def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 0 < n →
    y1 n k lam = ((k.factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

def claim_2 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    (k : ℂ) ^ n * lam ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) * (l.factorial : ℂ) * y1 n l lam

def claim_3 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    S2 n k (lam ^ 2) = ((k.factorial : ℂ) / (2 : ℂ) ^ n) *
      ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * S2 l k lam * y1 (n - l) k lam

def claim_4 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    S2 n k (lam ^ 3) =
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (Nat.choose n l : ℂ) * (Nat.choose k j : ℂ) *
          (lam ^ (2 * k - 2 * j) * (j.factorial : ℂ) / (3 : ℂ) ^ n) *
          y1 l j lam * S_arr (n - l) k ((2 * k - 2 * j : ℕ) : ℂ) lam

def claim_5 : Prop :=
  ∀ (d k : ℕ) (m : Fin (d + 1) → ℚ), 0 < d → m ⟨0, Nat.succ_pos d⟩ ≠ 0 →
    ∑ v : Fin d, (m v.castSucc : ℂ) * B_nk (d - v.1) k =
      (2 : ℂ) ^ ((k : ℤ) - (d : ℤ)) * (Nat.choose k d : ℂ)

def claim_6 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 0 < k →
    y1 (n + 1) k lam = (k : ℂ) * y1 n k lam - y1 n (k - 1) lam

def claim_7 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 0 < k →
    deriv (fun z : ℂ => y1 n k z) lam =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * y1 j (k - 1) lam

def claim_8 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 0 < k →
    lam * deriv (fun z : ℂ => y1 n k z) lam = (k : ℂ) * y1 n k lam - y1 n (k - 1) lam

def claim_9 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y2 n k lam = (((2 * k).factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) * (((2 * (l : ℤ) - (j : ℤ)) : ℂ)) ^ n *
            lam ^ (2 * (l : ℤ) - (j : ℤ))

def claim_10 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y2 n k lam = ((k.factorial : ℂ) / ((2 * k).factorial : ℂ)) *
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ) * y1 l j lam * y1 (n - l) (k - j) lam⁻¹

def claim_11 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y1 n (2 * k) lam = lam ^ k *
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * (k : ℂ) ^ (n - j) * y2 j k lam

def claim_12 : Prop :=
  ∀ (n k : ℕ),
    y2 n k 1 = (((2 * k).factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) * (((2 * (l : ℤ) - (j : ℤ)) : ℂ)) ^ n

def claim_13 : Prop :=
  (∀ (n k : ℕ),
    y2 n k 1 = (((2 * k).factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) * (((2 * (l : ℤ) - (j : ℤ)) : ℂ)) ^ (2 * n)) ∧
  (∀ (n k : ℕ),
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
      ∑ l ∈ Finset.range (j + 1),
        (Nat.choose j l : ℂ) * (((2 * (l : ℤ) - (j : ℤ)) : ℂ)) ^ (2 * n + 1) = 0)

def claim_14 : Prop :=
  ∀ (n k : ℕ),
    ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * (-(k : ℂ)) ^ (n - j) * y1 j (2 * k) 1 =
      ((k.factorial : ℂ) / ((2 * k).factorial : ℂ)) *
        ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - j) * (Nat.choose n j : ℂ) *
          ∑ v ∈ Finset.range (k + 1), y1 j v 1 * y1 (n - j) (k - v) 1

def claim_15 : Prop :=
  ∀ (A : ℕ → ℕ → ℂ), Summable (Function.uncurry A) →
    (∑' n : ℕ, ∑' k : ℕ, A n k) = ∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)

def claim_16 : Prop :=
  ∀ (n k : ℕ),
    y1 n (2 * k) 1 =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.choose n (2 * j) : ℂ) * (k : ℂ) ^ (n - 2 * j) * y2 j k 1

def claim_17 : Prop :=
  ∀ (a b c : ℝ), a + b = 1 → a * b = -1 → (a - b) / 2 = c → c = Real.sqrt 5 / 2 →
    ∀ (n k : ℕ),
      L_nk n k (a : ℂ) (b : ℂ) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * ((2 * j).factorial : ℂ) * (-2 : ℂ) ^ (k - j) *
            ∑ m ∈ Finset.range (n / 2 + 1),
              (Nat.choose n (2 * m) : ℂ) * (c : ℂ) ^ (2 * m) * y2 m j 1 *
                ((k : ℂ) / 2) ^ (n - 2 * m)

def claim_18 : Prop :=
  ∀ (a b c : ℝ), a + b = 1 → a * b = -1 → (a - b) / 2 = c → c = Real.sqrt 5 / 2 →
    ∀ (n k : ℕ),
      L_nk n k (a : ℂ) (b : ℂ) =
        (k.factorial : ℂ) *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℂ) * (2 * (c : ℂ)) ^ (n - j) * y1 (n - j) k 1 *
              ((fib_int (j : ℤ) a b : ℂ) * ((a : ℂ) - 2 * (c : ℂ) * (k : ℂ) ^ j) +
                (fib_int ((j : ℤ) - 1) a b : ℂ))

def claim_19 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 0 < k → lam ≠ 0 →
    y2 (n + 1) k lam = (k : ℂ) * y2 n k lam - y2 n (k - 1) lam -
      lam⁻¹ * ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℂ) * (-1 : ℂ) ^ (n - j) * y2 j (k - 1) lam

def claim_20 : Prop :=
  ∀ (n k : ℕ) (lam t : ℂ), 0 < k → lam ≠ 0 →
    deriv (fun _ : ℂ => y2 n k lam) t =
      lam * y2 n k lam - (lam / ((k : ℂ) * (2 * (k : ℂ) - 1))) * y2 n (k - 1) lam

def claim_21 : Prop :=
  ∀ (n k : ℕ),
    T_nk n k = (2 : ℂ) ^ (-(n : ℤ)) * ((2 * k).factorial : ℂ) *
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * y2 j k 1 * T_nk (n - j) k

def claim_22 : Prop :=
  ∀ (n r : ℕ), 2 ≤ n → 1 < r →
    y1 r n 1 = ((2 : ℂ) ^ n / (n.factorial : ℂ)) * (moment_Sn n r (1 / 2) : ℂ)

def claim_23 : Prop :=
  ∀ (n r : ℕ),
    (∫ x in (0 : ℝ)..1, moment_Sn n r x) =
      (Polynomial.aeval ((n + 1 : ℕ) : ℝ) (Polynomial.bernoulli (r + 1)) -
        Polynomial.aeval (0 : ℝ) (Polynomial.bernoulli (r + 1))) /
        (((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ))

def claim_24 : Prop :=
  ∀ (n k : ℕ) (lam t : ℂ) (B_neg : ℕ → ℕ → ℂ), lam ≠ 0 →
    (∀ m ≤ k, (PowerSeries.C lam⁻¹ * PowerSeries.exp ℂ - 1) ^ m =
      PowerSeries.X ^ m * PowerSeries.mk (fun r => B_neg r m / (r.factorial : ℂ))) →
    E_star_neg n k lam * (t ^ n / (n.factorial : ℂ)) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) *
        (if k ≤ n + j then
          ∑ l ∈ Finset.range (n + j - k + 1),
            (-1 : ℂ) ^ (n + j - k - l) * (Nat.choose (n + j - k) l : ℂ) *
              (2 : ℂ) ^ ((j : ℤ) - (k : ℤ)) * (Nat.descFactorial n (k - j) : ℂ) *
              E_neg l j lam * B_neg (n + j - k - l) (k - j)
        else 0)

def claim_25 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    E_neg n k lam = (k.factorial : ℂ) * (2 : ℂ) ^ (-(k : ℤ)) * y1 n k lam

def claim_26 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y2 n k lam = ((2 : ℂ) ^ k / ((2 * k).factorial : ℂ)) *
      ∑ l ∈ Finset.range (k + 1), (Nat.choose k l : ℂ) * E_star_neg n l lam

def claim_27 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), lam ≠ 0 →
    y2 n k lam = ((-1 : ℂ) ^ n * (2 : ℂ) ^ (n + k) / ((2 * k).factorial : ℂ)) *
      ∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : ℂ) * lam ^ (-(l : ℤ)) * E_neg_poly n l (-(l : ℂ) / 2) (lam ^ 2)

def claim_28 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 2 ≤ k →
    y1 (n + 2) k lam = (k : ℂ) * y1 n k lam + y1 n (k - 2) lam - y1 n (k - 1) lam +
      2 * (k : ℂ) * ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * E_neg l 1 lam * y1 (n - l) k lam

-- Shared E.G.F. helper lemmas

theorem egf_coeff_smul (n : ℕ) (c : ℂ) (f : PowerSeries ℂ) :
    egf_coeff n (c • f) = c * egf_coeff n f := by
  simp only [egf_coeff, map_smul, smul_eq_mul]
  ring

theorem egf_coeff_C_mul (n : ℕ) (c : ℂ) (f : PowerSeries ℂ) :
    egf_coeff n (PowerSeries.C c * f) = c * egf_coeff n f := by
  simp only [egf_coeff, PowerSeries.coeff_C_mul]
  ring

theorem egf_coeff_add (n : ℕ) (f g : PowerSeries ℂ) :
    egf_coeff n (f + g) = egf_coeff n f + egf_coeff n g := by
  simp only [egf_coeff, map_add, mul_add]

theorem egf_coeff_sub (n : ℕ) (f g : PowerSeries ℂ) :
    egf_coeff n (f - g) = egf_coeff n f - egf_coeff n g := by
  simp only [egf_coeff, map_sub, mul_sub]

theorem egf_coeff_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → PowerSeries ℂ) :
    egf_coeff n (∑ i ∈ s, f i) = ∑ i ∈ s, egf_coeff n (f i) := by
  simp only [egf_coeff, map_sum, Finset.mul_sum]

theorem egf_coeff_rescale (n : ℕ) (a : ℂ) (f : PowerSeries ℂ) :
    egf_coeff n (PowerSeries.rescale a f) = a ^ n * egf_coeff n f := by
  simp only [egf_coeff, PowerSeries.coeff_rescale]
  ring

theorem egf_coeff_exp (n : ℕ) (a : ℂ) :
    egf_coeff n (PowerSeries.rescale a (PowerSeries.exp ℂ)) = a ^ n := by
  rw [egf_coeff_rescale, egf_coeff, PowerSeries.coeff_exp]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [hfac]

theorem rescale_C (a c : ℂ) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_rescale]
  | succ n => simp [PowerSeries.coeff_rescale]

theorem egf_coeff_mul (n : ℕ) (f g : PowerSeries ℂ) :
    egf_coeff n (f * g) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * egf_coeff j f * egf_coeff (n - j) g := by
  unfold egf_coeff
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (n.factorial : ℂ) = (Nat.choose n j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) := by
    have hnat : Nat.choose n j * j.factorial * (n - j).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hle
    exact_mod_cast hnat.symm
  rw [hchoose]
  ring

theorem egf_coeff_derivative (n : ℕ) (f : PowerSeries ℂ) :
    egf_coeff n (PowerSeries.derivative f) = egf_coeff (n + 1) f := by
  unfold egf_coeff
  rw [PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem rescale_exp_pow (a : ℂ) (k : ℕ) :
    (PowerSeries.rescale a (PowerSeries.exp ℂ)) ^ k =
      PowerSeries.rescale ((k : ℂ) * a) (PowerSeries.exp ℂ) := by
  induction k with
  | zero =>
    simp [PowerSeries.rescale_zero]
  | succ k ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add]
    congr 1
    push_cast
    ring

theorem exp_pow_add_rescale (a : ℂ) (k : ℕ) :
    (PowerSeries.exp ℂ) ^ k * PowerSeries.rescale a (PowerSeries.exp ℂ) =
      PowerSeries.rescale ((k : ℂ) + a) (PowerSeries.exp ℂ) := by
  rw [PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.exp_mul_exp_eq_exp_add]

theorem y1_eq_sum (n k : ℕ) (lam : ℂ) :
    y1 n k lam = ((k.factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j := by
  unfold y1 F_y1
  rw [egf_coeff_smul, add_pow, egf_coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, mul_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp]
  rw [show PowerSeries.C (lam ^ j) * PowerSeries.rescale (j : ℂ) (PowerSeries.exp ℂ) *
      (Nat.choose k j : PowerSeries ℂ) =
      PowerSeries.C ((Nat.choose k j : ℂ) * lam ^ j) *
        PowerSeries.rescale (j : ℂ) (PowerSeries.exp ℂ) by
    rw [map_mul, map_natCast]; ring]
  rw [egf_coeff_C_mul, egf_coeff_exp]
  ring

theorem y2_eq_sum (n k : ℕ) (lam : ℂ) (hlam : lam ≠ 0) :
    y2 n k lam = (((2 * k).factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℂ) * (((2 * (l : ℤ) - (j : ℤ)) : ℂ)) ^ n *
            lam ^ (2 * (l : ℤ) - (j : ℤ)) := by
  unfold y2 F_y2
  rw [egf_coeff_smul]
  congr 1
  rw [add_pow, egf_coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_pow, Finset.sum_mul, Finset.sum_mul, egf_coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hpow : (PowerSeries.C lam * PowerSeries.exp ℂ) ^ l *
      (PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) ^ (j - l) =
      PowerSeries.C (lam ^ (2 * (l : ℤ) - (j : ℤ))) *
        PowerSeries.rescale ((2 * (l : ℤ) - (j : ℤ)) : ℂ) (PowerSeries.exp ℂ) := by
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp, rescale_exp_pow]
    have hmul : PowerSeries.C (lam ^ l) * PowerSeries.rescale (l : ℂ) (PowerSeries.exp ℂ) *
        (PowerSeries.C (lam⁻¹ ^ (j - l)) *
          PowerSeries.rescale (((j - l : ℕ) : ℂ) * (-1 : ℂ)) (PowerSeries.exp ℂ)) =
        PowerSeries.C (lam ^ l * lam⁻¹ ^ (j - l)) *
          (PowerSeries.rescale (l : ℂ) (PowerSeries.exp ℂ) *
            PowerSeries.rescale (((j - l : ℕ) : ℂ) * (-1 : ℂ)) (PowerSeries.exp ℂ)) := by
      rw [map_mul]; ring
    rw [hmul, PowerSeries.exp_mul_exp_eq_exp_add]
    have hlam_pow : lam ^ l * lam⁻¹ ^ (j - l) = lam ^ (2 * (l : ℤ) - (j : ℤ)) := by
      rw [inv_pow, ← zpow_natCast lam l, ← zpow_natCast lam (j - l), ← zpow_neg,
        ← zpow_add₀ hlam]
      congr 1
      omega
    have harg : (l : ℂ) + ((j - l : ℕ) : ℂ) * (-1 : ℂ) = ((2 * (l : ℤ) - (j : ℤ)) : ℂ) := by
      have hsub : ((j - l : ℕ) : ℂ) = (j : ℂ) - (l : ℂ) := Nat.cast_sub hlj
      rw [hsub]
      push_cast
      ring
    rw [hlam_pow, harg]
  have hterm : (PowerSeries.C lam * PowerSeries.exp ℂ) ^ l *
      (PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) ^ (j - l) *
      (Nat.choose j l : PowerSeries ℂ) * (2 : PowerSeries ℂ) ^ (k - j) *
      (Nat.choose k j : PowerSeries ℂ) =
      PowerSeries.C ((Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) * (Nat.choose j l : ℂ) *
        lam ^ (2 * (l : ℤ) - (j : ℤ))) *
        PowerSeries.rescale ((2 * (l : ℤ) - (j : ℤ)) : ℂ) (PowerSeries.exp ℂ) := by
    rw [hpow]
    have h2 : (2 : PowerSeries ℂ) ^ (k - j) = PowerSeries.C ((2 : ℂ) ^ (k - j)) := by
      rw [map_pow, map_ofNat]
    rw [h2, map_mul, map_mul, map_mul, map_natCast, map_natCast]
    ring
  rw [hterm, egf_coeff_C_mul, egf_coeff_exp]
  ring

theorem L_nk_eq_sum (n k : ℕ) (a b : ℂ) :
    L_nk n k a b = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℂ) * ((j : ℂ) * a + ((k - j : ℕ) : ℂ) * b) ^ n := by
  unfold L_nk F_L
  rw [add_pow, egf_coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rescale_exp_pow, rescale_exp_pow, PowerSeries.exp_mul_exp_eq_exp_add]
  rw [show PowerSeries.rescale ((j : ℂ) * a + ((k - j : ℕ) : ℂ) * b) (PowerSeries.exp ℂ) *
      (Nat.choose k j : PowerSeries ℂ) =
      PowerSeries.C (Nat.choose k j : ℂ) *
        PowerSeries.rescale ((j : ℂ) * a + ((k - j : ℕ) : ℂ) * b) (PowerSeries.exp ℂ) by
    rw [map_natCast]; ring]
  rw [egf_coeff_C_mul, egf_coeff_exp]

-- Proofs and Refutations of claim_1 .. claim_28

theorem prove_claim_1 : claim_1 := by
  intro n k lam _
  exact y1_eq_sum n k lam

theorem prove_claim_2 : claim_2 := by
  intro n k lam
  have hps : PowerSeries.C (lam ^ k) * PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) =
      ∑ l ∈ Finset.range (k + 1),
        PowerSeries.C ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) * (l.factorial : ℂ)) * F_y1 l lam := by
    have h1 : (PowerSeries.C lam * PowerSeries.exp ℂ) ^ k =
        PowerSeries.C (lam ^ k) * PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) := by
      rw [mul_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp]
    rw [← h1]
    have hsub : PowerSeries.C lam * PowerSeries.exp ℂ =
        (PowerSeries.C lam * PowerSeries.exp ℂ + 1) + (-1 : PowerSeries ℂ) := by ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold F_y1
    have hfac : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [Algebra.smul_def]
    change (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ l * (-1 : PowerSeries ℂ) ^ (k - l) *
      (Nat.choose k l : PowerSeries ℂ) =
      PowerSeries.C ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) * (l.factorial : ℂ)) *
        (PowerSeries.C ((l.factorial : ℂ)⁻¹) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ l)
    rw [← mul_assoc, ← map_mul]
    have hcancel : (-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) * (l.factorial : ℂ) * (l.factorial : ℂ)⁻¹ =
        (-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) := by
      rw [mul_assoc, mul_inv_cancel₀ hfac, mul_one]
    rw [hcancel, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have h := congrArg (egf_coeff n) hps
  rw [egf_coeff_C_mul, egf_coeff_exp, egf_coeff_sum] at h
  calc (k : ℂ) ^ n * lam ^ k
      = lam ^ k * (k : ℂ) ^ n := by ring
    _ = ∑ l ∈ Finset.range (k + 1),
          egf_coeff n (PowerSeries.C ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) * (l.factorial : ℂ)) *
            F_y1 l lam) := h
    _ = ∑ l ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ) * (l.factorial : ℂ) * y1 n l lam := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [egf_coeff_C_mul]
      rfl

theorem prove_claim_3 : claim_3 := by
  intro n k lam
  have hps : PowerSeries.rescale (2 : ℂ) (F_S k (lam ^ 2)) =
      (k.factorial : ℂ) • (F_S k lam * F_y1 k lam) := by
    unfold F_S F_y1
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    change PowerSeries.rescale (2 : ℂ) (PowerSeries.C ((k.factorial : ℂ)⁻¹) *
        (PowerSeries.C (lam ^ 2) * PowerSeries.exp ℂ - 1) ^ k) =
      PowerSeries.C (k.factorial : ℂ) *
        (PowerSeries.C ((k.factorial : ℂ)⁻¹) * (PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ k *
          (PowerSeries.C ((k.factorial : ℂ)⁻¹) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ k))
    rw [map_mul, rescale_C, map_pow, map_sub, map_mul, rescale_C, map_one]
    have hexp2 : PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) = (PowerSeries.exp ℂ) ^ 2 := by
      have := PowerSeries.exp_pow_eq_rescale_exp (A := ℂ) 2
      simpa using this.symm
    rw [hexp2]
    have hdiff : PowerSeries.C (lam ^ 2) * PowerSeries.exp ℂ ^ 2 - 1 =
        (PowerSeries.C lam * PowerSeries.exp ℂ - 1) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1) := by
      rw [map_pow]; ring
    rw [hdiff, mul_pow]
    have hcancel : PowerSeries.C (k.factorial : ℂ) * PowerSeries.C ((k.factorial : ℂ)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hfac, map_one]
    calc PowerSeries.C ((k.factorial : ℂ)⁻¹) *
          ((PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ k *
            (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ k)
        = (PowerSeries.C (k.factorial : ℂ) * PowerSeries.C ((k.factorial : ℂ)⁻¹)) *
            PowerSeries.C ((k.factorial : ℂ)⁻¹) *
            ((PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ k *
              (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ k) := by rw [hcancel, one_mul]
      _ = _ := by ring
  have h := congrArg (egf_coeff n) hps
  rw [egf_coeff_rescale, egf_coeff_smul, egf_coeff_mul] at h
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hdiv : S2 n k (lam ^ 2) =
      ((k.factorial : ℂ) * ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * S2 l k lam * y1 (n - l) k lam) / (2 : ℂ) ^ n := by
    rw [eq_div_iff h2]
    calc S2 n k (lam ^ 2) * (2 : ℂ) ^ n
        = (2 : ℂ) ^ n * egf_coeff n (F_S k (lam ^ 2)) := by unfold S2; ring
      _ = (k.factorial : ℂ) * ∑ l ∈ Finset.range (n + 1),
            (Nat.choose n l : ℂ) * egf_coeff l (F_S k lam) * egf_coeff (n - l) (F_y1 k lam) := h
      _ = _ := rfl
  rw [hdiv]
  ring

theorem prove_claim_4 : claim_4 := by
  intro n k lam
  have hps : PowerSeries.rescale (3 : ℂ) (F_S k (lam ^ 3)) =
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.C ((Nat.choose k j : ℂ) * (j.factorial : ℂ) * lam ^ (2 * k - 2 * j)) *
          (F_y1 j lam * F_A ((2 * k - 2 * j : ℕ) : ℂ) k lam) := by
    unfold F_S F_A F_y1
    rw [Algebra.smul_def]
    change PowerSeries.rescale (3 : ℂ) (PowerSeries.C ((k.factorial : ℂ)⁻¹) *
        (PowerSeries.C (lam ^ 3) * PowerSeries.exp ℂ - 1) ^ k) = _
    rw [map_mul, rescale_C, map_pow, map_sub, map_mul, rescale_C, map_one]
    have hexp3 : PowerSeries.rescale (3 : ℂ) (PowerSeries.exp ℂ) = (PowerSeries.exp ℂ) ^ 3 := by
      have := PowerSeries.exp_pow_eq_rescale_exp (A := ℂ) 3
      simpa using this.symm
    rw [hexp3]
    have hcube : PowerSeries.C (lam ^ 3) * PowerSeries.exp ℂ ^ 3 - 1 =
        (PowerSeries.C lam * PowerSeries.exp ℂ - 1) *
          ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) +
            PowerSeries.C (lam ^ 2) * PowerSeries.exp ℂ ^ 2) := by
      rw [map_pow, map_pow]; ring
    rw [hcube, mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    unfold F_S
    rw [Algebra.smul_def, Algebra.smul_def]
    have h2kj : 2 * (k - j) = 2 * k - 2 * j := by omega
    have hpow2 : (PowerSeries.C (lam ^ 2) * PowerSeries.exp ℂ ^ 2) ^ (k - j) =
        PowerSeries.C (lam ^ (2 * k - 2 * j)) *
          PowerSeries.rescale ((2 * k - 2 * j : ℕ) : ℂ) (PowerSeries.exp ℂ) := by
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, h2kj, PowerSeries.exp_pow_eq_rescale_exp]
    rw [hpow2]
    change PowerSeries.C ((k.factorial : ℂ)⁻¹) *
      ((PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ k *
        ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ j *
          (PowerSeries.C (lam ^ (2 * k - 2 * j)) *
            PowerSeries.rescale ((2 * k - 2 * j : ℕ) : ℂ) (PowerSeries.exp ℂ)) *
          (Nat.choose k j : PowerSeries ℂ))) =
      PowerSeries.C ((Nat.choose k j : ℂ) * (j.factorial : ℂ) * lam ^ (2 * k - 2 * j)) *
        (PowerSeries.C ((j.factorial : ℂ)⁻¹) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ j *
          (PowerSeries.C ((k.factorial : ℂ)⁻¹) * (PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ k *
            PowerSeries.rescale ((2 * k - 2 * j : ℕ) : ℂ) (PowerSeries.exp ℂ)))
    have hcancel : PowerSeries.C ((Nat.choose k j : ℂ) * (j.factorial : ℂ) * lam ^ (2 * k - 2 * j)) *
        PowerSeries.C ((j.factorial : ℂ)⁻¹) =
        (Nat.choose k j : PowerSeries ℂ) * PowerSeries.C (lam ^ (2 * k - 2 * j)) := by
      rw [← map_mul]
      have h1 : (Nat.choose k j : ℂ) * (j.factorial : ℂ) * lam ^ (2 * k - 2 * j) * (j.factorial : ℂ)⁻¹ =
          (Nat.choose k j : ℂ) * lam ^ (2 * k - 2 * j) := by
        calc (Nat.choose k j : ℂ) * (j.factorial : ℂ) * lam ^ (2 * k - 2 * j) * (j.factorial : ℂ)⁻¹
            = (Nat.choose k j : ℂ) * lam ^ (2 * k - 2 * j) * ((j.factorial : ℂ) * (j.factorial : ℂ)⁻¹) := by ring
          _ = (Nat.choose k j : ℂ) * lam ^ (2 * k - 2 * j) := by rw [mul_inv_cancel₀ hjfac, mul_one]
      rw [h1, map_mul, map_natCast]
    calc PowerSeries.C ((k.factorial : ℂ)⁻¹) *
          ((PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ k *
            ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ j *
              (PowerSeries.C (lam ^ (2 * k - 2 * j)) *
                PowerSeries.rescale ((2 * k - 2 * j : ℕ) : ℂ) (PowerSeries.exp ℂ)) *
              (Nat.choose k j : PowerSeries ℂ)))
        = ((Nat.choose k j : PowerSeries ℂ) * PowerSeries.C (lam ^ (2 * k - 2 * j))) *
            ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ j *
              (PowerSeries.C ((k.factorial : ℂ)⁻¹) * (PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ k *
                PowerSeries.rescale ((2 * k - 2 * j : ℕ) : ℂ) (PowerSeries.exp ℂ))) := by ring
      _ = _ := by rw [← hcancel]; ring
  have h := congrArg (egf_coeff n) hps
  rw [egf_coeff_rescale, egf_coeff_sum] at h
  have h3 : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hrew : S2 n k (lam ^ 3) =
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * (j.factorial : ℂ) * lam ^ (2 * k - 2 * j) *
          ∑ l ∈ Finset.range (n + 1),
            (Nat.choose n l : ℂ) * y1 l j lam * S_arr (n - l) k ((2 * k - 2 * j : ℕ) : ℂ) lam) /
        (3 : ℂ) ^ n := by
    rw [eq_div_iff h3]
    calc S2 n k (lam ^ 3) * (3 : ℂ) ^ n
        = (3 : ℂ) ^ n * egf_coeff n (F_S k (lam ^ 3)) := by unfold S2; ring
      _ = ∑ j ∈ Finset.range (k + 1),
            egf_coeff n (PowerSeries.C ((Nat.choose k j : ℂ) * (j.factorial : ℂ) * lam ^ (2 * k - 2 * j)) *
              (F_y1 j lam * F_A ((2 * k - 2 * j : ℕ) : ℂ) k lam)) := h
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [egf_coeff_C_mul, egf_coeff_mul]
        rfl
  rw [hrew, Finset.sum_div]
  simp_rw [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have h1 := h 1 1 (fun _ => (2 : ℚ)) (by norm_num) (by norm_num)
  have hB : B_nk 1 1 = 1 := by
    unfold B_nk
    rw [y1_eq_sum]
    norm_num [Finset.sum_range_succ]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, hB] at h1
  norm_num at h1

theorem prove_claim_6 : claim_6 := by
  intro n k lam hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  change y1 (n + 1) (m + 1) lam = ((m + 1 : ℕ) : ℂ) * y1 n (m + 1) lam - y1 n m lam
  rw [y1_eq_sum, y1_eq_sum, y1_eq_sum]
  have hfac_eq : ((m + 1 : ℕ) : ℂ) * ((m + 1).factorial : ℂ)⁻¹ = (m.factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul]
  rw [← mul_assoc, hfac_eq, ← mul_sub]
  conv_rhs =>
    rw [Finset.sum_range_succ _ (m + 1), Nat.choose_self, Nat.cast_one,
      add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hsub : ∀ j ∈ Finset.range (m + 1),
      (Nat.choose (m + 1) j : ℂ) * (j : ℂ) ^ n * lam ^ j -
        (Nat.choose m j : ℂ) * (j : ℂ) ^ n * lam ^ j =
      (((m + 1 : ℕ) : ℂ)⁻¹) * ((Nat.choose (m + 1) j : ℂ) * (j : ℂ) ^ (n + 1) * lam ^ j) := by
    intro j _
    cases j with
    | zero =>
      simp
    | succ j =>
      have hch1 : (Nat.choose (m + 1) (j + 1) : ℂ) - (Nat.choose m (j + 1) : ℂ) =
          (Nat.choose m j : ℂ) := by
        have hnat : m.choose j + m.choose (j + 1) = (m + 1).choose (j + 1) :=
          (Nat.choose_succ_succ m j).symm
        have hcast : (Nat.choose m j : ℂ) + (Nat.choose m (j + 1) : ℂ) =
            (Nat.choose (m + 1) (j + 1) : ℂ) := by exact_mod_cast hnat
        rw [← hcast]
        ring
      have hch2 : ((m + 1 : ℕ) : ℂ) * (Nat.choose m j : ℂ) =
          (Nat.choose (m + 1) (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) := by
        have hnat : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) := by
          have := Nat.add_one_mul_choose_eq m j
          linarith
        exact_mod_cast hnat
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hch3 : (Nat.choose m j : ℂ) =
          (((m + 1 : ℕ) : ℂ)⁻¹) * ((Nat.choose (m + 1) (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ)) := by
        rw [← hch2, ← mul_assoc, inv_mul_cancel₀ hm1, one_mul]
      calc (Nat.choose (m + 1) (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ n * lam ^ (j + 1) -
            (Nat.choose m (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ n * lam ^ (j + 1)
          = ((Nat.choose (m + 1) (j + 1) : ℂ) - (Nat.choose m (j + 1) : ℂ)) *
              ((j + 1 : ℕ) : ℂ) ^ n * lam ^ (j + 1) := by ring
        _ = (Nat.choose m j : ℂ) * ((j + 1 : ℕ) : ℂ) ^ n * lam ^ (j + 1) := by rw [hch1]
        _ = _ := by rw [hch3, pow_succ]; ring
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hlast : (1 : ℂ) * ((m + 1 : ℕ) : ℂ) ^ n * lam ^ (m + 1) =
      (((m + 1 : ℕ) : ℂ)⁻¹) *
        ((Nat.choose (m + 1) (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (n + 1) * lam ^ (m + 1)) := by
    rw [Nat.choose_self, Nat.cast_one, pow_succ]
    field_simp [hm1]
    ring
  rw [hlast, ← mul_add, ← mul_assoc]
  have hfac2 : (m.factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ)⁻¹ = ((m + 1).factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
  rw [hfac2]
  congr 1
  rw [Finset.sum_range_succ]

theorem hasDerivAt_y1 (n k : ℕ) (lam : ℂ) :
    HasDerivAt (fun z : ℂ => y1 n k z)
      (((k.factorial : ℂ)⁻¹) *
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * ((j : ℂ) * lam ^ (j - 1)))
      lam := by
  have heq : (fun z : ℂ => y1 n k z) = fun z : ℂ =>
      ((k.factorial : ℂ)⁻¹) *
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j := by
    ext z; exact y1_eq_sum n k z
  rw [heq]
  have hsum : HasDerivAt
      (fun z : ℂ => ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j)
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * ((j : ℂ) * lam ^ (j - 1)))
      lam := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (hasDerivAt_pow j lam).const_mul ((Nat.choose k j : ℂ) * (j : ℂ) ^ n)
  exact hsum.const_mul ((k.factorial : ℂ)⁻¹)

theorem prove_claim_7 : claim_7 := by
  intro n k lam hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [(hasDerivAt_y1 n (m + 1) lam).deriv]
  have hfac : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((m + 1).factorial : ℂ)⁻¹ *
        ((Nat.choose (m + 1) (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) ^ n *
          (((i + 1 : ℕ) : ℂ) * lam ^ i)) =
      ((m.factorial : ℂ)⁻¹) *
        ((Nat.choose m i : ℂ) * ((i + 1 : ℕ) : ℂ) ^ n * lam ^ i) := by
    intro i _
    have hch : ((Nat.choose (m + 1) (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ)) =
        ((m + 1 : ℕ) : ℂ) * (Nat.choose m i : ℂ) := by
      have hnat : (m + 1).choose (i + 1) * (i + 1) = (m + 1) * m.choose i := by
        rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm]
      exact_mod_cast hnat
    have hfac_eq : ((m + 1).factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((m + 1 : ℕ) : ℂ)⁻¹,
        mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), mul_one]
    calc ((m + 1).factorial : ℂ)⁻¹ *
          ((Nat.choose (m + 1) (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) ^ n *
            (((i + 1 : ℕ) : ℂ) * lam ^ i))
        = ((m + 1).factorial : ℂ)⁻¹ *
            ((Nat.choose (m + 1) (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ)) *
            (((i + 1 : ℕ) : ℂ) ^ n * lam ^ i) := by ring
      _ = ((m + 1).factorial : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) *
            ((Nat.choose m i : ℂ) * ((i + 1 : ℕ) : ℂ) ^ n * lam ^ i) := by rw [hch]; ring
      _ = _ := by rw [hfac_eq]
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.range (m + 1),
        ((m + 1).factorial : ℂ)⁻¹ *
          ((Nat.choose (m + 1) (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) ^ n *
            (((i + 1 : ℕ) : ℂ) * lam ^ i))
      = ∑ i ∈ Finset.range (m + 1),
          ((m.factorial : ℂ)⁻¹) * ((Nat.choose m i : ℂ) * ((i + 1 : ℕ) : ℂ) ^ n * lam ^ i) := by
        refine Finset.sum_congr rfl fun i hi => hterm i hi
    _ = ((m.factorial : ℂ)⁻¹) * ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℂ) * ((i : ℂ) + 1) ^ n * lam ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    _ = ((m.factorial : ℂ)⁻¹) * ∑ i ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℂ) * (Nat.choose m i : ℂ) * (i : ℂ) ^ j * lam ^ i := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_pow, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
    _ = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * y1 j m lam := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [y1_eq_sum, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

theorem prove_claim_8 : claim_8 := by
  intro n k lam hk
  rw [(hasDerivAt_y1 n k lam).deriv]
  have h1 : lam * (((k.factorial : ℂ)⁻¹) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * ((j : ℂ) * lam ^ (j - 1))) =
      y1 (n + 1) k lam := by
    rw [y1_eq_sum]
    rw [← mul_assoc, mul_comm lam, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [h1]
  exact prove_claim_6 n k lam hk

theorem prove_claim_9 : claim_9 := by
  intro n k lam hlam
  exact y2_eq_sum n k lam hlam

theorem prove_claim_10 : claim_10 := by
  intro n k lam _
  have hps : F_y2 k lam = ((k.factorial : ℂ) / ((2 * k).factorial : ℂ)) •
      ∑ j ∈ Finset.range (k + 1),
        F_y1 j lam * PowerSeries.rescale (-1 : ℂ) (F_y1 (k - j) lam⁻¹) := by
    unfold F_y2 F_y1
    have hsplit : PowerSeries.C lam * PowerSeries.exp ℂ +
        PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2 =
        (PowerSeries.C lam * PowerSeries.exp ℂ + 1) +
        (PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 1) := by ring
    rw [hsplit, add_pow, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hresc : PowerSeries.rescale (-1 : ℂ)
        (((k - j).factorial : ℂ)⁻¹ • (PowerSeries.C lam⁻¹ * PowerSeries.exp ℂ + 1) ^ (k - j)) =
        (((k - j).factorial : ℂ)⁻¹) •
          (PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 1) ^ (k - j) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change PowerSeries.rescale (-1 : ℂ)
          (PowerSeries.C (((k - j).factorial : ℂ)⁻¹) * (PowerSeries.C lam⁻¹ * PowerSeries.exp ℂ + 1) ^ (k - j)) =
        PowerSeries.C (((k - j).factorial : ℂ)⁻¹) *
          (PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 1) ^ (k - j)
      rw [map_mul, rescale_C, map_pow, map_add, map_mul, rescale_C, map_one]
    rw [hresc, smul_mul_smul_comm, smul_smul]
    have hch : (Nat.choose k j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
        (k.factorial : ℂ) := by
      have hnat : Nat.choose k j * j.factorial * (k - j).factorial = k.factorial :=
        Nat.choose_mul_factorial_mul_factorial hjk
      exact_mod_cast hnat
    have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hkjf : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hcoef : ((k.factorial : ℂ) / ((2 * k).factorial : ℂ)) *
        (((j.factorial : ℂ)⁻¹) * (((k - j).factorial : ℂ)⁻¹)) =
        (((2 * k).factorial : ℂ)⁻¹) * (Nat.choose k j : ℂ) := by
      rw [← hch]
      field_simp [hjf, hkjf]
    rw [hcoef, Algebra.smul_def, Algebra.smul_def]
    rw [map_mul, map_natCast]
    ring
  have h := congrArg (egf_coeff n) hps
  rw [egf_coeff_smul, egf_coeff_sum] at h
  unfold y2
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [egf_coeff_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [egf_coeff_rescale]
  unfold y1
  ring

theorem prove_claim_11 : claim_11 := by
  intro n k lam hlam
  have hps : F_y1 (2 * k) lam =
      PowerSeries.C (lam ^ k) * PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) * F_y2 k lam := by
    unfold F_y1 F_y2
    rw [Algebra.smul_def, Algebra.smul_def]
    have hprod : (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ (2 * k) =
        PowerSeries.C (lam ^ k) * PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) *
          (PowerSeries.C lam * PowerSeries.exp ℂ +
            PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2) ^ k := by
      rw [pow_mul]
      have h1 : PowerSeries.C (lam ^ k) * PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) =
          (PowerSeries.C lam * PowerSeries.exp ℂ) ^ k := by
        rw [mul_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp]
      rw [h1, ← mul_pow]
      congr 1
      have hexp1 : PowerSeries.exp ℂ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) = 1 := by
        have := PowerSeries.exp_mul_exp_eq_exp_add (A := ℂ) 1 (-1)
        simpa [PowerSeries.rescale_one, PowerSeries.rescale_zero] using this
      have hlam1 : PowerSeries.C lam * PowerSeries.C lam⁻¹ = (1 : PowerSeries ℂ) := by
        rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
      calc (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ 2
          = (PowerSeries.C lam * PowerSeries.exp ℂ) ^ 2 + 2 * (PowerSeries.C lam * PowerSeries.exp ℂ) + 1 := by ring
        _ = (PowerSeries.C lam * PowerSeries.exp ℂ) ^ 2 + 2 * (PowerSeries.C lam * PowerSeries.exp ℂ) +
              (PowerSeries.C lam * PowerSeries.C lam⁻¹) *
                (PowerSeries.exp ℂ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) := by
            rw [hlam1, hexp1, mul_one]
        _ = PowerSeries.C lam * PowerSeries.exp ℂ *
              (PowerSeries.C lam * PowerSeries.exp ℂ +
                PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2) := by ring
    change PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) * (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ (2 * k) =
      PowerSeries.C (lam ^ k) * PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) *
        (PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) *
          (PowerSeries.C lam * PowerSeries.exp ℂ +
            PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2) ^ k)
    rw [hprod]
    ring
  have h := congrArg (egf_coeff n) hps
  unfold y1
  rw [h, mul_assoc, egf_coeff_C_mul, egf_coeff_mul]
  congr 1
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [egf_coeff_exp, Nat.choose_symm hjn, Nat.sub_sub_self hjn]
  unfold y2
  ring

theorem prove_claim_12 : claim_12 := by
  intro n k
  have h := prove_claim_9 n k 1 one_ne_zero
  simpa using h

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  have h1 := h.1 1 1
  have hy : y2 1 1 1 = 0 := by
    rw [y2_eq_sum 1 1 1 one_ne_zero]
    norm_num [Finset.sum_range_succ]
  rw [hy] at h1
  norm_num [Finset.sum_range_succ] at h1

theorem prove_claim_14 : claim_14 := by
  intro n k
  have h1 : y2 n k 1 =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * (-(k : ℂ)) ^ (n - j) * y1 j (2 * k) 1 := by
    have hps : F_y2 k 1 = F_y1 (2 * k) 1 * PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ) := by
      have h11 : F_y1 (2 * k) 1 = PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) * F_y2 k 1 := by
        unfold F_y1 F_y2
        rw [Algebra.smul_def, Algebra.smul_def]
        have hprod : (PowerSeries.C (1 : ℂ) * PowerSeries.exp ℂ + 1) ^ (2 * k) =
            PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) *
              (PowerSeries.C (1 : ℂ) * PowerSeries.exp ℂ +
                PowerSeries.C (1 : ℂ)⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2) ^ k := by
          rw [map_one, one_mul, inv_one, map_one, one_mul, pow_mul,
            ← PowerSeries.exp_pow_eq_rescale_exp, ← mul_pow]
          congr 1
          have hexp1 : PowerSeries.exp ℂ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) = 1 := by
            have := PowerSeries.exp_mul_exp_eq_exp_add (A := ℂ) 1 (-1)
            simpa [PowerSeries.rescale_one, PowerSeries.rescale_zero] using this
          calc (PowerSeries.exp ℂ + 1) ^ 2
              = PowerSeries.exp ℂ ^ 2 + 2 * PowerSeries.exp ℂ + 1 := by ring
            _ = PowerSeries.exp ℂ ^ 2 + 2 * PowerSeries.exp ℂ +
                  PowerSeries.exp ℂ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by rw [hexp1]
            _ = PowerSeries.exp ℂ * (PowerSeries.exp ℂ + PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2) := by ring
        change PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) * (PowerSeries.C (1 : ℂ) * PowerSeries.exp ℂ + 1) ^ (2 * k) =
          PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) *
            (PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) *
              (PowerSeries.C (1 : ℂ) * PowerSeries.exp ℂ +
                PowerSeries.C (1 : ℂ)⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2) ^ k)
        rw [hprod]; ring
      rw [h11]
      have hinv : PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) *
          PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ) = 1 := by
        rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero]
        simp
      calc F_y2 k 1 = 1 * F_y2 k 1 := (one_mul _).symm
        _ = (PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) *
              PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ)) * F_y2 k 1 := by rw [hinv]
        _ = PowerSeries.rescale (k : ℂ) (PowerSeries.exp ℂ) * F_y2 k 1 *
              PowerSeries.rescale (-(k : ℂ)) (PowerSeries.exp ℂ) := by ring
    have h := congrArg (egf_coeff n) hps
    unfold y2
    rw [h, egf_coeff_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [egf_coeff_exp]
    unfold y1
    ring
  have h2 := prove_claim_10 n k 1 one_ne_zero
  rw [h1] at h2
  rw [h2]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inv_one]
  ring

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  let A : ℕ → ℕ → ℂ := fun n k => if n = 0 ∧ k = 1 then 1 else 0
  have hsum : Summable (Function.uncurry A) := by
    have hEq : Function.uncurry A = fun p : ℕ × ℕ => if p = (0, 1) then (1 : ℂ) else 0 := by
      ext ⟨n, k⟩
      simp [Function.uncurry, A, Prod.ext_iff]
    rw [hEq]
    exact (hasSum_ite_eq ((0, 1) : ℕ × ℕ) (1 : ℂ)).summable
  have heq := h A hsum
  have hlhs : (∑' n : ℕ, ∑' k : ℕ, A n k) = 1 := by
    have hinner : ∀ n : ℕ, (∑' k : ℕ, A n k) = if n = 0 then 1 else 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn
        have : (fun k => A 0 k) = fun k => if k = 1 then (1 : ℂ) else 0 := by
          ext k; simp [A]
        rw [this, tsum_ite_eq]
        simp
      · have : (fun k => A n k) = fun _ => (0 : ℂ) := by
          ext k; simp [A, hn]
        rw [this, tsum_zero]
        simp [hn]
    simp_rw [hinner]
    rw [tsum_ite_eq]
  have hrhs : (∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)) = 0 := by
    have hzero : ∀ n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k) = 0 := by
      intro n
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [A]
      split_ifs with hcond
      · omega
      · rfl
    simp_rw [hzero, tsum_zero]
  rw [hlhs, hrhs] at heq
  exact one_ne_zero heq

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  have h1 := h 2 1
  have hy1 : y1 2 2 1 = 3 := by
    rw [y1_eq_sum]
    norm_num [Finset.sum_range_succ]
  have hy20 : y2 0 1 1 = 2 := by
    rw [y2_eq_sum 0 1 1 one_ne_zero]
    norm_num [Finset.sum_range_succ]
  have hy21 : y2 1 1 1 = 0 := by
    rw [y2_eq_sum 1 1 1 one_ne_zero]
    norm_num [Finset.sum_range_succ]
  rw [hy1] at h1
  simp only [show 2 / 2 + 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  rw [hy20, hy21] at h1
  norm_num at h1

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  let a : ℝ := (1 + Real.sqrt 5) / 2
  let b : ℝ := (1 - Real.sqrt 5) / 2
  let c : ℝ := Real.sqrt 5 / 2
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hab1 : a + b = 1 := by dsimp [a, b]; ring
  have hab2 : a * b = -1 := by
    dsimp [a, b]
    nlinarith [hsq]
  have hc : (a - b) / 2 = c := by dsimp [a, b, c]; ring
  have h1 := h a b c hab1 hab2 hc rfl 2 1
  have hL : L_nk 2 1 (a : ℂ) (b : ℂ) = 3 := by
    rw [L_nk_eq_sum]
    norm_num [Finset.sum_range_succ]
    have ha : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab1
    have hb : (a : ℂ) * (b : ℂ) = -1 := by exact_mod_cast hab2
    have hsqc : ((a : ℂ) + (b : ℂ)) ^ 2 = 1 := by rw [ha]; norm_num
    linear_combination hsqc - 2 * hb
  have hy00 : y2 0 0 1 = 1 := by
    rw [y2_eq_sum 0 0 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  have hy10 : y2 1 0 1 = 0 := by
    rw [y2_eq_sum 1 0 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  have hy01 : y2 0 1 1 = 2 := by
    rw [y2_eq_sum 0 1 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  have hy11 : y2 1 1 1 = 0 := by
    rw [y2_eq_sum 1 1 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  rw [hL] at h1
  simp only [show 2 / 2 + 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  rw [hy00, hy10, hy01, hy11] at h1
  norm_num at h1

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  let a : ℝ := (1 + Real.sqrt 5) / 2
  let b : ℝ := (1 - Real.sqrt 5) / 2
  let c : ℝ := Real.sqrt 5 / 2
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hab1 : a + b = 1 := by dsimp [a, b]; ring
  have hab2 : a * b = -1 := by dsimp [a, b]; nlinarith [hsq]
  have hc : (a - b) / 2 = c := by dsimp [a, b, c]; ring
  have hab_sub : a - b = Real.sqrt 5 := by dsimp [a, b]; ring
  have h1 := h a b c hab1 hab2 hc rfl 1 2
  have hL : L_nk 1 2 (a : ℂ) (b : ℂ) = 4 := by
    rw [L_nk_eq_sum]
    norm_num [Finset.sum_range_succ]
    have ha : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab1
    linear_combination 4 * ha
  have hy12 : y1 1 2 1 = 2 := by
    rw [y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hy02 : y1 0 2 1 = 2 := by
    rw [y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hf0 : fib_int 0 a b = 0 := by simp [fib_int]
  have hf1 : fib_int 1 a b = 1 := by
    simp only [fib_int, zpow_one]
    exact div_self (by rw [hab_sub]; exact ne_of_gt hsqrt_pos)
  have hfm1 : fib_int (-1) a b = 1 := by
    simp only [fib_int, zpow_neg, zpow_one]
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab2; norm_num at hab2
    have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab2; norm_num at hab2
    have hdiff : a⁻¹ - b⁻¹ = a - b := by
      field_simp [ha0, hb0]
      nlinarith [hab2]
    rw [hdiff]
    exact div_self (by rw [hab_sub]; exact ne_of_gt hsqrt_pos)
  rw [hL] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  norm_num [hy12, hy02, hf0, hf1, hfm1] at h1
  have hreal : (4 : ℝ) = 2 * (2 * c * 2 + 2 * (a - 2 * c * 2)) := by
    have hre := congrArg Complex.re h1
    simpa [Complex.add_re, Complex.mul_re, Complex.sub_re] using hre
  have hsqrt_eq : Real.sqrt 5 = -1 := by
    dsimp [a, c] at hreal
    linarith
  linarith [hsqrt_pos]

theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  have h1 := h 0 2 1 (by norm_num) one_ne_zero
  have hy12 : y2 1 2 1 = 0 := by
    rw [y2_eq_sum 1 2 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  have hy02 : y2 0 2 1 = 2 / 3 := by
    rw [y2_eq_sum 0 2 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  have hy01 : y2 0 1 1 = 2 := by
    rw [y2_eq_sum 0 1 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  simp only [zero_add, Finset.sum_range_one] at h1
  rw [hy12, hy02, hy01] at h1
  norm_num at h1

theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  have h1 := h 2 1 1 0 (by norm_num) one_ne_zero
  rw [deriv_const] at h1
  have hy21 : y2 2 1 1 = 1 := by
    rw [y2_eq_sum 2 1 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  have hy20 : y2 2 0 1 = 0 := by
    rw [y2_eq_sum 2 0 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  simp only [Nat.sub_self] at h1
  rw [hy21, hy20] at h1
  norm_num at h1

theorem refute_claim_21 : ¬ claim_21 := by
  intro h
  have h1 := h 1 1
  have hT01 : T_nk 0 1 = 0 := by
    unfold T_nk F_C
    rw [egf_coeff_smul]
    unfold egf_coeff
    have hcr : PowerSeries.constantCoeff (PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
      simp
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      pow_one, map_sub, map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      hcr, map_ofNat, inv_one]
    norm_num
  have hT11 : T_nk 1 1 = 1 := by
    unfold T_nk F_C
    rw [egf_coeff_smul]
    simp only [show 2 * 1 = 2 by rfl, pow_one, inv_one, map_one, one_mul]
    rw [egf_coeff_sub, egf_coeff_add]
    have h1' : egf_coeff 2 (PowerSeries.exp ℂ) = 1 := by
      have := egf_coeff_exp 2 1
      simpa [PowerSeries.rescale_one] using this
    have h2' : egf_coeff 2 (PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) = 1 := by
      rw [egf_coeff_exp]; norm_num
    have h3' : egf_coeff 2 (2 : PowerSeries ℂ) = 0 := by
      unfold egf_coeff
      have : (2 : PowerSeries ℂ) = PowerSeries.C (2 : ℂ) := by rw [map_ofNat]
      rw [this, PowerSeries.coeff_C]
      simp
    rw [h1', h2', h3']
    norm_num
  have hy01 : y2 0 1 1 = 2 := by
    rw [y2_eq_sum 0 1 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  have hy11 : y2 1 1 1 = 0 := by
    rw [y2_eq_sum 1 1 1 one_ne_zero]; norm_num [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  rw [hT01, hT11, hy01, hy11] at h1
  norm_num at h1

theorem prove_claim_22 : claim_22 := by
  intro n r _ _
  rw [y1_eq_sum]
  unfold moment_Sn
  push_cast
  have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hhalf : (1 / 2 : ℂ) ^ j * (1 - 1 / 2 : ℂ) ^ (n - j) = ((2 : ℂ) ^ n)⁻¹ := by
    have h12 : (1 - (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [one_div, h12, ← pow_add, Nat.add_sub_of_le hjn, inv_pow]
  rw [one_pow, mul_one]
  have hre : (Nat.choose n j : ℂ) * (j : ℂ) ^ r * (1 / 2 : ℂ) ^ j * (1 - 1 / 2 : ℂ) ^ (n - j) =
      (Nat.choose n j : ℂ) * (j : ℂ) ^ r * ((1 / 2 : ℂ) ^ j * (1 - 1 / 2 : ℂ) ^ (n - j)) := by ring
  rw [hre, hhalf]
  calc ((n.factorial : ℂ)⁻¹) * ((Nat.choose n j : ℂ) * (j : ℂ) ^ r)
      = ((2 : ℂ) ^ n * ((2 : ℂ) ^ n)⁻¹) * ((n.factorial : ℂ)⁻¹) *
          ((Nat.choose n j : ℂ) * (j : ℂ) ^ r) := by rw [mul_inv_cancel₀ h2n, one_mul]
    _ = _ := by ring

theorem integral_pow_mul_one_sub_pow (k m : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ m) =
      (((k + m + 1 : ℕ) : ℝ) * (Nat.choose (k + m) k : ℝ))⁻¹ := by
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.choose_self, Nat.cast_one]
    rw [integral_pow]
    norm_num
  | succ m ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 - t) ^ (m + 1)) (-((m + 1 : ℝ) * (1 - x) ^ m)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
        simpa using HasDerivAt.fun_sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id x)
      have h2 := h1.pow (m + 1)
      convert h2 using 1
      push_cast
      ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ (k + 1) / (k + 1 : ℝ)) (x ^ k) x := by
      intro x _
      have h1 := (hasDerivAt_pow (k + 1) x).div_const (k + 1 : ℝ)
      convert h1 using 1
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hk1]
    have hu' : IntervalIntegrable (fun x : ℝ => -((m + 1 : ℝ) * (1 - x) ^ m)) MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hv' : IntervalIntegrable (fun x : ℝ => x ^ k) MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcomm : (∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ (m + 1)) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (m + 1) * x ^ k := by
      refine intervalIntegral.integral_congr fun x _ => mul_comm _ _
    rw [hcomm, hibp]
    have hbnd : (1 - (1 : ℝ)) ^ (m + 1) * ((1 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) -
        (1 - (0 : ℝ)) ^ (m + 1) * ((0 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) = 0 := by
      simp
    rw [hbnd, zero_sub]
    have hneg : (∫ x in (0 : ℝ)..1, -((m + 1 : ℝ) * (1 - x) ^ m) * (x ^ (k + 1) / (k + 1 : ℝ))) =
        -((m + 1 : ℝ) / (k + 1 : ℝ)) * (∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ m) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hneg, neg_mul, neg_neg, ih (k + 1)]
    have hsum_eq : k + 1 + m = k + (m + 1) := by omega
    rw [hsum_eq]
    have hratio : ((k + 1 : ℝ) * (Nat.choose (k + (m + 1)) (k + 1) : ℝ)) =
        ((m + 1 : ℝ) * (Nat.choose (k + (m + 1)) k : ℝ)) := by
      have hnat : (k + 1) * (k + (m + 1)).choose (k + 1) = (m + 1) * (k + (m + 1)).choose k := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ k + (m + 1) by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + (m + 1) by omega)
        have hs1 : k + (m + 1) - (k + 1) = m := by omega
        have hs2 : k + (m + 1) - k = m + 1 := by omega
        rw [hs1] at h1
        rw [hs2] at h2
        have h3 : (k + (m + 1)).choose (k + 1) * ((k + 1) * k.factorial) * m.factorial =
            (k + (m + 1)).choose k * k.factorial * ((m + 1) * m.factorial) := by
          rw [← Nat.factorial_succ k, ← Nat.factorial_succ m, h1, h2]
        have hpos : 0 < k.factorial * m.factorial := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos m)
        nlinarith
      exact_mod_cast hnat
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hkm : ((k + (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc1 : (Nat.choose (k + (m + 1)) (k + 1) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hc0 : (Nat.choose (k + (m + 1)) k : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    field_simp [hk1, hkm, hc1, hc0]
    nlinarith [hratio]

theorem prove_claim_23 : claim_23 := by
  intro n r
  unfold moment_Sn
  have hint_sum : (∫ x in (0 : ℝ)..1,
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (k : ℝ) ^ r * x ^ k * (1 - x) ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        ∫ x in (0 : ℝ)..1, (Nat.choose n k : ℝ) * (k : ℝ) ^ r * (x ^ k * (1 - x) ^ (n - k)) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      refine intervalIntegral.integral_congr fun x _ => by ring
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hint_sum]
  have hsum_eq : (∑ k ∈ Finset.range (n + 1),
      ∫ x in (0 : ℝ)..1, (Nat.choose n k : ℝ) * (k : ℝ) ^ r * (x ^ k * (1 - x) ^ (n - k))) =
      (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow, Nat.add_sub_of_le hkn]
    have hch : (Nat.choose n k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hkn))
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hch, hn1]
  rw [hsum_eq]
  have hbern_q := Polynomial.sum_range_pow_eq_bernoulli_sub (n + 1) r
  have hbern_r : ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ r =
      Polynomial.aeval ((n + 1 : ℕ) : ℝ) (Polynomial.bernoulli (r + 1)) -
        Polynomial.aeval (0 : ℝ) (Polynomial.bernoulli (r + 1)) := by
    have hcast := congrArg (algebraMap ℚ ℝ) hbern_q
    rw [map_mul, map_sum, map_sub, ← Polynomial.bernoulli_eval_zero (r + 1)] at hcast
    have hev1 : algebraMap ℚ ℝ ((Polynomial.bernoulli (r + 1)).eval ((n + 1 : ℕ) : ℚ)) =
        Polynomial.aeval ((n + 1 : ℕ) : ℝ) (Polynomial.bernoulli (r + 1)) := by
      rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_natCast]
    have hev0 : algebraMap ℚ ℝ ((Polynomial.bernoulli (r + 1)).eval (0 : ℚ)) =
        Polynomial.aeval (0 : ℝ) (Polynomial.bernoulli (r + 1)) := by
      rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_zero]
    rw [hev1, hev0] at hcast
    convert hcast using 1
    simp [map_add, map_natCast, map_one, map_pow]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← hbern_r]
  field_simp [hn1, hr1]

theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  let B_neg : ℕ → ℕ → ℂ := fun r m =>
    (m.factorial : ℂ) * (r.factorial : ℂ) / ((r + m).factorial : ℂ) * S2 (r + m) m 1
  have hB : ∀ m ≤ 1, (PowerSeries.C (1 : ℂ)⁻¹ * PowerSeries.exp ℂ - 1) ^ m =
      PowerSeries.X ^ m * PowerSeries.mk (fun r => B_neg r m / (r.factorial : ℂ)) := by
    intro m hm
    rw [inv_one, map_one, one_mul]
    interval_cases m
    · ext r
      simp only [pow_zero, one_mul, PowerSeries.coeff_mk, B_neg, Nat.factorial_zero, Nat.cast_one,
        add_zero]
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hS0 : S2 r 0 1 = if r = 0 then 1 else 0 := by
        unfold S2 F_S egf_coeff
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
        rw [PowerSeries.coeff_one]
        split_ifs with hr
        · subst hr; simp
        · simp
      rw [hS0, PowerSeries.coeff_one]
      split_ifs with hr
      · subst hr; simp
      · simp
    · ext r
      rw [pow_one, pow_one]
      cases r with
      | zero =>
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ r =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        simp only [B_neg, Nat.factorial_one, Nat.cast_one, one_mul]
        have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hr1f : ((r + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
        have hS1 : S2 (r + 1) 1 1 = 1 := by
          unfold S2 F_S egf_coeff
          simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul, map_one, one_mul]
          rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
          simp [hr1f]
        rw [hS1, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
        simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, map_div₀, map_one, map_natCast]
        field_simp [hrf, hr1f]
  have h1 := h 1 1 1 0 B_neg one_ne_zero hB
  have hEstar : E_star_neg 1 1 1 = 0 := by
    unfold E_star_neg F_N_neg
    rw [pow_one, map_one, inv_one, map_one, one_mul, one_mul, egf_coeff_C_mul, egf_coeff_add]
    have he1 : egf_coeff 1 (PowerSeries.exp ℂ) = 1 := by
      have := egf_coeff_exp 1 1; simpa [PowerSeries.rescale_one] using this
    rw [he1, egf_coeff_exp]
    norm_num
  have hE00 : E_neg 0 0 1 = 1 := by
    unfold E_neg G_E_neg egf_coeff; simp
  have hE11 : E_neg 1 1 1 = 1 / 2 := by
    unfold E_neg G_E_neg
    rw [pow_one, map_one, one_mul, egf_coeff_C_mul, egf_coeff_add]
    have he1 : egf_coeff 1 (PowerSeries.exp ℂ) = 1 := by
      have := egf_coeff_exp 1 1; simpa [PowerSeries.rescale_one] using this
    have h1' : egf_coeff 1 (1 : PowerSeries ℂ) = 0 := by
      unfold egf_coeff; simp [PowerSeries.coeff_one]
    rw [he1, h1']; norm_num
  have hB01 : B_neg 0 1 = 1 := by
    simp only [B_neg, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hS1 : S2 1 1 1 = 1 := by
      unfold S2 F_S egf_coeff
      simp [PowerSeries.coeff_exp, PowerSeries.coeff_one]
    rw [hS1]; norm_num
  have hB00 : B_neg 0 0 = 1 := by
    simp only [B_neg, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hS0 : S2 0 0 1 = 1 := by
      unfold S2 F_S egf_coeff; simp
    rw [hS0]; norm_num
  have hB10 : B_neg 1 0 = 0 := by
    simp only [B_neg, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, add_zero]
    have hS10 : S2 1 0 1 = 0 := by
      unfold S2 F_S egf_coeff; simp [PowerSeries.coeff_one]
    rw [hS10]; norm_num
  rw [hEstar] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  norm_num [hE00, hE11, hB01, hB00, hB10] at h1

theorem prove_claim_25 : claim_25 := by
  intro n k lam
  have hps : G_E_neg k lam = ((k.factorial : ℂ) * (2 : ℂ) ^ (-(k : ℤ))) • F_y1 k lam := by
    unfold G_E_neg F_y1
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [mul_pow, ← map_pow, smul_smul, Algebra.smul_def]
    congr 1
    have hcoef : (k.factorial : ℂ) * (2 : ℂ) ^ (-(k : ℤ)) * (k.factorial : ℂ)⁻¹ = ((2 : ℂ)⁻¹) ^ k := by
      rw [zpow_neg, zpow_natCast]
      calc (k.factorial : ℂ) * ((2 : ℂ) ^ k)⁻¹ * (k.factorial : ℂ)⁻¹
          = ((k.factorial : ℂ) * (k.factorial : ℂ)⁻¹) * ((2 : ℂ) ^ k)⁻¹ := by ring
        _ = ((2 : ℂ) ^ k)⁻¹ := by rw [mul_inv_cancel₀ hfac, one_mul]
        _ = ((2 : ℂ)⁻¹) ^ k := (inv_pow (2 : ℂ) k).symm
    rw [hcoef]
    rfl
  have h := congrArg (egf_coeff n) hps
  rw [egf_coeff_smul] at h
  exact h

theorem prove_claim_26 : claim_26 := by
  intro n k lam _
  have hps : F_y2 k lam = ((2 : ℂ) ^ k / ((2 * k).factorial : ℂ)) •
      ∑ l ∈ Finset.range (k + 1), (Nat.choose k l : ℂ) • F_N_neg l lam := by
    unfold F_y2 F_N_neg
    have hbase : PowerSeries.C lam * PowerSeries.exp ℂ +
        PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2 =
        PowerSeries.C (2 : ℂ) *
          (PowerSeries.C (2 : ℂ)⁻¹ *
            (PowerSeries.C lam * PowerSeries.exp ℂ +
              PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) + 1) := by
      have h2 : PowerSeries.C (2 : ℂ) * PowerSeries.C (2 : ℂ)⁻¹ = (1 : PowerSeries ℂ) := by
        rw [← map_mul]; norm_num
      calc PowerSeries.C lam * PowerSeries.exp ℂ +
            PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) + 2
          = 1 * (PowerSeries.C lam * PowerSeries.exp ℂ +
              PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) +
              PowerSeries.C (2 : ℂ) * 1 := by simp [map_ofNat]
        _ = (PowerSeries.C (2 : ℂ) * PowerSeries.C (2 : ℂ)⁻¹) *
              (PowerSeries.C lam * PowerSeries.exp ℂ +
                PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) +
              PowerSeries.C (2 : ℂ) * 1 := by rw [h2]
        _ = _ := by ring
    rw [hbase, mul_pow, ← map_pow, add_pow, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [one_pow, mul_one, smul_smul, Algebra.smul_def, Algebra.smul_def]
    change PowerSeries.C (((2 * k).factorial : ℂ)⁻¹) *
        (PowerSeries.C ((2 : ℂ) ^ k) *
          ((PowerSeries.C (2 : ℂ)⁻¹ *
            (PowerSeries.C lam * PowerSeries.exp ℂ +
              PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))) ^ l *
            (Nat.choose k l : PowerSeries ℂ))) =
      PowerSeries.C ((2 : ℂ) ^ k / ((2 * k).factorial : ℂ) * (Nat.choose k l : ℂ)) *
        (PowerSeries.C (2 : ℂ)⁻¹ *
          (PowerSeries.C lam * PowerSeries.exp ℂ +
            PowerSeries.C lam⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))) ^ l
    rw [div_eq_mul_inv, map_mul, map_mul, map_natCast]
    ring
  have h := congrArg (egf_coeff n) hps
  rw [egf_coeff_smul, egf_coeff_sum] at h
  unfold y2
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [egf_coeff_smul]
  rfl

theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  have h1 := h 1 1 2 (by norm_num)
  have hy2 : y2 1 1 2 = 3 / 4 := by
    rw [y2_eq_sum 1 1 2 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  have hE0 : E_neg_poly 1 0 0 4 = 0 := by
    unfold E_neg_poly F_P1_neg G_E_neg
    rw [pow_zero, one_mul, egf_coeff_exp]
    norm_num
  have hE1 : E_neg_poly 1 1 (-(1 / 2)) 4 = 3 / 4 := by
    unfold E_neg_poly F_P1_neg G_E_neg
    rw [pow_one, mul_assoc, egf_coeff_C_mul, add_mul, one_mul, egf_coeff_add]
    have hmul : PowerSeries.C (4 : ℂ) * PowerSeries.exp ℂ *
        PowerSeries.rescale (-(1 / 2) : ℂ) (PowerSeries.exp ℂ) =
        PowerSeries.C (4 : ℂ) * PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
      rw [mul_assoc]
      congr 1
      have := PowerSeries.exp_mul_exp_eq_exp_add (A := ℂ) 1 (-(1 / 2))
      simp only [PowerSeries.rescale_one, RingHom.id_apply] at this
      rw [this]
      congr 1
      norm_num
    rw [hmul, egf_coeff_C_mul, egf_coeff_exp, egf_coeff_exp]
    norm_num
  rw [hy2] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  norm_num [hE0, hE1] at h1

theorem refute_claim_28 : ¬ claim_28 := by
  intro h
  have h1 := h 1 2 1 (by norm_num)
  have hy32 : y1 3 2 1 = 5 := by rw [y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hy12 : y1 1 2 1 = 2 := by rw [y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hy10 : y1 1 0 1 = 0 := by rw [y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hy11 : y1 1 1 1 = 1 := by rw [y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hy02 : y1 0 2 1 = 2 := by rw [y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hE01 : E_neg 0 1 1 = 1 := by
    rw [prove_claim_25, y1_eq_sum]; norm_num [Finset.sum_range_succ]
  have hE11 : E_neg 1 1 1 = 1 / 2 := by
    rw [prove_claim_25, y1_eq_sum]; norm_num [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  norm_num [hy32, hy12, hy10, hy11, hy02, hE01, hE11] at h1

end Audit.A2908
