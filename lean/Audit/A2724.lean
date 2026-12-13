import Mathlib

set_option autoImplicit false

namespace Audit.A2724

open Filter

def claim_1 : Prop :=
  ∀ (alpha : ℝ) (a b : ℕ → ℚ) (d : ℕ → ℕ) (epsilon D : ℝ),
    0 < epsilon → epsilon < 1 →
    (∀ᶠ n in atTop, 0 < |(a n : ℝ)*alpha-(b n : ℝ)| ∧
      |(a n : ℝ)*alpha-(b n : ℝ)| < epsilon^n) →
    (∀ n > 0, 0 < d n ∧ (d n : ℝ) < D^n ∧
      (∃ i : ℤ, (d n : ℚ)*a n = i) ∧
      (∃ j : ℤ, (d n : ℚ)*b n = j)) →
    D*epsilon < 1 → Irrational alpha

theorem prove_claim_1 : claim_1 := by
  intro alpha a b d epsilon D he _ approx denom hDe
  apply (irrational_iff_ne_rational alpha).2
  intro p q nq hrat
  have hD : 0 < D := by
    have h := (denom 1 (by decide)).2.1
    rw [pow_one] at h
    exact (Nat.cast_nonneg (d 1)).trans_lt h
  have limit : Tendsto (fun n : ℕ => |(q : ℝ)| *(D*epsilon)^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hD.le he.le) hDe).const_mul (|(q : ℝ)|)
  have small := limit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have posN : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop _
  obtain ⟨n, hn, err, less⟩ := (posN.and (approx.and small)).exists
  obtain ⟨hd,hbound,⟨i,hi⟩,⟨j,hj⟩⟩ := denom n hn
  have hi' : (d n : ℝ)*(a n : ℝ) = i := by exact_mod_cast hi
  have hj' : (d n : ℝ)*(b n : ℝ) = j := by exact_mod_cast hj
  have nq' : (q : ℝ) ≠ 0 := by exact_mod_cast nq
  have hd' : 0 < (d n : ℝ) := by exact_mod_cast hd
  have hq : 0 < |(q : ℝ)| := abs_pos.mpr nq'
  let z : ℤ := i*p-j*q
  have zEq : (z : ℝ) = (d n : ℝ)*(q : ℝ)*((a n : ℝ)*alpha-(b n : ℝ)) := by
    push_cast [z]
    rw [← hi', ← hj', hrat]
    field_simp
  have absEq : |(z : ℝ)| =
      (d n : ℝ)*|(q : ℝ)| *|(a n : ℝ)*alpha-(b n : ℝ)| := by
    rw [zEq, abs_mul, abs_mul, abs_of_pos hd']
  have absPos : 0 < |(z : ℝ)| := by
    rw [absEq]
    exact mul_pos (mul_pos hd' hq) err.1
  have absSmall : |(z : ℝ)| < 1 := by
    rw [absEq]
    calc
      _ < (d n : ℝ)*|(q : ℝ)| *epsilon^n :=
        mul_lt_mul_of_pos_left err.2 (mul_pos hd' hq)
      _ < |(q : ℝ)| *(D*epsilon)^n := by
        rw [mul_pow]
        calc
          _ = (d n : ℝ)* (|(q : ℝ)| *epsilon^n) := by ring
          _ < D^n * (|(q : ℝ)| *epsilon^n) :=
            mul_lt_mul_of_pos_right hbound (mul_pos hq (pow_pos he _))
          _ = _ := by ring
      _ < 1 := less
  have lower : (1 : ℤ) ≤ |z| := by
    have hp : (0 : ℤ) < |z| := by exact_mod_cast absPos
    omega
  exact (not_le_of_gt absSmall) (by exact_mod_cast lower)

def commonLCM (n : ℕ) : ℤ :=
  ((Finset.range n).lcm (fun i => i+1) : ℕ)

def paperEquation (n : ℕ) (a b k : ℤ) : Prop :=
  commonLCM n * a - 2 * commonLCM n * b = -k*b

def claim_2 : Prop :=
  ∃ (n : ℕ) (a b k : ℤ), 0 < b ∧ b ≤ (n : ℤ) ∧
    1 ≤ k ∧ k ≤ commonLCM n-1 ∧ commonLCM n ∣ k*b ∧
    paperEquation n a b k

theorem prove_claim_2 : claim_2 := by
  refine ⟨4,7,4,3,by decide,by decide,by decide,?_,?_,?_⟩
  · decide
  · decide
  · unfold paperEquation
    decide

def claim_3 : Prop :=
  ∀ a b : ℤ, 0 < b →
    ((∃ k : ℤ, 0 ≤ k ∧ k ≤ 1 ∧ (1 : ℤ) ∣ k*b ∧ paperEquation 1 a b k) ↔
      a = 2*b ∨ a = b)

theorem prove_claim_3 : claim_3 := by
  have one : commonLCM 1 = 1 := by decide
  intro a b _
  simp only [paperEquation, one, one_mul, mul_one, one_dvd, true_and]
  constructor
  · rintro ⟨k,h0,h1,hEq⟩
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> simp_all <;> omega
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,by decide,by ring⟩
    · exact ⟨1,by decide,by decide,by ring⟩

def claim_4 : Prop :=
  ∀ (n : ℕ) (b k : ℤ), 0 < n → 0 < b → b ≤ (n : ℤ) →
    1 ≤ k → k ≤ commonLCM n-1 → ((∃ a : ℤ, paperEquation n a b k) ↔ commonLCM n ∣ k*b)

theorem prove_claim_4 : claim_4 := by
  intro n b k _ _ _ _ _
  constructor
  · rintro ⟨a,ha⟩
    unfold paperEquation at ha
    refine ⟨2*b-a,?_⟩
    linear_combination ha
  · rintro ⟨c,hc⟩
    refine ⟨2*b-c,?_⟩
    unfold paperEquation
    linear_combination hc

end Audit.A2724
