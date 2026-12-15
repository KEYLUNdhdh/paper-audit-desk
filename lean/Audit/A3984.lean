import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3984

open Finset

noncomputable def ksB (a b : ℂ) : ℂ := Complex.Gamma (a+1) / (Complex.Gamma (b+1) * Complex.Gamma (a-b+1))
def ksOk (z : ℂ) : Prop := ∀ j : ℕ, z ≠ -((j : ℂ) + 1)
def ksReg (a b : ℂ) : Prop := ksOk a ∧ ksOk b ∧ ksOk (a-b)
noncomputable def ksC (k : ℕ) : ℂ := (Nat.choose (2*k) k : ℂ) / ((k : ℂ)+1)
noncomputable def ksN (n k : ℕ) : ℂ := (Nat.choose n k : ℂ)

noncomputable def ksI (u v : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..Real.pi, (Real.cos (x/2) : ℂ)^u * (Real.sin (x/2) : ℂ)^v

noncomputable def ksJ (m : ℕ) (v : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..Real.pi, (Real.cos x : ℂ)^m * (Real.sin x : ℂ)^v

noncomputable def ksM (u v : ℂ) : ℂ :=
  (2:ℂ)^(-u-v) * Real.pi * ksB u (u/2) * ksB v (v/2) / ksB ((u+v)/2) (u/2)

def claim_1 : Prop :=
  ∀ (u v : ℂ) (m : ℕ), -1 < u.re → -1 < v.re →
    ksI u 0 = (2:ℂ)^(-u) * Real.pi * ksB u (u/2) ∧
    ksI u 0 = ksI 0 u ∧
    ksJ m 0 = (if 2 ∣ m then (2:ℂ)^(-(m:ℤ)) * Real.pi * ksN m (m/2) else 0) ∧
    ksI u v = ksM u v ∧
    ksJ m v = (if 2 ∣ m then ksM m v else 0) ∧ ksI v u = ksI u v

def claim_2 : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k * n.choose k * (1 / 2 : ℚ) ^ k * (2 * k).choose k) =
    if 2 ∣ n then (1 / 2 : ℚ) ^ n * n.choose (n / 2) else 0

open Polynomial in
theorem prove_claim_2 : claim_2 := by
  intro n
  let a : ℚ := -(1 / 2)
  have ha : C a * 2 = (-1 : ℚ[X]) := by
    simpa only [map_mul, map_ofNat, map_neg, map_one] using
      congrArg (C : ℚ →+* ℚ[X]) (show a * 2 = -1 by norm_num [a])
  have h : C a * (X + 1) ^ 2 + X = C a * (X ^ 2 + 1) := by
    calc
      _ = C a * (X ^ 2 + 1) + (C a * 2 + 1) * X := by ring
      _ = _ := by rw [ha, neg_add_cancel, zero_mul, add_zero]
  calc
    _ = ((C a * (X + 1) ^ 2 + X) ^ n).coeff n := by
      rw [add_pow, ← lcoeff_apply, map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [lcoeff_apply, coeff_mul_natCast, coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _),
        Nat.sub_sub_self hkn, mul_pow, ← C_pow, coeff_C_mul, ← pow_mul, coeff_X_add_one_pow]
      rw [show a = (-1 : ℚ) * (1 / 2) by simp [a], mul_pow]
      ring
    _ = _ := by
      have hex : (X ^ 2 + 1 : ℚ[X]) ^ n = expand ℚ 2 ((X + 1) ^ n) := by
        rw [map_pow, map_add, expand_X, map_one]
      rw [h, mul_pow, ← C_pow, coeff_C_mul, hex, coeff_expand (by decide : 0 < 2),
        coeff_X_add_one_pow]
      by_cases hn : 2 ∣ n
      · rw [ite_eq_left hn, ite_eq_left hn, show a ^ n = (1 / 2 : ℚ) ^ n from
          (even_iff_two_dvd.mpr hn).neg_pow _]
      · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

noncomputable def kgeneralF (v : ℝ) (j : ℕ) : ℂ :=
  ksB (2*(j : ℂ)+v) ((2*(j : ℂ)+v)/2) / ksB ((j : ℂ)+v) ((v : ℂ)/2)

noncomputable def kgeneralG (v : ℝ) (j : ℕ) : ℂ :=
  ksN j (j/2) / ksB (((j : ℂ)+v)/2) ((j : ℂ)/2)

def kgeneralEq (m n : ℕ) (f g : ℕ → ℂ) : Prop :=
  (∑ k ∈ range (n+1), (-1 : ℂ)^k * ksN n k * f (k+m) / 2^(k+m)) =
    if 2 ∣ n then ∑ k ∈ range (m/2+1), ksN m (2*k) * g (2*k+n) / 2^(2*k+n)
    else -(∑ k ∈ Icc 1 ((m+1)/2), ksN m (2*k-1) * g (2*k+n-1) / 2^(2*k+n-1))

def claim_3 : Prop :=
  ∀ m n : ℕ, (∀ v : ℝ, ksOk ((m : ℂ)+v) → ksOk ((v : ℂ)/2) →
    kgeneralEq m n (kgeneralF v) (kgeneralG v)) ∧
    kgeneralEq m n (fun j => ksN (2*j) j) (fun j => ksN j (j/2))

def claim_4 : Prop :=
  ∀ (n : ℕ) (v : ℝ), ksOk v →
    (∑ k ∈ range (n+1), (-1 : ℂ)^k * ksN n k * kgeneralF v k / 2^k) =
      if 2 ∣ n then ksN n (n/2) / 2^n / ksB (((n : ℂ)+v)/2) ((v : ℂ)/2) else 0

def claim_5 : Prop :=
  ∀ (n : ℕ) (v : ℝ), ksOk ((n : ℂ)+v) → ksOk ((v : ℂ)/2) →
    (∑ k ∈ range (n/2+1), ksN n (2*k) * kgeneralG v (2*k) / 2^(2*k)) =
      kgeneralF v n / 2^n ∧
    (∑ k ∈ Icc 1 ((n+1)/2),
      ksN n (2*k-1) * (2 : ℂ)^((n : ℤ)-2*k) * kgeneralG v (2*k)) =
      kgeneralF v (n+1) / 2 - kgeneralF v n

def claim_6 : Prop :=
  ∀ n : ℕ, (∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) / (2*(k : ℂ)+1)) =
      (2 : ℂ)^(n+1) / ((n : ℂ)+2) - (2 : ℂ)^n / ((n : ℂ)+1) ∧
    (∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) * (2 : ℂ)^((n : ℤ)-2*k) * ksC k) =
      ksC (n+2) / 2 - ksC (n+1)

noncomputable def kgeneralS (m n : ℕ) : ℂ :=
  ∑ k ∈ range (n+1), (-1 : ℂ)^k * ksN n k * 2^(k+m) / ((k : ℂ)+m+1)

def claim_7 : Prop :=
  ∀ n : ℕ, (∀ m : ℕ, kgeneralS m n =
    if 2 ∣ n then ∑ k ∈ range (m/2+1), ksN m (2*k) / (2*(k : ℂ)+n+1)
    else -(∑ k ∈ Icc 1 ((m+1)/2), ksN m (2*k-1) / (2*(k : ℂ)+n))) ∧
    kgeneralS 0 n = (if 2 ∣ n then 1 / ((n : ℂ)+1) else 0) ∧
    kgeneralS 1 n = (if 2 ∣ n then 1 / ((n : ℂ)+1) else -(1 / ((n : ℂ)+2)))

def claim_8 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (Nat.choose (2 * k) k : ℤ) *
        (Nat.choose (2 * (n - k)) (n - k) : ℤ)) =
      if 2 ∣ n then (2 : ℤ) ^ n * (Nat.choose n (n / 2) : ℤ) else 0

def claim_9 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1),
      Nat.choose (2 * (n - k)) (n - k) * Nat.choose (2 * k) k) = 2 ^ (2 * n)

def kcompReg (n k : ℕ) (v : ℂ) : Prop :=
  let a := 2 * (k : ℂ) + v
  let b := 2 * ((n - k : ℕ) : ℂ) + v
  ksReg a (a / 2) ∧ ksReg b (b / 2) ∧ ksReg ((n : ℂ) + v) (a / 2)

noncomputable def kcompWeight (n k : ℕ) (v : ℂ) : ℂ :=
  let a := 2 * (k : ℂ) + v
  let b := 2 * ((n - k : ℕ) : ℂ) + v
  ksN n k * ksB a (a / 2) * ksB b (b / 2) *
    ksB ((n : ℂ) + v) (a / 2) ^ (-1 : ℤ)

def claim_10 : Prop :=
  ∀ (n : ℕ) (v : ℝ),
    let w : ℂ := v
    (∀ k : ℕ, k ≤ n → kcompReg n k w) →
    (2 ∣ n → ksReg (((n : ℂ) + w) / 2) (w / 2)) →
    (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * kcompWeight n k w) =
      if 2 ∣ n then
        (2 : ℂ) ^ n * ksN n (n / 2) * ksB w (w / 2) *
          ksB (((n : ℂ) + w) / 2) (w / 2) ^ (-1 : ℤ)
      else 0

def claim_11 : Prop :=
  ∀ (n : ℕ) (v : ℝ),
    let w : ℂ := v
    (∀ k : ℕ, k ≤ n → kcompReg n k w) →
    (∑ k ∈ Finset.range (n + 1), kcompWeight n k w) =
      (2 : ℂ) ^ (2 * n) * ksB w (w / 2)

def kpolyId (I J : Finset ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ) : Prop :=
  ∀ t : ℂ, (∑ k ∈ I, f k * (1+t)^p k) = ∑ k ∈ J, g k * t^q k

def kpolyFor (R : Finset ℕ → Finset ℕ → (ℕ → ℂ) → (ℕ → ℂ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ),
    kpolyId (Icc s n) (Icc m r) f g p q → R (Icc s n) (Icc m r) f g p q

def claim_12 : Prop := kpolyFor fun I J f g p q =>
  ∀ u v : ℂ, u.re > -1 → v.re > -1 →
    (∑ k ∈ I, f k / ksB (p k+u+v+1) (u+1)) =
    (u+1)/(v+1) * ∑ k ∈ J, (-1)^q k * g k / ksB (q k+u+v+1) (v+1)

noncomputable def kpolyH (x : ℂ) := ksB x (x/2)

def claim_13 : Prop := kpolyFor fun I J f g p q =>
  ∀ u v : ℂ, v.re > -1 →
  (∀ j, (2*(u-p j)+v).re > -1 ∧ (2*(u-q j)+v).re > -1 ∧ 2*(q j : ℝ)+v.re > -1) →
  let A := fun d : ℕ => (2 : ℂ)^(2*d) * kpolyH (2*(u-d)+v) / ksB (u-d+v) (v/2)
  let B := fun d : ℕ => kpolyH (2*(u-d)+v) * kpolyH (2*(d : ℂ)+v) /
    ksB (u+v) ((2*(d : ℂ)+v)/2)
  (∑ k ∈ I, f k * A (p k)) = (kpolyH v)⁻¹ * (∑ k ∈ J, g k * B (q k)) ∧
  (∑ k ∈ J, (-1)^q k * g k * A (q k)) =
    (kpolyH v)⁻¹ * ∑ k ∈ I, (-1)^p k * f k * B (p k)

def claim_14 : Prop := kpolyFor fun I J f g p q =>
  ∀ u v : ℂ, v.re > -1 →
  (∀ j, u.re-p j > -1 ∧ p j+v.re > -1 ∧ u.re-q j > -1) →
  (∀ _k ∈ I, ksOk (u+v)) → (∀ k ∈ J, ksOk (u-q k-v)) →
  (∑ k ∈ I, (-1)^p k * f k / ksB (u+v) (u-p k)) =
  (u+v+1)/(v+1) * ∑ k ∈ J, (-1)^q k * g k / ksB (u-q k+1) (v+1)

def claim_15 : Prop := kpolyFor fun I J f g p q =>
  ∀ u v : ℂ, u.re > -1 → v.re > -1 →
  let W := fun (a b : ℂ) (d : ℕ) => kpolyH b * kpolyH (2*(d : ℂ)+a) /
    (2^(2*d) * ksB ((2*(d : ℂ)+a+b)/2) (b/2))
  (∑ k ∈ I, f k * W u v (p k)) = ∑ k ∈ J, (-1)^q k * g k * W v u (q k)

noncomputable def kpolyW (v : ℂ) (d : ℕ) :=
  kpolyH (2*(d : ℂ)+v) / (2^d * ksB (d+v) (v/2))

noncomputable def kpolyU (v : ℂ) (d : ℕ) :=
  ksN d (d/2) / (2^d * ksB (((d : ℂ)+v)/2) (v/2))

def claim_16 : Prop := kpolyFor fun I J f g p q =>
  ∀ v : ℂ, v.re > -1 → ∀ b : ℕ, b < 2 →
    ((∀ j, q j % 2 = (j+b) % 2) →
      (∑ k ∈ I, f k * kpolyW v (p k)) =
      ∑ k ∈ J with k % 2 = b, g k * kpolyU v (q k)) ∧
    ((∀ j, p j % 2 = (j+b) % 2) →
      (∑ k ∈ J, (-1)^q k * g k * kpolyW v (q k)) =
      ∑ k ∈ I with k % 2 = b, (-1)^p k * f k * kpolyU v (p k))

def claim_17 : Prop :=
  ∀ (s n m r : ℕ) (f g : ℕ → ℂ) (v : ℝ),
  let I := Icc s n
  let J := Icc m r
  kpolyId I J f g id id →
  (∀ k ∈ I ∪ J, ksOk ((k : ℂ)+v) ∧ ksOk ((v : ℂ)/2)) →
  (∑ k ∈ I, f k * kpolyW v k) = (∑ k ∈ J with k % 2 = 0, g k * kpolyU v k) ∧
  (∑ k ∈ J, (-1)^k * g k * kpolyW v k) = ∑ k ∈ I with k % 2 = 0, f k * kpolyU v k

noncomputable def kxL (n : ℕ) (x : ℂ) (a : ℕ → ℂ) : ℂ :=
  ∑ k ∈ range (n+1), (-1 : ℂ)^(n-k) * ksN n k * a k * (1-x)^(n-k)

noncomputable def kxR (n : ℕ) (x : ℂ) (a : ℕ → ℂ) : ℂ :=
  ∑ k ∈ range (n+1), (-1 : ℂ)^k * ksN n k * a k * x^(n-k)

noncomputable def kxE (n : ℕ) (x : ℂ) (a : ℕ → ℂ) : ℂ :=
  ∑ k ∈ range (n/2+1), ksN n (2*k) * a k * x^(n-2*k)

noncomputable def kxP (k : ℕ) : ℂ := (2 : ℂ)^(-(k : ℤ))

def claim_18 : Prop :=
  ∀ (n : ℕ) (x : ℂ),
    (∀ u v : ℂ, -1 < u.re → -1 < v.re →
      kxL n x (fun k => (ksB ((k : ℂ)+u+v+1) (u+1))⁻¹) =
      (u+1)/(v+1) * kxR n x (fun k => (ksB ((k : ℂ)+u+v+1) (v+1))⁻¹)) ∧
    kxL n x (fun k => 1/((k : ℂ)+1)) = kxR n x (fun k => 1/((k : ℂ)+1))

def claim_19 : Prop :=
  ∀ (n : ℕ) (x : ℂ) (v : ℝ), ksOk (v : ℂ) →
    kxL n x (fun k => kxP k * ksB (2*(k : ℂ)+v) ((2*(k : ℂ)+v)/2) /
      ksB ((k : ℂ)+v) ((v : ℂ)/2)) =
    kxE n x (fun k => kxP (2*k) * ksN (2*k) k / ksB ((2*(k : ℂ)+v)/2) k)

def claim_20 : Prop :=
  ∀ (n : ℕ) (x : ℂ),
    kxL n x (fun k => (2 : ℂ)^k / ((k : ℂ)+1)) =
      kxE n x (fun k => 1/(2*(k : ℂ)+1)) ∧
    kxL n x (fun k => kxP k * ksN (2*(k+1)) (k+1) / ((k : ℂ)+2)) =
      kxE n x (fun k => kxP (2*k) * ksN (2*k) k / ((k : ℂ)+1))

def claim_21 : Prop :=
  ∀ (n : ℕ) (x u v : ℂ), -1 < u.re → -1 < v.re →
    ksB v (v/2) * kxL n x (fun k => kxP (2*k) * ksB (2*(k : ℂ)+u)
      ((2*(k : ℂ)+u)/2) / ksB ((2*(k : ℂ)+u+v)/2) (v/2)) =
    ksB u (u/2) * kxR n x (fun k => kxP (2*k) * ksB (2*(k : ℂ)+v)
      ((2*(k : ℂ)+v)/2) / ksB ((2*(k : ℂ)+u+v)/2) (u/2))

def claim_22 : Prop :=
  ∀ (n : ℕ) (x : ℂ),
    kxL n x (fun k => kxP (2*k) * ksN (2*k) k) =
      kxR n x (fun k => kxP (2*k) * ksN (2*k) k) ∧
    kxL n x (fun k => kxP (2*k) * ksC (k+1)) =
      kxR n x (fun k => kxP (2*k) * ksC (k+1))

noncomputable def kyP (j : ℤ) : ℂ := (2 : ℂ)^j
noncomputable def kyF (v : ℝ) (k : ℕ) : ℂ :=
  ksB (2*(k:ℂ)+v) ((2*(k:ℂ)+v)/2) / ksB ((k:ℂ)+v) ((v:ℂ)/2)
noncomputable def kyG (v : ℝ) (k : ℕ) : ℂ :=
  ksN (2*k) k / ksB ((2*(k:ℂ)+v)/2) k
noncomputable def kyH (k : ℕ) : ℂ := (2*(k:ℂ)+1) / ((k:ℂ)+2)

def claim_23 : Prop :=
  ∀ (n : ℕ) (v : ℝ) (x : ℂ), ksOk v →
    (∑ k ∈ range (n+1), ksN n k * kyP (-(k:ℤ)) * kyF v k * (1-x)^k * x^(n-k)) =
    ∑ k ∈ range (n/2+1), ksN n (2*k) * kyP (-2*(k:ℤ)) * kyG v k * (1-x)^(2*k)

def claim_24 : Prop :=
  ∀ (n : ℕ) (x : ℂ),
    let f := fun k : ℕ => ksN n k * (1-x)^k * x^(n-k)
    let g := fun k : ℕ => ksN n (2*k) * (1-x)^(2*k)
    (∑ k ∈ range (n+1), f k * kyP (-(k:ℤ)) * ksN (2*k) k) =
      (∑ k ∈ range (n/2+1), g k * kyP (-2*(k:ℤ)) * ksN (2*k) k) ∧
    (∑ k ∈ range (n+1), f k * (2:ℂ)^k / ((k:ℂ)+1)) =
      (∑ k ∈ range (n/2+1), g k / (2*(k:ℂ)+1)) ∧
    (∑ k ∈ range (n+1), f k * kyP (-(k:ℤ)) * ksC (k+1)) =
      (∑ k ∈ range (n/2+1), g k * kyP (-2*(k:ℤ)) * ksC k)

def claim_25 : Prop :=
  ∀ (u v : ℂ) (n : ℕ), u.re > -1 → v.re > -1 →
    (∑ k ∈ range (n+1), (-1:ℂ)^k * ksN n k / ksB ((k:ℂ)+u+v+1) (u+1)) =
    (u+1) / (v+1) / ksB ((n:ℂ)+u+v+1) (v+1)

def claim_26 : Prop :=
  ∀ (n : ℤ) (v : ℝ), (0 ≤ n → ksOk v) →
    (∑ k ∈ range (n+1).toNat, (-1:ℂ)^k * ksN n.toNat k * kyP (n-2*(k:ℤ)) * kyF v k) =
      (∑ k ∈ range (n/2+1).toNat, ksN n.toNat (2*k) * kyP (-2*(k:ℤ)) * kyG v k) ∧
    (∑ k ∈ range (n+1).toNat, ksN n.toNat k * kyP (-(k:ℤ)) * kyF v k) =
      (∑ k ∈ range (n/2+1).toNat, ksN n.toNat (2*k) * kyP (n-4*(k:ℤ)) * kyG v k)

def claim_27 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ range (n+1), (-1:ℂ)^k * ksN n k * kyP ((n:ℤ)-2*(k:ℤ)) * ksN (2*k) k) =
      (∑ k ∈ range (n/2+1), ksN n (2*k) * kyP (-2*(k:ℤ)) * ksN (2*k) k) ∧
    (n ≠ 0 → (∑ k ∈ range (n/2+1), ksN n (2*k) / (2*(k:ℂ)+1)) =
      kyP ((n:ℤ)-1) / ((2:ℂ)^n-1) * (∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) / (k:ℂ))) ∧
    (∑ k ∈ range (n+1), (-1:ℂ)^k * ksN n k * kyH k * kyP ((n:ℤ)-2*(k:ℤ)+1) * ksC k) =
      (∑ k ∈ range (n/2+1), ksN n (2*k) * kyP (-2*(k:ℤ)) * ksC k)

def claim_28 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ range (n/2+1), ksN n (2*k) * kyP (-2*(k:ℤ)) * ksN (2*k) k) =
      kyP (-(n:ℤ)) * ksN (2*n) n ∧
    (∑ k ∈ range (n/2+1), ksN n (2*k) / (2*(k:ℂ)+1)) =
      (2:ℂ)^n / ((n:ℂ)+1) ∧
    (∑ k ∈ range (n/2+1), ksN n (2*k) / ((k:ℂ)+1) * kyP (-2*(k:ℤ)) * ksN (2*k) k) =
      kyP (-(n:ℤ)+1) / ((n:ℂ)+2) * (2*(n:ℂ)+1) * ksC n

def claim_29 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ range (n+1), ksN n k * kyP (-(k:ℤ)) * ksN (2*k) k) =
      (∑ k ∈ range (n/2+1), ksN n (2*k) * kyP ((n:ℤ)-4*(k:ℤ)) * ksN (2*k) k) ∧
    (∑ k ∈ range (n/2+1), ksN n (2*k) * (kyP ((n:ℤ)-2*(k:ℤ)+1) - (2:ℂ)^(2*k+1)) / (2*(k:ℂ)+1)) =
      (∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) * kyP (2*(k:ℤ)-1) / (k:ℂ)) ∧
    (∑ k ∈ range (n+1), ksN n k * kyH k * kyP (-(k:ℤ)+1) * ksC k) =
      (∑ k ∈ range (n/2+1), ksN n (2*k) * kyP ((n:ℤ)-4*(k:ℤ)) * ksC k)

noncomputable def kzH (x : ℂ) := ksB x (x/2)
noncomputable def kzD (k : ℕ) := ksN (2*k) k
noncomputable def kzA (n k : ℕ) := (-1 : ℂ)^(n-k) * ksN n k

def claim_30 : Prop :=
  ∀ (n : ℕ) (v : ℝ), ksOk v →
    (∑ k ∈ range (n+1), kzA n k * kzH (2*(k:ℂ)+v) / ksB ((k:ℂ)+v) ((v:ℂ)/2)) =
    ∑ k ∈ range (n/2+1), ksN n (2*k) * kzD k / ksB ((2*(k:ℂ)+v)/2) k

def claim_31 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ range (n+1), kzA n k * kzD k) =
      (∑ k ∈ range (n/2+1), ksN n k * ksN (n-k) k) ∧
    (∑ k ∈ range (n+1), kzA n k * 2^(2*k) / ((k:ℂ)+1)) =
      (∑ k ∈ range (n/2+1), ksN n (2*k) * 2^(2*k) / (2*(k:ℂ)+1)) ∧
    (∑ k ∈ range (n+1), kzA n k * 2 * (2*(k:ℂ)+1) / ((k:ℂ)+2) * ksC k) =
      ∑ k ∈ range (n/2+1), ksN n (2*k) * ksC k

def kzOdd (n : ℕ) (v : ℂ) : Prop :=
  (∑ k ∈ Icc 1 n, ksN (2*n) (2*k-1) * kzD (n-k+1) * kzH (2*(k:ℂ)-1+v) /
    ksB ((2*(n:ℂ)+v+1)/2) (↑(n-k+1))) =
  ∑ k ∈ Icc 1 ((n+1)/2), ksN n (2*k-1) * 2^(2*n+1-2*k) * kzD k *
    kzH (2*(k:ℂ)-1+v) / ksB ((4*(k:ℂ)+v-1)/2) k

def claim_32 : Prop :=
  ∀ n : ℕ,
    (∀ v : ℝ, ksOk v →
      (∑ k ∈ range (n+1), ksN (2*n) (2*k) * kzD (n-k) * kzH (2*(k:ℂ)+v) /
        ksB ((2*(n:ℂ)+v)/2) (↑(n-k))) =
      ∑ k ∈ range (n/2+1), ksN n (2*k) * 2^(2*n-2*k) * kzD k *
        kzH (2*(k:ℂ)+v) / ksB ((4*(k:ℂ)+v)/2) k) ∧
    (∀ v : ℝ, (n ≠ 0 → ksOk (1+(v:ℂ))) → kzOdd n v) ∧
    (∑ k ∈ range (n+1), ksN (2*n) (2*k) * kzD (n-k) * kzD k / ksN n k) =
      (∑ k ∈ range (n/2+1), ksN n (2*k) * 2^(2*n-2*k) * kzD k) ∧
    kzOdd n 0

noncomputable def kzW (n k : ℕ) :=
  (-1 : ℂ)^k * n / ((n:ℂ)-k) * ksN (n-k) k * (2:ℂ)^(-4*(k:ℤ))

def claim_33 : Prop :=
  ∀ n : ℕ, (∀ k ∈ range (n/2+1), (n:ℂ)-k ≠ 0) →
    (∀ v : ℝ, ksOk v →
      (∑ k ∈ range (n/2+1), kzW n k * kzH (2*(k:ℂ)+v)) =
      kzH (2*(n:ℂ)+v) * kzH v * (2:ℂ)^(1-2*(n:ℤ)) / ksB ((n:ℂ)+v) ((v:ℂ)/2)) ∧
    (∑ k ∈ range (n/2+1), kzW n k * kzD k) = (2:ℂ)^(-2*(n:ℤ)+1) * kzD n

noncomputable def kzS (n k : ℕ) :=
  ksN n k * (2:ℂ)^(-(k:ℤ)) * ksN (n+k) k

def claim_34 : Prop :=
  ∀ n : ℕ,
    (∀ v : ℝ, ksOk v →
      (∑ k ∈ range (n+1), (-1:ℂ)^(n-k) * kzS n k * kzH (2*(k:ℂ)+v) /
        ksB ((k:ℂ)+v) ((v:ℂ)/2)) =
      ∑ k ∈ range (n/2+1), kzS n (2*k) * kzD k / ksB ((2*(k:ℂ)+v)/2) ((v:ℂ)/2)) ∧
    (∑ k ∈ range (n+1), (-1:ℂ)^(n-k) * kzS n k * kzD k) =
      ∑ k ∈ range (n/2+1), kzS n (2*k) * kzD k

noncomputable def kzT (n k : ℕ) (u v : ℂ) :=
  ksN n k * (2:ℂ)^(-2*(k:ℤ)) * ksN (n+k) k * kzH v * kzH (2*(k:ℂ)+u) /
    ksB ((2*(k:ℂ)+u+v)/2) (v/2)

def claim_35 : Prop :=
  ∀ (n : ℕ) (u v : ℝ), ksOk u → ksOk v → ksOk (((u:ℂ)+v)/2) →
    (∑ k ∈ range (n+1), (-1:ℂ)^(n-k) * kzT n k u v) =
      ∑ k ∈ range (n+1), (-1:ℂ)^k * kzT n k v u

open Nat Finset in
theorem prove_claim_8 : claim_8 := by
  let T (n k : ℕ) := (-1 : ℤ) ^ k * centralBinom k * centralBinom (n - k)
  let S (n : ℕ) := ∑ k ∈ range (n + 1), T n k
  let A (n : ℕ) := ∑ k ∈ range (n + 1), ((n : ℤ) - k) * T n k
  let B (n : ℕ) := ∑ k ∈ range (n + 1), (k : ℤ) * T n k
  have hc (k : ℕ) : ((k : ℤ) + 1) * centralBinom (k + 1) =
      2 * (2 * (k : ℤ) + 1) * centralBinom k := by
    exact_mod_cast succ_mul_centralBinom_succ k
  have h (n : ℕ) : (n : ℤ) * S n = A n + B n := by
    dsimp only [A, B, S]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have ha (n : ℕ) : A (n + 1) = 4 * A n + 2 * S n := by
    dsimp only [A, S]
    rw [sum_range_succ, sub_self, zero_mul, add_zero, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    dsimp only [T]
    rw [Nat.succ_sub hk', Nat.cast_add, Nat.cast_one,
      show (n : ℤ) + 1 - k = (↑(n - k) : ℤ) + 1 by omega, mul_left_comm, hc,
      Nat.cast_sub hk']
    ring
  have hb (n : ℕ) : B (n + 1) = -(4 * B n + 2 * S n) := by
    dsimp only [B, S]
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    dsimp only [T]
    rw [Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one, ← mul_assoc,
      mul_left_comm, hc, pow_succ]
    ring
  change ∀ n, S n = if 2 ∣ n then (2 : ℤ) ^ n * n.choose (n / 2) else 0
  refine Nat.twoStepInduction ?_ ?_ ?_
  · simp [S, T]
  · norm_num [S, T, sum_range_succ]
  intro n ih _
  apply mul_left_cancel₀ (show ((n + 2 : ℕ) : ℤ) ≠ 0 by omega)
  calc
    _ = 16 * ((A n + B n) + S n) := by
      rw [h, ha, hb, ha, hb]
      ring
    _ = _ := by
      rw [← h, ih]
      by_cases hn : 2 ∣ n
      · rw [ite_eq_left hn, ite_eq_left (show 2 ∣ n + 2 by omega)]
        obtain ⟨m, rfl⟩ := hn
        rw [show (2 * m + 2).choose ((2 * m + 2) / 2) = centralBinom (m + 1) by
              rw [show 2 * m + 2 = 2 * (m + 1) by ring, Nat.mul_div_cancel_left _ (by decide)]
              rfl,
            Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← centralBinom_eq_two_mul_choose,
            pow_add]
        push_cast
        calc
          _ = 2 * (2 : ℤ) ^ (2 * m) * 4 * (2 * (2 * (m : ℤ) + 1) * centralBinom m) := by ring
          _ = _ := by rw [← hc]; ring
      · rw [ite_eq_right hn, ite_eq_right (show ¬ 2 ∣ n + 2 by omega)]
        ring

open Nat Finset in
theorem prove_claim_9 : claim_9 := by
  unfold claim_9
  simp only [← centralBinom_eq_two_mul_choose]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 from Nat.succ_pos n)
    calc
      _ = ∑ k ∈ range (n + 2),
          ((n + 1 - k) * centralBinom (n + 1 - k) * centralBinom k +
            centralBinom (n + 1 - k) * (k * centralBinom k)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k hk
        have h : n + 1 - k + k = n + 1 := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))
        conv_lhs => lhs; rw [← h]
        ring
      _ = ((n + 1) * 4) * ∑ k ∈ range (n + 1), centralBinom (n - k) * centralBinom k := by
        rw [sum_add_distrib, sum_range_succ _ (n + 1), sum_range_succ' _ (n + 1)]
        simp only [Nat.sub_self, zero_mul, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub]
        rw [← sum_add_distrib, Finset.mul_sum]
        apply sum_congr rfl
        intro k hk
        have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
        rw [Nat.succ_sub h, succ_mul_centralBinom_succ, succ_mul_centralBinom_succ]
        have he : 2 * (2 * (n - k) + 1) + 2 * (2 * k + 1) = (n + 1) * 4 := by omega
        rw [← he]
        ring
      _ = _ := by rw [ih, Nat.mul_succ 2 n, pow_add]; ring

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have good : ∀ z : ℂ, 0 ≤ z.re → ksOk z := by
    intro z hz j e
    rw [e, Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.one_re] at hz
    exact (not_lt.mpr hz) (neg_neg_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos))
  have e := h 0 0 0 0 (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (by intro t; simp) 1 1 (by norm_num) (by intro j; norm_num)
    (by intro k _; apply good; norm_num) (by intro k _; apply good; norm_num)
  norm_num [ksB, Nat.factorial] at e

end Audit.A3984
