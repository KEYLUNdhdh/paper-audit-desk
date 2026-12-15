import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4014

open Finset
open scoped BigOperators PowerSeries

def unrestrictedL (_ : ℕ) : Bool := true
def uptoL (m k : ℕ) : Bool := decide (k ≤ m)
def fromL (m k : ℕ) : Bool := decide (m ≤ k)

def acceptL (P : ℕ → Bool) (k : ℕ) : ℤ := if k = 0 ∨ P k then 1 else 0

noncomputable def denL (d : ℕ) (P : ℕ → Bool) : ℚ⟦X⟧ :=
  PowerSeries.mk (fun k => (acceptL P k : ℚ) / (d*k).factorial)

noncomputable def coeffL (d : ℕ) (P : ℕ → Bool) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (denL d P)⁻¹

noncomputable def valL (d : ℕ) (P : ℕ → Bool) (n : ℕ) : ℚ :=
  (d*n).factorial * coeffL d P n

noncomputable def intL (d : ℕ) (P : ℕ → Bool) (n : ℕ) : ℤ := (valL d P n).num

noncomputable def fullL (d : ℕ) (P : ℕ → Bool) (n : ℕ) : ℤ :=
  if d ∣ n then intL d P (n/d) else 0

noncomputable def W (n : ℕ) := fullL 3 unrestrictedL n
noncomputable def E (n : ℕ) := fullL 2 unrestrictedL n
noncomputable def Wlt (m n : ℕ) := fullL 3 (uptoL m) n
noncomputable def Wgt (m n : ℕ) := fullL 3 (fromL m) n
noncomputable def W3 (n : ℕ) := intL 3 unrestrictedL n
noncomputable def E2 (n : ℕ) := intL 2 unrestrictedL n

theorem fullL_mul {d : ℕ} (hd : 0 < d) (P : ℕ → Bool) (n : ℕ) :
    fullL d P (d*n) = intL d P n := by simp [fullL,Nat.mul_div_cancel_left _ hd]

theorem W_eq (n : ℕ) : W (3*n) = W3 n := fullL_mul (by decide) _ _
theorem E_eq (n : ℕ) : E (2*n) = E2 n := fullL_mul (by decide) _ _

theorem denL_one (d : ℕ) (P : ℕ → Bool) : PowerSeries.constantCoeff (denL d P) = 1 := by
  simp [denL,acceptL]

theorem coeffL_zero (d : ℕ) (P : ℕ → Bool) : coeffL d P 0 = 1 := by
  simp [coeffL, PowerSeries.coeff_inv,denL_one]

theorem valL_zero (d : ℕ) (P : ℕ → Bool) : valL d P 0 = 1 := by simp [valL,coeffL_zero]

theorem inv_recurL {A : ℚ⟦X⟧} (h : PowerSeries.constantCoeff A = 1) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n A⁻¹ = - ∑ k ∈ range n, PowerSeries.coeff k A⁻¹ * PowerSeries.coeff (n-k) A := by
  have he := congrArg (PowerSeries.coeff n) (PowerSeries.inv_mul_cancel A (by rw [h]; norm_num))
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, PowerSeries.coeff_one,ite_eq_right_iff.mpr (by omega)] at he
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,h,mul_one] at he
  exact eq_neg_of_add_eq_zero_right he

theorem valL_rec (d : ℕ) (P : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    valL d P n = -∑ k ∈ range n,
      ((d*n).choose (d*k) : ℚ) * valL d P k * (acceptL P (n-k):ℚ) := by
  unfold valL coeffL
  rw [inv_recurL (denL_one d P) hn, mul_neg, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkn := (mem_range.mp hk).le
  rw [Nat.cast_choose ℚ (Nat.mul_le_mul_left d hkn),← Nat.mul_sub]
  simp only [denL,PowerSeries.coeff_mk]
  field_simp

theorem intL_cast (d : ℕ) (P : ℕ → Bool) (n : ℕ) : (intL d P n : ℚ) = valL d P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [intL,hn,valL_zero]
    let z := -∑ k ∈ range n, ((d*n).choose (d*k) : ℤ) * intL d P k * acceptL P (n-k)
    have he : valL d P n = z := by
      rw [valL_rec _ _ (Nat.pos_of_ne_zero hn)]
      simp only [z,Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [ih k (mem_range.mp hk)]
    rw [intL,he,Rat.num_intCast]

theorem intL_zero (d : ℕ) (P : ℕ → Bool) : intL d P 0 = 1 := by simp [intL,valL_zero]

theorem intL_rec (d : ℕ) (P : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    intL d P n = -∑ k ∈ range n,
      ((d*n).choose (d*k) : ℤ) * intL d P k * acceptL P (n-k) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast,intL_cast]
  exact valL_rec d P hn

theorem genL_eq {d : ℕ} (hd : 0 < d) (P : ℕ → Bool) :
    PowerSeries.mk (fun n => (fullL d P n : ℚ) / n.factorial) =
      (PowerSeries.expand d hd.ne' (denL d P))⁻¹ := by
  have hm : (PowerSeries.expand d hd.ne' (denL d P)) *
      (PowerSeries.expand d hd.ne' (denL d P)⁻¹) = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [denL_one];norm_num),map_one]
  have h1 : PowerSeries.constantCoeff (PowerSeries.expand d hd.ne' (denL d P)) ≠ 0 := by
    have := congrArg PowerSeries.constantCoeff hm
    rw [map_mul,map_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have he := left_inv_eq_right_inv (PowerSeries.inv_mul_cancel _ h1) hm
  rw [he]
  ext n
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_mk]
  by_cases hn : d ∣ n
  · rw [ite_eq_left_iff.mpr (by simp [hn]),fullL,ite_eq_left_iff.mpr (by simp [hn]),intL_cast,
        valL,Nat.mul_div_cancel' hn]
    exact mul_div_cancel_left₀ _ (by positivity)
  simp [fullL,hn]

theorem W3_zero : W3 0 = 1 := intL_zero 3 unrestrictedL
theorem E2_zero : E2 0 = 1 := intL_zero 2 unrestrictedL

theorem W3_rec {n : ℕ} (hn : 0 < n) :
    W3 n = -∑ k ∈ range n, ((3*n).choose (3*k) : ℤ) * W3 k := by
  simpa only [W3,acceptL,unrestrictedL,or_true,ite_true,mul_one] using intL_rec 3 unrestrictedL hn

theorem E2_rec {n : ℕ} (hn : 0 < n) :
    E2 n = -∑ k ∈ range n, ((2*n).choose (2*k) : ℤ) * E2 k := by
  simpa only [E2,acceptL,unrestrictedL,or_true,ite_true,mul_one] using intL_rec 2 unrestrictedL hn

def claim_1 : Prop :=
  W 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → W (3*n) = -∑ k ∈ range n, ((3*n).choose (3*k) : ℤ) * W (3*k)

theorem prove_claim_1 : claim_1 := by
  constructor
  · simpa only [mul_zero] using (W_eq 0).trans W3_zero
  intro n hn
  simp only [W_eq]
  exact W3_rec hn

def binL (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n+1), (n.choose k : ℤ) * a k

theorem binL_succ (a : ℕ → ℤ) (n : ℕ) :
    binL a (n+1) = binL a n + binL (fun k => a (k+1)) n := by
  unfold binL
  rw [sum_range_succ' (fun k => ((n+1).choose k : ℤ) * a k) (n+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
  rw [sum_range_succ (fun k => (n.choose (k+1) : ℤ) * a (k+1)) n, Nat.choose_eq_zero_of_lt
    (Nat.lt_succ_self n), sum_range_succ' (fun k => (n.choose k : ℤ) * a k) n]
  simp only [Nat.choose_zero_right,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,add_zero]
  ring

theorem binL_shift (a : ℕ → ℤ) (n : ℕ) :
    binL (fun k => a (k+1)) n = binL a (n+1) - binL a n := by rw [binL_succ];ring

theorem binL_shift2 (a : ℕ → ℤ) (n : ℕ) :
    binL (fun k => a (k+2)) n = binL a (n+2) - 2*binL a (n+1) + binL a n := by
  rw [binL_shift (fun k => a (k+1)),binL_shift,binL_shift]
  ring

theorem binL_shift3 (a : ℕ → ℤ) (n : ℕ) :
    binL (fun k => a (k+3)) n =
      binL a (n+3) - 3*binL a (n+2) + 3*binL a (n+1) - binL a n := by
  rw [binL_shift (fun k => a (k+2)),binL_shift2,binL_shift2]
  ring

theorem binL_add (a b : ℕ → ℤ) (n : ℕ) :
    binL (fun k => a k + b k) n = binL a n + binL b n := by
  simp only [binL,mul_add,sum_add_distrib]

theorem binL_sub (a b : ℕ → ℤ) (n : ℕ) :
    binL (fun k => a k - b k) n = binL a n - binL b n := by
  simp only [binL,mul_sub,sum_sub_distrib]

theorem supportedSumL {d : ℕ} (hd : 0 < d) (a : ℕ → ℤ)
    (hs : ∀ k, ¬ d ∣ k → a k = 0) (n : ℕ) :
    binL a (d*n) = ∑ k ∈ range (n+1), ((d*n).choose (d*k):ℤ)*a (d*k) := by
  unfold binL
  symm
  apply sum_of_injOn (fun k => d*k)
  · exact (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he)
  · intro x hx
    simp only [mem_coe,mem_range] at hx ⊢
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left d (Nat.le_of_lt_succ hx))
  · intro k hk hkn
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hs k (by
      rintro ⟨j,rfl⟩
      exact hkn ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left hk' hd)),rfl⟩),mul_zero]
  · intro k _
    rfl

theorem denSumL {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    binL (fullL d unrestrictedL) (d*n) = 0 := by
  rw [supportedSumL hd _ (fun k hk => by simp [fullL,hk]),sum_range_succ]
  simp only [fullL_mul hd,Nat.choose_self,Nat.cast_one,one_mul]
  rw [intL_rec _ _ hn]
  simp [acceptL,unrestrictedL]

theorem recover_dvdL {d : ℕ} {M : ℤ} {a : ℕ → ℤ} (hs : ∀ n, ¬ d ∣ n → a n = 0)
    (ht : ∀ n, M ∣ binL a (d*n)) (n : ℕ) : M ∣ a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : d ∣ n
    · obtain ⟨k, rfl⟩ := hn
      have h := ht k
      rw [binL,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at h
      exact (dvd_add_right (dvd_sum fun i hi => dvd_mul_of_dvd_right (ih i (mem_range.mp hi)) _)).mp h
    rw [hs n hn]
    exact dvd_zero _

theorem bintowerL (d : ℕ) (a : ℕ → ℕ → ℤ)
    (hs : ∀ j n, ¬ d ∣ n → a j n = 0)
    (hz : ∀ n, 0 < n → binL (a 0) (d*n) = 0)
    (step : ∀ j n (M : ℤ), M ∣ binL (a j) (n+1) → M ∣ binL (a j) (n+2) →
      (d:ℤ)*M ∣ binL (a (j+1)) n - binL (a j) (n+d))
    (j n : ℕ) : (d : ℤ)^j ∣ a j n := by
  have H (s : ℕ) : ∀ i q : ℕ, i+q = s → ∀ r, (d:ℤ)^s ∣ binL (a i) (r+d*q) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have he (i q : ℕ) (hiq : i+q = s+1) (r : ℕ) :
          (d:ℤ)^(s+1) ∣ binL (a i) (r+d*q) ↔ (d:ℤ)^(s+1) ∣ binL (a 0) (r+d*(s+1)) := by
        induction i generalizing q with
        | zero => simp only [zero_add] at hiq; rw [hiq]
        | succ i hi =>
          have hstep := step i (r+d*q) ((d:ℤ)^s)
            (by rw [show r+d*q+1=r+1+d*q by omega];exact ih _ _ (by omega) _)
            (by rw [show r+d*q+2=r+2+d*q by omega];exact ih _ _ (by omega) _)
          rw [← pow_succ',add_assoc,← Nat.mul_succ] at hstep
          exact (dvd_iff_dvd_of_dvd_sub hstep).trans (hi _ (by omega))
      have hdiv (k : ℕ) : (d:ℤ)^(s+1) ∣ binL (a (s+1)) (d*k) := by
        have ht := he (s+1) 0 (by omega) (d*k)
        rw [mul_zero,add_zero,← mul_add,hz _ (by omega)] at ht
        exact ht.mpr (dvd_zero _)
      have ha := recover_dvdL (hs (s+1)) hdiv
      intro i q hiq r
      apply (he i q hiq r).mpr
      apply (he (s+1) 0 (by omega) r).mp
      exact dvd_sum fun b _ => dvd_mul_of_dvd_right (ha b) _
  apply recover_dvdL (hs j) _ n
  intro k
  simpa only [mul_zero,add_zero] using H j j 0 (by omega) (d*k)

noncomputable def altTower : ℕ → ℕ → ℤ
  | 0 => W
  | j+1 => fun n => altTower j (n+3) + altTower j n

noncomputable def evenTower : ℕ → ℕ → ℤ
  | 0 => E
  | j+1 => fun n => evenTower j (n+2) - evenTower j n

theorem altTower_dvd (j n : ℕ) : (3:ℤ)^j ∣ altTower j n := by
  apply bintowerL 3 altTower _ (fun _ hn => denSumL (by decide) hn) _ j n
  · intro i
    induction i with
    | zero => intro k hk;simp [altTower,W,fullL,hk]
    | succ i ih =>
      intro k hk
      simp only [altTower,ih (k+3) (by omega),ih k hk,zero_add]
  intro i k M h1 h2
  simp only [altTower,binL_add,binL_shift3]
  convert mul_dvd_mul (dvd_refl (3:ℤ)) (dvd_sub h1 h2) using 1; ring

theorem evenTower_dvd (j n : ℕ) : (2:ℤ)^j ∣ evenTower j n := by
  apply bintowerL 2 evenTower _ (fun _ hn => denSumL (by decide) hn) _ j n
  · intro i
    induction i with
    | zero => intro k hk;simp [evenTower,E,fullL,hk]
    | succ i ih =>
      intro k hk
      simp only [evenTower,ih (k+2) (by omega),ih k hk,sub_zero]
  intro i k M h1 _
  simp only [evenTower,binL_sub,binL_shift2]
  convert mul_dvd_mul (dvd_refl (2:ℤ)) (dvd_neg.mpr h1) using 1; ring

def diffL (f : ℕ → ℤ) (h n : ℕ) := f (n+h) - f n

def deltaL (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => f
  | i+1 => diffL (deltaL f i) 1

noncomputable def absL (n : ℕ) := (-1:ℤ)^n * W3 n

theorem deltaL_alt (j n : ℕ) :
    deltaL absL j n = (-1:ℤ)^(n+j) * altTower j (3*n) := by
  induction j generalizing n with
  | zero => simp [deltaL,absL,altTower,W_eq]
  | succ j ih =>
    simp only [deltaL,diffL,ih,altTower,mul_add,mul_one,show n+1+j=n+(j+1) by omega,
      ← add_assoc n j 1, pow_succ]
    ring

theorem deltaL_even (j n : ℕ) : deltaL E2 j n = evenTower j (2*n) := by
  induction j generalizing n with
  | zero => simp [deltaL,evenTower,E_eq]
  | succ j ih => simp only [deltaL,diffL,ih,evenTower,mul_add,mul_one]

theorem deltaL_3dvd (j n : ℕ) : (3:ℤ)^j ∣ deltaL absL j n := by
  rw [deltaL_alt];exact dvd_mul_of_dvd_right (altTower_dvd _ _) _

theorem deltaL_2dvd (j n : ℕ) : (2:ℤ)^j ∣ deltaL E2 j n := by
  rw [deltaL_even];exact evenTower_dvd _ _

theorem diffL_comm (f : ℕ → ℤ) (h k : ℕ) :
    diffL (diffL f h) k = diffL (diffL f k) h := by
  ext n
  simp only [diffL,add_assoc,add_comm k h]
  ring

theorem diffL_of_dvd {f : ℕ → ℤ} {M : ℤ} (hd : ∀ n, M ∣ diffL f 1 n)
    (h n : ℕ) : M ∣ diffL f h n := by
  induction h with
  | zero => simp [diffL]
  | succ h ih =>
    convert dvd_add (hd (n+h)) ih using 1
    simp only [diffL,add_assoc]
    ring

theorem diffL_of_dvd2 {f : ℕ → ℤ} {M : ℤ} (hd : ∀ n, M ∣ diffL (diffL f 1) 1 n)
    (h n : ℕ) : M ∣ diffL (diffL f h) h n := by
  refine diffL_of_dvd (fun r => ?_) h n
  rw [diffL_comm]
  exact diffL_of_dvd hd h r

theorem diffL_cube (f : ℕ → ℤ) (h n : ℕ) :
    diffL f (h*3) n = 3 * diffL f h n + 3 * diffL (diffL f h) h n +
      diffL (diffL (diffL f h) h) h n := by
  simp only [diffL,add_assoc,show h*3=h+(h+h) by omega]
  ring

theorem diffL_square (f : ℕ → ℤ) (h n : ℕ) :
    diffL f (h*2) n = 2 * diffL f h n + diffL (diffL f h) h n := by
  simp only [diffL,add_assoc,show h*2=h+h by omega]
  ring

theorem wL1 : W3 1 = -1 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose,sum_range_succ,W3_zero]

theorem wL2 : W3 2 = 19 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose,sum_range_succ,W3_zero,wL1]

theorem wL3 : W3 3 = -1513 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose,sum_range_succ,W3_zero,wL1,wL2]

theorem wL4 : W3 4 = 315523 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose,sum_range_succ,W3_zero,wL1,wL2,wL3]

theorem eL1 : E2 1 = -1 := by
  rw [E2_rec (by decide)]
  norm_num [Nat.choose,sum_range_succ,E2_zero]

theorem eL2 : E2 2 = 5 := by
  rw [E2_rec (by decide)]
  norm_num [Nat.choose,sum_range_succ,E2_zero,eL1]

theorem deltaL_three_initial (n : ℕ) : (3:ℤ)^2 ∣ diffL absL 1 n := by
  have h : (3:ℤ)^2 ∣ diffL (diffL absL 1) n 0 :=
    diffL_of_dvd (fun t => deltaL_3dvd 2 t) n 0
  have h0 : diffL absL 1 0 = 0 := by norm_num [diffL,absL,W3_zero,wL1]
  simpa only [diffL,zero_add, show absL 1 - absL 0 = 0 from h0, sub_zero] using h

theorem deltaL_even_initial (n : ℕ) : (2:ℤ)^3 ∣ diffL (diffL E2 1) 1 n := by
  let f := diffL (diffL E2 1) 1
  have h : (2:ℤ)^3 ∣ diffL f n 0 := diffL_of_dvd (fun t => deltaL_2dvd 3 t) n 0
  have h0 : (2:ℤ)^3 ∣ f 0 := by norm_num [f,diffL,E2_zero,eL1,eL2]
  rw [diffL,zero_add] at h
  exact (dvd_sub_left h0).mp h

theorem wL5 : W3 5 = -136085041 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,sum_range_succ,W3_zero,wL1,wL2,wL3,wL4]

theorem wL6 : W3 6 = 105261234643 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,sum_range_succ,W3_zero,wL1,wL2,wL3,wL4,wL5]

theorem wL7 : W3 7 = -132705221399353 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,sum_range_succ,W3_zero,wL1,wL2,wL3,wL4,wL5,wL6]

theorem wL8 : W3 8 = 254604707462013571 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,sum_range_succ,W3_zero,wL1,wL2,wL3,wL4,wL5,wL6,wL7]

theorem wL9 : W3 9 = -705927677520644167681 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,sum_range_succ,W3_zero,wL1,wL2,wL3,wL4,wL5,wL6,wL7,wL8]

theorem wL10 : W3 10 = 2716778010767155313771539 := by
  rw [W3_rec (by decide)]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,sum_range_succ,W3_zero,wL1,wL2,wL3,wL4,wL5,wL6,wL7,wL8,wL9]

theorem mixedDivL {f : ℕ → ℤ} {M : ℤ} {h : ℕ} (hd : ∀ n, M ∣ diffL (diffL f 1) h n)
    (n : ℕ) : M ∣ diffL (diffL f h) h n := by
  rw [diffL_comm f 1 h] at hd
  exact diffL_of_dvd hd h n

theorem mixedDiv3L {f : ℕ → ℤ} {M : ℤ} {h : ℕ}
    (hd : ∀ n, M ∣ diffL (diffL (diffL f 1) 1) h n) (n : ℕ) :
    M ∣ diffL (diffL (diffL f h) h) h n := by
  rw [diffL_comm (diffL f 1) 1 h,diffL_comm f 1 h] at hd
  exact diffL_of_dvd2 hd h n

theorem lift3_dvd (k j n : ℕ) :
    (3:ℤ)^(k+j+1) ∣ diffL (deltaL absL j) (3^k) n := by
  induction k generalizing j n with
  | zero =>
    rw [zero_add,pow_zero]
    exact deltaL_3dvd (j+1) n
  | succ k ih =>
    have ha := ih j n
    have hb := mixedDivL (f := deltaL absL j) (ih (j+1)) n
    rw [pow_succ (3:ℕ),diffL_cube]
    have hc := dvd_sub (mixedDivL (f := deltaL absL j) (ih (j+1)) (n+3^k)) hb
    rw [show k.succ+j+1 = k+(j+1)+1 by omega]
    apply dvd_add _ hc
    refine dvd_add ?_ (dvd_mul_of_dvd_right hb _)
    rw [show k+(j+1)+1=k+j+1+1 by omega,pow_succ']
    exact mul_dvd_mul (dvd_refl _) ha

theorem lift3_strong (k n : ℕ) :
    (3:ℤ)^(k+2) ∣ diffL absL (3^k) n := by
  induction k generalizing n with
  | zero => exact deltaL_three_initial n
  | succ k ih =>
    rw [pow_succ (3:ℕ),diffL_cube,show k.succ+2=k+2+1 by omega]
    have hb := mixedDivL (f := absL) (lift3_dvd k 1) n
    have hc := mixedDiv3L (f := absL) (lift3_dvd k 2) n
    refine dvd_add ?_ hc
    rw [pow_succ']
    exact dvd_add (mul_dvd_mul (dvd_refl _) (ih n)) (mul_dvd_mul (dvd_refl _) hb)

theorem lift2_dvd (k j n : ℕ) :
    (2:ℤ)^(k+j+1) ∣ diffL (deltaL E2 j) (2^k) n := by
  induction k generalizing j n with
  | zero =>
    rw [zero_add,pow_zero]
    exact deltaL_2dvd (j+1) n
  | succ k ih =>
    have hb := mixedDivL (f := deltaL E2 j) (ih (j+1)) n
    rw [pow_succ (2:ℕ),diffL_square,show k.succ+j+1 = k+(j+1)+1 by omega]
    apply dvd_add _ hb
    rw [show k+(j+1)+1=k+j+1+1 by omega,pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih j n)

theorem step_dvdL {f : ℕ → ℤ} {M : ℤ} {h : ℕ} (hd : ∀ n, M ∣ diffL f h n)
    (r n : ℕ) : M ∣ diffL f (h*r) n := by
  induction r with
  | zero => simp [diffL]
  | succ r ih =>
    rw [mul_add,mul_one]
    convert dvd_add (hd (n+h*r)) ih using 1
    simp only [diffL,add_assoc]
    ring

theorem lift2_double (k n : ℕ) : (2:ℤ)^(k+3) ∣ diffL (diffL E2 (2^k)) (2^k) n := by
  by_cases hk : k = 0
  · subst k; exact deltaL_even_initial n
  have he : 2^k = 2 * 2^(k-1) := by
    conv => lhs; rw [show k=k-1+1 by omega,pow_succ']
  have h2 (r : ℕ) : (2:ℤ)^(k+3) ∣ diffL (diffL E2 (2^k)) 2 r := by
    rw [show 2 = (1:ℕ)*2 by rfl,diffL_square,diffL_comm E2 (2^k) 1,
      diffL_comm (diffL E2 1) (2^k) 1]
    apply dvd_add
    · rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (lift2_dvd k 1 r)
    exact lift2_dvd k 2 r
  simpa only [← he] using step_dvdL h2 (2^(k-1)) n

theorem lift2_exact (k n : ℕ) :
    (2:ℤ)^(k+2) ∣ diffL E2 (2^k) n + 2^(k+1) := by
  induction k generalizing n with
  | zero =>
    have hx := diffL_of_dvd (f := diffL E2 1) (fun t =>
      (show (2:ℤ)^2 ∣ diffL (diffL E2 1) 1 t from deltaL_2dvd 2 t)) n 0
    norm_num [diffL,E2_zero,eL1] at hx ⊢
    exact hx
  | succ k ih =>
    rw [pow_succ (2:ℕ),diffL_square,show k.succ+2=k+3 by omega]
    have ha := mul_dvd_mul (dvd_refl (2:ℤ)) (ih n)
    rw [← pow_succ'] at ha
    convert dvd_add ha (lift2_double k n) using 1
    simp only [pow_succ]
    ring

theorem period_modL {f : ℕ → ℤ} {p : ℕ} {M : ℤ}
    (hp : ∀ n, M ∣ diffL f p n) {a b : ℕ} (h : a ≡ b [MOD p]) :
    f a ≡ f b [ZMOD M] := by
  wlog hab : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hab).mp h
  rw [show b = a+p*r by omega, Int.modEq_iff_dvd]
  exact step_dvdL hp r a

theorem absL_congr (k : ℕ) {m n : ℕ} (h : m ≡ n [MOD 3^k]) :
    absL m ≡ absL n [ZMOD 3^(k+2)] := period_modL (lift3_strong k) h

theorem signL_abs (n : ℕ) : (-1:ℤ)^n * absL n = W3 n := by
  rw [absL,← mul_assoc,← mul_pow]
  simp

theorem wL_period (k : ℕ) {m n : ℕ} (h : m ≡ n [MOD 2*3^k]) :
    W3 m ≡ W3 n [ZMOD 3^(k+2)] := by
  have hm : (-1:ℤ)^m = (-1:ℤ)^n := by
    have h2 := h.of_dvd (dvd_mul_right (2:ℕ) (3^k))
    change m % 2 = n % 2 at h2
    have hpow (a : ℕ) : (-1:ℤ)^a = (-1:ℤ)^(a%2) := by
      conv => lhs;rw [← Nat.mod_add_div a 2,pow_add,pow_mul]
      simp
    rw [hpow m,hpow n,h2]
  have hh := (absL_congr k (h.of_dvd (dvd_mul_left _ _))).mul_left ((-1)^m)
  rwa [signL_abs,hm,signL_abs] at hh

def claim_2 : Prop :=
  ∀ (k n m : ℕ), 3*n ≡ 3*m [MOD 2*3^k] → W (3*n) ≡ W (3*m) [ZMOD 3^(k+1)]

theorem prove_claim_2 : claim_2 := by
  intro k n m h
  rw [W_eq,W_eq]
  cases k with
  | zero =>
    have h2 : n ≡ m [MOD 2*3^0] := Nat.ModEq.cancel_left_of_coprime (by decide : (2*3^0).gcd 3 = 1) h
    exact (wL_period 0 h2).of_dvd (by decide)
  | succ k =>
    rw [pow_succ',← mul_assoc,show 2*3=(3:ℕ)*2 by decide,mul_assoc] at h
    exact wL_period k (Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0) h)

theorem absL_step (k m r : ℕ) :
    W3 (m+3^k*r) ≡ (-1:ℤ)^r * W3 m [ZMOD 3^(k+2)] := by
  have hh : m ≡ m + 3^k*r [MOD 3^k] := (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  have hb := (absL_congr k hh.symm).mul_left ((-1)^(m+3^k*r))
  rw [signL_abs,pow_add (-1:ℤ),pow_mul (-1:ℤ),Odd.neg_one_pow (Odd.pow (by decide : Odd (3:ℕ))),mul_comm ((-1:ℤ)^m),
    mul_assoc,signL_abs] at hb
  exact hb

theorem stern_auxL (k r n : ℕ) :
    (2:ℤ)^(k+2) ∣ diffL E2 (2^k*r) n + 2^(k+1)*(r:ℤ) := by
  induction r with
  | zero => simp [diffL]
  | succ r ih =>
    convert dvd_add (lift2_exact k (n+2^k*r)) ih using 1
    simp only [diffL,Nat.cast_succ,mul_add,mul_one,add_assoc]
    ring

theorem stern_iffL (k n m : ℕ) :
    E2 n ≡ E2 m [ZMOD 2^(k+1)] ↔ n ≡ m [MOD 2^k] := by
  induction k generalizing n m with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ => Nat.modEq_one,period_modL (lift2_dvd 0 0)⟩
  | succ k ih =>
    refine ⟨?_,period_modL (lift2_dvd (k+1) 0)⟩
    intro h
    wlog hnm : n ≤ m generalizing n m
    · exact (this m n h.symm (le_of_not_ge hnm)).symm
    have hn := (ih n m).mp (h.of_dvd (pow_dvd_pow _ (by omega)))
    obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hnm).mp hn
    have hx : (2:ℤ)^(k+2) ∣ diffL E2 (2^k*r) n := by
      rw [diffL,show n+2^k*r=m by omega]
      exact h.dvd
    have hd := (dvd_add_right hx).mp (stern_auxL k r n)
    rw [pow_succ (2:ℤ) (k+1),mul_dvd_mul_iff_left (by positivity)] at hd
    have ht : 2 ∣ r := by exact_mod_cast hd
    rw [Nat.modEq_iff_dvd' hnm,hr,pow_succ]
    exact mul_dvd_mul (dvd_refl _) ht

def claim_3 : Prop :=
  ∀ n m k : ℕ, E (2*n) ≡ E (2*m) [ZMOD 2^k] ↔ 2*n ≡ 2*m [MOD 2^k]

theorem prove_claim_3 : claim_3 := by
  intro n m k
  rw [E_eq,E_eq]
  cases k with
  | zero => simp [Int.ModEq,Nat.ModEq,Nat.mod_one]
  | succ k =>
    rw [stern_iffL,pow_succ' (2:ℕ)]
    exact ⟨fun h => h.mul_left' 2,fun h => h.mul_left_cancel' (by decide)⟩

def claim_4 : Prop :=
  ¬ (∀ n m k : ℕ, W (3*n) ≡ W (3*m) [ZMOD 3^k] ↔ 3*n ≡ 3*m [MOD 3^k])

theorem prove_claim_4 : claim_4 := by
  intro he
  have h := (he 0 1 1).mpr (by decide)
  rw [W_eq,W_eq,W3_zero,wL1] at h
  exact (by decide : ¬ (1:ℤ) ≡ -1 [ZMOD 3^1]) h

theorem deltaL_order (f : ℕ → ℤ) (i j : ℕ) :
    deltaL (deltaL f i) j = deltaL f (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [deltaL,ih];rfl

theorem newtonL (f : ℕ → ℤ) (n : ℕ) :
    f n = binL (fun j => deltaL f j 0) n := by
  induction n generalizing f with
  | zero => simp [binL,deltaL]
  | succ n ih =>
    rw [binL_succ,← ih f]
    have he : (fun k => deltaL f (k+1) 0) = fun k => deltaL (deltaL f 1) k 0 := by
      ext k; rw [deltaL_order,add_comm 1]
    rw [he,← ih (deltaL f 1)]
    simp only [deltaL,diffL]
    ring

theorem truncatedL (f : ℕ → ℤ) (n k : ℕ) (M : ℤ) (h : ∀ j, k ≤ j → M ∣ deltaL f j 0) :
    f n ≡ ∑ j ∈ range k, (n.choose j : ℤ)*deltaL f j 0 [ZMOD M] := by
  rw [newtonL f n,binL]
  rcases le_total k (n+1) with hk|hk
  · rw [← sum_range_add_sum_Ico (fun j => (n.choose j : ℤ)*deltaL f j 0) hk]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_sum fun j hj => dvd_mul_of_dvd_right (h j (mem_Ico.mp hj).1) _
  suffices ∑ j ∈ range (n + 1), (n.choose j : ℤ) * deltaL f j 0 =
    ∑ j ∈ range k, (n.choose j : ℤ) * deltaL f j 0 by rw [this]
  apply sum_subset (range_mono hk)
  intro j _ hj
  rw [Nat.choose_eq_zero_of_lt (by simp at hj;omega),Nat.cast_zero,zero_mul]

theorem absL_729 (n : ℕ) :
    absL n ≡ 1 + 18*(n.choose 2 : ℤ) + 486*(n.choose 4 : ℤ) [ZMOD 729] := by
  have ht := truncatedL absL n 6 729 fun j hj =>
    dvd_trans (show (729:ℤ) ∣ 3^j by change (3:ℤ)^6 ∣ 3^j;exact pow_dvd_pow 3 hj)
      (deltaL_3dvd j 0)
  apply ht.trans
  norm_num [sum_range_succ,deltaL,diffL,absL,W3_zero,wL1,wL2,wL3,wL4,wL5]
  rw [Int.modEq_iff_dvd]
  refine ⟨-2*(n.choose 3:ℤ) - 424*(n.choose 4:ℤ) - 184530*(n.choose 5:ℤ),?_⟩
  ring

def polyL (n : ℕ) : ℤ := (-1:ℤ)^n*(1+9*(n:ℤ)*((n:ℤ)-1))

theorem wL_243 (n : ℕ) : W3 n ≡ polyL n [ZMOD 243] := by
  rw [← signL_abs n,polyL]
  apply Int.ModEq.mul_left
  have hh := (absL_729 n).of_dvd (by decide : (243:ℤ) ∣ 729)
  refine hh.trans ?_
  have he : 2*(n.choose 2:ℤ) = (n:ℤ)*((n:ℤ)-1) := by
    cases n with
    | zero => norm_num
    | succ n =>
      have h := Nat.choose_succ_right_eq (n+1) 1
      simp only [Nat.choose_one_right,Nat.add_sub_cancel] at h
      have h' := congrArg (fun d : ℕ => (d:ℤ)) h
      push_cast at h' ⊢
      linarith
  rw [Int.modEq_iff_dvd]
  refine ⟨-2*(n.choose 4:ℤ),?_⟩
  linarith

def isPeriodL (M : ℤ) (p : ℕ) := ∀ n : ℕ, W (3*(n+p)) ≡ W (3*n) [ZMOD M]

def cycleL (M : ℤ) (L : List ℤ) : Prop :=
  W 0 % M = 1 ∧ ∃ h : 0 < L.length,
    (∀ n : ℕ, W (3*(n+1)) % M = L.get ⟨n % L.length,Nat.mod_lt n h⟩) ∧
    isPeriodL M L.length ∧ (∀ p, 0 < p → isPeriodL M p → L.length ≤ p)

theorem checkCycleL (k : ℕ) (hk : k ≤ 3) (L : List ℤ) (hlen : L.length = 2*3^k)
    (hv : ∀ i : Fin L.length, polyL (i.val+1) % (3:ℤ)^(k+2) = L.get i)
    (hp : ∀ i : Fin L.length, 0 < i.val →
      ¬ (polyL i.val ≡ 1 [ZMOD 3^(k+2)] ∧ polyL (i.val+1) ≡ -1 [ZMOD 3^(k+2)])) :
    cycleL (3^(k+2)) L := by
  have hl : 0 < L.length := by rw [hlen]; positivity
  have hq (n : ℕ) : W3 n ≡ polyL n [ZMOD 3^(k+2)] :=
    (wL_243 n).of_dvd (show (3:ℤ)^(k+2) ∣ 3^5 from pow_dvd_pow 3 (by omega))
  refine ⟨?_,hl,?_,?_,?_⟩
  · rw [prove_claim_1.1]
    exact Int.emod_eq_of_lt (by decide) (one_lt_pow₀ (by norm_num) (by omega))
  · intro n
    rw [W_eq]
    have hm : n+1 ≡ (n % L.length)+1 [MOD 2*3^k] := by
      rw [← hlen]
      exact (Nat.mod_modEq n L.length).symm.add_right 1
    exact Eq.trans ((wL_period k hm).trans (hq _)) (hv ⟨_,Nat.mod_lt _ hl⟩)
  · intro n
    rw [W_eq,W_eq,hlen]
    apply wL_period
    exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).mpr (by simp))
  intro p hpos hper
  by_contra! ht
  have h0 := hper 0
  have h1 := hper 1
  rw [W_eq,W_eq,zero_add,W3_zero] at h0
  rw [W_eq,W_eq,add_comm 1,wL1] at h1
  exact hp ⟨p,ht⟩ hpos ⟨(hq p).symm.trans h0,(hq _).symm.trans h1⟩

def listL2 : List ℤ := [8,1]

def claim_5 : Prop := cycleL (3^2) listL2

set_option maxHeartbeats 800000 in
theorem prove_claim_5 : claim_5 :=
  checkCycleL 0 (by decide) listL2 (by decide) (by decide +kernel) (by decide +kernel)

def listL3 : List ℤ := [26,19,26,1,8,1]

def claim_6 : Prop := cycleL (3^3) listL3

set_option maxHeartbeats 800000 in
theorem prove_claim_6 : claim_6 :=
  checkCycleL 1 (by decide) listL3 (by decide) (by decide +kernel) (by decide +kernel)

def listL4 : List ℤ := [80,19,26,28,62,28,26,19,80,1,62,55,53,19,53,55,62,1]

def claim_7 : Prop := cycleL (3^4) listL4

set_option maxHeartbeats 800000 in
theorem prove_claim_7 : claim_7 :=
  checkCycleL 2 (by decide) listL4 (by decide) (by decide +kernel) (by decide +kernel)

def listL5 : List ℤ := [242,19,188,109,62,28,107,19,80,82,224,217,53,181,53,217,224,82,80,19,107,28,62,109,188,19,242,1,224,55,134,181,215,136,224,163,161,19,26,190,62,190,26,19,161,163,224,136,215,181,134,55,224,1]

def claim_8 : Prop := cycleL (3^5) listL5

set_option maxHeartbeats 800000 in
theorem prove_claim_8 : claim_8 :=
  checkCycleL 3 (by decide) listL5 (by decide) (by decide +kernel) (by decide +kernel)

def blockPalL (M : ℤ) (start len : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ len → W (3*(start+i)) ≡ W (3*(start+(len+1-i))) [ZMOD M]

theorem wL80 : W3 80 ≡ 505 [ZMOD 729] := by
  rw [← signL_abs 80]
  have hh := (absL_729 80).mul_left ((-1:ℤ)^80)
  refine hh.trans ?_
  norm_num [Int.ModEq,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

theorem pal_breakL (k : ℕ) (hk : 6 ≤ k) :
    ¬ W3 2 ≡ W3 (3^(k-2)+1-2) [ZMOD 3^k] := by
  have hq : 3^(k-2) ≡ 81 [MOD 2*3^4] := by
    obtain ⟨r,hr⟩ := Odd.pow (by decide : Odd (3:ℕ)) (n := k-6)
    rw [show k-2=4+(k-6) by omega,pow_add,hr]
    change 81*(2*r+1) ≡ 81 [MOD 162]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega)]
    exact ⟨r,by omega⟩
  have hp : 81 ≤ 3^(k-2) := Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ k-2 by omega)
  have he : 3^(k-2)+1-2 ≡ 80 [MOD 2*3^4] :=
    (hq.add_right 1).sub (by omega) (by decide) (Nat.ModEq.refl 2)
  have hv : W3 (3^(k-2)+1-2) ≡ 505 [ZMOD 729] := (wL_period 4 he).trans wL80
  intro hh
  rw [wL2] at hh
  exact (by decide : ¬ (19:ℤ) ≡ 505 [ZMOD 729])
    (((hh.of_dvd (show (729:ℤ) ∣ 3^k from pow_dvd_pow 3 hk))).trans hv)

def bothBlocksFailL : Prop :=
  ∀ k : ℕ, 6 ≤ k → ¬ blockPalL (3^k) 0 (3^(k-2)) ∧
    ¬ blockPalL (3^k) (3^(k-2)) (3^(k-2))

theorem prove_bothBlocksFailL : bothBlocksFailL := by
  intro k hk
  have hp : 81 ≤ 3^(k-2) := Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ k-2 by omega)
  constructor
  · intro h
    have hh := h 2 (by decide) (by omega)
    rw [zero_add,zero_add,W_eq,W_eq] at hh
    exact pal_breakL k hk hh
  intro h
  have hi (n : ℕ) : W3 (3^(k-2)+n) ≡ -W3 n [ZMOD 3^k] := by
    have hh := absL_step (k-2) n 1
    rw [mul_one,add_comm n,pow_one,neg_one_mul,Nat.sub_add_cancel (by omega)] at hh
    exact hh
  have hh := h 2 (by decide) (by omega)
  rw [W_eq,W_eq] at hh
  have hx := (((hi 2).symm.trans hh).trans (hi _)).neg
  rw [neg_neg,neg_neg] at hx
  exact pal_breakL k hk hx

def palPatternL (M : ℤ) : Prop :=
  W 0 % M = 1 ∧ ∃ b : ℕ, 0 < b ∧ isPeriodL M (2*b) ∧
    blockPalL M 0 b ∧ blockPalL M b b

theorem evenPerL {k b : ℕ} (hk : 6 ≤ k) (h : isPeriodL (3^k) (2*b)) :
    81 ∣ b := by
  have hr : isPeriodL (3^5) ((2*b)%54) := by
    intro n
    have t := (h n).of_dvd (show (3:ℤ)^5 ∣ 3^k from pow_dvd_pow 3 (by omega))
    rw [W_eq,W_eq] at t ⊢
    exact (wL_period 3 ((Nat.mod_modEq (2*b) 54).add_left n)).trans t
  obtain ⟨_,_,_,_,hmin⟩ := prove_claim_8
  have hm : (2*b)%54 = 0 := by
    by_contra! hx
    have hy := hmin _ (Nat.pos_of_ne_zero hx) hr
    change 54 ≤ (2*b)%54 at hy
    omega
  have hs := (h 0).of_dvd (show (729:ℤ) ∣ 3^k from pow_dvd_pow 3 hk)
  rw [zero_add,W_eq,W_eq,W3_zero] at hs
  have ht : W3 ((2*b)%162) ≡ 1 [ZMOD 729] :=
    (wL_period 4 (Nat.mod_modEq (2*b) 162)).trans hs
  have hh : 81 ∣ b ∨ (2*b)%162 = 54 ∨ (2*b)%162 = 108 := by omega
  rcases hh with h0|h1|h2
  · exact h0
  · rw [h1,← signL_abs 54] at ht
    have hh := ((absL_729 54).mul_left ((-1:ℤ)^54)).symm.trans ht
    norm_num [Int.ModEq,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at hh
  rw [h2,← signL_abs 108] at ht
  have hh := ((absL_729 108).mul_left ((-1:ℤ)^108)).symm.trans ht
  norm_num [Int.ModEq,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at hh

def claim_9 : Prop := ∀ k : ℕ, 6 ≤ k → ¬ palPatternL (3^k)

theorem prove_claim_9 : claim_9 := by
  rintro k hk ⟨_,b,hb,hper,hpal,_⟩
  have hw := evenPerL hk hper
  have hu := (hpal 2 (by decide) (by omega)).of_dvd
    (show (729:ℤ) ∣ 3^k from pow_dvd_pow 3 hk)
  rw [zero_add,zero_add,W_eq,W_eq,wL2] at hu
  have ht : (19:ℤ) ≡ W3 ((b+1-2)%162) [ZMOD 729] :=
    hu.trans (wL_period 4 (Nat.mod_modEq (b+1-2) 162).symm)
  have hv : (b+1-2)%162 = 80 ∨ (b+1-2)%162 = 161 := by omega
  rcases hv with h1|h2
  · rw [h1] at ht
    exact (by decide : ¬ (19:ℤ) ≡ 505 [ZMOD 729]) (ht.trans wL80)
  rw [h2] at ht
  have hs : W3 161 ≡ -W3 80 [ZMOD 729] := by
    have hh := absL_step 4 80 1
    rw [pow_one,neg_one_mul] at hh
    exact hh
  exact (by decide : ¬ (19:ℤ) ≡ -505 [ZMOD 729]) ((ht.trans hs).trans wL80.neg)

def claim_10 : Prop := ∀ p : ℕ, p.Prime → ∀ m n r : ℕ, m < p^(r+1) → n < p^(r+1) →
    m.choose n ≡ ∏ i ∈ range (r+1), (m/p^i%p).choose (n/p^i%p) [MOD p]

theorem prove_claim_10 : claim_10 := by
  intro p hp m n r hm hn
  have : Fact p.Prime := ⟨hp⟩
  exact Choose.choose_modEq_prod_range_choose_nat hm hn

def claim_11 : Prop := ∀ n k l : ℕ, l ≤ 2 →
    (9*n).choose (9*k+3*l) ≡ (3*n).choose (3*k+l) [MOD 3]

theorem prove_claim_11 : claim_11 := by
  intro n k l _
  rw [show 9*n=3*(3*n) by omega, show 9*k+3*l=3*(3*k+l) by omega]
  exact Choose.choose_mul_mul_modEq_choose_nat

theorem choose3_L {x : ℕ} (hx : 2 ≤ x) :
    (x.choose 3:ℤ) * 6 = (x:ℤ)*(x-1:ℤ)*(x-2:ℤ) := by
  have h1 := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq x 1)
  have h2 := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq x 2)
  rw [Nat.choose_one_right] at h1
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at h1 h2
  norm_num at h1 h2
  linear_combination ((x:ℤ)-2)*h1 + 2*h2

def proofStep3921_12 : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k b : ℕ, b ≤ 2 →
    (9*n).choose (9*k+3*b) ≡ (3*n).choose (3*k+b) [MOD 3^l]

theorem refute_proofStep3921_12 : ¬ proofStep3921_12 := by
  intro h
  obtain ⟨N,hN⟩ := h 5 (by decide)
  let n := 3*N+1
  have he := hN n (by unfold n;omega) 0 1 (by decide)
  norm_num only [mul_zero,zero_add,mul_one,Nat.choose_one_right] at he
  have hd := dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp he.symm) (2:ℤ)
  have hc := choose3_L (x := 9*n) (by unfold n;omega)
  have hh : (2:ℤ) * (↑((9*n).choose 3) - ↑(3*n)) = 81 * ((n:ℤ)^2*(3*n-1)) := by
    push_cast at hc ⊢
    linarith only [hc]
  rw [hh] at hd
  change (81:ℤ)*3 ∣ _ at hd
  rw [mul_dvd_mul_iff_left (by norm_num)] at hd
  unfold n at hd
  push_cast at hd
  have hi : ((3:ℤ)*N+1)^2*(3*(3*N+1)-1) = 3*(27*(N:ℤ)^3+24*(N:ℤ)^2+7*N)+2 := by ring
  rw [hi] at hd
  omega

theorem val243_L (n : ℕ) : W (3*n) ≡ polyL n [ZMOD 243] := by
  rw [W_eq];exact wL_243 n

def proofStep3921_17 : Prop :=
  ∀ n₀ : ℕ, 1 ≤ n₀ → ∀ n : ℕ, n₀ ≤ n →
    W (9*n) ≡ (-1:ℤ)^n [ZMOD 3^((3*n₀-1)/2)]

theorem refute_proofStep3921_17 : ¬ proofStep3921_17 := by
  intro h
  have hh := (val243_L 12).of_dvd (by decide : (81:ℤ) ∣ 243)
  exact (by decide : ¬ polyL 12 ≡ (-1:ℤ)^4 [ZMOD 81])
    (hh.symm.trans (h 3 (by decide) 4 (by decide)))

def proofStep3921_18 : Prop :=
  ∀ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    W (9*n+3) ≡ -(-1:ℤ)^n [ZMOD 3^((3*n₀+1)/2)]

theorem refute_proofStep3921_18 : ¬ proofStep3921_18 := by
  intro h
  exact (by decide : ¬ polyL 10 ≡ -(-1:ℤ)^3 [ZMOD 243])
    ((val243_L 10).symm.trans (h 3 3 (by decide)))

def proofStep3921_19 : Prop :=
  ∀ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    W (9*n+6) ≡ -(-1:ℤ)^n * 8 [ZMOD 3^((3*n₀+1)/2)]

theorem refute_proofStep3921_19 : ¬ proofStep3921_19 := by
  intro h
  exact (by decide : ¬ polyL 11 ≡ -(-1:ℤ)^3*8 [ZMOD 243])
    ((val243_L 11).symm.trans (h 3 3 (by decide)))

def claim_20 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    W (9*n+3) = -∑ k ∈ range (3*n+2), ((9*n+3).choose (3*k) : ℤ) * W (3*k)

theorem refute_claim_20 : ¬ claim_20 := by
  intro he
  have h := he 2 (by decide)
  have hz := denSumL (by decide : 0 < 3) (by decide : 0 < 7)
  rw [supportedSumL (by decide) _ (fun k hk => by simp [fullL,hk])] at hz
  change W (3*7) = -∑ k ∈ range (7+1), ((3*7).choose (3*k):ℤ)*W (3*k) at h
  change ∑ k ∈ range (7+1), ((3*7).choose (3*k):ℤ)*W (3*k) = 0 at hz
  rw [hz,W_eq,wL7] at h
  norm_num at h

def claim_21 : Prop :=
  ∀ n : ℕ, W (9*n+6) ≡ -1-24-3 [ZMOD 3^3] ∧ (-1:ℤ)-24-3 ≡ -1 [ZMOD 3^3]

theorem refute_claim_21 : ¬ claim_21 := by
  intro he
  have h := (he 1).1
  change W (3*5) ≡ -1-24-3 [ZMOD 3^3] at h
  rw [W_eq,wL5] at h
  exact (by decide : ¬ (-136085041:ℤ) ≡ -1-24-3 [ZMOD 3^3]) h

def stepsL (d r N : ℕ) : ℤ :=
  ∑ k ∈ range (N/d+1), (N.choose (d*k+r):ℤ) * (-1)^k

def rowsignL (d r j : ℕ) : ℤ := if j % d = r then (-1:ℤ)^j else 0

theorem selectL {d r : ℕ} (hd : Odd d) (hr : r < d) (n : ℕ) :
    binL (rowsignL d r) n = (-1:ℤ)^r * stepsL d r n := by
  let S := (range (n/d+1)).filter fun k => d*k+r ≤ n
  have he : stepsL d r n = ∑ k ∈ S, (n.choose (d*k+r):ℤ) * (-1)^k := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hk'
    have hlt : n < d*k+r := lt_of_not_ge (fun ht => hk' (mem_filter.mpr ⟨hk,ht⟩))
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul]
  rw [he,Finset.mul_sum,binL]
  symm
  apply sum_of_injOn (fun k => d*k+r)
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_right_cancel he)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  · intro i hi hn
    have hu : i%d ≠ r := by
      intro hx
      have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hh : d*(i/d)+r=i := by rw [← hx,add_comm,Nat.mod_add_div]
      exact hn ⟨i/d,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right hle)),hh.le.trans hle⟩,hh⟩
    simp [rowsignL,hu]
  intro i _
  simp only [rowsignL,add_comm (d*i) r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
    ite_true,pow_add,pow_mul,hd.neg_one_pow]
  ring

theorem rowsign_stepL {d : ℕ} (hd : 0 < d) (r : ℕ) (hr : r < d) :
    ∃ s : ℕ, s < d ∧ ∀ k, rowsignL d r (k+1) = -rowsignL d s k := by
  refine ⟨(r+d-1)%d,Nat.mod_lt _ hd,?_⟩
  intro k
  have hh : (k+1)%d = r ↔ k%d = (r+d-1)%d := by
    have he : (r+d-1+1)%d = r := by rw [Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hr]
    constructor
    · intro h; exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h.trans he.symm)
    intro h; exact Eq.trans ((show k ≡ r+d-1 [MOD d] from h).add_right 1) he
  simp only [rowsignL,hh,pow_succ]
  split <;> ring

theorem stayZeroL {d n : ℕ} {M : ℤ} (hd : Odd d)
    (hb : ∀ r, r < d → M ∣ stepsL d r n) (N : ℕ) (hN : n ≤ N) (r : ℕ) (hr : r < d) :
    M ∣ stepsL d r N := by
  have hu (m : ℕ) (hm : n ≤ m) (i : ℕ) (hi : i < d) : M ∣ binL (rowsignL d i) m := by
    induction m,hm using Nat.le_induction generalizing i with
    | base => rw [selectL hd hi]; exact dvd_mul_of_dvd_right (hb i hi) _
    | succ m _ ih =>
      obtain ⟨s,hs,he⟩ := rowsign_stepL hd.pos i hi
      rw [binL_succ]
      refine dvd_add (ih i hi) ?_
      have hh := dvd_neg.mpr (ih s hs)
      simpa only [binL,he,mul_neg,Finset.sum_neg_distrib] using hh
  have he := dvd_mul_of_dvd_right (hu N hN r hr) ((-1:ℤ)^r)
  simpa only [selectL hd hr,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow] using he

def fastStepsL (d r N : ℕ) : ℤ :=
  ∑ k ∈ range (N/d+1), ((N.descFactorial (d*k+r) / (d*k+r).factorial : ℕ):ℤ)*(-1)^k

theorem steps_eq_fast (d r N : ℕ) : stepsL d r N = fastStepsL d r N := by
  simp only [stepsL,fastStepsL,Nat.choose_eq_descFactorial_div_factorial]

set_option maxHeartbeats 800000 in
theorem vanish81L (r : ℕ) (hr : r < 27) : (81:ℤ) ∣ stepsL 27 r 81 := by
  rw [steps_eq_fast]
  have hall : ∀ i : Fin 27, (81:ℤ) ∣ fastStepsL 27 i.val 81 := by decide +kernel
  exact hall ⟨r,hr⟩

def s27L (n j : ℕ) (b : ℤ) : ℤ := ∑ k ∈ range (n+1), ((27*n).choose (27*k+j):ℤ) * (-1)^k*b

def s27ShortL (n j : ℕ) (b : ℤ) : ℤ := ∑ k ∈ range n, ((27*n).choose (27*k+j):ℤ) * (-1)^k*b

theorem s27L_eq (n j : ℕ) (b : ℤ) : s27L n j b = stepsL 27 j (27*n)*b := by
  rw [stepsL,Nat.mul_div_cancel_left _ (by decide),sum_mul]; rfl

theorem s27ShortL_eq (n j : ℕ) (b : ℤ) (hj : 0 < j) : s27ShortL n j b = s27L n j b := by
  rw [s27L,sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : 27*n < 27*n+j)]
  simp [s27ShortL]

theorem all81L {n j : ℕ} (hn : 3 ≤ n) (hj : j < 27) (b : ℤ) :
    s27L n j b ≡ 0 [ZMOD 81] := by
  rw [s27L_eq,Int.modEq_iff_dvd,zero_sub,dvd_neg]
  exact dvd_mul_of_dvd_left (stayZeroL (by decide) vanish81L _ (by omega) _ hj) _

def claim_22 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    s27L n 0 1 ≡ (if n = 1 then 0 else if n = 2 then -18 else 0) [ZMOD 3^4] ∧
    s27ShortL n 3 (-1) ≡ (if n = 1 then -9 else 0) [ZMOD 3^4] ∧
    s27L n 6 19 ≡ (if n = 1 then 36 else 0) [ZMOD 3^4] ∧
    s27ShortL n 9 26 ≡ (if n = 1 then -3 else if n = 2 then 9 else 0) [ZMOD 3^4] ∧
    s27L n 12 28 ≡ (if n = 1 then 45 else 0) [ZMOD 3^4] ∧
    s27ShortL n 15 (-19) ≡ (if n = 1 then 36 else 0) [ZMOD 3^4] ∧
    s27L n 18 28 ≡ (if n = 1 then 3 else if n = 2 then 9 else 0) [ZMOD 3^4] ∧
    s27ShortL n 21 26 ≡ (if n = 1 then -36 else 0) [ZMOD 3^4] ∧
    s27ShortL n 24 19 ≡ (if n = 1 then 9 else 0) [ZMOD 3^4]

set_option maxHeartbeats 800000 in
theorem prove_claim_22 : claim_22 := by
  intro n hn
  simp only [s27ShortL_eq _ _ _ (by decide : 0 < 3),s27ShortL_eq _ _ _ (by decide : 0 < 9),
    s27ShortL_eq _ _ _ (by decide : 0 < 15),s27ShortL_eq _ _ _ (by decide : 0 < 21),
    s27ShortL_eq _ _ _ (by decide : 0 < 24)]
  by_cases ht : n < 3
  · interval_cases n <;> simp only [s27L_eq,steps_eq_fast] <;> decide +kernel
  have ha : n ≠ 1 := by omega
  have hb : n ≠ 2 := by omega
  simp only [ha,hb,ite_false]
  repeat' first | constructor | exact all81L (by omega) (by decide) _

noncomputable def D3L : ℂ := Complex.I * ↑(Real.sqrt 3)
noncomputable def omegaL : ℂ := (-1+D3L)/2

theorem D3L_sq : D3L^2 = -3 := by
  rw [D3L,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem omegaL_sq : omegaL^2 = (-1-D3L)/2 := by
  rw [omegaL]
  linear_combination D3L_sq / 4

theorem omegaL_cube : omegaL^3 = 1 := by
  rw [pow_succ,omegaL_sq,omegaL]
  linear_combination - D3L_sq / 4

theorem omegaL_ne : omegaL ≠ 1 := by
  intro h
  have he : D3L = 3 := by rw [omegaL] at h; linear_combination 2*h
  have hd := D3L_sq
  rw [he] at hd
  norm_num at hd

theorem omegaL_prim : IsPrimitiveRoot omegaL 3 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) omegaL_cube
  intro j hj hl
  interval_cases j
  · simpa only [pow_one] using omegaL_ne
  intro hh
  have he := omegaL_cube
  rw [pow_succ,hh,one_mul] at he
  exact omegaL_ne he

def claim_23 : Prop := D3L^2 = -3 ∧ IsPrimitiveRoot omegaL 3 ∧
    omegaL^2 = (starRingEnd ℂ) omegaL ∧ omegaL^2 = (-1-D3L)/2

theorem prove_claim_23 : claim_23 := by
  refine ⟨D3L_sq,omegaL_prim,?_,omegaL_sq⟩
  rw [omegaL_sq,omegaL,D3L]
  simp [map_ofNat]
  ring

theorem geomFilterL {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d) (n : ℕ) :
    ∑ j ∈ range d, (z^n)^j = if d ∣ n then (d:ℂ) else 0 := by
  split
  next h => simp [(hz.pow_eq_one_iff_dvd _).mpr h]
  next h =>
    rw [geom_sum_eq (mt (hz.pow_eq_one_iff_dvd _).mp h),← pow_mul,mul_comm n d,
      pow_mul,hz.pow_eq_one,one_pow,sub_self,zero_div]

theorem rootWeightL {r : ℕ} (hr : r < 3) (k : ℕ) :
    ∑ j ∈ range 3, (omegaL^j)^(3-r)*(omegaL^j)^k =
      if k%3=r then (3:ℂ) else 0 := by
  have he (j : ℕ) : (omegaL^j)^(3-r)*(omegaL^j)^k = (omegaL^(3-r+k))^j := by
    rw [← pow_add,← pow_mul,← pow_mul,mul_comm]
  simp only [he,geomFilterL omegaL_prim]
  norm_num [show 3 ∣ 3-r+k ↔ k%3=r by omega]

noncomputable def filteredL (N r : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (N/3+1), (N.choose (3*k+r):ℂ)*x^(3*k+r)
noncomputable def complexMeanL (N r : ℕ) (x : ℂ) : ℂ :=
  (1/3)*∑ j ∈ range 3, (omegaL^j)^(3-r)*(1+omegaL^j*x)^N

theorem filterL_sum (N r : ℕ) (hr : r < 3) (x : ℂ) :
    filteredL N r x = ∑ j ∈ range (N+1), if j%3=r then (N.choose j : ℂ)*x^j else 0 := by
  let S := (range (N/3+1)).filter fun k => 3*k+r ≤ N
  have he : filteredL N r x = ∑ k ∈ S, (N.choose (3*k+r):ℂ)*x^(3*k+r) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hk'
    have hlt : N < 3*k+r := lt_of_not_ge (fun ht => hk' (mem_filter.mpr ⟨hk,ht⟩))
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul]
  rw [he]
  apply sum_of_injOn (fun k => 3*k+r)
  · intro i _ j _ h; change 3*i+r=3*j+r at h;omega
  · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  · intro i hi hn
    have hu : i%3 ≠ r := by
      intro hx
      have hle := mem_range.mp hi
      exact hn ⟨i/3,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by change 3*(i/3)+r=i; omega⟩
    simp [hu]
  intro i _
  rw [ite_eq_left_iff.mpr (by omega)]

theorem filterEvalL : ∀ N r : ℕ, r < 3 → ∀ x : ℂ, filteredL N r x = complexMeanL N r x := by
  intro N r hr x
  rw [filterL_sum _ _ hr,complexMeanL]
  simp_rw [add_comm (1:ℂ),add_pow,one_pow,mul_one,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he (j : ℕ) : (1/3:ℂ)*((omegaL^j)^(3-r)*((omegaL^j*x)^i*(N.choose i:ℂ))) =
      ((N.choose i:ℂ)*x^i/3) * ((omegaL^j)^(3-r)*(omegaL^j)^i) := by rw [mul_pow];ring
  simp only [he,← Finset.mul_sum,rootWeightL hr]
  split <;> ring

def claim_24 : Prop :=
  ∀ (n : ℕ) (x : ℂ),
    ((∑ k ∈ range (n+1), ((3*n).choose (3*k):ℂ)*x^(3*k)) =
      (1/3)*∑ j ∈ range 3, (1+omegaL^j*x)^(3*n)) ∧
    ((∑ k ∈ range (n+1), ((3*n+1).choose (3*k):ℂ)*x^(3*k)) =
      (1/3)*∑ j ∈ range 3, (1+omegaL^j*x)^(3*n+1)) ∧
    ((∑ k ∈ range (n+1), ((3*n+1).choose (3*k+1):ℂ)*x^(3*k+1)) =
      (1/3)*∑ j ∈ range 3, omegaL^(2*j)*(1+omegaL^j*x)^(3*n+1)) ∧
    ((∑ k ∈ range n, ((3*n+1).choose (3*k+2):ℂ)*x^(3*k+2)) =
      (1/3)*∑ j ∈ range 3, omegaL^j*(1+omegaL^j*x)^(3*n+1)) ∧
    ((∑ k ∈ range (n+1), ((3*n+2).choose (3*k):ℂ)*x^(3*k)) =
      (1/3)*∑ j ∈ range 3, (1+omegaL^j*x)^(3*n+2)) ∧
    ((∑ k ∈ range (n+1), ((3*n+2).choose (3*k+1):ℂ)*x^(3*k+1)) =
      (1/3)*∑ j ∈ range 3, omegaL^(2*j)*(1+omegaL^j*x)^(3*n+2)) ∧
    ((∑ k ∈ range (n+1), ((3*n+2).choose (3*k+2):ℂ)*x^(3*k+2)) =
      (1/3)*∑ j ∈ range 3, omegaL^j*(1+omegaL^j*x)^(3*n+2))

theorem prove_claim_24 : claim_24 := by
  intro n x
  have unit (j : ℕ) : (omegaL^j)^3 = 1 := by
    rw [← pow_mul,mul_comm j,pow_mul,omegaL_cube,one_pow]
  have square (j : ℕ) : (omegaL^j)^2 = omegaL^(2*j) := by
    rw [← pow_mul,mul_comm j]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have ha := filterEvalL (3*n) 0 (by decide) x
    rw [filteredL,show (3*n)/3 = n by omega,complexMeanL] at ha
    simpa only [add_zero,Nat.sub_zero,unit,one_mul] using ha
  · have ha := filterEvalL (3*n+1) 0 (by decide) x
    rw [filteredL,show (3*n+1)/3 = n by omega,complexMeanL] at ha
    simpa only [add_zero,Nat.sub_zero,unit,one_mul] using ha
  · have ha := filterEvalL (3*n+1) 1 (by decide) x
    rw [filteredL,show (3*n+1)/3 = n by omega,complexMeanL] at ha
    simpa only [show 3-1=2 by decide,square] using ha
  · have ha := filterEvalL (3*n+1) 2 (by decide) x
    rw [filteredL,show (3*n+1)/3 = n by omega,complexMeanL] at ha
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (show 3*n+1 < 3*n+2 by omega),Nat.cast_zero,zero_mul,add_zero] at ha
    simpa only [show 3-2=1 by decide,pow_one] using ha
  · have ha := filterEvalL (3*n+2) 0 (by decide) x
    rw [filteredL,show (3*n+2)/3 = n by omega,complexMeanL] at ha
    simpa only [add_zero,Nat.sub_zero,unit,one_mul] using ha
  · have ha := filterEvalL (3*n+2) 1 (by decide) x
    rw [filteredL,show (3*n+2)/3 = n by omega,complexMeanL] at ha
    simpa only [show 3-1=2 by decide,square] using ha
  · have ha := filterEvalL (3*n+2) 2 (by decide) x
    rw [filteredL,show (3*n+2)/3 = n by omega,complexMeanL] at ha
    simpa only [show 3-2=1 by decide,pow_one] using ha

def claim_25 : Prop := ∀ n : ℕ, ∀ x : ℂ,
    filteredL (3*n) 1 x = complexMeanL (3*n) 1 1

def proofStep3921_26 : Prop := ∀ n : ℕ, ∀ x : ℂ,
    filteredL (3*n) 2 x = complexMeanL (3*n) 2 1

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  have he := (h 1 0).trans (filterEvalL _ 1 (by decide) 1).symm
  norm_num [filteredL,sum_range_succ,Nat.choose] at he

theorem refute_proofStep3921_26 : ¬ proofStep3921_26 := by
  intro h
  have he := (h 1 0).trans (filterEvalL _ 2 (by decide) 1).symm
  norm_num [filteredL,sum_range_succ,Nat.choose] at he

def firstStepOneL : Prop := ∀ n : ℕ,
    -(stepsL 3 1 (3*n):ℂ) = complexMeanL (3*n) 1 1

theorem refute_firstStepOneL : ¬ firstStepOneL := by
  intro h
  have he := (h 1).trans (filterEvalL _ 1 (by decide) 1).symm
  norm_num [stepsL,filteredL,sum_range_succ,Nat.choose] at he

def firstStepTwoL : Prop := ∀ n : ℕ,
    -8*(stepsL 3 2 (3*n):ℂ) = -8*complexMeanL (3*n) 2 1

theorem refute_firstStepTwoL : ¬ firstStepTwoL := by
  intro h
  have he := h 2
  rw [← filterEvalL _ _ (by decide)] at he
  norm_num [stepsL,filteredL,sum_range_succ,Nat.choose] at he

theorem minusFilterL (N r : ℕ) :
    filteredL N r (-1) = (-1:ℂ)^r * (stepsL 3 r N:ℂ) := by
  simp only [filteredL,stepsL,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,pow_mul]
  norm_num
  ring

theorem rootStepL {N r : ℕ} (hN : 0 < N) (hr : r < 3) :
    3 * ((-1:ℂ)^r * (stepsL 3 r N:ℂ)) =
      omegaL^(3-r)*(1-omegaL)^N + (omegaL^2)^(3-r)*(1-omegaL^2)^N := by
  rw [← minusFilterL, filterEvalL _ _ hr]
  simp only [complexMeanL,sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,
    mul_neg_one,add_neg_cancel,zero_pow hN.ne',mul_zero,sub_eq_add_neg]
  ring

theorem omegaL_left : (1-omegaL)^3 = -3*D3L := by
  rw [omegaL]
  linear_combination ((9-D3L)/8)*D3L_sq

theorem omegaL_right : (1-omegaL^2)^3 = 3*D3L := by
  rw [omegaL_sq]
  linear_combination ((9+D3L)/8)*D3L_sq

theorem powersL : ∀ n b r : ℕ, b < 3 → r < 3 → 0 < 3*n+b →
  ((-1:ℂ)^r * (stepsL 3 r (3*n+b):ℂ)) =
    (1/3)*(omegaL^(3-r)*(-3*D3L)^n*(1-omegaL)^b +
      (omegaL^2)^(3-r)*(3*D3L)^n*(1-omegaL^2)^b) := by
  intro n b r _ hr hn
  have he := rootStepL hn hr
  rw [pow_add (1-omegaL), pow_add (1-omegaL^2),pow_mul,pow_mul,omegaL_left,omegaL_right] at he
  linear_combination he / 3

def claim_29 : Prop := ∀ n : ℕ, 1 ≤ n →
  (stepsL 3 0 (3*n):ℂ) = complexMeanL (3*n) 0 (-1) ∧
    complexMeanL (3*n) 0 (-1) = (3:ℂ)^(n-1)*((-D3L)^n+D3L^n)

theorem prove_claim_29 : claim_29 := by
  intro n hn
  have he := (minusFilterL (3*n) 0).symm.trans (filterEvalL _ 0 (by decide) _)
  rw [pow_zero,one_mul] at he
  refine ⟨he,?_⟩
  rw [← he]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := powersL (k+1) 0 0 (by decide) (by decide) (by omega)
  have heq : (omegaL^2)^3 = 1 := by rw [← pow_mul,mul_comm (2:ℕ),pow_mul,omegaL_cube,one_pow]
  simp only [add_zero,pow_zero,one_mul,mul_one,Nat.sub_zero,omegaL_cube,heq] at h
  rw [h]
  simp only [Nat.succ_sub_one,show -3*D3L=3*(-D3L) by ring,mul_pow,pow_succ]
  ring

def claim_28 : Prop := ∀ n b r : ℕ, b < 3 → r < 3 → 0 < 3*n+b → (b = 0 → r = 1) → (b = 2 → r ≠ 2) →
  ((-1:ℂ)^r * (stepsL 3 r (3*n+b):ℂ)) =
    (1/3)*(omegaL^(3-r)*(-3*D3L)^n*(1-omegaL)^b +
      (omegaL^2)^(3-r)*(3*D3L)^n*(1-omegaL^2)^b)

theorem prove_claim_28 : claim_28 := fun n b r hb hr hp _ _ => powersL n b r hb hr hp

theorem sixStepL {N r : ℕ} (hN : 0 < N) (hr : r < 3) :
    stepsL 3 r (N+6) = -27 * stepsL 3 r N := by
  have h := rootStepL (N := N+6) (by omega) hr
  have ha : (1-omegaL)^6 = -27 := by
    rw [show 6=(3:ℕ)*2 by decide,pow_mul,omegaL_left,mul_pow,D3L_sq]
    norm_num
  have hb : (1-omegaL^2)^6 = -27 := by
    rw [show 6=(3:ℕ)*2 by decide,pow_mul,omegaL_right,mul_pow,D3L_sq]
    norm_num
  rw [pow_add (1-omegaL),pow_add (1-omegaL^2),ha,hb] at h
  apply Int.cast_injective (α := ℂ)
  push_cast
  apply mul_left_cancel₀ (show (3:ℂ)*(-1)^r ≠ 0 by simp)
  linear_combination h + 27*(rootStepL hN hr)

theorem sixManyL {a r : ℕ} (ha : 0 < a) (hr : r < 3) (q : ℕ) :
    stepsL 3 r (a + 6*q) = (-27:ℤ)^q * stepsL 3 r a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add,mul_one,← add_assoc,sixStepL (by omega) hr,ih,pow_succ',mul_assoc]

def claim_30 : Prop :=
  (∀ n : ℕ, Odd n → stepsL 3 0 (3*n) = 0) ∧
  (∀ q : ℕ, 0 < q → stepsL 3 0 (3*(2*q)) = 2*(-1:ℤ)^q*3^(3*q-1) ∧
    stepsL 3 0 (3*(2*q)) ≡ 0 [ZMOD 9])

theorem prove_claim_30 : claim_30 := by
  constructor
  · rintro _ ⟨q,rfl⟩
    rw [show 3*(2*q+1)=3+6*q by omega,sixManyL (by decide) (by decide)]
    norm_num [stepsL,sum_range_succ,Nat.choose]
  rintro (_|q) hq
  · omega
  have he : stepsL 3 0 (3*(2*(q+1))) = (-27:ℤ)^q * (-18) := by
    rw [show 3*(2*(q+1))=6+6*q by omega,sixManyL (by decide) (by decide)]
    norm_num [stepsL,sum_range_succ,Nat.choose]
  rw [he]
  constructor
  · rw [show 3*(q+1)-1=3*q+2 by omega,pow_add (3:ℤ),pow_mul,show (-27:ℤ)=(-1)*3^3 by norm_num,
      mul_pow,pow_succ (-1:ℤ)]
    ring
  rw [Int.modEq_iff_dvd,zero_sub,dvd_neg]
  exact dvd_mul_of_dvd_right (by decide : (9:ℤ) ∣ -18) _

theorem altSum9L {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ range (n+1), ((3*n).choose (3*k):ℤ)*(-1)^k ≡ 0 [ZMOD 9] := by
  have hs : stepsL 3 0 (3*n) ≡ 0 [ZMOD 9] := by
    rcases Nat.even_or_odd n with ⟨q,hq⟩|ho
    · rw [show n=2*q by omega]
      exact (prove_claim_30.2 _ (by omega)).2
    rw [prove_claim_30.1 _ ho]
  simpa only [stepsL,Nat.mul_div_cancel_left _ (by decide : 0 < 3),add_zero] using hs

def claim_31 : Prop := ∀ n : ℕ, (∃ a : ℤ, valL 3 unrestrictedL n = (a:ℚ)) ∧
    W (3*n) ≡ (-1:ℤ)^n [ZMOD 9]

theorem prove_claim_31 : claim_31 := by
  intro n
  refine ⟨⟨W3 n,(intL_cast _ _ _).symm⟩,?_⟩
  rw [W_eq]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,W3_zero,pow_zero]
    have hp := Nat.pos_of_ne_zero hn
    have hh := altSum9L hp
    rw [sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at hh
    rw [W3_rec hp]
    have hs : ∑ k ∈ range n, ((3*n).choose (3*k):ℤ)*W3 k ≡
        ∑ k ∈ range n, ((3*n).choose (3*k):ℤ)*(-1)^k [ZMOD 9] :=
      Int.ModEq.sum fun k hk => (ih k (mem_range.mp hk)).mul_left _
    apply hs.neg.trans
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm]
    simpa only [Int.modEq_iff_dvd,zero_sub,dvd_neg] using hh

def claim_32 : Prop := ∀ m : ℕ, W (6*m) ≡ 1 [ZMOD 3^2] ∧ W (6*m+3) ≡ -1 [ZMOD 3^2]

theorem prove_claim_32 : claim_32 := by
  intro m
  have ha := (prove_claim_31 (2*m)).2
  have hb := (prove_claim_31 (2*m+1)).2
  rw [show 3*(2*m)=6*m by omega,pow_mul] at ha
  rw [show 3*(2*m+1)=6*m+3 by omega,pow_succ (-1:ℤ),pow_mul (-1:ℤ)] at hb
  norm_num at ha hb
  exact ⟨ha,hb⟩

def proofStep3921_33 : Prop := ∀ q : ℕ,
    -stepsL 3 1 (3*(2*q+1)) = -3 * (-27:ℤ)^q ∧
    -stepsL 3 1 (3*(2*(q+1))) = -9 * (-27:ℤ)^q

theorem refute_proofStep3921_33 : ¬ proofStep3921_33 := by
  intro h
  have he := h 0
  norm_num [stepsL,sum_range_succ,Nat.choose] at he

theorem oddEvenOneL : ∀ q : ℕ,
    -stepsL 3 1 (3*(2*q+1)) = -3 * (-27:ℤ)^q ∧
    -stepsL 3 1 (3*(2*(q+1))) = 9 * (-27:ℤ)^q := by
  intro q
  rw [show 3*(2*q+1)=3+6*q by omega,show 3*(2*(q+1))=6+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]

def proofStep3921_34 : Prop := ∀ q : ℕ,
    -8 * stepsL 3 2 (3*(2*q+1)) = -24 * (-27:ℤ)^q ∧
    -8 * stepsL 3 2 (3*(2*(q+1))) = -72 * (-27:ℤ)^q

theorem prove_proofStep3921_34 : proofStep3921_34 := by
  intro q
  rw [show 3*(2*q+1)=3+6*q by omega,show 3*(2*(q+1))=6+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]
  all_goals ring

def proofStep3921_35 : Prop := ∀ q : ℕ,
    stepsL 3 0 (3*(2*q+1)+1) = -3 * (-27:ℤ)^q ∧
    stepsL 3 0 (3*(2*q)+1) = (-27:ℤ)^q

theorem prove_proofStep3921_35 : proofStep3921_35 := by
  intro q
  rw [show 3*(2*q+1)+1=4+6*q by omega,show 3*(2*q)+1=1+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]

def proofStep3921_36 : Prop := ∀ q : ℕ,
    -stepsL 3 1 (3*(2*q+1)+1) = 3 * (-27:ℤ)^q ∧
    -stepsL 3 1 (3*(2*q)+1) = -(-27:ℤ)^q

theorem refute_proofStep3921_36 : ¬ proofStep3921_36 := by
  intro h
  have he := h 0
  norm_num [stepsL,sum_range_succ,Nat.choose] at he

theorem oddEvenNextL : ∀ q : ℕ,
    -stepsL 3 1 (3*(2*q+1)+1) = -3 * (-27:ℤ)^q ∧
    -stepsL 3 1 (3*(2*q)+1) = -(-27:ℤ)^q := by
  intro q
  rw [show 3*(2*q+1)+1=4+6*q by omega,show 3*(2*q)+1=1+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]

def proofStep3921_37 : Prop := ∀ q : ℕ,
    stepsL 3 2 (3*(2*q+1)+1) = -48 * (-27:ℤ)^q ∧
    stepsL 3 2 (3*(2*q)+1) = 0

theorem refute_proofStep3921_37 : ¬ proofStep3921_37 := by
  intro h
  have he := h 0
  norm_num [stepsL,sum_range_succ,Nat.choose] at he

theorem weightedTwoL : ∀ q : ℕ,
    -8 * stepsL 3 2 (3*(2*q+1)+1) = -48 * (-27:ℤ)^q ∧
    -8 * stepsL 3 2 (3*(2*q)+1) = 0 := by
  intro q
  rw [show 3*(2*q+1)+1=4+6*q by omega,show 3*(2*q)+1=1+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]
  ring

def claim_38 : Prop := ∀ q : ℕ,
    stepsL 3 0 (3*(2*q+1)+2) = -9 * (-27:ℤ)^q ∧
    stepsL 3 0 (3*(2*q)+2) = (-27:ℤ)^q

theorem prove_claim_38 : claim_38 := by
  intro q
  rw [show 3*(2*q+1)+2=5+6*q by omega,show 3*(2*q)+2=2+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]

def claim_39 : Prop := ∀ q : ℕ,
    -stepsL 3 1 (3*(2*q+1)+2) = 0 ∧
    -stepsL 3 1 (3*(2*q)+2) = -2 * (-27:ℤ)^q

theorem prove_claim_39 : claim_39 := by
  intro q
  rw [show 3*(2*q+1)+2=5+6*q by omega,show 3*(2*q)+2=2+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]

def proofStep3921_40 : Prop := ∀ n : ℕ,
    -8*(stepsL 3 2 (3*n+2):ℂ) = -8 * complexMeanL (3*n+2) 2 (-1)
      ∧ -8*(stepsL 3 2 (3*n+2):ℂ) =
      -8/3*(omegaL^2*(-3*D3L)^n*(1-omegaL)^2 + omegaL*(3*D3L)^n*(1-omegaL^2)^2)
      ∧ -8*(stepsL 3 2 (3*n+2):ℂ) =
      8*(omegaL^2*(-3*D3L)^n + omegaL*(3*D3L)^n)

theorem refute_proofStep3921_40 : ¬ proofStep3921_40 := by
  intro h
  have hx := (h 1).2.1
  have ha : (1-omegaL)^2 = -3*omegaL := by
    rw [omegaL]
    linear_combination D3L_sq / 4
  have hb : (1-omegaL^2)^2 = -3*omegaL^2 := by
    rw [omegaL_sq]
    linear_combination D3L_sq / 4
  rw [ha,hb] at hx
  norm_num [stepsL,sum_range_succ,Nat.choose] at hx
  ring_nf at hx
  norm_num at hx

def proofStep3921_41 : Prop := ∀ q : ℕ,
    -8 * stepsL 3 2 (3*(2*q+1)+2) = -72 * (-27:ℤ)^q ∧
    -8 * stepsL 3 2 (3*(2*q)+2) = 8 * (-27:ℤ)^q

theorem refute_proofStep3921_41 : ¬ proofStep3921_41 := by
  intro h
  have he := h 1
  norm_num [stepsL,sum_range_succ,Nat.choose] at he

theorem lastParityL : ∀ q : ℕ,
    -8 * stepsL 3 2 (3*(2*q+1)+2) = -72 * (-27:ℤ)^q ∧
    -8 * stepsL 3 2 (3*(2*q)+2) = -8 * (-27:ℤ)^q := by
  intro q
  rw [show 3*(2*q+1)+2=5+6*q by omega,show 3*(2*q)+2=2+6*q by omega,
    sixManyL (by decide) (by decide),sixManyL (by decide) (by decide)]
  constructor <;> norm_num [stepsL,sum_range_succ,Nat.choose,mul_comm]
  ring

theorem vanish27L (r : ℕ) (hr : r < 9) : (27:ℤ) ∣ stepsL 9 r 27 := by
  rw [steps_eq_fast]
  have hall : ∀ i : Fin 9, (27:ℤ) ∣ fastStepsL 9 i.val 27 := by decide +kernel
  exact hall ⟨r,hr⟩

def patL (d j : ℕ) : ℤ :=
  if 3 ∣ j then (-1:ℤ)^j * (1+9*↑((j%d)/3)*(↑((j%d)/3)-1)) else 0

theorem patVanishL {d : ℕ} (hd : Odd d) (h3 : 3 ∣ d) (N : ℕ) (M : ℤ)
    (hz : ∀ r, r < d → M ∣ stepsL d r N) : M ∣ binL (patL d) N := by
  let b := fun r : ℕ => if 3 ∣ r then (1+9*(↑(r/3):ℤ)*(↑(r/3)-1)) else 0
  have he (j : ℕ) : patL d j = ∑ r ∈ range d, rowsignL d r j * b r := by
    rw [sum_eq_single (j%d)]
    · have hh : 3 ∣ j%d ↔ 3 ∣ j := Nat.dvd_mod_iff h3
      simp [rowsignL,b,hh,patL,mul_ite]
    · intro r _ hr
      simp [rowsignL,Ne.symm hr]
    simp [Nat.mod_lt _ hd.pos]
  simp only [binL,he,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine Finset.dvd_sum fun r hr => ?_
  rw [← Finset.sum_mul]
  change M ∣ binL (rowsignL d r) N * b r
  rw [selectL hd (mem_range.mp hr)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hz _ (mem_range.mp hr)) _) _

theorem patRecL {d : ℕ} {M : ℤ} (hd : Odd d) (h3 : 3 ∣ d)
    (hs : ∀ r, r < d → M ∣ stepsL d r (3*d)) (hm : M ∣ 243)
    (hb : ∀ i : Fin d, polyL i.val ≡ patL d (3*i.val) [ZMOD M]) (n : ℕ) :
    W (3*n) ≡ patL d (3*n) [ZMOD M] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < d
    · exact ((val243_L n).of_dvd hm).trans (hb ⟨n,hn⟩)
    have hv := patVanishL hd h3 (3*n) M
      (stayZeroL hd hs _ (Nat.mul_le_mul_left 3 (not_lt.mp hn)))
    rw [supportedSumL (by decide : 0 < 3) _ (fun j hj => by simp [patL,hj]),
      sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at hv
    rw [prove_claim_1.2 _ (hd.pos.trans_le (not_lt.mp hn))]
    have he : (∑ k ∈ range n, ((3*n).choose (3*k):ℤ)*W (3*k)) ≡
        ∑ k ∈ range n, ((3*n).choose (3*k):ℤ)*patL d (3*k) [ZMOD M] :=
      Int.ModEq.sum fun k hk => (ih k (mem_range.mp hk)).mul_left _
    apply he.neg.trans
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm]
    exact hv

theorem patStepL {d : ℕ} (hd : Odd d) (h3 : 3 ∣ d)
    (m r : ℕ) (hr : 3*r < d) : patL d (d*m+3*r) = (-1:ℤ)^m * polyL r := by
  have hv : 3 ∣ d*m+3*r := dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_right _ _)
  rw [patL,ite_eq_left hv,polyL,add_comm (d*m) (3*r),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
    Nat.mul_div_cancel_left _ (by decide),pow_add,pow_mul,pow_mul,hd.neg_one_pow]
  norm_num
  ring

def claim_13 : Prop :=
  ∀ n : ℕ, W (9*n) ≡ (-1:ℤ)^n [ZMOD 3^3] ∧ W (9*n+3) = -(-1:ℤ)^n ∧
    W (9*n+6) ≡ -(-1:ℤ)^n*8 [ZMOD 3^3]

theorem refute_claim_13 : ¬ claim_13 := by
  intro he
  have hv := (he 1).2.1
  rw [show 9*1+3=3*4 by decide,W_eq,wL4] at hv
  norm_num at hv

def allResiduesL : Prop :=
  ∀ n : ℕ, W (9*n) ≡ (-1:ℤ)^n [ZMOD 3^3] ∧ W (9*n+3) ≡ -(-1:ℤ)^n [ZMOD 3^3] ∧
    W (9*n+6) ≡ -(-1:ℤ)^n*8 [ZMOD 3^3]

theorem prove_allResiduesL : allResiduesL := by
  intro n
  have he (r : ℕ) (hr : 3*r < 9) (b : ℤ) (hv : polyL r ≡ b [ZMOD 3^3]) :
      W (9*n+3*r) ≡ (-1:ℤ)^n*b [ZMOD 3^3] := by
    have h := patRecL (by decide : Odd 9) (by decide) vanish27L (by decide) (by decide +kernel) (3*n+r)
    rw [show 3*(3*n+r)=9*n+3*r by omega,patStepL (by decide) (by decide) n r hr] at h
    exact h.trans (hv.mul_left _)
  refine ⟨?_,?_,?_⟩
  · simpa using he 0 (by decide) 1 (by decide)
  · simpa using he 1 (by decide) (-1) (by decide)
  simpa [neg_mul] using he 2 (by decide) (-8) (by decide)

def claim_14 : Prop :=
  (W 0 = 1 ∧ W 3 = -1 ∧ W 6 = 19 ∧ W 6 ≡ -8 [ZMOD 27]) ∧
  (∀ n : ℕ, 3 ≤ n → W (9*n) ≡ (-1:ℤ)^n [ZMOD 3^3]) ∧
  (W 9 = -1513 ∧ W 9 ≡ -1 [ZMOD 3^3] ∧ W 18 = 105261234643 ∧ W 18 ≡ 1 [ZMOD 3^3]) ∧
  (∀ n : ℕ, 2 ≤ n → W (9*n+3) ≡ (-1:ℤ)^(n-1) [ZMOD 3^3]) ∧
  (W 12 = 315523 ∧ W 12 ≡ 1 [ZMOD 3^3]) ∧
  (∀ n : ℕ, 2 ≤ n → W (9*n+6) ≡ (-1:ℤ)^(n-1)*8 [ZMOD 3^3]) ∧
  (W 15 = -136085041 ∧ W 15 ≡ 8 [ZMOD 3^3])

theorem prove_claim_14 : claim_14 := by
  have sign (n : ℕ) (hn : 2 ≤ n) : -(-1:ℤ)^n = (-1:ℤ)^(n-1) := by
    rw [show (-1:ℤ)^n = (-1:ℤ)^(n-1)*(-1) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  have h3 : W 3 = -1 := (W_eq 1).trans wL1
  have h6 : W 6 = 19 := (W_eq 2).trans wL2
  have h9 : W 9 = -1513 := (W_eq 3).trans wL3
  have h12 : W 12 = 315523 := (W_eq 4).trans wL4
  have h15 : W 15 = -136085041 := (W_eq 5).trans wL5
  have h18 : W 18 = 105261234643 := (W_eq 6).trans wL6
  refine ⟨⟨prove_claim_1.1,h3,h6,by rw [h6]; decide⟩,fun n _ => (prove_allResiduesL n).1,
    ⟨h9,by rw [h9]; decide,h18,by rw [h18]; decide⟩,?_,⟨h12,by rw [h12]; decide⟩,?_,
    ⟨h15,by rw [h15]; decide⟩⟩
  · intro n hn
    rw [← sign n hn]
    exact (prove_allResiduesL n).2.1
  intro n hn
  rw [← sign n hn]
  exact (prove_allResiduesL n).2.2

def claim_15 : Prop :=
  ∀ m : ℕ, W (18*m) ≡ 1 [ZMOD 3^3] ∧ W (18*m+3) ≡ -1 [ZMOD 3^3] ∧
    W (18*m+6) ≡ -8 [ZMOD 3^3] ∧ W (18*m+9) ≡ -1 [ZMOD 3^3] ∧
    W (18*m+12) ≡ 1 [ZMOD 3^3] ∧ W (18*m+15) ≡ 8 [ZMOD 3^3]

theorem prove_claim_15 : claim_15 := by
  intro m
  have ha := prove_allResiduesL (2*m)
  have hb := prove_allResiduesL (2*m+1)
  rw [show 9*(2*m)=18*m by omega,pow_mul] at ha
  rw [show 9*(2*m+1)=18*m+9 by omega,pow_succ (-1:ℤ),pow_mul (-1:ℤ),
    add_assoc,add_assoc] at hb
  norm_num at ha hb
  exact ⟨ha.1,ha.2.1,ha.2.2,hb⟩

def claim_16 : Prop :=
  ∀ n : ℕ, W (27*n) ≡ (-1:ℤ)^n [ZMOD 3^4] ∧
    W (27*n+3) ≡ -(-1:ℤ)^n [ZMOD 3^4] ∧
    W (27*n+6) ≡ (-1:ℤ)^n * 19 [ZMOD 3^4] ∧
    W (27*n+24) ≡ (-1:ℤ)^n * 19 [ZMOD 3^4] ∧
    W (27*n+15) ≡ -(-1:ℤ)^n * 19 [ZMOD 3^4] ∧
    W (27*n+9) ≡ (-1:ℤ)^n * 26 [ZMOD 3^4] ∧
    W (27*n+21) ≡ (-1:ℤ)^n * 26 [ZMOD 3^4] ∧
    W (27*n+12) ≡ (-1:ℤ)^n * 28 [ZMOD 3^4] ∧
    W (27*n+18) ≡ (-1:ℤ)^n * 28 [ZMOD 3^4]

theorem prove_claim_16 : claim_16 := by
  intro n
  have he (r : ℕ) (b : ℤ) (hr : 3*r < 27) (hv : polyL r ≡ b [ZMOD 3^4]) :
      W (27*n+3*r) ≡ (-1:ℤ)^n*b [ZMOD 3^4] := by
    have h := patRecL (by decide : Odd 27) (by decide) vanish81L (by decide) (by decide +kernel) (9*n+r)
    rw [show 3*(9*n+r)=27*n+3*r by omega,patStepL (by decide) (by decide) n r hr] at h
    exact h.trans (hv.mul_left _)
  rw [neg_mul ((-1:ℤ)^n) 19,← mul_neg]
  refine ⟨?_,?_,he 2 19 (by decide) (by decide),he 8 19 (by decide) (by decide),he 5 (-19) (by decide) (by decide),
    he 3 26 (by decide) (by decide),he 7 26 (by decide) (by decide),he 4 28 (by decide) (by decide),he 6 28 (by decide) (by decide)⟩
  · simpa using he 0 1 (by decide) (by decide)
  simpa using he 1 (-1) (by decide) (by decide)

def claim_42 : Prop := (List.range 11).map (fun n => |W (3*n)|) =
    [1,1,19,1513,315523,136085041,105261234643,132705221399353,
      254604707462013571,705927677520644167681,2716778010767155313771539]

theorem prove_claim_42 : claim_42 := by
  rw [claim_42,show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide]
  simp only [List.map_cons,List.map_nil,W_eq,W3_zero,wL1,wL2,wL3,wL4,wL5,wL6,wL7,wL8,wL9,wL10]
  norm_num

noncomputable def chunkL (N r t : ℕ) : ℤ :=
  -∑ k ∈ range t, (N.choose (9*k+r):ℤ) * W (9*k+r)

theorem chunksL (N n : ℕ) :
    -(∑ k ∈ range (3*n), (N.choose (3*k):ℤ)*W (3*k)) =
    chunkL N 0 n + chunkL N 3 n + chunkL N 6 n := by
  induction n with
  | zero => simp [chunkL]
  | succ n ih =>
    rw [Nat.mul_succ,show 3*n+3=3*n+1+1+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,neg_add,neg_add,neg_add,ih]
    unfold chunkL
    rw [sum_range_succ,sum_range_succ,sum_range_succ,show 3*(3*n)=9*n by omega,
      show 3*(3*n+1)=9*n+3 by omega,show 3*(3*n+1+1)=9*n+6 by omega]
    simp only [add_zero]
    ring

theorem vanishCasesL {N r : ℕ} (hN : N=21 ∨ N=24 ∨ 27 ≤ N)
    (hr : r=0 ∨ r=3 ∨ r=6) : (27:ℤ) ∣ stepsL 9 r N := by
  rcases hN with rfl|rfl|hN
  · rw [steps_eq_fast]; rcases hr with rfl|rfl|rfl <;> decide +kernel
  · rw [steps_eq_fast]; rcases hr with rfl|rfl|rfl <;> decide +kernel
  exact stayZeroL (by decide) vanish27L _ hN _ (by omega)

theorem fullChunkL {n N r : ℕ} (hN : N=21 ∨ N=24 ∨ 27 ≤ N)
    (hr : r=0 ∨ r=3 ∨ r=6) (hn : N/9=n) :
    chunkL N r (n+1) ≡ 0 [ZMOD 27] := by
  have hh : ∃ b : ℤ, ∀ k : ℕ, W (9*k+r) ≡ (-1:ℤ)^k*b [ZMOD 27] := by
    rcases hr with rfl|rfl|rfl
    · exact ⟨1,fun k => by simpa using (prove_allResiduesL k).1⟩
    · exact ⟨-1,fun k => by simpa using (prove_allResiduesL k).2.1⟩
    exact ⟨-8,fun k => by simpa [neg_mul] using (prove_allResiduesL k).2.2⟩
  obtain ⟨b,hb⟩ := hh
  have he : chunkL N r (n+1) ≡ -(stepsL 9 r N * b) [ZMOD 27] := by
    unfold chunkL stepsL
    rw [hn,sum_mul]
    apply Int.ModEq.neg
    refine Int.ModEq.sum fun k _ => ?_
    rw [mul_assoc]
    exact (hb k).mul_left _
  apply he.trans
  rw [Int.modEq_iff_dvd,zero_sub,neg_neg]
  exact dvd_mul_of_dvd_left (vanishCasesL hN hr) _

theorem shortChunkL {n N r : ℕ} (hN : N=21 ∨ N=24 ∨ 27 ≤ N)
    (hr : r=0 ∨ r=3 ∨ r=6) (hn : N/9=n) :
    chunkL N r n ≡ (N.choose (9*n+r):ℤ)*W (9*n+r) [ZMOD 27] := by
  have hh := fullChunkL hN hr hn
  unfold chunkL at *
  rw [sum_range_succ,neg_add,← sub_eq_add_neg] at hh
  simpa using hh.add_right ((N.choose (9*n+r):ℤ)*W (9*n+r))

def claim_43 : Prop := ∀ n : ℕ, 3 ≤ n →
    W (9*n) = -(∑ k ∈ range (3*n), ((9*n).choose (3*k):ℤ)*W (3*k)) ∧
    W (9*n) = chunkL (9*n) 0 n + chunkL (9*n) 3 n + chunkL (9*n) 6 n ∧
    chunkL (9*n) 0 n ≡ (-1:ℤ)^n [ZMOD 27] ∧
    chunkL (9*n) 3 n ≡ 0 [ZMOD 27] ∧
    chunkL (9*n) 6 n ≡ 0 [ZMOD 27]

theorem prove_claim_43 : claim_43 := by
  intro n hn
  have hN : (9*n)=21 ∨ (9*n)=24 ∨ 27 ≤ (9*n) := by omega
  have hh : (9*n)/9=n := by omega
  have he := prove_claim_1.2 (3*n) (by omega)
  rw [show 3*(3*n)=(9*n) by omega] at he
  refine ⟨he,?_,?_,?_,?_⟩
  · rw [he,chunksL]
  · have hx := shortChunkL hN (r := 0) (by decide) hh
    simp only [add_zero,Nat.choose_self,Nat.cast_one,one_mul] at hx
    exact hx.trans (prove_allResiduesL n).1
  · have hx := shortChunkL hN (r := 3) (by decide) hh
    rw [Nat.choose_eq_zero_of_lt (by omega : (9*n) < 9*n+3),Nat.cast_zero,zero_mul] at hx
    exact hx
  · have hx := shortChunkL hN (r := 6) (by decide) hh
    rw [Nat.choose_eq_zero_of_lt (by omega : (9*n) < 9*n+6),Nat.cast_zero,zero_mul] at hx
    exact hx

def claim_44 : Prop := ∀ n : ℕ, 2 ≤ n →
    W (9*n+3) = chunkL (9*n+3) 0 (n+1) + chunkL (9*n+3) 3 n + chunkL (9*n+3) 6 n ∧
    chunkL (9*n+3) 0 (n+1) ≡ 0 [ZMOD 27] ∧
    chunkL (9*n+3) 3 n ≡ -(-1:ℤ)^n [ZMOD 27] ∧
    chunkL (9*n+3) 6 n ≡ 0 [ZMOD 27]

theorem prove_claim_44 : claim_44 := by
  intro n hn
  have hN : (9*n+3)=21 ∨ (9*n+3)=24 ∨ 27 ≤ (9*n+3) := by omega
  have hh : (9*n+3)/9=n := by omega
  have he := prove_claim_1.2 (3*n+1) (by omega)
  rw [show 3*(3*n+1)=(9*n+3) by omega] at he
  refine ⟨?_,?_,?_,?_⟩
  · rw [he,sum_range_succ,neg_add,chunksL]
    unfold chunkL
    rw [sum_range_succ,show 3*(3*n)=9*n by omega]
    simp only [add_zero]
    ring
  · exact fullChunkL hN (r := 0) (by decide) hh
  · have hx := shortChunkL hN (r := 3) (by decide) hh
    simp only [Nat.choose_self,Nat.cast_one,one_mul] at hx
    exact hx.trans (prove_allResiduesL n).2.1
  · have hx := shortChunkL hN (r := 6) (by decide) hh
    rw [Nat.choose_eq_zero_of_lt (by omega : (9*n+3) < 9*n+6),Nat.cast_zero,zero_mul] at hx
    exact hx

def claim_45 : Prop := ∀ n : ℕ, 2 ≤ n →
    W (9*n+6) = -(∑ k ∈ range (3*n+2), ((9*n+6).choose (3*k):ℤ)*W (3*k)) ∧
    W (9*n+6) = chunkL (9*n+6) 0 (n+1) + chunkL (9*n+6) 3 (n+1) + chunkL (9*n+6) 6 n ∧
    chunkL (9*n+6) 0 (n+1) ≡ 0 [ZMOD 27] ∧
    chunkL (9*n+6) 3 (n+1) ≡ 0 [ZMOD 27] ∧
    chunkL (9*n+6) 6 n ≡ -(-1:ℤ)^n*8 [ZMOD 27]

theorem prove_claim_45 : claim_45 := by
  intro n hn
  have hN : (9*n+6)=21 ∨ (9*n+6)=24 ∨ 27 ≤ (9*n+6) := by omega
  have hh : (9*n+6)/9=n := by omega
  have he := prove_claim_1.2 (3*n+2) (by omega)
  rw [show 3*(3*n+2)=(9*n+6) by omega] at he
  refine ⟨he,?_,?_,?_,?_⟩
  · rw [he,sum_range_succ,sum_range_succ,neg_add,neg_add,chunksL]
    unfold chunkL
    rw [sum_range_succ,sum_range_succ,show 3*(3*n+1)=9*n+3 by omega,show 3*(3*n)=9*n by omega]
    simp only [add_zero]
    ring
  · exact fullChunkL hN (r := 0) (by decide) hh
  · exact fullChunkL hN (r := 3) (by decide) hh
  · have hx := shortChunkL hN (r := 6) (by decide) hh
    simp only [Nat.choose_self,Nat.cast_one,one_mul] at hx
    exact hx.trans (prove_allResiduesL n).2.2

theorem Wlt_eq (m n : ℕ) : Wlt m (3*n) = intL 3 (uptoL m) n := fullL_mul (by decide) _ _
theorem Wgt_eq (m n : ℕ) : Wgt m (3*n) = intL 3 (fromL m) n := fullL_mul (by decide) _ _

theorem filtL (P : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    intL 3 P n = -∑ k ∈ (range n).filter (fun k => P (n-k)),
      ((3*n).choose (3*k):ℤ) * intL 3 P k := by
  rw [intL_rec _ _ hn,sum_filter]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have ht : n-k ≠ 0 := by have := mem_range.mp hk; omega
  simp [acceptL,ht]

def claim_46 : Prop := ∀ m : ℕ, 1 ≤ m → Wlt m 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
    Wlt m (3*n) = -∑ k ∈ Ico (n-m) n, ((3*n).choose (3*k):ℤ) * Wlt m (3*k)

theorem prove_claim_46 : claim_46 := by
  intro m _
  constructor
  · simpa using (Wlt_eq m 0).trans (intL_zero _ _)
  intro n hn
  have he : (range n).filter (fun k => uptoL m (n-k)) = Ico (n-m) n := by
    ext k
    simp [uptoL]
    omega
  simp only [Wlt_eq]
  rw [filtL _ hn,he]

def claim_47 : Prop := ∀ m : ℕ, 1 ≤ m → Wgt m 0 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → n < m → Wgt m (3*n) = 0) ∧
    ∀ n : ℕ, m ≤ n → Wgt m (3*n) =
      -∑ k ∈ range (n-m+1), ((3*n).choose (3*k):ℤ) * Wgt m (3*k)

theorem prove_claim_47 : claim_47 := by
  intro m hm
  refine ⟨?_,?_,?_⟩
  · simpa using (Wgt_eq m 0).trans (intL_zero _ _)
  · intro n hn hnm
    have he : (range n).filter (fun k => fromL m (n-k)) = ∅ := by
      ext k
      simp [fromL]
      omega
    rw [Wgt_eq,filtL _ hn,he,sum_empty,neg_zero]
  intro n hn
  have he : (range n).filter (fun k => fromL m (n-k)) = range (n-m+1) := by
    ext k
    simp [fromL]
    omega
  simp only [Wgt_eq]
  rw [filtL _ (by omega),he]

theorem agreeL (P : ℕ → Bool) (n : ℕ) (hp : ∀ i, 0 < i → i ≤ n → P i) :
    intL 3 P n = W3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,intL_zero,W3_zero]
    rw [intL_rec _ _ (by omega),W3_rec (by omega)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have ht := mem_range.mp hk
    rw [ih k ht (fun i hi hi' => hp i hi (by omega))]
    simp [acceptL,hp (n-k) (by omega) (by omega)]

def claim_48 : Prop := ∀ n : ℕ, Filter.Tendsto (fun m => Wlt m n) Filter.atTop (nhds (W n)) ∧ Wgt 1 n = W n

theorem prove_claim_48 : claim_48 := by
  intro n
  have he (m : ℕ) (hm : n/3 ≤ m) : Wlt m n = W n := by
    unfold Wlt W fullL
    split
    · exact agreeL _ _ (fun i _ hi => by simp [uptoL,hi.trans hm])
    rfl
  refine ⟨Filter.EventuallyEq.tendsto (Filter.eventually_atTop.mpr ⟨_,he⟩),?_⟩
  unfold Wgt W fullL
  split
  · exact agreeL _ _ (fun i hi _ => by simp [fromL]; omega)
  rfl

theorem alternatingL (n : ℕ) (f : ℕ → ℚ) (hp : ∀ j, j ≤ n → 0 ≤ f j)
    (hd : ∀ j, j < n → f (j+1) ≤ f j / 2) :
    f 0 / 2 ≤ ∑ j ∈ range (n+1), (-1:ℚ)^j*f j ∧
    ∑ j ∈ range (n+1), (-1:ℚ)^j*f j ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using (show f 0 / 2 ≤ f 0 by linarith [hp 0 le_rfl])
  | succ n ih =>
    have he := ih (fun j => f (j+1)) (fun j hj => hp _ (by omega)) (fun j hj => hd _ (by omega))
    have hv := hd 0 (by omega)
    have hz := hp 1 (by omega)
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    constructor <;> linarith [he.1,he.2]

noncomputable def signedL (P : ℕ → Bool) (n : ℕ) : ℚ := (-1)^n * coeffL 3 P n
noncomputable def partL (P : ℕ → Bool) (n j : ℕ) : ℚ :=
  if P (j+1) then signedL P (n-j)/(3*(j+1)).factorial else 0

theorem signRecL (P : ℕ → Bool) (n : ℕ) :
    signedL P (n+1) = ∑ j ∈ range (n+1), (-1:ℚ)^j * partL P n j := by
  rw [signedL,coeffL,inv_recurL (denL_one _ _) (by omega),← sum_range_reflect,
    ← sum_neg_distrib,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (-1:ℚ)^(n+1) = -((-1:ℚ)^j*(-1:ℚ)^(n-j)) := by
    rw [pow_succ,← pow_add,Nat.add_sub_of_le h,mul_neg_one]
  rw [he,Nat.add_sub_cancel,show n+1-(n-j)=j+1 by omega]
  by_cases hP : P (j+1)
  · simp only [partL,hP,ite_true,signedL,coeffL,denL,PowerSeries.coeff_mk,acceptL,
      or_true,Int.cast_one]
    ring
  simp [partL,hP,denL,acceptL]

theorem factorial24L (i : ℕ) (hi : 3 ≤ i) :
    24*(i.factorial:ℚ) ≤ ((i+3).factorial:ℚ) := by
  suffices 24*i.factorial ≤ (i+3).factorial by exact_mod_cast this
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    24 ≤ 6*5*4 := by decide
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem incSignL (P : ℕ → Bool) (h1 : P 1)
    (hd : ∀ j, P (j+2) → P (j+1)) (n : ℕ) :
    0 < signedL P n ∧ signedL P n / 12 ≤ signedL P (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hh (i : ℕ) (hi : i ≤ n) : 0 < signedL P i := by
      cases i with
      | zero => simp [signedL,coeffL_zero]
      | succ i =>
        have hi' := ih i (by omega)
        linarith [hi'.1,hi'.2]
    have hp (j : ℕ) (_ : j ≤ n) : 0 ≤ partL P n j := by
      unfold partL
      split
      · exact div_nonneg (hh (n-j) (by omega)).le (by positivity)
      exact le_rfl
    have hdec (j : ℕ) (hj : j < n) : partL P n (j+1) ≤ partL P n j / 2 := by
      by_cases h : P (j+2)
      · rw [partL,ite_eq_left h,partL,ite_eq_left (hd j h),div_div,div_le_div_iff₀
          (by positivity) (by positivity)]
        have hu := (ih (n-(j+1)) (by omega)).2
        rw [show n-(j+1)+1=n-j by omega] at hu
        have hv := factorial24L (3*(j+1)) (by omega)
        rw [show 3*(j+1)+3=3*(j+1+1) by omega] at hv
        have ht := mul_le_mul hu hv (by positivity) (hh _ (by omega)).le
        linarith
      rw [partL,ite_eq_right h]
      exact div_nonneg (hp j hj.le) (by norm_num)
    refine ⟨hh n le_rfl,?_⟩
    rw [signRecL]
    refine le_trans ?_ (alternatingL n _ hp hdec).1
    rw [partL,ite_eq_left h1]
    norm_num [Nat.factorial]
    linarith

theorem signIntL (P : ℕ → Bool) (h1 : P 1)
    (hd : ∀ j, P (j+2) → P (j+1)) (n : ℕ) :
    0 < (-1:ℤ)^n * intL 3 P n := by
  rw [← Int.cast_pos (R := ℚ),Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    intL_cast,valL,mul_left_comm]
  exact mul_pos (by positivity) (incSignL P h1 hd n).1

def claim_49 : Prop := (∀ n : ℕ, W n = 0 ↔ ¬3 ∣ n) ∧ ∀ n : ℕ, 0 < (-1:ℤ)^n * W (3*n)

theorem prove_claim_49 : claim_49 := by
  have h (n : ℕ) : 0 < (-1:ℤ)^n * W (3*n) := by
    rw [W_eq]
    exact signIntL _ rfl (fun _ _ => rfl) _
  refine ⟨?_,h⟩
  intro n
  constructor
  · rintro he ⟨k,rfl⟩
    exact (right_ne_zero_of_mul (h k).ne') he
  intro hn
  simp [W,fullL,hn]

def claim_50 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ,
    (Wlt m n = 0 ∧ Wgt m n = 0) ↔ ¬3 ∣ n

theorem prove_claim_50 : claim_50 := by
  intro m hm n
  constructor
  · rintro ⟨he,_⟩ ⟨k,rfl⟩
    have h := signIntL (uptoL m) (by simp [uptoL,hm])
      (fun j h => by simp [uptoL] at *; omega) k
    rw [Wlt_eq] at he
    exact (right_ne_zero_of_mul h.ne') he
  intro hn
  simp [Wlt,Wgt,fullL,hn]

theorem coeffTooHighL {K : Type} [Field K] {A : K⟦X⟧}
    (hA : PowerSeries.constantCoeff A = 0) {k n : ℕ} (h : n < k) :
    PowerSeries.coeff n (A^k) = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hA) k) n h

theorem negBinCoeffL {K : Type} [Field K] {A : K⟦X⟧}
    (hA : PowerSeries.constantCoeff A = 1) (n a : ℕ) (ha : 0 < a) :
    PowerSeries.coeff n (A⁻¹^a) = ∑ l ∈ range (n+1),
    ((a+l-1).choose l:K) * PowerSeries.coeff n ((1-A)^l) := by
  have h0 : PowerSeries.constantCoeff (1-A) = 0 := by rw [map_sub,map_one,hA,sub_self]
  have hs : PowerSeries.HasSubst (1-A) := PowerSeries.HasSubst.of_constantCoeff_zero h0
  have hu : PowerSeries.subst (1-A) (1:K⟦X⟧) = 1 :=
    by rw [← PowerSeries.coe_substAlgHom hs,map_one]
  have he : A⁻¹^a = PowerSeries.subst (1-A) ((PowerSeries.invOneSubPow K a).val) := by
    have hh := congrArg (PowerSeries.subst (1-A)) (PowerSeries.invOneSubPow K a).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow,PowerSeries.subst_mul hs,
      PowerSeries.subst_pow hs,PowerSeries.subst_sub hs,PowerSeries.subst_X hs,hu,sub_sub_cancel] at hh
    exact left_inv_eq_right_inv (show A⁻¹^a*A^a=1 by
      rw [← mul_pow,PowerSeries.inv_mul_cancel _ (by rw [hA];norm_num),one_pow]) hh
  rw [he,PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos K a ha,
    PowerSeries.coeff_subst' hs,finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · refine sum_congr rfl fun l _ => ?_
    rw [PowerSeries.coeff_mk,smul_eq_mul,← Nat.choose_symm (by omega : a-1 ≤ a-1+l),
      Nat.add_sub_cancel_left,show a-1+l=a+l-1 by omega]
  intro l hl
  rw [SetLike.mem_coe,mem_range]
  by_contra! h
  apply Function.mem_support.mp hl
  rw [coeffTooHighL h0 (show n < l by omega),smul_zero]

theorem geomCoeffL (P : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    coeffL 3 P n = ∑ k ∈ Icc 1 n, (-1:ℚ)^k * PowerSeries.coeff n ((denL 3 P - 1)^k) := by
  have h := negBinCoeffL (denL_one 3 P) n 1 (by decide)
  rw [coeffL,← pow_one (denL 3 P)⁻¹,h,← sum_range_add_sum_Ico _ (by omega : 1 ≤ n+1),
    show Ico 1 (n+1)=Icc 1 n by ext; simp]
  simp only [sum_range_one,pow_zero,PowerSeries.coeff_one,ite_eq_right hn.ne',mul_zero,zero_add]
  refine sum_congr rfl fun k _ => ?_
  rw [show 1+k-1=k by omega,Nat.choose_self,Nat.cast_one,one_mul,← neg_sub,neg_pow]
  rw [show (-1:ℚ⟦X⟧) = PowerSeries.C (-1) by simp,← map_pow,PowerSeries.coeff_C_mul]

def compsL (P : ℕ → Bool) (k n : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((range k).finsuppAntidiag n).filter fun f => ∀ i ∈ range k, 0 < f i ∧ P (f i)

def compSumL (P : ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, (-1:ℚ)^k *
    ∑ f ∈ compsL P k n, 1 / ∏ i ∈ range k, ((3*f i).factorial:ℚ)

theorem denTailCoeffL (P : ℕ → Bool) (i : ℕ) :
    PowerSeries.coeff i (denL 3 P - 1) =
      if 0 < i ∧ P i then 1/((3*i).factorial:ℚ) else 0 := by
  by_cases h : i = 0
  · simp [h,denL_one]
  simp [denL,PowerSeries.coeff_one,h,Nat.pos_of_ne_zero h,acceptL,ite_div]

theorem compCoeffL (P : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    (intL 3 P n:ℚ) = (3*n).factorial * compSumL P n := by
  rw [intL_cast,valL,geomCoeffL P hn,compSumL]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_pow]
  congr 1
  symm
  apply sum_of_injOn id (Set.injOn_id _)
  · exact fun f hf => (mem_filter.mp hf).1
  · intro f hf hx
    have he : ¬ ∀ i ∈ range k, 0 < f i ∧ P (f i) := fun h => hx ⟨f,mem_filter.mpr ⟨hf,h⟩,rfl⟩
    push Not at he
    obtain ⟨i,hi,hi'⟩ := he
    apply prod_eq_zero hi
    rw [denTailCoeffL,ite_eq_right]
    aesop
  intro f hf
  rw [id_eq,← prod_const_one (s := range k),← prod_div_distrib]
  exact prod_congr rfl fun i hi => by rw [denTailCoeffL,ite_eq_left ((mem_filter.mp hf).2 i hi)]

def claim_51 : Prop := ∀ n : ℕ, 1 ≤ n → (W (3*n):ℚ) = (3*n).factorial * compSumL unrestrictedL n

theorem prove_claim_51 : claim_51 := by
  intro n hn
  rw [W_eq]
  exact compCoeffL _ hn

def claim_52 : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    (Wlt m (3*n):ℚ) = (3*n).factorial * compSumL (uptoL m) n

theorem prove_claim_52 : claim_52 := by
  intro m n _ hn
  rw [Wlt_eq]
  exact compCoeffL _ hn

def claim_53 : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    (Wgt m (3*n):ℚ) = (3*n).factorial * compSumL (fromL m) n

theorem prove_claim_53 : claim_53 := by
  intro m n _ hn
  rw [Wgt_eq]
  exact compCoeffL _ hn

noncomputable def truPolyL (S : Finset ℕ) : ℚ⟦X⟧ :=
  ∑ i ∈ S, PowerSeries.C (-1 / ((3*i).factorial:ℚ)) * PowerSeries.X^i

noncomputable def trudiL (S : Finset ℕ) (n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, ∑ f ∈ S.piAntidiag k with (∑ i ∈ S, i*f i) = n,
    (Nat.multinomial S f:ℚ) * ∏ i ∈ S, (-1 / ((3*i).factorial:ℚ))^(f i)

theorem truncPolyL (P : ℕ → Bool) (S : Finset ℕ) (n : ℕ)
    (hS : ∀ i, i ≤ n → (i ∈ S ↔ 0 < i ∧ P i)) (k : ℕ) :
    (-1:ℚ)^k * PowerSeries.coeff n ((denL 3 P - 1)^k) =
    PowerSeries.coeff n ((truPolyL S)^k) := by
  have hd : (PowerSeries.X:ℚ⟦X⟧)^(n+1) ∣ (1-denL 3 P) - truPolyL S := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,sub_eq_zero,← neg_sub,map_neg,denTailCoeffL,truPolyL,map_sum]
    simp only [← PowerSeries.monomial_eq_C_mul_X_pow,PowerSeries.coeff_monomial]
    simp only [sum_ite_eq,hS i (by omega)]
    split <;> simp [neg_div]
  have he := PowerSeries.X_pow_dvd_iff.mp (hd.trans (sub_dvd_pow_sub_pow _ _ k)) n (by omega)
  rw [map_sub,sub_eq_zero,← neg_sub,neg_pow,show (-1:ℚ⟦X⟧) = PowerSeries.C (-1) by simp,
    ← map_pow,PowerSeries.coeff_C_mul] at he
  exact he

theorem trudiCoeffL (P : ℕ → Bool) (S : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hS : ∀ i, i ≤ n → (i ∈ S ↔ 0 < i ∧ P i)) :
    (intL 3 P n:ℚ) = (3*n).factorial * trudiL S n := by
  rw [intL_cast,valL,geomCoeffL P hn,trudiL]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [truncPolyL P S n hS k,truPolyL,sum_pow_eq_sum_piAntidiag,map_sum,sum_filter]
  refine sum_congr rfl fun f _ => ?_
  simp only [PowerSeries.coeff_natCast_mul,mul_pow,← map_pow,← pow_mul,prod_mul_distrib,
    ← map_prod,prod_pow_eq_pow_sum,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  by_cases h : ∑ i ∈ S, i*f i = n
  · simp only [h,ite_true,mul_one]
  simp only [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero]

def claim_54 : Prop := ∀ n : ℕ, 1 ≤ n →
    (W (3*n):ℚ) = (3*n).factorial * trudiL (Icc 1 n) n

theorem prove_claim_54 : claim_54 := by
  intro n hn
  rw [W_eq]
  exact trudiCoeffL _ _ hn (fun i hi => by simp [unrestrictedL,hi]; omega)

def claim_55 : Prop := ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    (Wlt m (3*n):ℚ) = (3*n).factorial * trudiL (Icc 1 m) n

theorem prove_claim_55 : claim_55 := by
  intro m n hm hn
  rw [Wlt_eq]
  exact trudiCoeffL _ _ (by omega) (fun i _ => by simp [uptoL]; omega)

def claim_56 : Prop := ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    (Wgt m (3*n):ℚ) = (3*n).factorial * trudiL (Icc m n) n

theorem prove_claim_56 : claim_56 := by
  intro m n hm hn
  rw [Wgt_eq]
  exact trudiCoeffL _ _ (by omega) (fun i hi => by simp [fromL,hi]; omega)

def hessL (a : ℕ → ℚ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of (fun i j => if j.val ≤ i.val+1 then a (i.val+1-j.val) else 0)

theorem hess_evalL {a b : ℕ → ℚ} (ha : a 0 = 1) (hb : b 0 = 1)
    (hr : ∀ m : ℕ, 0 < m → ∑ j ∈ range (m+1), b j * a (m-j) = 0) (n : ℕ) :
    (hessL a n).det = (-1:ℚ)^n * b n := by
  cases n with
  | zero => simp [hb]
  | succ n =>
    let C : Fin (n+1) → ℚ := fun i => ∑ j : Fin (n+1), b j.val • hessL a (n+1) i j
    have he (i : Fin (n+1)) :
        C i = ∑ j ∈ range (n+1), if j ≤ i.val+1 then b j * a (i.val+1-j) else 0 := by
      simp only [C,hessL,Matrix.of_apply,smul_eq_mul,mul_ite,mul_zero]
      exact Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val+1 then b j * a (i.val+1-j) else 0) _
    have hlast : C (Fin.last n) = -b (n+1) := by
      rw [he,Fin.val_last,sum_ite_of_true (fun j hj => (mem_range.mp hj).le)]
      have hh := hr (n+1) (by omega)
      rw [sum_range_succ,Nat.sub_self,ha,mul_one] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have hother (i : Fin (n+1)) (hi : i ≠ Fin.last n) : C i = 0 := by
      have ht : i.val < n := by
        have hv : i.val ≠ n := fun eq => hi (Fin.ext eq)
        omega
      have hf : (range (n+1)).filter (fun j => j ≤ i.val+1) = range (i.val+1+1) := by
        ext j
        simp only [mem_filter,mem_range]
        omega
      rw [he,← sum_filter,hf,hr _ (by omega)]
    let A := (hessL a (n+1)).updateCol 0 C
    have hdet : A.det = (hessL a (n+1)).det := by
      have hv := Matrix.det_updateCol_sum (hessL a (n+1)) 0 (fun j => b j.val)
      simpa only [Fin.val_zero,hb,one_smul] using hv
    have htri : (A.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      unfold A
      rw [Matrix.submatrix_apply,Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      simp only [hessL,Matrix.of_apply,Fin.val_succ,Fin.val_castSucc,ite_eq_right (by omega : ¬j.val+1 ≤ i.val+1)]
    have hone : (A.submatrix Fin.castSucc Fin.succ).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular _ htri]
      apply prod_eq_one
      intro i _
      unfold A
      rw [Matrix.submatrix_apply,Matrix.updateCol_ne (Fin.succ_ne_zero i)]
      simp [hessL,ha]
    rw [← hdet,Matrix.det_succ_column_zero,Finset.sum_eq_single (Fin.last n)]
    · rw [Fin.succAbove_last,hone,Fin.val_last,show A (Fin.last n) 0 = C (Fin.last n) from
        Matrix.updateCol_self,hlast,pow_succ]
      ring
    · intro i _ hi
      rw [show A i 0 = C i from Matrix.updateCol_self,hother i hi,mul_zero,zero_mul]
    simp

theorem detCoeffL {A B : ℚ⟦X⟧} (ha : PowerSeries.constantCoeff A = 1)
    (hb : PowerSeries.constantCoeff B = 1) (he : B*A=1) (n : ℕ) :
    (hessL (fun i => PowerSeries.coeff i A) n).det =
    (-1:ℚ)^n * PowerSeries.coeff n B := by
  refine hess_evalL (a := fun i => PowerSeries.coeff i A) (b := fun i => PowerSeries.coeff i B)
    (by simpa using ha) (by simpa using hb) ?_ n
  intro m hm
  have hh := congrArg (PowerSeries.coeff m) he
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one,ite_eq_right hm.ne'] at hh
  exact hh

def tableL (P : ℕ → Bool) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  hessL (fun i => (acceptL P i:ℚ)/(3*i).factorial) n

theorem detValueL (P : ℕ → Bool) (n : ℕ) :
    (intL 3 P n:ℚ) = (-1:ℚ)^n * (3*n).factorial * (tableL P n).det := by
  have hh := detCoeffL (A := denL 3 P) (B := (denL 3 P)⁻¹) (denL_one _ _)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply];exact coeffL_zero _ _)
    (PowerSeries.inv_mul_cancel _ (by rw [denL_one];norm_num)) n
  simp only [denL,PowerSeries.coeff_mk] at hh
  rw [intL_cast,valL,tableL,hh]
  have he : (-1:ℚ)^n * (-1:ℚ)^n = 1 := by rw [← mul_pow];norm_num
  change ((3*n).factorial:ℚ)*coeffL 3 P n = (-1:ℚ)^n * (3*n).factorial * ((-1:ℚ)^n * coeffL 3 P n)
  linear_combination -((3*n).factorial:ℚ) * coeffL 3 P n * he

def claim_57 : Prop := ∀ n : ℕ, 1 ≤ n → (W (3*n):ℚ) =
    (-1:ℚ)^n*(3*n).factorial * (hessL (fun i => 1/((3*i).factorial:ℚ)) n).det

theorem prove_claim_57 : claim_57 := by
  intro n _
  rw [W_eq]
  simpa [W3,tableL,acceptL,unrestrictedL] using detValueL unrestrictedL n

def claim_58 : Prop := ∀ m n : ℕ, 1 ≤ m → m ≤ n → (Wlt m (3*n):ℚ) =
    (-1:ℚ)^n*(3*n).factorial * (tableL (uptoL m) n).det

theorem prove_claim_58 : claim_58 := by
  intro m n _ _
  rw [Wlt_eq]
  exact detValueL _ _

def claim_59 : Prop := ∀ m n : ℕ, 1 ≤ m → m ≤ n → (Wgt m (3*n):ℚ) =
    (-1:ℚ)^n*(3*n).factorial * (tableL (fromL m) n).det

theorem prove_claim_59 : claim_59 := by
  intro m n _ _
  rw [Wgt_eq]
  exact detValueL _ _

def claim_60 : Prop := ∀ n : ℕ, 1 ≤ n →
    (-1:ℚ)^n/(3*n).factorial = (hessL (fun i => (W (3*i):ℚ)/(3*i).factorial) n).det

theorem prove_claim_60 : claim_60 := by
  intro n _
  have hh := detCoeffL (A := (denL 3 unrestrictedL)⁻¹) (B := denL 3 unrestrictedL)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply];exact coeffL_zero _ _)
    (denL_one _ _) (PowerSeries.mul_inv_cancel _ (by rw [denL_one];norm_num)) n
  have he (i : ℕ) : (W (3*i):ℚ)/(3*i).factorial = PowerSeries.coeff i (denL 3 unrestrictedL)⁻¹ := by
    rw [W_eq,W3,intL_cast,valL,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  simp only [he,hh]
  simp only [denL,PowerSeries.coeff_mk,acceptL,unrestrictedL,or_true,ite_true,Int.cast_one,
    mul_one_div]

noncomputable def expL (z : ℂ) : ℂ⟦X⟧ := PowerSeries.rescale z (PowerSeries.exp ℂ)

theorem coeffExpL (z : ℂ) (n : ℕ) :
    PowerSeries.coeff n (expL z) = z^n / n.factorial := by
  rw [expL,PowerSeries.coeff_rescale,PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

theorem expAddL (w z : ℂ) : expL w * expL z = expL (w+z) :=
  PowerSeries.exp_mul_exp_eq_exp_add _ _

theorem expLzero : expL 0 = 1 := by
  ext i
  rw [coeffExpL,PowerSeries.coeff_one]
  by_cases hi : i = 0 <;> simp [hi]

theorem expLpow (z : ℂ) (k : ℕ) : expL z ^ k = expL (z*k) := by
  induction k with
  | zero => simp [expLzero]
  | succ k ih => rw [pow_succ,ih,expAddL,Nat.cast_succ,mul_add,mul_one]

theorem expLprod (S : Finset ℕ) (f : ℕ → ℂ) :
    (∏ i ∈ S, expL (f i)) = expL (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp [expLzero]
  | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,expAddL]

noncomputable def rootSumL (r : ℕ) (z : ℂ) : ℂ⟦X⟧ := ∑ j ∈ range r, expL (z^j)
noncomputable def rootMeanL (r : ℕ) (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.C (1/(r:ℂ)) * rootSumL r z

noncomputable def baseHL (r : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n => if r ∣ n then 1/(n.factorial:ℂ) else 0)

theorem baseConstL (r : ℕ) : PowerSeries.constantCoeff (baseHL r) = 1 := by
  simp [baseHL]

theorem rootFilterL {r : ℕ} {z : ℂ} (hr : 0 < r) (hz : IsPrimitiveRoot z r) :
    rootMeanL r z = baseHL r := by
  ext i
  rw [rootMeanL,PowerSeries.coeff_C_mul,rootSumL,map_sum,baseHL,PowerSeries.coeff_mk]
  simp only [coeffExpL,← Finset.sum_div]
  have hp (j : ℕ) : (z^j)^i = (z^i)^j := by rw [← pow_mul,← pow_mul,mul_comm]
  simp only [hp]
  by_cases h : r ∣ i
  · rw [ite_eq_left h,(hz.pow_eq_one_iff_dvd i).mpr h]
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    field_simp [Nat.cast_ne_zero.mpr hr.ne']
  have he : (∑ j ∈ range r, (z^i)^j) = 0 := by
    have hv := geom_sum_mul (z^i) r
    rw [← pow_mul,mul_comm i,pow_mul,hz.pow_eq_one,one_pow,sub_self] at hv
    exact (mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd i).mp h))
  rw [he,zero_div,mul_zero,ite_eq_right h]

noncomputable def highL (r a n : ℕ) : ℂ :=
  n.factorial * PowerSeries.coeff n ((baseHL r)⁻¹^a)

noncomputable def egfCL (u : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n => u n / n.factorial)

theorem high_genL (r a : ℕ) : egfCL (highL r a) = (baseHL r)⁻¹^a := by
  ext n
  rw [egfCL,PowerSeries.coeff_mk,highL,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem highOneL {r : ℕ} (hr : 0 < r) (n : ℕ) :
    highL r 1 n = (fullL r unrestrictedL n:ℂ) := by
  let A := PowerSeries.expand r hr.ne' (denL r unrestrictedL)
  let φ := PowerSeries.map (algebraMap ℚ ℂ)
  have hx : φ A = baseHL r := by
    ext i
    dsimp only [φ,A]
    rw [PowerSeries.coeff_map,PowerSeries.coeff_expand,baseHL,PowerSeries.coeff_mk]
    by_cases h : r ∣ i
    · simp [h,denL,acceptL,unrestrictedL,Nat.mul_div_cancel' h]
    simp [h]
  have hu : PowerSeries.constantCoeff A = 1 := by
    simp [A,denL_one]
  have he : (baseHL r)⁻¹ = φ A⁻¹ := by
    refine left_inv_eq_right_inv (PowerSeries.inv_mul_cancel _ (by rw [baseConstL];norm_num)) ?_
    rw [← hx,← map_mul,PowerSeries.mul_inv_cancel _ (by rw [hu];norm_num),map_one]
  rw [highL,pow_one,he]
  dsimp only [φ,A]
  rw [PowerSeries.coeff_map,← genL_eq hr,PowerSeries.coeff_mk]
  simp only [map_div₀,map_intCast,map_natCast,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:ℂ) ≠ 0)]

def claim_61 : Prop := ∀ r a : ℕ, 1 ≤ r → 1 ≤ a → ∀ z : ℂ, IsPrimitiveRoot z r →
    egfCL (highL r a) = (PowerSeries.C (r:ℂ) * (rootSumL r z)⁻¹)^a ∧
    egfCL (highL r a) = ((baseHL r)⁻¹)^a

theorem prove_claim_61 : claim_61 := by
  intro r a hr _ z hz
  have hr0 : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : PowerSeries.constantCoeff (rootSumL r z) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,rootSumL,map_sum]
    simp [coeffExpL,hr0]
  have he : (baseHL r)⁻¹ = PowerSeries.C (r:ℂ) * (rootSumL r z)⁻¹ := by
    refine left_inv_eq_right_inv (PowerSeries.inv_mul_cancel _ (by rw [baseConstL];norm_num)) ?_
    rw [← rootFilterL hr hz,rootMeanL,mul_mul_mul_comm,← map_mul,one_div,inv_mul_cancel₀ hr0,
      map_one,one_mul,PowerSeries.mul_inv_cancel _ hs]
  rw [high_genL,he]
  exact ⟨rfl,rfl⟩

def claim_62 : Prop :=
    (egfCL (fun n => (W n:ℂ)) = PowerSeries.C 3 * (expL 1 + expL omegaL + expL (omegaL^2))⁻¹ ∧
     egfCL (fun n => (W n:ℂ)) = (baseHL 3)⁻¹) ∧
    (egfCL (fun n => (E n:ℂ)) = PowerSeries.C 2 * (expL 1 + expL (-1))⁻¹ ∧
     egfCL (fun n => (E n:ℂ)) = (baseHL 2)⁻¹)

theorem prove_claim_62 : claim_62 := by
  have h2 : IsPrimitiveRoot (-1:ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have he2 : highL 2 1 = fun n => (E n:ℂ) := funext (highOneL (by decide))
  have he3 : highL 3 1 = fun n => (W n:ℂ) := funext (highOneL (by decide))
  constructor
  · simpa [he3,rootSumL,sum_range_succ] using prove_claim_61 3 1 (by decide) le_rfl _ omegaL_prim
  simpa [he2,rootSumL,sum_range_succ] using prove_claim_61 2 1 (by decide) le_rfl _ h2

def claim_63 : Prop := ∀ n : ℕ, (W n:ℂ) = highL 1 1 n

theorem refute_claim_63 : ¬ claim_63 := by
  intro h
  have he := h 1
  have hz : W 1 = 0 := (prove_claim_49.1 1).mpr (by decide)
  have h1 : fullL 1 unrestrictedL 1 = -1 := by
    rw [show (1:ℕ)=1*1 by decide,fullL_mul (by decide)]
    rw [show (1:ℕ)*1=1 by decide,intL_rec _ _ (by decide)]
    norm_num [acceptL,intL_zero,unrestrictedL]
  rw [hz,highOneL (by decide),h1] at he
  norm_num at he

theorem ordinaryThreeL : ∀ n : ℕ, (W n:ℂ) = highL 3 1 n := fun n => (highOneL (by decide) n).symm

def claim_64 : Prop := ∀ a : ℕ, 1 ≤ a → ∀ w : ℂ, ‖w‖ < 1 →
    HasSum (fun l : ℕ => ((a+l-1).choose l:ℂ) * (-w)^l) (1 / (1+w)^a)

theorem prove_claim_64 : claim_64 := by
  intro a ha w hw
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (a-1) (show ‖-w‖ < 1 by simpa)
  rw [sub_neg_eq_add,Nat.sub_add_cancel ha] at h
  convert h using 1
  funext l
  rw [show a+l-1=l+(a-1) by omega,Nat.choose_symm_add]

noncomputable def jetL (f : ℂ → ℂ) : ℂ⟦X⟧ := egfCL (fun n => iteratedDeriv n f 0)
noncomputable def dxL (n : ℕ) (A : ℂ⟦X⟧) : ℂ := n.factorial * PowerSeries.coeff n A

theorem jetCoeffL (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (jetL f) = iteratedDeriv n f 0 / n.factorial := by
  rw [jetL,egfCL,PowerSeries.coeff_mk]

theorem jetDxL (f : ℂ → ℂ) (n : ℕ) : dxL n (jetL f) = iteratedDeriv n f 0 := by
  rw [dxL,jetCoeffL,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem jetCongrL {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) : jetL f = jetL g := by
  ext n
  rw [jetCoeffL,jetCoeffL,h.iteratedDeriv_eq n]

theorem jetConstL (c : ℂ) : jetL (fun _ => c) = PowerSeries.C c := by
  ext n
  rw [jetCoeffL,iteratedDeriv_const,PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> simp [hn]

theorem jetOneL : jetL 1 = 1 := by
  change jetL (fun _ => 1) = 1
  rw [jetConstL,map_one]

theorem jetAddL {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetL (f+g) = jetL f + jetL g := by
  ext n
  rw [map_add,jetCoeffL,jetCoeffL,jetCoeffL,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

theorem jetSubL {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetL (f-g) = jetL f - jetL g := by
  ext n
  rw [map_sub,jetCoeffL,jetCoeffL,jetCoeffL,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]

theorem jetMulL {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetL (f*g) = jetL f * jetL g := by
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,jetCoeffL,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [jetCoeffL,jetCoeffL,Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hi))]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

theorem jetPowL {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    jetL (f^k) = jetL f ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,jetOneL]
  | succ k ih => rw [pow_succ,jetMulL (hf.pow k) hf,ih,pow_succ]

theorem jetInvL {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0) :
    jetL f⁻¹ = (jetL f)⁻¹ := by
  have hh : f⁻¹ * f =ᶠ[nhds 0] (1:ℂ → ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
    exact inv_mul_cancel₀ hz
  have he := jetCongrL hh
  rw [jetMulL (hf.inv h0) hf,jetOneL] at he
  apply left_inv_eq_right_inv he
  apply PowerSeries.mul_inv_cancel
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,jetCoeffL]
  simpa using h0

theorem jetExpL (z : ℂ) : jetL (fun x => Complex.exp (z*x)) = expL z := by
  have hx (n : ℕ) : iteratedDeriv n Complex.exp = Complex.exp := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ',Complex.deriv_exp,ih]
  ext n
  rw [jetCoeffL,iteratedDeriv_comp_const_mul (f := Complex.exp) (by fun_prop) z,coeffExpL]
  simp [hx]

theorem jetSumL {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ j, AnalyticAt ℂ (f j) 0) :
    jetL (∑ j ∈ s, f j) = ∑ j ∈ s, jetL (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    change jetL (fun _ => 0) = 0
    rw [jetConstL,map_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,jetAddL (hf i) (s.analyticAt_sum (fun j _ => hf j)),ih]

noncomputable def rootsFunL (r : ℕ) (z : ℂ) : ℂ → ℂ :=
  ∑ j ∈ range r, (fun t => Complex.exp (z^j*t))

noncomputable def meanFunL (r : ℕ) (z : ℂ) : ℂ → ℂ :=
  (fun _ => 1/(r:ℂ)) * rootsFunL r z

theorem meanJetL {r : ℕ} (hr : 0 < r) {z : ℂ} (hz : IsPrimitiveRoot z r) :
    AnalyticAt ℂ (meanFunL r z) 0 ∧ jetL (meanFunL r z) = baseHL r ∧
    meanFunL r z 0 = 1 := by
  have he (j : ℕ) : AnalyticAt ℂ (fun t : ℂ => Complex.exp (z^j*t)) 0 :=
    (analyticAt_const.fun_mul analyticAt_id).cexp
  have hh : AnalyticAt ℂ (rootsFunL r z) 0 := (range r).analyticAt_sum (fun j _ => he j)
  refine ⟨analyticAt_const.mul hh,?_,?_⟩
  · rw [meanFunL,jetMulL analyticAt_const hh,jetConstL,rootsFunL,jetSumL _ _ he,
      ← rootFilterL hr hz,rootMeanL,rootSumL]
    simp only [jetExpL]
  simp [meanFunL,rootsFunL,Finset.sum_apply,(Nat.cast_ne_zero.mpr hr.ne' : (r:ℂ) ≠ 0)]

def claim_65 : Prop := ∀ r a n : ℕ, 1 ≤ r → 1 ≤ a → ∀ z : ℂ, IsPrimitiveRoot z r →
    highL r a n = iteratedDeriv n (fun t => ((r:ℂ) / ∑ j ∈ range r,
        Complex.exp (z^j*t))^a) 0 ∧
    highL r a n = ∑ l ∈ range (n+1), ((a+l-1).choose l:ℂ) *
      iteratedDeriv n ((1 - meanFunL r z)^l) 0

theorem prove_claim_65 : claim_65 := by
  intro r a n hr ha z hz
  obtain ⟨hm,hj,h0⟩ := meanJetL hr hz
  have hn : meanFunL r z 0 ≠ 0 := by rw [h0];norm_num
  constructor
  · have hd : (fun t => ((r:ℂ) / ∑ j ∈ range r, Complex.exp (z^j*t))^a) =
        (meanFunL r z)⁻¹^a := by
      funext t
      simp [meanFunL,rootsFunL,Finset.sum_apply,div_eq_mul_inv,mul_comm]
    rw [hd,← jetDxL,jetPowL (hm.inv hn),jetInvL hm hn,hj]
    rfl
  rw [highL,negBinCoeffL (baseConstL r) n a ha,Finset.mul_sum]
  have h1 : AnalyticAt ℂ (1:ℂ → ℂ) 0 := analyticAt_const
  refine sum_congr rfl fun l _ => ?_
  rw [← jetDxL,jetPowL (h1.sub hm),jetSubL h1 hm,jetOneL,hj,dxL,mul_left_comm]

noncomputable def momentL (r : ℕ) (z : ℂ) (n k : ℕ) : ℂ :=
  ∑ f ∈ (range r).piAntidiag k, (Nat.multinomial (range r) f:ℂ) *
    (∑ j ∈ range r, z^j * f j)^n

theorem momentEvalL (r : ℕ) (z : ℂ) (n k : ℕ) :
    dxL n (rootSumL r z ^ k) = momentL r z n k := by
  rw [dxL,rootSumL,sum_pow_eq_sum_piAntidiag,map_sum,Finset.mul_sum,momentL]
  refine sum_congr rfl fun f _ => ?_
  simp only [PowerSeries.coeff_natCast_mul,expLpow]
  rw [expLprod,coeffExpL,mul_left_comm,mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem expandMeanL (r : ℕ) (z : ℂ) (l : ℕ) :
    (1-rootMeanL r z)^l = ∑ k ∈ range (l+1),
       PowerSeries.C (((-1:ℂ)/r)^k * l.choose k) * (rootSumL r z)^k := by
  rw [sub_eq_neg_add,add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [rootMeanL,← neg_mul,← map_neg,← neg_div,mul_pow,← map_pow,one_pow,mul_one,
    map_mul,map_natCast]
  ring

theorem dxExpandL (r : ℕ) (z : ℂ) (n l : ℕ) :
    dxL n ((1-rootMeanL r z)^l) =
    ∑ k ∈ range (l+1), ((-1:ℂ)/r)^k * l.choose k * momentL r z n k := by
  rw [expandMeanL,dxL,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_C_mul,← momentEvalL,dxL,mul_left_comm]

theorem expandedMomentsL : ∀ r a n : ℕ, 1 ≤ r → 1 ≤ a → ∀ z : ℂ, IsPrimitiveRoot z r →
    highL r a n = ∑ l ∈ range (n+1), ((a+l-1).choose l:ℂ) *
      ∑ k ∈ range (l+1), ((-1:ℂ)/r)^k * l.choose k * momentL r z n k := by
  intro r a n hr ha z hz
  rw [highL,negBinCoeffL (baseConstL r) n a ha,← rootFilterL hr hz,Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← dxExpandL,dxL,mul_left_comm]

theorem choosePairL {a : ℕ} (ha : 0 < a) (k l : ℕ) :
    (a+(k+l)-1).choose (k+l) * (k+l).choose k =
    (a+k-1).choose k * (a+k+l-1).choose l := by
  have hh := Nat.choose_mul (n := a+k+l-1) (s := a-1) (k := a+k-1) (by omega)
  rw [← Nat.choose_symm (by omega : a+k-1 ≤ a+k+l-1),← Nat.choose_symm
    (by omega : a-1 ≤ a+k-1),← Nat.choose_symm (by omega : a-1 ≤ a+k+l-1),
    show a+k+l-1-(a+k-1)=l by omega,show a+k-1-(a-1)=k by omega,
    show a+k+l-1-(a-1)=k+l by omega] at hh
  rw [← add_assoc,← hh,mul_comm]

theorem chooseStackL {a n k : ℕ} (ha : 0 < a) (hk : k ≤ n) :
    (∑ l ∈ range (n+1-k), (a+k+l-1).choose l) = (a+n).choose (n-k) := by
  rw [show n+1-k=n-k+1 by omega]
  have hv : (∑ l ∈ range (n-k+1), (a+k+l-1).choose l) =
      ∑ l ∈ range (n-k+1), (l+(a+k-1)).choose (a+k-1) := by
    refine sum_congr rfl fun l _ => ?_
    rw [show a+k+l-1=l+(a+k-1) by omega,Nat.choose_symm_add]
  rw [hv,Nat.sum_range_add_choose,show n-k+(a+k-1)+1=a+n by omega,
    ← Nat.choose_symm (by omega : n-k ≤ a+n),show a+n-(n-k)=a+k-1+1 by omega]

noncomputable def highSumL (r a n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (n+1), ((-1:ℂ)/r)^k * (a+k-1).choose k * (a+n).choose (n-k) *
    momentL r z n k

def claim_66 : Prop := ∀ r a n : ℕ, 1 ≤ r → 1 ≤ a → ∀ z : ℂ, IsPrimitiveRoot z r →
    highL r a n = highSumL r a n z

theorem prove_claim_66 : claim_66 := by
  intro r a n hr ha z hz
  let f := fun (k l : ℕ) => ((-1:ℂ)/r)^k * (a+k-1).choose k *
    (a+k+l-1).choose l * momentL r z n k
  calc
    highL r a n = ∑ m ∈ range (n+1), ∑ k ∈ range (m+1), f k (m-k) := by
      rw [expandedMomentsL r a n hr ha z hz]
      refine sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have ht : k+(m-k)=m := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
      have hc := congrArg (fun t : ℕ => (t:ℂ)) (choosePairL ha k (m-k))
      simp only [ht,Nat.cast_mul] at hc
      dsimp only [f]
      linear_combination ((-1:ℂ)/r)^k * momentL r z n k * hc
    _ = ∑ k ∈ range (n+1), ∑ l ∈ range (n+1-k), f k l := sum_range_diag_flip _ f
    _ = highSumL r a n z := by
      refine sum_congr rfl fun k hk => ?_
      rw [← chooseStackL ha (Nat.le_of_lt_succ (mem_range.mp hk)),Nat.cast_sum,Finset.mul_sum,
        Finset.sum_mul]

def claim_67 : Prop := ∀ r n : ℕ, 1 ≤ r → ∀ z : ℂ, IsPrimitiveRoot z r →
    highL r 1 n = ∑ k ∈ range (n+1), ((-1:ℂ)/r)^k * (n+1).choose (n-k) * momentL r z n k

theorem prove_claim_67 : claim_67 := by
  intro r n hr z hz
  rw [prove_claim_66 r 1 n hr le_rfl z hz,highSumL,add_comm 1 n]
  refine sum_congr rfl fun k _ => ?_
  rw [show 1+k-1=k by omega,Nat.choose_self,Nat.cast_one,mul_one]

def claim_68 : Prop := ∀ a n : ℕ, 1 ≤ a → (W n:ℂ) = highSumL 3 a n omegaL

theorem refute_claim_68 : ¬ claim_68 := by
  intro h
  have hh := h 2 3 (by decide)
  rw [← prove_claim_66 _ _ _ (by decide) (by decide) _ omegaL_prim,highL,
    negBinCoeffL (baseConstL 3) 3 2 (by decide)] at hh
  have hv : W 3 = -1 := (W_eq 1).trans wL1
  rw [hv] at hh
  norm_num [sum_range_succ,pow_succ,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,PowerSeries.coeff_one,baseHL,Nat.factorial,
    Nat.choose] at hh

theorem specializeThreeL : ∀ a n : ℕ, 1 ≤ a → highL 3 a n = highSumL 3 a n omegaL :=
  fun a n ha => prove_claim_66 3 a n (by decide) ha _ omegaL_prim

theorem momentTwoL (n k : ℕ) : momentL 2 (-1) n k =
    ∑ j ∈ range (k+1), (k.choose j:ℂ) * (k-2*(j:ℂ))^n := by
  have he : rootSumL 2 (-1) = expL (-1)+expL 1 := by simp [rootSumL,sum_range_succ,add_comm]
  rw [← momentEvalL,he,add_pow,dxL,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have ht := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [expLpow,expLpow,expAddL,mul_comm _ ((k.choose j:ℂ⟦X⟧)),PowerSeries.coeff_natCast_mul,
    coeffExpL,mul_left_comm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    Nat.cast_sub ht,show (-1:ℂ)*j+1*(k-j:ℂ)=(k:ℂ)-2*j by ring]

def claim_69 : Prop := ∀ a n : ℕ, 1 ≤ a →
    highL 2 a n = ∑ k ∈ range (n+1), ((-1:ℂ)/2)^k * (a+n).choose (n-k) *
    (a+k-1).choose k * ∑ j ∈ range (k+1), (k.choose j:ℂ) * (k-2*(j:ℂ))^n

theorem prove_claim_69 : claim_69 := by
  intro a n ha
  rw [prove_claim_66 2 _ _ (by decide) ha (-1) (IsPrimitiveRoot.neg_one 0 (by decide)),highSumL]
  refine sum_congr rfl fun k _ => ?_
  rw [momentTwoL,Nat.cast_ofNat,mul_right_comm _ ((a+k-1).choose k:ℂ)]

def claim_70 : Prop := ∀ r a n : ℕ, 1 ≤ r → 1 ≤ a → ∀ z : ℂ, IsPrimitiveRoot z r →
    highL r a n = ∑ l ∈ range (n+1), ((a+l-1).choose l:ℂ) *
      iteratedDeriv n (fun t => ∑ k ∈ range (l+1),
        (l.choose k:ℂ)*(-meanFunL r z t)^k) 0

theorem prove_claim_70 : claim_70 := by
  intro r a n hr ha z hz
  rw [(prove_claim_65 r a n hr ha z hz).2]
  refine sum_congr rfl fun l _ => ?_
  have h : (1-meanFunL r z)^l = (fun t => ∑ k ∈ range (l+1),
      (l.choose k:ℂ)*(-meanFunL r z t)^k) := by
    funext t
    rw [Pi.pow_apply,Pi.sub_apply,Pi.one_apply,sub_eq_neg_add,add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow,mul_one,mul_comm]
  rw [h]

noncomputable def expMultiL (r : ℕ) (z : ℂ) (k : ℕ) : ℂ → ℂ :=
  fun t => ∑ f ∈ (range r).piAntidiag k, (Nat.multinomial (range r) f:ℂ) *
    ∏ j ∈ range r, Complex.exp (z^j * f j * t)

theorem jetMultiL (r : ℕ) (z : ℂ) (k : ℕ) :
    jetL (expMultiL r z k) = rootSumL r z ^ k := by
  let J := fun (f : ℕ → ℕ) => fun t : ℂ => Complex.exp ((∑ j ∈ range r,z^j*f j)*t)
  let c := fun f : ℕ → ℕ => (Nat.multinomial (range r) f:ℂ)
  have ha (f : ℕ → ℕ) : AnalyticAt ℂ (J f) 0 := (analyticAt_const.fun_mul analyticAt_id).cexp
  have hh : expMultiL r z k =
      ∑ f ∈ (range r).piAntidiag k, (fun _ => c f) * J f := by
    funext t
    simp only [expMultiL,Finset.sum_apply,Pi.mul_apply,J,c,Finset.sum_mul,Complex.exp_sum]
  rw [hh,jetSumL _ _ (fun f => analyticAt_const.mul (ha f)),rootSumL,sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun f _ => ?_
  rw [jetMulL analyticAt_const (ha f),jetConstL]
  simp only [J,c,jetExpL,map_natCast,expLpow]
  rw [expLprod]

theorem expProductRuleL : ∀ r a n : ℕ, 1 ≤ r → 1 ≤ a → ∀ z : ℂ, IsPrimitiveRoot z r →
    highL r a n = ∑ l ∈ range (n+1), ((a+l-1).choose l:ℂ) *
      ∑ k ∈ range (l+1), ((-1:ℂ)/r)^k * l.choose k * iteratedDeriv n (expMultiL r z k) 0 := by
  intro r a n hr ha z hz
  rw [expandedMomentsL r a n hr ha z hz]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← jetDxL,jetMultiL,momentEvalL]

def claim_71 : Prop := ∀ r a n : ℕ, 1 ≤ r → 1 ≤ a → ∀ z : ℂ, IsPrimitiveRoot z r →
    highL r a n = ∑ k ∈ range (n+1), ((-1:ℂ)/r)^k * (a+k-1).choose k *
      momentL r z n k * ∑ l ∈ range (n-k+1), ((a+k+l-1).choose l:ℂ)

theorem prove_claim_71 : claim_71 := by
  intro r a n hr ha z hz
  rw [prove_claim_66 r a n hr ha z hz,highSumL]
  refine sum_congr rfl fun k hk => ?_
  have ht := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show n-k+1=n+1-k by omega,← Nat.cast_sum,chooseStackL ha ht,mul_right_comm _ _ (momentL r z n k)]

open PowerSeries

noncomputable def deltaPL (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => (x+1)*(2*x+1)*deltaPL (x+1) k - x^2*deltaPL x k

def claim_72 : Prop := ∀ x : ℂ, deltaPL x 1 = x^2+3*x+1 ∧
    deltaPL x 2 = x^4+10*x^3+25*x^2+20*x+5 ∧
    deltaPL x 3 = x^6+21*x^5+140*x^4+385*x^3+490*x^2+287*x+61

theorem prove_claim_72 : claim_72 := by
  intro x
  simp only [deltaPL]
  constructor
  · ring
  constructor <;> ring

noncomputable def fallL (n : ℕ) : ℂ⟦X⟧ :=
  if n = 0 then 1 else X * ∏ i ∈ range (n-1), (X+C ((n:ℂ)/2-(i+1:ℂ)))

noncomputable def cf1L (n k : ℕ) : ℂ := coeff k (fallL n)

theorem fall0L : fallL 0 = 1 := by simp [fallL]
theorem fall1L : fallL 1 = X := by simp [fallL]

theorem fallRecL (n : ℕ) :
    fallL (n+2) = (X^2 - C ((n:ℂ)^2/4)) * fallL n := by
  cases n with
  | zero => norm_num [fallL,sq]
  | succ n =>
    simp only [fallL,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    rw [prod_range_succ,prod_range_succ']
    have hs (i : ℕ) :
        ((↑(n+1+2:ℕ):ℂ)/2-((↑(i+1:ℕ):ℂ)+1)) = ↑(n+1:ℕ)/2-(i+1:ℂ) := by
      push_cast
      ring
    have ht : ((↑(n+1+2:ℕ):ℂ)/2-((↑(n+1:ℕ):ℂ)+1)) = -((↑(n+1:ℕ):ℂ)/2) := by
      push_cast
      ring
    have hu : ((↑(n+1+2:ℕ):ℂ)/2-((↑(0:ℕ):ℂ)+1)) = (↑(n+1:ℕ):ℂ)/2 := by
      push_cast
      ring
    rw [ht,hu,show (↑(n+1:ℕ):ℂ)^2/4 = ((↑(n+1:ℕ):ℂ)/2)^2 by ring,map_pow,map_neg]
    simp only [hs]
    ring

theorem cf1RecL (n k : ℕ) : cf1L (n+2) k =
    (if 2 ≤ k then cf1L n (k-2) else 0) - (n:ℂ)^2/4*cf1L n k := by
  unfold cf1L
  rw [fallRecL,sub_mul,map_sub,coeff_X_pow_mul',coeff_C_mul]

theorem cf1BaseL (k : ℕ) : cf1L 0 k = (if k=0 then 1 else 0) ∧
    cf1L 1 k = (if k=1 then 1 else 0) := by
  simp [cf1L,fall0L,fall1L,coeff_one,coeff_X]

noncomputable def indexL (u : ℕ → ℕ → ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  if 0 ≤ j then u n j.toNat else 0

def conditionsL (u : ℕ → ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → u n 0 = 0) ∧ (∀ n, u n n = 1) ∧
  (∀ n k : ℕ, Odd (n+k) ∨ n < k → u n k = 0) ∧
  (∀ n : ℕ, ∀ j : ℤ, j < 0 → indexL u n j = 0)

theorem initialL (u c : ℕ → ℕ → ℂ)
    (hb : ∀ k, u 0 k = (if k=0 then 1 else 0) ∧ u 1 k = (if k=1 then 1 else 0))
    (h0 : c 0 0 = 0)
    (hr : ∀ n k, u (n+2) k = (if 2 ≤ k then u n (k-2) else 0) + c n k * u n k) :
    conditionsL u := by
  have hz (n k : ℕ) (h : Odd (n+k) ∨ n < k) : u n k = 0 := by
    induction n using Nat.twoStepInduction generalizing k with
    | zero =>
      rw [(hb k).1,ite_eq_right]
      simp only [Nat.odd_iff] at h
      omega
    | one =>
      rw [(hb k).2,ite_eq_right]
      simp only [Nat.odd_iff] at h
      omega
    | more n ih _ =>
      simp only [Nat.odd_iff] at h
      rw [hr,ih k (by rw [Nat.odd_iff];omega),mul_zero,add_zero]
      split
      · exact ih _ (by rw [Nat.odd_iff];omega)
      rfl
  refine ⟨?_,?_,hz,fun n j hj => by simp [indexL,hj.not_ge]⟩
  · intro n hn
    induction n using Nat.twoStepInduction with
    | zero => omega
    | one => rw [(hb 0).2];norm_num
    | more n ih _ =>
      rw [hr,ite_eq_right (by decide : ¬2 ≤ 0),zero_add]
      by_cases hn : n = 0
      · rw [hn,h0,zero_mul]
      rw [ih (by omega),mul_zero]
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [(hb 0).1];simp
  | one => rw [(hb 1).2];simp
  | more n ih _ =>
    rw [hr,ite_eq_left (by omega : 2 ≤ n+2),Nat.add_sub_cancel,ih,hz _ _ (.inr (by omega)),
      mul_zero,add_zero]

theorem indexNatL (u : ℕ → ℕ → ℂ) (n k : ℕ) :
    indexL u n ((k:ℤ)-2) = if 2 ≤ k then u n (k-2) else 0 := by
  unfold indexL
  split_ifs <;> first | rfl | omega | congr 1; omega

def claim_73 : Prop := conditionsL cf1L ∧ ∀ n k : ℕ,
    cf1L (n+2) k = indexL cf1L n ((k:ℤ)-2) - (n:ℂ)^2/4*cf1L n k

theorem prove_claim_73 : claim_73 := by
  constructor
  · apply initialL cf1L (fun i _ => -((i:ℂ)^2/4)) cf1BaseL (by norm_num)
    intro n k
    rw [cf1RecL,sub_eq_add_neg,neg_mul]
  intro n k
  rw [cf1RecL,indexNatL]

noncomputable def shL : ℂ⟦X⟧ := expL (1/2) - expL (-(1/2))
noncomputable def cf2L (n k : ℕ) : ℂ := dxL n (shL^k)/k.factorial

theorem dProdL (A B : ℂ⟦X⟧) : derivative (A * B) = A * derivative B + B * derivative A :=
  Derivation.leibniz _ _ _

theorem dExpL (z : ℂ) : derivative (expL z) = C z * expL z := by
  ext n
  rw [coeff_derivative,coeff_C_mul,coeffExpL,coeffExpL,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem shConstL : constantCoeff shL = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,shL,map_sub,coeffExpL,coeffExpL]
  simp

theorem shFirstL : coeff 1 shL = 1 := by
  rw [shL,map_sub,coeffExpL,coeffExpL]
  norm_num

theorem shDerivL : derivative shL = C (1/2:ℂ) * (expL (1/2)+expL (-(1/2))) := by
  rw [shL,map_sub,dExpL,dExpL,map_neg]
  ring

theorem shDiffL : derivative (derivative shL) = C (1/4:ℂ) * shL ∧
    (derivative shL)^2 = 1 + C (1/4:ℂ) * shL^2 := by
  have hc : C (1/4:ℂ) = C (1/2:ℂ)^2 := by rw [← map_pow];norm_num
  constructor
  · rw [shDerivL,dProdL,derivative_C,map_add,dExpL,dExpL,map_neg,hc,shL]
    ring
  have he : expL (1/2) * expL (-(1/2)) = 1 := by rw [expAddL,add_neg_cancel,expLzero]
  have h4 : 4*C (1/2:ℂ)^2 = 1 := by
    rw [← hc,← map_ofNat (C (R := ℂ)) 4,← map_mul]
    norm_num
  rw [shDerivL,hc,shL]
  linear_combination 4*C (1/2:ℂ)^2*he + h4

theorem shSecondL (k : ℕ) : derivative (derivative (shL^(k+2))) =
    C (((k:ℂ)+2)*((k:ℂ)+1)) * shL^k +
    C (((k:ℂ)+2)^2/4) * shL^(k+2) := by
  rw [derivative_pow,dProdL,dProdL,Derivation.map_natCast,derivative_pow,shDiffL.1]
  simp only [show k+2-1=k+1 by omega,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_mul,map_add,
    map_one,map_ofNat]
  rw [show ((k:ℂ)+2)^2/4 = ((k:ℂ)+2)^2*(1/4) by ring,map_mul,map_pow,map_add,map_natCast,map_ofNat]
  linear_combination ((k:ℂ⟦X⟧)+2)*((k:ℂ⟦X⟧)+1)*shL^k*shDiffL.2

theorem dxDerivativeL (n : ℕ) (A : ℂ⟦X⟧) : dxL (n+1) A = dxL n (derivative A) := by
  rw [dxL,dxL,coeff_derivative,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring

theorem cf2BaseL (k : ℕ) : cf2L 0 k = (if k=0 then 1 else 0) ∧
    cf2L 1 k = (if k=1 then 1 else 0) := by
  constructor
  · rw [cf2L,dxL,coeff_zero_eq_constantCoeff_apply,map_pow,shConstL]
    by_cases h : k = 0 <;> simp [h]
  rw [cf2L,dxL]
  match k with
  | 0 => simp [coeff_one]
  | 1 => simp [shFirstL]
  | k+2 => rw [coeffTooHighL shConstL (by omega)];simp

theorem cf2RecL (n k : ℕ) : cf2L (n+2) k =
    (if 2 ≤ k then cf2L n (k-2) else 0) + (k:ℂ)^2/4*cf2L n k := by
  match k with
  | 0 =>
    simp [cf2L,dxL,coeff_one]
  | 1 =>
    rw [cf2L,dxDerivativeL,dxDerivativeL,pow_one,shDiffL.1]
    simp [cf2L,dxL,coeff_C_mul]
    ring
  | k+2 =>
    rw [cf2L,dxDerivativeL,dxDerivativeL,shSecondL,ite_eq_left (by omega : 2 ≤ k+2),
      Nat.add_sub_cancel,cf2L,cf2L,dxL,dxL,dxL,map_add,coeff_C_mul,coeff_C_mul]
    have h1 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h2 : (k:ℂ)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+1)
    have h3 : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ,Nat.factorial_succ,show k+1+1=k+2 by omega]
    push_cast
    field_simp

def claim_74 : Prop := conditionsL cf2L ∧ ∀ n k : ℕ,
    cf2L (n+2) k = indexL cf2L n ((k:ℤ)-2) + (k:ℂ)^2/4*cf2L n k

theorem prove_claim_74 : claim_74 := by
  constructor
  · exact initialL cf2L (fun _ k => (k:ℂ)^2/4) cf2BaseL (by norm_num) cf2RecL
  intro n k
  rw [cf2RecL,indexNatL]

def claim_75 : Prop := ∀ k : ℕ,
    shL^k = C ((k.factorial:ℂ)) * egfCL (fun n => if k ≤ n then cf2L n k else 0)

theorem prove_claim_75 : claim_75 := by
  intro k
  ext n
  rw [coeff_C_mul,egfCL,coeff_mk]
  have he : (if k ≤ n then cf2L n k else 0) = cf2L n k := by
    split
    · rfl
    exact (prove_claim_74.1.2.2.1 _ _ (.inr (by omega))).symm
  rw [he,cf2L,dxL,div_right_comm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

def claim_76 : Prop := ∀ n : ℕ,
    fallL n = ∑ k ∈ range (n+1), C (cf1L n k)*X^k ∧
    ∀ k, n < k → cf1L n k = 0

theorem prove_claim_76 : claim_76 := by
  intro n
  refine ⟨?_,fun k h => prove_claim_73.1.2.2.1 n k (.inr h)⟩
  ext k
  rw [map_sum]
  simp only [← monomial_eq_C_mul_X_pow,coeff_monomial]
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  exact prove_claim_73.1.2.2.1 n k (.inr (by omega))

theorem pairShiftL {R : Type} [Ring R] (n : ℕ) (u : ℕ → ℂ) (h : ℂ →+* R) (g : ℕ → R) :
    (∑ k ∈ range (n+2+1), h (if 2 ≤ k then u (k-2) else 0) * g k) =
    ∑ k ∈ range (n+1), h (u k)*g (k+2) := by
  rw [sum_range_succ',sum_range_succ']
  simp

def claim_77 : Prop := ∀ n : ℕ,
    (X:ℂ⟦X⟧)^n = ∑ k ∈ range (n+1), C (cf2L n k)*fallL k ∧
    ∀ k, n < k → cf2L n k = 0

theorem prove_claim_77 : claim_77 := by
  intro n
  refine ⟨?_,fun k h => prove_claim_74.1.2.2.1 n k (.inr h)⟩
  induction n using Nat.twoStepInduction with
  | zero => simp [(cf2BaseL _).1,fall0L]
  | one => simp [(cf2BaseL _).2,fall1L]
  | more n ih _ =>
    simp only [cf2RecL,map_add,add_mul,sum_add_distrib]
    rw [pairShiftL n (cf2L n) C fallL]
    have hh : (∑ k ∈ range (n+2+1), C ((k:ℂ)^2/4 * cf2L n k) * fallL k) =
        ∑ k ∈ range (n+1), C ((k:ℂ)^2/4 * cf2L n k) * fallL k := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      have hz := prove_claim_74.1.2.2.1 n k (.inr (by simp only [mem_range] at hk;omega))
      rw [hz,mul_zero,map_zero,zero_mul]
    rw [hh,← sum_add_distrib,pow_add,ih,Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [fallRecL,map_mul]
    ring

theorem dualL (n k : ℕ) :
    (∑ j ∈ range (n+1), cf2L n j * cf1L j k) = if k=n then 1 else 0 := by
  have hh := congrArg (coeff k) (prove_claim_77 n).1
  rw [coeff_X_pow,map_sum] at hh
  simpa only [coeff_C_mul,cf1L] using hh.symm

theorem composeL {a b : ℂ⟦X⟧} (ha : HasSubst a) (hb : HasSubst b) (p : ℂ⟦X⟧) :
    subst b (subst a p) = subst (subst b a) p :=
  congrFun (subst_comp_subst ha hb) p

theorem substCL {a : ℂ⟦X⟧} (z : ℂ) : subst a (C z) = (C z : ℂ⟦X⟧) := subst_C _

theorem substOneL {a : ℂ⟦X⟧} (ha : HasSubst a) : subst a (1:ℂ⟦X⟧) = 1 := by
  rw [← coe_substAlgHom ha,map_one]

theorem substConstL {a : ℂ⟦X⟧} (h0 : constantCoeff a = 0) (p : ℂ⟦X⟧) :
    constantCoeff (subst a p : ℂ⟦X⟧) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst' (HasSubst.of_constantCoeff_zero h0)]
  rw [finsum_eq_single _ 0]
  · simp
  intro n hn
  rw [coeff_zero_eq_constantCoeff_apply,map_pow,h0,zero_pow hn,smul_zero]

noncomputable def qtrL : ℂ⟦X⟧ := C (1/4:ℂ) * X^2
noncomputable def sqrtL : ℂ⟦X⟧ := subst qtrL (PowerSeries.binomialSeries ℂ (1/2:ℚ))
noncomputable def wlogL : ℂ⟦X⟧ := C (1/2:ℂ) * X + sqrtL - 1
noncomputable def ashL : ℂ⟦X⟧ := C (2:ℂ)*subst wlogL (PowerSeries.log ℂ)

theorem sqrtFactsL : constantCoeff sqrtL = 1 ∧ sqrtL^2 = 1 + qtrL := by
  have hq : constantCoeff qtrL = 0 := by simp [qtrL]
  have h : HasSubst qtrL := HasSubst.of_constantCoeff_zero hq
  constructor
  · rw [sqrtL,substConstL hq,binomialSeries_constantCoeff]
  have ht : PowerSeries.binomialSeries ℂ (1/2:ℚ) ^ 2 = 1+X := by
    rw [sq,← PowerSeries.binomialSeries_add,show (1/2:ℚ)+1/2=(↑(1:ℕ):ℚ) by norm_num,
      PowerSeries.binomialSeries_nat,pow_one]
  rw [sqrtL,← subst_pow h,ht,subst_add h,substOneL h,subst_X h]

theorem wlogZeroL : constantCoeff wlogL = 0 := by simp [wlogL,sqrtFactsL.1]
theorem ashZeroL : constantCoeff ashL = 0 := by
  rw [ashL,map_mul,substConstL wlogZeroL,constantCoeff_log,mul_zero]

theorem expAshL : subst ashL (expL (1/2)) = (1+wlogL : ℂ⟦X⟧) := by
  have hw : HasSubst wlogL := HasSubst.of_constantCoeff_zero wlogZeroL
  have ha : HasSubst ashL := HasSubst.of_constantCoeff_zero ashZeroL
  have hc : HasSubst (C (1/2:ℂ)*X) := HasSubst.of_constantCoeff_zero
    (show constantCoeff (C (1/2:ℂ)*X) = 0 by simp)
  have he : subst ashL (C (1/2:ℂ)*X) = (subst wlogL (PowerSeries.log ℂ) : ℂ⟦X⟧) := by
    rw [subst_mul ha,substCL,subst_X ha,ashL,← mul_assoc,← map_mul]
    norm_num
  rw [expL,rescale_eq_subst,PowerSeries.smul_eq_C_mul,composeL hc ha,he,
    ← composeL HasSubst.log hw,subst_exp_log,subst_add hw,substOneL hw,subst_X hw]

theorem ashRightL : subst ashL shL = (X : ℂ⟦X⟧) := by
  have ha : HasSubst ashL := HasSubst.of_constantCoeff_zero ashZeroL
  have he : expL (1/2) * expL (-(1/2)) = 1 := by rw [expAddL,add_neg_cancel,expLzero]
  have hh := congrArg (subst ashL) he
  rw [subst_mul ha,substOneL ha,expAshL] at hh
  have hq : (C (1/2:ℂ)*X)^2 = qtrL := by
    rw [mul_pow,← map_pow,qtrL]
    norm_num
  have hu : (sqrtL-C (1/2:ℂ)*X) * (1+wlogL) = 1 := by
    rw [wlogL]
    linear_combination sqrtFactsL.2 - hq
  have hc : 2*C (1/2:ℂ) = 1 := by rw [← map_ofNat (C (R := ℂ)) 2,← map_mul]; norm_num
  rw [shL,subst_sub ha,expAshL,← left_inv_eq_right_inv hu hh,wlogL]
  linear_combination X*hc

theorem dxExtL {A B : ℂ⟦X⟧} (h : ∀ n, dxL n A = dxL n B) : A = B := by
  ext n
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
    (n.factorial:ℂ) ≠ 0) (h n)

theorem dualSubstL (k : ℕ) :
    subst shL (egfCL (fun n => cf1L n k)) =
      (C (1/(k.factorial:ℂ)) * X^k : ℂ⟦X⟧) := by
  apply dxExtL
  intro n
  rw [dxL,coeff_subst' (HasSubst.of_constantCoeff_zero shConstL),
    finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · rw [Finset.mul_sum]
    have hs (j : ℕ) : (n.factorial:ℂ) *
        (coeff j (egfCL (fun i => cf1L i k)) • coeff n (shL^j)) = cf2L n j * cf1L j k := by
      rw [egfCL,coeff_mk,smul_eq_mul,cf2L,dxL]
      ring
    simp only [hs,dualL,dxL,coeff_C_mul,coeff_X_pow]
    by_cases h : n = k
    · subst n
      simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial:ℂ) ≠ 0)]
    simp [h,Ne.symm h]
  intro j hj
  rw [SetLike.mem_coe,mem_range]
  by_contra! h
  apply Function.mem_support.mp hj
  rw [coeffTooHighL shConstL (show n < j by omega),smul_zero]

def claim_78 : Prop := ∀ k : ℕ,
    ashL^k = C (k.factorial:ℂ) * egfCL (fun n => if k ≤ n then cf1L n k else 0)

theorem prove_claim_78 : claim_78 := by
  intro k
  have ha : HasSubst ashL := HasSubst.of_constantCoeff_zero ashZeroL
  have hs : HasSubst shL := HasSubst.of_constantCoeff_zero shConstL
  have hh := congrArg (subst ashL) (dualSubstL k)
  rw [composeL hs ha,ashRightL,X_subst,subst_mul ha,substCL,subst_pow ha,subst_X ha] at hh
  have he : (fun n => if k ≤ n then cf1L n k else 0) = fun n => cf1L n k := by
    funext n
    split
    · rfl
    exact (prove_claim_73.1.2.2.1 n k (.inr (by omega))).symm
  rw [he,hh,← mul_assoc,← map_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero k)),map_one,one_mul]

theorem baseTwoL : 1-baseHL 2 = C (-1/2:ℂ) * shL^2 := by
  rw [← rootFilterL (by decide) (show IsPrimitiveRoot (-1:ℂ) 2 from
    IsPrimitiveRoot.neg_one 0 (by decide)),rootMeanL,rootSumL]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.cast_ofNat]
  have h1 : expL (1/2)^2 = expL 1 := by rw [sq,expAddL];norm_num
  have h2 : expL (-(1/2))^2 = expL (-1) := by rw [sq,expAddL];norm_num
  have h3 : expL (1/2)*expL (-(1/2)) = 1 := by rw [expAddL,add_neg_cancel,expLzero]
  have h4 : 2*C (1/2:ℂ) = 1 := by rw [← map_ofNat (C (R := ℂ)) 2,← map_mul]; norm_num
  rw [← h1,← h2,shL,neg_div,map_neg]
  linear_combination -2*C (1/2:ℂ)*h3 - h4

def claim_79 : Prop := ∀ n : ℕ,
    (E (2*n):ℂ) = ∑ j ∈ range (n+1), (-1:ℂ)^j * (2*j).factorial / 2^j * cf2L (2*n) (2*j)

theorem prove_claim_79 : claim_79 := by
  intro n
  have he : (E (2*n):ℂ) = highL 2 1 (2*n) := (highOneL (by decide) _).symm
  rw [he,highL,negBinCoeffL (baseConstL 2) _ 1 (by decide),baseTwoL,Finset.mul_sum]
  have hs {j : ℕ} : coeff (2*n) ((C (-1/2:ℂ) * shL^2)^j) =
      (-1/2:ℂ)^j * coeff (2*n) (shL^(2*j)) := by
    rw [mul_pow,← pow_mul,← map_pow,coeff_C_mul]
  simp only [hs]
  symm
  apply sum_of_injOn id (Set.injOn_id _)
  · exact fun _ h => range_mono (by omega) h
  · intro j _ hj
    have h : n < j := by
      by_contra! hh
      exact hj ⟨j,mem_range.mpr (by omega),rfl⟩
    rw [coeffTooHighL shConstL (by omega),mul_zero,mul_zero,mul_zero]
  intro j _
  rw [id_eq,show 1+j-1=j by omega,Nat.choose_self,Nat.cast_one,one_mul,cf2L,dxL,div_pow]
  have hf : ((2*j).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

noncomputable def ecL (j k : ℕ) : ℂ :=
  (-1:ℂ)^((j:ℤ)-k) * (2*j).factorial * deltaPL j k / 2^j

theorem ecPosL (j k : ℕ) :
    ecL j k = (-1:ℂ)^j * (-1:ℂ)^k * (2*j).factorial * deltaPL j k / 2^j := by
  rw [ecL,zpow_sub₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_natCast,zpow_natCast,div_eq_mul_inv ((-1:ℂ)^j),
    ← inv_pow,inv_neg,inv_one]

theorem ecRecL (j k : ℕ) : ecL (j+1) k + ecL j k * (j:ℂ)^2 = ecL j (k+1) := by
  rw [ecPosL,ecPosL,ecPosL,deltaPL,show 2*(j+1)=2*j+1+1 by omega,
    Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  rw [pow_succ,pow_succ,pow_succ]
  ring

theorem cf2EvenL (n j : ℕ) :
    cf2L (2*(n+1)) (2*j) = (if 1 ≤ j then cf2L (2*n) (2*(j-1)) else 0) +
      (j:ℂ)^2 * cf2L (2*n) (2*j) := by
  rw [Nat.mul_succ,cf2RecL,show 2*j-2=2*(j-1) by omega]
  push_cast
  simp only [show 2 ≤ 2*j ↔ 1 ≤ j by omega]
  ring

def claim_80 : Prop := ∀ n k : ℕ,
    (E (2*n+2*k):ℂ) = ∑ j ∈ range (n+1), ecL j k * cf2L (2*n) (2*j)

theorem prove_claim_80 : claim_80 := by
  intro n k
  induction k generalizing n with
  | zero =>
    rw [mul_zero,add_zero,prove_claim_79]
    exact sum_congr rfl fun j _ => by simp [ecPosL,deltaPL]
  | succ k ih =>
    rw [show 2*n+2*(k+1)=2*(n+1)+2*k by omega,ih]
    simp only [cf2EvenL]
    simp only [mul_add (ecL _ _),sum_add_distrib]
    rw [sum_range_succ',sum_range_succ (fun j => ecL j k * ((j:ℂ)^2 * cf2L (2*n) (2*j))) (n+1)]
    have hz := prove_claim_74.1.2.2.1 (2*n) (2*(n+1)) (.inr (by omega))
    simp only [Nat.le_add_left,Nat.add_sub_cancel,ite_true,ite_eq_right (by decide : ¬1 ≤ (0:ℕ)),
      hz,mul_zero,add_zero]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← ecRecL]
    ring

def claim_81 : Prop := ∀ k : ℕ, (E (2*k):ℂ) = (-1:ℂ)^k * deltaPL 0 k

theorem prove_claim_81 : claim_81 := by
  intro k
  simpa [ecPosL,(cf2BaseL 0).1] using prove_claim_80 0 k

noncomputable def tcL (n j : ℕ) : ℂ := (-4:ℂ)^(n-j)*cf1L (2*n+1) (2*j+1)
noncomputable def risingL (x : ℂ) (d : ℕ) := ∏ i ∈ range d, (x+((i:ℂ)+1))

theorem tcBeyondL {n j : ℕ} (hj : n < j) : tcL n j = 0 := by
  rw [tcL,prove_claim_73.1.2.2.1 _ _ (.inr (by omega)),mul_zero]

theorem tcRecL (n j : ℕ) : tcL (n+1) j =
    (if 1 ≤ j then tcL n (j-1) else 0) + (2*(n:ℂ)+1)^2*tcL n j := by
  rw [tcL,show 2*(n+1)+1=2*n+1+2 by omega,cf1RecL,mul_sub]
  have h1 : (-4:ℂ)^(n+1-j)*(if 2 ≤ 2*j+1 then cf1L (2*n+1) (2*j+1-2) else 0) =
      (if 1 ≤ j then tcL n (j-1) else 0) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [ite_eq_left (by omega : 2 ≤ 2*(j+1)+1),ite_eq_left (by omega : 1 ≤ j+1),tcL,
        Nat.add_sub_cancel,show 2*(j+1)+1-2=2*j+1 by omega,show n+1-(j+1)=n-j by omega]
  rw [h1]
  unfold tcL
  by_cases hj : j ≤ n
  · rw [show n+1-j=n-j+1 by omega,pow_succ]
    push_cast
    ring
  rw [prove_claim_73.1.2.2.1 (2*n+1) (2*j+1) (.inr (by omega))]
  ring

theorem risingSuccL (x : ℂ) (d : ℕ) :
    risingL x (d+1) = risingL x d * (x+(d+1:ℂ)) := prod_range_succ _ _

theorem risingShiftL (x : ℂ) (d : ℕ) :
    (x+1)*risingL (x+1) d = risingL x d * (x+(d+1:ℂ)) := by
  rw [← risingSuccL,risingL,risingL,prod_range_succ',mul_comm]
  simp only [Nat.cast_zero,zero_add,Nat.cast_succ,add_assoc,add_comm 1 ((_:ℂ)+1)]

def claim_82 : Prop := ∀ (x : ℂ) (n : ℕ),
    ∑ j ∈ range (n+1), tcL n j * deltaPL x j = risingL x (2*n)

theorem prove_claim_82 : claim_82 := by
  intro x n
  induction n generalizing x with
  | zero => simp [deltaPL,risingL,tcL,(cf1BaseL _).2]
  | succ n ih =>
    simp only [tcRecL,add_mul (ite _ _ _),sum_add_distrib]
    rw [sum_range_succ',sum_range_succ (fun j => (2*(n:ℂ)+1)^2 * tcL n j * deltaPL x j) (n+1)]
    simp only [Nat.le_add_left,Nat.add_sub_cancel,ite_true,ite_eq_right (by decide : ¬1 ≤ (0:ℕ)),
      tcBeyondL (show n < n+1 by omega),zero_mul,mul_zero,add_zero]
    have he (j : ℕ) : tcL n j * deltaPL x (j+1) =
        (x+1)*(2*x+1)*(tcL n j * deltaPL (x+1) j) - x^2*(tcL n j*deltaPL x j) := by
      rw [deltaPL]
      ring
    simp only [he,sum_sub_distrib,mul_assoc ((2*(n:ℂ)+1)^2) (tcL n _) _,
      ← Finset.mul_sum,ih]
    rw [Nat.mul_succ,risingSuccL,risingSuccL,mul_right_comm (x+1) (2*x+1),risingShiftL]
    push_cast
    ring

def claim_83 : Prop := ∀ n : ℕ,
    (∑ j ∈ range (n+1), (4:ℂ)^(n-j) * cf1L (2*n+1) (2*j+1) * E (2*j)) =
      (-1:ℂ)^n*(2*n).factorial

theorem prove_claim_83 : claim_83 := by
  intro n
  have he (d : ℕ) : risingL 0 d = (d.factorial:ℂ) := by
    induction d with
    | zero => simp [risingL]
    | succ d ih => rw [risingSuccL,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,zero_add,mul_comm]
  rw [← he,← prove_claim_82,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hj)
  have ht : (-1:ℂ)^n*(-4:ℂ)^(n-j)=4^(n-j)*(-1:ℂ)^j := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hh,pow_add]
    rw [mul_right_comm,← mul_pow]
    norm_num
  rw [prove_claim_81,tcL]
  linear_combination -(cf1L (2*n+1) (2*j+1)*deltaPL 0 j)*ht

noncomputable def egfQL (u : ℕ → ℤ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => (u n:ℚ) / n.factorial)

def claim_85 : Prop := ∀ m : ℕ, 1 ≤ m →
    egfQL (Wlt m) = (1 + ∑ i ∈ Icc 1 m, C (1/((3*i).factorial:ℚ))*X^(3*i))⁻¹ ∧
    egfQL (Wgt m) =
      (1 + PowerSeries.mk (fun n => if 3 ∣ n ∧ m ≤ n/3 then 1/(n.factorial:ℚ) else 0))⁻¹

theorem prove_claim_85 : claim_85 := by
  intro m hm
  constructor
  · have he : denL 3 (uptoL m) =
        1+∑ i ∈ Icc 1 m, C (1/((3*i).factorial:ℚ))*X^i := by
      ext i
      rw [denL,coeff_mk,map_add,coeff_one,map_sum]
      simp only [← monomial_eq_C_mul_X_pow,coeff_monomial,sum_ite_eq,mem_Icc]
      by_cases hi : i = 0
      · simp [hi,acceptL]
      simp [acceptL,uptoL,hi,show 1 ≤ i by omega,ite_div]
    unfold egfQL Wlt
    rw [genL_eq (by decide : 0 < 3) (uptoL m),he,map_add,map_one,map_sum]
    simp only [map_mul,map_pow,PowerSeries.expand_C,PowerSeries.expand_X,← pow_mul]
  unfold egfQL Wgt
  rw [genL_eq (by decide : 0 < 3) (fromL m)]
  congr 1
  ext n
  rw [coeff_expand,map_add,coeff_mk,coeff_one]
  by_cases hn : n = 0
  · simp [hn,denL,acceptL,show ¬m ≤ 0 by omega]
  by_cases hd : 3 ∣ n
  · have hz : n/3 ≠ 0 := by have := Nat.mul_div_cancel' hd;omega
    simp [hd,hn,denL,acceptL,fromL,hz,Nat.mul_div_cancel' hd,ite_div]
  simp [hn,hd]

theorem omegaL_four : (omegaL^2)^2 = omegaL := by
  rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,omegaL_cube,one_mul]

def claim_86 : Prop := ∀ n : ℕ, 1 ≤ n →
    -(stepsL 3 1 (3*n):ℂ) = (3:ℂ)^(n-1)*(omegaL^2*(-D3L)^n + omegaL*D3L^n) ∧
    -8*(stepsL 3 2 (3*n):ℂ) = -8*(3:ℂ)^(n-1)*(omegaL*(-D3L)^n + omegaL^2*D3L^n)

theorem prove_claim_86 : claim_86 := by
  intro n hn
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 := powersL (q+1) 0 1 (by decide) (by decide) (by omega)
  have h2 := powersL (q+1) 0 2 (by decide) (by decide) (by omega)
  norm_num only [Nat.reduceSub,pow_one,pow_zero,add_zero,mul_one,omegaL_four,neg_one_mul,
    neg_one_sq,one_mul] at h1 h2
  rw [h1,h2]
  simp only [Nat.succ_sub_one,show -3*D3L=3*(-D3L) by ring,mul_pow,pow_succ]
  constructor <;> ring

def claim_87 : Prop := ∀ n : ℕ,
    -(stepsL 3 1 (3*n+1):ℂ) = (1/3)*((omegaL^2-1)*(-3*D3L)^n+(omegaL-1)*(3*D3L)^n) ∧
    -8*(stepsL 3 2 (3*n+1):ℂ) = -8/3*((omegaL-omegaL^2)*(-3*D3L)^n+
        (omegaL^2-omegaL)*(3*D3L)^n) ∧
    (stepsL 3 0 (3*n+2):ℂ) = -(omegaL*(-3*D3L)^n+omegaL^2*(3*D3L)^n) ∧
    -(stepsL 3 1 (3*n+2):ℂ) = -((-3*D3L)^n+(3*D3L)^n) ∧
    -8*(stepsL 3 2 (3*n+2):ℂ) = 8*(omegaL^2*(-3*D3L)^n+omegaL*(3*D3L)^n)

theorem prove_claim_87 : claim_87 := by
  intro n
  have ha : (1-omegaL)^2 = -3*omegaL := by
    rw [omegaL]
    linear_combination D3L_sq / 4
  have hb : (1-omegaL^2)^2 = -3*omegaL^2 := by
    rw [omegaL_sq]
    linear_combination D3L_sq / 4
  have hh : (omegaL^2)^3 = 1 := by rw [← pow_mul,mul_comm (2:ℕ),pow_mul,omegaL_cube,one_pow]
  have h1 := powersL n 1 1 (by decide) (by decide) (by omega)
  have h2 := powersL n 1 2 (by decide) (by decide) (by omega)
  have h3 := powersL n 2 0 (by decide) (by decide) (by omega)
  have h4 := powersL n 2 1 (by decide) (by decide) (by omega)
  have h5 := powersL n 2 2 (by decide) (by decide) (by omega)
  norm_num only [Nat.reduceSub,pow_one,pow_zero,omegaL_four,neg_one_mul,neg_one_sq,ha,hb,
    hh,omegaL_cube,one_mul] at h1 h2 h3 h4 h5
  rw [h1,h2,h3,h4,h5]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -(((-3*D3L)^n+(3*D3L)^n)/3)*omegaL_cube
  · linear_combination (8/3*(3*D3L)^n)*omegaL_four
  · ring
  · linear_combination -((-3*D3L)^n+(3*D3L)^n)*omegaL_cube
  linear_combination (8*(3*D3L)^n)*omegaL_four

def claim_88 : Prop := ∀ n : ℕ, 0 < n →
    W (3*n) ≡ (-1:ℤ)^n - stepsL 3 0 (3*n) [ZMOD 9] ∧
    (-1:ℤ)^n - stepsL 3 0 (3*n) ≡ (-1:ℤ)^n [ZMOD 9]

theorem prove_claim_88 : claim_88 := by
  intro n hn
  have hs : stepsL 3 0 (3*n) ≡ 0 [ZMOD 9] := by
    simpa [stepsL] using altSum9L hn
  have ht : (-1:ℤ)^n - stepsL 3 0 (3*n) ≡ (-1:ℤ)^n [ZMOD 9] := by
    simpa only [sub_zero] using (Int.ModEq.refl ((-1:ℤ)^n)).sub hs
  exact ⟨(prove_claim_31 n).2.trans ht.symm,ht⟩


-- The sign (-1)^(k-1) uses the same parity as k+1, including k=0.
def proofStep3921_27 : Prop := ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ range n, ((3*n).choose (3*k+1):ℂ) * (-1)^(k+1)) = complexMeanL (3*n) 1 1 ∧
    complexMeanL (3*n) 1 1 = (1/3)*(omegaL^2*(-3*D3L)^n+omegaL*(3*D3L)^n) ∧
    (1/3)*(omegaL^2*(-3*D3L)^n+omegaL*(3*D3L)^n) =
      (3:ℂ)^(n-1)*(omegaL^2*(-D3L)^n+omegaL*D3L^n)

theorem refute_proofStep3921_27 : ¬ proofStep3921_27 := by
  intro h
  have he := (h 1 (by decide)).1.trans (filterEvalL _ 1 (by decide) 1).symm
  norm_num [filteredL,sum_range_succ,Nat.choose] at he

def proofStep3921_84 : Prop := ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ range n, ((3*n).choose (3*k+2):ℂ) * (-1)^(k+1) * 8) =
      -8*complexMeanL (3*n) 2 1 ∧
    -8*complexMeanL (3*n) 2 1 = -8*(3:ℂ)^(n-1)*(omegaL*(-D3L)^n+omegaL^2*D3L^n)

theorem refute_proofStep3921_84 : ¬ proofStep3921_84 := by
  intro h
  have he := (h 2 (by decide)).1
  rw [← filterEvalL _ _ (by decide)] at he
  norm_num [filteredL,sum_range_succ,Nat.choose] at he

end Audit.A4014
