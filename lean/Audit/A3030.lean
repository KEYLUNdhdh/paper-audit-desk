import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

namespace Audit.A3030

open scoped BigOperators
open Polynomial

def harmonicValue (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, 1 / ((i : ℚ) + 1)

def binomialWeight (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)^2

def beukersSum (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, ((k : ℚ) + 1) * binomialWeight n (k+1) *
    (1 / (2 * ((k : ℚ) + 1)) + harmonicValue (n + (k+1)) +
      harmonicValue (n - (k+1)) - 2 * harmonicValue (k+1))

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → beukersSum n = 0

def claim_2 : Prop :=
    beukersSum 1 = 0 ∧ beukersSum 2 = 0 ∧ beukersSum 3 = 0

theorem prove_claim_2 : claim_2 := by
  unfold claim_2
  norm_num [beukersSum, harmonicValue, binomialWeight, Finset.sum_range_succ, Nat.choose]

theorem squaredLinear_dvd_of_eval_derivative {p : ℚ[X]} {a : ℚ}
    (hp : p.eval a = 0) (hd : p.derivative.eval a = 0) :
    (X - C a)^2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hp
  have hq : q.eval a = 0 := by
    simpa [derivative_mul, eval_mul] using hd
  obtain ⟨w, rfl⟩ := dvd_iff_isRoot.mpr hq
  exact ⟨w, by simp [pow_two, mul_assoc]⟩

noncomputable def poleFactor (a : ℚ) : ℚ[X] := (X - C a)^2

noncomputable def poleProduct (s : Finset ℚ) : ℚ[X] := ∏ a ∈ s, poleFactor a

theorem poleFactor_coprime {a b : ℚ} (ne : a ≠ b) :
    IsCoprime (poleFactor a) (poleFactor b) := by
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit).pow

theorem poleProduct_monic (s : Finset ℚ) : (poleProduct s).Monic := by
  unfold poleProduct
  apply monic_prod_of_monic
  intro a _
  exact (monic_X_sub_C a).pow _

theorem poleProduct_natDegree (s : Finset ℚ) :
    (poleProduct s).natDegree = 2*s.card := by
  unfold poleProduct
  rw [natDegree_prod_of_monic]
  · simp [poleFactor, natDegree_pow, mul_comm]
  · intro a _
    exact (monic_X_sub_C a).pow _

theorem poleProduct_dvd_of_eval_derivative (s : Finset ℚ) (p : ℚ[X])
    (h : ∀ a ∈ s, p.eval a = 0 ∧ p.derivative.eval a = 0) :
    poleProduct s ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ ne
    exact poleFactor_coprime ne
  · intro a ha
    exact squaredLinear_dvd_of_eval_derivative (h a ha).1 (h a ha).2

theorem eq_of_double_evaluations (s : Finset ℚ) (p q : ℚ[X])
    (hp : p.natDegree < 2*s.card) (hq : q.natDegree < 2*s.card)
    (h : ∀ a ∈ s, p.eval a = q.eval a ∧ p.derivative.eval a = q.derivative.eval a) :
    p = q := by
  have dvd : poleProduct s ∣ p - q := poleProduct_dvd_of_eval_derivative s _ (by
    intro a ha
    simp [derivative_sub, (h a ha).1, (h a ha).2])
  by_contra ne
  have hn : p - q ≠ 0 := sub_ne_zero.mpr ne
  have hle := natDegree_le_of_dvd dvd hn
  rw [poleProduct_natDegree] at hle
  exact (not_le_of_gt (lt_of_le_of_lt (natDegree_sub_le p q) (max_lt hp hq))) hle

noncomputable def hermiteTerm (s : Finset ℚ) (A B : ℚ → ℚ) (a : ℚ) : ℚ[X] :=
  (C (A a - a * B a) + C (B a) * X) * poleProduct (s.erase a)

theorem hermiteTerm_vanish {s : Finset ℚ} {A B : ℚ → ℚ} {a b : ℚ}
    (ha : a ∈ s) (ne : a ≠ b) :
    (hermiteTerm s A B b).eval a = 0 ∧ (hermiteTerm s A B b).derivative.eval a = 0 := by
  have hmem : a ∈ s.erase b := Finset.mem_erase.mpr ⟨ne,ha⟩
  have hd : poleFactor a ∣ poleProduct (s.erase b) := Finset.dvd_prod_of_mem _ hmem
  obtain ⟨f,hf⟩ := hd
  simp only [hermiteTerm, hf, poleFactor]
  simp [derivative_mul, derivative_pow, eval_mul]

theorem hermiteTerm_self (s : Finset ℚ) (A B : ℚ → ℚ) (a : ℚ) :
    (hermiteTerm s A B a).eval a = A a * (poleProduct (s.erase a)).eval a ∧
    (hermiteTerm s A B a).derivative.eval a =
      B a * (poleProduct (s.erase a)).eval a + A a * (poleProduct (s.erase a)).derivative.eval a := by
  constructor
  · simp only [hermiteTerm, eval_mul, eval_add, eval_C, eval_X]
    ring
  · simp only [hermiteTerm, derivative_mul, derivative_add, derivative_C, derivative_X, zero_add, zero_mul, mul_one, eval_mul, eval_add, eval_C, eval_X]
    ring

theorem hermiteTerm_degree {s : Finset ℚ} {A B : ℚ → ℚ} {a : ℚ} (ha : a ∈ s) :
    (hermiteTerm s A B a).natDegree ≤ 2*s.card - 1 := by
  have hs := Finset.card_pos.mpr ⟨a,ha⟩
  have hleft : (C (A a - a * B a) + C (B a) * X : ℚ[X]).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simpa only [natDegree_C] using Nat.zero_le 1
    · exact (natDegree_mul_le ..).trans (by simp)
  unfold hermiteTerm
  refine (natDegree_mul_le ..).trans ?_
  rw [poleProduct_natDegree, Finset.card_erase_of_mem ha]
  omega

theorem hermiteTerm_coeff {s : Finset ℚ} {A B : ℚ → ℚ} {a : ℚ} (ha : a ∈ s) :
    (hermiteTerm s A B a).coeff (2*s.card - 1) = B a := by
  let Q := poleProduct (s.erase a)
  have hdeg : Q.natDegree + 1 = 2*s.card - 1 := by
    dsimp [Q]
    rw [poleProduct_natDegree, Finset.card_erase_of_mem ha]
    have hs := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have hlead : Q.coeff Q.natDegree = 1 := (poleProduct_monic _).coeff_natDegree
  have hnext : Q.coeff (Q.natDegree+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  change ((C (A a - a * B a) + C (B a) * X) * Q).coeff (2*s.card-1) = _
  rw [← hdeg, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_X_mul, hlead, hnext]
  simp

theorem sum_slopes_eq_coeff {s : Finset ℚ} (p : ℚ[X]) (A B : ℚ → ℚ)
    (hs : s.Nonempty) (hdeg : p.natDegree ≤ 2*s.card - 1)
    (heval : ∀ a ∈ s, p.eval a = A a * (poleProduct (s.erase a)).eval a)
    (hderiv : ∀ a ∈ s, p.derivative.eval a =
      B a * (poleProduct (s.erase a)).eval a + A a * (poleProduct (s.erase a)).derivative.eval a) :
    ∑ a ∈ s, B a = p.coeff (2*s.card-1) := by
  let f := hermiteTerm s A B
  have hc := Finset.card_pos.mpr hs
  have degsum : (∑ a ∈ s, f a).natDegree ≤ 2*s.card-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun a ha => hermiteTerm_degree ha)
  have eq : p = ∑ a ∈ s, f a := by
    apply eq_of_double_evaluations s
    · omega
    · omega
    · intro a ha
      have self := hermiteTerm_self s A B a
      constructor
      · rw [eval_finsetSum, Finset.sum_eq_single a]
        · exact (heval a ha).trans self.1.symm
        · intro b _ ne
          exact (hermiteTerm_vanish ha ne.symm).1
        · exact fun h => (h ha).elim
      · rw [derivative_sum, eval_finsetSum, Finset.sum_eq_single a]
        · exact (hderiv a ha).trans self.2.symm
        · intro b _ ne
          exact (hermiteTerm_vanish ha ne.symm).2
        · exact fun h => (h ha).elim
  rw [eq, finsetSum_coeff]
  exact Finset.sum_congr rfl fun a ha => (hermiteTerm_coeff ha).symm

theorem poleProduct_eval (s : Finset ℚ) (x : ℚ) :
    (poleProduct s).eval x = ∏ a ∈ s, (x-a)^2 := by
  simp [poleProduct, poleFactor, eval_prod]

theorem poleProduct_eval_ne_zero (s : Finset ℚ) (x : ℚ) (hx : x ∉ s) :
    (poleProduct s).eval x ≠ 0 := by
  rw [poleProduct_eval]
  exact Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _
    (sub_ne_zero.mpr (fun e => hx (e.symm ▸ ha)))

theorem poleProduct_eval_derivative (s : Finset ℚ) (x : ℚ) (hx : x ∉ s) :
    (poleProduct s).derivative.eval x =
      (poleProduct s).eval x * (∑ a ∈ s, 2/(x-a)) := by
  rw [poleProduct_eval, Finset.mul_sum]
  unfold poleProduct
  rw [derivative_prod_finset, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [eval_mul, eval_prod, poleFactor, eval_pow, eval_sub, eval_X, eval_C,
    derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  rw [← Finset.prod_erase_mul _ _ ha]
  have ne : x-a ≠ 0 := sub_ne_zero.mpr (fun h => hx (h.symm ▸ ha))
  push_cast
  field_simp
theorem range_erase_split (k m : ℕ) :
    (Finset.range (k+m+1)).erase k =
      Finset.range k ∪ (Finset.range m).image (fun i => k+1+i) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨ne,hx⟩
    by_cases h : x < k
    · exact Or.inl h
    · exact Or.inr ⟨x-(k+1),by omega,by omega⟩
  · rintro (hx | ⟨i, hi, rfl⟩)
    · omega
    · omega

theorem range_erase_disjoint (k m : ℕ) :
    Disjoint (Finset.range k) ((Finset.range m).image (fun i => k+1+i)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  have := Finset.mem_range.mp hx
  omega

theorem range_erase_sum (k m : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ (Finset.range (k+m+1)).erase k, f i =
      (∑ i ∈ Finset.range k, f i) + ∑ j ∈ Finset.range m, f (k+1+j) := by
  rw [range_erase_split, Finset.sum_union (range_erase_disjoint k m), Finset.sum_image]
  intro i _ j _ eq
  change k + 1 + i = k + 1 + j at eq
  omega

theorem range_erase_prod (k m : ℕ) (f : ℕ → ℚ) :
    ∏ i ∈ (Finset.range (k+m+1)).erase k, f i =
      (∏ i ∈ Finset.range k, f i) * ∏ j ∈ Finset.range m, f (k+1+j) := by
  rw [range_erase_split, Finset.prod_union (range_erase_disjoint k m), Finset.prod_image]
  intro i _ j _ eq
  change k + 1 + i = k + 1 + j at eq
  omega

theorem cast_range_factorial (m : ℕ) :
    (∏ j ∈ Finset.range m, ((j : ℚ)+1)) = (m.factorial : ℚ) := by
  exact_mod_cast Finset.prod_range_add_one_eq_factorial m

theorem plus_range_prod (k n : ℕ) :
    (∏ j ∈ Finset.range n, ((k : ℚ)+1+j)) =
      ((n+k).choose k : ℚ) * (n.factorial : ℚ) := by
  have hfac : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply mul_left_cancel₀ hfac
  have split := (Finset.prod_range_add (fun i => (i : ℚ)+1) k n)
  rw [cast_range_factorial, cast_range_factorial] at split
  have hx : (∏ j ∈ Finset.range n, ((k : ℚ)+1+j)) =
      (∏ j ∈ Finset.range n, (((k+j : ℕ) : ℚ)+1)) := by
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [hx, ← split]
  have h : ((n+k).choose k : ℚ) * (k.factorial : ℚ) * (n.factorial : ℚ) =
      ((k+n).factorial : ℚ) := by
    have e := Nat.choose_mul_factorial_mul_factorial (n := n+k) (k := k) (by omega)
    rw [Nat.add_sub_cancel] at e
    have e' : ((n+k).choose k : ℚ) * (k.factorial : ℚ) * (n.factorial : ℚ) =
        ((n+k).factorial : ℚ) := by exact_mod_cast e
    simpa only [Nat.add_comm k n] using e'
  calc
    ((k+n).factorial : ℚ) = ((n+k).choose k : ℚ) * (k.factorial : ℚ) * (n.factorial : ℚ) := h.symm
    _ = _ := by ring

theorem plus_range_sum (k n : ℕ) :
    (∑ j ∈ Finset.range n, 1/((k : ℚ)+1+j)) =
      harmonicValue (k+n) - harmonicValue k := by
  unfold harmonicValue
  rw [Finset.sum_range_add]
  rw [add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring_nf

theorem minus_range_prod (k : ℕ) :
    (∏ j ∈ Finset.range k, ((k : ℚ)-j)) = (k.factorial : ℚ) := by
  rw [← cast_range_factorial]
  conv_rhs => rw [← Finset.prod_range_reflect]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ k-1), Nat.cast_sub (by omega : 1 ≤ k)]
  norm_num
  ring

theorem minus_range_sum (k : ℕ) :
    (∑ j ∈ Finset.range k, 1/((k : ℚ)-j)) = harmonicValue k := by
  unfold harmonicValue
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ k-1), Nat.cast_sub (by omega : 1 ≤ k)]
  norm_num
  ring

def positivePoles (n : ℕ) : Finset ℚ :=
  (Finset.range (n+1)).image fun i : ℕ => (i : ℚ)

def negativePoles (n : ℕ) : Finset ℚ :=
  (Finset.range n).image fun i : ℕ => -((i : ℚ)+1)

theorem cast_inj_rat : Function.Injective (fun i : ℕ => (i : ℚ)) := by
  intro a b h
  change (a : ℚ) = (b : ℚ) at h
  exact_mod_cast h

theorem neg_shift_inj_rat : Function.Injective (fun i : ℕ => -((i : ℚ)+1)) := by
  intro a b h
  have e : (a : ℚ) = b := by linarith
  exact_mod_cast e

theorem cast_mem_positivePoles {k n : ℕ} (hk : k ≤ n) :
    (k : ℚ) ∈ positivePoles n := by
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩

theorem cast_notin_negativePoles (k n : ℕ) : (k : ℚ) ∉ negativePoles n := by
  intro h
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
  have hi : 0 ≤ (i : ℚ) := by positivity
  have hk : 0 ≤ (k : ℚ) := by positivity
  linarith

theorem positivePoles_erase_sum {k n : ℕ} (hk : k ≤ n) :
    ∑ a ∈ (positivePoles n).erase (k : ℚ), 2/((k : ℚ)-a) =
      2*(harmonicValue k-harmonicValue (n-k)) := by
  unfold positivePoles
  rw [← Finset.image_erase cast_inj_rat, Finset.sum_image cast_inj_rat.injOn]
  have hn : k+(n-k)+1 = n+1 := by omega
  rw [← hn, range_erase_sum]
  simp only [Nat.cast_add, Nat.cast_one]
  have left : (∑ i ∈ Finset.range k, 2/((k : ℚ)-i)) = 2*harmonicValue k := by
    rw [← minus_range_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have right : (∑ j ∈ Finset.range (n-k), 2/((k : ℚ)-(k+1+j))) =
      -(2*harmonicValue (n-k)) := by
    rw [harmonicValue, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (k : ℚ) - (k+1+i) = -((i : ℚ)+1) by ring, div_neg]
    ring
  rw [left, right]
  ring

theorem positivePoles_erase_eval {k n : ℕ} (hk : k ≤ n) :
    (poleProduct ((positivePoles n).erase (k : ℚ))).eval (k : ℚ) =
      ((k.factorial : ℚ)*((n-k).factorial : ℚ))^2 := by
  rw [poleProduct_eval]
  unfold positivePoles
  rw [← Finset.image_erase cast_inj_rat, Finset.prod_image cast_inj_rat.injOn]
  have hn : k+(n-k)+1 = n+1 := by omega
  rw [← hn, range_erase_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  have left : (∏ i ∈ Finset.range k, ((k : ℚ)-i)^2) = (k.factorial : ℚ)^2 := by
    rw [← minus_range_prod k, Finset.prod_pow]
  have right : (∏ j ∈ Finset.range (n-k), ((k : ℚ)-(k+1+j))^2) =
      ((n-k).factorial : ℚ)^2 := by
    rw [← cast_range_factorial (n-k), ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [left, right]
  ring

theorem negativePoles_sum (k n : ℕ) :
    ∑ a ∈ negativePoles n, 2/((k : ℚ)-a) =
      2*(harmonicValue (k+n)-harmonicValue k) := by
  unfold negativePoles
  rw [Finset.sum_image neg_shift_inj_rat.injOn, ← plus_range_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (k : ℚ) - -(i+1) = (k : ℚ)+1+i by ring]
  ring

theorem negativePoles_eval (k n : ℕ) :
    (poleProduct (negativePoles n)).eval (k : ℚ) =
      (((n+k).choose k : ℚ)*(n.factorial : ℚ))^2 := by
  rw [poleProduct_eval]
  unfold negativePoles
  rw [Finset.prod_image neg_shift_inj_rat.injOn, ← plus_range_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  ring

noncomputable def beukersNumerator (n : ℕ) : ℚ[X] := X * poleProduct (negativePoles n)

theorem negativePoles_eval_weight {k n : ℕ} (hk : k ≤ n) :
    (poleProduct (negativePoles n)).eval (k : ℚ) =
      binomialWeight n k * (poleProduct ((positivePoles n).erase (k : ℚ))).eval (k : ℚ) := by
  rw [negativePoles_eval, positivePoles_erase_eval hk, binomialWeight]
  have h : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [← h]
  ring

def harmonicDifference (n k : ℕ) : ℚ :=
  harmonicValue (n+k) + harmonicValue (n-k) - 2*harmonicValue k

def rationalSlope (n k : ℕ) : ℚ :=
  binomialWeight n k * (1+2*(k : ℚ)*harmonicDifference n k)

theorem beukersNumerator_eval {k n : ℕ} (hk : k ≤ n) :
    (beukersNumerator n).eval (k : ℚ) =
      (k : ℚ) * binomialWeight n k *
      (poleProduct ((positivePoles n).erase (k : ℚ))).eval (k : ℚ) := by
  unfold beukersNumerator
  rw [eval_mul, eval_X, negativePoles_eval_weight hk]
  ring

theorem beukersNumerator_deriv {k n : ℕ} (hk : k ≤ n) :
    (beukersNumerator n).derivative.eval (k : ℚ) =
      rationalSlope n k * (poleProduct ((positivePoles n).erase (k : ℚ))).eval (k : ℚ) +
      (k : ℚ) * binomialWeight n k *
      (poleProduct ((positivePoles n).erase (k : ℚ))).derivative.eval (k : ℚ) := by
  unfold beukersNumerator rationalSlope harmonicDifference
  rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_X, derivative_X, eval_one,
    poleProduct_eval_derivative _ _ (cast_notin_negativePoles k n),
    poleProduct_eval_derivative _ _ (Finset.notMem_erase _ _),
    negativePoles_sum, positivePoles_erase_sum hk, negativePoles_eval_weight hk]
  rw [Nat.add_comm k n]
  ring

theorem beukers_sum_slopes (n : ℕ) : ∑ k ∈ Finset.range (n+1), rationalSlope n k = 1 := by
  classical
  let s := positivePoles n
  let A (a : ℚ) : ℚ := (a.num.natAbs : ℚ) * binomialWeight n a.num.natAbs
  let B (a : ℚ) : ℚ := rationalSlope n a.num.natAbs
  have hs : s.Nonempty := ⟨0, cast_mem_positivePoles (k := 0) (n := n) (by omega)⟩
  have hcard : s.card = n+1 := by
    unfold s positivePoles
    rw [Finset.card_image_of_injective _ cast_inj_rat, Finset.card_range]
  have hm : (beukersNumerator n).Monic := monic_X.mul (poleProduct_monic _)
  have hd : (beukersNumerator n).natDegree = 2*s.card-1 := by
    unfold beukersNumerator
    rw [natDegree_mul monic_X.ne_zero (poleProduct_monic _).ne_zero, natDegree_X,
      poleProduct_natDegree, hcard]
    have hneg : (negativePoles n).card = n := by
      unfold negativePoles
      rw [Finset.card_image_of_injective _ neg_shift_inj_rat, Finset.card_range]
    rw [hneg]
    omega
  have he : ∀ a ∈ s, (beukersNumerator n).eval a = A a * (poleProduct (s.erase a)).eval a := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    simpa [A] using beukersNumerator_eval (k := k) (n := n) (by simpa using hk)
  have hd' : ∀ a ∈ s, (beukersNumerator n).derivative.eval a =
      B a * (poleProduct (s.erase a)).eval a + A a * (poleProduct (s.erase a)).derivative.eval a := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    simpa [A,B] using beukersNumerator_deriv (k := k) (n := n) (by simpa using hk)
  have sumEq := sum_slopes_eq_coeff (beukersNumerator n) A B hs hd.le he hd'
  rw [← hd, hm.coeff_natDegree] at sumEq
  unfold s positivePoles at sumEq
  rw [Finset.sum_image cast_inj_rat.injOn] at sumEq
  simpa [B] using sumEq

theorem prove_claim_1 : claim_1 := by
  intro n _
  have hs := beukers_sum_slopes n
  rw [Finset.sum_range_succ'] at hs
  have hz : rationalSlope n 0 = 1 := by simp [rationalSlope, binomialWeight]
  rw [hz] at hs
  have eq : (∑ k ∈ Finset.range n, rationalSlope n (k+1)) = 2*beukersSum n := by
    unfold beukersSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have ne : (k : ℚ)+1 ≠ 0 := by positivity
    simp only [rationalSlope, harmonicDifference, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [eq] at hs
  linarith

end Audit.A3030
