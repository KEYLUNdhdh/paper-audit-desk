import Mathlib

set_option autoImplicit false

namespace Audit.A3140

open BigOperators Finset Classical

/-!
Core definitions for arXiv:1506.06830v2:
Linear Codes with Two or Three Weights From Quadratic Bent Functions.
-/

noncomputable def quadRadical {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) : Submodule (ZMod p) V :=
  LinearMap.ker (QuadraticMap.polarBilin Q)

noncomputable def quadRank {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) : ℕ :=
  Module.finrank (ZMod p) V - Module.finrank (ZMod p) (quadRadical Q)

lemma quadRank_le {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (Q : QuadraticForm (ZMod p) V) : quadRank Q ≤ Module.finrank (ZMod p) V :=
  Nat.sub_le _ _

def nuFn (p : ℕ) (ζ : ZMod p) : ℤ :=
  if ζ = 0 then (p : ℤ) - 1 else -1

noncomputable def BForm (p m : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 * j ≤ m) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar
    (fun x => ∑ i : Fin j, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩)
    (fun a x => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun x x' y => by
      simp only [QuadraticMap.polar, Pi.add_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun a x y => by
      simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)

@[simp]
lemma BForm_apply (p m : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 * j ≤ m) (x : Fin m → ZMod p) :
    BForm p m j hj x = ∑ i : Fin j, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ := rfl

noncomputable def singleSqForm (p m : ℕ) [Fact p.Prime] (k : Fin m) (μ : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar
    (fun x => μ * (x k) ^ 2)
    (fun a x => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x x' y => by simp only [QuadraticMap.polar, Pi.add_apply]; ring)
    (fun a x y => by simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma singleSqForm_apply (p m : ℕ) [Fact p.Prime] (k : Fin m) (μ : ZMod p) (x : Fin m → ZMod p) :
    singleSqForm p m k μ x = μ * (x k) ^ 2 := rfl

noncomputable def typeIForm (p m r : ℕ) [Fact p.Prime] (hr : Even r) (hrm : r ≤ m) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  BForm p m (r / 2) (by obtain ⟨k, rfl⟩ := hr; omega)

noncomputable def typeIIForm (p m r : ℕ) [Fact p.Prime] (hr : Odd r) (hrm : r ≤ m) (μ : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  BForm p m ((r - 1) / 2) (by obtain ⟨k, rfl⟩ := hr; omega) +
    singleSqForm p m ⟨m - 1, by obtain ⟨k, rfl⟩ := hr; omega⟩ μ

noncomputable def typeIIIForm (p m r : ℕ) [Fact p.Prime] (hr : Even r) (hr2 : 2 ≤ r)
    (hrm : r ≤ m) (ς : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  BForm p m ((r - 2) / 2) (by obtain ⟨k, rfl⟩ := hr; omega) +
    singleSqForm p m ⟨r - 2, by omega⟩ 1 +
    singleSqForm p m ⟨r - 1, by omega⟩ (-ς)

def IsFullRankTypeI (p m : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) : Prop :=
  ∃ (hm : Even m), Q.Equivalent (typeIForm p m m hm le_rfl)

def IsFullRankTypeIII (p m : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) : Prop :=
  ∃ (hm : Even m) (hm2 : 2 ≤ m) (ς : ZMod p), ¬ IsSquare ς ∧
    Q.Equivalent (typeIIIForm p m m hm hm2 le_rfl ς)

noncomputable def omegaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

noncomputable def walshTransform {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (f : F → ZMod p) (lam : F) : ℂ :=
  ∑ x : F, omegaP p ^ (f x - Algebra.trace (ZMod p) F (lam * x)).val

def IsBent (p m : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (f : F → ZMod p) : Prop :=
  ∀ lam : F, ‖walshTransform f lam‖ = (p : ℝ) ^ ((m : ℝ) / 2)

noncomputable def D_Q {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (Q : F → ZMod p) : Finset F := by
  classical
  exact Finset.univ.filter (fun x : F => x ≠ 0 ∧ Q x = 0)

@[simp]
lemma mem_D_Q {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (Q : F → ZMod p) (x : F) :
    x ∈ D_Q Q ↔ x ≠ 0 ∧ Q x = 0 := by
  simp [D_Q]

noncomputable def D_Qb {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (Q : F → ZMod p) (b : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun x : F => x ≠ 0 ∧ Q x = 0 ∧ Algebra.trace (ZMod p) F (b * x) = 0)

noncomputable def N_b {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (Q : F → ZMod p) (b : F) : ℕ :=
  (D_Qb Q b).card

/-!
Stage 1 Claims (Lemmas 1-4)
-/

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (ς : ZMod p), ¬ IsSquare ς →
  ∀ (Q : QuadraticForm (ZMod p) (Fin m → ZMod p)),
  let r := quadRank Q
  have hrm : r ≤ m := by
    simpa [r, Module.finrank_fin_fun] using quadRank_le Q
  (∃ (hr : Even r), Q.Equivalent (typeIForm p m r hr hrm) ∧
    ∀ ζ : ZMod p, ((Finset.univ.filter (fun x => Q x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1)) ∨
  (∃ (hr : Odd r) (μ : ZMod p), (μ = 1 ∨ μ = ς) ∧
    Q.Equivalent (typeIIForm p m r hr hrm μ) ∧
    ∀ ζ : ZMod p, ((Finset.univ.filter (fun x => Q x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + quadraticChar (ZMod p) (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2)) ∨
  (∃ (hr : Even r) (hr2 : 2 ≤ r),
    Q.Equivalent (typeIIIForm p m r hr hr2 hrm ς) ∧
    ∀ ζ : ZMod p, ((Finset.univ.filter (fun x => Q x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) - nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1))

def claim_2 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  quadRank Q = m →
  ∀ lam : F, ‖walshTransform Q lam‖ = (p : ℝ) ^ ((m : ℝ) / 2)

def claim_3 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  IsBent p m Q →
  (Odd m → (D_Q Q).card = p ^ (m - 1) - 1) ∧
  (Even m → ∀ ε : ℤ,
    ((ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q)) →
    ((D_Q Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1)

noncomputable def nbEvenMultiset (p m : ℕ) (ε : ℤ) : Multiset ℚ :=
  Multiset.replicate 1
    ((p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1) +
  Multiset.replicate ((p - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)).toNat)
    ((p : ℚ) ^ (m - 2) - 1) +
  Multiset.replicate (((p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1).toNat)
    ((p : ℚ) ^ (m - 2) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1)

noncomputable def nbOddMultiset (p m : ℕ) : Multiset ℚ :=
  Multiset.replicate 1 ((p : ℚ) ^ (m - 1) - 1) +
  Multiset.replicate (p ^ (m - 1) - 1) ((p : ℚ) ^ ((m : ℤ) - 2) - 1) +
  Multiset.replicate ((p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) / 2)
    ((p : ℚ) ^ ((m : ℤ) - 2) + ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1) +
  Multiset.replicate ((p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) / 2)
    ((p : ℚ) ^ ((m : ℤ) - 2) - ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1)

def claim_4 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  IsBent p m Q →
  (Even m → ∀ ε : ℤ,
    ((ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q)) →
    (Finset.univ : Finset F).val.map (fun b => (N_b Q b : ℚ)) = nbEvenMultiset p m ε) ∧
  (Odd m →
    (Finset.univ : Finset F).val.map (fun b => (N_b Q b : ℚ)) = nbOddMultiset p m)

/-!
Helper lemmas for Stage 1
-/

lemma odd_prime_ge_three {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.out.two_le
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma odd_prime_ne_two {p : ℕ} [Fact p.Prime] (hodd : Odd p) : p ≠ 2 := by
  have := odd_prime_ge_three hodd
  omega

lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact odd_prime_ne_two hodd

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have h3 := odd_prime_ge_three hodd
  have := Nat.le_of_dvd (by omega) h2
  omega

noncomputable def invertibleTwoZMod {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    Invertible (2 : ZMod p) :=
  invertibleOfNonzero (two_ne_zero_zmod hodd)

lemma nuFn_sum_zero {p : ℕ} [Fact p.Prime] : ∑ a : ZMod p, nuFn p a = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : nuFn p 0 = (p : ℤ) - 1 := by simp [nuFn]
  have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p), nuFn p x = -((p : ℤ) - 1) := by
    have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), nuFn p x = (-1 : ℤ) := by
      intro x hx
      have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp [nuFn, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    omega
  rw [h0, hrest]
  ring

lemma nuFn_conv {p : ℕ} [Fact p.Prime] (ζ : ZMod p) :
    ∑ a : ZMod p, nuFn p a * nuFn p (ζ - a) = (p : ℤ) * nuFn p ζ := by
  have hrewrite : ∀ x : ZMod p, nuFn p x = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x; by_cases hx : x = 0 <;> simp [nuFn, hx]
  calc ∑ a : ZMod p, nuFn p a * nuFn p (ζ - a)
      = ∑ a : ZMod p, nuFn p a * ((if ζ - a = 0 then (p : ℤ) else 0) - 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [hrewrite (ζ - a)]
    _ = (∑ a : ZMod p, nuFn p a * (if ζ - a = 0 then (p : ℤ) else 0)) -
          ∑ a : ZMod p, nuFn p a := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ a : ZMod p, if a = ζ then nuFn p a * (p : ℤ) else 0) - 0 := by
          rw [nuFn_sum_zero]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : a = ζ
          · subst h; simp
          · have hne : ζ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            simp [h, hne]
    _ = (p : ℤ) * nuFn p ζ := by
          simp [mul_comm]

lemma eta_nuFn_conv {p : ℕ} [Fact p.Prime] (hodd : Odd p) (μ ζ : ZMod p) :
    ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * nuFn p (ζ - a) =
      (p : ℤ) * quadraticChar (ZMod p) (μ * ζ) := by
  have hrewrite : ∀ x : ZMod p, nuFn p x = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x; by_cases hx : x = 0 <;> simp [nuFn, hx]
  have hsum0 : ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) = 0 := by
    simp_rw [map_mul, ← Finset.mul_sum, quadraticChar_sum_zero (ringChar_zmod_ne_two hodd),
      mul_zero]
  calc ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * nuFn p (ζ - a)
      = ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * ((if ζ - a = 0 then (p : ℤ) else 0) - 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [hrewrite (ζ - a)]
    _ = (∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) * (if ζ - a = 0 then (p : ℤ) else 0)) -
          ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ a : ZMod p, if a = ζ then quadraticChar (ZMod p) (μ * a) * (p : ℤ) else 0) - 0 := by
          rw [hsum0]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : a = ζ
          · subst h; simp
          · have hne : ζ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            simp [h, hne]
    _ = (p : ℤ) * quadraticChar (ZMod p) (μ * ζ) := by
          simp [mul_comm]

lemma card_sq_mul_eq {p : ℕ} [Fact p.Prime] (hodd : Odd p) {μ : ZMod p} (hμ : μ ≠ 0)
    (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : ZMod p => μ * x ^ 2 = ζ)).card : ℤ) =
      1 + quadraticChar (ZMod p) (μ * ζ) := by
  have hfilt : Finset.univ.filter (fun x : ZMod p => μ * x ^ 2 = ζ) =
      {x : ZMod p | x ^ 2 = μ⁻¹ * ζ}.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · intro h; rw [← h, inv_mul_cancel_left₀ hμ]
    · intro h; rw [h, mul_inv_cancel_left₀ hμ]
  rw [hfilt, quadraticChar_card_sqrts (ringChar_zmod_ne_two hodd)]
  have hchar : quadraticChar (ZMod p) (μ⁻¹ * ζ) = quadraticChar (ZMod p) (μ * ζ) := by
    have h1 : μ⁻¹ * ζ = (μ⁻¹) ^ 2 * (μ * ζ) := by
      field_simp [hμ]
    rw [h1, map_mul, quadraticChar_sq_one' (inv_ne_zero hμ), one_mul]
  rw [hchar]
  ring

lemma card_mul_pair_eq {p : ℕ} [Fact p.Prime] (ζ : ZMod p) :
    ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = ζ)).card : ℤ) =
      (p : ℤ) + nuFn p ζ := by
  by_cases hζ : ζ = 0
  · subst hζ
    have hfilt : Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = 0) =
        (Finset.univ.image (fun y : ZMod p => ((0 : ZMod p), y))) ∪
        (Finset.univ.image (fun x : ZMod p => (x, (0 : ZMod p)))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, mul_eq_zero, Prod.mk.injEq]
      constructor
      · rintro (rfl | rfl)
        · left; exact ⟨y, rfl, rfl⟩
        · right; exact ⟨x, rfl, rfl⟩
      · rintro (⟨y', rfl, rfl⟩ | ⟨x', rfl, rfl⟩)
        · left; rfl
        · right; rfl
    rw [hfilt, Finset.card_union]
    have h1 : (Finset.univ.image (fun y : ZMod p => ((0 : ZMod p), y))).card = p := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ,
        ZMod.card]
    have h2 : (Finset.univ.image (fun x : ZMod p => (x, (0 : ZMod p)))).card = p := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ,
        ZMod.card]
    have hinter : (Finset.univ.image (fun y : ZMod p => ((0 : ZMod p), y)) ∩
        Finset.univ.image (fun x : ZMod p => (x, (0 : ZMod p)))) = {((0 : ZMod p), (0 : ZMod p))} := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [h1, h2, hinter, Finset.card_singleton]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    simp only [nuFn, ↓reduceIte]
    omega
  · have hbij : Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = ζ) =
        (Finset.univ.filter (fun x : ZMod p => x ≠ 0)).image (fun x => (x, x⁻¹ * ζ)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        have hx : x ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact hζ h.symm
        refine ⟨x, hx, Prod.ext rfl ?_⟩
        rw [← h, inv_mul_cancel_left₀ hx]
      · rintro ⟨x', hx', hxy⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact mul_inv_cancel_left₀ hx' ζ
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hcard : (Finset.univ.filter (fun x : ZMod p => x ≠ 0)).card = p - 1 := by
      have : Finset.univ.filter (fun x : ZMod p => x ≠ 0) = Finset.univ \ {(0 : ZMod p)} := by
        ext x; simp
      rw [this, Finset.card_sdiff]
      simp [ZMod.card]
    rw [hcard]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    simp only [nuFn, hζ, ↓reduceIte]
    omega

lemma exists_rep_two_squares {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod p) :
    ∃ x y : ZMod p, a * x ^ 2 + b * y ^ 2 = c := by
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => a * x ^ 2)
  let S₂ : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => c - b * y ^ 2)
  have hcard_sq : ∀ (d : ZMod p), d ≠ 0 → ∀ (shift : ZMod p),
      p + 1 ≤ 2 * (Finset.univ.image (fun x : ZMod p => shift + d * x ^ 2)).card := by
    intro d hd shift
    let f : ZMod p → ZMod p := fun x => shift + d * x ^ 2
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ.image f) (fun x hx => Finset.mem_image_of_mem f hx)
    rw [Finset.card_univ, ZMod.card] at hsum
    have h0mem : shift ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
    have hfib0 : (Finset.univ.filter (fun x : ZMod p => f x = shift)).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod p => f x = shift) = {0} := by
        ext x
        simp [f, hd]
      rw [this, Finset.card_singleton]
    have hfible : ∀ t ∈ Finset.univ.image f, (Finset.univ.filter (fun x : ZMod p => f x = t)).card ≤ 2 := by
      intro t _
      have hsub : Finset.univ.filter (fun x : ZMod p => f x = t) =
          Finset.univ.filter (fun x : ZMod p => d * x ^ 2 = t - shift) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      rw [hsub]
      have hcard := card_sq_mul_eq hodd hd (t - shift)
      have hle : quadraticChar (ZMod p) (d * (t - shift)) ≤ 1 := by
        by_cases hz : d * (t - shift) = 0
        · rw [hz, quadraticChar_zero]; omega
        · rcases quadraticChar_dichotomy hz with h | h <;> omega
      omega
    rw [← Finset.add_sum_erase _ _ h0mem, hfib0] at hsum
    have hsum_le : ∑ t ∈ (Finset.univ.image f).erase shift,
        (Finset.univ.filter (fun x : ZMod p => f x = t)).card ≤
        2 * ((Finset.univ.image f).erase shift).card := by
      calc ∑ t ∈ (Finset.univ.image f).erase shift,
            (Finset.univ.filter (fun x : ZMod p => f x = t)).card
          ≤ ∑ _t ∈ (Finset.univ.image f).erase shift, 2 :=
            Finset.sum_le_sum fun t ht => hfible t (Finset.mem_of_mem_erase ht)
        _ = 2 * ((Finset.univ.image f).erase shift).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdiff : ((Finset.univ.image f).erase shift).card + 1 = (Finset.univ.image f).card := by
      rw [Finset.card_erase_of_mem h0mem]
      have : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.mpr ⟨shift, h0mem⟩
      omega
    have hsum' : p = 1 + ∑ t ∈ (Finset.univ.image f).erase shift,
        (Finset.univ.filter (fun x : ZMod p => f x = t)).card := hsum
    change p + 1 ≤ 2 * (Finset.univ.image f).card
    omega
  have hS1 : p + 1 ≤ 2 * S₁.card := by
    have h := hcard_sq a ha 0
    simpa [S₁] using h
  have hS2 : p + 1 ≤ 2 * S₂.card := by
    have h := hcard_sq (-b) (neg_ne_zero.mpr hb) c
    have heq : Finset.univ.image (fun x : ZMod p => c + -b * x ^ 2) = S₂ := by
      ext t; simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, by ring⟩
    rwa [heq] at h
  have hgt : Fintype.card (ZMod p) < S₁.card + S₂.card := by
    rw [ZMod.card]; omega
  have hnotdisj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨t, ht1, ht2⟩
  rcases Finset.mem_image.mp ht1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp ht2 with ⟨y, _, hy⟩
  refine ⟨x, y, ?_⟩
  linear_combination -hy

lemma card_norm_pair_eq {p : ℕ} [Fact p.Prime] (hodd : Odd p) {ς : ZMod p}
    (hς : ¬ IsSquare ς) (ζ : ZMod p) :
    ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = ζ)).card : ℤ) =
      (p : ℤ) - nuFn p ζ := by
  have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
  let S : ZMod p → Finset (ZMod p × ZMod p) :=
    fun a => Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = a)
  have hS0 : (S 0).card = 1 := by
    have : S 0 = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hy : y = 0
        · subst hy; simp at h; exact ⟨h, rfl⟩
        · exfalso; apply hς
          refine ⟨x * y⁻¹, ?_⟩
          have h1 : x ^ 2 = ς * y ^ 2 := sub_eq_zero.mp h
          have : (x * y⁻¹) * (x * y⁻¹) = x ^ 2 * (y ^ 2)⁻¹ := by ring
          rw [this, h1]
          field_simp [hy]
      · rintro ⟨rfl, rfl⟩; ring
    rw [this, Finset.card_singleton]
  have hSa : ∀ a : ZMod p, a ≠ 0 → (S a).card = (S 1).card := by
    intro a ha
    obtain ⟨x0, y0, hxy0⟩ := exists_rep_two_squares hodd one_ne_zero (neg_ne_zero.mpr hς0) a
    have hnorm0 : x0 ^ 2 - ς * y0 ^ 2 = a := by linear_combination hxy0
    symm
    refine Finset.card_bij (fun uv _ => (x0 * uv.1 + ς * y0 * uv.2, y0 * uv.1 + x0 * uv.2))
      ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      calc (x0 * u + ς * y0 * v) ^ 2 - ς * (y0 * u + x0 * v) ^ 2
          = (x0 ^ 2 - ς * y0 ^ 2) * (u ^ 2 - ς * v ^ 2) := by ring
        _ = a * 1 := by rw [hnorm0, huv]
        _ = a := mul_one a
    · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hu : a * (u1 - u2) = 0 := by
        calc a * (u1 - u2) = (x0 ^ 2 - ς * y0 ^ 2) * (u1 - u2) := by rw [hnorm0]
          _ = x0 * ((x0 * u1 + ς * y0 * v1) - (x0 * u2 + ς * y0 * v2)) -
              ς * y0 * ((y0 * u1 + x0 * v1) - (y0 * u2 + x0 * v2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hv : a * (v1 - v2) = 0 := by
        calc a * (v1 - v2) = (x0 ^ 2 - ς * y0 ^ 2) * (v1 - v2) := by rw [hnorm0]
          _ = -y0 * ((x0 * u1 + ς * y0 * v1) - (x0 * u2 + ς * y0 * v2)) +
              x0 * ((y0 * u1 + x0 * v1) - (y0 * u2 + x0 * v2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hu' : u1 = u2 := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left ha)
      have hv' : v1 = v2 := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left ha)
      exact Prod.ext hu' hv'
    · rintro ⟨x, y⟩ hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(a⁻¹ * (x0 * x - ς * y0 * y), a⁻¹ * (-y0 * x + x0 * y)), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcalc : (x0 * x - ς * y0 * y) ^ 2 - ς * (-y0 * x + x0 * y) ^ 2 =
            (x0 ^ 2 - ς * y0 ^ 2) * (x ^ 2 - ς * y ^ 2) := by ring
        calc (a⁻¹ * (x0 * x - ς * y0 * y)) ^ 2 - ς * (a⁻¹ * (-y0 * x + x0 * y)) ^ 2
            = (a⁻¹) ^ 2 * ((x0 * x - ς * y0 * y) ^ 2 - ς * (-y0 * x + x0 * y) ^ 2) := by ring
          _ = (a⁻¹) ^ 2 * (a * a) := by rw [hcalc, hnorm0, hxy]
          _ = 1 := by field_simp [ha]
      · refine Prod.ext ?_ ?_
        · calc x0 * (a⁻¹ * (x0 * x - ς * y0 * y)) + ς * y0 * (a⁻¹ * (-y0 * x + x0 * y))
              = a⁻¹ * ((x0 ^ 2 - ς * y0 ^ 2) * x) := by ring
            _ = a⁻¹ * (a * x) := by rw [hnorm0]
            _ = x := inv_mul_cancel_left₀ ha x
        · calc y0 * (a⁻¹ * (x0 * x - ς * y0 * y)) + x0 * (a⁻¹ * (-y0 * x + x0 * y))
              = a⁻¹ * ((x0 ^ 2 - ς * y0 ^ 2) * y) := by ring
            _ = a⁻¹ * (a * y) := by rw [hnorm0]
            _ = y := inv_mul_cancel_left₀ ha y
  have hS1 : (S 1).card = p + 1 := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card] at hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hsum
    change p * p = (S 0).card + ∑ a ∈ Finset.univ.erase (0 : ZMod p), (S a).card at hsum
    rw [hS0] at hsum
    have hconst : ∑ a ∈ Finset.univ.erase (0 : ZMod p), (S a).card = (p - 1) * (S 1).card := by
      rw [Finset.sum_congr rfl (fun a ha => hSa a (Finset.mem_erase.mp ha).1), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [hconst] at hsum
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hmul : (p - 1) * (S 1).card = (p - 1) * (p + 1) := by
      zify [hp.le] at hsum ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  by_cases hζ : ζ = 0
  · subst hζ
    change ((S 0).card : ℤ) = (p : ℤ) - nuFn p 0
    rw [hS0]; simp [nuFn]
  · change ((S ζ).card : ℤ) = (p : ℤ) - nuFn p ζ
    rw [hSa ζ hζ, hS1]; simp [nuFn, hζ]

/-!
Convolution and solution counts for BForm, Type I, Type II, Type III
-/

lemma card_add_prod_eq {α β : Type*} [Fintype α] [Fintype β] {p : ℕ} [Fact p.Prime]
    (f : α → ZMod p) (g : β → ZMod p) (ζ : ZMod p) :
    ((Finset.univ.filter (fun z : α × β => f z.1 + g z.2 = ζ)).card : ℤ) =
      ∑ a : ZMod p,
        ((Finset.univ.filter (fun x : α => f x = a)).card : ℤ) *
        ((Finset.univ.filter (fun y : β => g y = ζ - a)).card : ℤ) := by
  have h1 : (Finset.univ.filter (fun z : α × β => f z.1 + g z.2 = ζ)).card =
      ∑ a : ZMod p,
        ((Finset.univ.filter (fun x : α => f x = a)).card *
         (Finset.univ.filter (fun y : β => g y = ζ - a)).card) := by
    have hdisj : (Finset.univ.filter (fun z : α × β => f z.1 + g z.2 = ζ)) =
        Finset.biUnion Finset.univ (fun a : ZMod p =>
          (Finset.univ.filter (fun x : α => f x = a)) ×ˢ
          (Finset.univ.filter (fun y : β => g y = ζ - a))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · intro h; exact ⟨f x, rfl, by linear_combination h⟩
      · rintro ⟨a, rfl, hy⟩; linear_combination hy
    rw [hdisj, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => Finset.card_product _ _
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ hx hy
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hab (hx.1.symm.trans hy.1)
  rw [h1]
  simp only [Nat.cast_sum, Nat.cast_mul]

lemma card_BForm_eq {p : ℕ} [Fact p.Prime] :
    ∀ (j m : ℕ) (hm : 0 < m) (hj : 2 * j ≤ m) (ζ : ZMod p),
    ((Finset.univ.filter (fun x : Fin m → ZMod p => BForm p m j hj x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - j - 1) := by
  intro j
  induction j with
  | zero =>
    intro m hm hj ζ
    have h0 : ∀ x : Fin m → ZMod p, BForm p m 0 hj x = 0 := fun x => by simp
    simp_rw [h0]
    by_cases hζ : ζ = 0
    · subst hζ
      simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, nuFn, Nat.sub_zero]
      have hpow : (p : ℤ) ^ m = (p : ℤ) ^ (m - 1) * (p : ℤ) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      push_cast
      rw [hpow]
      ring
    · have hne : (0 : ZMod p) ≠ ζ := Ne.symm hζ
      simp only [hne, Finset.filter_false, Finset.card_empty, Nat.cast_zero, nuFn, hζ, ↓reduceIte,
        Nat.sub_zero]
      ring
  | succ j ih =>
    intro m hm hj ζ
    cases j with
    | zero =>
      -- j + 1 = 1: BForm p m 1 is x 0 * x 1, with m - 2 free coordinates
      let e : (Fin m → ZMod p) ≃ (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) :=
        { toFun := fun x => ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun k => x ⟨k.1 + 2, by omega⟩)
          invFun := fun z i =>
            if h0 : i.1 = 0 then z.1.1
            else if h1 : i.1 = 1 then z.1.2
            else z.2 ⟨i.1 - 2, by omega⟩
          left_inv := fun x => by
            ext i
            by_cases h0 : i.1 = 0
            · simp only [h0, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
            · by_cases h1 : i.1 = 1
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          right_inv := fun ⟨⟨a, b⟩, y⟩ => by
            ext
            · simp
            · simp
            · simp }
      have hval : ∀ x : Fin m → ZMod p, BForm p m 1 hj x = (e x).1.1 * (e x).1.2 := by
        intro x
        simp [BForm_apply, e]
      have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => BForm p m 1 hj x = ζ)).card =
          (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
            z.1.1 * z.1.2 = ζ)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rwa [← hval x]
        · intro x1 _ x2 _ h; exact e.injective h
        · intro z hz
          refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [hval, e.apply_symm_apply]
          exact hz
      rw [hcard]
      have hprod : (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
            z.1.1 * z.1.2 = ζ)) =
          (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = ζ)) ×ˢ Finset.univ := by
        ext ⟨xy, y⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      push_cast
      rw [card_mul_pair_eq ζ]
      have hpow : (p : ℤ) * (p : ℤ) ^ (m - 2) = (p : ℤ) ^ (m - 1) := by
        rw [mul_comm, ← pow_succ]
        congr 1; omega
      have hexp : m - 1 - 1 = m - 2 := by omega
      rw [hexp]
      linear_combination (p : ℤ) ^ (m - 2) * 0 + hpow
    | succ j' =>
      -- j + 1 = j' + 2 >= 2, so m >= 4 and m - 2 >= 2 > 0
      have hm2 : 0 < m - 2 := by omega
      have hj2 : 2 * (j' + 1) ≤ m - 2 := by omega
      let e : (Fin m → ZMod p) ≃ (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) :=
        { toFun := fun x => ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun k => x ⟨k.1 + 2, by omega⟩)
          invFun := fun z i =>
            if h0 : i.1 = 0 then z.1.1
            else if h1 : i.1 = 1 then z.1.2
            else z.2 ⟨i.1 - 2, by omega⟩
          left_inv := fun x => by
            ext i
            by_cases h0 : i.1 = 0
            · simp only [h0, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
            · by_cases h1 : i.1 = 1
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
              · simp only [h0, h1, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          right_inv := fun ⟨⟨a, b⟩, y⟩ => by
            ext
            · simp
            · simp
            · simp }
      have hval : ∀ x : Fin m → ZMod p,
          BForm p m (j' + 2) hj x = (e x).1.1 * (e x).1.2 + BForm p (m - 2) (j' + 1) hj2 (e x).2 := by
        intro x
        simp only [BForm_apply, e, Equiv.coe_fn_mk]
        rw [Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) rfl ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ]
        have h1 : x ⟨2 * (i.1 + 1), by omega⟩ = x ⟨2 * i.1 + 2, by omega⟩ :=
          congrArg x (Fin.ext (by dsimp; omega))
        have h2 : x ⟨2 * (i.1 + 1) + 1, by omega⟩ = x ⟨2 * i.1 + 1 + 2, by omega⟩ :=
          congrArg x (Fin.ext (by dsimp; omega))
        rw [h1, h2]
      have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => BForm p m (j' + 2) hj x = ζ)).card =
          (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
            z.1.1 * z.1.2 + BForm p (m - 2) (j' + 1) hj2 z.2 = ζ)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rwa [← hval x]
        · intro x1 _ x2 _ h; exact e.injective h
        · intro z hz
          refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [hval, e.apply_symm_apply]
          exact hz
      rw [hcard, card_add_prod_eq (fun xy : ZMod p × ZMod p => xy.1 * xy.2)
        (fun y => BForm p (m - 2) (j' + 1) hj2 y)]
      have hstep : ∀ a : ZMod p,
          ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 * xy.2 = a)).card : ℤ) *
          ((Finset.univ.filter (fun y : Fin (m - 2) → ZMod p =>
            BForm p (m - 2) (j' + 1) hj2 y = ζ - a)).card : ℤ) =
          ((p : ℤ) + nuFn p a) * ((p : ℤ) ^ (m - 2 - 1) +
            nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1)) := by
        intro a
        rw [card_mul_pair_eq a, ih (m - 2) hm2 hj2 (ζ - a)]
      simp_rw [hstep]
      have hexpand : ∀ a : ZMod p,
          ((p : ℤ) + nuFn p a) *
            ((p : ℤ) ^ (m - 2 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1)) =
          (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) +
          ((p : ℤ) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1)) * nuFn p (ζ - a) +
          (p : ℤ) ^ (m - 2 - 1) * nuFn p a +
          (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * (nuFn p a * nuFn p (ζ - a)) := by
        intro a; ring
      simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_shift : ∑ a : ZMod p, nuFn p (ζ - a) = 0 := by
        have := Equiv.sum_comp (Equiv.subLeft ζ) (nuFn p)
        simpa [nuFn_sum_zero] using this
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_shift,
        nuFn_sum_zero, nuFn_conv]
      have hp1 : (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) = (p : ℤ) ^ (m - 1) := by
        have h : (p : ℤ) ^ (m - 2 - 1) * (p : ℤ) * (p : ℤ) = (p : ℤ) ^ (m - 1) := by
          rw [← pow_succ, ← pow_succ]; congr 1; omega
        linarith
      have hp2 : (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * (p : ℤ) = (p : ℤ) ^ (m - (j' + 2) - 1) := by
        rw [← pow_succ]; congr 1; omega
      calc (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) +
            (p : ℤ) * (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * 0 +
            (p : ℤ) ^ (m - 2 - 1) * 0 +
            (p : ℤ) ^ (m - 2 - (j' + 1) - 1) * ((p : ℤ) * nuFn p ζ)
          = (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) +
            nuFn p ζ * ((p : ℤ) ^ (m - 2 - (j' + 1) - 1) * (p : ℤ)) := by ring
        _ = (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - (j' + 2) - 1) := by rw [hp1, hp2]

lemma card_typeIForm_eq {p m r : ℕ} [Fact p.Prime] (hm : 0 < m) (hr : Even r) (hrm : r ≤ m)
    (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : Fin m → ZMod p => typeIForm p m r hr hrm x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1) :=
  card_BForm_eq (r / 2) m hm (by obtain ⟨k, rfl⟩ := hr; omega) ζ

lemma card_typeIIForm_eq {p m r : ℕ} [Fact p.Prime] (hodd : Odd p) (hm : 0 < m)
    (hr : Odd r) (hrm : r ≤ m) {μ : ZMod p} (hμ : μ ≠ 0) (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : Fin m → ZMod p => typeIIForm p m r hr hrm μ x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + quadraticChar (ZMod p) (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2) := by
  by_cases hr1 : r = 1
  · subst hr1
    let e : (Fin m → ZMod p) ≃ ZMod p × (Fin (m - 1) → ZMod p) :=
      { toFun := fun x => (x ⟨m - 1, by omega⟩, fun k => x ⟨k.1, by omega⟩)
        invFun := fun z i => if h : i.1 = m - 1 then z.1 else z.2 ⟨i.1, by omega⟩
        left_inv := fun x => by
          ext i
          by_cases h : i.1 = m - 1
          · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          · simp only [h, ↓reduceDIte]
        right_inv := fun ⟨a, y⟩ => by
          ext
          · simp
          · rename_i k
            simp [Nat.ne_of_lt k.2] }
    have hval : ∀ x : Fin m → ZMod p, typeIIForm p m 1 hr hrm μ x = μ * (e x).1 ^ 2 := by
      intro x
      simp [typeIIForm, e]
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => typeIIForm p m 1 hr hrm μ x = ζ)).card =
        (Finset.univ.filter (fun z : ZMod p × (Fin (m - 1) → ZMod p) => μ * z.1 ^ 2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard]
    have hprod : (Finset.univ.filter (fun z : ZMod p × (Fin (m - 1) → ZMod p) => μ * z.1 ^ 2 = ζ)) =
        (Finset.univ.filter (fun a : ZMod p => μ * a ^ 2 = ζ)) ×ˢ Finset.univ := by
      ext ⟨a, y⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [card_sq_mul_eq hodd hμ ζ]
    ring
  · have hr3 : 3 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
    have hm1 : 0 < m - 1 := by omega
    have hj : 2 * ((r - 1) / 2) ≤ m - 1 := by obtain ⟨k, rfl⟩ := hr; omega
    let e : (Fin m → ZMod p) ≃ ZMod p × (Fin (m - 1) → ZMod p) :=
      { toFun := fun x => (x ⟨m - 1, by omega⟩, fun k => x ⟨k.1, by omega⟩)
        invFun := fun z i => if h : i.1 = m - 1 then z.1 else z.2 ⟨i.1, by omega⟩
        left_inv := fun x => by
          ext i
          by_cases h : i.1 = m - 1
          · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
          · simp only [h, ↓reduceDIte]
        right_inv := fun ⟨a, y⟩ => by
          ext
          · simp
          · rename_i k
            simp [Nat.ne_of_lt k.2] }
    have hval : ∀ x : Fin m → ZMod p,
        typeIIForm p m r hr hrm μ x =
          μ * (e x).1 ^ 2 + BForm p (m - 1) ((r - 1) / 2) hj (e x).2 := by
      intro x
      simp only [typeIIForm, QuadraticMap.add_apply, BForm_apply, singleSqForm_apply, e,
        Equiv.coe_fn_mk, add_comm]
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p => typeIIForm p m r hr hrm μ x = ζ)).card =
        (Finset.univ.filter (fun z : ZMod p × (Fin (m - 1) → ZMod p) =>
          μ * z.1 ^ 2 + BForm p (m - 1) ((r - 1) / 2) hj z.2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard, card_add_prod_eq (fun t : ZMod p => μ * t ^ 2)
      (fun y => BForm p (m - 1) ((r - 1) / 2) hj y)]
    have hstep : ∀ a : ZMod p,
        ((Finset.univ.filter (fun t : ZMod p => μ * t ^ 2 = a)).card : ℤ) *
        ((Finset.univ.filter (fun y : Fin (m - 1) → ZMod p =>
          BForm p (m - 1) ((r - 1) / 2) hj y = ζ - a)).card : ℤ) =
        (1 + quadraticChar (ZMod p) (μ * a)) *
          ((p : ℤ) ^ (m - 1 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1)) := by
      intro a
      rw [card_sq_mul_eq hodd hμ a, card_BForm_eq ((r - 1) / 2) (m - 1) hm1 hj (ζ - a)]
    simp_rw [hstep]
    have hexpand : ∀ a : ZMod p,
        (1 + quadraticChar (ZMod p) (μ * a)) *
          ((p : ℤ) ^ (m - 1 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1)) =
        (p : ℤ) ^ (m - 1 - 1) +
        (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * nuFn p (ζ - a) +
        (p : ℤ) ^ (m - 1 - 1) * quadraticChar (ZMod p) (μ * a) +
        (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * (quadraticChar (ZMod p) (μ * a) * nuFn p (ζ - a)) := by
      intro a; ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_shift : ∑ a : ZMod p, nuFn p (ζ - a) = 0 := by
      have := Equiv.sum_comp (Equiv.subLeft ζ) (nuFn p)
      simpa [nuFn_sum_zero] using this
    have hsum_eta : ∑ a : ZMod p, quadraticChar (ZMod p) (μ * a) = 0 := by
      simp_rw [map_mul, ← Finset.mul_sum, quadraticChar_sum_zero (ringChar_zmod_ne_two hodd), mul_zero]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_shift, hsum_eta,
      eta_nuFn_conv hodd μ ζ]
    have hp1 : (p : ℤ) * (p : ℤ) ^ (m - 1 - 1) = (p : ℤ) ^ (m - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hp2 : (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * (p : ℤ) = (p : ℤ) ^ (m - (r + 1) / 2) := by
      rw [← pow_succ]; congr 1; obtain ⟨k, rfl⟩ := hr; omega
    calc (p : ℤ) * (p : ℤ) ^ (m - 1 - 1) +
          (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * 0 +
          (p : ℤ) ^ (m - 1 - 1) * 0 +
          (p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * ((p : ℤ) * quadraticChar (ZMod p) (μ * ζ))
        = (p : ℤ) * (p : ℤ) ^ (m - 1 - 1) +
          quadraticChar (ZMod p) (μ * ζ) * ((p : ℤ) ^ (m - 1 - (r - 1) / 2 - 1) * (p : ℤ)) := by ring
      _ = (p : ℤ) ^ (m - 1) + quadraticChar (ZMod p) (μ * ζ) * (p : ℤ) ^ (m - (r + 1) / 2) := by
          rw [hp1, hp2]

lemma card_typeIIIForm_eq {p m r : ℕ} [Fact p.Prime] (hodd : Odd p) (hm : 0 < m)
    (hr : Even r) (hr2 : 2 ≤ r) (hrm : r ≤ m) {ς : ZMod p} (hς : ¬ IsSquare ς) (ζ : ZMod p) :
    ((Finset.univ.filter (fun x : Fin m → ZMod p => typeIIIForm p m r hr hr2 hrm ς x = ζ)).card : ℤ) =
      (p : ℤ) ^ (m - 1) - nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1) := by
  let e : (Fin m → ZMod p) ≃ (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) :=
    { toFun := fun x =>
        ((x ⟨r - 2, by omega⟩, x ⟨r - 1, by omega⟩),
         fun k => if hk : k.1 < r - 2 then x ⟨k.1, by omega⟩ else x ⟨k.1 + 2, by omega⟩)
      invFun := fun z i =>
        if h1 : i.1 = r - 2 then z.1.1
        else if h2 : i.1 = r - 1 then z.1.2
        else if h3 : i.1 < r - 2 then z.2 ⟨i.1, by omega⟩
        else z.2 ⟨i.1 - 2, by omega⟩
      left_inv := fun x => by
        ext i
        by_cases h1 : i.1 = r - 2
        · simp only [dif_pos h1]; exact congrArg x (Fin.ext (by dsimp; omega))
        · by_cases h2 : i.1 = r - 1
          · simp only [dif_neg h1, dif_pos h2]; exact congrArg x (Fin.ext (by dsimp; omega))
          · by_cases h3 : i.1 < r - 2
            · simp only [dif_neg h1, dif_neg h2, dif_pos h3]
            · simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg (show ¬ i.1 - 2 < r - 2 by omega)]
              exact congrArg x (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨a, b⟩, y⟩ => by
        ext
        · simp
        · simp [show r - 1 ≠ r - 2 by omega]
        · rename_i k
          by_cases hk : k.1 < r - 2
          · simp [hk, Nat.ne_of_lt hk, Nat.ne_of_lt (by omega : k.1 < r - 1)]
          · simp [hk, show k.1 + 2 ≠ r - 2 by omega, show k.1 + 2 ≠ r - 1 by omega,
              show ¬ k.1 + 2 < r - 2 by omega] }
  by_cases hreq2 : r = 2
  · subst hreq2
    have hval : ∀ x : Fin m → ZMod p,
        typeIIIForm p m 2 hr hr2 hrm ς x = (e x).1.1 ^ 2 - ς * (e x).1.2 ^ 2 := by
      intro x
      simp only [typeIIIForm, QuadraticMap.add_apply, BForm_apply, singleSqForm_apply, e,
        Equiv.coe_fn_mk]
      simp [sub_eq_add_neg]
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p =>
          typeIIIForm p m 2 hr hr2 hrm ς x = ζ)).card =
        (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
          z.1.1 ^ 2 - ς * z.1.2 ^ 2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard]
    have hprod : (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
          z.1.1 ^ 2 - ς * z.1.2 ^ 2 = ζ)) =
        (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = ζ)) ×ˢ Finset.univ := by
      ext ⟨xy, y⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [card_norm_pair_eq hodd hς ζ]
    have hp1 : (p : ℤ) * (p : ℤ) ^ (m - 2) = (p : ℤ) ^ (m - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hexp : m - 2 / 2 - 1 = m - 2 := by omega
    rw [hexp]
    linear_combination hp1
  · have hr4 : 4 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
    have hm2 : 0 < m - 2 := by omega
    have hj : 2 * ((r - 2) / 2) ≤ m - 2 := by obtain ⟨k, rfl⟩ := hr; omega
    have hval : ∀ x : Fin m → ZMod p,
        typeIIIForm p m r hr hr2 hrm ς x =
          ((e x).1.1 ^ 2 - ς * (e x).1.2 ^ 2) + BForm p (m - 2) ((r - 2) / 2) hj (e x).2 := by
      intro x
      simp only [typeIIIForm, QuadraticMap.add_apply, BForm_apply, singleSqForm_apply, e,
        Equiv.coe_fn_mk]
      have hsum : ∑ i : Fin ((r - 2) / 2),
          x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ =
          ∑ i : Fin ((r - 2) / 2),
            (if hk : 2 * i.1 < r - 2 then x ⟨2 * i.1, by omega⟩ else x ⟨2 * i.1 + 2, by omega⟩) *
            (if hk : 2 * i.1 + 1 < r - 2 then x ⟨2 * i.1 + 1, by omega⟩ else x ⟨2 * i.1 + 1 + 2, by omega⟩) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : 2 * i.1 < r - 2 := by obtain ⟨k, rfl⟩ := hr; omega
        have h2 : 2 * i.1 + 1 < r - 2 := by obtain ⟨k, rfl⟩ := hr; omega
        simp [h1, h2]
      rw [hsum]
      ring
    have hcard : (Finset.univ.filter (fun x : Fin m → ZMod p =>
          typeIIIForm p m r hr hr2 hrm ς x = ζ)).card =
        (Finset.univ.filter (fun z : (ZMod p × ZMod p) × (Fin (m - 2) → ZMod p) =>
          (z.1.1 ^ 2 - ς * z.1.2 ^ 2) + BForm p (m - 2) ((r - 2) / 2) hj z.2 = ζ)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rwa [← hval x]
      · intro x1 _ x2 _ h; exact e.injective h
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hval, e.apply_symm_apply]; exact hz
    rw [hcard, card_add_prod_eq (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2)
      (fun y => BForm p (m - 2) ((r - 2) / 2) hj y)]
    have hstep : ∀ a : ZMod p,
        ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 - ς * xy.2 ^ 2 = a)).card : ℤ) *
        ((Finset.univ.filter (fun y : Fin (m - 2) → ZMod p =>
          BForm p (m - 2) ((r - 2) / 2) hj y = ζ - a)).card : ℤ) =
        ((p : ℤ) - nuFn p a) * ((p : ℤ) ^ (m - 2 - 1) +
          nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1)) := by
      intro a
      rw [card_norm_pair_eq hodd hς a, card_BForm_eq ((r - 2) / 2) (m - 2) hm2 hj (ζ - a)]
    simp_rw [hstep]
    have hexpand : ∀ a : ZMod p,
        ((p : ℤ) - nuFn p a) *
          ((p : ℤ) ^ (m - 2 - 1) + nuFn p (ζ - a) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1)) =
        (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) +
        ((p : ℤ) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1)) * nuFn p (ζ - a) -
        (p : ℤ) ^ (m - 2 - 1) * nuFn p a -
        (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * (nuFn p a * nuFn p (ζ - a)) := by
      intro a; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_shift : ∑ a : ZMod p, nuFn p (ζ - a) = 0 := by
      have := Equiv.sum_comp (Equiv.subLeft ζ) (nuFn p)
      simpa [nuFn_sum_zero] using this
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_shift,
      nuFn_sum_zero, nuFn_conv]
    have hp1 : (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) = (p : ℤ) ^ (m - 1) := by
      have h : (p : ℤ) ^ (m - 2 - 1) * (p : ℤ) * (p : ℤ) = (p : ℤ) ^ (m - 1) := by
        rw [← pow_succ, ← pow_succ]; congr 1; omega
      linarith
    have hp2 : (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * (p : ℤ) = (p : ℤ) ^ (m - r / 2 - 1) := by
      rw [← pow_succ]; congr 1; obtain ⟨k, rfl⟩ := hr; omega
    calc (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) +
          (p : ℤ) * (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * 0 -
          (p : ℤ) ^ (m - 2 - 1) * 0 -
          (p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * ((p : ℤ) * nuFn p ζ)
        = (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - 1)) -
          nuFn p ζ * ((p : ℤ) ^ (m - 2 - (r - 2) / 2 - 1) * (p : ℤ)) := by ring
      _ = (p : ℤ) ^ (m - 1) - nuFn p ζ * (p : ℤ) ^ (m - r / 2 - 1) := by rw [hp1, hp2]

/-!
Classification of quadratic forms over ZMod p (odd prime p)
-/

lemma mem_quadRadical_iff {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) (y : V) :
    y ∈ quadRadical Q ↔ ∀ x : V, QuadraticMap.polar Q x y = 0 := by
  simp only [quadRadical, LinearMap.mem_ker, LinearMap.ext_iff, QuadraticMap.polarBilin_apply_apply,
    LinearMap.zero_apply]
  constructor
  · intro h x; rw [QuadraticMap.polar_comm]; exact h x
  · intro h x; rw [QuadraticMap.polar_comm]; exact h x

lemma quad_eq_zero_of_mem_quadRadical {p : ℕ} [Fact p.Prime] (hodd : Odd p) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) {y : V}
    (hy : y ∈ quadRadical Q) : Q y = 0 := by
  have hpol : QuadraticMap.polar Q y y = 0 := (mem_quadRadical_iff Q y).mp hy y
  have h2 : (2 : ZMod p) * Q y = 0 := by
    have hq : QuadraticMap.polar Q y y = 2 * Q y := by
      rw [QuadraticMap.polar_self, two_smul, two_mul]
    rw [← hq]
    exact hpol
  exact (mul_eq_zero.mp h2).resolve_left (two_ne_zero_zmod hodd)

lemma card_filter_eq_of_isometryEquiv {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    {Q₁ : QuadraticForm (ZMod p) V} {Q₂ : QuadraticForm (ZMod p) W}
    (e : Q₁.IsometryEquiv Q₂) (ζ : ZMod p) :
    (Finset.univ.filter (fun x : V => Q₁ x = ζ)).card =
      (Finset.univ.filter (fun y : W => Q₂ y = ζ)).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [e.map_app, hx]
  · intro x1 _ x2 _ h; exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← e.map_app, e.apply_symm_apply, hy]

lemma card_filter_eq_of_equivalent {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    {Q₁ : QuadraticForm (ZMod p) V} {Q₂ : QuadraticForm (ZMod p) W}
    (h : Q₁.Equivalent Q₂) (ζ : ZMod p) :
    (Finset.univ.filter (fun x : V => Q₁ x = ζ)).card =
      (Finset.univ.filter (fun y : W => Q₂ y = ζ)).card := by
  obtain ⟨e⟩ := h
  exact card_filter_eq_of_isometryEquiv e ζ

lemma separatingLeft_associated_of_radical_bot {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥) :
    letI : Invertible (2 : ZMod p) := invertibleTwoZMod hodd
    (QuadraticMap.associated (R := ZMod p) Q).SeparatingLeft := by
  letI : Invertible (2 : ZMod p) := invertibleTwoZMod hodd
  intro x hx
  have hmem : x ∈ quadRadical Q := by
    rw [mem_quadRadical_iff]
    intro y
    have h0 := hx y
    rw [QuadraticMap.associated_apply] at h0
    have h2 : (2 : ZMod p) * (⅟(2 : ZMod p) * QuadraticMap.polar Q x y) = 0 := by
      have : (⅟(2 : ZMod p) : ZMod p) • QuadraticMap.polar Q x y = 0 := h0
      rw [smul_eq_mul] at this
      rw [this, mul_zero]
    rw [← mul_assoc, mul_invOf_self, one_mul] at h2
    rw [QuadraticMap.polar_comm]
    exact h2
  rw [hnd, Submodule.mem_bot] at hmem
  exact hmem

lemma quad_add {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) (x y : V) :
    Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y := by
  unfold QuadraticMap.polar
  ring

/-- Hyperbolic splitting: given isotropic v and u' with polar Q v u' = 1, split V = (Fin 2 -> ZMod p) x W. -/
noncomputable def hyperbolicSplit {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V)
    {v u' : V} (hv : Q v = 0) (hu' : Q u' = 0) (hvu : QuadraticMap.polar Q v u' = 1) :
    let W : Submodule (ZMod p) V :=
      LinearMap.ker (QuadraticMap.polarBilin Q v) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q u')
    Q.IsometryEquiv ((BForm p 2 1 (by omega)).prod (Q.comp W.subtype)) := by
  intro W
  have huv : QuadraticMap.polar Q u' v = 1 := by rw [QuadraticMap.polar_comm]; exact hvu
  have hvv : QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, hv, smul_zero]
  have huu : QuadraticMap.polar Q u' u' = 0 := by rw [QuadraticMap.polar_self, hu', smul_zero]
  let projW : V →ₗ[ZMod p] W :=
    { toFun := fun x =>
        ⟨x - QuadraticMap.polar Q u' x • v - QuadraticMap.polar Q v x • u', by
          refine ⟨?_, ?_⟩
          · change QuadraticMap.polar Q v
              (x - QuadraticMap.polar Q u' x • v - QuadraticMap.polar Q v x • u') = 0
            have h1 := QuadraticMap.polar_sub_right Q v (x - QuadraticMap.polar Q u' x • v)
              (QuadraticMap.polar Q v x • u')
            have h2 := QuadraticMap.polar_sub_right Q v x (QuadraticMap.polar Q u' x • v)
            rw [h1, h2, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, hvv, hvu]
            change QuadraticMap.polar Q v x - QuadraticMap.polar Q u' x * 0 -
              QuadraticMap.polar Q v x * 1 = 0
            ring
          · change QuadraticMap.polar Q u'
              (x - QuadraticMap.polar Q u' x • v - QuadraticMap.polar Q v x • u') = 0
            have h1 := QuadraticMap.polar_sub_right Q u' (x - QuadraticMap.polar Q u' x • v)
              (QuadraticMap.polar Q v x • u')
            have h2 := QuadraticMap.polar_sub_right Q u' x (QuadraticMap.polar Q u' x • v)
            rw [h1, h2, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, huv, huu]
            change QuadraticMap.polar Q u' x - QuadraticMap.polar Q u' x * 1 -
              QuadraticMap.polar Q v x * 0 = 0
            ring⟩
      map_add' := fun x y => by
        ext
        simp only [Submodule.coe_add, QuadraticMap.polar_add_right, add_smul]
        abel
      map_smul' := fun a x => by
        ext
        simp only [SetLike.val_smul, RingHom.id_apply, QuadraticMap.polar_smul_right, smul_eq_mul,
          smul_sub, mul_smul] }
  let toFunLin : V →ₗ[ZMod p] (Fin 2 → ZMod p) × W :=
    { toFun := fun x => (![QuadraticMap.polar Q u' x, QuadraticMap.polar Q v x], projW x)
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> simp [QuadraticMap.polar_add_right]
        · exact projW.map_add x y
      map_smul' := fun a x => by
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> simp [QuadraticMap.polar_smul_right]
        · exact projW.map_smul a x }
  let invFunLin : (Fin 2 → ZMod p) × W →ₗ[ZMod p] V :=
    { toFun := fun z => z.1 0 • v + z.1 1 • u' + z.2.1
      map_add' := fun z1 z2 => by
        simp only [Prod.fst_add, Pi.add_apply, add_smul, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun a z => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, SetLike.val_smul,
          RingHom.id_apply, smul_add, mul_smul] }
  let linEq : V ≃ₗ[ZMod p] (Fin 2 → ZMod p) × W :=
    LinearEquiv.ofLinear toFunLin invFunLin
      (by
        apply LinearMap.ext
        rintro ⟨ab, ⟨w, hwv, hwu⟩⟩
        have hwv' : QuadraticMap.polar Q v w = 0 := by simpa [QuadraticMap.polarBilin_apply_apply] using hwv
        have hwu' : QuadraticMap.polar Q u' w = 0 := by simpa [QuadraticMap.polarBilin_apply_apply] using hwu
        refine Prod.ext ?_ ?_
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext i
          fin_cases i
          · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, huv, huu, hwu']
          · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hvv, hvu, hwv']
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin, projW,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext
          simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, huv, huu, hvv,
            hvu, hwv', hwu', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          abel)
      (by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin, projW,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        abel)
  refine ⟨linEq, fun x => ?_⟩
  have hx : x = QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u' + (projW x).1 := by
    simp [projW]
  have hpol_w : QuadraticMap.polar Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u')
      (projW x).1 = 0 := by
    have hwv : QuadraticMap.polar Q v (projW x).1 = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using (projW x).2.1
    have hwu : QuadraticMap.polar Q u' (projW x).1 = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using (projW x).2.2
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      hwv, hwu]
    simp
  have hq_ab : Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u') =
      QuadraticMap.polar Q u' x * QuadraticMap.polar Q v x := by
    rw [quad_add Q, Q.map_smul, Q.map_smul, hv, hu',
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hvu]
    simp
  calc ((BForm p 2 1 (by omega)).prod (Q.comp W.subtype)) (linEq x)
      = QuadraticMap.polar Q u' x * QuadraticMap.polar Q v x + Q (projW x).1 := by
        simp [QuadraticMap.prod_apply, BForm_apply, linEq, toFunLin]
    _ = Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u') + Q (projW x).1 +
          QuadraticMap.polar Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u')
            (projW x).1 := by rw [hq_ab, hpol_w, add_zero]
    _ = Q (QuadraticMap.polar Q u' x • v + QuadraticMap.polar Q v x • u' + (projW x).1) := by
        rw [← quad_add Q]
    _ = Q x := by rw [← hx]

lemma quadRadical_prod_bot_right {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    {Q₁ : QuadraticForm (ZMod p) V₁} {Q₂ : QuadraticForm (ZMod p) V₂}
    (hnd : quadRadical (Q₁.prod Q₂) = ⊥) :
    quadRadical Q₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have hmem : ((0 : V₁), y) ∈ quadRadical (Q₁.prod Q₂) := by
    rw [mem_quadRadical_iff]
    intro ⟨x₁, x₂⟩
    have hpol : QuadraticMap.polar (Q₁.prod Q₂) (x₁, x₂) (0, y) =
        QuadraticMap.polar Q₁ x₁ 0 + QuadraticMap.polar Q₂ x₂ y := by
      simp only [QuadraticMap.polar, Prod.mk_add_mk, QuadraticMap.prod_apply]
      ring
    rw [hpol, QuadraticMap.polar_zero_right, (mem_quadRadical_iff Q₂ y).mp hy x₂, add_zero]
  rw [hnd, Submodule.mem_bot] at hmem
  exact (Prod.mk.inj hmem).2

lemma quadRadical_eq_bot_of_isometryEquiv {p : ℕ} [Fact p.Prime] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    {Q₁ : QuadraticForm (ZMod p) V₁} {Q₂ : QuadraticForm (ZMod p) V₂}
    (e : Q₁.IsometryEquiv Q₂) (hnd : quadRadical Q₁ = ⊥) :
    quadRadical Q₂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have hmem : e.symm y ∈ quadRadical Q₁ := by
    rw [mem_quadRadical_iff]
    intro x
    have hpol : QuadraticMap.polar Q₁ x (e.symm y) = QuadraticMap.polar Q₂ (e x) y := by
      simp only [QuadraticMap.polar, ← e.map_app, map_add, e.apply_symm_apply]
    rw [hpol]
    exact (mem_quadRadical_iff Q₂ y).mp hy (e x)
  rw [hnd, Submodule.mem_bot] at hmem
  simpa using congrArg e hmem

/-- Prepend BForm p 2 1 onto typeI, typeII, or typeIII forms. -/
lemma prod_B2_typeI {p k : ℕ} [Fact p.Prime] (hk : Even k) :
    ((BForm p 2 1 (by omega)).prod (typeIForm p k k hk le_rfl)).Equivalent
      (typeIForm p (k + 2) (k + 2) (hk.add even_two) le_rfl) := by
  let lin : ((Fin 2 → ZMod p) × (Fin k → ZMod p)) ≃ₗ[ZMod p] (Fin (k + 2) → ZMod p) :=
    { toFun := fun z i =>
        if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - 2, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + 2, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + 2 < 2 by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  have hexp : (k + 2) / 2 = k / 2 + 1 := by omega
  simp only [QuadraticMap.prod_apply, typeIForm, BForm_apply, QuadraticMap.coe_mk, AddHom.coe_mk]
  have hsum : ∑ i : Fin ((k + 2) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩ =
      a 0 * a 1 + ∑ i : Fin (k / 2), b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩ := by
    have hcast : ∀ (n : ℕ) (hn : n = k / 2 + 1) (f : Fin n → ZMod p),
        ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ j : Fin (k / 2), f ⟨j.1 + 1, by omega⟩ := by
      intro n hn f; subst hn; exact Fin.sum_univ_succ f
    rw [hcast ((k + 2) / 2) hexp]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [lin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ¬ 2 * (j.1 + 1) < 2 := by omega
      have h2 : ¬ 2 * (j.1 + 1) + 1 < 2 := by omega
      simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1, dif_neg h2]
      have ha1 : b ⟨2 * (j.1 + 1) - 2, by omega⟩ = b ⟨2 * j.1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      have ha2 : b ⟨2 * (j.1 + 1) + 1 - 2, by omega⟩ = b ⟨2 * j.1 + 1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
  simpa using hsum

lemma prod_B2_typeII {p k : ℕ} [Fact p.Prime] (hk : Odd k) (μ : ZMod p) :
    ((BForm p 2 1 (by omega)).prod (typeIIForm p k k hk le_rfl μ)).Equivalent
      (typeIIForm p (k + 2) (k + 2) (by obtain ⟨t, rfl⟩ := hk; exact ⟨t + 1, by omega⟩) le_rfl μ) := by
  let lin : ((Fin 2 → ZMod p) × (Fin k → ZMod p)) ≃ₗ[ZMod p] (Fin (k + 2) → ZMod p) :=
    { toFun := fun z i =>
        if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - 2, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + 2, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + 2 < 2 by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  have hk1 : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk; omega
  have hexp : (k + 2 - 1) / 2 = (k - 1) / 2 + 1 := by omega
  simp only [QuadraticMap.prod_apply, typeIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply]
  have hsum : ∑ i : Fin ((k + 2 - 1) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩ =
      a 0 * a 1 + ∑ i : Fin ((k - 1) / 2), b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩ := by
    have hcast : ∀ (n : ℕ) (hn : n = (k - 1) / 2 + 1) (f : Fin n → ZMod p),
        ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ j : Fin ((k - 1) / 2), f ⟨j.1 + 1, by omega⟩ := by
      intro n hn f; subst hn; exact Fin.sum_univ_succ f
    rw [hcast ((k + 2 - 1) / 2) hexp]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [lin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ¬ 2 * (j.1 + 1) < 2 := by omega
      have h2 : ¬ 2 * (j.1 + 1) + 1 < 2 := by omega
      simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1, dif_neg h2]
      have ha1 : b ⟨2 * (j.1 + 1) - 2, by omega⟩ = b ⟨2 * j.1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      have ha2 : b ⟨2 * (j.1 + 1) + 1 - 2, by omega⟩ = b ⟨2 * j.1 + 1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
  have hlast : lin (a, b) ⟨k + 2 - 1, by omega⟩ = b ⟨k - 1, by omega⟩ := by
    have h1 : ¬ k + 2 - 1 < 2 := by omega
    simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1]
    exact congrArg b (Fin.ext (by dsimp; omega))
  change (∑ i : Fin ((k + 2 - 1) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩) +
      μ * (lin (a, b) ⟨k + 2 - 1, by omega⟩) ^ 2 =
      (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) +
      ((∑ i : Fin ((k - 1) / 2),
      b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩) +
      μ * (b ⟨k - 1, by omega⟩) ^ 2)
  have h1 : (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) = a 0 * a 1 := by
    simp [Fin.sum_univ_one]
  rw [h1, hsum, hlast, add_assoc]

lemma prod_B2_typeIII {p k : ℕ} [Fact p.Prime] (hk : Even k) (hk2 : 2 ≤ k) (ς : ZMod p) :
    ((BForm p 2 1 (by omega)).prod (typeIIIForm p k k hk hk2 le_rfl ς)).Equivalent
      (typeIIIForm p (k + 2) (k + 2) (hk.add even_two) (by omega) le_rfl ς) := by
  let lin : ((Fin 2 → ZMod p) × (Fin k → ZMod p)) ≃ₗ[ZMod p] (Fin (k + 2) → ZMod p) :=
    { toFun := fun z i =>
        if h : i.1 < 2 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - 2, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + 2, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + 2 < 2 by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  have hexp : (k + 2 - 2) / 2 = (k - 2) / 2 + 1 := by omega
  simp only [QuadraticMap.prod_apply, typeIIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply]
  have hsum : ∑ i : Fin ((k + 2 - 2) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩ =
      a 0 * a 1 + ∑ i : Fin ((k - 2) / 2), b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩ := by
    have hcast : ∀ (n : ℕ) (hn : n = (k - 2) / 2 + 1) (f : Fin n → ZMod p),
        ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ j : Fin ((k - 2) / 2), f ⟨j.1 + 1, by omega⟩ := by
      intro n hn f; subst hn; exact Fin.sum_univ_succ f
    rw [hcast ((k + 2 - 2) / 2) hexp]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [lin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ¬ 2 * (j.1 + 1) < 2 := by omega
      have h2 : ¬ 2 * (j.1 + 1) + 1 < 2 := by omega
      simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1, dif_neg h2]
      have ha1 : b ⟨2 * (j.1 + 1) - 2, by omega⟩ = b ⟨2 * j.1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      have ha2 : b ⟨2 * (j.1 + 1) + 1 - 2, by omega⟩ = b ⟨2 * j.1 + 1, by omega⟩ :=
        congrArg b (Fin.ext (by dsimp; omega))
      rw [ha1, ha2]
  have hpen : lin (a, b) ⟨k + 2 - 2, by omega⟩ = b ⟨k - 2, by omega⟩ := by
    have h1 : ¬ k + 2 - 2 < 2 := by omega
    simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1]
    exact congrArg b (Fin.ext (by dsimp; omega))
  have hlast : lin (a, b) ⟨k + 2 - 1, by omega⟩ = b ⟨k - 1, by omega⟩ := by
    have h1 : ¬ k + 2 - 1 < 2 := by omega
    simp only [lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h1]
    exact congrArg b (Fin.ext (by dsimp; omega))
  change ((∑ i : Fin ((k + 2 - 2) / 2),
      lin (a, b) ⟨2 * i.1, by omega⟩ * lin (a, b) ⟨2 * i.1 + 1, by omega⟩) +
      1 * (lin (a, b) ⟨k + 2 - 2, by omega⟩) ^ 2) +
      (-ς) * (lin (a, b) ⟨k + 2 - 1, by omega⟩) ^ 2 =
      (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) +
      (((∑ i : Fin ((k - 2) / 2),
      b ⟨2 * i.1, by omega⟩ * b ⟨2 * i.1 + 1, by omega⟩) +
      1 * (b ⟨k - 2, by omega⟩) ^ 2) +
      (-ς) * (b ⟨k - 1, by omega⟩) ^ 2)
  have h1 : (∑ i : Fin 1, a ⟨2 * i.1, by omega⟩ * a ⟨2 * i.1 + 1, by omega⟩) = a 0 * a 1 := by
    simp [Fin.sum_univ_one]
  rw [h1, hsum, hpen, hlast]
  ring

lemma nonsquare_div_nonsquare_isSquare {p : ℕ} [Fact p.Prime] {a ς : ZMod p}
    (ha : ¬ IsSquare a) (hς : ¬ IsSquare ς) : IsSquare (a * ς⁻¹) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
  have hca : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hcς : quadraticChar (ZMod p) ς = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hς
  have hcςinv : quadraticChar (ZMod p) ς⁻¹ = -1 := by
    have h1 : quadraticChar (ZMod p) ς * quadraticChar (ZMod p) ς⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hς0, map_one]
    rw [hcς] at h1; omega
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 (inv_ne_zero hς0)), map_mul, hca, hcςinv]
  ring

lemma equiv_weightedSumSquares_fin {p r : ℕ} [Fact p.Prime] (hodd : Odd p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hr_dim : Module.finrank (ZMod p) V = r)
    (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥) :
    ∃ w' : Fin r → (ZMod p)ˣ, Q.Equivalent (QuadraticMap.weightedSumSquares (ZMod p) w') := by
  letI : Invertible (2 : ZMod p) := invertibleTwoZMod hodd
  have hsep := separatingLeft_associated_of_radical_bot hodd Q hnd
  obtain ⟨w, ⟨ew⟩⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hsep
  let efin : (Fin (Module.finrank (ZMod p) V) → ZMod p) ≃ₗ[ZMod p] (Fin r → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr hr_dim.symm)
  let w' : Fin r → (ZMod p)ˣ := fun i => w (finCongr hr_dim.symm i)
  refine ⟨w', ⟨ew.trans ⟨efin, fun x => ?_⟩⟩⟩
  simp only [QuadraticMap.weightedSumSquares_apply, efin, LinearEquiv.funCongrLeft_apply,
    w', Units.smul_def, smul_eq_mul]
  exact Equiv.sum_comp (finCongr hr_dim.symm) (fun i => (w i : ZMod p) * (x i * x i))

/-- Classification of nondegenerate quadratic forms over ZMod p by strong induction on dimension r. -/
lemma classify_nondegenerate {p : ℕ} [Fact p.Prime] (hodd : Odd p) {ς : ZMod p}
    (hς : ¬ IsSquare ς) :
    ∀ (r : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
      (hr_dim : Module.finrank (ZMod p) V = r)
      (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥),
      (∃ hr : Even r, Q.Equivalent (typeIForm p r r hr le_rfl)) ∨
      (∃ (hr : Odd r) (μ : ZMod p), (μ = 1 ∨ μ = ς) ∧
        Q.Equivalent (typeIIForm p r r hr le_rfl μ)) ∨
      (∃ (hr : Even r) (hr2 : 2 ≤ r), Q.Equivalent (typeIIIForm p r r hr hr2 le_rfl ς)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro V _ _ _ hr_dim Q hnd
    have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
    rcases r with _ | _ | _ | k
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      left
      refine ⟨Even.zero, ?_⟩
      obtain ⟨e0⟩ := hQw'
      refine ⟨e0.trans ⟨LinearEquiv.refl (ZMod p) (Fin 0 → ZMod p), fun x => ?_⟩⟩
      simp [typeIForm, BForm_apply, QuadraticMap.weightedSumSquares_apply]
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      right; left
      have ha0 : (w' 0 : ZMod p) ≠ 0 := (w' 0).ne_zero
      by_cases hsq : IsSquare (w' 0 : ZMod p)
      · rcases hsq with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha0] at hc
        refine ⟨odd_one, 1, Or.inl rfl, ?_⟩
        obtain ⟨e1⟩ := hQw'
        let lin : (Fin 1 → ZMod p) ≃ₗ[ZMod p] (Fin 1 → ZMod p) :=
          LinearEquiv.smulOfNeZero (ZMod p) _ c hc0
        refine ⟨e1.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIIForm, BForm_apply, singleSqForm_apply,
          QuadraticMap.weightedSumSquares_apply, lin, Units.smul_def, hc]
        ring
      · have hdiv := nonsquare_div_nonsquare_isSquare hsq hς
        rcases hdiv with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha0, hς0] at hc
        have hw0 : (w' 0 : ZMod p) = ς * (c * c) := by
          calc (w' 0 : ZMod p) = ς * ((w' 0 : ZMod p) * ς⁻¹) := by field_simp [hς0]
            _ = ς * (c * c) := by rw [hc]
        refine ⟨odd_one, ς, Or.inr rfl, ?_⟩
        obtain ⟨e1⟩ := hQw'
        let lin : (Fin 1 → ZMod p) ≃ₗ[ZMod p] (Fin 1 → ZMod p) :=
          LinearEquiv.smulOfNeZero (ZMod p) _ c hc0
        refine ⟨e1.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIIForm, BForm_apply, singleSqForm_apply,
          QuadraticMap.weightedSumSquares_apply, lin, Units.smul_def, hw0]
        ring
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      let a : ZMod p := w' 0
      let b : ZMod p := w' 1
      have ha : a ≠ 0 := (w' 0).ne_zero
      have hb : b ≠ 0 := (w' 1).ne_zero
      have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hodd
      by_cases hsq : IsSquare (-a * b)
      · left
        refine ⟨even_two, ?_⟩
        have hba : IsSquare (-b * a⁻¹) := by
          have : -b * a⁻¹ = (-a * b) * (a⁻¹ * a⁻¹) := by field_simp [ha]
          rw [this]
          exact hsq.mul ⟨a⁻¹, rfl⟩
        rcases hba with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha, hb] at hc
        have hbeq : b = -a * (c * c) := by
          have h1 : -b = a * (c * c) := by
            calc -b = a * (-b * a⁻¹) := by field_simp [ha]
              _ = a * (c * c) := by rw [hc]
          linear_combination -h1
        let toF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun x => ![a * (x 0 - c * x 1), x 0 + c * x 1]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let invF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun y =>
              ![(2 : ZMod p)⁻¹ * (a⁻¹ * y 0 + y 1), (2 * c)⁻¹ * (y 1 - a⁻¹ * y 0)]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let lin : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
          LinearEquiv.ofLinear toF invF
            (by
              apply LinearMap.ext; intro y; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring)
            (by
              apply LinearMap.ext; intro x; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring
              · simp [toF, invF]; field_simp [h2ne, ha, hc0]; ring)
        obtain ⟨e2⟩ := hQw'
        refine ⟨e2.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIForm, BForm_apply, QuadraticMap.weightedSumSquares_apply, lin, toF,
          Fin.sum_univ_two, Units.smul_def]
        change a * (x 0 - c * x 1) * (x 0 + c * x 1) = a * (x 0 * x 0) + b * (x 1 * x 1)
        rw [hbeq]; ring
      · right; right
        refine ⟨even_two, le_rfl, ?_⟩
        have hba_nsq : ¬ IsSquare (-b * a⁻¹) := by
          intro h1
          apply hsq
          have : -a * b = (-b * a⁻¹) * (a * a) := by field_simp [ha]
          rw [this]
          exact h1.mul ⟨a, rfl⟩
        obtain ⟨c, hc⟩ := nonsquare_div_nonsquare_isSquare hba_nsq hς
        have hc0 : c ≠ 0 := by rintro rfl; simp [ha, hb, hς0] at hc
        have hbeq : b = -a * ς * (c * c) := by
          have h1 : -b = a * ς * (c * c) := by
            calc -b = a * ς * (-b * a⁻¹ * ς⁻¹) := by field_simp [ha, hς0]
              _ = a * ς * (c * c) := by rw [hc]
          linear_combination -h1
        obtain ⟨u, v, huv⟩ := exists_rep_two_squares hodd one_ne_zero (neg_ne_zero.mpr hς0) a
        have hnorm : u ^ 2 - ς * v ^ 2 = a := by linear_combination huv
        let toF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun x => ![u * x 0 + ς * v * (c * x 1), v * x 0 + u * (c * x 1)]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let invF : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
          { toFun := fun y =>
              ![a⁻¹ * (u * y 0 - ς * v * y 1), (a * c)⁻¹ * (-v * y 0 + u * y 1)]
            map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
        let lin : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
          LinearEquiv.ofLinear toF invF
            (by
              apply LinearMap.ext; intro y; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [ha, hc0]; linear_combination y 0 * hnorm
              · simp [toF, invF]; field_simp [ha, hc0]; linear_combination y 1 * hnorm)
            (by
              apply LinearMap.ext; intro x; ext i
              fin_cases i
              · simp [toF, invF]; field_simp [ha]; linear_combination x 0 * hnorm
              · simp [toF, invF]; field_simp [ha, hc0]; linear_combination c * x 1 * hnorm)
        obtain ⟨e2⟩ := hQw'
        refine ⟨e2.trans ⟨lin, fun x => ?_⟩⟩
        simp [typeIIIForm, BForm_apply, singleSqForm_apply,
          QuadraticMap.weightedSumSquares_apply, lin, toF, Fin.sum_univ_two, Units.smul_def]
        have hcalc : (u * x 0 + ς * v * (c * x 1)) ^ 2 - ς * (v * x 0 + u * (c * x 1)) ^ 2 =
            a * (x 0 * x 0) + b * (x 1 * x 1) := by
          rw [hbeq, ← hnorm]; ring
        linear_combination hcalc
    · obtain ⟨w', hQw'⟩ := equiv_weightedSumSquares_fin hodd hr_dim Q hnd
      -- Dimension r = k + 3 >= 3: find a nonzero isotropic vector and split off a hyperbolic plane
      obtain ⟨ew'⟩ := hQw'
      obtain ⟨x0, x1, hx01⟩ := exists_rep_two_squares hodd (w' ⟨0, by omega⟩).ne_zero
        (w' ⟨1, by omega⟩).ne_zero (-(w' ⟨2, by omega⟩ : ZMod p))
      let v0 : Fin (k + 3) → ZMod p := fun i =>
        if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then 1 else 0
      have hv0_ne : v0 ≠ 0 := by
        intro h
        have h2 := congrFun h ⟨2, by omega⟩
        simp [v0] at h2
      have hv0_iso : QuadraticMap.weightedSumSquares (ZMod p) w' v0 = 0 := by
        simp only [QuadraticMap.weightedSumSquares_apply, Units.smul_def, smul_eq_mul]
        have hsum : ∑ i : Fin (k + 3), (w' i : ZMod p) * (v0 i * v0 i) =
            (w' ⟨0, by omega⟩ : ZMod p) * (x0 * x0) +
            (w' ⟨1, by omega⟩ : ZMod p) * (x1 * x1) +
            (w' ⟨2, by omega⟩ : ZMod p) * (1 * 1) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have htail : ∑ i : Fin k, (w' i.succ.succ.succ : ZMod p) *
              (v0 i.succ.succ.succ * v0 i.succ.succ.succ) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have h0 : i.succ.succ.succ.1 ≠ 0 := by simp
            have h1 : i.succ.succ.succ.1 ≠ 1 := by simp
            have h2 : i.succ.succ.succ.1 ≠ 2 := by simp
            simp [v0, h0, h1, h2]
          rw [htail, add_zero]
          have hv00 : v0 0 = x0 := rfl
          have hv01 : v0 (Fin.succ 0) = x1 := rfl
          have hv02 : v0 (Fin.succ (Fin.succ 0)) = 1 := rfl
          rw [hv00, hv01, hv02, ← add_assoc]
          rfl
        rw [hsum]
        linear_combination hx01
      let v : V := ew'.symm v0
      have hv_ne : v ≠ 0 := by
        intro h
        apply hv0_ne
        simpa [v] using congrArg ew' h
      have hv_iso : Q v = 0 := by
        rw [← ew'.map_app]; simpa [v] using hv0_iso
      have hnotrad : v ∉ quadRadical Q := by
        rw [hnd, Submodule.mem_bot]; exact hv_ne
      rw [mem_quadRadical_iff] at hnotrad
      push Not at hnotrad
      obtain ⟨u0, hu0⟩ := hnotrad
      have hu0' : QuadraticMap.polar Q v u0 ≠ 0 := by
        rw [QuadraticMap.polar_comm]; exact hu0
      let u : V := (QuadraticMap.polar Q v u0)⁻¹ • u0
      have hvu1 : QuadraticMap.polar Q v u = 1 := by
        simp [u, QuadraticMap.polar_smul_right, inv_mul_cancel₀ hu0']
      let u' : V := u - Q u • v
      have hu'_iso : Q u' = 0 := by
        have h1 : u' = u + (-Q u) • v := by simp [u', sub_eq_add_neg]
        have hqsmul : Q ((-Q u) • v) = 0 := by rw [Q.map_smul, hv_iso, smul_zero]
        rw [h1, quad_add Q, hqsmul, add_zero, QuadraticMap.polar_smul_right,
          QuadraticMap.polar_comm Q u v, hvu1]
        simp
      have hvu' : QuadraticMap.polar Q v u' = 1 := by
        have hvv : QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, hv_iso, smul_zero]
        rw [QuadraticMap.polar_sub_right, hvu1, QuadraticMap.polar_smul_right, hvv]
        simp
      let esplit := hyperbolicSplit Q hv_iso hu'_iso hvu'
      let W : Submodule (ZMod p) V :=
        LinearMap.ker (QuadraticMap.polarBilin Q v) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q u')
      have hW_dim : Module.finrank (ZMod p) W = k + 1 := by
        have hdim_eq := LinearEquiv.finrank_eq esplit.toLinearEquiv
        rw [hr_dim, Module.finrank_prod, Module.finrank_fin_fun] at hdim_eq
        change Module.finrank (ZMod p) W = k + 1
        have : k + 3 = 2 + Module.finrank (ZMod p) W := hdim_eq
        omega
      have hW_nd : quadRadical (Q.comp W.subtype) = ⊥ :=
        quadRadical_prod_bot_right (quadRadical_eq_bot_of_isometryEquiv esplit hnd)
      rcases ih (k + 1) (by omega) W hW_dim (Q.comp W.subtype) hW_nd with
        ⟨hk_even, hW_eq⟩ | ⟨hk_odd, μ, hμ, hW_eq⟩ | ⟨hk_even, hk2, hW_eq⟩
      · left
        refine ⟨hk_even.add even_two, ?_⟩
        exact QuadraticMap.Equivalent.trans ⟨esplit⟩
          (QuadraticMap.Equivalent.trans
            (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
            (prod_B2_typeI hk_even))
      · right; left
        refine ⟨by rcases hk_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩, μ, hμ, ?_⟩
        exact QuadraticMap.Equivalent.trans ⟨esplit⟩
          (QuadraticMap.Equivalent.trans
            (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
            (prod_B2_typeII hk_odd μ))
      · right; right
        refine ⟨hk_even.add even_two, by omega, ?_⟩
        exact QuadraticMap.Equivalent.trans ⟨esplit⟩
          (QuadraticMap.Equivalent.trans
            (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
            (prod_B2_typeIII hk_even hk2 ς))

/-- Extend canonical forms from rank r to dimension m >= r by appending (m - r) dummy variables. -/
lemma extend_typeI {p m r : ℕ} [Fact p.Prime] (hr : Even r) (hrm : r ≤ m) :
    ((typeIForm p r r hr le_rfl).prod (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p))).Equivalent
      (typeIForm p m r hr hrm) := by
  let lin : ((Fin r → ZMod p) × (Fin (m - r) → ZMod p)) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun z i => if h : i.1 < r then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - r, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + r, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + r < r by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < r
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  simp only [QuadraticMap.prod_apply, typeIForm, BForm_apply, QuadraticMap.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 2 * i.1 < r := by obtain ⟨k, rfl⟩ := hr; omega
  have h2 : 2 * i.1 + 1 < r := by obtain ⟨k, rfl⟩ := hr; omega
  simp [lin, h1, h2]

lemma extend_typeII {p m r : ℕ} [Fact p.Prime] (hr : Odd r) (hrm : r ≤ m) (μ : ZMod p) :
    ((typeIIForm p r r hr le_rfl μ).prod
      (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p))).Equivalent
      (typeIIForm p m r hr hrm μ) := by
  have hr1 : 1 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
  -- Map index r - 1 to m - 1, and indices 0..r-2 to 0..r-2, and dummy indices to r-1..m-2
  let lin : ((Fin r → ZMod p) × (Fin (m - r) → ZMod p)) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun z i =>
        if h1 : i.1 < r - 1 then z.1 ⟨i.1, by omega⟩
        else if h2 : i.1 = m - 1 then z.1 ⟨r - 1, by omega⟩
        else z.2 ⟨i.1 - (r - 1), by omega⟩
      invFun := fun x =>
        (fun i => if hi : i.1 < r - 1 then x ⟨i.1, by omega⟩ else x ⟨m - 1, by omega⟩,
         fun j => x ⟨j.1 + (r - 1), by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · by_cases hi : i.1 < r - 1
          · simp [hi]
          · have hieq : i.1 = r - 1 := by omega
            have hlt : ¬ m - 1 < r - 1 := by omega
            simp only [dif_neg hi, dif_neg hlt, ↓reduceDIte]
            exact congrArg a (Fin.ext (by dsimp; omega))
        · have h1 : ¬ j.1 + (r - 1) < r - 1 := by omega
          have h2 : j.1 + (r - 1) ≠ m - 1 := by omega
          simp [h1, h2]
      right_inv := fun x => by
        ext i
        by_cases h1 : i.1 < r - 1
        · simp only [dif_pos h1]
        · by_cases h2 : i.1 = m - 1
          · simp only [dif_neg h1, dif_pos h2, dif_neg (show ¬ r - 1 < r - 1 by omega)]
            exact congrArg x (Fin.ext (by dsimp; omega))
          · simp only [dif_neg h1, dif_neg h2]
            exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  simp only [QuadraticMap.prod_apply, typeIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply, QuadraticMap.zero_apply, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 2 * i.1 < r - 1 := by obtain ⟨k, rfl⟩ := hr; omega
    have h2 : 2 * i.1 + 1 < r - 1 := by obtain ⟨k, rfl⟩ := hr; omega
    simp [lin, h1, h2]
  · have hlt : ¬ m - 1 < r - 1 := by omega
    simp [lin, hlt]

lemma extend_typeIII {p m r : ℕ} [Fact p.Prime] (hr : Even r) (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (ς : ZMod p) :
    ((typeIIIForm p r r hr hr2 le_rfl ς).prod
      (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p))).Equivalent
      (typeIIIForm p m r hr hr2 hrm ς) := by
  let lin : ((Fin r → ZMod p) × (Fin (m - r) → ZMod p)) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun z i => if h : i.1 < r then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - r, by omega⟩
      invFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨j.1 + r, by omega⟩)
      map_add' := fun z1 z2 => by ext i; dsimp; split_ifs <;> rfl
      map_smul' := fun a z => by ext i; dsimp; split_ifs <;> rfl
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [i.2]
        · simp [show ¬ j.1 + r < r by omega]
      right_inv := fun x => by
        ext i
        by_cases h : i.1 < r
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega)) }
  refine ⟨⟨lin, fun ⟨a, b⟩ => ?_⟩⟩
  simp only [QuadraticMap.prod_apply, typeIIIForm, QuadraticMap.add_apply, BForm_apply,
    singleSqForm_apply, QuadraticMap.zero_apply, add_zero]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : 2 * i.1 < r := by obtain ⟨k, rfl⟩ := hr; omega
      have h2 : 2 * i.1 + 1 < r := by obtain ⟨k, rfl⟩ := hr; omega
      simp [lin, h1, h2]
    · simp [lin, show r - 2 < r by omega]
  · simp [lin, show r - 1 < r by omega]

/-- General classification for ANY finite-dimensional quadratic form over ZMod p (odd prime p). -/
lemma classify_general {p m : ℕ} [Fact p.Prime] (hodd : Odd p) {ς : ZMod p}
    (hς : ¬ IsSquare ς) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (hm_dim : Module.finrank (ZMod p) V = m)
    (Q : QuadraticForm (ZMod p) V) :
    let r := quadRank Q
    have hrm : r ≤ m := by rw [← hm_dim]; exact quadRank_le Q
    (∃ hr : Even r, Q.Equivalent (typeIForm p m r hr hrm)) ∨
    (∃ (hr : Odd r) (μ : ZMod p), (μ = 1 ∨ μ = ς) ∧ Q.Equivalent (typeIIForm p m r hr hrm μ)) ∨
    (∃ (hr : Even r) (hr2 : 2 ≤ r), Q.Equivalent (typeIIIForm p m r hr hr2 hrm ς)) := by
  intro r hrm
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (quadRadical Q)
  let esum : (W × quadRadical Q) ≃ₗ[ZMod p] V :=
    (Submodule.prodEquivOfIsCompl W (quadRadical Q) hcompl.symm)
  have hQ_split : Q.Equivalent
      ((Q.comp W.subtype).prod (0 : QuadraticForm (ZMod p) (quadRadical Q))) := by
    refine ⟨⟨esum.symm, fun x => ?_⟩⟩
    obtain ⟨⟨w, z⟩, rfl⟩ := esum.surjective x
    change Q (esum.symm (esum (w, z))).1.1 + 0 = Q (esum (w, z))
    rw [esum.symm_apply_apply, add_zero]
    have hesum : esum (w, z) = w.1 + z.1 := rfl
    rw [hesum]
    have hqz : Q z.1 = 0 := quad_eq_zero_of_mem_quadRadical hodd Q z.2
    have hpol : QuadraticMap.polar Q w.1 z.1 = 0 := (mem_quadRadical_iff Q z.1).mp z.2 w.1
    rw [quad_add Q, hqz, hpol, add_zero, add_zero]
  have hW_dim : Module.finrank (ZMod p) W = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl.symm
    have hle : Module.finrank (ZMod p) (quadRadical Q) ≤ Module.finrank (ZMod p) V :=
      Submodule.finrank_le _
    dsimp only [r, quadRank]
    omega
  have hrad_dim : Module.finrank (ZMod p) (quadRadical Q) = m - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl.symm
    rw [hW_dim, hm_dim] at h
    omega
  have hW_nd : quadRadical (Q.comp W.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_rad : w.1 ∈ quadRadical Q := by
      rw [mem_quadRadical_iff]
      intro x
      obtain ⟨⟨w', z'⟩, rfl⟩ := esum.surjective x
      change QuadraticMap.polar Q (w'.1 + z'.1) w.1 = 0
      rw [QuadraticMap.polar_add_left]
      have h1 : QuadraticMap.polar Q w'.1 w.1 = 0 := by
        simpa [QuadraticMap.polar] using (mem_quadRadical_iff (Q.comp W.subtype) w).mp hw w'
      have h2 : QuadraticMap.polar Q z'.1 w.1 = 0 := by
        rw [QuadraticMap.polar_comm]
        exact (mem_quadRadical_iff Q z'.1).mp z'.2 w.1
      rw [h1, h2, add_zero]
    have hbot : w.1 ∈ W ⊓ quadRadical Q := ⟨w.2, hw_rad⟩
    rw [hcompl.symm.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hrad_eq : (0 : QuadraticForm (ZMod p) (quadRadical Q)).Equivalent
      (0 : QuadraticForm (ZMod p) (Fin (m - r) → ZMod p)) := by
    let eR : quadRadical Q ≃ₗ[ZMod p] (Fin (m - r) → ZMod p) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hrad_dim, Module.finrank_fin_fun])
    exact ⟨⟨eR, fun _ => rfl⟩⟩
  rcases classify_nondegenerate hodd hς r W hW_dim (Q.comp W.subtype) hW_nd with
    ⟨hr_even, hW_eq⟩ | ⟨hr_odd, μ, hμ, hW_eq⟩ | ⟨hr_even, hr2, hW_eq⟩
  · left
    exact ⟨hr_even, hQ_split.trans ((QuadraticMap.Equivalent.prod hW_eq hrad_eq).trans
      (extend_typeI hr_even hrm))⟩
  · right; left
    exact ⟨hr_odd, μ, hμ, hQ_split.trans ((QuadraticMap.Equivalent.prod hW_eq hrad_eq).trans
      (extend_typeII hr_odd hrm μ))⟩
  · right; right
    exact ⟨hr_even, hr2, hQ_split.trans ((QuadraticMap.Equivalent.prod hW_eq hrad_eq).trans
      (extend_typeIII hr_even hr2 hrm ς))⟩

theorem prove_claim_1 : claim_1 := by
  intro p m hp hodd hm ς hς Q
  have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
  have hm_dim : Module.finrank (ZMod p) (Fin m → ZMod p) = m := Module.finrank_fin_fun _
  rcases classify_general hodd hς hm_dim Q with
    ⟨hr_even, heq⟩ | ⟨hr_odd, μ, hμ, heq⟩ | ⟨hr_even, hr2, heq⟩
  · left
    refine ⟨hr_even, heq, fun ζ => ?_⟩
    rw [card_filter_eq_of_equivalent heq ζ]
    exact card_typeIForm_eq hm hr_even _ ζ
  · right; left
    have hμ0 : μ ≠ 0 := by
      rcases hμ with rfl | rfl
      · exact one_ne_zero
      · exact hς0
    refine ⟨hr_odd, μ, hμ, heq, fun ζ => ?_⟩
    rw [card_filter_eq_of_equivalent heq ζ]
    exact card_typeIIForm_eq hodd hm hr_odd _ hμ0 ζ
  · right; right
    refine ⟨hr_even, hr2, heq, fun ζ => ?_⟩
    rw [card_filter_eq_of_equivalent heq ζ]
    exact card_typeIIIForm_eq hodd hm hr_even hr2 _ hς ζ

/-!
Lemma 2: Walsh transform of full-rank quadratic forms and Bent equivalence
-/

lemma omegaP_pow_p {p : ℕ} [Fact p.Prime] : omegaP p ^ p = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [omegaP, ← Complex.exp_nat_mul]
  have h : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp0]
  rw [h, Complex.exp_two_pi_mul_I]

lemma omegaP_ne_one {p : ℕ} [Fact p.Prime] : omegaP p ≠ 1 := by
  intro h
  rw [omegaP, Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hk1 : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by
    have hmul := congrArg (fun z : ℂ => z * (p : ℂ) / (2 * Real.pi * Complex.I)) hk
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    field_simp [hp0, hpi, hI, h2] at hmul
    rw [mul_comm]; exact hmul
  have hk1' : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast hk1
  have hle : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have := Int.le_of_dvd zero_lt_one hle
  omega

lemma omegaP_pow_mod {p : ℕ} [Fact p.Prime] (n : ℕ) :
    omegaP p ^ (n % p) = omegaP p ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, omegaP_pow_p, one_pow, one_mul]

lemma omegaP_pow_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    omegaP p ^ (a + b).val = omegaP p ^ a.val * omegaP p ^ b.val := by
  rw [ZMod.val_add, omegaP_pow_mod, pow_add]

lemma star_omegaP_pow {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (omegaP p ^ a.val) = omegaP p ^ (-a).val := by
  have hnorm : Complex.normSq (omegaP p ^ a.val) = 1 := by
    rw [map_pow, omegaP]
    have hre : (2 * Real.pi * Complex.I / (p : ℂ)) = ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hmul : omegaP p ^ a.val * omegaP p ^ (-a).val = 1 := by
    rw [← omegaP_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hconj : starRingEnd ℂ (omegaP p ^ a.val) * omegaP p ^ a.val = 1 := by
    rw [mul_comm, Complex.mul_conj, hnorm]; simp
  calc starRingEnd ℂ (omegaP p ^ a.val)
      = starRingEnd ℂ (omegaP p ^ a.val) * (omegaP p ^ a.val * omegaP p ^ (-a).val) := by
        rw [hmul, mul_one]
    _ = (starRingEnd ℂ (omegaP p ^ a.val) * omegaP p ^ a.val) * omegaP p ^ (-a).val := by ring
    _ = omegaP p ^ (-a).val := by rw [hconj, one_mul]

lemma sum_omegaP_zmod {p : ℕ} [Fact p.Prime] : ∑ a : ZMod p, omegaP p ^ a.val = 0 := by
  have hshift : omegaP p * ∑ a : ZMod p, omegaP p ^ a.val = ∑ a : ZMod p, omegaP p ^ a.val := by
    rw [Finset.mul_sum]
    have h1 : ∀ a : ZMod p, omegaP p * omegaP p ^ a.val = omegaP p ^ (1 + a).val := by
      intro a
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      rw [omegaP_pow_add, ZMod.val_one, pow_one]
    simp_rw [h1]
    exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun a : ZMod p => omegaP p ^ a.val)
  have hsub : (omegaP p - 1) * ∑ a : ZMod p, omegaP p ^ a.val = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr omegaP_ne_one)

lemma sum_omegaP_linear_eq_zero {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] (L : V →ₗ[ZMod p] ZMod p) (hL : L ≠ 0) :
    ∑ x : V, omegaP p ^ (L x).val = 0 := by
  have hne : ∃ v : V, L v ≠ 0 := by
    by_contra h; push Not at h; exact hL (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hne
  have hshift : omegaP p ^ (L v).val * ∑ x : V, omegaP p ^ (L x).val =
      ∑ x : V, omegaP p ^ (L x).val := by
    rw [Finset.mul_sum]
    have h1 : ∀ x : V, omegaP p ^ (L v).val * omegaP p ^ (L x).val =
        omegaP p ^ (L (v + x)).val := by
      intro x; rw [map_add, omegaP_pow_add]
    simp_rw [h1]
    exact Equiv.sum_comp (Equiv.addLeft v) (fun x : V => omegaP p ^ (L x).val)
  have hne1 : omegaP p ^ (L v).val ≠ 1 := by
    intro h1
    have hlt : (L v).val < p := ZMod.val_lt _
    have hpos : 0 < (L v).val := Nat.pos_of_ne_zero (fun h0 => hv ((ZMod.val_eq_zero _).mp h0))
    rw [omegaP, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have heq : ((L v).val : ℂ) = (k : ℂ) * (p : ℂ) := by
      have hmul := congrArg (fun z : ℂ => z * (p : ℂ) / (2 * Real.pi * Complex.I)) hk
      field_simp [hp0, hpi, hI, h2] at hmul
      rw [mul_comm]; exact hmul
    have heq' : ((L v).val : ℤ) = k * (p : ℤ) := by exact_mod_cast heq
    have hdvd : (p : ℤ) ∣ ((L v).val : ℤ) := ⟨k, by linarith⟩
    have hle := Int.le_of_dvd (by omega) hdvd
    omega
  have hsub : (omegaP p ^ (L v).val - 1) * ∑ x : V, omegaP p ^ (L x).val = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

lemma norm_sq_walshTransform_quad {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) (lam : F) :
    ((‖walshTransform Q lam‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) *
        ∑ y ∈ Finset.univ.filter (fun y : F => y ∈ quadRadical Q),
          omegaP p ^ (-(Algebra.trace (ZMod p) F (lam * y))).val := by
  have hnormsq : ((‖walshTransform Q lam‖ ^ 2 : ℝ) : ℂ) =
      walshTransform Q lam * starRingEnd ℂ (walshTransform Q lam) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnormsq, walshTransform, map_sum, Finset.sum_mul_sum]
  have hchange : ∑ x : F, ∑ y : F,
      omegaP p ^ (Q x - Algebra.trace (ZMod p) F (lam * x)).val *
      starRingEnd ℂ (omegaP p ^ (Q y - Algebra.trace (ZMod p) F (lam * y)).val) =
      ∑ d : F, omegaP p ^ (Q d - Algebra.trace (ZMod p) F (lam * d)).val *
        ∑ y : F, omegaP p ^ (QuadraticMap.polar Q y d).val := by
    have hstep1 : ∀ y : F,
        ∑ x : F, omegaP p ^ (Q x - Algebra.trace (ZMod p) F (lam * x)).val *
          starRingEnd ℂ (omegaP p ^ (Q y - Algebra.trace (ZMod p) F (lam * y)).val) =
        ∑ d : F, omegaP p ^ (Q d - Algebra.trace (ZMod p) F (lam * d)).val *
          omegaP p ^ (QuadraticMap.polar Q y d).val := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addLeft y)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [star_omegaP_pow, ← omegaP_pow_add, ← omegaP_pow_add]
      congr 2
      have hq : Q (y + d) = Q y + Q d + QuadraticMap.polar Q y d := quad_add Q y d
      have htr : Algebra.trace (ZMod p) F (lam * (y + d)) =
          Algebra.trace (ZMod p) F (lam * y) + Algebra.trace (ZMod p) F (lam * d) := by
        rw [mul_add, map_add]
      change Q (y + d) - Algebra.trace (ZMod p) F (lam * (y + d)) +
        -(Q y - Algebra.trace (ZMod p) F (lam * y)) =
        Q d - Algebra.trace (ZMod p) F (lam * d) + QuadraticMap.polar Q y d
      rw [hq, htr]
      ring
    rw [Finset.sum_comm]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  rw [hchange]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d ∈ quadRadical Q
  · simp only [hd, ↓reduceIte]
    have hqd : Q d = 0 := quad_eq_zero_of_mem_quadRadical hodd Q hd
    have hpol0 : ∀ y : F, QuadraticMap.polar Q y d = 0 := (mem_quadRadical_iff Q d).mp hd
    simp_rw [hpol0, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hqd, zero_sub]
    ring
  · simp only [hd, ↓reduceIte]
    have hLne : QuadraticMap.polarBilin Q d ≠ 0 := by
      intro h0
      exact hd (by simpa [quadRadical] using h0)
    have hsum0 : ∑ y : F, omegaP p ^ (QuadraticMap.polar Q y d).val = 0 := by
      have hpol_comm : ∀ y : F, QuadraticMap.polar Q y d = QuadraticMap.polarBilin Q d y := by
        intro y; simp [QuadraticMap.polar_comm]
      simp_rw [hpol_comm]
      exact sum_omegaP_linear_eq_zero (QuadraticMap.polarBilin Q d) hLne
    rw [hsum0, mul_zero]

lemma finrank_eq_of_card_eq_pow {p m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) : Module.finrank (ZMod p) F = m := by
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
  rw [ZMod.card, hcard] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt h).symm

lemma isBent_iff_quadRank_eq {p m : ℕ} [Fact p.Prime] (hodd : Odd p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (Q : QuadraticForm (ZMod p) F) :
    IsBent p m Q ↔ quadRank Q = m := by
  have hdim : Module.finrank (ZMod p) F = m := finrank_eq_of_card_eq_pow hcard
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrhs_sq : ((p : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (p : ℝ) ^ m := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hp_pos.le]
    have h2 : (m : ℝ) / 2 * (2 : ℕ) = (m : ℝ) := by push_cast; ring
    rw [h2, Real.rpow_natCast]
  constructor
  · intro hbent
    have h0 := hbent 0
    have hsq := norm_sq_walshTransform_quad hodd Q 0
    rw [h0, hrhs_sq, hcard] at hsq
    have hsimp : ∑ y ∈ Finset.univ.filter (fun y : F => y ∈ quadRadical Q),
        omegaP p ^ (-(Algebra.trace (ZMod p) F (0 * y))).val =
        ((Finset.univ.filter (fun y : F => y ∈ quadRadical Q)).card : ℂ) := by
      simp
    rw [hsimp] at hsq
    have hpow_ne : ((p ^ m : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    have hcard_rad_c : ((Finset.univ.filter (fun y : F => y ∈ quadRadical Q)).card : ℂ) = 1 := by
      apply mul_left_cancel₀ hpow_ne
      rw [mul_one]
      push_cast at hsq ⊢
      exact hsq.symm
    have hcard_rad : (Finset.univ.filter (fun y : F => y ∈ quadRadical Q)).card = 1 := by
      exact_mod_cast hcard_rad_c
    have hrad_bot : quadRadical Q = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      have h0mem : (0 : F) ∈ Finset.univ.filter (fun z : F => z ∈ quadRadical Q) := by
        simp
      have hymem : y ∈ Finset.univ.filter (fun z : F => z ∈ quadRadical Q) := by
        simp [hy]
      exact Finset.card_le_one.mp hcard_rad.le y hymem 0 h0mem
    rw [quadRank, hdim, hrad_bot, finrank_bot, Nat.sub_zero]
  · intro hrank lam
    have hrad_dim : Module.finrank (ZMod p) (quadRadical Q) = 0 := by
      have hle : Module.finrank (ZMod p) (quadRadical Q) ≤ Module.finrank (ZMod p) F :=
        Submodule.finrank_le _
      dsimp only [quadRank] at hrank
      omega
    have hrad_bot : quadRadical Q = ⊥ := Submodule.finrank_eq_zero.mp hrad_dim
    have hsq := norm_sq_walshTransform_quad hodd Q lam
    have hfilt : Finset.univ.filter (fun y : F => y ∈ quadRadical Q) = {0} := by
      ext y; simp [hrad_bot]
    rw [hfilt] at hsq
    simp only [Finset.sum_singleton, mul_zero, map_zero, neg_zero, ZMod.val_zero, pow_zero,
      mul_one, hcard] at hsq
    have hsq_real : ‖walshTransform Q lam‖ ^ 2 = ((p : ℝ) ^ ((m : ℝ) / 2)) ^ 2 := by
      rw [hrhs_sq]
      exact_mod_cast hsq
    have hnn1 : 0 ≤ ‖walshTransform Q lam‖ := norm_nonneg _
    have hnn2 : 0 ≤ (p : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_nonneg hp_pos.le _
    nlinarith

theorem prove_claim_2 : claim_2 := by
  intro p m hp hodd hm F _ _ _ hcard Q hrank lam
  exact (isBent_iff_quadRank_eq hodd hcard Q).mpr hrank lam

/-!
Lemma 3: Size of D_Q
-/

lemma card_DQ_eq_card_zero_sub_one {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) :
    ((D_Q Q).card : ℤ) = ((Finset.univ.filter (fun x : F => Q x = 0)).card : ℤ) - 1 := by
  have h0 : (0 : F) ∈ Finset.univ.filter (fun x : F => Q x = 0) := by simp
  have hdiff : D_Q Q = (Finset.univ.filter (fun x : F => Q x = 0)) \ {0} := by
    ext x; simp [D_Q, and_comm]
  rw [hdiff, Finset.card_sdiff, Finset.singleton_inter_of_mem h0, Finset.card_singleton]
  have hpos : 1 ≤ (Finset.univ.filter (fun x : F => Q x = 0)).card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

theorem prove_claim_3 : claim_3 := by
  intro p m hp hodd hm F _ _ _ hcard Q hbent
  have hrank : quadRank Q = m := (isBent_iff_quadRank_eq hodd hcard Q).mp hbent
  have hdim : Module.finrank (ZMod p) F = m := finrank_eq_of_card_eq_pow hcard
  constructor
  · intro hm_odd
    obtain ⟨ς, hς⟩ := FiniteField.exists_nonsquare (ringChar_zmod_ne_two hodd)
    have hς0 : ς ≠ 0 := fun h => hς (h ▸ IsSquare.zero)
    rcases classify_general hodd hς hdim Q with
      ⟨hr_even, _⟩ | ⟨hr_odd, μ, hμ, heq⟩ | ⟨hr_even, _, _⟩
    · rw [hrank] at hr_even; exact absurd hm_odd (Nat.not_odd_iff_even.mpr hr_even)
    · have hμ0 : μ ≠ 0 := by rcases hμ with rfl | rfl; exact one_ne_zero; exact hς0
      have hcnt : ((Finset.univ.filter (fun x : F => Q x = 0)).card : ℤ) = (p : ℤ) ^ (m - 1) := by
        rw [card_filter_eq_of_equivalent heq 0, card_typeIIForm_eq hodd hm hr_odd _ hμ0 0]
        simp
      have hdq := card_DQ_eq_card_zero_sub_one Q
      rw [hcnt] at hdq
      have h1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      zify [h1]
      exact hdq
    · rw [hrank] at hr_even; exact absurd hm_odd (Nat.not_odd_iff_even.mpr hr_even)
  · intro hm_even ε hε
    rw [card_DQ_eq_card_zero_sub_one Q]
    rcases hε with ⟨rfl, ⟨hm', heq⟩⟩ | ⟨rfl, ⟨hm', hm2, ς, hς, heq⟩⟩
    · rw [card_filter_eq_of_equivalent heq 0, card_typeIForm_eq hm hm' le_rfl 0]
      simp only [nuFn, ↓reduceIte, one_mul]
      have hexp : m - m / 2 - 1 = (m - 2) / 2 := by obtain ⟨k, rfl⟩ := hm_even; omega
      rw [hexp]
    · rw [card_filter_eq_of_equivalent heq 0, card_typeIIIForm_eq hodd hm hm' hm2 le_rfl hς 0]
      simp only [nuFn, ↓reduceIte]
      have hexp : m - m / 2 - 1 = (m - 2) / 2 := by obtain ⟨k, rfl⟩ := hm_even; omega
      rw [hexp]
      ring

/-!
Lemma 4: Distribution of N_b = |D_{Q,b}|
-/

lemma typeI_not_typeIII {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hm : 0 < m)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (Q : QuadraticForm (ZMod p) V) (hI : ∃ hm' : Even m, Q.Equivalent (typeIForm p m m hm' le_rfl))
    (hIII : ∃ (hm' : Even m) (hm2 : 2 ≤ m) (ς : ZMod p), ¬ IsSquare ς ∧
      Q.Equivalent (typeIIIForm p m m hm' hm2 le_rfl ς)) : False := by
  rcases hI with ⟨hm1, eI⟩
  rcases hIII with ⟨hm2, hge2, ς, hς, eIII⟩
  have cI : ((Finset.univ.filter (fun x : V => Q x = 0)).card : ℤ) =
      (p : ℤ) ^ (m - 1) + ((p : ℤ) - 1) * (p : ℤ) ^ (m - m / 2 - 1) := by
    rw [card_filter_eq_of_equivalent eI 0, card_typeIForm_eq hm hm1 le_rfl 0]
    simp [nuFn]
  have cIII : ((Finset.univ.filter (fun x : V => Q x = 0)).card : ℤ) =
      (p : ℤ) ^ (m - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ (m - m / 2 - 1) := by
    rw [card_filter_eq_of_equivalent eIII 0, card_typeIIIForm_eq hodd hm hm2 hge2 le_rfl hς 0]
    simp [nuFn]
  have hp3 : 3 ≤ p := odd_prime_ge_three hodd
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  have hpos : (0 : ℤ) < ((p : ℤ) - 1) * (p : ℤ) ^ (m - m / 2 - 1) := by
    positivity
  linarith

lemma trace_zmod_nondegenerate {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {a : F} (ha : a ≠ 0) :
    ∃ x : F, Algebra.trace (ZMod p) F (a * x) ≠ 0 := by
  have hnd := traceForm_nondegenerate (ZMod p) F
  by_contra h
  push Not at h
  have hzero : a = 0 := hnd.1 a (fun x => by
    simpa [Algebra.traceForm_apply] using h x)
  exact ha hzero

lemma dual_polar_equiv {p m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (Q : QuadraticForm (ZMod p) F)
    (hnd : quadRadical Q = ⊥) :
    ∃ v_map : F ≃ₗ[ZMod p] F, ∀ b x : F,
      Algebra.trace (ZMod p) F (b * x) = QuadraticMap.polar Q (v_map b) x := by
  let φ : F →ₗ[ZMod p] (F →ₗ[ZMod p] ZMod p) := QuadraticMap.polarBilin Q
  let ψ : F →ₗ[ZMod p] (F →ₗ[ZMod p] ZMod p) :=
    { toFun := fun b =>
        { toFun := fun x => Algebra.trace (ZMod p) F (b * x)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by
            rw [Algebra.mul_smul_comm, map_smul]; rfl }
      map_add' := fun b1 b2 => by ext x; simp [add_mul, map_add]
      map_smul' := fun c b => by
        ext x
        change Algebra.trace (ZMod p) F ((c • b) * x) = c • Algebra.trace (ZMod p) F (b * x)
        rw [Algebra.smul_mul_assoc, map_smul] }
  have hdim_dual : Module.finrank (ZMod p) (F →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) F := by
    exact Subspace.dual_finrank_eq
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    exact hnd
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    by_contra hb0
    obtain ⟨x, hx⟩ := trace_zmod_nondegenerate (p := p) hb0
    have h0 : ψ b x = 0 := by
      have : ψ b = 0 := LinearMap.mem_ker.mp hb
      rw [this]; rfl
    exact hx h0
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dual.symm).mp hφ_inj⟩
  have hψ_bij : Function.Bijective ψ :=
    ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dual.symm).mp hψ_inj⟩
  let eφ := LinearEquiv.ofBijective φ hφ_bij
  let eψ := LinearEquiv.ofBijective ψ hψ_bij
  refine ⟨eψ.trans eφ.symm, fun b x => ?_⟩
  have heq : φ ((eψ.trans eφ.symm) b) = ψ b := by
    change eφ (eφ.symm (eψ b)) = eψ b
    exact eφ.apply_symm_apply (eψ b)
  exact (LinearMap.congr_fun heq x).symm

/-- Orthogonal splitting along an anisotropic vector v (Q v != 0). -/
noncomputable def anisoSplit {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (Q : QuadraticForm (ZMod p) V) {v : V} (hv : Q v ≠ 0) :
    let H : Submodule (ZMod p) V := LinearMap.ker (QuadraticMap.polarBilin Q v)
    Q.IsometryEquiv ((singleSqForm p 1 0 (Q v)).prod (Q.comp H.subtype)) := by
  intro H
  have h2qv : (2 : ZMod p) * Q v ≠ 0 := mul_ne_zero (two_ne_zero_zmod hodd) hv
  have hvv : QuadraticMap.polar Q v v = 2 * Q v := by
    rw [QuadraticMap.polar_self, two_smul, two_mul]
  let c : V →ₗ[ZMod p] ZMod p := (2 * Q v)⁻¹ • QuadraticMap.polarBilin Q v
  let projH : V →ₗ[ZMod p] H :=
    { toFun := fun x => ⟨x - c x • v, by
        change QuadraticMap.polar Q v (x - c x • v) = 0
        rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, hvv]
        change QuadraticMap.polar Q v x - ((2 * Q v)⁻¹ * QuadraticMap.polar Q v x) * (2 * Q v) = 0
        have h2ne := two_ne_zero_zmod hodd
        field_simp [h2ne, hv]; ring⟩
      map_add' := fun x y => by ext; simp [map_add, add_smul]; abel
      map_smul' := fun a x => by
        ext
        simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_eq_mul, smul_sub, mul_smul] }
  let toF : V →ₗ[ZMod p] (Fin 1 → ZMod p) × H :=
    { toFun := fun x => (fun _ => c x, projH x)
      map_add' := fun x y => by
        refine Prod.ext (funext fun _ => ?_) (projH.map_add x y)
        simp [map_add]
      map_smul' := fun a x => by
        refine Prod.ext (funext fun _ => ?_) (projH.map_smul a x)
        simp [map_smul] }
  let invF : (Fin 1 → ZMod p) × H →ₗ[ZMod p] V :=
    { toFun := fun z => z.1 0 • v + z.2.1
      map_add' := fun z1 z2 => by simp [add_smul]; abel
      map_smul' := fun a z => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, SetLike.val_smul,
          RingHom.id_apply, smul_add, mul_smul] }
  have hcv : c v = 1 := by
    change (2 * Q v)⁻¹ * QuadraticMap.polar Q v v = 1
    rw [hvv, inv_mul_cancel₀ h2qv]
  have hch : ∀ h : H, c h.1 = 0 := by
    intro h
    have hh : QuadraticMap.polar Q v h.1 = 0 := LinearMap.mem_ker.mp h.2
    change (2 * Q v)⁻¹ * QuadraticMap.polar Q v h.1 = 0
    rw [hh, mul_zero]
  let linEq : V ≃ₗ[ZMod p] (Fin 1 → ZMod p) × H :=
    LinearEquiv.ofLinear toF invF
      (by
        apply LinearMap.ext
        rintro ⟨t, h⟩
        refine Prod.ext (funext fun i => ?_) ?_
        · fin_cases i
          simp [toF, invF, hcv, hch h]
        · ext
          simp [toF, invF, projH, hcv, hch h])
      (by
        apply LinearMap.ext; intro x
        simp [toF, invF, projH])
  refine ⟨linEq, fun x => ?_⟩
  have hx : x = c x • v + (projH x).1 := by simp [projH]
  have hpol : QuadraticMap.polar Q (c x • v) (projH x).1 = 0 := by
    have hh : QuadraticMap.polar Q v (projH x).1 = 0 := LinearMap.mem_ker.mp (projH x).2
    rw [QuadraticMap.polar_smul_left, hh, smul_zero]
  calc ((singleSqForm p 1 0 (Q v)).prod (Q.comp H.subtype)) (linEq x)
      = Q v * (c x) ^ 2 + Q (projH x).1 := by
        simp [QuadraticMap.prod_apply, singleSqForm_apply, linEq, toF]
    _ = Q (c x • v) + Q (projH x).1 + QuadraticMap.polar Q (c x • v) (projH x).1 := by
        rw [Q.map_smul, hpol, add_zero, smul_eq_mul]; ring
    _ = Q (c x • v + (projH x).1) := by rw [← quad_add Q]
    _ = Q x := by rw [← hx]

/-- Hyperplane zero-count when v != 0 and Q v = 0. -/
lemma hyperplane_zeros_iso {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hm2 : 2 ≤ m)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (hdim : Module.finrank (ZMod p) V = m)
    (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥)
    {v : V} (hv_ne : v ≠ 0) (hv_iso : Q v = 0) :
    let H : Submodule (ZMod p) V := LinearMap.ker (QuadraticMap.polarBilin Q v)
    (Odd m → ((Finset.univ.filter (fun h : H => Q h.1 = 0)).card : ℤ) = (p : ℤ) ^ (m - 2)) ∧
    (Even m → ∀ ε : ℤ,
      ((ε = 1 ∧ ∃ hm' : Even m, Q.Equivalent (typeIForm p m m hm' le_rfl)) ∨
       (ε = -1 ∧ ∃ (hm' : Even m) (hge : 2 ≤ m) (ς : ZMod p), ¬ IsSquare ς ∧
         Q.Equivalent (typeIIIForm p m m hm' hge le_rfl ς))) →
      ((Finset.univ.filter (fun h : H => Q h.1 = 0)).card : ℤ) =
        (p : ℤ) ^ (m - 2) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2)) := by
  intro H
  have hnotrad : v ∉ quadRadical Q := by rw [hnd, Submodule.mem_bot]; exact hv_ne
  rw [mem_quadRadical_iff] at hnotrad; push Not at hnotrad
  obtain ⟨u0, hu0⟩ := hnotrad
  have hu0' : QuadraticMap.polar Q v u0 ≠ 0 := by rw [QuadraticMap.polar_comm]; exact hu0
  let u : V := (QuadraticMap.polar Q v u0)⁻¹ • u0
  have hvu1 : QuadraticMap.polar Q v u = 1 := by
    simp [u, QuadraticMap.polar_smul_right, inv_mul_cancel₀ hu0']
  let u' : V := u - Q u • v
  have hu'_iso : Q u' = 0 := by
    have h1 : u' = u + (-Q u) • v := by simp [u', sub_eq_add_neg]
    have hqs : Q ((-Q u) • v) = 0 := by rw [Q.map_smul, hv_iso, smul_zero]
    rw [h1, quad_add Q, hqs, add_zero, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm Q u v, hvu1]
    simp
  have hvu' : QuadraticMap.polar Q v u' = 1 := by
    have hvv : QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, hv_iso, smul_zero]
    rw [QuadraticMap.polar_sub_right, hvu1, QuadraticMap.polar_smul_right, hvv]
    simp
  let esplit := hyperbolicSplit Q hv_iso hu'_iso hvu'
  let W : Submodule (ZMod p) V :=
    LinearMap.ker (QuadraticMap.polarBilin Q v) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q u')
  have hW_dim : Module.finrank (ZMod p) W = m - 2 := by
    have hdim_eq := LinearEquiv.finrank_eq esplit.toLinearEquiv
    rw [hdim, Module.finrank_prod, Module.finrank_fin_fun] at hdim_eq
    have : m = 2 + Module.finrank (ZMod p) W := hdim_eq
    omega
  have hW_nd : quadRadical (Q.comp W.subtype) = ⊥ :=
    quadRadical_prod_bot_right (quadRadical_eq_bot_of_isometryEquiv esplit hnd)
  -- Relate H-zeros to p * W-zeros via esplit
  have hH_card : ((Finset.univ.filter (fun h : H => Q h.1 = 0)).card : ℤ) =
      (p : ℤ) * ((Finset.univ.filter (fun w : W => Q w.1 = 0)).card : ℤ) := by
    have hbij : (Finset.univ.filter (fun h : H => Q h.1 = 0)).card =
        (Finset.univ.filter (fun zw : ZMod p × W => Q zw.2.1 = 0)).card := by
      refine Finset.card_bij
        (fun h _ => (QuadraticMap.polar Q u' h.1,
          ⟨h.1 - QuadraticMap.polar Q u' h.1 • v, by
            have hhv : QuadraticMap.polar Q v h.1 = 0 := LinearMap.mem_ker.mp h.2
            have hvv : QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, hv_iso, smul_zero]
            have huv : QuadraticMap.polar Q u' v = 1 := by rw [QuadraticMap.polar_comm]; exact hvu'
            refine ⟨?_, ?_⟩
            · change QuadraticMap.polar Q v (h.1 - QuadraticMap.polar Q u' h.1 • v) = 0
              rw [QuadraticMap.polar_sub_right, hhv, QuadraticMap.polar_smul_right, hvv]; simp
            · change QuadraticMap.polar Q u' (h.1 - QuadraticMap.polar Q u' h.1 • v) = 0
              rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, huv]; simp⟩))
        ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        have hhv : QuadraticMap.polar Q v h.1 = 0 := LinearMap.mem_ker.mp h.2
        have h1 : h.1 - QuadraticMap.polar Q u' h.1 • v = h.1 + (-QuadraticMap.polar Q u' h.1) • v := by
          simp [sub_eq_add_neg]
        rw [h1, quad_add Q, Q.map_smul, hv_iso, smul_zero, add_zero, QuadraticMap.polar_smul_right,
          QuadraticMap.polar_comm Q h.1 v, hhv, smul_zero, add_zero, hh]
      · intro h1 _ h2 _ heq
        rcases Prod.mk.inj heq with ⟨ha, hw⟩
        have hw' : h1.1 - QuadraticMap.polar Q u' h1.1 • v = h2.1 - QuadraticMap.polar Q u' h2.1 • v :=
          congrArg Subtype.val hw
        rw [ha] at hw'
        exact Subtype.ext (sub_left_inj.mp hw')
      · rintro ⟨a, w⟩ haw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haw
        have hwv : QuadraticMap.polar Q v w.1 = 0 := by
          simpa [W, QuadraticMap.polarBilin_apply_apply] using w.2.1
        have hwu : QuadraticMap.polar Q u' w.1 = 0 := by
          simpa [W, QuadraticMap.polarBilin_apply_apply] using w.2.2
        have hvv : QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, hv_iso, smul_zero]
        have huv : QuadraticMap.polar Q u' v = 1 := by rw [QuadraticMap.polar_comm]; exact hvu'
        let h : H := ⟨a • v + w.1, by
          change QuadraticMap.polar Q v (a • v + w.1) = 0
          rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hvv, hwv]; simp⟩
        refine ⟨h, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
          rw [quad_add Q, Q.map_smul, hv_iso, smul_zero, zero_add, haw, zero_add,
            QuadraticMap.polar_smul_left, hwv, smul_zero]
        · have hpol_h : QuadraticMap.polar Q u' h.1 = a := by
            simp only [h, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, huv, hwu,
              smul_eq_mul, mul_one, add_zero]
          refine Prod.ext hpol_h ?_
          ext
          simp only [hpol_h, h, add_sub_cancel_left]
    rw [hbij]
    have hprod : Finset.univ.filter (fun zw : ZMod p × W => Q zw.2.1 = 0) =
        Finset.univ ×ˢ (Finset.univ.filter (fun w : W => Q w.1 = 0)) := by
      ext ⟨z, w⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, ZMod.card]
    push_cast; rfl
  obtain ⟨ς0, hς0⟩ := FiniteField.exists_nonsquare (ringChar_zmod_ne_two hodd)
  have hς0_ne : ς0 ≠ 0 := fun h => hς0 (h ▸ IsSquare.zero)
  constructor
  · intro hm_odd
    have hm3 : 3 ≤ m := by obtain ⟨t, rfl⟩ := hm_odd; omega
    have hm2_odd : Odd (m - 2) := by obtain ⟨t, rfl⟩ := hm_odd; exact ⟨t - 1, by omega⟩
    have hm2_pos : 0 < m - 2 := by omega
    rcases classify_nondegenerate hodd hς0 (m - 2) W hW_dim (Q.comp W.subtype) hW_nd with
      ⟨he, _⟩ | ⟨ho, μ, hμ, heq⟩ | ⟨he, _, _⟩
    · exact absurd hm2_odd (Nat.not_odd_iff_even.mpr he)
    · have hμ0 : μ ≠ 0 := by rcases hμ with rfl | rfl; exact one_ne_zero; exact hς0_ne
      have hW0 : ((Finset.univ.filter (fun w : W => Q w.1 = 0)).card : ℤ) = (p : ℤ) ^ (m - 2 - 1) := by
        have := card_filter_eq_of_equivalent heq 0
        rw [show (Finset.univ.filter (fun w : W => Q w.1 = 0)).card =
          (Finset.univ.filter (fun w : W => (Q.comp W.subtype) w = 0)).card from rfl, this]
        rw [card_typeIIForm_eq hodd hm2_pos ho le_rfl hμ0 0]
        simp
      rw [hH_card, hW0, mul_comm, ← pow_succ]
      congr 1; omega
    · exact absurd hm2_odd (Nat.not_odd_iff_even.mpr he)
  · intro hm_even ε hε
    by_cases hmeq2 : m = 2
    · subst hmeq2
      have hW_card1 : (Finset.univ.filter (fun w : W => Q w.1 = 0)).card = 1 := by
        have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW_dim
        have huniq : Finset.univ.filter (fun w : W => Q w.1 = 0) = {0} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; have hw2 : w.1 ∈ (⊥ : Submodule (ZMod p) V) := hWbot ▸ w.2
            exact Subtype.ext (by rwa [Submodule.mem_bot] at hw2)
          · rintro rfl; simp
        rw [huniq, Finset.card_singleton]
      have hQ_I : Q.Equivalent (typeIForm p 2 2 even_two le_rfl) := by
        have hW_eq0 : (Q.comp W.subtype).Equivalent (typeIForm p 0 0 Even.zero le_rfl) := by
          have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW_dim
          let e0 : W ≃ₗ[ZMod p] (Fin 0 → ZMod p) :=
            LinearEquiv.ofFinrankEq W (Fin 0 → ZMod p) (by rw [hW_dim, Module.finrank_fin_fun])
          refine ⟨⟨e0, fun w => ?_⟩⟩
          have hw0 : w = 0 := by
            have hw2 : w.1 ∈ (⊥ : Submodule (ZMod p) V) := hWbot ▸ w.2
            exact Subtype.ext (by rwa [Submodule.mem_bot] at hw2)
          subst hw0; simp [typeIForm, BForm_apply]
        exact QuadraticMap.Equivalent.trans ⟨esplit⟩
          (QuadraticMap.Equivalent.trans
            (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq0)
            (prod_B2_typeI Even.zero))
      rcases hε with ⟨rfl, _⟩ | ⟨rfl, hIII⟩
      · rw [hH_card, hW_card1]; simp
      · exfalso; exact typeI_not_typeIII hodd (by omega) Q ⟨even_two, hQ_I⟩ hIII
    · have hm4 : 4 ≤ m := by obtain ⟨t, rfl⟩ := hm_even; omega
      have hm2_even : Even (m - 2) := by obtain ⟨t, rfl⟩ := hm_even; exact ⟨t - 1, by omega⟩
      have hm2_pos : 0 < m - 2 := by omega
      have hW_add2 : (m - 2) + 2 = m := by omega
      rcases classify_nondegenerate hodd hς0 (m - 2) W hW_dim (Q.comp W.subtype) hW_nd with
        ⟨he, hW_eq⟩ | ⟨ho, _, _, _⟩ | ⟨he, hge2, hW_eq⟩
      · have hQ_I : Q.Equivalent (typeIForm p m m hm_even le_rfl) := by
          have hstep := QuadraticMap.Equivalent.trans ⟨esplit⟩
            (QuadraticMap.Equivalent.trans
              (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
              (prod_B2_typeI he))
          have hcast : ∀ (n : ℕ) (hn : n = m) (hne : Even n),
              (typeIForm p n n hne le_rfl).Equivalent (typeIForm p m m hm_even le_rfl) := by
            intro n hn hne; subst hn; exact QuadraticMap.Equivalent.refl _
          exact QuadraticMap.Equivalent.trans hstep (hcast (m - 2 + 2) hW_add2 (he.add even_two))
        rcases hε with ⟨rfl, _⟩ | ⟨rfl, hIII⟩
        · have hW0 : ((Finset.univ.filter (fun w : W => Q w.1 = 0)).card : ℤ) =
              (p : ℤ) ^ (m - 2 - 1) + ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1) := by
            have := card_filter_eq_of_equivalent hW_eq 0
            rw [show (Finset.univ.filter (fun w : W => Q w.1 = 0)).card =
              (Finset.univ.filter (fun w : W => (Q.comp W.subtype) w = 0)).card from rfl, this]
            rw [card_typeIForm_eq hm2_pos he le_rfl 0]
            simp [nuFn]
          rw [hH_card, hW0]
          have hp1 : (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) = (p : ℤ) ^ (m - 2) := by
            rw [mul_comm, ← pow_succ]; congr 1; omega
          have hp2 : (p : ℤ) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1) = (p : ℤ) ^ ((m - 2) / 2) := by
            rw [mul_comm, ← pow_succ]; congr 1; obtain ⟨t, rfl⟩ := hm_even; omega
          calc (p : ℤ) * ((p : ℤ) ^ (m - 2 - 1) + ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1))
              = (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) +
                ((p : ℤ) - 1) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1)) := by ring
            _ = (p : ℤ) ^ (m - 2) + 1 * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) := by
                rw [hp1, hp2]; ring
        · exfalso; exact typeI_not_typeIII hodd (by omega) Q ⟨hm_even, hQ_I⟩ hIII
      · exact absurd ho (Nat.not_odd_iff_even.mpr hm2_even)
      · have hQ_III : Q.Equivalent (typeIIIForm p m m hm_even hm2 le_rfl ς0) := by
          have hstep := QuadraticMap.Equivalent.trans ⟨esplit⟩
            (QuadraticMap.Equivalent.trans
              (QuadraticMap.Equivalent.prod (QuadraticMap.Equivalent.refl _) hW_eq)
              (prod_B2_typeIII he hge2 ς0))
          have hcast : ∀ (n : ℕ) (hn : n = m) (hne : Even n) (hn2 : 2 ≤ n),
              (typeIIIForm p n n hne hn2 le_rfl ς0).Equivalent
                (typeIIIForm p m m hm_even hm2 le_rfl ς0) := by
            intro n hn hne hn2; subst hn; exact QuadraticMap.Equivalent.refl _
          exact QuadraticMap.Equivalent.trans hstep
            (hcast (m - 2 + 2) hW_add2 (he.add even_two) (by omega))
        rcases hε with ⟨rfl, hI⟩ | ⟨rfl, _⟩
        · exfalso; exact typeI_not_typeIII hodd (by omega) Q hI ⟨hm_even, hm2, ς0, hς0, hQ_III⟩
        · have hW0 : ((Finset.univ.filter (fun w : W => Q w.1 = 0)).card : ℤ) =
              (p : ℤ) ^ (m - 2 - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1) := by
            have := card_filter_eq_of_equivalent hW_eq 0
            rw [show (Finset.univ.filter (fun w : W => Q w.1 = 0)).card =
              (Finset.univ.filter (fun w : W => (Q.comp W.subtype) w = 0)).card from rfl, this]
            rw [card_typeIIIForm_eq hodd hm2_pos he hge2 le_rfl hς0 0]
            simp [nuFn]
          rw [hH_card, hW0]
          have hp1 : (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) = (p : ℤ) ^ (m - 2) := by
            rw [mul_comm, ← pow_succ]; congr 1; omega
          have hp2 : (p : ℤ) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1) = (p : ℤ) ^ ((m - 2) / 2) := by
            rw [mul_comm, ← pow_succ]; congr 1; obtain ⟨t, rfl⟩ := hm_even; omega
          calc (p : ℤ) * ((p : ℤ) ^ (m - 2 - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1))
              = (p : ℤ) * (p : ℤ) ^ (m - 2 - 1) -
                ((p : ℤ) - 1) * ((p : ℤ) * (p : ℤ) ^ (m - 2 - (m - 2) / 2 - 1)) := by ring
            _ = (p : ℤ) ^ (m - 2) + -1 * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) := by
                rw [hp1, hp2]; ring

/-- Hyperplane zero-count when v != 0 and Q v != 0. -/
lemma hyperplane_zeros_aniso {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hm2 : 2 ≤ m)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (hdim : Module.finrank (ZMod p) V = m)
    (Q : QuadraticForm (ZMod p) V) (hnd : quadRadical Q = ⊥)
    {v : V} (hv_aniso : Q v ≠ 0) :
    let H : Submodule (ZMod p) V := LinearMap.ker (QuadraticMap.polarBilin Q v)
    (Even m → ((Finset.univ.filter (fun h : H => Q h.1 = 0)).card : ℤ) = (p : ℤ) ^ (m - 2)) ∧
    (Odd m → ∀ (hm_odd : Odd m) (μ : ZMod p), μ ≠ 0 →
      Q.Equivalent (typeIIForm p m m hm_odd le_rfl μ) →
      ((Finset.univ.filter (fun h : H => Q h.1 = 0)).card : ℤ) =
        (p : ℤ) ^ (m - 2) + quadraticChar (ZMod p) (μ * Q v) * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 3) / 2)) := by
  intro H
  let esplit := anisoSplit hodd Q hv_aniso
  have hH_dim : Module.finrank (ZMod p) H = m - 1 := by
    have hdim_eq := LinearEquiv.finrank_eq esplit.toLinearEquiv
    rw [hdim, Module.finrank_prod, Module.finrank_fin_fun] at hdim_eq
    have : m = 1 + Module.finrank (ZMod p) H := hdim_eq
    omega
  have hH_nd : quadRadical (Q.comp H.subtype) = ⊥ :=
    quadRadical_prod_bot_right (quadRadical_eq_bot_of_isometryEquiv esplit hnd)
  have hm1_pos : 0 < m - 1 := by omega
  obtain ⟨ς0, hς0⟩ := FiniteField.exists_nonsquare (ringChar_zmod_ne_two hodd)
  have hς0_ne : ς0 ≠ 0 := fun h => hς0 (h ▸ IsSquare.zero)
  constructor
  · intro hm_even
    have hm1_odd : Odd (m - 1) := by obtain ⟨t, rfl⟩ := hm_even; exact ⟨t - 1, by omega⟩
    rcases classify_nondegenerate hodd hς0 (m - 1) H hH_dim (Q.comp H.subtype) hH_nd with
      ⟨he, _⟩ | ⟨ho, μ, hμ, heq⟩ | ⟨he, _, _⟩
    · exact absurd hm1_odd (Nat.not_odd_iff_even.mpr he)
    · have hμ0 : μ ≠ 0 := by rcases hμ with rfl | rfl; exact one_ne_zero; exact hς0_ne
      have := card_filter_eq_of_equivalent heq 0
      rw [show (Finset.univ.filter (fun h : H => Q h.1 = 0)).card =
        (Finset.univ.filter (fun h : H => (Q.comp H.subtype) h = 0)).card from rfl, this]
      rw [card_typeIIForm_eq hodd hm1_pos ho le_rfl hμ0 0]
      simp only [mul_zero, quadraticChar_zero, zero_mul, add_zero]
      rfl
    · exact absurd hm1_odd (Nat.not_odd_iff_even.mpr he)
  · intro hm_odd hm_odd' μ hμ0 hQ_II
    have hm3 : 3 ≤ m := by obtain ⟨t, rfl⟩ := hm_odd; omega
    have hm1_even : Even (m - 1) := by obtain ⟨t, rfl⟩ := hm_odd; exact ⟨t, by omega⟩
    have hH_sign : ∃ ε' : ℤ, (ε' = 1 ∨ ε' = -1) ∧
        ∀ ζ : ZMod p, ((Finset.univ.filter (fun h : H => Q h.1 = ζ)).card : ℤ) =
          (p : ℤ) ^ (m - 2) + ε' * nuFn p ζ * (p : ℤ) ^ ((m - 3) / 2) := by
      have hexp : m - 1 - (m - 1) / 2 - 1 = (m - 3) / 2 := by obtain ⟨t, rfl⟩ := hm_odd; omega
      rcases classify_nondegenerate hodd hς0 (m - 1) H hH_dim (Q.comp H.subtype) hH_nd with
        ⟨he, heq⟩ | ⟨ho, _, _, _⟩ | ⟨he, hge2, heq⟩
      · refine ⟨1, Or.inl rfl, fun ζ => ?_⟩
        have := card_filter_eq_of_equivalent heq ζ
        rw [show (Finset.univ.filter (fun h : H => Q h.1 = ζ)).card =
          (Finset.univ.filter (fun h : H => (Q.comp H.subtype) h = ζ)).card from rfl, this]
        rw [card_typeIForm_eq hm1_pos he le_rfl ζ, hexp]
        have : m - 1 - 1 = m - 2 := by omega
        rw [this]; ring
      · exact absurd ho (Nat.not_odd_iff_even.mpr hm1_even)
      · refine ⟨-1, Or.inr rfl, fun ζ => ?_⟩
        have := card_filter_eq_of_equivalent heq ζ
        rw [show (Finset.univ.filter (fun h : H => Q h.1 = ζ)).card =
          (Finset.univ.filter (fun h : H => (Q.comp H.subtype) h = ζ)).card from rfl, this]
        rw [card_typeIIIForm_eq hodd hm1_pos he hge2 le_rfl hς0 ζ, hexp]
        have : m - 1 - 1 = m - 2 := by omega
        rw [this]; ring
    rcases hH_sign with ⟨ε', hε'_pm, hH_cnt⟩
    -- Determine ε' by comparing the count of Q x = 1 via convolution and via Type II
    have hQ1_conv : ((Finset.univ.filter (fun x : V => Q x = 1)).card : ℤ) =
        (p : ℤ) ^ (m - 1) + ε' * quadraticChar (ZMod p) (Q v) * (p : ℤ) ^ ((m - 1) / 2) := by
      rw [card_filter_eq_of_isometryEquiv esplit 1]
      have hcard_prod := card_add_prod_eq (fun t : Fin 1 → ZMod p => Q v * (t 0) ^ 2)
        (fun h : H => Q h.1) 1
      have hprod_eq : (Finset.univ.filter (fun z : (Fin 1 → ZMod p) × H =>
            ((singleSqForm p 1 0 (Q v)).prod (Q.comp H.subtype)) z = 1)).card =
          (Finset.univ.filter (fun z : (Fin 1 → ZMod p) × H =>
            Q v * (z.1 0) ^ 2 + Q z.2.1 = 1)).card := by
        rfl
      rw [hprod_eq, hcard_prod]
      have h1d : ∀ a : ZMod p,
          ((Finset.univ.filter (fun t : Fin 1 → ZMod p => Q v * (t 0) ^ 2 = a)).card : ℤ) =
          1 + quadraticChar (ZMod p) (Q v * a) := by
        intro a
        have hbij : (Finset.univ.filter (fun t : Fin 1 → ZMod p => Q v * (t 0) ^ 2 = a)).card =
            (Finset.univ.filter (fun t : ZMod p => Q v * t ^ 2 = a)).card := by
          refine Finset.card_bij (fun t _ => t 0) ?_ ?_ ?_
          · intro t ht; simpa using ht
          · intro t1 _ t2 _ h; ext i; fin_cases i; exact h
          · intro t ht; refine ⟨fun _ => t, by simpa using ht, rfl⟩
        rw [hbij]
        exact card_sq_mul_eq hodd hv_aniso a
      simp_rw [h1d, hH_cnt]
      have hexp : ∀ a : ZMod p,
          (1 + quadraticChar (ZMod p) (Q v * a)) *
            ((p : ℤ) ^ (m - 2) + ε' * nuFn p (1 - a) * (p : ℤ) ^ ((m - 3) / 2)) =
          (p : ℤ) ^ (m - 2) +
          (ε' * (p : ℤ) ^ ((m - 3) / 2)) * nuFn p (1 - a) +
          (p : ℤ) ^ (m - 2) * quadraticChar (ZMod p) (Q v * a) +
          (ε' * (p : ℤ) ^ ((m - 3) / 2)) * (quadraticChar (ZMod p) (Q v * a) * nuFn p (1 - a)) := by
        intro a; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_shift : ∑ a : ZMod p, nuFn p (1 - a) = 0 := by
        have := Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) (nuFn p)
        simpa [nuFn_sum_zero] using this
      have hsum_eta : ∑ a : ZMod p, quadraticChar (ZMod p) (Q v * a) = 0 := by
        simp_rw [map_mul, ← Finset.mul_sum, quadraticChar_sum_zero (ringChar_zmod_ne_two hodd), mul_zero]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_shift, hsum_eta,
        eta_nuFn_conv hodd (Q v) 1, mul_one]
      have hp1 : (p : ℤ) * (p : ℤ) ^ (m - 2) = (p : ℤ) ^ (m - 1) := by
        rw [mul_comm, ← pow_succ]; congr 1; omega
      have hp2 : (p : ℤ) ^ ((m - 3) / 2) * (p : ℤ) = (p : ℤ) ^ ((m - 1) / 2) := by
        rw [← pow_succ]; congr 1; obtain ⟨t, rfl⟩ := hm_odd; omega
      calc (p : ℤ) * (p : ℤ) ^ (m - 2) +
            ε' * (p : ℤ) ^ ((m - 3) / 2) * 0 +
            (p : ℤ) ^ (m - 2) * 0 +
            ε' * (p : ℤ) ^ ((m - 3) / 2) * ((p : ℤ) * quadraticChar (ZMod p) (Q v))
          = (p : ℤ) * (p : ℤ) ^ (m - 2) +
            ε' * quadraticChar (ZMod p) (Q v) * ((p : ℤ) ^ ((m - 3) / 2) * (p : ℤ)) := by ring
        _ = (p : ℤ) ^ (m - 1) + ε' * quadraticChar (ZMod p) (Q v) * (p : ℤ) ^ ((m - 1) / 2) := by
            rw [hp1, hp2]
    have hQ1_II : ((Finset.univ.filter (fun x : V => Q x = 1)).card : ℤ) =
        (p : ℤ) ^ (m - 1) + quadraticChar (ZMod p) μ * (p : ℤ) ^ ((m - 1) / 2) := by
      rw [card_filter_eq_of_equivalent hQ_II 1, card_typeIIForm_eq hodd (by omega) hm_odd' le_rfl hμ0 1,
        mul_one]
      have hexp : m - (m + 1) / 2 = (m - 1) / 2 := by obtain ⟨t, rfl⟩ := hm_odd; omega
      rw [hexp]
    have hp_pow_pos : (0 : ℤ) < (p : ℤ) ^ ((m - 1) / 2) := by
      have : 0 < p := (Fact.out : p.Prime).pos
      positivity
    have hcoeff : ε' * quadraticChar (ZMod p) (Q v) = quadraticChar (ZMod p) μ := by
      have hmul : (ε' * quadraticChar (ZMod p) (Q v)) * (p : ℤ) ^ ((m - 1) / 2) =
          quadraticChar (ZMod p) μ * (p : ℤ) ^ ((m - 1) / 2) := by linarith
      exact mul_right_cancel₀ hp_pow_pos.ne' hmul
    have hε'_eq : ε' = quadraticChar (ZMod p) (μ * Q v) := by
      rw [map_mul]
      have hsq : quadraticChar (ZMod p) (Q v) ^ 2 = 1 := quadraticChar_sq_one hv_aniso
      calc ε' = ε' * quadraticChar (ZMod p) (Q v) ^ 2 := by rw [hsq, mul_one]
        _ = (ε' * quadraticChar (ZMod p) (Q v)) * quadraticChar (ZMod p) (Q v) := by ring
        _ = quadraticChar (ZMod p) μ * quadraticChar (ZMod p) (Q v) := by rw [hcoeff]
    rw [hH_cnt 0, hε'_eq]
    simp only [nuFn, ↓reduceIte]

lemma multiset_map_piecewise {α β : Type*} [DecidableEq α] (s : Finset α) (f : α → β)
    (P : α → Prop) [DecidablePred P] (c : β) (hc : ∀ x ∈ s, P x → f x = c) :
    s.val.map f = Multiset.replicate (s.filter P).card c + (s.filter (fun x => ¬ P x)).val.map f := by
  have hdisj : Disjoint (s.filter P) (s.filter (fun x => ¬ P x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s = (s.filter P).disjUnion (s.filter (fun x => ¬ P x)) hdisj := by
    ext x
    simp only [Finset.mem_disjUnion, Finset.mem_filter]
    tauto
  conv_lhs => rw [hunion, Finset.disjUnion_val, Multiset.map_add]
  congr 1
  have hconst : (s.filter P).val.map f = (s.filter P).val.map (fun _ => c) := by
    refine Multiset.map_congr rfl fun x hx => ?_
    have hmem : x ∈ s.filter P := hx
    rw [Finset.mem_filter] at hmem
    exact hc x hmem.1 hmem.2
  rw [hconst, Multiset.map_const', Finset.card_def]

lemma card_quadraticChar_eq_one_and_neg_one {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {μ : ZMod p} (hμ : μ ≠ 0) :
    (Finset.univ.filter (fun ζ : ZMod p => quadraticChar (ZMod p) (μ * ζ) = 1)).card = (p - 1) / 2 ∧
    (Finset.univ.filter (fun ζ : ZMod p => quadraticChar (ZMod p) (μ * ζ) = -1)).card = (p - 1) / 2 := by
  let S1 := Finset.univ.filter (fun ζ : ZMod p => quadraticChar (ZMod p) (μ * ζ) = 1)
  let S2 := Finset.univ.filter (fun ζ : ZMod p => quadraticChar (ZMod p) (μ * ζ) = -1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : S1 ∪ S2 = Finset.univ.erase (0 : ZMod p) := by
    ext x
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h) hx <;> subst hx <;> simp at h
    · intro hx; exact quadraticChar_dichotomy (mul_ne_zero hμ hx)
  have hadd : S1.card + S2.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have hsum : ∑ ζ : ZMod p, quadraticChar (ZMod p) (μ * ζ) = 0 := by
    simp_rw [map_mul, ← Finset.mul_sum, quadraticChar_sum_zero (ringChar_zmod_ne_two hodd), mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), mul_zero, quadraticChar_zero,
    zero_add, ← hunion, Finset.sum_union hdisj] at hsum
  have hs1 : ∑ ζ ∈ S1, quadraticChar (ZMod p) (μ * ζ) = (S1.card : ℤ) := by
    have : ∀ ζ ∈ S1, quadraticChar (ZMod p) (μ * ζ) = 1 := fun ζ h => (Finset.mem_filter.mp h).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs2 : ∑ ζ ∈ S2, quadraticChar (ZMod p) (μ * ζ) = -(S2.card : ℤ) := by
    have : ∀ ζ ∈ S2, quadraticChar (ZMod p) (μ * ζ) = -1 := fun ζ h => (Finset.mem_filter.mp h).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hs1, hs2] at hsum
  have heq : S1.card = S2.card := by omega
  obtain ⟨k, rfl⟩ := hodd
  change S1.card = (2 * k + 1 - 1) / 2 ∧ S2.card = (2 * k + 1 - 1) / 2
  omega

theorem prove_claim_4 : claim_4 := by
  intro p m hp hodd hm F _ _ _ hcard Q hbent
  have hrank : quadRank Q = m := (isBent_iff_quadRank_eq hodd hcard Q).mp hbent
  have hdim : Module.finrank (ZMod p) F = m := finrank_eq_of_card_eq_pow hcard
  have hnd : quadRadical Q = ⊥ := by
    have hrad_dim : Module.finrank (ZMod p) (quadRadical Q) = 0 := by
      have hle : Module.finrank (ZMod p) (quadRadical Q) ≤ Module.finrank (ZMod p) F :=
        Submodule.finrank_le _
      dsimp only [quadRank] at hrank
      omega
    exact Submodule.finrank_eq_zero.mp hrad_dim
  obtain ⟨v_map, hv_map⟩ := dual_polar_equiv hcard Q hnd
  have hNb_zero : N_b Q 0 = (D_Q Q).card := by
    simp [N_b, D_Qb, D_Q]
  have hNb_H : ∀ b : F, ((N_b Q b : ℤ)) =
      ((Finset.univ.filter (fun h : LinearMap.ker (QuadraticMap.polarBilin Q (v_map b)) =>
        Q h.1 = 0)).card : ℤ) - 1 := by
    intro b
    let H := LinearMap.ker (QuadraticMap.polarBilin Q (v_map b))
    have hbij : (D_Qb Q b).card =
        ((Finset.univ.filter (fun h : H => Q h.1 = 0)).erase 0).card := by
      refine Finset.card_bij
        (fun x hx => ⟨x, by
          simp only [D_Qb, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          change QuadraticMap.polar Q (v_map b) x = 0
          rw [← hv_map b x]; exact hx.2.2⟩)
        ?_ ?_ ?_
      · intro x hx
        simp only [D_Qb, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h0 => hx.1 (congrArg Subtype.val h0), hx.2.1⟩
      · intro x1 _ x2 _ h; exact congrArg Subtype.val h
      · intro h hh
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        refine ⟨h.1, ?_, Subtype.ext rfl⟩
        simp only [D_Qb, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h0 => hh.1 (Subtype.ext h0), hh.2, ?_⟩
        rw [hv_map b h.1]
        exact LinearMap.mem_ker.mp h.2
    have h0mem : (0 : H) ∈ Finset.univ.filter (fun h : H => Q h.1 = 0) := by simp
    have hpos : 1 ≤ (Finset.univ.filter (fun h : H => Q h.1 = 0)).card := Finset.card_pos.mpr ⟨0, h0mem⟩
    rw [N_b, hbij, Finset.card_erase_of_mem h0mem, Nat.cast_sub hpos, Nat.cast_one]
  constructor
  · intro hm_even ε hε
    have hm2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := hm_even; omega
    have hdq_eq : ((D_Q Q).card : ℤ) =
        (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 :=
      (prove_claim_3 p m hodd hm F hcard Q hbent).2 hm_even ε hε
    have hε_val : ε = 1 ∨ ε = -1 := by rcases hε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hdq_nonneg : 0 ≤ (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 := by
      omega
    have hNb_b0 : (N_b Q 0 : ℚ) =
        (p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1 := by
      rw [hNb_zero]
      exact_mod_cast hdq_eq
    have hNb_iso : ∀ b : F, b ≠ 0 → Q (v_map b) = 0 →
        (N_b Q b : ℚ) =
          (p : ℚ) ^ (m - 2) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1 := by
      intro b hb0 hqv0
      have hvb0 : v_map b ≠ 0 := fun h => hb0 (v_map.injective (by simpa using h))
      have hH := (hyperplane_zeros_iso hodd hm2 hdim Q hnd hvb0 hqv0).2 hm_even ε hε
      have hNb_int : (N_b Q b : ℤ) =
          (p : ℤ) ^ (m - 2) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 := by
        rw [hNb_H b, hH]
      exact_mod_cast hNb_int
    have hNb_aniso : ∀ b : F, b ≠ 0 → Q (v_map b) ≠ 0 →
        (N_b Q b : ℚ) = (p : ℚ) ^ (m - 2) - 1 := by
      intro b hb0 hqv
      have hH := (hyperplane_zeros_aniso hodd hm2 hdim Q hnd hqv).1 hm_even
      have hNb_int : (N_b Q b : ℤ) = (p : ℤ) ^ (m - 2) - 1 := by rw [hNb_H b, hH]
      exact_mod_cast hNb_int
    -- Split univ into {0}, {b != 0 | Q (v_map b) != 0}, {b != 0 | Q (v_map b) = 0}
    rw [multiset_map_piecewise (Finset.univ : Finset F) (fun b => (N_b Q b : ℚ))
      (fun b => b = 0)
      ((p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1)
      (fun b _ hb => by subst hb; exact hNb_b0)]
    have hcard0 : ((Finset.univ : Finset F).filter (fun b => b = 0)).card = 1 := by
      have : (Finset.univ : Finset F).filter (fun b => b = 0) = {0} := by ext b; simp
      rw [this, Finset.card_singleton]
    rw [hcard0]
    let Srest := (Finset.univ : Finset F).filter (fun b => ¬ b = 0)
    rw [multiset_map_piecewise Srest (fun b => (N_b Q b : ℚ))
      (fun b => Q (v_map b) ≠ 0)
      ((p : ℚ) ^ (m - 2) - 1)
      (fun b hb hqv => hNb_aniso b (Finset.mem_filter.mp hb).2 hqv)]
    have hSiso_map : (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)).val.map (fun b => (N_b Q b : ℚ)) =
        Multiset.replicate (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)).card
          ((p : ℚ) ^ (m - 2) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1) := by
      have hconst : (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)).val.map (fun b => (N_b Q b : ℚ)) =
          (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)).val.map
            (fun _ => (p : ℚ) ^ (m - 2) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1) := by
        refine Multiset.map_congr rfl fun b hb => ?_
        have hmem : b ∈ Srest.filter (fun b => ¬ Q (v_map b) ≠ 0) := hb
        rw [Finset.mem_filter, Finset.mem_filter] at hmem
        exact hNb_iso b hmem.1.2 (not_not.mp hmem.2)
      rw [hconst, Multiset.map_const', Finset.card_def]
    rw [hSiso_map]
    have hcard_iso : (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)).card = (D_Q Q).card := by
      refine Finset.card_bij (fun b _ => v_map b) ?_ ?_ ?_
      · intro b hb
        simp only [Srest, D_Q, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb ⊢
        exact ⟨fun h => hb.1 (v_map.injective (by simpa using h)), hb.2⟩
      · intro b1 _ b2 _ h; exact v_map.injective h
      · intro v hv
        simp only [Srest, D_Q, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv ⊢
        refine ⟨v_map.symm v, ⟨?_, by simpa using hv.2⟩, v_map.apply_symm_apply v⟩
        intro h0
        apply hv.1
        have := congrArg v_map h0
        simpa using this
    have hcard_iso_eq : (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)).card =
        ((p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1).toNat := by
      rw [hcard_iso]
      omega
    have hcard_aniso_eq : (Srest.filter (fun b => Q (v_map b) ≠ 0)).card =
        (p - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)).toNat := by
      have htot : (Srest.filter (fun b => Q (v_map b) ≠ 0)).card +
          (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)).card = p ^ m - 1 := by
        have hdisj : Disjoint (Srest.filter (fun b => Q (v_map b) ≠ 0))
            (Srest.filter (fun b => ¬ Q (v_map b) ≠ 0)) := by
          rw [Finset.disjoint_left]
          intro b h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : Srest.filter (fun b => Q (v_map b) ≠ 0) ∪
            Srest.filter (fun b => ¬ Q (v_map b) ≠ 0) = Srest := by
          ext b; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have : Srest = Finset.univ.erase (0 : F) := by ext b; simp [Srest]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      have hnonneg2 : 0 ≤ (p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2) := by
        have hp_nn : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
        have hpow_nn : (0 : ℤ) ≤ (p : ℤ) ^ ((m - 2) / 2) := pow_nonneg hp_nn _
        have hpow_le : (p : ℤ) ^ ((m - 2) / 2) ≤ (p : ℤ) ^ (m - 1) := by
          exact pow_le_pow_right₀ (by have := odd_prime_ge_three hodd; omega) (by omega)
        rcases hε_val with rfl | rfl <;> nlinarith
      have hpow_m : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm]
      have h1le : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      rw [hcard_iso] at htot
      have htot_z : ((Srest.filter (fun b => Q (v_map b) ≠ 0)).card : ℤ) + ((D_Q Q).card : ℤ) =
          (p : ℤ) ^ m - 1 := by
        zify [h1le] at htot; exact htot
      have hprod_z : (((p - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)).toNat : ℕ) : ℤ) =
          ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)) := by
        rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Int.toNat_of_nonneg hnonneg2]
      have heq_z : ((Srest.filter (fun b => Q (v_map b) ≠ 0)).card : ℤ) =
          (((p - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)).toNat : ℕ) : ℤ) := by
        rw [hprod_z]
        linarith [htot_z, hdq_eq, hpow_m]
      exact Int.ofNat.inj heq_z
    rw [hcard_iso_eq, hcard_aniso_eq]
    simp [nbEvenMultiset, add_assoc]
  · intro hm_odd
    by_cases hm1 : m = 1
    · subst hm1
      have hdq0 : (D_Q Q).card = 0 := by
        have := (prove_claim_3 p 1 hodd (by omega) F hcard Q hbent).1 hm_odd
        simpa using this
      have hNb_all0 : ∀ b : F, (N_b Q b : ℚ) = 0 := by
        intro b
        have hsub : D_Qb Q b ⊆ D_Q Q := by
          intro x hx; simp only [D_Qb, D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        have hle := Finset.card_le_card hsub
        rw [hdq0] at hle
        simp [N_b, Nat.eq_zero_of_le_zero hle]
      have hmap : (Finset.univ : Finset F).val.map (fun b => (N_b Q b : ℚ)) =
          Multiset.replicate p (0 : ℚ) := by
        have h1 : (Finset.univ : Finset F).val.map (fun b => (N_b Q b : ℚ)) =
            (Finset.univ : Finset F).val.map (fun _ => (0 : ℚ)) :=
          Multiset.map_congr rfl fun b _ => hNb_all0 b
        rw [h1, Multiset.map_const', ← Finset.card_def, Finset.card_univ, hcard, pow_one]
      rw [hmap, nbOddMultiset]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hval3 : (p : ℚ) ^ ((1 : ℤ) - 2) + ((p : ℚ) - 1) * (p : ℚ) ^ (((1 : ℤ) - 3) / 2) - 1 = 0 := by
        have h1 : ((1 : ℤ) - 2) = (-1 : ℤ) := by norm_num
        have h2 : (((1 : ℤ) - 3) / 2) = (-1 : ℤ) := by norm_num
        rw [h1, h2, zpow_neg_one]
        field_simp [hp0]; ring
      have hc3 : (p - 1) * (p ^ (1 - 1) + p ^ ((1 - 1) / 2)) / 2 = p - 1 := by
        simp only [Nat.sub_self, pow_zero, Nat.zero_div]
        have : (p - 1) * (1 + 1) = 2 * (p - 1) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      have hc4 : (p - 1) * (p ^ (1 - 1) - p ^ ((1 - 1) / 2)) / 2 = 0 := by simp
      rw [hc3, hc4]
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, sub_self, Multiset.replicate_zero, add_zero,
        hval3, ← Multiset.replicate_add]
      congr 1
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      omega
    · have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hm_odd; omega
      have hm2 : 2 ≤ m := by omega
      obtain ⟨ς0, hς0⟩ := FiniteField.exists_nonsquare (ringChar_zmod_ne_two hodd)
      have hς0_ne : ς0 ≠ 0 := fun h => hς0 (h ▸ IsSquare.zero)
      have hQ_II_ex : ∃ μ : ZMod p, μ ≠ 0 ∧ Q.Equivalent (typeIIForm p m m hm_odd le_rfl μ) := by
        rcases classify_nondegenerate hodd hς0 m F hdim Q hnd with
          ⟨he, _⟩ | ⟨ho, μ, hμ, heq⟩ | ⟨he, _, _⟩
        · exact absurd hm_odd (Nat.not_odd_iff_even.mpr he)
        · exact ⟨μ, by rcases hμ with rfl | rfl; exact one_ne_zero; exact hς0_ne, heq⟩
        · exact absurd hm_odd (Nat.not_odd_iff_even.mpr he)
      obtain ⟨μ, hμ0, hQ_II⟩ := hQ_II_ex
      have hpow_z1 : (p : ℚ) ^ ((m : ℤ) - 2) = (p : ℚ) ^ (m - 2) := by
        rw [← zpow_natCast]; congr 1; omega
      have hpow_z2 : (p : ℚ) ^ (((m : ℤ) - 3) / 2) = (p : ℚ) ^ ((m - 3) / 2) := by
        rw [← zpow_natCast]; congr 1; obtain ⟨t, rfl⟩ := hm_odd; omega
      have hNb_b0 : (N_b Q 0 : ℚ) = (p : ℚ) ^ (m - 1) - 1 := by
        rw [hNb_zero, (prove_claim_3 p m hodd hm F hcard Q hbent).1 hm_odd]
        have h1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        rw [Nat.cast_sub h1]; push_cast; rfl
      have hNb_iso : ∀ b : F, b ≠ 0 → Q (v_map b) = 0 →
          (N_b Q b : ℚ) = (p : ℚ) ^ ((m : ℤ) - 2) - 1 := by
        intro b hb0 hqv0
        have hvb0 : v_map b ≠ 0 := fun h => hb0 (v_map.injective (by simpa using h))
        have hH := (hyperplane_zeros_iso hodd hm2 hdim Q hnd hvb0 hqv0).1 hm_odd
        have hNb_int : (N_b Q b : ℤ) = (p : ℤ) ^ (m - 2) - 1 := by rw [hNb_H b, hH]
        rw [hpow_z1]; exact_mod_cast hNb_int
      have hNb_pos : ∀ b : F, b ≠ 0 → quadraticChar (ZMod p) (μ * Q (v_map b)) = 1 →
          (N_b Q b : ℚ) = (p : ℚ) ^ ((m : ℤ) - 2) + ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1 := by
        intro b hb0 hch
        have hqv : Q (v_map b) ≠ 0 := by intro h; rw [h, mul_zero, quadraticChar_zero] at hch; omega
        have hH := (hyperplane_zeros_aniso hodd hm2 hdim Q hnd hqv).2 hm_odd hm_odd μ hμ0 hQ_II
        rw [hch, one_mul] at hH
        have hNb_int : (N_b Q b : ℤ) =
            (p : ℤ) ^ (m - 2) + ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 3) / 2) - 1 := by
          rw [hNb_H b, hH]
        rw [hpow_z1, hpow_z2]; exact_mod_cast hNb_int
      have hNb_neg : ∀ b : F, b ≠ 0 → quadraticChar (ZMod p) (μ * Q (v_map b)) = -1 →
          (N_b Q b : ℚ) = (p : ℚ) ^ ((m : ℤ) - 2) - ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1 := by
        intro b hb0 hch
        have hqv : Q (v_map b) ≠ 0 := by intro h; rw [h, mul_zero, quadraticChar_zero] at hch; omega
        have hH := (hyperplane_zeros_aniso hodd hm2 hdim Q hnd hqv).2 hm_odd hm_odd μ hμ0 hQ_II
        rw [hch] at hH
        have hNb_int : (N_b Q b : ℤ) =
            (p : ℤ) ^ (m - 2) - ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 3) / 2) - 1 := by
          rw [hNb_H b, hH]; ring
        rw [hpow_z1, hpow_z2]; exact_mod_cast hNb_int
      -- Split univ into {0}, {b!=0 | Q(v_map b)=0}, {b!=0 | chi=1}, {b!=0 | chi=-1}
      rw [multiset_map_piecewise (Finset.univ : Finset F) (fun b => (N_b Q b : ℚ))
        (fun b => b = 0) ((p : ℚ) ^ (m - 1) - 1) (fun b _ hb => by subst hb; exact hNb_b0)]
      have hcard0 : ((Finset.univ : Finset F).filter (fun b => b = 0)).card = 1 := by
        have : (Finset.univ : Finset F).filter (fun b => b = 0) = {0} := by ext b; simp
        rw [this, Finset.card_singleton]
      rw [hcard0]
      let S1 := (Finset.univ : Finset F).filter (fun b => ¬ b = 0)
      rw [multiset_map_piecewise S1 (fun b => (N_b Q b : ℚ))
        (fun b => Q (v_map b) = 0) ((p : ℚ) ^ ((m : ℤ) - 2) - 1)
        (fun b hb hqv => hNb_iso b (Finset.mem_filter.mp hb).2 hqv)]
      let S2 := S1.filter (fun b => ¬ Q (v_map b) = 0)
      rw [multiset_map_piecewise S2 (fun b => (N_b Q b : ℚ))
        (fun b => quadraticChar (ZMod p) (μ * Q (v_map b)) = 1)
        ((p : ℚ) ^ ((m : ℤ) - 2) + ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1)
        (fun b hb hch => hNb_pos b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2 hch)]
      let S3 := S2.filter (fun b => ¬ quadraticChar (ZMod p) (μ * Q (v_map b)) = 1)
      have hS3_map : S3.val.map (fun b => (N_b Q b : ℚ)) =
          Multiset.replicate S3.card
            ((p : ℚ) ^ ((m : ℤ) - 2) - ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1) := by
        have hconst : S3.val.map (fun b => (N_b Q b : ℚ)) =
            S3.val.map (fun _ =>
              (p : ℚ) ^ ((m : ℤ) - 2) - ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1) := by
          refine Multiset.map_congr rfl fun b hb => ?_
          have hmem : b ∈ S3 := hb
          simp only [S3, S2, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hneg : quadraticChar (ZMod p) (μ * Q (v_map b)) = -1 := by
            rcases quadraticChar_dichotomy (mul_ne_zero hμ0 hmem.1.2) with h | h
            · exact absurd h hmem.2
            · exact h
          exact hNb_neg b hmem.1.1 hneg
        rw [hconst, Multiset.map_const', Finset.card_def]
      rw [hS3_map]
      -- Compute the three cardinalities
      have hcard_iso : (S1.filter (fun b => Q (v_map b) = 0)).card = p ^ (m - 1) - 1 := by
        have hbij : (S1.filter (fun b => Q (v_map b) = 0)).card = (D_Q Q).card := by
          refine Finset.card_bij (fun b _ => v_map b) ?_ ?_ ?_
          · intro b hb
            simp only [S1, D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact ⟨fun h => hb.1 (v_map.injective (by simpa using h)), hb.2⟩
          · intro b1 _ b2 _ h; exact v_map.injective h
          · intro v hv
            simp only [S1, D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            refine ⟨v_map.symm v, ⟨fun h => hv.1 (by simpa using congrArg v_map h), by simpa using hv.2⟩,
              v_map.apply_symm_apply v⟩
        rw [hbij]
        exact (prove_claim_3 p m hodd hm F hcard Q hbent).1 hm_odd
      have hcard_char : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
          ((Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = s)).card : ℤ) =
            ((p - 1) / 2 : ℕ) * ((p : ℤ) ^ (m - 1) + s * (p : ℤ) ^ ((m - 1) / 2)) := by
        intro s hs
        let T := Finset.univ.filter (fun ζ : ZMod p => quadraticChar (ZMod p) (μ * ζ) = s)
        have hTcard : T.card = (p - 1) / 2 := by
          rcases hs with rfl | rfl
          · exact (card_quadraticChar_eq_one_and_neg_one hodd hμ0).1
          · exact (card_quadraticChar_eq_one_and_neg_one hodd hμ0).2
        have hfib := Finset.card_eq_sum_card_fiberwise (f := fun v : F => Q v)
          (s := Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = s))
          (t := T) (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        have hterm : ∀ ζ ∈ T,
            (((Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = s)).filter
              (fun v : F => Q v = ζ)).card : ℤ) =
            (p : ℤ) ^ (m - 1) + s * (p : ℤ) ^ ((m - 1) / 2) := by
          intro ζ hζ
          have hζs : quadraticChar (ZMod p) (μ * ζ) = s := (Finset.mem_filter.mp hζ).2
          have hfeq : (Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = s)).filter
              (fun v : F => Q v = ζ) = Finset.univ.filter (fun v : F => Q v = ζ) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro h; rw [h, hζs]
          rw [hfeq, card_filter_eq_of_equivalent hQ_II ζ,
            card_typeIIForm_eq hodd hm hm_odd le_rfl hμ0 ζ, hζs]
          have hexp : m - (m + 1) / 2 = (m - 1) / 2 := by obtain ⟨t, rfl⟩ := hm_odd; omega
          rw [hexp]
        rw [hfib, Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hTcard]
      have hcard_pos : (S2.filter (fun b => quadraticChar (ZMod p) (μ * Q (v_map b)) = 1)).card =
          (p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) / 2 := by
        have hbij : (S2.filter (fun b => quadraticChar (ZMod p) (μ * Q (v_map b)) = 1)).card =
            (Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = 1)).card := by
          refine Finset.card_bij (fun b _ => v_map b) ?_ ?_ ?_
          · intro b hb
            simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact hb.2
          · intro b1 _ b2 _ h; exact v_map.injective h
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hqv0 : Q v ≠ 0 := by intro h; rw [h, mul_zero, quadraticChar_zero] at hv; omega
            have hv0 : v ≠ 0 := by intro h; subst h; simp at hqv0
            refine ⟨v_map.symm v, ?_, v_map.apply_symm_apply v⟩
            simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨fun h => hv0 (by simpa using congrArg v_map h), by simpa using hqv0⟩,
              by simpa using hv⟩
        rw [hbij]
        have hz := hcard_char 1 (Or.inl rfl)
        obtain ⟨k, hk⟩ := hodd
        have hdiv : (p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) / 2 =
            ((p - 1) / 2) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) := by
          have hp1 : p - 1 = 2 * k := by omega
          rw [hp1, mul_assoc, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
        rw [hdiv]
        have hz' : ((Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = 1)).card : ℤ) =
            (((p - 1) / 2 * (p ^ (m - 1) + p ^ ((m - 1) / 2)) : ℕ) : ℤ) := by
          simpa using hz
        exact Int.ofNat.inj hz'
      have hcard_neg : S3.card = (p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) / 2 := by
        have hbij : S3.card =
            (Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = -1)).card := by
          refine Finset.card_bij (fun b _ => v_map b) ?_ ?_ ?_
          · intro b hb
            simp only [S3, S2, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            rcases quadraticChar_dichotomy (mul_ne_zero hμ0 hb.1.2) with h | h
            · exact absurd h hb.2
            · exact h
          · intro b1 _ b2 _ h; exact v_map.injective h
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hqv0 : Q v ≠ 0 := by intro h; rw [h, mul_zero, quadraticChar_zero] at hv; omega
            have hv0 : v ≠ 0 := by intro h; subst h; simp at hqv0
            refine ⟨v_map.symm v, ?_, v_map.apply_symm_apply v⟩
            simp only [S3, S2, S1, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨fun h => hv0 (by simpa using congrArg v_map h), by simpa using hqv0⟩, ?_⟩
            rw [v_map.apply_symm_apply, hv]; decide
        rw [hbij]
        have hz := hcard_char (-1) (Or.inr rfl)
        obtain ⟨k, hk⟩ := hodd
        have hle : p ^ ((m - 1) / 2) ≤ p ^ (m - 1) :=
          Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        have hdiv : (p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) / 2 =
            ((p - 1) / 2) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) := by
          have hp1 : p - 1 = 2 * k := by omega
          rw [hp1, mul_assoc, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
        rw [hdiv]
        have hz' : ((Finset.univ.filter (fun v : F => quadraticChar (ZMod p) (μ * Q v) = -1)).card : ℤ) =
            (((p - 1) / 2 * (p ^ (m - 1) - p ^ ((m - 1) / 2)) : ℕ) : ℤ) := by
          rw [hz, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
        exact Int.ofNat.inj hz'
      rw [hcard_iso, hcard_pos, hcard_neg]
      simp [nbOddMultiset, add_assoc]

/-!
Section 3 definitions: Trace linear codes C_D, weight distributions (Tables 1-4),
punctured codes, planar functions, and Helleseth-Gong functions.
-/

noncomputable def traceCodeMap (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (D : Finset F) : F →ₗ[ZMod p] (D → ZMod p) where
  toFun b d := Algebra.trace (ZMod p) F (b * d.1)
  map_add' b₁ b₂ := by ext d; simp [add_mul, map_add]
  map_smul' a b := by
    ext d
    change Algebra.trace (ZMod p) F ((a • b) * d.1) = a • Algebra.trace (ZMod p) F (b * d.1)
    rw [Algebra.smul_mul_assoc, map_smul]

noncomputable def linearCodeD (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (D : Finset F) : Submodule (ZMod p) (D → ZMod p) :=
  LinearMap.range (traceCodeMap p D)

noncomputable def weightCount {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : C => hammingNorm c.1 = w)).card

noncomputable def weightEnumerator {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) : Polynomial ℕ :=
  1 + ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
    Polynomial.C (weightCount C i) * Polynomial.X ^ i

def IsTWeightCode {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (t : ℕ) : Prop :=
  ((Finset.Icc 1 (Fintype.card ι)).filter (fun w => weightCount C w ≠ 0)).card = t

def HasMinDist {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (d : ℕ) : Prop :=
  (∃ c : C, c.1 ≠ 0 ∧ hammingNorm c.1 = d) ∧
  (∀ c : C, c.1 ≠ 0 → d ≤ hammingNorm c.1)

noncomputable def weightMultiset {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) : Multiset ℚ :=
  (Finset.univ : Finset C).val.map (fun c => (hammingNorm c.1 : ℚ))

noncomputable def table1Multiset (p m : ℕ) : Multiset ℚ :=
  Multiset.replicate 1 (0 : ℚ) +
  Multiset.replicate ((p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) / 2)
    (((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) - (p : ℚ) ^ (((m : ℤ) - 3) / 2))) +
  Multiset.replicate (p ^ (m - 1) - 1)
    (((p : ℚ) - 1) * (p : ℚ) ^ ((m : ℤ) - 2)) +
  Multiset.replicate ((p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) / 2)
    (((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) + (p : ℚ) ^ (((m : ℤ) - 3) / 2)))

noncomputable def table2Multiset (p m : ℕ) (ε : ℤ) : Multiset ℚ :=
  Multiset.replicate 1 (0 : ℚ) +
  Multiset.replicate (((p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1).toNat)
    (((p : ℚ) - 1) * (p : ℚ) ^ (m - 2)) +
  Multiset.replicate ((p - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)).toNat)
    (((p : ℚ) - 1) * ((p : ℚ) ^ (m - 2) + (ε : ℚ) * (p : ℚ) ^ ((m - 2) / 2)))

noncomputable def table3Multiset (p m : ℕ) : Multiset ℚ :=
  Multiset.replicate 1 (0 : ℚ) +
  Multiset.replicate ((p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) / 2)
    ((p : ℚ) ^ ((m : ℤ) - 2) - (p : ℚ) ^ (((m : ℤ) - 3) / 2)) +
  Multiset.replicate (p ^ (m - 1) - 1)
    ((p : ℚ) ^ ((m : ℤ) - 2)) +
  Multiset.replicate ((p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) / 2)
    ((p : ℚ) ^ ((m : ℤ) - 2) + (p : ℚ) ^ (((m : ℤ) - 3) / 2))

noncomputable def table4Multiset (p m : ℕ) (ε : ℤ) : Multiset ℚ :=
  Multiset.replicate 1 (0 : ℚ) +
  Multiset.replicate (((p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1).toNat)
    ((p : ℚ) ^ (m - 2)) +
  Multiset.replicate ((p - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2)).toNat)
    ((p : ℚ) ^ (m - 2) + (ε : ℚ) * (p : ℚ) ^ ((m - 2) / 2))

def IsPuncturedBase (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (D Dbar : Finset F) : Prop :=
  (∀ x : F, x ∈ D ↔ ∃ (y : ZMod p) (z : F), y ≠ 0 ∧ z ∈ Dbar ∧ x = algebraMap (ZMod p) F y * z) ∧
  (∀ z₁ ∈ Dbar, ∀ z₂ ∈ Dbar, z₁ ≠ z₂ → ∀ y : ZMod p, y ≠ 0 → z₁ ≠ algebraMap (ZMod p) F y * z₂)

def IsPlanarAB (p m : ℕ) {F : Type*} [Field F] (π : F → F) : Prop :=
  (π = fun x => x ^ 2) ∨
  (∃ k : ℕ, Odd (m / Nat.gcd m k) ∧ π = fun x => x ^ (p ^ k + 1))

def IsPlanarListed (p m : ℕ) {F : Type*} [Field F] (π : F → F) : Prop :=
  IsPlanarAB p m π ∨
  (p = 3 ∧ Odd m ∧ π = fun x => x ^ 10 - x ^ 6 - x ^ 2) ∨
  (p = 3 ∧ Odd m ∧ ∃ u : F, u ≠ 0 ∧ π = fun x => x ^ 10 - u * x ^ 6 - u ^ 2 * x ^ 2) ∨
  (∃ (k s : ℕ) (u : F), m = 3 * k ∧ Nat.gcd k 3 = 1 ∧ (k : ℤ) ≡ (s : ℤ) [ZMOD 3] ∧
    s ≠ k ∧ Odd (k / Nat.gcd k s) ∧ orderOf u = p ^ m - 1 ∧
    π = fun x => x ^ (p ^ s + 1) - u ^ (p ^ k - 1) * x ^ (p ^ k + p ^ (2 * k + s)))

def IsHGParams (p m l s : ℕ) [Fact p.Prime] (b : ZMod m → ZMod p) : Prop :=
  m = 2 * l + 1 ∧ 1 ≤ s ∧ s ≤ 2 * l ∧ Nat.gcd s (2 * l + 1) = 1 ∧
  b 0 = 1 ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ l → b (((i * s : ℕ) : ZMod m)) = (-1 : ZMod p) ^ i) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ l → b (i : ZMod m) = b (((2 * l + 1 - i : ℕ) : ZMod m)))

noncomputable def hgFunc {p m l : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (b : ZMod m → ZMod p) (x : F) : ZMod p :=
  Algebra.trace (ZMod p) F
    (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * x +
      ∑ i ∈ Finset.Icc 1 l,
        algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * x ^ ((p ^ (2 * i) + 1) / 2))

/-!
Core code-theoretic helper lemmas (weight formula, intended regime weight distributions,
puncturing, Griesmer bound, Kasami Bent functions)
-/

lemma hammingNorm_traceCodeMap_DQ {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) (b : F) :
    hammingNorm (traceCodeMap p (D_Q Q) b) = (D_Q Q).card - N_b Q b := by
  have hsub : D_Qb Q b ⊆ D_Q Q := by
    intro x hx
    simp only [D_Qb, D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have hcomp : hammingNorm (traceCodeMap p (D_Q Q) b) + N_b Q b = (D_Q Q).card := by
    rw [hammingNorm, N_b]
    have hbij : (D_Qb Q b).card =
        (Finset.univ.filter (fun d : D_Q Q => traceCodeMap p (D_Q Q) b d = 0)).card := by
      refine Finset.card_bij (fun x hx => ⟨x, hsub hx⟩) ?_ ?_ ?_
      · intro x hx
        simp only [D_Qb, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2.2
      · intro x1 _ x2 _ h; exact congrArg Subtype.val h
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        have hdq := d.2
        simp only [D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hdq
        refine ⟨d.1, ?_, Subtype.ext rfl⟩
        simp only [D_Qb, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hdq.1, hdq.2, hd⟩
    rw [hbij]
    have hdisj : Disjoint
        (Finset.univ.filter (fun d : D_Q Q => traceCodeMap p (D_Q Q) b d ≠ 0))
        (Finset.univ.filter (fun d : D_Q Q => traceCodeMap p (D_Q Q) b d = 0)) := by
      rw [Finset.disjoint_left]
      intro d h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : (Finset.univ.filter (fun d : D_Q Q => traceCodeMap p (D_Q Q) b d ≠ 0)) ∪
        (Finset.univ.filter (fun d : D_Q Q => traceCodeMap p (D_Q Q) b d = 0)) = Finset.univ := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
  omega

lemma count_univ_val_eq_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Multiset.count a (Finset.univ : Finset α).val = 1 := by
  have hle : Multiset.count a (Finset.univ : Finset α).val ≤ 1 :=
    (Multiset.nodup_iff_count_le_one.mp (Finset.univ : Finset α).nodup) a
  have hpos : 0 < Multiset.count a (Finset.univ : Finset α).val :=
    Multiset.count_pos.mpr (Finset.mem_univ a)
  omega

lemma weightMultiset_of_inj {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (D : Finset F) (hinj : Function.Injective (traceCodeMap p D)) :
    weightMultiset (linearCodeD p D) =
      (Finset.univ : Finset F).val.map (fun b => (hammingNorm (traceCodeMap p D b) : ℚ)) := by
  let e : F ≃ linearCodeD p D :=
    Equiv.ofBijective (fun b => ⟨traceCodeMap p D b, LinearMap.mem_range_self _ b⟩)
      ⟨fun b1 b2 h => hinj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by rcases hy with ⟨b, rfl⟩; exact ⟨b, rfl⟩⟩
  have hval : ∀ (inst : Fintype (linearCodeD p D)),
      (@Finset.univ (linearCodeD p D) inst).val = (Finset.univ : Finset F).val.map e := by
    intro inst
    have hfs : @Finset.univ (linearCodeD p D) inst = Finset.univ.map e.toEmbedding := by
      ext c; simp [Finset.mem_univ]
    rw [hfs]; rfl
  unfold weightMultiset
  trans (((Finset.univ : Finset F).val.map e).map (fun c : linearCodeD p D => (hammingNorm c.1 : ℚ)))
  · congr 1
    exact hval _
  · rw [Multiset.map_map]
    rfl

lemma code_congr_D {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {D₁ D₂ : Finset F} (h : D₁ = D₂) :
    D₁.card = D₂.card ∧
    Module.finrank (ZMod p) (linearCodeD p D₁) = Module.finrank (ZMod p) (linearCodeD p D₂) ∧
    (∀ t, IsTWeightCode (linearCodeD p D₁) t ↔ IsTWeightCode (linearCodeD p D₂) t) ∧
    (∀ d, HasMinDist (linearCodeD p D₁) d ↔ HasMinDist (linearCodeD p D₂) d) ∧
    weightMultiset (linearCodeD p D₁) = weightMultiset (linearCodeD p D₂) := by
  subst h
  exact ⟨rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

lemma finrank_linearCodeD_of_inj {p m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (D : Finset F)
    (hinj : Function.Injective (traceCodeMap p D)) :
    Module.finrank (ZMod p) (linearCodeD p D) = m := by
  have heq := LinearEquiv.finrank_eq (LinearEquiv.ofInjective (traceCodeMap p D) hinj)
  rw [finrank_eq_of_card_eq_pow hcard] at heq
  exact heq.symm

lemma weightCount_eq_multiset_count {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p)) (w : ℕ) :
    weightCount C w = Multiset.count (w : ℚ) (weightMultiset C) := by
  rw [weightCount, weightMultiset, Multiset.count_map]
  have h1 : Multiset.filter (fun c : C => (w : ℚ) = (hammingNorm c.1 : ℚ))
      (Finset.univ : Finset C).val =
      (Finset.univ.filter (fun c : C => hammingNorm c.1 = w)).val := by
    ext c
    simp only [Finset.filter_val]
    congr 2; ext x; exact eq_comm.trans Nat.cast_inj
  rw [h1, ← Finset.card_def]

lemma isTWeightCode_of_three_weights {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p))
    {w₁ w₂ w₃ c₁ c₂ c₃ : ℕ}
    (hw1 : 1 ≤ w₁) (hw2 : 1 ≤ w₂) (hw3 : 1 ≤ w₃)
    (hle1 : w₁ ≤ Fintype.card ι) (hle2 : w₂ ≤ Fintype.card ι) (hle3 : w₃ ≤ Fintype.card ι)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hc3 : 0 < c₃)
    (hm : weightMultiset C =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate c₁ (w₁ : ℚ) +
      Multiset.replicate c₂ (w₂ : ℚ) + Multiset.replicate c₃ (w₃ : ℚ)) :
    IsTWeightCode C 3 := by
  have hset : (Finset.Icc 1 (Fintype.card ι)).filter (fun w => weightCount C w ≠ 0) =
      {w₁, w₂, w₃} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      weightCount_eq_multiset_count, hm, Multiset.count_add, Multiset.count_replicate]
    constructor
    · rintro ⟨⟨hwge, _⟩, hne⟩
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne1, hne2, hne3⟩
      have h0 : (0 : ℚ) ≠ (w : ℚ) := by exact_mod_cast (by omega : 0 ≠ w)
      have h1' : (w₁ : ℚ) ≠ (w : ℚ) := by exact_mod_cast (Ne.symm hne1)
      have h2' : (w₂ : ℚ) ≠ (w : ℚ) := by exact_mod_cast (Ne.symm hne2)
      have h3' : (w₃ : ℚ) ≠ (w : ℚ) := by exact_mod_cast (Ne.symm hne3)
      simp [h0, h1', h2', h3'] at hne
    · rintro (rfl | rfl | rfl)
      · refine ⟨⟨hw1, hle1⟩, ?_⟩
        have : 0 < (if (w : ℚ) = (w : ℚ) then c₁ else 0) := by simp [hc1]
        omega
      · refine ⟨⟨hw2, hle2⟩, ?_⟩
        have : 0 < (if (w : ℚ) = (w : ℚ) then c₂ else 0) := by simp [hc2]
        omega
      · refine ⟨⟨hw3, hle3⟩, ?_⟩
        have : 0 < (if (w : ℚ) = (w : ℚ) then c₃ else 0) := by simp [hc3]
        omega
  rw [IsTWeightCode, hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

lemma hasMinDist_of_three_weights {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p))
    {w₁ w₂ w₃ c₁ c₂ c₃ : ℕ}
    (hw1 : 1 ≤ w₁) (hw12 : w₁ ≤ w₂) (hw13 : w₁ ≤ w₃) (hc1 : 0 < c₁)
    (hm : weightMultiset C =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate c₁ (w₁ : ℚ) +
      Multiset.replicate c₂ (w₂ : ℚ) + Multiset.replicate c₃ (w₃ : ℚ)) :
    HasMinDist C w₁ := by
  constructor
  · have hpos : 0 < weightCount C w₁ := by
      rw [weightCount_eq_multiset_count, hm]
      simp only [Multiset.count_add, Multiset.count_replicate, ↓reduceIte]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨c, ?_, hc⟩
    intro h0
    rw [h0, hammingNorm_zero] at hc
    omega
  · intro c hc0
    have hmem : (hammingNorm c.1 : ℚ) ∈ weightMultiset C :=
      Multiset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩
    rw [hm] at hmem
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
    rcases hmem with (((⟨_, h0⟩ | ⟨_, h1⟩) | ⟨_, h2⟩) | ⟨_, h3⟩)
    · have hz : hammingNorm c.1 = 0 := by exact_mod_cast h0
      exact absurd (hammingNorm_eq_zero.mp hz) hc0
    · have : hammingNorm c.1 = w₁ := by exact_mod_cast h1
      omega
    · have : hammingNorm c.1 = w₂ := by exact_mod_cast h2
      omega
    · have : hammingNorm c.1 = w₃ := by exact_mod_cast h3
      omega

lemma hasMinDist_of_two_weights {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod p) (ι → ZMod p))
    {w₁ w₂ c₁ c₂ : ℕ}
    (hw1 : 1 ≤ w₁) (hw12 : w₁ ≤ w₂) (hc1 : 0 < c₁)
    (hm : weightMultiset C =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate c₁ (w₁ : ℚ) +
      Multiset.replicate c₂ (w₂ : ℚ)) :
    HasMinDist C w₁ := by
  constructor
  · have hpos : 0 < weightCount C w₁ := by
      rw [weightCount_eq_multiset_count, hm]
      simp only [Multiset.count_add, Multiset.count_replicate, ↓reduceIte]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨c, ?_, hc⟩
    intro h0
    rw [h0, hammingNorm_zero] at hc
    omega
  · intro c hc0
    have hmem : (hammingNorm c.1 : ℚ) ∈ weightMultiset C :=
      Multiset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩
    rw [hm] at hmem
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hmem
    rcases hmem with ((⟨_, h0⟩ | ⟨_, h1⟩) | ⟨_, h2⟩)
    · have hz : hammingNorm c.1 = 0 := by exact_mod_cast h0
      exact absurd (hammingNorm_eq_zero.mp hz) hc0
    · have : hammingNorm c.1 = w₁ := by exact_mod_cast h1
      omega
    · have : hammingNorm c.1 = w₂ := by exact_mod_cast h2
      omega

/-- Intended regime of Theorem 1 (odd m >= 3): full length, dimension, 3-weight, and Table 1. -/
lemma main_odd_ge_three {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (Q : QuadraticForm (ZMod p) F) (hbent : IsBent p m Q) :
    (D_Q Q).card = p ^ (m - 1) - 1 ∧
    Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
    IsTWeightCode (linearCodeD p (D_Q Q)) 3 ∧
    weightMultiset (linearCodeD p (D_Q Q)) = table1Multiset p m := by
  have hm_pos : 0 < m := by omega
  have hp3 : 3 ≤ p := odd_prime_ge_three hodd
  have hdq : (D_Q Q).card = p ^ (m - 1) - 1 :=
    (prove_claim_3 p m hodd hm_pos F hcard Q hbent).1 hm_odd
  have hnb := (prove_claim_4 p m hodd hm_pos F hcard Q hbent).2 hm_odd
  have hwt_map : (Finset.univ : Finset F).val.map (fun b => (hammingNorm (traceCodeMap p (D_Q Q) b) : ℚ)) =
      table1Multiset p m := by
    have hsub_map : (Finset.univ : Finset F).val.map
          (fun b => (hammingNorm (traceCodeMap p (D_Q Q) b) : ℚ)) =
        ((Finset.univ : Finset F).val.map (fun b => (N_b Q b : ℚ))).map
          (fun t => ((D_Q Q).card : ℚ) - t) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun b _ => ?_
      have hle : N_b Q b ≤ (D_Q Q).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [D_Qb, D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      simp only [Function.comp_apply, hammingNorm_traceCodeMap_DQ, Nat.cast_sub hle]
    rw [hsub_map, hnb, nbOddMultiset, hdq]
    have h1le : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hdq_q : ((p ^ (m - 1) - 1 : ℕ) : ℚ) = (p : ℚ) ^ (m - 1) - 1 := by
      rw [Nat.cast_sub h1le]; push_cast; rfl
    have hpow_rel : (p : ℚ) ^ (m - 1) = (p : ℚ) * (p : ℚ) ^ ((m : ℤ) - 2) := by
      have hz : (p : ℚ) ^ ((m : ℤ) - 2) = (p : ℚ) ^ (m - 2) := by
        rw [← zpow_natCast]; congr 1; omega
      rw [hz, mul_comm, ← pow_succ]; congr 1; omega
    simp only [Multiset.map_add, Multiset.map_replicate, hdq_q, table1Multiset]
    have e1 : (p : ℚ) ^ (m - 1) - 1 - ((p : ℚ) ^ (m - 1) - 1) = 0 := by ring
    have e2 : (p : ℚ) ^ (m - 1) - 1 - ((p : ℚ) ^ ((m : ℤ) - 2) - 1) =
        ((p : ℚ) - 1) * (p : ℚ) ^ ((m : ℤ) - 2) := by rw [hpow_rel]; ring
    have e3 : (p : ℚ) ^ (m - 1) - 1 -
        ((p : ℚ) ^ ((m : ℤ) - 2) + ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1) =
        ((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) - (p : ℚ) ^ (((m : ℤ) - 3) / 2)) := by
      rw [hpow_rel]; ring
    have e4 : (p : ℚ) ^ (m - 1) - 1 -
        ((p : ℚ) ^ ((m : ℤ) - 2) - ((p : ℚ) - 1) * (p : ℚ) ^ (((m : ℤ) - 3) / 2) - 1) =
        ((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) + (p : ℚ) ^ (((m : ℤ) - 3) / 2)) := by
      rw [hpow_rel]; ring
    rw [e1, e2, e3, e4]
    abel
  -- Show traceCodeMap p (D_Q Q) is injective since count of weight 0 is 1!
  have hpow_z1 : (p : ℚ) ^ ((m : ℤ) - 2) = (p : ℚ) ^ (m - 2) := by
    rw [← zpow_natCast]; congr 1; omega
  have hpow_z2 : (p : ℚ) ^ (((m : ℤ) - 3) / 2) = (p : ℚ) ^ ((m - 3) / 2) := by
    rw [← zpow_natCast]; congr 1; obtain ⟨t, rfl⟩ := hm_odd; omega
  have hlt_pow : p ^ ((m - 3) / 2) < p ^ (m - 2) :=
    Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by obtain ⟨t, rfl⟩ := hm_odd; omega)
  have hpow_pos : 0 < p ^ ((m - 3) / 2) := pow_pos (Fact.out : p.Prime).pos _
  have hp_sub1_q : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    linarith
  have hw1_pos : (0 : ℚ) < ((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) - (p : ℚ) ^ (((m : ℤ) - 3) / 2)) := by
    rw [hpow_z1, hpow_z2]
    have h2 : (p : ℚ) ^ ((m - 3) / 2) < (p : ℚ) ^ (m - 2) := by exact_mod_cast hlt_pow
    nlinarith
  have hw2_pos : (0 : ℚ) < ((p : ℚ) - 1) * (p : ℚ) ^ ((m : ℤ) - 2) := by
    rw [hpow_z1]
    have h2 : (0 : ℚ) < (p : ℚ) ^ (m - 2) := by positivity
    positivity
  have hw3_pos : (0 : ℚ) < ((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) + (p : ℚ) ^ (((m : ℤ) - 3) / 2)) := by
    rw [hpow_z1, hpow_z2]
    have h2 : (0 : ℚ) < (p : ℚ) ^ (m - 2) := by positivity
    have h3 : (0 : ℚ) < (p : ℚ) ^ ((m - 3) / 2) := by positivity
    nlinarith
  have hinj : Function.Injective (traceCodeMap p (D_Q Q)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    have hwt0 : hammingNorm (traceCodeMap p (D_Q Q) b) = 0 := by
      rw [LinearMap.mem_ker.mp hb, hammingNorm_zero]
    have hcnt0 : Multiset.count (0 : ℚ) (table1Multiset p m) = 1 := by
      simp only [table1Multiset, Multiset.count_add, Multiset.count_replicate, ↓reduceIte,
        ne_of_gt hw1_pos, ne_of_gt hw2_pos, ne_of_gt hw3_pos, add_zero]
    rw [← hwt_map, Multiset.count_map] at hcnt0
    have h0mem : (0 : F) ∈ Multiset.filter (fun x : F => (0 : ℚ) = (hammingNorm (traceCodeMap p (D_Q Q) x) : ℚ))
        (Finset.univ : Finset F).val := by
      simp [map_zero]
    have hbmem : b ∈ Multiset.filter (fun x : F => (0 : ℚ) = (hammingNorm (traceCodeMap p (D_Q Q) x) : ℚ))
        (Finset.univ : Finset F).val := by
      simp [hwt0]
    have hcard_f : (Finset.univ.filter (fun x : F => (0 : ℚ) = (hammingNorm (traceCodeMap p (D_Q Q) x) : ℚ))).card = 1 := by
      simpa [Finset.card_def, Finset.filter_val] using hcnt0
    exact Finset.card_le_one.mp hcard_f.le b (by simpa using hbmem) 0 (by simpa using h0mem)
  have hwm : weightMultiset (linearCodeD p (D_Q Q)) = table1Multiset p m := by
    rw [weightMultiset_of_inj (D_Q Q) hinj, hwt_map]
  refine ⟨hdq, finrank_linearCodeD_of_inj hcard (D_Q Q) hinj, ?_, hwm⟩
  -- 3-weight check
  let w₁ := (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2))
  let w₂ := (p - 1) * p ^ (m - 2)
  let w₃ := (p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2))
  have hwm' : weightMultiset (linearCodeD p (D_Q Q)) =
      Multiset.replicate 1 (0 : ℚ) +
      Multiset.replicate ((p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) / 2) (w₁ : ℚ) +
      Multiset.replicate (p ^ (m - 1) - 1) (w₂ : ℚ) +
      Multiset.replicate ((p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) / 2) (w₃ : ℚ) := by
    rw [hwm, table1Multiset, hpow_z1, hpow_z2]
    have hw1q : (w₁ : ℚ) = ((p : ℚ) - 1) * ((p : ℚ) ^ (m - 2) - (p : ℚ) ^ ((m - 3) / 2)) := by
      simp only [w₁, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hlt_pow.le,
        Nat.cast_pow, Nat.cast_one]
    have hw2q : (w₂ : ℚ) = ((p : ℚ) - 1) * (p : ℚ) ^ (m - 2) := by
      simp only [w₂, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_pow, Nat.cast_one]
    have hw3q : (w₃ : ℚ) = ((p : ℚ) - 1) * ((p : ℚ) ^ (m - 2) + (p : ℚ) ^ ((m - 3) / 2)) := by
      simp only [w₃, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_add, Nat.cast_pow,
        Nat.cast_one]
    rw [hw1q, hw2q, hw3q]
  have hle3 : w₃ ≤ Fintype.card (D_Q Q) := by
    rw [Fintype.card_coe, hdq]
    have hpow_eq : p ^ (m - 1) = p * p ^ (m - 2) := by rw [mul_comm, ← pow_succ]; congr 1; omega
    have hpow_le : (p - 1) * p ^ ((m - 3) / 2) + 1 ≤ p ^ (m - 2) := by
      have h1 : p ^ ((m - 3) / 2) * p ≤ p ^ (m - 2) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by obtain ⟨t, rfl⟩ := hm_odd; omega)
      have h2 : 1 ≤ p ^ ((m - 3) / 2) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      zify [(by omega : 1 ≤ p)] at h1 h2 ⊢
      nlinarith
    dsimp only [w₃]
    zify [(by omega : 1 ≤ p), Nat.one_le_pow (m - 1) p (Fact.out : p.Prime).pos] at hpow_eq hpow_le ⊢
    nlinarith
  have hlt12 : w₁ < w₂ := by
    dsimp only [w₁, w₂]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlt23 : w₂ < w₃ := by
    dsimp only [w₂, w₃]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlt_m1 : p ^ ((m - 1) / 2) < p ^ (m - 1) :=
    Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by obtain ⟨t, rfl⟩ := hm_odd; omega)
  have hp_sub1_ge2 : 2 ≤ p - 1 := by omega
  have hc1_pos : 0 < (p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) / 2 := by
    have h1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have : 2 ≤ (p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) :=
      calc 2 = 2 * 1 := by omega
        _ ≤ (p - 1) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) := Nat.mul_le_mul hp_sub1_ge2 (by omega)
    omega
  have hc2_pos : 0 < p ^ (m - 1) - 1 := by
    have : 1 < p ^ (m - 1) := by
      have h1 : p ^ 1 < p ^ (m - 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
      simp only [pow_one] at h1
      omega
    omega
  have hc3_pos : 0 < (p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) / 2 := by
    have h1 : 1 ≤ p ^ (m - 1) - p ^ ((m - 1) / 2) := by omega
    have : 2 ≤ (p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) :=
      calc 2 = 2 * 1 := by omega
        _ ≤ (p - 1) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) := Nat.mul_le_mul hp_sub1_ge2 h1
    omega
  have hw1_ge : 1 ≤ w₁ := by
    dsimp only [w₁]
    have h1 : 1 ≤ p ^ (m - 2) - p ^ ((m - 3) / 2) := by omega
    calc 1 ≤ 2 * 1 := by omega
      _ ≤ (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2)) := Nat.mul_le_mul hp_sub1_ge2 h1
  exact isTWeightCode_of_three_weights (linearCodeD p (D_Q Q))
    hw1_ge (by omega) (by omega) (by omega) (by omega) hle3
    (ne_of_lt hlt12) (ne_of_lt (lt_trans hlt12 hlt23)) (ne_of_lt hlt23)
    hc1_pos hc2_pos hc3_pos hwm'

/-- Intended regime of Theorem 2 (even m >= 4, or m = 2 with ε = 1). -/
lemma main_even_nonempty {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hm_even : Even m) (hm_pos : 0 < m)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (Q : QuadraticForm (ZMod p) F) (hbent : IsBent p m Q)
    (ε : ℤ) (hε : (ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q))
    (hnondeg : 4 ≤ m ∨ ε = 1) :
    ((D_Q Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
    Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
    weightMultiset (linearCodeD p (D_Q Q)) = table2Multiset p m ε := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hodd
  have hm2 : 2 ≤ m := by obtain ⟨t, rfl⟩ := hm_even; omega
  have hdq := (prove_claim_3 p m hodd hm_pos F hcard Q hbent).2 hm_even ε hε
  have hnb := (prove_claim_4 p m hodd hm_pos F hcard Q hbent).1 hm_even ε hε
  have hwt_map : (Finset.univ : Finset F).val.map (fun b => (hammingNorm (traceCodeMap p (D_Q Q) b) : ℚ)) =
      table2Multiset p m ε := by
    have hsub_map : (Finset.univ : Finset F).val.map
          (fun b => (hammingNorm (traceCodeMap p (D_Q Q) b) : ℚ)) =
        ((Finset.univ : Finset F).val.map (fun b => (N_b Q b : ℚ))).map
          (fun t => ((D_Q Q).card : ℚ) - t) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun b _ => ?_
      have hle : N_b Q b ≤ (D_Q Q).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [D_Qb, D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      simp only [Function.comp_apply, hammingNorm_traceCodeMap_DQ, Nat.cast_sub hle]
    rw [hsub_map, hnb, nbEvenMultiset]
    have hdq_q : ((D_Q Q).card : ℚ) =
        (p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1 := by
      exact_mod_cast hdq
    have hpow_rel : (p : ℚ) ^ (m - 1) = (p : ℚ) * (p : ℚ) ^ (m - 2) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    simp only [Multiset.map_add, Multiset.map_replicate, hdq_q, table2Multiset]
    have e1 : (p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1 -
        ((p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1) = 0 := by ring
    have e2 : (p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1 -
        ((p : ℚ) ^ (m - 2) - 1) =
        ((p : ℚ) - 1) * ((p : ℚ) ^ (m - 2) + (ε : ℚ) * (p : ℚ) ^ ((m - 2) / 2)) := by
      rw [hpow_rel]; ring
    have e3 : (p : ℚ) ^ (m - 1) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1 -
        ((p : ℚ) ^ (m - 2) + (ε : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ ((m - 2) / 2) - 1) =
        ((p : ℚ) - 1) * (p : ℚ) ^ (m - 2) := by
      rw [hpow_rel]; ring
    rw [e1, e2, e3]
    abel
  have hp_sub1_q : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    linarith
  have hw1_pos : (0 : ℚ) < ((p : ℚ) - 1) * (p : ℚ) ^ (m - 2) := by
    have h2 : (0 : ℚ) < (p : ℚ) ^ (m - 2) := by positivity
    positivity
  have hw2_pos : (0 : ℚ) < ((p : ℚ) - 1) * ((p : ℚ) ^ (m - 2) + (ε : ℚ) * (p : ℚ) ^ ((m - 2) / 2)) := by
    have h2 : (0 : ℚ) < (p : ℚ) ^ (m - 2) + (ε : ℚ) * (p : ℚ) ^ ((m - 2) / 2) := by
      rcases hnondeg with hm4 | rfl
      · have hlt : p ^ ((m - 2) / 2) < p ^ (m - 2) :=
          Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        have hlt_q : (p : ℚ) ^ ((m - 2) / 2) < (p : ℚ) ^ (m - 2) := by exact_mod_cast hlt
        have hpos_q : (0 : ℚ) < (p : ℚ) ^ ((m - 2) / 2) := by positivity
        rcases hε with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · push_cast; linarith
        · push_cast; linarith
      · have ha : (0 : ℚ) < (p : ℚ) ^ (m - 2) := by positivity
        have hb : (0 : ℚ) < (p : ℚ) ^ ((m - 2) / 2) := by positivity
        push_cast; linarith
    positivity
  have hinj : Function.Injective (traceCodeMap p (D_Q Q)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    have hwt0 : hammingNorm (traceCodeMap p (D_Q Q) b) = 0 := by
      rw [LinearMap.mem_ker.mp hb, hammingNorm_zero]
    have hcnt0 : Multiset.count (0 : ℚ) (table2Multiset p m ε) = 1 := by
      simp only [table2Multiset, Multiset.count_add, Multiset.count_replicate, ↓reduceIte,
        ne_of_gt hw1_pos, ne_of_gt hw2_pos, add_zero]
    rw [← hwt_map, Multiset.count_map] at hcnt0
    have h0mem : (0 : F) ∈ Multiset.filter (fun x : F => (0 : ℚ) = (hammingNorm (traceCodeMap p (D_Q Q) x) : ℚ))
        (Finset.univ : Finset F).val := by simp [map_zero]
    have hbmem : b ∈ Multiset.filter (fun x : F => (0 : ℚ) = (hammingNorm (traceCodeMap p (D_Q Q) x) : ℚ))
        (Finset.univ : Finset F).val := by simp [hwt0]
    have hcard_f : (Finset.univ.filter (fun x : F => (0 : ℚ) = (hammingNorm (traceCodeMap p (D_Q Q) x) : ℚ))).card = 1 := by
      simpa [Finset.card_def, Finset.filter_val] using hcnt0
    exact Finset.card_le_one.mp hcard_f.le b (by simpa using hbmem) 0 (by simpa using h0mem)
  exact ⟨hdq, finrank_linearCodeD_of_inj hcard (D_Q Q) hinj,
    by rw [weightMultiset_of_inj (D_Q Q) hinj, hwt_map]⟩

/-- Punctured code relation: for 0 ∉ D, card and Hamming weights divide by (p - 1). -/
lemma punctured_card_and_weight {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {D Dbar : Finset F} (h0 : (0 : F) ∉ D) (hpb : IsPuncturedBase p D Dbar) :
    D.card = (p - 1) * Dbar.card ∧
    ∀ b : F, hammingNorm (traceCodeMap p D b) = (p - 1) * hammingNorm (traceCodeMap p Dbar b) := by
  have hunit_card : (Finset.univ.filter (fun y : ZMod p => y ≠ 0)).card = p - 1 := by
    have : Finset.univ.filter (fun y : ZMod p => y ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
      ext y; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hbij_gen : ∀ (P : F → Prop) [DecidablePred P], (∀ (y : ZMod p) (z : F), y ≠ 0 →
        (P (algebraMap (ZMod p) F y * z) ↔ P z)) →
      (D.filter P).card = (p - 1) * (Dbar.filter P).card := by
    intro P _ hP
    rw [← hunit_card, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun yz _ => algebraMap (ZMod p) F yz.1 * yz.2) ?_ ?_ ?_
    · rintro ⟨y, z⟩ hyz
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
      exact ⟨(hpb.1 _).mpr ⟨y, z, hyz.1, hyz.2.1, rfl⟩, (hP y z hyz.1).mpr hyz.2.2⟩
    · rintro ⟨y1, z1⟩ h1 ⟨y2, z2⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      by_cases hz : z1 = z2
      · subst hz
        have hz0 : z1 ≠ 0 := by
          intro hzero; subst hzero
          exact h0 ((hpb.1 0).mpr ⟨1, 0, one_ne_zero, h1.2.1, by simp⟩)
        have hm : algebraMap (ZMod p) F y1 = algebraMap (ZMod p) F y2 := mul_right_cancel₀ hz0 heq
        exact Prod.ext ((algebraMap (ZMod p) F).injective hm) rfl
      · exfalso
        have hrel : z1 = algebraMap (ZMod p) F (y1⁻¹ * y2) * z2 := by
          calc z1 = algebraMap (ZMod p) F (y1⁻¹ * y1) * z1 := by
                rw [inv_mul_cancel₀ h1.1, map_one, one_mul]
            _ = algebraMap (ZMod p) F y1⁻¹ * (algebraMap (ZMod p) F y1 * z1) := by
                rw [map_mul, mul_assoc]
            _ = algebraMap (ZMod p) F y1⁻¹ * (algebraMap (ZMod p) F y2 * z2) := by rw [heq]
            _ = algebraMap (ZMod p) F (y1⁻¹ * y2) * z2 := by rw [map_mul, mul_assoc]
        exact hpb.2 z1 h1.2.1 z2 h2.2.1 hz (y1⁻¹ * y2) (mul_ne_zero (inv_ne_zero h1.1) h2.1) hrel
    · intro x hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨y, z, hy0, hzmem, rfl⟩ := (hpb.1 x).mp hx.1
      refine ⟨(y, z), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy0, hzmem, (hP y z hy0).mp hx.2⟩
  constructor
  · have h := hbij_gen (fun _ => True) (fun _ _ _ => Iff.rfl)
    simpa using h
  · intro b
    have hwt_filter : ∀ (S : Finset F), hammingNorm (traceCodeMap p S b) =
        (S.filter (fun x => Algebra.trace (ZMod p) F (b * x) ≠ 0)).card := by
      intro S
      rw [hammingNorm]
      refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact ⟨d.2, hd⟩
      · intro d1 _ d2 _ h; exact Subtype.ext h
      · intro x hx
        simp only [Finset.mem_filter] at hx
        exact ⟨⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
    rw [hwt_filter D, hwt_filter Dbar]
    refine hbij_gen (fun x => Algebra.trace (ZMod p) F (b * x) ≠ 0) (fun y z hy => by
      have htr : Algebra.trace (ZMod p) F (b * (algebraMap (ZMod p) F y * z)) =
          y * Algebra.trace (ZMod p) F (b * z) := by
        have hcomm : b * (algebraMap (ZMod p) F y * z) = y • (b * z) := by
          rw [Algebra.smul_def]; ring
        rw [hcomm, map_smul, smul_eq_mul]
      rw [htr]
      simp [mul_eq_zero, hy])

lemma punctured_even_nonempty {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hm_even : Even m) (hm_pos : 0 < m)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ m) (Q : QuadraticForm (ZMod p) F) (hbent : IsBent p m Q)
    (ε : ℤ) (hε : (ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q))
    (hnondeg : 4 ≤ m ∨ ε = 1)
    (Dbar : Finset F) (hpb : IsPuncturedBase p (D_Q Q) Dbar) :
    (p - 1) * Dbar.card = (D_Q Q).card ∧
    Module.finrank (ZMod p) (linearCodeD p Dbar) = m ∧
    weightMultiset (linearCodeD p Dbar) = table4Multiset p m ε := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hodd
  have h0not : (0 : F) ∉ D_Q Q := by simp [D_Q]
  obtain ⟨hcard_rel, hwt_rel⟩ := punctured_card_and_weight h0not hpb
  obtain ⟨hdq, hdim_full, hwm_full⟩ := main_even_nonempty hodd hm_even hm_pos hcard Q hbent ε hε hnondeg
  have hinj_full : Function.Injective (traceCodeMap p (D_Q Q)) := by
    have hdimF : Module.finrank (ZMod p) F = m := finrank_eq_of_card_eq_pow hcard
    have hker : Module.finrank (ZMod p) (LinearMap.ker (traceCodeMap p (D_Q Q))) = 0 := by
      have h := LinearMap.finrank_range_add_finrank_ker (traceCodeMap p (D_Q Q))
      change Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) +
        Module.finrank (ZMod p) (LinearMap.ker (traceCodeMap p (D_Q Q))) = Module.finrank (ZMod p) F at h
      omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp hker
  have hinj_bar : Function.Injective (traceCodeMap p Dbar) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    have hwb0 : hammingNorm (traceCodeMap p Dbar b) = 0 := by
      rw [LinearMap.mem_ker.mp hb, hammingNorm_zero]
    have hwf0 : hammingNorm (traceCodeMap p (D_Q Q) b) = 0 := by
      rw [hwt_rel b, hwb0, mul_zero]
    have hcb0 : traceCodeMap p (D_Q Q) b = 0 := hammingNorm_eq_zero.mp hwf0
    exact hinj_full (by simpa using hcb0)
  refine ⟨hcard_rel.symm, finrank_linearCodeD_of_inj hcard Dbar hinj_bar, ?_⟩
  rw [weightMultiset_of_inj Dbar hinj_bar]
  have hp1_ne : ((p : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  have hmap_scale : (Finset.univ : Finset F).val.map (fun b => (hammingNorm (traceCodeMap p Dbar b) : ℚ)) =
      (weightMultiset (linearCodeD p (D_Q Q))).map (fun w => w / ((p : ℚ) - 1)) := by
    rw [weightMultiset_of_inj (D_Q Q) hinj_full, Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp_apply, hwt_rel b, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one]
    field_simp [hp1_ne]
  rw [hmap_scale, hwm_full, table2Multiset, table4Multiset]
  simp only [Multiset.map_add, Multiset.map_replicate, zero_div]
  have e1 : ((p : ℚ) - 1) * (p : ℚ) ^ (m - 2) / ((p : ℚ) - 1) = (p : ℚ) ^ (m - 2) := by
    field_simp [hp1_ne]
  have e2 : ((p : ℚ) - 1) * ((p : ℚ) ^ (m - 2) + (ε : ℚ) * (p : ℚ) ^ ((m - 2) / 2)) / ((p : ℚ) - 1) =
      (p : ℚ) ^ (m - 2) + (ε : ℚ) * (p : ℚ) ^ ((m - 2) / 2) := by
    field_simp [hp1_ne]
  rw [e1, e2]

/-- Griesmer bound for linear codes over ZMod p: n >= sum_{i=0}^{k-1} ceil(d / p^i). -/
def griesmerSum (q k d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (d + q ^ i - 1) / q ^ i

lemma ceil_div_div_eq (q a b : ℕ) (hq : 0 < q) (hb : 0 < b) :
    (((a + q - 1) / q) + b - 1) / b = (a + (q * b) - 1) / (q * b) := by
  by_cases ha : a = 0
  · subst ha
    have h1 : (0 + q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : (0 + q * b - 1) / (q * b) = 0 := Nat.div_eq_of_lt (by have := Nat.mul_pos hq hb; omega)
    rw [h1, h2, h3]
  · have ha1 : 1 ≤ a := by omega
    have h1 : (a + q - 1) / q = (a - 1) / q + 1 := by
      have : a + q - 1 = (a - 1) + q := by omega
      rw [this, Nat.add_div_right _ hq]
    have h2 : ((a - 1) / q + 1 + b - 1) / b = ((a - 1) / q) / b + 1 := by
      rw [add_right_comm ((a - 1) / q) 1 b, Nat.add_sub_cancel, Nat.add_div_right _ hb]
    have h3 : (a + q * b - 1) / (q * b) = (a - 1) / (q * b) + 1 := by
      have hqb : 0 < q * b := Nat.mul_pos hq hb
      have : a + q * b - 1 = (a - 1) + q * b := by omega
      rw [this, Nat.add_div_right _ hqb]
    rw [h1, h2, h3, Nat.div_div_eq_div_mul]

lemma griesmerSum_succ (q k d : ℕ) (hq : 0 < q) :
    griesmerSum q (k + 1) d = d + griesmerSum q k ((d + q - 1) / q) := by
  rw [griesmerSum, Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel, Nat.div_one, add_comm]
  congr 1
  rw [griesmerSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ', ← ceil_div_div_eq q d (q ^ i) hq (pow_pos hq i)]

lemma griesmer_bound {p : ℕ} [Fact p.Prime] :
    ∀ (k : ℕ) {n d : ℕ} (C : Submodule (ZMod p) (Fin n → ZMod p)),
    Module.finrank (ZMod p) C = k →
    1 ≤ d →
    (∀ c : C, c.1 ≠ 0 → d ≤ hammingNorm c.1) →
    griesmerSum p k d ≤ n := by
  intro k
  induction k with
  | zero =>
    intro n d C _ _ _
    simp [griesmerSum]
  | succ k ih =>
    intro n d C hk hd hmin
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    -- Pick a nonzero codeword of minimal weight d0 >= d
    have hne_bot : C ≠ ⊥ := by
      intro h0; rw [h0, finrank_bot] at hk; omega
    have hex_nz : ∃ c : C, c.1 ≠ 0 := by
      obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨⟨x, hxC⟩, hx0⟩
    let S_nz := (Finset.univ : Finset C).filter (fun c => c.1 ≠ 0)
    have hS_ne : S_nz.Nonempty := by
      obtain ⟨c, hc⟩ := hex_nz; exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
    obtain ⟨c0, hc0_mem, hc0_min⟩ := Finset.exists_min_image S_nz (fun c : C => hammingNorm c.1) hS_ne
    have hc0_ne : c0.1 ≠ 0 := (Finset.mem_filter.mp hc0_mem).2
    let d0 := hammingNorm c0.1
    have hd_le_d0 : d ≤ d0 := hmin c0 hc0_ne
    have hd0_le_n : d0 ≤ n := by
      have : hammingNorm c0.1 ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      simpa using this
    -- Project onto the complement of support of c0
    let compSupp : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => c0.1 i = 0)
    have hcomp_card : compSupp.card = n - d0 := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => c0.1 i ≠ 0)) compSupp := by
        rw [Finset.disjoint_left]
        intro i h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : (Finset.univ.filter (fun i : Fin n => c0.1 i ≠ 0)) ∪ compSupp = Finset.univ := by
        ext i; simp only [compSupp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hadd : d0 + compSupp.card = n := by
        change (Finset.univ.filter (fun i : Fin n => c0.1 i ≠ 0)).card + compSupp.card = n
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    let eComp : Fin (n - d0) ≃ compSupp := (Fintype.equivFinOfCardEq (by simp [hcomp_card])).symm
    let proj : C →ₗ[ZMod p] (Fin (n - d0) → ZMod p) :=
      { toFun := fun v j => v.1 (eComp j).1
        map_add' := fun v1 v2 => by ext j; rfl
        map_smul' := fun a v => by ext j; rfl }
    -- Weight lower bound on residual code: for any v not in span{c0}, p * wt(proj v) >= d0
    have hres_wt : ∀ v : C, (∀ a : ZMod p, v ≠ a • c0) →
        (d0 + p - 1) / p ≤ hammingNorm (proj v) := by
      intro v hv
      have hsum_ge : p * d0 ≤ ∑ a : ZMod p, hammingNorm (v.1 - a • c0.1) := by
        calc p * d0 = ∑ _a : ZMod p, d0 := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
          _ ≤ ∑ a : ZMod p, hammingNorm (v.1 - a • c0.1) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hne : (v - a • c0).1 ≠ 0 := by
                intro h0; exact hv a (sub_eq_zero.mp (Subtype.ext h0))
              exact hc0_min (v - a • c0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hsum_eq : ∑ a : ZMod p, hammingNorm (v.1 - a • c0.1) =
          (p - 1) * d0 + p * hammingNorm (proj v) := by
        simp only [hammingNorm]
        have hswap : ∑ a : ZMod p, (Finset.univ.filter (fun i : Fin n => (v.1 - a • c0.1) i ≠ 0)).card =
            ∑ i : Fin n, (Finset.univ.filter (fun a : ZMod p => v.1 i - a * c0.1 i ≠ 0)).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          rfl
        rw [hswap]
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => c0.1 i ≠ 0)) compSupp := by
          rw [Finset.disjoint_left]
          intro i h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : (Finset.univ.filter (fun i : Fin n => c0.1 i ≠ 0)) ∪ compSupp = Finset.univ := by
          ext i; simp only [compSupp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · have hterm1 : ∀ i ∈ Finset.univ.filter (fun i : Fin n => c0.1 i ≠ 0),
              (Finset.univ.filter (fun a : ZMod p => v.1 i - a * c0.1 i ≠ 0)).card = p - 1 := by
            intro i hi
            have hci : c0.1 i ≠ 0 := (Finset.mem_filter.mp hi).2
            have heq : Finset.univ.filter (fun a : ZMod p => v.1 i - a * c0.1 i ≠ 0) =
                Finset.univ.erase (v.1 i * (c0.1 i)⁻¹) := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
                ne_eq, sub_eq_zero]
              constructor
              · intro h heq; apply h; rw [heq, mul_assoc, inv_mul_cancel₀ hci, mul_one]
              · intro h heq; apply h; rw [heq, mul_assoc, mul_inv_cancel₀ hci, mul_one]
            rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
          rw [Finset.sum_congr rfl hterm1, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
        · have hterm2 : ∀ i ∈ compSupp,
              (Finset.univ.filter (fun a : ZMod p => v.1 i - a * c0.1 i ≠ 0)).card =
              if v.1 i ≠ 0 then p else 0 := by
            intro i hi
            have hci : c0.1 i = 0 := (Finset.mem_filter.mp hi).2
            simp only [hci, mul_zero, sub_zero]
            by_cases hvi : v.1 i ≠ 0
            · simp [hvi, ZMod.card]
            · simp [hvi]
          rw [Finset.sum_congr rfl hterm2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          congr 1
          refine Finset.card_bij (fun i hi => eComp.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            change v.1 (eComp (eComp.symm ⟨i, hi.1⟩)).1 ≠ 0
            rw [eComp.apply_symm_apply]; exact hi.2
          · intro i1 h1 i2 h2 heq
            have hsub := eComp.symm.injective heq
            exact congrArg Subtype.val hsub
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨(eComp j).1, Finset.mem_filter.mpr ⟨(eComp j).2, hj⟩, ?_⟩
            simpa using eComp.symm_apply_apply j
      have hmul : d0 ≤ p * hammingNorm (proj v) := by
        zify [(by omega : 1 ≤ p)] at hsum_ge hsum_eq ⊢
        linarith
      have hdiv : (d0 + p - 1) / p ≤ (p * hammingNorm (proj v) + p - 1) / p :=
        Nat.div_le_div_right (by omega)
      have hrhs : (p * hammingNorm (proj v) + p - 1) / p = hammingNorm (proj v) := by
        have h1 : p * hammingNorm (proj v) + p - 1 = (p - 1) + p * hammingNorm (proj v) := by omega
        rw [h1, mul_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
      omega
    -- Ker proj = span {c0} (dimension 1), so range proj has dimension k
    have hker_eq : LinearMap.ker proj = Submodule.span (ZMod p) {c0} := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hker
        by_contra hnot
        push Not at hnot
        have hwt := hres_wt v (fun a => Ne.symm (hnot a))
        rw [hker, hammingNorm_zero] at hwt
        have hpos : 1 ≤ (d0 + p - 1) / p := by
          have : p ≤ d0 + p - 1 := by omega
          exact Nat.div_pos this hp
        omega
      · rintro ⟨a, rfl⟩
        ext j
        change a * c0.1 (eComp j).1 = 0
        have hci : c0.1 (eComp j).1 = 0 := (Finset.mem_filter.mp (eComp j).2).2
        rw [hci, mul_zero]
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker proj) = 1 := by
      rw [hker_eq]
      exact finrank_span_singleton (fun h => hc0_ne (congrArg Subtype.val h))
    have hrange_dim : Module.finrank (ZMod p) (LinearMap.range proj) = k := by
      have h := LinearMap.finrank_range_add_finrank_ker proj
      rw [hk, hker_dim] at h
      omega
    have hmin_res : ∀ w : LinearMap.range proj, w.1 ≠ 0 → (d0 + p - 1) / p ≤ hammingNorm w.1 := by
      intro w hw0
      obtain ⟨v, hv⟩ := w.2
      rw [← hv]
      refine hres_wt v (fun a ha => ?_)
      apply hw0
      rw [← hv, ha, map_smul]
      have hc0_ker : proj c0 = 0 := by
        rw [← LinearMap.mem_ker, hker_eq]; exact Submodule.subset_span (Set.mem_singleton c0)
      rw [hc0_ker, smul_zero]
    have hpos_d1 : 1 ≤ (d0 + p - 1) / p := Nat.div_pos (by omega) hp
    have hih := ih (LinearMap.range proj) hrange_dim hpos_d1 hmin_res
    have hmono : griesmerSum p k ((d + p - 1) / p) ≤ griesmerSum p k ((d0 + p - 1) / p) := by
      refine Finset.sum_le_sum fun i _ => Nat.div_le_div_right ?_
      have : (d + p - 1) / p ≤ (d0 + p - 1) / p := Nat.div_le_div_right (by omega)
      omega
    rw [griesmerSum_succ p k d hp]
    omega

/-- Quadratic form helper for Tr_1^m(c * x^(p^j + 1)). -/
noncomputable def traceMonomialQuad {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (c : F) (j : ℕ) : QuadraticForm (ZMod p) F :=
  QuadraticMap.ofPolar
    (fun x => Algebra.trace (ZMod p) F (c * x ^ (p ^ j + 1)))
    (fun a x => by
      have ha : (algebraMap (ZMod p) F a) ^ (p ^ j) = algebraMap (ZMod p) F a := by
        rw [← map_pow]
        congr 1
        induction j with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
      have hsmul : c * (a • x) ^ (p ^ j + 1) = (a * a) • (c * x ^ (p ^ j + 1)) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_pow, pow_add, pow_one, ha, pow_add, pow_one]
        ring
      rw [hsmul, map_smul])
    (fun x x' y => by
      haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have hpol : ∀ u v : F, QuadraticMap.polar (fun z => Algebra.trace (ZMod p) F (c * z ^ (p ^ j + 1))) u v =
          Algebra.trace (ZMod p) F (c * (u ^ (p ^ j) * v + u * v ^ (p ^ j))) := by
        intro u v
        unfold QuadraticMap.polar
        rw [← map_sub, ← map_sub]
        congr 1
        rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow]
        ring
      rw [hpol (x + x') y, hpol x y, hpol x' y, ← map_add]
      congr 1
      rw [add_pow_char_pow]
      ring)
    (fun a x y => by
      haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      have ha : (algebraMap (ZMod p) F a) ^ (p ^ j) = algebraMap (ZMod p) F a := by
        rw [← map_pow]
        congr 1
        induction j with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
      have hpol : ∀ u v : F, QuadraticMap.polar (fun z => Algebra.trace (ZMod p) F (c * z ^ (p ^ j + 1))) u v =
          Algebra.trace (ZMod p) F (c * (u ^ (p ^ j) * v + u * v ^ (p ^ j))) := by
        intro u v
        unfold QuadraticMap.polar
        rw [← map_sub, ← map_sub]
        congr 1
        rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow]
        ring
      rw [hpol (a • x) y, hpol x y, ← map_smul]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ha]
      ring)

@[simp]
lemma traceMonomialQuad_apply {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (c : F) (j : ℕ) (x : F) :
    traceMonomialQuad c j x = Algebra.trace (ZMod p) F (c * x ^ (p ^ j + 1)) := rfl

lemma trace_pow_p_eq {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] (x : F) :
    Algebra.trace (ZMod p) F (x ^ p) = Algebra.trace (ZMod p) F x := by
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  apply (algebraMap (ZMod p) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow]
  simp only [Nat.card_eq_fintype_card, ZMod.card]
  let m := Module.finrank (ZMod p) F
  have hm : 0 < m := Module.finrank_pos
  have hcard : Fintype.card F = p ^ m := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    simpa [ZMod.card] using this
  have hfrobm : ∀ z : F, z ^ (p ^ m) = z := by
    intro z
    rw [← hcard]
    exact FiniteField.pow_card z
  have hsum_eq : ∑ i ∈ Finset.range m, (x ^ p) ^ (p ^ i) = ∑ i ∈ Finset.range m, x ^ (p ^ i) := by
    have h1 : ∀ i : ℕ, (x ^ p) ^ (p ^ i) = x ^ (p ^ (i + 1)) := by
      intro i; rw [← pow_mul, pow_succ']
    simp_rw [h1]
    have hsucc : ∑ i ∈ Finset.range m, x ^ (p ^ (i + 1)) + x ^ (p ^ 0) =
        ∑ i ∈ Finset.range (m + 1), x ^ (p ^ i) := by
      rw [Finset.sum_range_succ', add_comm]
    have hlast : ∑ i ∈ Finset.range (m + 1), x ^ (p ^ i) =
        ∑ i ∈ Finset.range m, x ^ (p ^ i) + x ^ (p ^ m) := Finset.sum_range_succ _ _
    have h0 : x ^ (p ^ 0) = x := by simp
    rw [hfrobm x] at hlast
    rw [h0] at hsucc
    linear_combination hsucc + hlast
  exact hsum_eq

lemma trace_pow_p_pow_eq {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] (k : ℕ) (x : F) :
    Algebra.trace (ZMod p) F (x ^ (p ^ k)) = Algebra.trace (ZMod p) F x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, trace_pow_p_eq, ih]

/-- Kasami Bent function helper: Q(x) = Tr(c * x^(p^h + 1)) with m = 2h and c + c^(p^h) != 0
    is Bent, has |D_Q| = p^(m-1) - (p-1)*p^((m-2)/2) - 1, and is Type III (ε = -1). -/
lemma kasami_bent_and_typeIII {p h : ℕ} [Fact p.Prime] (hodd : Odd p) (hh : 0 < h)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ (2 * h))
    {c : F} (hc : c + c ^ (p ^ h) ≠ 0) :
    let Q := traceMonomialQuad c h
    IsBent p (2 * h) Q ∧
    IsFullRankTypeIII p (2 * h) Q ∧
    ((D_Q Q).card : ℤ) = (p : ℤ) ^ (2 * h - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ (h - 1) - 1 := by
  intro Q
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hm_pos : 0 < 2 * h := by omega
  have hm_even : Even (2 * h) := ⟨h, by omega⟩
  have hm_dim : Module.finrank (ZMod p) F = 2 * h := finrank_eq_of_card_eq_pow hcard
  have hfrob2h : ∀ z : F, z ^ (p ^ (2 * h)) = z := by
    intro z; rw [← hcard]; exact FiniteField.pow_card z
  have hbent : IsBent p (2 * h) Q := by
    rw [isBent_iff_quadRank_eq hodd hcard Q]
    have hrad_bot : quadRadical Q = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [mem_quadRadical_iff] at hy
      have hpol : ∀ x : F, Algebra.trace (ZMod p) F (x * ((c + c ^ (p ^ h)) * y ^ (p ^ h))) = 0 := by
        intro x
        have h1 : QuadraticMap.polar Q x y =
            Algebra.trace (ZMod p) F (c * x ^ (p ^ h) * y + c * x * y ^ (p ^ h)) := by
          unfold QuadraticMap.polar
          simp only [Q, traceMonomialQuad_apply]
          rw [← map_sub, ← map_sub]
          congr 1
          rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow]
          ring
        have h2 : Algebra.trace (ZMod p) F (c * x ^ (p ^ h) * y) =
            Algebra.trace (ZMod p) F (c ^ (p ^ h) * x * y ^ (p ^ h)) := by
          rw [← trace_pow_p_pow_eq h (c * x ^ (p ^ h) * y), mul_pow, mul_pow, ← pow_mul,
            ← pow_add, show h + h = 2 * h by omega, hfrob2h]
        have hyx := hy x
        rw [h1, map_add, h2, ← map_add] at hyx
        have hrw : c ^ (p ^ h) * x * y ^ (p ^ h) + c * x * y ^ (p ^ h) =
            x * ((c + c ^ (p ^ h)) * y ^ (p ^ h)) := by ring
        rwa [hrw] at hyx
      have hzero : (c + c ^ (p ^ h)) * y ^ (p ^ h) = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := trace_zmod_nondegenerate (p := p) hne
        rw [mul_comm] at hx
        exact hx (hpol x)
      have hy_pow : y ^ (p ^ h) = 0 := (mul_eq_zero.mp hzero).resolve_left hc
      exact eq_zero_of_pow_eq_zero hy_pow
    rw [quadRank, hm_dim, hrad_bot, finrank_bot, Nat.sub_zero]
  -- Count |D_Q| directly using the subfield K = {z : F | z^(p^h) = z}
  let K : Subfield F :=
    { carrier := {z : F | z ^ (p ^ h) = z}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [add_pow_char_pow, ha, hb]
      zero_mem' := by
        change (0 : F) ^ (p ^ h) = 0
        exact zero_pow (pow_ne_zero h (Fact.out : p.Prime).ne_zero)
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        have hodd_pow : Odd (p ^ h) := Odd.pow hodd
        rw [hodd_pow.neg_pow, ha]
      inv_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq] at ha ⊢; rw [inv_pow, ha] }
  -- Count K using cyclic group Fˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = p ^ (2 * h) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hpow_inj_lt : ∀ a b : ℕ, a < orderOf g → b < orderOf g → g ^ a = g ^ b → a = b := by
    intro a b ha hb heq
    wlog hab : a ≤ b generalizing a b
    · exact (this b a hb ha heq.symm (by omega)).symm
    have h1 : g ^ (b - a) = 1 := by
      have hmul : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, heq]
      exact mul_left_cancel hmul
    have hdvd : orderOf g ∣ b - a := orderOf_dvd_of_pow_eq_one h1
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have : orderOf g ≤ orderOf g * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hkne)
      omega
    subst hk0; simp at hk; omega
  have hph1_dvd : p ^ h - 1 ∣ p ^ (2 * h) - 1 := by
    refine ⟨p ^ h + 1, ?_⟩
    have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    zify [h1, Nat.one_le_pow (2 * h) p (Fact.out : p.Prime).pos]
    have : (p : ℤ) ^ (2 * h) = (p : ℤ) ^ h * (p : ℤ) ^ h := by rw [← pow_add]; congr 1; omega
    linarith
  have hK_units : (Finset.univ.filter (fun u : Fˣ => (u : F) ^ (p ^ h) = (u : F))).card = p ^ h - 1 := by
    have hiff : ∀ u : Fˣ, ((u : F) ^ (p ^ h) = (u : F)) ↔ u ^ (p ^ h - 1) = 1 := by
      intro u
      have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      constructor
      · intro hu
        apply Units.ext
        have hmul : (u : F) ^ (p ^ h - 1) * (u : F) = 1 * (u : F) := by
          rw [← pow_succ, Nat.sub_add_cancel h1, one_mul]; exact hu
        exact mul_right_cancel₀ u.ne_zero (by simpa using hmul)
      · intro hu
        have h2 : (u : F) ^ (p ^ h - 1) = 1 := by simpa using congrArg Units.val hu
        calc (u : F) ^ (p ^ h) = (u : F) ^ (p ^ h - 1) * (u : F) := by
              rw [← pow_succ, Nat.sub_add_cancel h1]
          _ = (u : F) := by rw [h2, one_mul]
    have heq_f : Finset.univ.filter (fun u : Fˣ => (u : F) ^ (p ^ h) = (u : F)) =
        (Finset.range (p ^ h - 1)).image (fun i => g ^ ((p ^ h + 1) * i)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hu
        obtain ⟨k, hk⟩ := (Subgroup.mem_zpowers_iff.mp (hg u))
        have hpos_ord : 0 < orderOf g := orderOf_pos g
        let r : ℕ := (k % (orderOf g : ℤ)).toNat
        have hr_lt : r < p ^ (2 * h) - 1 := by
          have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hpos_ord)
          have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hpos_ord.ne')
          omega
        have hu_eq : g ^ r = u := by
          rw [← hk]
          have hmod : (r : ℤ) = k % (orderOf g : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hpos_ord.ne'))
          rw [← zpow_natCast, hmod, zpow_mod_orderOf]
        rw [← hu_eq, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord_g] at hu
        have hprod : p ^ (2 * h) - 1 = (p ^ h + 1) * (p ^ h - 1) := by
          have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          zify [h1, Nat.one_le_pow (2 * h) p (Fact.out : p.Prime).pos]
          have : (p : ℤ) ^ (2 * h) = (p : ℤ) ^ h * (p : ℤ) ^ h := by rw [← pow_add]; congr 1; omega
          linarith
        rw [hprod] at hu
        have hph1_pos : 0 < p ^ h - 1 := by
          have : 1 < p ^ h := one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.ne'
          omega
        have hdvd_r : p ^ h + 1 ∣ r := (Nat.mul_dvd_mul_iff_right hph1_pos).mp hu
        obtain ⟨i, hi⟩ := hdvd_r
        refine ⟨i, ?_, by rw [← hi, hu_eq]⟩
        rw [hprod] at hr_lt
        rw [hi] at hr_lt
        exact Nat.lt_of_mul_lt_mul_left hr_lt
      · rintro ⟨i, _, rfl⟩
        rw [← pow_mul, mul_assoc, mul_comm i, ← mul_assoc]
        have hprod : (p ^ h + 1) * (p ^ h - 1) = p ^ (2 * h) - 1 := by
          have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          zify [h1, Nat.one_le_pow (2 * h) p (Fact.out : p.Prime).pos]
          have : (p : ℤ) ^ (2 * h) = (p : ℤ) ^ h * (p : ℤ) ^ h := by rw [← pow_add]; congr 1; omega
          linarith
        rw [hprod, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
    rw [heq_f, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hprod : p ^ (2 * h) - 1 = (p ^ h + 1) * (p ^ h - 1) := by
      have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      zify [h1, Nat.one_le_pow (2 * h) p (Fact.out : p.Prime).pos]
      have : (p : ℤ) ^ (2 * h) = (p : ℤ) ^ h * (p : ℤ) ^ h := by rw [← pow_add]; congr 1; omega
      linarith
    have hlt_i : (p ^ h + 1) * i < orderOf g := by
      rw [hord_g, hprod]; exact Nat.mul_lt_mul_of_pos_left hi (by omega)
    have hlt_j : (p ^ h + 1) * j < orderOf g := by
      rw [hord_g, hprod]; exact Nat.mul_lt_mul_of_pos_left hj (by omega)
    have hmul_eq := hpow_inj_lt _ _ hlt_i hlt_j hij
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
  have hK_card : Fintype.card K = p ^ h := by
    have hbij : (Finset.univ.erase (0 : K)).card =
        (Finset.univ.filter (fun u : Fˣ => (u : F) ^ (p ^ h) = (u : F))).card := by
      refine Finset.card_bij (fun z hz => Units.mk0 z.1 (fun h0 => (Finset.mem_erase.mp hz).1 (Subtype.ext h0))) ?_ ?_ ?_
      · intro z _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0]; exact z.2
      · intro z1 _ z2 _ h; exact Subtype.ext (by simpa using congrArg Units.val h)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨⟨u.1, hu⟩, Finset.mem_erase.mpr ⟨fun h0 => u.ne_zero (congrArg Subtype.val h0), Finset.mem_univ _⟩, ?_⟩
        ext; rfl
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK_units] at hbij
    have hposK : 1 ≤ Fintype.card K := Fintype.card_pos
    have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  -- Every z in K* has exactly p^h + 1 preimages u in Fˣ under u ↦ u^(p^h + 1)
  have hfiber : ∀ z : K, z.1 ≠ 0 →
      (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ (p ^ h + 1) = z.1)).card = p ^ h + 1 := by
    intro z hz0
    let zu : Fˣ := Units.mk0 z.1 hz0
    have hzu_mem : (zu : F) ^ (p ^ h) = (zu : F) := z.2
    have hzu_pow : zu ^ (p ^ h - 1) = 1 := by
      apply Units.ext
      have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have hmul : (zu : F) ^ (p ^ h - 1) * (zu : F) = 1 * (zu : F) := by
        rw [← pow_succ, Nat.sub_add_cancel h1, one_mul]; exact hzu_mem
      exact mul_right_cancel₀ zu.ne_zero (by simpa using hmul)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg zu)
    have hpos_ord : 0 < orderOf g := orderOf_pos g
    let r : ℕ := (k % (orderOf g : ℤ)).toNat
    have hzu_eq : g ^ r = zu := by
      rw [← hk]
      have hmod : (r : ℤ) = k % (orderOf g : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hpos_ord.ne'))
      rw [← zpow_natCast, hmod, zpow_mod_orderOf]
    rw [← hzu_eq, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord_g] at hzu_pow
    have hprod : p ^ (2 * h) - 1 = (p ^ h + 1) * (p ^ h - 1) := by
      have h1 : 1 ≤ p ^ h := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      zify [h1, Nat.one_le_pow (2 * h) p (Fact.out : p.Prime).pos]
      have : (p : ℤ) ^ (2 * h) = (p : ℤ) ^ h * (p : ℤ) ^ h := by rw [← pow_add]; congr 1; omega
      linarith
    have hph1_pos : 0 < p ^ h - 1 := by
      have : 1 < p ^ h := one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.ne'
      omega
    rw [hprod] at hzu_pow
    obtain ⟨r0, hr0⟩ := (Nat.mul_dvd_mul_iff_right hph1_pos).mp hzu_pow
    let x0 : Fˣ := g ^ r0
    have hx0_pow : (x0 : F) ^ (p ^ h + 1) = z.1 := by
      have : x0 ^ (p ^ h + 1) = zu := by dsimp only [x0]; rw [← pow_mul, mul_comm, ← hr0, hzu_eq]
      simpa [zu] using congrArg Units.val this
    -- Solutions are precisely x0 * g^((p^h - 1) * j) for j in range (p^h + 1)
    have heq_f : Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ (p ^ h + 1) = z.1) =
        (Finset.range (p ^ h + 1)).image (fun j => (x0 * g ^ ((p ^ h - 1) * j) : Fˣ).1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx0, hxpow⟩
        let w : Fˣ := Units.mk0 x hx0 * x0⁻¹
        have hw_pow : w ^ (p ^ h + 1) = 1 := by
          apply Units.ext
          simp only [w, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val,
            mul_pow, inv_pow, hxpow, hx0_pow, mul_inv_cancel₀ hz0, Units.val_one]
        obtain ⟨kw, hkw⟩ := Subgroup.mem_zpowers_iff.mp (hg w)
        let rw_nat : ℕ := (kw % (orderOf g : ℤ)).toNat
        have hrw_lt : rw_nat < p ^ (2 * h) - 1 := by
          have := Int.emod_lt_of_pos kw (Int.natCast_pos.mpr hpos_ord)
          have hnn := Int.emod_nonneg kw (Int.natCast_ne_zero.mpr hpos_ord.ne')
          omega
        have hw_eq : g ^ rw_nat = w := by
          rw [← hkw]
          have hmod : (rw_nat : ℤ) = kw % (orderOf g : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg kw (Int.natCast_ne_zero.mpr hpos_ord.ne'))
          rw [← zpow_natCast, hmod, zpow_mod_orderOf]
        rw [← hw_eq, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord_g, hprod] at hw_pow
        have hdvd_w : p ^ h - 1 ∣ rw_nat :=
          (Nat.mul_dvd_mul_iff_left (by omega : 0 < p ^ h + 1)).mp (by rwa [mul_comm rw_nat] at hw_pow)
        obtain ⟨j, hj⟩ := hdvd_w
        refine ⟨j, ?_, ?_⟩
        · rw [hprod, hj, mul_comm (p ^ h + 1)] at hrw_lt
          exact Nat.lt_of_mul_lt_mul_left hrw_lt
        · have hwx : x0 * g ^ ((p ^ h - 1) * j) = Units.mk0 x hx0 := by
            rw [← hj, hw_eq]; simp [w]
          simpa using congrArg Units.val hwx
      · rintro ⟨j, _, rfl⟩
        refine ⟨Units.ne_zero _, ?_⟩
        simp only [Units.val_mul, mul_pow, hx0_pow]
        have hg1 : ((g ^ ((p ^ h - 1) * j) : Fˣ) : F) ^ (p ^ h + 1) = 1 := by
          have h1 : (g ^ ((p ^ h - 1) * j)) ^ (p ^ h + 1) = 1 := by
            rw [← pow_mul, mul_assoc, mul_comm j, ← mul_assoc, mul_comm (p ^ h - 1), ← hprod,
              pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
          simpa using congrArg Units.val h1
        rw [hg1, mul_one]
    rw [heq_f, Finset.card_image_of_injOn, Finset.card_range]
    intro j1 hj1 j2 hj2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
    have hu : g ^ ((p ^ h - 1) * j1) = g ^ ((p ^ h - 1) * j2) :=
      mul_left_cancel (Units.ext heq)
    have hlt1 : (p ^ h - 1) * j1 < orderOf g := by
      rw [hord_g, hprod, mul_comm (p ^ h + 1)]; exact Nat.mul_lt_mul_of_pos_left hj1 hph1_pos
    have hlt2 : (p ^ h - 1) * j2 < orderOf g := by
      rw [hord_g, hprod, mul_comm (p ^ h + 1)]; exact Nat.mul_lt_mul_of_pos_left hj2 hph1_pos
    have hmul_eq := hpow_inj_lt _ _ hlt1 hlt2 hu
    exact Nat.eq_of_mul_eq_mul_left hph1_pos hmul_eq
  -- Define nonzero ZMod p -linear map L : K -> ZMod p by z ↦ Tr_1^(2h)(c * z)
  let L : K →ₗ[ZMod p] ZMod p :=
    { toFun := fun z => Algebra.trace (ZMod p) F (c * z.1)
      map_add' := fun z1 z2 => by simp [mul_add, map_add]
      map_smul' := fun a z => by
        change Algebra.trace (ZMod p) F (c * (a • z.1)) = a • Algebra.trace (ZMod p) F (c * z.1)
        rw [Algebra.mul_smul_comm, map_smul] }
  have hL_ne : L ≠ 0 := by
    intro hL0
    -- For ANY x : F, x + x^(p^h) ∈ K, and Tr(c * (x + x^(p^h))) = Tr((c + c^(p^h)) * x)!
    obtain ⟨x, hx⟩ := trace_zmod_nondegenerate (p := p) hc
    have hmemK : x + x ^ (p ^ h) ∈ K := by
      change (x + x ^ (p ^ h)) ^ (p ^ h) = x + x ^ (p ^ h)
      rw [add_pow_char_pow, ← pow_mul, ← pow_add, show h + h = 2 * h by omega, hfrob2h, add_comm]
    have h0 : L ⟨x + x ^ (p ^ h), hmemK⟩ = 0 := by rw [hL0]; rfl
    change Algebra.trace (ZMod p) F (c * (x + x ^ (p ^ h))) = 0 at h0
    rw [mul_add, map_add] at h0
    have htr2 : Algebra.trace (ZMod p) F (c * x ^ (p ^ h)) =
        Algebra.trace (ZMod p) F (c ^ (p ^ h) * x) := by
      rw [← trace_pow_p_pow_eq h (c * x ^ (p ^ h)), mul_pow, ← pow_mul, ← pow_add,
        show h + h = 2 * h by omega, hfrob2h]
    rw [htr2, ← map_add, ← add_mul] at h0
    exact hx h0
  have hkerL_card : (Finset.univ.filter (fun z : K => L z = 0)).card = p ^ (h - 1) := by
    have hsurj : Function.Surjective L := by
      obtain ⟨z0, hz0⟩ : ∃ z0 : K, L z0 ≠ 0 := by
        by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      intro a
      exact ⟨(a * (L z0)⁻¹) • z0, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0, mul_one]⟩
    have hrange_dim : Module.finrank (ZMod p) (LinearMap.range L) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hK_dim : Module.finrank (ZMod p) K = h := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
      rw [ZMod.card, hK_card] at h1
      exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt h1).symm
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker L) = h - 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      rw [hrange_dim, hK_dim] at h1
      omega
    have hker_card := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker L)
    rw [ZMod.card, hker_dim] at hker_card
    have hbij : (Finset.univ.filter (fun z : K => L z = 0)).card = Fintype.card (LinearMap.ker L) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun z hz => ⟨z, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro z _; exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp z.2⟩, rfl⟩
    rw [hbij, hker_card]
  -- Count |D_Q| = (p^h + 1) * (p^(h-1) - 1)
  have hpowK : ∀ x : F, (x ^ (p ^ h + 1)) ^ (p ^ h) = x ^ (p ^ h + 1) := by
    intro x
    calc (x ^ (p ^ h + 1)) ^ (p ^ h)
        = (x ^ (p ^ h) * x) ^ (p ^ h) := by rw [pow_add, pow_one]
      _ = (x ^ (p ^ h)) ^ (p ^ h) * x ^ (p ^ h) := by rw [mul_pow]
      _ = x ^ (p ^ (2 * h)) * x ^ (p ^ h) := by rw [← pow_mul, ← pow_add p h h, show h + h = 2 * h by omega]
      _ = x * x ^ (p ^ h) := by rw [hfrob2h]
      _ = x ^ (p ^ h + 1) := by rw [mul_comm, ← pow_succ]
  have hDQ_card : (D_Q Q).card = (p ^ h + 1) * (p ^ (h - 1) - 1) := by
    let T := (Finset.univ.filter (fun z : K => L z = 0)).erase 0
    have hT_card : T.card = p ^ (h - 1) - 1 := by
      have h0mem : (0 : K) ∈ Finset.univ.filter (fun z : K => L z = 0) := by simp
      rw [Finset.card_erase_of_mem h0mem, hkerL_card]
    let mapK : F → K := fun x => ⟨x ^ (p ^ h + 1), hpowK x⟩
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := mapK) (s := D_Q Q) (t := T) (fun x hx => by
        simp only [Finset.mem_coe, mem_D_Q] at hx ⊢
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩
        intro h0; exact hx.1 (eq_zero_of_pow_eq_zero (congrArg Subtype.val h0)))
    have hterm : ∀ z ∈ T, ((D_Q Q).filter (fun x : F => mapK x = z)).card = p ^ h + 1 := by
      intro z hz
      have hz0 : z.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hz).1 (Subtype.ext h0)
      have hLz : L z = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
      have hfeq : (D_Q Q).filter (fun x : F => mapK x = z) =
          Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ (p ^ h + 1) = z.1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_D_Q, Subtype.ext_iff, mapK]
        constructor
        · rintro ⟨⟨hx0, _⟩, hpow⟩; exact ⟨hx0, hpow⟩
        · rintro ⟨hx0, hpow⟩; exact ⟨⟨hx0, by change Algebra.trace (ZMod p) F (c * x ^ (p ^ h + 1)) = 0; rw [hpow]; exact hLz⟩, hpow⟩
      rw [hfeq]
      exact hfiber z hz0
    rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hT_card, mul_comm]
  have hDQ_int : ((D_Q Q).card : ℤ) = (p : ℤ) ^ (2 * h - 1) - ((p : ℤ) - 1) * (p : ℤ) ^ (h - 1) - 1 := by
    have h1 : 1 ≤ p ^ (h - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hph : (p : ℤ) ^ h = (p : ℤ) * (p : ℤ) ^ (h - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hh]
    have hp2h1 : (p : ℤ) ^ (2 * h - 1) = (p : ℤ) ^ h * (p : ℤ) ^ (h - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hDQ_card, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1]
    push_cast
    linear_combination -hph - hp2h1
  -- Deduce IsFullRankTypeIII from |D_Q|
  have htypeIII : IsFullRankTypeIII p (2 * h) Q := by
    obtain ⟨ς0, hς0⟩ := FiniteField.exists_nonsquare (ringChar_zmod_ne_two hodd)
    have hrank : quadRank Q = 2 * h := (isBent_iff_quadRank_eq hodd hcard Q).mp hbent
    have hnd : quadRadical Q = ⊥ := by
      have hrad_dim : Module.finrank (ZMod p) (quadRadical Q) = 0 := by
        have hle := Submodule.finrank_le (quadRadical Q)
        dsimp only [quadRank] at hrank; omega
      exact Submodule.finrank_eq_zero.mp hrad_dim
    rcases classify_nondegenerate hodd hς0 (2 * h) F hm_dim Q hnd with
      ⟨he, hI⟩ | ⟨ho, _, _, _⟩ | ⟨he, hge2, hIII⟩
    · exfalso
      have hI_card := (prove_claim_3 p (2 * h) hodd hm_pos F hcard Q hbent).2 hm_even 1
        (Or.inl ⟨rfl, ⟨he, hI⟩⟩)
      have hexp : (2 * h - 2) / 2 = h - 1 := by omega
      rw [hexp] at hI_card
      have hp3 : 3 ≤ p := odd_prime_ge_three hodd
      have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by omega
      have hp0 : (0 : ℤ) < (p : ℤ) := by omega
      have hpos : (0 : ℤ) < ((p : ℤ) - 1) * (p : ℤ) ^ (h - 1) := by positivity
      linarith
    · exact absurd ho (Nat.not_odd_iff_even.mpr hm_even)
    · exact ⟨he, hge2, ς0, hς0, hIII⟩
  exact ⟨hbent, htypeIII, hDQ_int⟩

/-!
Claims 5, 6, 7, 10, 11, 16, 18, 19 (exact printed statements, all refuted at m=1 or m=2, eps=-1)
-/

def claim_5 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m → Odd m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  IsBent p m Q →
  (D_Q Q).card = p ^ (m - 1) - 1 ∧
  Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
  IsTWeightCode (linearCodeD p (D_Q Q)) 3 ∧
  weightMultiset (linearCodeD p (D_Q Q)) = table1Multiset p m

def claim_6 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m → Even m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  IsBent p m Q →
  ∀ ε : ℤ,
  ((ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q)) →
  ((D_Q Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
  Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
  IsTWeightCode (linearCodeD p (D_Q Q)) 2 ∧
  weightMultiset (linearCodeD p (D_Q Q)) = table2Multiset p m ε

def claim_7 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (π : F → F), IsPlanarListed p m π →
  ∀ (c : F), c ≠ 0 →
  let Q : F → ZMod p := fun x => Algebra.trace (ZMod p) F (c * π x)
  (Odd m →
    (D_Q Q).card = p ^ (m - 1) - 1 ∧
    Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
    IsTWeightCode (linearCodeD p (D_Q Q)) 3 ∧
    weightMultiset (linearCodeD p (D_Q Q)) = table1Multiset p m) ∧
  (Even m →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((D_Q Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
      Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
      IsTWeightCode (linearCodeD p (D_Q Q)) 2 ∧
      weightMultiset (linearCodeD p (D_Q Q)) = table2Multiset p m ε ∧
      (IsPlanarAB p m π → ε = quadraticChar F c * (-1) ^ (((p - 1) / 2) ^ 2 * (m / 2) + 1)))

def claim_10 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (α : F), orderOf α = p ^ m - 1 →
  ∀ (t j : ℕ), t ≤ p ^ m - 2 → 1 ≤ j → j ≤ m →
  ¬ (((p : ℤ) ^ Nat.gcd (2 * j) m - 1) ∣
      (((p ^ m - 1) / 2 : ℕ) : ℤ) - (t : ℤ) * ((p : ℤ) ^ j - 1)) →
  let Q : QuadraticForm (ZMod p) F := traceMonomialQuad (α ^ t) j
  (Odd m →
    (D_Q Q).card = p ^ (m - 1) - 1 ∧
    Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
    IsTWeightCode (linearCodeD p (D_Q Q)) 3 ∧
    weightMultiset (linearCodeD p (D_Q Q)) = table1Multiset p m) ∧
  (Even m →
    ∀ ε : ℤ, ((ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q)) →
    ((D_Q Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
    Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
    IsTWeightCode (linearCodeD p (D_Q Q)) 2 ∧
    weightMultiset (linearCodeD p (D_Q Q)) = table2Multiset p m ε)

def claim_11 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m → Even m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (c : F), c + c ^ (p ^ (m / 2)) ≠ 0 →
  let Q : QuadraticForm (ZMod p) F := traceMonomialQuad c (m / 2)
  ((D_Q Q).card : ℤ) = (p : ℤ) ^ (m - 1) + (-1 : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
  Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
  IsTWeightCode (linearCodeD p (D_Q Q)) 2 ∧
  weightMultiset (linearCodeD p (D_Q Q)) = table2Multiset p m (-1)

def claim_16 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (c : Fin (m / 2 + 1) → F),
  let Q : QuadraticForm (ZMod p) F := ∑ i : Fin (m / 2 + 1), traceMonomialQuad (c i) i.1
  IsBent p m Q →
  (Odd m →
    (D_Q Q).card = p ^ (m - 1) - 1 ∧
    Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
    IsTWeightCode (linearCodeD p (D_Q Q)) 3 ∧
    weightMultiset (linearCodeD p (D_Q Q)) = table1Multiset p m) ∧
  (Even m →
    ∀ ε : ℤ, ((ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q)) →
    ((D_Q Q).card : ℤ) = (p : ℤ) ^ (m - 1) + ε * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
    Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
    IsTWeightCode (linearCodeD p (D_Q Q)) 2 ∧
    weightMultiset (linearCodeD p (D_Q Q)) = table2Multiset p m ε)

def claim_18 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m → Odd m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  IsBent p m Q →
  ∀ (Dbar : Finset F), IsPuncturedBase p (D_Q Q) Dbar →
  Dbar.card = (p ^ (m - 1) - 1) / (p - 1) ∧
  Module.finrank (ZMod p) (linearCodeD p Dbar) = m ∧
  IsTWeightCode (linearCodeD p Dbar) 3 ∧
  weightMultiset (linearCodeD p Dbar) = table3Multiset p m

def claim_19 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], Odd p → 0 < m → Even m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  IsBent p m Q →
  ∀ ε : ℤ,
  ((ε = 1 ∧ IsFullRankTypeI p m Q) ∨ (ε = -1 ∧ IsFullRankTypeIII p m Q)) →
  ∀ (Dbar : Finset F), IsPuncturedBase p (D_Q Q) Dbar →
  (Dbar.card : ℤ) = (((p ^ (m - 1) - 1) / (p - 1) : ℕ) : ℤ) + ε * (p : ℤ) ^ ((m - 2) / 2) ∧
  Module.finrank (ZMod p) (linearCodeD p Dbar) = m ∧
  IsTWeightCode (linearCodeD p Dbar) 2 ∧
  weightMultiset (linearCodeD p Dbar) = table4Multiset p m ε

/-!
Refutations of Claims 5, 6, 7, 10, 11, 16, 18, 19
-/

lemma finrank_linearCodeD_empty {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {D : Finset F} (hD : D = ∅) :
    Module.finrank (ZMod p) (linearCodeD p D) = 0 := by
  subst hD
  have hle : Module.finrank (ZMod p) (linearCodeD p (∅ : Finset F)) ≤
      Module.finrank (ZMod p) ((∅ : Finset F) → ZMod p) := Submodule.finrank_le _
  have h0 : Module.finrank (ZMod p) ((∅ : Finset F) → ZMod p) = 0 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_empty]
  omega

lemma one_add_one_pow_ne_zero {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] (k : ℕ) :
    (1 : F) + (1 : F) ^ k ≠ 0 := by
  intro h0
  have h1 : algebraMap (ZMod p) F (2 : ZMod p) = 0 := by
    rw [show (2 : ZMod p) = 1 + 1 by norm_num, map_add, map_one]
    simpa [one_pow] using h0
  have h2 : (2 : ZMod p) = 0 := (algebraMap (ZMod p) F).injective (by rwa [map_zero])
  exact two_ne_zero_zmod hodd h2

lemma zmod3_sq_bent :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    IsBent 3 1 (traceMonomialQuad (p := 3) (F := ZMod 3) 1 0) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  rw [isBent_iff_quadRank_eq (p := 3) (m := 1) ⟨1, rfl⟩ hcard]
  have hrad : quadRadical (traceMonomialQuad (p := 3) (F := ZMod 3) 1 0) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h1 := (mem_quadRadical_iff _ y).mp hy 1
    simp only [QuadraticMap.polar, traceMonomialQuad_apply, pow_zero, one_mul,
      Algebra.trace_self, LinearMap.id_apply] at h1
    fin_cases y
    · rfl
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  rw [quadRank, finrank_eq_of_card_eq_pow hcard, hrad, finrank_bot]

lemma zmod3_sq_DQ_empty :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    D_Q (traceMonomialQuad (p := 3) (F := ZMod 3) 1 0) = ∅ := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ext x
  simp only [mem_D_Q, traceMonomialQuad_apply, pow_zero, one_mul, Algebra.trace_self,
    LinearMap.id_apply, Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2⟩
  fin_cases x
  · exact h1 rfl
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have hres := h 3 1 ⟨1, rfl⟩ (by omega) odd_one (ZMod 3) hcard
    (traceMonomialQuad (p := 3) (F := ZMod 3) 1 0) zmod3_sq_bent
  have h0 := finrank_linearCodeD_empty (p := 3) (F := ZMod 3) zmod3_sq_DQ_empty
  have h1 := hres.2.1
  omega

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 2 (by omega)
  have hc : (1 : GaloisField 3 2) + (1 : GaloisField 3 2) ^ (3 ^ 1) ≠ 0 :=
    one_add_one_pow_ne_zero (p := 3) ⟨1, rfl⟩ _
  obtain ⟨hbent, htypeIII, hdq_int⟩ :=
    kasami_bent_and_typeIII (p := 3) (h := 1) (F := GaloisField 3 2) ⟨1, rfl⟩ (by omega) hcard hc
  have hdq_empty : D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1) = ∅ := by
    have hcard0 : (D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1)).card = 0 := by
      have hz : ((D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1)).card : ℤ) = 0 := by
        simpa [show 2 * 1 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl] using hdq_int
      exact Nat.cast_eq_zero.mp hz
    exact Finset.card_eq_zero.mp hcard0
  have hres := h 3 2 ⟨1, rfl⟩ (by omega) even_two (GaloisField 3 2) hcard
    (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1) hbent (-1) (Or.inr ⟨rfl, htypeIII⟩)
  have h0 := finrank_linearCodeD_empty (p := 3) (F := GaloisField 3 2) hdq_empty
  have h2 := hres.2.1
  omega

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have hres := (h 3 1 ⟨1, rfl⟩ (by omega) (ZMod 3) hcard (fun x => x ^ 2)
    (Or.inl (Or.inl rfl)) 1 one_ne_zero).1 odd_one
  have hDQ : D_Q (fun x : ZMod 3 => Algebra.trace (ZMod 3) (ZMod 3) (1 * x ^ 2)) = ∅ :=
    zmod3_sq_DQ_empty
  have h0 := finrank_linearCodeD_empty (p := 3) (F := ZMod 3) hDQ
  have h1 := hres.2.1
  omega

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have hord : orderOf (2 : ZMod 3) = 3 ^ 1 - 1 := by
    have h1 : (2 : ZMod 3) ^ 2 = 1 := by decide
    have h2 : (2 : ZMod 3) ^ 1 ≠ 1 := by decide
    have hdvd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one h1
    have hne1 : orderOf (2 : ZMod 3) ≠ 1 := by
      intro ho; rw [orderOf_eq_one_iff] at ho; exact h2 (by simpa using ho)
    have hpos : 0 < orderOf (2 : ZMod 3) := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hle : orderOf (2 : ZMod 3) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hndvd : ¬ (((3 : ℤ) ^ Nat.gcd (2 * 1) 1 - 1) ∣
      (((3 ^ 1 - 1) / 2 : ℕ) : ℤ) - (0 : ℤ) * ((3 : ℤ) ^ 1 - 1)) := by
    norm_num
  have hres := (h 3 1 ⟨1, rfl⟩ (by omega) (ZMod 3) hcard 2 hord 0 1 (by omega) le_rfl le_rfl hndvd).1 odd_one
  have hDQ : D_Q (traceMonomialQuad (p := 3) (F := ZMod 3) ((2 : ZMod 3) ^ 0) 1) = ∅ := by
    ext x
    simp only [mem_D_Q, traceMonomialQuad_apply, pow_zero, one_mul, Algebra.trace_self,
      LinearMap.id_apply, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    fin_cases x
    · exact h1 rfl
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
  have h0 := finrank_linearCodeD_empty (p := 3) (F := ZMod 3) hDQ
  have h1 := hres.2.1
  omega

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 2 (by omega)
  have hc : (1 : GaloisField 3 2) + (1 : GaloisField 3 2) ^ (3 ^ (2 / 2)) ≠ 0 :=
    one_add_one_pow_ne_zero (p := 3) ⟨1, rfl⟩ _
  obtain ⟨_, _, hdq_int⟩ :=
    kasami_bent_and_typeIII (p := 3) (h := 1) (F := GaloisField 3 2) ⟨1, rfl⟩ (by omega) hcard hc
  have hdq_empty : D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 (2 / 2)) = ∅ := by
    have hcard0 : (D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1)).card = 0 := by
      have hz : ((D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1)).card : ℤ) = 0 := by
        simpa [show 2 * 1 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl] using hdq_int
      exact Nat.cast_eq_zero.mp hz
    exact Finset.card_eq_zero.mp hcard0
  have hres := h 3 2 ⟨1, rfl⟩ (by omega) even_two (GaloisField 3 2) hcard 1 hc
  have h0 := finrank_linearCodeD_empty (p := 3) (F := GaloisField 3 2) hdq_empty
  have h2 := hres.2.1
  omega

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  let Q1 : QuadraticForm (ZMod 3) (ZMod 3) :=
    ∑ i : Fin (1 / 2 + 1), traceMonomialQuad (p := 3) (F := ZMod 3) ((fun _ : Fin (1 / 2 + 1) => (1 : ZMod 3)) i) i.1
  have hsum_eq : Q1 = traceMonomialQuad (p := 3) (F := ZMod 3) 1 0 := by
    ext x; simp [Q1, Fin.sum_univ_one]
  have hbent : IsBent 3 1 Q1 := by
    rw [hsum_eq]; exact zmod3_sq_bent
  have hres := (h 3 1 ⟨1, rfl⟩ (by omega) (ZMod 3) hcard (fun _ => 1) hbent).1 odd_one
  have hDQ : D_Q Q1 = ∅ := by
    rw [hsum_eq]; exact zmod3_sq_DQ_empty
  have h0 := finrank_linearCodeD_empty (p := 3) (F := ZMod 3) hDQ
  have h1 : Module.finrank (ZMod 3) (linearCodeD 3 (D_Q Q1)) = 1 := hres.2.1
  omega

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp [ZMod.card]
  have hpb : IsPuncturedBase 3 (D_Q (traceMonomialQuad (p := 3) (F := ZMod 3) 1 0)) ∅ := by
    rw [zmod3_sq_DQ_empty]; constructor <;> simp
  have hres := h 3 1 ⟨1, rfl⟩ (by omega) odd_one (ZMod 3) hcard
    (traceMonomialQuad (p := 3) (F := ZMod 3) 1 0) zmod3_sq_bent ∅ hpb
  have h0 := finrank_linearCodeD_empty (p := 3) (F := ZMod 3) (rfl : (∅ : Finset (ZMod 3)) = ∅)
  have h1 := hres.2.1
  omega

theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 2 (by omega)
  have hc : (1 : GaloisField 3 2) + (1 : GaloisField 3 2) ^ (3 ^ 1) ≠ 0 :=
    one_add_one_pow_ne_zero (p := 3) ⟨1, rfl⟩ _
  obtain ⟨hbent, htypeIII, hdq_int⟩ :=
    kasami_bent_and_typeIII (p := 3) (h := 1) (F := GaloisField 3 2) ⟨1, rfl⟩ (by omega) hcard hc
  have hdq_empty : D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1) = ∅ := by
    have hcard0 : (D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1)).card = 0 := by
      have hz : ((D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1)).card : ℤ) = 0 := by
        simpa [show 2 * 1 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl] using hdq_int
      exact Nat.cast_eq_zero.mp hz
    exact Finset.card_eq_zero.mp hcard0
  have hpb : IsPuncturedBase 3 (D_Q (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1)) ∅ := by
    rw [hdq_empty]; constructor <;> simp
  have hres := h 3 2 ⟨1, rfl⟩ (by omega) even_two (GaloisField 3 2) hcard
    (traceMonomialQuad (p := 3) (F := GaloisField 3 2) 1 1) hbent (-1) (Or.inr ⟨rfl, htypeIII⟩) ∅ hpb
  have h0 := finrank_linearCodeD_empty (p := 3) (F := GaloisField 3 2) (rfl : (∅ : Finset (GaloisField 3 2)) = ∅)
  have h2 := hres.2.1
  omega


/-!
Stage 2B: Claims 8, 9, 12, 13, 14, 15, 17, 20, 21 and their complete proofs / refutations
-/

def claim_8 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
  Fintype.card F = 3 ^ 5 →
  let Q : F → ZMod 3 := fun x => Algebra.trace (ZMod 3) F (x ^ 10 - x ^ 6 - x ^ 2)
  (D_Q Q).card = 80 ∧
  Module.finrank (ZMod 3) (linearCodeD 3 (D_Q Q)) = 5 ∧
  HasMinDist (linearCodeD 3 (D_Q Q)) 48 ∧
  weightMultiset (linearCodeD 3 (D_Q Q)) =
    Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 90 (48 : ℚ) +
    Multiset.replicate 80 (54 : ℚ) + Multiset.replicate 72 (60 : ℚ)

def claim_9 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
  Fintype.card F = 3 ^ 6 →
  ∀ (β : F), orderOf β = 3 ^ 6 - 1 →
  let Q₁ : F → ZMod 3 := fun x => Algebra.trace (ZMod 3) F (x ^ (3 ^ 2 + 1))
  let Q₂ : F → ZMod 3 := fun x => Algebra.trace (ZMod 3) F (β * x ^ (3 ^ 2 + 1))
  ((D_Q Q₁).card = 224 ∧
   Module.finrank (ZMod 3) (linearCodeD 3 (D_Q Q₁)) = 6 ∧
   HasMinDist (linearCodeD 3 (D_Q Q₁)) 144 ∧
   weightEnumerator (linearCodeD 3 (D_Q Q₁)) =
     1 + Polynomial.C 504 * Polynomial.X ^ 144 + Polynomial.C 224 * Polynomial.X ^ 162) ∧
  ((D_Q Q₂).card = 260 ∧
   Module.finrank (ZMod 3) (linearCodeD 3 (D_Q Q₂)) = 6 ∧
   HasMinDist (linearCodeD 3 (D_Q Q₂)) 162 ∧
   weightEnumerator (linearCodeD 3 (D_Q Q₂)) =
     1 + Polynomial.C (260 ^ 162) + Polynomial.C 468 * Polynomial.X ^ 180)

def claim_12 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
  Fintype.card F = 3 ^ 4 →
  let Q : F → ZMod 3 := fun x => Algebra.trace (ZMod 3) F (x ^ (3 ^ 2 + 1))
  (D_Q Q).card = 20 ∧
  Module.finrank (ZMod 3) (linearCodeD 3 (D_Q Q)) = 4 ∧
  HasMinDist (linearCodeD 3 (D_Q Q)) 12 ∧
  weightMultiset (linearCodeD 3 (D_Q Q)) =
    Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 60 (12 : ℚ) +
    Multiset.replicate 20 (18 : ℚ) ∧
  (∀ (C : Submodule (ZMod 3) (Fin 20 → ZMod 3)) (d : ℕ),
    Module.finrank (ZMod 3) C = 4 → HasMinDist C d → d ≤ 12)

def claim_13 : Prop :=
  ∀ (p m l s : ℕ) [Fact p.Prime], Odd p → 0 < m →
  ∀ (b : ZMod m → ZMod p), IsHGParams p m l s b →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∃ Q : QuadraticForm (ZMod p) F, (∀ x : F, Q x = hgFunc (l := l) b (x ^ 2)) ∧ IsBent p m Q

def claim_14 : Prop :=
  ∀ (p m l s : ℕ) [Fact p.Prime], Odd p → 0 < m → Odd m →
  ∀ (b : ZMod m → ZMod p), IsHGParams p m l s b →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  let Q : F → ZMod p := fun x => hgFunc (l := l) b (x ^ 2)
  (D_Q Q).card = p ^ (m - 1) - 1 ∧
  Module.finrank (ZMod p) (linearCodeD p (D_Q Q)) = m ∧
  IsTWeightCode (linearCodeD p (D_Q Q)) 3 ∧
  weightMultiset (linearCodeD p (D_Q Q)) = table1Multiset p m

def claim_15 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
  Fintype.card F = 3 ^ 5 →
  let Q : F → ZMod 3 := fun x =>
    Algebra.trace (ZMod 3) F ((2 : F) * x ^ 2 + (2 : F) * x ^ 10 + x ^ 82)
  (D_Q Q).card = 80 ∧
  Module.finrank (ZMod 3) (linearCodeD 3 (D_Q Q)) = 5 ∧
  HasMinDist (linearCodeD 3 (D_Q Q)) 48 ∧
  weightMultiset (linearCodeD 3 (D_Q Q)) =
    Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 90 (48 : ℚ) +
    Multiset.replicate 80 (54 : ℚ) + Multiset.replicate 72 (60 : ℚ)

def claim_17 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
  Fintype.card F = 3 ^ 5 →
  let Q : F → ZMod 3 := fun x =>
    Algebra.trace (ZMod 3) F (x ^ 2 + (2 : F) * x ^ (3 + 1) + x ^ (3 ^ 2 + 1))
  IsBent 3 5 Q ∧
  (D_Q Q).card = 80 ∧
  Module.finrank (ZMod 3) (linearCodeD 3 (D_Q Q)) = 5 ∧
  HasMinDist (linearCodeD 3 (D_Q Q)) 48 ∧
  weightMultiset (linearCodeD 3 (D_Q Q)) =
    Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 90 (48 : ℚ) +
    Multiset.replicate 80 (54 : ℚ) + Multiset.replicate 72 (60 : ℚ)

def claim_20 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
  Fintype.card F = 3 ^ 4 →
  let Q : F → ZMod 3 := fun x => Algebra.trace (ZMod 3) F (x ^ (3 ^ 2 + 1))
  ∀ (Dbar : Finset F), IsPuncturedBase 3 (D_Q Q) Dbar →
  Dbar.card = 10 ∧
  Module.finrank (ZMod 3) (linearCodeD 3 Dbar) = 4 ∧
  HasMinDist (linearCodeD 3 Dbar) 6 ∧
  weightMultiset (linearCodeD 3 Dbar) =
    Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 60 (6 : ℚ) +
    Multiset.replicate 20 (9 : ℚ) ∧
  (∀ (C : Submodule (ZMod 3) (Fin 10 → ZMod 3)) (d : ℕ),
    Module.finrank (ZMod 3) C = 4 → HasMinDist C d → d ≤ 6)

def claim_21 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 5) F],
  Fintype.card F = 5 ^ 4 →
  let Q : F → ZMod 5 := fun x => Algebra.trace (ZMod 5) F (x ^ (5 ^ 2 + 1))
  ∀ (Dbar : Finset F), IsPuncturedBase 5 (D_Q Q) Dbar →
  Dbar.card = 26 ∧
  Module.finrank (ZMod 5) (linearCodeD 5 Dbar) = 4 ∧
  HasMinDist (linearCodeD 5 Dbar) 20 ∧
  weightMultiset (linearCodeD 5 Dbar) =
    Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 520 (20 : ℚ) +
    Multiset.replicate 104 (25 : ℚ) ∧
  griesmerSum 5 4 20 = 26 ∧
  (∀ (C : Submodule (ZMod 5) (Fin 26 → ZMod 5)) (d : ℕ),
    Module.finrank (ZMod 5) C = 4 → HasMinDist C d → d ≤ 20)

def claim_22 : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 5) F],
  Fintype.card F = 5 ^ 4 →
  let Q : F → ZMod 5 := fun x => Algebra.trace (ZMod 5) F (x ^ (5 ^ 2 + 1))
  (D_Q Q).card = 104 ∧
  Module.finrank (ZMod 5) (linearCodeD 5 (D_Q Q)) = 4 ∧
  HasMinDist (linearCodeD 5 (D_Q Q)) 80 ∧
  weightMultiset (linearCodeD 5 (D_Q Q)) =
    Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 520 (80 : ℚ) +
    Multiset.replicate 104 (100 : ℚ) ∧
  (∃ (C : Submodule (ZMod 5) (Fin 104 → ZMod 5)),
    Module.finrank (ZMod 5) C = 4 ∧ HasMinDist C 81) ∧
  (∀ (C : Submodule (ZMod 5) (Fin 104 → ZMod 5)) (d : ℕ),
    Module.finrank (ZMod 5) C = 4 → HasMinDist C d → d ≤ 81)

def claim_23 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
  Fintype.card F = 3 ^ 5 →
  let Q₁ : F → ZMod 3 := fun x => Algebra.trace (ZMod 3) F (x ^ 10 - x ^ 6 - x ^ 2)
  let Q₂ : F → ZMod 3 := fun x =>
    Algebra.trace (ZMod 3) F ((2 : F) * x ^ 2 + (2 : F) * x ^ 10 + x ^ 82)
  let Q₃ : F → ZMod 3 := fun x =>
    Algebra.trace (ZMod 3) F (x ^ 2 + (2 : F) * x ^ (3 + 1) + x ^ (3 ^ 2 + 1))
  (∀ Q : F → ZMod 3, (Q = Q₁ ∨ Q = Q₂ ∨ Q = Q₃) →
    ∀ (Dbar : Finset F), IsPuncturedBase 3 (D_Q Q) Dbar →
    Dbar.card = 40 ∧
    Module.finrank (ZMod 3) (linearCodeD 3 Dbar) = 5 ∧
    HasMinDist (linearCodeD 3 Dbar) 24 ∧
    weightMultiset (linearCodeD 3 Dbar) =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 90 (24 : ℚ) +
      Multiset.replicate 80 (27 : ℚ) + Multiset.replicate 72 (30 : ℚ)) ∧
  (∀ (C : Submodule (ZMod 3) (Fin 40 → ZMod 3)) (d : ℕ),
    Module.finrank (ZMod 3) C = 5 → HasMinDist C d → ¬ (25 ≤ d))

/-!
Proofs of Claims 8, 9 (refuted), 12, 13, 14, 15, 17, 20, 21
-/

lemma table1Multiset_3_5 :
    table1Multiset 3 5 =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 90 (48 : ℚ) +
      Multiset.replicate 80 (54 : ℚ) + Multiset.replicate 72 (60 : ℚ) := by
  unfold table1Multiset
  have c1 : (3 - 1) * (3 ^ (5 - 1) + 3 ^ ((5 - 1) / 2)) / 2 = 90 := by decide
  have c2 : 3 ^ (5 - 1) - 1 = 80 := by decide
  have c3 : (3 - 1) * (3 ^ (5 - 1) - 3 ^ ((5 - 1) / 2)) / 2 = 72 := by decide
  have h1 : ((5 : ℕ) : ℤ) - 2 = (3 : ℕ) := rfl
  have h2 : (((5 : ℕ) : ℤ) - 3) / 2 = (1 : ℕ) := rfl
  rw [c1, c2, c3, h1, h2, zpow_natCast, zpow_natCast]
  simp only [Nat.cast_ofNat]
  have w1 : ((3 : ℚ) - 1) * ((3 : ℚ) ^ 3 - (3 : ℚ) ^ 1) = 48 := by norm_num
  have w2 : ((3 : ℚ) - 1) * (3 : ℚ) ^ 3 = 54 := by norm_num
  have w3 : ((3 : ℚ) - 1) * ((3 : ℚ) ^ 3 + (3 : ℚ) ^ 1) = 60 := by norm_num
  rw [w1, w2, w3]

theorem prove_claim_8 : claim_8 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro F _ _ _ hcard
  haveI : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hfrob : ∀ z : F, z ^ 243 = z := by
    intro z
    have : Fintype.card F = 243 := by norm_num at hcard; exact hcard
    rw [← this]; exact FiniteField.pow_card z
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  let Qform : QuadraticForm (ZMod 3) F := traceMonomialQuad 1 2 + traceMonomialQuad 1 0
  have hQeq : ∀ x : F, Qform x = Algebra.trace (ZMod 3) F (x ^ 10 - x ^ 6 - x ^ 2) := by
    intro x
    change Algebra.trace (ZMod 3) F (1 * x ^ (3 ^ 2 + 1)) +
      Algebra.trace (ZMod 3) F (1 * x ^ (3 ^ 0 + 1)) =
      Algebra.trace (ZMod 3) F (x ^ 10 - x ^ 6 - x ^ 2)
    have h6 : Algebra.trace (ZMod 3) F (x ^ 6) = Algebra.trace (ZMod 3) F (x ^ 2) := by
      have : x ^ 6 = (x ^ 2) ^ 3 := by ring
      rw [this, trace_pow_p_eq]
    rw [map_sub, map_sub, h6]
    have h2eq : x ^ (3 ^ 2 + 1) = x ^ 10 := by norm_num
    have h0eq : x ^ (3 ^ 0 + 1) = x ^ 2 := by norm_num
    rw [one_mul, one_mul, h2eq, h0eq]
    have h3z : (3 : ZMod 3) = 0 := rfl
    linear_combination Algebra.trace (ZMod 3) F (x ^ 2) * h3z
  have hbent : IsBent 3 5 Qform := by
    rw [isBent_iff_quadRank_eq (p := 3) (m := 5) ⟨1, rfl⟩ hcard]
    have hrad : quadRadical Qform = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [mem_quadRadical_iff] at hy
      have hpol : ∀ x : F, Algebra.trace (ZMod 3) F (x * (y ^ 27 + y ^ 9 - y)) = 0 := by
        intro x
        have h1 : QuadraticMap.polar Qform x y =
            Algebra.trace (ZMod 3) F (x ^ 9 * y + x * y ^ 9 + 2 * x * y) := by
          unfold QuadraticMap.polar
          simp only [Qform, add_apply, traceMonomialQuad_apply, one_mul]
          rw [show (3 ^ 2 + 1 : ℕ) = 10 by norm_num, show (3 ^ 0 + 1 : ℕ) = 2 by norm_num]
          rw [← map_add, ← map_add, ← map_add, ← map_sub, ← map_sub]
          congr 1
          have h9 : (x + y) ^ 9 = x ^ 9 + y ^ 9 := by
            have := add_pow_char_pow (p := 3) x y 2
            simpa using this
          calc (x + y) ^ 10 + (x + y) ^ 2 - (x ^ 10 + x ^ 2) - (y ^ 10 + y ^ 2)
              = (x + y) ^ 9 * (x + y) + (x + y) ^ 2 - (x ^ 10 + x ^ 2) - (y ^ 10 + y ^ 2) := by ring
            _ = (x ^ 9 + y ^ 9) * (x + y) + (x + y) ^ 2 - (x ^ 10 + x ^ 2) - (y ^ 10 + y ^ 2) := by rw [h9]
            _ = x ^ 9 * y + x * y ^ 9 + 2 * x * y := by ring
        have h2 : Algebra.trace (ZMod 3) F (x ^ 9 * y) = Algebra.trace (ZMod 3) F (x * y ^ 27) := by
          rw [← trace_pow_p_pow_eq (p := 3) 3 (x ^ 9 * y), show (3 ^ 3 : ℕ) = 27 by norm_num,
            mul_pow, ← pow_mul, show 9 * 27 = 243 by norm_num, hfrob]
        have hyx := hy x
        rw [h1, map_add, map_add, h2, ← map_add, ← map_add] at hyx
        have h3eq : x * y ^ 27 + x * y ^ 9 + 2 * x * y = x * (y ^ 27 + y ^ 9 - y) := by
          linear_combination x * y * hchar3
        rwa [h3eq] at hyx
      have hL0 : y ^ 27 + y ^ 9 - y = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := trace_zmod_nondegenerate (p := 3) hne
        rw [mul_comm] at hx
        exact hx (hpol x)
      have hL3 : y ^ 81 + y ^ 27 - y ^ 3 = 0 := by
        have h := congrArg (fun z : F => z ^ 3) hL0
        simp only [zero_pow (by omega : 3 ≠ 0)] at h
        have hsub : (y ^ 27 + y ^ 9 - y) ^ 3 = y ^ 81 + y ^ 27 - y ^ 3 := by
          rw [sub_eq_add_neg, add_pow_char, add_pow_char,
            show (-y) ^ 3 = -(y ^ 3) by ring, ← pow_mul, ← pow_mul]
          ring
        rwa [hsub] at h
      have hL81 : y ^ 9 + y ^ 3 - y ^ 81 = 0 := by
        have h := congrArg (fun z : F => z ^ (3 ^ 4)) hL0
        simp only [zero_pow (by omega : 3 ^ 4 ≠ 0)] at h
        have hsub : (y ^ 27 + y ^ 9 - y) ^ (3 ^ 4) = y ^ 9 + y ^ 3 - y ^ 81 := by
          rw [sub_eq_add_neg, add_pow_char_pow, add_pow_char_pow]
          have hneg : (-y) ^ (3 ^ 4) = -(y ^ 81) := by
            have ho : Odd (3 ^ 4) := Odd.pow ⟨1, rfl⟩
            rw [ho.neg_pow]; norm_num
          rw [hneg, ← pow_mul, ← pow_mul, show 3 ^ 4 = 81 by norm_num]
          have h1 : y ^ (27 * 81) = y ^ 9 := by
            calc y ^ (27 * 81) = (y ^ 243) ^ 9 := by ring
              _ = y ^ 9 := by rw [hfrob]
          have h2 : y ^ (9 * 81) = y ^ 3 := by
            calc y ^ (9 * 81) = (y ^ 243) ^ 3 := by ring
              _ = y ^ 3 := by rw [hfrob]
          rw [h1, h2]; ring
        rwa [hsub] at h
      linear_combination -(hL0 - hL3 - hL81)
    rw [quadRank, finrank_eq_of_card_eq_pow hcard, hrad, finrank_bot, Nat.sub_zero]
  have hDQ_eq : D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ 10 - x ^ 6 - x ^ 2)) = D_Q Qform := by
    ext x; simp [D_Q, hQeq]
  obtain ⟨hdq, hdim, _, hwm⟩ := main_odd_ge_three (p := 3) (m := 5) ⟨1, rfl⟩ ⟨2, rfl⟩ (by omega) hcard Qform hbent
  obtain ⟨hc, hfr, _, hmd, hwm_eq⟩ := code_congr_D (p := 3) hDQ_eq
  dsimp only
  rw [hc, hfr, hmd, hwm_eq]
  rw [table1Multiset_3_5] at hwm
  refine ⟨by norm_num at hdq; exact hdq, hdim, ?_, hwm⟩
  exact hasMinDist_of_three_weights (linearCodeD 3 (D_Q Qform))
    (w₁ := 48) (w₂ := 54) (w₃ := 60) (c₁ := 90)
    (by omega) (by omega) (by omega) (by omega) hwm

/-- Refutation of Example 2 (example-planar-even): for p=3, m=6, Q_1(x) = Tr(x^10) has |D_Q1| = 260 != 224. -/
theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 6
  letI : Fintype F := Fintype.ofFinite _
  have hcard : Fintype.card F = 3 ^ 6 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 6 (by omega)
  haveI : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hfrob729 : ∀ z : F, z ^ 729 = z := by
    intro z; have : Fintype.card F = 729 := by norm_num at hcard; exact hcard
    rw [← this]; exact FiniteField.pow_card z
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf (g : F) = 3 ^ 6 - 1 := by
    have h1 : orderOf g = 3 ^ 6 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    have heq : orderOf (g : F) = orderOf g := by
      apply Nat.dvd_antisymm
      · exact orderOf_dvd_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one])
      · apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [heq, h1]
  have hres := (h F hcard (g : F) hord_g).1.1
  -- Step 1: |D_{Tr(x^10)}| = |D_{Tr(x^2)}| since x ↦ x^5 is a bijection (5 * 437 = 728 * 3 + 1)
  have hpow5_bij : (D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ (3 ^ 2 + 1)))).card =
      (D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2))).card := by
    have hinv : ∀ x : F, (x ^ 5) ^ 437 = x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · have h728 : x ^ 728 = 1 := by
          have : x ^ 728 * x = 1 * x := by rw [← pow_succ, one_mul]; exact hfrob729 x
          exact mul_right_cancel₀ hx this
        calc (x ^ 5) ^ 437 = x ^ (728 * 3 + 1) := by ring
          _ = (x ^ 728) ^ 3 * x := by rw [pow_add, pow_mul, pow_one]
          _ = x := by rw [h728, one_pow, one_mul]
    have hinv2 : ∀ x : F, (x ^ 437) ^ 5 = x := by
      intro x; rw [← pow_mul, mul_comm 437 5, pow_mul]; exact hinv x
    refine Finset.card_bij (fun x _ => x ^ 5) ?_ ?_ ?_
    · intro x hx
      simp only [D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨pow_ne_zero 5 hx.1, ?_⟩
      rw [← pow_mul]
      exact hx.2
    · intro x1 _ x2 _ heq
      have := congrArg (fun z : F => z ^ 437) heq
      rwa [hinv, hinv] at this
    · intro y hy
      simp only [D_Q, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y ^ 437, ?_, hinv2 y⟩
      simp only [D_Q, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨pow_ne_zero 437 hy.1, ?_⟩
      have h10 : (y ^ 437) ^ (3 ^ 2 + 1) = y ^ 2 := by
        calc (y ^ 437) ^ (3 ^ 2 + 1) = ((y ^ 437) ^ 5) ^ 2 := by ring
          _ = y ^ 2 := by rw [hinv2 y]
      rw [h10]; exact hy.2
  -- Step 2: Count |D_{Tr(x^2)}| = 260 via splitting F = K(1+γ) ⊕ K(1-γ), γ^2 = -1, K = {a | a^27 = a}
  have hneg1_sq : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff, hcard]; decide
  obtain ⟨γ, hγ⟩ := hneg1_sq
  have hγ2 : γ ^ 2 = -1 := by rw [sq, ← hγ]
  have hγ27 : γ ^ 27 = -γ := by
    calc γ ^ 27 = γ * (γ ^ 2) ^ 13 := by ring
      _ = γ * (-1) ^ 13 := by rw [hγ2]
      _ = -γ := by norm_num
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  let K : Subfield F :=
    { carrier := {z : F | z ^ 27 = z}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := add_pow_char_pow (p := 3) a b 3
        simpa [ha, hb] using this
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        have ho : Odd 27 := ⟨13, rfl⟩
        rw [ho.neg_pow, ha]
      inv_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq] at ha ⊢; rw [inv_pow, ha] }
  -- Bijection K × K ≃ F via (u, v) ↦ u * (1 + γ) + v * (1 - γ)
  have h1p27 : (1 + γ) ^ 27 = 1 - γ := by
    have := add_pow_char_pow (p := 3) (1 : F) γ 3
    simp only [one_pow, show (3 ^ 3 : ℕ) = 27 by norm_num, hγ27] at this
    rw [this]; ring
  have h1m27 : (1 - γ) ^ 27 = 1 + γ := by
    have := add_pow_char_pow (p := 3) (1 : F) (-γ) 3
    have ho : Odd 27 := ⟨13, rfl⟩
    simp only [one_pow, show (3 ^ 3 : ℕ) = 27 by norm_num, ho.neg_pow, hγ27, neg_neg] at this
    rw [sub_eq_add_neg, this]
  let toF : K × K → F := fun uv => uv.1.1 * (1 + γ) + uv.2.1 * (1 - γ)
  let invF : F → K × K := fun x =>
    (⟨(1 - γ) * x + (1 + γ) * x ^ 27, by
      change ((1 - γ) * x + (1 + γ) * x ^ 27) ^ 27 = (1 - γ) * x + (1 + γ) * x ^ 27
      have hadd := add_pow_char_pow (p := 3) ((1 - γ) * x) ((1 + γ) * x ^ 27) 3
      simp only [show (3 ^ 3 : ℕ) = 27 by norm_num, mul_pow, h1m27, h1p27, ← pow_mul,
        show 27 * 27 = 729 by norm_num, hfrob729] at hadd
      rw [hadd, add_comm]⟩,
     ⟨(1 + γ) * x + (1 - γ) * x ^ 27, by
      change ((1 + γ) * x + (1 - γ) * x ^ 27) ^ 27 = (1 + γ) * x + (1 - γ) * x ^ 27
      have hadd := add_pow_char_pow (p := 3) ((1 + γ) * x) ((1 - γ) * x ^ 27) 3
      simp only [show (3 ^ 3 : ℕ) = 27 by norm_num, mul_pow, h1m27, h1p27, ← pow_mul,
        show 27 * 27 = 729 by norm_num, hfrob729] at hadd
      rw [hadd, add_comm]⟩)
  have hleft : ∀ uv : K × K, invF (toF uv) = uv := by
    rintro ⟨u, v⟩
    have hu27 : u.1 ^ 27 = u.1 := u.2
    have hv27 : v.1 ^ 27 = v.1 := v.2
    have hto27 : (toF (u, v)) ^ 27 = u.1 * (1 - γ) + v.1 * (1 + γ) := by
      have hadd := add_pow_char_pow (p := 3) (u.1 * (1 + γ)) (v.1 * (1 - γ)) 3
      simp only [show (3 ^ 3 : ℕ) = 27 by norm_num, mul_pow, hu27, hv27, h1p27, h1m27] at hadd
      exact hadd
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (1 - γ) * (u.1 * (1 + γ) + v.1 * (1 - γ)) + (1 + γ) * (toF (u, v)) ^ 27 = u.1
      rw [hto27]
      linear_combination (-2 * u.1 + 2 * v.1) * hγ2 + u.1 * hchar3
    · change (1 + γ) * (u.1 * (1 + γ) + v.1 * (1 - γ)) + (1 - γ) * (toF (u, v)) ^ 27 = v.1
      rw [hto27]
      linear_combination (-2 * v.1 + 2 * u.1) * hγ2 + v.1 * hchar3
  have hright : ∀ x : F, toF (invF x) = x := by
    intro x
    change ((1 - γ) * x + (1 + γ) * x ^ 27) * (1 + γ) +
      ((1 + γ) * x + (1 - γ) * x ^ 27) * (1 - γ) = x
    linear_combination (-2 * x + 2 * x ^ 27) * hγ2 + x * hchar3
  have hK_card : Fintype.card K = 27 := by
    have heq_card : Fintype.card (K × K) = Fintype.card F :=
      Fintype.card_congr ⟨toF, invF, hleft, hright⟩
    rw [Fintype.card_prod, hcard] at heq_card
    have : Fintype.card K * Fintype.card K = 27 * 27 := by norm_num at heq_card; exact heq_card
    nlinarith
  have htr_toF : ∀ u v : K,
      Algebra.trace (ZMod 3) F ((toF (u, v)) ^ 2) = Algebra.trace (ZMod 3) F (u.1 * v.1) := by
    intro u v
    have hsq : (toF (u, v)) ^ 2 = (v.1 ^ 2 - u.1 ^ 2) * γ + u.1 * v.1 := by
      change (u.1 * (1 + γ) + v.1 * (1 - γ)) ^ 2 = (v.1 ^ 2 - u.1 ^ 2) * γ + u.1 * v.1
      linear_combination (u.1 ^ 2 + v.1 ^ 2 - 2 * u.1 * v.1) * hγ2 +
        (u.1 ^ 2 * γ - v.1 ^ 2 * γ + u.1 * v.1) * hchar3
    rw [hsq, map_add]
    have htr0 : Algebra.trace (ZMod 3) F ((v.1 ^ 2 - u.1 ^ 2) * γ) = 0 := by
      have h27 : ((v.1 ^ 2 - u.1 ^ 2) * γ) ^ (3 ^ 3) = -((v.1 ^ 2 - u.1 ^ 2) * γ) := by
        have hsub : (v.1 ^ 2 - u.1 ^ 2) ^ 27 = v.1 ^ 2 - u.1 ^ 2 := by
          have hv2 : (v.1 ^ 2) ^ 27 = v.1 ^ 2 := by rw [← pow_mul, mul_comm 2 27, pow_mul, v.2]
          have hu2 : (u.1 ^ 2) ^ 27 = u.1 ^ 2 := by rw [← pow_mul, mul_comm 2 27, pow_mul, u.2]
          have hadd := add_pow_char_pow (p := 3) (v.1 ^ 2) (-(u.1 ^ 2)) 3
          have ho : Odd 27 := ⟨13, rfl⟩
          simp only [show (3 ^ 3 : ℕ) = 27 by norm_num, ho.neg_pow, hv2, hu2] at hadd
          rw [sub_eq_add_neg, hadd]
        rw [show (3 ^ 3 : ℕ) = 27 by norm_num, mul_pow, hsub, hγ27]; ring
      have heq := trace_pow_p_pow_eq (p := 3) 3 ((v.1 ^ 2 - u.1 ^ 2) * γ)
      rw [h27, map_neg] at heq
      have h2 : (2 : ZMod 3) * Algebra.trace (ZMod 3) F ((v.1 ^ 2 - u.1 ^ 2) * γ) = 0 := by
        linear_combination -heq
      exact (mul_eq_zero.mp h2).resolve_left (by decide)
    rw [htr0, zero_add]
  -- Count {(u, v) : K × K | Tr(u * v) = 0} = 27 + 26 * 9 = 261
  have hzeros_KK : (Finset.univ.filter (fun uv : K × K =>
      Algebra.trace (ZMod 3) F (uv.1.1 * uv.2.1) = 0)).card = 261 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun uv : K × K => uv.1)
      (s := Finset.univ.filter (fun uv : K × K => Algebra.trace (ZMod 3) F (uv.1.1 * uv.2.1) = 0))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have h0term : ((Finset.univ.filter (fun uv : K × K =>
        Algebra.trace (ZMod 3) F (uv.1.1 * uv.2.1) = 0)).filter (fun uv => uv.1 = 0)).card = 27 := by
      have hbij : ((Finset.univ.filter (fun uv : K × K =>
          Algebra.trace (ZMod 3) F (uv.1.1 * uv.2.1) = 0)).filter (fun uv => uv.1 = 0)).card =
          Fintype.card K := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro uv1 h1 uv2 h2 h
          have hu1 := (Finset.mem_filter.mp h1).2
          have hu2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext (hu1.trans hu2.symm) h
        · intro v _; exact ⟨(0, v), by simp, rfl⟩
      rw [hbij, hK_card]
    have hnz_term : ∀ u ∈ Finset.univ.erase (0 : K),
        ((Finset.univ.filter (fun uv : K × K =>
          Algebra.trace (ZMod 3) F (uv.1.1 * uv.2.1) = 0)).filter (fun uv => uv.1 = u)).card = 9 := by
      intro u hu
      have hu0 : u.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hu).1 (Subtype.ext h0)
      let Lu : K →ₗ[ZMod 3] ZMod 3 :=
        { toFun := fun v => Algebra.trace (ZMod 3) F (u.1 * v.1)
          map_add' := fun v1 v2 => by simp [mul_add, map_add]
          map_smul' := fun a v => by
            change Algebra.trace (ZMod 3) F (u.1 * (a • v.1)) = a • Algebra.trace (ZMod 3) F (u.1 * v.1)
            rw [Algebra.mul_smul_comm, map_smul] }
      have hLu_ne : Lu ≠ 0 := by
        intro hLu0
        obtain ⟨z, hz⟩ := trace_zmod_nondegenerate (p := 3) hu0
        have hwK : z + z ^ 27 ∈ K := by
          change (z + z ^ 27) ^ 27 = z + z ^ 27
          have hadd := add_pow_char_pow (p := 3) z (z ^ 27) 3
          simp only [show (3 ^ 3 : ℕ) = 27 by norm_num, ← pow_mul, show 27 * 27 = 729 by norm_num,
            hfrob729] at hadd
          rw [hadd, add_comm]
        have h0 : Lu ⟨z + z ^ 27, hwK⟩ = 0 := by rw [hLu0]; rfl
        change Algebra.trace (ZMod 3) F (u.1 * (z + z ^ 27)) = 0 at h0
        rw [mul_add, map_add] at h0
        have htr2 : Algebra.trace (ZMod 3) F (u.1 * z ^ 27) = Algebra.trace (ZMod 3) F (u.1 * z) := by
          rw [← trace_pow_p_pow_eq (p := 3) 3 (u.1 * z), show (3 ^ 3 : ℕ) = 27 by norm_num,
            mul_pow, u.2]
        rw [htr2] at h0
        have h2 : (2 : ZMod 3) * Algebra.trace (ZMod 3) F (u.1 * z) = 0 := by
          linear_combination h0
        exact hz ((mul_eq_zero.mp h2).resolve_left (by decide))
      have hsurj : Function.Surjective Lu := by
        obtain ⟨v0, hv0⟩ : ∃ v0 : K, Lu v0 ≠ 0 := by
          by_contra h; push Not at h; exact hLu_ne (LinearMap.ext h)
        intro a
        exact ⟨(a * (Lu v0)⁻¹) • v0, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv0, mul_one]⟩
      have hK_dim : Module.finrank (ZMod 3) K = 3 := by
        have h1 := Module.card_eq_pow_finrank (K := ZMod 3) (V := K)
        rw [ZMod.card, hK_card] at h1
        have : 3 ^ 3 = 3 ^ Module.finrank (ZMod 3) K := by norm_num at h1 ⊢; exact h1
        exact (Nat.pow_right_injective (by omega : 1 < 3) this).symm
      have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker Lu) = 2 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker Lu
        have hrg : Module.finrank (ZMod 3) (LinearMap.range Lu) = 1 := by
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
        omega
      have hker_card := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker Lu)
      rw [ZMod.card, hker_dim] at hker_card
      have hbij : ((Finset.univ.filter (fun uv : K × K =>
            Algebra.trace (ZMod 3) F (uv.1.1 * uv.2.1) = 0)).filter (fun uv => uv.1 = u)).card =
          Fintype.card (LinearMap.ker Lu) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun uv huv => ⟨uv.2, LinearMap.mem_ker.mpr (by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).2
            have h2 := (Finset.mem_filter.mp huv).2
            rwa [h2] at h1)⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro uv1 h1 uv2 h2 h
          exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
            (congrArg Subtype.val h)
        · intro v _
          exact ⟨(u, v.1), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp v.2⟩, rfl⟩, rfl⟩
      rw [hbij, hker_card]
      norm_num
    rw [h0term, Finset.sum_congr rfl hnz_term, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK_card]
    norm_num
  have hDQ2_card : (D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2))).card = 260 := by
    have hzeros_F : (Finset.univ.filter (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2) = 0)).card = 261 := by
      rw [← hzeros_KK]
      symm
      refine Finset.card_bij (fun uv _ => toF uv) ?_ ?_ ?_
      · rintro ⟨u, v⟩ huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rw [htr_toF u v]; exact huv
      · intro uv1 _ uv2 _ heq; have := congrArg invF heq; rwa [hleft, hleft] at this
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨invF x, ?_, hright x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← htr_toF, hright]; exact hx
    have hdiff : D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2)) =
        (Finset.univ.filter (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2) = 0)).erase 0 := by
      ext x; simp [D_Q, and_comm]
    have h0mem : (0 : F) ∈ Finset.univ.filter (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2) = 0) := by simp
    rw [hdiff, Finset.card_erase_of_mem h0mem, hzeros_F]
  rw [hpow5_bij, hDQ2_card] at hres
  omega

theorem prove_claim_12 : claim_12 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro F _ _ _ hcard
  have hc : (1 : F) + (1 : F) ^ (3 ^ 2) ≠ 0 :=
    one_add_one_pow_ne_zero (p := 3) ⟨1, rfl⟩ _
  obtain ⟨hbent, htypeIII, _⟩ :=
    kasami_bent_and_typeIII (p := 3) (h := 2) (F := F) ⟨1, rfl⟩ (by omega) hcard hc
  obtain ⟨hdq_z, hdim, hwm⟩ := main_even_nonempty (p := 3) (m := 4) ⟨1, rfl⟩ ⟨2, rfl⟩ (by omega)
    hcard (traceMonomialQuad (p := 3) (F := F) 1 2) hbent (-1) (Or.inr ⟨rfl, htypeIII⟩) (Or.inl le_rfl)
  have hQeq : D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ (3 ^ 2 + 1))) =
      D_Q (traceMonomialQuad (p := 3) (F := F) 1 2) := by
    ext x; simp [D_Q]
  have hwm_eval : table2Multiset 3 4 (-1) =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 60 (12 : ℚ) +
      Multiset.replicate 20 (18 : ℚ) := by
    have c1 : ((3 : ℤ) ^ (4 - 1) + -1 * ((3 : ℤ) - 1) * (3 : ℤ) ^ ((4 - 2) / 2) - 1).toNat = 20 := by decide
    have c2 : (3 - 1) * ((3 : ℤ) ^ (4 - 1) - -1 * (3 : ℤ) ^ ((4 - 2) / 2)).toNat = 60 := by decide
    have w1 : ((3 : ℚ) - 1) * (3 : ℚ) ^ (4 - 2) = 18 := by norm_num
    have w2 : ((3 : ℚ) - 1) * ((3 : ℚ) ^ (4 - 2) + ((-1 : ℤ) : ℚ) * (3 : ℚ) ^ ((4 - 2) / 2)) = 12 := by norm_num
    unfold table2Multiset
    simp only [Nat.cast_ofNat]
    rw [c1, c2, w1, w2]
    ac_rfl
  rw [hwm_eval] at hwm
  obtain ⟨hc, hfr, _, hmd, hwm_eq⟩ := code_congr_D (p := 3) hQeq
  dsimp only
  rw [hc, hfr, hmd, hwm_eq]
  have hdq20 : (D_Q (traceMonomialQuad (p := 3) (F := F) 1 2)).card = 20 := by
    have hz : ((D_Q (traceMonomialQuad (p := 3) (F := F) 1 2)).card : ℤ) = 20 := by
      simpa [show 4 - 1 = 3 by rfl, show (4 - 2) / 2 = 1 by rfl] using hdq_z
    exact_mod_cast hz
  refine ⟨hdq20, hdim,
    hasMinDist_of_two_weights (linearCodeD 3 (D_Q (traceMonomialQuad (p := 3) (F := F) 1 2)))
      (w₁ := 12) (w₂ := 18) (c₁ := 60)
      (by omega) (by omega) (by omega) hwm, hwm, ?_⟩
  intro C d hCdim hCmin
  by_contra hgt
  push Not at hgt
  have hgb := griesmer_bound (p := 3) 4 C hCdim (by omega) hCmin.2
  have hmono : griesmerSum 3 4 13 ≤ griesmerSum 3 4 d := by
    refine Finset.sum_le_sum fun i _ => Nat.div_le_div_right (by omega)
  have h13 : griesmerSum 3 4 13 = 21 := by decide
  omega

/-- Lemma 5: Q(x) = H(x^2) for the Helleseth-Gong function is a quadratic Bent function. -/
theorem prove_claim_13 : claim_13 := by
  intro p m l s hp hodd hm_pos b hparams F _ _ _ hcard
  rcases hparams with ⟨hm_eq, hs1, hs2l, hgcd, hb0, hbis, hbsym⟩
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hm_dim : Module.finrank (ZMod p) F = m := finrank_eq_of_card_eq_pow hcard
  have hfrobm : ∀ z : F, z ^ (p ^ m) = z := by
    intro z; rw [← hcard]; exact FiniteField.pow_card z
  haveI : NeZero m := ⟨hm_pos.ne'⟩
  -- Symmetry b (-k) = b k for all k : ZMod m
  have hb_neg : ∀ k : ZMod m, b (-k) = b k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hlt : k.val < m := ZMod.val_lt k
      have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h))
      have hneg_eq : -k = ((2 * l + 1 - k.val : ℕ) : ZMod m) := by
        have h1 : ((2 * l + 1 - k.val : ℕ) : ZMod m) + k = 0 := by
          conv_lhs => rhs; rw [← ZMod.natCast_zmod_val k]
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : k.val ≤ 2 * l + 1),
            ← hm_eq, ZMod.natCast_self]
        exact (eq_neg_of_add_eq_zero_left h1).symm
      by_cases hkl : k.val ≤ l
      · rw [hneg_eq, ← hbsym k.val hpos hkl, ZMod.natCast_zmod_val]
      · have hi1 : 1 ≤ 2 * l + 1 - k.val := by omega
        have hil : 2 * l + 1 - k.val ≤ l := by omega
        have hsym := hbsym (2 * l + 1 - k.val) hi1 hil
        have hback : 2 * l + 1 - (2 * l + 1 - k.val) = k.val := by omega
        rw [hback, ZMod.natCast_zmod_val] at hsym
        rw [hneg_eq, hsym]
  let Qform : QuadraticForm (ZMod p) F :=
    traceMonomialQuad (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) 0 +
    ∑ i ∈ Finset.Icc 1 l,
      traceMonomialQuad (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) (2 * i)
  refine ⟨Qform, ?_, ?_⟩
  · intro x
    simp only [Qform, add_apply, QuadraticMap.sum_apply, traceMonomialQuad_apply, pow_zero,
      hgFunc, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; congr 1
    have heven : 2 ∣ p ^ (2 * i) + 1 := by
      obtain ⟨t, ht⟩ := Odd.pow (n := 2 * i) hodd
      exact ⟨t + 1, by omega⟩
    rw [← pow_mul, Nat.mul_div_cancel' heven]
  · rw [isBent_iff_quadRank_eq hodd hcard Qform]
    have hrad : quadRadical Qform = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [mem_quadRadical_iff] at hy
      -- Polar form equals Tr(x * L y) where L y = ∑ k : ZMod m, b k * y^(p^(k.val))
      let Ly : F := ∑ k : ZMod m, algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val)
      have hpol : ∀ x : F, QuadraticMap.polar Qform x y = Algebra.trace (ZMod p) F (x * Ly) := by
        intro x
        have h2u0 : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
          obtain ⟨k, rfl⟩ := hodd
          have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          rw [hdiv]
          have : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
              ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) := by push_cast; ring
          rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
        have hterm0 : QuadraticMap.polar
            (traceMonomialQuad (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) 0) x y =
            Algebra.trace (ZMod p) F (x * (algebraMap (ZMod p) F (b 0) * y ^ (p ^ (0 : ZMod m).val))) := by
          unfold QuadraticMap.polar
          simp only [traceMonomialQuad_apply, pow_zero, ZMod.val_zero, pow_one]
          rw [← map_sub, ← map_sub]
          congr 1
          have h2eq : (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) * ((x + y) ^ 2 - x ^ 2 - y ^ 2) =
              x * (algebraMap (ZMod p) F ((2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) * y) := by
            rw [map_mul, map_ofNat]; ring
          calc algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * (x + y) ^ (1 + 1) -
                algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * x ^ (1 + 1) -
                algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * y ^ (1 + 1)
              = algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p) * ((x + y) ^ 2 - x ^ 2 - y ^ 2) := by ring
            _ = x * (algebraMap (ZMod p) F ((2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) * y) := h2eq
            _ = x * (algebraMap (ZMod p) F (b 0) * y) := by rw [h2u0, hb0]
        have htermi : ∀ i ∈ Finset.Icc 1 l,
            QuadraticMap.polar
              (traceMonomialQuad (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) (2 * i)) x y =
            Algebra.trace (ZMod p) F
              (x * (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i)) +
                    algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (m - 2 * i)))) := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hil : i ≤ l := (Finset.mem_Icc.mp hi).2
          have h2ilt : 2 * i < m := by omega
          unfold QuadraticMap.polar
          simp only [traceMonomialQuad_apply]
          rw [← map_sub, ← map_sub]
          have hpol_raw :
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * (x + y) ^ (p ^ (2 * i) + 1) -
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * x ^ (p ^ (2 * i) + 1) -
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i) + 1) =
              algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * (x ^ (p ^ (2 * i)) * y) +
              x * (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i))) := by
            rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow]
            ring
          rw [hpol_raw, map_add]
          have hshift : Algebra.trace (ZMod p) F
              (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * (x ^ (p ^ (2 * i)) * y)) =
              Algebra.trace (ZMod p) F
                (x * (algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (m - 2 * i)))) := by
            rw [← trace_pow_p_pow_eq (m - 2 * i)]
            have hcoef : (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) ^ (p ^ (m - 2 * i)) =
                algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) := by
              rw [hb_neg, ← map_pow]
              congr 1
              induction (m - 2 * i) with
              | zero => simp
              | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
            rw [mul_pow, mul_pow, hcoef, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h2ilt.le, hfrobm]
            congr 1; ring
          rw [hshift, ← map_add, ← mul_add, add_comm]
        have hpol_sum : QuadraticMap.polar Qform x y =
            QuadraticMap.polar
              (traceMonomialQuad (algebraMap (ZMod p) F (((p + 1) / 2 : ℕ) : ZMod p)) 0) x y +
            ∑ i ∈ Finset.Icc 1 l, QuadraticMap.polar
              (traceMonomialQuad (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m)))) (2 * i)) x y := by
          unfold QuadraticMap.polar
          simp only [Qform, add_apply, QuadraticMap.sum_apply, Finset.sum_sub_distrib]
          ring
        rw [hpol_sum, hterm0, Finset.sum_congr rfl htermi, ← map_sum, ← map_add, ← Finset.mul_sum,
          ← mul_add]
        congr 2
        -- Show b 0 * y^1 + ∑ i ∈ Icc 1 l, (b(2i) y^(p^(2i)) + b(-2i) y^(p^(m-2i))) = Ly
        have hpair : ∑ i ∈ Finset.Icc 1 l,
            (algebraMap (ZMod p) F (b (((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (2 * i)) +
             algebraMap (ZMod p) F (b (-((2 * i : ℕ) : ZMod m))) * y ^ (p ^ (m - 2 * i))) =
            ∑ k ∈ Finset.univ.erase (0 : ZMod m),
              algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val) := by
          let f1 : ℕ → ZMod m := fun i => ((2 * i : ℕ) : ZMod m)
          let f2 : ℕ → ZMod m := fun i => (((m - 2 * i : ℕ) : ZMod m))
          have hf1_val : ∀ i ∈ Finset.Icc 1 l, (f1 i).val = 2 * i := by
            intro i hi; have := (Finset.mem_Icc.mp hi).2; exact ZMod.val_natCast_of_lt (by omega)
          have hf2_val : ∀ i ∈ Finset.Icc 1 l, (f2 i).val = m - 2 * i := by
            intro i hi; have := (Finset.mem_Icc.mp hi).1; exact ZMod.val_natCast_of_lt (by omega)
          have hf2_eq : ∀ i ∈ Finset.Icc 1 l, f2 i = -f1 i := by
            intro i hi
            have hlt : 2 * i ≤ m := by have := (Finset.mem_Icc.mp hi).2; omega
            have h0 : f2 i + f1 i = 0 := by
              dsimp only [f1, f2]
              rw [← Nat.cast_add, Nat.sub_add_cancel hlt, ZMod.natCast_self]
            exact eq_neg_of_add_eq_zero_left h0
          have hdisj : Disjoint ((Finset.Icc 1 l).image f1) ((Finset.Icc 1 l).image f2) := by
            rw [Finset.disjoint_left]
            intro k h1 h2
            rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨j, hj, hij⟩
            have hv1 := congrArg ZMod.val hij
            rw [hf1_val i hi, hf2_val j hj] at hv1
            have := (Finset.mem_Icc.mp hi).2
            have := (Finset.mem_Icc.mp hj).2
            omega
          have hunion : (Finset.Icc 1 l).image f1 ∪ (Finset.Icc 1 l).image f2 =
              Finset.univ.erase (0 : ZMod m) := by
            ext k
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_erase,
              Finset.mem_univ, and_true]
            constructor
            · rintro (⟨i, ⟨hi1, hil⟩, rfl⟩ | ⟨i, ⟨hi1, hil⟩, rfl⟩)
              · intro h0; have := congrArg ZMod.val h0; rw [hf1_val i (Finset.mem_Icc.mpr ⟨hi1, hil⟩), ZMod.val_zero] at this; omega
              · intro h0; have := congrArg ZMod.val h0; rw [hf2_val i (Finset.mem_Icc.mpr ⟨hi1, hil⟩), ZMod.val_zero] at this; omega
            · intro hk0
              have hlt : k.val < m := ZMod.val_lt k
              have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h))
              rcases Nat.even_or_odd k.val with ⟨t, ht⟩ | ⟨t, ht⟩
              · left; refine ⟨t, ⟨by omega, by omega⟩, ?_⟩
                apply ZMod.val_injective; rw [hf1_val t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; omega
              · right; refine ⟨l - t, ⟨by omega, by omega⟩, ?_⟩
                apply ZMod.val_injective; rw [hf2_val (l - t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; omega
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun i hi => by rw [hf1_val i hi]
            · intro i hi j hj hij
              have := congrArg ZMod.val hij; rw [hf1_val i hi, hf1_val j hj] at this; omega
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun i hi => by rw [hf2_val i hi, hf2_eq i hi]
            · intro i hi j hj hij
              have := congrArg ZMod.val hij
              rw [hf2_val i hi, hf2_val j hj] at this
              have := (Finset.mem_Icc.mp hi).2
              have := (Finset.mem_Icc.mp hj).2
              omega
        rw [hpair]
        exact Finset.add_sum_erase Finset.univ
          (fun k : ZMod m => algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val))
          (Finset.mem_univ (0 : ZMod m))
      have hLy0 : Ly = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := trace_zmod_nondegenerate (p := p) hne
        rw [mul_comm] at hx
        exact hx (by rw [← hpol x]; exact hy x)
      -- Reindex Ly by k = j * s and compute Ly + Ly^(p^s) = 2 * (-1)^l * y^(p^(((l+1)*s) % m))
      have hs_unit : IsUnit (s : ZMod m) := by
        rw [ZMod.isUnit_iff_coprime, hm_eq]; exact hgcd
      obtain ⟨su, hsu⟩ := hs_unit
      let eMul : ZMod m ≃ ZMod m :=
        { toFun := fun j => j * (s : ZMod m)
          invFun := fun k => k * ((su⁻¹ : (ZMod m)ˣ) : ZMod m)
          left_inv := fun j => by
            dsimp only
            rw [mul_assoc, ← hsu, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          right_inv := fun k => by
            dsimp only
            rw [mul_assoc, ← hsu, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] }
      have hLy_reidx : Ly = ∑ j : ZMod m,
          algebraMap (ZMod p) F (b (j * (s : ZMod m))) * y ^ (p ^ (j * (s : ZMod m)).val) :=
        (Equiv.sum_comp eMul (fun k => algebraMap (ZMod p) F (b k) * y ^ (p ^ k.val))).symm
      have hfrob_mod : ∀ a : ℕ, y ^ (p ^ (a % m)) = y ^ (p ^ a) := by
        intro a
        have hdiv : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul]
        have hpow_m : ∀ t : ℕ, y ^ (p ^ (m * t)) = y := by
          intro t
          induction t with
          | zero => simp
          | succ t iht => rw [Nat.mul_succ, pow_add, pow_mul, iht, hfrobm]
        rw [hpow_m (a / m)]
      have hsum_frob : ∀ (S : Finset (ZMod m)) (f : ZMod m → F),
          (∑ j ∈ S, f j) ^ (p ^ s) = ∑ j ∈ S, (f j) ^ (p ^ s) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp [zero_pow (pow_ne_zero s (Fact.out : p.Prime).ne_zero)]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]
      have hLy_pow : Ly ^ (p ^ s) = ∑ j : ZMod m,
          algebraMap (ZMod p) F (b (j * (s : ZMod m))) * y ^ (p ^ ((j + 1) * (s : ZMod m)).val) := by
        rw [hLy_reidx, hsum_frob]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← map_pow]
        have hcoef : b (j * (s : ZMod m)) ^ (p ^ s) = b (j * (s : ZMod m)) := by
          have hzmod_frob : ∀ (a : ZMod p) (k : ℕ), a ^ (p ^ k) = a := by
            intro a k
            induction k with
            | zero => simp
            | succ t iht => rw [pow_succ, pow_mul, ZMod.pow_card, iht]
          exact hzmod_frob _ s
        rw [hcoef, ← pow_mul, ← pow_add]
        have hval_add : ((j + 1) * (s : ZMod m)).val = ((j * (s : ZMod m)).val + s) % m := by
          rw [add_mul, one_mul, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        rw [hval_add, hfrob_mod]
      have hLy_pow_shift : Ly ^ (p ^ s) = ∑ r : ZMod m,
          algebraMap (ZMod p) F (b ((r - 1) * (s : ZMod m))) * y ^ (p ^ (r * (s : ZMod m)).val) := by
        rw [hLy_pow]
        have := Equiv.sum_comp (Equiv.subRight (1 : ZMod m))
          (fun j : ZMod m => algebraMap (ZMod p) F (b (j * (s : ZMod m))) *
            y ^ (p ^ ((j + 1) * (s : ZMod m)).val))
        simpa [sub_add_cancel] using this.symm
      have hsum_comb : Ly + Ly ^ (p ^ s) = ∑ r : ZMod m,
          algebraMap (ZMod p) F (b (r * (s : ZMod m)) + b ((r - 1) * (s : ZMod m))) *
            y ^ (p ^ (r * (s : ZMod m)).val) := by
        rw [hLy_pow_shift, hLy_reidx, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by rw [map_add]; ring
      -- Helper: evaluate b (r * s) for every r : ZMod m
      have hb_rs : ∀ r : ZMod m,
          b (r * (s : ZMod m)) =
            if r.val = 0 then 1
            else if r.val ≤ l then (-1 : ZMod p) ^ r.val
            else (-1 : ZMod p) ^ (2 * l + 1 - r.val) := by
        intro r
        have hrlt : r.val < m := ZMod.val_lt r
        by_cases h0 : r.val = 0
        · have hr0 : r = 0 := (ZMod.val_eq_zero r).mp h0
          subst hr0; simp [hb0]
        · simp only [h0, ↓reduceIte]
          by_cases hle : r.val ≤ l
          · simp only [hle, ↓reduceIte]
            have hcast : r * (s : ZMod m) = ((r.val * s : ℕ) : ZMod m) := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val]
            rw [hcast]
            exact hbis r.val (by omega) hle
          · simp only [hle, ↓reduceIte]
            have hi1 : 1 ≤ 2 * l + 1 - r.val := by omega
            have hil : 2 * l + 1 - r.val ≤ l := by omega
            have hneg_r : -r = ((2 * l + 1 - r.val : ℕ) : ZMod m) := by
              have h1 : ((2 * l + 1 - r.val : ℕ) : ZMod m) + r = 0 := by
                conv_lhs => rhs; rw [← ZMod.natCast_zmod_val r]
                rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : r.val ≤ 2 * l + 1),
                  ← hm_eq, ZMod.natCast_self]
              exact (eq_neg_of_add_eq_zero_left h1).symm
            rw [← hb_neg (r * (s : ZMod m)), ← neg_mul, hneg_r, ← Nat.cast_mul]
            exact hbis (2 * l + 1 - r.val) hi1 hil
      let r0 : ZMod m := ((l + 1 : ℕ) : ZMod m)
      have hr0_val : r0.val = l + 1 := ZMod.val_natCast_of_lt (by omega)
      have hterm_zero : ∀ r : ZMod m, r ≠ r0 →
          b (r * (s : ZMod m)) + b ((r - 1) * (s : ZMod m)) = 0 := by
        intro r hne
        have hrlt : r.val < m := ZMod.val_lt r
        have hrne : r.val ≠ l + 1 := fun h => hne (ZMod.val_injective m (by rw [h, hr0_val]))
        rw [hb_rs r, hb_rs (r - 1)]
        by_cases h0 : r.val = 0
        · have hr0' : r = 0 := (ZMod.val_eq_zero r).mp h0
          subst hr0'
          have hm1 : (-1 : ZMod m).val = 2 * l := by
            have : (-1 : ZMod m) = ((2 * l : ℕ) : ZMod m) := by
              have h1 : ((2 * l : ℕ) : ZMod m) + 1 = 0 := by
                rw [← Nat.cast_one, ← Nat.cast_add, ← hm_eq, ZMod.natCast_self]
              exact eq_neg_of_add_eq_zero_left h1 |>.symm
            rw [this, ZMod.val_natCast_of_lt (by omega)]
          have hl1 : 1 ≤ l := by omega
          simp only [ZMod.val_zero, ↓reduceIte, zero_sub, hm1, show 2 * l ≠ 0 by omega,
            show ¬ 2 * l ≤ l by omega, show 2 * l + 1 - 2 * l = 1 by omega, pow_one, add_neg_cancel]
        · have hsub_val : (r - 1).val = r.val - 1 := by
            have h1 : r - 1 = ((r.val - 1 : ℕ) : ZMod m) := by
              symm
              apply eq_sub_of_add_eq
              rw [← (Nat.cast_one : ((1 : ℕ) : ZMod m) = 1), ← Nat.cast_add,
                Nat.sub_add_cancel (by omega : 1 ≤ r.val), ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast_of_lt (by omega)]
          simp only [h0, hsub_val, ↓reduceIte]
          by_cases hle : r.val ≤ l
          · simp only [hle, show r.val - 1 ≤ l by omega, ↓reduceIte]
            by_cases hr1 : r.val = 1
            · simp [hr1, neg_add_cancel]
            · simp only [show r.val - 1 ≠ 0 by omega, ↓reduceIte]
              have hr_eq : r.val = (r.val - 1) + 1 := by omega
              conv_lhs => arg 1; rw [hr_eq, pow_succ]
              ring
          · have hge2 : l + 2 ≤ r.val := by omega
            simp only [hle, show r.val - 1 ≠ 0 by omega, show ¬ r.val - 1 ≤ l by omega, ↓reduceIte]
            have hexp : 2 * l + 1 - (r.val - 1) = (2 * l + 1 - r.val) + 1 := by omega
            rw [hexp, pow_succ]
            ring
      have hr0_coeff : b (r0 * (s : ZMod m)) + b ((r0 - 1) * (s : ZMod m)) = 2 * (-1 : ZMod p) ^ l := by
        have hsub_val : (r0 - 1).val = l := by
          have h1 : r0 - 1 = (l : ZMod m) := by
            dsimp only [r0]; push_cast; ring
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        have hl1 : 1 ≤ l := by omega
        rw [hb_rs r0, hb_rs (r0 - 1), hr0_val, hsub_val]
        simp only [show l + 1 ≠ 0 by omega, show ¬ l + 1 ≤ l by omega,
          show 2 * l + 1 - (l + 1) = l by omega, show l ≠ 0 by omega, le_rfl, ↓reduceIte]
        ring
      rw [Finset.sum_eq_single r0 (fun r _ hne => by rw [hterm_zero r hne, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ r0) h), hr0_coeff] at hsum_comb
      rw [hLy0, zero_pow (pow_ne_zero s (Fact.out : p.Prime).ne_zero), add_zero] at hsum_comb
      have hcoef_ne : algebraMap (ZMod p) F (2 * (-1 : ZMod p) ^ l) ≠ 0 := by
        intro h0
        have h0' : (2 : ZMod p) * (-1 : ZMod p) ^ l = 0 :=
          (algebraMap (ZMod p) F).injective (by simpa using h0)
        rcases mul_eq_zero.mp h0' with h2 | hneg
        · exact two_ne_zero_zmod hodd h2
        · exact (pow_ne_zero l (neg_ne_zero.mpr one_ne_zero)) hneg
      have hy_pow0 : y ^ (p ^ (r0 * (s : ZMod m)).val) = 0 :=
        (mul_eq_zero.mp hsum_comb.symm).resolve_left hcoef_ne
      exact eq_zero_of_pow_eq_zero hy_pow0
    rw [quadRank, hm_dim, hrad, finrank_bot, Nat.sub_zero]

theorem prove_claim_14 : claim_14 := by
  intro p m l s hp hodd hm_pos hm_odd b hparams F _ _ _ hcard
  have hm3 : 3 ≤ m := by rcases hparams with ⟨rfl, hs1, hs2l, _⟩; omega
  obtain ⟨Qform, hQeq, hbent⟩ := prove_claim_13 p m l s hodd hm_pos b hparams F hcard
  have hDQ : D_Q (fun x : F => hgFunc (l := l) b (x ^ 2)) = D_Q Qform := by
    ext x; simp [D_Q, hQeq]
  obtain ⟨hc, hfr, htw, _, hwm_eq⟩ := code_congr_D (p := p) hDQ
  dsimp only
  rw [hc, hfr, htw, hwm_eq]
  exact main_odd_ge_three hodd hm_odd hm3 hcard Qform hbent

theorem prove_claim_15 : claim_15 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro F _ _ _ hcard
  let b : ZMod 5 → ZMod 3 := fun k =>
    match k.val with
    | 0 => 1
    | 2 => 2
    | 3 => 2
    | _ => 1
  have hparams : IsHGParams 3 5 2 2 b := by
    refine ⟨rfl, by omega, by omega, by decide, by decide, ?_, ?_⟩
    · intro i hi1 hi2
      interval_cases i <;> decide
    · intro i hi1 hi2
      interval_cases i <;> decide
  have hQeq : ∀ x : F, hgFunc (p := 3) (m := 5) (l := 2) b (x ^ 2) =
      Algebra.trace (ZMod 3) F ((2 : F) * x ^ 2 + (2 : F) * x ^ 10 + x ^ 82) := by
    intro x
    simp only [hgFunc]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
    have hb2 : b ((2 : ℕ) : ZMod 5) = 2 := by decide
    have hb4 : b ((4 : ℕ) : ZMod 5) = 1 := by decide
    have hu0 : (((3 + 1) / 2 : ℕ) : ZMod 3) = 2 := by decide
    simp only [hu0, show (2 * 1 : ℕ) = 2 by rfl, show (2 * 2 : ℕ) = 4 by rfl, hb2, hb4,
      map_ofNat, map_one, one_mul]
    congr 1
    have h1 : (x ^ 2) ^ ((3 ^ 2 + 1) / 2) = x ^ 10 := by norm_num; ring
    have h2 : (x ^ 2) ^ ((3 ^ 4 + 1) / 2) = x ^ 82 := by norm_num; ring
    rw [h1, h2]; ring
  have hDQ : D_Q (fun x : F => Algebra.trace (ZMod 3) F ((2 : F) * x ^ 2 + (2 : F) * x ^ 10 + x ^ 82)) =
      D_Q (fun x : F => hgFunc (p := 3) (m := 5) (l := 2) b (x ^ 2)) := by
    ext x; simp [D_Q, hQeq]
  obtain ⟨hdq, hdim, _, hwm⟩ := prove_claim_14 3 5 2 2 ⟨1, rfl⟩ (by omega) ⟨2, rfl⟩ b hparams F hcard
  rw [table1Multiset_3_5] at hwm
  obtain ⟨hc, hfr, _, hmd, hwm_eq⟩ := code_congr_D (p := 3) hDQ
  dsimp only
  rw [hc, hfr, hmd, hwm_eq]
  refine ⟨by norm_num at hdq; exact hdq, hdim,
    hasMinDist_of_three_weights (linearCodeD 3 (D_Q (fun x : F => hgFunc (p := 3) (m := 5) (l := 2) b (x ^ 2))))
      (w₁ := 48) (w₂ := 54) (w₃ := 60) (c₁ := 90)
      (by omega) (by omega) (by omega) (by omega) hwm, hwm⟩

theorem prove_claim_17 : claim_17 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro F _ _ _ hcard
  haveI : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hfrob : ∀ z : F, z ^ 243 = z := by
    intro z; have : Fintype.card F = 243 := by norm_num at hcard; exact hcard
    rw [← this]; exact FiniteField.pow_card z
  have hchar3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  let Qform : QuadraticForm (ZMod 3) F :=
    traceMonomialQuad 1 0 + traceMonomialQuad 2 1 + traceMonomialQuad 1 2
  have hQeq : ∀ x : F, Qform x =
      Algebra.trace (ZMod 3) F (x ^ 2 + (2 : F) * x ^ (3 + 1) + x ^ (3 ^ 2 + 1)) := by
    intro x
    simp only [Qform, add_apply, traceMonomialQuad_apply, pow_zero, pow_one, one_mul,
      ← map_add]
  have hbent : IsBent 3 5 Qform := by
    rw [isBent_iff_quadRank_eq (p := 3) (m := 5) ⟨1, rfl⟩ hcard]
    have hrad : quadRadical Qform = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [mem_quadRadical_iff] at hy
      let Ly : F := 2 * y + 2 * y ^ 3 + y ^ 9 + y ^ 27 + 2 * y ^ 81
      have hpol : ∀ x : F, Algebra.trace (ZMod 3) F (x * Ly) = 0 := by
        intro x
        have h1 : QuadraticMap.polar Qform x y =
            Algebra.trace (ZMod 3) F (2 * x * y + 2 * (x ^ 3 * y + x * y ^ 3) + (x ^ 9 * y + x * y ^ 9)) := by
          unfold QuadraticMap.polar
          simp only [Qform, add_apply, traceMonomialQuad_apply, pow_zero, pow_one, one_mul]
          rw [show (3 ^ 2 + 1 : ℕ) = 10 by norm_num, show (3 + 1 : ℕ) = 4 by norm_num,
            show (1 + 1 : ℕ) = 2 by norm_num]
          simp only [← map_add, ← map_sub]
          congr 1
          have h3 : (x + y) ^ 3 = x ^ 3 + y ^ 3 := add_pow_char x y 3
          have h9 : (x + y) ^ 9 = x ^ 9 + y ^ 9 := by
            have := add_pow_char_pow (p := 3) x y 2; simpa using this
          calc (x + y) ^ 2 + 2 * (x + y) ^ 4 + (x + y) ^ 10 - (x ^ 2 + 2 * x ^ 4 + x ^ 10) -
                (y ^ 2 + 2 * y ^ 4 + y ^ 10)
              = (x + y) ^ 2 + 2 * ((x + y) ^ 3 * (x + y)) + ((x + y) ^ 9 * (x + y)) -
                (x ^ 2 + 2 * x ^ 4 + x ^ 10) - (y ^ 2 + 2 * y ^ 4 + y ^ 10) := by ring
            _ = (x + y) ^ 2 + 2 * ((x ^ 3 + y ^ 3) * (x + y)) + ((x ^ 9 + y ^ 9) * (x + y)) -
                (x ^ 2 + 2 * x ^ 4 + x ^ 10) - (y ^ 2 + 2 * y ^ 4 + y ^ 10) := by rw [h3, h9]
            _ = 2 * x * y + 2 * (x ^ 3 * y + x * y ^ 3) + (x ^ 9 * y + x * y ^ 9) := by ring
        have h2pow3_aux : (2 : F) ^ 3 = 2 := by
          calc (2 : F) ^ 3 = 2 + 2 * 3 := by ring
            _ = 2 := by rw [hchar3]; ring
        have h2pow81_aux : (2 : F) ^ 81 = 2 := by
          have h2pow9 : (2 : F) ^ 9 = 2 := by
            rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, h2pow3_aux, h2pow3_aux]
          rw [show (81 : ℕ) = 9 * 9 by rfl, pow_mul, h2pow9, h2pow9]
        have hs1 : Algebra.trace (ZMod 3) F (2 * (x ^ 3 * y)) = Algebra.trace (ZMod 3) F (2 * x * y ^ 81) := by
          rw [← trace_pow_p_pow_eq (p := 3) 4 (2 * (x ^ 3 * y)), show (3 ^ 4 : ℕ) = 81 by norm_num,
            mul_pow, mul_pow, ← pow_mul, show 3 * 81 = 243 by norm_num, hfrob, h2pow81_aux]
          congr 1; ring
        have hs2 : Algebra.trace (ZMod 3) F (x ^ 9 * y) = Algebra.trace (ZMod 3) F (x * y ^ 27) := by
          rw [← trace_pow_p_pow_eq (p := 3) 3 (x ^ 9 * y), show (3 ^ 3 : ℕ) = 27 by norm_num,
            mul_pow, ← pow_mul, show 9 * 27 = 243 by norm_num, hfrob]
        have hyx := hy x
        rw [h1] at hyx
        have hsplit : 2 * x * y + 2 * (x ^ 3 * y + x * y ^ 3) + (x ^ 9 * y + x * y ^ 9) =
            2 * x * y + 2 * (x ^ 3 * y) + 2 * (x * y ^ 3) + x ^ 9 * y + x * y ^ 9 := by ring
        rw [hsplit, map_add, map_add, map_add, map_add, hs1, hs2,
          ← map_add, ← map_add, ← map_add, ← map_add] at hyx
        have hcomb : 2 * x * y + 2 * x * y ^ 81 + 2 * (x * y ^ 3) + x * y ^ 27 + x * y ^ 9 = x * Ly := by
          dsimp only [Ly]; ring
        rwa [hcomb] at hyx
      have hLy0 : Ly = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := trace_zmod_nondegenerate (p := 3) hne
        rw [mul_comm] at hx
        exact hx (hpol x)
      have h2pow3 : (2 : F) ^ 3 = 2 := by
        calc (2 : F) ^ 3 = 2 + 2 * 3 := by ring
          _ = 2 := by rw [hchar3]; ring
      have h2pow81 : (2 : F) ^ 81 = 2 := by
        have h2pow9 : (2 : F) ^ 9 = 2 := by
          rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, h2pow3, h2pow3]
        rw [show (81 : ℕ) = 9 * 9 by rfl, pow_mul, h2pow9, h2pow9]
      have hLy3 : 2 * y ^ 3 + 2 * y ^ 9 + y ^ 27 + y ^ 81 + 2 * y = 0 := by
        have h := congrArg (fun z : F => z ^ 3) hLy0
        simp only [zero_pow (by omega : 3 ≠ 0), Ly] at h
        rw [add_pow_char, add_pow_char, add_pow_char, add_pow_char, mul_pow, mul_pow, mul_pow,
          h2pow3, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 81 * 3 = 243 by norm_num, hfrob] at h
        simpa using h
      have hLy81 : 2 * y ^ 81 + 2 * y + y ^ 3 + y ^ 9 + 2 * y ^ 27 = 0 := by
        have h := congrArg (fun z : F => z ^ (3 ^ 4)) hLy0
        simp only [zero_pow (by omega : 3 ^ 4 ≠ 0), Ly] at h
        rw [add_pow_char_pow, add_pow_char_pow, add_pow_char_pow, add_pow_char_pow,
          show (3 ^ 4 : ℕ) = 81 by norm_num, mul_pow, mul_pow, mul_pow, h2pow81,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
        have e1 : y ^ (3 * 81) = y := by rw [show 3 * 81 = 243 by rfl]; exact hfrob y
        have e2 : y ^ (9 * 81) = y ^ 3 := by rw [show 9 * 81 = 243 * 3 by rfl, pow_mul, hfrob]
        have e3 : y ^ (27 * 81) = y ^ 9 := by rw [show 27 * 81 = 243 * 9 by rfl, pow_mul, hfrob]
        have e4 : y ^ (81 * 81) = y ^ 27 := by rw [show 81 * 81 = 243 * 27 by rfl, pow_mul, hfrob]
        rw [e1, e2, e3, e4] at h
        exact h
      linear_combination hLy3 + hLy81 - (y + y ^ 3 + y ^ 9 + y ^ 27 + y ^ 81) * hchar3
    rw [quadRank, finrank_eq_of_card_eq_pow hcard, hrad, finrank_bot, Nat.sub_zero]
  have hfn_eq : (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2 + (2 : F) * x ^ (3 + 1) + x ^ (3 ^ 2 + 1))) = ⇑Qform := by
    ext x; exact (hQeq x).symm
  have hDQ : D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ 2 + (2 : F) * x ^ (3 + 1) + x ^ (3 ^ 2 + 1))) =
      D_Q Qform := by
    ext x; simp [D_Q, hQeq]
  obtain ⟨hdq, hdim, _, hwm⟩ := main_odd_ge_three (p := 3) (m := 5) ⟨1, rfl⟩ ⟨2, rfl⟩ (by omega) hcard Qform hbent
  obtain ⟨hc, hfr, _, hmd, hwm_eq⟩ := code_congr_D (p := 3) hDQ
  rw [table1Multiset_3_5] at hwm
  dsimp only
  refine ⟨(by rw [hfn_eq]; exact hbent),
    (by rw [hc]; norm_num at hdq; exact hdq),
    (by rw [hfr]; exact hdim),
    (by
      rw [hmd]
      exact hasMinDist_of_three_weights (linearCodeD 3 (D_Q Qform))
        (w₁ := 48) (w₂ := 54) (w₃ := 60) (c₁ := 90)
        (by omega) (by omega) (by omega) (by omega) hwm),
    (by rw [hwm_eq]; exact hwm)⟩

theorem prove_claim_20 : claim_20 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro F _ _ _ hcard
  dsimp only
  intro Dbar hpb
  have hc : (1 : F) + (1 : F) ^ (3 ^ 2) ≠ 0 :=
    one_add_one_pow_ne_zero (p := 3) ⟨1, rfl⟩ _
  obtain ⟨hbent, htypeIII, hdq_int⟩ :=
    kasami_bent_and_typeIII (p := 3) (h := 2) (F := F) ⟨1, rfl⟩ (by omega) hcard hc
  have hQeq : D_Q (fun x : F => Algebra.trace (ZMod 3) F (x ^ (3 ^ 2 + 1))) =
      D_Q (traceMonomialQuad (p := 3) (F := F) 1 2) := by
    ext x; simp [D_Q]
  rw [hQeq] at hpb
  obtain ⟨hcard_rel, hdim, hwm⟩ := punctured_even_nonempty (p := 3) (m := 4) ⟨1, rfl⟩ ⟨2, rfl⟩ (by omega)
    hcard (traceMonomialQuad (p := 3) (F := F) 1 2) hbent (-1) (Or.inr ⟨rfl, htypeIII⟩) (Or.inl le_rfl) Dbar hpb
  have hwm_eval : table4Multiset 3 4 (-1) =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 60 (6 : ℚ) +
      Multiset.replicate 20 (9 : ℚ) := by
    have c1 : ((3 : ℤ) ^ (4 - 1) + -1 * ((3 : ℤ) - 1) * (3 : ℤ) ^ ((4 - 2) / 2) - 1).toNat = 20 := by decide
    have c2 : (3 - 1) * ((3 : ℤ) ^ (4 - 1) - -1 * (3 : ℤ) ^ ((4 - 2) / 2)).toNat = 60 := by decide
    have w1 : (3 : ℚ) ^ (4 - 2) = 9 := by norm_num
    have w2 : (3 : ℚ) ^ (4 - 2) + ((-1 : ℤ) : ℚ) * (3 : ℚ) ^ ((4 - 2) / 2) = 6 := by norm_num
    unfold table4Multiset
    simp only [Nat.cast_ofNat]
    rw [c1, c2, w2, w1]
    ac_rfl
  rw [hwm_eval] at hwm
  have hdq20 : (D_Q (traceMonomialQuad (p := 3) (F := F) 1 2)).card = 20 := by
    have hz : ((D_Q (traceMonomialQuad (p := 3) (F := F) 1 2)).card : ℤ) = 20 := by
      simpa [show 2 * 2 - 1 = 3 by rfl, show 2 - 1 = 1 by rfl] using hdq_int
    exact_mod_cast hz
  refine ⟨by omega, hdim,
    hasMinDist_of_two_weights (linearCodeD 3 Dbar) (w₁ := 6) (w₂ := 9) (c₁ := 60)
      (by omega) (by omega) (by omega) hwm, hwm, ?_⟩
  intro C d hCdim hCmin
  by_contra hgt
  push Not at hgt
  have hgb := griesmer_bound (p := 3) 4 C hCdim (by omega) hCmin.2
  have hmono : griesmerSum 3 4 7 ≤ griesmerSum 3 4 d :=
    Finset.sum_le_sum fun i _ => Nat.div_le_div_right (by omega)
  have h7 : griesmerSum 3 4 7 = 12 := by decide
  omega

theorem prove_claim_21 : claim_21 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro F _ _ _ hcard
  dsimp only
  intro Dbar hpb
  have hc : (1 : F) + (1 : F) ^ (5 ^ 2) ≠ 0 :=
    one_add_one_pow_ne_zero (p := 5) ⟨2, rfl⟩ _
  obtain ⟨hbent, htypeIII, hdq_int⟩ :=
    kasami_bent_and_typeIII (p := 5) (h := 2) (F := F) ⟨2, rfl⟩ (by omega) hcard hc
  have hQeq : D_Q (fun x : F => Algebra.trace (ZMod 5) F (x ^ (5 ^ 2 + 1))) =
      D_Q (traceMonomialQuad (p := 5) (F := F) 1 2) := by
    ext x; simp [D_Q]
  rw [hQeq] at hpb
  obtain ⟨hcard_rel, hdim, hwm⟩ := punctured_even_nonempty (p := 5) (m := 4) ⟨2, rfl⟩ ⟨2, rfl⟩ (by omega)
    hcard (traceMonomialQuad (p := 5) (F := F) 1 2) hbent (-1) (Or.inr ⟨rfl, htypeIII⟩) (Or.inl le_rfl) Dbar hpb
  have hwm_eval : table4Multiset 5 4 (-1) =
      Multiset.replicate 1 (0 : ℚ) + Multiset.replicate 520 (20 : ℚ) +
      Multiset.replicate 104 (25 : ℚ) := by
    have c1 : ((5 : ℤ) ^ (4 - 1) + -1 * ((5 : ℤ) - 1) * (5 : ℤ) ^ ((4 - 2) / 2) - 1).toNat = 104 := by decide
    have c2 : (5 - 1) * ((5 : ℤ) ^ (4 - 1) - -1 * (5 : ℤ) ^ ((4 - 2) / 2)).toNat = 520 := by decide
    have w1 : (5 : ℚ) ^ (4 - 2) = 25 := by norm_num
    have w2 : (5 : ℚ) ^ (4 - 2) + ((-1 : ℤ) : ℚ) * (5 : ℚ) ^ ((4 - 2) / 2) = 20 := by norm_num
    unfold table4Multiset
    simp only [Nat.cast_ofNat]
    rw [c1, c2, w2, w1]
    ac_rfl
  rw [hwm_eval] at hwm
  have hdq104 : (D_Q (traceMonomialQuad (p := 5) (F := F) 1 2)).card = 104 := by
    have hz : ((D_Q (traceMonomialQuad (p := 5) (F := F) 1 2)).card : ℤ) = 104 := by
      simpa [show 2 * 2 - 1 = 3 by rfl, show 2 - 1 = 1 by rfl] using hdq_int
    exact_mod_cast hz
  refine ⟨by omega, hdim,
    hasMinDist_of_two_weights (linearCodeD 5 Dbar) (w₁ := 20) (w₂ := 25) (c₁ := 520)
      (by omega) (by omega) (by omega) hwm, hwm,
    by decide, ?_⟩
  intro C d hCdim hCmin
  by_contra hgt
  push Not at hgt
  have hgb := griesmer_bound (p := 5) 4 C hCdim (by omega) hCmin.2
  have hmono : griesmerSum 5 4 21 ≤ griesmerSum 5 4 d :=
    Finset.sum_le_sum fun i _ => Nat.div_le_div_right (by omega)
  have h21 : griesmerSum 5 4 21 = 28 := by decide
  omega

end Audit.A3140
