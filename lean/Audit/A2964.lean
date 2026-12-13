import Mathlib

set_option autoImplicit false

namespace Audit.A2964

open Finset Matrix

-- ============================================================================
-- Definitions for Lemma 4.3: unitary 2-cocycle and twisted group algebra C^α[K]
-- ============================================================================

noncomputable def kappa (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

def isUnitaryCocycle (K : Type) [Group K] (n : ℕ) (α : K → K → ℂ) : Prop :=
  (∀ a b c : K, α a b * α (a * b) c = α a (b * c) * α b c) ∧
  (∀ a b : K, ∃ s : Fin n, α a b = (kappa n) ^ s.val)

structure TwistedGroupAlgebra (K : Type) [Group K] [Fintype K] {n : ℕ}
    (α : K → K → ℂ) (hα : isUnitaryCocycle K n α) where
  coeff : K → ℂ

private lemma kappa_ne_zero (n : ℕ) : kappa n ≠ 0 := Complex.exp_ne_zero _

private lemma cocycle_ne_zero {K : Type} [Group K] {n : ℕ} {α : K → K → ℂ}
    (hα : isUnitaryCocycle K n α) (a b : K) : α a b ≠ 0 := by
  obtain ⟨s, hs⟩ := hα.2 a b
  rw [hs]
  exact pow_ne_zero s.val (kappa_ne_zero n)

private lemma cocycle_one_left {K : Type} [Group K] {n : ℕ} {α : K → K → ℂ}
    (hα : isUnitaryCocycle K n α) (b : K) : α 1 b = α 1 1 := by
  have h := hα.1 1 1 b
  simp only [one_mul] at h
  exact (mul_right_cancel₀ (cocycle_ne_zero hα 1 b) h).symm

private lemma cocycle_one_right {K : Type} [Group K] {n : ℕ} {α : K → K → ℂ}
    (hα : isUnitaryCocycle K n α) (a : K) : α a 1 = α 1 1 := by
  have h := hα.1 a 1 1
  simp only [mul_one] at h
  exact mul_left_cancel₀ (cocycle_ne_zero hα a 1) h

private lemma tga_ext {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} {hα : isUnitaryCocycle K n α}
    {x y : TwistedGroupAlgebra K α hα} (h : ∀ a, x.coeff a = y.coeff a) : x = y := by
  cases x; cases y; congr 1; funext a; exact h a

noncomputable instance instAddCommGroupTGA {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} {hα : isUnitaryCocycle K n α} :
    AddCommGroup (TwistedGroupAlgebra K α hα) where
  add x y := ⟨fun a => x.coeff a + y.coeff a⟩
  zero := ⟨fun _ => 0⟩
  neg x := ⟨fun a => -x.coeff a⟩
  sub x y := ⟨fun a => x.coeff a - y.coeff a⟩
  nsmul m x := ⟨fun a => (m : ℂ) * x.coeff a⟩
  zsmul m x := ⟨fun a => (m : ℂ) * x.coeff a⟩
  add_assoc x y z := tga_ext (fun a => add_assoc _ _ _)
  zero_add x := tga_ext (fun a => zero_add _)
  add_zero x := tga_ext (fun a => add_zero _)
  nsmul_zero x := tga_ext (fun a => by change ((0 : ℕ) : ℂ) * x.coeff a = 0; simp)
  nsmul_succ m x := tga_ext (fun a => by
    change ((m.succ : ℕ) : ℂ) * x.coeff a = (m : ℂ) * x.coeff a + x.coeff a
    push_cast; ring)
  zsmul_zero' x := tga_ext (fun a => by change ((0 : ℤ) : ℂ) * x.coeff a = 0; simp)
  zsmul_succ' m x := tga_ext (fun a => by
    change ((Int.ofNat m.succ : ℤ) : ℂ) * x.coeff a =
      (Int.ofNat m : ℤ) * x.coeff a + x.coeff a
    simp only [Int.ofNat_eq_natCast]; push_cast; ring)
  zsmul_neg' m x := tga_ext (fun a => by
    change ((Int.negSucc m : ℤ) : ℂ) * x.coeff a =
      -(((Int.ofNat m.succ : ℤ) : ℂ) * x.coeff a)
    simp only [Int.ofNat_eq_natCast, Int.cast_negSucc]; push_cast; ring)
  neg_add_cancel x := tga_ext (fun a => neg_add_cancel _)
  add_comm x y := tga_ext (fun a => add_comm _ _)
  sub_eq_add_neg x y := tga_ext (fun a => sub_eq_add_neg _ _)

noncomputable instance instModuleTGA {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} {hα : isUnitaryCocycle K n α} :
    Module ℂ (TwistedGroupAlgebra K α hα) where
  smul c x := ⟨fun a => c * x.coeff a⟩
  one_smul x := tga_ext (fun a => one_mul _)
  mul_smul c d x := tga_ext (fun a => mul_assoc _ _ _)
  smul_zero c := tga_ext (fun a => mul_zero _)
  smul_add c x y := tga_ext (fun a => mul_add _ _ _)
  add_smul c d x := tga_ext (fun a => add_mul _ _ _)
  zero_smul x := tga_ext (fun a => zero_mul _)

noncomputable instance instRingTGA {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} {hα : isUnitaryCocycle K n α} :
    Ring (TwistedGroupAlgebra K α hα) := by
  classical
  exact
    { mul := fun x y => ⟨fun c => ∑ a : K, α a (a⁻¹ * c) * x.coeff a * y.coeff (a⁻¹ * c)⟩
      one := ⟨fun a => if a = 1 then (α 1 1)⁻¹ else 0⟩
      left_distrib := fun x y z => by
        apply tga_ext; intro c
        change ∑ a : K, α a (a⁻¹ * c) * x.coeff a * (y.coeff (a⁻¹ * c) + z.coeff (a⁻¹ * c)) =
          (∑ a : K, α a (a⁻¹ * c) * x.coeff a * y.coeff (a⁻¹ * c)) +
          (∑ a : K, α a (a⁻¹ * c) * x.coeff a * z.coeff (a⁻¹ * c))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      right_distrib := fun x y z => by
        apply tga_ext; intro c
        change ∑ a : K, α a (a⁻¹ * c) * (x.coeff a + y.coeff a) * z.coeff (a⁻¹ * c) =
          (∑ a : K, α a (a⁻¹ * c) * x.coeff a * z.coeff (a⁻¹ * c)) +
          (∑ a : K, α a (a⁻¹ * c) * y.coeff a * z.coeff (a⁻¹ * c))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      zero_mul := fun x => by
        apply tga_ext; intro c
        change ∑ a : K, α a (a⁻¹ * c) * 0 * x.coeff (a⁻¹ * c) = 0
        simp
      mul_zero := fun x => by
        apply tga_ext; intro c
        change ∑ a : K, α a (a⁻¹ * c) * x.coeff a * 0 = 0
        simp
      one_mul := fun x => by
        apply tga_ext; intro c
        change ∑ a : K, α a (a⁻¹ * c) * (if a = 1 then (α 1 1)⁻¹ else 0) * x.coeff (a⁻¹ * c) =
          x.coeff c
        rw [Finset.sum_eq_single (1 : K)]
        · simp only [ite_true, inv_one, one_mul, cocycle_one_left hα c]
          rw [mul_inv_cancel₀ (cocycle_ne_zero hα 1 1), one_mul]
        · intro a _ ha; simp [ha]
        · intro h1; exact absurd (Finset.mem_univ 1) h1
      mul_one := fun x => by
        apply tga_ext; intro c
        change ∑ a : K, α a (a⁻¹ * c) * x.coeff a * (if a⁻¹ * c = 1 then (α 1 1)⁻¹ else 0) =
          x.coeff c
        rw [Finset.sum_eq_single c]
        · simp only [inv_mul_cancel, ite_true, cocycle_one_right hα c]
          have hne := cocycle_ne_zero hα 1 1
          field_simp
        · intro a _ hac
          have hne : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
          simp [hne]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      mul_assoc := fun x y z => by
        apply tga_ext; intro d
        change ∑ u : K, α u (u⁻¹ * d) * (∑ a : K, α a (a⁻¹ * u) * x.coeff a * y.coeff (a⁻¹ * u)) *
            z.coeff (u⁻¹ * d) =
          ∑ a : K, α a (a⁻¹ * d) * x.coeff a *
            (∑ b : K, α b (b⁻¹ * (a⁻¹ * d)) * y.coeff b * z.coeff (b⁻¹ * (a⁻¹ * d)))
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        refine Fintype.sum_equiv (Equiv.mulLeft a).symm _ _ (fun u => ?_)
        simp only [Equiv.mulLeft_symm_apply]
        have heq1 : (a⁻¹ * u)⁻¹ * (a⁻¹ * d) = u⁻¹ * d := by group
        have heq2 : α a (a⁻¹ * u) * α (a * (a⁻¹ * u)) (u⁻¹ * d) =
            α a (a⁻¹ * u * (u⁻¹ * d)) * α (a⁻¹ * u) (u⁻¹ * d) := hα.1 a (a⁻¹ * u) (u⁻¹ * d)
        have heq3 : a * (a⁻¹ * u) = u := by group
        have heq4 : a⁻¹ * u * (u⁻¹ * d) = a⁻¹ * d := by group
        rw [heq3, heq4] at heq2
        rw [heq1]
        calc α u (u⁻¹ * d) * (α a (a⁻¹ * u) * x.coeff a * y.coeff (a⁻¹ * u)) * z.coeff (u⁻¹ * d)
            = (α a (a⁻¹ * u) * α u (u⁻¹ * d)) * x.coeff a * y.coeff (a⁻¹ * u) * z.coeff (u⁻¹ * d) := by ring
          _ = (α a (a⁻¹ * d) * α (a⁻¹ * u) (u⁻¹ * d)) * x.coeff a * y.coeff (a⁻¹ * u) * z.coeff (u⁻¹ * d) := by
              rw [heq2]
          _ = α a (a⁻¹ * d) * x.coeff a * (α (a⁻¹ * u) (u⁻¹ * d) * y.coeff (a⁻¹ * u) * z.coeff (u⁻¹ * d)) := by ring }

noncomputable instance instAlgebraTGA {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} {hα : isUnitaryCocycle K n α} :
    Algebra ℂ (TwistedGroupAlgebra K α hα) :=
  Algebra.ofModule
    (fun c x y => by
      apply tga_ext; intro d
      change ∑ a : K, α a (a⁻¹ * d) * (c * x.coeff a) * y.coeff (a⁻¹ * d) =
        c * ∑ a : K, α a (a⁻¹ * d) * x.coeff a * y.coeff (a⁻¹ * d)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by ring))
    (fun c x y => by
      apply tga_ext; intro d
      change ∑ a : K, α a (a⁻¹ * d) * x.coeff a * (c * y.coeff (a⁻¹ * d)) =
        c * ∑ a : K, α a (a⁻¹ * d) * x.coeff a * y.coeff (a⁻¹ * d)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by ring))

noncomputable def basisElem (K : Type) [Group K] [Fintype K] {n : ℕ}
    (α : K → K → ℂ) (hα : isUnitaryCocycle K n α) (a : K) : TwistedGroupAlgebra K α hα := by
  classical
  exact ⟨fun b => if b = a then 1 else 0⟩

def isIrredChar (K : Type) [Group K] [Fintype K] (n : ℕ)
    (α : K → K → ℂ) (hα : isUnitaryCocycle K n α) (χ : K → ℂ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (_ : Module (TwistedGroupAlgebra K α hα) W)
    (_ : IsScalarTower ℂ (TwistedGroupAlgebra K α hα) W)
    (_ : IsSimpleModule (TwistedGroupAlgebra K α hα) W),
    ∀ a : K, χ a = LinearMap.trace ℂ W
      (Algebra.lsmul ℂ ℂ W (basisElem K α hα a))

/-- Lemma 4.3 -/
def claim_1 : Prop :=
  ∀ (K : Type) [Group K] [Fintype K] (n : ℕ) (_hn : 0 < n)
    (α : K → K → ℂ) (hα : isUnitaryCocycle K n α) (χ₁ χ₂ : K → ℂ),
    isIrredChar K n α hα χ₁ →
    isIrredChar K n α hα χ₂ →
    ((Fintype.card K : ℂ)⁻¹) * ∑ a : K, χ₁ a * starRingEnd ℂ (χ₂ a) =
      if χ₁ = χ₂ then 1 else 0

-- ============================================================================
-- Proof of claim_1 (Lemma 4.3)
-- ============================================================================

private lemma basisElem_mul {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} (hα : isUnitaryCocycle K n α) (a b : K) :
    basisElem K α hα a * basisElem K α hα b = α a b • basisElem K α hα (a * b) := by
  classical
  apply tga_ext; intro c
  change ∑ x : K, α x (x⁻¹ * c) * (if x = a then (1 : ℂ) else 0) *
      (if x⁻¹ * c = b then (1 : ℂ) else 0) =
    α a b * (if c = a * b then (1 : ℂ) else 0)
  rw [Finset.sum_eq_single a]
  · by_cases hc : c = a * b
    · subst hc; simp
    · have hne : a⁻¹ * c ≠ b := fun h => hc (eq_mul_of_inv_mul_eq h)
      simp [hc, hne]
  · intro x _ hxa; simp [hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma basisElem_one {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} (hα : isUnitaryCocycle K n α) :
    (α 1 1)⁻¹ • basisElem K α hα 1 = 1 := by
  classical
  apply tga_ext; intro c
  change (α 1 1)⁻¹ * (if c = 1 then (1 : ℂ) else 0) = if c = 1 then (α 1 1)⁻¹ else 0
  split_ifs <;> simp

private lemma tga_eq_sum_basis {K : Type} [Group K] [Fintype K] {n : ℕ}
    {α : K → K → ℂ} (hα : isUnitaryCocycle K n α) (x : TwistedGroupAlgebra K α hα) :
    x = ∑ a : K, x.coeff a • basisElem K α hα a := by
  classical
  apply tga_ext; intro c
  have hcoeff_sum : ∀ (s : Finset K) (f : K → TwistedGroupAlgebra K α hα),
      (∑ a ∈ s, f a).coeff c = ∑ a ∈ s, (f a).coeff c := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((f a).coeff c + ·) ih
  rw [hcoeff_sum]
  rw [Finset.sum_eq_single c]
  · change x.coeff c = x.coeff c * (if c = c then 1 else 0)
    simp
  · intro a _ hac
    change x.coeff a * (if c = a then 1 else 0) = 0
    simp [hac.symm]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma kappa_pow_add {n : ℕ} (hn : 0 < n) (s t : ZMod n) :
    (kappa n) ^ (s + t).val = (kappa n) ^ s.val * (kappa n) ^ t.val := by
  haveI : NeZero n := ⟨by omega⟩
  have hkn : (kappa n) ^ n = 1 := by
    unfold kappa
    rw [← Complex.exp_nat_mul]
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have heq : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [heq, Complex.exp_two_pi_mul_I]
  rw [← pow_add, ZMod.val_add]
  have hdiv : (s.val + t.val) = n * ((s.val + t.val) / n) + (s.val + t.val) % n :=
    (Nat.div_add_mod (s.val + t.val) n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hkn, one_pow, one_mul]

private lemma kappa_pow_inj {n : ℕ} (hn : 0 < n) (s t : ZMod n)
    (h : (kappa n) ^ s.val = (kappa n) ^ t.val) : s = t := by
  haveI : NeZero n := ⟨by omega⟩
  have hpow : ∀ k : ℕ, (kappa n) ^ k = Complex.exp (2 * Real.pi * (k : ℂ) / (n : ℂ) * Complex.I) := by
    intro k
    unfold kappa
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hpow, hpow, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hrat : ((s.val : ℂ) - (t.val : ℂ)) / (n : ℂ) = (m : ℂ) := by
    have h1 : (2 * Real.pi * Complex.I) * (((s.val : ℂ) - (t.val : ℂ)) / (n : ℂ)) =
        (2 * Real.pi * Complex.I) * (m : ℂ) := by
      linear_combination hm
    exact mul_left_cancel₀ hpi h1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hz_c : (s.val : ℂ) - (t.val : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hn0).mp hrat
  have hz : (s.val : ℤ) - (t.val : ℤ) = m * (n : ℤ) := by exact_mod_cast hz_c
  have hs_lt : s.val < n := s.val_lt
  have ht_lt : t.val < n := t.val_lt
  have hm0 : m = 0 := by nlinarith
  have hval : s.val = t.val := by
    rw [hm0, zero_mul, sub_eq_zero] at hz
    exact_mod_cast hz
  exact ZMod.val_injective n hval

private lemma kappa_norm_sq {n : ℕ} (hn : 0 < n) (s : ZMod n) :
    (kappa n) ^ s.val * starRingEnd ℂ ((kappa n) ^ s.val) = 1 := by
  rw [map_pow, ← mul_pow]
  have h1 : kappa n * starRingEnd ℂ (kappa n) = 1 := by
    unfold kappa
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h1, one_pow]

-- Central extension K̂ = K × ZMod n with multiplication (a, s) * (b, t) = (a * b, f a b + s + t)
structure CentExt (K : Type) [Group K] (n : ℕ) (f : K → K → ZMod n) where
  fst : K
  snd : ZMod n

private noncomputable def centExtFintype (K : Type) [Group K] [Fintype K] (n : ℕ) (hn : 0 < n)
    (f : K → K → ZMod n) : Fintype (CentExt K n f) := by
  haveI : NeZero n := ⟨by omega⟩
  exact Fintype.ofEquiv (K × ZMod n)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.fst, p.snd)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def centExtGroup (K : Type) [Group K] (n : ℕ) (f : K → K → ZMod n)
    (hf : ∀ a b c : K, f a b + f (a * b) c = f a (b * c) + f b c) : Group (CentExt K n f) := by
  have hf1l : ∀ b : K, f 1 b = f 1 1 := fun b => by
    have h := hf 1 1 b; simp only [one_mul] at h
    exact (add_right_cancel h).symm
  have hf1r : ∀ a : K, f a 1 = f 1 1 := fun a => by
    have h := hf a 1 1; simp only [mul_one] at h
    exact add_left_cancel h
  exact
    { mul := fun x y => ⟨x.fst * y.fst, f x.fst y.fst + x.snd + y.snd⟩
      one := ⟨1, -f 1 1⟩
      inv := fun x => ⟨x.fst⁻¹, -f x.fst⁻¹ x.fst - f 1 1 - x.snd⟩
      mul_assoc := fun x y z => by
        change CentExt.mk ((x.fst * y.fst) * z.fst)
            (f (x.fst * y.fst) z.fst + (f x.fst y.fst + x.snd + y.snd) + z.snd) =
          CentExt.mk (x.fst * (y.fst * z.fst))
            (f x.fst (y.fst * z.fst) + x.snd + (f y.fst z.fst + y.snd + z.snd))
        congr 1
        · exact mul_assoc _ _ _
        · have h := hf x.fst y.fst z.fst
          calc f (x.fst * y.fst) z.fst + (f x.fst y.fst + x.snd + y.snd) + z.snd
              = (f x.fst y.fst + f (x.fst * y.fst) z.fst) + (x.snd + y.snd + z.snd) := by abel
            _ = (f x.fst (y.fst * z.fst) + f y.fst z.fst) + (x.snd + y.snd + z.snd) := by rw [h]
            _ = f x.fst (y.fst * z.fst) + x.snd + (f y.fst z.fst + y.snd + z.snd) := by abel
      one_mul := fun x => by
        change CentExt.mk (1 * x.fst) (f 1 x.fst + (-f 1 1) + x.snd) = x
        cases x; congr 1
        · exact one_mul _
        · rw [hf1l]; abel
      mul_one := fun x => by
        change CentExt.mk (x.fst * 1) (f x.fst 1 + x.snd + (-f 1 1)) = x
        cases x; congr 1
        · exact mul_one _
        · rw [hf1r]; abel
      inv_mul_cancel := fun x => by
        change CentExt.mk (x.fst⁻¹ * x.fst)
            (f x.fst⁻¹ x.fst + (-f x.fst⁻¹ x.fst - f 1 1 - x.snd) + x.snd) =
          CentExt.mk 1 (-f 1 1)
        congr 1
        · exact inv_mul_cancel _
        · abel }

-- Helper: for any finite-dimensional complex representation σ of a finite group G,
-- σ.character g⁻¹ = starRingEnd ℂ (σ.character g)
private lemma complex_rep_char_inv {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) (g : G) :
    σ.character g⁻¹ = starRingEnd ℂ (σ.character g) := by
  classical
  let b := Module.finBasis ℂ W
  let d := Module.finrank ℂ W
  let M : G → Matrix (Fin d) (Fin d) ℂ := fun x => LinearMap.toMatrix b b (σ x)
  have hM_mul : ∀ x y : G, M (x * y) = M x * M y := fun x y => by
    simp only [M, map_mul, LinearMap.toMatrix_mul]
  have hM_one : M 1 = 1 := by simp [M]
  have hchar : ∀ x : G, σ.character x = (M x).trace := fun x => by
    simp only [Representation.character, M, LinearMap.trace_eq_matrix_trace ℂ b]
  let H : Matrix (Fin d) (Fin d) ℂ := ∑ x : G, (M x)ᴴ * M x
  have hH_det_ne : H.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv0, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hquad0 : (star v ⬝ᵥ (H *ᵥ v)).re = 0 := by
      rw [hHv, dotProduct_zero, Complex.zero_re]
    have hquad : star v ⬝ᵥ (H *ᵥ v) = ∑ x : G, star (M x *ᵥ v) ⬝ᵥ (M x *ᵥ v) := by
      simp only [H, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    have hnonneg : ∀ x : G, 0 ≤ (star (M x *ᵥ v) ⬝ᵥ (M x *ᵥ v)).re := fun x => by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact Finset.sum_nonneg (fun i _ => by positivity)
    have h1pos : 0 < (star (M 1 *ᵥ v) ⬝ᵥ (M 1 *ᵥ v)).re := by
      rw [hM_one, Matrix.one_mulVec]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hex : ∃ i : Fin d, v i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hv0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun j _ => by positivity)
        ⟨i, Finset.mem_univ i, by positivity⟩
    have hsum_pos : 0 < (star v ⬝ᵥ (H *ᵥ v)).re := by
      rw [hquad, Complex.re_sum]
      exact Finset.sum_pos' (fun x _ => hnonneg x) ⟨1, Finset.mem_univ 1, h1pos⟩
    linarith
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH_det_ne
  have hH_inv_r : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hH_inv_l : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_unit
  have hH_inv_g : (M g)ᴴ * H * M g = H := by
    simp only [H, Matrix.mul_sum, Matrix.sum_mul]
    have heq : ∀ x : G, (M g)ᴴ * ((M x)ᴴ * M x) * M g = (M (x * g))ᴴ * M (x * g) := fun x => by
      rw [hM_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [heq]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  have hMg_conj : (M g⁻¹)ᴴ * (M g)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, ← hM_mul, mul_inv_cancel, hM_one, Matrix.conjTranspose_one]
  have hsim : H * M g * H⁻¹ = (M g⁻¹)ᴴ := by
    calc H * M g * H⁻¹
        = ((M g⁻¹)ᴴ * (M g)ᴴ) * H * M g * H⁻¹ := by rw [hMg_conj, Matrix.one_mul]
      _ = (M g⁻¹)ᴴ * (((M g)ᴴ * H * M g) * H⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (M g⁻¹)ᴴ * (H * H⁻¹) := by rw [hH_inv_g]
      _ = (M g⁻¹)ᴴ := by rw [hH_inv_r, Matrix.mul_one]
  have htr : (M g).trace = starRingEnd ℂ ((M g⁻¹).trace) := by
    calc (M g).trace = (H⁻¹ * (H * M g)).trace := by rw [← Matrix.mul_assoc, hH_inv_l, Matrix.one_mul]
      _ = (H * M g * H⁻¹).trace := Matrix.trace_mul_comm _ _
      _ = ((M g⁻¹)ᴴ).trace := by rw [hsim]
      _ = starRingEnd ℂ ((M g⁻¹).trace) := Matrix.trace_conjTranspose (M g⁻¹)
  rw [hchar g⁻¹, hchar g, htr, starRingEnd_self_apply]

theorem prove_claim_1 : claim_1 := by
  classical
  intro K _ _ n hn α hα χ₁ χ₂ hχ₁ hχ₂
  haveI : NeZero n := ⟨by omega⟩
  -- Choose cocycle exponents f : K → K → ZMod n with α a b = (kappa n) ^ (f a b).val
  let f : K → K → ZMod n := fun a b => ((Classical.choose (hα.2 a b)).val : ZMod n)
  have hf_spec : ∀ a b : K, α a b = (kappa n) ^ (f a b).val := fun a b => by
    have hlt := (Classical.choose (hα.2 a b)).isLt
    have hval : (f a b).val = (Classical.choose (hα.2 a b)).val := by
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval]
    exact Classical.choose_spec (hα.2 a b)
  have hf_cocycle : ∀ a b c : K, f a b + f (a * b) c = f a (b * c) + f b c := by
    intro a b c
    apply kappa_pow_inj hn
    rw [kappa_pow_add hn, kappa_pow_add hn, ← hf_spec, ← hf_spec, ← hf_spec, ← hf_spec]
    exact hα.1 a b c
  letI : Group (CentExt K n f) := centExtGroup K n f hf_cocycle
  letI : Fintype (CentExt K n f) := centExtFintype K n hn f
  have hcard_ext : Fintype.card (CentExt K n f) = Fintype.card K * n := by
    have heq : Fintype.card (CentExt K n f) = Fintype.card (K × ZMod n) :=
      Fintype.card_congr
        { toFun := fun p => (p.fst, p.snd)
          invFun := fun p => ⟨p.1, p.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [heq, Fintype.card_prod, ZMod.card n]
  -- Helper to lift an irreducible C^α[K]-module to an irreducible representation of CentExt K n f
  have liftRep : ∀ (χ : K → ℂ), isIrredChar K n α hα χ →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
        (ρ : Representation ℂ (CentExt K n f) W) (_ : ρ.IsIrreducible),
        ∀ (a : K) (s : ZMod n), ρ.character ⟨a, s⟩ = (kappa n) ^ s.val * χ a := by
    rintro χ ⟨W, _, _, _, _, hsimp, hχ⟩
    -- Prove FiniteDimensional ℂ W from IsSimpleModule over finite-dimensional TwistedGroupAlgebra
    haveI hfinA : FiniteDimensional ℂ (TwistedGroupAlgebra K α hα) := by
      let e : TwistedGroupAlgebra K α hα ≃ₗ[ℂ] (K → ℂ) :=
        { toFun := fun x => x.coeff
          invFun := fun g => ⟨g⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨_⟩ => rfl
          right_inv := fun _ => rfl }
      exact e.symm.finiteDimensional
    haveI hfinW : FiniteDimensional ℂ W := by
      haveI : Nontrivial W := hsimp.nontrivial
      obtain ⟨w, hw0⟩ := exists_ne (0 : W)
      let φ : TwistedGroupAlgebra K α hα →ₗ[ℂ] W :=
        { toFun := fun x => x • w
          map_add' := fun x y => add_smul x y w
          map_smul' := fun c x => smul_assoc c x w }
      have hsurj : Function.Surjective φ := by
        let N : Submodule (TwistedGroupAlgebra K α hα) W :=
          { carrier := Set.range φ
            add_mem' := by
              rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
              exact ⟨x + y, add_smul x y w⟩
            zero_mem' := ⟨0, zero_smul _ w⟩
            smul_mem' := by
              rintro r _ ⟨x, rfl⟩
              exact ⟨r * x, mul_smul r x w⟩ }
        have hN_ne : N ≠ ⊥ := by
          intro hbot
          have hwN : w ∈ N := ⟨1, one_smul _ w⟩
          rw [hbot, Submodule.mem_bot] at hwN
          exact hw0 hwN
        have hN_top : N = ⊤ := (hsimp.eq_bot_or_eq_top N).resolve_left hN_ne
        intro y
        have hy : y ∈ N := hN_top ▸ Submodule.mem_top
        exact hy
      exact Module.Finite.of_surjective φ hsurj
    -- Define lifted representation ρ : CentExt K n f →* (W →ₗ[ℂ] W)
    let ρ : Representation ℂ (CentExt K n f) W :=
      { toFun := fun g => (kappa n) ^ g.snd.val • Algebra.lsmul ℂ ℂ W (basisElem K α hα g.fst)
        map_one' := by
          ext w
          simp only [LinearMap.smul_apply, Algebra.lsmul_coe, Module.End.one_apply]
          change (kappa n) ^ (-f 1 1).val • (basisElem K α hα 1 • w) = w
          have hinv : (kappa n) ^ (-f 1 1).val = (α 1 1)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [hf_spec 1 1, ← kappa_pow_add hn, neg_add_cancel, ZMod.val_zero, pow_zero]
          rw [hinv, ← smul_assoc, basisElem_one hα, one_smul]
        map_mul' := fun g₁ g₂ => by
          ext w
          simp only [Module.End.mul_apply, LinearMap.smul_apply, Algebra.lsmul_coe]
          change (kappa n) ^ (f g₁.fst g₂.fst + g₁.snd + g₂.snd).val •
              (basisElem K α hα (g₁.fst * g₂.fst) • w) =
            (kappa n) ^ g₁.snd.val • (basisElem K α hα g₁.fst •
              ((kappa n) ^ g₂.snd.val • (basisElem K α hα g₂.fst • w)))
          rw [kappa_pow_add hn, kappa_pow_add hn, ← hf_spec g₁.fst g₂.fst]
          rw [smul_comm (basisElem K α hα g₁.fst) ((kappa n) ^ g₂.snd.val),
            ← mul_smul (basisElem K α hα g₁.fst) (basisElem K α hα g₂.fst) w,
            basisElem_mul hα g₁.fst g₂.fst, smul_assoc, smul_smul, smul_smul]
          congr 1; ring }
    have hρ_irred : ρ.IsIrreducible := by
      have hnt : Nontrivial W := hsimp.nontrivial
      have hnt_sub : Nontrivial (Subrepresentation ρ) := by
        refine ⟨⟨⊥, ⊤, fun hbot => ?_⟩⟩
        obtain ⟨w, hw0⟩ := exists_ne (0 : W)
        have : w ∈ (⊤ : Subrepresentation ρ) := trivial
        rw [← hbot] at this
        exact hw0 this
      refine ⟨?_⟩
      intro N
      by_cases hN_ne : N = ⊥
      · exact Or.inl hN_ne
      · right
        let N' : Submodule (TwistedGroupAlgebra K α hα) W :=
          { carrier := (N.toSubmodule : Set W)
            add_mem' := N.toSubmodule.add_mem'
            zero_mem' := N.toSubmodule.zero_mem'
            smul_mem' := fun x w hw => by
              rw [tga_eq_sum_basis hα x, Finset.sum_smul]
              refine N.toSubmodule.sum_mem (fun a _ => ?_)
              rw [smul_assoc]
              have ha_mem : ρ ⟨a, 0⟩ w ∈ N.toSubmodule := N.apply_mem_toSubmodule ⟨a, 0⟩ hw
              have hρ0 : ρ ⟨a, 0⟩ w = basisElem K α hα a • w := by
                simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Algebra.lsmul_coe,
                  ZMod.val_zero, pow_zero, one_smul]
              rw [hρ0] at ha_mem
              exact N.toSubmodule.smul_mem (x.coeff a) ha_mem }
        have hN'_ne : N' ≠ ⊥ := by
          intro hbot
          apply hN_ne
          ext w
          exact SetLike.ext_iff.mp hbot w
        have hN'_top : N' = ⊤ := (hsimp.eq_bot_or_eq_top N').resolve_left hN'_ne
        ext w
        exact SetLike.ext_iff.mp hN'_top w
    refine ⟨W, inferInstance, inferInstance, hfinW, ρ, hρ_irred, fun a s => ?_⟩
    simp only [Representation.character, ρ, MonoidHom.coe_mk, OneHom.coe_mk, map_smul,
      smul_eq_mul, hχ a]
  obtain ⟨W₁, _, _, _, ρ₁, _, hρ₁⟩ := liftRep χ₁ hχ₁
  obtain ⟨W₂, _, _, _, ρ₂, _, hρ₂⟩ := liftRep χ₂ hχ₂
  have hcard_pos : 0 < Nat.card (CentExt K n f) := by
    rw [Nat.card_eq_fintype_card, hcard_ext]
    exact Nat.mul_pos Fintype.card_pos hn
  haveI hinv_card : Invertible (Nat.card (CentExt K n f) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast hcard_pos.ne')
  have horth := Representation.char_orthonormal ρ₁ ρ₂
  -- Rewrite sum over CentExt K n f in terms of χ₁ and starRingEnd ℂ (χ₂)
  have hsum_eq : (Nat.card (CentExt K n f) : ℂ)⁻¹ *
      ∑ g : CentExt K n f, ρ₁.character g * ρ₂.character g⁻¹ =
      ((Fintype.card K : ℂ)⁻¹) * ∑ a : K, χ₁ a * starRingEnd ℂ (χ₂ a) := by
    have hinv_char : ∀ g : CentExt K n f, ρ₂.character g⁻¹ = starRingEnd ℂ (ρ₂.character g) :=
      fun g => complex_rep_char_inv ρ₂ g
    simp_rw [hinv_char]
    have hprod_sum : ∑ g : CentExt K n f, ρ₁.character g * starRingEnd ℂ (ρ₂.character g) =
        ∑ a : K, ∑ s : ZMod n,
          ρ₁.character ⟨a, s⟩ * starRingEnd ℂ (ρ₂.character ⟨a, s⟩) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv
        { toFun := fun g => (g.fst, g.snd)
          invFun := fun p => ⟨p.1, p.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl } _ _ (fun _ => rfl)
    rw [hprod_sum]
    have hinner : ∀ a : K, ∑ s : ZMod n,
        ρ₁.character ⟨a, s⟩ * starRingEnd ℂ (ρ₂.character ⟨a, s⟩) =
        (n : ℂ) * (χ₁ a * starRingEnd ℂ (χ₂ a)) := by
      intro a
      have hterm : ∀ s : ZMod n,
          ρ₁.character ⟨a, s⟩ * starRingEnd ℂ (ρ₂.character ⟨a, s⟩) =
          χ₁ a * starRingEnd ℂ (χ₂ a) := by
        intro s
        rw [hρ₁ a s, hρ₂ a s, map_mul]
        calc (kappa n) ^ s.val * χ₁ a * (starRingEnd ℂ ((kappa n) ^ s.val) * starRingEnd ℂ (χ₂ a))
            = ((kappa n) ^ s.val * starRingEnd ℂ ((kappa n) ^ s.val)) *
                (χ₁ a * starRingEnd ℂ (χ₂ a)) := by ring
          _ = 1 * (χ₁ a * starRingEnd ℂ (χ₂ a)) := by rw [kappa_norm_sq hn s]
          _ = χ₁ a * starRingEnd ℂ (χ₂ a) := one_mul _
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card n, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Nat.card_eq_fintype_card, hcard_ext, Nat.cast_mul]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hK0 : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [← hsum_eq, horth]
  -- Show Nonempty (ρ₂.Equiv ρ₁) ↔ χ₁ = χ₂
  have hiff : Nonempty (ρ₂.Equiv ρ₁) ↔ χ₁ = χ₂ := by
    constructor
    · rintro ⟨φ⟩
      funext a
      have h := congrFun (Representation.char_iso φ) ⟨a, 0⟩
      simpa [hρ₁, hρ₂] using h.symm
    · intro hEq
      by_contra hnot
      have horth1 := Representation.char_orthonormal ρ₁ ρ₁
      have hself : Nonempty (ρ₁.Equiv ρ₁) := ⟨Representation.Equiv.refl ρ₁⟩
      have h0 : (Nat.card (CentExt K n f) : ℂ)⁻¹ *
          ∑ g : CentExt K n f, ρ₁.character g * ρ₂.character g⁻¹ = 0 := by
        simpa [hnot] using horth
      have h1 : (Nat.card (CentExt K n f) : ℂ)⁻¹ *
          ∑ g : CentExt K n f, ρ₁.character g * ρ₁.character g⁻¹ = 1 := by
        simpa [hself] using horth1
      have hchars : ρ₂.character = ρ₁.character := by
        funext ⟨a, s⟩
        rw [hρ₁ a s, hρ₂ a s, hEq]
      rw [hchars] at h0
      exact one_ne_zero (h1.symm.trans h0)
  by_cases h : χ₁ = χ₂
  · simp [h, hiff.mpr h]
  · simp [h, show ¬ Nonempty (ρ₂.Equiv ρ₁) from fun hne => h (hiff.mp hne)]

end Audit.A2964
