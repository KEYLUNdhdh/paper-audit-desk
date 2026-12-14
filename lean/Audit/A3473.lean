import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473

open scoped BigOperators

/-!
## Global definitions and helpers for arXiv:1302.0569v1
-/

/-- The radical / kernel subspace V of a quadratic form Q over Fq (Section 2, line 187). -/
noncomputable def quadKernel {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]
    (Q : QuadraticForm Fq V) : Submodule Fq V where
  carrier := {x | ∀ z : V, Q (x + z) - Q x - Q z = 0}
  add_mem' := by
    intro x y hx hy z
    have h1 := Q.map_add_add_add_map x y z
    have h2 := hx (y + z)
    have h3 := hy z
    have h4 := hx y
    have h5 : Q (x + y + z) = Q (x + (y + z)) := by rw [add_assoc]
    rw [h5]
    linear_combination h2 + h3 - h4 + 0 * h1
  zero_mem' := by
    intro z
    simp
  smul_mem' := by
    intro c x hx z
    have hp := QuadraticMap.polar_smul_left Q c x z
    simp only [QuadraticMap.polar] at hp
    rw [hp, hx z, smul_zero]

/-- The rank of a quadratic form Q over Fq, defined as codim(V) (Section 2, lines 184-189). -/
noncomputable def quadRank {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]
    (Q : QuadraticForm Fq V) : ℕ :=
  Module.finrank Fq V - Module.finrank Fq (quadKernel Q)

/-- The canonical primitive p-th root of unity exp(2*pi*i/p) in C. -/
noncomputable def zetaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

/-- The quadratic form Q_{a,b}(x) = Tr_{q^s/q}(a x^2 + b x^{1+p^k}) (Section 3, eq. 5). -/
noncomputable def quadFormQFun {Fq F : Type*} [Field Fq] [Field F] [Algebra Fq F]
    (p k : ℕ) (a b : F) (x : F) : Fq :=
  Algebra.trace Fq F (a * x ^ 2 + b * x ^ (1 + p ^ k))

/-- Exponential sum S(a,b) in Section 3, eq. (3). -/
noncomputable def sumS (p : ℕ) [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (k : ℕ) (ζ : ℂ) (lam : Fq) (a b : F) : ℂ :=
  ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
    ∑ x : F,
      (ζ ^ (Algebra.trace (ZMod p) F (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1)))).val +
       ζ ^ (Algebra.trace (ZMod p) F (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
         b * algebraMap Fq F lam * x ^ (p ^ k + 1)))).val)

/-- Exponential sum T(a,b) in Section 3, eq. (4). -/
noncomputable def sumT (p : ℕ) [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (k : ℕ) (ζ : ℂ) (lam : Fq) (a b : F) : ℂ :=
  ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
    ∑ x : F,
      (ζ ^ (Algebra.trace (ZMod p) F (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1)))).val +
       ζ ^ (Algebra.trace (ZMod p) F (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 -
         b * algebraMap Fq F lam * x ^ (p ^ k + 1)))).val)

/-- Codeword c_{(a,b)} in C (Section 3, eq. 2). -/
noncomputable def codewordC {p : ℕ} [Fact p.Prime] (m k : ℕ) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    (pi : F) (a b : F) : Fin (p ^ m - 1) → ZMod p :=
  fun t => Algebra.trace (ZMod p) F
    (a * (-pi) ^ (t : ℕ) + b * pi ^ (((p ^ k + 1) / 2) * (t : ℕ)))

/-- The linear map (a, b) ↦ c_{(a,b)}. -/
noncomputable def codewordCLinearMap {p : ℕ} [Fact p.Prime] (m k : ℕ) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    (pi : F) : (F × F) →ₗ[ZMod p] (Fin (p ^ m - 1) → ZMod p) where
  toFun ab := codewordC m k pi ab.1 ab.2
  map_add' x y := by
    ext t
    simp [codewordC, add_mul, add_assoc, add_left_comm]
  map_smul' r x := by
    ext t
    simp only [codewordC, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply,
      smul_mul_assoc, ← smul_add, LinearMap.map_smul]

/-- The cyclic code C of eq. (2). -/
noncomputable def codeC {p : ℕ} [Fact p.Prime] (m k : ℕ) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    (pi : F) : Submodule (ZMod p) (Fin (p ^ m - 1) → ZMod p) :=
  LinearMap.range (codewordCLinearMap m k pi)

/-- Right cyclic shift of a vector of length n. -/
def cyclicShift {p n : ℕ} (c : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => c ⟨(i.1 + n - 1) % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i)))⟩

/-- A linear code is cyclic if it is closed under right cyclic shift. -/
def IsCyclicCode {p n : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  ∀ c ∈ C, cyclicShift c ∈ C

/-- Euclidean dual code C^perp. -/
def dualCode {p n : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) : Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {d | ∀ c ∈ C, ∑ i : Fin n, c i * d i = 0}
  add_mem' := by
    intro d1 d2 hd1 hd2 c hc
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hd1 c hc, hd2 c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r d hd c hc
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ i : Fin n, c i * (r * d i) = r * (c i * d i) := fun i => by ring
    simp_rw [h1, ← Finset.mul_sum, hd c hc, mul_zero]

/-- Minimum Hamming distance predicate without junk values. -/
def HasMinDist {p n : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) ∧
  (∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = d)

/-- Optimal linear code: minimum distance d is maximal among all linear codes of same length and dimension. -/
def IsOptimalLinearCode {p n : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) (d : ℕ) : Prop :=
  HasMinDist C d ∧
  ∀ (D : Submodule (ZMod p) (Fin n → ZMod p)) (d' : ℕ),
    Module.finrank (ZMod p) D = Module.finrank (ZMod p) C →
    HasMinDist D d' → d' ≤ d

/-- Weight enumerator 1 + A_1 x + ... + A_n x^n as a polynomial in N[X]. -/
noncomputable def weightEnum {p n : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) : Polynomial ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ c : C, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm c.1)

/-- Polynomial representation of a vector in GF(p)^n. -/
noncomputable def polyOfVec {p n : ℕ} [Fact p.Prime] (c : Fin n → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

/-- Generator polynomial of a cyclic code. -/
def IsGeneratorPoly {p n : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) (g : Polynomial (ZMod p)) : Prop :=
  g.Monic ∧ g ∣ (Polynomial.X ^ n - 1) ∧
  ∀ c : Fin n → ZMod p, c ∈ C ↔ g ∣ polyOfVec c

/-!
## Claim 1: Lemma 2.1 (FALSE — missing Davenport-Hasse sign (-1)^((e-1)r))
-/

/-- Lemma 2.1 as stated in Section 2 (lines 207-217). -/
def claim_1 : Prop :=
  ∀ (p e s : ℕ) [Fact p.Prime],
    Odd p → 0 < e → Odd s → 3 ≤ s →
    ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq],
      Fintype.card Fq = p ^ e →
      ∀ (f : QuadraticForm Fq (Fin s → Fq)) (r : ℕ)
        (T : (Fin s → Fq) ≃ₗ[Fq] (Fin s → Fq)) (d : Fin s → Fq),
        quadRank f = r →
        (∀ x, f x = ∑ i : Fin s, d i * (T x i) ^ 2) →
        (Finset.univ.filter (fun i : Fin s => d i ≠ 0)).card = r →
        let Δ : Fq := ∏ i ∈ Finset.univ.filter (fun i : Fin s => d i ≠ 0), d i
        let q : ℕ := p ^ e
        ∑ x : Fin s → Fq, (zetaP p) ^ (Algebra.trace (ZMod p) Fq (f x)).val =
          if q % 4 = 1 then
            ((quadraticChar Fq Δ : ℤ) : ℂ) * ((q : ℝ) ^ ((s : ℝ) - (r : ℝ) / 2) : ℝ)
          else
            ((quadraticChar Fq Δ : ℤ) : ℂ) * (Complex.I ^ r) *
              ((q : ℝ) ^ ((s : ℝ) - (r : ℝ) / 2) : ℝ)

/-!
## Claim 2: Lemma 2.2 (TRUE)
-/

/-- Lemma 2.2 (Section 2, lines 220-232). -/
def claim_2 : Prop :=
  ∀ (p e s : ℕ) [Fact p.Prime],
    Odd p → 0 < e → Odd s → 3 ≤ s →
    ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq],
      Fintype.card Fq = p ^ e →
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∀ (f : QuadraticForm Fq (Fin s → Fq)),
        let r := quadRank f
        let q := p ^ e
        let S : ℂ := ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * f x)).val
        (Even r →
          S = ((p - 1 : ℕ) : ℂ) * ((q : ℂ) ^ (s - r / 2)) ∨
          S = -(((p - 1 : ℕ) : ℂ) * ((q : ℂ) ^ (s - r / 2)))) ∧
        (Odd r → Odd e → S = 0)

/-!
## Claim 3: Proposition 3.1 (TRUE)
-/

/-- Proposition 3.1 (Section 3, lines 279-282). -/
def claim_3 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s →
    ∀ (Fq : Type) [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq],
      Fintype.card Fq = p ^ e →
      ∀ (lam : Fq), ¬ IsSquare lam →
        lam ^ ((1 + p ^ k) / 2) = if Even (k / e) then lam else -lam

/-!
## Reusable Finite Field, Quadratic Form, and Gauss Sum Helpers
-/

lemma odd_prime_ne_two {p : ℕ} (hp : Odd p) : p ≠ 2 := by
  rintro rfl
  obtain ⟨k, hk⟩ := hp
  omega

lemma ringChar_eq_prime {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] :
    ringChar K = p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  exact CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) (CharP.cast_eq_zero K p)

lemma two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {K : Type*} [Field K] [Algebra (ZMod p) K] : (2 : K) ≠ 0 := by
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have h2 : (2 : K) = ((2 : ℕ) : K) := by norm_num
  rw [h2, Ne, CharP.cast_eq_zero_iff K p 2]
  intro hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact odd_prime_ne_two hp (le_antisymm hle hge)

lemma quadKernel_eq_radical {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]
    (h2 : (2 : Fq) ≠ 0) (Q : QuadraticForm Fq V) :
    quadKernel Q = Q.radical := by
  ext x
  simp only [quadKernel, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, QuadraticMap.mem_radical_iff']
  constructor
  · intro hx
    have hQx : Q x = 0 := by
      have hxx := hx x
      have h2x : Q (x + x) = 4 * Q x := by
        have : x + x = (2 : Fq) • x := by rw [two_smul]
        rw [this, Q.map_smul]
        norm_num
      rw [h2x] at hxx
      have : (2 : Fq) * Q x = 0 := by linear_combination hxx
      exact (mul_eq_zero.mp this).resolve_left h2
    refine ⟨hQx, fun y => ?_⟩
    have hxy := hx y
    rw [hQx] at hxy
    linear_combination hxy
  · rintro ⟨hQx, hadd⟩ z
    rw [hadd z, hQx]
    ring

lemma odd_geom_sum_parity {q t : ℕ} (hq : Odd q) :
    (∑ i ∈ Finset.range t, q ^ i) % 2 = t % 2 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : (q ^ n) % 2 = 1 := by
      have : Odd (q ^ n) := hq.pow
      exact Nat.odd_iff.mp this
    omega

lemma pow_sub_one_div_two_mul {q t : ℕ} (hq : Odd q) :
    (q ^ t - 1) / 2 = ((q - 1) / 2) * (∑ i ∈ Finset.range t, q ^ i) := by
  have h1 : q ^ t - 1 = (q - 1) * (∑ i ∈ Finset.range t, q ^ i) := by
    have h := geom_sum_mul_add (q - 1) t
    have hq1 : 1 ≤ q := by obtain ⟨k, rfl⟩ := hq; omega
    have hq2 : q - 1 + 1 = q := Nat.sub_add_cancel hq1
    rw [hq2] at h
    have hge : 1 ≤ q ^ t := Nat.one_le_pow t q hq1
    have hmul : (∑ i ∈ Finset.range t, q ^ i) * (q - 1) = q ^ t - 1 := by omega
    rw [mul_comm, hmul]
  have hdvd : 2 ∣ (q - 1) := by
    obtain ⟨k, rfl⟩ := hq
    exact ⟨k, by omega⟩
  rw [h1, mul_comm, Nat.mul_div_assoc _ hdvd, mul_comm]

lemma isSquare_algebraMap_iff_of_odd_degree {p e : ℕ} [Fact p.Prime]
    (hp : Odd p) (he : Odd e)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hFq : Fintype.card Fq = p ^ e) {y : ZMod p} (hy : y ≠ 0) :
    IsSquare (algebraMap (ZMod p) Fq y) ↔ IsSquare y := by
  have hcharF : ringChar Fq = p := ringChar_eq_prime
  have hcharZ : ringChar (ZMod p) = p := ringChar_eq_prime
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy
  rw [FiniteField.isSquare_iff (by rw [hcharF]; exact hp2) hyF,
      FiniteField.isSquare_iff (by rw [hcharZ]; exact hp2) hy,
      hFq, ZMod.card]
  have hdiv : p ^ e / 2 = (p ^ e - 1) / 2 := by
    have hodd : Odd (p ^ e) := hp.pow
    obtain ⟨k, hk⟩ := hodd
    omega
  have hdivp : p / 2 = (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := hp
    omega
  rw [hdiv, hdivp, pow_sub_one_div_two_mul hp, pow_mul, ← map_pow, ← map_pow]
  have hsq1 : (y ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (p - 1) / 2 * 2 = p - 1 := by
      obtain ⟨k, hk⟩ := hp
      omega
    rw [h2]
    exact ZMod.pow_card_sub_one_eq_one hy
  have hcases : y ^ ((p - 1) / 2) = 1 ∨ y ^ ((p - 1) / 2) = -1 := sq_eq_one_iff.mp hsq1
  have hsum_odd : Odd (∑ i ∈ Finset.range e, p ^ i) := by
    rw [Nat.odd_iff, odd_geom_sum_parity hp]
    exact Nat.odd_iff.mp he
  rcases hcases with h1 | hm1
  · simp [h1]
  · rw [hm1, hsum_odd.neg_one_pow, map_neg, map_one]
    have hne : (-1 : Fq) ≠ 1 := by
      intro h
      have : (2 : Fq) = 0 := by linear_combination -h
      exact two_ne_zero_of_odd_prime hp this
    have hneZ : (-1 : ZMod p) ≠ 1 := by
      intro h
      have : (2 : ZMod p) = 0 := by linear_combination -h
      exact two_ne_zero_of_odd_prime hp this
    simp [hne, hneZ]

lemma isSquare_algebraMap_of_even_degree {p e : ℕ} [Fact p.Prime]
    (hp : Odd p) (he : Even e)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hFq : Fintype.card Fq = p ^ e) {y : ZMod p} (hy : y ≠ 0) :
    IsSquare (algebraMap (ZMod p) Fq y) := by
  have hcharF : ringChar Fq = p := ringChar_eq_prime
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy
  rw [FiniteField.isSquare_iff (by rw [hcharF]; exact hp2) hyF, hFq]
  have hdiv : p ^ e / 2 = (p ^ e - 1) / 2 := by
    obtain ⟨k, hk⟩ := hp.pow (n := e); omega
  rw [hdiv, pow_sub_one_div_two_mul hp, pow_mul, ← map_pow]
  have hsum_even : Even (∑ i ∈ Finset.range e, p ^ i) := by
    rw [Nat.even_iff, odd_geom_sum_parity hp]
    exact Nat.even_iff.mp he
  obtain ⟨t, ht⟩ := hsum_even
  rw [ht, ← two_mul, pow_mul]
  have hsq1 : (y ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (p - 1) / 2 * 2 = p - 1 := by obtain ⟨k, hk⟩ := hp; omega
    rw [h2]
    exact ZMod.pow_card_sub_one_eq_one hy
  rw [← map_pow, hsq1, map_one, one_pow]

/-- Proof of Proposition 3.1 (claim_3). -/
theorem prove_claim_3 : claim_3 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge Fq _ _ _ hFq lam hlam_nsq
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    exact hlam_nsq ⟨0, by simp⟩
  have hcharF : ringChar Fq = p := ringChar_eq_prime
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hlam_pow : lam ^ ((p ^ e - 1) / 2) = -1 := by
    have hsq1 : (lam ^ ((p ^ e - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul]
      have h2 : (p ^ e - 1) / 2 * 2 = p ^ e - 1 := by
        obtain ⟨t, ht⟩ := hp.pow (n := e); omega
      rw [h2, ← hFq]
      exact FiniteField.pow_card_sub_one_eq_one lam hlam_ne
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exfalso
      apply hlam_nsq
      rw [FiniteField.isSquare_iff (by rw [hcharF]; exact hp2) hlam_ne, hFq]
      have hdiv : p ^ e / 2 = (p ^ e - 1) / 2 := by
        obtain ⟨t, ht⟩ := hp.pow (n := e); omega
      rw [hdiv]
      exact h1
    · exact hm1
  have he_dvd_k : e ∣ k := Nat.gcd_dvd_right m k
  have hk_eq : k = e * (k / e) := (Nat.mul_div_cancel' he_dvd_k).symm
  have hexp : (1 + p ^ k) / 2 = 1 + (p ^ k - 1) / 2 := by
    have hodd : Odd (p ^ k) := hp.pow
    obtain ⟨t, ht⟩ := hodd
    omega
  rw [hexp, pow_add, pow_one]
  have hpk : p ^ k = (p ^ e) ^ (k / e) := by rw [← pow_mul, ← hk_eq]
  rw [hpk, pow_sub_one_div_two_mul (hp.pow (n := e)), pow_mul, hlam_pow]
  by_cases hke : Even (k / e)
  · simp only [hke, ↓reduceIte]
    have hsum_even : Even (∑ i ∈ Finset.range (k / e), (p ^ e) ^ i) := by
      rw [Nat.even_iff, odd_geom_sum_parity (hp.pow (n := e))]
      exact Nat.even_iff.mp hke
    rw [hsum_even.neg_one_pow, mul_one]
  · simp only [hke, ↓reduceIte]
    have hsum_odd : Odd (∑ i ∈ Finset.range (k / e), (p ^ e) ^ i) := by
      rw [Nat.odd_iff, odd_geom_sum_parity (hp.pow (n := e))]
      exact Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hke)
    rw [hsum_odd.neg_one_pow, mul_neg_one]

/-- Trace formula for GF(25) over GF(5): Tr(x^2) = 0 ↔ x = 0 in any field of card 25. -/
lemma trace_sq_eq_zero_iff_card25 {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod 5) Fq] (hFq : Fintype.card Fq = 25) (x : Fq) :
    Algebra.trace (ZMod 5) Fq (x ^ 2) = 0 ↔ x = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · intro htr
    by_contra hx
    have hfin : Module.finrank (ZMod 5) Fq = 2 := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 5) (V := Fq)
      rw [ZMod.card, hFq] at h1
      have h25 : (25 : ℕ) = 5 ^ 2 := by norm_num
      rw [h25] at h1
      exact Nat.pow_right_injective (by norm_num) h1.symm
    have hgal := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 5) Fq (x ^ 2)
    rw [hfin, Nat.card_eq_fintype_card, ZMod.card, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, pow_one, htr, map_zero] at hgal
    have hx8 : x ^ 8 = -1 := by
      have h1 : x ^ 2 * (1 + x ^ 8) = 0 := by
        have : x ^ 2 * (1 + x ^ 8) = x ^ 2 + (x ^ 2) ^ 5 := by ring
        rw [this, ← hgal]
      have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hx)
      linear_combination h2
    have hx24 : x ^ 24 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hFq] at this
      exact this
    have hx24' : x ^ 24 = -1 := by
      have : x ^ 24 = (x ^ 8) ^ 3 := by ring
      rw [this, hx8]
      norm_num
    have h1m1 : (1 : Fq) = -1 := hx24.symm.trans hx24'
    have h20 : (2 : Fq) = 0 := by linear_combination h1m1
    exact two_ne_zero_of_odd_prime (p := 5) ⟨2, rfl⟩ h20
  · rintro rfl
    simp

/-- Refutation of Lemma 2.1 (claim_1) at p=5, e=2, q=25, s=3, r=1, f(x)=(x 0)^2. -/
theorem refute_claim_1 : ¬ claim_1 := by
  intro h1
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fintype (GaloisField 5 2) := Fintype.ofFinite (GaloisField 5 2)
  let : DecidableEq (GaloisField 5 2) := Classical.decEq (GaloisField 5 2)
  have hFq_card : Fintype.card (GaloisField 5 2) = 5 ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 5 2 (by decide)
  -- Quadratic form f(x) = (x 0)^2 on Fin 3 → GaloisField 5 2
  let w : Fin 3 → GaloisField 5 2 := fun i => if i = 0 then 1 else 0
  let f : QuadraticForm (GaloisField 5 2) (Fin 3 → GaloisField 5 2) :=
    QuadraticMap.weightedSumSquares (GaloisField 5 2) w
  have h2 : (2 : GaloisField 5 2) ≠ 0 := two_ne_zero_of_odd_prime (p := 5) ⟨2, rfl⟩
  have : NeZero (2 : GaloisField 5 2) := ⟨h2⟩
  have hrad : Module.finrank (GaloisField 5 2) (quadKernel f) = 2 := by
    rw [quadKernel_eq_radical h2 f]
    have hfr := QuadraticForm.finrank_radical_of_equiv_weightedSumSquares (Q := f) (w := w)
      (QuadraticMap.Equivalent.refl f)
    rw [hfr]
    have hset : {i : Fin 3 | w i = 0} = ({1, 2} : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp [w]
    rw [hset, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hrank : quadRank f = 1 := by
    simp only [quadRank, Module.finrank_pi, Fintype.card_fin, hrad]
  have hfilt : (Finset.univ.filter (fun i : Fin 3 => w i ≠ 0)) = {0} := by
    ext i
    fin_cases i <;> simp [w]
  have hcard_filt : (Finset.univ.filter (fun i : Fin 3 => w i ≠ 0)).card = 1 := by
    rw [hfilt]; simp
  have hspec := h1 5 2 3 ⟨2, rfl⟩ (by decide) ⟨1, rfl⟩ (by decide)
    (GaloisField 5 2) hFq_card f 1 (LinearEquiv.refl (GaloisField 5 2) (Fin 3 → GaloisField 5 2)) w hrank
    (fun x => by simp [f, QuadraticMap.weightedSumSquares_apply, sq]) hcard_filt
  -- Simplify RHS of hspec: Δ = 1, q = 25 ≡ 1 (mod 4), RHS = 1 * 25^(5/2) = 3125
  dsimp only at hspec
  rw [hfilt, Finset.prod_singleton] at hspec
  simp only [w, ↓reduceIte, map_one, Int.cast_one, one_mul] at hspec
  have hqmod : (5 ^ 2) % 4 = 1 := by decide
  simp only [hqmod, ↓reduceIte] at hspec
  -- Now compute LHS = 25^2 * (∑ a : GaloisField 5 2, zetaP 5 ^ (Tr (a^2)).val) = 625 * (-5) = -3125!
  have hzeta : IsPrimitiveRoot (zetaP 5) 5 := by
    simpa [zetaP] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hS1 : ∑ a : GaloisField 5 2, (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)).val = -5 := by
    have hshift : ∀ y : ZMod 5, y ≠ 0 →
        ∑ a : GaloisField 5 2,
          (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (algebraMap (ZMod 5) (GaloisField 5 2) y * a ^ 2)).val =
        ∑ a : GaloisField 5 2,
          (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)).val := by
      intro y hy
      have hsq : IsSquare (algebraMap (ZMod 5) (GaloisField 5 2) y) :=
        isSquare_algebraMap_of_even_degree (p := 5) (e := 2) ⟨2, rfl⟩ ⟨1, rfl⟩ hFq_card hy
      obtain ⟨u, hu⟩ := hsq
      have hu_ne : u ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hu
        exact (map_ne_zero_iff _ (algebraMap (ZMod 5) (GaloisField 5 2)).injective).mpr hy hu
      refine Fintype.sum_equiv (Equiv.mulLeft₀ u hu_ne) _ _ (fun a => ?_)
      congr 2
      have heq : algebraMap (ZMod 5) (GaloisField 5 2) y * a ^ 2 = (u * a) ^ 2 := by
        rw [hu]; ring
      exact congr_arg (Algebra.trace (ZMod 5) (GaloisField 5 2)) heq
    have htot : ∑ y : ZMod 5, ∑ a : GaloisField 5 2,
        (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (algebraMap (ZMod 5) (GaloisField 5 2) y * a ^ 2)).val = 5 := by
      rw [Finset.sum_comm]
      have hinner : ∀ a : GaloisField 5 2,
          ∑ y : ZMod 5,
            (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (algebraMap (ZMod 5) (GaloisField 5 2) y * a ^ 2)).val =
          if a = 0 then (5 : ℂ) else 0 := by
        intro a
        have htr : ∀ y : ZMod 5,
            Algebra.trace (ZMod 5) (GaloisField 5 2) (algebraMap (ZMod 5) (GaloisField 5 2) y * a ^ 2) =
            y * Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2) := by
          intro y
          rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
        simp_rw [htr]
        let ψ0 : AddChar (ZMod 5) ℂ := AddChar.zmodChar 5 hzeta.pow_eq_one
        have hprim0 : ψ0.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root 5 hzeta
        have hsum := AddChar.sum_mulShift (Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)) hprim0
        have heq : ∑ y : ZMod 5, (zetaP 5) ^ (y * Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)).val =
            ∑ y : ZMod 5, ψ0 (y * Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)) := rfl
        rw [heq, hsum, ZMod.card]
        by_cases ha : a = 0
        · simp [ha]
        · have hne : Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2) ≠ 0 :=
            mt (trace_sq_eq_zero_iff_card25 (by simpa using hFq_card) a).mp ha
          simp [ha, hne]
      simp_rw [hinner]
      simp
    have hsplit : ∑ y : ZMod 5, ∑ a : GaloisField 5 2,
        (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (algebraMap (ZMod 5) (GaloisField 5 2) y * a ^ 2)).val =
        (25 : ℂ) + 4 * ∑ a : GaloisField 5 2,
          (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)).val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 5))]
      have h0 : ∑ a : GaloisField 5 2,
          (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (algebraMap (ZMod 5) (GaloisField 5 2) 0 * a ^ 2)).val = 25 := by
        simp [hFq_card]
      rw [h0]
      congr 1
      rw [Finset.sum_congr rfl (fun y hy => hshift y (Finset.ne_of_mem_erase hy))]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      norm_num
    linear_combination (htot - hsplit) / 4
  have hlhs : ∑ x : Fin 3 → GaloisField 5 2,
      (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (f x)).val = -3125 := by
    have hf_eq : ∀ x : Fin 3 → GaloisField 5 2, f x = (x 0) ^ 2 := by
      intro x
      simp [f, QuadraticMap.weightedSumSquares_apply, w, sq]
    simp_rw [hf_eq]
    let e3 : (Fin 3 → GaloisField 5 2) ≃ GaloisField 5 2 × (GaloisField 5 2 × GaloisField 5 2) :=
      { toFun := fun x => (x 0, (x 1, x 2))
        invFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e3
      (fun x => (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (x 0 ^ 2)).val)
      (fun p => (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (p.1 ^ 2)).val)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hconst : ∀ a : GaloisField 5 2,
        ∑ _y : GaloisField 5 2 × GaloisField 5 2,
          (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)).val =
        ((5 ^ 2 * 5 ^ 2 : ℕ) : ℂ) *
          (zetaP 5) ^ (Algebra.trace (ZMod 5) (GaloisField 5 2) (a ^ 2)).val := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hFq_card, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum, hS1]
    norm_num
  have hrhs : (((5 ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) - (1 : ℝ) / 2) : ℝ) = 3125 := by
    have h25 : ((5 ^ 2 : ℕ) : ℝ) = (5 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h25, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  rw [hlhs] at hspec
  simp only [Nat.cast_ofNat, Nat.cast_one] at hspec
  rw [hrhs] at hspec
  norm_num at hspec

/-!
## General Quadratic Form Gauss Sum Evaluation (powers Lemma 2.2, 3.3, 3.5)
-/

/-- 1D quadratic exponential sum over a finite field of odd characteristic:
    for c ≠ 0, ∑ t : Fq, ψ (c * t^2) = χ(c) * gaussSum χ ψ. -/
lemma sum_traceChar_sq {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {c : Fq} (hc : c ≠ 0) :
    let ψ : AddChar Fq ℂ := AddChar.traceChar Fq hζ
    let χ : MulChar Fq ℂ := (quadraticChar Fq).ringHomComp (Int.castRingHom ℂ)
    ∑ t : Fq, ψ (c * t ^ 2) = χ c * gaussSum χ ψ := by
  intro ψ χ
  have hchar : ringChar Fq = p := ringChar_eq_prime
  have h2 : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_prime hp
  have hprim : ψ.IsPrimitive := AddChar.isPrimitive_traceChar hζ
  -- Group ∑ t : Fq, ψ (c * t^2) by u = t^2
  have hfiber : ∑ t : Fq, ψ (c * t ^ 2) =
      ∑ u : Fq, ((1 : ℂ) + χ u) * ψ (c * u) := by
    have hcard_sq : ∀ u : Fq,
        ((Finset.univ.filter (fun t : Fq => t ^ 2 = u)).card : ℂ) = 1 + χ u := by
      intro u
      by_cases hu0 : u = 0
      · subst hu0
        have hfilt : Finset.univ.filter (fun t : Fq => t ^ 2 = (0 : Fq)) = {0} := by
          ext t; simp
        rw [hfilt, Finset.card_singleton]
        simp [χ]
      · by_cases hsq : IsSquare u
        · obtain ⟨r, hr⟩ := hsq
          have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact hu0 hr
          have hne : r ≠ -r := by
            intro h
            have : (2 : Fq) * r = 0 := by linear_combination h
            exact hr_ne ((mul_eq_zero.mp this).resolve_left h2)
          have hfilt : Finset.univ.filter (fun t : Fq => t ^ 2 = u) = {r, -r} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
          rw [hfilt, Finset.card_pair hne]
          have hχ : quadraticChar Fq u = 1 :=
            (quadraticChar_one_iff_isSquare hu0).mpr ⟨r, hr⟩
          simp [χ, MulChar.ringHomComp_apply, hχ]
          norm_num
        · have hfilt : Finset.univ.filter (fun t : Fq => t ^ 2 = u) = ∅ := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro ht
            exact hsq ⟨t, by rw [← sq, ht]⟩
          rw [hfilt, Finset.card_empty]
          have hχ : quadraticChar Fq u = -1 :=
            quadraticChar_neg_one_iff_not_isSquare.mpr hsq
          simp [χ, MulChar.ringHomComp_apply, hχ]
    have hgrp := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun t : Fq => t ^ 2) (fun _ _ => Finset.mem_univ _)
      (f := fun t : Fq => ψ (c * t ^ 2))
    rw [← hgrp]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fq => t ^ 2 = u), ψ (c * t ^ 2) =
        ∑ _t ∈ Finset.univ.filter (fun t : Fq => t ^ 2 = u), ψ (c * u) :=
      Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_sq u]
  rw [hfiber]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  -- First sum: ∑ u, ψ (c * u) = 0 since c ≠ 0 and ψ is primitive
  have hsum0 : ∑ u : Fq, ψ (c * u) = 0 := by
    have h1 := AddChar.sum_mulShift c hprim
    have h2' : ∑ u : Fq, ψ (c * u) = ∑ u : Fq, ψ (u * c) := by
      refine Finset.sum_congr rfl (fun u _ => by rw [mul_comm])
    rw [h2', h1]
    simp [hc]
  rw [hsum0, zero_add]
  -- Second sum: ∑ u, χ u * ψ (c * u) = χ c * gaussSum χ ψ
  have hχq : χ.IsQuadratic := (quadraticChar_isQuadratic Fq).comp _
  have hχc_sq : χ c * χ c = 1 := by
    have h1 : quadraticChar Fq c * quadraticChar Fq c = 1 := by
      rw [← sq]
      exact quadraticChar_sq_one hc
    simp only [χ, MulChar.ringHomComp_apply, ← map_mul, h1, map_one]
  -- Substitute v = c * u
  have hsub : ∑ u : Fq, χ u * ψ (c * u) =
      ∑ v : Fq, χ (c⁻¹ * v) * ψ v := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun u => ?_)
    simp [Equiv.mulLeft₀_apply, inv_mul_cancel_left₀ hc]
  rw [hsub]
  simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]
  have hinv : χ c⁻¹ = χ c := by
    have hmul : χ c * χ c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    calc χ c⁻¹ = 1 * χ c⁻¹ := (one_mul _).symm
      _ = (χ c * χ c) * χ c⁻¹ := by rw [hχc_sq]
      _ = χ c * (χ c * χ c⁻¹) := by ring
      _ = χ c := by rw [hmul, mul_one]
  rw [hinv]
  rfl

/-- Evaluation of ∑ x : V, ψ (c * Q x) for any quadratic form Q on an s-dim Fq-space of rank r. -/
lemma sum_traceChar_quadForm {p e s : ℕ} [Fact p.Prime] (hp : Odd p)
    {Fq V : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    [AddCommGroup V] [Module Fq V] [Fintype V]
    (hFq : Fintype.card Fq = p ^ e) (hdim : Module.finrank Fq V = s)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (Q : QuadraticForm Fq V) :
    let ψ : AddChar Fq ℂ := AddChar.traceChar Fq hζ
    let χ : MulChar Fq ℂ := (quadraticChar Fq).ringHomComp (Int.castRingHom ℂ)
    let r := quadRank Q
    ∃ Δ : Fq, Δ ≠ 0 ∧ ∀ c : Fq, c ≠ 0 →
      ∑ x : V, ψ (c * Q x) =
        ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ c) ^ r * χ Δ * (gaussSum χ ψ) ^ r := by
  intro ψ χ r
  have h2 : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_prime hp
  have : NeZero (2 : Fq) := ⟨h2⟩
  let : Invertible (2 : Fq) := invertibleOfNonzero h2
  have : FiniteDimensional Fq V := Module.Finite.of_finite
  obtain ⟨w, heq⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨iso⟩ := heq
  -- iso : Q.IsometryEquiv (weightedSumSquares Fq w), indexed by Fin (finrank Fq V)
  let S_nz := (Finset.univ : Finset (Fin (Module.finrank Fq V))).filter (fun i => w i ≠ 0)
  let S_z := (Finset.univ : Finset (Fin (Module.finrank Fq V))).filter (fun i => w i = 0)
  have hrad_card : S_z.card = Module.finrank Fq (quadKernel Q) := by
    rw [quadKernel_eq_radical h2 Q]
    have hfr := QuadraticForm.finrank_radical_of_equiv_weightedSumSquares (Q := Q) (w := w) ⟨iso⟩
    rw [hfr, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [S_z]
  have hcard_disj : S_nz.card + S_z.card = Module.finrank Fq V := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Module.finrank Fq V))))
      (p := fun i => w i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change S_z.card + S_nz.card = Module.finrank Fq V at this
    omega
  have hr_eq : S_nz.card = r := by
    simp only [r, quadRank]
    omega
  have hz_eq : S_z.card = s - r := by
    omega
  refine ⟨∏ i ∈ S_nz, w i, Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2), ?_⟩
  intro c hc
  -- Reindex sum over V via iso.toLinearEquiv.toEquiv
  have hsum_iso : ∑ x : V, ψ (c * Q x) =
      ∑ z : Fin (Module.finrank Fq V) → Fq, ψ (c * ∑ i, w i * (z i) ^ 2) := by
    refine Fintype.sum_equiv iso.toLinearEquiv.toEquiv _ _ (fun x => ?_)
    congr 2
    have hmap := iso.map_app x
    rw [← hmap, QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [sq]
  rw [hsum_iso]
  -- Factor ψ (c * ∑ i, ...) = ∏ i, ψ (c * w i * (z i)^2) and apply Fintype.prod_sum!
  have hadd_sum : ∀ (S : Finset (Fin (Module.finrank Fq V))) (g : Fin (Module.finrank Fq V) → Fq),
      ψ (∑ i ∈ S, g i) = ∏ i ∈ S, ψ (g i) := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  have hprod : ∀ z : Fin (Module.finrank Fq V) → Fq,
      ψ (c * ∑ i, w i * (z i) ^ 2) = ∏ i, ψ (c * w i * (z i) ^ 2) := by
    intro z
    rw [Finset.mul_sum, hadd_sum]
    refine Finset.prod_congr rfl (fun i _ => by ring_nf)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i t => ψ (c * w i * t ^ 2))]
  -- Split product over S_nz and S_z
  have hunion : (Finset.univ : Finset (Fin (Module.finrank Fq V))) = S_nz ∪ S_z := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S_nz, S_z]
    exact ne_or_eq (w i) 0
  have hdisj : Disjoint S_nz S_z := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2'; exact h1 h2'
  rw [hunion, Finset.prod_union hdisj]
  -- Evaluate product over S_z (each factor is card Fq = p^e)
  have hprod_z : ∏ i ∈ S_z, ∑ t : Fq, ψ (c * w i * t ^ 2) = ((p ^ e : ℕ) : ℂ) ^ (s - r) := by
    have hterm : ∀ i ∈ S_z, ∑ t : Fq, ψ (c * w i * t ^ 2) = ((p ^ e : ℕ) : ℂ) := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, mul_zero]
      simp [hFq]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hz_eq]
  -- Evaluate product over S_nz (each factor is χ(c * w i) * gaussSum χ ψ)
  have hprod_nz : ∏ i ∈ S_nz, ∑ t : Fq, ψ (c * w i * t ^ 2) =
      (χ c) ^ r * χ (∏ i ∈ S_nz, w i) * (gaussSum χ ψ) ^ r := by
    have hterm : ∀ i ∈ S_nz,
        ∑ t : Fq, ψ (c * w i * t ^ 2) = (χ c * χ (w i)) * gaussSum χ ψ := by
      intro i hi
      have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [sum_traceChar_sq hp hζ (mul_ne_zero hc hwi), map_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, ← map_prod, hr_eq]
  rw [hprod_z, hprod_nz]
  ring

/-- Proof of Lemma 2.2 (claim_2). -/
theorem prove_claim_2 : claim_2 := by
  intro p e s _ hp he hs_odd hs_ge Fq _ _ _ _ hFq ζ hζ f
  dsimp only
  set r := quadRank f
  set ψ : AddChar Fq ℂ := AddChar.traceChar Fq hζ
  set χ : MulChar Fq ℂ := (quadraticChar Fq).ringHomComp (Int.castRingHom ℂ)
  have hdim : Module.finrank Fq (Fin s → Fq) = s := by simp
  obtain ⟨Δ, hΔ, hquad⟩ := sum_traceChar_quadForm hp hFq hdim hζ f
  have hsum_eq : ∀ y : ZMod p, y ≠ 0 →
      ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * f x)).val =
      ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r := by
    intro y hy
    have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy
    have h1 := hquad (algebraMap (ZMod p) Fq y) hyF
    simpa only [ψ, AddChar.traceChar_apply] using h1
  have hcard_filt : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
    have h1 : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
      ext y; simp [ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcharF : ringChar Fq = p := ringChar_eq_prime
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hχ_ne1 : χ ≠ 1 := by
    intro h
    have hne : quadraticChar Fq ≠ 1 := quadraticChar_ne_one (by rw [hcharF]; exact hp2)
    apply hne
    ext a
    have ha := congr_arg (fun m : MulChar Fq ℂ => m (a : Fq)) h
    simp only [χ, MulChar.ringHomComp_apply, MulChar.one_apply_coe, Int.coe_castRingHom] at ha ⊢
    exact_mod_cast ha
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic Fq).comp _
  have hGsq : gaussSum χ ψ ^ 2 = χ (-1) * ((p ^ e : ℕ) : ℂ) := by
    have h1 := gaussSum_sq hχ_ne1 hχ_quad (AddChar.isPrimitive_traceChar hζ)
    rw [hFq] at h1
    exact h1
  have hχ_pm : ∀ a : Fq, a ≠ 0 → χ a = 1 ∨ χ a = -1 := by
    intro a ha
    have h1 : (quadraticChar Fq a) ^ 2 = 1 := quadraticChar_sq_one ha
    have h2 : (χ a) ^ 2 = 1 := by
      simp only [χ, MulChar.ringHomComp_apply, ← map_pow, h1, map_one]
    exact sq_eq_one_iff.mp h2
  constructor
  · -- Part 1: r even
    intro hr_even
    obtain ⟨t, ht⟩ := hr_even
    have hr_le : r ≤ s := by
      simp only [r, quadRank, Module.finrank_pi, Fintype.card_fin]
      exact Nat.sub_le s _
    have ht_eq : r / 2 = t := by omega
    have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * f x)).val =
        ((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (χ (-1) * ((p ^ e : ℕ) : ℂ)) ^ t := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
      rw [hsum_eq y hy0]
      have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy0
      have hχy2 : (χ (algebraMap (ZMod p) Fq y)) ^ r = 1 := by
        rw [ht, ← two_mul, pow_mul]
        rcases hχ_pm _ hyF with h1 | h1 <;> simp [h1]
      rw [hχy2, mul_one, ht, ← two_mul, pow_mul, hGsq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_filt, nsmul_eq_mul]
    rw [mul_pow]
    have hpow_comb : ((p ^ e : ℕ) : ℂ) ^ (s - r) * ((p ^ e : ℕ) : ℂ) ^ t =
        ((p ^ e : ℕ) : ℂ) ^ (s - r / 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hsign : χ Δ * (χ (-1)) ^ t = 1 ∨ χ Δ * (χ (-1)) ^ t = -1 := by
      have hm1 : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rcases hχ_pm Δ hΔ with h1 | h1 <;> rcases hχ_pm (-1) hm1 with h2 | h2
      · left; simp [h1, h2]
      · rcases Nat.even_or_odd t with hev | hod
        · left; simp [h1, h2, hev.neg_one_pow]
        · right; simp [h1, h2, hod.neg_one_pow]
      · right; simp [h1, h2]
      · rcases Nat.even_or_odd t with hev | hod
        · right; simp [h1, h2, hev.neg_one_pow]
        · left; simp [h1, h2, hod.neg_one_pow]
    rcases hsign with hs1 | hsm1
    · left
      calc ((p - 1 : ℕ) : ℂ) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (χ (-1) ^ t * ((p ^ e : ℕ) : ℂ) ^ t))
          = ((p - 1 : ℕ) : ℂ) * (χ Δ * χ (-1) ^ t) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * ((p ^ e : ℕ) : ℂ) ^ t) := by ring
        _ = ((p - 1 : ℕ) : ℂ) * ((p ^ e : ℕ) : ℂ) ^ (s - r / 2) := by rw [hs1, hpow_comb, mul_one]
    · right
      calc ((p - 1 : ℕ) : ℂ) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (χ (-1) ^ t * ((p ^ e : ℕ) : ℂ) ^ t))
          = ((p - 1 : ℕ) : ℂ) * (χ Δ * χ (-1) ^ t) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * ((p ^ e : ℕ) : ℂ) ^ t) := by ring
        _ = -(((p - 1 : ℕ) : ℂ) * ((p ^ e : ℕ) : ℂ) ^ (s - r / 2)) := by rw [hsm1, hpow_comb]; ring
  · -- Part 2: r odd and e odd
    intro hr_odd he_odd
    have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * f x)).val =
        ((quadraticChar (ZMod p) y : ℤ) : ℂ) *
          (((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (gaussSum χ ψ) ^ r) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
      rw [hsum_eq y hy0]
      have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy0
      have hχyr : (χ (algebraMap (ZMod p) Fq y)) ^ r = χ (algebraMap (ZMod p) Fq y) := by
        obtain ⟨t, ht⟩ := hr_odd
        rw [ht, pow_succ, pow_mul]
        rcases hχ_pm _ hyF with h1 | h1 <;> simp [h1]
      have hχeq : χ (algebraMap (ZMod p) Fq y) = ((quadraticChar (ZMod p) y : ℤ) : ℂ) := by
        simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        congr 1
        by_cases hsq : IsSquare y
        · have h1 := (quadraticChar_one_iff_isSquare hy0).mpr hsq
          have h2 := (quadraticChar_one_iff_isSquare hyF).mpr
            ((isSquare_algebraMap_iff_of_odd_degree hp he_odd hFq hy0).mpr hsq)
          rw [h1, h2]
        · have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
          have h2 := quadraticChar_neg_one_iff_not_isSquare.mpr
            (mt (isSquare_algebraMap_iff_of_odd_degree hp he_odd hFq hy0).mp hsq)
          rw [h1, h2]
      rw [hχyr, hχeq]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    -- Show ∑ y ≠ 0, quadraticChar (ZMod p) y = 0
    have hsum_char : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ((quadraticChar (ZMod p) y : ℤ) : ℂ) = 0 := by
      have hall : ∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℤ) : ℂ) = 0 := by
        have h1 := MulChar.sum_eq_zero_of_ne_one
          (quadraticChar_ne_one (F := ZMod p) (by rw [ringChar_eq_prime (p := p)]; exact hp2))
        have h2 : (∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℤ) : ℂ)) =
            ((∑ y : ZMod p, quadraticChar (ZMod p) y : ℤ) : ℂ) := by push_cast; rfl
        rw [h2, h1, Int.cast_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hall
      simp only [quadraticChar_zero, Int.cast_zero, zero_add] at hall
      have hfilt : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
        ext y; simp [ne_eq]
      rw [hfilt]
      exact hall
    rw [hsum_char, zero_mul]



/-!
## Claim 4 (Lemma 3.2), Claim 5 (Lemma 3.3), Claim 6 (Theorem 3.4), Claim 7 (Lemma 3.5), Claim 8 (Theorem 3.6)
-/

/-- Lemma 3.2 (Section 3, lines 354-357): Q_{a,b} is a quadratic form over GF(q) of rank s, s-1, or s-2. -/
def claim_4 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s →
    ∀ (Fq F : Type) [Field Fq] [Fintype Fq] [Field F] [Fintype F]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F],
      Fintype.card Fq = p ^ e → Fintype.card F = p ^ m →
      ∀ (a b : F), (a, b) ≠ (0, 0) →
        ∃ Q : QuadraticForm Fq F,
          (∀ x : F, Q x = quadFormQFun p k a b x) ∧
          (quadRank Q = s ∨ quadRank Q = s - 1 ∨ quadRank Q = s - 2)

/-- Lemma 3.3 (Section 3, lines 362-365): values of S(a,b) for k even and e odd. -/
def claim_5 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Even k → Odd e →
    ∀ (Fq F : Type) [Field Fq] [Fintype Fq] [Field F] [Fintype F]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F],
      Fintype.card Fq = p ^ e → Fintype.card F = p ^ m →
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∀ (lam : Fq), ¬ IsSquare lam →
      ∀ (a b : F), (a, b) ≠ (0, 0) →
        sumS p k ζ lam a b = 0 ∨
        sumS p k ζ lam a b = (((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) ∨
        sumS p k ζ lam a b = -(((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ)

/-- Theorem 3.4 (Section 3, lines 420-431): value distribution of S(a,b) for k even and e odd. -/
def claim_6 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Even k → Odd e →
    ∀ (Fq F : Type) [Field Fq] [Fintype Fq] [Field F] [Fintype F]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F],
      Fintype.card Fq = p ^ e → Fintype.card F = p ^ m →
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∀ (lam : Fq), ¬ IsSquare lam →
        letI : DecidableEq ℂ := Classical.decEq ℂ
        (Finset.univ.filter (fun ab : F × F =>
          sumS p k ζ lam ab.1 ab.2 = ((2 * (p - 1) * p ^ m : ℕ) : ℂ))).card = 1 ∧
        (Finset.univ.filter (fun ab : F × F =>
          sumS p k ζ lam ab.1 ab.2 = (((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ))).card =
            (p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) ∧
        (Finset.univ.filter (fun ab : F × F =>
          sumS p k ζ lam ab.1 ab.2 = -(((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ))).card =
            (p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) ∧
        (Finset.univ.filter (fun ab : F × F =>
          sumS p k ζ lam ab.1 ab.2 = 0)).card =
            (p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1)

/-- Lemma 3.5 (Section 3, lines 483-486): values of T(a,b) for k/e odd. -/
def claim_7 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Odd (k / e) →
    ∀ (Fq F : Type) [Field Fq] [Fintype Fq] [Field F] [Fintype F]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F],
      Fintype.card Fq = p ^ e → Fintype.card F = p ^ m →
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∀ (lam : Fq), ¬ IsSquare lam →
      ∀ (a b : F), (a, b) ≠ (0, 0) →
        sumT p k ζ lam a b = 0 ∨
        sumT p k ζ lam a b = ((2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) ∨
        sumT p k ζ lam a b = -((2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ)

/-- Theorem 3.6 (Section 3, lines 514-525): value distribution of T(a,b) for k/e odd. -/
def claim_8 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Odd (k / e) →
    ∀ (Fq F : Type) [Field Fq] [Fintype Fq] [Field F] [Fintype F]
      [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F],
      Fintype.card Fq = p ^ e → Fintype.card F = p ^ m →
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∀ (lam : Fq), ¬ IsSquare lam →
        letI : DecidableEq ℂ := Classical.decEq ℂ
        (Finset.univ.filter (fun ab : F × F =>
          sumT p k ζ lam ab.1 ab.2 = ((2 * (p - 1) * p ^ m : ℕ) : ℂ))).card = 1 ∧
        (Finset.univ.filter (fun ab : F × F =>
          sumT p k ζ lam ab.1 ab.2 = ((2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ))).card =
            ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2 ∧
        (Finset.univ.filter (fun ab : F × F =>
          sumT p k ζ lam ab.1 ab.2 = -((2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ))).card =
            ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2 ∧
        (Finset.univ.filter (fun ab : F × F =>
          sumT p k ζ lam ab.1 ab.2 = 0)).card =
            (p ^ m - p ^ (m - e) + 1) * (p ^ m - 1)

/-!
## Quadratic Form Q_{a,b} Construction and Rank Analysis
-/

lemma fq_pow_pk_eq_self {p e k : ℕ} (hdvd : e ∣ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] (hFq : Fintype.card Fq = p ^ e) (c : Fq) :
    c ^ (p ^ k) = c := by
  obtain ⟨t, rfl⟩ := hdvd
  rw [pow_mul, ← hFq]
  exact FiniteField.pow_card_pow t c

lemma finrank_extension_eq_s {p m k : ℕ} [Fact p.Prime] (hm : 0 < m)
    {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra Fq F]
    (hFq : Fintype.card Fq = p ^ (Nat.gcd m k)) (hF : Fintype.card F = p ^ m) :
    Module.finrank Fq F = m / Nat.gcd m k := by
  set e := Nat.gcd m k
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left k hm
  have h1 := Module.card_eq_pow_finrank (K := Fq) (V := F)
  rw [hFq, hF, ← pow_mul] at h1
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have h2 : m = e * Module.finrank Fq F := Nat.pow_right_injective hp1 h1
  have h3 : m / e = (e * Module.finrank Fq F) / e := congr_arg (· / e) h2
  rw [Nat.mul_div_right _ he_pos] at h3
  exact h3.symm

lemma trace_pow_char_pow {p e k : ℕ} [Fact p.Prime] (hdvd : e ∣ k)
    {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hFq : Fintype.card Fq = p ^ e) (y : F) :
    Algebra.trace Fq F (y ^ (p ^ k)) = Algebra.trace Fq F y := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  apply (algebraMap Fq F).injective
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow Fq F (y ^ (p ^ k))
  have h2 := FiniteField.algebraMap_trace_eq_sum_pow Fq F y
  rw [h1]
  have hsum_pow : ∀ (n : ℕ) (S : Finset ℕ) (g : ℕ → F),
      (∑ i ∈ S, g i) ^ (p ^ n) = ∑ i ∈ S, (g i) ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro S g; simp
    | succ n ih =>
      intro S g
      rw [pow_succ, pow_mul, ih, sum_pow_char p]
      refine Finset.sum_congr rfl (fun i _ => by rw [← pow_mul])
  have hcomm : ∑ i ∈ Finset.range (Module.finrank Fq F), (y ^ (p ^ k)) ^ Nat.card Fq ^ i =
      (∑ i ∈ Finset.range (Module.finrank Fq F), y ^ Nat.card Fq ^ i) ^ (p ^ k) := by
    rw [hsum_pow]
    refine Finset.sum_congr rfl (fun i _ => by rw [pow_right_comm])
  rw [hcomm, ← h2, ← map_pow, fq_pow_pk_eq_self hdvd hFq]

lemma trace_nondegenerate_ext {p : ℕ} [Fact p.Prime]
    {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra Fq F] {w : F} (hw : ∀ z : F, Algebra.trace Fq F (z * w) = 0) : w = 0 := by
  by_contra hne
  have : FiniteDimensional Fq F := Module.Finite.of_finite
  have : Algebra.IsSeparable Fq F := inferInstance
  have htr_ne : Algebra.trace Fq F ≠ 0 := Algebra.trace_ne_zero Fq F
  obtain ⟨u, hu⟩ : ∃ u : F, Algebra.trace Fq F u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply htr_ne
    ext u
    exact hall u
  have h0 := hw (u * w⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one] at h0
  exact hu h0

/-- Fixed field of x ↦ x^(p^k) inside F (of card p^m) is Fq (of card p^(gcd m k)). -/
lemma mem_range_algebraMap_of_pow_pk_eq {p m k : ℕ} [Fact p.Prime] (hm : 0 < m)
    {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra Fq F]
    (hFq : Fintype.card Fq = p ^ (Nat.gcd m k)) (hF : Fintype.card F = p ^ m)
    {z : F} (hz : z ^ (p ^ k) = z) :
    ∃ c : Fq, algebraMap Fq F c = z := by
  set e := Nat.gcd m k
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0]⟩
  · have hz_pk : z ^ (p ^ k - 1) = 1 := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
      have h1 : z * z ^ (p ^ k - 1) = z * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hp1, mul_one]; exact hz
      exact mul_left_cancel₀ hz0 h1
    have hz_pm : z ^ (p ^ m - 1) = 1 := by
      rw [← hF]; exact FiniteField.pow_card_sub_one_eq_one z hz0
    have hord_dvd : orderOf z ∣ p ^ e - 1 := by
      have h1 : orderOf z ∣ p ^ m - 1 := orderOf_dvd_of_pow_eq_one hz_pm
      have h2 : orderOf z ∣ p ^ k - 1 := orderOf_dvd_of_pow_eq_one hz_pk
      have h3 := Nat.dvd_gcd h1 h2
      rwa [Nat.pow_sub_one_gcd_pow_sub_one] at h3
    have hz_pe : z ^ (p ^ e) = z := by
      have h1 : z ^ (p ^ e - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
      have hp1 : 1 ≤ p ^ e := Nat.one_le_pow e p (Fact.out : p.Prime).pos
      calc z ^ (p ^ e) = z ^ (p ^ e - 1 + 1) := by rw [Nat.sub_add_cancel hp1]
        _ = z ^ (p ^ e - 1) * z := by rw [pow_succ]
        _ = z := by rw [h1, one_mul]
    -- The polynomial X^(p^e) - X has at most p^e roots in F, and Fq already gives p^e distinct roots!
    classical
    let P : Polynomial F := Polynomial.X ^ (p ^ e) - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hpe_gt : 1 < p ^ e :=
        one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.gcd_pos_of_pos_left k hm).ne'
      have hc := congr_arg (fun Q : Polynomial F => Q.coeff (p ^ e)) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
        Polynomial.coeff_zero, hpe_gt.ne, ↓reduceIte, sub_zero] at hc
      exact one_ne_zero hc
    have hcard_img : (Finset.univ.image (algebraMap Fq F)).card = p ^ e := by
      rw [Finset.card_image_of_injective _ (algebraMap Fq F).injective, Finset.card_univ, hFq]
    have hsub : Finset.univ.image (algebraMap Fq F) ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
      rw [← hFq, FiniteField.pow_card, sub_self]
    have hcard_roots : P.roots.toFinset.card ≤ p ^ e := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' _
        _ ≤ p ^ e := by
          have hpe_gt : 1 < p ^ e :=
            one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.gcd_pos_of_pos_left k hm).ne'
          have hdeg : P.natDegree ≤ max (Polynomial.X ^ (p ^ e) : Polynomial F).natDegree
              (Polynomial.X : Polynomial F).natDegree := Polynomial.natDegree_sub_le _ _
          simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
          omega
    have heq : Finset.univ.image (algebraMap Fq F) = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp [P, hz_pe]
    rw [← heq] at hz_mem
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hz_mem
    exact ⟨c, hc⟩

/-- Bundled QuadraticForm Fq F for Q_{a,b}(x) = Tr_{F/Fq}(a x^2 + b x^{1+p^k}). -/
noncomputable def quadFormQ {p m k : ℕ} [Fact p.Prime]
    {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hFq : Fintype.card Fq = p ^ (Nat.gcd m k)) (a b : F) : QuadraticForm Fq F where
  toFun := quadFormQFun p k a b
  toFun_smul c x := by
    simp only [quadFormQFun, Algebra.smul_def, mul_pow]
    have hc : (algebraMap Fq F c) ^ (p ^ k) = algebraMap Fq F c := by
      rw [← map_pow, fq_pow_pk_eq_self (Nat.gcd_dvd_right m k) hFq]
    have hpow : (algebraMap Fq F c) ^ (1 + p ^ k) = (algebraMap Fq F c) ^ 2 := by
      rw [pow_add, pow_one, hc, sq]
    rw [hpow]
    have hfact : a * ((algebraMap Fq F c) ^ 2 * x ^ 2) +
        b * ((algebraMap Fq F c) ^ 2 * x ^ (1 + p ^ k)) =
        algebraMap Fq F (c * c) * (a * x ^ 2 + b * x ^ (1 + p ^ k)) := by
      rw [map_mul]; ring
    rw [hfact, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  exists_companion' := by
    have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
    let B : LinearMap.BilinForm Fq F :=
      LinearMap.mk₂ Fq
        (fun x z => Algebra.trace Fq F (2 * a * x * z + b * x * z ^ (p ^ k) + b * x ^ (p ^ k) * z))
        (fun x1 x2 z => by
          rw [add_pow_char_pow x1 x2 p k]
          have : 2 * a * (x1 + x2) * z + b * (x1 + x2) * z ^ (p ^ k) + b * (x1 ^ (p ^ k) + x2 ^ (p ^ k)) * z =
              (2 * a * x1 * z + b * x1 * z ^ (p ^ k) + b * x1 ^ (p ^ k) * z) +
              (2 * a * x2 * z + b * x2 * z ^ (p ^ k) + b * x2 ^ (p ^ k) * z) := by ring
          rw [this, map_add])
        (fun c x z => by
          have hc : (algebraMap Fq F c) ^ (p ^ k) = algebraMap Fq F c := by
            rw [← map_pow, fq_pow_pk_eq_self (Nat.gcd_dvd_right m k) hFq]
          simp only [Algebra.smul_def, mul_pow, hc]
          have : 2 * a * (algebraMap Fq F c * x) * z + b * (algebraMap Fq F c * x) * z ^ (p ^ k) +
              b * (algebraMap Fq F c * x ^ (p ^ k)) * z =
              algebraMap Fq F c * (2 * a * x * z + b * x * z ^ (p ^ k) + b * x ^ (p ^ k) * z) := by ring
          rw [this, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
          simp only [Algebra.algebraMap_self, RingHom.id_apply])
        (fun x z1 z2 => by
          rw [add_pow_char_pow z1 z2 p k]
          have : 2 * a * x * (z1 + z2) + b * x * (z1 ^ (p ^ k) + z2 ^ (p ^ k)) + b * x ^ (p ^ k) * (z1 + z2) =
              (2 * a * x * z1 + b * x * z1 ^ (p ^ k) + b * x ^ (p ^ k) * z1) +
              (2 * a * x * z2 + b * x * z2 ^ (p ^ k) + b * x ^ (p ^ k) * z2) := by ring
          rw [this, map_add])
        (fun c x z => by
          have hc : (algebraMap Fq F c) ^ (p ^ k) = algebraMap Fq F c := by
            rw [← map_pow, fq_pow_pk_eq_self (Nat.gcd_dvd_right m k) hFq]
          simp only [Algebra.smul_def, mul_pow, hc]
          have : 2 * a * x * (algebraMap Fq F c * z) + b * x * (algebraMap Fq F c * z ^ (p ^ k)) +
              b * x ^ (p ^ k) * (algebraMap Fq F c * z) =
              algebraMap Fq F c * (2 * a * x * z + b * x * z ^ (p ^ k) + b * x ^ (p ^ k) * z) := by ring
          rw [this, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
          simp only [Algebra.algebraMap_self, RingHom.id_apply])
    refine ⟨B, fun x z => ?_⟩
    simp only [quadFormQFun, B, LinearMap.mk₂_apply, ← map_add]
    congr 1
    rw [pow_add, pow_one, add_pow_char_pow x z p k]
    ring

/-- Exact kernel characterization of Q_{a,b}: x ∈ quadKernel Q_{a,b} ↔ b^(p^k) x^(p^(2k)) + 2 a^(p^k) x^(p^k) + b x = 0. -/
lemma mem_quadKernel_quadFormQ_iff {p m k : ℕ} [Fact p.Prime]
    {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hFq : Fintype.card Fq = p ^ (Nat.gcd m k)) (a b x : F) :
    x ∈ quadKernel (quadFormQ (m := m) (k := k) hFq a b) ↔
      b ^ (p ^ k) * x ^ (p ^ (2 * k)) + 2 * a ^ (p ^ k) * x ^ (p ^ k) + b * x = 0 := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hdvd : Nat.gcd m k ∣ k := Nat.gcd_dvd_right m k
  have hpol : ∀ z : F,
      quadFormQ (m := m) (k := k) hFq a b (x + z) -
      quadFormQ (m := m) (k := k) hFq a b x -
      quadFormQ (m := m) (k := k) hFq a b z =
      Algebra.trace Fq F (z ^ (p ^ k) *
        (b ^ (p ^ k) * x ^ (p ^ (2 * k)) + 2 * a ^ (p ^ k) * x ^ (p ^ k) + b * x)) := by
    intro z
    have hdiff : quadFormQ (m := m) (k := k) hFq a b (x + z) -
        quadFormQ (m := m) (k := k) hFq a b x -
        quadFormQ (m := m) (k := k) hFq a b z =
        Algebra.trace Fq F (2 * a * x * z) + Algebra.trace Fq F (b * x * z ^ (p ^ k)) +
        Algebra.trace Fq F (b * x ^ (p ^ k) * z) := by
      simp only [quadFormQ, QuadraticMap.coe_mk, quadFormQFun, ← map_sub, ← map_add]
      congr 1
      rw [pow_add, pow_one, add_pow_char_pow x z p k]
      ring
    rw [hdiff]
    rw [← trace_pow_char_pow hdvd hFq (2 * a * x * z),
        ← trace_pow_char_pow hdvd hFq (b * x ^ (p ^ k) * z),
        ← map_add, ← map_add]
    congr 1
    have h2pow : (2 : F) ^ (p ^ k) = 2 := by
      have h2eq : (2 : F) = algebraMap Fq F 2 := (map_ofNat (algebraMap Fq F) 2).symm
      rw [h2eq, ← map_pow, fq_pow_pk_eq_self hdvd hFq]
    have hx2k : (x ^ (p ^ k)) ^ (p ^ k) = x ^ (p ^ (2 * k)) := by
      rw [← pow_mul, ← pow_add, two_mul]
    simp only [mul_pow, h2pow, hx2k]
    ring
  simp only [quadKernel, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, hpol]
  constructor
  · intro hz
    apply trace_nondegenerate_ext (p := p) (Fq := Fq)
    intro u
    -- Since F is a finite field of char p, z ↦ z^(p^k) is surjective!
    have hsurj : Function.Surjective (fun z : F => z ^ (p ^ k)) := by
      have hinj : Function.Injective (fun z : F => z ^ (p ^ k)) := by
        intro z1 z2 heq
        dsimp only at heq
        have hsub : (z1 - z2) ^ (p ^ k) = 0 := by
          have : (z1 - z2) ^ (p ^ k) = z1 ^ (p ^ k) - z2 ^ (p ^ k) := by
            have h1 := add_pow_char_pow (z1 - z2) z2 p k
            rw [sub_add_cancel] at h1
            linear_combination h1.symm
          rw [this, heq, sub_self]
        exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp hsub)
      exact Finite.injective_iff_surjective.mp hinj
    obtain ⟨z, rfl⟩ := hsurj u
    exact hz z
  · intro heq z
    rw [heq, mul_zero, map_zero]

/-- Proof of Lemma 3.2 (claim_4) via Casoratian bound finrank(quadKernel Q_{a,b}) ≤ 2. -/
theorem prove_claim_4 : claim_4 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge Fq F _ _ _ _ _ _ _ _ hFq hF a b hab
  let Q := quadFormQ (m := m) (k := k) hFq a b
  refine ⟨Q, fun _ => rfl, ?_⟩
  have hdimF : Module.finrank Fq F = s := finrank_extension_eq_s hm hFq hF
  -- Show Module.finrank Fq (quadKernel Q) ≤ 2
  have hker_le : Module.finrank Fq (quadKernel Q) ≤ 2 := by
    by_cases hb : b = 0
    · -- b = 0 implies a ≠ 0, so quadKernel Q = ⊥
      have ha : a ≠ 0 := by
        intro ha0; exact hab (Prod.ext ha0 hb)
      have hbot : quadKernel Q = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rw [mem_quadKernel_quadFormQ_iff hFq] at hx
        rw [hb, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero), zero_mul, zero_add,
            zero_mul, add_zero] at hx
        have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_prime hp
        have h1 := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero h2 (pow_ne_zero _ ha))
        exact (pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp h1
      rw [hbot, finrank_bot]
      omega
    · -- b ≠ 0: prove any 3 elements in quadKernel Q are linearly dependent over Fq via Casoratian!
      by_contra hgt
      push Not at hgt
      have h3 : 3 ≤ Module.finrank Fq (quadKernel Q) := hgt
      have : FiniteDimensional Fq (quadKernel Q) := Module.Finite.of_finite
      -- Extract 3 linearly independent vectors in quadKernel Q from a basis
      let bas := Module.finBasis Fq (quadKernel Q)
      let i0 : Fin (Module.finrank Fq (quadKernel Q)) := ⟨0, by omega⟩
      let i1 : Fin (Module.finrank Fq (quadKernel Q)) := ⟨1, by omega⟩
      let i2 : Fin (Module.finrank Fq (quadKernel Q)) := ⟨2, by omega⟩
      let x1 : F := (bas i0).1
      let x2 : F := (bas i1).1
      let x3 : F := (bas i2).1
      have hx1 : b ^ (p ^ k) * x1 ^ (p ^ (2 * k)) + 2 * a ^ (p ^ k) * x1 ^ (p ^ k) + b * x1 = 0 :=
        (mem_quadKernel_quadFormQ_iff hFq a b x1).mp (bas i0).2
      have hx2 : b ^ (p ^ k) * x2 ^ (p ^ (2 * k)) + 2 * a ^ (p ^ k) * x2 ^ (p ^ k) + b * x2 = 0 :=
        (mem_quadKernel_quadFormQ_iff hFq a b x2).mp (bas i1).2
      have hx3 : b ^ (p ^ k) * x3 ^ (p ^ (2 * k)) + 2 * a ^ (p ^ k) * x3 ^ (p ^ k) + b * x3 = 0 :=
        (mem_quadKernel_quadFormQ_iff hFq a b x3).mp (bas i2).2
      have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
      let σ : F → F := fun z => z ^ (p ^ k)
      have hσ_sub : ∀ u v : F, σ (u - v) = σ u - σ v := by
        intro u v
        have h1 := add_pow_char_pow (u - v) v p k
        rw [sub_add_cancel] at h1
        linear_combination h1.symm
      have hσ_mul : ∀ u v : F, σ (u * v) = σ u * σ v := fun u v => mul_pow u v (p ^ k)
      have hσ2 : ∀ z : F, σ (σ z) = z ^ (p ^ (2 * k)) := fun z => by
        simp only [σ, ← pow_mul, ← pow_add, two_mul]
      let W : F → F → F := fun u v => u * σ v - σ u * v
      -- Casoratian identity: b^(p^k) * σ(W u v) = b * W u v for u, v ∈ ker
      have hCas : ∀ u v : F,
          (b ^ (p ^ k) * σ (σ u) + 2 * a ^ (p ^ k) * σ u + b * u = 0) →
          (b ^ (p ^ k) * σ (σ v) + 2 * a ^ (p ^ k) * σ v + b * v = 0) →
          b ^ (p ^ k) * σ (W u v) = b * W u v := by
        intro u v hu hv
        simp only [W, hσ_sub, hσ_mul]
        linear_combination σ u * hv - σ v * hu
      have hx1' : b ^ (p ^ k) * σ (σ x1) + 2 * a ^ (p ^ k) * σ x1 + b * x1 = 0 := by
        rw [hσ2]; exact hx1
      have hx2' : b ^ (p ^ k) * σ (σ x2) + 2 * a ^ (p ^ k) * σ x2 + b * x2 = 0 := by
        rw [hσ2]; exact hx2
      have hx3' : b ^ (p ^ k) * σ (σ x3) + 2 * a ^ (p ^ k) * σ x3 + b * x3 = 0 := by
        rw [hσ2]; exact hx3
      have hW12_ne : W x1 x2 ≠ 0 := by
        intro hW0
        have hx1_ne : x1 ≠ 0 := by
          intro h0
          have hb0 : bas i0 = 0 := Subtype.ext h0
          exact bas.ne_zero i0 hb0
        have hrat : σ (x2 / x1) = x2 / x1 := by
          have h1 : σ (x2 / x1) = σ x2 / σ x1 := div_pow x2 x1 (p ^ k)
          rw [h1, div_eq_div_iff (pow_ne_zero _ hx1_ne) hx1_ne]
          simp only [W] at hW0
          linear_combination hW0
        obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_pk_eq hm hFq hF hrat
        have hdep : bas i1 = c • bas i0 := by
          apply Subtype.ext
          simp only [Submodule.coe_smul, Algebra.smul_def]
          show x2 = algebraMap Fq F c * x1
          rw [hc, div_mul_cancel₀ _ hx1_ne]
        have hi01 : i0 ≠ i1 := by
          intro h; have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
        have hrepr := congr_arg (fun v => bas.repr v i1) hdep
        simp only [Module.Basis.repr_self, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_apply, hi01, ↓reduceIte, mul_zero] at hrepr
        exact one_ne_zero hrepr
      have hbp_ne : b ^ (p ^ k) ≠ 0 := pow_ne_zero _ hb
      have hσW12_ne : σ (W x1 x2) ≠ 0 := pow_ne_zero _ hW12_ne
      -- Ratios c1 = W(x3, x2) / W(x1, x2) and c2 = W(x1, x3) / W(x1, x2) are fixed by σ!
      have hc1_fix : σ (W x3 x2 / W x1 x2) = W x3 x2 / W x1 x2 := by
        rw [show σ (W x3 x2 / W x1 x2) = σ (W x3 x2) / σ (W x1 x2) from div_pow _ _ _,
            div_eq_div_iff hσW12_ne hW12_ne]
        have h1 := hCas x3 x2 hx3' hx2'
        have h2 := hCas x1 x2 hx1' hx2'
        have h3 : b ^ (p ^ k) * (σ (W x3 x2) * W x1 x2 - W x3 x2 * σ (W x1 x2)) = 0 := by
          linear_combination W x1 x2 * h1 - W x3 x2 * h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hbp_ne)
      have hc2_fix : σ (W x1 x3 / W x1 x2) = W x1 x3 / W x1 x2 := by
        rw [show σ (W x1 x3 / W x1 x2) = σ (W x1 x3) / σ (W x1 x2) from div_pow _ _ _,
            div_eq_div_iff hσW12_ne hW12_ne]
        have h1 := hCas x1 x3 hx1' hx3'
        have h2 := hCas x1 x2 hx1' hx2'
        have h3 : b ^ (p ^ k) * (σ (W x1 x3) * W x1 x2 - W x1 x3 * σ (W x1 x2)) = 0 := by
          linear_combination W x1 x2 * h1 - W x1 x3 * h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hbp_ne)
      obtain ⟨c1, hc1⟩ := mem_range_algebraMap_of_pow_pk_eq hm hFq hF hc1_fix
      obtain ⟨c2, hc2⟩ := mem_range_algebraMap_of_pow_pk_eq hm hFq hF hc2_fix
      have hcomb : x3 = algebraMap Fq F c1 * x1 + algebraMap Fq F c2 * x2 := by
        rw [hc1, hc2]
        have hnum : W x3 x2 * x1 + W x1 x3 * x2 = W x1 x2 * x3 := by
          simp only [W]; ring
        field_simp [hW12_ne]
        linear_combination hnum
      have hbas_eq : bas i2 = c1 • bas i0 + c2 • bas i1 := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_smul, Algebra.smul_def]
        exact hcomb
      have hi02 : i0 ≠ i2 := by
        intro h; have := congr_arg Fin.val h; dsimp [i0, i2] at this; omega
      have hi12 : i1 ≠ i2 := by
        intro h; have := congr_arg Fin.val h; dsimp [i1, i2] at this; omega
      -- Contradict linear independence of basis!
      have hrepr := congr_arg (fun v => bas.repr v i2) hbas_eq
      simp only [Module.Basis.repr_self, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, hi02, hi12, ↓reduceIte,
        mul_zero, add_zero] at hrepr
      exact one_ne_zero hrepr
  simp only [quadRank, hdimF]
  omega

/-- Key arithmetic lemma: for odd prime p, odd m, even k, no z ∈ F satisfies z^(p^k - 1) = -1. -/
lemma pow_pk_sub_one_ne_neg_one {p m k : ℕ} [Fact p.Prime]
    (hp : Odd p) (hm : Odd m) (hk : Even k)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hF : Fintype.card F = p ^ m) (z : F) :
    z ^ (p ^ k - 1) ≠ -1 := by
  intro heq
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hk_pos : 0 < p ^ k - 1 := by
      have : 1 < p ^ k := by
        rcases eq_or_ne k 0 with rfl | hkne
        · exfalso
          simp at heq
          have h2 : (2 : F) = 0 := by linear_combination heq
          exact two_ne_zero_of_odd_prime hp h2
        · exact one_lt_pow₀ (Fact.out : p.Prime).one_lt hkne
      omega
    rw [zero_pow hk_pos.ne'] at heq
    exact neg_ne_zero.mpr one_ne_zero heq.symm
  -- Write k = 2 * k'; then 2*(p-1) ∣ p^k - 1 while p^m - 1 = (p-1) * odd!
  obtain ⟨k', rfl⟩ := hk
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  -- Factor p^m - 1 = (p - 1) * u where u = ∑ i < m, p^i is odd
  set u := ∑ i ∈ Finset.range m, p ^ i
  have hu_odd : Odd u := by
    rw [Nat.odd_iff, odd_geom_sum_parity hp]
    exact Nat.odd_iff.mp hm
  have hpm_eq : p ^ m - 1 = (p - 1) * u := by
    have h := geom_sum_mul_add (p - 1) m
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    rw [hp1] at h
    have hge : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have hmul : (∑ i ∈ Finset.range m, p ^ i) * (p - 1) = p ^ m - 1 := by omega
    rw [mul_comm]; exact hmul.symm
  -- Show 2 * (p - 1) ∣ p^(k' + k') - 1
  have hdvd : 2 * (p - 1) ∣ p ^ (k' + k') - 1 := by
    have hdiff : p ^ (k' + k') - 1 = (p ^ k' - 1) * (p ^ k' + 1) := by
      have h1 : 1 ≤ p ^ k' := Nat.one_le_pow k' p hp_pos
      have h2 : (p ^ k' - 1) * (p ^ k' + 1) + 1 = p ^ (k' + k') := by
        zify [h1]
        rw [pow_add]
        ring
      omega
    have h1 : (p - 1) ∣ (p ^ k' - 1) := by
      have h := geom_sum_mul_add (p - 1) k'
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
      rw [hp1] at h
      have hge : 1 ≤ p ^ k' := Nat.one_le_pow k' p hp_pos
      exact ⟨∑ i ∈ Finset.range k', p ^ i, by rw [mul_comm]; omega⟩
    have h2 : 2 ∣ (p ^ k' + 1) := by
      have hodd : Odd (p ^ k') := hp.pow
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t + 1, by omega⟩
    rw [hdiff, mul_comm 2 (p - 1)]
    exact mul_dvd_mul h1 h2
  obtain ⟨v, hv⟩ := hdvd
  -- Raise z^(p^k - 1) = -1 to the odd power u!
  have hzu : (z ^ (p ^ (k' + k') - 1)) ^ u = -1 := by
    rw [heq, hu_odd.neg_one_pow]
  have hzu1 : (z ^ (p ^ (k' + k') - 1)) ^ u = 1 := by
    rw [← pow_mul, hv]
    have hexp : 2 * (p - 1) * v * u = (p ^ m - 1) * (2 * v) := by
      rw [hpm_eq]; ring
    rw [hexp, pow_mul, ← hF, FiniteField.pow_card_sub_one_eq_one z hz0, one_pow]
  have h1m1 : (1 : F) = -1 := hzu1.symm.trans hzu
  have h20 : (2 : F) = 0 := by linear_combination h1m1
  exact two_ne_zero_of_odd_prime hp h20

/-- Scaling a quadratic form by a nonzero scalar preserves its rank. -/
lemma quadRank_smul {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]
    {c : Fq} (hc : c ≠ 0) (Q : QuadraticForm Fq V) :
    quadRank (c • Q) = quadRank Q := by
  have hker : quadKernel (c • Q) = quadKernel Q := by
    ext x
    simp only [quadKernel, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, smul_apply, smul_eq_mul]
    constructor
    · intro h z
      have hz := h z
      have hfact : c * (Q (x + z) - Q x - Q z) = 0 := by linear_combination hz
      exact (mul_eq_zero.mp hfact).resolve_left hc
    · intro h z
      have hz := h z
      linear_combination c * hz
  rw [quadRank, quadRank, hker]

/-- Helper: Lemma 2.2 specialized to any Fq-vector space V of dimension s. -/
lemma sum_quadForm_over_V {p e s : ℕ} [Fact p.Prime] (hp : Odd p)
    {Fq V : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    [AddCommGroup V] [Module Fq V] [Fintype V]
    (hFq : Fintype.card Fq = p ^ e) (hdim : Module.finrank Fq V = s)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (Q : QuadraticForm Fq V) :
    let r := quadRank Q
    let S : ℂ := ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      ∑ x : V, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val
    (Even r →
      S = ((p - 1 : ℕ) : ℂ) * (((p ^ e : ℕ) : ℂ) ^ (s - r / 2)) ∨
      S = -(((p - 1 : ℕ) : ℂ) * (((p ^ e : ℕ) : ℂ) ^ (s - r / 2)))) ∧
    (Odd r → Odd e → S = 0) := by
  have : FiniteDimensional Fq V := Module.Finite.of_finite
  let bas := Module.finBasisOfFinrankEq Fq V hdim
  let eV : V ≃ₗ[Fq] (Fin s → Fq) := bas.equivFun
  let Q' : QuadraticForm Fq (Fin s → Fq) := Q.comp eV.symm.toLinearMap
  have hrank : quadRank Q' = quadRank Q := by
    -- Linear equiv preserves quadKernel dimension
    have hker : (quadKernel Q').map eV.symm.toLinearMap = quadKernel Q := by
      ext v
      simp only [Submodule.mem_map, quadKernel, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearEquiv.coe_coe, Q', QuadraticMap.comp_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩ z
        simpa [map_add] using hw (eV z)
      · intro hv
        refine ⟨eV v, fun z => ?_, eV.symm_apply_apply v⟩
        simpa [map_add] using hv (eV.symm z)
    have hfr : Module.finrank Fq (quadKernel Q') = Module.finrank Fq (quadKernel Q) := by
      rw [← hker]
      exact (LinearEquiv.finrank_map_eq eV.symm (quadKernel Q')).symm
    simp only [quadRank, hdim, Module.finrank_pi, Fintype.card_fin, hfr]
  have hsum : ∀ y : ZMod p,
      ∑ x : V, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val =
      ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q' x)).val := by
    intro y
    refine Fintype.sum_equiv eV.toEquiv _ _ (fun x => ?_)
    simp [Q']
  have hS : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      ∑ x : V, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val =
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q' x)).val :=
    Finset.sum_congr rfl (fun y _ => hsum y)
  dsimp only
  rw [hS, ← hrank]
  -- Wait: claim_2 requires 0 < e, Odd s, 3 ≤ s — but we can call sum_traceChar_quadForm directly!
  -- Actually prove directly from sum_traceChar_quadForm (works for ALL e, s)!
  set r := quadRank Q'
  set ψ : AddChar Fq ℂ := AddChar.traceChar Fq hζ
  set χ : MulChar Fq ℂ := (quadraticChar Fq).ringHomComp (Int.castRingHom ℂ)
  have hdim' : Module.finrank Fq (Fin s → Fq) = s := by simp
  obtain ⟨Δ, hΔ, hquad⟩ := sum_traceChar_quadForm hp hFq hdim' hζ Q'
  have hsum_eq : ∀ y : ZMod p, y ≠ 0 →
      ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q' x)).val =
      ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r := by
    intro y hy
    have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy
    simpa only [ψ, AddChar.traceChar_apply] using hquad (algebraMap (ZMod p) Fq y) hyF
  have hcard_filt : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
    have h1 : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
      ext y; simp [ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcharF : ringChar Fq = p := ringChar_eq_prime
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hχ_ne1 : χ ≠ 1 := by
    intro h
    have hne : quadraticChar Fq ≠ 1 := quadraticChar_ne_one (by rw [hcharF]; exact hp2)
    apply hne
    ext a
    have ha := congr_arg (fun m : MulChar Fq ℂ => m (a : Fq)) h
    simp only [χ, MulChar.ringHomComp_apply, MulChar.one_apply_coe, Int.coe_castRingHom] at ha ⊢
    exact_mod_cast ha
  have hGsq : gaussSum χ ψ ^ 2 = χ (-1) * ((p ^ e : ℕ) : ℂ) := by
    have h1 := gaussSum_sq hχ_ne1 ((quadraticChar_isQuadratic Fq).comp _) (AddChar.isPrimitive_traceChar hζ)
    rw [hFq] at h1; exact h1
  have hχ_pm : ∀ a : Fq, a ≠ 0 → χ a = 1 ∨ χ a = -1 := by
    intro a ha
    have h1 : (quadraticChar Fq a) ^ 2 = 1 := quadraticChar_sq_one ha
    have h2 : (χ a) ^ 2 = 1 := by simp only [χ, MulChar.ringHomComp_apply, ← map_pow, h1, map_one]
    exact sq_eq_one_iff.mp h2
  constructor
  · intro ⟨t, ht⟩
    have hr_le : r ≤ s := by
      simp only [r, quadRank, Module.finrank_pi, Fintype.card_fin]; exact Nat.sub_le s _
    have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q' x)).val =
        ((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (χ (-1) * ((p ^ e : ℕ) : ℂ)) ^ t := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
      rw [hsum_eq y hy0]
      have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy0
      have hχy2 : (χ (algebraMap (ZMod p) Fq y)) ^ r = 1 := by
        rw [ht, ← two_mul, pow_mul]
        rcases hχ_pm _ hyF with h1 | h1 <;> simp [h1]
      rw [hχy2, mul_one, ht, ← two_mul, pow_mul, hGsq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_filt, nsmul_eq_mul, mul_pow]
    have hpow_comb : ((p ^ e : ℕ) : ℂ) ^ (s - r) * ((p ^ e : ℕ) : ℂ) ^ t =
        ((p ^ e : ℕ) : ℂ) ^ (s - r / 2) := by
      rw [← pow_add]; congr 1; omega
    have hsign : χ Δ * (χ (-1)) ^ t = 1 ∨ χ Δ * (χ (-1)) ^ t = -1 := by
      have hm1 : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rcases hχ_pm Δ hΔ with h1 | h1 <;> rcases hχ_pm (-1) hm1 with h2 | h2
      · left; simp [h1, h2]
      · rcases Nat.even_or_odd t with hev | hod
        · left; simp [h1, h2, hev.neg_one_pow]
        · right; simp [h1, h2, hod.neg_one_pow]
      · right; simp [h1, h2]
      · rcases Nat.even_or_odd t with hev | hod
        · right; simp [h1, h2, hev.neg_one_pow]
        · left; simp [h1, h2, hod.neg_one_pow]
    rcases hsign with hs1 | hsm1
    · left
      calc ((p - 1 : ℕ) : ℂ) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (χ (-1) ^ t * ((p ^ e : ℕ) : ℂ) ^ t))
          = ((p - 1 : ℕ) : ℂ) * (χ Δ * χ (-1) ^ t) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * ((p ^ e : ℕ) : ℂ) ^ t) := by ring
        _ = ((p - 1 : ℕ) : ℂ) * ((p ^ e : ℕ) : ℂ) ^ (s - r / 2) := by rw [hs1, hpow_comb, mul_one]
    · right
      calc ((p - 1 : ℕ) : ℂ) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (χ (-1) ^ t * ((p ^ e : ℕ) : ℂ) ^ t))
          = ((p - 1 : ℕ) : ℂ) * (χ Δ * χ (-1) ^ t) * (((p ^ e : ℕ) : ℂ) ^ (s - r) * ((p ^ e : ℕ) : ℂ) ^ t) := by ring
        _ = -(((p - 1 : ℕ) : ℂ) * ((p ^ e : ℕ) : ℂ) ^ (s - r / 2)) := by rw [hsm1, hpow_comb]; ring
  · intro hr_odd he_odd
    have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : Fin s → Fq, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q' x)).val =
        ((quadraticChar (ZMod p) y : ℤ) : ℂ) *
          (((p ^ e : ℕ) : ℂ) ^ (s - r) * χ Δ * (gaussSum χ ψ) ^ r) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
      rw [hsum_eq y hy0]
      have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy0
      have hχyr : (χ (algebraMap (ZMod p) Fq y)) ^ r = χ (algebraMap (ZMod p) Fq y) := by
        obtain ⟨t, ht⟩ := hr_odd
        rw [ht, pow_succ, pow_mul]
        rcases hχ_pm _ hyF with h1 | h1 <;> simp [h1]
      have hχeq : χ (algebraMap (ZMod p) Fq y) = ((quadraticChar (ZMod p) y : ℤ) : ℂ) := by
        simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        congr 1
        by_cases hsq : IsSquare y
        · rw [(quadraticChar_one_iff_isSquare hy0).mpr hsq,
              (quadraticChar_one_iff_isSquare hyF).mpr ((isSquare_algebraMap_iff_of_odd_degree hp he_odd hFq hy0).mpr hsq)]
        · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq,
              quadraticChar_neg_one_iff_not_isSquare.mpr (mt (isSquare_algebraMap_iff_of_odd_degree hp he_odd hFq hy0).mp hsq)]
      rw [hχyr, hχeq]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_char : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ((quadraticChar (ZMod p) y : ℤ) : ℂ) = 0 := by
      have hall : ∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℤ) : ℂ) = 0 := by
        have h1 := MulChar.sum_eq_zero_of_ne_one
          (quadraticChar_ne_one (F := ZMod p) (by rw [ringChar_eq_prime (p := p)]; exact hp2))
        have h2 : (∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℤ) : ℂ)) =
            ((∑ y : ZMod p, quadraticChar (ZMod p) y : ℤ) : ℂ) := by push_cast; rfl
        rw [h2, h1, Int.cast_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hall
      simp only [quadraticChar_zero, Int.cast_zero, zero_add] at hall
      have hfilt : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
        ext y; simp [ne_eq]
      rw [hfilt]; exact hall
    rw [hsum_char, zero_mul]

/-- Proof of Lemma 3.3 (claim_5): values of S(a,b) for k even and e odd. -/
theorem prove_claim_5 : claim_5 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge hk_even he_odd
    Fq F _ _ _ _ _ _ _ _ hFq hF ζ hζ lam hlam a b hab
  classical
  have hdimF : Module.finrank Fq F = s := finrank_extension_eq_s hm hFq hF
  have hlam_ne : lam ≠ 0 := by rintro rfl; exact hlam ⟨0, by simp⟩
  let Q1 := quadFormQ (m := m) (k := k) hFq a b
  let Q2 := quadFormQ (m := m) (k := k) hFq (-a) b
  -- Express sumS in terms of Q1 and lam • Q2 via Algebra.trace_trace
  have hS_split : sumS p k ζ lam a b =
      (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q1 x)).val) +
      (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * (lam • Q2) x)).val) := by
    simp only [sumS, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
      congr 2
      have h1 : algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1)) =
          algebraMap Fq F (algebraMap (ZMod p) Fq y) * (a * x ^ 2 + b * x ^ (1 + p ^ k)) := by
        rw [← IsScalarTower.algebraMap_apply, add_comm (p ^ k) 1]
      rw [h1, ← Algebra.trace_trace (S := Fq), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      rfl
    · refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
      congr 2
      have h1 : algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
            b * algebraMap Fq F lam * x ^ (p ^ k + 1)) =
          algebraMap Fq F (algebraMap (ZMod p) Fq y * lam) * (-a * x ^ 2 + b * x ^ (1 + p ^ k)) := by
        rw [map_mul, ← IsScalarTower.algebraMap_apply, add_comm (p ^ k) 1]; ring
      rw [h1, ← Algebra.trace_trace (S := Fq), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      simp [Q2, quadFormQ, quadFormQFun, mul_assoc]
  -- At least one of Q1, Q2 has rank s!
  have hat_least_one : quadRank Q1 = s ∨ quadRank Q2 = s := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h1_ne, h2_ne⟩ := hboth
    have hker1_pos : 0 < Module.finrank Fq (quadKernel Q1) := by
      simp only [quadRank, hdimF] at h1_ne; omega
    have hker2_pos : 0 < Module.finrank Fq (quadKernel Q2) := by
      simp only [quadRank, hdimF] at h2_ne; omega
    have hb_ne : b ≠ 0 := by
      intro hb0
      have ha_ne : a ≠ 0 := fun ha0 => hab (Prod.ext ha0 hb0)
      have hbot : quadKernel Q1 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rw [mem_quadKernel_quadFormQ_iff hFq] at hx
        rw [hb0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero), zero_mul, zero_add,
            zero_mul, add_zero] at hx
        exact (pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp
          ((mul_eq_zero.mp hx).resolve_left
            (mul_ne_zero (two_ne_zero_of_odd_prime hp) (pow_ne_zero _ ha_ne)))
      rw [hbot, finrank_bot] at hker1_pos
      omega
    -- Pick nonzero x1 ∈ quadKernel Q1 and x2 ∈ quadKernel Q2
    have hne1 : ∃ x1 : F, x1 ∈ quadKernel Q1 ∧ x1 ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : quadKernel Q1 = ⊥ := (Submodule.eq_bot_iff _).mpr hall
      rw [hbot, finrank_bot] at hker1_pos; omega
    have hne2 : ∃ x2 : F, x2 ∈ quadKernel Q2 ∧ x2 ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : quadKernel Q2 = ⊥ := (Submodule.eq_bot_iff _).mpr hall
      rw [hbot, finrank_bot] at hker2_pos; omega
    obtain ⟨x1, hx1_mem, hx1_ne⟩ := hne1
    obtain ⟨x2, hx2_mem, hx2_ne⟩ := hne2
    have hx1 := (mem_quadKernel_quadFormQ_iff hFq a b x1).mp hx1_mem
    have hx2 := (mem_quadKernel_quadFormQ_iff hFq (-a) b x2).mp hx2_mem
    have hneg_a : (-a) ^ (p ^ k) = -(a ^ (p ^ k)) := by
      have hodd : Odd (p ^ k) := hp.pow
      exact hodd.neg_pow a
    rw [hneg_a] at hx2
    -- Combine: hx1 * x2^(p^k) + hx2 * x1^(p^k) = 0
    have hcomb : b ^ (p ^ k) * (x1 ^ (p ^ (2 * k)) * x2 ^ (p ^ k) + x2 ^ (p ^ (2 * k)) * x1 ^ (p ^ k)) +
        b * (x1 * x2 ^ (p ^ k) + x2 * x1 ^ (p ^ k)) = 0 := by
      linear_combination x2 ^ (p ^ k) * hx1 + x1 ^ (p ^ k) * hx2
    -- Notice u = b * (x1 * x2^(p^k) + x2 * x1^(p^k)) = b * x1 * x2 * (x2^(p^k - 1) + x1^(p^k - 1))
    -- and u^(p^k) = b^(p^k) * (x1^(p^k) * x2^(p^(2k)) + x2^(p^k) * x1^(p^(2k)))!
    have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
    let u : F := b * (x1 * x2 ^ (p ^ k) + x2 * x1 ^ (p ^ k))
    have hupk : u ^ (p ^ k) + u = 0 := by
      have h1 : u ^ (p ^ k) = b ^ (p ^ k) * (x1 ^ (p ^ k) * x2 ^ (p ^ (2 * k)) +
          x2 ^ (p ^ k) * x1 ^ (p ^ (2 * k))) := by
        simp only [u, mul_pow, add_pow_char_pow]
        have hx1_2k : (x1 ^ (p ^ k)) ^ (p ^ k) = x1 ^ (p ^ (2 * k)) := by
          rw [← pow_mul, ← pow_add, two_mul]
        have hx2_2k : (x2 ^ (p ^ k)) ^ (p ^ k) = x2 ^ (p ^ (2 * k)) := by
          rw [← pow_mul, ← pow_add, two_mul]
        rw [hx1_2k, hx2_2k]
      rw [h1]
      linear_combination hcomb
    have hm_odd : Odd m := by
      have hm_eq : m = e * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
      rw [hm_eq]; exact he_odd.mul hs_odd
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hsum0 : x1 * x2 ^ (p ^ k) + x2 * x1 ^ (p ^ k) = 0 :=
        (mul_eq_zero.mp hu0).resolve_left hb_ne
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
      have hrat : (x1 / x2) ^ (p ^ k - 1) = -1 := by
        rw [div_pow, div_eq_iff (pow_ne_zero _ hx2_ne)]
        have hmul : x1 * x2 * (x1 ^ (p ^ k - 1) + x2 ^ (p ^ k - 1)) = 0 := by
          have h1 : x1 * x2 * (x1 ^ (p ^ k - 1) + x2 ^ (p ^ k - 1)) =
              x2 * (x1 * x1 ^ (p ^ k - 1)) + x1 * (x2 * x2 ^ (p ^ k - 1)) := by ring
          rw [h1, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hpk1]
          linear_combination hsum0
        have h2 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hx1_ne hx2_ne)
        linear_combination h2
      exact pow_pk_sub_one_ne_neg_one hp hm_odd hk_even hF (x1 / x2) hrat
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    have hu_pow : u ^ (p ^ k - 1) = -1 := by
      have h1 : u * (u ^ (p ^ k - 1) + 1) = 0 := by
        rw [mul_add, ← pow_succ', Nat.sub_add_cancel hpk1, mul_one]; exact hupk
      have h2 := (mul_eq_zero.mp h1).resolve_left hu_ne
      linear_combination h2
    exact pow_pk_sub_one_ne_neg_one hp hm_odd hk_even hF u hu_pow
  -- Now get possible ranks of Q1 and Q2 from claim_4
  have hr1 : quadRank Q1 = s ∨ quadRank Q1 = s - 1 ∨ quadRank Q1 = s - 2 := by
    obtain ⟨Q', hQ', hr'⟩ := prove_claim_4 p m k hp hm hk hs_odd hs_ge Fq F hFq hF a b hab
    have hQeq : Q' = Q1 := by ext x; exact hQ' x
    rwa [← hQeq]
  have hr2 : quadRank Q2 = s ∨ quadRank Q2 = s - 1 ∨ quadRank Q2 = s - 2 := by
    have hab2 : (-a, b) ≠ (0, 0) := by
      intro h
      have h1 : -a = 0 := congr_arg Prod.fst h
      have h2 : b = 0 := congr_arg Prod.snd h
      exact hab (Prod.ext (neg_eq_zero.mp h1) h2)
    obtain ⟨Q', hQ', hr'⟩ := prove_claim_4 p m k hp hm hk hs_odd hs_ge Fq F hFq hF (-a) b hab2
    have hQeq : Q' = Q2 := by ext x; exact hQ' x
    rwa [← hQeq]
  have hpow_eq : ((p ^ e : ℕ) : ℂ) ^ (s - (s - 1) / 2) = ((p ^ ((m + e) / 2) : ℕ) : ℂ) := by
    norm_cast
    rw [← pow_mul]
    congr 1
    have hm_eq : m = e * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
    obtain ⟨t, ht⟩ := hs_odd
    have h1 : s - (s - 1) / 2 = t + 1 := by omega
    have h2 : (m + e) / 2 = e * (t + 1) := by
      rw [hm_eq, ht]
      have : e * (2 * t + 1) + e = 2 * (e * (t + 1)) := by ring
      omega
    rw [h1, h2]
  have hQ_val : ∀ (Q : QuadraticForm Fq F),
      (quadRank Q = s ∨ quadRank Q = s - 1 ∨ quadRank Q = s - 2) →
      (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val) = 0 ∨
      (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val) =
        (((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) ∨
      (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val) =
        -(((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) := by
    intro Q hQ
    have h22 := sum_quadForm_over_V hp hFq hdimF hζ Q
    rcases hQ with h | h | h
    · left; exact h22.2 (h ▸ hs_odd) he_odd
    · have hev : Even (quadRank Q) := by rw [h]; obtain ⟨t, ht⟩ := hs_odd; exact ⟨t, by omega⟩
      rcases h22.1 hev with hp1 | hm1
      · right; left; rw [hp1, h, hpow_eq]; push_cast; rfl
      · right; right; rw [hm1, h, hpow_eq]; push_cast; rfl
    · left
      have hodd2 : Odd (quadRank Q) := by rw [h]; obtain ⟨t, ht⟩ := hs_odd; exact ⟨t - 1, by omega⟩
      exact h22.2 hodd2 he_odd
  have hQ_zero_of_s : ∀ (Q : QuadraticForm Fq F), quadRank Q = s →
      (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val) = 0 := by
    intro Q hQs
    exact (sum_quadForm_over_V hp hFq hdimF hζ Q).2 (hQs ▸ hs_odd) he_odd
  rw [hS_split]
  rcases hat_least_one with h1s | h2s
  · rw [hQ_zero_of_s Q1 h1s, zero_add]
    have hr2' : quadRank (lam • Q2) = s ∨ quadRank (lam • Q2) = s - 1 ∨ quadRank (lam • Q2) = s - 2 := by
      rwa [quadRank_smul hlam_ne]
    exact hQ_val (lam • Q2) hr2'
  · have h2s' : quadRank (lam • Q2) = s := by rwa [quadRank_smul hlam_ne]
    rw [hQ_zero_of_s (lam • Q2) h2s', add_zero]
    exact hQ_val Q1 hr1

/-- Proof of Lemma 3.5 (claim_7): values of T(a,b) for k/e odd. -/
theorem prove_claim_7 : claim_7 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge hke_odd
    Fq F _ _ _ _ _ _ _ _ hFq hF ζ hζ lam hlam a b hab
  classical
  have hdimF : Module.finrank Fq F = s := finrank_extension_eq_s hm hFq hF
  have hlam_ne : lam ≠ 0 := by rintro rfl; exact hlam ⟨0, by simp⟩
  let Q := quadFormQ (m := m) (k := k) hFq a b
  have hrQ : quadRank Q = s ∨ quadRank Q = s - 1 ∨ quadRank Q = s - 2 := by
    obtain ⟨Q', hQ', hr'⟩ := prove_claim_4 p m k hp hm hk hs_odd hs_ge Fq F hFq hF a b hab
    have hQeq : Q' = Q := by ext x; exact hQ' x
    rwa [← hQeq]
  -- Express sumT in terms of Q and (-lam) • Q
  have hT_eq : sumT p k ζ lam a b =
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ((∑ x : F, (AddChar.traceChar Fq hζ) (algebraMap (ZMod p) Fq y * Q x)) +
         (∑ x : F, (AddChar.traceChar Fq hζ) (algebraMap (ZMod p) Fq y * (-lam) * Q x))) := by
    simp only [sumT, AddChar.traceChar_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 2
      have h1 : algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1)) =
          algebraMap Fq F (algebraMap (ZMod p) Fq y) * (a * x ^ 2 + b * x ^ (1 + p ^ k)) := by
        rw [← IsScalarTower.algebraMap_apply, add_comm (p ^ k) 1]
      rw [h1, ← Algebra.trace_trace (S := Fq), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      rfl
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 2
      have h1 : algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 -
            b * algebraMap Fq F lam * x ^ (p ^ k + 1)) =
          algebraMap Fq F (algebraMap (ZMod p) Fq y * (-lam)) * (a * x ^ 2 + b * x ^ (1 + p ^ k)) := by
        rw [map_mul, map_neg, ← IsScalarTower.algebraMap_apply, add_comm (p ^ k) 1]; ring
      rw [h1, ← Algebra.trace_trace (S := Fq), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      rfl
  set ψ : AddChar Fq ℂ := AddChar.traceChar Fq hζ
  set χ : MulChar Fq ℂ := (quadraticChar Fq).ringHomComp (Int.castRingHom ℂ)
  set r := quadRank Q
  obtain ⟨Δ, hΔ, hquad⟩ := sum_traceChar_quadForm hp hFq hdimF hζ Q
  have hcharF : ringChar Fq = p := ringChar_eq_prime
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hχ_ne1 : χ ≠ 1 := by
    intro h
    have hne : quadraticChar Fq ≠ 1 := quadraticChar_ne_one (by rw [hcharF]; exact hp2)
    apply hne
    ext u
    have hu := congr_arg (fun m : MulChar Fq ℂ => m (u : Fq)) h
    simp only [χ, MulChar.ringHomComp_apply, MulChar.one_apply_coe, Int.coe_castRingHom] at hu ⊢
    exact_mod_cast hu
  have hGsq : gaussSum χ ψ ^ 2 = χ (-1) * ((p ^ e : ℕ) : ℂ) := by
    have h1 := gaussSum_sq hχ_ne1 ((quadraticChar_isQuadratic Fq).comp _) (AddChar.isPrimitive_traceChar hζ)
    rw [hFq] at h1; exact h1
  have hχ_pm : ∀ u : Fq, u ≠ 0 → χ u = 1 ∨ χ u = -1 := by
    intro u hu
    have h1 : (quadraticChar Fq u) ^ 2 = 1 := quadraticChar_sq_one hu
    have h2 : (χ u) ^ 2 = 1 := by simp only [χ, MulChar.ringHomComp_apply, ← map_pow, h1, map_one]
    exact sq_eq_one_iff.mp h2
  have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      (∑ x : F, ψ (algebraMap (ZMod p) Fq y * Q x)) +
      (∑ x : F, ψ (algebraMap (ZMod p) Fq y * (-lam) * Q x)) =
      (1 + (χ (-lam)) ^ r) *
        (((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r) := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
    have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hy0
    have hmlam : algebraMap (ZMod p) Fq y * (-lam) ≠ 0 :=
      mul_ne_zero hyF (neg_ne_zero.mpr hlam_ne)
    rw [hquad _ hyF, hquad _ hmlam, map_mul, mul_pow]
    ring
  rw [hT_eq, Finset.sum_congr rfl hterm]
  rcases hrQ with hr_s | hr_s1 | hr_s2
  · -- r = s (odd)
    left
    rcases Nat.even_or_odd e with he_even | he_odd
    · -- e even: -1 is a square in Fq, so -lam is a nonsquare, χ(-lam) = -1, 1 + (-1)^r = 0!
      have hm1_sq : IsSquare (-1 : Fq) := by
        rw [FiniteField.isSquare_neg_one_iff, hFq]
        obtain ⟨t, ht⟩ := he_even
        have hpe : p ^ e = (p ^ t) ^ 2 := by rw [ht, ← two_mul, mul_comm, pow_mul]
        have hodd : Odd (p ^ t) := hp.pow
        obtain ⟨u, hu⟩ := hodd
        have hsq4 : (2 * u + 1) ^ 2 = 4 * (u * u + u) + 1 := by ring
        rw [hpe, hu, hsq4]; omega
      have hmlam_nsq : ¬ IsSquare (-lam) := by
        intro hsq
        apply hlam
        have h1 : lam = (-1 : Fq) * (-lam) := by ring
        rw [h1]
        exact hm1_sq.mul hsq
      have hχmlam : χ (-lam) = -1 := by
        simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        rw [quadraticChar_neg_one_iff_not_isSquare.mpr hmlam_nsq]
        norm_num
      have hodd_r : Odd r := hr_s ▸ hs_odd
      simp [hχmlam, hodd_r.neg_one_pow]
    · -- e odd: sum over y ≠ 0 vanishes by Lemma 2.2 Part 2!
      rw [← Finset.mul_sum]
      have hzero : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r = 0 := by
        have hodd_q : Odd (quadRank Q) := by rw [show quadRank Q = s from hr_s]; exact hs_odd
        have h22 := (sum_quadForm_over_V hp hFq hdimF hζ Q).2 hodd_q he_odd
        have hrew : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r =
            ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
              ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr (Finset.mem_filter.mp hy).2
          simpa only [ψ, AddChar.traceChar_apply] using (hquad _ hyF).symm
        rw [hrew, h22]
      rw [hzero, mul_zero]
  · -- r = s - 1 (even): (χ (-lam))^r = 1, so factor is 2!
    have hev_r : Even r := by rw [hr_s1]; obtain ⟨t, ht⟩ := hs_odd; exact ⟨t, by omega⟩
    have hχmlam_r : (χ (-lam)) ^ r = 1 := by
      obtain ⟨t, ht⟩ := hev_r
      rw [ht, ← two_mul, pow_mul]
      rcases hχ_pm (-lam) (neg_ne_zero.mpr hlam_ne) with h1 | h1 <;> simp [h1]
    simp_rw [hχmlam_r]
    rw [← Finset.mul_sum]
    have hrew : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r =
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr (Finset.mem_filter.mp hy).2
      simpa only [ψ, AddChar.traceChar_apply] using (hquad _ hyF).symm
    rw [hrew]
    have hpow_eq : ((p ^ e : ℕ) : ℂ) ^ (s - (s - 1) / 2) = ((p ^ ((m + e) / 2) : ℕ) : ℂ) := by
      norm_cast
      rw [← pow_mul]
      congr 1
      have hm_eq : m = e * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
      obtain ⟨t, ht⟩ := hs_odd
      have h1 : s - (s - 1) / 2 = t + 1 := by omega
      have h2 : (m + e) / 2 = e * (t + 1) := by
        rw [hm_eq, ht]
        have : e * (2 * t + 1) + e = 2 * (e * (t + 1)) := by ring
        omega
      rw [h1, h2]
    rcases (sum_quadForm_over_V hp hFq hdimF hζ Q).1 hev_r with hp1 | hm1
    · right; left; rw [hp1, show quadRank Q = s - 1 from hr_s1, hpow_eq]; push_cast; ring
    · right; right; rw [hm1, show quadRank Q = s - 1 from hr_s1, hpow_eq]; push_cast; ring
  · -- r = s - 2 (odd): identical to r = s
    left
    have hodd_r : Odd r := by rw [hr_s2]; obtain ⟨t, ht⟩ := hs_odd; exact ⟨t - 1, by omega⟩
    rcases Nat.even_or_odd e with he_even | he_odd
    · have hm1_sq : IsSquare (-1 : Fq) := by
        rw [FiniteField.isSquare_neg_one_iff, hFq]
        obtain ⟨t, ht⟩ := he_even
        have hpe : p ^ e = (p ^ t) ^ 2 := by rw [ht, ← two_mul, mul_comm, pow_mul]
        obtain ⟨u, hu⟩ := hp.pow (n := t)
        have hsq4 : (2 * u + 1) ^ 2 = 4 * (u * u + u) + 1 := by ring
        rw [hpe, hu, hsq4]; omega
      have hmlam_nsq : ¬ IsSquare (-lam) := by
        intro hsq; apply hlam
        have h1 : lam = (-1 : Fq) * (-lam) := by ring
        rw [h1]; exact hm1_sq.mul hsq
      have hχmlam : χ (-lam) = -1 := by
        simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        rw [quadraticChar_neg_one_iff_not_isSquare.mpr hmlam_nsq]
        norm_num
      simp [hχmlam, hodd_r.neg_one_pow]
    · rw [← Finset.mul_sum]
      have hzero : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r = 0 := by
        have h22 := (sum_quadForm_over_V hp hFq hdimF hζ Q).2 hodd_r he_odd
        have hrew : ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            ((p ^ e : ℕ) : ℂ) ^ (s - r) * (χ (algebraMap (ZMod p) Fq y)) ^ r * χ Δ * (gaussSum χ ψ) ^ r =
            ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
              ∑ x : F, ζ ^ (Algebra.trace (ZMod p) Fq (algebraMap (ZMod p) Fq y * Q x)).val := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hyF : algebraMap (ZMod p) Fq y ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr (Finset.mem_filter.mp hy).2
          simpa only [ψ, AddChar.traceChar_apply] using (hquad _ hyF).symm
        rw [hrew, h22]
      rw [hzero, mul_zero]


/-!
## Unified Moment-Method Engine for Theorem 3.4 (claim_6) and Theorem 3.6 (claim_8)
-/

/-- Unified exponential sum covering both S(a,b) (α = -lam, β = lam) and T(a,b) (α = -lam, β = -lam). -/
noncomputable def genSum (p : ℕ) [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (k : ℕ) (ζ : ℂ) (α β : Fq) (a b : F) : ℂ :=
  ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
    ∑ x : F,
      (ζ ^ (Algebra.trace (ZMod p) F (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1)))).val +
       ζ ^ (Algebra.trace (ZMod p) F (algebraMap (ZMod p) F y * (algebraMap Fq F α * a * x ^ 2 +
         algebraMap Fq F β * b * x ^ (p ^ k + 1)))).val)

lemma sumS_eq_genSum {p : ℕ} [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (k : ℕ) (ζ : ℂ) (lam : Fq) (a b : F) :
    sumS p k ζ lam a b = genSum p k ζ (-lam) lam a b := by
  simp only [sumS, genSum]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  congr 1
  congr 2
  congr 1
  simp only [map_neg]
  ring

lemma sumT_eq_genSum {p : ℕ} [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (k : ℕ) (ζ : ℂ) (lam : Fq) (a b : F) :
    sumT p k ζ lam a b = genSum p k ζ (-lam) (-lam) a b := by
  simp only [sumT, genSum]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  congr 1
  congr 2
  congr 1
  simp only [map_neg]
  ring

lemma genSum_zero_zero {p m : ℕ} [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hF : Fintype.card F = p ^ m) (k : ℕ) (ζ : ℂ) (α β : Fq) :
    genSum p k ζ α β (0 : F) (0 : F) = ((2 * (p - 1) * p ^ m : ℕ) : ℂ) := by
  simp only [genSum, zero_mul, mul_zero, add_zero, map_zero, ZMod.val_zero, pow_zero]
  have h1 : ∀ _y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      (∑ _x : F, ((1 : ℂ) + 1)) = ((p ^ m : ℕ) : ℂ) * 2 := by
    intro _y _
    rw [Finset.sum_const, Finset.card_univ, hF, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h1]
  have hcard : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
    have h1' : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
      ext y; simp [ne_eq]
    rw [h1', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  ring

/-- Helper: double orthogonality sum ∑ a b : F, ψ (a * U + b * V) = if U = 0 ∧ V = 0 then (card F)^2 else 0. -/
lemma sum_pair_traceChar {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (U V : F) :
    let ψ : AddChar F ℂ := AddChar.traceChar F hζ
    ∑ a : F, ∑ b : F, ψ (a * U + b * V) =
      if U = 0 ∧ V = 0 then ((Fintype.card F : ℂ) ^ 2) else 0 := by
  intro ψ
  have hprim : ψ.IsPrimitive := AddChar.isPrimitive_traceChar hζ
  have hsplit : ∑ a : F, ∑ b : F, ψ (a * U + b * V) =
      (∑ a : F, ψ (a * U)) * (∑ b : F, ψ (b * V)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => AddChar.map_add_eq_mul ψ (a * U) (b * V))
  rw [hsplit, AddChar.sum_mulShift U hprim, AddChar.sum_mulShift V hprim]
  by_cases hU : U = 0 <;> by_cases hV : V = 0 <;> simp [hU, hV, sq]

/-- Helper: pull one inner sum outside two outer sums cleanly without simp_rw loops. -/
lemma sum_comm_pair {α β γ : Type*} (s1 : Finset α) (s2 : Finset β) (t : Finset γ) (f : α → β → γ → ℂ) :
    ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ t, f a b c = ∑ c ∈ t, ∑ a ∈ s1, ∑ b ∈ s2, f a b c := by
  calc ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ t, f a b c
      = ∑ a ∈ s1, ∑ c ∈ t, ∑ b ∈ s2, f a b c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c ∈ t, ∑ a ∈ s1, ∑ b ∈ s2, f a b c := Finset.sum_comm

/-- Helper: cardinality, 1st moment, and 2nd moment for a 4-valued complex function. -/
lemma moments_of_four_values {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq ℂ]
    (f : α → ℂ) (v0 v1 : ℂ)
    (hpart : ∀ x : α, f x = v0 ∨ f x = v1 ∨ f x = -v1 ∨ f x = 0)
    (hdisj : v0 ≠ v1 ∧ v0 ≠ -v1 ∧ v0 ≠ 0 ∧ v1 ≠ -v1 ∧ v1 ≠ 0 ∧ -v1 ≠ 0)
    (hA0 : (Finset.univ.filter (fun x : α => f x = v0)).card = 1) :
    let A0 := Finset.univ.filter (fun x : α => f x = v0)
    let A1 := Finset.univ.filter (fun x : α => f x = v1)
    let Am1 := Finset.univ.filter (fun x : α => f x = -v1)
    let Az := Finset.univ.filter (fun x : α => f x = 0)
    A0.card + A1.card + Am1.card + Az.card = Fintype.card α ∧
    ∑ x : α, f x = v0 + ((A1.card : ℂ) - (Am1.card : ℂ)) * v1 ∧
    ∑ x : α, (f x) ^ 2 = v0 ^ 2 + ((A1.card : ℂ) + (Am1.card : ℂ)) * v1 ^ 2 := by
  intro A0 A1 Am1 Az
  have hall : (Finset.univ : Finset α) = A0 ∪ A1 ∪ Am1 ∪ Az := by
    ext x
    simp only [A0, A1, Am1, Az, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases hpart x with h | h | h | h <;> tauto
  have hd1 : Disjoint A0 A1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hdisj.1 (h1.symm.trans h2))
  have hd2 : Disjoint (A0 ∪ A1) Am1 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hdisj.2.1 (h1.symm.trans h2)),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hdisj.2.2.2.1 (h1.symm.trans h2))⟩
  have hd3 : Disjoint (A0 ∪ A1 ∪ Am1) Az := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hdisj.2.2.1 (h1.symm.trans h2)),
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hdisj.2.2.2.2.1 (h1.symm.trans h2))⟩,
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hdisj.2.2.2.2.2 (h1.symm.trans h2))⟩
  have hS0 : ∑ x ∈ A0, f x = v0 := by
    rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const,
        show A0.card = 1 from hA0, one_smul]
  have hS1 : ∑ x ∈ A1, f x = (A1.card : ℂ) * v1 := by
    rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, nsmul_eq_mul]
  have hSm1 : ∑ x ∈ Am1, f x = -((Am1.card : ℂ) * v1) := by
    rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, nsmul_eq_mul]
    ring
  have hSz : ∑ x ∈ Az, f x = 0 := by
    rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const_zero]
  have hQ0 : ∑ x ∈ A0, (f x) ^ 2 = v0 ^ 2 := by
    rw [Finset.sum_congr rfl (fun x hx => congr_arg (· ^ 2) (Finset.mem_filter.mp hx).2),
        Finset.sum_const, show A0.card = 1 from hA0, one_smul]
  have hQ1 : ∑ x ∈ A1, (f x) ^ 2 = (A1.card : ℂ) * v1 ^ 2 := by
    rw [Finset.sum_congr rfl (fun x hx => congr_arg (· ^ 2) (Finset.mem_filter.mp hx).2),
        Finset.sum_const, nsmul_eq_mul]
  have hQm1 : ∑ x ∈ Am1, (f x) ^ 2 = (Am1.card : ℂ) * v1 ^ 2 := by
    rw [Finset.sum_congr rfl (fun x hx => congr_arg (· ^ 2) (Finset.mem_filter.mp hx).2),
        Finset.sum_const, nsmul_eq_mul, neg_sq]
  have hQz : ∑ x ∈ Az, (f x) ^ 2 = 0 := by
    rw [Finset.sum_congr rfl (fun x hx => congr_arg (· ^ 2) (Finset.mem_filter.mp hx).2)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.card_univ, hall, Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  · rw [hall, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, hS0, hS1, hSm1, hSz]
    ring
  · rw [hall, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, hQ0, hQ1, hQm1, hQz]
    ring

/-- First moment of genSum: ∑ ab : F × F, genSum p k ζ α β ab.1 ab.2 = 2 * (p - 1) * p^(2*m). -/
lemma sum_genSum_first_moment {p m : ℕ} [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hF : Fintype.card F = p ^ m) (k : ℕ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {α β : Fq} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∑ ab : F × F, genSum p k ζ α β ab.1 ab.2 = ((2 * (p - 1) * p ^ (2 * m) : ℕ) : ℂ) := by
  classical
  set ψ : AddChar F ℂ := AddChar.traceChar F hζ
  have hrew : ∀ a b : F, genSum p k ζ α β a b =
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ∑ x : F,
          (ψ (a * (algebraMap (ZMod p) F y * x ^ 2) + b * (algebraMap (ZMod p) F y * x ^ (p ^ k + 1))) +
           ψ (a * (algebraMap (ZMod p) F y * algebraMap Fq F α * x ^ 2) +
              b * (algebraMap (ZMod p) F y * algebraMap Fq F β * x ^ (p ^ k + 1)))) := by
    intro a b
    simp only [genSum, ψ, AddChar.traceChar_apply]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
    congr 1 <;> (congr 3; ring)
  rw [Fintype.sum_prod_type]
  simp_rw [hrew]
  -- Swap ∑ a, ∑ b inside ∑ y, ∑ x
  calc ∑ a : F, ∑ b : F,
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ∑ x : F,
            (ψ (a * (algebraMap (ZMod p) F y * x ^ 2) + b * (algebraMap (ZMod p) F y * x ^ (p ^ k + 1))) +
             ψ (a * (algebraMap (ZMod p) F y * algebraMap Fq F α * x ^ 2) +
                b * (algebraMap (ZMod p) F y * algebraMap Fq F β * x ^ (p ^ k + 1))))
      = ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ∑ x : F,
            ((∑ a : F, ∑ b : F,
                ψ (a * (algebraMap (ZMod p) F y * x ^ 2) + b * (algebraMap (ZMod p) F y * x ^ (p ^ k + 1)))) +
             (∑ a : F, ∑ b : F,
                ψ (a * (algebraMap (ZMod p) F y * algebraMap Fq F α * x ^ 2) +
                   b * (algebraMap (ZMod p) F y * algebraMap Fq F β * x ^ (p ^ k + 1))))) := by
        rw [sum_comm_pair]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [sum_comm_pair]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp_rw [Finset.sum_add_distrib]
    _ = ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          (2 * ((Fintype.card F : ℂ) ^ 2)) := by
        refine Finset.sum_congr rfl (fun y hy => ?_)
        have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
        have hyF : algebraMap (ZMod p) F y ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr hy0
        have hαF : algebraMap Fq F α ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hα
        have hβF : algebraMap Fq F β ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hβ
        have hinner : ∀ x : F,
            (∑ a : F, ∑ b : F,
              ψ (a * (algebraMap (ZMod p) F y * x ^ 2) + b * (algebraMap (ZMod p) F y * x ^ (p ^ k + 1)))) +
            (∑ a : F, ∑ b : F,
              ψ (a * (algebraMap (ZMod p) F y * algebraMap Fq F α * x ^ 2) +
                 b * (algebraMap (ZMod p) F y * algebraMap Fq F β * x ^ (p ^ k + 1)))) =
            if x = 0 then 2 * ((Fintype.card F : ℂ) ^ 2) else 0 := by
          intro x
          rw [sum_pair_traceChar hζ, sum_pair_traceChar hζ]
          by_cases hx : x = 0
          · simp [hx]; ring
          · have h1 : algebraMap (ZMod p) F y * x ^ 2 ≠ 0 :=
              mul_ne_zero hyF (pow_ne_zero 2 hx)
            have h2 : algebraMap (ZMod p) F y * algebraMap Fq F α * x ^ 2 ≠ 0 :=
              mul_ne_zero (mul_ne_zero hyF hαF) (pow_ne_zero 2 hx)
            simp [hx, h1, h2]
        simp_rw [hinner]
        simp
    _ = ((2 * (p - 1) * p ^ (2 * m) : ℕ) : ℂ) := by
        have hcard : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
          have h1 : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
            ext y; simp [ne_eq]
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        rw [Finset.sum_const, hcard, hF, nsmul_eq_mul]
        push_cast
        rw [← pow_mul, mul_comm m 2]
        ring

/-- Solution count for the system y1 * α1 * x1^2 - y2 * α2 * x2^2 = 0 ∧
    y1 * β1 * x1^(p^k+1) - y2 * β2 * x2^(p^k+1) = 0 on (ZMod p)^* × (ZMod p)^* × F × F. -/
noncomputable def countQuad (p : ℕ) [Fact p.Prime] {Fq : Type*} (F : Type*)
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F]
    (k : ℕ) (α1 β1 α2 β2 : Fq) : ℕ :=
  letI : DecidableEq F := Classical.decEq F
  let Γ := ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)) ×ˢ
           ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)) ×ˢ
           ((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F))
  (Γ.filter (fun t =>
    algebraMap (ZMod p) F t.1 * algebraMap Fq F α1 * t.2.2.1 ^ 2 -
      algebraMap (ZMod p) F t.2.1 * algebraMap Fq F α2 * t.2.2.2 ^ 2 = 0 ∧
    algebraMap (ZMod p) F t.1 * algebraMap Fq F β1 * t.2.2.1 ^ (p ^ k + 1) -
      algebraMap (ZMod p) F t.2.1 * algebraMap Fq F β2 * t.2.2.2 ^ (p ^ k + 1) = 0)).card

/-- Second moment of genSum in terms of the four countQuad counts. -/
lemma sum_genSum_second_moment {p m : ℕ} [Fact p.Prime] {Fq F : Type*}
    [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hF : Fintype.card F = p ^ m) (k : ℕ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (α β : Fq) :
    ∑ ab : F × F, (genSum p k ζ α β ab.1 ab.2) ^ 2 =
      ((p ^ (2 * m) : ℕ) : ℂ) *
        ((countQuad p F k (1 : Fq) (1 : Fq) (1 : Fq) (1 : Fq) : ℂ) +
         (countQuad p F k (1 : Fq) (1 : Fq) α β : ℂ) +
         (countQuad p F k α β (1 : Fq) (1 : Fq) : ℂ) +
         (countQuad p F k α β α β : ℂ)) := by
  classical
  set ψ : AddChar F ℂ := AddChar.traceChar F hζ
  set Zs := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
  -- Helper for one cross-term sum over (a, b)
  have hcross : ∀ (α1 β1 α2 β2 : Fq),
      ∑ a : F, ∑ b : F,
        (∑ y1 ∈ Zs, ∑ x1 : F,
          ψ (algebraMap (ZMod p) F y1 * (algebraMap Fq F α1 * a * x1 ^ 2 +
              algebraMap Fq F β1 * b * x1 ^ (p ^ k + 1)))) *
        (∑ y2 ∈ Zs, ∑ x2 : F,
          ψ (algebraMap (ZMod p) F (-y2) * (algebraMap Fq F α2 * a * x2 ^ 2 +
              algebraMap Fq F β2 * b * x2 ^ (p ^ k + 1)))) =
      ((p ^ (2 * m) : ℕ) : ℂ) * (countQuad p F k α1 β1 α2 β2 : ℂ) := by
    intro α1 β1 α2 β2
    have hprod_expand : ∀ a b : F,
        (∑ y1 ∈ Zs, ∑ x1 : F,
          ψ (algebraMap (ZMod p) F y1 * (algebraMap Fq F α1 * a * x1 ^ 2 +
              algebraMap Fq F β1 * b * x1 ^ (p ^ k + 1)))) *
        (∑ y2 ∈ Zs, ∑ x2 : F,
          ψ (algebraMap (ZMod p) F (-y2) * (algebraMap Fq F α2 * a * x2 ^ 2 +
              algebraMap Fq F β2 * b * x2 ^ (p ^ k + 1)))) =
        ∑ y1 ∈ Zs, ∑ y2 ∈ Zs, ∑ x1 : F, ∑ x2 : F,
          ψ (a * (algebraMap (ZMod p) F y1 * algebraMap Fq F α1 * x1 ^ 2 -
                  algebraMap (ZMod p) F y2 * algebraMap Fq F α2 * x2 ^ 2) +
             b * (algebraMap (ZMod p) F y1 * algebraMap Fq F β1 * x1 ^ (p ^ k + 1) -
                  algebraMap (ZMod p) F y2 * algebraMap Fq F β2 * x2 ^ (p ^ k + 1))) := by
      intro a b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y1 _ => ?_)
      rw [Finset.sum_mul]
      trans ∑ x1 : F, ∑ y2 ∈ Zs,
          ψ (algebraMap (ZMod p) F y1 * (algebraMap Fq F α1 * a * x1 ^ 2 +
              algebraMap Fq F β1 * b * x1 ^ (p ^ k + 1))) *
          ∑ x2 : F,
            ψ (algebraMap (ZMod p) F (-y2) * (algebraMap Fq F α2 * a * x2 ^ 2 +
                algebraMap Fq F β2 * b * x2 ^ (p ^ k + 1)))
      · refine Finset.sum_congr rfl (fun x1 _ => Finset.mul_sum _ _ _)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y2 _ => Finset.sum_congr rfl (fun x1 _ => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x2 _ => ?_)
        rw [← AddChar.map_add_eq_mul]
        congr 1
        rw [map_neg]
        ring
    simp_rw [hprod_expand]
    -- Swap ∑ a, ∑ b inside the 4 sums
    have hswap :
        ∑ a : F, ∑ b : F, ∑ y1 ∈ Zs, ∑ y2 ∈ Zs, ∑ x1 : F, ∑ x2 : F,
          ψ (a * (algebraMap (ZMod p) F y1 * algebraMap Fq F α1 * x1 ^ 2 -
                  algebraMap (ZMod p) F y2 * algebraMap Fq F α2 * x2 ^ 2) +
             b * (algebraMap (ZMod p) F y1 * algebraMap Fq F β1 * x1 ^ (p ^ k + 1) -
                  algebraMap (ZMod p) F y2 * algebraMap Fq F β2 * x2 ^ (p ^ k + 1))) =
        ∑ y1 ∈ Zs, ∑ y2 ∈ Zs, ∑ x1 : F, ∑ x2 : F,
          ∑ a : F, ∑ b : F,
            ψ (a * (algebraMap (ZMod p) F y1 * algebraMap Fq F α1 * x1 ^ 2 -
                    algebraMap (ZMod p) F y2 * algebraMap Fq F α2 * x2 ^ 2) +
               b * (algebraMap (ZMod p) F y1 * algebraMap Fq F β1 * x1 ^ (p ^ k + 1) -
                    algebraMap (ZMod p) F y2 * algebraMap Fq F β2 * x2 ^ (p ^ k + 1))) := by
      rw [sum_comm_pair]; refine Finset.sum_congr rfl (fun y1 _ => ?_)
      rw [sum_comm_pair]; refine Finset.sum_congr rfl (fun y2 _ => ?_)
      rw [sum_comm_pair]; refine Finset.sum_congr rfl (fun x1 _ => ?_)
      exact sum_comm_pair _ _ _ _
    rw [hswap]
    have hpair : ∀ U V : F, ∑ a : F, ∑ b : F, ψ (a * U + b * V) =
        if U = 0 ∧ V = 0 then ((Fintype.card F : ℂ) ^ 2) else 0 :=
      fun U V => sum_pair_traceChar hζ U V
    simp_rw [hpair]
    -- Rewrite nested sum of ite as ((Fintype.card F)^2) * countQuad
    dsimp only [countQuad]
    rw [hF]
    have hpow2 : ((p ^ m : ℕ) : ℂ) ^ 2 = ((p ^ (2 * m) : ℕ) : ℂ) := by
      push_cast; rw [← pow_mul, mul_comm m 2]
    rw [hpow2]
    let Γ := Zs ×ˢ Zs ×ˢ ((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F))
    let P : (ZMod p × ZMod p × F × F) → Prop := fun t =>
      algebraMap (ZMod p) F t.1 * algebraMap Fq F α1 * t.2.2.1 ^ 2 -
        algebraMap (ZMod p) F t.2.1 * algebraMap Fq F α2 * t.2.2.2 ^ 2 = 0 ∧
      algebraMap (ZMod p) F t.1 * algebraMap Fq F β1 * t.2.2.1 ^ (p ^ k + 1) -
        algebraMap (ZMod p) F t.2.1 * algebraMap Fq F β2 * t.2.2.2 ^ (p ^ k + 1) = 0
    have hprod_sum :
        (∑ y1 ∈ Zs, ∑ y2 ∈ Zs, ∑ x1 : F, ∑ x2 : F,
          if P (y1, y2, x1, x2) then ((p ^ (2 * m) : ℕ) : ℂ) else 0) =
        ∑ t ∈ Γ, if P t then ((p ^ (2 * m) : ℕ) : ℂ) else 0 := by
      simp only [Γ, Finset.sum_product]
    rw [hprod_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
  -- Now relate genSum(a, b)^2 to the 4 cross terms by negating y2 in the second factor!
  have hneg_bij : ∀ (g : ZMod p → ℂ),
      ∑ y ∈ Zs, g (-y) = ∑ y ∈ Zs, g y := by
    intro g
    refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Zs, Finset.mem_filter, Finset.mem_univ, true_and, neg_ne_zero] at hy ⊢
      exact hy
    · intro y1 _ y2 _ h; exact neg_inj.mp h
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      simp only [Zs, Finset.mem_filter, Finset.mem_univ, true_and, neg_ne_zero] at hy ⊢
      exact hy
    · intro y _; rfl
  let A : F → F → ℂ := fun a b =>
    ∑ y ∈ Zs, ∑ x : F,
      ψ (algebraMap (ZMod p) F y * (algebraMap Fq F 1 * a * x ^ 2 +
          algebraMap Fq F 1 * b * x ^ (p ^ k + 1)))
  let B : F → F → ℂ := fun a b =>
    ∑ y ∈ Zs, ∑ x : F,
      ψ (algebraMap (ZMod p) F y * (algebraMap Fq F α * a * x ^ 2 +
          algebraMap Fq F β * b * x ^ (p ^ k + 1)))
  let An : F → F → ℂ := fun a b =>
    ∑ y ∈ Zs, ∑ x : F,
      ψ (algebraMap (ZMod p) F (-y) * (algebraMap Fq F 1 * a * x ^ 2 +
          algebraMap Fq F 1 * b * x ^ (p ^ k + 1)))
  let Bn : F → F → ℂ := fun a b =>
    ∑ y ∈ Zs, ∑ x : F,
      ψ (algebraMap (ZMod p) F (-y) * (algebraMap Fq F α * a * x ^ 2 +
          algebraMap Fq F β * b * x ^ (p ^ k + 1)))
  have hgen_eq : ∀ a b : F, genSum p k ζ α β a b = A a b + B a b := by
    intro a b
    simp only [genSum, A, B, Zs, ψ, AddChar.traceChar_apply, map_one, one_mul,
      Finset.sum_add_distrib]
  have hAn : ∀ a b : F, An a b = A a b := fun a b =>
    hneg_bij (fun y => ∑ x : F,
      ψ (algebraMap (ZMod p) F y * (algebraMap Fq F 1 * a * x ^ 2 +
          algebraMap Fq F 1 * b * x ^ (p ^ k + 1))))
  have hBn : ∀ a b : F, Bn a b = B a b := fun a b =>
    hneg_bij (fun y => ∑ x : F,
      ψ (algebraMap (ZMod p) F y * (algebraMap Fq F α * a * x ^ 2 +
          algebraMap Fq F β * b * x ^ (p ^ k + 1))))
  rw [Fintype.sum_prod_type]
  have hsq_eq : ∀ a b : F, (genSum p k ζ α β a b) ^ 2 =
      A a b * An a b + A a b * Bn a b + B a b * An a b + B a b * Bn a b := by
    intro a b
    rw [hgen_eq, hAn, hBn]; ring
  simp_rw [hsq_eq, Finset.sum_add_distrib]
  rw [hcross 1 1 1 1, hcross 1 1 α β, hcross α β 1 1, hcross α β α β]
  ring

/-- Evaluate countQuad when α1 * β2 = -(α2 * β1) and k even, m odd: only x1 = x2 = 0 survives! -/
lemma countQuad_neg_ratio {p m k : ℕ} [Fact p.Prime]
    (hp : Odd p) (hm_odd : Odd m) (hk_even : Even k)
    {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hF : Fintype.card F = p ^ m)
    {α1 β1 α2 β2 : Fq} (hα1 : α1 ≠ 0) (hβ1 : β1 ≠ 0) (hα2 : α2 ≠ 0) (hβ2 : β2 ≠ 0)
    (hratio : α1 * β2 = -(α2 * β1)) :
    countQuad p F k α1 β1 α2 β2 = (p - 1) ^ 2 := by
  classical
  simp only [countQuad]
  set Zs := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
  have hcardZ : Zs.card = p - 1 := by
    have h1 : Zs = Finset.univ.erase 0 := by ext y; simp [Zs, ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hfilt :
      ((Zs ×ˢ Zs ×ˢ ((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F))).filter (fun t =>
        algebraMap (ZMod p) F t.1 * algebraMap Fq F α1 * t.2.2.1 ^ 2 -
          algebraMap (ZMod p) F t.2.1 * algebraMap Fq F α2 * t.2.2.2 ^ 2 = 0 ∧
        algebraMap (ZMod p) F t.1 * algebraMap Fq F β1 * t.2.2.1 ^ (p ^ k + 1) -
          algebraMap (ZMod p) F t.2.1 * algebraMap Fq F β2 * t.2.2.2 ^ (p ^ k + 1) = 0)) =
      Zs ×ˢ Zs ×ˢ ({((0 : F), (0 : F))} : Finset (F × F)) := by
    ext ⟨y1, y2, x1, x2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, heq1, heq2⟩
      refine ⟨hy1, hy2, ?_⟩
      have hy1F : algebraMap (ZMod p) F y1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr (Finset.mem_filter.mp hy1).2
      have hy2F : algebraMap (ZMod p) F y2 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr (Finset.mem_filter.mp hy2).2
      have hα1F : algebraMap Fq F α1 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hα1
      have hβ1F : algebraMap Fq F β1 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hβ1
      have hα2F : algebraMap Fq F α2 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hα2
      have hβ2F : algebraMap Fq F β2 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hβ2
      by_cases hx2 : x2 = 0
      · subst hx2
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at heq1
        have hx1 : x1 ^ 2 = 0 := (mul_eq_zero.mp heq1).resolve_left (mul_ne_zero hy1F hα1F)
        exact ⟨sq_eq_zero_iff.mp hx1, rfl⟩
      · exfalso
        have hx1 : x1 ≠ 0 := by
          rintro rfl
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
            neg_eq_zero] at heq1
          exact mul_ne_zero (mul_ne_zero hy2F hα2F) (pow_ne_zero 2 hx2) heq1
        -- From heq1 and heq2, derive (x1 / x2)^(p^k - 1) = -1!
        have h1 : algebraMap (ZMod p) F y1 * algebraMap Fq F α1 * x1 ^ 2 =
            algebraMap (ZMod p) F y2 * algebraMap Fq F α2 * x2 ^ 2 := sub_eq_zero.mp heq1
        have h2 : algebraMap (ZMod p) F y1 * algebraMap Fq F β1 * x1 ^ (p ^ k + 1) =
            algebraMap (ZMod p) F y2 * algebraMap Fq F β2 * x2 ^ (p ^ k + 1) := sub_eq_zero.mp heq2
        have hratioF : algebraMap Fq F α1 * algebraMap Fq F β2 =
            -(algebraMap Fq F α2 * algebraMap Fq F β1) := by
          rw [← map_mul, ← map_mul, ← map_neg, hratio]
        have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
        have hexp_eq : p ^ k + 1 = 2 + (p ^ k - 1) := by omega
        have hmul_eq : (algebraMap (ZMod p) F y1 * algebraMap (ZMod p) F y2 *
            algebraMap Fq F α2 * algebraMap Fq F β1 * x1 ^ 2 * x2 ^ 2) *
            (x1 ^ (p ^ k - 1) + x2 ^ (p ^ k - 1)) = 0 := by
          have hl : (algebraMap (ZMod p) F y1 * algebraMap Fq F β1 * x1 ^ (p ^ k + 1)) *
              (algebraMap (ZMod p) F y2 * algebraMap Fq F α2 * x2 ^ 2) =
              (algebraMap (ZMod p) F y2 * algebraMap Fq F β2 * x2 ^ (p ^ k + 1)) *
              (algebraMap (ZMod p) F y1 * algebraMap Fq F α1 * x1 ^ 2) := by
            rw [h1, h2]
          rw [hexp_eq, pow_add, pow_add] at hl
          linear_combination hl + algebraMap (ZMod p) F y1 * algebraMap (ZMod p) F y2 *
            x1 ^ 2 * x2 ^ 2 * x2 ^ (p ^ k - 1) * hratioF
        have hcoef_ne : algebraMap (ZMod p) F y1 * algebraMap (ZMod p) F y2 *
            algebraMap Fq F α2 * algebraMap Fq F β1 * x1 ^ 2 * x2 ^ 2 ≠ 0 := by
          repeat apply mul_ne_zero
          all_goals first | exact hy1F | exact hy2F | exact hα2F | exact hβ1F | exact pow_ne_zero 2 hx1 | exact pow_ne_zero 2 hx2
        have hsum0 : x1 ^ (p ^ k - 1) + x2 ^ (p ^ k - 1) = 0 :=
          (mul_eq_zero.mp hmul_eq).resolve_left hcoef_ne
        have hdiv : (x1 / x2) ^ (p ^ k - 1) = -1 := by
          rw [div_pow, div_eq_iff (pow_ne_zero _ hx2)]
          linear_combination hsum0
        exact pow_pk_sub_one_ne_neg_one hp hm_odd hk_even hF (x1 / x2) hdiv
    · rintro ⟨hy1, hy2, rfl, rfl⟩
      refine ⟨⟨hy1, hy2⟩, ?_, ?_⟩
      · simp
      · have hne : p ^ k + 1 ≠ 0 := Nat.succ_ne_zero _
        simp [zero_pow hne]
  rw [hfilt, Finset.card_product, Finset.card_product, Finset.card_singleton, hcardZ]
  ring

/-- Evaluate countQuad when α1 * β2 = α2 * β1 (same ratio): exact quadratic-character formula! -/
lemma countQuad_same_ratio {p m k : ℕ} [Fact p.Prime]
    (hp : Odd p) (hm : 0 < m)
    {Fq F : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hFq : Fintype.card Fq = p ^ (Nat.gcd m k)) (hF : Fintype.card F = p ^ m)
    {α1 β1 α2 β2 : Fq} (hα1 : α1 ≠ 0) (hβ1 : β1 ≠ 0) (hα2 : α2 ≠ 0) (hβ2 : β2 ≠ 0)
    (hratio : α1 * β2 = α2 * β1) :
    (countQuad p F k α1 β1 α2 β2 : ℤ) =
      ((p - 1 : ℕ) : ℤ) ^ 2 +
      ((p ^ m - 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) *
        ∑ u ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          (1 + quadraticChar Fq (algebraMap (ZMod p) Fq u * (α2 / α1))) := by
  classical
  set Zs := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
  set Fs := (Finset.univ : Finset F).filter (· ≠ 0)
  have hcardZ : Zs.card = p - 1 := by
    have h1 : Zs = Finset.univ.erase 0 := by ext y; simp [Zs, ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcardFs : Fs.card = p ^ m - 1 := by
    have h1 : Fs = Finset.univ.erase 0 := by ext x; simp [Fs, ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF]
  have h2Fq : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_prime hp
  -- First, for any c : Fq with c ≠ 0, count of w : Fq with w^2 = c is 1 + quadraticChar Fq c
  have hcard_sq : ∀ c : Fq, c ≠ 0 →
      ((Finset.univ.filter (fun w : Fq => w ^ 2 = c)).card : ℤ) = 1 + quadraticChar Fq c := by
    intro c hc
    by_cases hsq : IsSquare c
    · obtain ⟨r, hr⟩ := hsq
      have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact hc hr
      have hne : r ≠ -r := by
        intro h; have : (2 : Fq) * r = 0 := by linear_combination h
        exact hr_ne ((mul_eq_zero.mp this).resolve_left h2Fq)
      have hfilt : Finset.univ.filter (fun w : Fq => w ^ 2 = c) = {r, -r} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hne, (quadraticChar_one_iff_isSquare hc).mpr ⟨r, hr⟩]
      norm_num
    · have hfilt : Finset.univ.filter (fun w : Fq => w ^ 2 = c) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hw; exact hsq ⟨w, by rw [← sq, hw]⟩
      rw [hfilt, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      norm_num
  -- Split countQuad into x2 = 0 and x2 ≠ 0
  simp only [countQuad]
  set Γ := Zs ×ˢ Zs ×ˢ ((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F))
  let P : (ZMod p × ZMod p × F × F) → Prop := fun t =>
    algebraMap (ZMod p) F t.1 * algebraMap Fq F α1 * t.2.2.1 ^ 2 -
      algebraMap (ZMod p) F t.2.1 * algebraMap Fq F α2 * t.2.2.2 ^ 2 = 0 ∧
    algebraMap (ZMod p) F t.1 * algebraMap Fq F β1 * t.2.2.1 ^ (p ^ k + 1) -
      algebraMap (ZMod p) F t.2.1 * algebraMap Fq F β2 * t.2.2.2 ^ (p ^ k + 1) = 0
  let S := Γ.filter P
  have hsplit_card : S.card = (S.filter (fun t => t.2.2.2 = 0)).card +
      (S.filter (fun t => t.2.2.2 ≠ 0)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun t => t.2.2.2 = 0)).symm
  -- Zero part (x2 = 0 ⇒ x1 = 0): cardinality (p - 1)^2
  have hzero_part : (S.filter (fun t => t.2.2.2 = 0)).card = (p - 1) ^ 2 := by
    have heq : S.filter (fun t => t.2.2.2 = 0) =
        Zs ×ˢ Zs ×ˢ ({((0 : F), (0 : F))} : Finset (F × F)) := by
      ext ⟨y1, y2, x1, x2⟩
      simp only [S, Γ, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hy1, hy2⟩, heq1, _⟩, rfl⟩
        refine ⟨hy1, hy2, ?_, rfl⟩
        have hy1F : algebraMap (ZMod p) F y1 ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr (Finset.mem_filter.mp hy1).2
        have hα1F : algebraMap Fq F α1 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hα1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at heq1
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq1).resolve_left (mul_ne_zero hy1F hα1F))
      · rintro ⟨hy1, hy2, rfl, rfl⟩
        have hne : p ^ k + 1 ≠ 0 := Nat.succ_ne_zero _
        simp [hy1, hy2, zero_pow hne]
    rw [heq, Finset.card_product, Finset.card_product, Finset.card_singleton, hcardZ]; ring
  -- Nonzero part (x2 ≠ 0): clean bijection FROM Tset TO S.filter (x2 ≠ 0)!
  let Tset := (Fs ×ˢ Zs ×ˢ Zs ×ˢ (Finset.univ : Finset Fq)).filter
    (fun q => q.2.2.2 ^ 2 = algebraMap (ZMod p) Fq q.2.2.1 * (α2 / α1))
  have hbij : Tset.card = (S.filter (fun t => t.2.2.2 ≠ 0)).card := by
    refine Finset.card_bij
      (fun q _ => (q.2.1, q.2.1 * q.2.2.1, algebraMap Fq F q.2.2.2 * q.1, q.1)) ?_ ?_ ?_
    · -- Maps into S.filter (x2 ≠ 0)
      rintro ⟨x2, y1, u, w⟩ hq
      simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq
      obtain ⟨⟨hx2, hy1, hu⟩, hw⟩ := hq
      have hx2_ne : x2 ≠ 0 := (Finset.mem_filter.mp hx2).2
      have hy1_ne : y1 ≠ 0 := (Finset.mem_filter.mp hy1).2
      have hu_ne : u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hy2_mem : y1 * u ∈ Zs := by
        simp only [Zs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mul_ne_zero hy1_ne hu_ne
      simp only [S, Γ, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        hy1, hy2_mem, true_and]
      have hα1F : algebraMap Fq F α1 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hα1
      have hwF : (algebraMap Fq F w) ^ 2 * algebraMap Fq F α1 =
          algebraMap (ZMod p) F u * algebraMap Fq F α2 := by
        rw [← map_pow, hw, map_mul, ← IsScalarTower.algebraMap_apply, map_div₀]
        field_simp [hα1F]
      have hratioF : algebraMap Fq F α1 * algebraMap Fq F β2 =
          algebraMap Fq F α2 * algebraMap Fq F β1 := by
        rw [← map_mul, ← map_mul, hratio]
      have hw_pk : (algebraMap Fq F w) ^ (p ^ k) = algebraMap Fq F w := by
        rw [← map_pow, fq_pow_pk_eq_self (Nat.gcd_dvd_right m k) hFq]
      have hw_pk1 : (algebraMap Fq F w) ^ (p ^ k + 1) = (algebraMap Fq F w) ^ 2 := by
        rw [pow_succ, hw_pk, sq]
      refine ⟨⟨?_, ?_⟩, hx2_ne⟩
      · rw [map_mul, mul_pow]
        linear_combination algebraMap (ZMod p) F y1 * x2 ^ 2 * hwF
      · rw [map_mul, mul_pow, hw_pk1]
        have hβ1_eq : (algebraMap Fq F w) ^ 2 * algebraMap Fq F β1 =
            algebraMap (ZMod p) F u * algebraMap Fq F β2 := by
          have h1 : algebraMap Fq F α1 * ((algebraMap Fq F w) ^ 2 * algebraMap Fq F β1 -
              algebraMap (ZMod p) F u * algebraMap Fq F β2) = 0 := by
            linear_combination algebraMap Fq F β1 * hwF - algebraMap (ZMod p) F u * hratioF
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα1F)
        linear_combination algebraMap (ZMod p) F y1 * x2 ^ (p ^ k + 1) * hβ1_eq
    · -- Injective
      rintro ⟨x2, y1, u, w⟩ hq1 ⟨x2', y1', u', w'⟩ hq2 heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hy2eq, hx1eq, rfl⟩ := heq
      simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq1
      have hx2_ne : x2 ≠ 0 := (Finset.mem_filter.mp hq1.1.1).2
      have hy1_ne : y1 ≠ 0 := (Finset.mem_filter.mp hq1.1.2.1).2
      have hu_eq : u = u' := mul_left_cancel₀ hy1_ne hy2eq
      have hw_eq : w = w' := (algebraMap Fq F).injective (mul_right_cancel₀ hx2_ne hx1eq)
      simp [hu_eq, hw_eq]
    · -- Surjective onto S.filter (x2 ≠ 0)
      rintro ⟨y1, y2, x1, x2⟩ ht
      simp only [S, Γ, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ht
      obtain ⟨⟨⟨hy1, hy2⟩, heq1, heq2⟩, hx2_ne⟩ := ht
      have hy1_ne : y1 ≠ 0 := (Finset.mem_filter.mp hy1).2
      have hy2_ne : y2 ≠ 0 := (Finset.mem_filter.mp hy2).2
      have hy1F : algebraMap (ZMod p) F y1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr hy1_ne
      have hy2F : algebraMap (ZMod p) F y2 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod p) F).injective).mpr hy2_ne
      have hα1F : algebraMap Fq F α1 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hα1
      have hβ1F : algebraMap Fq F β1 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hβ1
      have hα2F : algebraMap Fq F α2 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hα2
      have hβ2F : algebraMap Fq F β2 ≠ 0 := (map_ne_zero_iff _ (algebraMap Fq F).injective).mpr hβ2
      have hx1_ne : x1 ≠ 0 := by
        rintro rfl
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
          neg_eq_zero] at heq1
        exact mul_ne_zero (mul_ne_zero hy2F hα2F) (pow_ne_zero 2 hx2_ne) heq1
      -- Derive (x1 / x2)^(p^k) = x1 / x2, hence x1 / x2 = algebraMap Fq F w for some w : Fq!
      have h1 : algebraMap (ZMod p) F y1 * algebraMap Fq F α1 * x1 ^ 2 =
          algebraMap (ZMod p) F y2 * algebraMap Fq F α2 * x2 ^ 2 := sub_eq_zero.mp heq1
      have h2 : algebraMap (ZMod p) F y1 * algebraMap Fq F β1 * x1 ^ (p ^ k + 1) =
          algebraMap (ZMod p) F y2 * algebraMap Fq F β2 * x2 ^ (p ^ k + 1) := sub_eq_zero.mp heq2
      have hratioF : algebraMap Fq F α1 * algebraMap Fq F β2 =
          algebraMap Fq F α2 * algebraMap Fq F β1 := by
        rw [← map_mul, ← map_mul, hratio]
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
      have hexp_eq : p ^ k + 1 = 2 + (p ^ k - 1) := by omega
      have hdiff0 : (algebraMap (ZMod p) F y1 * algebraMap (ZMod p) F y2 *
          algebraMap Fq F α2 * algebraMap Fq F β1 * x1 ^ 2 * x2 ^ 2) *
          (x1 ^ (p ^ k - 1) - x2 ^ (p ^ k - 1)) = 0 := by
        have hl : (algebraMap (ZMod p) F y1 * algebraMap Fq F β1 * x1 ^ (p ^ k + 1)) *
            (algebraMap (ZMod p) F y2 * algebraMap Fq F α2 * x2 ^ 2) =
            (algebraMap (ZMod p) F y2 * algebraMap Fq F β2 * x2 ^ (p ^ k + 1)) *
            (algebraMap (ZMod p) F y1 * algebraMap Fq F α1 * x1 ^ 2) := by
          rw [h1, h2]
        rw [hexp_eq, pow_add, pow_add] at hl
        linear_combination hl + algebraMap (ZMod p) F y1 * algebraMap (ZMod p) F y2 *
          x1 ^ 2 * x2 ^ 2 * x2 ^ (p ^ k - 1) * hratioF
      have hcoef_ne : algebraMap (ZMod p) F y1 * algebraMap (ZMod p) F y2 *
          algebraMap Fq F α2 * algebraMap Fq F β1 * x1 ^ 2 * x2 ^ 2 ≠ 0 := by
        repeat apply mul_ne_zero
        all_goals first | exact hy1F | exact hy2F | exact hα2F | exact hβ1F | exact pow_ne_zero 2 hx1_ne | exact pow_ne_zero 2 hx2_ne
      have hxpow : (x1 / x2) ^ (p ^ k) = x1 / x2 := by
        have hsub : x1 ^ (p ^ k - 1) = x2 ^ (p ^ k - 1) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hcoef_ne)
        have hdiv1 : (x1 / x2) ^ (p ^ k - 1) = 1 := by
          rw [div_pow, hsub, div_self (pow_ne_zero _ hx2_ne)]
        calc (x1 / x2) ^ (p ^ k) = (x1 / x2) ^ (p ^ k - 1 + 1) := by rw [Nat.sub_add_cancel hpk1]
          _ = (x1 / x2) ^ (p ^ k - 1) * (x1 / x2) := by rw [pow_succ]
          _ = x1 / x2 := by rw [hdiv1, one_mul]
      obtain ⟨w, hw⟩ := mem_range_algebraMap_of_pow_pk_eq hm hFq hF hxpow
      refine ⟨(x2, y1, y2 / y1, w), ?_, ?_⟩
      · simp only [Tset, Fs, Zs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
        refine ⟨⟨hx2_ne, hy1_ne, div_ne_zero hy2_ne hy1_ne⟩, ?_⟩
        apply (algebraMap Fq F).injective
        rw [map_pow, hw, map_mul, ← IsScalarTower.algebraMap_apply, map_div₀, map_div₀, div_pow]
        field_simp [hx2_ne, hy1F, hα1F]
        linear_combination h1
      · simp only [mul_div_cancel₀ _ hy1_ne, hw, div_mul_cancel₀ _ hx2_ne]
  -- Evaluate Tset.card cleanly!
  have hTset_card : (Tset.card : ℤ) =
      ((p ^ m - 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) *
        ∑ u ∈ Zs, (1 + quadraticChar Fq (algebraMap (ZMod p) Fq u * (α2 / α1))) := by
    have hcard_nat : Tset.card =
        Fs.card * Zs.card *
          ∑ u ∈ Zs, (Finset.univ.filter (fun w : Fq =>
            w ^ 2 = algebraMap (ZMod p) Fq u * (α2 / α1))).card := by
      have h1 : Tset = Fs ×ˢ Zs ×ˢ
          ((Zs ×ˢ (Finset.univ : Finset Fq)).filter
            (fun uw => uw.2 ^ 2 = algebraMap (ZMod p) Fq uw.1 * (α2 / α1))) := by
        ext ⟨x2, y1, u, w⟩
        simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        tauto
      rw [h1, Finset.card_product, Finset.card_product, ← mul_assoc]
      congr 1
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hcard_nat, hcardFs, hcardZ]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hc_ne : algebraMap (ZMod p) Fq u * (α2 / α1) ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hu0) (div_ne_zero hα2 hα1)
    exact hcard_sq _ hc_ne
  rw [hsplit_card, hzero_part, ← hbij]
  push_cast
  rw [hTset_card]

/-- Sum of quadraticChar Fq over algebraMap of (ZMod p)* vanishes when e is odd. -/
lemma sum_quadraticChar_zmod_odd_e {p e : ℕ} [Fact p.Prime] (hp : Odd p) (he : Odd e)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hFq : Fintype.card Fq = p ^ e) {c : Fq} (_hc : c ≠ 0) :
    ∑ u ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      quadraticChar Fq (algebraMap (ZMod p) Fq u * c) = 0 := by
  have hterm : ∀ u ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      quadraticChar Fq (algebraMap (ZMod p) Fq u * c) =
      quadraticChar Fq c * quadraticChar (ZMod p) u := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have huF : algebraMap (ZMod p) Fq u ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hu0
    rw [map_mul, mul_comm]
    congr 1
    by_cases hsq : IsSquare u
    · rw [(quadraticChar_one_iff_isSquare hu0).mpr hsq,
          (quadraticChar_one_iff_isSquare huF).mpr ((isSquare_algebraMap_iff_of_odd_degree hp he hFq hu0).mpr hsq)]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq,
          quadraticChar_neg_one_iff_not_isSquare.mpr (mt (isSquare_algebraMap_iff_of_odd_degree hp he hFq hu0).mp hsq)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hall : ∑ u : ZMod p, quadraticChar (ZMod p) u = 0 :=
    MulChar.sum_eq_zero_of_ne_one
      (quadraticChar_ne_one (F := ZMod p) (by rw [ringChar_eq_prime (p := p)]; exact hp2))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hall
  simp only [quadraticChar_zero, zero_add] at hall
  have hfilt : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
    ext y; simp [ne_eq]
  rw [hfilt, hall, mul_zero]

/-- Proof of Theorem 3.4 (claim_6): exact value distribution of S(a,b) for k even and e odd. -/
theorem prove_claim_6 : claim_6 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge hk_even he_odd
    Fq F _ _ _ _ _ _ _ _ hFq hF ζ hζ lam hlam
  classical
  have hlam_ne : lam ≠ 0 := by rintro rfl; exact hlam ⟨0, by simp⟩
  have hm_eq : m = e * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
  have hm_odd : Odd m := by rw [hm_eq]; exact he_odd.mul hs_odd
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_ge3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp; omega
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left k hm
  have he_le_m : e ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_right e (by omega)
  have hme_even : Even (m - e) := by
    rw [hm_eq]; obtain ⟨t, ht⟩ := hs_odd
    exact ⟨e * t, by rw [ht, show e * (2 * t + 1) = e * t + e * t + e by ring, Nat.add_sub_cancel]⟩
  have hme_sum_even : Even (m + e) := by
    rw [hm_eq]; obtain ⟨t, ht⟩ := hs_odd
    exact ⟨e * (t + 1), by rw [ht]; ring⟩
  have hhalf_lt : (m + e) / 2 < m := by
    obtain ⟨t, ht⟩ := hs_odd
    have h1 : (m + e) / 2 = e * (t + 1) := by
      rw [hm_eq, ht, show e * (2 * t + 1) + e = 2 * (e * (t + 1)) by ring,
          Nat.mul_div_right _ (by decide)]
    have h2 : t ≥ 1 := by omega
    rw [h1, hm_eq, ht]; nlinarith
  -- Set up the 4 value counts
  set v0 : ℂ := ((2 * (p - 1) * p ^ m : ℕ) : ℂ)
  set v1 : ℂ := (((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ)
  set A0 := Finset.univ.filter (fun ab : F × F => sumS p k ζ lam ab.1 ab.2 = v0)
  set A1 := Finset.univ.filter (fun ab : F × F => sumS p k ζ lam ab.1 ab.2 = v1)
  set Am1 := Finset.univ.filter (fun ab : F × F => sumS p k ζ lam ab.1 ab.2 = -v1)
  set Az := Finset.univ.filter (fun ab : F × F => sumS p k ζ lam ab.1 ab.2 = 0)
  have hv1_pos : (0 : ℝ) < ((p - 1) * p ^ ((m + e) / 2) : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
  have hv1_ne : v1 ≠ 0 := by
    intro h
    have : (((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) = 0 := h
    rw [Nat.cast_eq_zero] at this
    have : 0 < (p - 1) * p ^ ((m + e) / 2) := Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
    omega
  have hv1_lt_v0 : (p - 1) * p ^ ((m + e) / 2) < 2 * (p - 1) * p ^ m := by
    have hpow : p ^ ((m + e) / 2) < p ^ m := Nat.pow_lt_pow_right hp_gt hhalf_lt
    have h1 : (p - 1) * p ^ ((m + e) / 2) < (p - 1) * p ^ m :=
      Nat.mul_lt_mul_of_pos_left hpow (by omega)
    calc (p - 1) * p ^ ((m + e) / 2) < (p - 1) * p ^ m := h1
      _ ≤ 2 * ((p - 1) * p ^ m) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * (p - 1) * p ^ m := by ring
  have hS00 : sumS p k ζ lam (0 : F) (0 : F) = v0 := by
    rw [sumS_eq_genSum, genSum_zero_zero hF]
  have hA0_eq : A0 = {((0 : F), (0 : F))} := by
    ext ⟨a, b⟩
    simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hval
      by_contra hne
      have hab : (a, b) ≠ (0, 0) := fun h => hne ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
      rcases prove_claim_5 p m k hp hm hk hs_odd hs_ge hk_even he_odd Fq F hFq hF ζ hζ lam hlam a b hab with
        h | h | h
      · rw [h] at hval
        have hpos : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
        have : ((2 * (p - 1) * p ^ m : ℕ) : ℂ) = 0 := hval.symm
        rw [Nat.cast_eq_zero] at this; omega
      · rw [h] at hval
        have : (p - 1) * p ^ ((m + e) / 2) = 2 * (p - 1) * p ^ m := Nat.cast_injective hval
        omega
      · rw [h] at hval
        have hsum : (((p - 1) * p ^ ((m + e) / 2) + 2 * (p - 1) * p ^ m : ℕ) : ℂ) = 0 := by
          dsimp only [v0, e] at hval ⊢; push_cast at hval ⊢; linear_combination -hval
        rw [Nat.cast_eq_zero] at hsum
        have : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
        omega
    · rintro ⟨rfl, rfl⟩; exact hS00
  have hA0_card : A0.card = 1 := by rw [hA0_eq, Finset.card_singleton]
  -- Partition of F × F into A0, A1, Am1, Az
  have hpart : ∀ ab : F × F,
      sumS p k ζ lam ab.1 ab.2 = v0 ∨ sumS p k ζ lam ab.1 ab.2 = v1 ∨
      sumS p k ζ lam ab.1 ab.2 = -v1 ∨ sumS p k ζ lam ab.1 ab.2 = 0 := by
    rintro ⟨a, b⟩
    by_cases hab : (a, b) = (0, 0)
    · left; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact hS00
    · rcases prove_claim_5 p m k hp hm hk hs_odd hs_ge hk_even he_odd Fq F hFq hF ζ hζ lam hlam a b hab with
        h | h | h
      · right; right; right; exact h
      · right; left; exact h
      · right; right; left; exact h
  have hv_disj : v0 ≠ v1 ∧ v0 ≠ -v1 ∧ v0 ≠ 0 ∧ v1 ≠ -v1 ∧ v1 ≠ 0 ∧ -v1 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, hv1_ne, neg_ne_zero.mpr hv1_ne⟩
    · intro h; have : 2 * (p - 1) * p ^ m = (p - 1) * p ^ ((m + e) / 2) := Nat.cast_injective h; omega
    · intro h
      have hsum : ((2 * (p - 1) * p ^ m + (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) = 0 := by
        dsimp only [v0, v1] at h; push_cast at h ⊢; linear_combination h
      rw [Nat.cast_eq_zero] at hsum
      have : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
      omega
    · intro h
      have : 2 * (p - 1) * p ^ m = 0 := Nat.cast_injective h
      have : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
      omega
    · intro h; apply hv1_ne; linear_combination h / 2
  have hmoms := moments_of_four_values (fun ab : F × F => sumS p k ζ lam ab.1 ab.2) v0 v1 hpart hv_disj hA0_card
  have hcard_sum : A0.card + A1.card + Am1.card + Az.card = p ^ (2 * m) := by
    have h1 := hmoms.1
    rw [Fintype.card_prod, hF, ← pow_add, ← two_mul] at h1
    exact h1
  have hmom1_lhs : ∑ ab : F × F, sumS p k ζ lam ab.1 ab.2 =
      v0 + ((A1.card : ℂ) - (Am1.card : ℂ)) * v1 := hmoms.2.1
  have hmom2_lhs : ∑ ab : F × F, (sumS p k ζ lam ab.1 ab.2) ^ 2 =
      v0 ^ 2 + ((A1.card : ℂ) + (Am1.card : ℂ)) * v1 ^ 2 := hmoms.2.2
  -- Compute RHS of first and second moments
  have hmom1_rhs : ∑ ab : F × F, sumS p k ζ lam ab.1 ab.2 = ((2 * (p - 1) * p ^ (2 * m) : ℕ) : ℂ) := by
    simp_rw [sumS_eq_genSum]
    exact sum_genSum_first_moment hF k hζ (neg_ne_zero.mpr hlam_ne) hlam_ne
  have hcardZ : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
    have h1 : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by ext y; simp [ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hS1_cnt : countQuad p F k (1 : Fq) (1 : Fq) (1 : Fq) (1 : Fq) = (p - 1) ^ 2 * p ^ m := by
    have hZ := countQuad_same_ratio hp hm hFq hF one_ne_zero one_ne_zero one_ne_zero one_ne_zero (by ring)
    simp only [div_one, Finset.sum_add_distrib, Finset.sum_const, hcardZ, nsmul_eq_mul, mul_one] at hZ
    have h0 := sum_quadraticChar_zmod_odd_e hp he_odd hFq (c := (1 : Fq)) one_ne_zero
    simp only [mul_one] at h0
    rw [h0, add_zero] at hZ
    have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have hpm_cast : ((p ^ m - 1 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hpm1, Nat.cast_one]
    rw [hpm_cast] at hZ
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_pow]
    linear_combination hZ
  have hS4_cnt : countQuad p F k (-lam) lam (-lam) lam = (p - 1) ^ 2 * p ^ m := by
    have hZ := countQuad_same_ratio hp hm hFq hF (neg_ne_zero.mpr hlam_ne) hlam_ne
      (neg_ne_zero.mpr hlam_ne) hlam_ne (by ring)
    rw [div_self (neg_ne_zero.mpr hlam_ne)] at hZ
    simp only [Finset.sum_add_distrib, Finset.sum_const, hcardZ, nsmul_eq_mul, mul_one] at hZ
    have h0 := sum_quadraticChar_zmod_odd_e hp he_odd hFq (c := (1 : Fq)) one_ne_zero
    simp only [mul_one] at h0
    rw [h0, add_zero] at hZ
    have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have hpm_cast : ((p ^ m - 1 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hpm1, Nat.cast_one]
    rw [hpm_cast] at hZ
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_pow]
    linear_combination hZ
  have hS2_cnt : countQuad p F k (1 : Fq) (1 : Fq) (-lam) lam = (p - 1) ^ 2 :=
    countQuad_neg_ratio hp hm_odd hk_even hF one_ne_zero one_ne_zero
      (neg_ne_zero.mpr hlam_ne) hlam_ne (by ring)
  have hS3_cnt : countQuad p F k (-lam) lam (1 : Fq) (1 : Fq) = (p - 1) ^ 2 :=
    countQuad_neg_ratio hp hm_odd hk_even hF (neg_ne_zero.mpr hlam_ne) hlam_ne
      one_ne_zero one_ne_zero (by ring)
  have hmom2_rhs : ∑ ab : F × F, (sumS p k ζ lam ab.1 ab.2) ^ 2 =
      ((p ^ (2 * m) : ℕ) : ℂ) * (2 * ((p - 1 : ℕ) : ℂ) ^ 2 * (((p ^ m : ℕ) : ℂ) + 1)) := by
    simp_rw [sumS_eq_genSum]
    rw [sum_genSum_second_moment hF k hζ (-lam) lam, hS1_cnt, hS2_cnt, hS3_cnt, hS4_cnt]
    push_cast; ring
  -- Solve linear system for A1.card and Am1.card in ℤ!
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
  have hexp_diff : m = (m + e) / 2 + (m - e) / 2 := by
    obtain ⟨t, ht⟩ := hme_sum_even; obtain ⟨u, hu⟩ := hme_even; omega
  have hexp_sum : 2 * m = (m + e) + (m - e) := by omega
  have hexp_sq : (m + e) / 2 * 2 = m + e := by obtain ⟨t, ht⟩ := hme_sum_even; omega
  have hdiff_eq : (A1.card : ℤ) - (Am1.card : ℤ) =
      2 * ((p ^ ((m - e) / 2) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) := by
    have hC : (((A1.card : ℤ) - (Am1.card : ℤ) : ℤ) : ℂ) * v1 =
        ((2 * ((p ^ ((m - e) / 2) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) : ℤ) : ℂ) * v1 := by
      have heq1 : v0 + ((A1.card : ℂ) - (Am1.card : ℂ)) * v1 = ((2 * (p - 1) * p ^ (2 * m) : ℕ) : ℂ) :=
        hmom1_lhs.symm.trans hmom1_rhs
      have hpow1 : (p : ℂ) ^ (2 * m) = (p : ℂ) ^ m * (p : ℂ) ^ m := by rw [two_mul, pow_add]
      have hpow2 : (p : ℂ) ^ m = (p : ℂ) ^ ((m + e) / 2) * (p : ℂ) ^ ((m - e) / 2) := by
        rw [← pow_add, ← hexp_diff]
      have hcast_pm1 : ((p ^ m - 1 : ℕ) : ℂ) = (p : ℂ) ^ m - 1 := by
        rw [Nat.cast_sub hpm1, Nat.cast_pow, Nat.cast_one]
      dsimp only [v0, v1] at heq1 ⊢
      push_cast at heq1 ⊢
      rw [hcast_pm1]
      linear_combination heq1 - 2 * ((p - 1 : ℕ) : ℂ) * hpow1 +
        2 * ((p - 1 : ℕ) : ℂ) * ((p : ℂ) ^ m - 1) * hpow2
    exact Int.cast_injective (mul_right_cancel₀ hv1_ne hC)
  have hsum_eq : (A1.card : ℤ) + (Am1.card : ℤ) =
      2 * ((p ^ (m - e) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) := by
    have hC : (((A1.card : ℤ) + (Am1.card : ℤ) : ℤ) : ℂ) * v1 ^ 2 =
        ((2 * ((p ^ (m - e) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) : ℤ) : ℂ) * v1 ^ 2 := by
      have heq2 : v0 ^ 2 + ((A1.card : ℂ) + (Am1.card : ℂ)) * v1 ^ 2 =
          ((p ^ (2 * m) : ℕ) : ℂ) * (2 * ((p - 1 : ℕ) : ℂ) ^ 2 * (((p ^ m : ℕ) : ℂ) + 1)) :=
        hmom2_lhs.symm.trans hmom2_rhs
      have hpow1 : (p : ℂ) ^ (2 * m) = ((p : ℂ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
      have hpow2 : (p : ℂ) ^ (2 * m) = ((p : ℂ) ^ ((m + e) / 2)) ^ 2 * (p : ℂ) ^ (m - e) := by
        rw [← pow_mul, hexp_sq, ← pow_add, ← hexp_sum]
      have hcast_pm1 : ((p ^ m - 1 : ℕ) : ℂ) = (p : ℂ) ^ m - 1 := by
        rw [Nat.cast_sub hpm1, Nat.cast_pow, Nat.cast_one]
      dsimp only [v0, v1] at heq2 ⊢
      push_cast at heq2 ⊢
      rw [hcast_pm1]
      linear_combination heq2 - 4 * ((p - 1 : ℕ) : ℂ) ^ 2 * hpow1 +
        2 * ((p - 1 : ℕ) : ℂ) ^ 2 * ((p : ℂ) ^ m - 1) * hpow2
    exact Int.cast_injective (mul_right_cancel₀ (pow_ne_zero 2 hv1_ne) hC)
  have hA1_card : A1.card = (p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_add]
    have h2 : (2 : ℤ) * (A1.card : ℤ) =
        2 * ((((p ^ (m - e) : ℕ) : ℤ) + ((p ^ ((m - e) / 2) : ℕ) : ℤ)) * ((p ^ m - 1 : ℕ) : ℤ)) := by
      linear_combination hsum_eq + hdiff_eq
    linarith
  have hAm1_card : Am1.card = (p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) := by
    have hle : p ^ ((m - e) / 2) ≤ p ^ (m - e) :=
      Nat.pow_le_pow_right hp_pos (Nat.div_le_self _ _)
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_sub hle]
    have h2 : (2 : ℤ) * (Am1.card : ℤ) =
        2 * ((((p ^ (m - e) : ℕ) : ℤ) - ((p ^ ((m - e) / 2) : ℕ) : ℤ)) * ((p ^ m - 1 : ℕ) : ℤ)) := by
      linear_combination hsum_eq - hdiff_eq
    linarith
  have hAz_card : Az.card = (p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1) := by
    have h2le : 2 * p ^ (m - e) ≤ p ^ m := by
      have hpe : 3 ≤ p ^ e := by
        calc 3 ≤ p := hp_ge3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp_pos he_pos
      have hm_split : p ^ m = p ^ e * p ^ (m - e) := by
        rw [← pow_add, Nat.add_sub_of_le he_le_m]
      rw [hm_split]; nlinarith
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h2le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hcs : (A0.card : ℤ) + A1.card + Am1.card + Az.card = (p ^ (2 * m) : ℕ) := by exact_mod_cast hcard_sum
    have hpm2 : ((p ^ (2 * m) : ℕ) : ℤ) - 1 = (((p ^ m : ℕ) : ℤ) + 1) * ((p ^ m - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpm1, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, two_mul, pow_add]; ring
    rw [hA0_card, Nat.cast_one] at hcs
    linear_combination hcs - hsum_eq + hpm2
  exact ⟨hA0_card, hA1_card, hAm1_card, hAz_card⟩

/-- Proof of Theorem 3.6 (claim_8): exact value distribution of T(a,b) for k/e odd. -/
theorem prove_claim_8 : claim_8 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge hke_odd
    Fq F _ _ _ _ _ _ _ _ hFq hF ζ hζ lam hlam
  classical
  have hlam_ne : lam ≠ 0 := by rintro rfl; exact hlam ⟨0, by simp⟩
  have hm_eq : m = e * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_ge3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp; omega
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left k hm
  have he_le_m : e ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_right e (by omega)
  have hme_even : Even (m - e) := by
    rw [hm_eq]; obtain ⟨t, ht⟩ := hs_odd
    exact ⟨e * t, by rw [ht, show e * (2 * t + 1) = e * t + e * t + e by ring, Nat.add_sub_cancel]⟩
  have hme_sum_even : Even (m + e) := by
    rw [hm_eq]; obtain ⟨t, ht⟩ := hs_odd; exact ⟨e * (t + 1), by rw [ht]; ring⟩
  have hhalf_lt : (m + e) / 2 < m := by
    obtain ⟨t, ht⟩ := hs_odd
    have h1 : (m + e) / 2 = e * (t + 1) := by
      rw [hm_eq, ht, show e * (2 * t + 1) + e = 2 * (e * (t + 1)) by ring,
          Nat.mul_div_right _ (by decide)]
    have h2 : t ≥ 1 := by omega
    rw [h1, hm_eq, ht]; nlinarith
  set v0 : ℂ := ((2 * (p - 1) * p ^ m : ℕ) : ℂ)
  set v1 : ℂ := ((2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ)
  set A0 := Finset.univ.filter (fun ab : F × F => sumT p k ζ lam ab.1 ab.2 = v0)
  set A1 := Finset.univ.filter (fun ab : F × F => sumT p k ζ lam ab.1 ab.2 = v1)
  set Am1 := Finset.univ.filter (fun ab : F × F => sumT p k ζ lam ab.1 ab.2 = -v1)
  set Az := Finset.univ.filter (fun ab : F × F => sumT p k ζ lam ab.1 ab.2 = 0)
  have hv1_ne : v1 ≠ 0 := by
    intro h
    have : 2 * (p - 1) * p ^ ((m + e) / 2) = 0 := Nat.cast_injective h
    have : 0 < 2 * (p - 1) * p ^ ((m + e) / 2) := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
    omega
  have hv1_lt_v0 : 2 * (p - 1) * p ^ ((m + e) / 2) < 2 * (p - 1) * p ^ m := by
    have hpow : p ^ ((m + e) / 2) < p ^ m := Nat.pow_lt_pow_right hp_gt hhalf_lt
    exact Nat.mul_lt_mul_of_pos_left hpow (by omega)
  have hT00 : sumT p k ζ lam (0 : F) (0 : F) = v0 := by
    rw [sumT_eq_genSum, genSum_zero_zero hF]
  have hA0_eq : A0 = {((0 : F), (0 : F))} := by
    ext ⟨a, b⟩
    simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hval
      by_contra hne
      have hab : (a, b) ≠ (0, 0) := fun h => hne ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
      rcases prove_claim_7 p m k hp hm hk hs_odd hs_ge hke_odd Fq F hFq hF ζ hζ lam hlam a b hab with
        h | h | h
      · rw [h] at hval
        have hpos : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
        have : 2 * (p - 1) * p ^ m = 0 := Nat.cast_injective hval.symm
        omega
      · rw [h] at hval
        have : 2 * (p - 1) * p ^ ((m + e) / 2) = 2 * (p - 1) * p ^ m := Nat.cast_injective hval
        omega
      · rw [h] at hval
        have hsum : ((2 * (p - 1) * p ^ ((m + e) / 2) + 2 * (p - 1) * p ^ m : ℕ) : ℂ) = 0 := by
          dsimp only [v0, e] at hval ⊢; push_cast at hval ⊢; linear_combination -hval
        rw [Nat.cast_eq_zero] at hsum
        have : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
        omega
    · rintro ⟨rfl, rfl⟩; exact hT00
  have hA0_card : A0.card = 1 := by rw [hA0_eq, Finset.card_singleton]
  have hpart : ∀ ab : F × F,
      sumT p k ζ lam ab.1 ab.2 = v0 ∨ sumT p k ζ lam ab.1 ab.2 = v1 ∨
      sumT p k ζ lam ab.1 ab.2 = -v1 ∨ sumT p k ζ lam ab.1 ab.2 = 0 := by
    rintro ⟨a, b⟩
    by_cases hab : (a, b) = (0, 0)
    · left; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact hT00
    · rcases prove_claim_7 p m k hp hm hk hs_odd hs_ge hke_odd Fq F hFq hF ζ hζ lam hlam a b hab with
        h | h | h
      · right; right; right; exact h
      · right; left; exact h
      · right; right; left; exact h
  have hv_disj : v0 ≠ v1 ∧ v0 ≠ -v1 ∧ v0 ≠ 0 ∧ v1 ≠ -v1 ∧ v1 ≠ 0 ∧ -v1 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, hv1_ne, neg_ne_zero.mpr hv1_ne⟩
    · intro h; have : 2 * (p - 1) * p ^ m = 2 * (p - 1) * p ^ ((m + e) / 2) := Nat.cast_injective h; omega
    · intro h
      have hsum : ((2 * (p - 1) * p ^ m + 2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) = 0 := by
        dsimp only [v0, v1] at h; push_cast at h ⊢; linear_combination h
      rw [Nat.cast_eq_zero] at hsum
      have : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
      omega
    · intro h
      have : 2 * (p - 1) * p ^ m = 0 := Nat.cast_injective h
      have : 0 < 2 * (p - 1) * p ^ m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp_pos)
      omega
    · intro h; apply hv1_ne; linear_combination h / 2
  have hmoms := moments_of_four_values (fun ab : F × F => sumT p k ζ lam ab.1 ab.2) v0 v1 hpart hv_disj hA0_card
  have hcard_sum : A0.card + A1.card + Am1.card + Az.card = p ^ (2 * m) := by
    have h1 := hmoms.1
    rw [Fintype.card_prod, hF, ← pow_add, ← two_mul] at h1
    exact h1
  have hmom1_lhs : ∑ ab : F × F, sumT p k ζ lam ab.1 ab.2 =
      v0 + ((A1.card : ℂ) - (Am1.card : ℂ)) * v1 := hmoms.2.1
  have hmom2_lhs : ∑ ab : F × F, (sumT p k ζ lam ab.1 ab.2) ^ 2 =
      v0 ^ 2 + ((A1.card : ℂ) + (Am1.card : ℂ)) * v1 ^ 2 := hmoms.2.2
  have hmom1_rhs : ∑ ab : F × F, sumT p k ζ lam ab.1 ab.2 = ((2 * (p - 1) * p ^ (2 * m) : ℕ) : ℂ) := by
    simp_rw [sumT_eq_genSum]
    exact sum_genSum_first_moment hF k hζ (neg_ne_zero.mpr hlam_ne) (neg_ne_zero.mpr hlam_ne)
  -- Sum of #T1 + #T2 + #T3 + #T4 = 4 * (p - 1)^2 * p^m for BOTH even and odd e!
  have hcardZ : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
    have h1 : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by ext y; simp [ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hT_tot : (countQuad p F k (1 : Fq) (1 : Fq) (1 : Fq) (1 : Fq) : ℤ) +
      (countQuad p F k (1 : Fq) (1 : Fq) (-lam) (-lam) : ℤ) +
      (countQuad p F k (-lam) (-lam) (1 : Fq) (1 : Fq) : ℤ) +
      (countQuad p F k (-lam) (-lam) (-lam) (-lam) : ℤ) =
      4 * ((p - 1 : ℕ) : ℤ) ^ 2 * ((p ^ m : ℕ) : ℤ) := by
    have hmlam_ne : -lam ≠ 0 := neg_ne_zero.mpr hlam_ne
    have hT1 := countQuad_same_ratio hp hm hFq hF one_ne_zero one_ne_zero one_ne_zero one_ne_zero (by ring)
    have hT2 := countQuad_same_ratio hp hm hFq hF one_ne_zero one_ne_zero hmlam_ne hmlam_ne (by ring)
    have hT3 := countQuad_same_ratio hp hm hFq hF hmlam_ne hmlam_ne one_ne_zero one_ne_zero (by ring)
    have hT4 := countQuad_same_ratio hp hm hFq hF hmlam_ne hmlam_ne hmlam_ne hmlam_ne (by ring)
    rw [div_one] at hT1 hT2
    rw [div_self hmlam_ne] at hT4
    rw [hT1, hT2, hT3, hT4]
    have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have hpm_cast : ((p ^ m - 1 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hpm1, Nat.cast_one]
    rcases Nat.even_or_odd e with he_even | he_odd
    · -- Even e: every u ∈ (ZMod p)* is a square in Fq, -1 is a square in Fq, so -lam is nonsquare!
      have hm1_sq : IsSquare (-1 : Fq) := by
        rw [FiniteField.isSquare_neg_one_iff, hFq]
        obtain ⟨t, ht⟩ := he_even
        have hpe : p ^ e = (p ^ t) ^ 2 := by rw [ht, ← two_mul, mul_comm, pow_mul]
        obtain ⟨u, hu⟩ := hp.pow (n := t)
        have hsq4 : (2 * u + 1) ^ 2 = 4 * (u * u + u) + 1 := by ring
        rw [hpe, hu, hsq4]; omega
      have hmlam_nsq : ¬ IsSquare (-lam) := by
        intro hsq; apply hlam
        have h1 : lam = (-1 : Fq) * (-lam) := by ring
        rw [h1]; exact hm1_sq.mul hsq
      have hχmlam : quadraticChar Fq (-lam) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hmlam_nsq
      have hχinv : quadraticChar Fq (1 / (-lam)) = -1 := by
        have h1 : quadraticChar Fq (1 / (-lam)) * quadraticChar Fq (-lam) = 1 := by
          rw [← map_mul, one_div_mul_cancel hmlam_ne, map_one]
        rw [hχmlam] at h1; linarith
      have hsum_eval : ∀ c : Fq,
          ∑ u ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            (1 + quadraticChar Fq (algebraMap (ZMod p) Fq u * c)) =
          ((p - 1 : ℕ) : ℤ) * (1 + quadraticChar Fq c) := by
        intro c
        have ht : ∀ u ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            1 + quadraticChar Fq (algebraMap (ZMod p) Fq u * c) = 1 + quadraticChar Fq c := by
          intro u hu
          have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
          have huF : algebraMap (ZMod p) Fq u ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hu0
          have hu_sq : IsSquare (algebraMap (ZMod p) Fq u) :=
            isSquare_algebraMap_of_even_degree hp he_even hFq hu0
          rw [map_mul, (quadraticChar_one_iff_isSquare huF).mpr hu_sq, one_mul]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, hcardZ, nsmul_eq_mul]
      rw [hsum_eval 1, hsum_eval (-lam), hsum_eval (1 / -lam), map_one, hχmlam, hχinv, hpm_cast]
      ring
    · -- Odd e: each quadraticChar sum vanishes!
      have hsum_eval : ∀ c : Fq, c ≠ 0 →
          ∑ u ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            (1 + quadraticChar Fq (algebraMap (ZMod p) Fq u * c)) = ((p - 1 : ℕ) : ℤ) := by
        intro c hc
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardZ, nsmul_eq_mul, mul_one,
            sum_quadraticChar_zmod_odd_e hp he_odd hFq hc, add_zero]
      rw [hsum_eval 1 one_ne_zero, hsum_eval (-lam) hmlam_ne,
          hsum_eval (1 / -lam) (div_ne_zero one_ne_zero hmlam_ne), hpm_cast]
      ring
  have hmom2_rhs : ∑ ab : F × F, (sumT p k ζ lam ab.1 ab.2) ^ 2 =
      ((p ^ (2 * m) : ℕ) : ℂ) * (4 * ((p - 1 : ℕ) : ℂ) ^ 2 * ((p ^ m : ℕ) : ℂ)) := by
    simp_rw [sumT_eq_genSum]
    rw [sum_genSum_second_moment hF k hζ (-lam) (-lam)]
    congr 1
    exact_mod_cast hT_tot
  -- Solve linear system for A1.card and Am1.card in ℤ!
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
  have hexp_diff : m = (m + e) / 2 + (m - e) / 2 := by
    obtain ⟨t, ht⟩ := hme_sum_even; obtain ⟨u, hu⟩ := hme_even; omega
  have hexp_sum : 2 * m = (m + e) + (m - e) := by omega
  have hexp_sq : (m + e) / 2 * 2 = m + e := by obtain ⟨t, ht⟩ := hme_sum_even; omega
  have hdiff_eq : (A1.card : ℤ) - (Am1.card : ℤ) =
      ((p ^ ((m - e) / 2) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) := by
    have hC : (((A1.card : ℤ) - (Am1.card : ℤ) : ℤ) : ℂ) * v1 =
        ((((p ^ ((m - e) / 2) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) : ℤ) : ℂ) * v1 := by
      have heq1 : v0 + ((A1.card : ℂ) - (Am1.card : ℂ)) * v1 = ((2 * (p - 1) * p ^ (2 * m) : ℕ) : ℂ) :=
        hmom1_lhs.symm.trans hmom1_rhs
      have hpow1 : (p : ℂ) ^ (2 * m) = (p : ℂ) ^ m * (p : ℂ) ^ m := by rw [two_mul, pow_add]
      have hpow2 : (p : ℂ) ^ m = (p : ℂ) ^ ((m + e) / 2) * (p : ℂ) ^ ((m - e) / 2) := by
        rw [← pow_add, ← hexp_diff]
      have hcast_pm1 : ((p ^ m - 1 : ℕ) : ℂ) = (p : ℂ) ^ m - 1 := by
        rw [Nat.cast_sub hpm1, Nat.cast_pow, Nat.cast_one]
      dsimp only [v0, v1] at heq1 ⊢
      push_cast at heq1 ⊢
      rw [hcast_pm1]
      linear_combination heq1 - 2 * ((p - 1 : ℕ) : ℂ) * hpow1 +
        2 * ((p - 1 : ℕ) : ℂ) * ((p : ℂ) ^ m - 1) * hpow2
    exact Int.cast_injective (mul_right_cancel₀ hv1_ne hC)
  have hsum_eq : (A1.card : ℤ) + (Am1.card : ℤ) =
      ((p ^ (m - e) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) := by
    have hC : (((A1.card : ℤ) + (Am1.card : ℤ) : ℤ) : ℂ) * v1 ^ 2 =
        ((((p ^ (m - e) : ℕ) : ℤ) * ((p ^ m - 1 : ℕ) : ℤ) : ℤ) : ℂ) * v1 ^ 2 := by
      have heq2 : v0 ^ 2 + ((A1.card : ℂ) + (Am1.card : ℂ)) * v1 ^ 2 =
          ((p ^ (2 * m) : ℕ) : ℂ) * (4 * ((p - 1 : ℕ) : ℂ) ^ 2 * ((p ^ m : ℕ) : ℂ)) :=
        hmom2_lhs.symm.trans hmom2_rhs
      have hpow1 : (p : ℂ) ^ (2 * m) = ((p : ℂ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
      have hpow2 : (p : ℂ) ^ (2 * m) = ((p : ℂ) ^ ((m + e) / 2)) ^ 2 * (p : ℂ) ^ (m - e) := by
        rw [← pow_mul, hexp_sq, ← pow_add, ← hexp_sum]
      have hcast_pm1 : ((p ^ m - 1 : ℕ) : ℂ) = (p : ℂ) ^ m - 1 := by
        rw [Nat.cast_sub hpm1, Nat.cast_pow, Nat.cast_one]
      dsimp only [v0, v1] at heq2 ⊢
      push_cast at heq2 ⊢
      rw [hcast_pm1]
      linear_combination heq2 - 4 * ((p - 1 : ℕ) : ℂ) ^ 2 * hpow1 +
        4 * ((p - 1 : ℕ) : ℂ) ^ 2 * ((p : ℂ) ^ m - 1) * hpow2
    exact Int.cast_injective (mul_right_cancel₀ (pow_ne_zero 2 hv1_ne) hC)
  have hA1_card : A1.card = ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2 := by
    have h2 : 2 * A1.card = (p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add]
      linear_combination hsum_eq + hdiff_eq
    omega
  have hAm1_card : Am1.card = ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2 := by
    have hle : p ^ ((m - e) / 2) ≤ p ^ (m - e) :=
      Nat.pow_le_pow_right hp_pos (Nat.div_le_self _ _)
    have h2 : 2 * Am1.card = (p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hle]
      linear_combination hsum_eq - hdiff_eq
    omega
  have hAz_card : Az.card = (p ^ m - p ^ (m - e) + 1) * (p ^ m - 1) := by
    have hle : p ^ (m - e) ≤ p ^ m := Nat.pow_le_pow_right hp_pos (Nat.sub_le m e)
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    have hcs : (A0.card : ℤ) + A1.card + Am1.card + Az.card = (p ^ (2 * m) : ℕ) := by exact_mod_cast hcard_sum
    have hpm2 : ((p ^ (2 * m) : ℕ) : ℤ) - 1 = (((p ^ m : ℕ) : ℤ) + 1) * ((p ^ m - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpm1, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, two_mul, pow_add]; ring
    rw [hA0_card, Nat.cast_one] at hcs
    linear_combination hcs - hsum_eq + hpm2
  exact ⟨hA0_card, hA1_card, hAm1_card, hAz_card⟩


/-!
## Section 3 Main Coding Theorems (Claims 9, 13) and Weight-Enumerator Examples (Claims 10-12, 14-16)
-/

/-- Helper: cyclic shift closure of codeC. -/
lemma codeC_isCyclic {p m k : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 0 < m)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hF : Fintype.card F = p ^ m) {pi : F} (hpi : IsPrimitiveRoot pi (p ^ m - 1)) :
    IsCyclicCode (codeC (p := p) m k pi) := by
  intro c hc
  obtain ⟨⟨a, b⟩, rfl⟩ := hc
  have hpi_ne : pi ≠ 0 := by
    rintro rfl
    have hpos : 0 < p ^ m - 1 := by
      have : 1 < p ^ m := one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'
      omega
    have h1 := hpi.pow_eq_one
    rw [zero_pow hpos.ne'] at h1
    exact zero_ne_one h1
  set n := p ^ m - 1
  set u := (p ^ k + 1) / 2
  refine ⟨⟨a * (-pi)⁻¹, b * (pi ^ u)⁻¹⟩, ?_⟩
  ext i
  simp only [codewordCLinearMap, LinearMap.coe_mk, AddHom.coe_mk, codewordC, cyclicShift]
  congr 1
  change a * (-pi)⁻¹ * (-pi) ^ i.1 + b * (pi ^ u)⁻¹ * pi ^ (u * i.1) =
    a * (-pi) ^ ((i.1 + n - 1) % n) + b * pi ^ (u * ((i.1 + n - 1) % n))
  have hn_pos : 0 < n := by
    have : 1 < p ^ m := one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'
    omega
  have hn_even : Even n := by
    obtain ⟨t, ht⟩ := hp.pow (n := m)
    exact ⟨t, by omega⟩
  have hneg_pi_pow : (-pi) ^ n = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow, hn_even.neg_one_pow, one_mul, hpi.pow_eq_one]
  have hpi_u_pow : (pi ^ u) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hpi.pow_eq_one, one_pow]
  by_cases hi0 : i.1 = 0
  · have hidx : (i.1 + n - 1) % n = n - 1 := by
      rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hidx, hi0]
    have h1 : (-pi)⁻¹ * (-pi) ^ 0 = (-pi) ^ (n - 1) := by
      rw [pow_zero, mul_one]
      have hmul : (-pi) * (-pi) ^ (n - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hn_pos]; exact hneg_pi_pow
      exact inv_eq_of_mul_eq_one_right hmul
    have h2 : (pi ^ u)⁻¹ * pi ^ (u * 0) = pi ^ (u * (n - 1)) := by
      rw [mul_zero, pow_zero, mul_one, pow_mul]
      have hmul : (pi ^ u) * (pi ^ u) ^ (n - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hn_pos]; exact hpi_u_pow
      exact inv_eq_of_mul_eq_one_right hmul
    rw [mul_assoc, h1, mul_assoc, h2]
  · have hi_ge : 1 ≤ i.1 := by omega
    have hi_lt : i.1 < n := i.2
    have hidx : (i.1 + n - 1) % n = i.1 - 1 := by
      have h1 : i.1 + n - 1 = (i.1 - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hidx]
    have h1 : (-pi)⁻¹ * (-pi) ^ i.1 = (-pi) ^ (i.1 - 1) := by
      have hsplit : (-pi) ^ i.1 = (-pi) * (-pi) ^ (i.1 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi_ge]
      rw [hsplit, inv_mul_cancel_left₀ (neg_ne_zero.mpr hpi_ne)]
    have h2 : (pi ^ u)⁻¹ * pi ^ (u * i.1) = pi ^ (u * (i.1 - 1)) := by
      rw [pow_mul, pow_mul]
      have hsplit : (pi ^ u) ^ i.1 = (pi ^ u) * (pi ^ u) ^ (i.1 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi_ge]
      rw [hsplit, inv_mul_cancel_left₀ (pow_ne_zero u hpi_ne)]
    rw [mul_assoc, h1, mul_assoc, h2]

/-- Construct the subfield Fq = {x : F | x^(p^e) = x} of cardinality p^e inside F (card p^m)
    together with a nonsquare lam : Fq whose image in F is also a nonsquare (when s = m/e is odd). -/
lemma exists_subfield_and_nonsquare {p m k : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 0 < m)
    {e s : ℕ} (he : e = Nat.gcd m k) (hs : s = m / e) (hs_odd : Odd s)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hF : Fintype.card F = p ^ m) {pi : F} (hpi : IsPrimitiveRoot pi (p ^ m - 1)) :
    ∃ (Fq : IntermediateField (ZMod p) F) (_ : Fintype Fq) (lam : Fq),
      Fintype.card Fq = p ^ e ∧ ¬ IsSquare lam ∧ ¬ IsSquare (algebraMap Fq F lam) := by
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have he_pos : 0 < e := by rw [he]; exact Nat.gcd_pos_of_pos_left k hm
  have he_dvd_m : e ∣ m := by rw [he]; exact Nat.gcd_dvd_left m k
  have hm_eq : m = e * s := by rw [hs]; exact (Nat.mul_div_cancel' he_dvd_m).symm
  have hpe_odd : Odd (p ^ e) := hp.pow
  let Fq : IntermediateField (ZMod p) F :=
    { carrier := {x : F | x ^ (p ^ e) = x}
      mul_mem' := fun {x y} hx hy => by dsimp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_pow, hx, hy]
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [add_pow_char_pow, hx, hy]
      zero_mem' := by simp [zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
      inv_mem' := fun {x} hx => by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        rw [inv_pow, hx]
      algebraMap_mem' := fun a => by
        dsimp only [Set.mem_ofPred_eq]
        rw [← map_pow]
        congr 1
        have h1 : a ^ (Fintype.card (ZMod p) ^ e) = a := FiniteField.pow_card_pow e a
        rwa [ZMod.card] at h1 }
  let : Fintype Fq := Fintype.ofFinite Fq
  -- Step 1: Fq has cardinality p^e!
  -- Lower bound: 0 and pi^(j * step) for j < p^e - 1 are p^e distinct elements in Fq.
  set step : ℕ := ∑ i ∈ Finset.range s, (p ^ e) ^ i
  have hstep_mul : (p ^ e - 1) * step = p ^ m - 1 := by
    have h := geom_sum_mul_add (p ^ e - 1) s
    have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pos
    have h2 : p ^ e - 1 + 1 = p ^ e := Nat.sub_add_cancel h1
    rw [h2, ← pow_mul, ← hm_eq] at h
    have hge : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have h3 : (∑ i ∈ Finset.range s, (p ^ e) ^ i) * (p ^ e - 1) = p ^ m - 1 := by omega
    rw [mul_comm]; exact h3
  have hpi_ne : pi ≠ 0 := by
    rintro rfl
    have hpos : 0 < p ^ m - 1 := by have : 1 < p ^ m := one_lt_pow₀ hp_gt hm.ne'; omega
    have h1 := hpi.pow_eq_one
    rw [zero_pow hpos.ne'] at h1
    exact zero_ne_one h1
  have hstep_pos : 0 < step := by
    have hpos : 0 < p ^ m - 1 := by have : 1 < p ^ m := one_lt_pow₀ hp_gt hm.ne'; omega
    by_contra h0
    have hs0 : step = 0 := by omega
    rw [hs0, mul_zero] at hstep_mul
    omega
  have hmem_pow : ∀ j : ℕ, pi ^ (j * step) ∈ Fq := by
    intro j
    change (pi ^ (j * step)) ^ (p ^ e) = pi ^ (j * step)
    have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pos
    have h1 : (pi ^ (j * step)) ^ (p ^ e - 1) = 1 := by
      rw [← pow_mul]
      have hexp : j * step * (p ^ e - 1) = (p ^ m - 1) * j := by rw [← hstep_mul]; ring
      rw [hexp, pow_mul, hpi.pow_eq_one, one_pow]
    calc (pi ^ (j * step)) ^ (p ^ e) = (pi ^ (j * step)) ^ (p ^ e - 1 + 1) := by rw [Nat.sub_add_cancel hpe1]
      _ = (pi ^ (j * step)) ^ (p ^ e - 1) * pi ^ (j * step) := by rw [pow_succ]
      _ = pi ^ (j * step) := by rw [h1, one_mul]
  -- Card ≤ p^e since every element of Fq is a root of X^(p^e) - X
  let P : Polynomial F := Polynomial.X ^ (p ^ e) - Polynomial.X
  have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp_gt he_pos.ne'
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congr_arg (fun Q : Polynomial F => Q.coeff (p ^ e)) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
      Polynomial.coeff_zero, hpe_gt.ne, ↓reduceIte, sub_zero] at hc
    exact one_ne_zero hc
  have hcard_le : Fintype.card Fq ≤ p ^ e := by
    have hinj : Function.Injective (fun x : Fq => (x : F)) := Subtype.val_injective
    have hsub : Finset.univ.image (fun x : Fq => (x : F)) ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hx : (x : F) ^ (p ^ e) = (x : F) := x.2
      rw [hx, sub_self]
    calc Fintype.card Fq = (Finset.univ.image (fun x : Fq => (x : F))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ ≤ p ^ e := by
            have hdeg : P.natDegree ≤ max (Polynomial.X ^ (p ^ e) : Polynomial F).natDegree
                (Polynomial.X : Polynomial F).natDegree := Polynomial.natDegree_sub_le _ _
            simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
            omega
  -- Card ≥ p^e via injection Fin (p^e) → Fq (0 ↦ 0, j+1 ↦ pi^(j * step))
  have hcard_ge : p ^ e ≤ Fintype.card Fq := by
    let f : Fin (p ^ e) → Fq := fun j =>
      if h : j.1 = 0 then 0 else ⟨pi ^ ((j.1 - 1) * step), hmem_pow (j.1 - 1)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · exfalso
        have hval := congr_arg Subtype.val hij
        simp only [f, hi, hj, ↓reduceDIte, ZeroMemClass.coe_zero] at hval
        exact pow_ne_zero _ hpi_ne hval.symm
      · exfalso
        have hval := congr_arg Subtype.val hij
        simp only [f, hi, hj, ↓reduceDIte, ZeroMemClass.coe_zero] at hval
        exact pow_ne_zero _ hpi_ne hval
      · have hval := congr_arg Subtype.val hij
        simp only [f, hi, hj, ↓reduceDIte] at hval
        have hlt1 : (i.1 - 1) * step < p ^ m - 1 := by
          rw [← hstep_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
        have hlt2 : (j.1 - 1) * step < p ^ m - 1 := by
          rw [← hstep_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
        have heq_exp : (i.1 - 1) * step = (j.1 - 1) * step :=
          hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt1))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt2)) hval
        have hsub : i.1 - 1 = j.1 - 1 := Nat.eq_of_mul_eq_mul_right hstep_pos heq_exp
        exact Fin.ext (by omega)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  have hFq_card : Fintype.card Fq = p ^ e := le_antisymm hcard_le hcard_ge
  -- Take lam = ⟨pi ^ step, hmem_pow 1⟩
  let lam : Fq := ⟨pi ^ step, by simpa using hmem_pow 1⟩
  have hlamF_ne : (lam : F) ≠ 0 := pow_ne_zero step hpi_ne
  have hlam_ne : lam ≠ 0 := fun h => hlamF_ne (congr_arg Subtype.val h)
  -- Show lam is nonsquare in F (hence also nonsquare in Fq!)
  have hcharF : ringChar F = p := ringChar_eq_prime
  have hp2 : p ≠ 2 := odd_prime_ne_two hp
  have hlamF_nsq : ¬ IsSquare (algebraMap Fq F lam) := by
    intro hsq
    have hval : algebraMap Fq F lam = pi ^ step := rfl
    rw [hval, FiniteField.isSquare_iff (by rw [hcharF]; exact hp2) hlamF_ne, hF] at hsq
    have hdiv : p ^ m / 2 = (p ^ m - 1) / 2 := by
      obtain ⟨t, ht⟩ := hp.pow (n := m); omega
    rw [hdiv, ← pow_mul] at hsq
    -- Since step is odd, step * ((p^m - 1) / 2) is NOT a multiple of (p^m - 1)!
    have hstep_odd : Odd step := by
      rw [Nat.odd_iff, odd_geom_sum_parity hpe_odd]
      exact Nat.odd_iff.mp hs_odd
    have hdvd : (p ^ m - 1) ∣ step * ((p ^ m - 1) / 2) := hpi.dvd_of_pow_eq_one _ hsq
    obtain ⟨t, ht⟩ := hp.pow (n := m)
    have hhalf : (p ^ m - 1) / 2 = t := by omega
    have hpm1 : p ^ m - 1 = 2 * t := by omega
    have ht_pos : 0 < t := by
      have : 1 < p ^ m := one_lt_pow₀ hp_gt hm.ne'
      omega
    rw [hhalf, hpm1] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hmul : step * t = (2 * q) * t := by rw [hq]; ring
    have hstep_even : step = 2 * q := Nat.eq_of_mul_eq_mul_right ht_pos hmul
    obtain ⟨r, hr⟩ := hstep_odd
    omega
  have hlam_nsq : ¬ IsSquare lam := by
    intro ⟨u, hu⟩
    exact hlamF_nsq ⟨algebraMap Fq F u, by rw [← map_mul, ← hu]⟩
  exact ⟨Fq, inferInstance, lam, hFq_card, hlam_nsq, hlamF_nsq⟩

/-- Fundamental weight-to-exponential-sum identity (Section 3, lines 298-334):
    2 * p * hammingNorm (codewordC m k pi a b) = 2 * (p - 1) * p^m - S(a,b) [or T(a,b)]. -/
lemma two_p_mul_hammingNorm_codewordC {p m k : ℕ} [Fact p.Prime]
    (hp : Odd p) (hm : 0 < m) (hk : 0 < k)
    (hs_odd : Odd (m / Nat.gcd m k)) (hs_ge : 3 ≤ m / Nat.gcd m k)
    {Fq F : Type} [Field Fq] [Fintype Fq] [Field F] [Fintype F]
    [Algebra (ZMod p) Fq] [Algebra (ZMod p) F] [Algebra Fq F] [IsScalarTower (ZMod p) Fq F]
    (hFq : Fintype.card Fq = p ^ (Nat.gcd m k)) (hF : Fintype.card F = p ^ m)
    {pi : F} (hpi : IsPrimitiveRoot pi (p ^ m - 1))
    {lam : Fq} (hlam : ¬ IsSquare lam) (hlamF : ¬ IsSquare (algebraMap Fq F lam))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a b : F) :
    (2 * p : ℂ) * (hammingNorm (codewordC (p := p) m k pi a b) : ℂ) =
      ((2 * (p - 1) * p ^ m : ℕ) : ℂ) -
        if Even (k / Nat.gcd m k) then sumS p k ζ lam a b else sumT p k ζ lam a b := by
  classical
  set n := p ^ m - 1
  set u := (p ^ k + 1) / 2
  set ψ0 : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ.pow_eq_one
  have hprim0 : ψ0.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  set ψ : AddChar F ℂ := AddChar.traceChar F hζ
  set Zs := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
  have hcardZ : Zs.card = p - 1 := by
    have h1 : Zs = Finset.univ.erase 0 := by ext y; simp [Zs, ne_eq]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  -- Step 1: p * hammingNorm c = (p - 1) * n - ∑ y ≠ 0, ∑ t : Fin n, ψ (y * (a*(-pi)^t + b*pi^(u*t)))
  have hstep1 : (p : ℂ) * (hammingNorm (codewordC (p := p) m k pi a b) : ℂ) =
      ((p - 1 : ℕ) : ℂ) * (n : ℂ) -
        ∑ y ∈ Zs, ∑ t : Fin n,
          ψ (algebraMap (ZMod p) F y * (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ)))) := by
    have hpt : ∀ t : Fin n,
        (if codewordC (p := p) m k pi a b t ≠ 0 then (p : ℂ) else 0) =
        ((p - 1 : ℕ) : ℂ) - ∑ y ∈ Zs,
          ψ (algebraMap (ZMod p) F y * (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ)))) := by
      intro t
      have horth := AddChar.sum_mulShift (codewordC (p := p) m k pi a b t) hprim0
      rw [ZMod.card] at horth
      have hsplit : ∑ y : ZMod p, ψ0 (y * codewordC (p := p) m k pi a b t) =
          1 + ∑ y ∈ Zs, ψ0 (y * codewordC (p := p) m k pi a b t) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        have h0 : ψ0 (0 * codewordC (p := p) m k pi a b t) = 1 := by simp [AddChar.map_zero_eq_one]
        have hfilt : Zs = Finset.univ.erase 0 := by ext y; simp [Zs, ne_eq]
        rw [h0, hfilt]
      have hmatch : ∀ y : ZMod p, ψ0 (y * codewordC (p := p) m k pi a b t) =
          ψ (algebraMap (ZMod p) F y * (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ)))) := by
        intro y
        change ζ ^ (y * codewordC (p := p) m k pi a b t).val =
          ζ ^ (Algebra.trace (ZMod p) F (algebraMap (ZMod p) F y *
            (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ))))).val
        congr 2
        rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
        rfl
      rw [hsplit] at horth
      simp_rw [hmatch] at horth
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      have hpm1_cast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
      rw [hpm1_cast]
      by_cases ht : codewordC (p := p) m k pi a b t = 0
      · simp only [ht, ne_eq, not_true_eq_false, ↓reduceIte] at horth ⊢
        linear_combination horth
      · simp only [ht, ne_eq, not_false_eq_true, ↓reduceIte] at horth ⊢
        linear_combination horth
    have hsum_t : ∑ t : Fin n, (if codewordC (p := p) m k pi a b t ≠ 0 then (p : ℂ) else 0) =
        (p : ℂ) * (hammingNorm (codewordC (p := p) m k pi a b) : ℂ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    rw [← hsum_t]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm (n : ℂ)]
    congr 1
    exact Finset.sum_comm
  -- Step 2: For each y ∈ Zs, 2 * ∑ t : Fin n, ψ(...) = ∑ x ∈ F^*, (ψ(y(a x^2 + b x^(p^k+1))) + ψ(y(-a lam x^2 + b lam^u x^(p^k+1))))
  have hpi_ne : pi ≠ 0 := by
    rintro rfl
    have hpos : 0 < n := by have : 1 < p ^ m := one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'; omega
    have h1 := hpi.pow_eq_one; rw [zero_pow hpos.ne'] at h1; exact zero_ne_one h1
  have hn_even : Even n := by obtain ⟨t, ht⟩ := hp.pow (n := m); exact ⟨t, by omega⟩
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd_prime hp
  have hlamF_ne : algebraMap Fq F lam ≠ 0 := by
    rintro h; exact hlamF ⟨0, by simp [h]⟩
  have h2u : 2 * u = p ^ k + 1 := by
    obtain ⟨t, ht⟩ := hp.pow (n := k); omega
  -- Key 2-to-1 sum lemma over F^*:
  -- For any f : F → ℂ, ∑ x ≠ 0, f (x^2) = 2 * ∑ t ∈ even Fin n, f (pi^t)
  -- and ∑ x ≠ 0, f (lam * x^2) = 2 * ∑ t ∈ odd Fin n, f (pi^t)!
  set Fs := (Finset.univ : Finset F).filter (· ≠ 0)
  have hpi_bij : ∀ t : Fin n, pi ^ (t : ℕ) ∈ Fs := fun t => by
    simp [Fs, pow_ne_zero _ hpi_ne]
  have hpi_surj : ∀ z : F, z ≠ 0 → ∃ t : Fin n, pi ^ (t : ℕ) = z := by
    have hinj : Function.Injective (fun t : Fin n => (⟨pi ^ (t : ℕ), hpi_bij t⟩ : Fs)) := by
      intro t1 t2 heq
      have hval := congr_arg Subtype.val heq
      exact Fin.ext (hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr t1.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr t2.2)) hval)
    have hcard_eq : Fintype.card (Fin n) = Fintype.card Fs := by
      rw [Fintype.card_fin, Fintype.card_coe]
      have h1 : Fs = Finset.univ.erase 0 := by ext x; simp [Fs, ne_eq]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF]
    have hsurj := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩ |>.2
    intro z hz
    obtain ⟨t, ht⟩ := hsurj ⟨z, by simp [Fs, hz]⟩
    exact ⟨t, congr_arg Subtype.val ht⟩
  have hsq_even : ∀ t : Fin n, IsSquare (pi ^ (t : ℕ)) ↔ Even (t : ℕ) := by
    intro t
    constructor
    · rintro ⟨r, hr⟩
      have hr_ne : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact pow_ne_zero _ hpi_ne hr
      obtain ⟨j, hj⟩ := hpi_surj r hr_ne
      rw [← hj, ← pow_two, ← pow_mul] at hr
      have hord : orderOf pi = n := hpi.eq_orderOf.symm
      have hn_pos : 0 < n := by have : 1 < p ^ m := one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'; omega
      have hmod : (t : ℕ) % n = (j.1 * 2) % n := by
        set tn : ℕ := t.1
        set jn : ℕ := j.1 * 2
        have h1 : pi ^ (tn % n) = pi ^ (jn % n) := by
          rw [← hord, pow_mod_orderOf, pow_mod_orderOf]; exact hr
        exact hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hn_pos)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hn_pos))) h1
      have hlt : (t : ℕ) % n = t.1 := Nat.mod_eq_of_lt t.2
      rw [hlt] at hmod
      obtain ⟨w, hw⟩ := hn_even
      rw [Nat.even_iff, hmod]
      have h2dvd : 2 ∣ n := ⟨w, by omega⟩
      have := Nat.mod_mod_of_dvd (j.1 * 2) h2dvd
      omega
    · rintro ⟨r, hr⟩
      exact ⟨pi ^ r, by rw [hr, pow_add]⟩
  have hdouble : ∀ y ∈ Zs,
      2 * ∑ t : Fin n, ψ (algebraMap (ZMod p) F y * (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ)))) =
      ∑ x ∈ Fs,
        (ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) +
         ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
            b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1)))) := by
    intro y _
    -- Split Fin n into even t and odd t
    let Te : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => Even (t : ℕ))
    let To : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => ¬ Even (t : ℕ))
    have hsplit_n : ∑ t : Fin n, ψ (algebraMap (ZMod p) F y * (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ)))) =
        (∑ t ∈ Te, ψ (algebraMap (ZMod p) F y * (a * pi ^ (t : ℕ) + b * (pi ^ (t : ℕ)) ^ u))) +
        (∑ t ∈ To, ψ (algebraMap (ZMod p) F y * (-a * pi ^ (t : ℕ) + b * (pi ^ (t : ℕ)) ^ u))) := by
      have hunion : (Finset.univ : Finset (Fin n)) = Te ∪ To := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Te, To]
        exact em _
      have hdisj : Disjoint Te To := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl (fun t ht => ?_)
        have hev : Even (t : ℕ) := (Finset.mem_filter.mp ht).2
        congr 2; rw [neg_eq_neg_one_mul, mul_pow, hev.neg_one_pow, one_mul, mul_comm u, pow_mul]
      · refine Finset.sum_congr rfl (fun t ht => ?_)
        have hodd : Odd (t : ℕ) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ht).2
        congr 2; rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, mul_comm u, pow_mul]; ring
    rw [hsplit_n, mul_add, Finset.sum_add_distrib]
    congr 1
    · -- Even part: x ↦ x^2 is 2-to-1 from Fs onto {pi^t | t ∈ Te}
      have hmaps : ∀ x ∈ Fs, ∃ t ∈ Te, pi ^ (t : ℕ) = x ^ 2 := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
        obtain ⟨t, ht⟩ := hpi_surj (x ^ 2) (pow_ne_zero 2 hx0)
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ht⟩
        exact (hsq_even t).mp ⟨x, by rw [← sq, ht]⟩
      have hfib : ∑ x ∈ Fs, ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) =
          ∑ t ∈ Te, ∑ x ∈ Fs.filter (fun x => x ^ 2 = pi ^ (t : ℕ)),
            ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) := by
        have hgrp := Finset.sum_fiberwise_of_maps_to (s := Fs) (t := Te.image (fun t : Fin n => pi ^ (t : ℕ)))
          (g := fun x : F => x ^ 2)
          (fun x hx => by
            obtain ⟨t, ht, hteq⟩ := hmaps x hx
            exact Finset.mem_image.mpr ⟨t, ht, hteq⟩)
          (f := fun x : F => ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))))
        rw [← hgrp, Finset.sum_image]
        intro t1 _ t2 _ heq
        exact Fin.ext (hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr t1.2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr t2.2)) heq)
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hev : Even (t : ℕ) := (Finset.mem_filter.mp ht).2
      obtain ⟨r, hr⟩ := (hsq_even t).mpr hev
      have hr_ne : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact pow_ne_zero _ hpi_ne hr
      have hne : r ≠ -r := by
        intro h; have : (2 : F) * r = 0 := by linear_combination h
        exact hr_ne ((mul_eq_zero.mp this).resolve_left h2F)
      have hfilt : Fs.filter (fun x => x ^ 2 = pi ^ (t : ℕ)) = {r, -r} := by
        ext x
        simp only [Fs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsq⟩; rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at hsq; exact hsq
        · rintro (rfl | rfl)
          · exact ⟨hr_ne, by rw [sq, ← hr]⟩
          · exact ⟨neg_ne_zero.mpr hr_ne, by rw [neg_sq, sq, ← hr]⟩
      rw [hfilt, Finset.sum_pair hne]
      have hpow_eq : ∀ z : F, z ^ 2 = pi ^ (t : ℕ) → z ^ (p ^ k + 1) = (pi ^ (t : ℕ)) ^ u := by
        intro z hz; rw [← h2u, pow_mul, hz]
      rw [hpow_eq r (by rw [sq, ← hr]), hpow_eq (-r) (by rw [neg_sq, sq, ← hr]),
          show r ^ 2 = pi ^ (t : ℕ) by rw [sq, ← hr],
          show (-r) ^ 2 = pi ^ (t : ℕ) by rw [neg_sq, sq, ← hr]]
      ring
    · -- Odd part: x ↦ lam * x^2 is 2-to-1 from Fs onto {pi^t | t ∈ To}
      have hmaps : ∀ x ∈ Fs, ∃ t ∈ To, pi ^ (t : ℕ) = algebraMap Fq F lam * x ^ 2 := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
        obtain ⟨t, ht⟩ := hpi_surj (algebraMap Fq F lam * x ^ 2) (mul_ne_zero hlamF_ne (pow_ne_zero 2 hx0))
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ht⟩
        intro hev
        obtain ⟨r, hr⟩ := (hsq_even t).mpr hev
        apply hlamF
        refine ⟨r / x, ?_⟩
        rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hx0), ← ht, hr]
        ring
      have hfib : ∑ x ∈ Fs, ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
            b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1))) =
          ∑ t ∈ To, ∑ x ∈ Fs.filter (fun x => algebraMap Fq F lam * x ^ 2 = pi ^ (t : ℕ)),
            ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
              b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1))) := by
        have hgrp := Finset.sum_fiberwise_of_maps_to (s := Fs) (t := To.image (fun t : Fin n => pi ^ (t : ℕ)))
          (g := fun x : F => algebraMap Fq F lam * x ^ 2)
          (fun x hx => by
            obtain ⟨t, ht, hteq⟩ := hmaps x hx
            exact Finset.mem_image.mpr ⟨t, ht, hteq⟩)
          (f := fun x : F => ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
            b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1))))
        rw [← hgrp, Finset.sum_image]
        intro t1 _ t2 _ heq
        exact Fin.ext (hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr t1.2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr t2.2)) heq)
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hnot_ev : ¬ Even (t : ℕ) := (Finset.mem_filter.mp ht).2
      have hnot_sq : ¬ IsSquare (pi ^ (t : ℕ)) := mt (hsq_even t).mp hnot_ev
      -- Since both pi^t and lam are nonsquares in F, pi^t / lam IS a square in F!
      have hquot_sq : IsSquare (pi ^ (t : ℕ) / algebraMap Fq F lam) := by
        have hcharF : ringChar F = p := ringChar_eq_prime
        have hp2 : p ≠ 2 := odd_prime_ne_two hp
        have h1 : quadraticChar F (pi ^ (t : ℕ)) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hnot_sq
        have h2 : quadraticChar F (algebraMap Fq F lam) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hlamF
        have hq_ne : pi ^ (t : ℕ) / algebraMap Fq F lam ≠ 0 :=
          div_ne_zero (pow_ne_zero _ hpi_ne) hlamF_ne
        rw [← quadraticChar_one_iff_isSquare hq_ne]
        have hmul : quadraticChar F (pi ^ (t : ℕ) / algebraMap Fq F lam) *
            quadraticChar F (algebraMap Fq F lam) = quadraticChar F (pi ^ (t : ℕ)) := by
          rw [← map_mul, div_mul_cancel₀ _ hlamF_ne]
        rw [h1, h2] at hmul
        linarith
      obtain ⟨r, hr⟩ := hquot_sq
      have hr_ne : r ≠ 0 := by
        rintro rfl; rw [mul_zero] at hr
        exact div_ne_zero (pow_ne_zero _ hpi_ne) hlamF_ne hr
      have hne : r ≠ -r := by
        intro h; have : (2 : F) * r = 0 := by linear_combination h
        exact hr_ne ((mul_eq_zero.mp this).resolve_left h2F)
      have hreq : algebraMap Fq F lam * r ^ 2 = pi ^ (t : ℕ) := by
        rw [sq, ← hr, mul_div_cancel₀ _ hlamF_ne]
      have hfilt : Fs.filter (fun x => algebraMap Fq F lam * x ^ 2 = pi ^ (t : ℕ)) = {r, -r} := by
        ext x
        simp only [Fs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsq⟩
          have h1 : x ^ 2 = r ^ 2 := mul_left_cancel₀ hlamF_ne (hsq.trans hreq.symm)
          exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
        · rintro (rfl | rfl)
          · exact ⟨hr_ne, hreq⟩
          · exact ⟨neg_ne_zero.mpr hr_ne, by rw [neg_sq]; exact hreq⟩
      rw [hfilt, Finset.sum_pair hne]
      have hpow_eq : ∀ z : F, algebraMap Fq F lam * z ^ 2 = pi ^ (t : ℕ) →
          algebraMap Fq F (lam ^ u) * z ^ (p ^ k + 1) = (pi ^ (t : ℕ)) ^ u := by
        intro z hz
        rw [map_pow, ← h2u, pow_mul, ← mul_pow, hz]
      have hr_eq2 : -a * algebraMap Fq F lam * r ^ 2 = -a * pi ^ (t : ℕ) := by
        rw [mul_assoc, hreq]
      have hmr_eq2 : -a * algebraMap Fq F lam * (-r) ^ 2 = -a * pi ^ (t : ℕ) := by
        rw [neg_sq, mul_assoc, hreq]
      rw [hr_eq2, hmr_eq2, mul_assoc b, hpow_eq r hreq, mul_assoc b, hpow_eq (-r) (by rw [neg_sq]; exact hreq)]
      ring
  -- Step 3: Substitute Proposition 3.1 (lam^u = ±lam) and add back x = 0!
  have hprop31 := prove_claim_3 p m k hp hm hk hs_odd hs_ge Fq hFq lam hlam
  have hu_eq : (1 + p ^ k) / 2 = u := by simp only [u, add_comm]
  rw [hu_eq] at hprop31
  have hsum_add0 :
      (∑ y ∈ Zs, ∑ x ∈ Fs,
        (ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) +
         ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
            b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1))))) +
      2 * ((p - 1 : ℕ) : ℂ) =
      if Even (k / Nat.gcd m k) then sumS p k ζ lam a b else sumT p k ζ lam a b := by
    have hFs_eq : Fs = Finset.univ.erase (0 : F) := by ext x; simp [Fs, ne_eq]
    have hpk1_ne : p ^ k + 1 ≠ 0 := Nat.succ_ne_zero _
    have hterm_add0 : ∀ y ∈ Zs,
        (∑ x ∈ Fs,
          (ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) +
           ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
              b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1))))) + 2 =
        ∑ x : F,
          (ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) +
           ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
              b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1)))) := by
      intro y _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), ← hFs_eq]
      have h0 : ψ (algebraMap (ZMod p) F y * (a * (0 : F) ^ 2 + b * (0 : F) ^ (p ^ k + 1))) +
          ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * (0 : F) ^ 2 +
              b * algebraMap Fq F (lam ^ u) * (0 : F) ^ (p ^ k + 1))) = 2 := by
        simp only [zero_pow (by decide : 2 ≠ 0), zero_pow hpk1_ne, mul_zero, add_zero,
          AddChar.map_zero_eq_one]
        norm_num
      rw [h0]; ring
    have h2p1 : 2 * ((p - 1 : ℕ) : ℂ) = ∑ _y ∈ Zs, (2 : ℂ) := by
      rw [Finset.sum_const, hcardZ, nsmul_eq_mul, mul_comm]
    rw [h2p1, ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm_add0]
    by_cases hke : Even (k / Nat.gcd m k)
    · simp only [hke, ↓reduceIte] at hprop31 ⊢
      rw [hprop31]
      simp only [sumS, Zs, ψ, AddChar.traceChar_apply]
    · simp only [hke, ↓reduceIte] at hprop31 ⊢
      rw [hprop31]
      simp only [sumT, Zs, ψ, AddChar.traceChar_apply, map_neg]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
      congr 1; congr 2; congr 1; ring
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : p.Prime).pos
  have hn_cast : (n : ℂ) = (p : ℂ) ^ m - 1 := by
    simp only [n]; rw [Nat.cast_sub hpm1, Nat.cast_pow, Nat.cast_one]
  have h2eq : (2 * p : ℂ) * (hammingNorm (codewordC (p := p) m k pi a b) : ℂ) =
      2 * ((p - 1 : ℕ) : ℂ) * (n : ℂ) -
        ∑ y ∈ Zs, ∑ x ∈ Fs,
          (ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) +
           ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
              b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1)))) := by
    have h1 : 2 * ∑ y ∈ Zs, ∑ t : Fin n,
          ψ (algebraMap (ZMod p) F y * (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ)))) =
        ∑ y ∈ Zs, ∑ x ∈ Fs,
          (ψ (algebraMap (ZMod p) F y * (a * x ^ 2 + b * x ^ (p ^ k + 1))) +
           ψ (algebraMap (ZMod p) F y * (-a * algebraMap Fq F lam * x ^ 2 +
              b * algebraMap Fq F (lam ^ u) * x ^ (p ^ k + 1)))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hdouble
    linear_combination 2 * hstep1 - h1
  rw [h2eq, ← hsum_add0, hn_cast]
  push_cast
  ring

/-!
## Claim 9: Theorem 3.7 (TRUE — weight distribution for k even, e odd)
-/

/-- Theorem 3.7 (Section 3, lines 598-602, Table 1): parameters and weight distribution of C for k even, e odd. -/
def claim_9 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Even k → Odd e →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
      Fintype.card F = p ^ m →
      ∀ (pi : F), IsPrimitiveRoot pi (p ^ m - 1) →
        let C := codeC (p := p) m k pi
        let w1 := p ^ m - p ^ (m - 1) - ((p - 1) / 2) * p ^ ((m + e - 2) / 2)
        let w2 := p ^ m - p ^ (m - 1)
        let w3 := p ^ m - p ^ (m - 1) + ((p - 1) / 2) * p ^ ((m + e - 2) / 2)
        IsCyclicCode C ∧
        Module.finrank (ZMod p) C = 2 * m ∧
        HasMinDist C w1 ∧
        weightEnum C =
          1 +
          Polynomial.C ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) * Polynomial.X ^ w1 +
          Polynomial.C ((p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1)) * Polynomial.X ^ w2 +
          Polynomial.C ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) * Polynomial.X ^ w3

/-!
## Claim 13: Theorem 3.11 (TRUE — weight distribution for k/e odd)
-/

/-- Theorem 3.11 (Section 3, lines 682-686, Table 2): parameters and weight distribution of C for k/e odd. -/
def claim_13 : Prop :=
  ∀ (p m k : ℕ) [Fact p.Prime],
    Odd p → 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Odd (k / e) →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
      Fintype.card F = p ^ m →
      ∀ (pi : F), IsPrimitiveRoot pi (p ^ m - 1) →
        let C := codeC (p := p) m k pi
        let w1 := p ^ m - p ^ (m - 1) - (p - 1) * p ^ ((m + e - 2) / 2)
        let w2 := p ^ m - p ^ (m - 1)
        let w3 := p ^ m - p ^ (m - 1) + (p - 1) * p ^ ((m + e - 2) / 2)
        IsCyclicCode C ∧
        Module.finrank (ZMod p) C = 2 * m ∧
        HasMinDist C w1 ∧
        weightEnum C =
          1 +
          Polynomial.C (((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2) * Polynomial.X ^ w1 +
          Polynomial.C ((p ^ m - p ^ (m - e) + 1) * (p ^ m - 1)) * Polynomial.X ^ w2 +
          Polynomial.C (((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2) * Polynomial.X ^ w3

/-- Proof of Theorem 3.7 (claim_9). -/
theorem prove_claim_9 : claim_9 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge hk_even he_odd F _ _ _ hF pi hpi
  classical
  obtain ⟨Fq, hFq_fin, lam, hFq_card, hlam_nsq, hlamF_nsq⟩ :=
    exists_subfield_and_nonsquare hp hm rfl rfl hs_odd hF hpi
  have hke_even : Even (k / e) := by
    have he_dvd : e ∣ k := Nat.gcd_dvd_right m k
    have hk_eq : k = e * (k / e) := (Nat.mul_div_cancel' he_dvd).symm
    by_contra hodd
    have hke_odd : Odd (k / e) := Nat.not_even_iff_odd.mp hodd
    have hk_odd : Odd k := by rw [hk_eq]; exact he_odd.mul hke_odd
    exact Nat.not_even_iff_odd.mpr hk_odd hk_even
  have hzeta : IsPrimitiveRoot (zetaP p) p := by
    simpa [zetaP] using Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  -- Arithmetic relations between weights w1, w2, w3 and S(a, b) values
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_ge3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp; omega
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left k hm
  have hm_eq : m = e * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
  have hme_even : Even (m + e) := by
    rw [hm_eq]; obtain ⟨t, ht⟩ := hs_odd; exact ⟨e * (t + 1), by rw [ht]; ring⟩
  have hm_ge3 : 3 ≤ m := by rw [hm_eq]; nlinarith
  have hme_ge2 : 2 ≤ m + e := by omega
  have hexp_shift : (m + e) / 2 = (m + e - 2) / 2 + 1 := by omega
  have hhalf_lt : (m + e - 2) / 2 < m - 1 := by
    obtain ⟨t, ht⟩ := hs_odd
    have h1 : (m + e) / 2 = e * (t + 1) := by
      rw [hm_eq, ht, show e * (2 * t + 1) + e = 2 * (e * (t + 1)) by ring, Nat.mul_div_right _ (by decide)]
    have ht1 : 1 ≤ t := by omega
    have h2 : e * (t + 1) < m := by rw [hm_eq, ht]; nlinarith
    omega
  set w1 := p ^ m - p ^ (m - 1) - ((p - 1) / 2) * p ^ ((m + e - 2) / 2)
  set w2 := p ^ m - p ^ (m - 1)
  set w3 := p ^ m - p ^ (m - 1) + ((p - 1) / 2) * p ^ ((m + e - 2) / 2)
  have hw2_eq : 2 * p * w2 = 2 * (p - 1) * p ^ m := by
    have hle : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right hp_pos (Nat.sub_le m 1)
    have hpm : p ^ m = p * p ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp_pos,
        Nat.cast_one, Nat.cast_ofNat, hpm]
    push_cast; ring
  have hdelta_eq : 2 * p * (((p - 1) / 2) * p ^ ((m + e - 2) / 2)) = (p - 1) * p ^ ((m + e) / 2) := by
    have h2p1 : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨t, ht⟩ := hp; omega
    calc 2 * p * (((p - 1) / 2) * p ^ ((m + e - 2) / 2))
        = (2 * ((p - 1) / 2)) * (p * p ^ ((m + e - 2) / 2)) := by ring
      _ = (p - 1) * p ^ ((m + e - 2) / 2 + 1) := by rw [h2p1, ← pow_succ']
      _ = (p - 1) * p ^ ((m + e) / 2) := by rw [← hexp_shift]
  have hdelta_lt_w2 : ((p - 1) / 2) * p ^ ((m + e - 2) / 2) < w2 := by
    have hpm : p ^ m - p ^ (m - 1) = (p - 1) * p ^ (m - 1) := by
      have h1 : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      have hle : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right hp_pos (Nat.sub_le m 1)
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hp_pos, Nat.cast_one, h1]
      push_cast; ring
    have hpow : p ^ ((m + e - 2) / 2) < p ^ (m - 1) := Nat.pow_lt_pow_right hp_gt hhalf_lt
    have hhalf_le : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _
    have h1 : (p - 1) / 2 * p ^ ((m + e - 2) / 2) < (p - 1) / 2 * p ^ (m - 1) :=
      Nat.mul_lt_mul_of_pos_left hpow (by omega)
    have h2 : (p - 1) / 2 * p ^ (m - 1) ≤ (p - 1) * p ^ (m - 1) :=
      Nat.mul_le_mul_right _ hhalf_le
    rw [show w2 = (p - 1) * p ^ (m - 1) from hpm]
    omega
  have hw1_pos : 0 < w1 := by dsimp [w1]; omega
  set v0 : ℂ := ((2 * (p - 1) * p ^ m : ℕ) : ℂ)
  set v1 : ℂ := (((p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ)
  have h2p_ne : (2 * p : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  -- Weight determination for every (a, b) ∈ F × F
  have hwt_formula : ∀ a b : F,
      (2 * p : ℂ) * (hammingNorm (codewordC (p := p) m k pi a b) : ℂ) =
        v0 - sumS p k (zetaP p) lam a b := by
    intro a b
    have h := two_p_mul_hammingNorm_codewordC hp hm hk hs_odd hs_ge hFq_card hF hpi hlam_nsq hlamF_nsq hzeta a b
    dsimp only [v0]
    simpa only [show Nat.gcd m k = e from rfl, hke_even, ↓reduceIte] using h
  have hwt_iff_0 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = 0 ↔ sumS p k (zetaP p) lam a b = v0 := by
    intro a b; constructor
    · intro h; have hf := hwt_formula a b; rw [h, Nat.cast_zero, mul_zero] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, sub_self] at hf
      exact Nat.cast_injective ((mul_eq_zero.mp hf).resolve_left h2p_ne)
  have hwt_iff_w1 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = w1 ↔ sumS p k (zetaP p) lam a b = v1 := by
    intro a b
    have h2pw1 : ((2 * p : ℂ) * (w1 : ℂ)) = v0 - v1 := by
      have hsub : 2 * p * w1 = 2 * (p - 1) * p ^ m - (p - 1) * p ^ ((m + e) / 2) := by
        have hle : ((p - 1) / 2) * p ^ ((m + e - 2) / 2) ≤ w2 := le_of_lt hdelta_lt_w2
        have h1 : 2 * p * w1 + (p - 1) * p ^ ((m + e) / 2) = 2 * (p - 1) * p ^ m := by
          rw [← hdelta_eq, ← mul_add, Nat.sub_add_cancel hle, hw2_eq]
        omega
      have hle2 : (p - 1) * p ^ ((m + e) / 2) ≤ 2 * (p - 1) * p ^ m := by
        rw [← hdelta_eq, ← hw2_eq]
        exact Nat.mul_le_mul_left _ (le_of_lt hdelta_lt_w2)
      have hcast : ((2 * p * w1 : ℕ) : ℂ) = ((2 * (p - 1) * p ^ m - (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) :=
        congr_arg Nat.cast hsub
      rw [Nat.cast_sub hle2] at hcast
      simpa only [v0, v1, Nat.cast_mul, Nat.cast_ofNat] using hcast
    constructor
    · intro h; have hf := hwt_formula a b; rw [h, h2pw1] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, ← h2pw1] at hf
      exact Nat.cast_injective (mul_left_cancel₀ h2p_ne hf)
  have hwt_iff_w2 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = w2 ↔ sumS p k (zetaP p) lam a b = 0 := by
    intro a b
    have h2pw2 : (2 * p : ℂ) * (w2 : ℂ) = v0 := by
      have hcast : ((2 * p * w2 : ℕ) : ℂ) = ((2 * (p - 1) * p ^ m : ℕ) : ℂ) := congr_arg Nat.cast hw2_eq
      simpa only [v0, Nat.cast_mul, Nat.cast_ofNat] using hcast
    constructor
    · intro h; have hf := hwt_formula a b; rw [h, h2pw2] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, sub_zero, ← h2pw2] at hf
      exact Nat.cast_injective (mul_left_cancel₀ h2p_ne hf)
  have hwt_iff_w3 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = w3 ↔ sumS p k (zetaP p) lam a b = -v1 := by
    intro a b
    have h2pw3 : (2 * p : ℂ) * (w3 : ℂ) = v0 + v1 := by
      have hadd : 2 * p * w3 = 2 * (p - 1) * p ^ m + (p - 1) * p ^ ((m + e) / 2) := by
        dsimp [w3]; rw [mul_add, hw2_eq, hdelta_eq]
      have hcast : ((2 * p * w3 : ℕ) : ℂ) = ((2 * (p - 1) * p ^ m + (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) :=
        congr_arg Nat.cast hadd
      simpa only [v0, v1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    constructor
    · intro h; have hf := hwt_formula a b; rw [h, h2pw3] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, sub_neg_eq_add, ← h2pw3] at hf
      exact Nat.cast_injective (mul_left_cancel₀ h2p_ne hf)
  -- Every nonzero (a, b) has weight ∈ {w1, w2, w3}, hence ≥ w1 > 0!
  have hwt_nz : ∀ a b : F, (a, b) ≠ (0, 0) →
      hammingNorm (codewordC (p := p) m k pi a b) = w1 ∨
      hammingNorm (codewordC (p := p) m k pi a b) = w2 ∨
      hammingNorm (codewordC (p := p) m k pi a b) = w3 := by
    intro a b hab
    rcases prove_claim_5 p m k hp hm hk hs_odd hs_ge hk_even he_odd Fq F hFq_card hF (zetaP p) hzeta lam hlam_nsq a b hab with
      h | h | h
    · right; left; exact (hwt_iff_w2 a b).mpr h
    · left; exact (hwt_iff_w1 a b).mpr h
    · right; right; exact (hwt_iff_w3 a b).mpr h
  -- Therefore codewordCLinearMap (p := p) m k pi is INJECTIVE!
  have hinj : Function.Injective (codewordCLinearMap (p := p) m k pi) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h0
    by_contra hab
    have hwt0 : hammingNorm (codewordC (p := p) m k pi a b) = 0 := by
      change hammingNorm (codewordCLinearMap (p := p) m k pi (a, b)) = 0
      rw [h0, hammingNorm_zero]
    rcases hwt_nz a b hab with h | h | h
    · omega
    · omega
    · omega
  -- Dimension = finrank (ZMod p) (F × F) = 2 * m!
  have hfinF : Module.finrank (ZMod p) F = m := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card, hF] at h1
    exact (Nat.pow_right_injective hp_gt h1).symm
  have hdimC : Module.finrank (ZMod p) (codeC (p := p) m k pi) = 2 * m := by
    have h1 : Module.finrank (ZMod p) (LinearMap.range (codewordCLinearMap (p := p) m k pi)) =
        Module.finrank (ZMod p) (F × F) :=
      LinearMap.finrank_range_of_inj hinj
    rw [codeC, h1, Module.finrank_prod, hfinF, two_mul]
  -- Weight distribution counts via Theorem 3.4 (prove_claim_6)
  have hdist := prove_claim_6 p m k hp hm hk hs_odd hs_ge hk_even he_odd Fq F hFq_card hF (zetaP p) hzeta lam hlam_nsq
  obtain ⟨hc0, hc1, hcm1, hcz⟩ := hdist
  -- HasMinDist C w1
  have hmin : HasMinDist (codeC (p := p) m k pi) w1 := by
    constructor
    · rintro c ⟨⟨a, b⟩, rfl⟩ hc0
      have hab : (a, b) ≠ (0, 0) := by
        rintro h; apply hc0
        have : (a, b) = 0 := h
        rw [this, map_zero]
      rcases hwt_nz a b hab with h | h | h
      · exact le_of_eq h.symm
      · change w1 ≤ hammingNorm (codewordC (p := p) m k pi a b); rw [h]; dsimp [w1, w2]; omega
      · change w1 ≤ hammingNorm (codewordC (p := p) m k pi a b); rw [h]; dsimp [w1, w2, w3]; omega
    · have hpos1 : 0 < (Finset.univ.filter (fun ab : F × F => sumS p k (zetaP p) lam ab.1 ab.2 = v1)).card := by
        rw [hc1]
        have hpm_gt : 1 < p ^ m := one_lt_pow₀ hp_gt hm.ne'
        have h1 : 0 < p ^ (m - e) + p ^ ((m - e) / 2) := Nat.add_pos_left (Nat.pow_pos hp_pos) _
        exact Nat.mul_pos h1 (by omega)
      obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos1
      have hS1 : sumS p k (zetaP p) lam a b = v1 := (Finset.mem_filter.mp hab).2
      have hwt : hammingNorm (codewordC (p := p) m k pi a b) = w1 := (hwt_iff_w1 a b).mpr hS1
      refine ⟨codewordC (p := p) m k pi a b, ⟨(a, b), rfl⟩, ?_, hwt⟩
      intro h0
      rw [h0, hammingNorm_zero] at hwt
      omega
  -- Weight enumerator = 1 + N1 * X^w1 + N0 * X^w2 + Nm1 * X^w3
  have henum : weightEnum (codeC (p := p) m k pi) =
      1 +
      Polynomial.C ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) * Polynomial.X ^ w1 +
      Polynomial.C ((p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1)) * Polynomial.X ^ w2 +
      Polynomial.C ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) * Polynomial.X ^ w3 := by
    let eC : (F × F) ≃ (codeC (p := p) m k pi) := (LinearEquiv.ofInjective (codewordCLinearMap (p := p) m k pi) hinj).toEquiv
    have hrew : weightEnum (codeC (p := p) m k pi) =
        ∑ ab : F × F, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) := by
      dsimp only [weightEnum]
      let : Fintype (codeC (p := p) m k pi) := Fintype.ofFinite (codeC (p := p) m k pi)
      exact (Fintype.sum_equiv eC (fun ab => (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)))
        (fun c => (Polynomial.X : Polynomial ℕ) ^ (hammingNorm c.1)) (fun _ => rfl)).symm
    rw [hrew]
    -- Partition F × F into the 4 weight sets
    set W0 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = 0)
    set W1 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = w1)
    set W2 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = w2)
    set W3 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = w3)
    have hW0 : W0.card = 1 := by
      have : W0 = Finset.univ.filter (fun ab : F × F => sumS p k (zetaP p) lam ab.1 ab.2 = v0) := by
        ext ⟨a, b⟩; simp [W0, hwt_iff_0]
      rw [this, hc0]
    have hW1 : W1.card = (p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) := by
      have : W1 = Finset.univ.filter (fun ab : F × F => sumS p k (zetaP p) lam ab.1 ab.2 = v1) := by
        ext ⟨a, b⟩; simp [W1, hwt_iff_w1]
      rw [this, hc1]
    have hW2 : W2.card = (p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1) := by
      have : W2 = Finset.univ.filter (fun ab : F × F => sumS p k (zetaP p) lam ab.1 ab.2 = 0) := by
        ext ⟨a, b⟩; simp [W2, hwt_iff_w2]
      rw [this, hcz]
    have hW3 : W3.card = (p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1) := by
      have : W3 = Finset.univ.filter (fun ab : F × F => sumS p k (zetaP p) lam ab.1 ab.2 = -v1) := by
        ext ⟨a, b⟩; simp [W3, hwt_iff_w3]
      rw [this, hcm1]
    have hw_lt1 : w1 < w2 := by
      have hpos : 0 < ((p - 1) / 2) * p ^ ((m + e - 2) / 2) := Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
      dsimp [w1, w2]; omega
    have hw_lt2 : w2 < w3 := by
      have hpos : 0 < ((p - 1) / 2) * p ^ ((m + e - 2) / 2) := Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
      dsimp [w2, w3]; omega
    have hall : (Finset.univ : Finset (F × F)) = W0 ∪ W1 ∪ W2 ∪ W3 := by
      ext ⟨a, b⟩
      simp only [W0, W1, W2, W3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases hab : (a, b) = (0, 0)
      · left; left; left; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        change hammingNorm (codewordCLinearMap (p := p) m k pi 0) = 0; rw [map_zero, hammingNorm_zero]
      · rcases hwt_nz a b hab with h | h | h <;> tauto
    have hd1 : Disjoint W0 W1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hd2 : Disjoint (W0 ∪ W1) W2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
    have hd3 : Disjoint (W0 ∪ W1 ∪ W2) W3 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
              Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩,
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
    rw [hall, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    have hS0 : ∑ ab ∈ W0, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) = 1 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2, pow_zero]),
          Finset.sum_const, hW0, one_smul]
    have hS1 : ∑ ab ∈ W1, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) =
        Polynomial.C ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) * Polynomial.X ^ w1 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2]),
          Finset.sum_const, hW1, nsmul_eq_mul]
      simp
    have hS2 : ∑ ab ∈ W2, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) =
        Polynomial.C ((p ^ m - 2 * p ^ (m - e) + 1) * (p ^ m - 1)) * Polynomial.X ^ w2 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2]),
          Finset.sum_const, hW2, nsmul_eq_mul]
      simp
    have hS3 : ∑ ab ∈ W3, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) =
        Polynomial.C ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) * Polynomial.X ^ w3 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2]),
          Finset.sum_const, hW3, nsmul_eq_mul]
      simp
    rw [hS0, hS1, hS2, hS3]
  exact ⟨codeC_isCyclic hp hm hF hpi, hdimC, hmin, henum⟩

/-- Proof of Theorem 3.11 (claim_13). -/
theorem prove_claim_13 : claim_13 := by
  intro p m k _ hp hm hk e s hs_odd hs_ge hke_odd F _ _ _ hF pi hpi
  classical
  obtain ⟨Fq, hFq_fin, lam, hFq_card, hlam_nsq, hlamF_nsq⟩ :=
    exists_subfield_and_nonsquare hp hm rfl rfl hs_odd hF hpi
  have hke_not_even : ¬ Even (k / e) := Nat.not_even_iff_odd.mpr hke_odd
  have hzeta : IsPrimitiveRoot (zetaP p) p := by
    simpa [zetaP] using Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_ge3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp; omega
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left k hm
  have hm_eq : m = e * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)).symm
  have hme_even : Even (m + e) := by
    rw [hm_eq]; obtain ⟨t, ht⟩ := hs_odd; exact ⟨e * (t + 1), by rw [ht]; ring⟩
  have hm_ge3 : 3 ≤ m := by rw [hm_eq]; nlinarith
  have hexp_shift : (m + e) / 2 = (m + e - 2) / 2 + 1 := by omega
  have hhalf_lt : (m + e - 2) / 2 < m - 1 := by
    obtain ⟨t, ht⟩ := hs_odd
    have h1 : (m + e) / 2 = e * (t + 1) := by
      rw [hm_eq, ht, show e * (2 * t + 1) + e = 2 * (e * (t + 1)) by ring, Nat.mul_div_right _ (by decide)]
    have ht1 : 1 ≤ t := by omega
    have h2 : e * (t + 1) < m := by rw [hm_eq, ht]; nlinarith
    omega
  set w1 := p ^ m - p ^ (m - 1) - (p - 1) * p ^ ((m + e - 2) / 2)
  set w2 := p ^ m - p ^ (m - 1)
  set w3 := p ^ m - p ^ (m - 1) + (p - 1) * p ^ ((m + e - 2) / 2)
  have hw2_eq : 2 * p * w2 = 2 * (p - 1) * p ^ m := by
    have hle : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right hp_pos (Nat.sub_le m 1)
    have hpm : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp_pos,
        Nat.cast_one, Nat.cast_ofNat, hpm]
    push_cast; ring
  have hdelta_eq : 2 * p * ((p - 1) * p ^ ((m + e - 2) / 2)) = 2 * (p - 1) * p ^ ((m + e) / 2) := by
    calc 2 * p * ((p - 1) * p ^ ((m + e - 2) / 2))
        = 2 * (p - 1) * (p * p ^ ((m + e - 2) / 2)) := by ring
      _ = 2 * (p - 1) * p ^ ((m + e - 2) / 2 + 1) := by rw [← pow_succ']
      _ = 2 * (p - 1) * p ^ ((m + e) / 2) := by rw [← hexp_shift]
  have hdelta_lt_w2 : (p - 1) * p ^ ((m + e - 2) / 2) < w2 := by
    have hpm : p ^ m - p ^ (m - 1) = (p - 1) * p ^ (m - 1) := by
      have h1 : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      have hle : p ^ (m - 1) ≤ p ^ m := Nat.pow_le_pow_right hp_pos (Nat.sub_le m 1)
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hp_pos, Nat.cast_one, h1]
      push_cast; ring
    have hpow : p ^ ((m + e - 2) / 2) < p ^ (m - 1) := Nat.pow_lt_pow_right hp_gt hhalf_lt
    rw [show w2 = (p - 1) * p ^ (m - 1) from hpm]
    exact Nat.mul_lt_mul_of_pos_left hpow (by omega)
  have hw1_pos : 0 < w1 := by dsimp [w1]; omega
  set v0 : ℂ := ((2 * (p - 1) * p ^ m : ℕ) : ℂ)
  set v1 : ℂ := ((2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ)
  have h2p_ne : (2 * p : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hwt_formula : ∀ a b : F,
      (2 * p : ℂ) * (hammingNorm (codewordC (p := p) m k pi a b) : ℂ) =
        v0 - sumT p k (zetaP p) lam a b := by
    intro a b
    have h := two_p_mul_hammingNorm_codewordC hp hm hk hs_odd hs_ge hFq_card hF hpi hlam_nsq hlamF_nsq hzeta a b
    dsimp only [v0]
    simpa only [show Nat.gcd m k = e from rfl, hke_not_even, ↓reduceIte] using h
  have hwt_iff_0 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = 0 ↔ sumT p k (zetaP p) lam a b = v0 := by
    intro a b; constructor
    · intro h; have hf := hwt_formula a b; rw [h, Nat.cast_zero, mul_zero] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, sub_self] at hf
      exact Nat.cast_injective ((mul_eq_zero.mp hf).resolve_left h2p_ne)
  have hwt_iff_w1 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = w1 ↔ sumT p k (zetaP p) lam a b = v1 := by
    intro a b
    have h2pw1 : ((2 * p : ℂ) * (w1 : ℂ)) = v0 - v1 := by
      have hsub : 2 * p * w1 = 2 * (p - 1) * p ^ m - 2 * (p - 1) * p ^ ((m + e) / 2) := by
        have hle : (p - 1) * p ^ ((m + e - 2) / 2) ≤ w2 := le_of_lt hdelta_lt_w2
        have h1 : 2 * p * w1 + 2 * (p - 1) * p ^ ((m + e) / 2) = 2 * (p - 1) * p ^ m := by
          rw [← hdelta_eq, ← mul_add, Nat.sub_add_cancel hle, hw2_eq]
        omega
      have hle2 : 2 * (p - 1) * p ^ ((m + e) / 2) ≤ 2 * (p - 1) * p ^ m := by
        rw [← hdelta_eq, ← hw2_eq]
        exact Nat.mul_le_mul_left _ (le_of_lt hdelta_lt_w2)
      have hcast : ((2 * p * w1 : ℕ) : ℂ) = ((2 * (p - 1) * p ^ m - 2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) :=
        congr_arg Nat.cast hsub
      rw [Nat.cast_sub hle2] at hcast
      simpa only [v0, v1, Nat.cast_mul, Nat.cast_ofNat] using hcast
    constructor
    · intro h; have hf := hwt_formula a b; rw [h, h2pw1] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, ← h2pw1] at hf
      exact Nat.cast_injective (mul_left_cancel₀ h2p_ne hf)
  have hwt_iff_w2 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = w2 ↔ sumT p k (zetaP p) lam a b = 0 := by
    intro a b
    have h2pw2 : (2 * p : ℂ) * (w2 : ℂ) = v0 := by
      have hcast : ((2 * p * w2 : ℕ) : ℂ) = ((2 * (p - 1) * p ^ m : ℕ) : ℂ) := congr_arg Nat.cast hw2_eq
      simpa only [v0, Nat.cast_mul, Nat.cast_ofNat] using hcast
    constructor
    · intro h; have hf := hwt_formula a b; rw [h, h2pw2] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, sub_zero, ← h2pw2] at hf
      exact Nat.cast_injective (mul_left_cancel₀ h2p_ne hf)
  have hwt_iff_w3 : ∀ a b : F, hammingNorm (codewordC (p := p) m k pi a b) = w3 ↔ sumT p k (zetaP p) lam a b = -v1 := by
    intro a b
    have h2pw3 : (2 * p : ℂ) * (w3 : ℂ) = v0 + v1 := by
      have hadd : 2 * p * w3 = 2 * (p - 1) * p ^ m + 2 * (p - 1) * p ^ ((m + e) / 2) := by
        dsimp [w3]; rw [mul_add, hw2_eq, hdelta_eq]
      have hcast : ((2 * p * w3 : ℕ) : ℂ) = ((2 * (p - 1) * p ^ m + 2 * (p - 1) * p ^ ((m + e) / 2) : ℕ) : ℂ) :=
        congr_arg Nat.cast hadd
      simpa only [v0, v1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    constructor
    · intro h; have hf := hwt_formula a b; rw [h, h2pw3] at hf; linear_combination hf
    · intro h; have hf := hwt_formula a b; rw [h, sub_neg_eq_add, ← h2pw3] at hf
      exact Nat.cast_injective (mul_left_cancel₀ h2p_ne hf)
  have hwt_nz : ∀ a b : F, (a, b) ≠ (0, 0) →
      hammingNorm (codewordC (p := p) m k pi a b) = w1 ∨
      hammingNorm (codewordC (p := p) m k pi a b) = w2 ∨
      hammingNorm (codewordC (p := p) m k pi a b) = w3 := by
    intro a b hab
    rcases prove_claim_7 p m k hp hm hk hs_odd hs_ge hke_odd Fq F hFq_card hF (zetaP p) hzeta lam hlam_nsq a b hab with
      h | h | h
    · right; left; exact (hwt_iff_w2 a b).mpr h
    · left; exact (hwt_iff_w1 a b).mpr h
    · right; right; exact (hwt_iff_w3 a b).mpr h
  have hinj : Function.Injective (codewordCLinearMap (p := p) m k pi) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h0
    by_contra hab
    have hwt0 : hammingNorm (codewordC (p := p) m k pi a b) = 0 := by
      change hammingNorm (codewordCLinearMap (p := p) m k pi (a, b)) = 0
      rw [h0, hammingNorm_zero]
    rcases hwt_nz a b hab with h | h | h <;> omega
  have hfinF : Module.finrank (ZMod p) F = m := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card, hF] at h1
    exact (Nat.pow_right_injective hp_gt h1).symm
  have hdimC : Module.finrank (ZMod p) (codeC (p := p) m k pi) = 2 * m := by
    have h1 : Module.finrank (ZMod p) (LinearMap.range (codewordCLinearMap (p := p) m k pi)) =
        Module.finrank (ZMod p) (F × F) :=
      LinearMap.finrank_range_of_inj hinj
    rw [codeC, h1, Module.finrank_prod, hfinF, two_mul]
  have hdist := prove_claim_8 p m k hp hm hk hs_odd hs_ge hke_odd Fq F hFq_card hF (zetaP p) hzeta lam hlam_nsq
  obtain ⟨hc0, hc1, hcm1, hcz⟩ := hdist
  have hmin : HasMinDist (codeC (p := p) m k pi) w1 := by
    constructor
    · rintro c ⟨⟨a, b⟩, rfl⟩ hc0
      have hab : (a, b) ≠ (0, 0) := by
        rintro h; apply hc0; have : (a, b) = 0 := h; rw [this, map_zero]
      rcases hwt_nz a b hab with h | h | h
      · exact le_of_eq h.symm
      · change w1 ≤ hammingNorm (codewordC (p := p) m k pi a b); rw [h]; dsimp [w1, w2]; omega
      · change w1 ≤ hammingNorm (codewordC (p := p) m k pi a b); rw [h]; dsimp [w1, w2, w3]; omega
    · have hpos1 : 0 < (Finset.univ.filter (fun ab : F × F => sumT p k (zetaP p) lam ab.1 ab.2 = v1)).card := by
        rw [hc1]
        have hpm_gt : 1 < p ^ m := one_lt_pow₀ hp_gt hm.ne'
        have hpm_even : 2 ≤ p ^ m - 1 := by
          obtain ⟨t, ht⟩ := hp.pow (n := m); omega
        have h1 : 2 ≤ (p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1) := by
          have : 1 ≤ p ^ (m - e) + p ^ ((m - e) / 2) := Nat.add_pos_left (Nat.pow_pos hp_pos) _
          nlinarith
        exact Nat.div_pos h1 (by decide)
      obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos1
      have hT1 : sumT p k (zetaP p) lam a b = v1 := (Finset.mem_filter.mp hab).2
      have hwt : hammingNorm (codewordC (p := p) m k pi a b) = w1 := (hwt_iff_w1 a b).mpr hT1
      refine ⟨codewordC (p := p) m k pi a b, ⟨(a, b), rfl⟩, ?_, hwt⟩
      intro h0; rw [h0, hammingNorm_zero] at hwt; omega
  have henum : weightEnum (codeC (p := p) m k pi) =
      1 +
      Polynomial.C (((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2) * Polynomial.X ^ w1 +
      Polynomial.C ((p ^ m - p ^ (m - e) + 1) * (p ^ m - 1)) * Polynomial.X ^ w2 +
      Polynomial.C (((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2) * Polynomial.X ^ w3 := by
    let eC : (F × F) ≃ (codeC (p := p) m k pi) := (LinearEquiv.ofInjective (codewordCLinearMap (p := p) m k pi) hinj).toEquiv
    have hrew : weightEnum (codeC (p := p) m k pi) =
        ∑ ab : F × F, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) := by
      dsimp only [weightEnum]
      let : Fintype (codeC (p := p) m k pi) := Fintype.ofFinite (codeC (p := p) m k pi)
      exact (Fintype.sum_equiv eC (fun ab => (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)))
        (fun c => (Polynomial.X : Polynomial ℕ) ^ (hammingNorm c.1)) (fun _ => rfl)).symm
    rw [hrew]
    set W0 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = 0)
    set W1 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = w1)
    set W2 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = w2)
    set W3 := Finset.univ.filter (fun ab : F × F => hammingNorm (codewordC (p := p) m k pi ab.1 ab.2) = w3)
    have hW0 : W0.card = 1 := by
      have : W0 = Finset.univ.filter (fun ab : F × F => sumT p k (zetaP p) lam ab.1 ab.2 = v0) := by
        ext ⟨a, b⟩; simp [W0, hwt_iff_0]
      rw [this, hc0]
    have hW1 : W1.card = ((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2 := by
      have : W1 = Finset.univ.filter (fun ab : F × F => sumT p k (zetaP p) lam ab.1 ab.2 = v1) := by
        ext ⟨a, b⟩; simp [W1, hwt_iff_w1]
      rw [this, hc1]
    have hW2 : W2.card = (p ^ m - p ^ (m - e) + 1) * (p ^ m - 1) := by
      have : W2 = Finset.univ.filter (fun ab : F × F => sumT p k (zetaP p) lam ab.1 ab.2 = 0) := by
        ext ⟨a, b⟩; simp [W2, hwt_iff_w2]
      rw [this, hcz]
    have hW3 : W3.card = ((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2 := by
      have : W3 = Finset.univ.filter (fun ab : F × F => sumT p k (zetaP p) lam ab.1 ab.2 = -v1) := by
        ext ⟨a, b⟩; simp [W3, hwt_iff_w3]
      rw [this, hcm1]
    have hw_lt1 : w1 < w2 := by
      have hpos : 0 < (p - 1) * p ^ ((m + e - 2) / 2) := Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
      dsimp [w1, w2]; omega
    have hw_lt2 : w2 < w3 := by
      have hpos : 0 < (p - 1) * p ^ ((m + e - 2) / 2) := Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
      dsimp [w2, w3]; omega
    have hall : (Finset.univ : Finset (F × F)) = W0 ∪ W1 ∪ W2 ∪ W3 := by
      ext ⟨a, b⟩
      simp only [W0, W1, W2, W3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases hab : (a, b) = (0, 0)
      · left; left; left; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        change hammingNorm (codewordCLinearMap (p := p) m k pi 0) = 0; rw [map_zero, hammingNorm_zero]
      · rcases hwt_nz a b hab with h | h | h <;> tauto
    have hd1 : Disjoint W0 W1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hd2 : Disjoint (W0 ∪ W1) W2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
    have hd3 : Disjoint (W0 ∪ W1 ∪ W2) W3 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
              Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩,
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
    rw [hall, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    have hS0 : ∑ ab ∈ W0, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) = 1 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2, pow_zero]),
          Finset.sum_const, hW0, one_smul]
    have hS1 : ∑ ab ∈ W1, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) =
        Polynomial.C (((p ^ (m - e) + p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2) * Polynomial.X ^ w1 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2]),
          Finset.sum_const, hW1, nsmul_eq_mul]
      simp
    have hS2 : ∑ ab ∈ W2, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) =
        Polynomial.C ((p ^ m - p ^ (m - e) + 1) * (p ^ m - 1)) * Polynomial.X ^ w2 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2]),
          Finset.sum_const, hW2, nsmul_eq_mul]
      simp
    have hS3 : ∑ ab ∈ W3, (Polynomial.X : Polynomial ℕ) ^ (hammingNorm (codewordC (p := p) m k pi ab.1 ab.2)) =
        Polynomial.C (((p ^ (m - e) - p ^ ((m - e) / 2)) * (p ^ m - 1)) / 2) * Polynomial.X ^ w3 := by
      rw [Finset.sum_congr rfl (fun ab hab => by rw [(Finset.mem_filter.mp hab).2]),
          Finset.sum_const, hW3, nsmul_eq_mul]
      simp
    rw [hS0, hS1, hS2, hS3]
  exact ⟨codeC_isCyclic hp hm hF hpi, hdimC, hmin, henum⟩


/-!
## Helpers for Section 3 Examples and Griesmer Bound
-/

/-- The constant term of any linear code's weight enumerator is 1 (only the zero codeword has weight 0). -/
lemma weightEnum_coeff_zero {p n : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    (weightEnum C).coeff 0 = 1 := by
  classical
  dsimp only [weightEnum]
  let : Fintype C := Fintype.ofFinite C
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ c : C, ((Polynomial.X : Polynomial ℕ) ^ hammingNorm c.1).coeff 0 =
      if c = 0 then 1 else 0 := by
    intro c
    rw [Polynomial.coeff_X_pow]
    by_cases hc : c = 0
    · subst hc
      simp only [ZeroMemClass.coe_zero, hammingNorm_zero, ↓reduceIte]
    · have hnz : c.1 ≠ 0 := fun h => hc (Subtype.ext h)
      have hne : 0 ≠ hammingNorm c.1 := by
        intro h0
        exact hnz (hammingNorm_eq_zero.mp h0.symm)
      simp only [hc, hne, ↓reduceIte]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (0 : C)]
  simp

/-- Existence of a finite field of cardinality p^m together with a primitive element of order p^m - 1. -/
lemma exists_field_and_primitive (p m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod p) F) (pi : F),
      Fintype.card F = p ^ m ∧ IsPrimitiveRoot pi (p ^ m - 1) := by
  let : DecidableEq (GaloisField p m) := Classical.decEq _
  let : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne']
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p m)ˣ)
  have hord_g : orderOf g = Fintype.card (GaloisField p m)ˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hcard_u : Fintype.card (GaloisField p m)ˣ = p ^ m - 1 := by
    rw [Fintype.card_units, hcard]
  have hprim : IsPrimitiveRoot (g : GaloisField p m) (p ^ m - 1) := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hord_g, hcard_u]
  exact ⟨GaloisField p m, inferInstance, inferInstance, inferInstance, (g : GaloisField p m), hcard, hprim⟩

/-- The constant term of 1 + a^b + c X^e + d X^f (with a > 0) is strictly greater than 1. -/
lemma coeff_zero_printed_we_ne_one (a b c d e f : ℕ) (ha : 0 < a) :
    (1 + Polynomial.C (a ^ b) + Polynomial.C c * Polynomial.X ^ e + Polynomial.C d * Polynomial.X ^ f).coeff 0 ≠ 1 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, ↓reduceIte, Polynomial.coeff_C_zero,
    Polynomial.coeff_C_mul_X_pow]
  have hpos : 0 < a ^ b := Nat.pow_pos ha
  omega

/-!
## Claim 10: Example 3.8 as printed (FALSE — prints 312^15 without x)
-/

/-- Example 3.8 as printed (lines 615-623): p=3, m=3, k=2, [26, 6, 15] optimal code
    with printed weight enumerator 1 + 312^15 + 260 x^18 + 156 x^21. -/
def claim_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 27 →
    ∀ (pi : F), IsPrimitiveRoot pi 26 →
      let C := codeC (p := 3) 3 2 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 3) C = 6 ∧
      HasMinDist C 15 ∧
      IsOptimalLinearCode C 15 ∧
      weightEnum C =
        1 + Polynomial.C (312 ^ 15) +
        Polynomial.C 260 * Polynomial.X ^ 18 +
        Polynomial.C 156 * Polynomial.X ^ 21

/-- Refutation of Example 3.8 as printed (claim_10): constant term is 1, not 1 + 312^15. -/
theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, _, _, _, pi, hF, hpi⟩ := exists_field_and_primitive 3 3 (by decide)
  have hres := h F hF pi hpi
  have hwe := congr_arg (fun P : Polynomial ℕ => P.coeff 0) hres.2.2.2.2
  rw [weightEnum_coeff_zero] at hwe
  exact coeff_zero_printed_we_ne_one 312 15 260 156 18 21 (by decide) hwe.symm

/-!
## Claim 11: Example 3.9 as printed (FALSE — prints dim 6 instead of 10 AND 21780^153 without x)
-/

/-- Example 3.9 as printed (lines 631-639): p=3, m=5, k=4, printed [242, 6, 153] code
    with printed weight enumerator 1 + 21780^153 + 19844 x^162 + 17424 x^171. -/
def claim_11 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 243 →
    ∀ (pi : F), IsPrimitiveRoot pi 242 →
      let C := codeC (p := 3) 5 4 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 3) C = 6 ∧
      HasMinDist C 153 ∧
      weightEnum C =
        1 + Polynomial.C (21780 ^ 153) +
        Polynomial.C 19844 * Polynomial.X ^ 162 +
        Polynomial.C 17424 * Polynomial.X ^ 171

/-- Refutation of Example 3.9 as printed (claim_11). -/
theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, _, _, _, pi, hF, hpi⟩ := exists_field_and_primitive 3 5 (by decide)
  have hres := h F hF pi hpi
  have hwe := congr_arg (fun P : Polynomial ℕ => P.coeff 0) hres.2.2.2
  rw [weightEnum_coeff_zero] at hwe
  exact coeff_zero_printed_we_ne_one 21780 153 19844 17424 162 171 (by decide) hwe.symm

/-!
## Claim 12: Example 3.10 as printed (FALSE — prints 3720^90 without x)
-/

/-- Example 3.10 as printed (lines 642-648): p=5, m=3, k=2, [124, 6, 90] code
    with printed weight enumerator 1 + 3720^90 + 9424 x^100 + 2480 x^110. -/
def claim_12 : Prop :=
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 5) F],
    Fintype.card F = 125 →
    ∀ (pi : F), IsPrimitiveRoot pi 124 →
      let C := codeC (p := 5) 3 2 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 5) C = 6 ∧
      HasMinDist C 90 ∧
      weightEnum C =
        1 + Polynomial.C (3720 ^ 90) +
        Polynomial.C 9424 * Polynomial.X ^ 100 +
        Polynomial.C 2480 * Polynomial.X ^ 110

/-- Refutation of Example 3.10 as printed (claim_12). -/
theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨F, _, _, _, pi, hF, hpi⟩ := exists_field_and_primitive 5 3 (by decide)
  have hres := h F hF pi hpi
  have hwe := congr_arg (fun P : Polynomial ℕ => P.coeff 0) hres.2.2.2
  rw [weightEnum_coeff_zero] at hwe
  exact coeff_zero_printed_we_ne_one 3720 90 9424 2480 100 110 (by decide) hwe.symm

/-!
## Claim 14: Example 3.12 as printed (FALSE — prints 32760^432 without x)
-/

/-- Example 3.12 as printed (lines 702-707): p=3, m=6, k=2, [728, 12, 432] code
    with printed weight enumerator 1 + 32760^432 + 472472 x^486 + 26208 x^540. -/
def claim_14 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 729 →
    ∀ (pi : F), IsPrimitiveRoot pi 728 →
      let C := codeC (p := 3) 6 2 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 3) C = 12 ∧
      HasMinDist C 432 ∧
      weightEnum C =
        1 + Polynomial.C (32760 ^ 432) +
        Polynomial.C 472472 * Polynomial.X ^ 486 +
        Polynomial.C 26208 * Polynomial.X ^ 540

/-- Refutation of Example 3.12 as printed (claim_14). -/
theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, _, _, _, pi, hF, hpi⟩ := exists_field_and_primitive 3 6 (by decide)
  have hres := h F hF pi hpi
  have hwe := congr_arg (fun P : Polynomial ℕ => P.coeff 0) hres.2.2.2
  rw [weightEnum_coeff_zero] at hwe
  exact coeff_zero_printed_we_ne_one 32760 432 472472 26208 486 540 (by decide) hwe.symm

/-!
## Claim 15: Example 3.13 as printed (FALSE — prints 1860^80 without x)
-/

/-- Example 3.13 as printed (lines 710-715): p=5, m=3, k=1, [124, 6, 80] code
    with printed weight enumerator 1 + 1860^80 + 12524 x^100 + 1240 x^120. -/
def claim_15 : Prop :=
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 5) F],
    Fintype.card F = 125 →
    ∀ (pi : F), IsPrimitiveRoot pi 124 →
      let C := codeC (p := 5) 3 1 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 5) C = 6 ∧
      HasMinDist C 80 ∧
      weightEnum C =
        1 + Polynomial.C (1860 ^ 80) +
        Polynomial.C 12524 * Polynomial.X ^ 100 +
        Polynomial.C 1240 * Polynomial.X ^ 120

/-- Refutation of Example 3.13 as printed (claim_15). -/
theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨F, _, _, _, pi, hF, hpi⟩ := exists_field_and_primitive 5 3 (by decide)
  have hres := h F hF pi hpi
  have hwe := congr_arg (fun P : Polynomial ℕ => P.coeff 0) hres.2.2.2
  rw [weightEnum_coeff_zero] at hwe
  exact coeff_zero_printed_we_ne_one 1860 80 12524 1240 100 120 (by decide) hwe.symm

/-!
## Claim 16: Example 3.14 as printed (FALSE — double error: min dist 12879 vs 12636 AND 7439796^12636)
-/

/-- Example 3.14 as printed (lines 722-727): p=3, m=9, k=3, printed [19682, 18, 12879] code
    with printed weight enumerator 1 + 7439796^12636 + 373072310 x^13122 + 6908382 x^13608. -/
def claim_16 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 19683 →
    ∀ (pi : F), IsPrimitiveRoot pi 19682 →
      let C := codeC (p := 3) 9 3 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 3) C = 18 ∧
      HasMinDist C 12879 ∧
      weightEnum C =
        1 + Polynomial.C (7439796 ^ 12636) +
        Polynomial.C 373072310 * Polynomial.X ^ 13122 +
        Polynomial.C 6908382 * Polynomial.X ^ 13608

/-- Refutation of Example 3.14 as printed (claim_16). -/
theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, _, _, _, pi, hF, hpi⟩ := exists_field_and_primitive 3 9 (by decide)
  have hres := h F hF pi hpi
  have hwe := congr_arg (fun P : Polynomial ℕ => P.coeff 0) hres.2.2.2
  rw [weightEnum_coeff_zero] at hwe
  exact coeff_zero_printed_we_ne_one 7439796 12636 373072310 6908382 13122 13608 (by decide) hwe.symm

/-!
## Griesmer Bound (for proving optimality of [26, 6, 15] in Example 3.8 intended)
-/

/-- Ceiling division composition: ceil(ceil(d / a) / b) = ceil(d / (a * b)). -/
lemma ceil_div_div (d a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((d + a - 1) / a + b - 1) / b = (d + a * b - 1) / (a * b) := by
  cases d with
  | zero =>
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have h1 : (0 + a - 1) / a = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : (0 + a * b - 1) / (a * b) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, h3]
  | succ m =>
    have h1 : (m + 1 + a - 1) / a = m / a + 1 := by
      rw [show m + 1 + a - 1 = m + a by omega, Nat.add_div_right _ ha]
    have h2 : (m / a + 1 + b - 1) / b = m / a / b + 1 := by
      rw [show m / a + 1 + b - 1 = m / a + b by rw [add_assoc, add_comm 1 b, ← add_assoc, Nat.add_sub_cancel],
          Nat.add_div_right _ hb]
    have h3 : (m + 1 + a * b - 1) / (a * b) = m / (a * b) + 1 := by
      rw [show m + 1 + a * b - 1 = m + a * b by rw [add_assoc, add_comm 1 (a * b), ← add_assoc, Nat.add_sub_cancel],
          Nat.add_div_right _ (Nat.mul_pos ha hb)]
    rw [h1, h2, h3, Nat.div_div_eq_div_mul]

/-- Double-counting identity for the residual code step in the Griesmer bound. -/
lemma griesmer_sum_weights {p n d : ℕ} [Fact p.Prime] (c x : Fin n → ZMod p)
    (hc_wt : hammingNorm c = d) :
    ∑ a : ZMod p, hammingNorm (x - a • c) =
      p * ((Finset.univ.filter (fun i : Fin n => c i = 0)).filter (fun i => x i ≠ 0)).card + (p - 1) * d := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => c i = 0)
  have hrew : ∀ a : ZMod p, hammingNorm (x - a • c) =
      ∑ i : Fin n, if (x - a • c) i ≠ 0 then 1 else 0 := fun a => by
    dsimp only [hammingNorm]; rw [Finset.card_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hsplit : ∑ i : Fin n, ∑ a : ZMod p, (if (x - a • c) i ≠ 0 then 1 else 0) =
      (∑ i ∈ S, ∑ a : ZMod p, (if (x - a • c) i ≠ 0 then 1 else 0)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0),
        ∑ a : ZMod p, (if (x - a • c) i ≠ 0 then 1 else 0)) := by
    have hu : (Finset.univ : Finset (Fin n)) = S ∪ Finset.univ.filter (fun i : Fin n => c i ≠ 0) := by
      ext i; simp only [S, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact eq_or_ne (c i) 0
    have hdisj : Disjoint S (Finset.univ.filter (fun i : Fin n => c i ≠ 0)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    conv_lhs => rw [hu, Finset.sum_union hdisj]
  rw [hsplit]
  congr 1
  · have hS_term : ∀ i ∈ S, ∑ a : ZMod p, (if (x - a • c) i ≠ 0 then 1 else 0) =
        if x i ≠ 0 then p else 0 := by
      intro i hi
      have hci : c i = 0 := (Finset.mem_filter.mp hi).2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hci, mul_zero, sub_zero]
      by_cases hx : x i ≠ 0
      · simp [hx, ZMod.card]
      · simp [hx]
    rw [Finset.sum_congr rfl hS_term, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_comm]
  · have hSc_term : ∀ i ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0),
        ∑ a : ZMod p, (if (x - a • c) i ≠ 0 then 1 else 0) = p - 1 := by
      intro i hi
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [← Finset.card_filter]
      have hfilt : (Finset.univ.filter (fun a : ZMod p => (x - a • c) i ≠ 0)) =
          Finset.univ.erase (x i * (c i)⁻¹) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, ne_eq]
        constructor
        · intro hne heq; apply hne
          rw [heq, mul_assoc, inv_mul_cancel₀ hci, mul_one, sub_self]
        · intro hne heq; apply hne
          have h1 : a * c i = x i := (sub_eq_zero.mp heq).symm
          rw [← h1, mul_assoc, mul_inv_cancel₀ hci, mul_one]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [Finset.sum_congr rfl hSc_term, Finset.sum_const, smul_eq_mul, mul_comm]
    change (p - 1) * hammingNorm c = (p - 1) * d
    rw [hc_wt]

/-- The Griesmer bound for any [n, k, d] linear code over GF(p). -/
lemma griesmer_bound {p : ℕ} [Fact p.Prime] :
    ∀ (k n d : ℕ) (C : Submodule (ZMod p) (Fin n → ZMod p)),
      Module.finrank (ZMod p) C = k →
      HasMinDist C d →
      ∑ i ∈ Finset.range k, (d + p ^ i - 1) / p ^ i ≤ n := by
  intro k
  induction k with
  | zero =>
    intro n d C hk hd
    simp
  | succ k ih =>
    intro n d C hk hd
    classical
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    obtain ⟨c, hcC, hc_ne, hc_wt⟩ := hd.2
    have hd_pos : 0 < d := by
      rw [← hc_wt]
      by_contra h0
      have hwt0 : hammingNorm c = 0 := by omega
      exact hc_ne (hammingNorm_eq_zero.mp hwt0)
    have hd_le_n : d ≤ n := by
      rw [← hc_wt]
      exact (Finset.card_le_univ _).trans (by simp)
    -- Complement of support of c
    let S : Finset (Fin n) := Finset.univ.filter (fun i => c i = 0)
    have hScard : S.card = n - d := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => c i ≠ 0)
      have h1 : (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card = d := hc_wt
      have h2 : (Finset.univ.filter (fun i : Fin n => ¬ (c i ≠ 0))) = S := by
        ext i; simp [S]
      rw [h1, h2, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    -- Restriction linear map res : C → (S → ZMod p)
    let res : C →ₗ[ZMod p] (S → ZMod p) :=
      { toFun := fun x i => x.1 i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Kernel of res has dimension 1 (spanned by c)
    have hker_le : LinearMap.ker res ≤ Submodule.span (ZMod p) ({⟨c, hcC⟩} : Set C) := by
      intro x hx
      have hne_i : ∃ i0 : Fin n, c i0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc_ne (funext hall)
      obtain ⟨i0, hi0⟩ := hne_i
      let r : ZMod p := x.1 i0 * (c i0)⁻¹
      have hyC : x.1 - r • c ∈ C := C.sub_mem x.2 (C.smul_mem r hcC)
      have hy_zero : x.1 - r • c = 0 := by
        by_contra hynz
        have hge : d ≤ hammingNorm (x.1 - r • c) := hd.1 _ hyC hynz
        have hsub : Finset.univ.filter (fun i : Fin n => (x.1 - r • c) i ≠ 0) ⊆
            (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).erase i0 := by
          intro i hi
          have hne : (x.1 - r • c) i ≠ 0 := (Finset.mem_filter.mp hi).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · rintro rfl
            apply hne
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r, mul_assoc, inv_mul_cancel₀ hi0, mul_one, sub_self]
          · intro hci
            apply hne
            have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
            have hxi : x.1 i = 0 := congr_fun hx ⟨i, hiS⟩
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxi, hci, mul_zero, sub_self]
        have hlt : hammingNorm (x.1 - r • c) < d := by
          have hc1 : (Finset.univ.filter (fun i : Fin n => (x.1 - r • c) i ≠ 0)).card ≤
              ((Finset.univ.filter (fun i : Fin n => c i ≠ 0)).erase i0).card := Finset.card_le_card hsub
          have hi0_mem : i0 ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
          rw [Finset.card_erase_of_mem hi0_mem] at hc1
          change (Finset.univ.filter (fun i : Fin n => (x.1 - r • c) i ≠ 0)).card < d
          change (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card = d at hc_wt
          omega
        omega
      have hx_eq : x = r • (⟨c, hcC⟩ : C) := Subtype.ext (sub_eq_zero.mp hy_zero)
      rw [hx_eq]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
    have hc_mem_ker : (⟨c, hcC⟩ : C) ∈ LinearMap.ker res := by
      ext ⟨i, hi⟩
      exact (Finset.mem_filter.mp hi).2
    have hker_eq : LinearMap.ker res = Submodule.span (ZMod p) ({⟨c, hcC⟩} : Set C) :=
      le_antisymm hker_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc_mem_ker))
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker res) = 1 := by
      rw [hker_eq]
      exact finrank_span_singleton (show (⟨c, hcC⟩ : C) ≠ 0 from fun h => hc_ne (congr_arg Subtype.val h))
    have hrange_dim : Module.finrank (ZMod p) (LinearMap.range res) = k := by
      have h1 := LinearMap.finrank_range_add_finrank_ker res
      rw [hk, hker_dim] at h1
      omega
    -- If k = 0, then range 1 sum is just d ≤ n
    cases k with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.add_sub_cancel, Nat.div_one]
      exact hd_le_n
    | succ k' =>
      -- Residual code D' in Fin (n - d) → ZMod p via equivalence eS : S ≃ Fin (n - d)
      let eS : S ≃ Fin (n - d) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
      let iso : (S → ZMod p) ≃ₗ[ZMod p] (Fin (n - d) → ZMod p) :=
        LinearEquiv.funCongrLeft (ZMod p) (ZMod p) eS.symm
      let D' : Submodule (ZMod p) (Fin (n - d) → ZMod p) := (LinearMap.range res).map iso.toLinearMap
      have hD'_dim : Module.finrank (ZMod p) D' = k' + 1 := by
        rw [LinearEquiv.finrank_map_eq, hrange_dim]
      -- Lower bound: every nonzero codeword of D' has weight ≥ ceil(d / p)
      have hD'_wt : ∀ y ∈ D', y ≠ 0 → (d + p - 1) / p ≤ hammingNorm y := by
        intro y hyD hy_ne
        obtain ⟨z, ⟨x, rfl⟩, rfl⟩ := hyD
        -- Weight of iso (res x) equals weight of res x
        have hwt_iso : hammingNorm (iso (res x)) = (S.filter (fun i => x.1 i ≠ 0)).card := by
          have h1 : hammingNorm (iso (res x)) =
              (Finset.univ.filter (fun j : S => x.1 j.1 ≠ 0)).card := by
            dsimp only [hammingNorm]
            refine Finset.card_bij (fun i _ => eS.symm i) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro i1 _ i2 _ heq; exact eS.symm.injective heq
            · intro j hj
              refine ⟨eS j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eS.symm_apply_apply j⟩
              simpa [iso, res] using (Finset.mem_filter.mp hj).2
          rw [h1]
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩
          · intro j1 _ j2 _ heq; exact Subtype.ext heq
          · intro i hi
            obtain ⟨hiS, hxi⟩ := Finset.mem_filter.mp hi
            exact ⟨⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, rfl⟩
        -- Every x.1 - a • c is nonzero since its restriction to S is res x ≠ 0
        have hresx_ne : res x ≠ 0 := fun h => hy_ne (by rw [h, map_zero])
        have hge_all : ∀ a : ZMod p, d ≤ hammingNorm (x.1 - a • c) := by
          intro a
          have hmem : x.1 - a • c ∈ C := C.sub_mem x.2 (C.smul_mem a hcC)
          have hnz : x.1 - a • c ≠ 0 := by
            intro h0
            apply hresx_ne
            ext ⟨i, hiS⟩
            have hci : c i = 0 := (Finset.mem_filter.mp hiS).2
            have hi0 : (x.1 - a • c) i = 0 := congr_fun h0 i
            simpa [res, hci] using hi0
          exact hd.1 _ hmem hnz
        -- Sum over a : ZMod p
        have hsum_le : p * d ≤ ∑ a : ZMod p, hammingNorm (x.1 - a • c) := by
          calc p * d = ∑ _a : ZMod p, d := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
            _ ≤ ∑ a : ZMod p, hammingNorm (x.1 - a • c) := Finset.sum_le_sum (fun a _ => hge_all a)
        -- Double count ∑ a, hammingNorm (x - a • c) = p * wt(res x) + (p - 1) * d
        have hsum_eq := griesmer_sum_weights c x.1 hc_wt
        change (d + p - 1) / p ≤ hammingNorm (iso (res x))
        rw [hwt_iso]
        have hpd : d ≤ p * (S.filter (fun i => x.1 i ≠ 0)).card := by
          have : p * d ≤ p * (S.filter (fun i => x.1 i ≠ 0)).card + (p - 1) * d := hsum_le.trans_eq hsum_eq
          have hsub : p * d = (p - 1) * d + d := by
            have := Nat.sub_add_cancel hp_pos
            nlinarith
          omega
        exact (Nat.div_le_iff_le_mul_add_pred hp_pos).mpr (by omega)
      -- Pick actual minimum distance d' of D' (exists since finrank D' = k' + 1 ≥ 1)
      have hD'_nonempty : (Finset.univ.filter (fun y : Fin (n - d) → ZMod p => y ∈ D' ∧ y ≠ 0)).Nonempty := by
        have hpos : 0 < Module.finrank (ZMod p) D' := by omega
        have hnt : Nontrivial D' := Module.nontrivial_of_finrank_pos hpos
        obtain ⟨y, hy⟩ := exists_ne (0 : D')
        exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, fun h => hy (Subtype.ext h)⟩⟩
      let wts := (Finset.univ.filter (fun y : Fin (n - d) → ZMod p => y ∈ D' ∧ y ≠ 0)).image hammingNorm
      have hwts_ne : wts.Nonempty := hD'_nonempty.image hammingNorm
      let d' := wts.min' hwts_ne
      have hd'_mem : d' ∈ wts := Finset.min'_mem wts hwts_ne
      obtain ⟨y0, hy0_filt, hy0_wt⟩ := Finset.mem_image.mp hd'_mem
      obtain ⟨hy0D, hy0_ne⟩ := (Finset.mem_filter.mp hy0_filt).2
      have hHasMin_D' : HasMinDist D' d' := by
        refine ⟨fun y hyD hy_ne => ?_, ⟨y0, hy0D, hy0_ne, hy0_wt⟩⟩
        exact Finset.min'_le wts (hammingNorm y)
          (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyD, hy_ne⟩, rfl⟩)
      have hceil_le_d' : (d + p - 1) / p ≤ d' := by
        rw [← hy0_wt]; exact hD'_wt y0 hy0D hy0_ne
      -- Apply induction hypothesis to D'
      have hIH := ih (n - d) d' D' hD'_dim hHasMin_D'
      have hmono : ∑ i ∈ Finset.range (k' + 1), (d + p ^ (i + 1) - 1) / p ^ (i + 1) ≤
          ∑ i ∈ Finset.range (k' + 1), (d' + p ^ i - 1) / p ^ i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [pow_succ', ← ceil_div_div d p (p ^ i) hp_pos (Nat.pow_pos hp_pos)]
        exact Nat.div_le_div_right (by omega)
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one]
      have hsum_le_nd : ∑ i ∈ Finset.range (k' + 1), (d + p ^ (i + 1) - 1) / p ^ (i + 1) ≤ n - d :=
        hmono.trans hIH
      omega


/-!
## Section 4 Helpers: Dual Codes, Parity-Check Characterization, and Sphere Packing
-/

/-- The dual of a cyclic code is cyclic. -/
lemma dualCode_isCyclic {p n : ℕ} [Fact p.Prime] {C : Submodule (ZMod p) (Fin n → ZMod p)}
    (hC : IsCyclicCode C) : IsCyclicCode (dualCode C) := by
  intro d hd c hc
  by_cases hn : n = 0
  · subst hn; simp
  · have hN : 0 < n := Nat.pos_of_ne_zero hn
    have hbij : Function.Bijective (fun x : C => (⟨cyclicShift x.1, hC x.1 x.2⟩ : C)) := by
      let : Fintype C := Fintype.ofFinite C
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro x y hxy
      apply Subtype.ext
      funext i
      have hidx : ((i.1 + 1) % n + n - 1) % n = i.1 := by
        by_cases hi : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hi]
          have h1 : i.1 + 1 + n - 1 = i.1 + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have hi_eq : i.1 + 1 = n := by omega
          rw [hi_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      have hev := congr_fun (congr_arg Subtype.val hxy) ⟨(i.1 + 1) % n, Nat.mod_lt _ hN⟩
      simp only [cyclicShift] at hev
      have hfin : (⟨((i.1 + 1) % n + n - 1) % n, Nat.mod_lt _ hN⟩ : Fin n) = i := Fin.ext hidx
      simpa only [hfin] using hev
    obtain ⟨c0, hc0⟩ := hbij.2 ⟨c, hc⟩
    have hc_eq : c = cyclicShift c0.1 := (congr_arg Subtype.val hc0).symm
    rw [hc_eq]
    let σ : Fin n ≃ Fin n :=
      { toFun := fun i => ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hN⟩
        invFun := fun i => ⟨(i.1 + 1) % n, Nat.mod_lt _ hN⟩
        left_inv := fun i => Fin.ext (by
          dsimp only
          by_cases hi : i.1 = 0
          · rw [hi, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega), Nat.sub_add_cancel hN, Nat.mod_self]
          · have h1 : i.1 + n - 1 = (i.1 - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < n by omega),
                Nat.sub_add_cancel (show 1 ≤ i.1 by omega), Nat.mod_eq_of_lt i.2])
        right_inv := fun i => Fin.ext (by
          dsimp only
          by_cases hi : i.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hi]
            have h1 : i.1 + 1 + n - 1 = i.1 + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have hi_eq : i.1 + 1 = n := by omega
            rw [hi_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega) }
    have hsum : ∑ i : Fin n, cyclicShift c0.1 i * cyclicShift d i =
        ∑ j : Fin n, c0.1 j * d j :=
      Fintype.sum_equiv σ (fun i => cyclicShift c0.1 i * cyclicShift d i) (fun j => c0.1 j * d j) (fun _ => rfl)
    rw [hsum]
    exact hd c0.1 c0.2

/-- Dimension of the Euclidean dual code: dim(C^perp) = n - dim(C). -/
lemma finrank_dualCode {p n : ℕ} [Fact p.Prime] (C : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) (dualCode C) = n - Module.finrank (ZMod p) C := by
  -- Define dot-product map φ : (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) C
  let dotFull : (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (Fin n → ZMod p) :=
    { toFun := fun d =>
        { toFun := fun v => ∑ i : Fin n, v i * d i
          map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r v => by simp [mul_assoc, Finset.mul_sum] }
      map_add' := fun d1 d2 => by apply LinearMap.ext; intro v; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r d => by
        apply LinearMap.ext; intro v
        change ∑ i : Fin n, v i * (r * d i) = r * ∑ i : Fin n, v i * d i
        have h1 : ∀ i : Fin n, v i * (r * d i) = r * (v i * d i) := fun i => by ring
        simp_rw [h1, ← Finset.mul_sum] }
  have hdot_inj : Function.Injective dotFull := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    funext i
    have hi := congr_arg (fun f : Module.Dual (ZMod p) (Fin n → ZMod p) => f (Pi.single i 1)) hd
    simp only [dotFull, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [Pi.single_eq_same] using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  have hdot_surj : Function.Surjective dotFull := by
    have hcard : Module.finrank (ZMod p) (Fin n → ZMod p) =
        Module.finrank (ZMod p) (Module.Dual (ZMod p) (Fin n → ZMod p)) :=
      (Subspace.dual_finrank_eq).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp hdot_inj
  -- Restriction map res : Dual (Fin n → ZMod p) → Dual C is surjective via linear left inverse of C.subtype
  let res : Module.Dual (ZMod p) (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) C :=
    { toFun := fun f => f.comp C.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_surj : Function.Surjective res := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective C.subtype (Submodule.ker_subtype C)
    intro f
    refine ⟨f.comp g, ?_⟩
    ext x
    change f (g (C.subtype x)) = f x
    have hx : g (C.subtype x) = x := LinearMap.congr_fun hg x
    rw [hx]
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) C := res.comp dotFull
  have hφ_surj : Function.Surjective φ := hres_surj.comp hdot_surj
  have hker : LinearMap.ker φ = dualCode C := by
    ext d
    simp only [LinearMap.mem_ker, dualCode, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hd c hc
      exact LinearMap.congr_fun hd ⟨c, hc⟩
    · intro hd
      ext ⟨c, hc⟩
      exact hd c hc
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, hker, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  omega

/-- Parity-check characterization of dualCode (codeC m k pi). -/
lemma mem_dualCode_codeC_iff {p m k : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {pi : F} (d : Fin (p ^ m - 1) → ZMod p) :
    d ∈ dualCode (codeC (p := p) m k pi) ↔
      (∑ t : Fin (p ^ m - 1), algebraMap (ZMod p) F (d t) * (-pi) ^ (t : ℕ) = 0) ∧
      (∑ t : Fin (p ^ m - 1), algebraMap (ZMod p) F (d t) * pi ^ (((p ^ k + 1) / 2) * (t : ℕ)) = 0) := by
  set u := (p ^ k + 1) / 2
  set S1 : F := ∑ t : Fin (p ^ m - 1), algebraMap (ZMod p) F (d t) * (-pi) ^ (t : ℕ)
  set S2 : F := ∑ t : Fin (p ^ m - 1), algebraMap (ZMod p) F (d t) * pi ^ (u * (t : ℕ))
  have hdot : ∀ a b : F,
      ∑ t : Fin (p ^ m - 1), codewordC (p := p) m k pi a b t * d t =
        Algebra.trace (ZMod p) F (a * S1 + b * S2) := by
    intro a b
    have hterm : ∀ t : Fin (p ^ m - 1),
        codewordC (p := p) m k pi a b t * d t =
          Algebra.trace (ZMod p) F (algebraMap (ZMod p) F (d t) * (a * (-pi) ^ (t : ℕ) + b * pi ^ (u * (t : ℕ)))) := by
      intro t
      rw [mul_comm, codewordC, ← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]
    simp_rw [hterm, ← map_sum]
    congr 1
    simp only [S1, S2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  constructor
  · intro hd
    have hall : ∀ a b : F, Algebra.trace (ZMod p) F (a * S1 + b * S2) = 0 := by
      intro a b
      rw [← hdot a b]
      exact hd (codewordC (p := p) m k pi a b) ⟨(a, b), rfl⟩
    have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
    have hsurj := Algebra.trace_surjective (ZMod p) F
    obtain ⟨x0, hx0⟩ := hsurj 1
    constructor
    · by_contra hS1
      have h0 := hall (x0 * S1⁻¹) 0
      rw [zero_mul, add_zero, mul_assoc, inv_mul_cancel₀ hS1, mul_one, hx0] at h0
      exact one_ne_zero h0
    · by_contra hS2
      have h0 := hall 0 (x0 * S2⁻¹)
      rw [zero_mul, zero_add, mul_assoc, inv_mul_cancel₀ hS2, mul_one, hx0] at h0
      exact one_ne_zero h0
  · rintro ⟨hS1, hS2⟩ c ⟨⟨a, b⟩, rfl⟩
    change ∑ t : Fin (p ^ m - 1), codewordC (p := p) m k pi a b t * d t = 0
    rw [hdot a b, hS1, hS2, mul_zero, mul_zero, add_zero, map_zero]

/-!
## Claim 17: Theorem 4.1 as printed (FALSE — fails at m=9, k=6, e=3, s=3 via weight-3 dual codeword!)
-/

/-- Theorem 4.1 as printed (Section 4, lines 741-744): claims for p=3, k even, e odd,
    C^perp is an optimal ternary [3^m-1, 3^m-1-2m, 4] code. -/
def claim_17 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Even k → Odd e →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
      Fintype.card F = 3 ^ m →
      ∀ (pi : F), IsPrimitiveRoot pi (3 ^ m - 1) →
        let D := dualCode (codeC (p := 3) m k pi)
        IsCyclicCode D ∧
        Module.finrank (ZMod 3) D = 3 ^ m - 1 - 2 * m ∧
        IsOptimalLinearCode D 4

/-- Pure-algebraic refutation of Theorem 4.1 (claim_17) at m=9, k=6 (e=3, s=3):
    constructs an explicit weight-3 codeword in C^perp from a = pi^757 ∈ GF(27) ⊂ GF(3^9). -/
theorem refute_claim_17 : ¬ claim_17 := by
  intro hclaim
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, _, _, _, pi, hF, hpi⟩ := exists_field_and_primitive 3 9 (by decide)
  have hchar : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hres := hclaim 9 6 (by decide) (by decide) ⟨1, by decide⟩ (by decide) ⟨3, by decide⟩ ⟨1, by decide⟩ F hF pi hpi
  have hmin4 : HasMinDist (dualCode (codeC (p := 3) 9 6 pi)) 4 := hres.2.2.1
  -- Set n = 19682 = 26 * 757 and u = (3^6 + 1)/2 = 365
  set n := 3 ^ 9 - 1
  have hn_val : n = 19682 := by decide
  have hpi_ne : pi ≠ 0 := by
    rintro rfl
    have h1 := hpi.pow_eq_one
    rw [zero_pow (by decide : 3 ^ 9 - 1 ≠ 0)] at h1
    exact zero_ne_one h1
  -- Surjectivity of t ↦ pi^t onto F^*
  have hpi_surj : ∀ z : F, z ≠ 0 → ∃ t : Fin n, pi ^ (t : ℕ) = z := by
    set Fs := (Finset.univ : Finset F).filter (· ≠ 0)
    have hpi_mem : ∀ t : Fin n, pi ^ (t : ℕ) ∈ Fs := fun t => by simp [Fs, pow_ne_zero _ hpi_ne]
    have hinj : Function.Injective (fun t : Fin n => (⟨pi ^ (t : ℕ), hpi_mem t⟩ : Fs)) := by
      intro t1 t2 heq
      exact Fin.ext (hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr t1.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr t2.2)) (congr_arg Subtype.val heq))
    have hcard_eq : Fintype.card (Fin n) = Fintype.card Fs := by
      rw [Fintype.card_fin, Fintype.card_coe]
      have h1 : Fs = Finset.univ.erase 0 := by ext x; simp [Fs, ne_eq]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF]
    have hsurj := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩ |>.2
    intro z hz
    obtain ⟨t, ht⟩ := hsurj ⟨z, by simp [Fs, hz]⟩
    exact ⟨t, congr_arg Subtype.val ht⟩
  -- For any t : Fin n, if pi^t is a square then t is even!
  have hsq_even : ∀ t : Fin n, IsSquare (pi ^ (t : ℕ)) → Even (t : ℕ) := by
    rintro t ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact pow_ne_zero _ hpi_ne hr
    obtain ⟨j, hj⟩ := hpi_surj r hr_ne
    rw [← hj, ← pow_two, ← pow_mul] at hr
    have hord : orderOf pi = n := hpi.eq_orderOf.symm
    set tn : ℕ := t.1
    set jn : ℕ := j.1 * 2
    have h1 : pi ^ (tn % n) = pi ^ (jn % n) := by
      rw [← hord, pow_mod_orderOf, pow_mod_orderOf]; exact hr
    have hmod : tn % n = jn % n :=
      hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))) h1
    have hlt : tn % n = tn := Nat.mod_eq_of_lt t.2
    rw [hlt] at hmod
    rw [Nat.even_iff, hmod]
    have h2dvd : 2 ∣ n := by rw [hn_val]; exact ⟨9841, by decide⟩
    have := Nat.mod_mod_of_dvd jn h2dvd
    omega
  -- Element a = pi^757 ∈ GF(27)^* of exact order 26
  set a : F := pi ^ 757
  have ha_ne : a ≠ 0 := pow_ne_zero 757 hpi_ne
  have ha26 : a ^ 26 = 1 := by
    dsimp only [a]; rw [← pow_mul, show 757 * 26 = n by omega]; exact hpi.pow_eq_one
  have ha27 : a ^ 27 = a := by rw [pow_succ, ha26, one_mul]
  have ha_pow_ne1 : ∀ r : ℕ, 0 < r → r < 26 → a ^ r ≠ 1 := by
    intro r hr_pos hr_lt heq
    dsimp only [a] at heq
    rw [← pow_mul] at heq
    have h0 : pi ^ 0 = 1 := pow_zero pi
    have hinj := hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 757 * r < n)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 0 < n))) (heq.trans h0.symm)
    omega
  -- Construct y = a - a⁻¹ and z = -(a + a⁻¹); then 1 + y^2 - z^2 = 0 in char 3!
  set y : F := a - a⁻¹
  set z : F := -(a + a⁻¹)
  have h3zero : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h1 : a = a⁻¹ := sub_eq_zero.mp hy0
    have h2 : a ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel₀ ha_ne]; rw [← h1]
    exact ha_pow_ne1 2 (by decide) (by decide) h2
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 : a = -a⁻¹ := by linear_combination -hz0
    have h2 : a ^ 2 = -1 := by
      have : a * a = a * (-a⁻¹) := congr_arg (a * ·) h1
      rw [← sq, mul_neg, mul_inv_cancel₀ ha_ne] at this; exact this
    have h4 : a ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h2]; norm_num
    exact ha_pow_ne1 4 (by decide) (by decide) h4
  have hsum_zero : (1 : F) + y ^ 2 - z ^ 2 = 0 := by
    have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_ne
    dsimp only [y, z]
    linear_combination -4 * ha_inv - h3zero
  -- Check 1, y^2, z^2 are pairwise distinct
  have h1_ne_y2 : (1 : F) ≠ y ^ 2 := by
    intro h
    have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_ne
    have h2 : a ^ 4 + 1 = 0 := by
      have hmul : a ^ 2 * (y ^ 2 - 1) = 0 := by rw [← h, sub_self, mul_zero]
      dsimp only [y] at hmul
      linear_combination hmul + 2 * a ^ 2 * ha_inv - (a * a⁻¹ + 1) * ha_inv + a ^ 2 * h3zero
    have h4 : a ^ 4 = -1 := eq_neg_of_add_eq_zero_left h2
    have h8 : a ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4]; norm_num
    exact ha_pow_ne1 8 (by decide) (by decide) h8
  have h1_ne_z2 : (1 : F) ≠ z ^ 2 := by
    intro h
    have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_ne
    have h2 : a ^ 4 + a ^ 2 + 1 = 0 := by
      have hmul : a ^ 2 * (z ^ 2 - 1) = 0 := by rw [← h, sub_self, mul_zero]
      dsimp only [z] at hmul
      linear_combination hmul - 2 * a ^ 2 * ha_inv - (a * a⁻¹ + 1) * ha_inv
    have h6 : a ^ 6 = 1 := by
      have : (a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 1) = 0 := by rw [h2, mul_zero]
      linear_combination this
    exact ha_pow_ne1 6 (by decide) (by decide) h6
  have hy2_ne_z2 : y ^ 2 ≠ z ^ 2 := by
    intro h
    rw [h, add_sub_cancel_right] at hsum_zero
    exact one_ne_zero hsum_zero
  -- Frobenius (· ^ 27) fixes a, y, z, y^2, z^2, so (y^2)^365 = y^2 and (z^2)^365 = z^2!
  have hpow27_add : ∀ u v : F, (u + v) ^ 27 = u ^ 27 + v ^ 27 := by
    intro u v
    rw [show (27 : ℕ) = 3 ^ 3 by decide, add_pow_char_pow]
  have hpow27_neg : ∀ u : F, (-u) ^ 27 = -(u ^ 27) := fun u => by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : F) ^ 27 = -1 by norm_num]; ring
  have hainv27 : (a⁻¹) ^ 27 = a⁻¹ := by rw [inv_pow, ha27]
  have hy27 : y ^ 27 = y := by
    dsimp only [y]; rw [sub_eq_add_neg, hpow27_add, hpow27_neg, ha27, hainv27, ← sub_eq_add_neg]
  have hz27 : z ^ 27 = z := by
    dsimp only [z]; rw [hpow27_neg, hpow27_add, ha27, hainv27]
  have hy2_365 : (y ^ 2) ^ 365 = y ^ 2 := by
    have hy2_26 : (y ^ 2) ^ 26 = 1 := by
      have h1 : (y ^ 2) ^ 27 = y ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hy27]
      rw [pow_succ] at h1
      exact mul_right_cancel₀ (pow_ne_zero 2 hy_ne) (by rw [one_mul]; exact h1)
    rw [show (365 : ℕ) = 26 * 14 + 1 by decide, pow_add, pow_mul, hy2_26, one_pow, one_mul, pow_one]
  have hz2_365 : (z ^ 2) ^ 365 = z ^ 2 := by
    have hz2_26 : (z ^ 2) ^ 26 = 1 := by
      have h1 : (z ^ 2) ^ 27 = z ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hz27]
      rw [pow_succ] at h1
      exact mul_right_cancel₀ (pow_ne_zero 2 hz_ne) (by rw [one_mul]; exact h1)
    rw [show (365 : ℕ) = 26 * 14 + 1 by decide, pow_add, pow_mul, hz2_26, one_pow, one_mul, pow_one]
  -- Discrete logarithms t1 = 0, t2, t3 in Fin n
  let t1 : Fin n := ⟨0, by omega⟩
  obtain ⟨t2, ht2⟩ := hpi_surj (y ^ 2) (pow_ne_zero 2 hy_ne)
  obtain ⟨t3, ht3⟩ := hpi_surj (z ^ 2) (pow_ne_zero 2 hz_ne)
  have ht1 : pi ^ (t1 : ℕ) = 1 := pow_zero pi
  have ht1_ne_t2 : t1 ≠ t2 := fun h => h1_ne_y2 (by rw [← ht1, h, ht2])
  have ht1_ne_t3 : t1 ≠ t3 := fun h => h1_ne_z2 (by rw [← ht1, h, ht3])
  have ht2_ne_t3 : t2 ≠ t3 := fun h => hy2_ne_z2 (by rw [← ht2, h, ht3])
  have hev1 : Even (t1 : ℕ) := ⟨0, rfl⟩
  have hev2 : Even (t2 : ℕ) := hsq_even t2 ⟨y, by rw [← sq, ht2]⟩
  have hev3 : Even (t3 : ℕ) := hsq_even t3 ⟨z, by rw [← sq, ht3]⟩
  -- Weight-3 vector d : Fin n → ZMod 3 supported at {t1, t2, t3}
  let d : Fin n → ZMod 3 := fun t =>
    (if t = t1 then (1 : ZMod 3) else 0) +
    (if t = t2 then (1 : ZMod 3) else 0) +
    (if t = t3 then (-1 : ZMod 3) else 0)
  have hd_mem : d ∈ dualCode (codeC (p := 3) 9 6 pi) := by
    rw [mem_dualCode_codeC_iff]
    have hsplit_sum : ∀ f : Fin n → F,
        ∑ t : Fin n, algebraMap (ZMod 3) F (d t) * f t = f t1 + f t2 - f t3 := by
      intro f
      have hterm : ∀ t : Fin n,
          algebraMap (ZMod 3) F (d t) * f t =
            (if t = t1 then f t else 0) + (if t = t2 then f t else 0) + (if t = t3 then -f t else 0) := by
        intro t
        dsimp only [d]
        simp only [map_add, apply_ite (algebraMap (ZMod 3) F), map_one, map_zero, map_neg,
          add_mul, ite_mul, one_mul, zero_mul, neg_mul]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    constructor
    · rw [hsplit_sum]
      rw [neg_eq_neg_one_mul, mul_pow, hev1.neg_one_pow, one_mul, ht1,
          mul_pow, hev2.neg_one_pow, one_mul, ht2,
          mul_pow, hev3.neg_one_pow, one_mul, ht3]
      exact hsum_zero
    · rw [hsplit_sum]
      have hu_val : (3 ^ 6 + 1) / 2 = 365 := by decide
      rw [hu_val, mul_comm 365, pow_mul, ht1, one_pow,
          mul_comm 365, pow_mul, ht2, hy2_365,
          mul_comm 365, pow_mul, ht3, hz2_365]
      exact hsum_zero
  have hd_supp : Finset.univ.filter (fun t : Fin n => d t ≠ 0) = {t1, t2, t3} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      obtain ⟨h1, h2, h3⟩ := hnot
      apply hne
      simp [d, h1, h2, h3]
    · rintro (rfl | rfl | rfl)
      · simp [d, ht1_ne_t2, ht1_ne_t3]
      · simp [d, ht1_ne_t2.symm, ht2_ne_t3]
      · simp [d, ht1_ne_t3.symm, ht2_ne_t3.symm]
  have hd_wt : hammingNorm d = 3 := by
    dsimp only [hammingNorm]
    rw [hd_supp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ht2_ne_t3]
    · simp [ht1_ne_t2, ht1_ne_t3]
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hd_wt; omega
  have hge4 : 4 ≤ hammingNorm d := hmin4.1 d hd_mem hd_ne
  omega

/-!
## Helpers for Theorem 4.1 (intended, e = 1): Coprimality, No Weight ≤ 3, Sphere Packing Bound
-/

/-- For odd m, even k with gcd(m, k) = 1, u = (3^k + 1) / 2 is coprime to 3^m - 1. -/
lemma coprime_u_ternary {m k : ℕ} (hm_odd : Odd m) (hk_even : Even k) (he : Nat.gcd m k = 1) :
    Nat.Coprime ((3 ^ k + 1) / 2) (3 ^ m - 1) := by
  set u := (3 ^ k + 1) / 2
  have hu_odd : Odd u := by
    obtain ⟨r, rfl⟩ := hk_even
    have h9 : ∀ t : ℕ, 9 ^ t % 4 = 1 := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
    have hmod : 3 ^ (r + r) % 4 = 1 := by
      rw [← two_mul, pow_mul, show (3 ^ 2 : ℕ) = 9 by decide]; exact h9 r
    have h2u : 2 * u = 3 ^ (r + r) + 1 := by omega
    rw [Nat.odd_iff]
    omega
  by_contra hnc
  have hg_ne1 : Nat.gcd u (3 ^ m - 1) ≠ 1 := hnc
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_u : q ∣ u := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
  have hq_pm : q ∣ 3 ^ m - 1 := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hq_u
    obtain ⟨s, hs⟩ := hu_odd
    omega
  -- In ZMod q: 3^k = -1 and 3^m = 1
  have h3k_neg1 : (3 : ZMod q) ^ k = -1 := by
    have hdvd : q ∣ 3 ^ k + 1 := by
      have h2u : 2 * u = 3 ^ k + 1 := by
        obtain ⟨r, rfl⟩ := hk_even
        have : Odd (3 ^ (r + r)) := (by decide : Odd 3).pow
        obtain ⟨t, ht⟩ := this; omega
      rw [← h2u]; exact dvd_mul_of_dvd_right hq_u 2
    have h0 : ((3 ^ k + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h3_2k : (3 : ZMod q) ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, h3k_neg1]; norm_num
  have h3_m : (3 : ZMod q) ^ m = 1 := by
    have hle : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have h0 : ((3 ^ m - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_pm
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hord_dvd1 : orderOf (3 : ZMod q) ∣ 2 * k := orderOf_dvd_of_pow_eq_one h3_2k
  have hord_dvd2 : orderOf (3 : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one h3_m
  have hgcd_2km : Nat.gcd (2 * k) m = 1 := by
    have hcop2m : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    have hcopkm : Nat.Coprime k m := Nat.coprime_comm.mp he
    exact hcop2m.mul_left hcopkm
  have hord_dvd1' : orderOf (3 : ZMod q) ∣ 1 := by
    have h1 := Nat.dvd_gcd hord_dvd1 hord_dvd2
    rw [hgcd_2km] at h1
    exact h1
  have hord1 : orderOf (3 : ZMod q) = 1 := Nat.dvd_one.mp hord_dvd1'
  have h3eq1 : (3 : ZMod q) = 1 := by
    have h := pow_orderOf_eq_one (3 : ZMod q)
    rw [hord1, pow_one] at h; exact h
  have h2eq0 : ((2 : ℕ) : ZMod q) = 0 := by
    have : (3 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h3eq1
    simpa [show (3 : ZMod q) - 1 = (2 : ZMod q) by ring] using this
  have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2eq0
  have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
  have := hq_prime.two_le
  omega

/-- In GF(3^m) with odd m, -1 is not a square. -/
lemma not_isSquare_neg_one_ternary_odd {m : ℕ} (hm_odd : Odd m)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] (hF : Fintype.card F = 3 ^ m) :
    ¬ IsSquare (-1 : F) := by
  have hchar : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hneg1_ne : (-1 : F) ≠ 1 := by
    intro h
    have h2 : (2 : F) = 0 := by linear_combination -h
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have h1 : (1 : F) = 0 := by linear_combination h3 - h2
    exact one_ne_zero h1
  rintro ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact neg_ne_zero.mpr one_ne_zero hr
  have hhalf_odd : Odd ((3 ^ m - 1) / 2) := by
    obtain ⟨t, rfl⟩ := hm_odd
    have h9 : ∀ s : ℕ, 9 ^ s % 4 = 1 := fun s => by
      induction s with
      | zero => rfl
      | succ s ih => rw [pow_succ, Nat.mul_mod, ih]
    have hmod : 3 ^ (2 * t + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, show (3 ^ 2 : ℕ) = 9 by decide, Nat.mul_mod, h9 t]
    have hge1 : 1 ≤ 3 ^ (2 * t + 1) := Nat.one_le_pow _ 3 (by decide)
    set X := 3 ^ (2 * t + 1)
    rw [Nat.odd_iff]; omega
  have h2half : 2 * ((3 ^ m - 1) / 2) = 3 ^ m - 1 := by
    have : Odd (3 ^ m) := (by decide : Odd 3).pow
    obtain ⟨t, ht⟩ := this; omega
  have hpow1 : r ^ (3 ^ m - 1) = 1 := by
    rw [← hF]; exact FiniteField.pow_card_sub_one_eq_one r hr_ne
  have hpow_neg1 : r ^ (3 ^ m - 1) = -1 := by
    rw [← h2half, pow_mul, sq, ← hr, hhalf_odd.neg_one_pow]
  rw [hpow1] at hpow_neg1
  exact hneg1_ne hpow_neg1.symm

/-- Weight-3 exclusion core for Theorem 4.1 (intended, e = 1):
    unified algebraic identity covering both Case A and Case B simultaneously! -/
lemma dualCode_codeC_no_weight_three {m k : ℕ} (hm_odd : Odd m) (hm_ge : 3 ≤ m)
    (_hk_even : Even k) (_hk_pos : 0 < k) (he : Nat.gcd m k = 1)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (hF : Fintype.card F = 3 ^ m) {pi : F} (hpi : IsPrimitiveRoot pi (3 ^ m - 1))
    {t1 t2 t3 : Fin (3 ^ m - 1)} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    {c1 c2 c3 : ZMod 3} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (heq1 : algebraMap (ZMod 3) F c1 * (-pi) ^ (t1 : ℕ) +
            algebraMap (ZMod 3) F c2 * (-pi) ^ (t2 : ℕ) +
            algebraMap (ZMod 3) F c3 * (-pi) ^ (t3 : ℕ) = 0)
    (heq2 : algebraMap (ZMod 3) F c1 * pi ^ (((3 ^ k + 1) / 2) * (t1 : ℕ)) +
            algebraMap (ZMod 3) F c2 * pi ^ (((3 ^ k + 1) / 2) * (t2 : ℕ)) +
            algebraMap (ZMod 3) F c3 * pi ^ (((3 ^ k + 1) / 2) * (t3 : ℕ)) = 0) : False := by
  have hchar : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hpi_ne : pi ≠ 0 := by
    rintro rfl
    have hpos : 0 < 3 ^ m - 1 := by
      have : 1 < 3 ^ m := one_lt_pow₀ (by decide) (by omega)
      omega
    have h1 := hpi.pow_eq_one; rw [zero_pow hpos.ne'] at h1; exact zero_ne_one h1
  -- Helper: given t_a, t_b, t_c distinct with t_b and t_c of the SAME parity, derive False!
  have hcore : ∀ (ta tb tc : Fin (3 ^ m - 1)), tb ≠ tc →
      (Even (tb : ℕ) ↔ Even (tc : ℕ)) →
      ∀ (ca cb cc : ZMod 3), ca ≠ 0 → cb ≠ 0 → cc ≠ 0 →
      algebraMap (ZMod 3) F ca * (-pi) ^ (ta : ℕ) +
        algebraMap (ZMod 3) F cb * (-pi) ^ (tb : ℕ) +
        algebraMap (ZMod 3) F cc * (-pi) ^ (tc : ℕ) = 0 →
      algebraMap (ZMod 3) F ca * pi ^ (((3 ^ k + 1) / 2) * (ta : ℕ)) +
        algebraMap (ZMod 3) F cb * pi ^ (((3 ^ k + 1) / 2) * (tb : ℕ)) +
        algebraMap (ZMod 3) F cc * pi ^ (((3 ^ k + 1) / 2) * (tc : ℕ)) = 0 →
      False := by
    intro ta tb tc hbc hpar ca cb cc hca hcb hcc h1 h2
    set u := (3 ^ k + 1) / 2
    set v := (3 ^ k - 1) / 2
    have h2u : 2 * u = 3 ^ k + 1 := by
      have : Odd (3 ^ k) := (by decide : Odd 3).pow
      obtain ⟨r, hr⟩ := this; omega
    have h2v : 2 * v = 3 ^ k - 1 := by
      have : Odd (3 ^ k) := (by decide : Odd 3).pow
      obtain ⟨r, hr⟩ := this; omega
    have hu_eq : u = v + 1 := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      omega
    set xa : F := pi ^ (ta : ℕ)
    set xb : F := pi ^ (tb : ℕ)
    set xc : F := pi ^ (tc : ℕ)
    set aa : F := algebraMap (ZMod 3) F ca
    set ab : F := algebraMap (ZMod 3) F cb
    set ac : F := algebraMap (ZMod 3) F cc
    have hsq1 : ∀ c : ZMod 3, c ≠ 0 → (algebraMap (ZMod 3) F c) ^ 2 = 1 := by
      intro c hc
      fin_cases c
      · exact absurd rfl hc
      · change (algebraMap (ZMod 3) F 1) ^ 2 = 1; simp
      · change (algebraMap (ZMod 3) F 2) ^ 2 = 1
        rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]; norm_num
    have haa2 : aa ^ 2 = 1 := hsq1 ca hca
    have hab2 : ab ^ 2 = 1 := hsq1 cb hcb
    have hac2 : ac ^ 2 = 1 := hsq1 cc hcc
    have haa_ne : aa ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at haa2; exact zero_ne_one haa2
    have hab_ne : ab ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hab2; exact zero_ne_one hab2
    have hac_ne : ac ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hac2; exact zero_ne_one hac2
    have hxb_ne : xb ≠ 0 := pow_ne_zero _ hpi_ne
    have hxc_ne : xc ≠ 0 := pow_ne_zero _ hpi_ne
    -- Extract signs s_i = (-1)^t_i ∈ {1, -1} with sb = sc
    set sa : F := (-1 : F) ^ (ta : ℕ)
    set sb : F := (-1 : F) ^ (tb : ℕ)
    set sc : F := (-1 : F) ^ (tc : ℕ)
    have hsb_eq_sc : sb = sc := by
      by_cases hb : Even (tb : ℕ)
      · have hc : Even (tc : ℕ) := hpar.mp hb
        dsimp only [sb, sc]; rw [hb.neg_one_pow, hc.neg_one_pow]
      · have hbo : Odd (tb : ℕ) := Nat.not_even_iff_odd.mp hb
        have hco : Odd (tc : ℕ) := Nat.not_even_iff_odd.mp (mt hpar.mpr hb)
        dsimp only [sb, sc]; rw [hbo.neg_one_pow, hco.neg_one_pow]
    have hsa2 : sa ^ 2 = 1 := by dsimp only [sa]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsb2 : sb ^ 2 = 1 := by dsimp only [sb]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    -- Rewrite h1 and h2 in terms of xa, xb, xc
    have he1 : aa * sa * xa + ab * sb * xb + ac * sb * xc = 0 := by
      have hneg : ∀ (t : Fin (3 ^ m - 1)), (-pi) ^ (t : ℕ) = (-1 : F) ^ (t : ℕ) * pi ^ (t : ℕ) := fun t => by
        rw [neg_eq_neg_one_mul pi, mul_pow]
      rw [hneg ta, hneg tb, hneg tc] at h1
      have he1' : aa * sa * xa + ab * sb * xb + ac * sc * xc = 0 := by
        simpa only [mul_assoc, sa, sb, sc, xa, xb, xc, aa, ab, ac] using h1
      rwa [← hsb_eq_sc] at he1'
    have he2 : aa * xa ^ u + ab * xb ^ u + ac * xc ^ u = 0 := by
      simpa only [mul_comm u, pow_mul, xa, xb, xc, aa, ab, ac] using h2
    -- Solve for xa = ε * (ab * xb + ac * xc) where ε = -aa * sa * sb satisfies ε^2 = 1
    set eps : F := -(aa * sa * sb)
    have heps2 : eps ^ 2 = 1 := by
      dsimp only [eps]
      calc (-(aa * sa * sb)) ^ 2 = aa ^ 2 * sa ^ 2 * sb ^ 2 := by ring
        _ = 1 := by rw [haa2, hsa2, hsb2]; ring
    have hxa_eq : xa = eps * (ab * xb + ac * xc) := by
      have hmul : aa * sa * (aa * sa * xa + ab * sb * xb + ac * sb * xc) = 0 := by rw [he1, mul_zero]
      have h11 : aa ^ 2 * sa ^ 2 = 1 := by rw [haa2, hsa2, mul_one]
      dsimp only [eps]
      linear_combination hmul - xa * h11
    have hxa_u_eq : xa ^ u = -aa * (ab * xb ^ u + ac * xc ^ u) := by
      have hmul : aa * (aa * xa ^ u + ab * xb ^ u + ac * xc ^ u) = 0 := by rw [he2, mul_zero]
      linear_combination hmul - xa ^ u * haa2
    -- Compute xa^(2u) two ways!
    have hway1 : xa ^ (2 * u) = xb ^ (2 * u) + 2 * ab * ac * xb ^ u * xc ^ u + xc ^ (2 * u) := by
      conv_lhs => rw [mul_comm, pow_mul, hxa_u_eq]
      calc (-aa * (ab * xb ^ u + ac * xc ^ u)) ^ 2
          = aa ^ 2 * (ab ^ 2 * (xb ^ u) ^ 2 + 2 * ab * ac * xb ^ u * xc ^ u + ac ^ 2 * (xc ^ u) ^ 2) := by ring
        _ = (xb ^ u) ^ 2 + 2 * ab * ac * xb ^ u * xc ^ u + (xc ^ u) ^ 2 := by rw [haa2, hab2, hac2]; ring
        _ = xb ^ (2 * u) + 2 * ab * ac * xb ^ u * xc ^ u + xc ^ (2 * u) := by
            conv_lhs => rw [← pow_mul xb, ← pow_mul xc, mul_comm u 2]
    have hway2 : xa ^ (2 * u) = xb ^ (2 * u) + ab * ac * (xb ^ (3 ^ k) * xc + xb * xc ^ (3 ^ k)) + xc ^ (2 * u) := by
      have hab_frob : ab ^ (3 ^ k) = ab := by
        have hodd : Odd (3 ^ k) := (by decide : Odd 3).pow
        obtain ⟨r, hr⟩ := hodd
        rw [hr, pow_add, pow_mul, hab2, one_pow, one_mul, pow_one]
      have hac_frob : ac ^ (3 ^ k) = ac := by
        have hodd : Odd (3 ^ k) := (by decide : Odd 3).pow
        obtain ⟨r, hr⟩ := hodd
        rw [hr, pow_add, pow_mul, hac2, one_pow, one_mul, pow_one]
      have heps_2u : eps ^ (2 * u) = 1 := by rw [pow_mul, heps2, one_pow]
      conv_lhs =>
        rw [hxa_eq, mul_pow, heps_2u, one_mul, h2u, pow_succ, add_pow_char_pow,
            mul_pow, mul_pow, hab_frob, hac_frob]
      calc (ab * xb ^ (3 ^ k) + ac * xc ^ (3 ^ k)) * (ab * xb + ac * xc)
          = ab ^ 2 * (xb ^ (3 ^ k) * xb) + ab * ac * (xb ^ (3 ^ k) * xc + xb * xc ^ (3 ^ k)) +
              ac ^ 2 * (xc ^ (3 ^ k) * xc) := by ring
        _ = xb ^ (3 ^ k + 1) + ab * ac * (xb ^ (3 ^ k) * xc + xb * xc ^ (3 ^ k)) + xc ^ (3 ^ k + 1) := by
            rw [hab2, hac2, ← pow_succ xb, ← pow_succ xc]; ring
        _ = xb ^ (2 * u) + ab * ac * (xb ^ (3 ^ k) * xc + xb * xc ^ (3 ^ k)) + xc ^ (2 * u) := by
            conv_rhs => rw [h2u]
    -- Equate hway1 and hway2 -> ab * ac * xb * xc * (xb^v - xc^v)^2 = 0!
    have hdiff : ab * ac * xb * xc * (xb ^ v - xc ^ v) ^ 2 = 0 := by
      have heq_ways : ab * ac * (xb ^ (3 ^ k) * xc + xb * xc ^ (3 ^ k)) = 2 * ab * ac * xb ^ u * xc ^ u := by
        linear_combination hway1 - hway2
      have hxb_3k : xb ^ (3 ^ k) = xb * (xb ^ v) ^ 2 := by
        symm
        rw [← pow_mul, mul_comm v 2, h2v, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k 3 (by decide))]
      have hxc_3k : xc ^ (3 ^ k) = xc * (xc ^ v) ^ 2 := by
        symm
        rw [← pow_mul, mul_comm v 2, h2v, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k 3 (by decide))]
      have hxb_u : xb ^ u = xb * xb ^ v := by rw [hu_eq, pow_succ']
      have hxc_u : xc ^ u = xc * xc ^ v := by rw [hu_eq, pow_succ']
      rw [hxb_3k, hxc_3k, hxb_u, hxc_u] at heq_ways
      linear_combination heq_ways
    have hcoeff_ne : ab * ac * xb * xc ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hab_ne hac_ne) hxb_ne) hxc_ne
    have hsq_zero : (xb ^ v - xc ^ v) ^ 2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hcoeff_ne
    have hxv_eq : xb ^ v = xc ^ v := sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hsq_zero)
    -- Therefore (xb / xc)^(3^k - 1) = 1 and (xb / xc)^(3^m - 1) = 1!
    set w : F := xb / xc
    have hw_ne : w ≠ 0 := div_ne_zero hxb_ne hxc_ne
    have hw_v : w ^ v = 1 := by dsimp only [w]; rw [div_pow, hxv_eq, div_self (pow_ne_zero v hxc_ne)]
    have hw_k : w ^ (3 ^ k - 1) = 1 := by rw [← h2v, mul_comm, pow_mul, hw_v, one_pow]
    have hw_m : w ^ (3 ^ m - 1) = 1 := by rw [← hF]; exact FiniteField.pow_card_sub_one_eq_one w hw_ne
    have hord_dvd : orderOf w ∣ Nat.gcd (3 ^ m - 1) (3 ^ k - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hw_m) (orderOf_dvd_of_pow_eq_one hw_k)
    have hgcd_val : Nat.gcd (3 ^ m - 1) (3 ^ k - 1) = 2 := by
      rw [Nat.pow_sub_one_gcd_pow_sub_one, he]; decide
    rw [hgcd_val] at hord_dvd
    have hw2 : w ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    rcases sq_eq_one_iff.mp hw2 with hw1 | hwm1
    · -- w = 1 → xb = xc → tb = tc, contradiction!
      have hxb_eq_xc : xb = xc := (div_eq_one_iff_eq hxc_ne).mp hw1
      exact hbc (Fin.ext (hpi.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr tb.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr tc.2)) hxb_eq_xc))
    · -- w = -1 → -1 = pi^tb / pi^tc is a square (since tb, tc have same parity!), contradicting odd m!
      have hneg1_sq : IsSquare (-1 : F) := by
        rw [← hwm1]
        dsimp only [w, xb, xc]
        by_cases hb : Even (tb : ℕ)
        · have hce : Even (tc : ℕ) := hpar.mp hb
          obtain ⟨rb, hrb⟩ := hb
          obtain ⟨rc, hrc⟩ := hce
          refine ⟨pi ^ rb / pi ^ rc, ?_⟩
          rw [hrb, hrc, pow_add, pow_add]; ring
        · have hbo : Odd (tb : ℕ) := Nat.not_even_iff_odd.mp hb
          have hco : Odd (tc : ℕ) := Nat.not_even_iff_odd.mp (mt hpar.mpr hb)
          obtain ⟨rb, hrb⟩ := hbo
          obtain ⟨rc, hrc⟩ := hco
          refine ⟨pi ^ rb / pi ^ rc, ?_⟩
          rw [hrb, hrc, pow_succ, pow_succ, pow_mul, pow_mul]
          field_simp [hpi_ne]
          ring
      exact not_isSquare_neg_one_ternary_odd hm_odd hF hneg1_sq
  -- By pigeonhole on parities of (t1, t2, t3), at least two have the same parity!
  by_cases h12p : Even (t1 : ℕ) ↔ Even (t2 : ℕ)
  · exact hcore t3 t1 t2 h12 h12p c3 c1 c2 hc3 hc1 hc2
      (by linear_combination heq1) (by linear_combination heq2)
  · by_cases h13p : Even (t1 : ℕ) ↔ Even (t3 : ℕ)
    · exact hcore t2 t1 t3 h13 h13p c2 c1 c3 hc2 hc1 hc3
        (by linear_combination heq1) (by linear_combination heq2)
    · have h23p : Even (t2 : ℕ) ↔ Even (t3 : ℕ) := by tauto
      exact hcore t1 t2 t3 h23 h23p c1 c2 c3 hc1 hc2 hc3 heq1 heq2

/-- Two distinct nonzero elements of ZMod 3 are negatives of each other. -/
lemma zmod3_eq_neg_of_ne {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : b = -a := by
  revert a b ha hb hab; decide

/-- For m ≥ 3, 2 * m + 1 < 3 ^ m. -/
lemma two_mul_add_one_lt_three_pow (m : ℕ) (hm : 3 ≤ m) : 2 * m + 1 < 3 ^ m := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hr : r < 3
    · have : r = 2 := by omega
      subst this; decide
    · have := ih (by omega)
      rw [pow_succ]; omega

/-- No nonzero codeword in dualCode (codeC (p := 3) m k pi) has Hamming weight < 4 when e = 1. -/
lemma dualCode_codeC_no_weight_lt_four {m k : ℕ} (hm_odd : Odd m) (hm_ge : 3 ≤ m)
    (hk_even : Even k) (hk_pos : 0 < k) (he : Nat.gcd m k = 1)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (hF : Fintype.card F = 3 ^ m) {pi : F} (hpi : IsPrimitiveRoot pi (3 ^ m - 1))
    {d : Fin (3 ^ m - 1) → ZMod 3} (hd : d ∈ dualCode (codeC (p := 3) m k pi)) (hd_ne : d ≠ 0) :
    4 ≤ hammingNorm d := by
  classical
  have hchar : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hpi_ne : pi ≠ 0 := by
    rintro rfl
    have hpos : 0 < 3 ^ m - 1 := by
      have : 1 < 3 ^ m := one_lt_pow₀ (by decide) (by omega)
      omega
    have h1 := hpi.pow_eq_one; rw [zero_pow hpos.ne'] at h1; exact zero_ne_one h1
  obtain ⟨heq1, heq2⟩ := (mem_dualCode_codeC_iff d).mp hd
  set S := Finset.univ.filter (fun t : Fin (3 ^ m - 1) => d t ≠ 0)
  have hsum_S : ∀ f : Fin (3 ^ m - 1) → F,
      ∑ t : Fin (3 ^ m - 1), algebraMap (ZMod 3) F (d t) * f t =
        ∑ t ∈ S, algebraMap (ZMod 3) F (d t) * f t := by
    intro f
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun t _ hnt => ?_)
    have hdt : d t = 0 := by
      by_contra hnz; exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    simp [hdt]
  rw [hsum_S] at heq1 heq2
  by_contra hlt4
  have hcard_lt : S.card < 4 := not_le.mp hlt4
  have hcard_pos : 0 < S.card := by
    by_contra h0
    have : hammingNorm d = 0 := by change S.card = 0; omega
    exact hd_ne (hammingNorm_eq_zero.mp this)
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · -- Weight 1: impossible since c1 * (-pi)^t1 ≠ 0
    obtain ⟨t1, ht1⟩ := Finset.card_eq_one.mp h1
    rw [ht1, Finset.sum_singleton] at heq1
    have ht1_mem : t1 ∈ S := by rw [ht1]; exact Finset.mem_singleton_self t1
    have hc1 : d t1 ≠ 0 := (Finset.mem_filter.mp ht1_mem).2
    have hca : algebraMap (ZMod 3) F (d t1) ≠ 0 :=
      mt (map_eq_zero_iff (algebraMap (ZMod 3) F) (algebraMap (ZMod 3) F).injective).mp hc1
    exact mul_ne_zero hca (pow_ne_zero _ (neg_ne_zero.mpr hpi_ne)) heq1
  · -- Weight 2: impossible using gcd(u, 3^m - 1) = 1 and -1 nonsquare in GF(3^m)
    obtain ⟨t1, t2, h12, hS⟩ := Finset.card_eq_two.mp h2
    rw [hS, Finset.sum_pair h12] at heq1 heq2
    have ht1_mem : t1 ∈ S := by rw [hS]; simp
    have ht2_mem : t2 ∈ S := by rw [hS]; simp
    have hc1 : d t1 ≠ 0 := (Finset.mem_filter.mp ht1_mem).2
    have hc2 : d t2 ≠ 0 := (Finset.mem_filter.mp ht2_mem).2
    set u := (3 ^ k + 1) / 2
    have hcop : Nat.Coprime u (3 ^ m - 1) := coprime_u_ternary hm_odd hk_even he
    have hu_odd : Odd u := by
      obtain ⟨r, rfl⟩ := hk_even
      have h9 : ∀ s : ℕ, 9 ^ s % 4 = 1 := fun s => by
        induction s with
        | zero => rfl
        | succ s ih => rw [pow_succ, Nat.mul_mod, ih]
      have hmod : 3 ^ (r + r) % 4 = 1 := by
        rw [← two_mul, pow_mul, show (3 ^ 2 : ℕ) = 9 by decide]; exact h9 r
      rw [Nat.odd_iff]; omega
    -- x^u = 1 on F^* implies x = 1 (since gcd(u, 3^m - 1) = 1)!
    have hpow_u_eq_one : ∀ x : F, x ≠ 0 → x ^ u = 1 → x = 1 := by
      intro x hx hxu
      have hxm : x ^ (3 ^ m - 1) = 1 := by rw [← hF]; exact FiniteField.pow_card_sub_one_eq_one x hx
      have hord : orderOf x ∣ Nat.gcd u (3 ^ m - 1) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxu) (orderOf_dvd_of_pow_eq_one hxm)
      rw [hcop] at hord
      have h1 : orderOf x = 1 := Nat.dvd_one.mp hord
      have := pow_orderOf_eq_one x
      rw [h1, pow_one] at this; exact this
    set x1 : F := pi ^ (t1 : ℕ)
    set x2 : F := pi ^ (t2 : ℕ)
    have hx1_ne : x1 ≠ 0 := pow_ne_zero _ hpi_ne
    have hx2_ne : x2 ≠ 0 := pow_ne_zero _ hpi_ne
    have hx_ne : x1 ≠ x2 := fun h => h12 (Fin.ext (hpi.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr t1.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr t2.2)) h))
    have heq2' : algebraMap (ZMod 3) F (d t1) * x1 ^ u + algebraMap (ZMod 3) F (d t2) * x2 ^ u = 0 := by
      simpa only [mul_comm u, pow_mul, x1, x2] using heq2
    by_cases hcc : d t1 = d t2
    · -- Same nonzero scalar: x1^u + x2^u = 0 → (-x2/x1)^u = 1 → x2 = -x1
      rw [hcc] at heq1 heq2'
      have ha_ne : algebraMap (ZMod 3) F (d t2) ≠ 0 :=
        mt (map_eq_zero_iff _ (algebraMap (ZMod 3) F).injective).mp hc2
      have hsum_u : x1 ^ u + x2 ^ u = 0 := (mul_eq_zero.mp (by linear_combination heq2')).resolve_left ha_ne
      have hsum_1 : (-pi) ^ (t1 : ℕ) + (-pi) ^ (t2 : ℕ) = 0 :=
        (mul_eq_zero.mp (by linear_combination heq1)).resolve_left ha_ne
      have hratio_u : (-(x2 / x1)) ^ u = 1 := by
        rw [neg_eq_neg_one_mul, mul_pow, hu_odd.neg_one_pow, div_pow]
        have hx2u : x2 ^ u = -(x1 ^ u) := eq_neg_of_add_eq_zero_right hsum_u
        rw [hx2u, neg_div, neg_one_mul, neg_neg, div_self (pow_ne_zero u hx1_ne)]
      have hratio : -(x2 / x1) = 1 := hpow_u_eq_one _ (neg_ne_zero.mpr (div_ne_zero hx2_ne hx1_ne)) hratio_u
      have hx2_eq : x2 = -x1 := by
        have h1 : x2 / x1 = -1 := by linear_combination -hratio
        rw [← div_mul_cancel₀ x2 hx1_ne, h1]; ring
      -- Then (-pi)^t1 + (-pi)^t2 = 0 with x2 = -x1 forces (-1)^t1 = (-1)^t2, so t1, t2 have same parity,
      -- which makes -1 = x2/x1 a square in F, contradicting not_isSquare_neg_one_ternary_odd!
      have hpar : Even (t1 : ℕ) ↔ Even (t2 : ℕ) := by
        have h2ne : (2 : F) ≠ 0 := by
          intro h2; have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
          exact one_ne_zero (by linear_combination h3 - h2)
        have hs_eq : (-1 : F) ^ (t1 : ℕ) = (-1 : F) ^ (t2 : ℕ) := by
          have h1 : ((-1 : F) ^ (t1 : ℕ) - (-1 : F) ^ (t2 : ℕ)) * x1 = 0 := by
            rw [neg_eq_neg_one_mul, mul_pow, mul_pow] at hsum_1
            change (-1 : F) ^ (t1 : ℕ) * x1 + (-1 : F) ^ (t2 : ℕ) * x2 = 0 at hsum_1
            rw [hx2_eq] at hsum_1
            linear_combination hsum_1
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hx1_ne)
        constructor
        · intro he1
          by_contra ho2
          have h1 : (-1 : F) ^ (t1 : ℕ) = 1 := he1.neg_one_pow
          have h2 : (-1 : F) ^ (t2 : ℕ) = -1 := (Nat.not_even_iff_odd.mp ho2).neg_one_pow
          rw [h1, h2] at hs_eq
          exact h2ne (by linear_combination hs_eq)
        · intro he2
          by_contra ho1
          have h1 : (-1 : F) ^ (t1 : ℕ) = -1 := (Nat.not_even_iff_odd.mp ho1).neg_one_pow
          have h2 : (-1 : F) ^ (t2 : ℕ) = 1 := he2.neg_one_pow
          rw [h1, h2] at hs_eq
          exact h2ne (by linear_combination -hs_eq)
      have hneg1_sq : IsSquare (-1 : F) := by
        have hratio_eq : x2 / x1 = -1 := by rw [hx2_eq, neg_div, div_self hx1_ne]
        rw [← hratio_eq]
        dsimp only [x1, x2]
        by_cases h1e : Even (t1 : ℕ)
        · have h2e : Even (t2 : ℕ) := hpar.mp h1e
          obtain ⟨r1, hr1⟩ := h1e
          obtain ⟨r2, hr2⟩ := h2e
          exact ⟨pi ^ r2 / pi ^ r1, by rw [hr1, hr2, pow_add, pow_add]; ring⟩
        · obtain ⟨r1, hr1⟩ := Nat.not_even_iff_odd.mp h1e
          obtain ⟨r2, hr2⟩ := Nat.not_even_iff_odd.mp (mt hpar.mpr h1e)
          exact ⟨pi ^ r2 / pi ^ r1, by rw [hr1, hr2, pow_succ, pow_succ, pow_mul, pow_mul]; field_simp [hpi_ne]; ring⟩
      exact not_isSquare_neg_one_ternary_odd hm_odd hF hneg1_sq
    · -- Opposite nonzero scalars in ZMod 3: d t2 = -(d t1), so x1^u = x2^u → x2 = x1!
      have hneg : d t2 = -(d t1) := zmod3_eq_neg_of_ne hc1 hc2 hcc
      rw [hneg, map_neg] at heq2'
      have ha_ne : algebraMap (ZMod 3) F (d t1) ≠ 0 :=
        mt (map_eq_zero_iff _ (algebraMap (ZMod 3) F).injective).mp hc1
      have hsub_u : x1 ^ u - x2 ^ u = 0 := (mul_eq_zero.mp (by linear_combination heq2')).resolve_left ha_ne
      have hx2u : x2 ^ u = x1 ^ u := (sub_eq_zero.mp hsub_u).symm
      have hratio_u : (x2 / x1) ^ u = 1 := by rw [div_pow, hx2u, div_self (pow_ne_zero u hx1_ne)]
      have hratio : x2 / x1 = 1 := hpow_u_eq_one _ (div_ne_zero hx2_ne hx1_ne) hratio_u
      exact hx_ne ((div_eq_one_iff_eq hx1_ne).mp hratio).symm
  · -- Weight 3: ruled out by dualCode_codeC_no_weight_three!
    obtain ⟨t1, t2, t3, h12, h13, h23, hS⟩ := Finset.card_eq_three.mp h3
    have hsum3 : ∀ f : Fin (3 ^ m - 1) → F, ∑ t ∈ S, f t = f t1 + f t2 + f t3 := by
      intro f
      rw [hS, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
    rw [hsum3] at heq1 heq2
    have ht1_mem : t1 ∈ S := by rw [hS]; simp
    have ht2_mem : t2 ∈ S := by rw [hS]; simp
    have ht3_mem : t3 ∈ S := by rw [hS]; simp
    have hc1 : d t1 ≠ 0 := (Finset.mem_filter.mp ht1_mem).2
    have hc2 : d t2 ≠ 0 := (Finset.mem_filter.mp ht2_mem).2
    have hc3 : d t3 ≠ 0 := (Finset.mem_filter.mp ht3_mem).2
    exact dualCode_codeC_no_weight_three hm_odd hm_ge hk_even hk_pos he hF hpi h12 h13 h23 hc1 hc2 hc3 heq1 heq2

/-- Sphere Packing bound for ternary codes of length n = 3^m - 1 (m ≥ 3) and dimension n - 2m:
    any such linear code has minimum distance d' ≤ 4. -/
lemma ternary_sphere_packing_d4 {m d' : ℕ} (hm : 3 ≤ m)
    (D : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3))
    (hdim : Module.finrank (ZMod 3) D = 3 ^ m - 1 - 2 * m)
    (hmin : HasMinDist D d') : d' ≤ 4 := by
  classical
  by_contra hgt
  have hd_ge5 : 5 ≤ d' := by omega
  let n := 3 ^ m - 1
  -- Radius-2 Hamming ball around c
  let B : (Fin n → ZMod 3) → Finset (Fin n → ZMod 3) :=
    fun c => Finset.univ.filter (fun v => hammingNorm (v - c) ≤ 2)
  -- Every B c has the same cardinality as B 0 (by translation v ↦ v + c)
  have hB_card : ∀ c : Fin n → ZMod 3, (B c).card = (B 0).card := by
    intro c
    refine Finset.card_bij (fun v _ => v - c) ?_ ?_ ?_
    · intro v hv
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hv ⊢
      exact hv
    · intro v1 _ v2 _ heq; exact sub_left_injective heq
    · intro u hu
      refine ⟨u + c, ?_, add_sub_cancel_right u c⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hu ⊢
      rwa [add_sub_cancel_right]
  -- Lower bound: (B 0).card ≥ 1 + 2 * n + 2 * n * (n - 1)
  have hB0_ge : 1 + 2 * n + 2 * n * (n - 1) ≤ (B 0).card := by
    let B0 : Finset (Fin n → ZMod 3) := Finset.univ.filter (fun v => hammingNorm v = 0)
    let B1 : Finset (Fin n → ZMod 3) := Finset.univ.filter (fun v => hammingNorm v = 1)
    let B2 : Finset (Fin n → ZMod 3) := Finset.univ.filter (fun v => hammingNorm v = 2)
    have hsub : B0 ∪ B1 ∪ B2 ⊆ B 0 := by
      intro v hv
      simp only [B, B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hv ⊢
      rcases hv with (h | h) | h <;> omega
    have hd1 : Disjoint B0 B1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hd2 : Disjoint (B0 ∪ B1) B2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
    have hcard_union : (B0 ∪ B1 ∪ B2).card = B0.card + B1.card + B2.card := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hB0c : B0.card = 1 := by
      have : B0 = {0} := by ext v; simp [B0, hammingNorm_eq_zero]
      rw [this, Finset.card_singleton]
    have hB1c : 2 * n ≤ B1.card := by
      let Zs := (Finset.univ : Finset (ZMod 3)).filter (· ≠ 0)
      have hZs : Zs.card = 2 := by decide
      let f1 : Fin n × Zs → (Fin n → ZMod 3) := fun p => Pi.single p.1 p.2.1
      have hf1_mem : ∀ p ∈ (Finset.univ : Finset (Fin n × Zs)), f1 p ∈ B1 := by
        intro ⟨i, ⟨a, ha⟩⟩ _
        have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
        simp only [B1, f1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsupp : Finset.univ.filter (fun j : Fin n => (Pi.single i a : Fin n → ZMod 3) j ≠ 0) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hji : j = i
          · subst hji; simp [Pi.single_eq_same, ha_ne]
          · simp [hji]
        change (Finset.univ.filter _).card = 1
        rw [hsupp, Finset.card_singleton]
      have hf1_inj : Set.InjOn f1 (Finset.univ : Finset (Fin n × Zs)) := by
        intro ⟨i1, ⟨a1, ha1⟩⟩ _ ⟨i2, ⟨a2, ha2⟩⟩ _ heq
        have ha1_ne : a1 ≠ 0 := (Finset.mem_filter.mp ha1).2
        have hi : i1 = i2 := by
          by_contra hne
          have hv := congr_fun heq i1
          simp only [f1, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hv
          exact ha1_ne hv
        subst hi
        have ha : a1 = a2 := by
          have hv := congr_fun heq i1
          simpa only [f1, Pi.single_eq_same] using hv
        subst ha; rfl
      have hle := Finset.card_le_card_of_injOn f1 hf1_mem hf1_inj
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hZs] at hle
      omega
    have hB2c : 2 * n * (n - 1) ≤ B2.card := by
      let Zs := (Finset.univ : Finset (ZMod 3)).filter (· ≠ 0)
      have hZs : Zs.card = 2 := by decide
      let Pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
      have hPairs : 2 * Pairs.card = n * (n - 1) := by
        let Off := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
        have hOff_card : Off.card = n * (n - 1) := by
          have h1 : Off = Finset.univ \ (Finset.univ.image (fun i : Fin n => (i, i))) := by
            ext ⟨i, j⟩; simp [Off, eq_comm]
          rw [h1, Finset.card_sdiff]
          have hsub_diag : Finset.univ.image (fun i : Fin n => (i, i)) ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.inter_eq_left.mpr hsub_diag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]
          cases n with
          | zero => simp
          | succ r => rw [Nat.mul_sub_left_distrib, mul_one]
        let PairsGt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)
        have hEq_gt : PairsGt.card = Pairs.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp [Pairs, PairsGt] at hp ⊢; exact hp
          · intro p1 _ p2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
          · intro q hq; exact ⟨(q.2, q.1), by simp [Pairs, PairsGt] at hq ⊢; exact hq, rfl⟩
        have hU : Off = Pairs ∪ PairsGt := by
          ext ⟨i, j⟩
          simp only [Off, Pairs, PairsGt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ne_iff_lt_or_gt
        have hDisj : Disjoint Pairs PairsGt :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
        rw [← hOff_card, hU, Finset.card_union_of_disjoint hDisj, hEq_gt, two_mul]
      let f2 : Pairs × (Zs × Zs) → (Fin n → ZMod 3) :=
        fun q => Pi.single q.1.1.1 q.2.1.1 + Pi.single q.1.1.2 q.2.2.1
      have hf2_mem : ∀ q ∈ (Finset.univ : Finset (Pairs × (Zs × Zs))), f2 q ∈ B2 := by
        intro ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩ _
        have hlt : i < j := (Finset.mem_filter.mp hij).2
        have hne : i ≠ j := ne_of_lt hlt
        have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
        have hb_ne : b ≠ 0 := (Finset.mem_filter.mp hb).2
        simp only [B2, f2, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsupp : Finset.univ.filter (fun l : Fin n =>
            (Pi.single i a + Pi.single j b : Fin n → ZMod 3) l ≠ 0) = {i, j} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
            Pi.add_apply]
          by_cases hli : l = i
          · subst hli; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, ha_ne]
          · by_cases hlj : l = j
            · subst hlj; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, hb_ne]
            · simp [hli, hlj]
        change (Finset.univ.filter _).card = 2
        rw [hsupp, Finset.card_pair hne]
      have hf2_inj : Set.InjOn f2 (Finset.univ : Finset (Pairs × (Zs × Zs))) := by
        intro ⟨⟨⟨i1, j1⟩, hij1⟩, ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩⟩ _ ⟨⟨⟨i2, j2⟩, hij2⟩, ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩⟩ _ heq
        have hlt1 : i1 < j1 := (Finset.mem_filter.mp hij1).2
        have hlt2 : i2 < j2 := (Finset.mem_filter.mp hij2).2
        have ha1_ne : a1 ≠ 0 := (Finset.mem_filter.mp ha1).2
        have hb1_ne : b1 ≠ 0 := (Finset.mem_filter.mp hb1).2
        have ha2_ne : a2 ≠ 0 := (Finset.mem_filter.mp ha2).2
        have hb2_ne : b2 ≠ 0 := (Finset.mem_filter.mp hb2).2
        -- Support sets {i1, j1} = {i2, j2}
        have hsupp_eq : ({i1, j1} : Finset (Fin n)) = {i2, j2} := by
          have hs : ∀ (i j : Fin n) (a b : ZMod 3), i ≠ j → a ≠ 0 → b ≠ 0 →
              Finset.univ.filter (fun l : Fin n => (Pi.single i a + Pi.single j b : Fin n → ZMod 3) l ≠ 0) = {i, j} := by
            intro i j a b hne ha hb
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
            by_cases hli : l = i
            · subst hli; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, ha]
            · by_cases hlj : l = j
              · subst hlj; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, hb]
              · simp [hli, hlj]
          rw [← hs i1 j1 a1 b1 (ne_of_lt hlt1) ha1_ne hb1_ne,
              ← hs i2 j2 a2 b2 (ne_of_lt hlt2) ha2_ne hb2_ne]
          simp only [f2] at heq; rw [heq]
        have hi1_mem : i1 ∈ ({i2, j2} : Finset (Fin n)) := by rw [← hsupp_eq]; simp
        have hj1_mem : j1 ∈ ({i2, j2} : Finset (Fin n)) := by rw [← hsupp_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi1_mem hj1_mem
        have hij_eq : i1 = i2 ∧ j1 = j2 := by
          rcases hi1_mem with rfl | rfl <;> rcases hj1_mem with h | h
          · exact absurd h (ne_of_lt hlt1).symm
          · exact ⟨rfl, h⟩
          · rw [h] at hlt1; exact absurd hlt1 (not_lt.mpr (le_of_lt hlt2))
          · exact absurd h (ne_of_lt hlt1).symm
        obtain ⟨rfl, rfl⟩ := hij_eq
        have ha_eq : a1 = a2 := by
          have hv := congr_fun heq i1
          simp only [f2, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hlt1), add_zero] at hv
          exact hv
        have hb_eq : b1 = b2 := by
          have hv := congr_fun heq j1
          simp only [f2, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hlt1).symm, zero_add] at hv
          exact hv
        subst ha_eq; subst hb_eq; rfl
      have hle := Finset.card_le_card_of_injOn f2 hf2_mem hf2_inj
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, hZs] at hle
      nlinarith
    have hle := Finset.card_le_card hsub
    rw [hcard_union, hB0c] at hle
    omega
  -- Balls around distinct codewords of D are pairwise disjoint!
  let Dfin : Finset (Fin n → ZMod 3) := Finset.univ.filter (· ∈ D)
  have hdisj : Set.PairwiseDisjoint (Dfin : Set (Fin n → ZMod 3)) B := by
    intro c1 hc1 c2 hc2 hne
    change Disjoint (B c1) (B c2)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : hammingNorm (v - c1) ≤ 2 := (Finset.mem_filter.mp hv1).2
    have h2 : hammingNorm (v - c2) ≤ 2 := (Finset.mem_filter.mp hv2).2
    have hc1D : c1 ∈ D := (Finset.mem_filter.mp hc1).2
    have hc2D : c2 ∈ D := (Finset.mem_filter.mp hc2).2
    have hdiffD : c2 - c1 ∈ D := D.sub_mem hc2D hc1D
    have hdiff_ne : c2 - c1 ≠ 0 := sub_ne_zero.mpr hne.symm
    have hge5 : 5 ≤ hammingNorm (c2 - c1) := hd_ge5.trans (hmin.1 _ hdiffD hdiff_ne)
    -- Triangle inequality: hammingNorm (c2 - c1) ≤ hammingNorm (v - c1) + hammingNorm (v - c2)
    have htri : hammingNorm (c2 - c1) ≤ hammingNorm (v - c1) + hammingNorm (v - c2) := by
      have hsub : Finset.univ.filter (fun i : Fin n => (c2 - c1) i ≠ 0) ⊆
          (Finset.univ.filter (fun i : Fin n => (v - c1) i ≠ 0)) ∪
          (Finset.univ.filter (fun i : Fin n => (v - c2) i ≠ 0)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.sub_apply] at hi ⊢
        by_contra hboth
        push Not at hboth
        apply hi
        linear_combination hboth.1 - hboth.2
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  -- Sphere packing inequality: |D| * |B 0| ≤ 3^n
  have hpack : Dfin.card * (B 0).card ≤ 3 ^ n := by
    have hle : (Dfin.biUnion B).card ≤ (Finset.univ : Finset (Fin n → ZMod 3)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun c _ => hB_card c),
        Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
    exact hle
  -- |D| = 3^(n - 2m)
  have hD_card : Dfin.card = 3 ^ (n - 2 * m) := by
    let : Fintype D := Fintype.ofFinite D
    have h1 : Dfin.card = Fintype.card D := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1, Module.card_eq_pow_finrank (K := ZMod 3) (V := D), ZMod.card]
    exact congr_arg (3 ^ ·) hdim
  -- Check 2 * m ≤ n and 3^(2m) < 1 + 2*n + 2*n*(n-1) for m ≥ 3!
  have h3m_ge27 : 27 ≤ 3 ^ m := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h2m_le_n : 2 * m ≤ n := by
    have := two_mul_add_one_lt_three_pow m hm
    omega
  have hB0_gt : 3 ^ (2 * m) < 1 + 2 * n + 2 * n * (n - 1) := by
    have hsq : 3 ^ (2 * m) = (3 ^ m) * (3 ^ m) := by rw [two_mul, pow_add]
    rw [hsq]
    have h1 : n + 1 = 3 ^ m := by omega
    have h2 : n - 1 + 1 = n := by omega
    nlinarith
  have hmul_le : 3 ^ (n - 2 * m) * (B 0).card ≤ 3 ^ (n - 2 * m) * 3 ^ (2 * m) := by
    rw [← pow_add, Nat.sub_add_cancel h2m_le_n, ← hD_card]
    exact hpack
  have hB0_le : (B 0).card ≤ 3 ^ (2 * m) :=
    Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
  omega

/-!
## Claim 21: Theorem 4.1 (intended, e = gcd(m, k) = 1) (TRUE!)
-/

/-- Theorem 4.1 (intended): for p = 3, k even, and e = gcd(m, k) = 1 (with m odd, m ≥ 3),
    C^perp is an optimal ternary cyclic code with parameters [3^m-1, 3^m-1-2m, 4]. -/
def claim_21 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m / e
    Odd s → 3 ≤ s → Even k → e = 1 →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
      Fintype.card F = 3 ^ m →
      ∀ (pi : F), IsPrimitiveRoot pi (3 ^ m - 1) →
        let D := dualCode (codeC (p := 3) m k pi)
        IsCyclicCode D ∧
        Module.finrank (ZMod 3) D = 3 ^ m - 1 - 2 * m ∧
        IsOptimalLinearCode D 4

/-- Proof of Theorem 4.1 (intended, e = 1) (claim_21). -/
theorem prove_claim_21 : claim_21 := by
  intro m k hm hk e s hs_odd hs_ge hk_even he1 F _ _ _ hF pi hpi
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm_eq_s : m = s := by simp only [s, he1, Nat.div_one]
  have hm_odd : Odd m := hm_eq_s ▸ hs_odd
  have hm_ge : 3 ≤ m := hm_eq_s ▸ hs_ge
  have he_odd : Odd e := by rw [he1]; exact odd_one
  -- From Theorem 3.7 (prove_claim_9): C is cyclic of dimension 2 * m
  have h9 := prove_claim_9 3 m k (by decide) hm hk hs_odd hs_ge hk_even he_odd F hF pi hpi
  have hC_cyc : IsCyclicCode (codeC (p := 3) m k pi) := h9.1
  have hC_dim : Module.finrank (ZMod 3) (codeC (p := 3) m k pi) = 2 * m := h9.2.1
  set D := dualCode (codeC (p := 3) m k pi)
  have hD_cyc : IsCyclicCode D := dualCode_isCyclic hC_cyc
  have hD_dim : Module.finrank (ZMod 3) D = 3 ^ m - 1 - 2 * m := by
    rw [finrank_dualCode, hC_dim]
  -- D is nontrivial since 3^m - 1 - 2m > 0 for m ≥ 3
  have hD_dim_pos : 0 < Module.finrank (ZMod 3) D := by
    rw [hD_dim]
    have := two_mul_add_one_lt_three_pow m hm_ge
    omega
  -- Pick actual minimum distance d0 of D; show 4 ≤ d0 and d0 ≤ 4!
  have hD_nonempty : (Finset.univ.filter (fun c : Fin (3 ^ m - 1) → ZMod 3 => c ∈ D ∧ c ≠ 0)).Nonempty := by
    have hnt : Nontrivial D := Module.nontrivial_of_finrank_pos hD_dim_pos
    obtain ⟨c, hc⟩ := exists_ne (0 : D)
    exact ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2, fun h => hc (Subtype.ext h)⟩⟩
  let wts := (Finset.univ.filter (fun c : Fin (3 ^ m - 1) → ZMod 3 => c ∈ D ∧ c ≠ 0)).image hammingNorm
  have hwts_ne : wts.Nonempty := hD_nonempty.image hammingNorm
  let d0 := wts.min' hwts_ne
  obtain ⟨c0, hc0_filt, hc0_wt⟩ := Finset.mem_image.mp (Finset.min'_mem wts hwts_ne)
  obtain ⟨hc0D, hc0_ne⟩ := (Finset.mem_filter.mp hc0_filt).2
  have hHasMin0 : HasMinDist D d0 := by
    refine ⟨fun c hcD hc_ne => ?_, ⟨c0, hc0D, hc0_ne, hc0_wt⟩⟩
    exact Finset.min'_le wts (hammingNorm c)
      (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcD, hc_ne⟩, rfl⟩)
  have hd0_ge4 : 4 ≤ d0 := by
    have hd0_eq : d0 = hammingNorm c0 := hc0_wt.symm
    rw [hd0_eq]; exact dualCode_codeC_no_weight_lt_four hm_odd hm_ge hk_even hk he1 hF hpi hc0D hc0_ne
  have hd0_le4 : d0 ≤ 4 := ternary_sphere_packing_d4 hm_ge D hD_dim hHasMin0
  have hd0_eq4 : d0 = 4 := by omega
  have hHasMin4 : HasMinDist D 4 := hd0_eq4 ▸ hHasMin0
  refine ⟨hD_cyc, hD_dim, hHasMin4, ?_⟩
  intro D' d' hD'_dim hD'_min
  exact ternary_sphere_packing_d4 hm_ge D' (hD'_dim.trans hD_dim) hD'_min


/-!
## Claim 18: Example 4.2 (TRUE — [26, 20, 4] optimal ternary cyclic code with generator poly)
-/

/-- Helper: monic degree-3 polynomial over ZMod 3 with no roots in ZMod 3 is irreducible. -/
lemma monic_cubic_zmod3_irreducible (a b c : ZMod 3)
    (h0 : Polynomial.eval 0 (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ≠ 0)
    (h1 : Polynomial.eval 1 (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ≠ 0)
    (h2 : Polynomial.eval 2 (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ≠ 0) :
    let P : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    P.Monic ∧ P.natDegree = 3 ∧ Irreducible P := by
  set P : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hQ_deg : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).degree < (Polynomial.X ^ 3 : Polynomial (ZMod 3)).degree := by
    have hX3 : (Polynomial.X ^ 3 : Polynomial (ZMod 3)).degree = (3 : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]; rfl
    rw [hX3]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have hc : (Polynomial.C a).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
        have hx : (Polynomial.X ^ 2 : Polynomial (ZMod 3)).degree = (2 : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]; rfl
        rw [hx]
        exact lt_of_le_of_lt (add_le_add hc le_rfl) (by decide : (0 : WithBot ℕ) + 2 < 3)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have hc : (Polynomial.C b).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
        have hx : (Polynomial.X : Polynomial (ZMod 3)).degree = (1 : WithBot ℕ) := Polynomial.degree_X
        rw [hx]
        exact lt_of_le_of_lt (add_le_add hc le_rfl) (by decide : (0 : WithBot ℕ) + 1 < 3)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide : (0 : WithBot ℕ) < 3)
  have hP_eq : P = Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
    dsimp only [P]; ring
  have hmonic : P.Monic := by
    rw [hP_eq]
    exact (Polynomial.monic_X_pow 3).add_of_left hQ_deg
  have hdeg : P.natDegree = 3 := by
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hQ_deg, Polynomial.natDegree_X_pow]
  have hirr : Irreducible P := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) (fun x hx => ?_)
    change Polynomial.eval x P = 0 at hx
    fin_cases x
    · exact h0 hx
    · exact h1 hx
    · exact h2 hx
  exact ⟨hmonic, hdeg, hirr⟩

/-- Example 4.2 (Section 4, lines 828-832): p=3, m=3, k=2, optimal [26, 20, 4] ternary cyclic code
    with generator polynomial x^6 + 2x^5 + 2x^3 + x + 2. -/
def claim_18 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 27 →
    ∃ (pi : F), IsPrimitiveRoot pi 26 ∧
      let D := dualCode (codeC (p := 3) 3 2 pi)
      IsCyclicCode D ∧
      Module.finrank (ZMod 3) D = 20 ∧
      IsOptimalLinearCode D 4 ∧
      IsGeneratorPoly D (Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + Polynomial.X + 2)

/-- Helper: a divisor of 26 different from 1, 2, 13 must equal 26. -/
lemma eq_26_of_dvd_26 {d : ℕ} (hd : d ∣ 26) (h1 : d ≠ 1) (h2 : d ≠ 2) (h13 : d ≠ 13) : d = 26 := by
  have hle : d ≤ 26 := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> simp_all

/-- Closed ZMod 3 facts (zero free variables in context for CI portability). -/
lemma zmod3_three_eq_zero : (3 : ZMod 3) = 0 := by decide

lemma zmod3_one_ne_two : (1 : ZMod 3) ≠ 2 := by decide

/-- Irreducibility of the three degree-3 polynomials over ZMod 3 used in Example 4.2. -/
lemma ex42_cubic_props :
    let f : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 1
    let g1 : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 2
    let g2 : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1
    (f.Monic ∧ f.natDegree = 3 ∧ Irreducible f) ∧
    (g1.Monic ∧ g1.natDegree = 3 ∧ Irreducible g1) ∧
    (g2.Monic ∧ g2.natDegree = 3 ∧ Irreducible g2) := by
  refine ⟨monic_cubic_zmod3_irreducible 2 0 1 ?_ ?_ ?_,
          monic_cubic_zmod3_irreducible 1 0 2 ?_ ?_ ?_,
          monic_cubic_zmod3_irreducible 1 2 1 ?_ ?_ ?_⟩ <;>
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    decide

/-- Proof of Example 4.2 (claim_18). -/
theorem prove_claim_18 : claim_18 := by
  intro F _ _ _ hF
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have h3F : (3 : F) = 0 := CharP.cast_eq_zero F 3
  -- Build a root pi ∈ F of f(X) = X^3 + 2X^2 + 1 via AdjoinRoot f ≃ₐ[ZMod 3] F
  set f : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 1
  obtain ⟨⟨hf_monic, hf_deg, hf_irr⟩, ⟨hg1_monic, hg1_deg, hg1_irr⟩, ⟨hg2_monic, hg2_deg, hg2_irr⟩⟩ := ex42_cubic_props
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let pb := AdjoinRoot.powerBasis hf_irr.ne_zero
  have hdimK : Module.finrank (ZMod 3) (AdjoinRoot f) = 3 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  have : FiniteDimensional (ZMod 3) (AdjoinRoot f) := pb.finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod 3)
  let : Fintype (AdjoinRoot f) := Fintype.ofFinite (AdjoinRoot f)
  have hcardK : Fintype.card (AdjoinRoot f) = 27 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := AdjoinRoot f), ZMod.card, hdimK]
    norm_num
  let e : AdjoinRoot f ≃ₐ[ZMod 3] F := FiniteField.algEquivOfCardEq 3 (by rw [hcardK, hF])
  let pi : F := e (AdjoinRoot.root f)
  have hpi_eval_f : Polynomial.aeval pi f = 0 := by
    dsimp only [pi]
    rw [← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply]
    have h0 : Polynomial.aeval (AdjoinRoot.root f) f = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [h0, map_zero]
  have hpi3 : pi ^ 3 = pi ^ 2 - 1 := by
    have h1 : pi ^ 3 + 2 * pi ^ 2 + 1 = 0 := by
      simpa only [f, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        map_ofNat, map_zero, zero_mul, add_zero, map_one] using hpi_eval_f
    linear_combination h1 - pi ^ 2 * h3F
  have hpi_ne : pi ≠ 0 := by
    intro h0; rw [h0] at hpi3; norm_num at hpi3
  have hpi2_ne1 : pi ^ 2 ≠ 1 := by
    intro h2
    have h1 : pi ^ 3 = 0 := by rw [hpi3, h2, sub_self]
    exact hpi_ne (pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp h1)
  have hpi4 : pi ^ 4 = pi ^ 2 - pi - 1 := by
    calc pi ^ 4 = pi * pi ^ 3 := by ring
      _ = pi * (pi ^ 2 - 1) := by rw [hpi3]
      _ = pi ^ 3 - pi := by ring
      _ = pi ^ 2 - pi - 1 := by rw [hpi3]; ring
  have hpi5 : pi ^ 5 = -pi - 1 := by
    calc pi ^ 5 = pi * pi ^ 4 := by ring
      _ = pi * (pi ^ 2 - pi - 1) := by rw [hpi4]
      _ = pi ^ 3 - pi ^ 2 - pi := by ring
      _ = -pi - 1 := by rw [hpi3]; ring
  have hpi6 : pi ^ 6 = -pi ^ 2 - pi := by
    calc pi ^ 6 = pi * pi ^ 5 := by ring
      _ = pi * (-pi - 1) := by rw [hpi5]
      _ = -pi ^ 2 - pi := by ring
  have hpi12 : pi ^ 12 = pi ^ 2 - pi := by
    calc pi ^ 12 = (pi ^ 6) ^ 2 := by ring
      _ = (-pi ^ 2 - pi) ^ 2 := by rw [hpi6]
      _ = pi ^ 4 + 2 * pi ^ 3 + pi ^ 2 := by ring
      _ = (pi ^ 2 - pi - 1) + 2 * (pi ^ 2 - 1) + pi ^ 2 := by rw [hpi4, hpi3]
      _ = pi ^ 2 - pi := by linear_combination (pi ^ 2 - 1) * h3F
  have hpi13 : pi ^ 13 = -1 := by
    calc pi ^ 13 = pi * pi ^ 12 := by ring
      _ = pi * (pi ^ 2 - pi) := by rw [hpi12]
      _ = pi ^ 3 - pi ^ 2 := by ring
      _ = -1 := by rw [hpi3]; ring
  have hpi26 : pi ^ 26 = 1 := by
    rw [show (26 : ℕ) = 13 * 2 by decide, pow_mul, hpi13]; norm_num
  have hpi13_ne1 : pi ^ 13 ≠ 1 := by
    rw [hpi13]
    intro h
    have h2 : (2 : F) = 0 := by linear_combination -h
    exact one_ne_zero (by linear_combination h3F - h2)
  have hpi_prim : IsPrimitiveRoot pi 26 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hdvd : orderOf pi ∣ 26 := orderOf_dvd_of_pow_eq_one hpi26
    have hne1 : orderOf pi ≠ 1 := by
      intro h1; have h := pow_orderOf_eq_one pi; rw [h1, pow_one] at h
      exact hpi2_ne1 (by rw [h, one_pow])
    have hne2 : orderOf pi ≠ 2 := by
      intro h2; have h := pow_orderOf_eq_one pi; rw [h2] at h; exact hpi2_ne1 h
    have hne13 : orderOf pi ≠ 13 := by
      intro h13; have h := pow_orderOf_eq_one pi; rw [h13] at h; exact hpi13_ne1 h
    exact eq_26_of_dvd_26 hdvd hne1 hne2 hne13
  -- Optimal [26, 20, 4] cyclic code follows immediately from prove_claim_21!
  have h21 := prove_claim_21 3 2 (by decide) (by decide) ⟨1, by decide⟩ (by decide) ⟨1, by decide⟩ (by decide) F hF pi hpi_prim
  obtain ⟨hD_cyc, hD_dim, hD_opt⟩ := h21
  -- Prove IsGeneratorPoly D g via g = g1 * g2 where g1 = minpoly (-pi), g2 = minpoly (pi^5)
  set g1 : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 2
  set g2 : Polynomial (ZMod 3) := Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1
  set g : Polynomial (ZMod 3) := Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + Polynomial.X + 2
  have hg_eq : g = g1 * g2 := by
    have h3P : (3 : Polynomial (ZMod 3)) = 0 := by
      rw [← Polynomial.C_ofNat, zmod3_three_eq_zero, map_zero]
    have hg1_simp : g1 = Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 := by
      dsimp only [g1]; simp [Polynomial.C_ofNat]
    have hg2_simp : g2 = Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
      dsimp only [g2]; simp [Polynomial.C_ofNat]
    rw [hg1_simp, hg2_simp]
    dsimp only [g]
    linear_combination -(Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) * h3P
  have hg1_root : Polynomial.aeval (-pi) g1 = 0 := by
    simp only [g1, map_add, map_pow, Polynomial.aeval_X,
      map_one, map_zero, map_ofNat, one_mul, zero_mul, add_zero]
    linear_combination -hpi3 + h3F
  have hg2_root : Polynomial.aeval (pi ^ 5) g2 = 0 := by
    simp only [g2, map_add, map_mul, map_pow, Polynomial.aeval_X,
      map_one, map_ofNat, one_mul]
    rw [hpi5]
    linear_combination -hpi3 + (-pi ^ 2 - pi) * h3F
  have hmp1 : g1 = minpoly (ZMod 3) (-pi) := minpoly.eq_of_irreducible_of_monic hg1_irr hg1_root hg1_monic
  have hmp2 : g2 = minpoly (ZMod 3) (pi ^ 5) := minpoly.eq_of_irreducible_of_monic hg2_irr hg2_root hg2_monic
  have hcop : IsCoprime g1 g2 := by
    rw [hg1_irr.coprime_iff_not_dvd]
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hg2_irr.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have hd := congr_arg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hg1_irr.ne_zero hq_ne, hg1_deg, hg2_deg] at hd
      omega
    have hq_lc : q.leadingCoeff = 1 := by
      have hlc := congr_arg Polynomial.leadingCoeff hq
      rw [Polynomial.leadingCoeff_mul, hg1_monic.leadingCoeff, hg2_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq1 : q = 1 := by
      have h1 := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      have h2 : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
      rw [h1, h2, map_one]
    rw [hq1, mul_one] at hq
    have h0 := congr_arg (Polynomial.eval 0) hq
    simp [g1, g2] at h0
    exact absurd h0 zmod3_one_ne_two
  have hg_monic : g.Monic := by rw [hg_eq]; exact hg1_monic.mul hg2_monic
  have hg_dvd : g ∣ Polynomial.X ^ 26 - 1 := by
    rw [hg_eq]
    refine hcop.mul_dvd ?_ ?_
    · rw [hmp1]
      apply minpoly.dvd
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
      rw [neg_eq_neg_one_mul pi, mul_pow, show (-1 : F) ^ 26 = 1 by norm_num, one_mul, hpi26, sub_self]
    · rw [hmp2]
      apply minpoly.dvd
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
      rw [← pow_mul, mul_comm 5 26, pow_mul, hpi26, one_pow, sub_self]
  have hgen : IsGeneratorPoly (dualCode (codeC (p := 3) 3 2 pi)) g := by
    refine ⟨hg_monic, hg_dvd, fun c => ?_⟩
    rw [mem_dualCode_codeC_iff]
    have haeval_poly : ∀ z : F, Polynomial.aeval z (polyOfVec c) =
        ∑ t : Fin (3 ^ 3 - 1), algebraMap (ZMod 3) F (c t) * z ^ (t : ℕ) := by
      intro z
      simp only [polyOfVec, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    have hu5 : (3 ^ 2 + 1) / 2 = 5 := by decide
    have hsum2 : (∑ t : Fin (3 ^ 3 - 1), algebraMap (ZMod 3) F (c t) * pi ^ (((3 ^ 2 + 1) / 2) * (t : ℕ))) =
        Polynomial.aeval (pi ^ 5) (polyOfVec c) := by
      rw [haeval_poly, hu5]
      refine Finset.sum_congr rfl (fun t _ => by rw [pow_mul])
    rw [← haeval_poly (-pi), hsum2]
    have hiff1 : Polynomial.aeval (-pi) (polyOfVec c) = 0 ↔ g1 ∣ polyOfVec c := by
      constructor
      · intro h0; rw [hmp1]; exact minpoly.dvd (ZMod 3) (-pi) h0
      · rintro ⟨q, hq⟩; rw [hq, map_mul, hg1_root, zero_mul]
    have hiff2 : Polynomial.aeval (pi ^ 5) (polyOfVec c) = 0 ↔ g2 ∣ polyOfVec c := by
      constructor
      · intro h0; rw [hmp2]; exact minpoly.dvd (ZMod 3) (pi ^ 5) h0
      · rintro ⟨q, hq⟩; rw [hq, map_mul, hg2_root, zero_mul]
    rw [hiff1, hiff2, hg_eq]
    exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2,
      fun h => ⟨dvd_trans (dvd_mul_right g1 g2) h, dvd_trans (dvd_mul_left g2 g1) h⟩⟩
  exact ⟨pi, hpi_prim, hD_cyc, hD_dim, hD_opt, hgen⟩

/-!
## Claim 19: Example 4.3 as printed (FALSE — printed dim 10 instead of 232!)
-/

/-- Example 4.3 as printed (Section 4, lines 835-839): p=3, m=5, k=4, printed [242, 10, 4]
    with generator polynomial x^10 + 2x^9 + x^8 + x^7 + x^6 + 2x^2 + 2. -/
def claim_19 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 243 →
    ∃ (pi : F), IsPrimitiveRoot pi 242 ∧
      let D := dualCode (codeC (p := 3) 5 4 pi)
      IsCyclicCode D ∧
      Module.finrank (ZMod 3) D = 10 ∧
      IsOptimalLinearCode D 4 ∧
      IsGeneratorPoly D
        (Polynomial.X ^ 10 + 2 * Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 +
          Polynomial.X ^ 6 + 2 * Polynomial.X ^ 2 + 2)

/-- Refutation of Example 4.3 as printed (claim_19): dim(C^perp) = 232 ≠ 10 for every pi. -/
theorem refute_claim_19 : ¬ claim_19 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, _, _, _, _, hF, _⟩ := exists_field_and_primitive 3 5 (by decide)
  obtain ⟨pi, hpi, _, hdim10, _, _⟩ := h F hF
  have h21 := prove_claim_21 5 4 (by decide) (by decide) ⟨2, by decide⟩ (by decide) ⟨2, by decide⟩ (by decide) F hF pi hpi
  have hdim232 : Module.finrank (ZMod 3) (dualCode (codeC (p := 3) 5 4 pi)) = 232 := h21.2.1
  omega

/-!
## Claim 20: Example 4.4 as printed (FALSE — printed dim 14 instead of 2172!)
-/

/-- Example 4.4 as printed (Section 4, lines 842-846): p=3, m=7, k=6, printed [2186, 14, 4]
    with generator polynomial x^14 + 2x^13 + x^11 + 2x^10 + x^6 + x^5 + 2. -/
def claim_20 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 2187 →
    ∃ (pi : F), IsPrimitiveRoot pi 2186 ∧
      let D := dualCode (codeC (p := 3) 7 6 pi)
      IsCyclicCode D ∧
      Module.finrank (ZMod 3) D = 14 ∧
      IsOptimalLinearCode D 4 ∧
      IsGeneratorPoly D
        (Polynomial.X ^ 14 + 2 * Polynomial.X ^ 13 + Polynomial.X ^ 11 + 2 * Polynomial.X ^ 10 +
          Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2)

/-- Refutation of Example 4.4 as printed (claim_20): dim(C^perp) = 2172 ≠ 14 for every pi. -/
theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, _, _, _, _, hF, _⟩ := exists_field_and_primitive 3 7 (by decide)
  obtain ⟨pi, hpi, _, hdim14, _, _⟩ := h F hF
  have h21 := prove_claim_21 7 6 (by decide) (by decide) ⟨3, by decide⟩ (by decide) ⟨3, by decide⟩ (by decide) F hF pi hpi
  have hdim2172 : Module.finrank (ZMod 3) (dualCode (codeC (p := 3) 7 6 pi)) = 2172 := h21.2.1
  omega

/-!
## Claim 22: Example 3.8 (intended) (TRUE — [26, 6, 15] optimal code with 1 + 312 x^15 + 260 x^18 + 156 x^21)
-/

/-- Example 3.8 (intended): p=3, m=3, k=2, optimal [26, 6, 15] ternary cyclic code
    with weight enumerator 1 + 312 x^15 + 260 x^18 + 156 x^21. -/
def claim_22 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 27 →
    ∀ (pi : F), IsPrimitiveRoot pi 26 →
      let C := codeC (p := 3) 3 2 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 3) C = 6 ∧
      HasMinDist C 15 ∧
      IsOptimalLinearCode C 15 ∧
      weightEnum C =
        1 + Polynomial.C 312 * Polynomial.X ^ 15 +
        Polynomial.C 260 * Polynomial.X ^ 18 +
        Polynomial.C 156 * Polynomial.X ^ 21

/-- Proof of Example 3.8 (intended) (claim_22), including Griesmer optimality d ≤ 15. -/
theorem prove_claim_22 : claim_22 := by
  intro F _ _ _ hF pi hpi
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h9 := prove_claim_9 3 3 2 (by decide) (by decide) (by decide) ⟨1, by decide⟩ (by decide) ⟨1, by decide⟩ ⟨0, by decide⟩ F hF pi hpi
  obtain ⟨hcyc, hdim, hmin, hwe⟩ := h9
  refine ⟨hcyc, hdim, hmin, ⟨hmin, ?_⟩, hwe⟩
  intro D d' hD_dim hD_min
  have hgb := griesmer_bound 6 26 d' D (hD_dim.trans hdim) hD_min
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hgb
  norm_num at hgb
  omega

/-!
## Claim 23: Example 3.14 (intended) (TRUE — [19682, 18, 12636] with 1 + 7439796 x^12636 + 373072310 x^13122 + 6908382 x^13608)
-/

/-- Example 3.14 (intended): p=3, m=9, k=3, [19682, 18, 12636] ternary cyclic code
    with weight enumerator 1 + 7439796 x^12636 + 373072310 x^13122 + 6908382 x^13608. -/
def claim_23 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 19683 →
    ∀ (pi : F), IsPrimitiveRoot pi 19682 →
      let C := codeC (p := 3) 9 3 pi
      IsCyclicCode C ∧
      Module.finrank (ZMod 3) C = 18 ∧
      HasMinDist C 12636 ∧
      weightEnum C =
        1 + Polynomial.C 7439796 * Polynomial.X ^ 12636 +
        Polynomial.C 373072310 * Polynomial.X ^ 13122 +
        Polynomial.C 6908382 * Polynomial.X ^ 13608

/-- Proof of Example 3.14 (intended) (claim_23) directly from Theorem 3.11 (prove_claim_13). -/
theorem prove_claim_23 : claim_23 := by
  intro F _ _ _ hF pi hpi
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact prove_claim_13 3 9 3 (by decide) (by decide) (by decide) ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ F hF pi hpi

end Audit.A3473
