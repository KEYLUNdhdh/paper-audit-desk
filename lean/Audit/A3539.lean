import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539

open Polynomial


/-- Auxiliary predicate: every irreducible factor of X^n-1 over K has support card 2 or 3. -/
def sparsePred (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ g : Polynomial K, Irreducible g →
    g ∣ (Polynomial.X ^ n - 1 : Polynomial K) →
    g.support.card = 2 ∨ g.support.card = 3

/-- The distinct odd prime divisors of `m`, as a finite set. -/
def oddPrimeDivs (m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun ℓ => Nat.Prime ℓ ∧ Odd ℓ)

/-- Theorem 1.2: characterization of 3-sparsity over finite fields of odd characteristic. -/
def claim_1 : Prop :=
  ∀ (r e : ℕ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime r → Odd r → 1 ≤ e → Nat.card K = r ^ e →
    ∀ n : ℕ, 1 ≤ n → ¬ r ∣ n →
      (sparsePred K n ↔
        n = ∏ ℓ ∈ oddPrimeDivs ((Nat.card K) ^ 2 - 1), ℓ ^ n.factorization ℓ)

/-- Corollary 1.3: only finitely many primes p with X^p-1 3-sparse over an odd finite field. -/
def claim_2 : Prop :=
  ∀ (r e : ℕ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime r → Odd r → 1 ≤ e → Nat.card K = r ^ e →
    {p : ℕ | Nat.Prime p ∧ sparsePred K p}.Finite

/-- Lemma 2.1: cyclotomic iteration identity. -/
def claim_3 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (r m n : ℕ),
    Nat.Prime r → 1 ≤ m → 1 ≤ n →
    Polynomial.cyclotomic (m * r ^ n) K =
      (Polynomial.cyclotomic (m * r) K).comp (Polynomial.X ^ (r ^ (n - 1)))

/-- Lemma 2.2, first part: product of cyclotomic polynomials. -/
def claim_4 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ), 1 ≤ n →
    (Polynomial.X ^ n - 1 : Polynomial K) =
      ∏ d ∈ n.divisors, Polynomial.cyclotomic d K

/-- Lemma 2.3(a): lifting the exponent for odd prime p dividing a-1. -/
def claim_5 : Prop :=
  ∀ (p a k : ℕ), Nat.Prime p → Odd p → 2 ≤ a → 1 ≤ k → p ∣ a - 1 →
    (a ^ k - 1).factorization p = (a - 1).factorization p + k.factorization p

/-- Lemma 2.3(b): lifting the exponent for p = 2 and odd a, stated over the integers in the even case. -/
def claim_6 : Prop :=
  ∀ (a k : ℕ), 2 ≤ a → 1 ≤ k → Odd a →
    (Odd k → (a ^ k - 1).factorization 2 = (a - 1).factorization 2) ∧
    (Even k → ((a ^ k - 1).factorization 2 : ℤ) =
      ((a ^ 2 - 1).factorization 2 : ℤ) + (k.factorization 2 : ℤ) - 1)

/-- Lemma 2.4: order modulo a product of coprime moduli. -/
def claim_7 : Prop :=
  ∀ (m₁ m₂ a : ℕ) (_hm₁ : 2 ≤ m₁) (_hm₂ : 2 ≤ m₂)
    (_h12 : Nat.Coprime m₁ m₂) (ha1 : Nat.Coprime a m₁) (ha2 : Nat.Coprime a m₂)
    (ha12 : Nat.Coprime a (m₁ * m₂)), 1 ≤ a →
    orderOf (ZMod.unitOfCoprime a ha12) =
      Nat.lcm (orderOf (ZMod.unitOfCoprime a ha1)) (orderOf (ZMod.unitOfCoprime a ha2))

/-- Lemma 2.5(a): order of q modulo powers of 2, under the hypotheses of Lemma 2.5. -/
def claim_8 : Prop :=
  ∀ (q p r e : ℕ), Nat.Prime r → Odd r → 1 ≤ e → q = r ^ e →
    Nat.Prime p → Odd p → p ∣ q ^ 2 - 1 →
    ∀ (k : ℕ), 1 ≤ k → ∀ (hcop : Nat.Coprime q (2 ^ k)),
      (k ≤ (q - 1).factorization 2 → orderOf (ZMod.unitOfCoprime q hcop) = 1) ∧
      ((q - 1).factorization 2 < k →
        orderOf (ZMod.unitOfCoprime q hcop) = 2 ^ (k - (q - 1).factorization 2))

/-- Lemma 2.7: X^m - a divides X^n - 1 iff mM divides n, where M is the order of a. -/
def claim_9 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (m n : ℕ) (u : Kˣ), 1 ≤ m → 1 ≤ n →
    ((Polynomial.X ^ m - Polynomial.C u.val) ∣
      (Polynomial.X ^ n - 1 : Polynomial K) ↔ m * orderOf u ∣ n)

/-- Lemma 2.2 first part: the product of the cyclotomic polynomials over n.divisors. -/
theorem prove_claim_4 : claim_4 := by
  intro K _ _ n hn
  exact (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) K).symm
private lemma isUnit_of_isUnit_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (hf : Function.Injective f) {p : Polynomial K}
    (hu : IsUnit (p.map f)) : IsUnit p := by
  have hmapne : p.map f ≠ 0 := fun h0 => hu.ne_zero (by rw [h0])
  have hne : p ≠ 0 := fun h0 => hmapne (by rw [h0, Polynomial.map_zero])
  have hdeg : p.natDegree = 0 := by
    obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp hu
    have h1 : (p.map f).natDegree = 0 := by rw [← hCr, Polynomial.natDegree_C]
    rwa [Polynomial.natDegree_map_eq_of_injective hf p] at h1
  have hcoeff : p.coeff 0 ≠ 0 := by
    intro hc
    exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, Polynomial.C_0])
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff)

private lemma irreducible_map_of_ringEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {p : Polynomial K} (hp : Irreducible p) :
    Irreducible (p.map e.toRingHom) := by
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id K := by
    ext x
    simp
  rcases hp with ⟨hpu, hpfac⟩
  refine ⟨?_, ?_⟩
  · intro hu
    exact hpu (isUnit_of_isUnit_map e.toRingHom e.injective hu)
  · intro a b hab
    have h1 : (p.map e.toRingHom).map e.symm.toRingHom = p := by
      rw [Polynomial.map_map, hcomp, Polynomial.map_id]
    rw [hab, Polynomial.map_mul] at h1
    rcases hpfac h1.symm with hu | hu
    · exact Or.inl (isUnit_of_isUnit_map e.symm.toRingHom e.symm.injective hu)
    · exact Or.inr (isUnit_of_isUnit_map e.symm.toRingHom e.symm.injective hu)

private lemma sparsePred_of_ringEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {n : ℕ} (h : sparsePred L n) : sparsePred K n := by
  intro g hgirr hgdvd
  have hmapX : ((Polynomial.X ^ n - 1 : Polynomial K)).map e.toRingHom =
      (Polynomial.X ^ n - 1 : Polynomial L) := by
    simp
  have hdvd : g.map e.toRingHom ∣ (Polynomial.X ^ n - 1 : Polynomial L) := by
    rw [← hmapX]
    exact Polynomial.map_dvd e.toRingHom hgdvd
  have hcard := h (g.map e.toRingHom) (irreducible_map_of_ringEquiv e hgirr) hdvd
  rwa [Polynomial.support_map_of_injective g e.injective] at hcard

private lemma sparsePred_zmod3_two : sparsePred (ZMod 3) 2 := by
  intro g hgirr hgdiv
  have hgne : g ≠ 0 := hgirr.ne_zero
  have hdegF : (Polynomial.X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (1 : ZMod 3)
  have hFne : (Polynomial.X ^ 2 - 1 : (ZMod 3)[X]) ≠ 0 := by
    intro hz
    rw [hz] at hdegF
    simp at hdegF
  have hle : g.natDegree ≤ 2 := by
    have h' := Polynomial.natDegree_le_of_dvd hgdiv hFne
    rwa [hdegF] at h'
  have hpos : 0 < g.natDegree := Irreducible.natDegree_pos hgirr
  obtain ⟨q, hq⟩ := hgdiv
  have hc0 : g.coeff 0 * q.coeff 0 = -1 := by
    have h1 : (Polynomial.X ^ 2 - 1 : (ZMod 3)[X]).coeff 0 = -1 := by
      simp
    rw [← h1, hq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  have hc0ne : g.coeff 0 ≠ 0 := by
    intro hzz
    rw [hzz, zero_mul] at hc0
    norm_num at hc0
  have hmem0 : 0 ∈ g.support := Polynomial.mem_support_iff.mpr hc0ne
  have hmemd : g.natDegree ∈ g.support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_natDegree]
    intro hl
    exact hgne (Polynomial.leadingCoeff_eq_zero.mp hl)
  have hne0d : 0 ≠ g.natDegree := by omega
  have hcard2 : 2 ≤ g.support.card := by
    have hsub : ({0, g.natDegree} : Finset ℕ) ⊆ g.support := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmem0
      · rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hmemd
    have hce : ({0, g.natDegree} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using hne0d), Finset.card_singleton]
    calc 2 = ({0, g.natDegree} : Finset ℕ).card := hce.symm
      _ ≤ g.support.card := Finset.card_le_card hsub
  have hcard3 : g.support.card ≤ 3 := by
    have hsub : g.support ⊆ Finset.range (g.natDegree + 1) := by
      intro a ha
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp a ha)
    have hcardle : g.support.card ≤ g.natDegree + 1 := by
      simpa using Finset.card_le_card hsub
    omega
  rcases lt_or_ge g.support.card 3 with hlt | hge
  · left
    omega
  · right
    omega

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcard : Nat.card (ULift (ZMod 3)) = 3 ^ 1 := by
    rw [Nat.card_ulift, Nat.card_zmod]
    norm_num
  have hinst := h 3 1 (ULift (ZMod 3)) (by norm_num) (⟨1, by norm_num⟩ : Odd 3)
    (by norm_num) hcard 2 (by norm_num) (by norm_num)
  have hsparse : sparsePred (ULift (ZMod 3)) 2 :=
    sparsePred_of_ringEquiv ULift.ringEquiv sparsePred_zmod3_two
  have heq : 2 = ∏ ℓ ∈ oddPrimeDivs ((Nat.card (ULift (ZMod 3))) ^ 2 - 1),
      ℓ ^ (2 : ℕ).factorization ℓ := hinst.mp hsparse
  have hq : (Nat.card (ULift (ZMod 3))) ^ 2 - 1 = 8 := by
    rw [hcard]
    norm_num
  rw [hq] at heq
  have hempty : oddPrimeDivs 8 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    simp only [oddPrimeDivs, Finset.mem_filter, Nat.mem_divisors] at hℓ
    obtain ⟨⟨hdvd, -⟩, hprime, hodd⟩ := hℓ
    have hdvd' : ℓ ∣ 2 ^ 3 := by
      rw [show (2 : ℕ) ^ 3 = 8 from by norm_num]
      exact hdvd
    have hdvd2 : ℓ ∣ 2 := hprime.dvd_of_dvd_pow hdvd'
    have hℓ2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd2
    rw [hℓ2] at hodd
    exact absurd hodd (by decide : ¬ Odd (2 : ℕ))
  rw [hempty] at heq
  simp at heq

open Polynomial

/-- If every irreducible factor of F has zero X^1 coefficient, then so does F. -/
private lemma coeff_one_eq_zero_of_forall_irreducible {K : Type*} [Field K] :
    ∀ n : ℕ, ∀ F : K[X], F.natDegree ≤ n →
      (∀ g : K[X], Irreducible g → g ∣ F → g.coeff 1 = 0) → F.coeff 1 = 0 := by
  intro n
  induction n with
  | zero =>
      intro F hdeg _
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | succ n ih =>
      intro F hdeg H
      by_cases hF0 : F.natDegree = 0
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      obtain ⟨g, hgirr, hgF⟩ :=
        Polynomial.exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hF0)
      obtain ⟨h, rfl⟩ := hgF
      have hg1 : g.coeff 1 = 0 := H g hgirr (dvd_mul_right g h)
      have hne : g * h ≠ 0 := by
        intro hz
        exact hF0 (by rw [hz]; simp)
      have hgpos : 0 < g.natDegree := Irreducible.natDegree_pos hgirr
      have hdegh : h.natDegree ≤ n := by
        have hmul := natDegree_mul hgirr.ne_zero (right_ne_zero_of_mul hne)
        omega
      have hh1 : h.coeff 1 = 0 :=
        ih h hdegh (fun g' hg' hdvd' => H g' hg' (hdvd'.trans (dvd_mul_left h g)))
      have hcoeff : (g * h).coeff 1 = g.coeff 0 * h.coeff 1 + g.coeff 1 * h.coeff 0 := by
        rw [coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.coeff i * h.coeff j) 1]
        simp [Finset.sum_range_succ]
      rw [hcoeff, hg1, hh1]
      simp

/-- Two monic polynomials of the same degree, one dividing the other, are equal. -/
private lemma eq_of_monic_of_dvd_of_natDegree_eq {K : Type*} [Field K] {P Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdvd : P ∣ Q) (hdeg : P.natDegree = Q.natDegree) :
    P = Q := by
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hQ.ne_zero)
  have hdegr : r.natDegree = 0 := by
    have hmul := natDegree_mul hP.ne_zero hr0
    rw [← hr] at hmul
    omega
  have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero hdegr
  have hcoeff : r.coeff 0 = 1 := by
    have hlead : (P * r).leadingCoeff = 1 := by rw [← hr]; exact hQ
    rw [leadingCoeff_mul, hP, hrC] at hlead
    simpa using hlead
  have hr1 : r = 1 := by rw [hrC, hcoeff]; simp
  rw [hr, hr1, mul_one]

/-- The characteristic of a finite field of cardinality r^e (r prime) is r. -/
private lemma ringChar_eq_of_card {K : Type*} [Field K] [Fintype K] {r e : ℕ}
    (hr : r.Prime) (he : 1 ≤ e) (hcard : Nat.card K = r ^ e) : ringChar K = r := by
  obtain ⟨n, hpc, hcard2⟩ := FiniteField.card K (ringChar K)
  have hcard3 : Fintype.card K = r ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  rw [hcard3] at hcard2
  have hdvd : ringChar K ∣ r ^ e := by
    rw [hcard2]
    exact dvd_pow_self (ringChar K) (by exact_mod_cast n.pos.ne')
  have hdvd1 : ringChar K ∣ r := hpc.dvd_of_dvd_pow hdvd
  exact (Nat.prime_dvd_prime_iff_eq hpc hr).mp hdvd1

/-- Primes different from the characteristic are nonzero in K. -/
private lemma natCast_ne_zero_of_prime_ne_of_card {K : Type*} [Field K] [Fintype K]
    {r e ℓ : ℕ} (hr : r.Prime) (he : 1 ≤ e) (hcard : Nat.card K = r ^ e)
    (hℓ : ℓ.Prime) (hℓr : ℓ ≠ r) : (ℓ : K) ≠ 0 := by
  intro hzero
  have hdvd : ringChar K ∣ ℓ := (ringChar.spec (R := K) ℓ).mp hzero
  rw [ringChar_eq_of_card hr he hcard] at hdvd
  exact hℓr ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hdvd).symm

/-- Key necessity step: for odd prime p different from the characteristic,
3-sparsity of X^p - 1 forces p ∣ q^2 - 1, where q = #K. -/
private lemma dvd_card_sq_sub_one_of_sparse {K : Type*} [Field K] [Fintype K] {r e p : ℕ}
    (hr : r.Prime) (hrodd : Odd r) (he : 1 ≤ e) (hcard : Nat.card K = r ^ e)
    (hp : p.Prime) (hpodd : Odd p) (hpr : p ≠ r)
    (hsparse : sparsePred K p) :
    p ∣ (Nat.card K) ^ 2 - 1 := by
  by_contra hdvd
  have h2r : r ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Odd (2 : ℕ)) hrodd
  have hpK : (p : K) ≠ 0 :=
    natCast_ne_zero_of_prime_ne_of_card hr he hcard hp hpr
  have h2K : (2 : K) ≠ 0 := by
    have h := natCast_ne_zero_of_prime_ne_of_card hr he hcard Nat.prime_two
      (fun h2 => h2r h2.symm)
    simpa using h
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2le : 2 ≤ p := hp.two_le
  have hcoeffΦ : (cyclotomic p K).coeff 1 = 1 := by
    rw [cyclotomic_prime]
    simp [show 1 < p by omega]
  obtain ⟨g0, hg0irr, hg0dvd, hg0coeff⟩ :
      ∃ g : K[X], Irreducible g ∧ g ∣ cyclotomic p K ∧ g.coeff 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 := coeff_one_eq_zero_of_forall_irreducible (cyclotomic p K).natDegree
      (cyclotomic p K) le_rfl hcon
    rw [hcoeffΦ] at h0
    exact one_ne_zero h0
  set c := g0.leadingCoeff with hcdef
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hg0irr.ne_zero
  set g := g0 * C c⁻¹ with hgdef
  have hgmonic : g.Monic := monic_mul_leadingCoeff_inv hg0irr.ne_zero
  have hgirr : Irreducible g := by
    have hu : IsUnit (C c⁻¹ : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc0))
    rw [hgdef]
    exact (associated_mul_unit_right g0 (C c⁻¹) hu).irreducible_iff.mp hg0irr
  have hgΦ : g ∣ cyclotomic p K := by
    apply dvd_trans _ hg0dvd
    refine ⟨C c, ?_⟩
    rw [hgdef, mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, mul_one]
  have hΦdvdX : cyclotomic p K ∣ (X ^ p - 1 : K[X]) :=
    ⟨X - 1, (cyclotomic_prime_mul_X_sub_one K p).symm⟩
  have hgdvdX : g ∣ (X ^ p - 1 : K[X]) := dvd_trans hgΦ hΦdvdX
  obtain ⟨hX, hhX⟩ := hgdvdX
  have ha0 : g.coeff 1 ≠ 0 := by
    rw [hgdef, coeff_mul_C]
    exact mul_ne_zero hg0coeff (inv_ne_zero hc0)
  have hb0 : g.coeff 0 ≠ 0 := by
    intro hb
    have h0 := congrArg (fun P : K[X] => P.coeff 0) hhX
    simp [coeff_sub, coeff_X_pow, show (0 : ℕ) ≠ p by omega, hb] at h0
  have htpos : 0 < g.natDegree := Irreducible.natDegree_pos hgirr
  obtain ⟨ξ, hξroot⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) g
    (degree_pos_of_irreducible hgirr).ne'
  have hintξ : IsIntegral K ξ := ⟨g, hgmonic, hξroot⟩
  have hξp : ξ ^ p = 1 := by
    have h := congrArg (aeval ξ) hhX
    simp only [map_mul, hξroot, zero_mul] at h
    simp only [map_sub, map_pow, aeval_X, aeval_one] at h
    exact sub_eq_zero.mp h
  have hξΦ : aeval ξ (cyclotomic p K) = 0 := by
    obtain ⟨h, hh⟩ := hgΦ
    have h1 := congrArg (aeval ξ) hh
    simp only [map_mul, hξroot, zero_mul] at h1
    exact h1
  have hξne1 : ξ ≠ 1 := by
    intro h1
    rw [h1] at hξΦ
    have h1eq : aeval (1 : AlgebraicClosure K) (cyclotomic p K) =
        algebraMap K (AlgebraicClosure K) (p : K) := by
      rw [aeval_def, eval₂_at_one]
      simp [eval_one_cyclotomic_prime]
    rw [h1eq] at hξΦ
    exact hpK (FaithfulSMul.algebraMap_injective K (AlgebraicClosure K)
      (by simpa using hξΦ))
  have hξne0 : ξ ≠ 0 := by
    intro h0
    rw [h0] at hξroot
    rw [aeval_def, eval₂_at_zero] at hξroot
    exact hb0 (FaithfulSMul.algebraMap_injective K (AlgebraicClosure K)
      (by simpa using hξroot))
  set uξ : (AlgebraicClosure K)ˣ := Units.mk0 ξ hξne0 with huξdef
  have huξpow : uξ ^ p = 1 := by
    apply Units.ext
    simp [huξdef, hξp]
  have huξne : uξ ≠ 1 := by
    intro h
    apply hξne1
    have h1 := congrArg Units.val h
    simpa [huξdef] using h1
  have hordξ : orderOf uξ = p := orderOf_eq_prime huξpow huξne
  have hminξ : minpoly K ξ = g := by
    obtain ⟨q, hq⟩ := minpoly.dvd K ξ hξroot
    have hqunit : IsUnit q := by
      rw [hq] at hgirr
      rcases hgirr.isUnit_or_isUnit rfl with h1 | h1
      · exact absurd h1 (minpoly.not_isUnit K ξ)
      · exact h1
    obtain ⟨u, hu⟩ := hqunit
    have hassoc : Associated (minpoly K ξ) g := by
      refine ⟨u, ?_⟩
      rw [hq, ← hu]
    exact eq_of_monic_of_associated (minpoly.monic hintξ) hgmonic hassoc
  have hfinξ : Module.finrank K (IntermediateField.adjoin K {ξ}) = g.natDegree := by
    rw [IntermediateField.adjoin.finrank hintξ, hminξ]
  have hdvdQt : p ∣ (Nat.card K) ^ g.natDegree - 1 := by
    haveI : Module.Finite K (IntermediateField.adjoin K {ξ}) :=
      IntermediateField.adjoin.finiteDimensional hintξ
    have hξmem : ξ ∈ IntermediateField.adjoin K {ξ} :=
      IntermediateField.subset_adjoin K {ξ} (Set.mem_singleton ξ)
    have hξL0 : (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) ≠ 0 := by
      intro h
      apply hξne0
      have h1 := congrArg Subtype.val h
      simpa using h1
    have hξLpow : (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) ^ p = 1 := by
      apply Subtype.ext
      simp [hξp]
    have hξLne : (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) ≠ 1 := by
      intro h
      apply hξne1
      have h1 := congrArg Subtype.val h
      simpa using h1
    have hordL : orderOf (Units.mk0 (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) hξL0) = p := by
      apply orderOf_eq_prime
      · apply Units.ext
        simp [hξLpow]
      · intro h
        apply hξLne
        have h1 := congrArg Units.val h
        simpa using h1
    have h1 : p ∣ Nat.card (IntermediateField.adjoin K {ξ}) - 1 := by
      have h2 := orderOf_dvd_natCard
        (Units.mk0 (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) hξL0)
      rw [hordL, Nat.card_units] at h2
      exact h2
    have hcardL : Nat.card (IntermediateField.adjoin K {ξ}) =
        (Nat.card K) ^ g.natDegree := by
      have h := Module.natCard_eq_pow_finrank (K := K)
        (V := IntermediateField.adjoin K {ξ})
      rw [hfinξ] at h
      exact h
    rwa [hcardL] at h1
  have ht3 : 3 ≤ g.natDegree := by
    by_contra hlt
    push_neg at hlt
    have hcases : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
    have hdvd2 : (Nat.card K) ^ g.natDegree - 1 ∣ (Nat.card K) ^ 2 - 1 := by
      rcases hcases with h1 | h1
      · rw [h1]
        obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card K = n + 1 :=
          ⟨Nat.card K - 1, by have := Nat.card_pos (α := K); omega⟩
        refine ⟨n + 2, ?_⟩
        rw [hn]
        have e1 : (n + 1) ^ 2 - 1 = n * (n + 2) := by
          have hrw : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
          omega
        rw [e1, pow_one]
        simp
      · rw [h1]
    exact hdvd (dvd_trans hdvdQt hdvd2)
  have hsupp01t : ({0, 1, g.natDegree} : Finset ℕ) ⊆ g.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_support_iff.mpr hb0
    · exact mem_support_iff.mpr ha0
    · exact mem_support_iff.mpr (by
        have h1 : g.coeff g.natDegree = 1 := by
          rw [← leadingCoeff, hgmonic]
        rw [h1]
        exact one_ne_zero)
  have hsupcard : g.support.card ≤ 3 := by
    rcases hsparse g hgirr (dvd_trans hgΦ hΦdvdX) with h | h <;> omega
  have hcard01t : ({0, 1, g.natDegree} : Finset ℕ).card = 3 := by
    have ht1 : g.natDegree ≠ 1 := by omega
    have ht0 : g.natDegree ≠ 0 := by omega
    simp [Finset.card_insert_of_notMem, ht0, ht1, Ne.symm ht0, Ne.symm ht1]
  have hsuppeq : g.support = {0, 1, g.natDegree} :=
    (Finset.eq_of_subset_of_card_le hsupp01t (by rw [hcard01t]; exact hsupcard)).symm
  have hgeq : g = X ^ g.natDegree + C (g.coeff 1) * X + C (g.coeff 0) := by
    ext n
    by_cases hnt : n = g.natDegree
    · subst hnt
      have h1 : g.coeff g.natDegree = 1 := by rw [← leadingCoeff, hgmonic]
      rw [h1]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      simp [show g.natDegree ≠ 1 by omega, show (1 : ℕ) ≠ g.natDegree by omega,
        show g.natDegree ≠ 0 by omega, show (0 : ℕ) ≠ g.natDegree by omega]
    · by_cases hn1 : n = 1
      · subst hn1
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        simp [show (1 : ℕ) ≠ g.natDegree by omega, show (1 : ℕ) ≠ 0 by omega]
      · by_cases hn0 : n = 0
        · subst hn0
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          simp [show (0 : ℕ) ≠ g.natDegree by omega]
        · have hc0 : g.coeff n = 0 := by
            by_contra hc
            have hmem : n ∈ g.support := mem_support_iff.mpr hc
            rw [hsuppeq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact hn0 h
            · exact hn1 h
            · exact hnt h
          rw [hc0]
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          simp [hnt, hn1, hn0, show (1 : ℕ) ≠ n by omega]
  have hξeq : ξ ^ g.natDegree +
      algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
      algebraMap K (AlgebraicClosure K) (g.coeff 0) = 0 := by
    have h := hξroot
    rw [hgeq] at h
    simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using h
  set η := ξ ^ 2 with hηdef
  have hintη : IsIntegral K η := by
    rw [hηdef]
    exact hintξ.pow 2
  obtain ⟨k, hkp⟩ := hpodd
  have hξ_of_η : ξ = η ^ (k + 1) := by
    rw [hηdef, ← pow_mul]
    have e : 2 * (k + 1) = p + 1 := by omega
    rw [e, pow_add, hξp, pow_one, one_mul]
  have hadjη : IntermediateField.adjoin K {η} = IntermediateField.adjoin K {ξ} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hηdef]
      exact pow_mem (IntermediateField.subset_adjoin K {ξ} (Set.mem_singleton ξ)) 2
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hξ_of_η]
      exact pow_mem (IntermediateField.subset_adjoin K {η} (Set.mem_singleton η)) (k + 1)
  have hminηdeg : (minpoly K η).natDegree = g.natDegree := by
    have h1 := IntermediateField.adjoin.finrank hintη
    rw [hadjη] at h1
    rw [← h1]
    exact hfinξ
  have hηp : η ^ p = 1 := by
    rw [hηdef, ← pow_mul, mul_comm 2 p, pow_mul, hξp, one_pow]
  have hηne1 : η ≠ 1 := by
    intro hη1
    have hdvd2 : orderOf uξ ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      apply Units.ext
      have hξ2 : ξ ^ 2 = 1 := by rw [← hηdef]; exact hη1
      simpa [huξdef] using hξ2
    rw [hordξ] at hdvd2
    have hp2eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd2
    omega
  have hΦη : aeval η (cyclotomic p K) = 0 := by
    have h := congrArg (aeval η) (cyclotomic_prime_mul_X_sub_one K p)
    simp only [map_mul, map_sub, map_pow, aeval_X, aeval_one, hηp, sub_self] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact h1
    · exfalso
      exact hηne1 (sub_eq_zero.mp h1)
  rcases Nat.even_or_odd g.natDegree with htev | htod
  · obtain ⟨s, hs⟩ := htev
    have hts : g.natDegree = 2 * s := by omega
    have hs2 : 2 ≤ s := by omega
    set G : K[X] := X ^ g.natDegree + C (2 * g.coeff 0) * X ^ s +
      C (-(g.coeff 1) ^ 2) * X ^ 1 + C ((g.coeff 0) ^ 2) with hGdef
    have hGcoefft : G.coeff g.natDegree = 1 := by
      simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
      simp [show g.natDegree ≠ s by omega, show g.natDegree ≠ 1 by omega,
        show g.natDegree ≠ 0 by omega]
    have hGdeg : G.natDegree = g.natDegree := by
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
        simp [show n ≠ g.natDegree by omega, show n ≠ s by omega,
          show n ≠ 1 by omega, show n ≠ 0 by omega]
      · exact le_natDegree_of_ne_zero (by rw [hGcoefft]; exact one_ne_zero)
    have hGmonic : G.Monic := by
      show G.leadingCoeff = 1
      rw [leadingCoeff, hGdeg]
      exact hGcoefft
    have hGcoeffs : G.coeff s = 2 * g.coeff 0 ∧ G.coeff 1 = -((g.coeff 1) ^ 2) ∧
        G.coeff 0 = (g.coeff 0) ^ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C] <;>
        simp [show s ≠ g.natDegree by omega, show s ≠ 1 by omega, show s ≠ 0 by omega,
          show (1 : ℕ) ≠ g.natDegree by omega, show (1 : ℕ) ≠ s by omega,
          show (1 : ℕ) ≠ 0 by omega,
          show (0 : ℕ) ≠ g.natDegree by omega, show (0 : ℕ) ≠ s by omega,
          show (0 : ℕ) ≠ 1 by omega]
    have hGcard4 : 4 ≤ G.support.card := by
      have hsub : ({0, 1, s, g.natDegree} : Finset ℕ) ⊆ G.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_support_iff.mpr (by rw [hGcoeffs.2.2]; exact pow_ne_zero 2 hb0)
        · exact mem_support_iff.mpr (by
            rw [hGcoeffs.2.1]; exact neg_ne_zero.mpr (pow_ne_zero 2 ha0))
        · exact mem_support_iff.mpr (by
            rw [hGcoeffs.1]; exact mul_ne_zero h2K hb0)
        · exact mem_support_iff.mpr (by rw [hGcoefft]; exact one_ne_zero)
      have hcardset : ({0, 1, s, g.natDegree} : Finset ℕ).card = 4 :=
        Finset.card_eq_four.mpr ⟨0, 1, s, g.natDegree, by omega, by omega, by omega,
          by omega, by omega, by omega, rfl⟩
      calc 4 = ({0, 1, s, g.natDegree} : Finset ℕ).card := hcardset.symm
        _ ≤ G.support.card := Finset.card_le_card hsub
    have hGroot : aeval η G = 0 := by
      have hfac : aeval η G =
          (ξ ^ g.natDegree +
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) *
          (ξ ^ g.natDegree -
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) := by
        rw [hGdef]
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, pow_one]
        rw [hηdef]
        have e1 : (ξ ^ 2) ^ g.natDegree = (ξ ^ g.natDegree) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        have e2 : (ξ ^ 2) ^ s = ξ ^ g.natDegree := by
          rw [← pow_mul, hts]
        rw [e1, e2]
        simp only [map_mul, map_pow, map_neg, map_ofNat]
        ring
      rw [hfac, hξeq, zero_mul]
    have hminηeqG : minpoly K η = G :=
      eq_of_monic_of_dvd_of_natDegree_eq (minpoly.monic hintη) hGmonic
        (minpoly.dvd K η hGroot) (by rw [hminηdeg, hGdeg])
    have hsuppη := hsparse (minpoly K η) (minpoly.irreducible hintη)
      (dvd_trans (minpoly.dvd K η hΦη) hΦdvdX)
    rw [hminηeqG] at hsuppη
    rcases hsuppη with h | h <;> omega
  · obtain ⟨s, hs⟩ := htod
    have ht2s : g.natDegree = 2 * s + 1 := hs
    have hs1 : 1 ≤ s := by omega
    set G : K[X] := X ^ g.natDegree + C (2 * g.coeff 1) * X ^ (s + 1) +
      C ((g.coeff 1) ^ 2) * X ^ 1 + C (-(g.coeff 0) ^ 2) with hGdef
    have hGcoefft : G.coeff g.natDegree = 1 := by
      simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
      simp [show g.natDegree ≠ s + 1 by omega, show g.natDegree ≠ 1 by omega,
        show g.natDegree ≠ 0 by omega]
    have hGdeg : G.natDegree = g.natDegree := by
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
        simp [show n ≠ g.natDegree by omega, show n ≠ s + 1 by omega,
          show n ≠ 1 by omega, show n ≠ 0 by omega]
      · exact le_natDegree_of_ne_zero (by rw [hGcoefft]; exact one_ne_zero)
    have hGmonic : G.Monic := by
      show G.leadingCoeff = 1
      rw [leadingCoeff, hGdeg]
      exact hGcoefft
    have hGcoeffs : G.coeff (s + 1) = 2 * g.coeff 1 ∧ G.coeff 1 = (g.coeff 1) ^ 2 ∧
        G.coeff 0 = -((g.coeff 0) ^ 2) := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C] <;>
        simp [show s + 1 ≠ g.natDegree by omega, show s + 1 ≠ 1 by omega,
          show s + 1 ≠ 0 by omega,
          show (1 : ℕ) ≠ g.natDegree by omega, show (1 : ℕ) ≠ s + 1 by omega,
          show (1 : ℕ) ≠ 0 by omega,
          show (0 : ℕ) ≠ g.natDegree by omega, show (0 : ℕ) ≠ s + 1 by omega,
          show (0 : ℕ) ≠ 1 by omega] <;>
        (try intro hs0) <;> (try exact absurd hs0 (by omega))
    have hGcard4 : 4 ≤ G.support.card := by
      have hsub : ({0, 1, s + 1, g.natDegree} : Finset ℕ) ⊆ G.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_support_iff.mpr (by rw [hGcoeffs.2.2]; exact neg_ne_zero.mpr (pow_ne_zero 2 hb0))
        · exact mem_support_iff.mpr (by rw [hGcoeffs.2.1]; exact pow_ne_zero 2 ha0)
        · exact mem_support_iff.mpr (by rw [hGcoeffs.1]; exact mul_ne_zero h2K ha0)
        · exact mem_support_iff.mpr (by rw [hGcoefft]; exact one_ne_zero)
      have hcardset : ({0, 1, s + 1, g.natDegree} : Finset ℕ).card = 4 :=
        Finset.card_eq_four.mpr ⟨0, 1, s + 1, g.natDegree, by omega, by omega, by omega,
          by omega, by omega, by omega, rfl⟩
      calc 4 = ({0, 1, s + 1, g.natDegree} : Finset ℕ).card := hcardset.symm
        _ ≤ G.support.card := Finset.card_le_card hsub
    have hGroot : aeval η G = 0 := by
      have hfac : aeval η G =
          (ξ ^ g.natDegree +
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) *
          (ξ ^ g.natDegree +
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ -
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) := by
        rw [hGdef]
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, pow_one]
        rw [hηdef]
        have e1 : (ξ ^ 2) ^ g.natDegree = (ξ ^ g.natDegree) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        have e2 : (ξ ^ 2) ^ (s + 1) = ξ ^ (g.natDegree + 1) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [e1, e2, pow_add]
        simp only [map_mul, map_pow, map_neg, map_ofNat]
        ring
      rw [hfac, hξeq, zero_mul]
    have hminηeqG : minpoly K η = G :=
      eq_of_monic_of_dvd_of_natDegree_eq (minpoly.monic hintη) hGmonic
        (minpoly.dvd K η hGroot) (by rw [hminηdeg, hGdeg])
    have hsuppη := hsparse (minpoly K η) (minpoly.irreducible hintη)
      (dvd_trans (minpoly.dvd K η hΦη) hΦdvdX)
    rw [hminηeqG] at hsuppη
    rcases hsuppη with h | h <;> omega

theorem prove_claim_2 : claim_2 := by
  intro r e K _ _ hr hrodd he hcard
  have hqodd : Odd (Nat.card K) := by
    rw [hcard]
    exact hrodd.pow
  have hqge : 3 ≤ Nat.card K := by
    have hr3 : 3 ≤ r := by
      obtain ⟨k, hk⟩ := hrodd
      have := hr.two_le
      omega
    rw [hcard]
    calc 3 ≤ r ^ 1 := by simpa using hr3
      _ ≤ r ^ e := Nat.pow_le_pow_right (by omega) he
  have hsubset : {p : ℕ | p.Prime ∧ sparsePred K p} ⊆
      ↑({r} ∪ ((Nat.card K) ^ 2 - 1).divisors) := by
    intro p hp
    obtain ⟨hpprime, hpsparse⟩ := hp
    have hpos : (Nat.card K) ^ 2 - 1 ≠ 0 := by
      have h9 : 9 ≤ (Nat.card K) ^ 2 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ (Nat.card K) ^ 2 := Nat.pow_le_pow_left hqge 2
      omega
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_coe, Nat.mem_divisors]
    by_cases hpr : p = r
    · exact Or.inl hpr
    · right
      by_cases hp2 : p = 2
      · subst hp2
        refine ⟨?_, hpos⟩
        obtain ⟨k, hk⟩ := hqodd
        refine ⟨2 * k * (k + 1), ?_⟩
        rw [hk]
        have e : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
        rw [e]
        simp [Nat.add_sub_cancel]
        ring
      · have hpodd : Odd p := by
          rcases hpprime.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact Nat.odd_iff.mpr h
        exact ⟨dvd_card_sq_sub_one_of_sparse hr hrodd he hcard hpprime hpodd hpr
          hpsparse, hpos⟩
  refine Set.Finite.subset (Finset.finite_toSet ({r} ∪ ((Nat.card K) ^ 2 - 1).divisors)) ?_
  simpa using hsubset
open Polynomial

theorem prove_claim_3 : claim_3 := by
  intro K _ _ r m n hr hm hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hm hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiv : r ∣ m * r ^ (k + 1) := ⟨m * r ^ k, by rw [pow_succ]; ring⟩
    have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic hr hdiv K
    rw [Polynomial.expand_eq_comp_X_pow] at hexp
    have hidx : m * r ^ (k + 1 + 1) = (m * r ^ (k + 1)) * r := by
      rw [pow_succ]; ring
    rw [hidx, ← hexp, ih, Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ']
theorem prove_claim_5 : claim_5 := by
  intro p a k hp hodd ha hk hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hnot : ¬ p ∣ a := by
    intro hpa
    have hdvdI : (p : ℤ) ∣ (a : ℤ) - 1 := by
      have e : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by
        rw [Int.ofNat_sub (by omega)]
        simp
      rw [← e]
      exact_mod_cast hdvd
    have hpaI : (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast hpa
    have h1I : (p : ℤ) ∣ (1 : ℤ) := by
      have h := dvd_sub hpaI hdvdI
      rwa [show (a : ℤ) - ((a : ℤ) - 1) = 1 by ring] at h
    have h1 : p ∣ 1 := by exact_mod_cast h1I
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    have := hp.two_le
    omega
  have key := Nat.multiplicity_pow_sub_pow hodd (x := a) (y := 1) (n := k) ha hdvd hnot (by omega)
  simp only [one_pow] at key
  simp only [Nat.factorization_def _ hp]
  exact key
theorem prove_claim_6 : claim_6 := by
  intro a k ha hk hodd
  have hnot2a : ¬ 2 ∣ a := by
    intro hdvd
    have heven : Even a := even_iff_two_dvd.mpr hdvd
    exact Nat.not_even_iff_odd.mpr hodd heven
  have ha1 : 1 < a := by omega
  have hkne : k ≠ 0 := by omega
  have ha1ne : a - 1 ≠ 0 := by omega
  constructor
  · intro hkodd
    have hSodd : Odd (∑ i ∈ Finset.range k, a ^ i) := by
      rw [Finset.odd_sum_iff_odd_card_odd]
      have hf : (Finset.range k).filter (fun i => Odd (a ^ i)) = Finset.range k := by
        apply Finset.filter_true_of_mem
        intro i _
        exact hodd.pow
      rw [hf, Finset.card_range]
      exact hkodd
    have hSne : (∑ i ∈ Finset.range k, a ^ i) ≠ 0 := by
      obtain ⟨m, hm⟩ := hSodd
      omega
    have hfact : a ^ k - 1 = (∑ i ∈ Finset.range k, a ^ i) * (a - 1) :=
      (geom_sum_mul_of_one_le (show (1 : ℕ) ≤ a by omega) k).symm
    rw [hfact, Nat.factorization_mul hSne ha1ne, Finsupp.add_apply]
    have hS0 : (∑ i ∈ Finset.range k, a ^ i).factorization 2 = 0 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      apply multiplicity_eq_zero_of_not_dvd
      intro hdvd
      have heven : Even (∑ i ∈ Finset.range k, a ^ i) := even_iff_two_dvd.mpr hdvd
      exact Nat.not_even_iff_odd.mpr hSodd heven
    rw [hS0, zero_add]
  · intro hkeven
    have hmk := Nat.multiplicity_pow_two_sub_one (x := a) (n := k) ha1 hnot2a hkne hkeven
    have h2fact : a ^ 2 - 1 = (a + 1) * (a - 1) := by
      have h := geom_sum_mul_of_one_le (show (1 : ℕ) ≤ a by omega) 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        zero_add] at h
      rw [← h, add_comm]
    have hm2 : multiplicity 2 (a ^ 2 - 1) = multiplicity 2 (a + 1) + multiplicity 2 (a - 1) := by
      rw [h2fact]
      have hfin : FiniteMultiplicity 2 ((a + 1) * (a - 1)) :=
        Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, mul_pos (by omega) (by omega)⟩
      exact multiplicity_mul Nat.prime_two.prime hfin
    simp only [← Nat.multiplicity_eq_factorization Nat.prime_two]
    rw [hm2]
    push_cast
    have hmkZ : ((multiplicity 2 (a ^ k - 1) : ℕ) : ℤ) + 1 =
        ((multiplicity 2 (a + 1) : ℕ) : ℤ) + ((multiplicity 2 (a - 1) : ℕ) : ℤ) +
          ((multiplicity 2 k : ℕ) : ℤ) := by
      exact_mod_cast hmk
    push_cast at hmkZ
    linear_combination hmkZ
theorem prove_claim_7 : claim_7 := by
  intro m₁ m₂ a _hm₁ _hm₂ h12 ha1 ha2 ha12 _ha
  have key : ∀ (m t : ℕ) (hc : Nat.Coprime a m),
      ((ZMod.unitOfCoprime a hc) ^ t = 1 ↔ a ^ t ≡ 1 [MOD m]) := by
    intro m t hc
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  apply Nat.dvd_antisymm
  · -- order modulo m₁*m₂ divides lcm: a^lcm ≡ 1 modulo each factor, hence modulo product
    rw [orderOf_dvd_iff_pow_eq_one, key (m₁ * m₂) _ ha12,
      ← Nat.modEq_and_modEq_iff_modEq_mul h12]
    constructor
    · rw [← key m₁ _ ha1]
      exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
    · rw [← key m₂ _ ha2]
      exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  · -- each factor order divides order modulo m₁*m₂, hence their lcm does
    rw [Nat.lcm_dvd_iff]
    constructor
    · rw [orderOf_dvd_iff_pow_eq_one, key m₁ _ ha1]
      have hpow : a ^ orderOf (ZMod.unitOfCoprime a ha12) ≡ 1 [MOD m₁ * m₂] :=
        (key (m₁ * m₂) _ ha12).mp (pow_orderOf_eq_one _)
      exact hpow.of_dvd (dvd_mul_right m₁ m₂)
    · rw [orderOf_dvd_iff_pow_eq_one, key m₂ _ ha2]
      have hpow : a ^ orderOf (ZMod.unitOfCoprime a ha12) ≡ 1 [MOD m₁ * m₂] :=
        (key (m₁ * m₂) _ ha12).mp (pow_orderOf_eq_one _)
      exact hpow.of_dvd (dvd_mul_left m₂ m₁)
open Polynomial

theorem prove_claim_9 : claim_9 := by
  intro K _ _ m n u hm _hn
  obtain ⟨q, r, hn_eq, hrlt⟩ :
      ∃ q r : ℕ, n = m * q + r ∧ r < m :=
    ⟨n / m, n % m, (Nat.div_add_mod n m).symm, Nat.mod_lt n hm⟩
  have ha0 : (u : K) ≠ 0 := Units.ne_zero u
  -- X^n - 1 = X^r * ((X^m)^q - (u.val)^q) + (X^r * (u.val)^q - 1)
  have hdecomp : (X ^ n - 1 : K[X]) =
      X ^ r * ((X ^ m) ^ q - C ((u : K) ^ q)) + (X ^ r * C ((u : K) ^ q) - 1) := by
    have e1 : (X : K[X]) ^ n = X ^ r * (X ^ m) ^ q := by
      conv_lhs => rw [hn_eq]
      rw [pow_add, pow_mul, mul_comm]
    rw [e1]; ring
  have h1 : (X ^ m - C (u : K) : K[X]) ∣ X ^ r * ((X ^ m) ^ q - C ((u : K) ^ q)) := by
    apply Dvd.dvd.mul_left
    have e2 : (C (u : K) : K[X]) ^ q = C ((u : K) ^ q) := (map_pow C _ _).symm
    rw [← e2]
    exact sub_dvd_pow_sub_pow _ _ _
  have hdvdiff : ((X ^ m - C (u : K)) ∣ (X ^ n - 1 : K[X])) ↔
      ((X ^ m - C (u : K)) ∣ (X ^ r * C ((u : K) ^ q) - 1 : K[X])) := by
    rw [hdecomp]
    constructor
    · intro h
      have h' := dvd_sub h h1
      rwa [add_sub_cancel_left] at h'
    · intro h
      exact dvd_add h1 h
  have hdeg : (X ^ m - C (u : K) : K[X]).natDegree = m := natDegree_X_pow_sub_C _
  have hrem_deg : (X ^ r * C ((u : K) ^ q) - 1 : K[X]).natDegree ≤ r := by
    have hle1 : (X ^ r * C ((u : K) ^ q) : K[X]).natDegree ≤ r := by
      calc (X ^ r * C ((u : K) ^ q) : K[X]).natDegree
          ≤ (X ^ r).natDegree + (C ((u : K) ^ q)).natDegree := natDegree_mul_le
        _ ≤ r + 0 := add_le_add (natDegree_X_pow_le r) (natDegree_C _).le
        _ = r := add_zero r
    have hle2 : (1 : K[X]).natDegree ≤ r := by simp
    exact (natDegree_sub_le _ _).trans (max_le hle1 hle2)
  have hdvd0 : ((X ^ m - C (u : K)) ∣ (X ^ r * C ((u : K) ^ q) - 1 : K[X])) ↔
      (X ^ r * C ((u : K) ^ q) - 1 : K[X]) = 0 := by
    constructor
    · intro h
      by_contra hne
      have hle := natDegree_le_of_dvd h hne
      rw [hdeg] at hle
      omega
    · intro h; rw [h]; exact dvd_zero _
  have hcoeff : ∀ k : ℕ, (X ^ r * C ((u : K) ^ q) - 1 : K[X]).coeff k =
      (if k = r then (u : K) ^ q else 0) - (if k = 0 then 1 else 0) := by
    intro k
    rw [coeff_sub, mul_comm (X ^ r) (C ((u : K) ^ q)), coeff_C_mul_X_pow]
    by_cases hkr : k = r <;> by_cases hk0 : k = 0 <;> simp [hkr, hk0, coeff_one]
  have hrem : (X ^ r * C ((u : K) ^ q) - 1 : K[X]) = 0 ↔ r = 0 ∧ u ^ q = 1 := by
    constructor
    · intro h0
      have hc : ∀ k : ℕ, (X ^ r * C ((u : K) ^ q) - 1 : K[X]).coeff k = 0 := by
        intro k; rw [h0]; simp
      by_cases hr0 : r = 0
      · refine ⟨hr0, ?_⟩
        have h00 := hc 0
        rw [hcoeff 0] at h00
        simp [hr0] at h00
        have haq : (u : K) ^ q = 1 := sub_eq_zero.mp h00
        apply Units.ext
        simp [haq]
      · exfalso
        have hzero : (u : K) ^ q = 0 := by
          have hrr := hc r
          rw [hcoeff r] at hrr
          simp [hr0] at hrr
        exact (pow_ne_zero q ha0) hzero
    · rintro ⟨hr0, hu⟩
      have haq : (u : K) ^ q = 1 := by
        have h := congrArg Units.val hu
        simpa using h
      subst hr0
      ext k
      rw [hcoeff k]
      simp only [coeff_zero]
      by_cases hk0 : k = 0 <;> simp [hk0, haq]
  rw [hdvdiff, hdvd0, hrem]
  constructor
  · rintro ⟨hr0, hu⟩
    have hn_eq0 : n = m * q := by rw [hn_eq, hr0, add_zero]
    have hord : orderOf u ∣ q := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [hn_eq0]
    exact Nat.mul_dvd_mul_left m hord
  · intro hdiv
    have hmdvd : m ∣ n := dvd_trans (dvd_mul_right m (orderOf u)) hdiv
    have hr0 : r = 0 := by
      have hmod : n % m = r := by
        rw [hn_eq, add_comm (m * q) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      rw [← hmod]
      exact Nat.dvd_iff_mod_eq_zero.mp hmdvd
    have hn_eq0 : n = m * q := by rw [hn_eq, hr0, add_zero]
    refine ⟨hr0, ?_⟩
    rw [← orderOf_dvd_iff_pow_eq_one]
    apply (Nat.mul_dvd_mul_iff_left hm).mp
    rw [← hn_eq0]
    exact hdiv
theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hcop : Nat.Coprime 7 (2 ^ 3) := by decide
  have hfact : (7 - 1).factorization 2 = 1 := by
    have hp2 : Nat.Prime 2 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have h6 : (7 - 1) = 2 * 3 := rfl
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization hp2, Nat.Prime.factorization hp3]
    simp
  have hspec := h 7 3 7 1 (by norm_num) (⟨3, by norm_num⟩) (by norm_num) (by norm_num)
    (by norm_num) (⟨1, by norm_num⟩) (by decide) 3 (by norm_num) hcop
  have hlt : (7 - 1).factorization 2 < 3 := by rw [hfact]; norm_num
  have hord := hspec.2 hlt
  rw [hfact] at hord
  have hsq : ((ZMod.unitOfCoprime 7 hcop : ZMod (2 ^ 3))) ^ 2 = 1 := by
    rw [ZMod.coe_unitOfCoprime]
    decide
  have hu2 : (ZMod.unitOfCoprime 7 hcop) ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hsq
  have hdvd : orderOf (ZMod.unitOfCoprime 7 hcop) ∣ 2 :=
    orderOf_dvd_iff_pow_eq_one.mpr hu2
  rw [hord] at hdvd
  norm_num at hdvd

end Audit.A3539
