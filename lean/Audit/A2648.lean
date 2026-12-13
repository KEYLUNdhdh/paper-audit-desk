import Mathlib

set_option autoImplicit false

namespace Audit.A2648

open Polynomial Finset Classical


variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Polynomials of degree < n over a finite field form a fintype (via degreeLTEquiv). -/
noncomputable instance (n : ℕ) : Fintype ↥(Polynomial.degreeLT K n) :=
  Fintype.ofEquiv _ (Polynomial.degreeLTEquiv K n).toEquiv.symm

/-- Cardinality of degreeLT K n is (card K)^n. -/
lemma card_degreeLT (n : ℕ) :
    Fintype.card ↥(Polynomial.degreeLT K n) = (Fintype.card K) ^ n := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv K n).toEquiv, Fintype.card_fun,
    Fintype.card_fin]

/-- Two monic polynomials that are associated are equal. -/
lemma monic_eq_of_associated {a b : K[X]} (ha : a.Monic) (hb : b.Monic)
    (h : Associated a b) : a = b := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, -, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have ha1 : a.leadingCoeff = 1 := ha
  have hlc : (u : K[X]).leadingCoeff = 1 := by
    have h1 : (a * (u : K[X])).leadingCoeff = 1 := by rw [hu]; exact hb
    rwa [leadingCoeff_mul, ha1, one_mul] at h1
  rw [← hcu] at hlc
  simp only [leadingCoeff_C] at hlc
  have hu1 : (u : K[X]) = 1 := by rw [← hcu, hlc, map_one]
  rw [hu1, mul_one] at hu
  exact hu

/-- Normalized gcd (monic) for polynomials. -/
noncomputable def gcdm (a b : K[X]) : K[X] := normalize (EuclideanDomain.gcd a b)

/-- Normalized lcm (monic) for polynomials. -/
noncomputable def lcmm (a b : K[X]) : K[X] := normalize (EuclideanDomain.lcm a b)

lemma gcdm_monic {a b : K[X]} (h : a ≠ 0 ∨ b ≠ 0) : (gcdm a b).Monic := by
  apply Polynomial.monic_normalize
  intro h0
  obtain ⟨ha0, hb0⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h0
  rcases h with h | h
  · exact h ha0
  · exact h hb0

lemma lcmm_monic {a b : K[X]} (h : EuclideanDomain.lcm a b ≠ 0) : (lcmm a b).Monic :=
  Polynomial.monic_normalize h

lemma associated_gcdm {a b : K[X]} : Associated (gcdm a b) (EuclideanDomain.gcd a b) :=
  (associated_normalize _).symm

lemma associated_lcmm {a b : K[X]} : Associated (lcmm a b) (EuclideanDomain.lcm a b) :=
  (associated_normalize _).symm

lemma gcdm_dvd_left (a b : K[X]) : gcdm a b ∣ a :=
  associated_gcdm.dvd.trans (EuclideanDomain.gcd_dvd_left a b)

lemma gcdm_dvd_right (a b : K[X]) : gcdm a b ∣ b :=
  associated_gcdm.dvd.trans (EuclideanDomain.gcd_dvd_right a b)

lemma dvd_gcdm {a b c : K[X]} (ha : c ∣ a) (hb : c ∣ b) : c ∣ gcdm a b :=
  (EuclideanDomain.dvd_gcd ha hb).trans associated_gcdm.symm.dvd

lemma dvd_lcmm_left (a b : K[X]) : a ∣ lcmm a b :=
  (EuclideanDomain.dvd_lcm_left a b).trans associated_lcmm.symm.dvd

lemma dvd_lcmm_right (a b : K[X]) : b ∣ lcmm a b :=
  (EuclideanDomain.dvd_lcm_right a b).trans associated_lcmm.symm.dvd

lemma lcmm_dvd {a b c : K[X]} (ha : a ∣ c) (hb : b ∣ c) : lcmm a b ∣ c :=
  associated_lcmm.dvd.trans (EuclideanDomain.lcm_dvd ha hb)

lemma natDegree_gcdm (a b : K[X]) :
    (gcdm a b).natDegree = (EuclideanDomain.gcd a b).natDegree :=
  natDegree_normalize

lemma natDegree_lcmm (a b : K[X]) :
    (lcmm a b).natDegree = (EuclideanDomain.lcm a b).natDegree :=
  natDegree_normalize

lemma lcmm_ne_zero_of_monic {a b : K[X]} (ha : a.Monic) (hb : b.Monic) :
    EuclideanDomain.lcm a b ≠ 0 := by
  have hne : EuclideanDomain.gcd a b * EuclideanDomain.lcm a b ≠ 0 := by
    rw [EuclideanDomain.gcd_mul_lcm]
    exact mul_ne_zero ha.ne_zero hb.ne_zero
  exact (mul_ne_zero_iff.mp hne).2

/-- gcd times lcm equals the product, for monic nonzero a b (normalized versions). -/
lemma gcdm_mul_lcmm {a b : K[X]} (ha : a.Monic) (hb : b.Monic) :
    gcdm a b * lcmm a b = a * b := by
  have hassoc : Associated (gcdm a b * lcmm a b) (a * b) := by
    obtain ⟨u1, hu1⟩ := associated_gcdm (a := a) (b := b)
    obtain ⟨u2, hu2⟩ := associated_lcmm (a := a) (b := b)
    refine ⟨u1 * u2, ?_⟩
    have hcalc : (gcdm a b * lcmm a b) * ((u1 * u2 : K[X]ˣ) : K[X])
        = (gcdm a b * (u1 : K[X])) * (lcmm a b * (u2 : K[X])) := by
      rw [Units.val_mul]; ring
    rw [hcalc, hu1, hu2, EuclideanDomain.gcd_mul_lcm]
  exact monic_eq_of_associated ((gcdm_monic (Or.inl ha.ne_zero)).mul
    (lcmm_monic (lcmm_ne_zero_of_monic ha hb))) (ha.mul hb) hassoc

/-- Multiplicity of p in d. -/
noncomputable def cnt (p d : K[X]) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors d)

lemma cnt_mul {p a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    cnt p (a * b) = cnt p a + cnt p b := by
  simp [cnt, UniqueFactorizationMonoid.normalizedFactors_mul ha hb, Multiset.count_add]

lemma cnt_eq_zero_of_not_dvd {p d : K[X]} (h : ¬ p ∣ d) : cnt p d = 0 := by
  by_contra h0
  exact h (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
    (Multiset.count_pos.mp (Nat.pos_of_ne_zero h0)))

lemma cnt_pos_of_dvd {p d : K[X]} (hd : d ≠ 0) (hp : Irreducible p) (hpm : p.Monic)
    (h : p ∣ d) : 0 < cnt p d := by
  obtain ⟨q, hq, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hd hp h
  have hqmonic : q.Monic := by
    have h1 := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    rw [← h1]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq)
  have hpq : p = q := monic_eq_of_associated hpm hqmonic hassoc
  rw [cnt, hpq]
  exact Multiset.count_pos.mpr hq

lemma pow_cnt_dvd {p d : K[X]} (hd : d ≠ 0) : p ^ (cnt p d) ∣ d := by
  classical
  have hprod : Associated (UniqueFactorizationMonoid.normalizedFactors d).prod d :=
    UniqueFactorizationMonoid.prod_normalizedFactors hd
  have hsplit := Multiset.filter_add_not (fun a => a = p)
    (UniqueFactorizationMonoid.normalizedFactors d)
  have hdvd : p ^ (cnt p d) ∣ (UniqueFactorizationMonoid.normalizedFactors d).prod := by
    rw [← hsplit, Multiset.prod_add, Multiset.filter_eq']
    simp only [cnt, Multiset.prod_replicate]
    exact dvd_mul_right _ _
  exact hdvd.trans hprod.dvd

lemma cnt_pow_self {p : K[X]} (hp : Irreducible p) (hpm : p.Monic) (k : ℕ) :
    cnt p (p ^ k) = k := by
  classical
  rw [cnt, UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hp,
    hpm.normalize_eq_self, Multiset.count_replicate_self]

lemma cnt_mul_pow_self {p g : K[X]} (hp : Irreducible p) (hpm : p.Monic)
    (hg : g ≠ 0) (hpg : ¬ p ∣ g) (r : ℕ) : cnt p (g * p ^ r) = r := by
  rw [cnt_mul hg (pow_ne_zero _ hp.ne_zero), cnt_eq_zero_of_not_dvd hpg, cnt_pow_self hp hpm,
    zero_add]

lemma natDegree_pos_of_monic_irreducible {p : K[X]} (hpm : p.Monic) (hp : Irreducible p) :
    1 ≤ p.natDegree := by
  by_contra h
  push_neg at h
  have h0 : p.natDegree = 0 := by omega
  have hp1 : p = 1 := by
    have hpm1 : p.leadingCoeff = 1 := hpm
    have hcoeff1 : p.coeff 0 = 1 := by rw [← h0]; exact hpm1
    rw [eq_C_of_natDegree_eq_zero h0, hcoeff1]
    simp
  rw [hp1] at hp
  exact hp.not_isUnit isUnit_one

/-- Associated irreducible divisors are equal when monic. -/
lemma eq_of_monic_irreducible_dvd {p q : K[X]} (hp : Irreducible p) (hq : Irreducible q)
    (hpm : p.Monic) (hqm : q.Monic) (h : p ∣ q) : p = q := by
  obtain ⟨u, hu⟩ := h
  rcases hq.isUnit_or_isUnit hu with hpu | huu
  · exact absurd hpu hp.not_isUnit
  · obtain ⟨U, hU⟩ := huu
    have hassoc : Associated p q := ⟨U, by rw [hu, hU]⟩
    exact monic_eq_of_associated hpm hqm hassoc

/-- A prime dividing a finite product divides one factor. -/
lemma prime_dvd_finset_prod {ι : Type*} {q : K[X]} (hq : Prime q) {s : Finset ι}
    {f : ι → K[X]} (h : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hq.not_unit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_or_dvd h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hd⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hd⟩

/-- Product of monic polynomials is monic. -/
lemma monic_finset_prod {ι : Type*} {s : Finset ι} {f : ι → K[X]}
    (h : ∀ i ∈ s, (f i).Monic) : (∏ i ∈ s, f i).Monic := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Monic.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma modByMonic_eq_iff_dvd_sub {q a b : K[X]} (hq : q.Monic) :
    a %ₘ q = b %ₘ q ↔ q ∣ a - b := by
  constructor
  · intro h
    have h1 : q ∣ a - a %ₘ q := ⟨a /ₘ q, by linear_combination -(modByMonic_add_div a q)⟩
    have h2 : q ∣ b - b %ₘ q := ⟨b /ₘ q, by linear_combination -(modByMonic_add_div b q)⟩
    have h3 : a - b = (a - a %ₘ q) - (b - b %ₘ q) := by rw [h]; ring
    rw [h3]
    exact dvd_sub h1 h2
  · intro h
    exact modByMonic_eq_of_dvd_sub hq h

lemma modByMonic_eq_of_dvd {m m' f g : K[X]} (hm : m.Monic) (hm' : m'.Monic)
    (hdvd : m ∣ m') (h : f %ₘ m' = g %ₘ m') : f %ₘ m = g %ₘ m :=
  modByMonic_eq_of_dvd_sub hm (hdvd.trans ((modByMonic_eq_iff_dvd_sub hm').mp h))

lemma modByMonic_self_of_degree_lt {u m : K[X]} (hm : m.Monic)
    (h : u.degree < m.degree) : u %ₘ m = u := by
  by_cases hu : u = 0
  · simp [hu]
  have hnat : u.natDegree < m.natDegree := by
    have h2 := (natDegree_lt_iff_degree_lt (n := m.natDegree) hu).mpr
    rw [degree_eq_natDegree hm.ne_zero] at h
    exact h2 h
  have hdiv0 : u /ₘ m = 0 := by
    by_contra hd
    have hnatdiv : (u /ₘ m).natDegree = 0 := by
      rw [natDegree_divByMonic u hm]
      exact Nat.sub_eq_zero_of_le hnat.le
    have heq := modByMonic_add_div u m
    have hdeg2 : (m * (u /ₘ m)).natDegree = m.natDegree := by
      rw [natDegree_mul hm.ne_zero hd, hnatdiv, add_zero]
    have hdeg1 : (u %ₘ m).natDegree < m.natDegree := by
      by_cases h0 : (u %ₘ m) = 0
      · rw [h0, natDegree_zero]; omega
      · have hlt := degree_modByMonic_lt u hm
        rw [degree_eq_natDegree h0, degree_eq_natDegree hm.ne_zero] at hlt
        exact_mod_cast WithBot.coe_lt_coe.mp hlt
    have hsum : u.natDegree = m.natDegree := by
      rw [← heq, add_comm, natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg2]; exact hdeg1),
        hdeg2]
    omega
  have heq2 := modByMonic_add_div u m
  rw [hdiv0] at heq2
  simpa using heq2

/-- The product Q = ∏ p_i^{ν_i}. -/
noncomputable def Qpoly {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) : K[X] := ∏ i, p i ^ ν i

/-- Partial products Qpref t = ∏_{i<t} p_i^{ν_i} (paper's Q_{t} in 0-based indexing). -/
noncomputable def Qpref {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (t : ℕ) : K[X] :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin J => (i : ℕ) < t), p i ^ ν i

lemma Qpref_zero {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) : Qpref p ν 0 = 1 := by
  simp [Qpref]

lemma Qpref_eq_Qpoly {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) {t : ℕ} (ht : J ≤ t) :
    Qpref p ν t = Qpoly p ν := by
  unfold Qpref Qpoly
  rw [Finset.filter_true_of_mem (fun i _ => lt_of_lt_of_le i.is_lt ht)]

lemma Qpref_succ {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) {t : ℕ} (ht : t < J) :
    Qpref p ν (t + 1) = Qpref p ν t * (p ⟨t, ht⟩) ^ (ν ⟨t, ht⟩) := by
  have hset : Finset.univ.filter (fun i : Fin J => (i : ℕ) < t + 1)
      = insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin J => (i : ℕ) < t)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases h : (i : ℕ) = t
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega)
    · rintro (rfl | h)
      · simp
      · omega
  unfold Qpref
  rw [hset, Finset.prod_insert (by simp), mul_comm]

lemma Qpref_dvd_Qpref {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) {s t : ℕ} (h : s ≤ t) :
    Qpref p ν s ∣ Qpref p ν t := by
  unfold Qpref
  apply Finset.prod_dvd_prod_of_subset
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

lemma Qpref_dvd_Qpoly {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) {t : ℕ} (ht : t ≤ J) :
    Qpref p ν t ∣ Qpoly p ν := by
  rw [← Qpref_eq_Qpoly p ν (le_refl J)]
  exact Qpref_dvd_Qpref p ν ht

lemma Qpref_monic {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hp : ∀ i, (p i).Monic) (t : ℕ) : (Qpref p ν t).Monic :=
  monic_finset_prod (fun i _ => (hp i).pow _)

lemma Qpoly_monic {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hp : ∀ i, (p i).Monic) : (Qpoly p ν).Monic :=
  monic_finset_prod (fun i _ => (hp i).pow _)

lemma Qpref_ne_zero {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hp : ∀ i, (p i).Monic) (t : ℕ) : Qpref p ν t ≠ 0 :=
  (Qpref_monic p ν hp t).ne_zero

lemma not_dvd_Qpref {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hp : ∀ i, Irreducible (p i)) (hpm : ∀ i, (p i).Monic) (hpinj : Function.Injective p)
    {t : ℕ} (ht : t < J) : ¬ p ⟨t, ht⟩ ∣ Qpref p ν t := by
  intro hdvd
  obtain ⟨s, hs, hdiv⟩ := prime_dvd_finset_prod (hp ⟨t, ht⟩).prime (s :=
    Finset.univ.filter (fun i : Fin J => (i : ℕ) < t)) (f := fun i => p i ^ ν i) hdvd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have h1 : p ⟨t, ht⟩ ∣ p s := (hp ⟨t, ht⟩).prime.dvd_of_dvd_pow hdiv
  have heq := eq_of_monic_irreducible_dvd (hp ⟨t, ht⟩) (hp s) (hpm _) (hpm _) h1
  have h2 : (⟨t, ht⟩ : Fin J) = s := hpinj heq
  have h3 := congrArg Fin.val h2
  simp only [] at h3
  omega

lemma coprime_p_Qpref {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hp : ∀ i, Irreducible (p i)) (hpm : ∀ i, (p i).Monic) (hpinj : Function.Injective p)
    {t : ℕ} (ht : t < J) : IsCoprime (p ⟨t, ht⟩) (Qpref p ν t) := by
  unfold Qpref
  apply IsCoprime.prod_right
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  apply IsCoprime.pow_right
  rw [Irreducible.coprime_iff_not_dvd (hp ⟨t, ht⟩)]
  intro hdvd
  have heq := eq_of_monic_irreducible_dvd (hp ⟨t, ht⟩) (hp s) (hpm _) (hpm _) hdvd
  have h2 : (⟨t, ht⟩ : Fin J) = s := hpinj heq
  have h3 := congrArg Fin.val h2
  simp only [] at h3
  omega

lemma finite_monic_natDegree_le (N : ℕ) :
    Finite {g : K[X] // g.Monic ∧ g.natDegree ≤ N} := by
  apply Finite.of_injective (fun g => (⟨g.1, by
    rw [mem_degreeLT, degree_eq_natDegree g.2.1.ne_zero]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le g.2.2)⟩ :
    ↥(Polynomial.degreeLT K (N + 1))))
  intro a b hab
  exact Subtype.ext (congrArg (fun x : ↥(Polynomial.degreeLT K (N + 1)) => x.1) hab)

noncomputable instance (d : K[X]) : Fintype {q : K[X] // q.Monic ∧ Irreducible q ∧ q ∣ d ∧
    q.natDegree ≤ d.natDegree} := by
  haveI := finite_monic_natDegree_le (K := K) d.natDegree
  exact @Fintype.ofFinite _ (Finite.of_injective
    (fun q : {q : K[X] // q.Monic ∧ Irreducible q ∧ q ∣ d ∧ q.natDegree ≤ d.natDegree} =>
      (⟨q.1, q.2.1, q.2.2.2.2⟩ : {g : K[X] // g.Monic ∧ g.natDegree ≤ d.natDegree}))
    (fun a b hab => Subtype.ext (congrArg
      (fun x : {g : K[X] // g.Monic ∧ g.natDegree ≤ d.natDegree} => x.1) hab)))

noncomputable instance (Q0 : K[X]) : Fintype {g : K[X] // g.Monic ∧ g ∣ Q0 ∧ g.natDegree ≤ Q0.natDegree} := by
  haveI := finite_monic_natDegree_le (K := K) Q0.natDegree
  exact @Fintype.ofFinite _ (Finite.of_injective
    (fun g : {g : K[X] // g.Monic ∧ g ∣ Q0 ∧ g.natDegree ≤ Q0.natDegree} =>
      (⟨g.1, g.2.1, g.2.2.2⟩ : {h : K[X] // h.Monic ∧ h.natDegree ≤ Q0.natDegree}))
    (fun a b hab => Subtype.ext (congrArg
      (fun x : {h : K[X] // h.Monic ∧ h.natDegree ≤ Q0.natDegree} => x.1) hab)))

/-- ∂⁺d: largest degree of a monic irreducible divisor of d (0 if none). -/
noncomputable def dplus (d : K[X]) : ℕ :=
  (Finset.univ : Finset {q : K[X] // q.Monic ∧ Irreducible q ∧ q ∣ d ∧
    q.natDegree ≤ d.natDegree}).sup (fun q => q.1.natDegree)

lemma natDegree_le_dplus {d q : K[X]} (hd : d ≠ 0) (hqm : q.Monic) (hq : Irreducible q)
    (hqd : q ∣ d) : q.natDegree ≤ dplus d :=
  Finset.le_sup (f := fun q : {q : K[X] // q.Monic ∧ Irreducible q ∧ q ∣ d ∧
      q.natDegree ≤ d.natDegree} => q.1.natDegree)
    (Finset.mem_univ (⟨q, hqm, hq, hqd, natDegree_le_of_dvd hqd hd⟩ :
      {q : K[X] // q.Monic ∧ Irreducible q ∧ q ∣ d ∧ q.natDegree ≤ d.natDegree}))

lemma dplus_le {d : K[X]} {B : ℕ}
    (h : ∀ q : K[X], q.Monic → Irreducible q → q ∣ d → q.natDegree ≤ B) : dplus d ≤ B :=
  Finset.sup_le (fun q _ => h q.1 q.2.1 q.2.2.1 q.2.2.2.1)

/-- Monic divisors of Q0 (bounded degree, hence finite). -/
noncomputable def monicDivisors (Q0 : K[X]) : Finset K[X] :=
  (Finset.univ : Finset {g : K[X] // g.Monic ∧ g ∣ Q0 ∧
    g.natDegree ≤ Q0.natDegree}).image Subtype.val

lemma mem_monicDivisors {Q0 g : K[X]} :
    g ∈ monicDivisors Q0 ↔ g.Monic ∧ g ∣ Q0 ∧ g.natDegree ≤ Q0.natDegree := by
  constructor
  · intro h
    unfold monicDivisors at h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
    rw [← hx]
    exact x.2
  · rintro ⟨h1, h2, h3⟩
    unfold monicDivisors
    exact Finset.mem_image.mpr
      (⟨(⟨g, h1, h2, h3⟩ : {g : K[X] // g.Monic ∧ g ∣ Q0 ∧ g.natDegree ≤ Q0.natDegree}),
        Finset.mem_univ _, rfl⟩)

lemma card_filter_modByMonic_eq {n : ℕ} {m u : K[X]} (hm : m.Monic) (hmn : m.natDegree ≤ n)
    (hu : u.degree < m.degree) :
    (Finset.univ.filter (fun g : ↥(Polynomial.degreeLT K n) => g.1 %ₘ m = u)).card
      = (Fintype.card K) ^ (n - m.natDegree) := by
  classical
  have hmem : ∀ g : ↥(Polynomial.degreeLT K n),
      (g.1 /ₘ m) ∈ Polynomial.degreeLT K (n - m.natDegree) := by
    intro g
    rw [mem_degreeLT]
    by_cases hg0 : g.1 = 0
    · rw [hg0, zero_divByMonic, degree_zero]
      exact WithBot.bot_lt_coe _
    · have hgnat : g.1.natDegree < n :=
        (natDegree_lt_iff_degree_lt hg0).mpr (mem_degreeLT.mp g.2)
      by_cases hd : (g.1 /ₘ m) = 0
      · rw [hd, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hd]
        apply WithBot.coe_lt_coe.mpr
        rw [natDegree_divByMonic g.1 hm]
        have hge : m.natDegree ≤ g.1.natDegree := by
          by_contra hlt
          push_neg at hlt
          have hdeglt : g.1.degree < m.degree := by
            rw [degree_eq_natDegree hg0, degree_eq_natDegree hm.ne_zero]
            exact_mod_cast hlt
          have heq := modByMonic_add_div g.1 m
          rw [modByMonic_self_of_degree_lt hm hdeglt] at heq
          have : m * (g.1 /ₘ m) = 0 := add_eq_left.mp heq
          exact hd ((mul_eq_zero.mp this).resolve_left hm.ne_zero)
        exact Nat.sub_lt_sub_right hge hgnat
  rw [← card_degreeLT (n - m.natDegree)]
  refine Finset.card_bij (fun g _ => (⟨g.1 /ₘ m, hmem g⟩ :
    ↥(Polynomial.degreeLT K (n - m.natDegree)))) (fun g _ => Finset.mem_univ _) ?_ ?_
  · intro g1 hg1 g2 hg2 hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    have hdiv : g1.1 /ₘ m = g2.1 /ₘ m := congrArg Subtype.val hEq
    have e1 := modByMonic_add_div g1.1 m
    have e2 := modByMonic_add_div g2.1 m
    rw [hg1, hdiv] at e1
    rw [hg2] at e2
    exact Subtype.ext (e1.symm.trans e2)
  · intro s _
    have hu_lt : u.degree < (n : WithBot ℕ) := by
      apply lt_of_lt_of_le hu
      rw [degree_eq_natDegree hm.ne_zero]
      exact WithBot.coe_le_coe.mpr hmn
    have hms_lt : (m * s.1).degree < (n : WithBot ℕ) := by
      by_cases hs : s.1 = 0
      · rw [hs, mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      · haveI : NeZero m := ⟨hm.ne_zero⟩
        haveI : NeZero s.1 := ⟨hs⟩
        rw [degree_mul, degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hs]
        have hslt : s.1.natDegree < n - m.natDegree :=
          (natDegree_lt_iff_degree_lt hs).mpr (mem_degreeLT.mp s.2)
        have hsum : m.natDegree + s.1.natDegree < n := by omega
        exact_mod_cast hsum
    have hmem2 : u + m * s.1 ∈ Polynomial.degreeLT K n := by
      rw [mem_degreeLT]
      have hmax : max u.degree (m * s.1).degree < (n : WithBot ℕ) := by
        rcases le_total u.degree (m * s.1).degree with hle | hle
        · rw [max_eq_right hle]; exact hms_lt
        · rw [max_eq_left hle]; exact hu_lt
      exact lt_of_le_of_lt (degree_add_le u (m * s.1)) hmax
    have hmod : (u + m * s.1) %ₘ m = u := by
      have h1 : (u + m * s.1) %ₘ m = u %ₘ m :=
        modByMonic_eq_of_dvd_sub hm ⟨s.1, by ring⟩
      rwa [modByMonic_self_of_degree_lt hm hu] at h1
    refine ⟨⟨u + m * s.1, hmem2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmod
    · apply Subtype.ext
      have heq := modByMonic_add_div (u + m * s.1) m
      rw [hmod] at heq
      have hcan : m * ((u + m * s.1) /ₘ m) = m * s.1 := add_left_cancel heq
      exact mul_left_cancel₀ hm.ne_zero hcan

lemma card_filter_modByMonic_pair_le {n : ℕ} {m1 m2 u1 u2 : K[X]} (hm1 : m1.Monic)
    (hm2 : m2.Monic) (hlcm : (lcmm m1 m2).natDegree ≤ n) :
    (Finset.univ.filter (fun g : ↥(Polynomial.degreeLT K n) =>
      g.1 %ₘ m1 = u1 ∧ g.1 %ₘ m2 = u2)).card
      ≤ (Fintype.card K) ^ (n - (lcmm m1 m2).natDegree) := by
  classical
  by_cases hempty : (Finset.univ.filter (fun g : ↥(Polynomial.degreeLT K n) =>
      g.1 %ₘ m1 = u1 ∧ g.1 %ₘ m2 = u2)).card = 0
  · rw [hempty]
    exact Nat.zero_le _
  obtain ⟨g0, hg0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg0
  have hlcmm : (lcmm m1 m2).Monic := lcmm_monic (lcmm_ne_zero_of_monic hm1 hm2)
  have hsub : Finset.univ.filter (fun g : ↥(Polynomial.degreeLT K n) =>
        g.1 %ₘ m1 = u1 ∧ g.1 %ₘ m2 = u2)
      ⊆ Finset.univ.filter (fun g : ↥(Polynomial.degreeLT K n) =>
        g.1 %ₘ lcmm m1 m2 = g0.1 %ₘ lcmm m1 m2) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    apply modByMonic_eq_of_dvd_sub hlcmm
    exact lcmm_dvd ((modByMonic_eq_iff_dvd_sub hm1).mp (hg.1.trans hg0.1.symm))
      ((modByMonic_eq_iff_dvd_sub hm2).mp (hg.2.trans hg0.2.symm))
  calc (Finset.univ.filter (fun g : ↥(Polynomial.degreeLT K n) =>
          g.1 %ₘ m1 = u1 ∧ g.1 %ₘ m2 = u2)).card
      ≤ (Finset.univ.filter (fun g : ↥(Polynomial.degreeLT K n) =>
          g.1 %ₘ lcmm m1 m2 = g0.1 %ₘ lcmm m1 m2)).card := Finset.card_le_card hsub
    _ = (Fintype.card K) ^ (n - (lcmm m1 m2).natDegree) :=
        card_filter_modByMonic_eq hlcmm hlcm (degree_modByMonic_lt _ hlcmm)

lemma exists_modByMonic_eq_and_eq {Q d1 d2 f h : K[X]} (hQ : Q.Monic) (hd1 : d1.Monic)
    (hd2 : d2.Monic) (hd1Q : d1 ∣ Q) (hd2Q : d2 ∣ Q)
    (hcompat : f %ₘ gcdm d1 d2 = h %ₘ gcdm d1 d2) :
    ∃ g : K[X], g.degree < Q.degree ∧ g %ₘ d1 = f %ₘ d1 ∧ g %ₘ d2 = h %ₘ d2 := by
  classical
  set m := gcdm d1 d2 with hm_def
  have hm : m.Monic := gcdm_monic (Or.inl hd1.ne_zero)
  obtain ⟨l1, hl1⟩ := gcdm_dvd_left d1 d2
  obtain ⟨l2, hl2⟩ := gcdm_dvd_right d1 d2
  rw [← hm_def] at hl1 hl2
  have hl1ne : l1 ≠ 0 := (mul_ne_zero_iff.mp (hl1 ▸ hd1.ne_zero)).2
  have hl2ne : l2 ≠ 0 := (mul_ne_zero_iff.mp (hl2 ▸ hd2.ne_zero)).2
  have hcop : IsCoprime l1 l2 := by
    apply EuclideanDomain.isCoprime_of_dvd
    · push_neg
      exact fun _ => hl2ne
    · intro z hz hz0 hz1 hz2
      have hzd1 : m * z ∣ d1 := hl1 ▸ mul_dvd_mul_left m hz1
      have hzd2 : m * z ∣ d2 := hl2 ▸ mul_dvd_mul_left m hz2
      have hzm : m * z ∣ m := dvd_gcdm hzd1 hzd2
      have hz1' : z ∣ 1 :=
        (mul_dvd_mul_iff_left (a := m) (b := z) (c := 1) hm.ne_zero).mp (by simpa using hzm)
      exact (mem_nonunits_iff.mp hz) (isUnit_of_dvd_one hz1')
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨w, hw⟩ := (modByMonic_eq_iff_dvd_sub hm).mp hcompat
  -- hw : f - h = m * w
  set g0 := f - d1 * (a * w) with hg0
  have hg0d1 : g0 %ₘ d1 = f %ₘ d1 :=
    modByMonic_eq_of_dvd_sub hd1 ⟨-(a * w), by rw [hg0]; ring⟩
  have hg0d2 : g0 %ₘ d2 = h %ₘ d2 := by
    apply modByMonic_eq_of_dvd_sub hd2
    refine ⟨w * b, ?_⟩
    have hstep : b * l2 = 1 - a * l1 := by rw [← hab]; ring
    have hcalc : g0 - h = m * (w * (b * l2)) := by
      rw [hg0, hl1]
      have h3 : f - m * l1 * (a * w) - h = m * w - m * l1 * (a * w) := by
        rw [← hw]; ring
      rw [h3]
      have h4 : m * w - m * l1 * (a * w) = m * (w * (1 - a * l1)) := by ring
      rw [h4, ← hstep]
    rw [hcalc, hl2]
    ring
  refine ⟨g0 %ₘ Q, degree_modByMonic_lt _ hQ, ?_, ?_⟩
  · have hQdvd : Q ∣ g0 %ₘ Q - g0 := ⟨-(g0 /ₘ Q), by
      linear_combination (modByMonic_add_div g0 Q)⟩
    have he := modByMonic_eq_of_dvd_sub hd1 (hd1Q.trans hQdvd)
    rw [hg0d1] at he
    exact he
  · have hQdvd : Q ∣ g0 %ₘ Q - g0 := ⟨-(g0 /ₘ Q), by
      linear_combination (modByMonic_add_div g0 Q)⟩
    have he := modByMonic_eq_of_dvd_sub hd2 (hd2Q.trans hQdvd)
    rw [hg0d2] at he
    exact he

/-- Residues modulo Qpoly, as representatives of degree < deg Q. -/
abbrev ΩOf {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) :=
  ↥(Polynomial.degreeLT K (Qpoly p ν).natDegree)

/-- The sets Bj (paper §2), 0-based: Bj t is paper's B_{t+1}. -/
noncomputable def Bj {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X]) (t : ℕ) :
    Finset (ΩOf p ν) := by
  classical
  exact Finset.univ.filter (fun g => ∃ i, d i ∣ Qpref p ν (t + 1) ∧ ¬ d i ∣ Qpref p ν t ∧
    g.1 %ₘ d i = (a i) %ₘ d i)

/-- Fibre Ft(f) (paper §2). -/
noncomputable def Fibre {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (t : ℕ) (f : ΩOf p ν) :
    Finset (ΩOf p ν) :=
  Finset.univ.filter (fun g => g.1 %ₘ Qpref p ν t = f.1 %ₘ Qpref p ν t)

/-- α_t(f): proportion of the fibre F_t(f) lying in B_t (paper §2, 0-based). -/
noncomputable def alpha {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X]) (t : ℕ)
    (f : ΩOf p ν) : ℝ :=
  ((Fibre p ν t f ∩ Bj p ν a d t).card : ℝ) / ((Fibre p ν t f).card : ℝ)

/-- The distortion factor (paper §2 definition of P_j from P_{j-1}). -/
noncomputable def distFactor {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (t : ℕ) (f : ΩOf p ν) : ℝ :=
  if alpha p ν a d t f < δ t then
    (if f ∈ Bj p ν a d t then 0 else (1 - alpha p ν a d t f)⁻¹)
  else
    (if f ∈ Bj p ν a d t then
      (alpha p ν a d t f - δ t) / ((alpha p ν a d t f) * (1 - δ t))
    else (1 - δ t)⁻¹)

/-- The distorted measures P_t (paper §2), defined recursively. -/
noncomputable def PM {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X]) (δ : ℕ → ℝ) :
    ℕ → ΩOf p ν → ℝ
  | 0 => fun _ => ((Fintype.card (ΩOf p ν) : ℝ))⁻¹
  | t + 1 => fun f => PM p ν a d δ t f * distFactor p ν a d δ t f

lemma PM_zero_apply {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (f : ΩOf p ν) :
    PM p ν a d δ 0 f = ((Fintype.card (ΩOf p ν) : ℝ))⁻¹ := rfl

lemma PM_succ_apply {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (t : ℕ) (f : ΩOf p ν) :
    PM p ν a d δ (t + 1) f = PM p ν a d δ t f * distFactor p ν a d δ t f := rfl

lemma Qpref_natDegree_le {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hpm : ∀ i, (p i).Monic) (t : ℕ) :
    (Qpref p ν t).natDegree ≤ (Qpoly p ν).natDegree := by
  by_cases ht : t ≤ J
  · exact natDegree_le_of_dvd (Qpref_dvd_Qpoly p ν ht) (Qpoly_monic p ν hpm).ne_zero
  · push_neg at ht
    rw [Qpref_eq_Qpoly p ν ht.le]

lemma card_Fibre {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (hpm : ∀ i, (p i).Monic)
    (t : ℕ) (f : ΩOf p ν) :
    (Fibre p ν t f).card
      = (Fintype.card K) ^ ((Qpoly p ν).natDegree - (Qpref p ν t).natDegree) := by
  classical
  unfold Fibre
  exact card_filter_modByMonic_eq (Qpref_monic p ν hpm t)
    (Qpref_natDegree_le p ν hpm t)
    (degree_modByMonic_lt _ (Qpref_monic p ν hpm t))

lemma card_Fibre_pos {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (hpm : ∀ i, (p i).Monic)
    (t : ℕ) (f : ΩOf p ν) : 0 < (Fibre p ν t f).card := by
  rw [card_Fibre p ν hpm t f]
  apply pow_pos
  exact Fintype.card_pos_iff.mpr ⟨0⟩

lemma alpha_nonneg {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (t : ℕ) (f : ΩOf p ν) : 0 ≤ alpha p ν a d t f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma alpha_le_one {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (t : ℕ) (f : ΩOf p ν) : alpha p ν a d t f ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
    (Nat.cast_nonneg _)

lemma card_inter_eq_alpha_mul {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hpm : ∀ i, (p i).Monic) (a d : Fin n → K[X]) (t : ℕ) (f : ΩOf p ν) :
    (((Fibre p ν t f ∩ Bj p ν a d t).card : ℝ))
      = alpha p ν a d t f * ((Fibre p ν t f).card : ℝ) := by
  unfold alpha
  rw [div_mul_cancel₀]
  exact_mod_cast (card_Fibre_pos p ν hpm t f).ne'

lemma Fibre_eq_of_cong {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (t : ℕ) {f g : ΩOf p ν}
    (h : g.1 %ₘ Qpref p ν t = f.1 %ₘ Qpref p ν t) : Fibre p ν t g = Fibre p ν t f := by
  classical
  ext x
  simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h]

lemma alpha_eq_of_cong {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (t : ℕ) {f g : ΩOf p ν} (h : g.1 %ₘ Qpref p ν t = f.1 %ₘ Qpref p ν t) :
    alpha p ν a d t g = alpha p ν a d t f := by
  unfold alpha
  rw [Fibre_eq_of_cong p ν t h]

lemma mem_Bj_iff_of_cong {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic) (t : ℕ) {f g : ΩOf p ν}
    (h : g.1 %ₘ Qpref p ν (t + 1) = f.1 %ₘ Qpref p ν (t + 1)) :
    (g ∈ Bj p ν a d t ↔ f ∈ Bj p ν a d t) := by
  classical
  simp only [Bj, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    refine ⟨i, h1, h2, ?_⟩
    have hcong : f.1 %ₘ d i = g.1 %ₘ d i :=
      (modByMonic_eq_of_dvd (hdm i) (Qpref_monic p ν hpm (t + 1)) h1 h).symm
    rw [hcong, h3]
  · rintro ⟨i, h1, h2, h3⟩
    refine ⟨i, h1, h2, ?_⟩
    have hcong : g.1 %ₘ d i = f.1 %ₘ d i :=
      modByMonic_eq_of_dvd (hdm i) (Qpref_monic p ν hpm (t + 1)) h1 h
    rw [hcong, h3]

lemma PM_const {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic) :
    ∀ t : ℕ, ∀ f g : ΩOf p ν, g.1 %ₘ Qpref p ν t = f.1 %ₘ Qpref p ν t →
      PM p ν a d δ t g = PM p ν a d δ t f := by
  intro t
  induction t with
  | zero =>
    intro f g _
    rw [PM_zero_apply, PM_zero_apply]
  | succ t ih =>
    intro f g h
    have ht : g.1 %ₘ Qpref p ν t = f.1 %ₘ Qpref p ν t :=
      modByMonic_eq_of_dvd (Qpref_monic p ν hpm t) (Qpref_monic p ν hpm (t + 1))
        (Qpref_dvd_Qpref p ν (Nat.le_succ t)) h
    have hPM : PM p ν a d δ t g = PM p ν a d δ t f := ih f g ht
    have hfactor : distFactor p ν a d δ t g = distFactor p ν a d δ t f := by
      unfold distFactor
      rw [alpha_eq_of_cong p ν a d t ht]
      have hmem := mem_Bj_iff_of_cong p ν a d hpm hdm t h
      split_ifs <;> simp_all
    rw [PM_succ_apply, PM_succ_apply, hPM, hfactor]

lemma factor_nonneg {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℕ) (f : ΩOf p ν) :
    0 ≤ distFactor p ν a d δ t f := by
  unfold distFactor
  split_ifs with h1 h2
  · exact le_rfl
  · exact inv_nonneg.mpr (by have h := alpha_le_one p ν a d t f; linarith)
  · exact div_nonneg (by linarith [le_of_not_gt h1])
      (mul_nonneg (alpha_nonneg p ν a d t f) (by have h := (hδ t).2; linarith))
  · exact inv_nonneg.mpr (by have h := (hδ t).2; linarith)

lemma PM_nonneg {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∀ t : ℕ, ∀ f : ΩOf p ν, 0 ≤ PM p ν a d δ t f := by
  intro t
  induction t with
  | zero =>
    intro f
    rw [PM_zero_apply]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  | succ t ih =>
    intro f
    rw [PM_succ_apply]
    exact mul_nonneg (ih f) (factor_nonneg p ν a d δ hδ t f)

/-- PMsum: P_t-mass of the residue class of f modulo d0. -/
noncomputable def PMsum {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X]) (δ : ℕ → ℝ)
    (t : ℕ) (f d0 : K[X]) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g : ΩOf p ν => g.1 %ₘ d0 = f %ₘ d0), PM p ν a d δ t g

lemma PMsum_succ_eq {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℕ) {S : Finset (ΩOf p ν)}
    (hsat : ∀ f ∈ S, ∀ g : ΩOf p ν, g.1 %ₘ Qpref p ν t = f.1 %ₘ Qpref p ν t → g ∈ S) :
    ∑ g ∈ S, PM p ν a d δ (t + 1) g = ∑ g ∈ S, PM p ν a d δ t g := by
  classical
  set ψ : ΩOf p ν → K[X] := fun g => g.1 %ₘ Qpref p ν t with hψ
  have hmaps : ∀ g ∈ S, ψ g ∈ S.image ψ :=
    fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun g => PM p ν a d δ (t + 1) g),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun g => PM p ν a d δ t g)]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨f0, hf0S, hf0u⟩ := Finset.mem_image.mp hu
  -- The fibre over u=ψ f0 inside S equals Fibre t f0.
  have hfilt : S.filter (fun g => ψ g = u) = Fibre p ν t f0 := by
    ext g
    simp only [Finset.mem_filter, hψ]
    constructor
    · rintro ⟨-, hg⟩
      simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hf0u] at hg
      exact hg
    · intro hg
      simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨hsat f0 hf0S g hg, ?_⟩
      rw [← hf0u]
      exact hg
  rw [hfilt]
  -- Sums over Fibre t f0.
  set F := Fibre p ν t f0 with hF
  have hα : ∀ g ∈ F, alpha p ν a d t g = alpha p ν a d t f0 := by
    intro g hg
    apply alpha_eq_of_cong
    simp only [hF, Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hg
  have hPMc : ∀ g ∈ F, PM p ν a d δ t g = PM p ν a d δ t f0 := by
    intro g hg
    apply PM_const p ν a d δ hpm hdm t
    simp only [hF, Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hg
  have hfactoreq : ∀ g ∈ F, distFactor p ν a d δ t g
      = (if alpha p ν a d t f0 < δ t then
          (if g ∈ Bj p ν a d t then 0 else (1 - alpha p ν a d t f0)⁻¹)
        else
          (if g ∈ Bj p ν a d t then
            (alpha p ν a d t f0 - δ t) / ((alpha p ν a d t f0) * (1 - δ t))
          else (1 - δ t)⁻¹)) := by
    intro g hg
    unfold distFactor
    rw [hα g hg]
  have hsumPM : ∑ g ∈ F, PM p ν a d δ t g = ((F.card : ℝ)) * PM p ν a d δ t f0 := by
    rw [Finset.sum_eq_card_nsmul hPMc, nsmul_eq_mul]
  have hsumfactor : ∑ g ∈ F, distFactor p ν a d δ t g = (F.card : ℝ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not F (fun g => g ∈ Bj p ν a d t)
      (fun g => distFactor p ν a d δ t g)).symm
    -- Cardinalities of the two parts.
    have hcardB : (((F.filter (fun g => g ∈ Bj p ν a d t)).card : ℝ))
        = alpha p ν a d t f0 * ((F.card : ℝ)) := by
      have h1 : F.filter (fun g => g ∈ Bj p ν a d t) = F ∩ Bj p ν a d t := by
        rw [Finset.filter_mem_eq_inter]
      rw [h1]
      exact card_inter_eq_alpha_mul p ν hpm a d t f0
    have hcardnb : (((F.filter (fun g => g ∉ Bj p ν a d t)).card : ℝ))
        = (1 - alpha p ν a d t f0) * ((F.card : ℝ)) := by
      have h1 : (F.filter (fun g => g ∈ Bj p ν a d t)).card
          + (F.filter (fun g => g ∉ Bj p ν a d t)).card = F.card :=
        Finset.card_filter_add_card_filter_not (s := F)
          (p := fun g => g ∈ Bj p ν a d t)
      have h2 : (((F.filter (fun g => g ∈ Bj p ν a d t)).card : ℝ))
          + (((F.filter (fun g => g ∉ Bj p ν a d t)).card : ℝ)) = (F.card : ℝ) := by
        exact_mod_cast h1
      rw [hcardB] at h2
      linarith
    have hcardFpos : ((F.card : ℝ)) ≠ 0 := by
      exact_mod_cast (card_Fibre_pos p ν hpm t f0).ne'
    by_cases hαlt : alpha p ν a d t f0 < δ t
    · have hsumB : ∑ g ∈ F.filter (fun g => g ∈ Bj p ν a d t), distFactor p ν a d δ t g = 0 := by
        apply Finset.sum_eq_zero
        intro g hg
        simp only [Finset.mem_filter] at hg
        rw [hfactoreq g hg.1, if_pos hαlt, if_pos hg.2]
      have hsumNB : ∑ g ∈ F.filter (fun g => g ∉ Bj p ν a d t), distFactor p ν a d δ t g
          = (((F.filter (fun g => g ∉ Bj p ν a d t)).card : ℝ))
            * (1 - alpha p ν a d t f0)⁻¹ := by
        rw [Finset.sum_eq_card_nsmul (fun g hg => by
          simp only [Finset.mem_filter] at hg
          rw [hfactoreq g hg.1, if_pos hαlt, if_neg hg.2]), nsmul_eq_mul]
      rw [hsplit, hsumB, hsumNB, hcardnb, zero_add]
      have hne : (1 : ℝ) - alpha p ν a d t f0 ≠ 0 := by
        have hδ2 := (hδ t).2
        have hα1 : alpha p ν a d t f0 ≤ 1 := alpha_le_one p ν a d t f0
        have : alpha p ν a d t f0 < 1 := lt_of_lt_of_le hαlt (by linarith)
        exact sub_ne_zero.mpr (ne_of_gt (by linarith : (1 : ℝ) > alpha p ν a d t f0))
      field_simp
    · have hδle : δ t ≤ alpha p ν a d t f0 := le_of_not_gt hαlt
      have hsumB : ∑ g ∈ F.filter (fun g => g ∈ Bj p ν a d t), distFactor p ν a d δ t g
          = (((F.filter (fun g => g ∈ Bj p ν a d t)).card : ℝ))
            * ((alpha p ν a d t f0 - δ t) / ((alpha p ν a d t f0) * (1 - δ t))) := by
        rw [Finset.sum_eq_card_nsmul (fun g hg => by
          simp only [Finset.mem_filter] at hg
          rw [hfactoreq g hg.1, if_neg hαlt, if_pos hg.2]), nsmul_eq_mul]
      have hsumNB : ∑ g ∈ F.filter (fun g => g ∉ Bj p ν a d t), distFactor p ν a d δ t g
          = (((F.filter (fun g => g ∉ Bj p ν a d t)).card : ℝ)) * (1 - δ t)⁻¹ := by
        rw [Finset.sum_eq_card_nsmul (fun g hg => by
          simp only [Finset.mem_filter] at hg
          rw [hfactoreq g hg.1, if_neg hαlt, if_neg hg.2]), nsmul_eq_mul]
      rw [hsplit, hsumB, hsumNB, hcardB, hcardnb]
      have hδ1 : (1 : ℝ) - δ t ≠ 0 := by have h := (hδ t).2; linarith
      by_cases hα0 : alpha p ν a d t f0 = 0
      · have hδ0 : δ t = 0 := le_antisymm (by rw [← hα0]; exact hδle) (hδ t).1
        rw [hα0, hδ0] at *
        simp [hcardFpos]
      · have hαpos : (0 : ℝ) < alpha p ν a d t f0 :=
          lt_of_le_of_ne (alpha_nonneg p ν a d t f0) (Ne.symm hα0)
        field_simp
        ring
  calc ∑ g ∈ F, PM p ν a d δ (t + 1) g
      = ∑ g ∈ F, PM p ν a d δ t f0 * distFactor p ν a d δ t g := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [PM_succ_apply, hPMc g hg]
    _ = PM p ν a d δ t f0 * ∑ g ∈ F, distFactor p ν a d δ t g := by
        rw [Finset.mul_sum]
    _ = ∑ g ∈ F, PM p ν a d δ t g := by
        rw [hsumfactor, hsumPM, mul_comm]

lemma PM_total {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∀ t : ℕ, ∑ g : ΩOf p ν, PM p ν a d δ t g = 1 := by
  intro t
  induction t with
  | zero =>
    have hcard : ((Fintype.card (ΩOf p ν) : ℝ)) ≠ 0 := by
      have h1 : Fintype.card (ΩOf p ν) = (Fintype.card K) ^ (Qpoly p ν).natDegree :=
        card_degreeLT _
      rw [h1]
      exact_mod_cast (pow_pos (Fintype.card_pos_iff.mpr ⟨0⟩) _).ne'
    simp only [PM_zero_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  | succ t ih =>
    have h := PMsum_succ_eq p ν a d δ hpm hdm hδ t (S := Finset.univ)
      (fun f _ g _ => Finset.mem_univ g)
    rw [h]
    exact ih

lemma PMsum_zero {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) {d0 : K[X]} (hd0 : d0.Monic) (hd0dvd : d0 ∣ Qpoly p ν)
    (f : K[X]) :
    PMsum p ν a d δ 0 f d0 = ((Fintype.card K : ℝ) ^ d0.natDegree)⁻¹ := by
  classical
  have hd0deg : d0.natDegree ≤ (Qpoly p ν).natDegree :=
    natDegree_le_of_dvd hd0dvd (Qpoly_monic p ν hpm).ne_zero
  unfold PMsum
  rw [Finset.sum_eq_card_nsmul (fun g _ => PM_zero_apply p ν a d δ g), nsmul_eq_mul]
  have hcardΩ : Fintype.card (ΩOf p ν) = (Fintype.card K) ^ (Qpoly p ν).natDegree :=
    card_degreeLT _
  rw [hcardΩ, card_filter_modByMonic_eq hd0 hd0deg (degree_modByMonic_lt _ hd0)]
  have hcardK : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hcast : ((Fintype.card K : ℝ) ^ (Qpoly p ν).natDegree)
      = ((Fintype.card K : ℝ) ^ ((Qpoly p ν).natDegree - d0.natDegree))
        * ((Fintype.card K : ℝ) ^ d0.natDegree) := by
    rw [← pow_add, Nat.sub_add_cancel hd0deg]
  push_cast only [Nat.cast_pow]
  rw [hcast, mul_inv_rev, ← mul_assoc,
    mul_comm (((Fintype.card K : ℝ) ^ ((Qpoly p ν).natDegree - d0.natDegree)))
      (((Fintype.card K : ℝ) ^ d0.natDegree)⁻¹), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hcardK.ne'), mul_one]

lemma decomp {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (d : Fin n → K[X])
    (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i)) (hpinj : Function.Injective p)
    (hdm : ∀ i, (d i).Monic) {t : Fin J} {i : Fin n}
    (hi1 : d i ∣ Qpref p ν (t.1 + 1)) (hi2 : ¬ d i ∣ Qpref p ν t.1) :
    ∃ r g, 1 ≤ r ∧ r ≤ ν t ∧ g ∣ Qpref p ν t.1 ∧ d i = g * (p t) ^ r
      ∧ ¬ (p t ∣ g) ∧ g.Monic := by
  classical
  have ht : t.1 < J := t.is_lt
  have hsucc : Qpref p ν (t.1 + 1) = Qpref p ν t.1 * (p t) ^ (ν t) := by
    have h := Qpref_succ p ν ht
    rwa [Fin.eta] at h
  have hi1' : d i ∣ Qpref p ν t.1 * (p t) ^ (ν t) := hsucc ▸ hi1
  set r := cnt (p t) (d i) with hr_def
  obtain ⟨g, hg⟩ := pow_cnt_dvd (p := p t) (d := d i) (hdm i).ne_zero
  -- hg : d i = (p t)^r * g
  have hg0 : g ≠ 0 :=
    (mul_ne_zero_iff.mp (hg ▸ (hdm i).ne_zero)).2
  have hpg : ¬ (p t ∣ g) := by
    intro hdiv
    have h1 : cnt (p t) (d i) = cnt (p t) ((p t) ^ r * g) := by rw [hg]
    rw [cnt_mul (pow_ne_zero _ (hpirr t).ne_zero) hg0, cnt_pow_self (hpirr t) (hpm t)] at h1
    have h2 : 0 < cnt (p t) g := cnt_pos_of_dvd hg0 (hpirr t) (hpm t) hdiv
    omega
  have hpdvd : p t ∣ d i := by
    by_contra hnp
    have hcop1 : IsCoprime (p t) (d i) :=
      (Irreducible.coprime_iff_not_dvd (hpirr t)).mpr hnp
    have hcop : IsCoprime (d i) ((p t) ^ (ν t)) := hcop1.symm.pow_right
    exact hi2 (hcop.dvd_of_dvd_mul_right hi1')
  have hr1 : 1 ≤ r := cnt_pos_of_dvd (hdm i).ne_zero (hpirr t) (hpm t) hpdvd
  have hrν : r ≤ ν t := by
    obtain ⟨c, hc⟩ := hi1
    have hc0 : c ≠ 0 := (mul_ne_zero_iff.mp (hc ▸ Qpref_ne_zero p ν hpm (t.1 + 1))).2
    have hcnt : cnt (p t) (Qpref p ν (t.1 + 1))
        = cnt (p t) (d i) + cnt (p t) c := by
      rw [hc, cnt_mul (hdm i).ne_zero hc0]
    have hnot : ¬ (p t ∣ Qpref p ν t.1) := by
      have h := not_dvd_Qpref p ν hpirr hpm hpinj ht
      rwa [Fin.eta] at h
    have hsucc_cnt : cnt (p t) (Qpref p ν (t.1 + 1)) = ν t := by
      rw [hsucc, cnt_mul (Qpref_monic p ν hpm t.1).ne_zero
        (pow_ne_zero _ (hpirr t).ne_zero),
        cnt_eq_zero_of_not_dvd hnot, cnt_pow_self (hpirr t) (hpm t), zero_add]
    omega
  have hgform : d i = g * (p t) ^ r := by rw [hg, mul_comm]
  have hgdvd : g ∣ Qpref p ν t.1 := by
    have hcop1 : IsCoprime (p t) g := (Irreducible.coprime_iff_not_dvd (hpirr t)).mpr hpg
    have hcop : IsCoprime g ((p t) ^ (ν t)) := hcop1.symm.pow_right
    have hgdi : g ∣ d i := ⟨(p t) ^ r, by rw [hgform]⟩
    exact hcop.dvd_of_dvd_mul_right (hgdi.trans hi1')
  have hgmonic : g.Monic := by
    have h2 : ((p t) ^ r * g).Monic := hg ▸ hdm i
    exact Monic.of_mul_monic_left ((hpm t).pow r) h2
  exact ⟨r, g, hr1, hrν, hgdvd, hgform, hpg, hgmonic⟩

lemma alpha_le_sum_I_aux {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i)) (hpinj : Function.Injective p)
    (hdm : ∀ i, (d i).Monic) (hdvdQ : ∀ i, d i ∣ Qpoly p ν)
    (t : Fin J) (f : ΩOf p ν) (r : Fin n → ℕ) (g : Fin n → K[X])
    (hrg : ∀ i, d i ∣ Qpref p ν (t.1 + 1) → ¬ d i ∣ Qpref p ν t.1 →
      1 ≤ r i ∧ r i ≤ ν t ∧ g i ∣ Qpref p ν t.1 ∧ d i = g i * (p t) ^ (r i)
        ∧ ¬ (p t ∣ g i) ∧ (g i).Monic) :
    alpha p ν a d t.1 f
      ≤ ∑ i ∈ Finset.univ.filter (fun i => d i ∣ Qpref p ν (t.1 + 1)
          ∧ ¬ d i ∣ Qpref p ν t.1),
        (if f.1 %ₘ g i = (a i) %ₘ g i then (1 : ℝ) else 0)
          / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (r i)) := by
  classical
  set I := Finset.univ.filter (fun i => d i ∣ Qpref p ν (t.1 + 1)
    ∧ ¬ d i ∣ Qpref p ν t.1) with hI
  have ht : t.1 < J := t.is_lt
  have hsucc : Qpref p ν (t.1 + 1) = Qpref p ν t.1 * (p t) ^ (ν t) := by
    have h := Qpref_succ p ν ht
    rwa [Fin.eta] at h
  have hQdeg : (Qpoly p ν).natDegree = (Qpoly p ν).natDegree := rfl
  have hcardKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  -- degree of lcm (Qpref, d i) equals deg Qpref + r_i * deg p_t
  have hlcmm_deg : ∀ i ∈ I, (lcmm (Qpref p ν t.1) (d i)).natDegree
      = (Qpref p ν t.1).natDegree + r i * (p t).natDegree := by
    intro i hi
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨-, -, hgdiv, hdform, -, hgmonic⟩ := hrg i hi.1 hi.2
    have hcop : IsCoprime (Qpref p ν t.1) ((p t) ^ (r i)) := by
      have h := coprime_p_Qpref p ν hpirr hpm hpinj ht
      rw [Fin.eta] at h
      exact h.symm.pow_right
    have heq : lcmm (Qpref p ν t.1) (d i) = Qpref p ν t.1 * (p t) ^ (r i) := by
      apply monic_eq_of_associated
      · exact lcmm_monic (lcmm_ne_zero_of_monic (Qpref_monic p ν hpm t.1) (hdm i))
      · exact (Qpref_monic p ν hpm t.1).mul ((hpm t).pow _)
      · apply associated_of_dvd_dvd
        · exact lcmm_dvd (dvd_mul_right _ _)
            (hdform ▸ mul_dvd_mul hgdiv dvd_rfl)
        · apply hcop.mul_dvd (dvd_lcmm_left _ _)
          exact dvd_trans ⟨g i, by rw [hdform, mul_comm]⟩ (dvd_lcmm_right _ _)
    rw [heq, natDegree_mul (Qpref_monic p ν hpm t.1).ne_zero
      (pow_ne_zero _ (hpm t).ne_zero), natDegree_pow]
  have hlcmm_le : ∀ i ∈ I, (Qpref p ν t.1).natDegree + r i * (p t).natDegree
      ≤ (Qpoly p ν).natDegree := by
    intro i hi
    have h1 : lcmm (Qpref p ν t.1) (d i) ∣ Qpoly p ν :=
      lcmm_dvd (Qpref_dvd_Qpoly p ν ht.le) (hdvdQ i)
    have h2 := natDegree_le_of_dvd h1 (Qpoly_monic p ν hpm).ne_zero
    rwa [hlcmm_deg i hi] at h2
  -- bound for each i
  have hbound : ∀ i ∈ I,
      (((Fibre p ν t.1 f ∩ Finset.univ.filter (fun x : ΩOf p ν =>
          x.1 %ₘ d i = (a i) %ₘ d i)).card : ℝ))
        ≤ (if f.1 %ₘ g i = (a i) %ₘ g i then (1 : ℝ) else 0)
          * ((Fintype.card K : ℝ)
            ^ ((Qpoly p ν).natDegree - (Qpref p ν t.1).natDegree
              - r i * (p t).natDegree)) := by
    intro i hi
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨-, -, hgdiv, hdform, -, hgmonic⟩ := hrg i hi.1 hi.2
    have hgi_dvd_di : g i ∣ d i := ⟨(p t) ^ (r i), by rw [hdform]⟩
    by_cases hc : f.1 %ₘ g i = (a i) %ₘ g i
    · rw [if_pos hc, one_mul]
      have hinter : Fibre p ν t.1 f ∩ Finset.univ.filter (fun x : ΩOf p ν =>
            x.1 %ₘ d i = (a i) %ₘ d i)
          = Finset.univ.filter (fun x : ΩOf p ν =>
            x.1 %ₘ Qpref p ν t.1 = f.1 %ₘ Qpref p ν t.1 ∧ x.1 %ₘ d i = (a i) %ₘ d i) := by
        simp [Fibre, Finset.filter_and]
      rw [hinter]
      have hle := card_filter_modByMonic_pair_le (Qpref_monic p ν hpm t.1) (hdm i)
        (n := (Qpoly p ν).natDegree) (u1 := f.1 %ₘ Qpref p ν t.1) (u2 := (a i) %ₘ d i)
        (by
          have h1 : lcmm (Qpref p ν t.1) (d i) ∣ Qpoly p ν :=
            lcmm_dvd (Qpref_dvd_Qpoly p ν ht.le) (hdvdQ i)
          exact natDegree_le_of_dvd h1 (Qpoly_monic p ν hpm).ne_zero)
      rw [hlcmm_deg i (by simpa [hI] using hi)] at hle
      have hle2 : ((Finset.univ.filter (fun x : ΩOf p ν =>
            x.1 %ₘ Qpref p ν t.1 = f.1 %ₘ Qpref p ν t.1
            ∧ x.1 %ₘ d i = (a i) %ₘ d i)).card : ℝ)
          ≤ ((Fintype.card K : ℝ)
            ^ ((Qpoly p ν).natDegree - (Qpref p ν t.1).natDegree
              - r i * (p t).natDegree)) := by
        have h3 : ((Finset.univ.filter (fun x : ΩOf p ν =>
              x.1 %ₘ Qpref p ν t.1 = f.1 %ₘ Qpref p ν t.1
              ∧ x.1 %ₘ d i = (a i) %ₘ d i)).card : ℝ)
            ≤ (((Fintype.card K) ^ ((Qpoly p ν).natDegree
              - ((Qpref p ν t.1).natDegree + r i * (p t).natDegree)) : ℕ) : ℝ) := by
          exact_mod_cast hle
        refine h3.trans_eq ?_
        push_cast
        rw [Nat.sub_sub]
      exact hle2
    · rw [if_neg hc, zero_mul]
      have hempty : (Fibre p ν t.1 f ∩ Finset.univ.filter (fun x : ΩOf p ν =>
            x.1 %ₘ d i = (a i) %ₘ d i)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        rw [Finset.mem_inter] at hx
        obtain ⟨hxF, hxC⟩ := hx
        simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hxF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxC
        apply hc
        have e1 : x.1 %ₘ g i = f.1 %ₘ g i :=
          modByMonic_eq_of_dvd hgmonic (Qpref_monic p ν hpm t.1) hgdiv hxF
        have e2 : x.1 %ₘ g i = (a i) %ₘ g i :=
          modByMonic_eq_of_dvd hgmonic (hdm i) hgi_dvd_di hxC
        rw [← e1, e2]
      rw [hempty]
      simp
  -- union bound
  have hsub : Fibre p ν t.1 f ∩ Bj p ν a d t.1
      ⊆ I.biUnion (fun i => Fibre p ν t.1 f ∩ Finset.univ.filter (fun x : ΩOf p ν =>
          x.1 %ₘ d i = (a i) %ₘ d i)) := by
    intro x hx
    simp only [Finset.mem_inter] at hx
    simp only [Bj, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hxF, i, hi1, hi2, hxi⟩ := hx
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, hI]
    exact ⟨i, ⟨hi1, hi2⟩, hxF, hxi⟩
  have hcardle : (Fibre p ν t.1 f ∩ Bj p ν a d t.1).card
      ≤ ∑ i ∈ I, (Fibre p ν t.1 f ∩ Finset.univ.filter (fun x : ΩOf p ν =>
          x.1 %ₘ d i = (a i) %ₘ d i)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- convert to the alpha inequality
  have hFcard : ((Fibre p ν t.1 f).card : ℝ)
      = ((Fintype.card K : ℝ)
        ^ ((Qpoly p ν).natDegree - (Qpref p ν t.1).natDegree)) := by
    rw [card_Fibre p ν hpm t.1 f]
    push_cast
    ring
  have hFpos : (0 : ℝ) < ((Fibre p ν t.1 f).card : ℝ) := by
    exact_mod_cast card_Fibre_pos p ν hpm t.1 f
  unfold alpha
  rw [div_le_iff₀ hFpos]
  have hterm : ∀ i ∈ I,
      (if f.1 %ₘ g i = (a i) %ₘ g i then (1 : ℝ) else 0)
          * ((Fintype.card K : ℝ)
            ^ ((Qpoly p ν).natDegree - (Qpref p ν t.1).natDegree
              - r i * (p t).natDegree))
        = ((if f.1 %ₘ g i = (a i) %ₘ g i then (1 : ℝ) else 0)
          / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (r i)))
          * ((Fibre p ν t.1 f).card : ℝ) := by
    intro i hi
    by_cases hc : f.1 %ₘ g i = (a i) %ₘ g i
    · rw [if_pos hc, hFcard]
      have h1 : (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (r i))
          = (Fintype.card K : ℝ) ^ (r i * (p t).natDegree) := by
        rw [← pow_mul, mul_comm]
      have hE : ((Fintype.card K : ℝ)
            ^ ((Qpoly p ν).natDegree - (Qpref p ν t.1).natDegree))
          = ((Fintype.card K : ℝ)
              ^ ((Qpoly p ν).natDegree - (Qpref p ν t.1).natDegree
                - r i * (p t).natDegree))
            * ((Fintype.card K : ℝ) ^ (r i * (p t).natDegree)) := by
        rw [← pow_add]
        congr 1
        have := hlcmm_le i hi
        omega
      rw [h1, hE]
      field_simp
    · rw [if_neg hc]
      simp
  calc (((Fibre p ν t.1 f ∩ Bj p ν a d t.1).card : ℝ))
      ≤ ∑ i ∈ I, (((Fibre p ν t.1 f ∩ Finset.univ.filter (fun x : ΩOf p ν =>
          x.1 %ₘ d i = (a i) %ₘ d i)).card : ℝ)) := by
        have h := hcardle
        have h2 : ((((Fibre p ν t.1 f ∩ Bj p ν a d t.1).card : ℝ)))
            ≤ (((∑ i ∈ I, (Fibre p ν t.1 f ∩ Finset.univ.filter (fun x : ΩOf p ν =>
              x.1 %ₘ d i = (a i) %ₘ d i)).card : ℕ)) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sum] at h2
        exact h2
    _ ≤ ∑ i ∈ I, (if f.1 %ₘ g i = (a i) %ₘ g i then (1 : ℝ) else 0)
          * ((Fintype.card K : ℝ)
            ^ ((Qpoly p ν).natDegree - (Qpref p ν t.1).natDegree
              - r i * (p t).natDegree)) :=
        Finset.sum_le_sum (fun i hi => hbound i hi)
    _ = (∑ i ∈ I, (if f.1 %ₘ g i = (a i) %ₘ g i then (1 : ℝ) else 0)
          / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (r i)))
          * ((Fibre p ν t.1 f).card : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i hi => hterm i hi)

lemma alpha_le_paper {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i)) (hpinj : Function.Injective p)
    (hν : ∀ i, 0 < ν i) (hdm : ∀ i, (d i).Monic) (hdvdQ : ∀ i, d i ∣ Qpoly p ν)
    (t : Fin J) (f : ΩOf p ν) :
    alpha p ν a d t.1 f
      ≤ ∑ r ∈ Finset.Icc 1 (ν t), ∑ g ∈ monicDivisors (Qpref p ν t.1),
        ∑ i ∈ Finset.univ.filter (fun i => d i = g * (p t) ^ r),
          (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
            / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r) := by
  classical
  have ht : t.1 < J := t.is_lt
  have hsucc : Qpref p ν (t.1 + 1) = Qpref p ν t.1 * (p t) ^ (ν t) := by
    have h := Qpref_succ p ν ht
    rwa [Fin.eta] at h
  have hex : ∀ i : Fin n, ∃ r g, (d i ∣ Qpref p ν (t.1 + 1) ∧ ¬ d i ∣ Qpref p ν t.1) →
      (1 ≤ r ∧ r ≤ ν t ∧ g ∣ Qpref p ν t.1 ∧ d i = g * (p t) ^ r
        ∧ ¬ (p t ∣ g) ∧ g.Monic) := by
    intro i
    by_cases hi : (d i ∣ Qpref p ν (t.1 + 1) ∧ ¬ d i ∣ Qpref p ν t.1)
    · obtain ⟨r, g, hr⟩ := decomp p ν d hpm hpirr hpinj hdm hi.1 hi.2
      exact ⟨r, g, fun _ => hr⟩
    · exact ⟨1, 1, fun h => absurd h hi⟩
  choose rr gg hrrgg using hex
  have haux := alpha_le_sum_I_aux p ν a d hpm hpirr hpinj hdm hdvdQ t f rr gg
    (fun i h1 h2 => hrrgg i ⟨h1, h2⟩)
  refine haux.trans_eq ?_
  set I := Finset.univ.filter (fun i => d i ∣ Qpref p ν (t.1 + 1)
    ∧ ¬ d i ∣ Qpref p ν t.1) with hI
  have hmaps : ∀ i ∈ I, (rr i, gg i) ∈ (Finset.Icc 1 (ν t)) ×ˢ
      monicDivisors (Qpref p ν t.1) := by
    intro i hi
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hr1, hrν, hgdiv, -, -, hgmonic⟩ := hrrgg i hi
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr1, hrν⟩,
        mem_monicDivisors.mpr ⟨hgmonic, hgdiv,
          natDegree_le_of_dvd hgdiv (Qpref_monic p ν hpm t.1).ne_zero⟩⟩
  have hnotdvd : ¬ (p t ∣ Qpref p ν t.1) := by
    have h := not_dvd_Qpref p ν hpirr hpm hpinj ht
    rwa [Fin.eta] at h
  have hcopQ : IsCoprime (p t) (Qpref p ν t.1) := by
    have h := coprime_p_Qpref p ν hpirr hpm hpinj ht
    rwa [Fin.eta] at h
  -- The fibre over (r,g) equals {i | d i = g * p^r}.
  have hseteq : ∀ (r : ℕ) (g : K[X]), r ∈ Finset.Icc 1 (ν t) →
      g ∈ monicDivisors (Qpref p ν t.1) →
      I.filter (fun i => (rr i, gg i) = (r, g))
        = Finset.univ.filter (fun i => d i = g * (p t) ^ r) := by
    intro r g hr hg
    obtain ⟨hr1, hrν⟩ := Finset.mem_Icc.mp hr
    obtain ⟨hgmonic, hgdiv, -⟩ := mem_monicDivisors.mp hg
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hI]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hφ⟩
      obtain ⟨-, -, -, hdform, -, -⟩ := hrrgg i ⟨hi1, hi2⟩
      have hrr : rr i = r := congrArg Prod.fst hφ
      have hgg : gg i = g := congrArg Prod.snd hφ
      rw [hdform, hrr, hgg]
    · intro hdform
      have hnotg : ¬ (p t ∣ g) := fun hd => hnotdvd (hd.trans hgdiv)
      have hdvd1 : d i ∣ Qpref p ν (t.1 + 1) := by
        rw [hsucc, hdform]
        exact (mul_dvd_mul hgdiv dvd_rfl).trans
          (mul_dvd_mul_left _ (pow_dvd_pow _ hrν))
      have hnotdvdQ : ¬ d i ∣ Qpref p ν t.1 := by
        intro hdvdQ
        have hpr : (p t) ^ r ∣ Qpref p ν t.1 :=
          dvd_trans (⟨g, by rw [hdform, mul_comm]⟩ : (p t) ^ r ∣ d i) hdvdQ
        have hcop : IsCoprime ((p t) ^ r) (Qpref p ν t.1) := hcopQ.pow_left
        obtain ⟨u, v, huv⟩ := hcop
        have hunit : ((p t) ^ r) ∣ 1 := by
          have h1 : (p t) ^ r ∣ u * (p t) ^ r + v * Qpref p ν t.1 :=
            dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hpr v)
          rwa [huv] at h1
        obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_one hunit)
        have hdeg : ((p t) ^ r).natDegree = 0 := by
          rw [← hc]
          exact natDegree_C c
        rw [natDegree_pow] at hdeg
        have hdegp := natDegree_pos_of_monic_irreducible (hpm t) (hpirr t)
        have : r = 0 := by
          rcases Nat.mul_eq_zero.mp hdeg with h | h
          · exact h
          · omega
        omega
      obtain ⟨-, -, -, hdform_i, hpg_i, hgmonic_i⟩ := hrrgg i ⟨hdvd1, hnotdvdQ⟩
      have hrr_eq : rr i = r := by
        have e1 : cnt (p t) (d i) = rr i := by
          rw [hdform_i]
          exact cnt_mul_pow_self (hpirr t) (hpm t) hgmonic_i.ne_zero hpg_i (rr i)
        have e2 : cnt (p t) (d i) = r := by
          rw [hdform]
          exact cnt_mul_pow_self (hpirr t) (hpm t) hgmonic.ne_zero hnotg r
        rw [e1] at e2
        exact e2
      have hgg_eq : gg i = g := by
        have h2 : gg i * (p t) ^ r = g * (p t) ^ r := by
          rw [← hrr_eq, ← hdform_i, hdform, hrr_eq]
        exact mul_right_cancel₀ (pow_ne_zero _ (hpm t).ne_zero) h2
      exact ⟨⟨hdvd1, hnotdvdQ⟩, Prod.ext hrr_eq hgg_eq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro g hg
  rw [hseteq r g hr hg]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hmem : i ∈ I.filter (fun i => (rr i, gg i) = (r, g)) := by
    rw [hseteq r g hr hg]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hφ : (rr i, gg i) = (r, g) := (Finset.mem_filter.mp hmem).2
  have hrr : rr i = r := congrArg Prod.fst hφ
  have hgg : gg i = g := congrArg Prod.snd hφ
  rw [hrr, hgg]

lemma distFactor_le_one_of_mem {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (a d : Fin n → K[X]) (δ : ℕ → ℝ) (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2))
    (t : ℕ) {f : ΩOf p ν} (hf : f ∈ Bj p ν a d t) :
    distFactor p ν a d δ t f ≤ 1 := by
  unfold distFactor
  rw [if_pos hf]
  split_ifs with h1
  · exact zero_le_one
  · by_cases hα0 : alpha p ν a d t f = 0
    · rw [hα0]
      simp
    · have hαpos : (0 : ℝ) < alpha p ν a d t f :=
        lt_of_le_of_ne (alpha_nonneg p ν a d t f) (Ne.symm hα0)
      have hδ0 : (0 : ℝ) ≤ δ t := (hδ t).1
      have hδ1 : (1 : ℝ) - δ t ≠ 0 := by have h := (hδ t).2; linarith
      rw [div_le_one (mul_pos hαpos (by have h := (hδ t).2; linarith)) ]
      have hkey : alpha p ν a d t f * (1 - δ t) - (alpha p ν a d t f - δ t)
          = δ t * (1 - alpha p ν a d t f) := by ring
      have hnn : (0 : ℝ) ≤ δ t * (1 - alpha p ν a d t f) :=
        mul_nonneg hδ0 (by have h := alpha_le_one p ν a d t f; linarith)
      linarith

lemma distFactor_le {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℕ) (f : ΩOf p ν) :
    distFactor p ν a d δ t f ≤ (1 - δ t)⁻¹ := by
  unfold distFactor
  have hδ1pos : (0 : ℝ) < 1 - δ t := by have h := (hδ t).2; linarith
  split_ifs with h1 h2
  · exact inv_nonneg.mpr hδ1pos.le
  · exact inv_anti₀ hδ1pos (by linarith)
  · by_cases hα0 : alpha p ν a d t f = 0
    · rw [hα0]
      simp [inv_nonneg.mpr hδ1pos.le]
    · have hαpos : (0 : ℝ) < alpha p ν a d t f :=
        lt_of_le_of_ne (alpha_nonneg p ν a d t f) (Ne.symm hα0)
      have hδ0 : (0 : ℝ) ≤ δ t := (hδ t).1
      have hle1 : (alpha p ν a d t f - δ t) / alpha p ν a d t f ≤ 1 :=
        div_le_one_of_le₀ (sub_le_self _ hδ0) hαpos.le
      have heq : (alpha p ν a d t f - δ t) / (alpha p ν a d t f * (1 - δ t))
          = ((alpha p ν a d t f - δ t) / alpha p ν a d t f) * (1 - δ t)⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]
      rw [heq]
      calc ((alpha p ν a d t f - δ t) / alpha p ν a d t f) * (1 - δ t)⁻¹
          ≤ 1 * (1 - δ t)⁻¹ :=
            mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hδ1pos.le)
        _ = (1 - δ t)⁻¹ := one_mul _
  · exact le_rfl

lemma PMsum_split {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i))
    (hpinj : Function.Injective p) (hdm : ∀ i, (d i).Monic)
    (hdvdQ : ∀ i, d i ∣ Qpoly p ν)
    {t : ℕ} (ht : t < J) {f d0 ℓ : K[X]} (hd0m : d0.Monic) (hd0Q : d0 ∣ Qpoly p ν)
    (hℓ : d0 = gcdm d0 (Qpref p ν (t + 1)) * ℓ) :
    PMsum p ν a d δ (t + 1) f d0 * ((Fintype.card K : ℝ) ^ ℓ.natDegree)
      = PMsum p ν a d δ (t + 1) f (gcdm d0 (Qpref p ν (t + 1))) := by
  classical
  have hQ1m : (Qpref p ν (t + 1)).Monic := Qpref_monic p ν hpm (t + 1)
  have hQ1Q : Qpref p ν (t + 1) ∣ Qpoly p ν := Qpref_dvd_Qpoly p ν ht
  set m := gcdm d0 (Qpref p ν (t + 1)) with hm_def
  have hmm : m.Monic := gcdm_monic (Or.inl hd0m.ne_zero)
  have hm_dvd_d0 : m ∣ d0 := gcdm_dvd_left _ _
  have hm_dvd_Q1 : m ∣ Qpref p ν (t + 1) := gcdm_dvd_right _ _
  have hlcmm_m : (lcmm d0 (Qpref p ν (t + 1))).Monic :=
    lcmm_monic (lcmm_ne_zero_of_monic hd0m hQ1m)
  have hℓ0 : ℓ ≠ 0 := (mul_ne_zero_iff.mp (hℓ ▸ hd0m.ne_zero)).2
  have hdeg_d0 : d0.natDegree = m.natDegree + ℓ.natDegree := by
    rw [hℓ, natDegree_mul hmm.ne_zero hℓ0]
  have hdeg_add : (lcmm d0 (Qpref p ν (t + 1))).natDegree + m.natDegree
      = d0.natDegree + (Qpref p ν (t + 1)).natDegree := by
    have h := gcdm_mul_lcmm hd0m hQ1m
    have h2 := congrArg Polynomial.natDegree h
    rw [natDegree_mul hmm.ne_zero hlcmm_m.ne_zero,
      natDegree_mul hd0m.ne_zero hQ1m.ne_zero] at h2
    omega
  have hlcmm_dvd_Q : lcmm d0 (Qpref p ν (t + 1)) ∣ Qpoly p ν :=
    lcmm_dvd hd0Q hQ1Q
  have hlcmmdeg_le : (lcmm d0 (Qpref p ν (t + 1))).natDegree
      ≤ (Qpoly p ν).natDegree :=
    natDegree_le_of_dvd hlcmm_dvd_Q (Qpoly_monic p ν hpm).ne_zero
  have hQ1deg_le : (Qpref p ν (t + 1)).natDegree ≤ (Qpoly p ν).natDegree :=
    Qpref_natDegree_le p ν hpm (t + 1)
  set ψ : ΩOf p ν → K[X] := fun g => g.1 %ₘ Qpref p ν (t + 1) with hψ
  set Fm := Finset.univ.filter (fun g : ΩOf p ν => g.1 %ₘ m = f %ₘ m) with hFm
  set Fd := Finset.univ.filter (fun g : ΩOf p ν => g.1 %ₘ d0 = f %ₘ d0) with hFd
  set Im := Fm.image ψ with hIm
  have hexists' : ∀ u : K[X], ∃ x : ΩOf p ν, u ∈ Im → (x ∈ Fm ∧ ψ x = u) := by
    intro u
    by_cases hu : u ∈ Im
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨x, fun _ => ⟨hx, rfl⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hu⟩
  choose rep hrep using hexists'
  have hrep_props : ∀ u (hu : u ∈ Im), (rep u).1 %ₘ m = f %ₘ m
      ∧ (rep u).1 %ₘ Qpref p ν (t + 1) = u := by
    intro u hu
    have h1 := hrep u hu
    have h2 := (Finset.mem_filter.mp h1.1).2
    exact ⟨h2, h1.2⟩
  have hmaps_m : ∀ g ∈ Fm, ψ g ∈ Im :=
    fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩
  have hmaps_d : ∀ g ∈ Fd, ψ g ∈ Im := by
    intro g hg
    have hg2 : g.1 %ₘ d0 = f %ₘ d0 := (Finset.mem_filter.mp hg).2
    have hgm : g.1 %ₘ m = f %ₘ m :=
      modByMonic_eq_of_dvd hmm hd0m hm_dvd_d0 hg2
    exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgm⟩, rfl⟩
  have hinner_m : ∀ u (hu : u ∈ Im),
      (((Fm.filter (fun g => ψ g = u)).card : ℝ))
        = ((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (Qpref p ν (t + 1)).natDegree)) := by
    intro u hu
    have hseteq : Fm.filter (fun g => ψ g = u)
        = Finset.univ.filter (fun g : ΩOf p ν => ψ g = u) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hFm]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h
        refine ⟨?_, h⟩
        have huQ : u %ₘ Qpref p ν (t + 1) = u := by
          rw [← (hrep_props u hu).2,
            modByMonic_self_of_degree_lt hQ1m (degree_modByMonic_lt _ hQ1m)]
        have e1 : g.1 %ₘ m = u %ₘ m :=
          modByMonic_eq_of_dvd hmm hQ1m hm_dvd_Q1 (by rw [huQ]; exact h)
        have e2 : (rep u).1 %ₘ m = u %ₘ m :=
          modByMonic_eq_of_dvd hmm hQ1m hm_dvd_Q1 (by rw [huQ]; exact (hrep_props u hu).2)
        rw [e1, ← e2]
        exact (hrep_props u hu).1
    rw [hseteq]
    have hudeg : u.degree < (Qpref p ν (t + 1)).degree := by
      rw [← (hrep_props u hu).2]
      exact degree_modByMonic_lt _ hQ1m
    have hcard := card_filter_modByMonic_eq hQ1m hQ1deg_le hudeg
    rw [hcard]
    push_cast
    ring
  have hinner_d : ∀ u (hu : u ∈ Im),
      (((Fd.filter (fun g => ψ g = u)).card : ℝ))
        = ((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (lcmm d0 (Qpref p ν (t + 1))).natDegree)) := by
    intro u hu
    obtain ⟨g0, hg0deg, hg0d0, hg0Q1⟩ := exists_modByMonic_eq_and_eq (Qpoly_monic p ν hpm)
      hd0m hQ1m hd0Q hQ1Q (f := f) (h := (rep u).1) (hrep_props u hu).1.symm
    have hg0deg2 : g0.degree < ((Qpoly p ν).natDegree : WithBot ℕ) := by
      rwa [degree_eq_natDegree (Qpoly_monic p ν hpm).ne_zero] at hg0deg
    set x0 : ΩOf p ν := ⟨g0, mem_degreeLT.mpr hg0deg2⟩ with hx0_def
    have hx0d0 : x0.1 %ₘ d0 = f %ₘ d0 := hg0d0
    have hx0Q1 : x0.1 %ₘ Qpref p ν (t + 1) = u := hg0Q1.trans (hrep_props u hu).2
    have hseteq : Fd.filter (fun g => ψ g = u)
        = Finset.univ.filter (fun g : ΩOf p ν =>
          g.1 %ₘ lcmm d0 (Qpref p ν (t + 1)) = x0.1 %ₘ lcmm d0 (Qpref p ν (t + 1))) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hFd]
      constructor
      · rintro ⟨hg1, hg2⟩
        apply modByMonic_eq_of_dvd_sub hlcmm_m
        exact lcmm_dvd ((modByMonic_eq_iff_dvd_sub hd0m).mp (hg1.trans hx0d0.symm))
          ((modByMonic_eq_iff_dvd_sub hQ1m).mp (hg2.trans hx0Q1.symm))
      · intro hg
        have e1 := modByMonic_eq_of_dvd hd0m hlcmm_m (dvd_lcmm_left _ _) hg
        have e2 := modByMonic_eq_of_dvd hQ1m hlcmm_m (dvd_lcmm_right _ _) hg
        exact ⟨e1.trans hx0d0, e2.trans hx0Q1⟩
    rw [hseteq, card_filter_modByMonic_eq hlcmm_m hlcmmdeg_le
      (degree_modByMonic_lt _ hlcmm_m)]
    push_cast
    ring
  have hPMm : PMsum p ν a d δ (t + 1) f m
      = ∑ u ∈ Im, ((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (Qpref p ν (t + 1)).natDegree))
        * PM p ν a d δ (t + 1) (rep u) := by
    unfold PMsum
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_m]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_eq_card_nsmul (fun g hg => by
      simp only [Finset.mem_filter] at hg
      apply PM_const p ν a d δ hpm hdm (t + 1) (rep u) g
      have hg2 : g.1 %ₘ Qpref p ν (t + 1) = u := hg.2
      rw [hg2]
      exact ((hrep_props u hu).2).symm), nsmul_eq_mul, hinner_m u hu]
  have hPMd : PMsum p ν a d δ (t + 1) f d0
      = ∑ u ∈ Im, ((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (lcmm d0 (Qpref p ν (t + 1))).natDegree))
        * PM p ν a d δ (t + 1) (rep u) := by
    unfold PMsum
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_d]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_eq_card_nsmul (fun g hg => by
      simp only [Finset.mem_filter] at hg
      apply PM_const p ν a d δ hpm hdm (t + 1) (rep u) g
      have hg2 : g.1 %ₘ Qpref p ν (t + 1) = u := hg.2
      rw [hg2]
      exact ((hrep_props u hu).2).symm), nsmul_eq_mul, hinner_d u hu]
  have hratio : ((Fintype.card K : ℝ)
        ^ ((Qpoly p ν).natDegree - (Qpref p ν (t + 1)).natDegree))
      = ((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (lcmm d0 (Qpref p ν (t + 1))).natDegree))
        * ((Fintype.card K : ℝ) ^ ℓ.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  calc PMsum p ν a d δ (t + 1) f d0 * ((Fintype.card K : ℝ) ^ ℓ.natDegree)
      = (∑ u ∈ Im, ((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (lcmm d0 (Qpref p ν (t + 1))).natDegree))
          * PM p ν a d δ (t + 1) (rep u))
        * ((Fintype.card K : ℝ) ^ ℓ.natDegree) := by rw [hPMd]
    _ = ∑ u ∈ Im, (((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (lcmm d0 (Qpref p ν (t + 1))).natDegree))
          * PM p ν a d δ (t + 1) (rep u))
          * ((Fintype.card K : ℝ) ^ ℓ.natDegree) := by rw [Finset.sum_mul]
    _ = ∑ u ∈ Im, ((Fintype.card K : ℝ)
          ^ ((Qpoly p ν).natDegree - (Qpref p ν (t + 1)).natDegree))
          * PM p ν a d δ (t + 1) (rep u) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [mul_assoc, mul_comm (PM p ν a d δ (t + 1) (rep u))
          ((Fintype.card K : ℝ) ^ ℓ.natDegree), ← mul_assoc, ← hratio]
    _ = PMsum p ν a d δ (t + 1) f m := hPMm.symm

lemma PMsum_le {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i))
    (hpinj : Function.Injective p) (hν : ∀ i, 0 < ν i) (hdm : ∀ i, (d i).Monic)
    (hdvdQ : ∀ i, d i ∣ Qpoly p ν)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∀ {t : ℕ}, t ≤ J → ∀ (f d0 : K[X]), d0.Monic → d0 ∣ Qpoly p ν →
      PMsum p ν a d δ t f d0 ≤ ((Fintype.card K : ℝ) ^ d0.natDegree)⁻¹
        * ∏ s ∈ Finset.univ.filter (fun s : Fin J => (s : ℕ) < t ∧ p s ∣ d0),
          (1 - δ (s : ℕ))⁻¹ := by
  intro t
  induction t with
  | zero =>
    intro _ f d0 hd0m hd0Q
    rw [PMsum_zero p ν a d δ hpm hd0m hd0Q f]
    simp
  | succ t ih =>
    intro ht f d0 hd0m hd0Q
    have htJ : t < J := ht
    have hsucc : Qpref p ν (t + 1) = Qpref p ν t * (p ⟨t, htJ⟩) ^ (ν ⟨t, htJ⟩) :=
      Qpref_succ p ν htJ
    have ih' := ih (Nat.le_of_succ_le ht) f d0 hd0m hd0Q
    have hcardKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
    by_cases hpt : p ⟨t, htJ⟩ ∣ d0
    · have hstep1 : PMsum p ν a d δ (t + 1) f d0
          ≤ PMsum p ν a d δ t f d0 * (1 - δ t)⁻¹ := by
        unfold PMsum
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro g _
        rw [PM_succ_apply]
        exact mul_le_mul_of_nonneg_left (distFactor_le p ν a d δ hδ t g)
          (PM_nonneg p ν a d δ hδ t g)
      have hfilter : Finset.univ.filter (fun s : Fin J => (s : ℕ) < t + 1 ∧ p s ∣ d0)
          = insert ⟨t, htJ⟩ (Finset.univ.filter (fun s : Fin J => (s : ℕ) < t ∧ p s ∣ d0)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hs : (s : ℕ) = t
          · exact Or.inl (Fin.ext hs)
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by simp, hpt⟩
          · exact ⟨by omega, h2⟩
      calc PMsum p ν a d δ (t + 1) f d0
          ≤ PMsum p ν a d δ t f d0 * (1 - δ t)⁻¹ := hstep1
        _ ≤ (((Fintype.card K : ℝ) ^ d0.natDegree)⁻¹
              * ∏ s ∈ Finset.univ.filter (fun s : Fin J => (s : ℕ) < t ∧ p s ∣ d0),
                (1 - δ (s : ℕ))⁻¹) * (1 - δ t)⁻¹ :=
            mul_le_mul_of_nonneg_right ih' (inv_nonneg.mpr (by have h := (hδ t).2; linarith))
        _ = ((Fintype.card K : ℝ) ^ d0.natDegree)⁻¹
              * ∏ s ∈ Finset.univ.filter (fun s : Fin J => (s : ℕ) < t + 1 ∧ p s ∣ d0),
                (1 - δ (s : ℕ))⁻¹ := by
            rw [hfilter, Finset.prod_insert (by simp)]
            ring
    · obtain ⟨ℓ, hℓ⟩ := gcdm_dvd_left d0 (Qpref p ν (t + 1))
      set m := gcdm d0 (Qpref p ν (t + 1)) with hm_def
      have hmm : m.Monic := gcdm_monic (Or.inl hd0m.ne_zero)
      have hm_dvd_Q1 : m ∣ Qpref p ν (t + 1) := gcdm_dvd_right _ _
      have hm_dvd_Q : m ∣ Qpoly p ν :=
        hm_dvd_Q1.trans (Qpref_dvd_Qpoly p ν ht)
      have hm_dvd_Qt : m ∣ Qpref p ν t := by
        have hnotm : ¬ (p ⟨t, htJ⟩ ∣ m) := fun hd => hpt (hd.trans (gcdm_dvd_left _ _))
        have hcop : IsCoprime m ((p ⟨t, htJ⟩) ^ (ν ⟨t, htJ⟩)) :=
          ((Irreducible.coprime_iff_not_dvd (hpirr ⟨t, htJ⟩)).mpr hnotm).symm.pow_right
        have h1 : m ∣ Qpref p ν t * (p ⟨t, htJ⟩) ^ (ν ⟨t, htJ⟩) := hsucc ▸ hm_dvd_Q1
        exact hcop.dvd_of_dvd_mul_right h1
      have hsplit := PMsum_split p ν a d δ hpm hpirr hpinj hdm hdvdQ htJ (f := f) hd0m hd0Q hℓ
      have hsat_eq : PMsum p ν a d δ (t + 1) f m = PMsum p ν a d δ t f m := by
        unfold PMsum
        exact PMsum_succ_eq p ν a d δ hpm hdm hδ t (fun x hx y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have e1 : y.1 %ₘ m = x.1 %ₘ m :=
            modByMonic_eq_of_dvd hmm (Qpref_monic p ν hpm t) hm_dvd_Qt hy
          rw [e1]; exact hx)
      have hℓ0 : ℓ ≠ 0 := (mul_ne_zero_iff.mp (hℓ ▸ hd0m.ne_zero)).2
      have hdeg_d0 : d0.natDegree = m.natDegree + ℓ.natDegree := by
        rw [hℓ, natDegree_mul hmm.ne_zero hℓ0]
      have hfilter : Finset.univ.filter (fun s : Fin J => (s : ℕ) < t ∧ p s ∣ m)
          = Finset.univ.filter (fun s : Fin J => (s : ℕ) < t + 1 ∧ p s ∣ d0) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2.trans (gcdm_dvd_left _ _)⟩
        · rintro ⟨h1, h2⟩
          by_cases hs : (s : ℕ) = t
          · exfalso
            apply hpt
            have hs_eq : s = ⟨t, htJ⟩ := Fin.ext hs
            rw [hs_eq] at h2
            exact h2
          · have hslt : (s : ℕ) < t := by omega
            refine ⟨hslt, ?_⟩
            apply dvd_gcdm h2
            have hple : p s ∣ Qpref p ν (t + 1) := by
              have h1 : p s ∣ Qpref p ν ((s : ℕ) + 1) := by
                have hsJ : (s : ℕ) < J := s.is_lt
                have h := Qpref_succ p ν hsJ
                rw [Fin.eta] at h
                rw [h]
                exact dvd_mul_of_dvd_right (dvd_pow_self (p s) (hν s).ne') _
              exact h1.trans (Qpref_dvd_Qpref p ν (by omega))
            exact hple
      have hLpos : (0 : ℝ) < (Fintype.card K : ℝ) ^ ℓ.natDegree :=
        pow_pos hcardKpos _
      have hdegpow : ((Fintype.card K : ℝ) ^ d0.natDegree)
          = ((Fintype.card K : ℝ) ^ m.natDegree) * ((Fintype.card K : ℝ) ^ ℓ.natDegree) := by
        rw [hdeg_d0, pow_add]
      calc PMsum p ν a d δ (t + 1) f d0
          = PMsum p ν a d δ (t + 1) f m / ((Fintype.card K : ℝ) ^ ℓ.natDegree) := by
            rw [eq_div_iff hLpos.ne']
            exact hsplit
        _ = PMsum p ν a d δ t f m / ((Fintype.card K : ℝ) ^ ℓ.natDegree) := by
            rw [hsat_eq]
        _ ≤ ((((Fintype.card K : ℝ) ^ m.natDegree)⁻¹
              * ∏ s ∈ Finset.univ.filter (fun s : Fin J => (s : ℕ) < t ∧ p s ∣ m),
                (1 - δ (s : ℕ))⁻¹))
            / ((Fintype.card K : ℝ) ^ ℓ.natDegree) :=
            (by gcongr; exact ih (Nat.le_of_succ_le ht) f m hmm hm_dvd_Q)
        _ = ((Fintype.card K : ℝ) ^ d0.natDegree)⁻¹
              * ∏ s ∈ Finset.univ.filter (fun s : Fin J => (s : ℕ) < t + 1 ∧ p s ∣ d0),
                (1 - δ (s : ℕ))⁻¹ := by
            rw [← hfilter, hdegpow, div_eq_mul_inv, mul_inv_rev]
            ring

/-- First moment M^{(1)}_t (paper §2), 0-based. -/
noncomputable def moment1 {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ g : ΩOf p ν, PM p ν a d δ t g * alpha p ν a d t g

/-- Second moment M^{(2)}_t (paper §2), 0-based. -/
noncomputable def moment2 {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ g : ΩOf p ν, PM p ν a d δ t g * (alpha p ν a d t g) ^ 2

/-- The term min {M^{(1)}, M^{(2)}/(4δ(1-δ))} in Theorem 2.1, with the
    convention (used in paper §4) that the second entry is M^{(1)} when δ = 0. -/
noncomputable def termMin {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  min (moment1 p ν a d δ t)
    (if δ t = 0 then moment1 p ν a d δ t
     else moment2 p ν a d δ t / (4 * δ t * (1 - δ t)))

lemma Bj_sum_eq_moment1 {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic) (t : ℕ) :
    (∑ g ∈ Bj p ν a d t, PM p ν a d δ t g) = moment1 p ν a d δ t := by
  classical
  set ψ : ΩOf p ν → K[X] := fun g => g.1 %ₘ Qpref p ν t with hψ
  have hexists' : ∀ u : K[X], ∃ x : ΩOf p ν, u ∈ Finset.univ.image ψ → ψ x = u := by
    intro u
    by_cases hu : u ∈ Finset.univ.image ψ
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨x, fun _ => rfl⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hu⟩
  choose rep hrep using hexists'
  have hFibre_eq : ∀ u (hu : u ∈ Finset.univ.image ψ),
      Fibre p ν t (rep u) = Finset.univ.filter (fun g => ψ g = u) := by
    intro u hu
    ext g
    simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and, hψ]
    have hrep2 : (rep u).1 %ₘ Qpref p ν t = u := hrep u hu
    rw [hrep2]
  have hmapsB : ∀ g ∈ Bj p ν a d t, ψ g ∈ Finset.univ.image ψ :=
    fun g _ => Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
  have hmapsU : ∀ g ∈ (Finset.univ : Finset (ΩOf p ν)), ψ g ∈ Finset.univ.image ψ :=
    fun g _ => Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
  have hBF : ∀ u (hu : u ∈ Finset.univ.image ψ),
      (Bj p ν a d t).filter (fun g => ψ g = u) = Bj p ν a d t ∩ Fibre p ν t (rep u) := by
    intro u hu
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, Fibre]
    constructor
    · rintro ⟨hgB, hgψ⟩
      refine ⟨hgB, ?_⟩
      have hg2 : g.1 %ₘ Qpref p ν t = u := hgψ
      rw [hg2]
      exact ((hrep u hu)).symm
    · rintro ⟨hgB, hgF⟩
      refine ⟨hgB, ?_⟩
      have hg2 : g.1 %ₘ Qpref p ν t = (rep u).1 %ₘ Qpref p ν t := hgF
      have hg3 : ψ g = u := hg2.trans (hrep u hu)
      exact hg3
  have hPMc : ∀ u (hu : u ∈ Finset.univ.image ψ), ∀ g ∈ Fibre p ν t (rep u),
      PM p ν a d δ t g = PM p ν a d δ t (rep u) := by
    intro u hu g hg
    apply PM_const p ν a d δ hpm hdm t
    simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hg
  have hαc : ∀ u (hu : u ∈ Finset.univ.image ψ), ∀ g ∈ Fibre p ν t (rep u),
      alpha p ν a d t g = alpha p ν a d t (rep u) := by
    intro u hu g hg
    apply alpha_eq_of_cong
    simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hg
  calc (∑ g ∈ Bj p ν a d t, PM p ν a d δ t g)
      = ∑ u ∈ Finset.univ.image ψ,
          ∑ g ∈ (Bj p ν a d t).filter (fun g => ψ g = u), PM p ν a d δ t g :=
        (Finset.sum_fiberwise_of_maps_to hmapsB _).symm
    _ = ∑ u ∈ Finset.univ.image ψ,
          (((Bj p ν a d t ∩ Fibre p ν t (rep u)).card : ℝ)) * PM p ν a d δ t (rep u) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [hBF u hu, Finset.sum_eq_card_nsmul (fun g hg =>
          hPMc u hu g (Finset.mem_inter.mp hg).2), nsmul_eq_mul]
    _ = ∑ u ∈ Finset.univ.image ψ,
          alpha p ν a d t (rep u) * (((Fibre p ν t (rep u)).card : ℝ)
            * PM p ν a d δ t (rep u)) := by
        apply Finset.sum_congr rfl
        intro u hu
        have hcard : (((Bj p ν a d t ∩ Fibre p ν t (rep u)).card : ℝ))
            = alpha p ν a d t (rep u) * ((Fibre p ν t (rep u)).card : ℝ) := by
          rw [Finset.inter_comm]
          exact card_inter_eq_alpha_mul p ν hpm a d t (rep u)
        rw [hcard]
        ring
    _ = ∑ u ∈ Finset.univ.image ψ,
          ∑ g ∈ Fibre p ν t (rep u), PM p ν a d δ t g * alpha p ν a d t g := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_eq_card_nsmul (fun g hg => by
          rw [hPMc u hu g hg, hαc u hu g hg]), nsmul_eq_mul]
        ring
    _ = ∑ u ∈ Finset.univ.image ψ,
          ∑ g ∈ Finset.univ.filter (fun g => ψ g = u),
            PM p ν a d δ t g * alpha p ν a d t g := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [hFibre_eq u hu]
    _ = ∑ g : ΩOf p ν, PM p ν a d δ t g * alpha p ν a d t g :=
        Finset.sum_fiberwise_of_maps_to hmapsU _
    _ = moment1 p ν a d δ t := rfl

lemma PM_Bj_succ_le_moment1 {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℕ) :
    (∑ g ∈ Bj p ν a d t, PM p ν a d δ (t + 1) g) ≤ moment1 p ν a d δ t := by
  calc (∑ g ∈ Bj p ν a d t, PM p ν a d δ (t + 1) g)
      ≤ ∑ g ∈ Bj p ν a d t, PM p ν a d δ t g := by
        apply Finset.sum_le_sum
        intro g hg
        rw [PM_succ_apply]
        calc PM p ν a d δ t g * distFactor p ν a d δ t g
            ≤ PM p ν a d δ t g * 1 :=
              mul_le_mul_of_nonneg_left (distFactor_le_one_of_mem p ν a d δ hδ t hg)
                (PM_nonneg p ν a d δ hδ t g)
          _ = PM p ν a d δ t g := mul_one _
    _ = moment1 p ν a d δ t := Bj_sum_eq_moment1 p ν a d δ hpm hdm t

lemma PM_Bj_succ_le_moment2 {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (a d : Fin n → K[X]) (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℕ) (hδt : δ t ≠ 0) :
    (∑ g ∈ Bj p ν a d t, PM p ν a d δ (t + 1) g)
      ≤ moment2 p ν a d δ t / (4 * δ t * (1 - δ t)) := by
  classical
  have hδpos : (0 : ℝ) < δ t := lt_of_le_of_ne (hδ t).1 (Ne.symm hδt)
  have h1δ : (0 : ℝ) < 1 - δ t := by have h := (hδ t).2; linarith
  set ψ : ΩOf p ν → K[X] := fun g => g.1 %ₘ Qpref p ν t with hψ
  have hexists' : ∀ u : K[X], ∃ x : ΩOf p ν, u ∈ Finset.univ.image ψ → ψ x = u := by
    intro u
    by_cases hu : u ∈ Finset.univ.image ψ
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨x, fun _ => rfl⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hu⟩
  choose rep hrep using hexists'
  have hFibre_eq : ∀ u (hu : u ∈ Finset.univ.image ψ),
      Fibre p ν t (rep u) = Finset.univ.filter (fun g => ψ g = u) := by
    intro u hu
    ext g
    simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and, hψ]
    have hrep2 : (rep u).1 %ₘ Qpref p ν t = u := hrep u hu
    rw [hrep2]
  have hmapsB : ∀ g ∈ Bj p ν a d t, ψ g ∈ Finset.univ.image ψ :=
    fun g _ => Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
  have hmapsU : ∀ g ∈ (Finset.univ : Finset (ΩOf p ν)), ψ g ∈ Finset.univ.image ψ :=
    fun g _ => Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
  have hBF : ∀ u (hu : u ∈ Finset.univ.image ψ),
      (Bj p ν a d t).filter (fun g => ψ g = u) = Bj p ν a d t ∩ Fibre p ν t (rep u) := by
    intro u hu
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, Fibre]
    constructor
    · rintro ⟨hgB, hgψ⟩
      refine ⟨hgB, ?_⟩
      have hg2 : g.1 %ₘ Qpref p ν t = u := hgψ
      rw [hg2]
      exact ((hrep u hu)).symm
    · rintro ⟨hgB, hgF⟩
      refine ⟨hgB, ?_⟩
      have hg2 : g.1 %ₘ Qpref p ν t = (rep u).1 %ₘ Qpref p ν t := hgF
      have hg3 : ψ g = u := hg2.trans (hrep u hu)
      exact hg3
  have hPMc : ∀ u (hu : u ∈ Finset.univ.image ψ), ∀ g ∈ Fibre p ν t (rep u),
      PM p ν a d δ t g = PM p ν a d δ t (rep u) := by
    intro u hu g hg
    apply PM_const p ν a d δ hpm hdm t
    simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hg
  have hαc : ∀ u (hu : u ∈ Finset.univ.image ψ), ∀ g ∈ Fibre p ν t (rep u),
      alpha p ν a d t g = alpha p ν a d t (rep u) := by
    intro u hu g hg
    apply alpha_eq_of_cong
    simp only [Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hg
  have hinner : ∀ u (hu : u ∈ Finset.univ.image ψ),
      (∑ g ∈ (Bj p ν a d t).filter (fun g => ψ g = u), PM p ν a d δ (t + 1) g)
        ≤ (((Fibre p ν t (rep u)).card : ℝ) * PM p ν a d δ t (rep u))
          * ((alpha p ν a d t (rep u)) ^ 2 / (4 * δ t * (1 - δ t))) := by
    intro u hu
    have hRHSnn : (0 : ℝ) ≤ (((Fibre p ν t (rep u)).card : ℝ)
        * PM p ν a d δ t (rep u))
        * ((alpha p ν a d t (rep u)) ^ 2 / (4 * δ t * (1 - δ t))) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (PM_nonneg p ν a d δ hδ t _))
        (div_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hδpos.le) h1δ.le))
    by_cases hcard0 : (Bj p ν a d t ∩ Fibre p ν t (rep u)).card = 0
    · rw [hBF u hu, Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
      exact hRHSnn
    · have hαpos : (0 : ℝ) < alpha p ν a d t (rep u) := by
        have hposcard : (0 : ℝ) < (((Fibre p ν t (rep u) ∩ Bj p ν a d t).card : ℝ)) := by
          rw [Finset.inter_comm]
          exact_mod_cast Nat.pos_of_ne_zero hcard0
        have h2 := card_inter_eq_alpha_mul p ν hpm a d t (rep u)
        rw [h2] at hposcard
        exact lt_of_le_of_ne (alpha_nonneg p ν a d t (rep u))
          (fun h => by rw [← h, zero_mul] at hposcard; exact lt_irrefl _ hposcard)
      have hsum_eq : (∑ g ∈ (Bj p ν a d t).filter (fun g => ψ g = u), PM p ν a d δ (t + 1) g)
          = (((Bj p ν a d t ∩ Fibre p ν t (rep u)).card : ℝ))
            * (PM p ν a d δ t (rep u)
              * (if alpha p ν a d t (rep u) < δ t then 0
                else (alpha p ν a d t (rep u) - δ t)
                  / (alpha p ν a d t (rep u) * (1 - δ t)))) := by
        rw [hBF u hu, Finset.sum_eq_card_nsmul (fun g hg => by
          have hgF : g ∈ Fibre p ν t (rep u) := (Finset.mem_inter.mp hg).2
          have hgB : g ∈ Bj p ν a d t := (Finset.mem_inter.mp hg).1
          have hfac : distFactor p ν a d δ t g
              = (if alpha p ν a d t (rep u) < δ t then 0
                else (alpha p ν a d t (rep u) - δ t)
                  / (alpha p ν a d t (rep u) * (1 - δ t))) := by
            unfold distFactor
            rw [hαc u hu g hgF]
            split_ifs <;> simp_all
          rw [PM_succ_apply, hPMc u hu g hgF, hfac]), nsmul_eq_mul]
      rw [hsum_eq]
      by_cases hαlt : alpha p ν a d t (rep u) < δ t
      · rw [if_pos hαlt, mul_zero, mul_zero]
        exact hRHSnn
      · rw [if_neg hαlt]
        have hcard_inter : (((Bj p ν a d t ∩ Fibre p ν t (rep u)).card : ℝ))
            = alpha p ν a d t (rep u) * ((Fibre p ν t (rep u)).card : ℝ) := by
          rw [Finset.inter_comm]
          exact card_inter_eq_alpha_mul p ν hpm a d t (rep u)
        have hquad : alpha p ν a d t (rep u) - δ t
            ≤ (alpha p ν a d t (rep u)) ^ 2 / (4 * δ t) := by
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * δ t)]
          nlinarith [sq_nonneg (alpha p ν a d t (rep u) - 2 * δ t)]
        have hstep : (((Bj p ν a d t ∩ Fibre p ν t (rep u)).card : ℝ))
              * (PM p ν a d δ t (rep u)
                * ((alpha p ν a d t (rep u) - δ t)
                  / (alpha p ν a d t (rep u) * (1 - δ t))))
            = (((Fibre p ν t (rep u)).card : ℝ) * PM p ν a d δ t (rep u))
              * ((alpha p ν a d t (rep u) - δ t) / (1 - δ t)) := by
          rw [hcard_inter]
          field_simp
        rw [hstep]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _)
          (PM_nonneg p ν a d δ hδ t _))
        rw [div_mul_eq_div_div]
        have hdivle : (alpha p ν a d t (rep u) - δ t) / (1 - δ t)
            ≤ ((alpha p ν a d t (rep u)) ^ 2 / (4 * δ t)) / (1 - δ t) := by
          gcongr
        exact hdivle
  calc (∑ g ∈ Bj p ν a d t, PM p ν a d δ (t + 1) g)
      = ∑ u ∈ Finset.univ.image ψ,
          ∑ g ∈ (Bj p ν a d t).filter (fun g => ψ g = u), PM p ν a d δ (t + 1) g :=
        (Finset.sum_fiberwise_of_maps_to hmapsB _).symm
    _ ≤ ∑ u ∈ Finset.univ.image ψ,
          (((Fibre p ν t (rep u)).card : ℝ) * PM p ν a d δ t (rep u))
            * ((alpha p ν a d t (rep u)) ^ 2 / (4 * δ t * (1 - δ t))) :=
        Finset.sum_le_sum (fun u hu => hinner u hu)
    _ = ∑ u ∈ Finset.univ.image ψ,
          (∑ g ∈ Fibre p ν t (rep u), PM p ν a d δ t g * (alpha p ν a d t g) ^ 2)
            / (4 * δ t * (1 - δ t)) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_eq_card_nsmul (fun g hg => by
          rw [hPMc u hu g hg, hαc u hu g hg]), nsmul_eq_mul, div_eq_mul_inv,
          div_eq_mul_inv]
        ring
    _ = (∑ u ∈ Finset.univ.image ψ,
          ∑ g ∈ Fibre p ν t (rep u), PM p ν a d δ t g * (alpha p ν a d t g) ^ 2)
          / (4 * δ t * (1 - δ t)) := by rw [Finset.sum_div]
    _ = (∑ g : ΩOf p ν, PM p ν a d δ t g * (alpha p ν a d t g) ^ 2)
          / (4 * δ t * (1 - δ t)) := by
        congr 1
        have h3 : (∑ u ∈ Finset.univ.image ψ,
            ∑ g ∈ Fibre p ν t (rep u), PM p ν a d δ t g * (alpha p ν a d t g) ^ 2)
          = ∑ u ∈ Finset.univ.image ψ,
              ∑ g ∈ Finset.univ.filter (fun g => ψ g = u),
                PM p ν a d δ t g * (alpha p ν a d t g) ^ 2 :=
          Finset.sum_congr rfl (fun u hu => by rw [hFibre_eq u hu])
        rw [h3]
        exact Finset.sum_fiberwise_of_maps_to hmapsU _
    _ = moment2 p ν a d δ t / (4 * δ t * (1 - δ t)) := rfl

lemma PM_Bj_succ_le {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : Fin J) :
    (∑ g ∈ Bj p ν a d t.1, PM p ν a d δ (t.1 + 1) g) ≤ termMin p ν a d δ t.1 := by
  unfold termMin
  apply le_min
  · exact PM_Bj_succ_le_moment1 p ν a d δ hpm hdm hδ t.1
  · split_ifs with hδ0
    · exact PM_Bj_succ_le_moment1 p ν a d δ hpm hdm hδ t.1
    · exact PM_Bj_succ_le_moment2 p ν a d δ hpm hdm hδ t.1 hδ0

lemma PM_Bj_invariant {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hdm : ∀ i, (d i).Monic)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {s t : ℕ} (hst : t + 1 ≤ s) :
    (∑ g ∈ Bj p ν a d t, PM p ν a d δ s g)
      = ∑ g ∈ Bj p ν a d t, PM p ν a d δ (t + 1) g := by
  induction hst with
  | refl => rfl
  | @step s hs ih =>
  have hsat : ∀ f ∈ Bj p ν a d t, ∀ g : ΩOf p ν,
      g.1 %ₘ Qpref p ν s = f.1 %ₘ Qpref p ν s → g ∈ Bj p ν a d t := by
    intro f hf g hgcong
    have hcong1 : g.1 %ₘ Qpref p ν (t + 1) = f.1 %ₘ Qpref p ν (t + 1) :=
      modByMonic_eq_of_dvd (Qpref_monic p ν hpm (t + 1)) (Qpref_monic p ν hpm s)
        (Qpref_dvd_Qpref p ν hs) hgcong
    exact (mem_Bj_iff_of_cong p ν a d hpm hdm t hcong1).mpr hf
  rw [PMsum_succ_eq p ν a d δ hpm hdm hδ s hsat]
  exact ih

lemma thm21 {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i))
    (hpinj : Function.Injective p) (hν : ∀ i, 0 < ν i) (hdm : ∀ i, (d i).Monic)
    (hddeg : ∀ i, 1 ≤ (d i).natDegree) (hdvdQ : ∀ i, d i ∣ Qpoly p ν)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hsum : (∑ t ∈ Finset.range J, termMin p ν a d δ t) < 1) :
    ∃ f : K[X], ∀ i, ¬ (d i ∣ f - a i) := by
  classical
  by_contra hcover
  push_neg at hcover
  -- every residue class mod Q lies in some Bj
  have hcover_step : ∀ g : ΩOf p ν, ∃ t : ℕ, t < J ∧ g ∈ Bj p ν a d t := by
    intro g
    obtain ⟨i, hi⟩ := hcover g.1
    by_cases hJ : 1 ≤ J
    · have hdiJ : d i ∣ Qpref p ν J := by
        rw [Qpref_eq_Qpoly p ν (le_refl J)]
        exact hdvdQ i
      have hex : ∃ tt : ℕ, d i ∣ Qpref p ν (tt + 1) := by
        refine ⟨J - 1, ?_⟩
        rw [Nat.sub_add_cancel hJ]
        exact hdiJ
      set t := Nat.find hex with ht_def
      have hspec : d i ∣ Qpref p ν (t + 1) := Nat.find_spec hex
      have htJ : t < J := by
        have hle := Nat.find_min' hex (m := J - 1) (by
          rw [Nat.sub_add_cancel hJ]; exact hdiJ)
        omega
      have hnot : ¬ d i ∣ Qpref p ν t := by
        by_cases ht0 : t = 0
        · intro hdvd1
          rw [ht0, Qpref_zero p ν] at hdvd1
          have hle1 := natDegree_le_of_dvd hdvd1 one_ne_zero
          simp at hle1
          have := hddeg i
          omega
        · have hmin := Nat.find_min hex (m := t - 1) (by
            have : t - 1 < Nat.find hex := by omega
            exact this)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hmin
      refine ⟨t, htJ, ?_⟩
      simp only [Bj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hspec, hnot, (modByMonic_eq_iff_dvd_sub (hdm i)).mpr hi⟩
    · push_neg at hJ
      have hJ0 : J = 0 := by omega
      subst hJ0
      exfalso
      have hQ1 : Qpoly p ν = 1 := by
        rw [← Qpref_eq_Qpoly p ν (le_refl 0)]
        exact Qpref_zero p ν
      have hle1 := natDegree_le_of_dvd (hQ1 ▸ hdvdQ i) one_ne_zero
      simp at hle1
      have := hddeg i
      omega
  have hsum1 : (1 : ℝ) ≤ ∑ t ∈ Finset.range J,
      ∑ g ∈ Bj p ν a d t, PM p ν a d δ J g := by
    calc (1 : ℝ) = ∑ g : ΩOf p ν, PM p ν a d δ J g :=
          (PM_total p ν a d δ hpm hdm hδ J).symm
      _ ≤ ∑ g : ΩOf p ν, ∑ t ∈ Finset.range J,
            (if g ∈ Bj p ν a d t then PM p ν a d δ J g else 0) := by
          apply Finset.sum_le_sum
          intro g _
          obtain ⟨t0, ht0, hg0⟩ := hcover_step g
          have hsingle := Finset.single_le_sum
            (f := fun t => if g ∈ Bj p ν a d t then PM p ν a d δ J g else 0)
            (fun t _ => by split_ifs <;> [exact PM_nonneg p ν a d δ hδ J g; exact le_rfl])
            (Finset.mem_range.mpr ht0)
          rwa [if_pos hg0] at hsingle
      _ = ∑ t ∈ Finset.range J, ∑ g ∈ Bj p ν a d t, PM p ν a d δ J g := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t _
          have hfilter : Finset.univ.filter (· ∈ Bj p ν a d t) = Bj p ν a d t := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [← hfilter, Finset.sum_filter]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum2 : (∑ t ∈ Finset.range J, ∑ g ∈ Bj p ν a d t, PM p ν a d δ J g)
      ≤ ∑ t ∈ Finset.range J, termMin p ν a d δ t := by
    apply Finset.sum_le_sum
    intro t ht
    have htJ : t < J := Finset.mem_range.mp ht
    rw [PM_Bj_invariant p ν a d δ hpm hdm hδ (s := J) (t := t) htJ]
    exact PM_Bj_succ_le p ν a d δ hpm hdm hδ ⟨t, htJ⟩
  exact absurd (lt_of_le_of_lt hsum1 (lt_of_le_of_lt hsum2 hsum)) (lt_irrefl _)

lemma dplus_le_of_dvd_Qpref {J : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ)
    (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i)) (hpinj : Function.Injective p)
    (hpsorted : ∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (p i).natDegree ≤ (p j).natDegree)
    {t : Fin J} {g : K[X]} (hg : g ∣ Qpref p ν t.1) : dplus g ≤ (p t).natDegree := by
  classical
  apply dplus_le
  intro q hqm hq hqg
  have hqprime : Prime q := hq.prime
  obtain ⟨s, hs, hdiv⟩ := prime_dvd_finset_prod hqprime (s :=
    Finset.univ.filter (fun i : Fin J => (i : ℕ) < t.1)) (f := fun i => p i ^ ν i)
    (hqg.trans hg)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have h1 : q ∣ p s := hqprime.dvd_of_dvd_pow hdiv
  have heq : q = p s := eq_of_monic_irreducible_dvd hq (hpirr s) hqm (hpm s) h1
  rw [heq]
  exact hpsorted s t hs.le

lemma dplus_eq_of_mul_pow {g p0 : K[X]} (hpm0 : p0.Monic) (hp0 : Irreducible p0)
    (hg0 : g ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hg : dplus g ≤ p0.natDegree) :
    dplus (g * p0 ^ r) = p0.natDegree := by
  apply le_antisymm
  · apply dplus_le
    intro q hqm hq hqd
    rcases hq.prime.dvd_or_dvd hqd with h1 | h2
    · exact (natDegree_le_dplus hg0 hqm hq h1).trans hg
    · have h3 : q ∣ p0 := hq.prime.dvd_of_dvd_pow h2
      have heq : q = p0 := eq_of_monic_irreducible_dvd hq hp0 hqm hpm0 h3
      rw [heq]
  · exact natDegree_le_dplus (mul_ne_zero hg0 (pow_ne_zero _ hp0.ne_zero)) hpm0 hp0
      (dvd_trans (dvd_pow_self p0 (by omega : r ≠ 0)) (dvd_mul_left _ _))

noncomputable instance (D : ℕ) : Fintype {q : K[X] // q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D} := by
  haveI := finite_monic_natDegree_le (K := K) D
  exact @Fintype.ofFinite _ (Finite.of_injective
    (fun q : {q : K[X] // q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D} =>
      (⟨q.1, q.2.1, q.2.2.2⟩ : {g : K[X] // g.Monic ∧ g.natDegree ≤ D}))
    (fun a b hab => Subtype.ext (congrArg
      (fun x : {g : K[X] // g.Monic ∧ g.natDegree ≤ D} => x.1) hab)))

lemma summable_friable (D : ℕ) :
    Summable (fun d' : {d : K[X] // d.Monic ∧ dplus d ≤ D} =>
      ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹) := by
  classical
  have hcardK1 : (1 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := K)
  have hcardKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  set N := Fintype.card {q : K[X] // q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D} with hN
  have hrlt : ‖((Fintype.card K : ℝ))⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hcardKpos.le)]
    exact inv_lt_one_of_one_lt₀ hcardK1
  have hsummK : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ N * (((Fintype.card K : ℝ))⁻¹) ^ k) := by
    have hs0 := summable_pow_mul_geometric_of_norm_lt_one N hrlt
    have hshift := (summable_nat_add_iff 1).mpr hs0
    have h2 := hshift.mul_left (((Fintype.card K : ℝ))⁻¹)⁻¹
    refine (summable_congr (fun n => ?_)).mp h2
    have hr0 : ((Fintype.card K : ℝ))⁻¹ ≠ 0 := inv_ne_zero hcardKpos.ne'
    rw [pow_succ]
    push_cast
    field_simp
  have hcount : ∀ (u : Finset {d : K[X] // d.Monic ∧ dplus d ≤ D}) (k : ℕ),
      (u.filter (fun d' => d'.1.natDegree = k)).card ≤ (k + 1) ^ N := by
    intro u k
    have hcnt_bound : ∀ (d' : {d : K[X] // d.Monic ∧ dplus d ≤ D})
        (q : {q : K[X] // q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D}),
        d'.1.natDegree = k → cnt q.1 d'.1 ≤ k := by
      intro d' q hd'
      have hpow := pow_cnt_dvd (p := q.1) (d := d'.1) d'.2.1.ne_zero
      have hdeg1 : (q.1 ^ cnt q.1 d'.1).natDegree ≤ d'.1.natDegree :=
        natDegree_le_of_dvd hpow d'.2.1.ne_zero
      rw [natDegree_pow, hd'] at hdeg1
      have hqdeg : 1 ≤ q.1.natDegree :=
        natDegree_pos_of_monic_irreducible q.2.1 q.2.2.1
      have hle : cnt q.1 d'.1 ≤ cnt q.1 d'.1 * q.1.natDegree := by
        nth_rewrite 1 [← mul_one (cnt q.1 d'.1)]
        exact Nat.mul_le_mul_left _ hqdeg
      omega
    have hinj : Set.InjOn
        (fun (d' : {d : K[X] // d.Monic ∧ dplus d ≤ D})
          (q : {q : K[X] // q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D}) =>
          (⟨min (cnt q.1 d'.1) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
            Fin (k + 1)))
        (u.filter (fun d' => d'.1.natDegree = k)) := by
      intro d1 h1 d2 h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have hdeg1 : d1.1.natDegree = k := h1.2
      have hdeg2 : d2.1.natDegree = k := h2.2
      have hcntS : ∀ q : {q : K[X] // q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D},
          cnt q.1 d1.1 = cnt q.1 d2.1 := by
        intro q
        have hEq := congrFun heq q
        have hval := congrArg Fin.val hEq
        simp only [] at hval
        have hb1 := hcnt_bound d1 q hdeg1
        have hb2 := hcnt_bound d2 q hdeg2
        rw [Nat.min_eq_left hb1, Nat.min_eq_left hb2] at hval
        exact hval
      have hcnt_all : ∀ q : K[X], cnt q d1.1 = cnt q d2.1 := by
        intro q
        by_cases hq : q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D
        · exact hcntS ⟨q, hq⟩
        · have e1 : cnt q d1.1 = 0 := by
            by_contra hne
            have hmem : q ∈ UniqueFactorizationMonoid.normalizedFactors d1.1 :=
              Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
            have hqprime := UniqueFactorizationMonoid.prime_of_normalized_factor q hmem
            have hqmonic : q.Monic := by
              have h1 := UniqueFactorizationMonoid.normalize_normalized_factor q hmem
              rw [← h1]
              exact Polynomial.monic_normalize
                (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hmem)
            have hdegq : q.natDegree ≤ D :=
              (natDegree_le_dplus d1.2.1.ne_zero hqmonic hqprime.irreducible
                (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)).trans d1.2.2
            exact hq ⟨hqmonic, hqprime.irreducible, hdegq⟩
          have e2 : cnt q d2.1 = 0 := by
            by_contra hne
            have hmem : q ∈ UniqueFactorizationMonoid.normalizedFactors d2.1 :=
              Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
            have hqprime := UniqueFactorizationMonoid.prime_of_normalized_factor q hmem
            have hqmonic : q.Monic := by
              have h1 := UniqueFactorizationMonoid.normalize_normalized_factor q hmem
              rw [← h1]
              exact Polynomial.monic_normalize
                (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hmem)
            have hdegq : q.natDegree ≤ D :=
              (natDegree_le_dplus d2.2.1.ne_zero hqmonic hqprime.irreducible
                (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)).trans d2.2.2
            exact hq ⟨hqmonic, hqprime.irreducible, hdegq⟩
          rw [e1, e2]
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors d1.1
          = UniqueFactorizationMonoid.normalizedFactors d2.1 := by
        ext q
        exact hcnt_all q
      have hassoc : Associated d1.1 d2.1 := by
        have h1 := UniqueFactorizationMonoid.prod_normalizedFactors d1.2.1.ne_zero
        have h2 := UniqueFactorizationMonoid.prod_normalizedFactors d2.2.1.ne_zero
        rw [hnf_eq] at h1
        exact h1.symm.trans h2
      exact Subtype.ext (monic_eq_of_associated d1.2.1 d2.2.1 hassoc)
    have hle := Finset.card_le_card_of_injOn
      (f := fun (d' : {d : K[X] // d.Monic ∧ dplus d ≤ D})
        (q : {q : K[X] // q.Monic ∧ Irreducible q ∧ q.natDegree ≤ D}) =>
        (⟨min (cnt q.1 d'.1) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (k + 1)))
      (fun d' _ => Finset.mem_univ _) hinj
    refine hle.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hN]
  apply summable_of_sum_le (c := ∑' k : ℕ, ((k : ℝ) + 1) ^ N * (((Fintype.card K : ℝ))⁻¹) ^ k)
  · intro d'
    exact inv_nonneg.mpr (by positivity)
  · intro u
    have hmaps : ∀ d' ∈ u, d'.1.natDegree ∈ u.image (fun d' => d'.1.natDegree) :=
      fun d' hd' => Finset.mem_image.mpr ⟨d', hd', rfl⟩
    calc (∑ d' ∈ u, ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹)
        = ∑ k ∈ u.image (fun d' => d'.1.natDegree),
            ∑ d' ∈ u.filter (fun d' => d'.1.natDegree = k),
              ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹ :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ k ∈ u.image (fun d' => d'.1.natDegree),
            ((u.filter (fun d' => d'.1.natDegree = k)).card : ℝ)
              * (((Fintype.card K : ℝ))⁻¹) ^ k := by
          apply Finset.sum_congr rfl
          intro k _
          have hconst : ∀ d' ∈ u.filter (fun d' => d'.1.natDegree = k),
              ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹
                = (((Fintype.card K : ℝ))⁻¹) ^ k := by
            intro d' hd'
            rw [(Finset.mem_filter.mp hd').2, inv_pow]
          rw [Finset.sum_eq_card_nsmul hconst, nsmul_eq_mul]
      _ ≤ ∑ k ∈ u.image (fun d' => (d'.1.natDegree : ℕ)),
            (((k : ℕ) : ℝ) + 1) ^ N * (((Fintype.card K : ℝ))⁻¹) ^ k := by
          apply Finset.sum_le_sum
          intro k _
          have hcardle : (((u.filter (fun d' => d'.1.natDegree = k)).card : ℝ))
              ≤ ((k : ℝ) + 1) ^ N := by
            have h := hcount u k
            have h2 : (((u.filter (fun d' => d'.1.natDegree = k)).card : ℝ))
                ≤ (((k + 1) ^ N : ℕ) : ℝ) := by exact_mod_cast h
            refine h2.trans_eq ?_
            push_cast
            ring
          exact mul_le_mul_of_nonneg_right hcardle (by positivity)
      _ ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ N * (((Fintype.card K : ℝ))⁻¹) ^ k :=
          hsummK.sum_le_tsum _ (fun k _ => by positivity)

set_option maxHeartbeats 2000000 in
lemma moment1_le {J n : ℕ} (p : Fin J → K[X]) (ν : Fin J → ℕ) (a d : Fin n → K[X])
    (δ : ℕ → ℝ) (hpm : ∀ i, (p i).Monic) (hpirr : ∀ i, Irreducible (p i))
    (hpinj : Function.Injective p) (hν : ∀ i, 0 < ν i)
    (hpsorted : ∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (p i).natDegree ≤ (p j).natDegree)
    (hdm : ∀ i, (d i).Monic) (hdvdQ : ∀ i, d i ∣ Qpoly p ν)
    (hδ : ∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2))
    {s : ℕ} (hmulti : ∀ e : K[X], (Finset.univ.filter (fun i => d i = e)).card ≤ s)
    (t : Fin J) (hδ0 : ∀ u : Fin J, (u : ℕ) < (t : ℕ) → δ (u : ℕ) = 0)
    (i0 : Fin n) (hmin : ∀ i, (d i0).natDegree ≤ (d i).natDegree) :
    moment1 p ν a d δ t.1
      ≤ (s : ℝ) * ∑' (d' : {e : K[X] // e.Monic ∧ (d i0).natDegree ≤ e.natDegree
          ∧ dplus e = (p t).natDegree}), ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹ := by
  classical
  have ht : t.1 < J := t.is_lt
  set I := Finset.univ.filter (fun i => d i ∣ Qpref p ν (t.1 + 1)
    ∧ ¬ d i ∣ Qpref p ν t.1) with hI
  have hex : ∀ i : Fin n, ∃ r g, (d i ∣ Qpref p ν (t.1 + 1) ∧ ¬ d i ∣ Qpref p ν t.1) →
      (1 ≤ r ∧ r ≤ ν t ∧ g ∣ Qpref p ν t.1 ∧ d i = g * (p t) ^ r
        ∧ ¬ (p t ∣ g) ∧ g.Monic) := by
    intro i
    by_cases hi : (d i ∣ Qpref p ν (t.1 + 1) ∧ ¬ d i ∣ Qpref p ν t.1)
    · obtain ⟨r, g, hr⟩ := decomp p ν d hpm hpirr hpinj hdm hi.1 hi.2
      exact ⟨r, g, fun _ => hr⟩
    · exact ⟨1, 1, fun h => absurd h hi⟩
  choose rr gg hrrgg using hex
  have hrrggI : ∀ i ∈ I, 1 ≤ rr i ∧ rr i ≤ ν t ∧ gg i ∣ Qpref p ν t.1
      ∧ d i = gg i * (p t) ^ (rr i) ∧ ¬ (p t ∣ gg i) ∧ (gg i).Monic := by
    intro i hi
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hrrgg i hi
  have hcardKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hΦinj : ∀ x ∈ I.image (fun i => (rr i, gg i)),
      ∀ y ∈ I.image (fun i => (rr i, gg i)),
      (fun x : ℕ × K[X] => x.2 * (p t) ^ x.1) x
        = (fun x : ℕ × K[X] => x.2 * (p t) ^ x.1) y → x = y := by
    intro x hx y hy hEq
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hy
    have hEq2 : gg i * (p t) ^ (rr i) = gg j * (p t) ^ (rr j) := hEq
    have hcnt_i : cnt (p t) (gg i * (p t) ^ (rr i)) = rr i :=
      cnt_mul_pow_self (hpirr t) (hpm t) (hrrggI i hiI).2.2.2.2.2.ne_zero
        (hrrggI i hiI).2.2.2.2.1 (rr i)
    have hcnt_j : cnt (p t) (gg j * (p t) ^ (rr j)) = rr j :=
      cnt_mul_pow_self (hpirr t) (hpm t) (hrrggI j hjI).2.2.2.2.2.ne_zero
        (hrrggI j hjI).2.2.2.2.1 (rr j)
    have hrr_eq : rr i = rr j := by
      have h3 := congrArg (cnt (p t)) hEq2
      rwa [hcnt_i, hcnt_j] at h3
    have hgg_eq : gg i = gg j := by
      rw [hrr_eq] at hEq2
      exact mul_right_cancel₀ (pow_ne_zero _ (hpm t).ne_zero) hEq2
    exact Prod.ext hrr_eq hgg_eq
  have hsumm33 : Summable (fun d' : {e : K[X] // e.Monic
        ∧ (d i0).natDegree ≤ e.natDegree ∧ dplus e = (p t).natDegree} =>
      ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹) := by
    have hinj33 : Function.Injective
        (fun d' : {e : K[X] // e.Monic ∧ (d i0).natDegree ≤ e.natDegree
            ∧ dplus e = (p t).natDegree} =>
          (⟨d'.1, d'.2.1, le_of_eq d'.2.2.2⟩ :
            {d : K[X] // d.Monic ∧ dplus d ≤ (p t).natDegree})) := by
      intro x y hxy
      exact Subtype.ext (congrArg
        (fun z : {d : K[X] // d.Monic ∧ dplus d ≤ (p t).natDegree} => z.1) hxy)
    apply summable_of_sum_le
      (c := ∑' e : {d : K[X] // d.Monic ∧ dplus d ≤ (p t).natDegree},
        ((Fintype.card K : ℝ) ^ e.1.natDegree)⁻¹)
    · intro d'
      exact inv_nonneg.mpr (by positivity)
    · intro u
      have h1 : (∑ d' ∈ u, ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹)
          = ∑ e ∈ u.image (fun d' : {e : K[X] // e.Monic
              ∧ (d i0).natDegree ≤ e.natDegree ∧ dplus e = (p t).natDegree} =>
              (⟨d'.1, d'.2.1, le_of_eq d'.2.2.2⟩ :
                {d : K[X] // d.Monic ∧ dplus d ≤ (p t).natDegree})),
            ((Fintype.card K : ℝ) ^ e.1.natDegree)⁻¹ := by
        rw [Finset.sum_image (fun x _ y _ hxy => hinj33 hxy)]
      rw [h1]
      exact (summable_friable (p t).natDegree).sum_le_tsum _
        (fun e _ => inv_nonneg.mpr (by positivity))
  have himage_le : (∑ x ∈ I.image (fun i => (rr i, gg i)),
        ((Fintype.card K : ℝ) ^ ((x.2 * (p t) ^ x.1).natDegree))⁻¹)
      ≤ ∑' (d' : {e : K[X] // e.Monic ∧ (d i0).natDegree ≤ e.natDegree
          ∧ dplus e = (p t).natDegree}), ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹ := by
    have hmem33 : ∀ x : {x : ℕ × K[X] // x ∈ I.image (fun i => (rr i, gg i))},
        (x.1.2 * (p t) ^ x.1.1).Monic
          ∧ (d i0).natDegree ≤ (x.1.2 * (p t) ^ x.1.1).natDegree
          ∧ dplus (x.1.2 * (p t) ^ x.1.1) = (p t).natDegree := by
      intro x
      obtain ⟨i, hiI, hxi⟩ := Finset.mem_image.mp x.2
      have hx1 : x.1.1 = rr i := (congrArg Prod.fst hxi).symm
      have hx2 : x.1.2 = gg i := (congrArg Prod.snd hxi).symm
      have hd_eq : x.1.2 * (p t) ^ x.1.1 = d i := by
        rw [hx1, hx2]
        exact (hrrggI i hiI).2.2.2.1.symm
      refine ⟨by rw [hd_eq]; exact hdm i, by rw [hd_eq]; exact hmin i, ?_⟩
      rw [hd_eq, (hrrggI i hiI).2.2.2.1]
      exact dplus_eq_of_mul_pow (hpm t) (hpirr t)
        (hrrggI i hiI).2.2.2.2.2.ne_zero (hrrggI i hiI).1
        (dplus_le_of_dvd_Qpref p ν hpm hpirr hpinj hpsorted (hrrggI i hiI).2.2.1)
    set s33 : Finset {e : K[X] // e.Monic ∧ (d i0).natDegree ≤ e.natDegree
        ∧ dplus e = (p t).natDegree} :=
      (I.image (fun i => (rr i, gg i))).attach.image
        (fun x => ⟨x.1.2 * (p t) ^ x.1.1, hmem33 x⟩) with hs33
    have hsum33 : (∑ d' ∈ s33, ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹)
        = ∑ x ∈ I.image (fun i => (rr i, gg i)),
          ((Fintype.card K : ℝ) ^ ((x.2 * (p t) ^ x.1).natDegree))⁻¹ := by
      have hinjOn : Set.InjOn
          (fun x : {x : ℕ × K[X] // x ∈ I.image (fun i => (rr i, gg i))} =>
            (⟨x.1.2 * (p t) ^ x.1.1, hmem33 x⟩ :
              {e : K[X] // e.Monic ∧ (d i0).natDegree ≤ e.natDegree
                ∧ dplus e = (p t).natDegree}))
          ((I.image (fun i => (rr i, gg i))).attach : Finset _) := by
        intro x _ y _ hxy
        have hval : x.1.2 * (p t) ^ x.1.1 = y.1.2 * (p t) ^ y.1.1 :=
          congrArg Subtype.val hxy
        have hxy' : x.1 = y.1 := hΦinj x.1 x.2 y.1 y.2 hval
        exact Subtype.ext hxy'
      calc (∑ d' ∈ s33, ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹)
          = ∑ x ∈ (I.image (fun i => (rr i, gg i))).attach,
              ((Fintype.card K : ℝ) ^ ((x.1.2 * (p t) ^ x.1.1).natDegree))⁻¹ :=
            Finset.sum_image hinjOn
        _ = ∑ x ∈ I.image (fun i => (rr i, gg i)),
              ((Fintype.card K : ℝ) ^ ((x.2 * (p t) ^ x.1).natDegree))⁻¹ :=
            Finset.sum_attach _ (fun x : ℕ × K[X] =>
              ((Fintype.card K : ℝ) ^ ((x.2 * (p t) ^ x.1).natDegree))⁻¹)
    rw [← hsum33]
    exact hsumm33.sum_le_tsum s33 (fun d' _ => inv_nonneg.mpr (by positivity))
  have hmaps : ∀ i ∈ I, (rr i, gg i) ∈ I.image (fun i => (rr i, gg i)) :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  calc moment1 p ν a d δ t.1
      = ∑ f : ΩOf p ν, PM p ν a d δ t.1 f * alpha p ν a d t.1 f := rfl
    _ ≤ ∑ f : ΩOf p ν, PM p ν a d δ t.1 f
          * (∑ i ∈ I, (if f.1 %ₘ gg i = (a i) %ₘ gg i then (1 : ℝ) else 0)
            / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (rr i))) := by
        apply Finset.sum_le_sum
        intro f _
        exact mul_le_mul_of_nonneg_left
          (alpha_le_sum_I_aux p ν a d hpm hpirr hpinj hdm hdvdQ t f rr gg
            (fun i h1 h2 => hrrgg i ⟨h1, h2⟩)) (PM_nonneg p ν a d δ hδ t.1 f)
    _ = ∑ f : ΩOf p ν, ∑ i ∈ I, PM p ν a d δ t.1 f
          * ((if f.1 %ₘ gg i = (a i) %ₘ gg i then (1 : ℝ) else 0)
            / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (rr i))) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ f : ΩOf p ν, PM p ν a d δ t.1 f
          * ((if f.1 %ₘ gg i = (a i) %ₘ gg i then (1 : ℝ) else 0)
            / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (rr i))) :=
        Finset.sum_comm
    _ = ∑ i ∈ I, (1 / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (rr i)))
          * PMsum p ν a d δ t.1 (a i) (gg i) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold PMsum
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : f.1 %ₘ gg i = (a i) %ₘ gg i
        · rw [if_pos hf, if_pos hf]
          ring
        · rw [if_neg hf, if_neg hf]
          simp
    _ ≤ ∑ i ∈ I, (1 / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (rr i)))
          * (((Fintype.card K : ℝ) ^ ((gg i).natDegree))⁻¹) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiI := hrrggI i hi
        have hle := PMsum_le p ν a d δ hpm hpirr hpinj hν hdm hdvdQ hδ (t := t.1) ht.le
          (a i) (gg i) hiI.2.2.2.2.2
          (hiI.2.2.1.trans (Qpref_dvd_Qpoly p ν ht.le))
        have hprod : (∏ s ∈ Finset.univ.filter (fun s : Fin J =>
            (s : ℕ) < t.1 ∧ p s ∣ gg i), (1 - δ (s : ℕ))⁻¹) = 1 := by
          apply Finset.prod_eq_one
          intro u hu
          have hu2 : (u : ℕ) < t.1 := (Finset.mem_filter.mp hu).2.1
          rw [hδ0 u hu2]
          simp
        rw [hprod, mul_one] at hle
        exact mul_le_mul_of_nonneg_left hle
          (one_div_nonneg.mpr (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
    _ = ∑ i ∈ I, ((Fintype.card K : ℝ) ^ ((d i).natDegree))⁻¹ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiI := hrrggI i hi
        have hval : (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ (rr i))
            = (Fintype.card K : ℝ) ^ (rr i * (p t).natDegree) := by
          rw [← pow_mul, mul_comm]
        have hdegd : (d i).natDegree = (gg i).natDegree + rr i * (p t).natDegree := by
          rw [hiI.2.2.2.1, natDegree_mul hiI.2.2.2.2.2.ne_zero
            (pow_ne_zero _ (hpm t).ne_zero), natDegree_pow]
        rw [one_div, hval, hdegd, pow_add, mul_inv_rev]
    _ = ∑ x ∈ I.image (fun i => (rr i, gg i)),
          ∑ i ∈ I.filter (fun i => (rr i, gg i) = x),
            ((Fintype.card K : ℝ) ^ ((d i).natDegree))⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ x ∈ I.image (fun i => (rr i, gg i)),
          (((I.filter (fun i => (rr i, gg i) = x)).card : ℝ))
            * (((Fintype.card K : ℝ) ^ ((x.2 * (p t) ^ x.1).natDegree))⁻¹) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_eq_card_nsmul (fun i hi => by
          have hiI := hrrggI i (Finset.mem_filter.mp hi).1
          have hφ : (rr i, gg i) = x := (Finset.mem_filter.mp hi).2
          have hx1 : rr i = x.1 := congrArg Prod.fst hφ
          have hx2 : gg i = x.2 := congrArg Prod.snd hφ
          rw [hiI.2.2.2.1, hx1, hx2]), nsmul_eq_mul]
    _ ≤ ∑ x ∈ I.image (fun i => (rr i, gg i)), (s : ℝ)
          * (((Fintype.card K : ℝ) ^ ((x.2 * (p t) ^ x.1).natDegree))⁻¹) := by
        apply Finset.sum_le_sum
        intro x _
        have hcardle : ((I.filter (fun i => (rr i, gg i) = x)).card : ℝ) ≤ (s : ℝ) := by
          have hsub : I.filter (fun i => (rr i, gg i) = x)
              ⊆ Finset.univ.filter (fun i => d i = x.2 * (p t) ^ x.1) := by
            intro i hi
            have hiI := hrrggI i (Finset.mem_filter.mp hi).1
            have hφ : (rr i, gg i) = x := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hx1 : rr i = x.1 := congrArg Prod.fst hφ
            have hx2 : gg i = x.2 := congrArg Prod.snd hφ
            rw [hiI.2.2.2.1, hx1, hx2]
          have h2 := (Finset.card_le_card hsub).trans (hmulti (x.2 * (p t) ^ x.1))
          exact_mod_cast h2
        exact mul_le_mul_of_nonneg_right hcardle (inv_nonneg.mpr (by positivity))
    _ = (s : ℝ) * ∑ x ∈ I.image (fun i => (rr i, gg i)),
          (((Fintype.card K : ℝ) ^ ((x.2 * (p t) ^ x.1).natDegree))⁻¹) := by
        rw [Finset.mul_sum]
    _ ≤ (s : ℝ) * ∑' (d' : {e : K[X] // e.Monic ∧ (d i0).natDegree ≤ e.natDegree
          ∧ dplus e = (p t).natDegree}), ((Fintype.card K : ℝ) ^ d'.1.natDegree)⁻¹ :=
        mul_le_mul_of_nonneg_left himage_le (Nat.cast_nonneg _)

/-- Auxiliary predicate: the indexed congruence classes cover all polynomials over K. -/
noncomputable def CoversAll (K : Type*) [Field K] (n : ℕ)
    (a d : Fin n → Polynomial K) : Prop :=
  ∀ f : Polynomial K, ∃ i : Fin n, d i ∣ f - a i

/-- Auxiliary predicate: every modulus value occurs at most s times, and s is attained. -/
noncomputable def MultEq (K : Type*) [Field K] (n : ℕ) (d : Fin n → Polynomial K) (s : ℕ) : Prop :=
  (∀ e : Polynomial K, Nat.card {i : Fin n // d i = e} ≤ s) ∧
    ∃ e : Polynomial K, Nat.card {i : Fin n // d i = e} = s

/-- Theorem 1.4 (main theorem): a covering system of fixed multiplicity
    has a modulus of bounded degree. Statement reused verbatim from
    the earlier A1650 formalisation (reviewed ok). -/
noncomputable def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : Type*) [Field K] [Fintype K], 2 ≤ Nat.card K →
    ∀ (s n : ℕ) (a d : Fin n → Polynomial K), 1 ≤ s →
    (∀ i, (d i).Monic) → (∀ i, 1 ≤ (d i).natDegree) →
    MultEq K n d s → CoversAll K n a d →
    ∃ i : Fin n, ((d i).natDegree : ℝ) ≤
        3 * (c + 3 * Real.logb (Nat.card K : ℝ) (s : ℝ)) *
          Real.log (c * (s : ℝ) + 3 * (s : ℝ) * Real.logb (Nat.card K : ℝ) (s : ℝ)) ∧
      ∀ j : Fin n, (d i).natDegree ≤ (d j).natDegree

/-- Theorem 1.5: in a minimal covering system with distinct moduli,
    the modulus of nth smallest degree has bounded degree. -/
noncomputable def claim_2 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ), 1 ≤ m →
  ∃ B : ℕ, ∀ (ℓ : ℕ) (a d : Fin ℓ → Polynomial K),
    (∀ i, (d i).Monic) → (∀ i, 1 ≤ (d i).natDegree) → Function.Injective d →
    CoversAll K ℓ a d →
    (∀ i0 : Fin ℓ, ∃ f : Polynomial K, ∀ i, i ≠ i0 → ¬ (d i ∣ f - a i)) →
    ∀ i : Fin ℓ,
      ((Finset.univ.filter (fun j => (d j).natDegree < (d i).natDegree)).card < m
        ∧ m ≤ (Finset.univ.filter (fun j => (d j).natDegree ≤ (d i).natDegree)).card) →
      (d i).natDegree ≤ B

/-- Theorem 2.1 (distortion criterion), in the §2 (0-based). -/
noncomputable def claim_3 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (J n : ℕ)
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (a d : Fin n → Polynomial K) (δ : ℕ → ℝ),
    (∀ i, Irreducible (p i)) → (∀ i, (p i).Monic) → Function.Injective p →
    (∀ i, 0 < ν i) →
    (∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (p i).natDegree ≤ (p j).natDegree) →
    (∀ i, (d i).Monic) → (∀ i, 1 ≤ (d i).natDegree) →
    (∀ i, d i ∣ Qpoly p ν) →
    (∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) →
    (∑ t ∈ Finset.range J, termMin p ν a d δ t) < 1 →
    ∃ f : Polynomial K, ∀ i, ¬ (d i ∣ f - a i)

theorem prove_claim_3 : claim_3 := by
  intro K _ _ _ J n p ν a d δ hpirr hpm hpinj hν _hpsorted hdm hddeg hdvdQ hδ hsum
  exact thm21 p ν a d δ hpm hpirr hpinj hν hdm hddeg hdvdQ hδ hsum

/-- Lemma 3.1 (bound for α_j), in the §2 (0-based). -/
noncomputable def claim_4 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (J n : ℕ)
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (a d : Fin n → Polynomial K),
    (∀ i, (p i).Monic) → (∀ i, Irreducible (p i)) → Function.Injective p →
    (∀ i, 0 < ν i) →
    (∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (p i).natDegree ≤ (p j).natDegree) →
    (∀ i, (d i).Monic) →
    (∀ i, d i ∣ Qpoly p ν) →
    ∀ (t : Fin J) (f : ΩOf p ν),
      alpha p ν a d t.1 f
        ≤ ∑ r ∈ Finset.Icc 1 (ν t), ∑ g ∈ monicDivisors (Qpref p ν t.1),
          ∑ i ∈ Finset.univ.filter (fun i => d i = g * (p t) ^ r),
            (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
              / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r)

theorem prove_claim_4 : claim_4 := by
  intro K _ _ _ J n p ν a d hpm hpirr hpinj hν _hpsorted hdm hdvdQ t f
  exact alpha_le_paper p ν a d hpm hpirr hpinj hν hdm hdvdQ t f

/-- Lemma 3.2 (bound for P_j on residue classes), in the §2 (0-based). -/
noncomputable def claim_5 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (J n : ℕ)
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (a d : Fin n → Polynomial K) (δ : ℕ → ℝ),
    (∀ i, (p i).Monic) → (∀ i, Irreducible (p i)) → Function.Injective p →
    (∀ i, 0 < ν i) →
    (∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (p i).natDegree ≤ (p j).natDegree) →
    (∀ i, (d i).Monic) →
    (∀ i, d i ∣ Qpoly p ν) →
    (∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) →
    ∀ {t : ℕ}, t ≤ J → ∀ (f d0 : Polynomial K), d0.Monic → d0 ∣ Qpoly p ν →
      PMsum p ν a d δ t f d0 ≤ ((Fintype.card K : ℝ) ^ d0.natDegree)⁻¹
        * ∏ s ∈ Finset.univ.filter (fun s : Fin J => (s : ℕ) < t ∧ p s ∣ d0),
          (1 - δ (s : ℕ))⁻¹

theorem prove_claim_5 : claim_5 := by
  intro K _ _ _ J n p ν a d δ hpm hpirr hpinj hν _hpsorted hdm hdvdQ hδ t ht f d0 hd0m hd0Q
  exact PMsum_le p ν a d δ hpm hpirr hpinj hν hdm hdvdQ hδ ht f d0 hd0m hd0Q

/-- Lemma 3.3(1) (first moment bound), in the §2 (0-based). -/
noncomputable def claim_6 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (J n : ℕ)
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (a d : Fin n → Polynomial K) (δ : ℕ → ℝ),
    (∀ i, (p i).Monic) → (∀ i, Irreducible (p i)) → Function.Injective p →
    (∀ i, 0 < ν i) →
    (∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (p i).natDegree ≤ (p j).natDegree) →
    (∀ i, (d i).Monic) →
    (∀ i, d i ∣ Qpoly p ν) →
    (∀ t, δ t ∈ Set.Icc (0 : ℝ) (1 / 2)) →
    ∀ (s : ℕ), (∀ e : Polynomial K, (Finset.univ.filter (fun i => d i = e)).card ≤ s) →
    ∀ (t : Fin J), (∀ u : Fin J, (u : ℕ) < (t : ℕ) → δ (u : ℕ) = 0) →
    ∀ (i0 : Fin n), (∀ i, (d i0).natDegree ≤ (d i).natDegree) →
      moment1 p ν a d δ t.1
        ≤ (s : ℝ) * ∑' (e' : {e : Polynomial K // e.Monic
            ∧ (d i0).natDegree ≤ e.natDegree ∧ dplus e = (p t).natDegree}),
          ((Fintype.card K : ℝ) ^ e'.1.natDegree)⁻¹

theorem prove_claim_6 : claim_6 := by
  intro K _ _ _ J n p ν a d δ hpm hpirr hpinj hν hpsorted hdm hdvdQ hδ s hmulti t hδ0 i0 hmin
  exact moment1_le p ν a d δ hpm hpirr hpinj hν hpsorted hdm hdvdQ hδ hmulti t hδ0 i0 hmin

end Audit.A2648
