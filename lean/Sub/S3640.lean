import Audit.A3505

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3640

open Audit.A3505

theorem monomial_of_hamW_one {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam : F}
    {y : QAlg F n lam} (hy : hamW n lam y = 1) :
    ∃ (c : F) (j : ℕ), c ≠ 0 ∧ j < n ∧ y = algebraMap F (QAlg F n lam) c
      * (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) Polynomial.X) ^ j := by
  classical
  have hcard : (repOf n lam y).support.card = 1 := hy
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hdeg : (repOf n lam y).natDegree < n := repOf_natDegree_lt hn lam y
  have hjmem : j ∈ (repOf n lam y).support := by rw [hj]; simp
  have hcoeff : (repOf n lam y).coeff j ≠ 0 := by
    intro h0
    rw [Polynomial.mem_support_iff] at hjmem
    exact hjmem h0
  have hjlt : j < n := by
    by_contra h
    push Not at h
    exact hcoeff (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg h))
  set c := (repOf n lam y).coeff j with hc_def
  have hc : c ≠ 0 := hcoeff
  have hp : repOf n lam y = Polynomial.C c * Polynomial.X ^ j := by
    conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq (repOf n lam y)]
    rw [Polynomial.sum, hj, Finset.sum_singleton]
  refine ⟨c, j, hc, hjlt, ?_⟩
  calc y = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) (repOf n lam y) :=
        (repOf_spec n lam y).symm
    _ = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
          (Polynomial.C c * Polynomial.X ^ j) := by rw [hp]
    _ = algebraMap F (QAlg F n lam) c
          * (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) Polynomial.X) ^ j := by
        rw [map_mul, map_pow, algebraMap_quot_C]

theorem solution_claim_4 : claim_4 := by
  intro F _ _ ξ hξ hgen n hn lam mu hlam hmu hiso
  classical
  obtain ⟨φ, hφ⟩ := hiso
  by_cases hn1 : n = 1
  · have htop : ∀ (z : F) (hz : z ≠ 0),
        Subgroup.closure {Units.mk0 z hz, (Units.mk0 ξ hξ) ^ n} = ⊤ := by
      intro z hz
      rw [hn1, pow_one]
      apply top_le_iff.mp
      rw [← Subgroup.zpowers_mk0_eq_top hξ hgen]
      exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    rw [htop lam hlam, htop mu hmu]
  · have hn2 : 1 < n := by omega
    set xmu : QAlg F n mu := Ideal.Quotient.mk _ Polynomial.X with hxmu
    set xlam : QAlg F n lam := Ideal.Quotient.mk _ Polynomial.X with hxlam
    have hrepX : ∀ (z : F), repOf n z (Ideal.Quotient.mk _ Polynomial.X) = Polynomial.X := by
      intro z
      rw [repOf_mk hn z]
      exact modPoly_eq_self_of_natDegree_lt hn (by rw [Polynomial.natDegree_X]; omega)
    have hxw : ∀ (z : F), hamW n z (Ideal.Quotient.mk _ Polynomial.X) = 1 := by
      intro z
      rw [hamW, hrepX z]
      simp
    have hw_phi : hamW n lam (φ xmu) = 1 := by
      have h := hφ xmu 0
      simpa [hxw mu, map_zero, hxmu] using h
    obtain ⟨c, j, hc, hjlt, hφx⟩ := monomial_of_hamW_one hn hw_phi
    have hxmun : xmu ^ n = algebraMap F (QAlg F n mu) mu := by
      rw [hxmu]; exact mk_X_pow_eq n mu
    have hxlamn : xlam ^ n = algebraMap F (QAlg F n lam) lam := by
      rw [hxlam]; exact mk_X_pow_eq n lam
    have hkey : algebraMap F (QAlg F n lam) mu
        = algebraMap F (QAlg F n lam) (c ^ n * lam ^ j) := by
      calc algebraMap F (QAlg F n lam) mu
          = φ (algebraMap F (QAlg F n mu) mu) := (AlgEquiv.commutes φ mu).symm
        _ = φ (xmu ^ n) := by rw [hxmun]
        _ = (φ xmu) ^ n := map_pow φ xmu n
        _ = (algebraMap F (QAlg F n lam) c * xlam ^ j) ^ n := by rw [hφx]
        _ = algebraMap F (QAlg F n lam) (c ^ n * lam ^ j) := by
            rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j n, pow_mul, hxlamn, ← map_pow, ← map_mul]
    have hC : Polynomial.C mu = Polynomial.C (c ^ n * lam ^ j) := by
      apply eq_of_mk_eq_of_natDegree_lt (n := n) (lam := lam)
      · rwa [← algebraMap_quot_C, ← algebraMap_quot_C]
      · rw [Polynomial.natDegree_C]; exact hn
      · rw [Polynomial.natDegree_C]; exact hn
    have hmu_eq : mu = c ^ n * lam ^ j := Polynomial.C_injective hC
    have hw_phi' : hamW n mu (φ.symm xlam) = 1 := by
      have h := hφ (φ.symm xlam) 0
      simp only [AlgEquiv.apply_symm_apply, map_zero, sub_zero] at h
      have h1 : hamW n lam xlam = 1 := by rw [hxlam]; exact hxw lam
      rw [h1] at h
      exact h.symm
    obtain ⟨c', j', hc', hj'lt, hφ'x⟩ := monomial_of_hamW_one hn hw_phi'
    have hkey' : algebraMap F (QAlg F n mu) lam
        = algebraMap F (QAlg F n mu) (c' ^ n * mu ^ j') := by
      calc algebraMap F (QAlg F n mu) lam
          = φ.symm (algebraMap F (QAlg F n lam) lam) := (AlgEquiv.commutes φ.symm lam).symm
        _ = φ.symm (xlam ^ n) := by rw [hxlamn]
        _ = (φ.symm xlam) ^ n := map_pow φ.symm xlam n
        _ = (algebraMap F (QAlg F n mu) c' * xmu ^ j') ^ n := by rw [hφ'x]
        _ = algebraMap F (QAlg F n mu) (c' ^ n * mu ^ j') := by
            rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j' n, pow_mul, hxmun, ← map_pow, ← map_mul]
    have hC' : Polynomial.C lam = Polynomial.C (c' ^ n * mu ^ j') := by
      apply eq_of_mk_eq_of_natDegree_lt (n := n) (lam := mu)
      · rwa [← algebraMap_quot_C, ← algebraMap_quot_C]
      · rw [Polynomial.natDegree_C]; exact hn
      · rw [Polynomial.natDegree_C]; exact hn
    have hlam_eq : lam = c' ^ n * mu ^ j' := Polynomial.C_injective hC'
    obtain ⟨t, ht⟩ := hgen c hc
    obtain ⟨t', ht'⟩ := hgen c' hc'
    have hcu : Units.mk0 c hc = (Units.mk0 ξ hξ) ^ t := by
      apply Units.ext
      simp [Units.val_pow_eq_pow_val, ht]
    have hcu' : Units.mk0 c' hc' = (Units.mk0 ξ hξ) ^ t' := by
      apply Units.ext
      simp [Units.val_pow_eq_pow_val, ht']
    have hmu_mem : Units.mk0 mu hmu ∈ Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n} := by
      have hmu_u : Units.mk0 mu hmu = (Units.mk0 c hc) ^ n * (Units.mk0 lam hlam) ^ j := by
        apply Units.ext
        simp [Units.val_pow_eq_pow_val, Units.val_mk0, hmu_eq]
      have hpow : ((Units.mk0 ξ hξ) ^ t) ^ n = ((Units.mk0 ξ hξ) ^ n) ^ t := pow_right_comm _ t n
      rw [hmu_u, hcu, hpow]
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
    have hlam_mem : Units.mk0 lam hlam ∈ Subgroup.closure {Units.mk0 mu hmu, (Units.mk0 ξ hξ) ^ n} := by
      have hlam_u : Units.mk0 lam hlam = (Units.mk0 c' hc') ^ n * (Units.mk0 mu hmu) ^ j' := by
        apply Units.ext
        simp [Units.val_pow_eq_pow_val, Units.val_mk0, hlam_eq]
      have hpow' : ((Units.mk0 ξ hξ) ^ t') ^ n = ((Units.mk0 ξ hξ) ^ n) ^ t' := pow_right_comm _ t' n
      rw [hlam_u, hcu', hpow']
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hlam_mem
      · exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hmu_mem
      · exact Subgroup.subset_closure (by simp)


theorem solution : Audit.A3505.claim_13 := by
  intro F _ _ ξ hξ hgen p ℓ hp hℓp' hchar m t s u hm hcard hℓp hℓu hℓu1 lam hlam
  classical
  have hℓprime : ℓ.Prime := Fact.out
  have hpprime : p.Prime := Fact.out
  set N : ℕ := Fintype.card F - 1 with hN_def
  set e0 : ℕ := N / ℓ ^ u with he0_def
  set ζ : F := ξ ^ e0 with hζ_def
  have hζ0 : ζ ≠ 0 := pow_ne_zero _ hξ
  have hordξu : orderOf (Units.mk0 ξ hξ) = N := orderOf_mk0_of_generates hξ hgen
  have hn : 0 < ℓ ^ t * p ^ s := Nat.mul_pos (pow_pos hℓprime.pos _) (pow_pos hpprime.pos _)
  have hℓuN : ℓ ^ u ∣ N := hℓu
  have hN_eq : N = e0 * ℓ ^ u := by
    rw [he0_def]
    exact (Nat.div_mul_cancel hℓuN).symm
  have hNpm : N = p ^ m - 1 := by rw [hN_def, hcard]
  have hgcd_nN : Nat.gcd (ℓ ^ t * p ^ s) N = ℓ ^ (min t u) := by
    have hℓu' : ℓ ^ u ∣ p ^ m - 1 := by rwa [hNpm] at hℓu
    have hℓu1' : ¬ ℓ ^ (u + 1) ∣ p ^ m - 1 := by rwa [hNpm] at hℓu1
    have h := gcd_pow_mul_pow_eq (t := t) (s := s) hℓp hm hℓu' hℓu1'
    rw [hNpm]
    exact h
  have hnotℓe0 : ¬ ℓ ∣ e0 := by
    intro hd
    obtain ⟨c, hc⟩ := hd
    have h1 : ℓ ^ (u + 1) ∣ N := by
      rw [hN_eq, hc, pow_succ]
      exact ⟨c, by ring⟩
    exact hℓu1 h1
  have hnotpdvdN : ¬ p ∣ N := by
    intro hpd
    rw [hNpm] at hpd
    have h1 : p ∣ 1 := by
      have h2 := Nat.dvd_sub (dvd_pow_self p (by omega : m ≠ 0)) hpd
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p hpprime.pos
      rwa [show p ^ m - (p ^ m - 1) = 1 by omega] at h2
    have hp1 := Nat.dvd_one.mp h1
    have := hpprime.two_le
    omega
  have hnotpe0 : ¬ p ∣ e0 := fun hd => hnotpdvdN (dvd_trans hd ⟨ℓ ^ u, hN_eq⟩)
  have hcop_e0_n : Nat.Coprime e0 (ℓ ^ t * p ^ s) := by
    have h1 : Nat.Coprime e0 ℓ := (Nat.Prime.coprime_iff_not_dvd hℓprime).mpr hnotℓe0 |>.symm
    have h2 : Nat.Coprime e0 p := (Nat.Prime.coprime_iff_not_dvd hpprime).mpr hnotpe0 |>.symm
    exact (h1.pow_right t).mul_right (h2.pow_right s)
  have hgcd_μ : ∀ j, j ≤ min t u → Nat.gcd (e0 * ℓ ^ j) (ℓ ^ t * p ^ s) = ℓ ^ j := by
    intro j hj
    have h1 : Nat.gcd (e0 * ℓ ^ j) (ℓ ^ t * p ^ s) = Nat.gcd (ℓ ^ j) (ℓ ^ t * p ^ s) := by
      apply Nat.dvd_antisymm
      · apply Nat.dvd_gcd
        · have hcop_g : Nat.Coprime (Nat.gcd (e0 * ℓ ^ j) (ℓ ^ t * p ^ s)) e0 :=
            (hcop_e0_n.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm
          exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
        · exact Nat.gcd_dvd_right _ _
      · exact Nat.dvd_gcd (by rw [mul_comm e0]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) e0) (Nat.gcd_dvd_right _ _)
    rw [h1]
    exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
      (Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left
        (dvd_trans (pow_dvd_pow ℓ hj) (pow_dvd_pow ℓ (min_le_left t u))) _))
  obtain ⟨a, ha⟩ := hgen lam hlam
  have hlam_u : Units.mk0 lam hlam = (Units.mk0 ξ hξ) ^ a := by
    apply Units.ext
    simp [Units.val_pow_eq_pow_val, ha]
  have hmain : ∀ j, j ≤ min t u → (IsomN (ℓ ^ t * p ^ s) lam (ζ ^ (ℓ ^ j))
      ↔ Nat.gcd a (ℓ ^ min t u) = ℓ ^ j) := by
    intro j hj
    have hμj0 : ζ ^ (ℓ ^ j) ≠ 0 := pow_ne_zero _ hζ0
    have hμjξ : Units.mk0 (ζ ^ (ℓ ^ j)) hμj0 = (Units.mk0 ξ hξ) ^ (e0 * ℓ ^ j) := by
      apply Units.ext
      simp only [Units.val_mk0, Units.val_pow_eq_pow_val]
      rw [hζ_def, ← pow_mul]
    have hcl1 : Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)}
        = Subgroup.zpowers ((Units.mk0 ξ hξ) ^ ((Nat.gcd a (ℓ ^ t * p ^ s) : ℕ) : ℤ)) :=
      closure_mk0_pair_eq_zpowers hξ _ _ a hlam_u
    have hcl2 : Subgroup.closure {Units.mk0 (ζ ^ (ℓ ^ j)) hμj0, (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)}
        = Subgroup.zpowers ((Units.mk0 ξ hξ) ^ ((Nat.gcd (e0 * ℓ ^ j) (ℓ ^ t * p ^ s) : ℕ) : ℤ)) :=
      closure_mk0_pair_eq_zpowers hξ _ _ (e0 * ℓ ^ j) hμjξ
    have hiff : (Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)}
        = Subgroup.closure {Units.mk0 (ζ ^ (ℓ ^ j)) hμj0, (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)})
        ↔ Nat.gcd a (ℓ ^ min t u) = ℓ ^ j := by
      rw [hcl1, hcl2, Subgroup.zpowers_eq_zpowers_iff', Int.gcd_natCast_natCast,
        Int.gcd_natCast_natCast, hordξu]
      have h1 : Nat.gcd (Nat.gcd a (ℓ ^ t * p ^ s)) N = Nat.gcd a (ℓ ^ min t u) := by
        rw [Nat.gcd_assoc, hgcd_nN]
      have h2 : Nat.gcd (Nat.gcd (e0 * ℓ ^ j) (ℓ ^ t * p ^ s)) N = ℓ ^ j := by
        rw [hgcd_μ j hj]
        exact Nat.gcd_eq_left (dvd_trans (pow_dvd_pow ℓ (le_trans hj (min_le_right t u))) hℓuN)
      rw [h1, h2]
    have hiso_iff : IsomN (ℓ ^ t * p ^ s) lam (ζ ^ (ℓ ^ j))
        ↔ Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)}
          = Subgroup.closure {Units.mk0 (ζ ^ (ℓ ^ j)) hμj0, (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)} := by
      constructor
      · intro h
        exact solution_claim_4 F ξ hξ hgen (ℓ ^ t * p ^ s) hn lam (ζ ^ (ℓ ^ j)) hlam hμj0 h
      · intro h
        obtain ⟨k, a', hk0, hkcop, ha', heq, φ, hφ1, hφ2⟩ :=
          thm_ii_imp_iii' hξ hgen hn hlam hμj0 h
        exact IsomN.of_iii' hn hlam hμj0 hkcop a' ha' heq
    rw [hiso_iff, hiff]
  obtain ⟨j0, hj0_le, hj0_eq⟩ :=
    (Nat.dvd_prime_pow hℓprime).mp (Nat.gcd_dvd_right a (ℓ ^ min t u))
  refine ⟨j0, ⟨hj0_le, ?_⟩, ?_⟩
  · rw [hmain j0 hj0_le]
    exact hj0_eq
  · intro j hj
    rw [hmain j hj.1] at hj
    have hjeq : ℓ ^ j = ℓ ^ j0 := by rw [← hj.2, hj0_eq]
    exact Nat.pow_right_injective hℓprime.one_lt hjeq

end Sub.S3640
