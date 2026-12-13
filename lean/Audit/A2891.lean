import Mathlib

set_option autoImplicit false

namespace Audit.A2891

open scoped BigOperators TensorProduct

/-- Helper: det(1 - X * t | M) in L[X] for an L-linear endomorphism of a finite-dim L-space M. -/
noncomputable def detOneSubX (L M : Type*) [Field L] [AddCommGroup M] [Module L M]
    (f : M →ₗ[L] M) : Polynomial L :=
  LinearMap.det
    ((LinearMap.id : (Polynomial L ⊗[L] M) →ₗ[Polynomial L] (Polynomial L ⊗[L] M)) -
      (Polynomial.X : Polynomial L) • f.baseChange (Polynomial L))

/-- Helper: action of t ∈ T ⊗_{ℚ_p} L on M as an L-linear endomorphism, using L-compatibility. -/
noncomputable def tmulActionEnd (p : ℕ) [Fact (Nat.Prime p)] (T L M : Type*)
    [CommRing T] [Algebra (Padic p) T] [Field L] [Algebra (Padic p) L]
    [AddCommGroup M] [Module (TensorProduct (Padic p) T L) M] [Module L M]
    (hL : ∀ (c : L) (m : M), ((1 : T) ⊗ₜ[Padic p] c) • m = c • m)
    (t : TensorProduct (Padic p) T L) : M →ₗ[L] M where
  toFun m := t • m
  map_add' m₁ m₂ := smul_add t m₁ m₂
  map_smul' c m := by
    simp only [RingHom.id_apply]
    rw [← hL c m, ← hL c (t • m), smul_smul, smul_smul, mul_comm]

/-- Proposition 4.4.2. -/
def claim_1 : Prop :=
  ∀ (R M : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R]
    [IrreducibleSpace (PrimeSpectrum R)] [AddCommGroup M] [Module R M] [Module.Finite R M],
    let p1 : Prop := Module.annihilator R M = ⊥
    let p2 : Prop := Module.support R M = Set.univ
    let p3 : Prop := (Module.support R M).Nonempty ∧ IsOpen (Module.support R M)
    let p4 : Prop := Nontrivial (M →ₗ[R] R)
    let p5 : Prop := Nontrivial (TensorProduct R M (FractionRing R))
    (p1 ↔ p2) ∧ (p2 ↔ p3) ∧ (p3 ↔ p4) ∧ (p4 ↔ p5)

/-- Lemma 5.1.5. -/
def claim_2 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)],
  ∀ (T L M₁ M₂ : Type) [CommRing T] [Algebra (Padic p) T]
    [Field L] [Algebra (Padic p) L] [FiniteDimensional (Padic p) L]
    [AddCommGroup M₁] [Module (TensorProduct (Padic p) T L) M₁]
    [Module L M₁] [Module.Finite L M₁]
    [AddCommGroup M₂] [Module (TensorProduct (Padic p) T L) M₂]
    [Module L M₂] [Module.Finite L M₂]
    (hL₁ : ∀ (c : L) (m : M₁), ((1 : T) ⊗ₜ[Padic p] c) • m = c • m)
    (hL₂ : ∀ (c : L) (m : M₂), ((1 : T) ⊗ₜ[Padic p] c) • m = c • m),
    (∀ t : T,
      detOneSubX L M₁ (tmulActionEnd p T L M₁ hL₁ (t ⊗ₜ[Padic p] 1)) ∣
      detOneSubX L M₂ (tmulActionEnd p T L M₂ hL₂ (t ⊗ₜ[Padic p] 1))) →
    (∀ t : TensorProduct (Padic p) T L,
      detOneSubX L M₁ (tmulActionEnd p T L M₁ hL₁ t) ∣
      detOneSubX L M₂ (tmulActionEnd p T L M₂ hL₂ t))

-- ============================================================
-- Proof of claim_1 (Proposition 4.4.2)
-- ============================================================

private lemma isDomain_of_reduced_irreducible (R : Type*) [CommRing R] [IsReduced R]
    [IrreducibleSpace (PrimeSpectrum R)] : IsDomain R := by
  have hnt : Nontrivial R := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
    refine ⟨⟨1, 0, fun h10 => P.isPrime.ne_top ?_⟩⟩
    exact (Ideal.eq_top_iff_one P.asIdeal).mpr (h10 ▸ P.asIdeal.zero_mem)
  refine @NoZeroDivisors.to_isDomain R _ hnt ?_
  refine ⟨fun {a b} hab => ?_⟩
  have hunion : PrimeSpectrum.zeroLocus ({a} : Set R) ∪
      PrimeSpectrum.zeroLocus ({b} : Set R) = Set.univ := by
    ext P
    simp only [Set.mem_union, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      SetLike.mem_coe, Set.mem_univ, iff_true]
    have hmem : a * b ∈ P.asIdeal := by rw [hab]; exact P.asIdeal.zero_mem
    exact P.isPrime.mem_or_mem hmem
  have hclosed_a : IsClosed (PrimeSpectrum.zeroLocus ({a} : Set R)) :=
    PrimeSpectrum.isClosed_zeroLocus _
  have hclosed_b : IsClosed (PrimeSpectrum.zeroLocus ({b} : Set R)) :=
    PrimeSpectrum.isClosed_zeroLocus _
  have hsub : Set.univ ⊆ PrimeSpectrum.zeroLocus ({a} : Set R) ∨
      Set.univ ⊆ PrimeSpectrum.zeroLocus ({b} : Set R) := by
    by_contra hboth
    rw [not_or] at hboth
    obtain ⟨hna, hnb⟩ := hboth
    have hne_a : (Set.univ ∩ (PrimeSpectrum.zeroLocus ({a} : Set R))ᶜ).Nonempty := by
      rw [Set.not_subset] at hna
      obtain ⟨P, _, hPa⟩ := hna
      exact ⟨P, trivial, hPa⟩
    have hne_b : (Set.univ ∩ (PrimeSpectrum.zeroLocus ({b} : Set R))ᶜ).Nonempty := by
      rw [Set.not_subset] at hnb
      obtain ⟨P, _, hPb⟩ := hnb
      exact ⟨P, trivial, hPb⟩
    have hinter := PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum R)
      _ _ hclosed_a.isOpen_compl hclosed_b.isOpen_compl hne_a hne_b
    obtain ⟨P, _, hPa, hPb⟩ := hinter
    have hP_in : P ∈ PrimeSpectrum.zeroLocus ({a} : Set R) ∪
        PrimeSpectrum.zeroLocus ({b} : Set R) := by
      rw [hunion]; trivial
    rcases hP_in with ha | hb
    · exact hPa ha
    · exact hPb hb
  have heq_zero : ∀ x : R, Set.univ ⊆ PrimeSpectrum.zeroLocus ({x} : Set R) → x = 0 := by
    intro x hx
    have hnil : x ∈ nilradical R := by
      rw [nilradical_eq_sInf]
      refine Ideal.mem_sInf.mpr ?_
      intro I hI
      have hmem := hx (Set.mem_univ (⟨I, hI⟩ : PrimeSpectrum R))
      simpa [PrimeSpectrum.mem_zeroLocus] using hmem
    exact IsReduced.eq_zero x hnil
  rcases hsub with ha | hb
  · exact Or.inl (heq_zero a ha)
  · exact Or.inr (heq_zero b hb)

theorem prove_claim_1 : claim_1 := by
  intro R M _ _ _ _ _ _ _
  have hdom : IsDomain R := isDomain_of_reduced_irreducible R
  have : IsDomain R := hdom
  let K := FractionRing R
  have hsupp_eq : Module.support R M = PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) :=
    Module.support_eq_zeroLocus
  have h12 : Module.annihilator R M = ⊥ ↔ Module.support R M = Set.univ := by
    rw [hsupp_eq]
    constructor
    · intro h
      rw [h]
      ext P
      simp
    · intro h
      have hbot_prime : (⊥ : Ideal R).IsPrime := by
        refine ⟨by simp, fun {x y} hxy => ?_⟩
        rw [Ideal.mem_bot] at hxy ⊢
        exact mul_eq_zero.mp hxy
      have hbot : (⟨⊥, hbot_prime⟩ : PrimeSpectrum R) ∈
          PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) := by
        rw [h]; trivial
      rw [PrimeSpectrum.mem_zeroLocus] at hbot
      exact le_bot_iff.mp hbot
  have h23 : Module.support R M = Set.univ ↔
      (Module.support R M).Nonempty ∧ IsOpen (Module.support R M) := by
    constructor
    · intro h
      rw [h]
      exact ⟨Set.univ_nonempty, isOpen_univ⟩
    · rintro ⟨hne, hopen⟩
      have hclosed : IsClosed (Module.support R M) := by
        rw [hsupp_eq]; exact PrimeSpectrum.isClosed_zeroLocus _
      exact IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have h15 : Module.annihilator R M = ⊥ ↔ Nontrivial (TensorProduct R M K) := by
    constructor
    · intro hann
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      obtain ⟨S, hS⟩ := (inferInstance : Module.Finite R M)
      have hsub_loc : Subsingleton (LocalizedModule (nonZeroDivisors R) M) := by
        let eL : K ≃ₐ[R] Localization (nonZeroDivisors R) :=
          IsLocalization.algEquiv (nonZeroDivisors R) K (Localization (nonZeroDivisors R))
        let e1 : TensorProduct R M K ≃ₗ[R] TensorProduct R (Localization (nonZeroDivisors R)) M :=
          (TensorProduct.comm R M K).trans (LinearEquiv.rTensor M eL.toLinearEquiv)
        let e2 : TensorProduct R (Localization (nonZeroDivisors R)) M ≃ₗ[R]
            LocalizedModule (nonZeroDivisors R) M :=
          ((LocalizedModule.equivTensorProduct (nonZeroDivisors R) M).symm).restrictScalars R
        exact (e1.trans e2).toEquiv.symm.subsingleton
      have hkill : ∀ m ∈ S, ∃ s : nonZeroDivisors R, (s : R) • m = 0 := by
        intro m _
        have hmk : LocalizedModule.mk m 1 = (0 : LocalizedModule (nonZeroDivisors R) M) :=
          @Subsingleton.elim _ hsub_loc _ _
        rw [← LocalizedModule.zero_mk (1 : nonZeroDivisors R), LocalizedModule.mk_eq] at hmk
        obtain ⟨u, hu⟩ := hmk
        simp only [one_smul, smul_zero] at hu
        exact ⟨u, hu⟩
      choose f hf using hkill
      let s : nonZeroDivisors R := ∏ m ∈ S.attach, f m.1 m.2
      have hs_ne : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
      have hs_ann : (s : R) ∈ Module.annihilator R M := by
        rw [Module.mem_annihilator]
        intro x
        have hx_mem : x ∈ Submodule.span R (S : Set M) := by rw [hS]; trivial
        refine Submodule.span_induction (p := fun y _ => (s : R) • y = 0) ?_ ?_ ?_ ?_ hx_mem
        · intro m hm
          have hmem : (⟨m, hm⟩ : {y // y ∈ S}) ∈ S.attach := Finset.mem_attach S ⟨m, hm⟩
          have hdvd : (f m hm : R) ∣ (s : R) := by
            have h1 : f m hm ∣ s := Finset.dvd_prod_of_mem (fun y : {y // y ∈ S} => f y.1 y.2) hmem
            obtain ⟨t, ht⟩ := h1
            exact ⟨(t : R), by rw [ht]; rfl⟩
          obtain ⟨r, hr⟩ := hdvd
          rw [hr, mul_comm, mul_smul, hf m hm, smul_zero]
        · simp
        · intro y z _ _ hy hz; rw [smul_add, hy, hz, add_zero]
        · intro r y _ hy; rw [smul_comm, hy, smul_zero]
      rw [hann, Submodule.mem_bot] at hs_ann
      exact hs_ne hs_ann
    · intro hnt
      by_contra hne
      obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hsub : Subsingleton (TensorProduct R M K) := by
        refine ⟨fun x y => ?_⟩
        have hzero : ∀ z : TensorProduct R M K, z = 0 := by
          intro z
          refine TensorProduct.inductionOn (motive := fun w => w = 0) z ?_ ?_
          · intro m k
            have hrK : algebraMap R K r ≠ 0 :=
              (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr_ne
            have hinv : algebraMap R K r * (algebraMap R K r)⁻¹ = 1 := mul_inv_cancel₀ hrK
            have hk : k = r • ((algebraMap R K r)⁻¹ * k) := by
              rw [Algebra.smul_def, ← mul_assoc, hinv, one_mul]
            rw [hk, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              Module.mem_annihilator.mp hr_mem m, TensorProduct.zero_tmul]
          · intro u v hu hv; rw [hu, hv, add_zero]
        rw [hzero x, hzero y]
      exact not_nontrivial_iff_subsingleton.mpr hsub hnt
  have h45 : Nontrivial (M →ₗ[R] R) ↔ Nontrivial (TensorProduct R M K) := by
    constructor
    · intro hnt
      obtain ⟨φ, hφ_ne⟩ := exists_ne (0 : M →ₗ[R] R)
      have hm_ex : ∃ m : M, φ m ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hφ_ne (LinearMap.ext hall)
      obtain ⟨m, hm⟩ := hm_ex
      let bil : M →ₗ[R] K →ₗ[R] K :=
        { toFun := fun x =>
            { toFun := fun k => algebraMap R K (φ x) * k
              map_add' := fun k₁ k₂ => mul_add _ _ _
              map_smul' := fun r k => by
                simp only [RingHom.id_apply, Algebra.smul_def]; ring }
          map_add' := fun x y => by ext k; simp [map_add, add_mul]
          map_smul' := fun r x => by
            ext k
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, map_mul,
              LinearMap.smul_apply, RingHom.id_apply]
            rw [Algebra.smul_def]
            ring }
      let ψ : TensorProduct R M K →ₗ[R] K := TensorProduct.lift bil
      have hψm : ψ (m ⊗ₜ[R] (1 : K)) ≠ 0 := by
        simp only [ψ, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
        exact (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hm
      exact ⟨⟨m ⊗ₜ[R] 1, 0, fun heq => hψm (by rw [heq, map_zero])⟩⟩
    · intro hnt
      have hnt_KM : Nontrivial (TensorProduct R K M) :=
        @Equiv.nontrivial _ _ (TensorProduct.comm R M K).symm.toEquiv hnt
      obtain ⟨z, hz_ne⟩ := @exists_ne _ hnt_KM (0 : TensorProduct R K M)
      let bKM := Module.Basis.ofVectorSpace K (TensorProduct R K M)
      have hrepr_ne : bKM.repr z ≠ 0 := by
        intro h0
        apply hz_ne
        exact bKM.repr.injective (by rw [h0, map_zero])
      have hi_ex : ∃ i, bKM.repr z i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hrepr_ne (Finsupp.ext hall)
      obtain ⟨idx, hidx⟩ := hi_ex
      let ψK : TensorProduct R K M →ₗ[K] K := bKM.coord idx
      have hψK : ψK z ≠ 0 := hidx
      have hm₀_ex : ∃ m₀ : M, ψK ((1 : K) ⊗ₜ[R] m₀) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hψK
        refine TensorProduct.inductionOn (motive := fun w => ψK w = 0) z ?_ ?_
        · intro k m
          have hk : k ⊗ₜ[R] m = k • ((1 : K) ⊗ₜ[R] m) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hk, map_smul, hall m, smul_zero]
        · intro u v hu hv; rw [map_add, hu, hv, add_zero]
      obtain ⟨m₀, hm₀⟩ := hm₀_ex
      obtain ⟨S, hS⟩ := (inferInstance : Module.Finite R M)
      have hrep : ∀ m ∈ S, ∃ (a : R) (s : nonZeroDivisors R),
          algebraMap R K (s : R) * ψK ((1 : K) ⊗ₜ[R] m) = algebraMap R K a := by
        intro m _
        obtain ⟨⟨a, s⟩, hEq⟩ := IsLocalization.surj (nonZeroDivisors R) (ψK ((1 : K) ⊗ₜ[R] m))
        exact ⟨a, s, by rw [mul_comm]; exact hEq⟩
      choose a_of s_of hrep_eq using hrep
      let sProd : nonZeroDivisors R := ∏ m ∈ S.attach, s_of m.1 m.2
      have hscale_in : ∀ m : M, ∃ r : R,
          algebraMap R K r = algebraMap R K (sProd : R) * ψK ((1 : K) ⊗ₜ[R] m) := by
        intro m
        have hm_span : m ∈ Submodule.span R (S : Set M) := by rw [hS]; trivial
        refine Submodule.span_induction
          (p := fun y _ => ∃ r : R, algebraMap R K r = algebraMap R K (sProd : R) * ψK ((1 : K) ⊗ₜ[R] y))
          ?_ ?_ ?_ ?_ hm_span
        · intro g hg
          have hmem : (⟨g, hg⟩ : {y // y ∈ S}) ∈ S.attach := Finset.mem_attach S ⟨g, hg⟩
          obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun y : {y // y ∈ S} => s_of y.1 y.2) hmem
          refine ⟨(t : R) * a_of g hg, ?_⟩
          have hs_eq : (sProd : R) = (s_of g hg : R) * (t : R) := by
            change ((∏ i ∈ S.attach, s_of i.1 i.2 : nonZeroDivisors R) : R) = _
            rw [ht]; rfl
          rw [hs_eq, map_mul, map_mul, mul_comm (algebraMap R K (s_of g hg : R)), mul_assoc,
            hrep_eq g hg]
        · exact ⟨0, by simp⟩
        · rintro y z _ _ ⟨ry, hry⟩ ⟨rz, hrz⟩
          exact ⟨ry + rz, by rw [map_add, hry, hrz, TensorProduct.tmul_add, map_add, mul_add]⟩
        · rintro c y _ ⟨ry, hry⟩
          refine ⟨c * ry, ?_⟩
          have hsmul : (1 : K) ⊗ₜ[R] (c • y) = (algebraMap R K c) • ((1 : K) ⊗ₜ[R] y) := by
            rw [TensorProduct.tmul_smul, ← algebraMap_smul K c ((1 : K) ⊗ₜ[R] y)]
          rw [map_mul, hry, hsmul, map_smul, smul_eq_mul]
          ring
      choose φ_fun hφ_fun using hscale_in
      have hinj := IsFractionRing.injective R K
      let φ : M →ₗ[R] R :=
        { toFun := φ_fun
          map_add' := fun x y => by
            apply hinj
            rw [map_add, hφ_fun, hφ_fun, hφ_fun, TensorProduct.tmul_add, map_add, mul_add]
          map_smul' := fun c x => by
            apply hinj
            have hsmul : (1 : K) ⊗ₜ[R] (c • x) = (algebraMap R K c) • ((1 : K) ⊗ₜ[R] x) := by
              rw [TensorProduct.tmul_smul, ← algebraMap_smul K c ((1 : K) ⊗ₜ[R] x)]
            rw [RingHom.id_apply, smul_eq_mul, map_mul, hφ_fun, hφ_fun, hsmul, map_smul, smul_eq_mul]
            ring }
      have hφ_ne : φ ≠ 0 := by
        intro h0
        have hm0_zero : φ m₀ = 0 := by rw [h0]; rfl
        have hEq := hφ_fun m₀
        change algebraMap R K (φ m₀) = _ at hEq
        rw [hm0_zero, map_zero] at hEq
        have hs_ne : algebraMap R K (sProd : R) ≠ 0 :=
          (map_ne_zero_iff (algebraMap R K) hinj).mpr (nonZeroDivisors.ne_zero sProd.2)
        exact mul_ne_zero hs_ne hm₀ hEq.symm
      exact ⟨⟨φ, 0, hφ_ne⟩⟩
  refine ⟨h12, h23, ?_, h45⟩
  exact (h23.symm.trans h12.symm).trans (h15.trans h45.symm)

-- ============================================================
-- Proof of claim_2 (Lemma 5.1.5)
-- ============================================================

private lemma mvPoly_eq_zero_of_eval_infinite {L : Type*} [Field L] {S : Set L} (hS : S.Infinite) :
    ∀ (n : ℕ) (f : MvPolynomial (Fin n) L),
      (∀ v : Fin n → L, (∀ i, v i ∈ S) → MvPolynomial.eval v f = 0) → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have h0 := hf Fin.elim0 (fun i => Fin.elim0 i)
    have hC : ∀ g : MvPolynomial (Fin 0) L, g = MvPolynomial.C (MvPolynomial.eval Fin.elim0 g) := by
      intro g
      refine MvPolynomial.induction_on (motive := fun g =>
        g = MvPolynomial.C (MvPolynomial.eval Fin.elim0 g)) g ?_ ?_ ?_
      · intro a; simp
      · intro p q hp hq; rw [map_add, map_add, ← hp, ← hq]
      · intro _ i; exact Fin.elim0 i
    rw [hC f, h0, map_zero]
  | succ k ih =>
    intro f hf
    let e := MvPolynomial.finSuccEquiv L k
    apply e.injective
    rw [map_zero]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro d
    change (e f).coeff d = (0 : Polynomial (MvPolynomial (Fin k) L)).coeff d
    rw [Polynomial.coeff_zero]
    apply ih
    intro v hv
    let p : Polynomial L := Polynomial.map (MvPolynomial.eval v) (e f)
    have hp_zero : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot p
      refine hS.mono ?_
      intro x hx
      change Polynomial.IsRoot p x
      simp only [Polynomial.IsRoot, p]
      rw [← MvPolynomial.eval_eq_eval_mv_eval' v x f]
      apply hf (Fin.cons x v)
      intro i
      refine Fin.cases hx hv i
    have hcoeff : MvPolynomial.eval v ((e f).coeff d) = p.coeff d := by
      simp [p, Polynomial.coeff_map]
    rw [hcoeff, hp_zero, Polynomial.coeff_zero]

private lemma detOneSubX_eq_matrix {L M : Type*} [Field L] [AddCommGroup M] [Module L M]
    [Module.Finite L M] (f : M →ₗ[L] M) :
    let d := Module.finrank L M
    let b := Module.finBasis L M
    detOneSubX L M f =
      ((1 : Matrix (Fin d) (Fin d) (Polynomial L)) -
        (Polynomial.X : Polynomial L) •
          (LinearMap.toMatrix b b f).map (Polynomial.C : L →+* Polynomial L)).det := by
  intro d b
  unfold detOneSubX
  let bP := b.baseChange (Polynomial L)
  rw [← LinearMap.det_toMatrix bP]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.baseChange_tmul, map_sub, map_smul, Finsupp.coe_sub,
    Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, bP, Module.Basis.baseChange_apply,
    Module.Basis.baseChange_repr_tmul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.Basis.repr_self, Finsupp.single_eq_same, map_one,
      Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]
  · simp only [hij, ↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply,
      Ne.symm hij, map_zero, Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]

private lemma matrix_det_natDegree_le {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) (Polynomial R))
    (hdeg : ∀ i j, (M i j).natDegree ≤ 1) :
    M.det.natDegree ≤ d := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have h1 : (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).natDegree ≤
      (∏ i : Fin d, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine h1.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin d, (M (σ i) i).natDegree
      ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum (fun i _ => hdeg (σ i) i)
    _ = d := by simp

private lemma exists_fin_sum_tmul {K A B : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (t : TensorProduct K A B) :
    ∃ (n : ℕ) (ts : Fin n → A) (as : Fin n → B), t = ∑ i : Fin n, ts i ⊗ₜ[K] as i := by
  refine TensorProduct.inductionOn (motive := fun w =>
    ∃ (n : ℕ) (ts : Fin n → A) (as : Fin n → B), w = ∑ i : Fin n, ts i ⊗ₜ[K] as i) t ?_ ?_
  · intro a b
    exact ⟨1, fun _ => a, fun _ => b, by simp⟩
  · rintro x y ⟨n₁, ts₁, as₁, rfl⟩ ⟨n₂, ts₂, as₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append ts₁ ts₂, Fin.append as₁ as₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; simp [Fin.append_left]
    · apply Finset.sum_congr rfl; intro i _; simp [Fin.append_right]

theorem prove_claim_2 : claim_2 := by
  intro p _ T L M₁ M₂ _ _ _ _ _ _ _ _ _ _ _ _ _ hL₁ hL₂ hdiv t
  obtain ⟨n, ts, as, rfl⟩ := exists_fin_sum_tmul t
  let d₁ := Module.finrank L M₁
  let d₂ := Module.finrank L M₂
  let b₁ := Module.finBasis L M₁
  let b₂ := Module.finBasis L M₂
  let A₁ : Fin n → Matrix (Fin d₁) (Fin d₁) L := fun k =>
    LinearMap.toMatrix b₁ b₁ (tmulActionEnd p T L M₁ hL₁ (ts k ⊗ₜ[Padic p] 1))
  let A₂ : Fin n → Matrix (Fin d₂) (Fin d₂) L := fun k =>
    LinearMap.toMatrix b₂ b₂ (tmulActionEnd p T L M₂ hL₂ (ts k ⊗ₜ[Padic p] 1))
  let R := MvPolynomial (Fin n) L
  let M₁_poly : Matrix (Fin d₁) (Fin d₁) (Polynomial R) :=
    1 - (Polynomial.X : Polynomial R) • ∑ k : Fin n,
      (Polynomial.C (MvPolynomial.X (R := L) k) : Polynomial R) •
        (A₁ k).map ((Polynomial.C : R →+* Polynomial R).comp (MvPolynomial.C : L →+* R))
  let M₂_poly : Matrix (Fin d₂) (Fin d₂) (Polynomial R) :=
    1 - (Polynomial.X : Polynomial R) • ∑ k : Fin n,
      (Polynomial.C (MvPolynomial.X (R := L) k) : Polynomial R) •
        (A₂ k).map ((Polynomial.C : R →+* Polynomial R).comp (MvPolynomial.C : L →+* R))
  let P₁ : Polynomial R := M₁_poly.det
  let P₂ : Polynomial R := M₂_poly.det
  have heval_det₁ : ∀ v : Fin n → L,
      Polynomial.map (MvPolynomial.eval v) P₁ =
      detOneSubX L M₁ (tmulActionEnd p T L M₁ hL₁ (∑ k : Fin n, ts k ⊗ₜ[Padic p] v k)) := by
    intro v
    rw [detOneSubX_eq_matrix]
    change (Polynomial.mapRingHom (MvPolynomial.eval v)) M₁_poly.det = _
    rw [RingHom.map_det (Polynomial.mapRingHom (MvPolynomial.eval v)) M₁_poly]
    congr 1
    apply Matrix.ext
    intro i j
    have hlin : LinearMap.toMatrix b₁ b₁
        (tmulActionEnd p T L M₁ hL₁ (∑ k : Fin n, ts k ⊗ₜ[Padic p] v k)) =
        ∑ k : Fin n, v k • A₁ k := by
      have hmap_sum : tmulActionEnd p T L M₁ hL₁ (∑ k : Fin n, ts k ⊗ₜ[Padic p] v k) =
          ∑ k : Fin n, v k • tmulActionEnd p T L M₁ hL₁ (ts k ⊗ₜ[Padic p] 1) := by
        ext m
        simp only [tmulActionEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
          LinearMap.smul_apply, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro k _
        have htmul : ts k ⊗ₜ[Padic p] v k =
            ((1 : T) ⊗ₜ[Padic p] v k) * (ts k ⊗ₜ[Padic p] (1 : L)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [htmul, mul_smul, hL₁]
      rw [hmap_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
    rw [hlin]
    simp only [M₁_poly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_sub, map_mul,
      map_sum, RingHom.comp_apply]
    by_cases hij : i = j <;> (
      simp [hij, Polynomial.coe_mapRingHom]
      apply Finset.sum_congr rfl
      intro x _
      rw [MvPolynomial.eval_C])
  have heval_det₂ : ∀ v : Fin n → L,
      Polynomial.map (MvPolynomial.eval v) P₂ =
      detOneSubX L M₂ (tmulActionEnd p T L M₂ hL₂ (∑ k : Fin n, ts k ⊗ₜ[Padic p] v k)) := by
    intro v
    rw [detOneSubX_eq_matrix]
    change (Polynomial.mapRingHom (MvPolynomial.eval v)) M₂_poly.det = _
    rw [RingHom.map_det (Polynomial.mapRingHom (MvPolynomial.eval v)) M₂_poly]
    congr 1
    apply Matrix.ext
    intro i j
    have hlin : LinearMap.toMatrix b₂ b₂
        (tmulActionEnd p T L M₂ hL₂ (∑ k : Fin n, ts k ⊗ₜ[Padic p] v k)) =
        ∑ k : Fin n, v k • A₂ k := by
      have hmap_sum : tmulActionEnd p T L M₂ hL₂ (∑ k : Fin n, ts k ⊗ₜ[Padic p] v k) =
          ∑ k : Fin n, v k • tmulActionEnd p T L M₂ hL₂ (ts k ⊗ₜ[Padic p] 1) := by
        ext m
        simp only [tmulActionEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
          LinearMap.smul_apply, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro k _
        have htmul : ts k ⊗ₜ[Padic p] v k =
            ((1 : T) ⊗ₜ[Padic p] v k) * (ts k ⊗ₜ[Padic p] (1 : L)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [htmul, mul_smul, hL₂]
      rw [hmap_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
    rw [hlin]
    simp only [M₂_poly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_sub, map_mul,
      map_sum, RingHom.comp_apply]
    by_cases hij : i = j <;> (
      simp [hij, Polynomial.coe_mapRingHom]
      apply Finset.sum_congr rfl
      intro x _
      rw [MvPolynomial.eval_C])
  have hP₁_const : P₁.coeff 0 = 1 := by
    have h0 : Polynomial.eval 0 P₁ = 1 := by
      change (Polynomial.evalRingHom (0 : R)) M₁_poly.det = 1
      rw [RingHom.map_det (Polynomial.evalRingHom (0 : R)) M₁_poly]
      have hmat : (Polynomial.evalRingHom (0 : R)).mapMatrix M₁_poly = 1 := by
        apply Matrix.ext
        intro i j
        by_cases hij : i = j <;> simp [M₁_poly, Matrix.one_apply, hij]
      rw [hmat, Matrix.det_one]
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  have hP₂_deg : P₂.natDegree ≤ d₂ := by
    apply matrix_det_natDegree_le M₂_poly
    intro i j
    simp only [M₂_poly, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Matrix.map_apply, RingHom.comp_apply]
    have hsum_deg : (∑ k : Fin n, Polynomial.C (MvPolynomial.X k) *
        Polynomial.C (MvPolynomial.C (A₂ k i j))).natDegree ≤ 0 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      rw [← Polynomial.C_mul, Polynomial.natDegree_C]
    have hmul_deg : (Polynomial.X * ∑ k : Fin n, Polynomial.C (MvPolynomial.X k) *
        Polynomial.C (MvPolynomial.C (A₂ k i j))).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_mul_le).trans (by simp [hsum_deg])
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [max_le_iff]
    constructor
    · split_ifs <;> simp
    · exact hmul_deg
  have hP₁_unit : IsUnit (P₁ : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff (P₁ : PowerSeries R) = 1 := by
      simpa [Polynomial.constantCoeff_coe] using hP₁_const
    rw [hcc]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hP₁_unit
  let Q : PowerSeries R := (P₂ : PowerSeries R) * (↑u⁻¹ : PowerSeries R)
  have hQP : Q * (P₁ : PowerSeries R) = (P₂ : PowerSeries R) := by
    simp only [Q, ← hu, mul_assoc, Units.inv_mul, mul_one]
  let S : Set L := Set.range (algebraMap (Padic p) L)
  have hS_inf : S.Infinite := by
    have hinj := (algebraMap (Padic p) L).injective
    exact Set.infinite_range_of_injective hinj
  have hQ_vanish : ∀ j : ℕ, d₂ < j → PowerSeries.coeff j Q = 0 := by
    intro j hj
    apply mvPoly_eq_zero_of_eval_infinite hS_inf n (PowerSeries.coeff j Q)
    intro v hv
    choose bs hbs using hv
    let t_b : T := ∑ k : Fin n, bs k • ts k
    have htmul_eq : ∑ k : Fin n, ts k ⊗ₜ[Padic p] v k = t_b ⊗ₜ[Padic p] (1 : L) := by
      simp only [t_b, TensorProduct.sum_tmul]
      apply Finset.sum_congr rfl
      intro k _
      rw [← hbs k, ← mul_one (algebraMap (Padic p) L (bs k)), ← Algebra.smul_def,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have hdiv_b : Polynomial.map (MvPolynomial.eval v) P₁ ∣
        Polynomial.map (MvPolynomial.eval v) P₂ := by
      rw [heval_det₁ v, heval_det₂ v, htmul_eq]
      exact hdiv t_b
    obtain ⟨H, hH⟩ := hdiv_b
    have hD₁_const : (Polynomial.map (MvPolynomial.eval v) P₁).coeff 0 = 1 := by
      rw [Polynomial.coeff_map, hP₁_const, map_one]
    have hD₁_ne : Polynomial.map (MvPolynomial.eval v) P₁ ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial L => q.coeff 0) h0
      rw [hD₁_const, Polynomial.coeff_zero] at this
      exact one_ne_zero this
    have hH_deg : H.natDegree ≤ d₂ := by
      by_cases hH0 : H = 0
      · simp [hH0]
      · have hdeg_eq := Polynomial.natDegree_mul hD₁_ne hH0
        have hD₂_deg : (Polynomial.map (MvPolynomial.eval v) P₂).natDegree ≤ d₂ :=
          Polynomial.natDegree_map_le.trans hP₂_deg
        rw [← hH] at hdeg_eq
        omega
    have hmap_eq : PowerSeries.map (MvPolynomial.eval v) Q *
        (Polynomial.map (MvPolynomial.eval v) P₁ : PowerSeries L) =
        (H : PowerSeries L) * (Polynomial.map (MvPolynomial.eval v) P₁ : PowerSeries L) := by
      have h1 := congrArg (PowerSeries.map (MvPolynomial.eval v)) hQP
      rw [map_mul] at h1
      have hcoe : ∀ f : Polynomial R,
          PowerSeries.map (MvPolynomial.eval v) (f : PowerSeries R) =
          (Polynomial.map (MvPolynomial.eval v) f : PowerSeries L) := by
        intro f; ext r; simp [PowerSeries.coeff_map]
      rw [hcoe P₁, hcoe P₂] at h1
      rw [h1, hH, Polynomial.coe_mul, mul_comm]
    have hD₁_unit : IsUnit (Polynomial.map (MvPolynomial.eval v) P₁ : PowerSeries L) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcc : PowerSeries.constantCoeff (Polynomial.map (MvPolynomial.eval v) P₁ : PowerSeries L) = 1 := by
        rw [Polynomial.constantCoeff_coe]
        exact hD₁_const
      rw [hcc]
      exact isUnit_one
    have hQ_eq_H : PowerSeries.map (MvPolynomial.eval v) Q = (H : PowerSeries L) :=
      hD₁_unit.mul_right_cancel hmap_eq
    have hcj := congrArg (PowerSeries.coeff j) hQ_eq_H
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe] at hcj
    rw [hcj]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hH_deg hj)
  let Q_poly : Polynomial R :=
    ∑ j ∈ Finset.range (d₂ + 1), Polynomial.monomial j (PowerSeries.coeff j Q)
  have hQ_coe : (Q_poly : PowerSeries R) = Q := by
    apply PowerSeries.ext
    intro j
    rw [Polynomial.coeff_coe]
    change (Polynomial.lcoeff R j) Q_poly = PowerSeries.coeff j Q
    simp only [Q_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    by_cases hj : j < d₂ + 1
    · rw [Finset.sum_ite_eq' (Finset.range (d₂ + 1)) j]
      simp [hj]
    · rw [Finset.sum_ite_eq' (Finset.range (d₂ + 1)) j]
      simp only [Finset.mem_range, hj, ↓reduceIte]
      exact (hQ_vanish j (by omega)).symm
  have hpoly_eq : Q_poly * P₁ = P₂ := by
    apply Polynomial.coe_injective (R := R)
    rw [Polynomial.coe_mul, hQ_coe, hQP]
  have hfinal := congrArg (Polynomial.map (MvPolynomial.eval as)) hpoly_eq
  rw [Polynomial.map_mul, heval_det₁ as, heval_det₂ as, mul_comm] at hfinal
  exact ⟨Polynomial.map (MvPolynomial.eval as) Q_poly, hfinal.symm⟩

end Audit.A2891
