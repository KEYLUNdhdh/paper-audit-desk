import Mathlib
import Audit.A3537
import Audit.A3537s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3537s1

private lemma hamW_eq_hammingWeightQ1 {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (c : F)
    (x : Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C c}) :
    Audit.A3537.hamW n c x = Audit.A3537s1.hammingWeightQ1 n c x := by
  unfold Audit.A3537.hamW Audit.A3537.repOf Audit.A3537.modPoly Audit.A3537s1.hammingWeightQ1
  have hmonic : (Polynomial.X ^ n - Polynomial.C c).Monic :=
    Polynomial.monic_X_pow_sub_C c (ne_of_gt hn)
  set p1 := Classical.choose (Ideal.Quotient.mk_surjective
    (I := Ideal.span {Polynomial.X ^ n - Polynomial.C c}) x)
  set p2 := (Quotient.out x : Polynomial F)
  have h1 : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C c}) p1 = x :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective
      (I := Ideal.span {Polynomial.X ^ n - Polynomial.C c}) x)
  have h2 : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C c}) p2 = x :=
    Quotient.out_eq x
  have hsub : p1 - p2 ∈ Ideal.span {Polynomial.X ^ n - Polynomial.C c} := by
    rw [← Ideal.Quotient.eq, h1, h2]
  rw [Ideal.mem_span_singleton] at hsub
  rw [Polynomial.modByMonic_eq_of_dvd_sub hmonic hsub]

private lemma isomN_iff_nIsometric1 {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (lam mu : Fˣ) :
    Audit.A3537.IsomN n (lam : F) (mu : F) ↔ Audit.A3537s1.nIsometric1 n lam mu := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun x y => ?_⟩
    rw [← hamW_eq_hammingWeightQ1 hn, ← hamW_eq_hammingWeightQ1 hn]
    exact hφ x y
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun x y => ?_⟩
    rw [hamW_eq_hammingWeightQ1 hn, hamW_eq_hammingWeightQ1 hn]
    exact hφ x y

private lemma substMap1_eq {F : Type} [Field F] {n : ℕ} {a lam mu : F} {k : ℕ}
    (ha : a ^ n * lam = mu ^ k) (p : Polynomial F) :
    Audit.A3537s1.substMap1 n a (mu ^ k) lam (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X)) := by
  unfold Audit.A3537s1.substMap1
  set q := (Quotient.out (Ideal.Quotient.mk
    (Ideal.span {Polynomial.X ^ n - Polynomial.C (mu ^ k)}) p) : Polynomial F)
  have hq : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C (mu ^ k)}) q =
      Ideal.Quotient.mk _ p := Quotient.out_eq _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  rcases hq with ⟨r, hr⟩
  have hcomp : q.comp (Polynomial.C a * Polynomial.X) -
      p.comp (Polynomial.C a * Polynomial.X) =
      (q - p).comp (Polynomial.C a * Polynomial.X) := by
    rw [Polynomial.sub_comp]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [hcomp, hr, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_pow_comp,
    Polynomial.C_comp, mul_pow, ← Polynomial.C_pow, ← ha]
  have hfac : Polynomial.C (a ^ n) * Polynomial.X ^ n - Polynomial.C (a ^ n * lam) =
      Polynomial.C (a ^ n) * (Polynomial.X ^ n - Polynomial.C lam) := by
    rw [mul_sub, Polynomial.C_mul]
  rw [hfac]
  exact ⟨Polynomial.C (a ^ n) * r.comp (Polynomial.C a * Polynomial.X), by ring⟩

private lemma isIsometryMap1_iff_algEquiv {F : Type} [Field F] {n : ℕ} (hn : 0 < n)
    {a lam mu : F} {k : ℕ} (ha : a ^ n * lam = mu ^ k) :
    Audit.A3537s1.isIsometryMap1 n (mu ^ k) lam (Audit.A3537s1.substMap1 n a (mu ^ k) lam) ↔
      ∃ φ : Audit.A3537.QAlg F n (mu ^ k) ≃ₐ[F] Audit.A3537.QAlg F n lam,
        (∀ p, φ (Ideal.Quotient.mk _ p) =
          Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X))) ∧
        ∀ x y, Audit.A3537.hamW n lam (φ x - φ y) = Audit.A3537.hamW n (mu ^ k) (x - y) := by
  constructor
  · rintro ⟨hadd, hmul, halg, hbij, hham⟩
    let f : Audit.A3537.QAlg F n (mu ^ k) →ₐ[F] Audit.A3537.QAlg F n lam :=
      { toFun := Audit.A3537s1.substMap1 n a (mu ^ k) lam
        map_one' := by
          have h1 : (1 : Audit.A3537.QAlg F n (mu ^ k)) = algebraMap F _ 1 := by
            rw [map_one]
          rw [h1, halg 1, map_one]
        map_mul' := hmul
        map_zero' := by
          have h0 : (0 : Audit.A3537.QAlg F n (mu ^ k)) = algebraMap F _ 0 := by
            rw [map_zero]
          rw [h0, halg 0, map_zero]
        map_add' := hadd
        commutes' := halg }
    refine ⟨AlgEquiv.ofBijective f hbij, fun p => substMap1_eq ha p, fun x y => ?_⟩
    rw [hamW_eq_hammingWeightQ1 hn, hamW_eq_hammingWeightQ1 hn]
    exact hham x y
  · rintro ⟨φ, hφ, hham⟩
    have hsubst : ∀ x, Audit.A3537s1.substMap1 n a (mu ^ k) lam x = φ x := by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [substMap1_eq ha p, hφ p]
    refine ⟨fun x y => by simp only [hsubst, map_add],
      fun x y => by simp only [hsubst, map_mul],
      fun r => by simp only [hsubst, AlgEquiv.commutes],
      ?_, fun x y => ?_⟩
    · have : Audit.A3537s1.substMap1 n a (mu ^ k) lam = φ := funext hsubst
      rw [this]
      exact φ.bijective
    · rw [hsubst, hsubst, ← hamW_eq_hammingWeightQ1 hn, ← hamW_eq_hammingWeightQ1 hn]
      exact hham x y

private lemma primitive_iff {F : Type} [Field F] [Fintype F] (ξ : Fˣ) :
    (∀ a : F, a ≠ 0 → ∃ i : ℕ, a = (ξ : F) ^ i) ↔ orderOf ξ = Fintype.card F - 1 := by
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  constructor
  · intro hgen
    have htop : Subgroup.zpowers ξ = ⊤ := by
      rw [eq_top_iff]
      intro u _
      obtain ⟨i, hi⟩ := hgen (u : F) u.ne_zero
      have hu : u = ξ ^ i := Units.ext hi
      rw [hu]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers ξ) i
    rw [← hcard, ← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers]
  · intro hord a ha
    have htop : Subgroup.zpowers ξ = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord, ← hcard, Nat.card_eq_fintype_card]
    have hmem : Units.mk0 a ha ∈ Subgroup.zpowers ξ := by
      rw [htop]
      trivial
    rw [Subgroup.mem_zpowers_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    have hpos : 0 < orderOf ξ := orderOf_pos ξ
    obtain ⟨i, hi⟩ : ∃ i : ℕ, ξ ^ k = ξ ^ i := by
      refine ⟨(k % (orderOf ξ : ℤ)).toNat, ?_⟩
      have hmod : (k % (orderOf ξ : ℤ)) = ((k % (orderOf ξ : ℤ)).toNat : ℤ) :=
        (Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))).symm
      rw [← zpow_natCast, ← hmod, zpow_mod_orderOf]
    refine ⟨i, ?_⟩
    have := congr_arg Units.val (hk.symm.trans hi)
    simpa using this

private lemma nIsometric1_refl {F : Type} [Field F] (n : ℕ) (lam : Fˣ) :
    Audit.A3537s1.nIsometric1 n lam lam :=
  ⟨AlgEquiv.refl, fun _ _ => rfl⟩

private lemma nIsometric1_symm {F : Type} [Field F] {n : ℕ} {lam mu : Fˣ}
    (h : Audit.A3537s1.nIsometric1 n lam mu) : Audit.A3537s1.nIsometric1 n mu lam := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.symm, fun x y => ?_⟩
  have := hf (f.symm x) (f.symm y)
  simpa using this.symm

private lemma nIsometric1_trans {F : Type} [Field F] {n : ℕ} {lam mu nu : Fˣ}
    (h1 : Audit.A3537s1.nIsometric1 n lam mu) (h2 : Audit.A3537s1.nIsometric1 n mu nu) :
    Audit.A3537s1.nIsometric1 n lam nu := by
  rcases h1 with ⟨f1, hf1⟩
  rcases h2 with ⟨f2, hf2⟩
  refine ⟨f2.trans f1, fun x y => ?_⟩
  simpa using (hf1 (f2 x) (f2 y)).trans (hf2 x y)

private lemma reps_iff_nat_card {F : Type} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∃ reps : Finset F, (∀ r ∈ reps, r ≠ 0)
      ∧ (∀ r ∈ reps, ∀ s ∈ reps, Audit.A3537.IsomN n r s → r = s)
      ∧ (∀ r : F, r ≠ 0 → ∃ s ∈ reps, Audit.A3537.IsomN n r s)
      ∧ reps.card = k) ↔
    Nat.card {c : Set Fˣ // ∃ lam : Fˣ, c = {mu : Fˣ | Audit.A3537s1.nIsometric1 n lam mu}} = k := by
  classical
  let C := {c : Set Fˣ // ∃ lam : Fˣ, c = {mu : Fˣ | Audit.A3537s1.nIsometric1 n lam mu}}
  constructor
  · rintro ⟨reps, hne, hinj, hsurj, hcard⟩
    let f : {r : F // r ∈ reps} → C := fun r =>
      ⟨{mu : Fˣ | Audit.A3537s1.nIsometric1 n (Units.mk0 r.1 (hne r.1 r.2)) mu},
        Units.mk0 r.1 (hne r.1 r.2), rfl⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨r, hr⟩ ⟨s, hs⟩ hrs
        have hmem : Units.mk0 s (hne s hs) ∈
            {mu : Fˣ | Audit.A3537s1.nIsometric1 n (Units.mk0 s (hne s hs)) mu} :=
          nIsometric1_refl n _
        have hrs' : {mu : Fˣ | Audit.A3537s1.nIsometric1 n (Units.mk0 r (hne r hr)) mu} =
            {mu : Fˣ | Audit.A3537s1.nIsometric1 n (Units.mk0 s (hne s hs)) mu} :=
          Subtype.ext_iff.mp hrs
        have hmem' : Units.mk0 s (hne s hs) ∈
            {mu : Fˣ | Audit.A3537s1.nIsometric1 n (Units.mk0 r (hne r hr)) mu} := by
          rw [hrs']
          exact hmem
        have hisom : Audit.A3537.IsomN n r s :=
          (isomN_iff_nIsometric1 hn (Units.mk0 r (hne r hr)) (Units.mk0 s (hne s hs))).mpr hmem'
        exact Subtype.ext (hinj r hr s hs hisom)
      · rintro ⟨c, lam, rfl⟩
        obtain ⟨s, hs, hisom⟩ := hsurj (lam : F) lam.ne_zero
        refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
        ext mu
        have hlam_s : Audit.A3537s1.nIsometric1 n lam (Units.mk0 s (hne s hs)) :=
          (isomN_iff_nIsometric1 hn lam (Units.mk0 s (hne s hs))).mp hisom
        exact ⟨fun h => nIsometric1_trans hlam_s h, fun h => nIsometric1_trans (nIsometric1_symm hlam_s) h⟩
    rw [← hcard, ← Fintype.card_coe reps, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  · intro hcard
    let g : C → F := fun c => ((Classical.choose c.2 : Fˣ) : F)
    have hg_inj : Function.Injective g := by
      rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ h12
      have hspec1 := Classical.choose_spec hc1
      have hspec2 := Classical.choose_spec hc2
      have heq : Classical.choose hc1 = Classical.choose hc2 := Units.ext h12
      exact Subtype.ext (hspec1.trans (by rw [heq]; exact hspec2.symm))
    let reps : Finset F := Finset.univ.image g
    refine ⟨reps, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨c, _, rfl⟩
      exact (Classical.choose c.2).ne_zero
    · intro r hr s hs hisom
      rcases Finset.mem_image.mp hr with ⟨c1, _, rfl⟩
      rcases Finset.mem_image.mp hs with ⟨c2, _, rfl⟩
      have hisom1 : Audit.A3537s1.nIsometric1 n (Classical.choose c1.2) (Classical.choose c2.2) :=
        (isomN_iff_nIsometric1 hn _ _).mp hisom
      have hc_eq : c1 = c2 := by
        apply Subtype.ext
        rw [Classical.choose_spec c1.2, Classical.choose_spec c2.2]
        ext mu
        exact ⟨fun h => nIsometric1_trans (nIsometric1_symm hisom1) h,
          fun h => nIsometric1_trans hisom1 h⟩
      rw [hc_eq]
    · intro r hr
      let lam := Units.mk0 r hr
      let c : C := ⟨{mu : Fˣ | Audit.A3537s1.nIsometric1 n lam mu}, lam, rfl⟩
      refine ⟨g c, Finset.mem_image_of_mem g (Finset.mem_univ c), ?_⟩
      have hmem : lam ∈ {mu : Fˣ | Audit.A3537s1.nIsometric1 n lam mu} := nIsometric1_refl n lam
      have hspec := Classical.choose_spec c.2
      have hmem' : lam ∈ {mu : Fˣ | Audit.A3537s1.nIsometric1 n (Classical.choose c.2) mu} := by
        rw [← hspec]
        exact hmem
      exact (isomN_iff_nIsometric1 hn lam (Classical.choose c.2)).mpr (nIsometric1_symm hmem')
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact hcard

theorem solution : Audit.A3537.claim_1 ↔ Audit.A3537s1.claim_1 := by
  constructor
  · intro h F _ _ ξ n hord hn
    have hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = (ξ : F) ^ i := (primitive_iff ξ).mpr hord
    constructor
    · intro lam mu
      have h1 := h F (ξ : F) ξ.ne_zero hgen n hn (lam : F) (mu : F) lam.ne_zero mu.ne_zero
      have hξ_eq : Units.mk0 (ξ : F) ξ.ne_zero = ξ := Units.ext rfl
      have hlam_eq : Units.mk0 (lam : F) lam.ne_zero = lam := Units.ext rfl
      have hmu_eq : Units.mk0 (mu : F) mu.ne_zero = mu := Units.ext rfl
      rw [hξ_eq, hlam_eq, hmu_eq, isomN_iff_nIsometric1 hn lam mu] at h1
      refine ⟨h1.1, ?_⟩
      rw [h1.1, h1.2.1]
      constructor
      · rintro ⟨k, a, hk0, hkn, hcop, ha0, haeq, φ, hφ, hham⟩
        refine ⟨k, hk0, hkn, hcop, Units.mk0 a ha0, Units.ext haeq, ?_⟩
        exact (isIsometryMap1_iff_algEquiv hn haeq).mpr ⟨φ, hφ, hham⟩
      · rintro ⟨k, hk0, hkn, hcop, a, haeq, hiso⟩
        have haeq' : (a : F) ^ n * (lam : F) = (mu : F) ^ k := by
          simpa using congr_arg Units.val haeq
        obtain ⟨φ, hφ, hham⟩ := (isIsometryMap1_iff_algEquiv hn haeq').mp hiso
        exact ⟨k, (a : F), hk0, hkn, hcop, a.ne_zero, haeq', φ, hφ, hham⟩
    · have h1 := h F (ξ : F) ξ.ne_zero hgen n hn (1 : F) (1 : F) one_ne_zero one_ne_zero
      exact (reps_iff_nat_card hn _).mp h1.2.2
  · intro h F _ _ ξ hξ hgen n hn lam mu hlam hmu
    let ξu := Units.mk0 ξ hξ
    have hord : orderOf ξu = Fintype.card F - 1 := (primitive_iff ξu).mp hgen
    have h1 := h F ξu n hord hn
    have h2 := h1.1 (Units.mk0 lam hlam) (Units.mk0 mu hmu)
    have hisom : Audit.A3537.IsomN n lam mu ↔
        Subgroup.closure {Units.mk0 lam hlam, ξu ^ n} =
          Subgroup.closure {Units.mk0 mu hmu, ξu ^ n} :=
      (isomN_iff_nIsometric1 hn (Units.mk0 lam hlam) (Units.mk0 mu hmu)).trans h2.1
    refine ⟨hisom, ?_, (reps_iff_nat_card hn _).mpr h1.2⟩
    rw [← h2.1, h2.2]
    constructor
    · rintro ⟨k, hk0, hkn, hcop, a, haeq, hiso⟩
      have haeq' : (a : F) ^ n * lam = mu ^ k := by
        simpa using congr_arg Units.val haeq
      obtain ⟨φ, hφ, hham⟩ := (isIsometryMap1_iff_algEquiv hn haeq').mp hiso
      exact ⟨k, (a : F), hk0, hkn, hcop, a.ne_zero, haeq', φ, hφ, hham⟩
    · rintro ⟨k, a, hk0, hkn, hcop, ha0, haeq, φ, hφ, hham⟩
      refine ⟨k, hk0, hkn, hcop, Units.mk0 a ha0, Units.ext haeq, ?_⟩
      exact (isIsometryMap1_iff_algEquiv hn haeq).mpr ⟨φ, hφ, hham⟩

end Sub.S3537s1
