import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3505

abbrev QAlg (F : Type) [Field F] (n : ℕ) (lam : F) : Type :=
  Polynomial F ⧸ Ideal.span {Polynomial.X ^ n - Polynomial.C lam}

noncomputable def modPoly {F : Type} [Field F] (n : ℕ) (lam : F) (p : Polynomial F) : Polynomial F :=
  p %ₘ (Polynomial.X ^ n - Polynomial.C lam)

noncomputable def repOf {F : Type} [Field F] (n : ℕ) (lam : F) (x : QAlg F n lam) : Polynomial F :=
  modPoly n lam (Classical.choose
    (Ideal.Quotient.mk_surjective (I := Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) x))

theorem algebraMap_quot_C {F : Type} [Field F] (I : Ideal (Polynomial F)) (c : F) :
    algebraMap F (Polynomial F ⧸ I) c = Ideal.Quotient.mk I (Polynomial.C c) := by
  rw [Algebra.algebraMap_eq_smul_one, ← map_one (Ideal.Quotient.mk I)]
  have hsmul : c • Ideal.Quotient.mk I (1 : Polynomial F)
      = Ideal.Quotient.mk I (c • (1 : Polynomial F)) := rfl
  rw [hsmul]
  congr 1
  simp [Polynomial.smul_eq_C_mul]

theorem natDegree_modPoly_lt {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (lam : F)
    (p : Polynomial F) : (modPoly n lam p).natDegree < n := by
  by_cases h0 : modPoly n lam p = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hn
  · have hdeg := Polynomial.degree_modByMonic_lt p
      (Polynomial.monic_X_pow_sub_C lam (Nat.pos_iff_ne_zero.mp hn))
    rw [Polynomial.degree_X_pow_sub_C hn] at hdeg
    exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg

theorem mk_modPoly {F : Type} [Field F] (n : ℕ) (lam : F) (p : Polynomial F) :
    Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) (modPoly n lam p)
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) p := by
  have hm0 : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
      (Polynomial.X ^ n - Polynomial.C lam) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}))
    (Polynomial.modByMonic_add_div p (Polynomial.X ^ n - Polynomial.C lam))
  simp only [map_add, map_mul, hm0, zero_mul, add_zero] at h
  exact h

theorem eq_of_mk_eq_of_natDegree_lt {F : Type} [Field F] {n : ℕ} {lam : F}
    {p q : Polynomial F}
    (h : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) p
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) q)
    (hp : p.natDegree < n) (hq : q.natDegree < n) : p = q := by
  by_contra hne
  have hdvd : (Polynomial.X ^ n - Polynomial.C lam) ∣ p - q := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h)
    exact ⟨a, by rw [mul_comm]; exact ha.symm⟩
  have hle := Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hne)
  rw [Polynomial.natDegree_X_pow_sub_C] at hle
  have hlt : (p - q).natDegree < n :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le p q) (max_lt hp hq)
  omega

theorem repOf_spec {F : Type} [Field F] (n : ℕ) (lam : F) (x : QAlg F n lam) :
    Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) (repOf n lam x) = x := by
  rw [repOf, mk_modPoly]
  exact Classical.choose_spec
    (Ideal.Quotient.mk_surjective (I := Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) x)

theorem repOf_natDegree_lt {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (lam : F)
    (x : QAlg F n lam) : (repOf n lam x).natDegree < n :=
  natDegree_modPoly_lt hn lam _

theorem repOf_mk {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (lam : F) (p : Polynomial F) :
    repOf n lam (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) p)
      = modPoly n lam p := by
  exact eq_of_mk_eq_of_natDegree_lt (by rw [repOf_spec, mk_modPoly])
    (repOf_natDegree_lt hn lam _) (natDegree_modPoly_lt hn lam p)

noncomputable def hamW {F : Type} [Field F] (n : ℕ) (lam : F) (x : QAlg F n lam) : ℕ :=
  (repOf n lam x).support.card

theorem hamW_mk {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (lam : F) (p : Polynomial F) :
    hamW n lam (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) p)
      = (modPoly n lam p).support.card := by
  unfold hamW
  rw [repOf_mk hn]

theorem modPoly_eq_self_of_natDegree_lt {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam : F}
    {p : Polynomial F} (hp : p.natDegree < n) : modPoly n lam p = p := by
  unfold modPoly
  rw [(Polynomial.modByMonic_eq_self_iff
    (Polynomial.monic_X_pow_sub_C lam (Nat.pos_iff_ne_zero.mp hn))).mpr]
  rw [Polynomial.degree_X_pow_sub_C hn]
  by_cases h0 : p = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    exact_mod_cast hp

theorem hamW_mk_of_natDegree_lt {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam : F}
    {p : Polynomial F} (hp : p.natDegree < n) :
    hamW n lam (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) p)
      = p.support.card := by
  rw [hamW_mk hn, modPoly_eq_self_of_natDegree_lt hn hp]

theorem mk_X_pow_eq {F : Type} [Field F] (n : ℕ) (lam : F) :
    (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) Polynomial.X) ^ n
      = algebraMap F (QAlg F n lam) lam := by
  rw [algebraMap_quot_C, ← map_pow]
  apply Ideal.Quotient.eq.mpr
  exact Ideal.mem_span_singleton_self _

theorem aeval_mk_comp {F : Type} [Field F] (I : Ideal (Polynomial F))
    (q p : Polynomial F) :
    Polynomial.aeval (Ideal.Quotient.mk I q) p = Ideal.Quotient.mk I (p.comp q) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Polynomial.aeval_C, algebraMap_quot_C]
  | add p₁ p₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂, Polynomial.add_comp]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, Polynomial.monomial_comp, algebraMap_quot_C]

noncomputable def quotHom {F : Type} [Field F] {n : ℕ} {lam mu : F}
    (y : QAlg F n lam)
    (hy : y ^ n = algebraMap F (QAlg F n lam) mu) :
    QAlg F n mu →ₐ[F] QAlg F n lam :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval y) (by
    intro a ha
    rw [Ideal.mem_span_singleton'] at ha
    obtain ⟨r, rfl⟩ := ha
    simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hy, sub_self,
      mul_zero])

theorem quotHom_mk {F : Type} [Field F] {n : ℕ} {lam mu : F}
    (y : QAlg F n lam) (hy : y ^ n = algebraMap F (QAlg F n lam) mu) (p : Polynomial F) :
    quotHom y hy (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C mu}) p)
      = Polynomial.aeval y p := rfl

def IsomN {F : Type} [Field F] (n : ℕ) (lam mu : F) : Prop :=
  ∃ φ : QAlg F n mu ≃ₐ[F] QAlg F n lam,
    ∀ x y, hamW n lam (φ x - φ y) = hamW n mu (x - y)

theorem IsomN.symm {F : Type} [Field F] {n : ℕ} {lam mu : F} (h : IsomN n lam mu) :
    IsomN n mu lam := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun x y => ?_⟩
  have h1 := hφ (φ.symm x) (φ.symm y)
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h1
  exact h1.symm

theorem IsomN.trans {F : Type} [Field F] {n : ℕ} {lam mu nu : F}
    (h1 : IsomN n lam mu) (h2 : IsomN n mu nu) : IsomN n lam nu := by
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨ψ, hψ⟩ := h2
  refine ⟨ψ.trans φ, fun x y => ?_⟩
  have e1 : (ψ.trans φ) x - (ψ.trans φ) y = φ (ψ x) - φ (ψ y) := by
    simp [AlgEquiv.trans_apply, map_sub]
  rw [e1, hφ (ψ x) (ψ y), hψ x y]

theorem coeff_comp_C_mul_X {F : Type} [Field F] (a : F) (p : Polynomial F) (i : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff i = p.coeff i * a ^ i := by
  induction p using Polynomial.induction_on generalizing i with
  | C b =>
    by_cases hi : i = 0 <;> simp [hi, Polynomial.coeff_C]
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, add_mul]
  | monomial n b ih =>
    by_cases hi : i = 0
    · subst hi
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, mul_pow, ← Polynomial.C_pow]
      simp [Polynomial.coeff_C_mul_X_pow]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have e1 : (Polynomial.C b * Polynomial.X ^ (n + 1)).comp (Polynomial.C a * Polynomial.X)
          = Polynomial.C a
            * ((Polynomial.C b * Polynomial.X ^ n).comp (Polynomial.C a * Polynomial.X))
            * Polynomial.X := by
        simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          pow_succ]
        ring
      rw [e1, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, ih j]
      simp [Polynomial.coeff_C_mul_X_pow, pow_succ]
      by_cases hj : j = n <;> simp [hj] <;> ring

theorem support_comp_C_mul_X {F : Type} [Field F] {a : F} (ha : a ≠ 0) (p : Polynomial F) :
    (p.comp (Polynomial.C a * Polynomial.X)).support = p.support := by
  ext i
  rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, coeff_comp_C_mul_X, mul_ne_zero_iff]
  constructor
  · rintro ⟨h1, -⟩; exact h1
  · intro h1; exact ⟨h1, pow_ne_zero i ha⟩

theorem natDegree_comp_C_mul_X {F : Type} [Field F] {a : F} (ha : a ≠ 0) (p : Polynomial F) :
    (p.comp (Polynomial.C a * Polynomial.X)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X a ha, mul_one]

theorem mk_C_mul_X_pow_eq {F : Type} [Field F] {n : ℕ} {lam : F} (a : F) :
    (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
      (Polynomial.C a * Polynomial.X)) ^ n
      = algebraMap F (QAlg F n lam) (a ^ n * lam) := by
  calc (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (Polynomial.C a * Polynomial.X)) ^ n
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
          (Polynomial.C (a ^ n) * Polynomial.X ^ n) := by
        rw [← map_pow, mul_pow, ← Polynomial.C_pow]
    _ = algebraMap F (QAlg F n lam) (a ^ n) * algebraMap F (QAlg F n lam) lam := by
        rw [map_mul, ← algebraMap_quot_C,
          map_pow (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})), mk_X_pow_eq]
    _ = algebraMap F (QAlg F n lam) (a ^ n * lam) := (map_mul _ _ _).symm

theorem comp_C_inv_mul_X_C_mul_X {F : Type} [Field F] {a : F} (ha : a ≠ 0) :
    (Polynomial.C a⁻¹ * Polynomial.X).comp (Polynomial.C a * Polynomial.X) = Polynomial.X := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
    ← Polynomial.C_mul, inv_mul_cancel₀ ha, Polynomial.C_1, one_mul]

theorem comp_C_mul_X_C_inv_mul_X {F : Type} [Field F] {a : F} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X).comp (Polynomial.C a⁻¹ * Polynomial.X) = Polynomial.X := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
    ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul]

noncomputable def phiAEquiv {F : Type} [Field F] {n : ℕ} {lam mu : F} {k : ℕ}
    (a : F) (ha : a ≠ 0) (h : a ^ n * lam = mu ^ k) :
    QAlg F n (mu ^ k) ≃ₐ[F] QAlg F n lam :=
  AlgEquiv.ofAlgHom
    (quotHom (Ideal.Quotient.mk _ (Polynomial.C a * Polynomial.X)) (by
      rw [mk_C_mul_X_pow_eq, h]))
    (quotHom (Ideal.Quotient.mk _ (Polynomial.C a⁻¹ * Polynomial.X)) (by
      rw [mk_C_mul_X_pow_eq]
      congr 1
      rw [← h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]))
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [quotHom_mk, aeval_mk_comp, quotHom_mk, aeval_mk_comp, Polynomial.comp_assoc,
        comp_C_inv_mul_X_C_mul_X ha, Polynomial.comp_X])
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [quotHom_mk, aeval_mk_comp, quotHom_mk, aeval_mk_comp, Polynomial.comp_assoc,
        comp_C_mul_X_C_inv_mul_X ha, Polynomial.comp_X])

theorem phiAEquiv_apply_mk {F : Type} [Field F] {n : ℕ} {lam mu : F} {k : ℕ}
    (a : F) (ha : a ≠ 0) (h : a ^ n * lam = mu ^ k) (p : Polynomial F) :
    phiAEquiv a ha h
      (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C (mu ^ k)}) p)
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (p.comp (Polynomial.C a * Polynomial.X)) := by
  simp only [phiAEquiv, AlgEquiv.ofAlgHom_apply, quotHom_mk, aeval_mk_comp]

theorem hamW_phiAEquiv {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam mu : F} {k : ℕ}
    (a : F) (ha : a ≠ 0) (h : a ^ n * lam = mu ^ k) (z : QAlg F n (mu ^ k)) :
    hamW n lam (phiAEquiv a ha h z) = hamW n (mu ^ k) z := by
  set p := repOf n (mu ^ k) z with hp_def
  have hz : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C (mu ^ k)}) p = z :=
    repOf_spec n (mu ^ k) z
  have hpdeg : p.natDegree < n := repOf_natDegree_lt hn (mu ^ k) z
  rw [← hz, phiAEquiv_apply_mk,
    hamW_mk_of_natDegree_lt hn (by rw [natDegree_comp_C_mul_X ha]; exact hpdeg),
    hamW_mk_of_natDegree_lt hn hpdeg, support_comp_C_mul_X ha]

noncomputable def phiAEquiv' {F : Type} [Field F] {n : ℕ} {lam nu : F}
    (a : F) (ha : a ≠ 0) (h : a ^ n * lam = nu) :
    QAlg F n nu ≃ₐ[F] QAlg F n lam :=
  AlgEquiv.ofAlgHom
    (quotHom (Ideal.Quotient.mk _ (Polynomial.C a * Polynomial.X)) (by
      rw [mk_C_mul_X_pow_eq, h]))
    (quotHom (Ideal.Quotient.mk _ (Polynomial.C a⁻¹ * Polynomial.X)) (by
      rw [mk_C_mul_X_pow_eq]
      congr 1
      rw [← h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]))
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [quotHom_mk, aeval_mk_comp, quotHom_mk, aeval_mk_comp, Polynomial.comp_assoc,
        comp_C_inv_mul_X_C_mul_X ha, Polynomial.comp_X])
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [quotHom_mk, aeval_mk_comp, quotHom_mk, aeval_mk_comp, Polynomial.comp_assoc,
        comp_C_mul_X_C_inv_mul_X ha, Polynomial.comp_X])

theorem phiAEquiv'_apply_mk {F : Type} [Field F] {n : ℕ} {lam nu : F}
    (a : F) (ha : a ≠ 0) (h : a ^ n * lam = nu) (p : Polynomial F) :
    phiAEquiv' a ha h
      (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C nu}) p)
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (p.comp (Polynomial.C a * Polynomial.X)) := by
  simp only [phiAEquiv', AlgEquiv.ofAlgHom_apply, quotHom_mk, aeval_mk_comp]

theorem hamW_phiAEquiv' {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam nu : F}
    (a : F) (ha : a ≠ 0) (h : a ^ n * lam = nu) (z : QAlg F n nu) :
    hamW n lam (phiAEquiv' a ha h z) = hamW n nu z := by
  set p := repOf n nu z with hp_def
  have hz : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C nu}) p = z :=
    repOf_spec n nu z
  have hpdeg : p.natDegree < n := repOf_natDegree_lt hn nu z
  rw [← hz, phiAEquiv'_apply_mk,
    hamW_mk_of_natDegree_lt hn (by rw [natDegree_comp_C_mul_X ha]; exact hpdeg),
    hamW_mk_of_natDegree_lt hn hpdeg, support_comp_C_mul_X ha]


theorem mk_C_mul_X_pow_J_eq {F : Type} [Field F] {n : ℕ} {lam : F} (s : F) (J : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
      (Polynomial.C s * Polynomial.X ^ J)) ^ n
      = algebraMap F (QAlg F n lam) (s ^ n * lam ^ J) := by
  calc (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (Polynomial.C s * Polynomial.X ^ J)) ^ n
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
          (Polynomial.C (s ^ n) * Polynomial.X ^ (J * n)) := by
        rw [← map_pow, mul_pow, ← Polynomial.C_pow, ← pow_mul]
    _ = algebraMap F (QAlg F n lam) (s ^ n)
          * (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
            Polynomial.X) ^ (J * n) := by
        rw [map_mul, ← algebraMap_quot_C,
          map_pow (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}))]
    _ = algebraMap F (QAlg F n lam) (s ^ n)
          * ((Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
            Polynomial.X) ^ n) ^ J := by
        rw [mul_comm J n, pow_mul]
    _ = algebraMap F (QAlg F n lam) (s ^ n) * algebraMap F (QAlg F n lam) (lam ^ J) := by
        rw [mk_X_pow_eq, map_pow (algebraMap F (QAlg F n lam)) lam J]
    _ = algebraMap F (QAlg F n lam) (s ^ n * lam ^ J) := (map_mul _ _ _).symm

theorem comp_C_mul_X_pow {F : Type} [Field F] (a b : F) (m r : ℕ) :
    (Polynomial.C a * Polynomial.X ^ m).comp (Polynomial.C b * Polynomial.X ^ r)
      = Polynomial.C (a * b ^ m) * Polynomial.X ^ (r * m) := by
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← pow_mul]
  rw [← mul_assoc, ← Polynomial.C_mul]

theorem dvd_comp_sub_of_dvd_sub {F : Type} [Field F] {m q q' : Polynomial F}
    (h : m ∣ q - q') (p : Polynomial F) : m ∣ p.comp q - p.comp q' := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ =>
    have e : (p₁ + p₂).comp q - (p₁ + p₂).comp q'
        = (p₁.comp q - p₁.comp q') + (p₂.comp q - p₂.comp q') := by
      rw [Polynomial.add_comp, Polynomial.add_comp]; ring
    rw [e]; exact dvd_add ih₁ ih₂
  | monomial n b ih =>
    have e : (Polynomial.C b * Polynomial.X ^ (n + 1)).comp q
        - (Polynomial.C b * Polynomial.X ^ (n + 1)).comp q'
        = Polynomial.C b * (q ^ (n + 1) - q' ^ (n + 1)) := by
      simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      ring
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_trans h (sub_dvd_pow_sub_pow q q' (n + 1))) _

theorem mk_comp_C_mul_X_pow_eq_mk {F : Type} [Field F] {n : ℕ} {lam : F}
    {c : F} {J K t : ℕ} (hJK : J * K = 1 + n * t) (hc : c * lam ^ t = 1)
    (p : Polynomial F) :
    Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (p.comp (Polynomial.C c * Polynomial.X ^ (J * K)))
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) p := by
  have hdvd1 : (Polynomial.X ^ n - Polynomial.C lam)
      ∣ Polynomial.C c * Polynomial.X ^ (J * K) - Polynomial.X := by
    have hsub : (Polynomial.X ^ n - Polynomial.C lam)
        ∣ Polynomial.C c * ((Polynomial.X ^ n) ^ t - (Polynomial.C lam) ^ t) :=
      dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
    have heq : Polynomial.C c * ((Polynomial.X ^ n) ^ t - (Polynomial.C lam) ^ t)
        = Polynomial.C c * (Polynomial.X ^ n) ^ t - 1 := by
      rw [mul_sub, ← Polynomial.C_pow, ← Polynomial.C_mul, hc, Polynomial.C_1]
    rw [heq] at hsub
    have e2 : Polynomial.C c * Polynomial.X ^ (J * K) - Polynomial.X
        = Polynomial.X * (Polynomial.C c * (Polynomial.X ^ n) ^ t - 1) := by
      rw [hJK, pow_add, pow_one, pow_mul]; ring
    rw [e2]; exact dvd_mul_of_dvd_right hsub _
  have hdvd2 : (Polynomial.X ^ n - Polynomial.C lam)
      ∣ p.comp (Polynomial.C c * Polynomial.X ^ (J * K)) - p := by
    have h2 := dvd_comp_sub_of_dvd_sub hdvd1 p
    rwa [Polynomial.comp_X] at h2
  apply Ideal.Quotient.eq.mpr
  obtain ⟨a, ha⟩ := hdvd2
  exact Ideal.mem_span_singleton'.mpr ⟨a, by rw [mul_comm]; exact ha.symm⟩

theorem hamW_quotHom_C_mul_X_pow {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam mu : F}
    (hlam : lam ≠ 0) (s : F) (hs : s ≠ 0) (J : ℕ) (hcop : Nat.Coprime J n)
    (hy : (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
      (Polynomial.C s * Polynomial.X ^ J) : QAlg F n lam) ^ n
        = algebraMap F (QAlg F n lam) mu)
    (z : QAlg F n mu) :
    hamW n lam (quotHom (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
      (Polynomial.C s * Polynomial.X ^ J)) hy z) = hamW n mu z := by
  set p := repOf n mu z with hp_def
  have hz : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C mu}) p = z :=
    repOf_spec n mu z
  have hpdeg : p.natDegree < n := repOf_natDegree_lt hn mu z
  have hcomp_eq : p.comp (Polynomial.C s * Polynomial.X ^ J)
      = ∑ i ∈ p.support, Polynomial.C (p.coeff i * s ^ i) * Polynomial.X ^ (J * i) := by
    rw [Polynomial.comp_eq_sum_left]
    show (∑ e ∈ p.support, Polynomial.C (p.coeff e) * (Polynomial.C s * Polynomial.X ^ J) ^ e) = _
    apply Finset.sum_congr rfl
    intro e _
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, ← Polynomial.C_mul]
  have hPdeg : (∑ i ∈ p.support,
      Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n)) * Polynomial.X ^ (J * i % n)).natDegree
      < n := by
    have hle : (∑ i ∈ p.support,
        Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n))
          * Polynomial.X ^ (J * i % n)).natDegree ≤ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [Polynomial.coeff_C_mul_X_pow]
      have hlt : J * i % n < n := Nat.mod_lt _ hn
      simp [show ¬ (N = J * i % n) by omega]
    omega
  have hdvd_term : ∀ i, (Polynomial.X ^ n - Polynomial.C lam) ∣
      Polynomial.C (p.coeff i * s ^ i) * Polynomial.X ^ (J * i)
        - Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n)) * Polynomial.X ^ (J * i % n) := by
    intro i
    have hmul : (Polynomial.X ^ n - Polynomial.C lam) ∣
        Polynomial.C (p.coeff i * s ^ i) * Polynomial.X ^ (J * i % n)
          * ((Polynomial.X ^ n) ^ (J * i / n) - (Polynomial.C lam) ^ (J * i / n)) :=
      dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
    convert hmul using 1
    have eC : Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n))
        = Polynomial.C (p.coeff i * s ^ i) * (Polynomial.C lam) ^ (J * i / n) := by
      rw [← Polynomial.C_pow, ← Polynomial.C_mul]
    have hX : (Polynomial.X : Polynomial F) ^ (J * i)
        = Polynomial.X ^ (J * i % n) * (Polynomial.X ^ n) ^ (J * i / n) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [eC, hX, mul_sub]; ring
  have hdvd : (Polynomial.X ^ n - Polynomial.C lam) ∣ p.comp (Polynomial.C s * Polynomial.X ^ J)
      - (∑ i ∈ p.support,
        Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n)) * Polynomial.X ^ (J * i % n)) := by
    rw [hcomp_eq, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => hdvd_term i)
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (p.comp (Polynomial.C s * Polynomial.X ^ J))
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (∑ i ∈ p.support,
          Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n)) * Polynomial.X ^ (J * i % n)) := by
    apply Ideal.Quotient.eq.mpr
    obtain ⟨a, ha⟩ := hdvd
    exact Ideal.mem_span_singleton'.mpr ⟨a, by rw [mul_comm]; exact ha.symm⟩
  have hmodP : modPoly n lam (p.comp (Polynomial.C s * Polynomial.X ^ J))
      = ∑ i ∈ p.support,
        Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n)) * Polynomial.X ^ (J * i % n) :=
    (eq_of_mk_eq_of_natDegree_lt (by rw [mk_modPoly, hmk_eq]) hPdeg
      (natDegree_modPoly_lt hn lam _)).symm
  have hinj : ∀ i ∈ p.support, ∀ j ∈ p.support, j ≠ i → J * i % n ≠ J * j % n := by
    intro i hi j hj hji hEq
    have hmodeq : J * i ≡ J * j [MOD n] := hEq
    have hcop' : Nat.gcd n J = 1 := by rw [Nat.gcd_comm]; exact hcop
    have hij : i ≡ j [MOD n] := Nat.ModEq.cancel_left_of_coprime hcop' hmodeq
    have hi_lt : i < n := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hpdeg
    have hj_lt : j < n := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj) hpdeg
    simp only [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hij
    exact hji hij.symm
  have hcoeffP : ∀ r, (∑ i ∈ p.support,
        Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n))
          * Polynomial.X ^ (J * i % n)).coeff r
      = ∑ i ∈ p.support, (if r = J * i % n then p.coeff i * s ^ i * lam ^ (J * i / n) else 0) := by
    intro r
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_C_mul_X_pow]
  have hsupp : (∑ i ∈ p.support,
        Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n))
          * Polynomial.X ^ (J * i % n)).support
      = p.support.image (fun i => J * i % n) := by
    ext r
    rw [Polynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hr
      by_contra hcon
      push_neg at hcon
      apply hr
      rw [hcoeffP, Finset.sum_eq_zero (fun i hi => if_neg (fun h => hcon i hi h.symm))]
    · rintro ⟨i, hi, rfl⟩
      rw [hcoeffP, Finset.sum_eq_single i]
      · rw [if_pos rfl]
        exact mul_ne_zero (mul_ne_zero (Polynomial.mem_support_iff.mp hi) (pow_ne_zero i hs))
          (pow_ne_zero _ hlam)
      · intro j hj hji
        exact if_neg (hinj i hi j hj hji)
      · intro hnot
        exact absurd hi hnot
  have hcardP : (∑ i ∈ p.support,
        Polynomial.C (p.coeff i * s ^ i * lam ^ (J * i / n))
          * Polynomial.X ^ (J * i % n)).support.card = p.support.card := by
    rw [hsupp, Finset.card_image_of_injOn]
    intro a ha b hb hEq
    by_contra hne
    exact hinj a ha b hb (Ne.symm hne) hEq
  rw [← hz, quotHom_mk, aeval_mk_comp, hamW_mk hn, hmodP, hcardP,
    hamW_mk_of_natDegree_lt hn hpdeg]

noncomputable def phiBEquiv {F : Type} [Field F] {n : ℕ} {lam mu : F}
    (s sInv : F) (hs : s ≠ 0) (J K t : ℕ) (hn0 : 0 < n) (hJK : J * K = 1 + n * t)
    (hsJ : s ^ n * lam ^ J = mu) (hsInvK : sInv ^ n * mu ^ K = lam)
    (hc1 : sInv * s ^ K * lam ^ t = 1) (hc2 : s * sInv ^ J * mu ^ t = 1) :
    QAlg F n mu ≃ₐ[F] QAlg F n lam :=
  AlgEquiv.ofAlgHom
    (quotHom (Ideal.Quotient.mk _ (Polynomial.C s * Polynomial.X ^ J)) (by
      rw [mk_C_mul_X_pow_J_eq, hsJ]))
    (quotHom (Ideal.Quotient.mk _ (Polynomial.C sInv * Polynomial.X ^ K)) (by
      rw [mk_C_mul_X_pow_J_eq, hsInvK]))
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [quotHom_mk, aeval_mk_comp, quotHom_mk, aeval_mk_comp, Polynomial.comp_assoc,
        comp_C_mul_X_pow, mk_comp_C_mul_X_pow_eq_mk hJK hc1])
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [quotHom_mk, aeval_mk_comp, quotHom_mk, aeval_mk_comp, Polynomial.comp_assoc,
        comp_C_mul_X_pow, mk_comp_C_mul_X_pow_eq_mk (by rw [mul_comm]; exact hJK) hc2])

theorem phiBEquiv_apply_mk {F : Type} [Field F] {n : ℕ} {lam mu : F}
    (s sInv : F) (hs : s ≠ 0) (J K t : ℕ) (hn0 : 0 < n) (hJK : J * K = 1 + n * t)
    (hsJ : s ^ n * lam ^ J = mu) (hsInvK : sInv ^ n * mu ^ K = lam)
    (hc1 : sInv * s ^ K * lam ^ t = 1) (hc2 : s * sInv ^ J * mu ^ t = 1)
    (p : Polynomial F) :
    phiBEquiv s sInv hs J K t hn0 hJK hsJ hsInvK hc1 hc2
      (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C mu}) p)
      = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
        (p.comp (Polynomial.C s * Polynomial.X ^ J)) := by
  simp only [phiBEquiv, AlgEquiv.ofAlgHom_apply, quotHom_mk, aeval_mk_comp]

theorem hamW_phiBEquiv {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam mu : F}
    (hlam : lam ≠ 0) (s sInv : F) (hs : s ≠ 0) (J K t : ℕ) (hJK : J * K = 1 + n * t)
    (hcop : Nat.Coprime J n)
    (hsJ : s ^ n * lam ^ J = mu) (hsInvK : sInv ^ n * mu ^ K = lam)
    (hc1 : sInv * s ^ K * lam ^ t = 1) (hc2 : s * sInv ^ J * mu ^ t = 1)
    (z : QAlg F n mu) :
    hamW n lam (phiBEquiv s sInv hs J K t hn hJK hsJ hsInvK hc1 hc2 z) = hamW n mu z := by
  have h1 := hamW_quotHom_C_mul_X_pow hn hlam s hs J hcop
    (show (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
      (Polynomial.C s * Polynomial.X ^ J) : QAlg F n lam) ^ n
        = algebraMap F (QAlg F n lam) mu by rw [mk_C_mul_X_pow_J_eq, hsJ])
    (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C mu})
      (repOf n mu z))
  rw [quotHom_mk, aeval_mk_comp, repOf_spec] at h1
  rw [← repOf_spec n mu z, phiBEquiv_apply_mk, repOf_spec]
  exact h1

theorem orderOf_mk0_of_generates {F : Type} [Field F] [Fintype F] {ξ : F} (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) :
    orderOf (Units.mk0 ξ hξ) = Fintype.card F - 1 := by
  classical
  have key : ∀ u : Fˣ, u ∈ Subgroup.zpowers (Units.mk0 ξ hξ) := by
    intro u
    obtain ⟨i, hi⟩ := hgen (u : F) (Units.ne_zero u)
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(i : ℤ), ?_⟩
    apply Units.ext
    simp [hi]
  rw [orderOf_eq_card_of_forall_mem_zpowers key, Nat.card_eq_fintype_card, Fintype.card_units]

theorem exists_pow_eq_of_coprime {F : Type} [Field F] [Fintype F] {n : ℕ}
    (hcop : Nat.Coprime n (Fintype.card F - 1)) {lam : F} (hlam : lam ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ a ^ n = lam := by
  classical
  have hcopZ : IsCoprime (n : ℤ) ((Fintype.card F - 1 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact hcop
  obtain ⟨u, v, huv⟩ := hcopZ
  set g : Fˣ := Units.mk0 lam hlam with hg_def
  have hm : Fintype.card F - 1 = Fintype.card Fˣ := (Fintype.card_units F).symm
  have hg1 : g ^ ((Fintype.card F - 1 : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast, hm]
    exact pow_card_eq_one
  have hkey : u * (n : ℤ) = 1 - v * ((Fintype.card F - 1 : ℕ) : ℤ) := by
    linear_combination huv
  have hcalc : (g ^ u) ^ n = g := by
    calc (g ^ u) ^ n = g ^ (u * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = g ^ (1 - v * ((Fintype.card F - 1 : ℕ) : ℤ)) := by rw [hkey]
      _ = g := by
          rw [zpow_sub, zpow_one, mul_comm v _, zpow_mul, hg1, one_zpow, inv_one, mul_one]
  refine ⟨((g ^ u : Fˣ) : F), Units.ne_zero _, ?_⟩
  have hcoe := congrArg (fun w : Fˣ => (w : F)) hcalc
  simp only [Units.val_pow_eq_pow_val] at hcoe
  exact hcoe

theorem exists_coprime_modEq_of_dvd {d n k0 : ℕ} (hdn : d ∣ n) (hn : 0 < n)
    (hk0 : Nat.Coprime k0 d) :
    ∃ k, k < n ∧ Nat.Coprime k n ∧ k ≡ k0 [MOD d] := by
  haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdn (ZMod.unitOfCoprime k0 hk0)
  refine ⟨((u : ZMod n).val), ZMod.val_lt _, ?_, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime]
    rw [ZMod.natCast_zmod_val]
    exact Units.isUnit u
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    calc (((u : ZMod n).val : ℕ) : ZMod d)
        = ZMod.castHom hdn (ZMod d) (u : ZMod n) := by
          conv_rhs => rw [← ZMod.natCast_zmod_val ((u : ZMod n))]
          exact (map_natCast _ _).symm
      _ = ((ZMod.unitsMap hdn u : (ZMod d)ˣ) : ZMod d) := rfl
      _ = (k0 : ZMod d) := by rw [hu, ZMod.coe_unitOfCoprime]

theorem exists_phiB_params {F : Type} [Field F] [Fintype F] {n : ℕ} (hn : 1 < n)
    {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {k : ℕ} (hkcop : Nat.Coprime k n) (a : F) (ha : a ≠ 0) (h : a ^ n * lam = mu ^ k) :
    ∃ (J K t : ℕ) (s sInv : F), J * K = 1 + n * t ∧ Nat.Coprime J n ∧ s ≠ 0
      ∧ s ^ n * lam ^ J = mu ∧ sInv ^ n * mu ^ K = lam
      ∧ sInv * s ^ K * lam ^ t = 1 ∧ s * sInv ^ J * mu ^ t = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  set uk : (ZMod n)ˣ := ZMod.unitOfCoprime k hkcop with huk_def
  set J := (((uk⁻¹ : (ZMod n)ˣ) : ZMod n).val) with hJ_def
  set K := (((uk : (ZMod n)ˣ) : ZMod n).val) with hK_def
  have hJcast : ((J : ℕ) : ZMod n) = ((uk⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    rw [hJ_def]; exact ZMod.natCast_zmod_val _
  have hKcast : ((K : ℕ) : ZMod n) = ((uk : (ZMod n)ˣ) : ZMod n) := by
    rw [hK_def]; exact ZMod.natCast_zmod_val _
  have hJKmod : J * K ≡ 1 [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    calc (((J * K : ℕ)) : ZMod n) = (J : ZMod n) * (K : ZMod n) := by exact_mod_cast rfl
      _ = ((uk⁻¹ : (ZMod n)ˣ) : ZMod n) * ((uk : (ZMod n)ˣ) : ZMod n) := by rw [hJcast, hKcast]
      _ = (((uk⁻¹ * uk : (ZMod n)ˣ)) : ZMod n) := by rw [Units.val_mul]
      _ = ((1 : ℕ) : ZMod n) := by rw [inv_mul_cancel, Units.val_one]; exact_mod_cast rfl
  have hJKmod' : (J * K) % n = 1 := by
    have h1 : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt hn
    rw [← h1]; exact hJKmod
  obtain ⟨t, hJK⟩ : ∃ t, J * K = 1 + n * t := by
    refine ⟨(J * K) / n, ?_⟩
    have h := Nat.mod_add_div (J * K) n
    rw [hJKmod'] at h
    omega
  have hJcop : Nat.Coprime J n := by
    rw [← ZMod.isUnit_iff_coprime, hJcast]
    exact Units.isUnit _
  have hkKmod : K ≡ k [MOD n] := by
    have hcoe : ((uk : (ZMod n)ˣ) : ZMod n) = (k : ZMod n) :=
      ZMod.coe_unitOfCoprime k hkcop
    exact (ZMod.natCast_eq_natCast_iff K k n).mp (by rw [hKcast]; exact hcoe)
  have hkJmod : k * J ≡ 1 [MOD n] := by
    have h1 : K * J ≡ 1 [MOD n] := by rw [mul_comm K J]; exact hJKmod
    exact (hkKmod.mul_right J).symm.trans h1
  obtain ⟨t', hkJ⟩ : ∃ t', k * J = 1 + n * t' := by
    refine ⟨(k * J) / n, ?_⟩
    have h := Nat.mod_add_div (k * J) n
    have hmod : (k * J) % n = 1 := by
      have h1 : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt hn
      rw [← h1]; exact hkJmod
    rw [hmod] at h
    omega
  set s : F := a ^ J * (mu ^ t')⁻¹ with hs_def
  have hs : s ≠ 0 := by
    rw [hs_def]; exact mul_ne_zero (pow_ne_zero J ha) (inv_ne_zero (pow_ne_zero t' hmu))
  have key1 : (a ^ n * lam) ^ J = mu ^ (1 + n * t') := by
    rw [h, ← pow_mul, hkJ]
  have hs1 : s ^ n * lam ^ J = (a ^ n * lam) ^ J * ((mu ^ t') ^ n)⁻¹ := by
    have e : (a ^ J) ^ n = (a ^ n) ^ J := by rw [← pow_mul, ← pow_mul, mul_comm J n]
    calc s ^ n * lam ^ J = ((a ^ J) ^ n * lam ^ J) * (((mu ^ t') ^ n)⁻¹) := by
          rw [hs_def, mul_pow, inv_pow]; ring
      _ = (a ^ n * lam) ^ J * ((mu ^ t') ^ n)⁻¹ := by rw [e, mul_pow]
  have hsJ : s ^ n * lam ^ J = mu := by
    have e3 : (mu ^ t') ^ n = (mu ^ n) ^ t' := by
      rw [← pow_mul, ← pow_mul, mul_comm t' n]
    rw [hs1, key1, e3, pow_add, pow_one, pow_mul, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero t' (pow_ne_zero n hmu)), mul_one]
  set sInv : F := (s ^ K)⁻¹ * (lam ^ t)⁻¹ with hsInv_def
  have hmuK : mu ^ K = s ^ (n * K) * lam * (lam ^ n) ^ t := by
    rw [← hsJ, mul_pow, ← pow_mul, ← pow_mul, hJK, pow_add, pow_one, pow_mul]; ring
  have hsInvK : sInv ^ n * mu ^ K = lam := by
    calc sInv ^ n * mu ^ K
        = ((s ^ (K * n))⁻¹ * (lam ^ (t * n))⁻¹) * (s ^ (n * K) * lam * (lam ^ n) ^ t) := by
          rw [hsInv_def, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, hmuK]
      _ = lam * ((s ^ (n * K))⁻¹ * s ^ (n * K)) * ((lam ^ (n * t))⁻¹ * lam ^ (n * t)) := by
          rw [mul_comm K n, mul_comm t n, ← pow_mul lam n t]; ring
      _ = lam := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ hs), inv_mul_cancel₀ (pow_ne_zero _ hlam),
            mul_one, mul_one]
  have hc1 : sInv * s ^ K * lam ^ t = 1 := by
    calc sInv * s ^ K * lam ^ t = ((s ^ K)⁻¹ * s ^ K) * ((lam ^ t)⁻¹ * lam ^ t) := by
          rw [hsInv_def]; ring
      _ = 1 := by
          rw [inv_mul_cancel₀ (pow_ne_zero K hs), inv_mul_cancel₀ (pow_ne_zero t hlam), mul_one]
  have hmu_t : mu ^ t = s ^ (n * t) * lam ^ (J * t) := by
    rw [← hsJ, mul_pow, ← pow_mul, ← pow_mul]
  have hsInvJ : sInv ^ J = (s ^ (K * J))⁻¹ * (lam ^ (t * J))⁻¹ := by
    rw [hsInv_def, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  have hc2 : s * sInv ^ J * mu ^ t = 1 := by
    calc s * sInv ^ J * mu ^ t
        = (s * (s ^ (K * J))⁻¹) * s ^ (n * t) * ((lam ^ (t * J))⁻¹ * lam ^ (J * t)) := by
          rw [hsInvJ, hmu_t]; ring
      _ = (s * (s ^ (1 + n * t))⁻¹) * s ^ (n * t) * ((lam ^ (t * J))⁻¹ * lam ^ (J * t)) := by
          rw [mul_comm K J, hJK]
      _ = ((s ^ (n * t))⁻¹ * s ^ (n * t)) * ((lam ^ (J * t))⁻¹ * lam ^ (J * t)) := by
          have e : s * ((s ^ (n * t))⁻¹ * s⁻¹) = (s ^ (n * t))⁻¹ := by
            calc s * ((s ^ (n * t))⁻¹ * s⁻¹) = (s ^ (n * t))⁻¹ * (s * s⁻¹) := by ring
              _ = (s ^ (n * t))⁻¹ := by rw [mul_inv_cancel₀ hs, mul_one]
          rw [pow_add, pow_one, mul_inv_rev, mul_comm t J, e]
      _ = 1 := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ hs), inv_mul_cancel₀ (pow_ne_zero _ hlam), mul_one]
  exact ⟨J, K, t, s, sInv, hJK, hJcop, hs, hsJ, hsInvK, hc1, hc2⟩

theorem isomN_one {F : Type} [Field F] {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    IsomN 1 lam mu := by
  set s : F := mu * lam⁻¹ with hs_def
  set sInv : F := lam * mu⁻¹ with hsInv_def
  have hs : s ≠ 0 := by
    rw [hs_def]; exact mul_ne_zero hmu (inv_ne_zero hlam)
  have hsJ : s ^ 1 * lam ^ 1 = mu := by
    rw [hs_def, pow_one, pow_one, mul_assoc, inv_mul_cancel₀ hlam, mul_one]
  have hsInvK : sInv ^ 1 * mu ^ 1 = lam := by
    rw [hsInv_def, pow_one, pow_one, mul_assoc, inv_mul_cancel₀ hmu, mul_one]
  have hc1 : sInv * s ^ 1 * lam ^ 0 = 1 := by
    rw [hsInv_def, hs_def, pow_one, pow_zero, mul_one]
    calc (lam * mu⁻¹) * (mu * lam⁻¹) = (lam * lam⁻¹) * (mu⁻¹ * mu) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hlam, inv_mul_cancel₀ hmu, mul_one]
  have hc2 : s * sInv ^ 1 * mu ^ 0 = 1 := by
    rw [hs_def, hsInv_def, pow_one, pow_zero, mul_one]
    calc (mu * lam⁻¹) * (lam * mu⁻¹) = (mu * mu⁻¹) * (lam⁻¹ * lam) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hmu, inv_mul_cancel₀ hlam, mul_one]
  have hJK1 : 1 * 1 = 1 + 1 * 0 := by norm_num
  refine ⟨phiBEquiv s sInv hs 1 1 0 one_pos hJK1 hsJ hsInvK hc1 hc2, fun x y => ?_⟩
  have hrep : ∀ z : QAlg F 1 mu, repOf 1 mu z = Polynomial.C ((repOf 1 mu z).coeff 0) := by
    intro z
    apply Polynomial.eq_C_of_natDegree_eq_zero
    exact Nat.lt_one_iff.mp (repOf_natDegree_lt one_pos mu z)
  have hphi : ∀ z : QAlg F 1 mu,
      phiBEquiv s sInv hs 1 1 0 one_pos hJK1 hsJ hsInvK hc1 hc2 z
        = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 1 - Polynomial.C lam}) (repOf 1 mu z) := by
    intro z
    conv_lhs => rw [← repOf_spec 1 mu z]
    rw [phiBEquiv_apply_mk, hrep z, Polynomial.C_comp]
  have hR : hamW 1 mu (x - y) = (repOf 1 mu (x - y)).support.card := by
    conv_lhs => rw [← repOf_spec 1 mu (x - y)]
    exact hamW_mk_of_natDegree_lt one_pos (repOf_natDegree_lt one_pos mu (x - y))
  rw [← map_sub, hphi (x - y),
    hamW_mk_of_natDegree_lt one_pos (repOf_natDegree_lt one_pos mu (x - y)), hR]

theorem IsomN.of_iii' {F : Type} [Field F] [Fintype F] {n : ℕ} {lam mu : F} (hn : 0 < n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) {k : ℕ} (hkcop : Nat.Coprime k n)
    (a : F) (ha : a ≠ 0) (h : a ^ n * lam = mu ^ k) : IsomN n lam mu := by
  by_cases hn1 : n = 1
  · subst hn1; exact isomN_one hlam hmu
  · have hn2 : 1 < n := by omega
    obtain ⟨J, K, t, s, sInv, hJK, hJcop, hs, hsJ, hsInvK, hc1, hc2⟩ :=
      exists_phiB_params hn2 hlam hmu hkcop a ha h
    refine ⟨phiBEquiv s sInv hs J K t hn hJK hsJ hsInvK hc1 hc2, fun x y => ?_⟩
    rw [← map_sub]
    exact hamW_phiBEquiv hn hlam s sInv hs J K t hJK hJcop hsJ hsInvK hc1 hc2 (x - y)

theorem thm_ii_imp_iii' {F : Type} [Field F] [Fintype F] {ξ : F} (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) {n : ℕ} (hn : 0 < n)
    {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hib : Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n}
      = Subgroup.closure {Units.mk0 mu hmu, (Units.mk0 ξ hξ) ^ n}) :
    ∃ k a, 0 < k ∧ Nat.Coprime k n ∧ a ≠ 0 ∧ a ^ n * lam = mu ^ k ∧
      ∃ φ : QAlg F n (mu ^ k) ≃ₐ[F] QAlg F n lam,
        (∀ p, φ (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C (mu ^ k)}) p)
          = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
            (p.comp (Polynomial.C a * Polynomial.X)))
        ∧ ∀ x y, hamW n lam (φ x - φ y) = hamW n (mu ^ k) (x - y) := by
  by_cases hn1 : n = 1
  · subst hn1
    have ha1 : mu * lam⁻¹ ≠ 0 := mul_ne_zero hmu (inv_ne_zero hlam)
    have h1eq : (mu * lam⁻¹) ^ 1 * lam = mu ^ 1 := by
      rw [pow_one, pow_one, mul_assoc, inv_mul_cancel₀ hlam, mul_one]
    refine ⟨1, mu * lam⁻¹, one_pos, Nat.coprime_one_left 1, ha1, h1eq,
      phiAEquiv (mu * lam⁻¹) ha1 h1eq, fun p => phiAEquiv_apply_mk _ _ _ p, fun x y => ?_⟩
    rw [← map_sub]
    exact hamW_phiAEquiv one_pos _ _ _ (x - y)
  · have hn2 : 1 < n := by omega
    classical
    set ξu : Fˣ := Units.mk0 ξ hξ with hξu_def
    obtain ⟨a, haF⟩ := hgen lam hlam
    obtain ⟨b, hbF⟩ := hgen mu hmu
    have hu_lam : Units.mk0 lam hlam = ξu ^ a := by
      apply Units.ext
      rw [hξu_def]
      simp [Units.val_pow_eq_pow_val, haF]
    have hu_mu : Units.mk0 mu hmu = ξu ^ b := by
      apply Units.ext
      rw [hξu_def]
      simp [Units.val_pow_eq_pow_val, hbF]
    have hord : orderOf ξu = Fintype.card F - 1 := orderOf_mk0_of_generates hξ hgen
    set N : ℕ := Fintype.card F - 1 with hN_def
    have hNpos : 0 < N := by
      rw [hN_def]
      have hcard : 1 < Fintype.card F := Fintype.one_lt_card
      omega
    set d : ℕ := Nat.gcd n N with hd_def
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_right n hNpos
    have hdvdN : d ∣ N := Nat.gcd_dvd_right n N
    have hdvd_n : d ∣ n := Nat.gcd_dvd_left n N
    have hclosure : ∀ (u : Fˣ) (e : ℕ), u = ξu ^ e →
        Subgroup.closure {u, ξu ^ n}
          = Subgroup.zpowers (ξu ^ ((Nat.gcd e n : ℕ) : ℤ)) := by
      intro u e hu
      rw [hu]
      have hset : ({ξu ^ e, ξu ^ n} : Set Fˣ) = {ξu ^ e} ∪ {ξu ^ n} := by
        ext x; simp [or_comm]
      rw [hset, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
        ← Subgroup.zpowers_eq_closure, ← zpow_natCast, ← zpow_natCast,
        Subgroup.zpowers_zpow_sup, Int.gcd_natCast_natCast]
    have hib' := hib
    rw [hclosure _ _ hu_lam, hclosure _ _ hu_mu] at hib'
    have hgcd_eq : Nat.gcd a d = Nat.gcd b d := by
      have h := (Subgroup.zpowers_eq_zpowers_iff' ξu ((Nat.gcd a n : ℕ) : ℤ)
        ((Nat.gcd b n : ℕ) : ℤ)).mp hib'
      rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hord] at h
      rw [Nat.gcd_assoc a n N, Nat.gcd_assoc b n N] at h
      exact h
    set g0 : ℕ := Nat.gcd a d with hg0_def
    have hg0pos : 0 < g0 := Nat.gcd_pos_of_pos_right a hdpos
    have hg0a : g0 ∣ a := Nat.gcd_dvd_left a d
    have hg0b_eq : Nat.gcd b d = g0 := hgcd_eq.symm
    have hg0b : g0 ∣ b := hgcd_eq.symm ▸ Nat.gcd_dvd_left b d
    have hg0d : g0 ∣ d := Nat.gcd_dvd_right a d
    set a1 : ℕ := a / g0 with ha1_def
    set b1 : ℕ := b / g0 with hb1_def
    set d0 : ℕ := d / g0 with hd0_def
    have ha_eq : a = g0 * a1 := (Nat.mul_div_cancel' hg0a).symm
    have hb_eq : b = g0 * b1 := (Nat.mul_div_cancel' hg0b).symm
    have hd_eq : d = g0 * d0 := (Nat.mul_div_cancel' hg0d).symm
    have hd0pos : 0 < d0 := Nat.div_pos (Nat.le_of_dvd hdpos hg0d) hg0pos
    have ha1cop : Nat.Coprime a1 d0 := by
      have h := Nat.coprime_div_gcd_div_gcd (m := a) (n := d)
        (Nat.gcd_pos_of_pos_right a hdpos)
      exact h
    have hb1cop : Nat.Coprime b1 d0 := by
      have h := Nat.coprime_div_gcd_div_gcd (m := b) (n := d)
        (Nat.gcd_pos_of_pos_right b hdpos)
      rw [hg0b_eq] at h
      exact h
    haveI : NeZero d0 := ⟨Nat.pos_iff_ne_zero.mp hd0pos⟩
    set u1 : (ZMod d0)ˣ := ZMod.unitOfCoprime b1 hb1cop with hu1_def
    set w : ZMod d0 := (a1 : ZMod d0) * ((u1⁻¹ : (ZMod d0)ˣ) : ZMod d0) with hw_def
    set k0' : ℕ := w.val with hk0'_def
    have hk0cop : Nat.Coprime k0' d0 := by
      rw [← ZMod.isUnit_iff_coprime]
      have hcast : ((k0' : ℕ) : ZMod d0) = w := by
        rw [hk0'_def]; exact ZMod.natCast_zmod_val _
      rw [hcast, hw_def]
      exact IsUnit.mul ((ZMod.isUnit_iff_coprime a1 d0).mpr ha1cop) (Units.isUnit _)
    obtain ⟨k', hk'lt, hk'cop, hk'mod⟩ := exists_coprime_modEq_of_dvd (d := d0) (n := d)
      (k0 := k0') (by rw [hd_eq]; exact ⟨g0, mul_comm g0 d0⟩) hdpos hk0cop
    have hk'b1 : k' * b1 ≡ a1 [MOD d0] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have hcastk' : ((k' : ℕ) : ZMod d0) = w := by
        have h1 : ((k' : ℕ) : ZMod d0) = ((k0' : ℕ) : ZMod d0) :=
          (ZMod.natCast_eq_natCast_iff k' k0' d0).mpr hk'mod
        rw [h1, hk0'_def]; exact ZMod.natCast_zmod_val _
      have hu1coe : ((u1 : (ZMod d0)ˣ) : ZMod d0) = (b1 : ZMod d0) :=
        ZMod.coe_unitOfCoprime b1 hb1cop
      calc (((k' * b1 : ℕ)) : ZMod d0) = (k' : ZMod d0) * (b1 : ZMod d0) := by
            exact_mod_cast rfl
        _ = (a1 : ZMod d0) * (((u1⁻¹ : (ZMod d0)ˣ) : ZMod d0)
              * ((u1 : (ZMod d0)ˣ) : ZMod d0)) := by
            rw [hcastk', hw_def, ← hu1coe]; ring
        _ = (a1 : ZMod d0) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hk'b : k' * b ≡ a [MOD d] := by
      have h1 : ((k' * b1 : ℕ) : ℤ) ≡ ((a1 : ℕ) : ℤ) [ZMOD (d0 : ℤ)] := by
        exact_mod_cast hk'b1
      have hdvdi : (d0 : ℤ) ∣ ((k' * b1 : ℕ) : ℤ) - ((a1 : ℕ) : ℤ) :=
        (Int.modEq_iff_dvd).mp h1.symm
      have hdvdi2 : (d : ℤ) ∣ ((k' * b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
        have hdZ : (d : ℤ) = (g0 : ℤ) * (d0 : ℤ) := by exact_mod_cast hd_eq
        rw [hdZ]
        have e : ((k' * b : ℕ) : ℤ) - ((a : ℕ) : ℤ)
            = (g0 : ℤ) * (((k' * b1 : ℕ) : ℤ) - ((a1 : ℕ) : ℤ)) := by
          rw [ha_eq, hb_eq]; push_cast; ring
        rw [e]; exact mul_dvd_mul_left _ hdvdi
      have h2 : ((a : ℕ) : ℤ) ≡ ((k' * b : ℕ) : ℤ) [ZMOD (d : ℤ)] :=
        (Int.modEq_iff_dvd).mpr hdvdi2
      have h4 : a ≡ k' * b [MOD d] := by exact_mod_cast h2
      exact h4.symm
    obtain ⟨k, hklt, hkcop, hkmod⟩ := exists_coprime_modEq_of_dvd (d := d) (n := n)
      (k0 := k') hdvd_n hn hk'cop
    have hkpos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk_eq
      have hn1' : n = 1 := by simpa using hkcop
      omega
    have hkb : k * b ≡ a [MOD d] := (hkmod.mul_right b).trans hk'b
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (a : ℤ) = ((k * b : ℕ) : ℤ) + (d : ℤ) * z := by
      have h1 : ((k * b : ℕ) : ℤ) ≡ ((a : ℕ) : ℤ) [ZMOD (d : ℤ)] := by
        exact_mod_cast hkb
      have hdvdi : (d : ℤ) ∣ ((a : ℕ) : ℤ) - ((k * b : ℕ) : ℤ) :=
        (Int.modEq_iff_dvd).mp h1
      obtain ⟨z, hz⟩ := hdvdi
      exact ⟨z, by linarith⟩
    have hlam_eq : Units.mk0 lam hlam = (Units.mk0 mu hmu) ^ k * (ξu ^ d) ^ z := by
      calc Units.mk0 lam hlam = ξu ^ ((a : ℤ)) := by
            rw [hu_lam]; exact (zpow_natCast ξu a).symm
        _ = ξu ^ (((k * b : ℕ)) : ℤ) * ξu ^ ((d : ℤ) * z) := by rw [hz, zpow_add]
        _ = (Units.mk0 mu hmu) ^ k * (ξu ^ d) ^ z := by
            have hf1 : ξu ^ (((k * b : ℕ)) : ℤ) = (ξu ^ b) ^ k := by
              rw [show (((k * b : ℕ)) : ℤ) = (b : ℤ) * (k : ℤ) by push_cast; ring,
                zpow_mul, zpow_natCast, zpow_natCast]
            have hf2 : ξu ^ ((d : ℤ) * z) = (ξu ^ d) ^ z := by
              rw [zpow_mul, zpow_natCast]
            rw [hf1, hf2, ← hu_mu]
    have hzz : Subgroup.zpowers (ξu ^ ((d : ℤ))) = Subgroup.zpowers (ξu ^ ((n : ℤ))) := by
      apply (Subgroup.zpowers_eq_zpowers_iff' ξu (d : ℤ) (n : ℤ)).mpr
      rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hord]
      have hgcd_d : Nat.gcd d N = d :=
        Nat.dvd_antisymm (Nat.gcd_dvd_left d N) (Nat.dvd_gcd dvd_rfl hdvdN)
      rw [hgcd_d]
    obtain ⟨w, hw⟩ : ∃ w : ℤ, (ξu ^ n) ^ w = (ξu ^ d) ^ z := by
      have hmem : (ξu ^ d) ^ z ∈ Subgroup.zpowers (ξu ^ n) := by
        have h1 : ξu ^ ((d : ℤ)) ∈ Subgroup.zpowers (ξu ^ ((n : ℤ))) := by
          rw [← hzz]; exact Subgroup.mem_zpowers _
        have h2 : (ξu ^ ((d : ℤ))) ^ z ∈ Subgroup.zpowers (ξu ^ ((n : ℤ))) :=
          Subgroup.zpow_mem _ h1 z
        rwa [zpow_natCast, zpow_natCast] at h2
      exact Subgroup.mem_zpowers_iff.mp hmem
    set a0u : Fˣ := (ξu ^ w)⁻¹ with ha0u_def
    have hunit_eq : a0u ^ n * Units.mk0 lam hlam = (Units.mk0 mu hmu) ^ k := by
      have e : (ξu ^ w) ^ n = (ξu ^ n) ^ w := by
        rw [← zpow_natCast, zpow_comm, zpow_natCast]
      calc a0u ^ n * Units.mk0 lam hlam
          = ((ξu ^ n) ^ w)⁻¹ * ((Units.mk0 mu hmu) ^ k * (ξu ^ n) ^ w) := by
            rw [ha0u_def, inv_pow, e, hlam_eq, ← hw]
        _ = (Units.mk0 mu hmu) ^ k := by
            rw [mul_comm ((Units.mk0 mu hmu) ^ k) ((ξu ^ n) ^ w), ← mul_assoc,
              inv_mul_cancel, one_mul]
    set a0 : F := (a0u : F) with ha0_def
    have ha0 : a0 ≠ 0 := Units.ne_zero a0u
    have hfield_eq : a0 ^ n * lam = mu ^ k := by
      have hcoe := congrArg (fun u : Fˣ => (u : F)) hunit_eq
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] at hcoe
      exact hcoe
    refine ⟨k, a0, hkpos, hkcop, ha0, hfield_eq, phiAEquiv a0 ha0 hfield_eq,
      fun p => phiAEquiv_apply_mk a0 ha0 hfield_eq p, fun x y => ?_⟩
    rw [← map_sub]
    exact hamW_phiAEquiv hn a0 ha0 hfield_eq (x - y)

theorem exists_prod_pow_of_monic_dvd_prod_pow {F : Type} [Field F] {ι : Type}
    (s : Finset ι) (P : ι → Polynomial F)
    (hPmonic : ∀ i ∈ s, (P i).Monic) (hPirr : ∀ i ∈ s, Irreducible (P i))
    (hPdistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ≠ P j) (N : ℕ)
    {g : Polynomial F} (hg : g.Monic) (hdvd : g ∣ ∏ i ∈ s, (P i) ^ N) :
    ∃ e : ι → ℕ, (∀ i ∈ s, e i ≤ N) ∧ g = ∏ i ∈ s, (P i) ^ (e i) := by
  classical
  have hg0 : g ≠ 0 := hg.ne_zero
  have hprod0 : (∏ i ∈ s, (P i) ^ N) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero N (hPmonic i hi).ne_zero)
  have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    hg0 hprod0).mp hdvd
  have hnorm : UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, (P i) ^ N)
      = s.val.bind (fun i => Multiset.replicate N (P i)) := by
    have eprod : (∏ i ∈ s, (P i) ^ N)
        = (s.val.bind (fun i => Multiset.replicate N (P i))).prod := by
      rw [Multiset.prod_bind]
      simp only [Multiset.prod_replicate]
      rfl
    rw [eprod, UniqueFactorizationMonoid.normalizedFactors_prod_eq _ (fun x hx => ?_),
      Multiset.map_bind]
    · apply Multiset.bind_congr
      intro i hi
      rw [Multiset.map_replicate, Polynomial.Monic.normalize_eq_self (hPmonic i hi)]
    · obtain ⟨i, hi, hxi⟩ := Multiset.mem_bind.mp hx
      rw [Multiset.mem_replicate] at hxi
      obtain ⟨-, rfl⟩ := hxi
      exact hPirr i hi
  set e : ι → ℕ := fun i =>
    Multiset.count (P i) (UniqueFactorizationMonoid.normalizedFactors g) with he_def
  have hcountRHS : ∀ i ∈ s,
      Multiset.count (P i) (s.val.bind (fun j => Multiset.replicate N (P j))) = N := by
    intro i hi
    rw [Multiset.count_bind]
    show (∑ j ∈ s, Multiset.count (P i) (Multiset.replicate N (P j))) = N
    rw [Finset.sum_eq_single i]
    · rw [Multiset.count_replicate]; simp
    · intro j hj hji
      rw [Multiset.count_replicate]
      simp [hPdistinct j hj i hi hji]
    · intro hnot; exact absurd hi hnot
  have he_le : ∀ i ∈ s, e i ≤ N := by
    intro i hi
    have hcle := Multiset.count_le_of_le (P i) hle
    rw [hnorm, hcountRHS i hi] at hcle
    exact hcle
  have hnormg_eq : UniqueFactorizationMonoid.normalizedFactors g
      = s.val.bind (fun i => Multiset.replicate (e i) (P i)) := by
    refine Multiset.ext.mpr ?_
    intro x
    rw [Multiset.count_bind]
    by_cases hx : ∃ i ∈ s, x = P i
    · obtain ⟨i, hi, rfl⟩ := hx
      show Multiset.count (P i) (UniqueFactorizationMonoid.normalizedFactors g)
        = ∑ j ∈ s, Multiset.count (P i) (Multiset.replicate (e j) (P j))
      rw [Finset.sum_eq_single i]
      · rw [Multiset.count_replicate]; simp [he_def]
      · intro j hj hji
        rw [Multiset.count_replicate]
        simp [hPdistinct j hj i hi hji]
      · intro hnot; exact absurd hi hnot
    · have hcount0 : Multiset.count x (UniqueFactorizationMonoid.normalizedFactors g) = 0 := by
        by_contra hc
        have hmem : x ∈ UniqueFactorizationMonoid.normalizedFactors g :=
          Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)
        have hmem2 : x ∈ UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ s, (P i) ^ N) :=
          Multiset.mem_of_le hle hmem
        rw [hnorm, Multiset.mem_bind] at hmem2
        obtain ⟨i, hi, hxi⟩ := hmem2
        rw [Multiset.mem_replicate] at hxi
        exact hx ⟨i, hi, hxi.2⟩
      rw [hcount0]
      show (0 : ℕ) = ∑ j ∈ s, Multiset.count x (Multiset.replicate (e j) (P j))
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Multiset.count_replicate]
      exact if_neg (fun h => hx ⟨j, hj, h.symm⟩)
  have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors g).prod
      = ∏ i ∈ s, (P i) ^ (e i) := by
    rw [hnormg_eq, Multiset.prod_bind]
    simp only [Multiset.prod_replicate, Finset.prod]
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hg0
  rw [hprod_eq] at hassoc
  exact ⟨e, he_le, (Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic s _ (fun i hi => (hPmonic i hi).pow (e i))) hg hassoc).symm⟩

theorem prod_comp_eq {F : Type} [Field F] {ι : Type} (M : Finset ι) (f : ι → Polynomial F)
    (q : Polynomial F) :
    (∏ i ∈ M, f i).comp q = ∏ i ∈ M, (f i).comp q := by
  classical
  induction M using Finset.induction with
  | empty => simp [Polynomial.one_comp]
  | insert g M hg ih =>
    rw [Finset.prod_insert hg, Finset.prod_insert hg, Polynomial.mul_comp, ih]

theorem isUnit_comp {F : Type} [Field F] (q p : Polynomial F) (h : IsUnit p) :
    IsUnit (p.comp q) := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [Polynomial.C_comp]
  exact Polynomial.isUnit_C.mpr hc

theorem irreducible_comp_C_mul_X {F : Type} [Field F] {a : F} (ha : a ≠ 0)
    {g : Polynomial F} (hg : Irreducible g) :
    Irreducible (g.comp (Polynomial.C a * Polynomial.X)) := by
  constructor
  · intro hunit
    have h2 : IsUnit ((g.comp (Polynomial.C a * Polynomial.X)).comp
        (Polynomial.C a⁻¹ * Polynomial.X)) :=
      isUnit_comp _ _ hunit
    rw [Polynomial.comp_assoc, comp_C_mul_X_C_inv_mul_X ha, Polynomial.comp_X] at h2
    exact hg.not_isUnit h2
  · intro u v huv
    have h2 : g = (u.comp (Polynomial.C a⁻¹ * Polynomial.X))
        * (v.comp (Polynomial.C a⁻¹ * Polynomial.X)) := by
      have h3 := congrArg (fun p => p.comp (Polynomial.C a⁻¹ * Polynomial.X)) huv
      rw [Polynomial.comp_assoc, comp_C_mul_X_C_inv_mul_X ha, Polynomial.comp_X,
        Polynomial.mul_comp] at h3
      exact h3
    rcases hg.isUnit_or_isUnit h2 with hu | hv
    · left
      have h4 : IsUnit ((u.comp (Polynomial.C a⁻¹ * Polynomial.X)).comp
          (Polynomial.C a * Polynomial.X)) :=
        isUnit_comp _ _ hu
      rwa [Polynomial.comp_assoc, comp_C_inv_mul_X_C_mul_X ha, Polynomial.comp_X] at h4
    · right
      have h4 : IsUnit ((v.comp (Polynomial.C a⁻¹ * Polynomial.X)).comp
          (Polynomial.C a * Polynomial.X)) :=
        isUnit_comp _ _ hv
      rwa [Polynomial.comp_assoc, comp_C_inv_mul_X_C_mul_X ha, Polynomial.comp_X] at h4

theorem dvd_of_C_mul_dvd {F : Type} [Field F] {c : F} (hc : c ≠ 0)
    {g p : Polynomial F} (h : g ∣ Polynomial.C c * p) : g ∣ p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨Polynomial.C c⁻¹ * q, ?_⟩
  calc p = Polynomial.C c⁻¹ * (Polynomial.C c * p) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul]
    _ = g * (Polynomial.C c⁻¹ * q) := by rw [hq]; ring

theorem prod_pow_eq_C_mul_prod_normalize_pow {F : Type} [Field F] [DecidableEq F] {ι : Type}
    (s : Finset ι) (P : ι → Polynomial F) (hP0 : ∀ i ∈ s, P i ≠ 0) (e : ι → ℕ) :
    ∏ i ∈ s, (P i) ^ (e i)
      = Polynomial.C (∏ i ∈ s, (P i).leadingCoeff ^ (e i))
        * ∏ i ∈ s, (normalize (P i)) ^ (e i) := by
  classical
  have hfactor : ∀ i ∈ s, (P i) ^ (e i)
      = Polynomial.C ((P i).leadingCoeff ^ (e i)) * (normalize (P i)) ^ (e i) := by
    intro i _
    have h := Polynomial.leadingCoeff_mul_normalize (P i)
    calc (P i) ^ (e i) = (Polynomial.C (P i).leadingCoeff * normalize (P i)) ^ (e i) := by
          rw [h]
      _ = Polynomial.C ((P i).leadingCoeff ^ (e i)) * (normalize (P i)) ^ (e i) := by
          rw [mul_pow, ← Polynomial.C_pow]
  calc ∏ i ∈ s, (P i) ^ (e i)
      = ∏ i ∈ s, (Polynomial.C ((P i).leadingCoeff ^ (e i)) * (normalize (P i)) ^ (e i)) :=
        Finset.prod_congr rfl hfactor
    _ = Polynomial.C (∏ i ∈ s, (P i).leadingCoeff ^ (e i))
          * ∏ i ∈ s, (normalize (P i)) ^ (e i) := by
        rw [Finset.prod_mul_distrib]
        congr 1
        exact (map_prod Polynomial.C _ s).symm

theorem X_pow_sub_C_eq_C_mul_prod_comp_pow {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {n' s : ℕ} {M : Finset (Polynomial F)}
    (hdecomp : Polynomial.X ^ n' - 1 = ∏ g ∈ M, g)
    {a lam : F} (h : a ^ (n' * p ^ s) * lam = 1) :
    Polynomial.X ^ (n' * p ^ s) - Polynomial.C lam
      = Polynomial.C lam * ∏ g ∈ M, (g.comp (Polynomial.C a * Polynomial.X)) ^ (p ^ s) := by
  have step1 : (Polynomial.C a * Polynomial.X) ^ n' - 1
      = ∏ g ∈ M, g.comp (Polynomial.C a * Polynomial.X) := by
    have e1 : Polynomial.comp (Polynomial.X ^ n' - 1) (Polynomial.C a * Polynomial.X)
        = ∏ g ∈ M, g.comp (Polynomial.C a * Polynomial.X) := by
      rw [hdecomp, prod_comp_eq]
    rwa [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp] at e1
  calc Polynomial.X ^ (n' * p ^ s) - Polynomial.C lam
      = Polynomial.C lam * ((Polynomial.C a * Polynomial.X) ^ n' - 1) ^ (p ^ s) := by
        rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_pow, ← Polynomial.C_pow, mul_sub,
          ← mul_assoc, ← Polynomial.C_mul,
          show lam * a ^ (n' * p ^ s) = 1 from by rw [mul_comm]; exact h,
          Polynomial.C_1, one_mul, mul_one]
    _ = Polynomial.C lam * (∏ g ∈ M, g.comp (Polynomial.C a * Polynomial.X)) ^ (p ^ s) := by
        rw [step1]
    _ = Polynomial.C lam * ∏ g ∈ M, (g.comp (Polynomial.C a * Polynomial.X)) ^ (p ^ s) := by
        rw [← Finset.prod_pow]

theorem exists_C_mul_prod_comp_pow_of_monic_dvd {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {n' s : ℕ} {M : Finset (Polynomial F)}
    (hdecomp : Polynomial.X ^ n' - 1 = ∏ g ∈ M, g)
    (hMmonic : ∀ g ∈ M, g.Monic) (hMirr : ∀ g ∈ M, Irreducible g)
    {a lam : F} (ha : a ≠ 0) (hlam : lam ≠ 0) (h : a ^ (n' * p ^ s) * lam = 1)
    {g : Polynomial F} (hg : g.Monic)
    (hdvd : g ∣ Polynomial.X ^ (n' * p ^ s) - Polynomial.C lam) :
    ∃ (c : F) (e : Polynomial F → ℕ), c ≠ 0 ∧ (∀ h ∈ M, e h ≤ p ^ s)
      ∧ g = Polynomial.C c * ∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)) ^ (e h) := by
  classical
  have hfact := X_pow_sub_C_eq_C_mul_prod_comp_pow hdecomp h
  have hcomp_ne : ∀ g ∈ M, g.comp (Polynomial.C a * Polynomial.X) ≠ 0 := by
    intro g hg h0
    have e1 : g = (g.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C a⁻¹ * Polynomial.X) := by
      rw [Polynomial.comp_assoc, comp_C_mul_X_C_inv_mul_X ha, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at e1
    exact (hMirr g hg).ne_zero e1
  have hP'monic : ∀ g ∈ M, (normalize (g.comp (Polynomial.C a * Polynomial.X))).Monic :=
    fun g hg => Polynomial.monic_normalize (hcomp_ne g hg)
  have hP'irr : ∀ g ∈ M, Irreducible (normalize (g.comp (Polynomial.C a * Polynomial.X))) :=
    fun g hg => (normalize_associated _).irreducible_iff.mpr
      (irreducible_comp_C_mul_X ha (hMirr g hg))
  have hP'distinct : ∀ g₁ ∈ M, ∀ g₂ ∈ M, g₁ ≠ g₂ →
      normalize (g₁.comp (Polynomial.C a * Polynomial.X))
        ≠ normalize (g₂.comp (Polynomial.C a * Polynomial.X)) := by
    intro g₁ hg₁ g₂ hg₂ hne heq
    have hassoc1 : Associated (g₁.comp (Polynomial.C a * Polynomial.X))
        (g₂.comp (Polynomial.C a * Polynomial.X)) := by
      have h1 : Associated (normalize (g₁.comp (Polynomial.C a * Polynomial.X)))
          (normalize (g₂.comp (Polynomial.C a * Polynomial.X))) := by
        rw [heq]
      exact (normalize_associated _).symm.trans (h1.trans (normalize_associated _))
    have hassoc2 : Associated g₁ g₂ := by
      obtain ⟨u, hu⟩ := hassoc1
      obtain ⟨c, hc, hc_eq⟩ := Polynomial.isUnit_iff.mp (isUnit_comp _ _ u.isUnit)
      obtain ⟨v, hv⟩ := Polynomial.isUnit_C.mpr hc
      refine ⟨v, ?_⟩
      have e1 : g₁ = (g₁.comp (Polynomial.C a * Polynomial.X)).comp
          (Polynomial.C a⁻¹ * Polynomial.X) := by
        rw [Polynomial.comp_assoc, comp_C_mul_X_C_inv_mul_X ha, Polynomial.comp_X]
      have e2 : g₂ = (g₂.comp (Polynomial.C a * Polynomial.X)).comp
          (Polynomial.C a⁻¹ * Polynomial.X) := by
        rw [Polynomial.comp_assoc, comp_C_mul_X_C_inv_mul_X ha, Polynomial.comp_X]
      calc g₁ * (v : Polynomial F)
          = ((g₁.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C a⁻¹ * Polynomial.X))
            * ((u : Polynomial F).comp (Polynomial.C a⁻¹ * Polynomial.X)) := by
            rw [← e1, ← hc_eq, ← hv]
        _ = (g₂.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C a⁻¹ * Polynomial.X) := by
            rw [← Polynomial.mul_comp, hu]
        _ = g₂ := e2.symm
    exact hne (Polynomial.eq_of_monic_of_associated (hMmonic g₁ hg₁) (hMmonic g₂ hg₂) hassoc2)
  have hconv := prod_pow_eq_C_mul_prod_normalize_pow M
    (fun h => h.comp (Polynomial.C a * Polynomial.X)) hcomp_ne (fun _ => p ^ s)
  have heq : Polynomial.X ^ (n' * p ^ s) - Polynomial.C lam
      = Polynomial.C (lam * ∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)).leadingCoeff ^ (p ^ s))
        * ∏ h ∈ M, (normalize (h.comp (Polynomial.C a * Polynomial.X))) ^ (p ^ s) := by
    rw [hfact, hconv, ← mul_assoc, ← Polynomial.C_mul]
  rw [heq] at hdvd
  have hdvdP' : g ∣ ∏ h ∈ M, (normalize (h.comp (Polynomial.C a * Polynomial.X))) ^ (p ^ s) :=
    dvd_of_C_mul_dvd (mul_ne_zero hlam (Finset.prod_ne_zero_iff.mpr
      (fun h hh => pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr (hcomp_ne h hh))))) hdvd
  obtain ⟨e, he_le, hg_eq⟩ := exists_prod_pow_of_monic_dvd_prod_pow M
    (fun h => normalize (h.comp (Polynomial.C a * Polynomial.X)))
    hP'monic hP'irr hP'distinct (p ^ s) hg hdvdP'
  have hconv_e := prod_pow_eq_C_mul_prod_normalize_pow M
    (fun h => h.comp (Polynomial.C a * Polynomial.X)) hcomp_ne e
  have hprod_ne : (∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)).leadingCoeff ^ (e h)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr
      (fun h hh => pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr (hcomp_ne h hh)))
  refine ⟨(∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)).leadingCoeff ^ (e h))⁻¹, e,
    inv_ne_zero hprod_ne, he_le, ?_⟩
  calc g = Polynomial.C ((∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)).leadingCoeff
          ^ (e h))⁻¹)
        * (Polynomial.C (∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)).leadingCoeff ^ (e h))
          * g) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hprod_ne, Polynomial.C_1, one_mul]
    _ = Polynomial.C ((∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)).leadingCoeff
          ^ (e h))⁻¹)
        * ∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)) ^ (e h) := by
        rw [hg_eq, ← hconv_e]

theorem Subgroup.zpowers_mk0_eq_top {F : Type} [Field F] {ξ : F} (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) :
    Subgroup.zpowers (Units.mk0 ξ hξ) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro u
  obtain ⟨i, hi⟩ := hgen (u : F) (Units.ne_zero u)
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(i : ℤ), ?_⟩
  apply Units.ext
  simp [hi]

theorem exists_nat_pow_eq_of_mem_zpowers {G : Type} [Group G] [Finite G] {g u : G}
    (h : u ∈ Subgroup.zpowers g) : ∃ i : ℕ, g ^ i = u := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
  have hone : (orderOf g : ℤ) ≠ 0 := by
    exact_mod_cast (orderOf_pos g).ne'
  refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
  have h1 : g ^ ((k % (orderOf g : ℤ)).toNat : ℤ) = g ^ k := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k hone), zpow_mod_orderOf]
  rw [← zpow_natCast, h1, hk]

theorem isPrimitiveRoot_of_orderOf_eq {F : Type} [Field F] {ζ : F} (hζ : ζ ≠ 0)
    {k : ℕ} (hord : orderOf (Units.mk0 ζ hζ) = k) : IsPrimitiveRoot ζ k := by
  refine ⟨?_, ?_⟩
  · have h1 : (Units.mk0 ζ hζ) ^ k = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have h2 := congrArg (fun u : Fˣ => (u : F)) h1
    simpa [Units.val_pow_eq_pow_val, Units.val_mk0] using h2
  · intro l hl
    have h1 : (Units.mk0 ζ hζ) ^ l = 1 := by
      apply Units.ext
      simp [Units.val_pow_eq_pow_val, Units.val_mk0, hl]
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr h1

theorem closure_mk0_pair_eq_zpowers {F : Type} [Field F] {ξ : F} (hξ : ξ ≠ 0)
    (n : ℕ) (u : Fˣ) (e : ℕ) (hu : u = (Units.mk0 ξ hξ) ^ e) :
    Subgroup.closure {u, (Units.mk0 ξ hξ) ^ n}
      = Subgroup.zpowers ((Units.mk0 ξ hξ) ^ ((Nat.gcd e n : ℕ) : ℤ)) := by
  rw [hu]
  have hset : ({(Units.mk0 ξ hξ) ^ e, (Units.mk0 ξ hξ) ^ n} : Set Fˣ)
      = {(Units.mk0 ξ hξ) ^ e} ∪ {(Units.mk0 ξ hξ) ^ n} := by
    ext x; simp [or_comm]
  rw [hset, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
    ← Subgroup.zpowers_eq_closure, ← zpow_natCast, ← zpow_natCast,
    Subgroup.zpowers_zpow_sup, Int.gcd_natCast_natCast]

theorem gcd_pow_mul_pow_eq {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    {m t s u : ℕ} (hm : 0 < m) (hℓu : ℓ ^ u ∣ p ^ m - 1) (hℓu1 : ¬ ℓ ^ (u + 1) ∣ p ^ m - 1) :
    Nat.gcd (ℓ ^ t * p ^ s) (p ^ m - 1) = ℓ ^ (min t u) := by
  have hpprime : p.Prime := Fact.out
  have hℓprime : ℓ.Prime := Fact.out
  have hnotdvd : ¬ p ∣ p ^ m - 1 := by
    intro hpd
    have h1 : p ∣ 1 := by
      have h2 := Nat.dvd_sub (dvd_pow_self p (by omega : m ≠ 0)) hpd
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p hpprime.pos
      rwa [show p ^ m - (p ^ m - 1) = 1 by omega] at h2
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    have := hpprime.two_le
    omega
  have hcop_p : Nat.Coprime p (p ^ m - 1) := (Nat.Prime.coprime_iff_not_dvd hpprime).mpr hnotdvd
  have hdvd_left : ℓ ^ (min t u) ∣ Nat.gcd (ℓ ^ t * p ^ s) (p ^ m - 1) :=
    Nat.dvd_gcd (dvd_trans (pow_dvd_pow ℓ (min_le_left t u)) (dvd_mul_right _ _))
      (dvd_trans (pow_dvd_pow ℓ (min_le_right t u)) hℓu)
  have hdvd_right : Nat.gcd (ℓ ^ t * p ^ s) (p ^ m - 1) ∣ ℓ ^ (min t u) := by
    have hcop_gcd_p : Nat.Coprime (Nat.gcd (ℓ ^ t * p ^ s) (p ^ m - 1)) p :=
      (hcop_p.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm
    have hcop_gcd_ps : Nat.Coprime (Nat.gcd (ℓ ^ t * p ^ s) (p ^ m - 1)) (p ^ s) :=
      hcop_gcd_p.pow_right s
    have hdvdl : Nat.gcd (ℓ ^ t * p ^ s) (p ^ m - 1) ∣ ℓ ^ t :=
      hcop_gcd_ps.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
    obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow hℓprime).mp hdvdl
    have he_le_u : e ≤ u := by
      by_contra hcon
      push Not at hcon
      have h3 : ℓ ^ (u + 1) ∣ p ^ m - 1 :=
        dvd_trans (pow_dvd_pow ℓ hcon) (he_eq ▸ Nat.gcd_dvd_right _ _)
      exact hℓu1 h3
    rw [he_eq]
    exact pow_dvd_pow ℓ (le_min he_le he_le_u)
  exact Nat.dvd_antisymm hdvd_right hdvd_left

theorem X_pow_mul_sub_C_eq_C_mul_pow {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {n' s : ℕ} {a lam : F} (h : a ^ (n' * p ^ s) * lam = 1) :
    Polynomial.X ^ (n' * p ^ s) - Polynomial.C lam
      = Polynomial.C lam * ((Polynomial.C a * Polynomial.X) ^ n' - 1) ^ (p ^ s) := by
  rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_pow, ← Polynomial.C_pow, mul_sub,
    ← mul_assoc, ← Polynomial.C_mul,
    show lam * a ^ (n' * p ^ s) = 1 from by rw [mul_comm]; exact h,
    Polynomial.C_1, one_mul, mul_one]

theorem X_pow_sub_C_eq_prod_ii_b {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {ℓ t s m u j : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (hcard : Fintype.card F = p ^ m)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hjt : j ≤ t) (hju : j ≤ u)
    {ζ : F} (hζ0 : ζ ≠ 0) (hζord : orderOf (Units.mk0 ζ hζ0) = ℓ ^ u)
    {s' : ℕ} (hs'lt : s' < m) (hs'mod : s' ≡ s [MOD m])
    {k : ℕ} {a lam : F} (ha : a ≠ 0) (h : a ^ (ℓ ^ t * p ^ s) * lam = ζ ^ (k * ℓ ^ j)) :
    Polynomial.X ^ (ℓ ^ t * p ^ s) - Polynomial.C lam
      = ∏ i ∈ Finset.range (ℓ ^ j),
        (Polynomial.X ^ (ℓ ^ (t - j))
          - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹ * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s) := by
  have hpprime : p.Prime := Fact.out
  have hℓu' : ℓ ^ u ∣ p ^ m - 1 := by rwa [hcard] at hℓu
  have hdiv : m ∣ m - s' + s := by
    have h1 : ((m - s' + s : ℕ) : ℤ) ≡ 0 [ZMOD (m : ℤ)] := by
      have hcast : ((m - s' + s : ℕ) : ℤ) = (m : ℤ) - (s' : ℤ) + (s : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub (le_of_lt hs'lt)]
      rw [hcast]
      have h2 : (s : ℤ) ≡ (s' : ℤ) [ZMOD (m : ℤ)] := by exact_mod_cast hs'mod.symm
      have h3 : (m : ℤ) ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
      calc (m : ℤ) - (s' : ℤ) + (s : ℤ) ≡ 0 - (s' : ℤ) + (s' : ℤ) [ZMOD (m : ℤ)] :=
            ((h3.sub_right _).add h2)
        _ ≡ 0 [ZMOD (m : ℤ)] := by simp
    have h4 : (m : ℤ) ∣ ((m - s' + s : ℕ) : ℤ) := (Int.modEq_iff_dvd).mp (by simpa using h1.symm)
    exact_mod_cast h4
  have hpow_dvd : ℓ ^ u ∣ p ^ (m - s' + s) - 1 := by
    have hpm_dvd : p ^ m - 1 ∣ p ^ (m - s' + s) - 1 := by
      obtain ⟨q, hq⟩ := hdiv
      have h5 : ((p ^ m - 1 : ℕ) : ℤ) ∣ ((p ^ (m - s' + s) - 1 : ℕ) : ℤ) := by
        have e1 : ((p ^ m - 1 : ℕ) : ℤ) = (p : ℤ) ^ m - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow m p hpprime.pos)]; simp
        have e2 : ((p ^ (m - s' + s) - 1 : ℕ) : ℤ) = (p : ℤ) ^ (m - s' + s) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ p hpprime.pos)]; simp
        rw [e1, e2, hq, pow_mul]
        simpa using sub_dvd_pow_sub_pow ((p : ℤ) ^ m) (1 : ℤ) q
      exact_mod_cast h5
    exact dvd_trans hℓu' hpm_dvd
  have key_const : ∀ c : ℕ, ζ ^ (c * p ^ (m - s') * p ^ s) = ζ ^ c := by
    intro c
    have hζ1 : ζ ^ (p ^ (m - s' + s) - 1) = 1 := by
      have h1 : (Units.mk0 ζ hζ0) ^ (p ^ (m - s' + s) - 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [hζord]; exact hpow_dvd)
      have h2 := congrArg (fun u : Fˣ => (u : F)) h1
      simpa [Units.val_pow_eq_pow_val, Units.val_mk0] using h2
    have hP : 1 ≤ p ^ (m - s' + s) := Nat.one_le_pow _ p hpprime.pos
    have eexp : c * p ^ (m - s') * p ^ s = c + c * (p ^ (m - s' + s) - 1) := by
      have e1 : c * p ^ (m - s') * p ^ s = c * p ^ (m - s' + s) := by
        rw [mul_assoc, ← pow_add]
      rw [e1]
      have e2 : (1 : ℕ) + (p ^ (m - s' + s) - 1) = p ^ (m - s' + s) := Nat.add_sub_cancel' hP
      conv_lhs => rw [← e2]
      rw [mul_add, mul_one]
    rw [eexp, pow_add, mul_comm c (p ^ (m - s' + s) - 1), pow_mul, hζ1, one_pow,
      mul_one]
  have hζord_root : orderOf ((Units.mk0 ζ hζ0) ^ (ℓ ^ (u - j))) = ℓ ^ j := by
    rw [orderOf_pow, hζord]
    have hgcd : Nat.gcd (ℓ ^ u) (ℓ ^ (u - j)) = ℓ ^ (u - j) :=
      Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
        (Nat.dvd_gcd (pow_dvd_pow ℓ (by omega)) dvd_rfl)
    rw [hgcd]
    have e1 : ℓ ^ u = ℓ ^ (u - j) * ℓ ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hju]
    rw [e1, Nat.mul_div_cancel_left _ (pow_pos hℓ _)]
  have hprim : IsPrimitiveRoot (ζ ^ (ℓ ^ (u - j))) (ℓ ^ j) := by
    apply isPrimitiveRoot_of_orderOf_eq (pow_ne_zero _ hζ0)
    have h1 : Units.mk0 (ζ ^ (ℓ ^ (u - j))) (pow_ne_zero _ hζ0)
        = (Units.mk0 ζ hζ0) ^ (ℓ ^ (u - j)) := by
      apply Units.ext
      simp [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [h1]; exact hζord_root
  have hprod0 : (Polynomial.X ^ (ℓ ^ (t - j))) ^ (ℓ ^ j)
        - Polynomial.C ((ζ ^ (k * p ^ (m - s'))) ^ (ℓ ^ j))
      = ∏ i ∈ Finset.range (ℓ ^ j),
        (Polynomial.X ^ (ℓ ^ (t - j))
          - Polynomial.C (ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) := by
    have h0 := X_pow_sub_C_eq_prod hprim (α := ζ ^ (k * p ^ (m - s')))
      (a := (ζ ^ (k * p ^ (m - s'))) ^ (ℓ ^ j)) (pow_pos hℓ j) rfl
    have hcomp := congrArg (fun q => q.comp (Polynomial.X ^ (ℓ ^ (t - j)))) h0
    rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      prod_comp_eq] at hcomp
    rw [hcomp]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ← pow_mul,
      mul_comm (ℓ ^ (u - j)) i, ← pow_add]
  have step1 : Polynomial.X ^ (ℓ ^ t * p ^ s) - Polynomial.C (ζ ^ (k * ℓ ^ j))
      = ∏ i ∈ Finset.range (ℓ ^ j),
        (Polynomial.X ^ (ℓ ^ (t - j))
          - Polynomial.C (ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s) := by
    have eY : (((Polynomial.X : Polynomial F) ^ (ℓ ^ (t - j))) ^ (ℓ ^ j)) ^ (p ^ s)
        = Polynomial.X ^ (ℓ ^ t * p ^ s) := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjt]
    have eD : ((ζ ^ (k * p ^ (m - s'))) ^ (ℓ ^ j)) ^ (p ^ s) = ζ ^ (k * ℓ ^ j) := by
      have e_exp2 : (k * p ^ (m - s')) * (ℓ ^ j * p ^ s) = (k * ℓ ^ j) * p ^ (m - s') * p ^ s := by
        ring
      rw [← pow_mul, ← pow_mul, e_exp2]
      exact key_const (k * ℓ ^ j)
    calc Polynomial.X ^ (ℓ ^ t * p ^ s) - Polynomial.C (ζ ^ (k * ℓ ^ j))
        = (((Polynomial.X ^ (ℓ ^ (t - j))) ^ (ℓ ^ j))
            - Polynomial.C ((ζ ^ (k * p ^ (m - s'))) ^ (ℓ ^ j))) ^ (p ^ s) := by
          rw [sub_pow_char_pow, ← Polynomial.C_pow, eY, eD]
      _ = ∏ i ∈ Finset.range (ℓ ^ j),
            (Polynomial.X ^ (ℓ ^ (t - j))
              - Polynomial.C (ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s) := by
          rw [hprod0, Finset.prod_pow]
  have hstep2 := congrArg (fun q => q.comp (Polynomial.C a * Polynomial.X)) step1
  have eLHS : (Polynomial.X ^ (ℓ ^ t * p ^ s)
        - Polynomial.C (ζ ^ (k * ℓ ^ j))).comp (Polynomial.C a * Polynomial.X)
      = Polynomial.C (a ^ (ℓ ^ t * p ^ s))
        * (Polynomial.X ^ (ℓ ^ t * p ^ s) - Polynomial.C lam) := by
    rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      mul_pow, ← Polynomial.C_pow, mul_sub, ← Polynomial.C_mul, h]
  have eRHS : (∏ i ∈ Finset.range (ℓ ^ j),
        (Polynomial.X ^ (ℓ ^ (t - j))
          - Polynomial.C (ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s)).comp
        (Polynomial.C a * Polynomial.X)
      = Polynomial.C (a ^ (ℓ ^ t * p ^ s))
        * ∏ i ∈ Finset.range (ℓ ^ j),
          (Polynomial.X ^ (ℓ ^ (t - j))
            - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
              * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s) := by
    rw [prod_comp_eq]
    have hfactor : ∀ i ∈ Finset.range (ℓ ^ j),
        ((Polynomial.X ^ (ℓ ^ (t - j))
            - Polynomial.C (ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s)).comp
          (Polynomial.C a * Polynomial.X)
        = (Polynomial.C (a ^ (ℓ ^ (t - j)))) ^ (p ^ s)
          * (Polynomial.X ^ (ℓ ^ (t - j))
            - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
              * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s) := by
      intro i _
      rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.C_comp, mul_pow, ← Polynomial.C_pow, ← mul_pow, mul_sub, ← Polynomial.C_mul,
        show a ^ (ℓ ^ (t - j)) * ((a ^ (ℓ ^ (t - j)))⁻¹
            * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))
          = ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')) from by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← Polynomial.C_pow]
    congr 1
    rw [← pow_mul, ← mul_assoc]
    congr 1
    rw [mul_comm (ℓ ^ (t - j) * p ^ s) (ℓ ^ j), ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hjt]
  rw [eLHS, eRHS] at hstep2
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero _ ha)) hstep2

theorem irreducible_X_pow_sub_C_beta {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {ℓ t s m u j : ℕ} [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    (hℓu1 : ¬ ℓ ^ (u + 1) ∣ Fintype.card F - 1) (hju : j < u) (hjt : j < t)
    {ζ : F} (hζ0 : ζ ≠ 0) (hζord : orderOf (Units.mk0 ζ hζ0) = ℓ ^ u)
    {s' k : ℕ} (hkcop : Nat.Coprime k (ℓ ^ t * p ^ s)) {a : F} (ha : a ≠ 0)
    (hcase : ℓ ≠ 2 ∨ t - j = 1) (i : ℕ) :
    Irreducible (Polynomial.X ^ (ℓ ^ (t - j))
      - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
        * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) := by
  classical
  have hpprime : p.Prime := Fact.out
  have hℓprime : ℓ.Prime := Fact.out
  set β : F := (a ^ (ℓ ^ (t - j)))⁻¹ * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')) with hβ_def
  have hu1 : 1 ≤ u := by omega
  have hβ0 : β ≠ 0 := by
    rw [hβ_def]; exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ ha)) (pow_ne_zero _ hζ0)
  have hℓndvd_k : ¬ ℓ ∣ k := by
    intro hℓk
    have hℓn : ℓ ∣ ℓ ^ t * p ^ s :=
      dvd_mul_of_dvd_left (dvd_pow_self ℓ (show t ≠ 0 by omega)) _
    have hℓ1 : ℓ ∣ 1 := by
      have h2 := Nat.dvd_gcd hℓk hℓn
      have hgcd1 : Nat.gcd k (ℓ ^ t * p ^ s) = 1 := hkcop
      rwa [hgcd1] at h2
    have hℓeq : ℓ = 1 := Nat.dvd_one.mp hℓ1
    have h2le := hℓprime.two_le
    omega
  have hℓndvd_p : ¬ ℓ ∣ p := by
    intro hℓpp
    rcases (Nat.dvd_prime hpprime).mp hℓpp with h | h
    · have h2le := hℓprime.two_le; omega
    · exact hℓp h
  have hℓndvd_ps : ¬ ℓ ∣ p ^ (m - s') := by
    intro h
    exact hℓndvd_p (hℓprime.dvd_of_dvd_pow h)
  have hℓndvd_e : ¬ ℓ ∣ (i * ℓ ^ (u - j) + k * p ^ (m - s')) := by
    intro hℓe
    have hℓterm : ℓ ∣ i * ℓ ^ (u - j) :=
      dvd_mul_of_dvd_right (dvd_pow_self ℓ (show u - j ≠ 0 by omega)) _
    have hℓ2 : ℓ ∣ k * p ^ (m - s') := by
      have h3 := Nat.dvd_sub hℓe hℓterm
      rwa [Nat.add_sub_cancel_left] at h3
    rcases (Nat.Prime.dvd_mul hℓprime).mp hℓ2 with h | h
    · exact hℓndvd_k h
    · exact hℓndvd_ps h
  have haℓ : ∀ b : F, b ^ ℓ ≠ β := by
    intro b hb
    have hbne : b ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓprime.ne_zero] at hb
      exact hβ0 hb.symm
    have hβpow : β ^ (ℓ ^ (u - 1)) = b ^ (ℓ ^ u) := by
      rw [← hb, ← pow_mul, show ℓ * ℓ ^ (u - 1) = ℓ ^ u from by
        rw [← pow_succ', Nat.sub_add_cancel hu1]]
    have eexp : ℓ ^ (t - j) * ℓ ^ (u - 1) = ℓ ^ (t - j - 1) * ℓ ^ u := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have eA : ((a ^ (ℓ ^ (t - j)))⁻¹) ^ (ℓ ^ (u - 1))
        = ((a ^ (ℓ ^ (t - j - 1)))⁻¹) ^ (ℓ ^ u) := by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, eexp]
    have eZ : (ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))) ^ (ℓ ^ (u - 1))
        = (ζ ^ (ℓ ^ (u - 1))) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')) := by
      rw [← pow_mul, ← pow_mul, mul_comm (i * ℓ ^ (u - j) + k * p ^ (m - s')) (ℓ ^ (u - 1))]
    have hβsplit : β ^ (ℓ ^ (u - 1))
        = ((a ^ (ℓ ^ (t - j - 1)))⁻¹) ^ (ℓ ^ u)
          * (ζ ^ (ℓ ^ (u - 1))) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')) := by
      rw [hβ_def, mul_pow, eA, eZ]
    have hζpart : (ζ ^ (ℓ ^ (u - 1))) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))
        = (b * a ^ (ℓ ^ (t - j - 1))) ^ (ℓ ^ u) := by
      have hβeq : ((a ^ (ℓ ^ (t - j - 1)))⁻¹) ^ (ℓ ^ u)
            * (ζ ^ (ℓ ^ (u - 1))) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')) = b ^ (ℓ ^ u) :=
        hβsplit.symm.trans hβpow
      calc (ζ ^ (ℓ ^ (u - 1))) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))
          = (((a ^ (ℓ ^ (t - j - 1)))⁻¹) ^ (ℓ ^ u))⁻¹
            * (((a ^ (ℓ ^ (t - j - 1)))⁻¹) ^ (ℓ ^ u)
              * (ζ ^ (ℓ ^ (u - 1))) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))) := by
            rw [← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero (ℓ ^ u) (inv_ne_zero (pow_ne_zero (ℓ ^ (t - j - 1)) ha))),
              one_mul]
        _ = (b * a ^ (ℓ ^ (t - j - 1))) ^ (ℓ ^ u) := by
            rw [hβeq, inv_pow, inv_inv, mul_pow, mul_comm]
    have hζord1 : orderOf ((Units.mk0 ζ hζ0) ^ (ℓ ^ (u - 1))) = ℓ := by
      have hgcd : Nat.gcd (ℓ ^ u) (ℓ ^ (u - 1)) = ℓ ^ (u - 1) :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
          (Nat.dvd_gcd (pow_dvd_pow ℓ (by omega)) dvd_rfl)
      rw [orderOf_pow, hζord, hgcd,
        show ℓ ^ u = ℓ ^ (u - 1) * ℓ from by
          calc ℓ ^ u = ℓ ^ ((u - 1) + 1) := by rw [Nat.sub_add_cancel hu1]
            _ = ℓ ^ (u - 1) * ℓ := by rw [pow_succ]]
      exact Nat.mul_div_cancel_left ℓ (pow_pos hℓprime.pos _)
    have hζord2 : orderOf (((Units.mk0 ζ hζ0) ^ (ℓ ^ (u - 1)))
        ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))) = ℓ := by
      have hgcd1 : Nat.gcd ℓ (i * ℓ ^ (u - j) + k * p ^ (m - s')) = 1 :=
        (Nat.Prime.coprime_iff_not_dvd hℓprime).mpr hℓndvd_e
      rw [orderOf_pow, hζord1, hgcd1, Nat.div_one]
    set cu : Fˣ := Units.mk0 (b * a ^ (ℓ ^ (t - j - 1)))
      (mul_ne_zero hbne (pow_ne_zero _ ha)) with hcu_def
    have hcu_pow : cu ^ (ℓ ^ u)
        = ((Units.mk0 ζ hζ0) ^ (ℓ ^ (u - 1))) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')) := by
      apply Units.ext
      simp only [hcu_def, Units.val_pow_eq_pow_val, Units.val_mk0]
      exact hζpart.symm
    have hord_cu_pow : orderOf (cu ^ (ℓ ^ u)) = ℓ := by rw [hcu_pow]; exact hζord2
    have hne1 : cu ^ (ℓ ^ u) ≠ 1 := by
      intro hh
      rw [hh, orderOf_one] at hord_cu_pow
      have h2le := hℓprime.two_le
      omega
    have hpow1 : cu ^ (ℓ ^ (u + 1)) = 1 := by
      have h2 := pow_orderOf_eq_one (cu ^ (ℓ ^ u))
      rw [hord_cu_pow, ← pow_mul, ← pow_succ] at h2
      exact h2
    obtain ⟨e, he_le, he_eq⟩ :=
      (Nat.dvd_prime_pow hℓprime).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow1)
    have he_eq_u : e = u + 1 := by
      by_contra hne
      have he_le_u : e ≤ u := by omega
      apply hne1
      exact orderOf_dvd_iff_pow_eq_one.mp (by rw [he_eq]; exact pow_dvd_pow ℓ he_le_u)
    have hord_cu : orderOf cu = ℓ ^ (u + 1) := by rw [he_eq, he_eq_u]
    have hdvd_card : ℓ ^ (u + 1) ∣ Fintype.card F - 1 := by
      have h1 := orderOf_dvd_card (x := cu)
      rw [Fintype.card_units] at h1
      rwa [hord_cu] at h1
    exact hℓu1 hdvd_card
  rcases hcase with hℓ2 | htj1
  · exact irreducible_X_pow_sub_C_of_prime_pow_of_ne_two hℓprime hℓ2 (t - j) haℓ
  · have haℓ' : ∀ b : F, b ^ ℓ ≠ (a ^ ℓ)⁻¹ * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')) := by
      intro b hb
      apply haℓ b
      rw [hβ_def, htj1, pow_one]
      exact hb
    rw [hβ_def, htj1, pow_one]
    exact irreducible_X_pow_sub_C_of_prime hℓprime haℓ'

theorem X_pow_charPow_sub_C_eq {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (s : ℕ) (a lam : F) (h : a ^ (p ^ s) * lam = 1) :
    Polynomial.X ^ (p ^ s) - Polynomial.C lam = (Polynomial.X - Polynomial.C a⁻¹) ^ (p ^ s) := by
  have h1 : (a⁻¹) ^ (p ^ s) = lam := by
    rw [inv_pow, eq_inv_of_mul_eq_one_left h, inv_inv]
  rw [sub_pow_char_pow, ← Polynomial.C_pow, h1]

theorem cor3_4_aux {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (s : ℕ) {lam : F} (hlam : lam ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ a ^ (p ^ s) * lam = 1 ∧ IsomN (p ^ s) lam 1
      ∧ Polynomial.X ^ (p ^ s) - Polynomial.C lam = (Polynomial.X - Polynomial.C a⁻¹) ^ (p ^ s)
      ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (p ^ s) - Polynomial.C lam
        → ∃ i, i ≤ p ^ s ∧ g = (Polynomial.X - Polynomial.C a⁻¹) ^ i := by
  classical
  have hpprime : p.Prime := Fact.out
  obtain ⟨m, -, hcard⟩ := FiniteField.card F p
  have hmpos : 0 < (m : ℕ) := m.2
  have hcop_p : Nat.Coprime p (Fintype.card F - 1) := by
    rw [hcard]
    refine (Nat.Prime.coprime_iff_not_dvd hpprime).mpr (fun hpd => ?_)
    have h1 : p ∣ 1 := by
      have h2 := Nat.dvd_sub (dvd_pow_self p (show (m : ℕ) ≠ 0 by omega)) hpd
      rwa [show p ^ (m : ℕ) - (p ^ (m : ℕ) - 1) = 1 by
        have h3 := Nat.one_le_pow (m : ℕ) p hpprime.pos; omega] at h2
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    have h2le := hpprime.two_le
    omega
  have hcop : Nat.Coprime (p ^ s) (Fintype.card F - 1) := hcop_p.pow_left s
  obtain ⟨a, ha, haeq⟩ := exists_pow_eq_of_coprime hcop (show lam⁻¹ ≠ 0 from inv_ne_zero hlam)
  have ha1 : a ^ (p ^ s) * lam = 1 := by rw [haeq, inv_mul_cancel₀ hlam]
  have hfact : Polynomial.X ^ (p ^ s) - Polynomial.C lam
      = (Polynomial.X - Polynomial.C a⁻¹) ^ (p ^ s) :=
    X_pow_charPow_sub_C_eq s a lam ha1
  refine ⟨a, ha, ha1,
    IsomN.of_iii' (pow_pos hpprime.pos s) hlam one_ne_zero (Nat.coprime_one_left _) a ha
      (show a ^ (p ^ s) * lam = (1 : F) ^ 1 by simpa using ha1), hfact, fun g hg hdvd => ?_⟩
  rw [hfact] at hdvd
  have hdvd2 : g ∣ ∏ i ∈ ({0} : Finset ℕ), (fun _ => Polynomial.X - Polynomial.C a⁻¹) i ^ (p ^ s) := by
    simpa using hdvd
  obtain ⟨e, he, hgeq⟩ := exists_prod_pow_of_monic_dvd_prod_pow (({0} : Finset ℕ))
    (fun _ => Polynomial.X - Polynomial.C a⁻¹)
    (fun i _ => Polynomial.monic_X_sub_C _) (fun i _ => Polynomial.irreducible_X_sub_C _)
    (by
      intro i hi j hj hij
      rw [Finset.mem_singleton] at hi hj
      subst hi; subst hj
      exact (hij rfl).elim) (p ^ s) hg hdvd2
  refine ⟨e 0, he 0 (by simp), ?_⟩
  simpa using hgeq

theorem orderOf_mk0_pow_div {F : Type} [Field F] [Fintype F] {ξ : F} (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) {ℓ u : ℕ}
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hℓpos : 0 < ℓ) :
    orderOf (Units.mk0 (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) (pow_ne_zero _ hξ)) = ℓ ^ u := by
  classical
  have hmk0 : Units.mk0 (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) (pow_ne_zero _ hξ)
      = (Units.mk0 ξ hξ) ^ ((Fintype.card F - 1) / ℓ ^ u) := by
    apply Units.ext
    simp [Units.val_pow_eq_pow_val, Units.val_mk0]
  have hcardpos : 0 < Fintype.card F - 1 := by
    have h := Fintype.one_lt_card (α := F)
    omega
  have hdvd_e : (Fintype.card F - 1) / ℓ ^ u ∣ Fintype.card F - 1 :=
    ⟨ℓ ^ u, (Nat.div_mul_cancel hℓu).symm⟩
  have hgcd : Nat.gcd (Fintype.card F - 1) ((Fintype.card F - 1) / ℓ ^ u)
      = (Fintype.card F - 1) / ℓ ^ u :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hdvd_e dvd_rfl)
  rw [hmk0, orderOf_pow, orderOf_mk0_of_generates hξ hgen, hgcd]
  have heq : Fintype.card F - 1 = ((Fintype.card F - 1) / ℓ ^ u) * ℓ ^ u :=
    (Nat.div_mul_cancel hℓu).symm
  nth_rewrite 1 [heq]
  exact Nat.mul_div_cancel_left _ (Nat.div_pos (Nat.le_of_dvd hcardpos hℓu) (pow_pos hℓpos u))

theorem cor4_2_aux {F : Type} [Field F] [Fintype F] {ξ : F} (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP F p] (hℓp : ℓ ≠ p)
    {s m u : ℕ} (hm : 0 < m) (hcard : Fintype.card F = p ^ m)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hℓu1 : ¬ ℓ ^ (u + 1) ∣ Fintype.card F - 1)
    (hu1 : 1 ≤ u) {s' : ℕ} (hs'lt : s' < m) (hs'mod : s' ≡ s [MOD m])
    {lam : F} (hlam : lam ≠ 0) :
    (Units.mk0 lam hlam ∈ Subgroup.closure {(Units.mk0 ξ hξ) ^ ℓ} →
      ∃ a : F, a ≠ 0 ∧ a ^ (ℓ * p ^ s) * lam = 1
        ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (ℓ * p ^ s) - Polynomial.C lam
          → ∃ e : ℕ → ℕ, (∀ i < ℓ, e i ≤ p ^ s)
            ∧ g = ∏ i ∈ Finset.range ℓ,
              (Polynomial.X - Polynomial.C (a⁻¹
                * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (i * ℓ ^ (u - 1)))) ^ (e i))
    ∧ (Units.mk0 lam hlam ∉ Subgroup.closure {(Units.mk0 ξ hξ) ^ ℓ} →
      ∃ a k, 0 < k ∧ Nat.Coprime k (ℓ * p ^ s) ∧ a ≠ 0
        ∧ a ^ (ℓ * p ^ s) * lam = (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ k
        ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (ℓ * p ^ s) - Polynomial.C lam
          → ∃ e ≤ p ^ s, g = (Polynomial.X ^ ℓ
            - Polynomial.C ((a ^ ℓ)⁻¹
              * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (k * p ^ (m - s')))) ^ e) := by
  classical
  have hpprime : p.Prime := Fact.out
  have hℓprime : ℓ.Prime := Fact.out
  set ξu : Fˣ := Units.mk0 ξ hξ with hξu_def
  set e0 : ℕ := (Fintype.card F - 1) / ℓ ^ u with he0_def
  set ζ : F := ξ ^ e0 with hζ_def
  have hζ0 : ζ ≠ 0 := by rw [hζ_def]; exact pow_ne_zero _ hξ
  have hordξu : orderOf ξu = Fintype.card F - 1 := orderOf_mk0_of_generates hξ hgen
  have hζord : orderOf (Units.mk0 ζ hζ0) = ℓ ^ u :=
    orderOf_mk0_pow_div hξ hgen hℓu hℓprime.pos
  have hζu_eq : Units.mk0 ζ hζ0 = ξu ^ e0 := by
    apply Units.ext
    simp only [hξu_def, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact hζ_def
  have hztop : Subgroup.zpowers ξu = ⊤ := Subgroup.zpowers_mk0_eq_top hξ hgen
  have hgcd_nN : Nat.gcd (ℓ * p ^ s) (Fintype.card F - 1) = ℓ := by
    have hℓu' : ℓ ^ u ∣ p ^ m - 1 := by rwa [hcard] at hℓu
    have hℓu1' : ¬ ℓ ^ (u + 1) ∣ p ^ m - 1 := by rwa [hcard] at hℓu1
    have h := gcd_pow_mul_pow_eq (t := 1) (s := s) hℓp hm hℓu' hℓu1'
    rw [hcard]
    simpa [pow_one, min_eq_left hu1] using h
  have h1_ℓdvd : ℓ ∣ Fintype.card F - 1 :=
    dvd_trans (dvd_pow_self ℓ (show u ≠ 0 by omega)) hℓu
  have hgcd_ℓ : Nat.gcd ℓ (Fintype.card F - 1) = ℓ :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl h1_ℓdvd)
  have hzz_eq : Subgroup.zpowers (ξu ^ ((ℓ : ℕ) : ℤ))
      = Subgroup.zpowers (ξu ^ (((ℓ * p ^ s : ℕ)) : ℤ)) := by
    apply (Subgroup.zpowers_eq_zpowers_iff' ξu _ _).mpr
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hordξu, hgcd_ℓ, hgcd_nN]
  obtain ⟨a, haF⟩ := hgen lam hlam
  have hu_lam : Units.mk0 lam hlam = ξu ^ a := by
    apply Units.ext
    rw [hξu_def]
    simp [Units.val_pow_eq_pow_val, haF]
  have hcl_top : ∀ e : ℕ, Nat.gcd e ℓ = 1 → Subgroup.closure {ξu ^ e, ξu ^ (ℓ * p ^ s)} = ⊤ := by
    intro e he
    calc Subgroup.closure {ξu ^ e, ξu ^ (ℓ * p ^ s)}
        = Subgroup.zpowers (ξu ^ ((Nat.gcd e (ℓ * p ^ s) : ℕ) : ℤ)) :=
          closure_mk0_pair_eq_zpowers hξ (ℓ * p ^ s) (ξu ^ e) e rfl
      _ = Subgroup.zpowers (ξu ^ ((1 : ℕ) : ℤ)) := by
          apply (Subgroup.zpowers_eq_zpowers_iff' ξu _ _).mpr
          rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hordξu, Nat.gcd_assoc,
            hgcd_nN, he, Nat.gcd_one_left]
      _ = ⊤ := by rw [Nat.cast_one, zpow_one]; exact hztop
  constructor
  · intro hmem
    have hmem' : Units.mk0 lam hlam ∈ Subgroup.zpowers (ξu ^ (ℓ * p ^ s)) := by
      have h1 : Units.mk0 lam hlam ∈ Subgroup.zpowers (ξu ^ ((ℓ : ℕ) : ℤ)) := by
        have h2 : Units.mk0 lam hlam ∈ Subgroup.zpowers (ξu ^ ℓ) := by
          rwa [Subgroup.zpowers_eq_closure]
        rwa [← zpow_natCast ξu ℓ] at h2
      rw [hzz_eq] at h1
      rwa [zpow_natCast ξu (ℓ * p ^ s)] at h1
    obtain ⟨w, hw⟩ := Subgroup.mem_zpowers_iff.mp hmem'
    set a0u : Fˣ := (ξu ^ w)⁻¹ with ha0u_def
    set a0 : F := (a0u : F) with ha0_def
    have ha0 : a0 ≠ 0 := Units.ne_zero a0u
    have ha0pow : a0 ^ (ℓ * p ^ s) * lam = 1 := by
      have e1 : (ξu ^ w) ^ (ℓ * p ^ s) = (ξu ^ (ℓ * p ^ s)) ^ w := by
        rw [← zpow_natCast, zpow_comm, zpow_natCast]
      have hunit : a0u ^ (ℓ * p ^ s) * Units.mk0 lam hlam = 1 := by
        rw [ha0u_def, inv_pow, e1, ← hw, inv_mul_cancel]
      have hcoe := congrArg (fun u : Fˣ => (u : F)) hunit
      simpa [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hcoe
    have hζroot_ord : orderOf (Units.mk0 (ζ ^ (ℓ ^ (u - 1))) (pow_ne_zero _ hζ0)) = ℓ := by
      have hmk0 : Units.mk0 (ζ ^ (ℓ ^ (u - 1))) (pow_ne_zero _ hζ0)
          = (Units.mk0 ζ hζ0) ^ (ℓ ^ (u - 1)) := by
        apply Units.ext
        simp [Units.val_pow_eq_pow_val, Units.val_mk0]
      have hgcd : Nat.gcd (ℓ ^ u) (ℓ ^ (u - 1)) = ℓ ^ (u - 1) :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
          (Nat.dvd_gcd (pow_dvd_pow ℓ (by omega)) dvd_rfl)
      rw [hmk0, orderOf_pow, hζord, hgcd,
        show ℓ ^ u = ℓ ^ (u - 1) * ℓ from by
          calc ℓ ^ u = ℓ ^ ((u - 1) + 1) := by rw [Nat.sub_add_cancel hu1]
            _ = ℓ ^ (u - 1) * ℓ := by rw [pow_succ]]
      exact Nat.mul_div_cancel_left ℓ (pow_pos hℓprime.pos _)
    have hprim : IsPrimitiveRoot (ζ ^ (ℓ ^ (u - 1))) ℓ :=
      isPrimitiveRoot_of_orderOf_eq (pow_ne_zero _ hζ0) hζroot_ord
    have hprodℓ : Polynomial.X ^ ℓ - 1
        = ∏ i ∈ Finset.range ℓ, (Polynomial.X - Polynomial.C ((ζ ^ (ℓ ^ (u - 1))) ^ i)) := by
      have h0 := X_pow_sub_C_eq_prod hprim (α := (1 : F)) (a := (1 : F)) hℓprime.pos
        (one_pow ℓ)
      simpa using h0
    have hidentity : Polynomial.X ^ (ℓ * p ^ s) - Polynomial.C lam
        = ∏ i ∈ Finset.range ℓ,
          (Polynomial.X - Polynomial.C (a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1)))) ^ (p ^ s) := by
      have ezi : ∀ i : ℕ, (ζ ^ (ℓ ^ (u - 1))) ^ i = ζ ^ (i * ℓ ^ (u - 1)) := by
        intro i
        rw [← pow_mul, mul_comm (ℓ ^ (u - 1)) i]
      calc Polynomial.X ^ (ℓ * p ^ s) - Polynomial.C lam
          = Polynomial.C lam * ((Polynomial.C a0 * Polynomial.X) ^ ℓ - 1) ^ (p ^ s) :=
            X_pow_mul_sub_C_eq_C_mul_pow ha0pow
        _ = Polynomial.C lam
            * (∏ i ∈ Finset.range ℓ, ((Polynomial.C a0 * Polynomial.X)
                - Polynomial.C ((ζ ^ (ℓ ^ (u - 1))) ^ i))) ^ (p ^ s) := by
            congr 1
            congr 1
            have hcompℓ := congrArg (fun q => q.comp (Polynomial.C a0 * Polynomial.X)) hprodℓ
            rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
              prod_comp_eq] at hcompℓ
            rw [hcompℓ]
            apply Finset.prod_congr rfl
            intro i _
            rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        _ = Polynomial.C lam
            * ∏ i ∈ Finset.range ℓ, ((Polynomial.C a0 * Polynomial.X)
                - Polynomial.C ((ζ ^ (ℓ ^ (u - 1))) ^ i)) ^ (p ^ s) := by
            rw [Finset.prod_pow]
        _ = Polynomial.C lam
            * ∏ i ∈ Finset.range ℓ, (Polynomial.C a0
                * (Polynomial.X - Polynomial.C (a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1))))) ^ (p ^ s) := by
            congr 1
            apply Finset.prod_congr rfl
            intro i _
            rw [ezi i]
            congr 1
            rw [mul_sub, ← Polynomial.C_mul,
              show a0 * (a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1))) = ζ ^ (i * ℓ ^ (u - 1)) from by
                rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]]
        _ = Polynomial.C lam
            * ((∏ i ∈ Finset.range ℓ, (Polynomial.C a0) ^ (p ^ s))
              * ∏ i ∈ Finset.range ℓ,
                (Polynomial.X - Polynomial.C (a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1)))) ^ (p ^ s)) := by
            congr 1
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro i _
            rw [mul_pow]
        _ = ∏ i ∈ Finset.range ℓ,
              (Polynomial.X - Polynomial.C (a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1)))) ^ (p ^ s) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← Polynomial.C_pow,
              show p ^ s * ℓ = ℓ * p ^ s from mul_comm _ _, ← mul_assoc, ← Polynomial.C_mul,
              show lam * a0 ^ (ℓ * p ^ s) = 1 from by rw [mul_comm]; exact ha0pow,
              Polynomial.C_1, one_mul]
    refine ⟨a0, ha0, ha0pow, fun g hg hdvd => ?_⟩
    rw [hidentity] at hdvd
    obtain ⟨e, he, hgeq⟩ := exists_prod_pow_of_monic_dvd_prod_pow (Finset.range ℓ)
      (fun i => Polynomial.X - Polynomial.C (a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1))))
      (fun i _ => Polynomial.monic_X_sub_C _)
      (fun i _ => Polynomial.irreducible_X_sub_C _)
      (by
        intro i hi j hj hij hPeq
        have hi_lt : i < ℓ := Finset.mem_range.mp hi
        have hj_lt : j < ℓ := Finset.mem_range.mp hj
        have hβeq : a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1)) = a0⁻¹ * ζ ^ (j * ℓ ^ (u - 1)) := by
          have h2 := congrArg (fun q => q.coeff 0) hPeq
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
            show ¬((1 : ℕ) = 0) by norm_num, if_false, if_true, zero_sub, neg_inj] at h2
          exact h2
        have hζeq : ζ ^ (i * ℓ ^ (u - 1)) = ζ ^ (j * ℓ ^ (u - 1)) :=
          mul_left_cancel₀ (inv_ne_zero ha0) hβeq
        have hroot_eq : (ζ ^ (ℓ ^ (u - 1))) ^ i = (ζ ^ (ℓ ^ (u - 1))) ^ j := by
          rw [← pow_mul ζ (ℓ ^ (u - 1)) i, ← pow_mul ζ (ℓ ^ (u - 1)) j,
            mul_comm (ℓ ^ (u - 1)) i, mul_comm (ℓ ^ (u - 1)) j]
          exact hζeq
        have hU : (Units.mk0 (ζ ^ (ℓ ^ (u - 1))) (pow_ne_zero _ hζ0)) ^ i
            = (Units.mk0 (ζ ^ (ℓ ^ (u - 1))) (pow_ne_zero _ hζ0)) ^ j := by
          apply Units.ext
          simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
          exact hroot_eq
        have hmod : i ≡ j [MOD ℓ] := by
          have h1 := (pow_eq_pow_iff_modEq).mp hU
          rwa [hζroot_ord] at h1
        exact hij (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] using hmod))
      (p ^ s) hg hdvd
    refine ⟨e, fun i hi => he i (Finset.mem_range.mpr hi), ?_⟩
    show g = ∏ i ∈ Finset.range ℓ,
      (Polynomial.X - Polynomial.C (a0⁻¹ * ζ ^ (i * ℓ ^ (u - 1)))) ^ (e i)
    exact hgeq
  · intro hnot
    have hnot' : Units.mk0 lam hlam ∉ Subgroup.zpowers (ξu ^ ℓ) := by
      rwa [← Subgroup.zpowers_eq_closure] at hnot
    have hgcd_aℓ : Nat.gcd a ℓ = 1 := by
      rcases (Nat.dvd_prime hℓprime).mp (Nat.gcd_dvd_right a ℓ) with h | h
      · exact h
      · exfalso
        have hℓa : ℓ ∣ a := by rw [← h]; exact Nat.gcd_dvd_left a ℓ
        apply hnot'
        rw [hu_lam]
        obtain ⟨q, hq⟩ := hℓa
        rw [hq, pow_mul]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    have hgcd_e0 : Nat.gcd e0 ℓ = 1 := by
      have hℓndvd_e0 : ¬ ℓ ∣ e0 := by
        intro hℓe
        apply hℓu1
        rw [pow_succ', ← Nat.div_mul_cancel hℓu]
        exact mul_dvd_mul hℓe dvd_rfl
      exact (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hℓprime).mpr hℓndvd_e0)
    have hcl_lam : Subgroup.closure {Units.mk0 lam hlam, ξu ^ (ℓ * p ^ s)} = ⊤ := by
      rw [hu_lam]
      exact hcl_top a hgcd_aℓ
    have hcl_ζ : Subgroup.closure {Units.mk0 ζ hζ0, ξu ^ (ℓ * p ^ s)} = ⊤ := by
      rw [hζu_eq]
      exact hcl_top e0 hgcd_e0
    have hib2 : Subgroup.closure {Units.mk0 lam hlam, ξu ^ (ℓ * p ^ s)}
        = Subgroup.closure {Units.mk0 ζ hζ0, ξu ^ (ℓ * p ^ s)} := by
      rw [hcl_lam, hcl_ζ]
    obtain ⟨k, a0, hkpos, hkcop, ha0, hEq, -⟩ :=
      thm_ii_imp_iii' hξ hgen (mul_pos hℓprime.pos (pow_pos hpprime.pos s)) hlam hζ0 hib2
    have hEq' : a0 ^ (ℓ ^ 1 * p ^ s) * lam = ζ ^ (k * ℓ ^ 0) := by simpa using hEq
    have hidentity := X_pow_sub_C_eq_prod_ii_b hℓprime.pos hm hcard hℓu (by norm_num) (by norm_num)
      hζ0 hζord hs'lt hs'mod ha0 hEq'
    simp only [pow_one, pow_zero, Nat.sub_zero, Finset.range_one, Finset.prod_singleton,
      zero_mul, zero_add] at hidentity
    have hirr : Irreducible (Polynomial.X ^ ℓ
        - Polynomial.C ((a0 ^ ℓ)⁻¹ * ζ ^ (k * p ^ (m - s')))) := by
      have hkcop' : Nat.Coprime k (ℓ ^ 1 * p ^ s) := by simpa using hkcop
      have hirr0 : Irreducible (Polynomial.X ^ (ℓ ^ (1 - 0))
            - Polynomial.C ((a0 ^ (ℓ ^ (1 - 0)))⁻¹ * ζ ^ (0 * ℓ ^ (u - 0) + k * p ^ (m - s')))) :=
        irreducible_X_pow_sub_C_beta hℓp hℓu1 hu1 one_pos hζ0 hζord hkcop' ha0
          (Or.inr (by norm_num)) 0
      simpa only [Nat.sub_zero, pow_one, zero_mul, zero_add] using hirr0
    refine ⟨a0, k, hkpos, hkcop, ha0, hEq, fun g hg hdvd => ?_⟩
    rw [hidentity] at hdvd
    have hdvd2 : g ∣ ∏ i ∈ ({0} : Finset ℕ),
        (fun _ => Polynomial.X ^ ℓ - Polynomial.C ((a0 ^ ℓ)⁻¹ * ζ ^ (k * p ^ (m - s')))) i
          ^ (p ^ s) := by
      simpa using hdvd
    obtain ⟨e, he, hgeq⟩ := exists_prod_pow_of_monic_dvd_prod_pow (({0} : Finset ℕ))
      (fun _ => Polynomial.X ^ ℓ - Polynomial.C ((a0 ^ ℓ)⁻¹ * ζ ^ (k * p ^ (m - s'))))
      (fun i _ => Polynomial.monic_X_pow_sub_C _ hℓprime.ne_zero)
      (fun i _ => hirr)
      (by
        intro i hi j hj hij
        rw [Finset.mem_singleton] at hi hj
        subst hi; subst hj
        exact (hij rfl).elim) (p ^ s) hg hdvd2
    refine ⟨e 0, he 0 (by simp), ?_⟩
    simpa using hgeq

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n)
    (lam mu : F) (hlam : lam ≠ 0) (hmu : mu ≠ 0),
    (IsomN n lam mu
      ↔ Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n}
        = Subgroup.closure {Units.mk0 mu hmu, (Units.mk0 ξ hξ) ^ n})
    ∧ ((Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n}
        = Subgroup.closure {Units.mk0 mu hmu, (Units.mk0 ξ hξ) ^ n})
      ↔ ∃ k a, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ a ≠ 0 ∧ a ^ n * lam = mu ^ k
        ∧ ∃ φ : QAlg F n (mu ^ k) ≃ₐ[F] QAlg F n lam,
          (∀ p, φ (Ideal.Quotient.mk _ p)
            = Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X)))
          ∧ ∀ x y, hamW n lam (φ x - φ y) = hamW n (mu ^ k) (x - y))
    ∧ ∃ reps : Finset F, (∀ r ∈ reps, r ≠ 0)
      ∧ (∀ r ∈ reps, ∀ s ∈ reps, IsomN n r s → r = s)
      ∧ (∀ r : F, r ≠ 0 → ∃ s ∈ reps, IsomN n r s)
      ∧ reps.card = (Nat.divisors (Nat.gcd n (Fintype.card F - 1))).card

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hgen2 : ∀ a : ZMod 2, a ≠ 0 → ∃ i : ℕ, a = (1 : ZMod 2) ^ i := by
    intro a ha
    refine ⟨0, ?_⟩
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases a with h1 | h1
    · exact absurd h1 ha
    · simp [h1]
  have hinst := h (ZMod 2) 1 one_ne_zero hgen2 1 one_pos 1 1 one_ne_zero one_ne_zero
  obtain ⟨h12, h23, -⟩ := hinst
  have hi : IsomN 1 (1 : ZMod 2) 1 := ⟨AlgEquiv.refl, fun x y => rfl⟩
  have hiii' : ¬ ∃ k : ℕ, ∃ a : ZMod 2, 0 < k ∧ k < 1 ∧ Nat.Coprime k 1 ∧ a ≠ 0
      ∧ a ^ 1 * (1 : ZMod 2) = (1 : ZMod 2) ^ k
      ∧ ∃ φ : QAlg (ZMod 2) 1 ((1 : ZMod 2) ^ k) ≃ₐ[ZMod 2] QAlg (ZMod 2) 1 1,
        (∀ p, φ (Ideal.Quotient.mk _ p)
          = Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X)))
        ∧ ∀ x y, hamW 1 (1 : ZMod 2) (φ x - φ y) = hamW 1 ((1 : ZMod 2) ^ k) (x - y) := by
    rintro ⟨k, a, hk0, hk1, -, -, -, -⟩
    omega
  exact hiii' (h23.mp (h12.mp hi))

def claim_2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n)
    (lam mu : F) (hlam : lam ≠ 0) (hmu : mu ≠ 0),
    Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n}
      = Subgroup.closure {Units.mk0 mu hmu, (Units.mk0 ξ hξ) ^ n} →
    ∃ k a, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ a ≠ 0 ∧ a ^ n * lam = mu ^ k
      ∧ ∃ φ : QAlg F n (mu ^ k) ≃ₐ[F] QAlg F n lam,
        (∀ p, φ (Ideal.Quotient.mk _ p)
          = Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X)))
        ∧ ∀ x y, hamW n lam (φ x - φ y) = hamW n (mu ^ k) (x - y)

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hgen2 : ∀ a : ZMod 2, a ≠ 0 → ∃ i : ℕ, a = (1 : ZMod 2) ^ i := by
    intro a ha
    refine ⟨0, ?_⟩
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases a with h1 | h1
    · exact absurd h1 ha
    · simp [h1]
  have hinst := h (ZMod 2) 1 one_ne_zero hgen2 1 one_pos 1 1 one_ne_zero one_ne_zero rfl
  obtain ⟨k, a, hk0, hk1, -⟩ := hinst
  omega

def claim_3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n)
    (lam mu : F) (hlam : lam ≠ 0) (hmu : mu ≠ 0),
    (∃ k a, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ a ≠ 0 ∧ a ^ n * lam = mu ^ k
      ∧ ∃ φ : QAlg F n (mu ^ k) ≃ₐ[F] QAlg F n lam,
        (∀ p, φ (Ideal.Quotient.mk _ p)
          = Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X)))
        ∧ ∀ x y, hamW n lam (φ x - φ y) = hamW n (mu ^ k) (x - y)) →
    IsomN n lam mu

theorem prove_claim_3 : claim_3 := by
  intro F _ _ ξ hξ hgen n hn lam mu hlam hmu h
  obtain ⟨k, a, -, -, hkcop, ha, hEq, -⟩ := h
  exact IsomN.of_iii' hn hlam hmu hkcop a ha hEq

def claim_4 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n)
    (lam mu : F) (hlam : lam ≠ 0) (hmu : mu ≠ 0),
    IsomN n lam mu →
    Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n}
      = Subgroup.closure {Units.mk0 mu hmu, (Units.mk0 ξ hξ) ^ n}

def claim_5 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n),
    ∃ reps : Finset F, (∀ r ∈ reps, r ≠ 0)
      ∧ (∀ r ∈ reps, ∀ s ∈ reps, IsomN n r s → r = s)
      ∧ (∀ r : F, r ≠ 0 → ∃ s ∈ reps, IsomN n r s)
      ∧ reps.card = (Nat.divisors (Nat.gcd n (Fintype.card F - 1))).card

def claim_6 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n)
    (lam : F) (hlam : lam ≠ 0),
    (∃ a : F, a ≠ 0 ∧ a ^ n * lam = 1) →
    IsomN n lam 1 ∧ ∃ a : F, a ≠ 0 ∧ a ^ n * lam = 1
      ∧ ∃ φ : QAlg F n 1 ≃ₐ[F] QAlg F n lam,
        (∀ p, φ (Ideal.Quotient.mk _ p)
          = Ideal.Quotient.mk _ (p.comp (Polynomial.C a * Polynomial.X)))
        ∧ ∀ x y, hamW n lam (φ x - φ y) = hamW n 1 (x - y)

theorem prove_claim_6 : claim_6 := by
  intro F _ _ ξ hξ hgen n hn lam hlam h
  obtain ⟨a, ha, hEq⟩ := h
  set hφ := phiAEquiv' a ha hEq with hφ_def
  have hIsom : IsomN n lam 1 := ⟨hφ, fun x y => by
    rw [← map_sub]
    exact hamW_phiAEquiv' hn a ha hEq (x - y)⟩
  refine ⟨hIsom, a, ha, hEq, hφ, fun p => ?_, fun x y => ?_⟩
  · exact phiAEquiv'_apply_mk a ha hEq p
  · rw [← map_sub]
    exact hamW_phiAEquiv' hn a ha hEq (x - y)

def claim_7 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n)
    (lam : F) (hlam : lam ≠ 0),
    IsomN n lam 1 → ∃ a : F, a ≠ 0 ∧ a ^ n * lam = 1

def claim_8 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (n' s : ℕ) (M : Finset (Polynomial F))
    (hdecomp : Polynomial.X ^ n' - 1 = ∏ g ∈ M, g)
    (lam a : F) (ha : a ≠ 0) (hlam : lam ≠ 0) (h : a ^ (n' * p ^ s) * lam = 1)
    (hn' : ¬ p ∣ n')
    (E : Type) [Field E] [Algebra F E] (η : E) (hη : IsPrimitiveRoot η n')
    (R : Finset (ZMod n'))
    (hRpair : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' →
      Disjoint ((Finset.range n').image (fun j => r * ((Fintype.card F : ZMod n')) ^ j))
        ((Finset.range n').image (fun j => r' * ((Fintype.card F : ZMod n')) ^ j)))
    (hRunion : ∀ x : ZMod n', ∃ r ∈ R,
      x ∈ (Finset.range n').image (fun j => r * ((Fintype.card F : ZMod n')) ^ j))
    (hMsub : ∀ g ∈ M, ∃ r ∈ R, g = minpoly F (η ^ (r.val)))
    (hMsup : ∀ r ∈ R, minpoly F (η ^ (r.val)) ∈ M)
    (hMirr : ∀ r ∈ R, Irreducible (minpoly F (η ^ (r.val)))),
    Polynomial.X ^ (n' * p ^ s) - Polynomial.C lam
      = Polynomial.C lam * ∏ g ∈ M, (g.comp (Polynomial.C a * Polynomial.X)) ^ (p ^ s)

theorem prove_claim_8 : claim_8 := by
  intro F _ _ p _ _ n' s M hdecomp lam a ha hlam h _hn' E _ _ η _hη R _hRpair _hRunion _hMsub _hMsup _hMirr
  exact X_pow_sub_C_eq_C_mul_prod_comp_pow hdecomp h

def claim_9 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (n' s : ℕ) (M : Finset (Polynomial F))
    (hdecomp : Polynomial.X ^ n' - 1 = ∏ g ∈ M, g)
    (hMmonic : ∀ g ∈ M, g.Monic) (hMirr : ∀ g ∈ M, Irreducible g)
    (lam a : F) (ha : a ≠ 0) (hlam : lam ≠ 0) (h : a ^ (n' * p ^ s) * lam = 1)
    (g : Polynomial F) (hg : g.Monic) (hdvd : g ∣ Polynomial.X ^ (n' * p ^ s) - Polynomial.C lam),
    ∃ (c : F) (e : Polynomial F → ℕ), c ≠ 0 ∧ (∀ h ∈ M, e h ≤ p ^ s)
      ∧ g = Polynomial.C c * ∏ h ∈ M, (h.comp (Polynomial.C a * Polynomial.X)) ^ (e h)

theorem prove_claim_9 : claim_9 := by
  intro F _ _ p _ _ n' s M hdecomp hMmonic hMirr lam a ha hlam h g hg hdvd
  exact exists_C_mul_prod_comp_pow_of_monic_dvd hdecomp hMmonic hMirr ha hlam h hg hdvd

def claim_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (n : ℕ) (hn : 0 < n)
    (hcop : Nat.Coprime n (Fintype.card F - 1)) (lam : F) (hlam : lam ≠ 0),
    (∃ a : F, a ≠ 0 ∧ a ^ n * lam = 1) ∧ IsomN n lam 1
      ∧ ∀ mu : F, mu ≠ 0 → IsomN n lam mu

theorem prove_claim_10 : claim_10 := by
  intro F _ _ ξ hξ hgen n hn hcop lam hlam
  have hIso1 : ∀ x : F, x ≠ 0 → IsomN n x 1 := by
    intro x hx
    obtain ⟨a, ha, haeq⟩ := exists_pow_eq_of_coprime hcop (show x⁻¹ ≠ 0 from inv_ne_zero hx)
    have ha1 : a ^ n * x = (1 : F) ^ 1 := by
      rw [pow_one, haeq, inv_mul_cancel₀ hx]
    exact IsomN.of_iii' hn hx one_ne_zero (Nat.coprime_one_left n) a ha ha1
  obtain ⟨a, ha, haeq⟩ := exists_pow_eq_of_coprime hcop (show lam⁻¹ ≠ 0 from inv_ne_zero hlam)
  refine ⟨⟨a, ha, by rw [haeq, inv_mul_cancel₀ hlam]⟩, hIso1 lam hlam,
    fun mu hmu => (hIso1 lam hlam).trans (hIso1 mu hmu).symm⟩

def claim_11 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] (s : ℕ)
    (lam : F) (hlam : lam ≠ 0),
    ∃ a : F, a ≠ 0 ∧ a ^ (p ^ s) * lam = 1 ∧ IsomN (p ^ s) lam 1
      ∧ Polynomial.X ^ (p ^ s) - Polynomial.C lam = (Polynomial.X - Polynomial.C a⁻¹) ^ (p ^ s)
      ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (p ^ s) - Polynomial.C lam
        → ∃ i, i ≤ p ^ s ∧ g = (Polynomial.X - Polynomial.C a⁻¹) ^ i

theorem prove_claim_11 : claim_11 := by
  intro F _ _ p _ _ s lam hlam
  exact cor3_4_aux s hlam

def claim_12 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] (s : ℕ),
    IsomN (p ^ s) (-1 : F) 1

theorem prove_claim_12 : claim_12 := by
  intro F _ _ p _ _ s
  obtain ⟨a, -, -, hIsom, -, -⟩ := cor3_4_aux s (show (-1 : F) ≠ 0 from neg_ne_zero.mpr one_ne_zero)
  exact hIsom

def claim_13 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP F p]
    (m t s u : ℕ) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) (hℓp : ℓ ≠ p)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hℓu1 : ¬ ℓ ^ (u + 1) ∣ Fintype.card F - 1)
    (lam : F) (hlam : lam ≠ 0),
    ∃! j, j ≤ min t u
      ∧ IsomN (ℓ ^ t * p ^ s) lam ((ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (ℓ ^ j))

def claim_14 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP F p]
    (m t s u : ℕ) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) (hℓp : ℓ ≠ p)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hℓu1 : ¬ ℓ ^ (u + 1) ∣ Fintype.card F - 1)
    (M : Finset (Polynomial F))
    (hdecomp : Polynomial.X ^ (ℓ ^ t) - 1 = ∏ g ∈ M, g)
    (lam : F) (hlam : lam ≠ 0)
    (E : Type) [Field E] [Algebra F E] (η : E) (hη : IsPrimitiveRoot η (ℓ ^ t))
    (R : Finset (ZMod (ℓ ^ t)))
    (hRpair : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' →
      Disjoint ((Finset.range (ℓ ^ t)).image (fun j => r * ((Fintype.card F : ZMod (ℓ ^ t))) ^ j))
        ((Finset.range (ℓ ^ t)).image (fun j => r' * ((Fintype.card F : ZMod (ℓ ^ t))) ^ j)))
    (hRunion : ∀ x : ZMod (ℓ ^ t), ∃ r ∈ R,
      x ∈ (Finset.range (ℓ ^ t)).image (fun j => r * ((Fintype.card F : ZMod (ℓ ^ t))) ^ j))
    (hMsub : ∀ g ∈ M, ∃ r ∈ R, g = minpoly F (η ^ (r.val)))
    (hMsup : ∀ r ∈ R, minpoly F (η ^ (r.val)) ∈ M)
    (hMirr : ∀ r ∈ R, Irreducible (minpoly F (η ^ (r.val)))),
    Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)}
      = Subgroup.closure {Units.mk0 ((ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (ℓ ^ min t u)) (pow_ne_zero _ (pow_ne_zero _ hξ)), (Units.mk0 ξ hξ) ^ (ℓ ^ t * p ^ s)} →
    ∃ a : F, a ≠ 0 ∧ a ^ (ℓ ^ t * p ^ s) * lam = 1
      ∧ Polynomial.X ^ (ℓ ^ t * p ^ s) - Polynomial.C lam
        = Polynomial.C lam * ∏ g ∈ M, (g.comp (Polynomial.C a * Polynomial.X)) ^ (p ^ s)

theorem prove_claim_14 : claim_14 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ m t s u hm hcard hℓp hℓu hℓu1 M hdecomp lam hlam _E _ _ _η _hη _R _hRpair _hRunion _hMsub _hMsup _hMirr hib
  classical
  have hpprime : p.Prime := Fact.out
  have hℓprime : ℓ.Prime := Fact.out
  set ξu : Fˣ := Units.mk0 ξ hξ with hξu_def
  set e0 : ℕ := (Fintype.card F - 1) / ℓ ^ u with he0_def
  set ζ : F := ξ ^ e0 with hζ_def
  have hζ0 : ζ ≠ 0 := by rw [hζ_def]; exact pow_ne_zero _ hξ
  have hordξu : orderOf ξu = Fintype.card F - 1 := orderOf_mk0_of_generates hξ hgen
  have hζord : orderOf (Units.mk0 ζ hζ0) = ℓ ^ u :=
    orderOf_mk0_pow_div hξ hgen hℓu hℓprime.pos
  have hζu_eq : Units.mk0 ζ hζ0 = ξu ^ e0 := by
    apply Units.ext
    simp only [hξu_def, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact hζ_def
  have hgcd_nN : Nat.gcd (ℓ ^ t * p ^ s) (Fintype.card F - 1) = ℓ ^ (min t u) := by
    have hℓu' : ℓ ^ u ∣ p ^ m - 1 := by rwa [hcard] at hℓu
    have hℓu1' : ¬ ℓ ^ (u + 1) ∣ p ^ m - 1 := by rwa [hcard] at hℓu1
    have h := gcd_pow_mul_pow_eq (t := t) (s := s) hℓp hm hℓu' hℓu1'
    rw [hcard]
    exact h
  have hℓvdvdN : ℓ ^ (min t u) ∣ Fintype.card F - 1 :=
    dvd_trans (pow_dvd_pow ℓ (min_le_right t u)) hℓu
  have hgcd_v : Nat.gcd (ℓ ^ (min t u)) (Fintype.card F - 1) = ℓ ^ (min t u) :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl hℓvdvdN)
  have hzz_eq : Subgroup.zpowers (ξu ^ ((ℓ ^ (min t u) : ℕ) : ℤ))
      = Subgroup.zpowers (ξu ^ (((ℓ ^ t * p ^ s : ℕ)) : ℤ)) := by
    apply (Subgroup.zpowers_eq_zpowers_iff' ξu _ _).mpr
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hordξu, hgcd_v, hgcd_nN]
  have hζmem : Units.mk0 (ζ ^ (ℓ ^ (min t u))) (pow_ne_zero _ hζ0)
      ∈ Subgroup.closure {ξu ^ (ℓ ^ t * p ^ s)} := by
    have hmk0 : Units.mk0 (ζ ^ (ℓ ^ (min t u))) (pow_ne_zero _ hζ0)
        = (Units.mk0 ζ hζ0) ^ (ℓ ^ (min t u)) := by
      apply Units.ext
      simp [Units.val_pow_eq_pow_val, Units.val_mk0]
    have hpowcomm : (Units.mk0 ζ hζ0) ^ (ℓ ^ (min t u)) = (ξu ^ (ℓ ^ (min t u))) ^ e0 := by
      rw [hζu_eq, ← pow_mul, ← pow_mul, mul_comm e0 (ℓ ^ (min t u))]
    have hmem1 : (ξu ^ (ℓ ^ (min t u))) ^ e0
        ∈ Subgroup.zpowers (ξu ^ ((ℓ ^ (min t u) : ℕ) : ℤ)) := by
      rw [← zpow_natCast ξu (ℓ ^ (min t u))]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    rw [hzz_eq, zpow_natCast ξu (ℓ ^ t * p ^ s), Subgroup.zpowers_eq_closure] at hmem1
    rwa [hmk0, hpowcomm]
  have hclosure_le : Subgroup.closure {Units.mk0 (ζ ^ (ℓ ^ (min t u))) (pow_ne_zero _ hζ0),
        ξu ^ (ℓ ^ t * p ^ s)}
      ≤ Subgroup.closure {ξu ^ (ℓ ^ t * p ^ s)} := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hζmem
    · exact Subgroup.subset_closure (Set.mem_singleton _)
  have hlam_mem : Units.mk0 lam hlam ∈ Subgroup.closure {ξu ^ (ℓ ^ t * p ^ s)} := by
    have h1 : Units.mk0 lam hlam
        ∈ Subgroup.closure {Units.mk0 (ζ ^ (ℓ ^ (min t u))) (pow_ne_zero _ hζ0),
          ξu ^ (ℓ ^ t * p ^ s)} := by
      rw [← hib]
      exact Subgroup.subset_closure (Set.mem_insert_iff.mpr (Or.inl rfl))
    exact hclosure_le h1
  have hmem' : Units.mk0 lam hlam ∈ Subgroup.zpowers (ξu ^ (ℓ ^ t * p ^ s)) := by
    rwa [← Subgroup.zpowers_eq_closure] at hlam_mem
  obtain ⟨w, hw⟩ := Subgroup.mem_zpowers_iff.mp hmem'
  set a0u : Fˣ := (ξu ^ w)⁻¹ with ha0u_def
  set a0 : F := (a0u : F) with ha0_def
  have ha0 : a0 ≠ 0 := Units.ne_zero a0u
  have ha0pow : a0 ^ (ℓ ^ t * p ^ s) * lam = 1 := by
    have e1 : (ξu ^ w) ^ (ℓ ^ t * p ^ s) = (ξu ^ (ℓ ^ t * p ^ s)) ^ w := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast]
    have hunit : a0u ^ (ℓ ^ t * p ^ s) * Units.mk0 lam hlam = 1 := by
      rw [ha0u_def, inv_pow, e1, ← hw, inv_mul_cancel]
    have hcoe := congrArg (fun u : Fˣ => (u : F)) hunit
    simpa [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hcoe
  exact ⟨a0, ha0, ha0pow, X_pow_sub_C_eq_C_mul_prod_comp_pow hdecomp ha0pow⟩

def claim_15 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP F p]
    (m t s u j : ℕ) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) (hℓp : ℓ ≠ p)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hjt : j ≤ t) (hju : j ≤ u)
    (s' : ℕ) (hs'lt : s' < m) (hs'mod : s' ≡ s [MOD m]) (k : ℕ)
    (lam a : F) (ha : a ≠ 0) (hlam : lam ≠ 0)
    (h : a ^ (ℓ ^ t * p ^ s) * lam
      = ((ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (k * ℓ ^ j))),
    Polynomial.X ^ (ℓ ^ t * p ^ s) - Polynomial.C lam
      = ∏ i ∈ Finset.range (ℓ ^ j),
        (Polynomial.X ^ (ℓ ^ (t - j))
          - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
            * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (p ^ s)

theorem prove_claim_15 : claim_15 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ m t s u j hm hcard hℓp hℓu hjt hju s' hs'lt hs'mod k
    lam a ha hlam h
  have hℓprime : ℓ.Prime := Fact.out
  have hζord := orderOf_mk0_pow_div hξ hgen hℓu hℓprime.pos
  exact X_pow_sub_C_eq_prod_ii_b hℓprime.pos hm hcard hℓu hjt hju (pow_ne_zero _ hξ) hζord
    hs'lt hs'mod ha h

def claim_16 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP F p]
    (m t s u j : ℕ) (hℓp : ℓ ≠ p)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hℓu1 : ¬ ℓ ^ (u + 1) ∣ Fintype.card F - 1)
    (hju : j < u) (hjt : j < t) (s' k : ℕ) (hkcop : Nat.Coprime k (ℓ ^ t * p ^ s))
    (a : F) (ha : a ≠ 0) (hcase : ℓ ≠ 2 ∨ t - j = 1),
    ∀ i < ℓ ^ j, Irreducible (Polynomial.X ^ (ℓ ^ (t - j))
      - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
        * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))))

theorem prove_claim_16 : claim_16 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ m t s u j hℓp hℓu hℓu1 hju hjt s' k hkcop a ha hcase i _
  have hℓprime : ℓ.Prime := Fact.out
  have hζord := orderOf_mk0_pow_div hξ hgen hℓu hℓprime.pos
  exact irreducible_X_pow_sub_C_beta hℓp hℓu1 hju hjt (pow_ne_zero _ hξ) hζord hkcop ha hcase i

def claim_17 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP F p]
    (m t s u j : ℕ) (hℓp : ℓ ≠ p)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hℓu1 : ¬ ℓ ^ (u + 1) ∣ Fintype.card F - 1)
    (hju : j < u) (hjt : j < t) (s' k : ℕ) (hkcop : Nat.Coprime k (ℓ ^ t * p ^ s))
    (a : F) (ha : a ≠ 0)
    (hnotiia : ¬ (ℓ = 2 ∧ 2 ≤ t ∧ 2 ∣ Fintype.card F - 1
      ∧ ¬ 4 ∣ Fintype.card F - 1)),
    ∀ i < ℓ ^ j, Irreducible (Polynomial.X ^ (ℓ ^ (t - j))
      - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
        * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))))

def claim_18 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP F p]
    (m t s u j : ℕ) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) (hℓp : ℓ ≠ p)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hjt : j ≤ t) (hju : j ≤ u)
    (s' : ℕ) (hs'lt : s' < m) (hs'mod : s' ≡ s [MOD m]) (k : ℕ)
    (lam a : F) (ha : a ≠ 0) (hlam : lam ≠ 0)
    (h : a ^ (ℓ ^ t * p ^ s) * lam
      = ((ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (k * ℓ ^ j)))
    (hirr : ∀ i < ℓ ^ j, Irreducible (Polynomial.X ^ (ℓ ^ (t - j))
      - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
        * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))))
    (g : Polynomial F) (hg : g.Monic) (hdvd : g ∣ Polynomial.X ^ (ℓ ^ t * p ^ s) - Polynomial.C lam),
    ∃ e : ℕ → ℕ, (∀ i < ℓ ^ j, e i ≤ p ^ s)
      ∧ g = ∏ i ∈ Finset.range (ℓ ^ j),
        (Polynomial.X ^ (ℓ ^ (t - j))
          - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹
            * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))) ^ (e i)

theorem prove_claim_18 : claim_18 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ m t s u j hm hcard hℓp hℓu hjt hju s' hs'lt hs'mod k
    lam a ha hlam h hirr g hg hdvd
  classical
  have hℓprime : ℓ.Prime := Fact.out
  set e0 : ℕ := (Fintype.card F - 1) / ℓ ^ u with he0_def
  set ζ : F := ξ ^ e0 with hζ_def
  have hζ0 : ζ ≠ 0 := by rw [hζ_def]; exact pow_ne_zero _ hξ
  have hζord : orderOf (Units.mk0 ζ hζ0) = ℓ ^ u :=
    orderOf_mk0_pow_div hξ hgen hℓu hℓprime.pos
  have hidentity := X_pow_sub_C_eq_prod_ii_b hℓprime.pos hm hcard hℓu hjt hju hζ0 hζord
    hs'lt hs'mod ha h
  rw [hidentity] at hdvd
  have hβdistinct : ∀ i ∈ Finset.range (ℓ ^ j), ∀ j' ∈ Finset.range (ℓ ^ j), i ≠ j' →
      (a ^ (ℓ ^ (t - j)))⁻¹ * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))
        ≠ (a ^ (ℓ ^ (t - j)))⁻¹ * ζ ^ (j' * ℓ ^ (u - j) + k * p ^ (m - s')) := by
    intro i hi j' hj' hij hEq
    have hi_lt : i < ℓ ^ j := Finset.mem_range.mp hi
    have hj_lt : j' < ℓ ^ j := Finset.mem_range.mp hj'
    have hζeq : ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))
        = ζ ^ (j' * ℓ ^ (u - j) + k * p ^ (m - s')) :=
      mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ha)) hEq
    have hU : (Units.mk0 ζ hζ0) ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))
        = (Units.mk0 ζ hζ0) ^ (j' * ℓ ^ (u - j) + k * p ^ (m - s')) := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
      exact hζeq
    have hmod : i * ℓ ^ (u - j) + k * p ^ (m - s')
        ≡ j' * ℓ ^ (u - j) + k * p ^ (m - s') [MOD ℓ ^ u] := by
      have h1 := (pow_eq_pow_iff_modEq).mp hU
      rwa [hζord] at h1
    have key : ∀ x y : ℕ, x ≤ y → y < ℓ ^ j →
        x * ℓ ^ (u - j) + k * p ^ (m - s') ≡ y * ℓ ^ (u - j) + k * p ^ (m - s') [MOD ℓ ^ u] →
        x = y := by
      intro x y hxy hy hmodxy
      have hdvd : ℓ ^ u ∣ (y * ℓ ^ (u - j) + k * p ^ (m - s'))
          - (x * ℓ ^ (u - j) + k * p ^ (m - s')) :=
        (Nat.modEq_iff_dvd' (by gcongr)).mp hmodxy
      have e1 : (y * ℓ ^ (u - j) + k * p ^ (m - s')) - (x * ℓ ^ (u - j) + k * p ^ (m - s'))
          = (y - x) * ℓ ^ (u - j) := by
        rw [Nat.add_sub_add_right, ← Nat.sub_mul]
      rw [e1] at hdvd
      have e2 : ℓ ^ u = ℓ ^ (u - j) * ℓ ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hju]
      rw [e2, mul_comm (ℓ ^ (u - j)) (ℓ ^ j)] at hdvd
      have hdvd2 : ℓ ^ j ∣ y - x :=
        (Nat.mul_dvd_mul_iff_right (pow_pos hℓprime.pos _)).mp hdvd
      have h0 : y - x = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd2 (lt_of_le_of_lt (Nat.sub_le y x) hy)
      omega
    rcases le_total i j' with hle | hle
    · exact hij (key i j' hle hj_lt hmod)
    · exact hij (key j' i hle hi_lt hmod.symm).symm
  obtain ⟨e, he, hgeq⟩ := exists_prod_pow_of_monic_dvd_prod_pow (Finset.range (ℓ ^ j))
    (fun i => Polynomial.X ^ (ℓ ^ (t - j))
      - Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹ * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s'))))
    (fun i _ => Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hℓprime.ne_zero))
    (fun i hi => hirr i (Finset.mem_range.mp hi))
    (by
      intro i hi j' hj' hij hPeq
      apply hβdistinct i hi j' hj' hij
      have hC : Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹ * ζ ^ (i * ℓ ^ (u - j) + k * p ^ (m - s')))
          = Polynomial.C ((a ^ (ℓ ^ (t - j)))⁻¹ * ζ ^ (j' * ℓ ^ (u - j) + k * p ^ (m - s'))) :=
        sub_right_inj.mp hPeq
      have h3 := congrArg (fun q => q.coeff 0) hC
      simp only [Polynomial.coeff_C_zero] at h3
      exact h3) (p ^ s) hg hdvd
  exact ⟨e, fun i hi => he i (Finset.mem_range.mpr hi), hgeq⟩

def claim_19 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP F p] (hℓp : ℓ ≠ p)
    (s m u : ℕ) (hm : 0 < m) (hcard : Fintype.card F = p ^ m)
    (hℓu : ℓ ^ u ∣ Fintype.card F - 1) (hℓu1 : ¬ ℓ ^ (u + 1) ∣ Fintype.card F - 1)
    (hu1 : 1 ≤ u) (s' : ℕ) (hs'lt : s' < m) (hs'mod : s' ≡ s [MOD m])
    (lam : F) (hlam : lam ≠ 0),
    (Units.mk0 lam hlam ∈ Subgroup.closure {(Units.mk0 ξ hξ) ^ ℓ} →
      ∃ a : F, a ≠ 0 ∧ a ^ (ℓ * p ^ s) * lam = 1
        ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (ℓ * p ^ s) - Polynomial.C lam
          → ∃ e : ℕ → ℕ, (∀ i < ℓ, e i ≤ p ^ s)
            ∧ g = ∏ i ∈ Finset.range ℓ,
              (Polynomial.X - Polynomial.C (a⁻¹
                * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (i * ℓ ^ (u - 1)))) ^ (e i))
    ∧ (Units.mk0 lam hlam ∉ Subgroup.closure {(Units.mk0 ξ hξ) ^ ℓ} →
      ∃ a k, 0 < k ∧ Nat.Coprime k (ℓ * p ^ s) ∧ a ≠ 0
        ∧ a ^ (ℓ * p ^ s) * lam = (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ k
        ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (ℓ * p ^ s) - Polynomial.C lam
          → ∃ e ≤ p ^ s, g = (Polynomial.X ^ ℓ
            - Polynomial.C ((a ^ ℓ)⁻¹
              * (ξ ^ ((Fintype.card F - 1) / ℓ ^ u)) ^ (k * p ^ (m - s')))) ^ e)

theorem prove_claim_19 : claim_19 := by
  intro F _ _ ξ hξ hgen p ℓ _ _ _ hℓp s m u hm hcard hℓu hℓu1 hu1 s' hs'lt hs'mod lam hlam
  exact cor4_2_aux hξ hgen hℓp hm hcard hℓu hℓu1 hu1 hs'lt hs'mod hlam

def claim_20 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (s m u : ℕ) (hm : 0 < m) (hcard : Fintype.card F = p ^ m)
    (hℓu : 2 ^ u ∣ Fintype.card F - 1) (hℓu1 : ¬ 2 ^ (u + 1) ∣ Fintype.card F - 1)
    (hu1 : 1 ≤ u) (s' : ℕ) (hs'lt : s' < m) (hs'mod : s' ≡ s [MOD m])
    (lam : F) (hlam : lam ≠ 0),
    (Units.mk0 lam hlam ∈ Subgroup.closure {(Units.mk0 ξ hξ) ^ 2} →
      ∃ a : F, a ≠ 0 ∧ a ^ (2 * p ^ s) * lam = 1
        ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (2 * p ^ s) - Polynomial.C lam
          → ∃ e0 e1, e0 ≤ p ^ s ∧ e1 ≤ p ^ s
            ∧ g = (Polynomial.X - Polynomial.C a⁻¹) ^ e0
              * (Polynomial.X + Polynomial.C a⁻¹) ^ e1)
    ∧ (Units.mk0 lam hlam ∉ Subgroup.closure {(Units.mk0 ξ hξ) ^ 2} →
      ∃ a k, 0 < k ∧ Nat.Coprime k (2 * p ^ s) ∧ a ≠ 0
        ∧ a ^ (2 * p ^ s) * lam = (ξ ^ ((Fintype.card F - 1) / 2 ^ u)) ^ k
        ∧ ∀ g : Polynomial F, g.Monic → g ∣ Polynomial.X ^ (2 * p ^ s) - Polynomial.C lam
          → ∃ e ≤ p ^ s, g = (Polynomial.X ^ 2
            - Polynomial.C ((a ^ 2)⁻¹
              * (ξ ^ ((Fintype.card F - 1) / 2 ^ u)) ^ (k * p ^ (m - s')))) ^ e)

theorem prove_claim_20 : claim_20 := by
  intro F _ _ ξ hξ hgen p _ _ hp2 s m u hm hcard hℓu hℓu1 hu1 s' hs'lt hs'mod lam hlam
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h1, h2⟩ := cor4_2_aux hξ hgen (ℓ := 2) (Ne.symm hp2) hm hcard hℓu hℓu1 hu1
    hs'lt hs'mod hlam
  constructor
  · intro hmem
    obtain ⟨a, ha, hEq, hgenl⟩ := h1 hmem
    refine ⟨a, ha, hEq, fun g hg hdvd => ?_⟩
    obtain ⟨e, he, hgeq⟩ := hgenl g hg hdvd
    have hζord : orderOf (Units.mk0 (ξ ^ ((Fintype.card F - 1) / 2 ^ u)) (pow_ne_zero _ hξ))
        = 2 ^ u := orderOf_mk0_pow_div hξ hgen hℓu Nat.prime_two.pos
    have hζneg : (ξ ^ ((Fintype.card F - 1) / 2 ^ u)) ^ (2 ^ (u - 1)) = -1 := by
      have hsq : ((ξ ^ ((Fintype.card F - 1) / 2 ^ u)) ^ (2 ^ (u - 1))) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ 2 (u - 1), Nat.sub_add_cancel hu1]
        have h1u : (Units.mk0 (ξ ^ ((Fintype.card F - 1) / 2 ^ u)) (pow_ne_zero _ hξ))
            ^ (2 ^ u) = 1 := by
          have h3 := pow_orderOf_eq_one (Units.mk0 (ξ ^ ((Fintype.card F - 1) / 2 ^ u))
            (pow_ne_zero _ hξ))
          rwa [hζord] at h3
        have h2u := congrArg (fun u : Fˣ => (u : F)) h1u
        simpa [Units.val_pow_eq_pow_val, Units.val_mk0] using h2u
      rcases (sq_eq_one_iff.mp hsq) with h | h
      · exfalso
        have hU : (Units.mk0 (ξ ^ ((Fintype.card F - 1) / 2 ^ u)) (pow_ne_zero _ hξ))
            ^ (2 ^ (u - 1)) = 1 := by
          apply Units.ext
          simp [Units.val_pow_eq_pow_val, Units.val_mk0, h]
        have hdvd : 2 ^ u ∣ 2 ^ (u - 1) := by
          rw [← hζord]; exact orderOf_dvd_iff_pow_eq_one.mpr hU
        have hle : 2 ^ u ≤ 2 ^ (u - 1) := Nat.le_of_dvd (pow_pos Nat.prime_two.pos _) hdvd
        have hlt : 2 ^ (u - 1) < 2 ^ u := by
          rw [show 2 ^ u = 2 ^ (u - 1) * 2 from by
            calc (2 : ℕ) ^ u = 2 ^ ((u - 1) + 1) := by rw [Nat.sub_add_cancel hu1]
              _ = 2 ^ (u - 1) * 2 := by rw [pow_succ]]
          have hpos : 1 ≤ 2 ^ (u - 1) := Nat.one_le_pow _ _ Nat.prime_two.pos
          omega
        omega
      · exact h
    refine ⟨e 0, e 1, he 0 (by norm_num), he 1 (by norm_num), ?_⟩
    rw [hgeq]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one, zero_mul,
      pow_zero, mul_one, one_mul, hζneg, mul_neg, mul_one, map_neg, sub_neg_eq_add]
  · intro hnot
    exact h2 hnot

def claim_21 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i)
    (p : ℕ) [Fact p.Prime] [CharP F p] (n' s : ℕ) (hn' : ¬ p ∣ n')
    (E : Type) [Field E] [Algebra F E] (η : E) (hη : IsPrimitiveRoot η n')
    (R : Finset (ZMod n'))
    (hRpair : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' →
      Disjoint ((Finset.range n').image (fun j => r * ((Fintype.card F : ZMod n')) ^ j))
        ((Finset.range n').image (fun j => r' * ((Fintype.card F : ZMod n')) ^ j)))
    (hRunion : ∀ x : ZMod n', ∃ r ∈ R,
      x ∈ (Finset.range n').image (fun j => r * ((Fintype.card F : ZMod n')) ^ j)),
    (∀ r ∈ R, Irreducible (minpoly F (η ^ (r.val))))
      ∧ Polynomial.X ^ (n' * p ^ s) - 1
        = ∏ r ∈ R, (minpoly F (η ^ (r.val))) ^ (p ^ s)

def claim_22 : Prop :=
  ∀ (ξ : @GaloisField 5 ⟨by norm_num⟩ 2) (hξ : ξ ≠ 0), orderOf (Units.mk0 ξ hξ) = 24 →
    (Polynomial.X ^ 4 - Polynomial.C (ξ ^ 5)) ∣ (Polynomial.X ^ 20 - Polynomial.C (ξ ^ 5))
    ∧ (Polynomial.X ^ 4 - Polynomial.C (ξ ^ 14)) ∣ (Polynomial.X ^ 20 - Polynomial.C (ξ ^ 13))
    ∧ ((Polynomial.X ^ 2 - Polynomial.C (ξ ^ 5)) * (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 5))
      ∣ Polynomial.X ^ 20 - Polynomial.C (ξ ^ 2))
    ∧ ((Polynomial.X ^ 2 - Polynomial.C (ξ ^ 15)) * (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 15))
      ∣ Polynomial.X ^ 20 - Polynomial.C (ξ ^ 6))
    ∧ ((Polynomial.X ^ 2 - Polynomial.C ξ) * (Polynomial.X ^ 2 + Polynomial.C ξ)
      ∣ Polynomial.X ^ 20 - Polynomial.C (ξ ^ 10))
    ∧ ((Polynomial.X ^ 2 - Polynomial.C (ξ ^ 23)) * (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 23))
      ∣ Polynomial.X ^ 20 - Polynomial.C (ξ ^ 14))
    ∧ ((Polynomial.X ^ 2 - Polynomial.C (ξ ^ 18)) * (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 18))
      ∣ Polynomial.X ^ 20 - Polynomial.C (ξ ^ 18))
    ∧ ((Polynomial.X ^ 2 - Polynomial.C (ξ ^ 11)) * (Polynomial.X ^ 2 + Polynomial.C (ξ ^ 11))
      ∣ Polynomial.X ^ 20 - Polynomial.C (ξ ^ 22))

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  classical
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ξu, hξu_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 5 2)ˣ)
  set ξ : GaloisField 5 2 := (ξu : GaloisField 5 2) with hξ_def
  have hξ : ξ ≠ 0 := Units.ne_zero ξu
  have hmk0 : Units.mk0 ξ hξ = ξu := by
    apply Units.ext
    simp only [Units.val_mk0]
    exact hξ_def
  have hnc25 : Nat.card (GaloisField 5 2) = 25 := by
    rw [GaloisField.card 5 2 (by norm_num)]; norm_num
  have hord24 : orderOf ξu = 24 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξu_gen, Nat.card_units, hnc25]
  have hξ25 : ξ ^ 25 = ξ := by
    have h1 : ξu ^ 24 = 1 := by
      rw [← hord24]; exact pow_orderOf_eq_one _
    have h2 := congrArg (fun u : (GaloisField 5 2)ˣ => (u : GaloisField 5 2)) h1
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h2
    have h2' : ξ ^ 24 = 1 := h2
    calc ξ ^ 25 = ξ ^ 24 * ξ := by rw [← pow_succ]
      _ = ξ := by rw [h2', one_mul]
  have hξne : ξ ^ 5 ≠ ξ := by
    intro h5eq
    have hξ4 : ξ ^ 4 = 1 := by
      have e : ξ ^ 5 = ξ * ξ ^ 4 := by
        rw [← pow_succ' ξ 4]
      have h2 : ξ * ξ ^ 4 = ξ * 1 := by rw [← e, h5eq, mul_one]
      exact mul_left_cancel₀ hξ h2
    have hU : ξu ^ 4 = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact hξ4
    have hdvdNow : orderOf ξu ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hU
    rw [hord24] at hdvdNow
    have hle : 24 ≤ 4 := Nat.le_of_dvd (by norm_num) hdvdNow
    omega
  have hdvd1 : (Polynomial.X ^ 4 - Polynomial.C (ξ ^ 5))
      ∣ (Polynomial.X ^ 20 - Polynomial.C (ξ ^ 5)) :=
    (h ξ hξ (by rw [hmk0]; exact hord24)).1
  have hdvd2 : (Polynomial.X ^ 4 - Polynomial.C (ξ ^ 5))
      ∣ (Polynomial.X ^ 20 - Polynomial.C ξ) := by
    have hsub := sub_dvd_pow_sub_pow (Polynomial.X ^ 4 : Polynomial (GaloisField 5 2))
      (Polynomial.C (ξ ^ 5)) 5
    rwa [← pow_mul, ← Polynomial.C_pow, ← pow_mul, hξ25] at hsub
  have hdiff : (Polynomial.X ^ 4 - Polynomial.C (ξ ^ 5))
      ∣ Polynomial.C (ξ ^ 5 - ξ) := by
    have h3 := dvd_sub hdvd2 hdvd1
    have e : (Polynomial.X ^ 20 - Polynomial.C ξ)
        - (Polynomial.X ^ 20 - Polynomial.C (ξ ^ 5)) = Polynomial.C (ξ ^ 5 - ξ) := by
      rw [map_sub]; ring
    rwa [e] at h3
  have hle := Polynomial.natDegree_le_of_dvd hdiff
    (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hξne))
  rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_C] at hle
  norm_num at hle

def claim_23 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (ξ : F) (hξ : ξ ≠ 0)
    (hgen : ∀ a : F, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i) (hcard : Fintype.card F = 16),
    ∃ r1 r2 r3 : F, r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0
      ∧ ¬ IsomN 20 r1 r2 ∧ ¬ IsomN 20 r1 r3 ∧ ¬ IsomN 20 r2 r3
      ∧ ∀ r : F, r ≠ 0 → IsomN 20 r r1 ∨ IsomN 20 r r2 ∨ IsomN 20 r r3

theorem refute_claim_23 : ¬ claim_23 := by
  intro h
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  obtain ⟨ξu, hξu_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  set ξ : GaloisField 2 4 := (ξu : GaloisField 2 4) with hξ_def
  have hξ : ξ ≠ 0 := Units.ne_zero ξu
  have hmk0 : Units.mk0 ξ hξ = ξu := by
    apply Units.ext
    simp only [Units.val_mk0]
    exact hξ_def
  have hnc16 : Nat.card (GaloisField 2 4) = 16 := by
    rw [GaloisField.card 2 4 (by norm_num)]; norm_num
  have hcard16 : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, hnc16]
  have hord15 : orderOf ξu = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξu_gen, Nat.card_units, hnc16]
  have hgen : ∀ a : GaloisField 2 4, a ≠ 0 → ∃ i : ℕ, a = ξ ^ i := by
    intro a ha
    obtain ⟨i, hi⟩ := exists_nat_pow_eq_of_mem_zpowers (hξu_gen (Units.mk0 a ha))
    have h2 := congrArg (fun u : (GaloisField 2 4)ˣ => (u : GaloisField 2 4)) hi
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at h2
    exact ⟨i, h2.symm⟩
  obtain ⟨r1, r2, r3, hr1, hr2, hr3, h12, h13, h23, -⟩ :=
    h (GaloisField 2 4) ξ hξ hgen hcard16
  have h20 : ξu ^ 20 = ξu ^ 5 := by
    rw [← pow_mod_orderOf ξu 20, hord15]
  have hkey : ∀ r : GaloisField 2 4, r ≠ 0 → IsomN 20 r 1 ∨ IsomN 20 r ξ := by
    intro r hr
    set ru : (GaloisField 2 4)ˣ := Units.mk0 r hr with hru_def
    set H : Subgroup (GaloisField 2 4)ˣ := Subgroup.zpowers (ξu ^ 5) with hH_def
    set K : Subgroup (GaloisField 2 4)ˣ := Subgroup.closure {ru, ξu ^ 20} with hK_def
    have hHcard : Nat.card H = 3 := by
      rw [hH_def, Nat.card_zpowers, orderOf_pow, hord15]; norm_num
    have hHK : H ≤ K := by
      rw [hH_def, hK_def, Subgroup.zpowers_eq_closure, h20]
      exact Subgroup.closure_mono (Set.singleton_subset_iff.mpr
        (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _))))
    have hcardK_dvd15 : Nat.card K ∣ 15 := by
      have h1 := Subgroup.card_dvd_of_le (show K ≤ ⊤ from le_top)
      rwa [Subgroup.card_top, Nat.card_units, hnc16] at h1
    have hcardK_3dvd : 3 ∣ Nat.card K := by
      have h1 := Subgroup.card_dvd_of_le hHK
      rwa [hHcard] at h1
    have hcardK_cases : Nat.card K = 3 ∨ Nat.card K = 15 := by
      have key : ∀ c : ℕ, 3 ∣ c → c ∣ 15 → c = 3 ∨ c = 5 ∨ c = 15 := by
        intro c hc1 hc2
        obtain ⟨a, ha⟩ := hc1
        obtain ⟨b, hb⟩ := hc2
        have hab : a * b = 5 := by
          have h3 : 3 * (a * b) = 15 := by rw [hb, ha]; ring
          omega
        have ha5 : a ∣ 5 := ⟨b, hab.symm⟩
        rcases (Nat.dvd_prime (by norm_num)).mp ha5 with h | h
        · exact Or.inl (by rw [ha, h])
        · exact Or.inr (Or.inr (by rw [ha, h]))
      rcases key _ hcardK_3dvd hcardK_dvd15 with h1 | h1 | h1
      · exact Or.inl h1
      · exfalso; rw [h1] at hcardK_3dvd; norm_num at hcardK_3dvd
      · exact Or.inr h1
    have hmk01 : Units.mk0 (1 : GaloisField 2 4) one_ne_zero = 1 := by
      apply Units.ext
      simp [Units.val_mk0]
    rcases hcardK_cases with hc | hc
    · left
      have hKH : K = H := (Subgroup.eq_of_le_of_card_ge hHK (by omega)).symm
      have hruH : ru ∈ H := by
        have h1 : ru ∈ K := Subgroup.subset_closure (Set.mem_insert_iff.mpr (Or.inl rfl))
        rwa [hKH] at h1
      have hclosure_eq : Subgroup.closure {ru, ξu ^ 20}
          = Subgroup.closure {Units.mk0 (1 : GaloisField 2 4) one_ne_zero, ξu ^ 20} := by
        rw [hmk01, h20, Subgroup.closure_insert_one, ← Subgroup.zpowers_eq_closure]
        calc Subgroup.closure {ru, ξu ^ 5} = K := by rw [hK_def, h20]
          _ = H := hKH
          _ = Subgroup.zpowers (ξu ^ 5) := rfl
      rw [hru_def, ← hmk0] at hclosure_eq
      obtain ⟨k, a0, hkpos, hkcop, ha0, hEq, -⟩ :=
        thm_ii_imp_iii' hξ hgen (show 0 < 20 by norm_num) hr one_ne_zero hclosure_eq
      exact IsomN.of_iii' (show 0 < 20 by norm_num) hr one_ne_zero hkcop a0 ha0 hEq
    · right
      have hKtop : K = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [hc, Nat.card_units, hnc16]
      have hcl_ξ : Subgroup.closure {ξu, ξu ^ 20} = ⊤ := by
        apply le_antisymm le_top
        rw [← Subgroup.zpowers_mk0_eq_top hξ hgen, hmk0, Subgroup.zpowers_eq_closure]
        exact Subgroup.closure_mono (Set.singleton_subset_iff.mpr
          (Set.mem_insert_iff.mpr (Or.inl rfl)))
      have hclosure_eq : Subgroup.closure {ru, ξu ^ 20}
          = Subgroup.closure {ξu, ξu ^ 20} := by
        rw [hcl_ξ]
        exact hKtop
      rw [hru_def, ← hmk0] at hclosure_eq
      obtain ⟨k, a0, hkpos, hkcop, ha0, hEq, -⟩ :=
        thm_ii_imp_iii' hξ hgen (show 0 < 20 by norm_num) hr hξ hclosure_eq
      exact IsomN.of_iii' (show 0 < 20 by norm_num) hr hξ hkcop a0 ha0 hEq
  rcases hkey r1 hr1 with h1 | h1 <;> rcases hkey r2 hr2 with h2 | h2 <;>
    rcases hkey r3 hr3 with h3 | h3
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)

def claim_24 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (h2par : 2 ∣ Fintype.card F - 1 ∧ ¬ 4 ∣ Fintype.card F - 1)
    (h4qp1 : 4 ∣ Fintype.card F + 1)
    (e : ℕ) (he2 : 2 ≤ e)
    (hepar : 2 ^ e ∣ Fintype.card F + 1 ∧ ¬ 2 ^ (e + 1) ∣ Fintype.card F + 1)
    (H : ℕ → Finset F)
    (hH1 : H 1 = {0})
    (hHstep : ∀ i : ℕ, 2 ≤ i → i < e →
      (H i : Set F) = {y : F | ∃ h ∈ H (i - 1),
        y = ((h + 1) / 2) ^ ((Fintype.card F + 1) / 4)
          ∨ y = -(((h + 1) / 2) ^ ((Fintype.card F + 1) / 4))})
    (hHe : (H e : Set F) = {y : F | ∃ h ∈ H (e - 1),
        y = ((h - 1) / 2) ^ ((Fintype.card F + 1) / 4)
          ∨ y = -(((h - 1) / 2) ^ ((Fintype.card F + 1) / 4))})
    (hHstable : ∀ i : ℕ, e < i → H i = H e)
    (t b c : ℕ) (ht : 1 ≤ t)
    (hbc : (t ≤ e - 1 ∧ b = t ∧ c = 0) ∨ (e ≤ t ∧ b = e ∧ c = 1)),
    Polynomial.X ^ (2 ^ t) + 1
      = ∏ h ∈ H t, (Polynomial.X ^ (2 ^ (t - b + 1))
          - Polynomial.C (2 * h) * Polynomial.X ^ (2 ^ (t - b))
          + Polynomial.C (((-1 : F)) ^ c))
    ∧ ∀ h ∈ H t, Irreducible (Polynomial.X ^ (2 ^ (t - b + 1))
        - Polynomial.C (2 * h) * Polynomial.X ^ (2 ^ (t - b))
        + Polynomial.C (((-1 : F)) ^ c))
    ∧ ∀ (p : ℕ) [Fact p.Prime] [CharP F p] (s : ℕ) (lam a : F) (ha : a ≠ 0)
        (hlam : lam ≠ 0) (ht2 : 2 ≤ t) (haeq : a ^ (2 ^ t * p ^ s) * lam = -1)
        (g : Polynomial F) (hg : g.Monic)
        (hdvd : g ∣ Polynomial.X ^ (2 ^ t * p ^ s) - Polynomial.C lam),
        ∃ ef : F → ℕ, (∀ u ∈ H t, ef u ≤ p ^ s)
          ∧ ∃ sc : F, sc ≠ 0 ∧ g = Polynomial.C sc
            * ∏ u ∈ H t, (Polynomial.C (a ^ (2 ^ (t - b + 1)))
                * Polynomial.X ^ (2 ^ (t - b + 1))
                - Polynomial.C (2 * a ^ (2 ^ (t - b)) * u) * Polynomial.X ^ (2 ^ (t - b))
                + Polynomial.C (((-1 : F)) ^ c)) ^ (ef u)

def claim_25 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n)
    (a : F) (ha : a ≠ 0),
    ((∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n →
        ℓ ∣ orderOf (Units.mk0 a ha)
          ∧ ¬ ℓ ∣ (Fintype.card F - 1) / orderOf (Units.mk0 a ha))
      ∧ (4 ∣ n → 4 ∣ Fintype.card F - 1))
    ↔ Irreducible (Polynomial.X ^ n - Polynomial.C a)

end Audit.A3505
