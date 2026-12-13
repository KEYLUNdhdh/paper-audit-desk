import Mathlib

set_option autoImplicit false

namespace Audit.A2927

def IsOneDimCM (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] : Prop :=
  ringKrullDim R = 1 ∧ IsLocalRing.depth (ModuleCat.of R R) = 1

def IsHilbertCoeffs {R : Type} [CommRing R] (I : Ideal R) (e₀ e₁ : ℤ) : Prop :=
  0 < e₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ l : ℕ, Module.length R (R ⧸ I ^ (n + 1)) = (l : ℕ∞) ∧
      (l : ℤ) = e₀ * ((n + 1 : ℕ) : ℤ) - e₁

noncomputable def fracSubalgebra (R : Type) [CommRing R] (I : Ideal R) (a : R) :
    Subalgebra R (Localization (nonZeroDivisors R)) :=
  Algebra.adjoin R
    {y : Localization (nonZeroDivisors R) |
      ∃ x ∈ I, algebraMap R (Localization (nonZeroDivisors R)) a * y =
        algebraMap R (Localization (nonZeroDivisors R)) x}

noncomputable def minGenNum (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : ℕ :=
  sInf {n : ℕ | ∃ s : Finset M, s.card = n ∧ Submodule.span R (s : Set M) = ⊤}

def idealIntegralClosure {R : Type} [CommRing R] (I : Ideal R) : Set R :=
  {x : R | ∃ n : ℕ, 1 ≤ n ∧ ∃ c : Fin n → R,
    (∀ k : Fin n, c k ∈ I ^ (k.val + 1)) ∧
    x ^ n + ∑ k : Fin n, c k * x ^ (n - 1 - k.val) = 0}

noncomputable def cmType (R : Type) [CommRing R] [IsLocalRing R] : ℕ∞ :=
  Module.length R
    (CategoryTheory.Abelian.Ext
      (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R R) 1)

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    IsOneDimCM R →
    ∀ (I : Ideal R), I.radical = IsLocalRing.maximalIdeal R →
    ∀ (a : R), a ∈ I →
    ∀ (hr : ∃ n : ℕ, I ^ (n + 1) = Ideal.span {a} * I ^ n),
      let Q : Ideal R := Ideal.span {a}
      let r : ℕ := Nat.find hr
      let S := fracSubalgebra R I a
      let Rbar := integralClosure R (Localization (nonZeroDivisors R))
      (∃ e₀ e₁ : ℤ, IsHilbertCoeffs I e₀ e₁) ∧
      ∀ e₀ e₁ : ℤ, IsHilbertCoeffs I e₀ e₁ →
        Module.length R (R ⧸ Q) = (e₀.toNat : ℕ∞) ∧
        0 ≤ e₁ ∧
        Module.length R ((I ^ r : Submodule R R) ⧸ Submodule.comap (I ^ r).subtype (Q ^ r)) =
          (e₁.toNat : ℕ∞) ∧
        Module.length R (S ⧸ LinearMap.range (Algebra.linearMap R S)) = (e₁.toNat : ℕ∞) ∧
        Module.length R (S ⧸ LinearMap.range (Algebra.linearMap R S)) ≤
          Module.length R (Rbar ⧸ LinearMap.range (Algebra.linearMap R Rbar))

def claim_2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    IsOneDimCM R →
    ∀ (I : Ideal R), I.radical = IsLocalRing.maximalIdeal R →
    ∀ (a : R), a ∈ I →
    ∀ (hr : ∃ n : ℕ, I ^ (n + 1) = Ideal.span {a} * I ^ n),
      let Q : Ideal R := Ideal.span {a}
      let r : ℕ := Nat.find hr
      ∀ e₀ e₁ : ℤ, IsHilbertCoeffs I e₀ e₁ →
        (r : ℤ) ≤ e₁ ∧
        (minGenNum R (I ⧸ Submodule.comap I.subtype Q) : ℤ) = (minGenNum R I : ℤ) - 1 ∧
        ((minGenNum R (I ⧸ Submodule.comap I.subtype Q) : ℕ) : ℕ∞) ≤
          Module.length R (I ⧸ Submodule.comap I.subtype Q) ∧
        (∃ lIQ lRI : ℕ,
          Module.length R (I ⧸ Submodule.comap I.subtype Q) = (lIQ : ℕ∞) ∧
          Module.length R (R ⧸ I) = (lRI : ℕ∞) ∧
          (lIQ : ℤ) = e₀ - (lRI : ℤ) ∧
          (lIQ : ℤ) ≤ e₁) ∧
        (((minGenNum R (I ⧸ Submodule.comap I.subtype Q) : ℕ) : ℕ∞) =
            Module.length R (I ⧸ Submodule.comap I.subtype Q) ↔
          IsLocalRing.maximalIdeal R * I ≤ Q) ∧
        (IsLocalRing.maximalIdeal R * I ≤ Q ↔
          IsLocalRing.maximalIdeal R * I = IsLocalRing.maximalIdeal R * Q) ∧
        ((0 ≤ e₁ ∧ Module.length R (I ⧸ Submodule.comap I.subtype Q) = (e₁.toNat : ℕ∞)) ↔
          I ^ (2 : ℕ) = Q * I)

def claim_3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    IsOneDimCM R →
    (∀ (I J : Ideal R),
      I.radical = IsLocalRing.maximalIdeal R →
      J.radical = IsLocalRing.maximalIdeal R →
      ∀ (a : R), a ∈ I → (∃ n : ℕ, I ^ (n + 1) = Ideal.span {a} * I ^ n) →
      I ≤ J → (J : Set R) ⊆ idealIntegralClosure I →
      (∃ eJ₀ eJ₁ : ℤ, IsHilbertCoeffs J eJ₀ eJ₁) ∧
      ∀ eI₀ eI₁ eJ₀ eJ₁ : ℤ, IsHilbertCoeffs I eI₀ eI₁ → IsHilbertCoeffs J eJ₀ eJ₁ →
        eI₁ ≤ eJ₁) ∧
    (¬ (∃ (_ : IsDomain R), IsDiscreteValuationRing R) →
      ∀ (a : R), (Ideal.span {a}).radical = IsLocalRing.maximalIdeal R →
        let Q : Ideal R := Ideal.span {a}
        let I : Ideal R := Submodule.colon Q (IsLocalRing.maximalIdeal R)
        (∃ e₀ e₁ : ℤ, IsHilbertCoeffs I e₀ e₁) ∧
        ∀ e₀ e₁ : ℤ, IsHilbertCoeffs I e₀ e₁ →
          0 ≤ e₁ ∧ (e₁.toNat : ℕ∞) = cmType R)

def claim_4 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (k₁ : Type) [Field k₁] [Algebra (IsLocalRing.ResidueField R) k₁],
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsLocalRing R₁) (_ : IsNoetherianRing R₁)
      (φ : R →+* R₁),
      letI : Algebra R R₁ := φ.toAlgebra
      ∃ (_ : IsLocalHom φ),
        letI : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R₁) :=
          (IsLocalRing.ResidueField.map φ).toAlgebra
        Module.Flat R R₁ ∧
        IsLocalRing.maximalIdeal R₁ = Ideal.map φ (IsLocalRing.maximalIdeal R) ∧
        Nonempty (IsLocalRing.ResidueField R₁ ≃ₐ[IsLocalRing.ResidueField R] k₁)

private theorem exists_nonZeroDivisor_in_max {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hCM : IsOneDimCM R) :
    ∃ x ∈ IsLocalRing.maximalIdeal R, x ∈ nonZeroDivisors R := by
  have hlt : IsLocalRing.maximalIdeal R • (⊤ : Submodule R R) < ⊤ := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hdepth : (IsLocalRing.maximalIdeal R).depth (ModuleCat.of R R) = 1 := hCM.2
  rw [Ideal.depth_eq_sSup_length_isRegular _ _ hlt] at hdepth
  have h1 : (1 : ℕ∞) ≤ sSup {x : ℕ∞ | ∃ rs : List R,
      ∃ (_ : RingTheory.Sequence.IsRegular R rs) (_ : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R),
        (rs.length : ℕ∞) = x} := by
    rw [hdepth]
  have h0lt : (0 : ℕ∞) < sSup {x : ℕ∞ | ∃ rs : List R,
      ∃ (_ : RingTheory.Sequence.IsRegular R rs) (_ : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R),
        (rs.length : ℕ∞) = x} := lt_of_lt_of_le (by decide) h1
  rcases lt_sSup_iff.mp h0lt with ⟨y, ⟨rs, hreg, hmem, rfl⟩, hypos⟩
  cases rs with
  | nil => simp at hypos
  | cons x xs =>
      refine ⟨x, hmem x List.mem_cons_self, ?_⟩
      have hxreg : IsSMulRegular R x := ((RingTheory.Sequence.isRegular_cons_iff R x xs).mp hreg).1
      exact mem_nonZeroDivisors_iff_left.mpr fun r hr => hxreg (by simpa [mul_comm] using hr)

private theorem reduction_elem_nonZeroDivisor {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hCM : IsOneDimCM R) {I : Ideal R}
    (hI : I.radical = IsLocalRing.maximalIdeal R) {a : R}
    (hr : ∃ n : ℕ, I ^ (n + 1) = Ideal.span {a} * I ^ n) :
    a ∈ nonZeroDivisors R := by
  rcases exists_nonZeroDivisor_in_max hCM with ⟨x, hxm, hxreg⟩
  rcases hr with ⟨r, hred⟩
  have hxrad : x ∈ I.radical := hI.symm ▸ hxm
  rcases hxrad with ⟨k, hxk⟩
  have hxpow : x ^ (k * (r + 1)) ∈ Ideal.span {a} := by
    have h1 : x ^ (k * (r + 1)) ∈ I ^ (r + 1) := by
      rw [pow_mul]
      exact Ideal.pow_mem_pow hxk (r + 1)
    rw [hred] at h1
    exact Ideal.mul_le_left h1
  rcases Ideal.mem_span_singleton.mp hxpow with ⟨c, hc⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  have hxy : x ^ (k * (r + 1)) * y = 0 := by
    rw [hc, mul_assoc, mul_comm c y, ← mul_assoc, hy, zero_mul]
  have hxpow_reg : x ^ (k * (r + 1)) ∈ nonZeroDivisors R := pow_mem hxreg (k * (r + 1))
  exact (mem_nonZeroDivisors_iff_left.mp hxpow_reg) y hxy

private theorem radical_eq_max_of_reduction {R : Type} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I.radical = IsLocalRing.maximalIdeal R) {a : R} (ha : a ∈ I)
    (hr : ∃ n : ℕ, I ^ (n + 1) = Ideal.span {a} * I ^ n) :
    (Ideal.span {a}).radical = IsLocalRing.maximalIdeal R := by
  apply le_antisymm
  · rw [← hI]
    exact Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  · rcases hr with ⟨r, hred⟩
    rw [← hI]
    intro x ⟨k, hxk⟩
    refine ⟨k * (r + 1), ?_⟩
    rw [pow_mul]
    have h1 : (x ^ k) ^ (r + 1) ∈ I ^ (r + 1) := Ideal.pow_mem_pow hxk (r + 1)
    rw [hred] at h1
    exact Ideal.mul_le_left h1

private noncomputable def modQuotOfAnn {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (hsmul : ∀ x ∈ I, ∀ m : M, x • m = 0) : Module (R ⧸ I) M where
  smul q v := Quotient.liftOn' q (fun r => r • v) (fun r₁ r₂ hr => by
    have hsub : r₁ - r₂ ∈ I := by
      have h1 : -r₁ + r₂ ∈ I := QuotientAddGroup.leftRel_apply.mp hr
      have h2 : -(-r₁ + r₂) ∈ I := I.neg_mem h1
      have heq : -(-r₁ + r₂) = r₁ - r₂ := by ring
      rwa [heq] at h2
    exact sub_eq_zero.mp (by rw [← sub_smul]; exact hsmul _ hsub v))
  one_smul v := one_smul R v
  mul_smul q₁ q₂ v := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ => mul_smul r₁ r₂ v
  smul_zero q := Quotient.inductionOn' q fun r => smul_zero r
  smul_add q v₁ v₂ := Quotient.inductionOn' q fun r => smul_add r v₁ v₂
  add_smul q₁ q₂ v := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ => add_smul r₁ r₂ v
  zero_smul v := zero_smul R v

private theorem modQuotOfAnn_mk_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (hsmul : ∀ x ∈ I, ∀ m : M, x • m = 0) (r : R) (v : M) :
    @HSMul.hSMul (R ⧸ I) M M (@instHSMul _ _ (modQuotOfAnn I hsmul).toSMul)
      (Ideal.Quotient.mk I r) v = r • v := rfl

private theorem scalarTower_modQuotOfAnn {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (hsmul : ∀ x ∈ I, ∀ m : M, x • m = 0) :
    let _ : Module (R ⧸ I) M := modQuotOfAnn I hsmul
    IsScalarTower R (R ⧸ I) M := by
  let _ : Module (R ⧸ I) M := modQuotOfAnn I hsmul
  refine ⟨fun r q v => ?_⟩
  refine Quotient.inductionOn' q fun s => ?_
  exact mul_smul r s v

private theorem length_eq_finrank_of_quotModule {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module (R ⧸ IsLocalRing.maximalIdeal R) M]
    [IsScalarTower R (R ⧸ IsLocalRing.maximalIdeal R) M] [Module.Finite R M] :
    Module.length R M = (Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) M : ℕ∞) := by
  letI : Field (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  haveI : Module.Finite (R ⧸ IsLocalRing.maximalIdeal R) M :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ IsLocalRing.maximalIdeal R) M
  have hiso : Submodule R M ≃o Submodule (R ⧸ IsLocalRing.maximalIdeal R) M :=
    { toFun := fun N =>
        { carrier := N
          add_mem' := N.add_mem'
          zero_mem' := N.zero_mem'
          smul_mem' := fun c x hx => by
            rcases Ideal.Quotient.mk_surjective c with ⟨r, rfl⟩
            change (algebraMap R (R ⧸ IsLocalRing.maximalIdeal R) r) • x ∈ N
            rw [algebraMap_smul]
            exact N.smul_mem r hx }
      invFun := fun N => N.restrictScalars R
      left_inv := fun N => by ext x; rfl
      right_inv := fun N => by ext x; rfl
      map_rel_iff' := Iff.rfl }
  have hlen : Module.length R M = Module.length (R ⧸ IsLocalRing.maximalIdeal R) M := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Module.coe_length]
    exact Order.krullDim_eq_of_orderIso hiso
  rw [hlen]
  exact Module.length_eq_finrank (R ⧸ IsLocalRing.maximalIdeal R) M

private theorem length_ne_top_of_ann {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hann : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊥) :
    Module.length R M ≠ ⊤ := by
  letI : Field (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  have hsmul : ∀ x ∈ IsLocalRing.maximalIdeal R, ∀ m : M, x • m = 0 := fun x hx m =>
    (Submodule.mem_bot R).mp (hann ▸ Submodule.smul_mem_smul hx Submodule.mem_top)
  letI : Module (R ⧸ IsLocalRing.maximalIdeal R) M :=
    modQuotOfAnn (IsLocalRing.maximalIdeal R) hsmul
  haveI : IsScalarTower R (R ⧸ IsLocalRing.maximalIdeal R) M :=
    scalarTower_modQuotOfAnn (IsLocalRing.maximalIdeal R) hsmul
  rw [length_eq_finrank_of_quotModule (R := R) (M := M)]
  exact ENat.natCast_ne_top _

private theorem length_quot_pow_max_ne_top {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ k : ℕ, Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ k) ≠ ⊤
  | 0 => by
      have hsub : Subsingleton (R ⧸ IsLocalRing.maximalIdeal R ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]
        infer_instance
      have : Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ 0) = 0 :=
        @Module.length_eq_zero _ _ _ _ _ hsub
      rw [this]; exact ENat.natCast_ne_top 0
  | k + 1 => by
      let m := IsLocalRing.maximalIdeal R
      let N : Submodule R (R ⧸ m ^ (k + 1)) := Submodule.map (Submodule.mkQ (m ^ (k + 1))) (m ^ k)
      have hle : m ^ (k + 1) ≤ m ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
      let g : (R ⧸ m ^ (k + 1)) →ₗ[R] (R ⧸ m ^ k) :=
        Submodule.factor hle
      have hsurj : Function.Surjective g := Submodule.factor_surjective hle
      have hex : Function.Exact N.subtype g := by
        intro x
        simp only [Set.mem_range, Submodule.subtype_apply, N, g]
        constructor
        · intro hx
          rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
          have hr : r ∈ m ^ k := (Ideal.Quotient.eq_zero_iff_mem).mp hx
          exact ⟨⟨Submodule.mkQ (m ^ (k + 1)) r, ⟨r, hr, rfl⟩⟩, rfl⟩
        · rintro ⟨⟨y, ⟨r, hr, rfl⟩⟩, rfl⟩
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr
      have hadd := Module.length_eq_add_of_exact N.subtype g Subtype.val_injective hsurj hex
      have hN_fin : Module.length R N ≠ ⊤ := by
        haveI : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
        have hann : m • (⊤ : Submodule R N) = ⊥ := by
          rw [eq_bot_iff]
          intro z hz
          refine Submodule.smul_induction_on hz ?_ ?_
          · intro r hr y _
            rcases y with ⟨yval, ⟨a, ha, rfl⟩⟩
            rw [Submodule.mem_bot]
            apply Subtype.ext
            show r • Submodule.mkQ (m ^ (k + 1)) a = 0
            rw [← map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
              pow_succ']
            exact Ideal.mul_mem_mul hr ha
          · intro u v hu hv
            rw [Submodule.mem_bot] at hu hv ⊢
            rw [hu, hv, add_zero]
        exact length_ne_top_of_ann hann
      rw [hadd]
      exact WithTop.add_ne_top.mpr ⟨hN_fin, length_quot_pow_max_ne_top k⟩

private theorem length_quot_ne_top_of_radical_eq_max {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {J : Ideal R} (hJ : J.radical = IsLocalRing.maximalIdeal R) :
    Module.length R (R ⧸ J) ≠ ⊤ := by
  have hle : IsLocalRing.maximalIdeal R ≤ J.radical := le_of_eq hJ.symm
  rcases Ideal.exists_pow_le_of_le_radical_of_fg hle (IsNoetherian.noetherian _) with ⟨k, hk⟩
  have hle_len : Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ k) :=
    Module.length_le_of_surjective (Submodule.factor hk) (Submodule.factor_surjective hk)
  exact ne_top_of_le_ne_top (length_quot_pow_max_ne_top k) hle_len

private theorem length_quot_span_pow {R : Type} [CommRing R] {a : R} (ha : a ∈ nonZeroDivisors R) :
    ∀ n : ℕ, Module.length R (R ⧸ Ideal.span {a} ^ n) = n * Module.length R (R ⧸ Ideal.span {a})
  | 0 => by
      have hsub : Subsingleton (R ⧸ Ideal.span {a} ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]; infer_instance
      have : Module.length R (R ⧸ Ideal.span {a} ^ 0) = 0 :=
        @Module.length_eq_zero _ _ _ _ _ hsub
      simp [this]
  | n + 1 => by
      let Q : Ideal R := Ideal.span {a}
      have hle : Q ^ (n + 1) ≤ Q := by
        rw [pow_succ]
        exact Ideal.mul_le_right
      let f : (R ⧸ Q ^ n) →ₗ[R] (R ⧸ Q ^ (n + 1)) :=
        Submodule.liftQ (Q ^ n) ((Submodule.mkQ (Q ^ (n + 1))).comp (LinearMap.lsmul R R a))
          (by
            intro x hx
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.lsmul_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
            rw [pow_succ']
            exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton a)) hx)
      let g : (R ⧸ Q ^ (n + 1)) →ₗ[R] (R ⧸ Q) := Submodule.factor hle
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
        have hmem : a * r ∈ Q ^ (n + 1) := by
          have hx' : Submodule.Quotient.mk (p := Q ^ (n + 1)) (a * r) = 0 := hx
          exact (Submodule.Quotient.mk_eq_zero _).mp hx'
        have hpow_span : Q ^ (n + 1) = Ideal.span {a ^ (n + 1)} := by
          simp [Q, Ideal.span_singleton_pow]
        have hpow_span_n : Q ^ n = Ideal.span {a ^ n} := by
          simp [Q, Ideal.span_singleton_pow]
        rw [hpow_span, Ideal.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        have hmul : a * r = a * (a ^ n * c) := by
          rw [hc, pow_succ', mul_assoc]
        have hr : r = a ^ n * c := by
          have h0 : a * (r - a ^ n * c) = 0 := by rw [mul_sub, hmul, sub_self]
          exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp ha) _ h0)
        rw [Ideal.Quotient.eq_zero_iff_mem, hpow_span_n, Ideal.mem_span_singleton]
        exact ⟨c, hr⟩
      have hsurj : Function.Surjective g := Submodule.factor_surjective hle
      have hex : Function.Exact f g := by
        intro x
        rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
        simp only [Set.mem_range, g, f]
        constructor
        · intro hx
          have hrQ : r ∈ Q := (Ideal.Quotient.eq_zero_iff_mem).mp hx
          rcases Ideal.mem_span_singleton.mp hrQ with ⟨s, rfl⟩
          exact ⟨Ideal.Quotient.mk (Q ^ n) s, rfl⟩
        · rintro ⟨y, hy⟩
          rcases Ideal.Quotient.mk_surjective y with ⟨s, rfl⟩
          have hsub : r - a * s ∈ Q ^ (n + 1) := by
            have hy' : Submodule.Quotient.mk (p := Q ^ (n + 1)) (a * s) =
                Submodule.Quotient.mk (p := Q ^ (n + 1)) r := hy
            exact Ideal.Quotient.eq.mp hy'.symm
          have hrQ : r ∈ Q := by
            have h1 : a * s ∈ Q := Ideal.mul_mem_right s Q (Ideal.subset_span rfl)
            have h2 : r - a * s ∈ Q := hle hsub
            simpa using Q.add_mem h2 h1
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hrQ
      have hadd := Module.length_eq_add_of_exact f g hinj hsurj hex
      rw [hadd, length_quot_span_pow ha n]
      push_cast
      ring

private theorem length_quot_add_subquot {R : Type} [CommRing R] {Q I : Ideal R} (hQI : Q ≤ I) :
    Module.length R (R ⧸ Q) =
      Module.length R (I ⧸ Submodule.comap I.subtype Q) + Module.length R (R ⧸ I) := by
  let f : (I ⧸ Submodule.comap I.subtype Q) →ₗ[R] (R ⧸ Q) :=
    Submodule.liftQ (Submodule.comap I.subtype Q) ((Submodule.mkQ Q).comp I.subtype)
      (fun x hx => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.subtype_apply, Submodule.Quotient.mk_eq_zero]
        exact hx)
  let g : (R ⧸ Q) →ₗ[R] (R ⧸ I) := Submodule.factor hQI
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hx
  have hsurj : Function.Surjective g := Submodule.factor_surjective hQI
  have hex : Function.Exact f g := by
    intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
    simp only [Set.mem_range, f, g]
    constructor
    · intro hx
      have hrI : r ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hx
      exact ⟨Submodule.Quotient.mk ⟨r, hrI⟩, rfl⟩
    · rintro ⟨y, hy⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨z, rfl⟩
      have hsub : (z : R) - r ∈ Q := by
        have : Ideal.Quotient.mk Q (z : R) = Ideal.Quotient.mk Q r := by simpa using hy
        exact Ideal.Quotient.eq.mp this
      have hrI : r ∈ I := by
        have h1 : (z : R) - r ∈ I := hQI hsub
        have h2 : (z : R) - ((z : R) - r) ∈ I := I.sub_mem z.2 h1
        simpa using h2
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hrI
  exact Module.length_eq_add_of_exact f g hinj hsurj hex

private noncomputable def fracInv {R : Type} [CommRing R] {a : R} (ha : a ∈ nonZeroDivisors R) :
    Localization (nonZeroDivisors R) :=
  ((IsLocalization.map_units (Localization (nonZeroDivisors R)) ⟨a, ha⟩).unit⁻¹ : _)

private theorem fracInv_mul {R : Type} [CommRing R] {a : R} (ha : a ∈ nonZeroDivisors R) :
    algebraMap R (Localization (nonZeroDivisors R)) a * fracInv ha = 1 := by
  simp [fracInv]

private theorem mul_fracInv {R : Type} [CommRing R] {a : R} (ha : a ∈ nonZeroDivisors R) :
    fracInv ha * algebraMap R (Localization (nonZeroDivisors R)) a = 1 := by
  rw [mul_comm, fracInv_mul]

private noncomputable def fracPowSubmod {R : Type} [CommRing R] (I : Ideal R) {a : R}
    (ha : a ∈ nonZeroDivisors R) (n : ℕ) : Submodule R (Localization (nonZeroDivisors R)) :=
  Submodule.map ((LinearMap.mulLeft R (fracInv ha ^ n)).comp (Algebra.linearMap R _)) (I ^ n)

private theorem mem_fracPowSubmod {R : Type} [CommRing R] {I : Ideal R} {a : R}
    (ha : a ∈ nonZeroDivisors R) {n : ℕ} {y : Localization (nonZeroDivisors R)} :
    y ∈ fracPowSubmod I ha n ↔ ∃ x ∈ I ^ n, y = algebraMap R _ x * fracInv ha ^ n := by
  simp only [fracPowSubmod, Submodule.mem_map, LinearMap.comp_apply, Algebra.linearMap_apply,
    LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, mul_comm _ _⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, mul_comm _ _⟩

private theorem fracPowSubmod_mono {R : Type} [CommRing R] {I : Ideal R} {a : R}
    (haI : a ∈ I) (ha : a ∈ nonZeroDivisors R) (n : ℕ) :
    fracPowSubmod I ha n ≤ fracPowSubmod I ha (n + 1) := by
  intro y hy
  rw [mem_fracPowSubmod] at hy ⊢
  rcases hy with ⟨x, hx, rfl⟩
  refine ⟨a * x, ?_, ?_⟩
  · rw [pow_succ']
    exact Ideal.mul_mem_mul haI hx
  · rw [map_mul, pow_succ']
    calc algebraMap R _ x * fracInv ha ^ n
        = (algebraMap R _ a * fracInv ha) * (algebraMap R _ x * fracInv ha ^ n) := by
            rw [fracInv_mul, one_mul]
      _ = algebraMap R _ a * algebraMap R _ x * (fracInv ha * fracInv ha ^ n) := by ring

private theorem fracPowSubmod_le_of_le {R : Type} [CommRing R] {I : Ideal R} {a : R}
    (haI : a ∈ I) (ha : a ∈ nonZeroDivisors R) {m n : ℕ} (hmn : m ≤ n) :
    fracPowSubmod I ha m ≤ fracPowSubmod I ha n := by
  induction hmn with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (fracPowSubmod_mono haI ha _)

private theorem pow_reduction_eq {R : Type} [CommRing R] {I : Ideal R} {a : R}
    {r : ℕ} (hred : I ^ (r + 1) = Ideal.span {a} * I ^ r) :
    ∀ k : ℕ, I ^ (r + k) = Ideal.span {a ^ k} * I ^ r
  | 0 => by simp
  | k + 1 => by
      rw [← add_assoc, pow_succ', Ideal.mul_comm, ← pow_succ]
      have h1 : I ^ (r + k + 1) = I * I ^ (r + k) := by rw [pow_succ']
      rw [h1, pow_reduction_eq hred k, ← mul_assoc, Ideal.mul_comm I, mul_assoc, ← pow_succ',
        hred, ← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← pow_succ]

private theorem fracPowSubmod_eq_of_ge {R : Type} [CommRing R] {I : Ideal R} {a : R}
    (haI : a ∈ I) (ha : a ∈ nonZeroDivisors R) {r : ℕ}
    (hred : I ^ (r + 1) = Ideal.span {a} * I ^ r) {n : ℕ} (hn : r ≤ n) :
    fracPowSubmod I ha n = fracPowSubmod I ha r := by
  apply le_antisymm
  · intro y hy
    rw [mem_fracPowSubmod] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_reduction_eq hred k] at hx
    rcases Ideal.mem_span_singleton_mul.mp hx with ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    simp only [map_mul, map_pow, pow_add]
    have hcancel : algebraMap R (Localization (nonZeroDivisors R)) a ^ k * fracInv ha ^ k = 1 := by
      rw [← mul_pow, fracInv_mul, one_pow]
    calc algebraMap R _ a ^ k * algebraMap R _ w * (fracInv ha ^ r * fracInv ha ^ k)
        = (algebraMap R _ a ^ k * fracInv ha ^ k) * (algebraMap R _ w * fracInv ha ^ r) := by ring
      _ = algebraMap R _ w * fracInv ha ^ r := by rw [hcancel, one_mul]
  · exact fracPowSubmod_le_of_le haI ha hn

private theorem fracSubalgebra_eq_fracPowSubmod {R : Type} [CommRing R] {I : Ideal R} {a : R}
    (haI : a ∈ I) (ha : a ∈ nonZeroDivisors R) {r : ℕ}
    (hred : I ^ (r + 1) = Ideal.span {a} * I ^ r) :
    (fracSubalgebra R I a).toSubmodule = fracPowSubmod I ha r := by
  let Qloc := Localization (nonZeroDivisors R)
  have h1_mem : (1 : Qloc) ∈ fracPowSubmod I ha r := by
    rw [mem_fracPowSubmod]
    refine ⟨a ^ r, Ideal.pow_mem_pow haI r, ?_⟩
    rw [map_pow, ← mul_pow, fracInv_mul, one_pow]
  have hmul_mem : ∀ y z : Qloc, y ∈ fracPowSubmod I ha r → z ∈ fracPowSubmod I ha r →
      y * z ∈ fracPowSubmod I ha r := by
    intro y z hy hz
    rw [mem_fracPowSubmod] at hy hz
    rcases hy with ⟨x₁, hx₁, rfl⟩
    rcases hz with ⟨x₂, hx₂, rfl⟩
    have hmem2r : algebraMap R Qloc (x₁ * x₂) * fracInv ha ^ (r + r) ∈ fracPowSubmod I ha (r + r) := by
      rw [mem_fracPowSubmod]
      exact ⟨x₁ * x₂, by rw [pow_add]; exact Ideal.mul_mem_mul hx₁ hx₂, rfl⟩
    rw [fracPowSubmod_eq_of_ge haI ha hred (Nat.le_add_right r r)] at hmem2r
    convert hmem2r using 1
    rw [map_mul, pow_add]
    ring
  apply le_antisymm
  · let T : Subalgebra R Qloc :=
      { carrier := fracPowSubmod I ha r
        mul_mem' := fun {y z} hy hz => hmul_mem y z hy hz
        one_mem' := h1_mem
        add_mem' := (fracPowSubmod I ha r).add_mem'
        zero_mem' := (fracPowSubmod I ha r).zero_mem'
        algebraMap_mem' := fun c => by
          have : algebraMap R Qloc c = c • (1 : Qloc) := by simp [Algebra.smul_def]
          rw [this]
          exact (fracPowSubmod I ha r).smul_mem c h1_mem }
    change (fracSubalgebra R I a : Set Qloc) ⊆ (T : Set Qloc)
    change fracSubalgebra R I a ≤ T
    rw [fracSubalgebra, Algebra.adjoin_le_iff]
    rintro y ⟨x, hx, hxy⟩
    have hy_eq : y = algebraMap R Qloc x * fracInv ha := by
      calc y = (fracInv ha * algebraMap R Qloc a) * y := by rw [mul_fracInv, one_mul]
        _ = fracInv ha * (algebraMap R Qloc a * y) := by rw [mul_assoc]
        _ = fracInv ha * algebraMap R Qloc x := by rw [hxy]
        _ = algebraMap R Qloc x * fracInv ha := mul_comm _ _
    have hy1 : y ∈ fracPowSubmod I ha 1 := by
      rw [mem_fracPowSubmod]
      exact ⟨x, by simpa using hx, by simpa using hy_eq⟩
    by_cases hr0 : r = 0
    · subst hr0
      rw [fracPowSubmod_eq_of_ge haI ha hred (Nat.zero_le 1)] at hy1
      exact hy1
    · exact fracPowSubmod_le_of_le haI ha (Nat.one_le_iff_ne_zero.mpr hr0) hy1
  · intro y hy
    rw [mem_fracPowSubmod] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hgen : ∀ n : ℕ, ∀ z ∈ I ^ n, algebraMap R Qloc z * fracInv ha ^ n ∈ fracSubalgebra R I a := by
      intro n
      induction n with
      | zero =>
          intro z _
          simp only [pow_zero, mul_one]
          exact Subalgebra.algebraMap_mem _ z
      | succ n ih =>
          intro z hz
          rw [pow_succ'] at hz
          refine Submodule.mul_induction_on hz ?_ ?_
          · intro u hu v hv
            have hu_mem : algebraMap R Qloc u * fracInv ha ∈ fracSubalgebra R I a := by
              refine Algebra.subset_adjoin ?_
              refine ⟨u, hu, ?_⟩
              rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]
            have hv_mem := ih v hv
            have heq : algebraMap R Qloc (u * v) * fracInv ha ^ (n + 1) =
                (algebraMap R Qloc u * fracInv ha) * (algebraMap R Qloc v * fracInv ha ^ n) := by
              rw [map_mul, pow_succ']
              ring
            rw [heq]
            exact Subalgebra.mul_mem _ hu_mem hv_mem
          · intro z₁ z₂ hz₁ hz₂
            rw [map_add, add_mul]
            exact Subalgebra.add_mem _ hz₁ hz₂
    exact hgen r x hx

private noncomputable def isoPowQuotFrac {R : Type} [CommRing R] (I : Ideal R) {a : R}
    (haI : a ∈ I) (ha : a ∈ nonZeroDivisors R) (n : ℕ) :
    ((I ^ n : Submodule R R) ⧸ Submodule.comap (I ^ n).subtype (Ideal.span {a} ^ n)) ≃ₗ[R]
      (fracPowSubmod I ha n ⧸
        (⊥ : Subalgebra R (Localization (nonZeroDivisors R))).toSubmodule.comap
          (fracPowSubmod I ha n).subtype) := by
  let Qloc := Localization (nonZeroDivisors R)
  let Q : Ideal R := Ideal.span {a}
  let ψ : (I ^ n : Submodule R R) →ₗ[R] fracPowSubmod I ha n :=
    { toFun := fun x => ⟨algebraMap R Qloc x.1 * fracInv ha ^ n,
        (mem_fracPowSubmod ha).mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => by ext; simp [map_add, add_mul]
      map_smul' := fun c x => by
        ext
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul,
          Algebra.smul_def, map_mul, mul_assoc]
        rfl }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rcases (mem_fracPowSubmod ha).mp hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let R1 : Submodule R (fracPowSubmod I ha n) :=
    (⊥ : Subalgebra R Qloc).toSubmodule.comap (fracPowSubmod I ha n).subtype
  have hker : R1.comap ψ = Submodule.comap (I ^ n).subtype (Q ^ n) := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_comap, R1, Algebra.mem_bot, Set.mem_range, Subalgebra.mem_toSubmodule,
      Submodule.subtype_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨c, hc⟩
      have hmul : algebraMap R Qloc x = algebraMap R Qloc (c * a ^ n) := by
        rw [map_mul, map_pow]
        calc algebraMap R Qloc x
            = algebraMap R Qloc x * (fracInv ha ^ n * algebraMap R Qloc a ^ n) := by
                rw [← mul_pow, mul_fracInv, one_pow, mul_one]
          _ = (algebraMap R Qloc x * fracInv ha ^ n) * algebraMap R Qloc a ^ n := by ring
          _ = algebraMap R Qloc c * algebraMap R Qloc a ^ n := by rw [← hc]
      have hinj := IsLocalization.injective Qloc (le_refl (nonZeroDivisors R))
      have hx_eq : x = c * a ^ n := hinj hmul
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨c, by rw [hx_eq, mul_comm]⟩
    · intro hxQ
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxQ
      rcases hxQ with ⟨c, hcx⟩
      refine ⟨c, ?_⟩
      rw [hcx, map_mul, map_pow]
      have hcancel : algebraMap R Qloc a ^ n * fracInv ha ^ n = 1 := by
        rw [← mul_pow, fracInv_mul, one_pow]
      calc algebraMap R Qloc c
          = algebraMap R Qloc c * (algebraMap R Qloc a ^ n * fracInv ha ^ n) := by
              rw [hcancel, mul_one]
        _ = algebraMap R Qloc a ^ n * algebraMap R Qloc c * fracInv ha ^ n := by ring
  let φ := (Submodule.mkQ R1).comp ψ
  have hφ_surj : Function.Surjective φ := (Submodule.mkQ_surjective R1).comp hψ_surj
  have hφ_ker : LinearMap.ker φ = Submodule.comap (I ^ n).subtype (Q ^ n) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hker]
  exact (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hφ_surj)

private theorem length_subalg_quot_eq {R : Type} [CommRing R] {I : Ideal R} {a : R}
    (haI : a ∈ I) (ha : a ∈ nonZeroDivisors R) {r : ℕ}
    (hred : I ^ (r + 1) = Ideal.span {a} * I ^ r) :
    Module.length R ((I ^ r : Submodule R R) ⧸ Submodule.comap (I ^ r).subtype (Ideal.span {a} ^ r)) =
      Module.length R
        ((fracSubalgebra R I a) ⧸ LinearMap.range (Algebra.linearMap R (fracSubalgebra R I a))) := by
  let Qloc := Localization (nonZeroDivisors R)
  let S := fracSubalgebra R I a
  have hS : S.toSubmodule = fracPowSubmod I ha r := fracSubalgebra_eq_fracPowSubmod haI ha hred
  have h1 := (isoPowQuotFrac I haI ha r).length_eq
  rw [h1]
  let e1 : fracPowSubmod I ha r ≃ₗ[R] S :=
    LinearEquiv.ofEq (fracPowSubmod I ha r) S.toSubmodule hS.symm
  have hsub : ((⊥ : Subalgebra R Qloc).toSubmodule.comap (fracPowSubmod I ha r).subtype).map
      e1.toLinearMap = LinearMap.range (Algebra.linearMap R S) := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      Subalgebra.mem_toSubmodule, Algebra.mem_bot, Set.mem_range, LinearMap.mem_range,
      Algebra.linearMap_apply]
    constructor
    · rintro ⟨⟨z, hz⟩, ⟨c, hc⟩, heq⟩
      refine ⟨c, ?_⟩
      apply Subtype.ext
      have hz_eq : z = y := congrArg Subtype.val heq
      exact hc.trans hz_eq
    · rintro ⟨c, hc⟩
      refine ⟨⟨y, hS ▸ hy⟩, ⟨c, congrArg Subtype.val hc⟩, rfl⟩
  exact (Submodule.Quotient.equiv _ _ e1 hsub).length_eq

private theorem ideal_pow_mono {R : Type} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => le_refl _
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact Ideal.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ideal_pow_mono h n hx) (h hy)

private theorem fracSubalgebra_le_integralClosure {R : Type} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {a : R} (haI : a ∈ I) (ha : a ∈ nonZeroDivisors R) {r : ℕ}
    (hred : I ^ (r + 1) = Ideal.span {a} * I ^ r) :
    fracSubalgebra R I a ≤ integralClosure R (Localization (nonZeroDivisors R)) := by
  let S := fracSubalgebra R I a
  have hS : S.toSubmodule = fracPowSubmod I ha r := fracSubalgebra_eq_fracPowSubmod haI ha hred
  have hfg : S.toSubmodule.FG := by
    rw [hS, fracPowSubmod]
    exact (IsNoetherian.noetherian (I ^ r)).map _
  haveI : Module.Finite R S := Module.Finite.iff_fg.mpr hfg
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  intro y hy
  exact (Algebra.IsIntegral.isIntegral (R := R) (⟨y, hy⟩ : S)).map S.val

private theorem hilbertCoeffs_unique {R : Type} [CommRing R] {I : Ideal R}
    {e₀ e₁ e₀' e₁' : ℤ} (h1 : IsHilbertCoeffs I e₀ e₁) (h2 : IsHilbertCoeffs I e₀' e₁') :
    e₀ = e₀' ∧ e₁ = e₁' := by
  rcases h1 with ⟨_, N₁, hN₁⟩
  rcases h2 with ⟨_, N₂, hN₂⟩
  let n := max N₁ N₂
  rcases hN₁ n (le_max_left _ _) with ⟨l₁, hl₁, heq₁⟩
  rcases hN₂ n (le_max_right _ _) with ⟨l₂, hl₂, heq₂⟩
  rcases hN₁ (n + 1) (le_trans (le_max_left _ _) (Nat.le_succ _)) with ⟨l₁', hl₁', heq₁'⟩
  rcases hN₂ (n + 1) (le_trans (le_max_right _ _) (Nat.le_succ _)) with ⟨l₂', hl₂', heq₂'⟩
  have heq_l : l₁ = l₂ := Nat.cast_inj.mp (hl₁.symm.trans hl₂)
  have heq_l' : l₁' = l₂' := Nat.cast_inj.mp (hl₁'.symm.trans hl₂')
  rw [heq_l] at heq₁
  rw [heq_l'] at heq₁'
  have hdiff : e₀ * ((n + 1 + 1 : ℕ) : ℤ) - e₁ = e₀' * ((n + 1 + 1 : ℕ) : ℤ) - e₁' :=
    heq₁'.symm.trans heq₂'
  have hsame : e₀ * ((n + 1 : ℕ) : ℤ) - e₁ = e₀' * ((n + 1 : ℕ) : ℤ) - e₁' :=
    heq₁.symm.trans heq₂
  push_cast at hdiff hsame
  have he0 : e₀ = e₀' := by linear_combination hdiff - hsame
  have he1 : e₁ = e₁' := by rw [he0] at hsame; linarith
  exact ⟨he0, he1⟩

private theorem length_R_mod_Q_pos {R : Type} [CommRing R] [IsLocalRing R]
    {a : R} (hQ : (Ideal.span {a}).radical = IsLocalRing.maximalIdeal R) :
    0 < Module.length R (R ⧸ Ideal.span {a}) := by
  rw [Module.length_pos_iff]
  have hne : Ideal.span {a} ≠ ⊤ := by
    intro htop
    have : (Ideal.span {a}).radical = ⊤ := by rw [htop, Ideal.radical_top]
    rw [hQ] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top this
  exact Ideal.Quotient.nontrivial_iff.mpr hne

private theorem exists_hilbertCoeffs_explicit {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hCM : IsOneDimCM R) {I : Ideal R}
    (hI : I.radical = IsLocalRing.maximalIdeal R) {a : R} (haI : a ∈ I)
    (hr : ∃ n : ℕ, I ^ (n + 1) = Ideal.span {a} * I ^ n) :
    let Q : Ideal R := Ideal.span {a}
    let r : ℕ := Nat.find hr
    ∃ lQ lS : ℕ,
      Module.length R (R ⧸ Q) = (lQ : ℕ∞) ∧
      Module.length R ((I ^ r : Submodule R R) ⧸ Submodule.comap (I ^ r).subtype (Q ^ r)) = (lS : ℕ∞) ∧
      IsHilbertCoeffs I (lQ : ℤ) (lS : ℤ) := by
  intro Q r
  have ha : a ∈ nonZeroDivisors R := reduction_elem_nonZeroDivisor hCM hI hr
  have hQrad : Q.radical = IsLocalRing.maximalIdeal R := radical_eq_max_of_reduction hI haI hr
  have hQ_fin : Module.length R (R ⧸ Q) ≠ ⊤ := length_quot_ne_top_of_radical_eq_max hQrad
  obtain ⟨lQ, hlQ⟩ := ENat.ne_top_iff_exists.mp hQ_fin
  have hlQ_pos : 0 < lQ := by
    have hp := length_R_mod_Q_pos hQrad
    rw [← hlQ] at hp
    exact_mod_cast hp
  have hQr_le : Q ^ r ≤ I ^ r := ideal_pow_mono ((Ideal.span_singleton_le_iff_mem _).mpr haI) r
  have hQr_fin : Module.length R (R ⧸ Q ^ r) ≠ ⊤ := by
    rw [length_quot_span_pow ha r, ← hlQ]
    exact WithTop.mul_ne_top (ENat.natCast_ne_top r) (ENat.natCast_ne_top lQ)
  have hIrQr_fin : Module.length R ((I ^ r : Submodule R R) ⧸ Submodule.comap (I ^ r).subtype (Q ^ r)) ≠ ⊤ := by
    have hadd := length_quot_add_subquot hQr_le
    rw [hadd] at hQr_fin
    exact (WithTop.add_ne_top.mp hQr_fin).1
  obtain ⟨lS, hlS⟩ := ENat.ne_top_iff_exists.mp hIrQr_fin
  refine ⟨lQ, lS, hlQ.symm, hlS.symm, Nat.cast_pos.mpr hlQ_pos, r, ?_⟩
  intro n hn
  have hred : I ^ (r + 1) = Q * I ^ r := Nat.find_spec hr
  have hQn1_le : Q ^ (n + 1) ≤ I ^ (n + 1) :=
    ideal_pow_mono ((Ideal.span_singleton_le_iff_mem _).mpr haI) (n + 1)
  have hadd := length_quot_add_subquot hQn1_le
  have hlen_sub : Module.length R ((I ^ (n + 1) : Submodule R R) ⧸
      Submodule.comap (I ^ (n + 1)).subtype (Q ^ (n + 1))) = (lS : ℕ∞) := by
    rw [(isoPowQuotFrac I haI ha (n + 1)).length_eq]
    have hfp : fracPowSubmod I ha (n + 1) = fracPowSubmod I ha r :=
      fracPowSubmod_eq_of_ge haI ha hred (Nat.le_succ_of_le hn)
    let e : fracPowSubmod I ha (n + 1) ≃ₗ[R] fracPowSubmod I ha r :=
      LinearEquiv.ofEq _ _ hfp
    have hsub : ((⊥ : Subalgebra R (Localization (nonZeroDivisors R))).toSubmodule.comap
        (fracPowSubmod I ha (n + 1)).subtype).map e.toLinearMap =
        (⊥ : Subalgebra R (Localization (nonZeroDivisors R))).toSubmodule.comap
          (fracPowSubmod I ha r).subtype := by
      ext ⟨y, hy⟩
      simp [e]
    rw [(Submodule.Quotient.equiv _ _ e hsub).length_eq, ← (isoPowQuotFrac I haI ha r).length_eq,
      ← hlS]
  have hQpow := length_quot_span_pow ha (n + 1)
  rw [← hlQ] at hQpow
  rw [hQpow, hlen_sub] at hadd
  have hI_fin : Module.length R (R ⧸ I ^ (n + 1)) ≠ ⊤ := by
    have hne : ((n + 1 : ℕ) : ℕ∞) * (lQ : ℕ∞) ≠ ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top _) (ENat.natCast_ne_top _)
    rw [hadd] at hne
    exact (WithTop.add_ne_top.mp hne).2
  obtain ⟨lI, hlI⟩ := ENat.ne_top_iff_exists.mp hI_fin
  refine ⟨lI, hlI.symm, ?_⟩
  rw [← hlI] at hadd
  have hnat : (n + 1) * lQ = lS + lI := by
    have : (((n + 1) * lQ : ℕ) : ℕ∞) = ((lS + lI : ℕ) : ℕ∞) := by
      push_cast
      exact hadd
    exact Nat.cast_inj.mp this
  have hint : (((n + 1) * lQ : ℕ) : ℤ) = ((lS + lI : ℕ) : ℤ) := congrArg Nat.cast hnat
  push_cast at hint ⊢
  linarith

theorem prove_claim_1 : claim_1 := by
  intro R _ _ _ hCM I hI a haI hr
  intro Q r S Rbar
  have ha : a ∈ nonZeroDivisors R := reduction_elem_nonZeroDivisor hCM hI hr
  have hred : I ^ (r + 1) = Q * I ^ r := Nat.find_spec hr
  rcases exists_hilbertCoeffs_explicit hCM hI haI hr with ⟨lQ, lS, hlQ, hlS, hHC⟩
  refine ⟨⟨(lQ : ℤ), (lS : ℤ), hHC⟩, ?_⟩
  intro e₀ e₁ he
  rcases hilbertCoeffs_unique he hHC with ⟨rfl, rfl⟩
  have hSlen := length_subalg_quot_eq haI ha hred
  have hSRbar : S ≤ Rbar := fracSubalgebra_le_integralClosure haI ha hred
  have hle_Rbar : Module.length R (S ⧸ LinearMap.range (Algebra.linearMap R S)) ≤
      Module.length R (Rbar ⧸ LinearMap.range (Algebra.linearMap R Rbar)) := by
    let incl : S →ₗ[R] Rbar :=
      { toFun := fun x => ⟨x.1, hSRbar x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f : (S ⧸ LinearMap.range (Algebra.linearMap R S)) →ₗ[R]
        (Rbar ⧸ LinearMap.range (Algebra.linearMap R Rbar)) :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp incl) (by
        rintro x ⟨c, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Algebra.linearMap_apply]
        exact ⟨c, rfl⟩)
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [f, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Algebra.linearMap_apply] at hx ⊢
      rcases hx with ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      exact congrArg (fun z : Rbar => (z : Localization (nonZeroDivisors R))) hc
    exact Module.length_le_of_injective f hinj
  refine ⟨?_, Int.natCast_nonneg lS, ?_, ?_, hle_Rbar⟩
  · simpa using hlQ
  · simpa using hlS
  · rw [← hSlen]; simpa using hlS

private theorem minGenNum_eq_length_quot {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (minGenNum R M : ℕ∞) =
      Module.length R (M ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M))) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let k := R ⧸ m
  let V := M ⧸ (m • (⊤ : Submodule R M))
  letI : Field k := Ideal.Quotient.field m
  have hsmul : ∀ x ∈ m, ∀ v : V, x • v = 0 := by
    intro x hx v
    rcases Submodule.Quotient.mk_surjective _ v with ⟨y, rfl⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  letI : Module k V := modQuotOfAnn m hsmul
  haveI : IsScalarTower R k V := scalarTower_modQuotOfAnn m hsmul
  haveI : Module.Finite R V := Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  haveI : Module.Finite k V := Module.Finite.of_restrictScalars_finite R k V
  rw [length_eq_finrank_of_quotModule (R := R) (M := V)]
  congr 1
  let d := Module.finrank k V
  apply le_antisymm
  · let b : Module.Basis (Fin d) k V := Module.finBasis k V
    have hlift : ∀ i : Fin d, ∃ v : M, Submodule.Quotient.mk v = b i :=
      fun i => Submodule.Quotient.mk_surjective _ (b i)
    choose v hv using hlift
    let s : Finset M := Finset.univ.image v
    have hspan : Submodule.span R (s : Set M) = ⊤ := by
      let N : Submodule R M := Submodule.span R (s : Set M)
      have hsup : N ⊔ (m • ⊤) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hbx : (Submodule.Quotient.mk x : V) ∈ Submodule.span k (Set.range b) := by
          rw [b.span_eq]; trivial
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hbx
        rcases hbx with ⟨c, hc⟩
        have hlift_c : ∀ i : Fin d, ∃ r : R, Ideal.Quotient.mk m r = c i :=
          fun i => Ideal.Quotient.mk_surjective (c i)
        choose r hr using hlift_c
        let y : M := ∑ i : Fin d, r i • v i
        have hyN : y ∈ N := Submodule.sum_mem N fun i _ =>
          Submodule.smul_mem N (r i) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ i))))
        have hsub : x - y ∈ m • (⊤ : Submodule R M) := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
          rw [← hc, Finsupp.sum_fintype c (fun i a => a • b i) (fun i => zero_smul k (b i))]
          change ∑ i : Fin d, c i • b i = Submodule.mkQ (m • ⊤) (∑ i : Fin d, r i • v i)
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hr i, ← hv i]
          rfl
        have hxy : x = y + (x - y) := by abel
        rw [hxy]
        exact Submodule.add_mem_sup hyN hsub
      have hQ_fg : (⊤ : Submodule R (M ⧸ N)).FG :=
        Module.Finite.fg_top (R := R) (M := M ⧸ N)
      have hQ_le : (⊤ : Submodule R (M ⧸ N)) ≤ m • (⊤ : Submodule R (M ⧸ N)) := by
        intro q _
        rcases Submodule.Quotient.mk_surjective N q with ⟨x, rfl⟩
        have hx : x ∈ N ⊔ (m • ⊤) := by rw [hsup]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b', hb', rfl⟩
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).mpr ha, zero_add]
        refine Submodule.smul_induction_on hb' ?_ ?_
        · intro r hr w _
          rw [Submodule.Quotient.mk_smul]
          exact Submodule.smul_mem_smul hr Submodule.mem_top
        · intro u w hu hw
          rw [Submodule.Quotient.mk_add]
          exact Submodule.add_mem _ hu hw
      have hbot : (⊤ : Submodule R (M ⧸ N)) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson m ⊤ hQ_fg hQ_le
          (by simpa [Ring.jacobson] using IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R))
      rw [eq_top_iff]
      intro x _
      have : (Submodule.Quotient.mk x : M ⧸ N) = 0 := by
        have hx : (Submodule.Quotient.mk x : M ⧸ N) ∈ (⊥ : Submodule R (M ⧸ N)) :=
          hbot ▸ Submodule.mem_top
        exact (Submodule.mem_bot R).mp hx
      exact (Submodule.Quotient.mk_eq_zero N).mp this
    have hcard : s.card ≤ d := le_trans Finset.card_image_le (by simp)
    exact le_trans (Nat.sInf_le ⟨s, rfl, hspan⟩) hcard
  · have hne : {n : ℕ | ∃ s : Finset M, s.card = n ∧ Submodule.span R (s : Set M) = ⊤}.Nonempty := by
      rcases Module.Finite.fg_top (R := R) (M := M) with ⟨s, hs⟩
      exact ⟨s.card, s, rfl, hs⟩
    refine le_csInf hne ?_
    rintro n ⟨s, rfl, hs⟩
    let φ : (s → k) →ₗ[k] V :=
      Fintype.linearCombination k (fun x : s => (Submodule.Quotient.mk x.1 : V))
    have hsurj : Function.Surjective φ := by
      intro v
      rcases Submodule.Quotient.mk_surjective _ v with ⟨y, rfl⟩
      have hy : y ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
      rw [Submodule.mem_span_finset] at hy
      rcases hy with ⟨f, _, rfl⟩
      refine ⟨fun x => Ideal.Quotient.mk m (f x.1), ?_⟩
      simp only [φ, Fintype.linearCombination_apply]
      change ∑ x : s, Ideal.Quotient.mk m (f x.1) • (Submodule.mkQ (m • ⊤) x.1 : V) =
        Submodule.mkQ (m • ⊤) (∑ x ∈ s, f x • x)
      rw [map_sum, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul]
      rfl
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa [Module.finrank_pi] using hle

private theorem length_le_of_strict_chain {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {r : ℕ} (L : Fin (r + 1) → Submodule R M) (hL : StrictMono L) :
    (r : ℕ∞) ≤ Module.length R M := by
  let s : LTSeries (Submodule R M) :=
    { length := r
      toFun := L
      step := fun i => hL i.castSucc_lt_succ }
  rw [← WithBot.coe_le_coe, Module.coe_length]
  exact le_iSup (fun t : LTSeries (Submodule R M) => (t.length : WithBot ℕ∞)) s

private theorem minGenNum_quot_reduction {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {I : Ideal R} {a : R} (haI : a ∈ I)
    (ha_not_mI : a ∉ IsLocalRing.maximalIdeal R * I) :
    minGenNum R (I ⧸ Submodule.comap I.subtype (Ideal.span {a})) + 1 = minGenNum R I := by
  let m := IsLocalRing.maximalIdeal R
  let Q : Ideal R := Ideal.span {a}
  haveI : Module.Finite R I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  haveI : Module.Finite R (I ⧸ Submodule.comap I.subtype Q) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  let VI := I ⧸ (m • (⊤ : Submodule R I))
  let VIQ := (I ⧸ Submodule.comap I.subtype Q) ⧸
    (m • (⊤ : Submodule R (I ⧸ Submodule.comap I.subtype Q)))
  let a_bar : VI := Submodule.Quotient.mk ⟨a, haI⟩
  have ha_bar_ne : a_bar ≠ 0 := by
    intro hz
    have hmem : (⟨a, haI⟩ : I) ∈ m • (⊤ : Submodule R I) :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    have hmem2 : a ∈ m * I := by
      have : (⟨a, haI⟩ : I).1 ∈ (m • (⊤ : Submodule R I)).map I.subtype :=
        ⟨⟨a, haI⟩, hmem, rfl⟩
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul] at this
      exact this
    exact ha_not_mI hmem2
  let f : (R ⧸ m) →ₗ[R] VI :=
    Submodule.liftQ m (LinearMap.toSpanSingleton R VI a_bar) (by
      intro r hr
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      show r • (Submodule.Quotient.mk ⟨a, haI⟩ : VI) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem]
    by_contra hrm
    rcases (IsLocalRing.notMem_maximalIdeal.mp hrm) with ⟨u, rfl⟩
    have h0 : (u : R) • a_bar = 0 := hq
    have ha0 : a_bar = 0 := by
      calc a_bar = ((u⁻¹ : Rˣ) : R) • ((u : R) • a_bar) := by
            rw [← mul_smul, Units.inv_mul, one_smul]
        _ = 0 := by rw [h0, smul_zero]
    exact ha_bar_ne ha0
  let π : VI →ₗ[R] VIQ :=
    Submodule.liftQ (m • ⊤) ((Submodule.mkQ _).comp (Submodule.mkQ (Submodule.comap I.subtype Q)))
      (by
        intro x hx
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro r hr y _
          rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul hr Submodule.mem_top
        · intro u v hu hv
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, hu, hv, add_zero])
  have hπ_surj : Function.Surjective π := by
    intro w
    rcases Submodule.Quotient.mk_surjective _ w with ⟨y, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨z, rfl⟩
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  have hex : Function.Exact f π := by
    intro v
    simp only [Set.mem_range]
    constructor
    · intro hv
      rcases Submodule.Quotient.mk_surjective _ v with ⟨x, rfl⟩
      have hmk : Submodule.Quotient.mk x ∈ m • (⊤ : Submodule R (I ⧸ Submodule.comap I.subtype Q)) :=
        (Submodule.Quotient.mk_eq_zero _).mp hv
      have hmem_sup : x ∈ (Submodule.comap I.subtype Q) ⊔ (m • (⊤ : Submodule R I)) := by
        have h1 : Submodule.Quotient.mk x ∈
            (m • (⊤ : Submodule R I)).map (Submodule.mkQ (Submodule.comap I.subtype Q)) := by
          rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
        rcases h1 with ⟨y, hy, hyx⟩
        have hdiff : x - y ∈ Submodule.comap I.subtype Q := (Submodule.Quotient.eq _).mp hyx.symm
        have hxy : x = (x - y) + y := by abel
        rw [hxy]
        exact Submodule.add_mem_sup hdiff hy
      rcases Submodule.mem_sup.mp hmem_sup with ⟨q, hq, w, hw, rfl⟩
      rcases Ideal.mem_span_singleton.mp hq with ⟨c, hc⟩
      have hq_eq : q = c • (⟨a, haI⟩ : I) := by
        ext; simpa [smul_eq_mul, mul_comm] using hc
      refine ⟨Ideal.Quotient.mk m c, ?_⟩
      show c • a_bar = Submodule.Quotient.mk (q + w)
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hw, add_zero, hq_eq,
        Submodule.Quotient.mk_smul]
    · rintro ⟨q, rfl⟩
      rcases Ideal.Quotient.mk_surjective q with ⟨c, rfl⟩
      show π (c • a_bar) = 0
      rw [map_smul]
      have h0 : π a_bar = 0 := by
        change Submodule.mkQ (m • ⊤) (Submodule.mkQ (Submodule.comap I.subtype Q) ⟨a, haI⟩) = 0
        have haQ : (⟨a, haI⟩ : I) ∈ Submodule.comap I.subtype Q := Ideal.subset_span rfl
        have hzero : Submodule.mkQ (Submodule.comap I.subtype Q) ⟨a, haI⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr haQ
        rw [hzero, map_zero]
      rw [h0, smul_zero]
  have hadd := Module.length_eq_add_of_exact f π hf_inj hπ_surj hex
  have hlen_k : Module.length R (R ⧸ m) = 1 := by
    letI : Field (R ⧸ m) := Ideal.Quotient.field m
    haveI : Module.Finite R (R ⧸ m) := Module.Finite.of_surjective (Submodule.mkQ m) (Submodule.mkQ_surjective m)
    rw [length_eq_finrank_of_quotModule (R := R) (M := R ⧸ m), Module.finrank_self]
    rfl
  rw [hlen_k, ← minGenNum_eq_length_quot (R := R) (M := I),
    ← minGenNum_eq_length_quot (R := R) (M := I ⧸ Submodule.comap I.subtype Q)] at hadd
  have hnat : minGenNum R I = 1 + minGenNum R (I ⧸ Submodule.comap I.subtype Q) := by
    have : ((minGenNum R I : ℕ) : ℕ∞) = ((1 + minGenNum R (I ⧸ Submodule.comap I.subtype Q) : ℕ) : ℕ∞) := by
      push_cast
      exact hadd
    exact Nat.cast_inj.mp this
  dsimp only [Q] at hnat
  omega

theorem prove_claim_2 : claim_2 := by
  intro R _ _ _ hCM I hI a haI hr Q r e₀ e₁ he
  have ha : a ∈ nonZeroDivisors R := reduction_elem_nonZeroDivisor hCM hI hr
  have hred : I ^ (r + 1) = Q * I ^ r := Nat.find_spec hr
  rcases exists_hilbertCoeffs_explicit hCM hI haI hr with ⟨lQ, lS, hlQ, hlS, hHC⟩
  rcases hilbertCoeffs_unique he hHC with ⟨rfl, rfl⟩
  have hSlen := length_subalg_quot_eq haI ha hred
  let Qloc := Localization (nonZeroDivisors R)
  let S := fracSubalgebra R I a
  have hS_eq : S.toSubmodule = fracPowSubmod I ha r := fracSubalgebra_eq_fracPowSubmod haI ha hred
  let m := IsLocalRing.maximalIdeal R
  have ha_not_mI : a ∉ m * I := by
    intro hamI
    have hQle : Q ≤ m * I := (Ideal.span_singleton_le_iff_mem (m * I)).mpr hamI
    have hIr1 : I ^ (r + 1) ≤ m • I ^ (r + 1) := by
      rw [smul_eq_mul]
      calc I ^ (r + 1) = Q * I ^ r := hred
        _ ≤ (m * I) * I ^ r :=
            Ideal.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (hQle hx) hy
        _ = m * (I * I ^ r) := mul_assoc _ _ _
        _ = m * I ^ (r + 1) := by rw [← pow_succ']
    have hbot : I ^ (r + 1) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson m (I ^ (r + 1)) (IsNoetherian.noetherian _) hIr1
        (by simpa [Ring.jacobson] using IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R))
    have ha_pow : a ^ (r + 1) = 0 := by
      have hmem : a ^ (r + 1) ∈ I ^ (r + 1) := Ideal.pow_mem_pow haI (r + 1)
      rw [hbot] at hmem
      exact (Submodule.mem_bot R).mp hmem
    have h10 : (1 : R) = 0 := (mem_nonZeroDivisors_iff_right.mp (pow_mem ha (r + 1))) 1 (by simp [ha_pow])
    exact zero_ne_one h10.symm
  have hr_le_lS : r ≤ lS := by
    let R1 : Submodule R (fracPowSubmod I ha r) :=
      (⊥ : Subalgebra R Qloc).toSubmodule.comap (fracPowSubmod I ha r).subtype
    let W := fracPowSubmod I ha r ⧸ R1
    let L : Fin (r + 1) → Submodule R W := fun j =>
      ((fracPowSubmod I ha j.val).comap (fracPowSubmod I ha r).subtype).map (Submodule.mkQ R1)
    have hL_mono : StrictMono L := by
      intro i j hij
      have hle_ij : fracPowSubmod I ha i.val ≤ fracPowSubmod I ha j.val :=
        fracPowSubmod_le_of_le haI ha (le_of_lt hij)
      have hle_L : L i ≤ L j := Submodule.map_mono (Submodule.comap_mono hle_ij)
      refine lt_of_le_of_ne hle_L fun heq => ?_
      have hi1_le_j : fracPowSubmod I ha (i.val + 1) ≤ fracPowSubmod I ha j.val :=
        fracPowSubmod_le_of_le haI ha (Nat.succ_le_of_lt hij)
      have hsub : fracPowSubmod I ha (i.val + 1) ≤ fracPowSubmod I ha i.val := by
        intro y hy
        have hyr : y ∈ fracPowSubmod I ha r :=
          fracPowSubmod_le_of_le haI ha (Nat.le_of_lt_succ (lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt)) hy
        have hyLj : (Submodule.mkQ R1 ⟨y, hyr⟩ : W) ∈ L j :=
          ⟨⟨y, hyr⟩, hi1_le_j hy, rfl⟩
        rw [← heq] at hyLj
        rcases hyLj with ⟨⟨z, hzr⟩, hzi, hmk⟩
        have hdiff : (⟨y, hyr⟩ : fracPowSubmod I ha r) - ⟨z, hzr⟩ ∈ R1 :=
          (Submodule.Quotient.eq R1).mp hmk.symm
        have hyz : y - z ∈ (⊥ : Subalgebra R Qloc).toSubmodule := hdiff
        rcases (Algebra.mem_bot.mp hyz) with ⟨c, hc⟩
        have h1mem : algebraMap R Qloc c ∈ fracPowSubmod I ha i.val := by
          rw [mem_fracPowSubmod]
          refine ⟨c * a ^ i.val, Ideal.mul_mem_left _ c (Ideal.pow_mem_pow haI i.val), ?_⟩
          rw [map_mul, map_pow, mul_assoc, ← mul_pow, fracInv_mul, one_pow, mul_one]
        have hy_eq : y = z + algebraMap R Qloc c := by rw [hc]; ring
        rw [hy_eq]
        exact (fracPowSubmod I ha i.val).add_mem hzi h1mem
      have hred_i : I ^ (i.val + 1) = Q * I ^ i.val := by
        apply le_antisymm
        · intro x hx
          have hy : algebraMap R Qloc x * fracInv ha ^ (i.val + 1) ∈ fracPowSubmod I ha i.val :=
            hsub ((mem_fracPowSubmod ha).mpr ⟨x, hx, rfl⟩)
          rcases (mem_fracPowSubmod ha).mp hy with ⟨w, hw, hxw⟩
          have hmul : algebraMap R Qloc x = algebraMap R Qloc (a * w) := by
            calc algebraMap R Qloc x
                = (algebraMap R Qloc x * fracInv ha ^ (i.val + 1)) * algebraMap R Qloc a ^ (i.val + 1) := by
                    rw [mul_assoc, ← mul_pow, mul_fracInv, one_pow, mul_one]
              _ = (algebraMap R Qloc w * fracInv ha ^ i.val) * (algebraMap R Qloc a * algebraMap R Qloc a ^ i.val) := by
                    rw [hxw, pow_succ']
              _ = algebraMap R Qloc a * algebraMap R Qloc w * (fracInv ha ^ i.val * algebraMap R Qloc a ^ i.val) := by ring
              _ = algebraMap R Qloc (a * w) := by
                    rw [← mul_pow, mul_fracInv, one_pow, mul_one, map_mul]
          have hx_eq : x = a * w := IsLocalization.injective Qloc (le_refl _) hmul
          rw [hx_eq]
          exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hw
        · rw [pow_succ']
          exact Ideal.mul_le.mpr fun x hx y hy =>
            Ideal.mul_mem_mul ((Ideal.span_singleton_le_iff_mem I).mpr haI hx) hy
      have hr_le_i : r ≤ i.val := Nat.find_min' hr hred_i
      omega
    have hlenW := length_le_of_strict_chain L hL_mono
    rw [← (isoPowQuotFrac I haI ha r).length_eq, hlS] at hlenW
    exact_mod_cast hlenW
  have hQI : Q ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr haI
  haveI : Module.Finite R I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  haveI : Module.Finite R (I ⧸ Submodule.comap I.subtype Q) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hlen_IQ_le_lS : Module.length R (I ⧸ Submodule.comap I.subtype Q) ≤ (lS : ℕ∞) := by
    have heq1 : Module.length R (I ⧸ Submodule.comap I.subtype Q) =
        Module.length R ((I ^ 1 : Submodule R R) ⧸ Submodule.comap (I ^ 1).subtype (Q ^ 1)) := by
      let e : (I : Submodule R R) ≃ₗ[R] (I ^ 1 : Submodule R R) :=
        LinearEquiv.ofEq I (I ^ 1) (pow_one I).symm
      have hsub : (Submodule.comap I.subtype Q).map e.toLinearMap = Submodule.comap (I ^ 1).subtype (Q ^ 1) := by
        ext ⟨x, hx⟩
        simp [e]
      exact (Submodule.Quotient.equiv _ _ e hsub).length_eq
    rw [heq1, (isoPowQuotFrac I haI ha 1).length_eq]
    have hfp1 : fracPowSubmod I ha 1 ≤ fracPowSubmod I ha r := by
      by_cases hr0 : r = 0
      · rw [hr0]
        rw [fracPowSubmod_eq_of_ge haI ha (hr0 ▸ hred) (Nat.zero_le 1)]
      · exact fracPowSubmod_le_of_le haI ha (Nat.one_le_iff_ne_zero.mpr hr0)
    let R1_1 := (⊥ : Subalgebra R Qloc).toSubmodule.comap (fracPowSubmod I ha 1).subtype
    let R1_r := (⊥ : Subalgebra R Qloc).toSubmodule.comap (fracPowSubmod I ha r).subtype
    let incl : fracPowSubmod I ha 1 →ₗ[R] fracPowSubmod I ha r :=
      { toFun := fun x => ⟨x.1, hfp1 x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f : (fracPowSubmod I ha 1 ⧸ R1_1) →ₗ[R] (fracPowSubmod I ha r ⧸ R1_r) :=
      Submodule.liftQ R1_1 ((Submodule.mkQ R1_r).comp incl) (fun x hx => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hx)
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [f, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hx
      exact hx
    have hle := Module.length_le_of_injective f hinj
    rwa [← (isoPowQuotFrac I haI ha r).length_eq, hlS] at hle
  have hIQ_fin : Module.length R (I ⧸ Submodule.comap I.subtype Q) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top lS) hlen_IQ_le_lS
  obtain ⟨lIQ, hlIQ⟩ := ENat.ne_top_iff_exists.mp hIQ_fin
  have hRI_fin : Module.length R (R ⧸ I) ≠ ⊤ := length_quot_ne_top_of_radical_eq_max hI
  obtain ⟨lRI, hlRI⟩ := ENat.ne_top_iff_exists.mp hRI_fin
  have hlIQ_add : lQ = lIQ + lRI := by
    have hadd := length_quot_add_subquot hQI
    rw [hlQ, ← hlIQ, ← hlRI] at hadd
    have : (lQ : ℕ∞) = ((lIQ + lRI : ℕ) : ℕ∞) := by push_cast; exact hadd
    exact Nat.cast_inj.mp this
  have hlIQ_le_lS : lIQ ≤ lS := by
    rw [← hlIQ] at hlen_IQ_le_lS
    exact_mod_cast hlen_IQ_le_lS
  have hmu_eq : minGenNum R (I ⧸ Submodule.comap I.subtype Q) + 1 = minGenNum R I :=
    minGenNum_quot_reduction haI ha_not_mI
  have hmu_le_len : ((minGenNum R (I ⧸ Submodule.comap I.subtype Q) : ℕ) : ℕ∞) ≤
      Module.length R (I ⧸ Submodule.comap I.subtype Q) := by
    rw [minGenNum_eq_length_quot]
    exact Module.length_le_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hpart1a : ((minGenNum R (I ⧸ Submodule.comap I.subtype Q) : ℕ) : ℕ∞) =
      Module.length R (I ⧸ Submodule.comap I.subtype Q) ↔ m * I ≤ Q := by
    let IQ := I ⧸ Submodule.comap I.subtype Q
    let mIQ : Submodule R IQ := m • (⊤ : Submodule R IQ)
    have hadd := Module.length_eq_add_of_exact mIQ.subtype (Submodule.mkQ mIQ)
      Subtype.val_injective (Submodule.mkQ_surjective mIQ)
      (by
        intro x
        simp [Submodule.Quotient.mk_eq_zero])
    have hlen_q : Module.length R (IQ ⧸ mIQ) = (minGenNum R IQ : ℕ∞) :=
      (minGenNum_eq_length_quot (R := R) (M := IQ)).symm
    have h_mIQ_bot : mIQ = ⊥ ↔ m * I ≤ Q := by
      constructor
      · intro hbot x hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro r hr y hy
          have hmem : r • (Submodule.Quotient.mk ⟨y, hy⟩ : IQ) ∈ mIQ :=
            Submodule.smul_mem_smul hr Submodule.mem_top
          rw [hbot, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_eq_zero] at hmem
          exact hmem
        · intro u v hu hv
          exact Q.add_mem hu hv
      · intro hle
        rw [eq_bot_iff]
        intro v hv
        refine Submodule.smul_induction_on hv ?_ ?_
        · intro r hr y _
          rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨z, hz⟩, rfl⟩
          rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact hle (Ideal.mul_mem_mul hr hz)
        · intro u w hu hw
          rw [Submodule.mem_bot] at hu hw ⊢; rw [hu, hw, add_zero]
    rw [← h_mIQ_bot, ← hlen_q]
    constructor
    · intro heq
      have hlen0 : Module.length R mIQ = 0 := by
        have hfin : Module.length R (IQ ⧸ mIQ) ≠ ⊤ := by
          rw [hlen_q]; exact ENat.natCast_ne_top _
        have hfin2 : Module.length R mIQ ≠ ⊤ :=
          (WithTop.add_ne_top.mp (hadd ▸ hIQ_fin)).1
        obtain ⟨n1, hn1⟩ := ENat.ne_top_iff_exists.mp hfin
        obtain ⟨n2, hn2⟩ := ENat.ne_top_iff_exists.mp hfin2
        rw [hadd, ← hn1, ← hn2] at heq
        have hnat : n1 = n2 + n1 := Nat.cast_inj.mp (by push_cast; exact heq)
        have : n2 = 0 := by omega
        rw [← hn2, this]; rfl
      haveI : Subsingleton mIQ := Module.length_eq_zero_iff.mp hlen0
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hx⟩ : mIQ) = 0 := Subsingleton.elim _ _
      exact (Submodule.mem_bot R).mpr (congrArg Subtype.val this)
    · intro hbot
      haveI hsub_mIQ : Subsingleton mIQ := by
        rw [hbot]; infer_instance
      rw [hadd, @Module.length_eq_zero _ _ _ _ _ hsub_mIQ, zero_add]
  have hpart1b : m * I ≤ Q ↔ m * I = m * Q := by
    constructor
    · intro hle
      apply le_antisymm
      · intro x hx
        rcases Ideal.mem_span_singleton.mp (hle hx) with ⟨u, hux⟩
        have hu_mem : u ∈ m := by
          by_contra hu_not
          have hu_unit : IsUnit u := (IsLocalRing.notMem_maximalIdeal).mp hu_not
          rcases hu_unit with ⟨u', rfl⟩
          have ha_mem : a ∈ m * I := by
            have : ((u'⁻¹ : Rˣ) : R) * x ∈ m * I := Ideal.mul_mem_left _ _ hx
            rw [hux, mul_comm a, ← mul_assoc, Units.inv_mul, one_mul] at this
            exact this
          exact ha_not_mI ha_mem
        rw [hux, mul_comm a u]
        exact Ideal.mul_mem_mul hu_mem (Ideal.subset_span rfl)
      · exact Ideal.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul hx (hQI hy)
    · intro heq
      rw [heq]
      exact Ideal.mul_le_right
  have hpart2 : (0 ≤ (lS : ℤ) ∧ Module.length R (I ⧸ Submodule.comap I.subtype Q) = ((lS : ℤ).toNat : ℕ∞)) ↔
      I ^ (2 : ℕ) = Q * I := by
    simp only [Int.natCast_nonneg, true_and, Int.toNat_natCast]
    constructor
    · intro heq
      have hfp1_le : fracPowSubmod I ha 1 ≤ fracPowSubmod I ha r := by
        by_cases hr0 : r = 0
        · rw [hr0]; rw [fracPowSubmod_eq_of_ge haI ha (hr0 ▸ hred) (Nat.zero_le 1)]
        · exact fracPowSubmod_le_of_le haI ha (Nat.one_le_iff_ne_zero.mpr hr0)
      let R1_r := (⊥ : Subalgebra R Qloc).toSubmodule.comap (fracPowSubmod I ha r).subtype
      let W := fracPowSubmod I ha r ⧸ R1_r
      let N1 : Submodule R W :=
        ((fracPowSubmod I ha 1).comap (fracPowSubmod I ha r).subtype).map (Submodule.mkQ R1_r)
      have hN1_len : Module.length R N1 = (lS : ℕ∞) := by
        let R1_1 := (⊥ : Subalgebra R Qloc).toSubmodule.comap (fracPowSubmod I ha 1).subtype
        let incl : fracPowSubmod I ha 1 →ₗ[R] fracPowSubmod I ha r :=
          { toFun := fun x => ⟨x.1, hfp1_le x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let f : (fracPowSubmod I ha 1 ⧸ R1_1) →ₗ[R] W :=
          Submodule.liftQ R1_1 ((Submodule.mkQ R1_r).comp incl) (fun x hx => by
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
            exact (Submodule.Quotient.mk_eq_zero R1_r).mpr hx)
        have hinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
          rw [Submodule.Quotient.mk_eq_zero]
          exact (Submodule.Quotient.mk_eq_zero R1_r).mp hx
        have hrange : LinearMap.range f = N1 := by
          ext w
          simp only [LinearMap.mem_range, N1, Submodule.mem_map, Submodule.mem_comap,
            Submodule.subtype_apply, Submodule.mkQ_apply]
          constructor
          · rintro ⟨x, rfl⟩
            rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
            exact ⟨⟨y.1, hfp1_le y.2⟩, y.2, rfl⟩
          · rintro ⟨⟨z, hzr⟩, hz1, rfl⟩
            exact ⟨Submodule.Quotient.mk ⟨z, hz1⟩, rfl⟩
        have heq1 : Module.length R (I ⧸ Submodule.comap I.subtype Q) =
            Module.length R (fracPowSubmod I ha 1 ⧸ R1_1) := by
          let e : (I : Submodule R R) ≃ₗ[R] (I ^ 1 : Submodule R R) :=
            LinearEquiv.ofEq I (I ^ 1) (pow_one I).symm
          have hsub : (Submodule.comap I.subtype Q).map e.toLinearMap = Submodule.comap (I ^ 1).subtype (Q ^ 1) := by
            ext ⟨x, hx⟩; simp [e]
          rw [(Submodule.Quotient.equiv _ _ e hsub).length_eq, (isoPowQuotFrac I haI ha 1).length_eq]
        rw [← hrange, ← (LinearEquiv.ofInjective f hinj).length_eq, ← heq1, heq]
      have hW_len : Module.length R W = (lS : ℕ∞) := by
        rw [← (isoPowQuotFrac I haI ha r).length_eq, hlS]
      have hadd := Module.length_eq_add_of_exact N1.subtype (Submodule.mkQ N1)
        Subtype.val_injective (Submodule.mkQ_surjective N1)
        (fun x => by simp [Submodule.Quotient.mk_eq_zero])
      rw [hW_len, hN1_len] at hadd
      have hq0 : Module.length R (W ⧸ N1) = 0 := by
        have hfin : Module.length R (W ⧸ N1) ≠ ⊤ := by
          intro htop; rw [htop] at hadd; simp at hadd
        obtain ⟨n0, hn0⟩ := ENat.ne_top_iff_exists.mp hfin
        rw [← hn0] at hadd
        have hnat : lS = lS + n0 := Nat.cast_inj.mp (by push_cast; exact hadd)
        have hn0_zero : n0 = 0 := by omega
        rw [← hn0, hn0_zero]; rfl
      haveI : Subsingleton (W ⧸ N1) := Module.length_eq_zero_iff.mp hq0
      have hN1_top : N1 = ⊤ := by
        rw [eq_top_iff]
        intro w _
        exact (Submodule.Quotient.mk_eq_zero N1).mp (Subsingleton.elim _ _)
      have hfp1_eq_r : fracPowSubmod I ha 1 = fracPowSubmod I ha r := by
        apply le_antisymm hfp1_le
        intro y hy
        have hw : (Submodule.mkQ R1_r ⟨y, hy⟩ : W) ∈ N1 := hN1_top ▸ Submodule.mem_top
        rcases hw with ⟨⟨z, hzr⟩, hz1, hmk⟩
        have hdiff : y - z ∈ (⊥ : Subalgebra R Qloc).toSubmodule :=
          (Submodule.Quotient.eq R1_r).mp hmk.symm
        rcases Algebra.mem_bot.mp hdiff with ⟨c, hc⟩
        have hc_mem : algebraMap R Qloc c ∈ fracPowSubmod I ha 1 := by
          rw [mem_fracPowSubmod]
          refine ⟨c * a, by rw [pow_one]; exact Ideal.mul_mem_left I c haI, ?_⟩
          rw [map_mul, pow_one, mul_assoc, fracInv_mul, mul_one]
        have hy_eq : y = z + algebraMap R Qloc c := by rw [hc]; ring
        rw [hy_eq]
        exact (fracPowSubmod I ha 1).add_mem hz1 hc_mem
      have hfp2_le_1 : fracPowSubmod I ha 2 ≤ fracPowSubmod I ha 1 := by
        rw [hfp1_eq_r]
        have hS2 : fracPowSubmod I ha 2 ≤ S.toSubmodule := by
          intro y hy
          rw [mem_fracPowSubmod] at hy
          rcases hy with ⟨x, hx, rfl⟩
          rw [pow_two] at hx
          refine Submodule.mul_induction_on hx ?_ ?_
          · intro u hu v hv
            have hu_m : algebraMap R Qloc u * fracInv ha ∈ S :=
              Algebra.subset_adjoin ⟨u, hu, by rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩
            have hv_m : algebraMap R Qloc v * fracInv ha ∈ S :=
              Algebra.subset_adjoin ⟨v, hv, by rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩
            have heq' : algebraMap R Qloc (u * v) * fracInv ha ^ 2 =
                (algebraMap R Qloc u * fracInv ha) * (algebraMap R Qloc v * fracInv ha) := by
              rw [map_mul, pow_two]; ring
            rw [heq']
            exact S.mul_mem hu_m hv_m
          · intro u v hu hv
            rw [map_add, add_mul]; exact S.add_mem hu hv
        rwa [hS_eq] at hS2
      apply le_antisymm
      · intro x hx
        have hy : algebraMap R Qloc x * fracInv ha ^ 2 ∈ fracPowSubmod I ha 1 :=
          hfp2_le_1 ((mem_fracPowSubmod ha).mpr ⟨x, hx, rfl⟩)
        rcases (mem_fracPowSubmod ha).mp hy with ⟨w, hw, hxw⟩
        rw [pow_one] at hw hxw
        have hmul : algebraMap R Qloc x = algebraMap R Qloc (a * w) := by
          calc algebraMap R Qloc x
              = (algebraMap R Qloc x * fracInv ha ^ 2) * algebraMap R Qloc a ^ 2 := by
                  rw [mul_assoc, ← mul_pow, mul_fracInv, one_pow, mul_one]
            _ = (algebraMap R Qloc w * fracInv ha) * (algebraMap R Qloc a * algebraMap R Qloc a) := by
                  rw [hxw, pow_two]
            _ = algebraMap R Qloc a * algebraMap R Qloc w * (fracInv ha * algebraMap R Qloc a) := by ring
            _ = algebraMap R Qloc (a * w) := by rw [mul_fracInv, mul_one, map_mul]
        have hx_eq : x = a * w := IsLocalization.injective Qloc (le_refl _) hmul
        rw [hx_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hw
      · rw [pow_two]
        exact Ideal.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (hQI hx) hy
    · intro hI2
      have hr_le_1 : r ≤ 1 := Nat.find_min' hr (by simpa [pow_two] using hI2)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le_1 with hr0 | hr1
      · have hIQ_eq : I = Q := by
          have hred0 := hred
          rw [hr0] at hred0
          simpa using hred0
        haveI hsubIQ : Subsingleton (I ⧸ Submodule.comap I.subtype Q) := ⟨fun u v => by
          rcases Submodule.Quotient.mk_surjective _ u with ⟨⟨x, hx⟩, rfl⟩
          rcases Submodule.Quotient.mk_surjective _ v with ⟨⟨y, hy⟩, rfl⟩
          rw [Submodule.Quotient.eq]
          change x - y ∈ Q
          rw [← hIQ_eq]; exact I.sub_mem hx hy⟩
        have hlS0 : lS = 0 := by
          have : (lS : ℕ∞) = 0 := by
            have hlS' : Module.length R ((I ^ r : Submodule R R) ⧸ Submodule.comap (I ^ r).subtype (Q ^ r)) = (lS : ℕ∞) := hlS
            rw [← hlS', hr0]
            haveI : Subsingleton ((I ^ 0 : Submodule R R) ⧸ Submodule.comap (I ^ 0).subtype (Q ^ 0)) := ⟨fun u v => by
              rcases Submodule.Quotient.mk_surjective _ u with ⟨⟨x, hx⟩, rfl⟩
              rcases Submodule.Quotient.mk_surjective _ v with ⟨⟨y, hy⟩, rfl⟩
              rw [Submodule.Quotient.eq]
              change x - y ∈ Q ^ 0
              rw [pow_zero, Ideal.one_eq_top]; trivial⟩
            exact Module.length_eq_zero
          exact_mod_cast this
        rw [hlS0, @Module.length_eq_zero _ _ _ _ _ hsubIQ]; rfl
      · have hIQ_eq1 : Module.length R (I ⧸ Submodule.comap I.subtype Q) =
            Module.length R ((I ^ 1 : Submodule R R) ⧸ Submodule.comap (I ^ 1).subtype (Q ^ 1)) := by
          let e : (I : Submodule R R) ≃ₗ[R] (I ^ 1 : Submodule R R) :=
            LinearEquiv.ofEq I (I ^ 1) (pow_one I).symm
          have hsub : (Submodule.comap I.subtype Q).map e.toLinearMap = Submodule.comap (I ^ 1).subtype (Q ^ 1) := by
            ext ⟨x, hx⟩; simp [e]
          exact (Submodule.Quotient.equiv _ _ e hsub).length_eq
        rw [hIQ_eq1, ← hr1, hlS]
  refine ⟨by exact_mod_cast hr_le_lS, by omega, hmu_le_len,
    ⟨lIQ, lRI, hlIQ.symm, hlRI.symm, by omega, by exact_mod_cast hlIQ_le_lS⟩,
    hpart1a, hpart1b, hpart2⟩

private theorem dvr_of_max_principal_nonZeroDivisor {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx_max : IsLocalRing.maximalIdeal R = Ideal.span {x})
    (hx_reg : x ∈ nonZeroDivisors R) :
    ∃ (_ : IsDomain R), IsDiscreteValuationRing R := by
  classical
  let m := IsLocalRing.maximalIdeal R
  have hm_eq : m = Ideal.span {x} := hx_max
  have hm_ne_top : m ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hkrull : ⨅ n : ℕ, m ^ n = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing m hm_ne_top
  have hex_unit_pow : ∀ y : R, y ≠ 0 → ∃ (u : Rˣ) (n : ℕ), y = (u : R) * x ^ n := by
    intro y hy
    have hnotall : ¬ ∀ n : ℕ, y ∈ m ^ n := by
      intro hall
      have hmem : y ∈ ⨅ n : ℕ, m ^ n := Ideal.mem_iInf.mpr hall
      rw [hkrull] at hmem
      exact hy (Ideal.mem_bot.mp hmem)
    push Not at hnotall
    have hmin_ex : ∃ n : ℕ, y ∉ m ^ n := hnotall
    let k := Nat.find hmin_ex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hmem : y ∈ m ^ 0 := by rw [pow_zero, Ideal.one_eq_top]; trivial
      have hspec : y ∉ m ^ k := Nat.find_spec hmin_ex
      rw [hk0] at hspec
      exact hspec hmem
    have hprev : y ∈ m ^ (k - 1) := by
      by_contra hnot
      have := Nat.find_min hmin_ex (Nat.sub_lt hk_pos zero_lt_one)
      exact this hnot
    have hm_pow : m ^ (k - 1) = Ideal.span {x ^ (k - 1)} := by
      rw [hm_eq, Ideal.span_singleton_pow]
    rw [hm_pow, Ideal.mem_span_singleton] at hprev
    rcases hprev with ⟨u, hu_eq⟩
    have hu_not : u ∉ m := by
      intro hum
      have hmemk : y ∈ m ^ k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [hk_eq, pow_succ, hu_eq]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hm_eq ▸ Ideal.subset_span rfl) _) hum
      exact Nat.find_spec hmin_ex hmemk
    have hu_unit : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp hu_not
    rcases hu_unit with ⟨u', rfl⟩
    exact ⟨u', k - 1, by rw [hu_eq, mul_comm]⟩
  haveI : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_contra hne
    push Not at hne
    rcases hex_unit_pow a hne.1 with ⟨u, n, rfl⟩
    rcases hex_unit_pow b hne.2 with ⟨v, k, rfl⟩
    have hmul : (u : R) * (v : R) * x ^ (n + k) = 0 := by
      rw [pow_add]
      calc (u : R) * (v : R) * (x ^ n * x ^ k) = (u : R) * x ^ n * ((v : R) * x ^ k) := by ring
        _ = 0 := hab
    have huv : (u : R) * (v : R) = 0 :=
      (mem_nonZeroDivisors_iff_right.mp (pow_mem hx_reg (n + k))) _ hmul
    have h10 : (1 : R) = 0 := by
      calc (1 : R) = ((v⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * ((u : R) * (v : R)) := by
            rw [mul_assoc ((v⁻¹ : Rˣ) : R), ← mul_assoc ((u⁻¹ : Rˣ) : R), Units.inv_mul, one_mul, Units.inv_mul]
        _ = 0 := by rw [huv, mul_zero]
    exact zero_ne_one h10.symm⟩
  haveI hdom : IsDomain R := NoZeroDivisors.to_isDomain R
  have hx_ne0 : x ≠ 0 := by
    intro h0
    have h10 : (1 : R) = 0 := (mem_nonZeroDivisors_iff_right.mp hx_reg) 1 (by simp [h0])
    exact zero_ne_one h10.symm
  have hpir : IsPrincipalIdealRing R := ⟨fun J => by
    by_cases hJ : J = ⊥
    · subst hJ; exact ⟨0, by simp⟩
    · have hex_nz : ∃ n : ℕ, ∃ y ∈ J, y ≠ 0 ∧ ∃ u : Rˣ, y = (u : R) * x ^ n := by
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hJ with ⟨y, hyJ, hy0⟩
        rcases hex_unit_pow y hy0 with ⟨u, n, rfl⟩
        exact ⟨n, _, hyJ, hy0, u, rfl⟩
      let n₀ := Nat.find hex_nz
      rcases Nat.find_spec hex_nz with ⟨y₀, hy₀J, _, u₀, hy₀_eq⟩
      have hxn₀ : x ^ n₀ ∈ J := by
        have : ((u₀⁻¹ : Rˣ) : R) * y₀ ∈ J := Ideal.mul_mem_left J _ hy₀J
        rw [hy₀_eq, ← mul_assoc, Units.inv_mul, one_mul] at this
        exact this
      refine ⟨x ^ n₀, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).mpr hxn₀)⟩
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; exact Submodule.zero_mem _
      · rcases hex_unit_pow z hz0 with ⟨v, k, rfl⟩
        have hn₀k : n₀ ≤ k := Nat.find_min' hex_nz ⟨_, hz, hz0, v, rfl⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₀k
        rw [Ideal.mem_span_singleton]
        refine ⟨(v : R) * x ^ d, ?_⟩
        rw [pow_add]; ring⟩
  have huniq : ∃! P : Ideal R, P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨m, ⟨?_, IsLocalRing.maximalIdeal.isMaximal R |>.isPrime⟩, ?_⟩
    · intro hbot
      have hx0 : x = 0 := Ideal.mem_bot.mp (hbot ▸ (hm_eq ▸ Ideal.subset_span rfl))
      exact hx_ne0 hx0
    · rintro P ⟨hP_ne, hP_prime⟩
      apply le_antisymm (IsLocalRing.le_maximalIdeal hP_prime.ne_top)
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hP_ne with ⟨y, hyP, hy0⟩
      rcases hex_unit_pow y hy0 with ⟨u, n, rfl⟩
      have hxn : x ^ n ∈ P := by
        have : ((u⁻¹ : Rˣ) : R) * ((u : R) * x ^ n) ∈ P := Ideal.mul_mem_left P _ hyP
        simpa [← mul_assoc] using this
      have hxP : x ∈ P := hP_prime.mem_of_pow_mem n hxn
      rw [hx_max]
      exact (Ideal.span_singleton_le_iff_mem P).mpr hxP
  exact ⟨hdom, (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).mpr ⟨hpir, huniq⟩⟩

private theorem colon_sq_eq_of_not_dvr {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hCM : IsOneDimCM R)
    (hnotDVR : ¬ (∃ (_ : IsDomain R), IsDiscreteValuationRing R))
    {a : R} (hQrad : (Ideal.span {a}).radical = IsLocalRing.maximalIdeal R) :
    let Q : Ideal R := Ideal.span {a}
    let I : Ideal R := Submodule.colon Q (IsLocalRing.maximalIdeal R)
    I.radical = IsLocalRing.maximalIdeal R ∧ I ^ (2 : ℕ) = Q * I := by
  intro Q I
  let m := IsLocalRing.maximalIdeal R
  have hQrad' : Q.radical = m := hQrad
  have ha : a ∈ nonZeroDivisors R :=
    reduction_elem_nonZeroDivisor hCM hQrad ⟨0, by simp [Q]⟩
  have hQI : Q ≤ I := by
    intro x hx
    rw [Submodule.mem_colon]
    intro r _
    rw [smul_eq_mul]
    exact Ideal.mul_mem_right r Q hx
  have hI_le_m : I ≤ m := by
    by_contra hnot
    have hItop : I = ⊤ := by
      rcases SetLike.not_le_iff_exists.mp hnot with ⟨u, huI, hum⟩
      have hu : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp hum
      exact Ideal.eq_top_of_isUnit_mem I huI hu
    have hm_le_Q : m ≤ Q := by
      intro r hr
      have h1I : (1 : R) ∈ I := hItop ▸ Submodule.mem_top
      simpa using Submodule.mem_colon.mp h1I r hr
    have hm_eq_Q : m = Q := le_antisymm hm_le_Q (hQrad' ▸ Ideal.le_radical)
    exact hnotDVR (dvr_of_max_principal_nonZeroDivisor hm_eq_Q ha)
  have hIrad : I.radical = m := by
    apply le_antisymm
    · exact le_trans (Ideal.radical_mono hI_le_m) (by rw [(IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical])
    · rw [← hQrad']
      exact Ideal.radical_mono hQI
  have hI_mul_m_le_a_m : ∀ x ∈ I, ∀ r ∈ m, ∃ y ∈ m, x * r = a * y := by
    intro x hx r hr
    have hxrQ : x * r ∈ Q := by
      have := Submodule.mem_colon.mp hx r hr
      simpa [smul_eq_mul, mul_comm] using this
    rcases Ideal.mem_span_singleton.mp hxrQ with ⟨y, hy⟩
    by_cases hym : y ∈ m
    · exact ⟨y, hym, hy⟩
    · exfalso
      have hy_unit : IsUnit y := IsLocalRing.notMem_maximalIdeal.mp hym
      rcases hy_unit with ⟨u, rfl⟩
      have hm_eq_r : m = Ideal.span {r} := by
        apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hr)
        intro z hz
        have hxzQ : x * z ∈ Q := by
          have := Submodule.mem_colon.mp hx z hz
          simpa [smul_eq_mul, mul_comm] using this
        rcases Ideal.mem_span_singleton.mp hxzQ with ⟨w, hw⟩
        have hmul : a * (w * r) = a * ((u : R) * z) := by
          calc a * (w * r) = (a * w) * r := by ring
            _ = (x * z) * r := by rw [← hw]
            _ = (x * r) * z := by ring
            _ = (a * (u : R)) * z := by rw [hy]
            _ = a * ((u : R) * z) := by ring
        have hwr : w * r = (u : R) * z := by
          have h0 : a * (w * r - (u : R) * z) = 0 := by rw [mul_sub, hmul, sub_self]
          exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp ha) _ h0)
        rw [Ideal.mem_span_singleton]
        refine ⟨((u⁻¹ : Rˣ) : R) * w, ?_⟩
        calc z = ((u⁻¹ : Rˣ) : R) * ((u : R) * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ((u⁻¹ : Rˣ) : R) * (w * r) := by rw [← hwr]
          _ = r * (((u⁻¹ : Rˣ) : R) * w) := by ring
      have hr_reg : r ∈ nonZeroDivisors R := by
        rw [mem_nonZeroDivisors_iff_left]
        intro z hz
        have h0 : a * ((u : R) * z) = 0 := by
          calc a * ((u : R) * z) = (a * (u : R)) * z := by ring
            _ = (x * r) * z := by rw [← hy]
            _ = x * (r * z) := by ring
            _ = 0 := by rw [hz, mul_zero]
        have huz : (u : R) * z = 0 := (mem_nonZeroDivisors_iff_left.mp ha) _ h0
        calc z = ((u⁻¹ : Rˣ) : R) * ((u : R) * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = 0 := by rw [huz, mul_zero]
      exact hnotDVR (dvr_of_max_principal_nonZeroDivisor hm_eq_r hr_reg)
  have hI2 : I ^ (2 : ℕ) = Q * I := by
    apply le_antisymm
    · rw [pow_two]
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        have hxym : y ∈ m := hI_le_m hy
        rcases hI_mul_m_le_a_m x hx y hxym with ⟨w, hwm, hxyw⟩
        have hwI : w ∈ I := by
          rw [Submodule.mem_colon]
          intro r hr
          rcases hI_mul_m_le_a_m y hy r hr with ⟨t, htm, hyrt⟩
          have hxtQ : x * t ∈ Q := by
            have := Submodule.mem_colon.mp hx t htm
            simpa [smul_eq_mul, mul_comm] using this
          rcases Ideal.mem_span_singleton.mp hxtQ with ⟨s, hs⟩
          have hmul : a * (r * w) = a * (a * s) := by
            calc a * (r * w) = r * (a * w) := by ring
              _ = r * (x * y) := by rw [← hxyw]
              _ = x * (y * r) := by ring
              _ = x * (a * t) := by rw [hyrt]
              _ = a * (x * t) := by ring
              _ = a * (a * s) := by rw [hs]
          have hrw : r * w = a * s := by
            have h0 : a * (r * w - a * s) = 0 := by rw [mul_sub, hmul, sub_self]
            exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp ha) _ h0)
          show w • r ∈ Q
          rw [smul_eq_mul, mul_comm, hrw, Ideal.mem_span_singleton]
          exact ⟨s, rfl⟩
        rw [hxyw]
        exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hwI
      · intro u v hu hv
        exact (Q * I).add_mem hu hv
    · rw [pow_two]
      exact Ideal.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (hQI hx) hy
  exact ⟨hIrad, hI2⟩

private theorem length_colon_quot_eq_cmType {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hCM : IsOneDimCM R) {a : R}
    (hQrad : (Ideal.span {a}).radical = IsLocalRing.maximalIdeal R) :
    let Q : Ideal R := Ideal.span {a}
    let I : Ideal R := Submodule.colon Q (IsLocalRing.maximalIdeal R)
    Module.length R (I ⧸ Submodule.comap I.subtype Q) = cmType R := by
  intro Q I
  let m := IsLocalRing.maximalIdeal R
  have hQrad' : Q.radical = m := hQrad
  have ha : a ∈ nonZeroDivisors R :=
    reduction_elem_nonZeroDivisor hCM hQrad ⟨0, by simp⟩
  have ham : a ∈ m := hQrad' ▸ Ideal.le_radical (Ideal.subset_span rfl)
  have hreg : IsSMulRegular R a := fun x y hxy =>
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp ha) (x - y) (by rw [mul_sub]; exact sub_eq_zero.mpr hxy))
  let S := (ModuleCat.of R R).smulShortComplex a
  have hS : S.ShortExact := hreg.smulShortComplex_shortExact
  let N : ModuleCat R := ModuleCat.of R (R ⧸ m)
  have ha_ann : a ∈ Module.annihilator R N := by
    rw [Module.mem_annihilator]
    intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
    change Ideal.Quotient.mk m (a * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r m ham
  have hExt0_sub : Subsingleton (CategoryTheory.Abelian.Ext N (ModuleCat.of R R) 0) := by
    have hsub : Subsingleton (N →ₗ[R] R) := ⟨fun φ ψ => LinearMap.ext fun x => by
      have hax : a * (φ x - ψ x) = 0 := by
        rw [mul_sub, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
        have : a • x = 0 := Module.mem_annihilator.mp ha_ann x
        rw [this, map_zero, map_zero, sub_self]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp ha) _ hax)⟩
    exact (CategoryTheory.Abelian.Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
  let δ_add : CategoryTheory.Abelian.Ext N S.X₃ 0 →+ CategoryTheory.Abelian.Ext N S.X₁ 1 :=
    hS.extClass.postcomp N (rfl : 0 + 1 = 1)
  let δ_lin : CategoryTheory.Abelian.Ext N S.X₃ 0 →ₗ[R] CategoryTheory.Abelian.Ext N S.X₁ 1 :=
    { toFun := δ_add
      map_add' := δ_add.map_add'
      map_smul' := fun r x => by
        change (r • x).comp hS.extClass (rfl : 0 + 1 = 1) =
          r • x.comp hS.extClass (rfl : 0 + 1 = 1)
        exact CategoryTheory.Abelian.Ext.smul_comp x hS.extClass rfl r }
  have hδ_inj : Function.Injective δ_lin := by
    have hex3 := CategoryTheory.Abelian.Ext.covariant_sequence_exact₃' N hS 0 1 rfl
    have hzero : CategoryTheory.Limits.IsZero
        (AddCommGrpCat.of (CategoryTheory.Abelian.Ext N S.X₂ 0)) :=
      AddCommGrpCat.isZero_of_iff_subsingleton.mpr hExt0_sub
    have hmono : CategoryTheory.Mono (AddCommGrpCat.ofHom δ_add) :=
      hex3.mono_g (hzero.eq_zero_of_src _)
    exact (AddCommGrpCat.mono_iff_injective _).mp hmono
  have hδ_surj : Function.Surjective δ_lin := by
    intro y
    have hzero_post := CategoryTheory.Abelian.Ext.postcomp_smul_id_eq_zero_of_mem_annihilator
      (M := ModuleCat.of R R) ha_ann 1
    have hy0 : y.comp (CategoryTheory.Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 := by
      have hf : S.f = a • CategoryTheory.CategoryStruct.id (ModuleCat.of R R) := rfl
      rw [hf]
      have h0 := congrArg (fun φ => φ.hom y) hzero_post
      exact h0
    exact CategoryTheory.Abelian.Ext.covariant_sequence_exact₁ N hS y hy0 (rfl : 0 + 1 = 1)
  let e_ext : CategoryTheory.Abelian.Ext N S.X₃ 0 ≃ₗ[R] CategoryTheory.Abelian.Ext N S.X₁ 1 :=
    LinearEquiv.ofBijective δ_lin ⟨hδ_inj, hδ_surj⟩
  have hlen1 : Module.length R (CategoryTheory.Abelian.Ext N S.X₃ 0) = cmType R :=
    e_ext.length_eq
  let e_hom : (N →ₗ[R] S.X₃) ≃ₗ[R] CategoryTheory.Abelian.Ext N S.X₃ 0 :=
    { toFun := fun φ => CategoryTheory.Abelian.Ext.mk₀ (ModuleCat.ofHom φ)
      invFun := fun α => (CategoryTheory.Abelian.Ext.addEquiv₀.trans ModuleCat.homAddEquiv) α
      left_inv := fun φ => by
        have h := CategoryTheory.Abelian.Ext.homEquiv₀.apply_symm_apply (ModuleCat.ofHom φ)
        exact congrArg ModuleCat.Hom.hom h
      right_inv := fun α => by
        simp [CategoryTheory.Abelian.Ext.addEquiv₀]
      map_add' := fun φ ψ => by
        show CategoryTheory.Abelian.Ext.mk₀ (ModuleCat.ofHom φ + ModuleCat.ofHom ψ) =
          CategoryTheory.Abelian.Ext.mk₀ (ModuleCat.ofHom φ) + CategoryTheory.Abelian.Ext.mk₀ (ModuleCat.ofHom ψ)
        exact CategoryTheory.Abelian.Ext.mk₀_add (ModuleCat.ofHom φ) (ModuleCat.ofHom ψ)
      map_smul' := fun r φ => by
        change CategoryTheory.Abelian.Ext.mk₀ (r • ModuleCat.ofHom φ) =
          r • CategoryTheory.Abelian.Ext.mk₀ (ModuleCat.ofHom φ)
        exact CategoryTheory.Abelian.Ext.mk₀_smul r (ModuleCat.ofHom φ) }
  have hSg_surj : Function.Surjective S.g.hom :=
    (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  have hSg_ker : LinearMap.ker S.g.hom = Q := by
    ext x
    rw [LinearMap.mem_ker]
    have hex := (LinearMap.exact_lsmul_mkQ_smul_top R a) x
    change S.g.hom x = 0 ↔ x ∈ Set.range (LinearMap.lsmul R R a) at hex
    rw [hex, Set.mem_range, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  let e_quot : (R ⧸ Q) ≃ₗ[R] S.X₃ :=
    (Submodule.quotEquivOfEq Q (LinearMap.ker S.g.hom) hSg_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective S.g.hom hSg_surj)
  let e_hom2 : (N →ₗ[R] (R ⧸ Q)) ≃ₗ[R] (N →ₗ[R] S.X₃) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl R N) e_quot
  let e_colon_toFun : (I ⧸ Submodule.comap I.subtype Q) →ₗ[R] (N →ₗ[R] (R ⧸ Q)) :=
    Submodule.liftQ (Submodule.comap I.subtype Q)
      { toFun := fun x =>
          Submodule.liftQ m ((Submodule.mkQ Q).comp (LinearMap.lsmul R R x.1)) (by
            intro r hr
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.lsmul_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
            have := Submodule.mem_colon.mp x.2 r hr
            simpa [smul_eq_mul] using this)
        map_add' := fun x y => LinearMap.ext fun r => by
          rcases Ideal.Quotient.mk_surjective r with ⟨r', rfl⟩
          change Ideal.Quotient.mk Q ((x.1 + y.1) * r') =
            Ideal.Quotient.mk Q (x.1 * r') + Ideal.Quotient.mk Q (y.1 * r')
          rw [add_mul, map_add]
        map_smul' := fun c x => LinearMap.ext fun r => by
          rcases Ideal.Quotient.mk_surjective r with ⟨r', rfl⟩
          change Ideal.Quotient.mk Q ((c * x.1) * r') = c • Ideal.Quotient.mk Q (x.1 * r')
          rw [mul_assoc]
          rfl }
      (by
        intro x hx
        exact LinearMap.ext fun r => by
          rcases Ideal.Quotient.mk_surjective r with ⟨r', rfl⟩
          change Ideal.Quotient.mk Q (x.1 * r') = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right r' Q hx)
  let e_colon : (I ⧸ Submodule.comap I.subtype Q) ≃ₗ[R] (N →ₗ[R] (R ⧸ Q)) :=
    { toFun := e_colon_toFun
      invFun := fun φ => by
        let y : R := (Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk m 1))).choose
        have hy_spec : Ideal.Quotient.mk Q y = φ (Ideal.Quotient.mk m 1) :=
          (Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk m 1))).choose_spec
        have hyI : y ∈ I := by
          rw [Submodule.mem_colon]
          intro r hr
          have h1 : Ideal.Quotient.mk Q (r * y) = r • φ (Ideal.Quotient.mk m 1) := by
            rw [← hy_spec]; rfl
          have h2 : r • φ (Ideal.Quotient.mk m 1) = φ (Ideal.Quotient.mk m (r * 1)) := by
            rw [← map_smul]; rfl
          rw [mul_one, (Ideal.Quotient.eq_zero_iff_mem).mpr hr, map_zero] at h2
          rw [h2, mul_comm] at h1
          exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
        exact Submodule.Quotient.mk ⟨y, hyI⟩
      left_inv := fun z => by
        rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
        dsimp only [e_colon_toFun]
        have hspec : Ideal.Quotient.mk Q
            ((Ideal.Quotient.mk_surjective (Ideal.Quotient.mk Q (x.1 * 1))).choose) =
            Ideal.Quotient.mk Q x.1 :=
          (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk Q (x.1 * 1))).choose_spec.trans (by rw [mul_one])
        rw [Submodule.Quotient.eq]
        change (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk Q (x.1 * 1))).choose - x.1 ∈ Q
        exact Ideal.Quotient.eq.mp hspec
      right_inv := fun φ => LinearMap.ext fun r => by
        rcases Ideal.Quotient.mk_surjective r with ⟨r', rfl⟩
        dsimp only [e_colon_toFun]
        have hspec := (Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk m 1))).choose_spec
        change Ideal.Quotient.mk Q (_ * r') = φ (Ideal.Quotient.mk m r')
        have h1 : Ideal.Quotient.mk Q ((Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk m 1))).choose * r') =
            r' • Ideal.Quotient.mk Q (Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk m 1))).choose := by
          rw [mul_comm]; rfl
        rw [h1, hspec, ← map_smul]
        congr 1
        change Ideal.Quotient.mk m (r' * 1) = Ideal.Quotient.mk m r'
        rw [mul_one]
      map_add' := e_colon_toFun.map_add'
      map_smul' := e_colon_toFun.map_smul' }
  rw [e_colon.length_eq, e_hom2.length_eq, e_hom.length_eq, hlen1]

theorem prove_claim_3 : claim_3 := by
  classical
  intro R _ _ _ hCM
  constructor
  · intro I J hI hJ a haI hr hIJ hJcl
    have ha : a ∈ nonZeroDivisors R := reduction_elem_nonZeroDivisor hCM hI hr
    rcases hr with ⟨r, hredI⟩
    let Qloc := Localization (nonZeroDivisors R)
    let S := fracSubalgebra R I a
    let T := fracSubalgebra R J a
    have hST : S ≤ T := Algebra.adjoin_mono fun y ⟨x, hx, hxy⟩ => ⟨x, hIJ hx, hxy⟩
    have hS_fg : S.toSubmodule.FG := by
      rw [fracSubalgebra_eq_fracPowSubmod haI ha hredI, fracPowSubmod]
      exact (IsNoetherian.noetherian (I ^ r)).map _
    haveI hS_fin : Module.Finite R S := Module.Finite.iff_fg.mpr hS_fg
    letI : Algebra S T := (Subalgebra.inclusion hST).toAlgebra
    haveI : IsScalarTower R S T := ⟨fun c s t => by ext; simp [Algebra.smul_def, mul_assoc]; rfl⟩
    have hT_int_S : Algebra.IsIntegral S T := by
      have hJ_gen_int : ∀ (x : R) (hx : x ∈ J), IsIntegral S (⟨algebraMap R Qloc x * fracInv ha,
          Algebra.subset_adjoin ⟨x, hx, by
            rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩⟩ : T) := by
        intro x hx
        rcases hJcl hx with ⟨n, hn, c, hc_mem, hc_eq⟩
        let coeffS : Fin n → S := fun k =>
          ⟨algebraMap R Qloc (c k) * fracInv ha ^ (k.val + 1), by
            have hmem : algebraMap R Qloc (c k) * fracInv ha ^ (k.val + 1) ∈ fracPowSubmod I ha (k.val + 1) :=
              (mem_fracPowSubmod ha).mpr ⟨c k, hc_mem k, rfl⟩
            have hS_eq := fracSubalgebra_eq_fracPowSubmod haI ha hredI
            have hle_S : fracPowSubmod I ha (k.val + 1) ≤ S.toSubmodule := by
              rw [hS_eq]
              by_cases hkr : k.val + 1 ≤ r
              · exact fracPowSubmod_le_of_le haI ha hkr
              · rw [fracPowSubmod_eq_of_ge haI ha hredI (le_of_not_ge hkr)]
            exact hle_S hmem⟩
        let p : Polynomial S :=
          Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (coeffS k) * Polynomial.X ^ (n - 1 - k.val)
        refine ⟨p, ?_, ?_⟩
        · haveI : Nontrivial S := ⟨⟨0, 1, fun h01 => by
            have hQ01 : (0 : Qloc) = 1 := congrArg Subtype.val h01
            exact zero_ne_one (IsLocalization.injective Qloc (le_refl (nonZeroDivisors R)) (by simpa using hQ01))⟩⟩
          have hdeg_sum : (∑ k : Fin n, Polynomial.C (coeffS k) *
              Polynomial.X ^ (n - 1 - k.val)).degree < (Polynomial.X ^ n : Polynomial S).degree := by
            rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
            exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ =>
              lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
                (by
                  have hk : n - 1 - k.val < n := by omega
                  exact WithBot.coe_lt_coe.mpr hk)
          exact (Polynomial.monic_X_pow n).add_of_left hdeg_sum
        · apply Subtype.ext
          let xT : T := ⟨algebraMap R Qloc x * fracInv ha,
            Algebra.subset_adjoin ⟨x, hx, by
              rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩⟩
          have heval : T.val (Polynomial.eval₂ (algebraMap S T) xT p) =
              algebraMap R Qloc (x ^ n + ∑ k : Fin n, c k * x ^ (n - 1 - k.val)) * fracInv ha ^ n := by
            change T.val (Polynomial.eval₂RingHom (algebraMap S T) xT p) = _
            simp only [p, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_X, Polynomial.eval₂_C, add_mul, Finset.sum_mul]
            congr 1
            · change (algebraMap R Qloc x * fracInv ha) ^ n = _
              rw [mul_pow]
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hexp : (k.val + 1) + (n - 1 - k.val) = n := by omega
              have hpow : fracInv ha ^ (k.val + 1) * fracInv ha ^ (n - 1 - k.val) = fracInv ha ^ n := by
                rw [← pow_add, hexp]
              change (algebraMap R Qloc (c k) * fracInv ha ^ (k.val + 1)) *
                  (algebraMap R Qloc x * fracInv ha) ^ (n - 1 - k.val) =
                algebraMap R Qloc (c k) * algebraMap R Qloc x ^ (n - 1 - k.val) * fracInv ha ^ n
              rw [mul_pow, ← hpow]
              ring
          show T.val (Polynomial.eval₂ (algebraMap S T) xT p) = 0
          rw [heval, hc_eq, map_zero, zero_mul]
      have hT_eq_adjoin : Algebra.adjoin S
          {z : T | ∃ x ∈ J, (z : Qloc) = algebraMap R Qloc x * fracInv ha} = ⊤ := by
        rw [eq_top_iff]
        intro ⟨y, hy⟩ _
        have hsub : T ≤ ((Algebra.adjoin S {z : T | ∃ x ∈ J, (z : Qloc) = algebraMap R Qloc x * fracInv ha}).restrictScalars R).map T.val := by
          refine (Algebra.adjoin_le_iff (R := R)).mpr ?_
          rintro w ⟨x, hx, hxw⟩
          have hw_eq : w = algebraMap R Qloc x * fracInv ha := by
            calc w = (fracInv ha * algebraMap R Qloc a) * w := by rw [mul_fracInv, one_mul]
              _ = fracInv ha * (algebraMap R Qloc a * w) := by rw [mul_assoc]
              _ = fracInv ha * algebraMap R Qloc x := by rw [hxw]
              _ = algebraMap R Qloc x * fracInv ha := mul_comm _ _
          have hwT : w ∈ T := Algebra.subset_adjoin ⟨x, hx, hxw⟩
          refine ⟨⟨w, hwT⟩, Algebra.subset_adjoin ⟨x, hx, hw_eq⟩, rfl⟩
        rcases hsub hy with ⟨z, hz, hzy⟩
        have : z = ⟨y, hy⟩ := Subtype.ext hzy
        rwa [← this]
      refine ⟨fun z => ?_⟩
      have hz : z ∈ Algebra.adjoin S {z : T | ∃ x ∈ J, (z : Qloc) = algebraMap R Qloc x * fracInv ha} := by
        rw [hT_eq_adjoin]; trivial
      refine Algebra.adjoin_induction ?_ (fun s => isIntegral_algebraMap)
        (fun _ _ _ _ h1 h2 => h1.add h2) (fun _ _ _ _ h1 h2 => h1.mul h2) hz
      rintro w ⟨x, hx, hwx⟩
      have hw_eq : w = ⟨algebraMap R Qloc x * fracInv ha, Algebra.subset_adjoin ⟨x, hx, by
          rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩⟩ :=
        Subtype.ext hwx
      rw [hw_eq]
      exact hJ_gen_int x hx
    have hT_ft_S : Algebra.FiniteType S T := by
      rcases IsNoetherian.noetherian J with ⟨s, hs⟩
      refine ⟨⟨s.attach.image fun x => (⟨algebraMap R Qloc x.1 * fracInv ha,
          Algebra.subset_adjoin ⟨x.1, hs ▸ Submodule.subset_span x.2, by
            rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩⟩ : T), ?_⟩⟩
      rw [eq_top_iff]
      intro ⟨y, hy⟩ _
      let A : Subalgebra S T := Algebra.adjoin S
        (↑(s.attach.image fun x => (⟨algebraMap R Qloc x.1 * fracInv ha,
          Algebra.subset_adjoin ⟨x.1, hs ▸ Submodule.subset_span x.2, by
            rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩⟩ : T)) : Set T)
      have hsub : T ≤ (A.restrictScalars R).map T.val := by
        refine (Algebra.adjoin_le_iff (R := R)).mpr ?_
        rintro w ⟨x, hx, hxw⟩
        have hw_eq : w = algebraMap R Qloc x * fracInv ha := by
          calc w = (fracInv ha * algebraMap R Qloc a) * w := by rw [mul_fracInv, one_mul]
            _ = fracInv ha * (algebraMap R Qloc a * w) := by rw [mul_assoc]
            _ = fracInv ha * algebraMap R Qloc x := by rw [hxw]
            _ = algebraMap R Qloc x * fracInv ha := mul_comm _ _
        rw [← hs, Submodule.mem_span_finset] at hx
        rcases hx with ⟨f, hf_supp, rfl⟩
        have hw_sum : w = ∑ x ∈ s, algebraMap R Qloc (f x) * (algebraMap R Qloc x * fracInv ha) := by
          rw [hw_eq, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_eq_mul, map_mul, mul_assoc]
        have hmem_A : (⟨w, Algebra.subset_adjoin ⟨_, hs ▸ Submodule.mem_span_finset.mpr ⟨f, hf_supp, rfl⟩, hxw⟩⟩ : T) ∈ A := by
          have heq_T : (⟨w, Algebra.subset_adjoin ⟨_, hs ▸ Submodule.mem_span_finset.mpr ⟨f, hf_supp, rfl⟩, hxw⟩⟩ : T) =
              ∑ x ∈ s.attach, (algebraMap R S (f x.1)) •
                (⟨algebraMap R Qloc x.1 * fracInv ha,
                  Algebra.subset_adjoin ⟨x.1, hs ▸ Submodule.subset_span x.2, by
                    rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩⟩ : T) := by
            apply Subtype.ext
            change w = T.val (∑ x ∈ s.attach, (algebraMap R S (f x.1)) •
                (⟨algebraMap R Qloc x.1 * fracInv ha,
                  Algebra.subset_adjoin ⟨x.1, hs ▸ Submodule.subset_span x.2, by
                    rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩⟩ : T))
            rw [hw_sum, map_sum T.val, ← Finset.sum_attach s]
            rfl
          rw [heq_T]
          refine Subalgebra.sum_mem A fun x _ => ?_
          exact A.smul_mem (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach s x)))) _
        exact ⟨_, hmem_A, rfl⟩
      rcases hsub hy with ⟨z, hz, hzy⟩
      have : z = ⟨y, hy⟩ := Subtype.ext hzy
      rw [← this]
      exact hz
    haveI hT_fin_S : Module.Finite S T := Algebra.IsIntegral.finite
    haveI hT_fin_R : Module.Finite R T := Module.Finite.trans S T
    have hT_sub_union : ∀ z : T, ∃ m : ℕ, (z : Qloc) ∈ fracPowSubmod J ha m := by
      intro ⟨y, hy⟩
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · rintro w ⟨x, hx, hxw⟩
        refine ⟨1, (mem_fracPowSubmod ha).mpr ⟨x, by simpa using hx, ?_⟩⟩
        rw [pow_one]
        calc w = (fracInv ha * algebraMap R Qloc a) * w := by rw [mul_fracInv, one_mul]
          _ = fracInv ha * (algebraMap R Qloc a * w) := by rw [mul_assoc]
          _ = fracInv ha * algebraMap R Qloc x := by rw [hxw]
          _ = algebraMap R Qloc x * fracInv ha := mul_comm _ _
      · intro c
        exact ⟨0, (mem_fracPowSubmod ha).mpr ⟨c, by rw [pow_zero, Ideal.one_eq_top]; trivial, by simp⟩⟩
      · rintro u v _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        refine ⟨max m₁ m₂, (fracPowSubmod J ha (max m₁ m₂)).add_mem
          (fracPowSubmod_le_of_le (hIJ haI) ha (le_max_left _ _) hm₁)
          (fracPowSubmod_le_of_le (hIJ haI) ha (le_max_right _ _) hm₂)⟩
      · rintro u v _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        rcases (mem_fracPowSubmod ha).mp hm₁ with ⟨x₁, hx₁, rfl⟩
        rcases (mem_fracPowSubmod ha).mp hm₂ with ⟨x₂, hx₂, rfl⟩
        refine ⟨m₁ + m₂, (mem_fracPowSubmod ha).mpr ⟨x₁ * x₂, by rw [pow_add]; exact Ideal.mul_mem_mul hx₁ hx₂, ?_⟩⟩
        rw [map_mul, pow_add]; ring
    rcases Module.Finite.fg_top (R := R) (M := T) with ⟨gen, hgen⟩
    choose deg hdeg using hT_sub_union
    let s₀ : ℕ := gen.sup deg
    have hT_le_s0 : T.toSubmodule ≤ fracPowSubmod J ha s₀ := by
      intro y hy
      have hy' : (⟨y, hy⟩ : T) ∈ Submodule.span R (gen : Set T) := hgen ▸ Submodule.mem_top
      rw [Submodule.mem_span_finset] at hy'
      rcases hy' with ⟨f, _, hf_eq⟩
      have hy_val : y = ∑ z ∈ gen, f z • (z : Qloc) := by
        simpa using congrArg Subtype.val hf_eq.symm
      rw [hy_val]
      refine Submodule.sum_mem _ fun z hz => ?_
      exact Submodule.smul_mem _ (f z)
        (fracPowSubmod_le_of_le (hIJ haI) ha (Finset.le_sup hz) (hdeg z))
    have hredJ : ∃ n : ℕ, J ^ (n + 1) = Ideal.span {a} * J ^ n := by
      refine ⟨s₀, le_antisymm ?_ (by
        rw [pow_succ']
        exact Ideal.mul_le.mpr fun x hx y hy =>
          Ideal.mul_mem_mul ((Ideal.span_singleton_le_iff_mem J).mpr (hIJ haI) hx) hy)⟩
      intro x hx
      have hxT : algebraMap R Qloc x * fracInv ha ^ (s₀ + 1) ∈ T := by
        have hgen_pow : ∀ n : ℕ, ∀ w ∈ J ^ n, algebraMap R Qloc w * fracInv ha ^ n ∈ T := by
          intro n
          induction n with
          | zero => intro w _; simp
          | succ n ih =>
              intro w hw
              rw [pow_succ'] at hw
              refine Submodule.mul_induction_on hw ?_ ?_
              · intro u hu v hv
                have hu_m : algebraMap R Qloc u * fracInv ha ∈ T :=
                  Algebra.subset_adjoin ⟨u, hu, by rw [← mul_assoc, mul_comm (algebraMap R Qloc a), mul_assoc, fracInv_mul, mul_one]⟩
                have heq : algebraMap R Qloc (u * v) * fracInv ha ^ (n + 1) =
                    (algebraMap R Qloc u * fracInv ha) * (algebraMap R Qloc v * fracInv ha ^ n) := by
                  rw [map_mul, pow_succ']; ring
                rw [heq]
                exact T.mul_mem hu_m (ih v hv)
              · intro u v hu hv
                rw [map_add, add_mul]; exact T.add_mem hu hv
        exact hgen_pow (s₀ + 1) x hx
      rcases (mem_fracPowSubmod ha).mp (hT_le_s0 hxT) with ⟨w, hw, hxw⟩
      have hmul : algebraMap R Qloc x = algebraMap R Qloc (a * w) := by
        calc algebraMap R Qloc x
            = (algebraMap R Qloc x * fracInv ha ^ (s₀ + 1)) * algebraMap R Qloc a ^ (s₀ + 1) := by
                rw [mul_assoc, ← mul_pow, mul_fracInv, one_pow, mul_one]
          _ = (algebraMap R Qloc w * fracInv ha ^ s₀) * (algebraMap R Qloc a * algebraMap R Qloc a ^ s₀) := by
                rw [hxw, pow_succ']
          _ = algebraMap R Qloc a * algebraMap R Qloc w * (fracInv ha ^ s₀ * algebraMap R Qloc a ^ s₀) := by ring
          _ = algebraMap R Qloc (a * w) := by rw [← mul_pow, mul_fracInv, one_pow, mul_one, map_mul]
      have hx_eq : x = a * w := IsLocalization.injective Qloc (le_refl _) hmul
      rw [hx_eq]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hw
    rcases prove_claim_1 R hCM I hI a haI ⟨r, hredI⟩ with ⟨_, h1I⟩
    rcases prove_claim_1 R hCM J hJ a (hIJ haI) hredJ with ⟨hJ_ex, h1J⟩
    refine ⟨hJ_ex, ?_⟩
    intro eI₀ eI₁ eJ₀ eJ₁ heI heJ
    rcases h1I eI₀ eI₁ heI with ⟨_, heI1_nn, _, hSI, _⟩
    rcases h1J eJ₀ eJ₁ heJ with ⟨_, heJ1_nn, _, hTJ, _⟩
    have hle_ST : Module.length R (S ⧸ LinearMap.range (Algebra.linearMap R S)) ≤
        Module.length R (T ⧸ LinearMap.range (Algebra.linearMap R T)) := by
      let incl : S →ₗ[R] T :=
        { toFun := fun x => ⟨x.1, hST x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let f : (S ⧸ LinearMap.range (Algebra.linearMap R S)) →ₗ[R]
          (T ⧸ LinearMap.range (Algebra.linearMap R T)) :=
        Submodule.liftQ _ ((Submodule.mkQ _).comp incl) (by
          rintro x ⟨c, rfl⟩
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Algebra.linearMap_apply]
          exact ⟨c, rfl⟩)
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero]
        simp only [f, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Algebra.linearMap_apply] at hx ⊢
        rcases hx with ⟨c, hc⟩
        exact ⟨c, Subtype.ext (congrArg (fun z : T => (z : Qloc)) hc)⟩
      exact Module.length_le_of_injective f hinj
    rw [hSI, hTJ] at hle_ST
    have hnat : eI₁.toNat ≤ eJ₁.toNat := by exact_mod_cast hle_ST
    omega
  · intro hnotDVR a hQrad Q I
    rcases colon_sq_eq_of_not_dvr hCM hnotDVR hQrad with ⟨hIrad, hI2⟩
    have haI : a ∈ I := by
      rw [Submodule.mem_colon]
      intro r _
      rw [smul_eq_mul]
      exact Ideal.mul_mem_right r Q (Ideal.subset_span rfl)
    have hr : ∃ n : ℕ, I ^ (n + 1) = Q * I ^ n := ⟨1, by simpa [pow_two] using hI2⟩
    rcases prove_claim_1 R hCM I hIrad a haI hr with ⟨hI_ex, _⟩
    refine ⟨hI_ex, ?_⟩
    intro e₀ e₁ he
    have h2 := prove_claim_2 R hCM I hIrad a haI hr e₀ e₁ he
    have hlen_eq : 0 ≤ e₁ ∧ Module.length R (I ⧸ Submodule.comap I.subtype Q) = (e₁.toNat : ℕ∞) :=
      h2.2.2.2.2.2.2.mpr hI2
    refine ⟨hlen_eq.1, ?_⟩
    rw [← hlen_eq.2]
    exact length_colon_quot_eq_cmType hCM hQrad

end Audit.A2927
