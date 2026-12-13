import Mathlib

set_option autoImplicit false

namespace Audit.A3386

universe u

def EssSub (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  ∀ K : Submodule R M, K ≠ ⊥ → N ⊓ K ≠ ⊥

def IsInjHull (R M E : Type u) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (i : M →ₗ[R] E) : Prop :=
  Function.Injective i ∧ Module.Injective R E ∧ EssSub R E (LinearMap.range i)

def AutoInv (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module R E] (i : M →ₗ[R] E), IsInjHull R M E i →
    ∀ f : E ≃ₗ[R] E, ∀ x : M, ∃ y : M, f (i x) = i y

def DeltaSet (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Set (Module.End R M) :=
  {r | EssSub R M (LinearMap.ker r)}

def JacSet (A : Type u) [Ring A] : Set A :=
  {a | ∀ b : A, IsUnit (1 - b * a)}

def DirectlyFinite (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ A B : Submodule R M, IsCompl A B → Nonempty (A ≃ₗ[R] M) → B = ⊥

def EndDirectlyFinite (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ f g : Module.End R M, g * f = 1 → f * g = 1

def CancellationP (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
    Nonempty ((M × A) ≃ₗ[R] (M × B)) → Nonempty (A ≃ₗ[R] B)

def InternalCancellationP (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ A1 B1 A2 B2 : Submodule R M, IsCompl A1 B1 → IsCompl A2 B2 →
    Nonempty (A1 ≃ₗ[R] A2) → Nonempty (B1 ≃ₗ[R] B2)

def SubstitutionP (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module R X] (A1 H A2 K : Submodule R X),
    IsCompl A1 H → IsCompl A2 K → Nonempty (A1 ≃ₗ[R] M) → Nonempty (A2 ≃ₗ[R] M) →
    ∃ C : Submodule R X, IsCompl C H ∧ IsCompl C K ∧ Nonempty (C ≃ₗ[R] M)

def FamIndep (R A ι : Type u) [Ring R] [AddCommGroup A] [Module R A] (B : ι → Submodule R A) : Prop :=
  ∀ i, Disjoint (B i) (⨆ j, ⨆ _ : j ≠ i, B j)

def ExchangeP (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module R A] (M' N : Submodule R A) (ι : Type u)
    (B : ι → Submodule R A), IsCompl M' N → FamIndep R A ι B → (⨆ i, B i) = ⊤ →
    Nonempty (M' ≃ₗ[R] M) →
    ∃ C : ι → Submodule R A, (∀ i, C i ≤ B i) ∧ FamIndep R A ι C ∧ IsCompl M' (⨆ i, C i)

def FiniteExchangeP (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module R A] (M' N : Submodule R A) (ι : Type u) [Finite ι]
    (B : ι → Submodule R A), IsCompl M' N → FamIndep R A ι B → (⨆ i, B i) = ⊤ →
    Nonempty (M' ≃ₗ[R] M) →
    ∃ C : ι → Submodule R A, (∀ i, C i ≤ B i) ∧ FamIndep R A ι C ∧ IsCompl M' (⨆ i, C i)

def CleanRingP (A : Type u) [Ring A] : Prop :=
  ∀ a : A, ∃ e u : A, e * e = e ∧ IsUnit u ∧ a = e + u

def IndecP (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] (B : Submodule R M) : Prop :=
  ∀ K : Submodule R M, K ≤ B →
    (∃ L : Submodule R M, L ≤ B ∧ K ⊔ L = B ∧ K ⊓ L = ⊥) → K = ⊥ ∨ K = B

noncomputable def evConstSubring : Subring (ℕ → ZMod 2) where
  carrier := {x | ∃ a : ZMod 2, ∀ᶠ n in Filter.atTop, x n = a}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, ?_⟩
    filter_upwards [ha, hb] with n hn1 hn2
    simp [Pi.mul_apply, hn1, hn2]
  one_mem' := by
    refine ⟨1, ?_⟩
    filter_upwards with n
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with n hn1 hn2
    simp [Pi.add_apply, hn1, hn2]
  zero_mem' := by
    refine ⟨0, ?_⟩
    filter_upwards with n
    simp
  neg_mem' := by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a, ?_⟩
    filter_upwards [ha] with n hn
    simp [Pi.neg_apply, hn]

def claim_1 : Prop :=
  ∀ (R M E : Type u) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (i : M →ₗ[R] E), IsInjHull R M E i → AutoInv R M →
    DeltaSet R M = JacSet (Module.End R M) ∧
    (∀ r : Module.End R M, ∃ t : Module.End R M, r - r * t * r ∈ JacSet (Module.End R M)) ∧
    (∀ e' : Module.End R M, e' - e' * e' ∈ JacSet (Module.End R M) →
      ∃ e : Module.End R M, e * e = e ∧ e - e' ∈ JacSet (Module.End R M))

def claim_2 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M → ExchangeP R M

def claim_3 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    CleanRingP (Module.End R M)

def claim_4 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    ∀ (ι : Type u) (B : ι → Submodule R M), FamIndep R M ι B → (⨆ i, B i) = ⊤ →
      (∀ i, IndecP R M (B i)) →
      ∀ N : Submodule R M, (∃ L : Submodule R M, IsCompl N L) →
        ∃ J : Set ι, IsCompl N (⨆ i ∈ J, B i)

def claim_5 : Prop :=
  ∀ (R M E : Type u) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (i : M →ₗ[R] E), IsInjHull R M E i → AutoInv R M → DirectlyFinite R M → DirectlyFinite R E

def claim_6 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M → DirectlyFinite R M →
    ∀ r : Module.End R M, ∃ u : Module.End R M, IsUnit u ∧ r - r * u * r ∈ JacSet (Module.End R M)

def claim_7 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    (DirectlyFinite R M ↔ InternalCancellationP R M) ∧
    (InternalCancellationP R M ↔ CancellationP R M) ∧
    (CancellationP R M ↔ SubstitutionP R M)

def claim_8 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M],
    SubstitutionP R M → CancellationP R M

def claim_9 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M],
    CancellationP R M → InternalCancellationP R M

def claim_10 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M],
    InternalCancellationP R M → DirectlyFinite R M

def claim_11 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M],
    CancellationP R M → DirectlyFinite R M

def claim_12 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    CancellationP R M → DirectlyFinite R M

def claim_13 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    CancellationP R M → InternalCancellationP R M

def claim_14 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    InternalCancellationP R M → DirectlyFinite R M

def claim_15 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    SubstitutionP R M → CancellationP R M

def claim_16 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    SubstitutionP R M → InternalCancellationP R M

def claim_17 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M], AutoInv R M →
    SubstitutionP R M → DirectlyFinite R M

def claim_18 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M],
    ExchangeP R M → FiniteExchangeP R M

def claim_19 : Prop :=
  ∀ (R M : Type u) [Ring R] [AddCommGroup M] [Module R M],
    DirectlyFinite R M ↔ EndDirectlyFinite R M

def claim_20 : Prop :=
  ∀ x : evConstSubring, x * x = x

def claim_21 : Prop :=
  ∀ a : evConstSubring, a ∈ JacSet evConstSubring → a = 0

def claim_22 : Prop :=
  ∀ (A : Type u) [Ring A] (a : A), a * a = a → a ∈ JacSet A → a = 0

def claim_23 : Prop :=
  ∀ a b : evConstSubring, a * b = b * a

theorem aux_compl_equiv {R X : Type u} [Ring R] [AddCommGroup X] [Module R X]
    {C H K : Submodule R X} (hH : IsCompl C H) (hK : IsCompl C K) :
    Nonempty (H ≃ₗ[R] K) := by
  refine ⟨(LinearEquiv.ofBijective ((H.projectionOnto C hH.symm).comp K.subtype) ⟨?_, ?_⟩).symm⟩
  · intro a b hab
    have h0 : (H.projectionOnto C hH.symm) (↑(a - b) : X) = 0 := by
      have h1 : ((H.projectionOnto C hH.symm).comp K.subtype) (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      simpa using h1
    have hxC : (↑(a - b) : X) ∈ C := by
      have h2 : (↑(a - b) : X) ∈ LinearMap.ker (H.projectionOnto C hH.symm) :=
        LinearMap.mem_ker.mpr h0
      rwa [Submodule.ker_projectionOnto] at h2
    have hx0 : (↑(a - b) : X) = 0 :=
      Submodule.disjoint_def.mp hK.disjoint _ hxC (a - b).2
    have hab0 : a - b = 0 := Subtype.ext hx0
    exact sub_eq_zero.mp hab0
  · intro y
    have htop : C ⊔ K = ⊤ := hK.codisjoint.eq_top
    have hymem : (y : X) ∈ C ⊔ K := by rw [htop]; exact Submodule.mem_top
    obtain ⟨c, hc, k, hk, hck⟩ := Submodule.mem_sup.mp hymem
    refine ⟨⟨k, hk⟩, ?_⟩
    have hk_eq : k = (y : X) - c := by
      rw [← hck]
      abel
    have hprojy : (H.projectionOnto C hH.symm) (y : X) = y :=
      Submodule.projectionOnto_apply_left hH.symm y
    have hprojc : (H.projectionOnto C hH.symm) c = 0 := by
      have h3 := Submodule.projectionOnto_apply_right hH.symm (⟨c, hc⟩ : C)
      simpa using h3
    show (H.projectionOnto C hH.symm) k = y
    rw [hk_eq, map_sub, hprojy, hprojc, sub_zero]

theorem aux_canc_internal {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (h : CancellationP R M) : InternalCancellationP R M := by
  intro A1 B1 A2 B2 h1 h2 hphi
  obtain ⟨φ⟩ := hphi
  refine h B1 B2 ⟨?_⟩
  exact (((Submodule.prodEquivOfIsCompl A2 B2 h2).symm.prodCongr
      (LinearEquiv.refl R B1)).trans
    (((φ.symm.prodCongr (LinearEquiv.refl R B2)).prodCongr
      (LinearEquiv.refl R B1)).trans
    (((LinearEquiv.prodAssoc R A1 B2 B1).trans
      ((LinearEquiv.refl R A1).prodCongr (LinearEquiv.prodComm R B2 B1))).trans
      ((LinearEquiv.prodAssoc R A1 B1 B2).symm.trans
        (Submodule.prodEquivOfIsCompl A1 B1 h1 |>.prodCongr (LinearEquiv.refl R B2))))))

theorem aux_internal_df {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (h : InternalCancellationP R M) : DirectlyFinite R M := by
  intro A B hAB hphi
  obtain ⟨φ⟩ := hphi
  have htopcompl : IsCompl (⊤ : Submodule R M) ⊥ := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x _ hx2
      simpa using hx2
    · rw [codisjoint_iff]
      simp
  have etop : M ≃ₗ[R] (⊤ : Submodule R M) :=
    { toFun := fun x => ⟨x, Submodule.mem_top⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y => y.1
      left_inv := fun x => rfl
      right_inv := fun y => Subtype.ext rfl }
  obtain ⟨ψ⟩ := h A B ⊤ ⊥ hAB htopcompl ⟨φ.trans etop⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h0 : ψ ⟨x, hx⟩ = 0 := by
    have hval : ((ψ ⟨x, hx⟩) : M) = 0 := (Submodule.mem_bot R).mp (ψ ⟨x, hx⟩).2
    exact Subtype.ext hval
  have h1 : (⟨x, hx⟩ : B) = 0 := ψ.injective (by rw [h0, map_zero])
  have h2 := congrArg Subtype.val h1
  simpa using h2

theorem aux_idem_jac {A : Type u} [Ring A] (a : A) (h2 : a * a = a)
    (hj : a ∈ JacSet A) : a = 0 := by
  have hj1 : IsUnit (1 - a) := by simpa using hj 1
  obtain ⟨u, hu⟩ := hj1
  have h1 : (1 - a) * (u⁻¹ : Aˣ) = 1 := by
    rw [← hu]
    simp
  have h3 : a * (1 - a) = 0 := by
    rw [mul_sub, mul_one, h2, sub_self]
  calc a = a * 1 := (mul_one a).symm
    _ = a * ((1 - a) * (u⁻¹ : Aˣ)) := by rw [h1]
    _ = (a * (1 - a)) * (u⁻¹ : Aˣ) := by rw [mul_assoc]
    _ = 0 := by rw [h3, zero_mul]
theorem aux_subst_canc {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (h : SubstitutionP R M) : CancellationP R M := by
  intro A B _ _ _ _ hψ
  obtain ⟨ψ⟩ := hψ
  have hcompl1 : IsCompl (LinearMap.range (LinearMap.inl R M A))
      (LinearMap.range (LinearMap.inr R M A)) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hx1
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx2
      simp only [LinearMap.inl_apply] at ha
      have hm : m = 0 := by
        have := congrArg Prod.fst ha.symm
        simpa using this
      simp [hm]
    · rw [codisjoint_iff]
      rw [Submodule.eq_top_iff']
      intro x
      refine Submodule.mem_sup.mpr ⟨(x.1, 0), ?_, (0, x.2), ?_, ?_⟩
      · exact ⟨x.1, by simp⟩
      · exact ⟨x.2, by simp⟩
      · simp
  have hcompl2 : IsCompl (LinearMap.range (ψ.symm.toLinearMap.comp (LinearMap.inl R M B)))
      (LinearMap.range (ψ.symm.toLinearMap.comp (LinearMap.inr R M B))) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      obtain ⟨m, hm⟩ := LinearMap.mem_range.mp hx1
      obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hx2
      have heq : (LinearMap.inl R M B) m = (LinearMap.inr R M B) b := by
        apply ψ.symm.injective
        show ψ.symm.toLinearMap ((LinearMap.inl R M B) m) =
          ψ.symm.toLinearMap ((LinearMap.inr R M B) b)
        rw [LinearMap.comp_apply] at hm hb
        rw [hm, hb]
      simp only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [← hm]
      simp
    · rw [codisjoint_iff]
      rw [Submodule.eq_top_iff']
      intro x
      have hdecomp : x = ψ.symm.toLinearMap.comp (LinearMap.inl R M B) (ψ x).1 +
          ψ.symm.toLinearMap.comp (LinearMap.inr R M B) (ψ x).2 := by
        simp [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add]
      rw [hdecomp]
      refine Submodule.mem_sup.mpr ⟨_, ⟨(ψ x).1, rfl⟩, _, ⟨(ψ x).2, rfl⟩, rfl⟩
  have hA1M : Nonempty ((LinearMap.range (LinearMap.inl R M A)) ≃ₗ[R] M) :=
    ⟨(LinearEquiv.ofInjective (LinearMap.inl R M A) LinearMap.inl_injective).symm⟩
  have hinj2 : Function.Injective (ψ.symm.toLinearMap.comp (LinearMap.inl R M B)) := by
    intro a b hab
    apply LinearMap.inl_injective (R := R) (M := M) (M₂ := B)
    apply ψ.symm.injective
    simpa [LinearMap.comp_apply] using hab
  have hA2M : Nonempty ((LinearMap.range (ψ.symm.toLinearMap.comp (LinearMap.inl R M B))) ≃ₗ[R] M) :=
    ⟨(LinearEquiv.ofInjective _ hinj2).symm⟩
  obtain ⟨C, hCH, hCK, _⟩ := h (M × A) _ _ _ _ hcompl1 hcompl2 hA1M hA2M
  obtain ⟨eHK⟩ := aux_compl_equiv hCH hCK
  have hinjK : Function.Injective (ψ.symm.toLinearMap.comp (LinearMap.inr R M B)) := by
    intro a b hab
    apply LinearMap.inr_injective (R := R) (M := M) (M₂ := B)
    apply ψ.symm.injective
    simpa [LinearMap.comp_apply] using hab
  exact ⟨(LinearEquiv.ofInjective (LinearMap.inr R M A) LinearMap.inr_injective).trans
    (eHK.trans (LinearEquiv.ofInjective _ hinjK).symm)⟩

theorem aux_df_iff {R M : Type u} [Ring R] [AddCommGroup M] [Module R M] :
    DirectlyFinite R M ↔ EndDirectlyFinite R M := by
  constructor
  · intro hdf f g hgfg
    have hcomp : ∀ x : M, g (f x) = x := by
      intro x
      have hx := LinearMap.congr_fun hgfg x
      simpa [Module.End.mul_apply, Module.End.one_apply] using hx
    have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker g) := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro y hy1 hy2
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy1
        rw [LinearMap.mem_ker] at hy2
        have hx0 : x = 0 := by
          have htmp := hcomp x
          rw [hy2] at htmp
          exact htmp.symm
        simp [hx0]
      · rw [codisjoint_iff, Submodule.eq_top_iff']
        intro x
        refine Submodule.mem_sup.mpr ⟨f (g x), ⟨g x, rfl⟩, x - f (g x), ?_, by rw [add_sub_cancel]⟩
        rw [LinearMap.mem_ker, map_sub, hcomp (g x), sub_self]
    have hequiv : (LinearMap.range f) ≃ₗ[R] M := by
      refine (LinearEquiv.ofBijective f.rangeRestrict ⟨?_, ?_⟩).symm
      · intro a b hab
        have hcoe : f a = f b := by
          have htmp := congrArg Subtype.val hab
          simpa using htmp
        calc a = g (f a) := (hcomp a).symm
          _ = g (f b) := by rw [hcoe]
          _ = b := hcomp b
      · intro y
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
        exact ⟨x, Subtype.ext hx⟩
    have hker : LinearMap.ker g = ⊥ := hdf _ _ hcompl ⟨hequiv⟩
    ext x
    simp only [Module.End.mul_apply, Module.End.one_apply]
    have hmem : x - f (g x) ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, hcomp (g x), sub_self]
    rw [hker] at hmem
    have hx0 : x - f (g x) = 0 := by simpa using hmem
    exact (eq_of_sub_eq_zero hx0).symm
  · intro hend A B hAB hphi
    obtain ⟨φ⟩ := hphi
    set f : Module.End R M := A.subtype.comp φ.symm.toLinearMap with hf
    set g : Module.End R M := φ.toLinearMap.comp (A.projectionOnto B hAB) with hg
    have hgf : g * f = 1 := by
      ext x
      simp [hf, hg, Module.End.mul_apply, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_left]
    have hfg := hend f g hgf
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hgx : g x = 0 := by
      have hπ : (A.projectionOnto B hAB) x = 0 := by
        have h3 := Submodule.projectionOnto_apply_right hAB (⟨x, hx⟩ : B)
        simpa using h3
      simp [hg, LinearMap.comp_apply, hπ]
    have hx2 : f (g x) = x := by simpa using LinearMap.congr_fun hfg x
    rw [hgx] at hx2
    simp only [map_zero] at hx2
    exact hx2.symm
theorem prove_claim_8 : claim_8 := by
  intro R M _ _ _ h
  exact aux_subst_canc h

theorem prove_claim_9 : claim_9 := by
  intro R M _ _ _ h
  exact aux_canc_internal h

theorem prove_claim_10 : claim_10 := by
  intro R M _ _ _ h
  exact aux_internal_df h

theorem prove_claim_11 : claim_11 := by
  intro R M _ _ _ h
  exact aux_internal_df (aux_canc_internal h)

theorem prove_claim_12 : claim_12 := by
  intro R M _ _ _ _ h
  exact aux_internal_df (aux_canc_internal h)

theorem prove_claim_13 : claim_13 := by
  intro R M _ _ _ _ h
  exact aux_canc_internal h

theorem prove_claim_14 : claim_14 := by
  intro R M _ _ _ _ h
  exact aux_internal_df h

theorem prove_claim_15 : claim_15 := by
  intro R M _ _ _ _ h
  exact aux_subst_canc h

theorem prove_claim_16 : claim_16 := by
  intro R M _ _ _ _ h
  exact aux_canc_internal (aux_subst_canc h)

theorem prove_claim_17 : claim_17 := by
  intro R M _ _ _ _ h
  exact aux_internal_df (aux_canc_internal (aux_subst_canc h))

theorem prove_claim_18 : claim_18 := by
  intro R M _ _ _ hfull A _ _ M' N ι _ B h1 h2 h3 h4
  exact hfull A M' N ι B h1 h2 h3 h4

theorem prove_claim_19 : claim_19 := by
  intro R M _ _ _
  exact aux_df_iff

theorem prove_claim_20 : claim_20 := by
  intro x
  apply Subtype.ext
  funext n
  have hz : ∀ z : ZMod 2, z * z = z := by decide
  simpa [Pi.mul_apply] using hz (x.1 n)

theorem prove_claim_21 : claim_21 := by
  intro a ha
  have hid : a * a = a := prove_claim_20 a
  exact aux_idem_jac a hid ha

theorem prove_claim_22 : claim_22 := by
  intro A _ a h2 hj
  exact aux_idem_jac a h2 hj

theorem prove_claim_23 : claim_23 := by
  intro a b
  apply Subtype.ext
  funext n
  simp [Pi.mul_apply, mul_comm]

end Audit.A3386
