import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace

set_option autoImplicit false

namespace Audit.A3021

private lemma bilinform_eq_smul_killingForm
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    {B : LinearMap.BilinForm ℂ g} (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant g) :
    ∃ c : ℂ, c ≠ 0 ∧ B = c • killingForm ℂ g := by
  haveI : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  have hK_nondeg : (killingForm ℂ g).Nondegenerate :=
    LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g
  have hK_inv : (killingForm ℂ g).lieInvariant g :=
    LieModule.traceForm_lieInvariant ℂ g g
  let eB : g ≃ₗ[ℂ] Module.Dual ℂ g := B.toDual hB_nondeg
  let eK : g ≃ₗ[ℂ] Module.Dual ℂ g := (killingForm ℂ g).toDual hK_nondeg
  let T : Module.End ℂ g := eK.symm.toLinearMap.comp eB.toLinearMap
  have hT_spec : ∀ x y : g, killingForm ℂ g (T x) y = B x y := by
    intro x y
    change eK (eK.symm (eB x)) y = B x y
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hT_lie : ∀ z x : g, T ⁅z, x⁆ = ⁅z, T x⁆ := by
    intro z x
    have hker : T ⁅z, x⁆ - ⁅z, T x⁆ ∈ LinearMap.ker (killingForm ℂ g) := by
      rw [LinearMap.mem_ker]
      ext y
      simp only [LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
      rw [hT_spec, hB_inv z x y, ← hT_spec x ⁅z, y⁆, ← hK_inv z (T x) y, sub_self]
    rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot, Submodule.mem_bot, sub_eq_zero] at hker
    exact hker
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  let I : LieIdeal ℂ g := {
    toSubmodule := LinearMap.ker (T - c • (1 : Module.End ℂ g))
    lie_mem := by
      intro z x hx
      change x ∈ LinearMap.ker (T - c • (1 : Module.End ℂ g)) at hx
      change ⁅z, x⁆ ∈ LinearMap.ker (T - c • (1 : Module.End ℂ g))
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_eq_zero] at hx ⊢
      rw [hT_lie, hx, lie_smul]
  }
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hne : T.eigenspace c ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
    apply hne
    have hsub : T.eigenspace c = I.toSubmodule := by
      ext v
      simp [I, sub_eq_zero]
    rw [hsub, hbot]
    rfl
  have hI_top : I = ⊤ := (LieAlgebra.IsSimple.eq_bot_or_eq_top I).resolve_left hI_ne_bot
  have hT_eq : ∀ x : g, T x = c • x := by
    intro x
    have hx : x ∈ I := hI_top ▸ LieSubmodule.mem_top x
    have hx' : (T - c • (1 : Module.End ℂ g)) x = 0 := hx
    simpa [sub_eq_zero] using hx'
  have hB_eq : B = c • killingForm ℂ g := by
    ext x y
    rw [← hT_spec x y, hT_eq x, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply]
  refine ⟨c, ?_, hB_eq⟩
  intro hc0
  subst hc0
  rw [zero_smul] at hB_eq
  obtain ⟨x, hx⟩ := exists_ne (0 : g)
  exact hx (hB_nondeg.1 x (fun y => by simp [hB_eq]))

private lemma killingForm_conj_antiLinear
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (ω₀ : g ≃ₛₗ[starRingEnd ℂ] g) (hω₀_lie : ∀ x y : g, ω₀ ⁅x, y⁆ = ⁅ω₀ x, ω₀ y⁆)
    (x y : g) :
    starRingEnd ℂ (killingForm ℂ g (ω₀ x) (ω₀ y)) = killingForm ℂ g x y := by
  let f : Module.End ℂ g := (LieAlgebra.ad ℂ g x).comp (LieAlgebra.ad ℂ g y)
  let f' : Module.End ℂ g := (LieAlgebra.ad ℂ g (ω₀ x)).comp (LieAlgebra.ad ℂ g (ω₀ y))
  have hcomm : ∀ z : g, f' (ω₀ z) = ω₀ (f z) := by
    intro z
    simp [f, f', hω₀_lie]
  let b : Module.Basis (Fin (Module.finrank ℂ g)) ℂ g := Module.finBasis ℂ g
  have hli : LinearIndependent ℂ (fun i => ω₀ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ω₀ (∑ i, (starRingEnd ℂ (c i)) • b i) = 0 := by
      rw [map_sum]
      simpa only [map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply,
        starRingEnd_self_apply] using hc
    have h1 : ∑ i, (starRingEnd ℂ (c i)) • b i = 0 := ω₀.injective (by simpa using h0)
    intro i
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => starRingEnd ℂ (c j)) h1 i
    simpa using congrArg (starRingEnd ℂ) hi
  have hsp : Submodule.span ℂ (Set.range (fun i => ω₀ (b i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : ω₀.symm z ∈ Submodule.span ℂ (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz ⊢
    obtain ⟨c, hc⟩ := hz
    refine ⟨fun i => starRingEnd ℂ (c i), ?_⟩
    have := congrArg ω₀ hc
    rw [LinearEquiv.apply_symm_apply, map_sum] at this
    simpa only [map_smulₛₗ] using this
  let b' : Module.Basis (Fin (Module.finrank ℂ g)) ℂ g := Module.Basis.mk hli (le_of_eq hsp.symm)
  have hb' : ∀ i, b' i = ω₀ (b i) := fun i => Module.Basis.mk_apply hli (le_of_eq hsp.symm) i
  have hmat : ∀ i j, LinearMap.toMatrix b' b' f' i j = starRingEnd ℂ (LinearMap.toMatrix b b f i j) := by
    intro i j
    have h1 : f (b j) = ∑ k, LinearMap.toMatrix b b f k j • b k := by
      simp [LinearMap.toMatrix_apply]
    have h2 : f' (b' j) = ∑ k, starRingEnd ℂ (LinearMap.toMatrix b b f k j) • b' k := by
      rw [hb' j, hcomm (b j), h1, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smulₛₗ, hb' k]
    have h3 := congrArg (fun v => b'.repr v i) h2
    rw [LinearMap.toMatrix_apply]
    simpa [map_sum, map_smul, b'.repr_self, Finsupp.single_apply] using h3
  have htr : LinearMap.trace ℂ g f' = starRingEnd ℂ (LinearMap.trace ℂ g f) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b' f', LinearMap.trace_eq_matrix_trace ℂ b f,
      Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hmat i i
  have hkill : killingForm ℂ g (ω₀ x) (ω₀ y) =
      starRingEnd ℂ (killingForm ℂ g x y) := by
    simpa [killingForm_apply_apply, LieModule.traceForm_apply_apply, f, f'] using htr
  simpa using congrArg (starRingEnd ℂ) hkill

private lemma star_traceForm_coroot
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (θ : H.root) :
    starRingEnd ℂ (LieModule.traceForm ℂ H g
      (LieAlgebra.IsKilling.coroot θ.val) (LieAlgebra.IsKilling.coroot θ.val)) =
    LieModule.traceForm ℂ H g
      (LieAlgebra.IsKilling.coroot θ.val) (LieAlgebra.IsKilling.coroot θ.val) := by
  rw [LieModule.traceForm_eq_sum_finrank_nsmul_mul ℂ H g, map_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [nsmul_eq_mul, map_mul, map_natCast, map_mul,
    LieAlgebra.IsKilling.apply_coroot_eq_cast (H := H) θ.val χ, map_intCast]

private lemma cartanRestriction_nondegenerate
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    {B : LinearMap.BilinForm ℂ g} (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant g) :
    (B.restrict H.toSubmodule).Nondegenerate := by
  obtain ⟨c, hc_ne, hB_eq⟩ := bilinform_eq_smul_killingForm hB_nondeg hB_inv
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hker : x ∈ LinearMap.ker (LieModule.traceForm ℂ H g) := by
    rw [LinearMap.mem_ker]
    ext y
    have hxy := LinearMap.congr_fun hx y
    simp only [LinearMap.BilinForm.restrict_apply, hB_eq, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left hc_ne
  rw [LieAlgebra.IsKilling.ker_traceForm_eq_bot_of_isCartanSubalgebra, Submodule.mem_bot] at hker
  exact hker

noncomputable def dualCartanBilinForm
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (B : LinearMap.BilinForm ℂ g) (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant g) :
    LinearMap.BilinForm ℂ (Module.Dual ℂ H) :=
  let e : H ≃ₗ[ℂ] Module.Dual ℂ H :=
    (B.restrict H.toSubmodule).toDual (cartanRestriction_nondegenerate H hB_nondeg hB_inv)
  (B.restrict H.toSubmodule).comp e.symm.toLinearMap e.symm.toLinearMap

def IsMaximalRoot
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {ι : Type} [Fintype ι] (b : LieAlgebra.Basis ι H) (θ : H.root) : Prop :=
  ∀ α : H.root, ∃ n : ι → ℕ,
    θ.val.toLinear - α.val.toLinear = ∑ i : ι, n i • b.baseSupp i

def IsCompactInvolution
    {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {H : LieSubalgebra ℂ g} {ι : Type} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (ω₀ : g ≃ₛₗ[starRingEnd ℂ] g) : Prop :=
  (∀ x y : g, ω₀ ⁅x, y⁆ = ⁅ω₀ x, ω₀ y⁆) ∧
  (∀ i : ι, ω₀ (b.e i) = -b.f i ∧ ω₀ (b.f i) = -b.e i ∧ ω₀ (b.h i) = -b.h i)

def claim_1 : Prop :=
  ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (ι : Type) [Fintype ι] (b : LieAlgebra.Basis ι H)
    (B : LinearMap.BilinForm ℂ g)
    (hB_nondeg : B.Nondegenerate) (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g)
    (θ : H.root),
    IsMaximalRoot b θ →
    dualCartanBilinForm H B hB_nondeg hB_inv θ.val.toLinear θ.val.toLinear = 2 →
    ∀ (ω₀ : g ≃ₛₗ[starRingEnd ℂ] g),
      IsCompactInvolution b ω₀ →
      ∀ x y : g, starRingEnd ℂ (B (ω₀ x) (ω₀ y)) = B x y

theorem prove_claim_1 : claim_1 := by
  intro g _ _ _ _ H _ ι _ b B hB_nondeg _ hB_inv θ _ hθ_norm ω₀ hω₀ x y
  have hω₀_lie : ∀ a c : g, ω₀ ⁅a, c⁆ = ⁅ω₀ a, ω₀ c⁆ := hω₀.1
  obtain ⟨c, hc_ne, hB_eq⟩ := bilinform_eq_smul_killingForm hB_nondeg hB_inv
  let eB : H ≃ₗ[ℂ] Module.Dual ℂ H :=
    (B.restrict H.toSubmodule).toDual (cartanRestriction_nondegenerate H hB_nondeg hB_inv)
  let t : H := eB.symm θ.val.toLinear
  have ht_dual : ∀ h : H, B (t : g) (h : g) = θ.val h := by
    intro h
    have h1 := LinearEquiv.apply_symm_apply eB θ.val.toLinear
    exact congrArg (fun f => f h) h1
  have ht_norm : B (t : g) (t : g) = 2 := by
    simpa [dualCartanBilinForm, eB, t] using hθ_norm
  let u : H := (LieAlgebra.IsKilling.cartanEquivDual H).symm θ.val.toLinear
  have hu_dual : ∀ h : H, LieModule.traceForm ℂ H g u h = θ.val h := by
    intro h
    have := LinearEquiv.apply_symm_apply (LieAlgebra.IsKilling.cartanEquivDual H) θ.val.toLinear
    exact congrArg (fun f => f h) this
  have hct_eq_u : c • t = u := by
    have hker : c • t - u ∈ LinearMap.ker (LieModule.traceForm ℂ H g) := by
      rw [LinearMap.mem_ker]
      ext h
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul]
      have hBt : c * LieModule.traceForm ℂ H g t h = θ.val h := by
        have := ht_dual h
        rw [hB_eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at this
        exact this
      rw [hBt, hu_dual h, sub_self]
    rw [LieAlgebra.IsKilling.ker_traceForm_eq_bot_of_isCartanSubalgebra, Submodule.mem_bot,
      sub_eq_zero] at hker
    exact hker
  have ht_eq : t = c⁻¹ • u := by
    rw [← hct_eq_u, inv_smul_smul₀ hc_ne]
  have h2c : 2 * c = θ.val u := by
    have h1 : c * LieModule.traceForm ℂ H g t t = 2 := by
      rw [hB_eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at ht_norm
      exact ht_norm
    rw [ht_eq, map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, hu_dual u] at h1
    have h2 : c⁻¹ * θ.val u = 2 := by
      calc c⁻¹ * θ.val u = c * (c⁻¹ * (c⁻¹ * θ.val u)) := by field_simp [hc_ne]
        _ = 2 := h1
    calc 2 * c = (c⁻¹ * θ.val u) * c := by rw [h2]
      _ = θ.val u := by field_simp [hc_ne]
  have hθu_ne : θ.val u ≠ 0 := by
    rw [← h2c]
    exact mul_ne_zero two_ne_zero hc_ne
  have hcor : LieModule.traceForm ℂ H g
      (LieAlgebra.IsKilling.coroot θ.val) (LieAlgebra.IsKilling.coroot θ.val) =
      4 * (θ.val u)⁻¹ := by
    rw [LieAlgebra.IsKilling.traceForm_coroot θ.val (LieAlgebra.IsKilling.coroot θ.val),
      LieAlgebra.IsKilling.root_apply_coroot (LieSubalgebra.isNonZero_coe_root θ)]
    simp only [u, nsmul_eq_mul, smul_eq_mul]
    ring
  have hreal_c : starRingEnd ℂ c = c := by
    have hstar_cor := star_traceForm_coroot H θ
    rw [hcor, ← h2c] at hstar_cor
    have hstar_inv : starRingEnd ℂ ((2 * c)⁻¹) = (2 * c)⁻¹ := by
      have h4 : (4 : ℂ) ≠ 0 := by norm_num
      have := hstar_cor
      rw [map_mul, map_ofNat] at this
      exact mul_left_cancel₀ h4 this
    have hstar_2c : starRingEnd ℂ (2 * c) = 2 * c := by
      simpa [map_inv₀] using congrArg Inv.inv hstar_inv
    rw [map_mul, map_ofNat] at hstar_2c
    exact mul_left_cancel₀ two_ne_zero hstar_2c
  rw [hB_eq]
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hreal_c,
    killingForm_conj_antiLinear ω₀ hω₀_lie x y]

end Audit.A3021
