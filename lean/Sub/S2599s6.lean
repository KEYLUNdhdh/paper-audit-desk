import Mathlib
import Audit.A2599
import Audit.A2599s6

set_option autoImplicit false

namespace Sub.S2599s6

theorem auxSetConv {T : Type} {Lset : Set (T → ℝ)} {Afun : (T → ℝ) → ℝ}
    (hgood : Audit.A2599s6.GoodL Lset) (hne : ∃ φ, φ ∈ Lset)
    (hiso : Audit.A2599s6.IsotonicA Lset Afun) :
    ∃ (Lsub : Submodule ℝ (T → ℝ)) (Alin : Lsub →ₗ[ℝ] ℝ),
      (∀ φ, φ ∈ Lsub ↔ φ ∈ Lset) ∧ Monotone Alin ∧
      ∀ φ (hφ : φ ∈ Lsub), Alin ⟨φ, hφ⟩ = Afun φ := by
  unfold Audit.A2599s6.GoodL at hgood
  unfold Audit.A2599s6.IsotonicA at hiso
  obtain ⟨hadd, hsmul⟩ := hgood
  obtain ⟨φ0, hφ0⟩ := hne
  obtain ⟨hlin, hmonoA⟩ := hiso
  let Lsub : Submodule ℝ (T → ℝ) :=
    { carrier := Lset
      add_mem' := by
        intro x y hx hy
        exact hadd x hx y hy
      zero_mem' := by
        have hz := hsmul 0 φ0 hφ0
        simpa using hz
      smul_mem' := by
        intro r x hx
        exact hsmul r x hx }
  let Alin : Lsub →ₗ[ℝ] ℝ :=
    { toFun := fun φ => Afun φ.val
      map_add' := by
        intro x y
        have hx : x.val ∈ Lset := x.property
        have hy : y.val ∈ Lset := y.property
        have hh := hlin 1 1 x.val y.val hx hy
        simpa using hh
      map_smul' := by
        intro r x
        have hx : x.val ∈ Lset := x.property
        have hz : (0 : T → ℝ) ∈ Lset := by
          have hz0 := hsmul 0 φ0 hφ0
          simpa using hz0
        have hh := hlin r 0 x.val 0 hx hz
        simpa using hh }
  refine ⟨Lsub, Alin, ?_, ?_, ?_⟩
  · intro φ
    exact Iff.rfl
  · intro x y hxy
    have hx : x.val ∈ Lset := x.property
    have hy : y.val ∈ Lset := y.property
    have hh := hmonoA y.val x.val hy hx hxy
    show Afun x.val ≤ Afun y.val
    exact hh
  · intro φ hφ
    rfl

theorem auxSubConv {T : Type} (Lsub : Submodule ℝ (T → ℝ)) (Alin : Lsub →ₗ[ℝ] ℝ)
    (hmono : Monotone Alin) :
    ∃ Afun : (T → ℝ) → ℝ,
      (∀ φ (hφ : φ ∈ Lsub), Afun φ = Alin ⟨φ, hφ⟩) ∧
      Audit.A2599s6.IsotonicA (↑Lsub : Set (T → ℝ)) Afun := by
  classical
  let Afun : (T → ℝ) → ℝ := fun φ => if hφ : φ ∈ Lsub then Alin ⟨φ, hφ⟩ else 0
  have hAfun : ∀ φ (hφ : φ ∈ Lsub), Afun φ = Alin ⟨φ, hφ⟩ := by
    intro φ hφ
    exact dif_pos hφ
  refine ⟨Afun, hAfun, ?_⟩
  unfold Audit.A2599s6.IsotonicA
  refine ⟨?_, ?_⟩
  · intro α β φ ψ hφ hψ
    have hφ' : φ ∈ Lsub := hφ
    have hψ' : ψ ∈ Lsub := hψ
    have hcomb : α • φ + β • ψ ∈ Lsub :=
      add_mem (Lsub.smul_mem α hφ') (Lsub.smul_mem β hψ')
    rw [hAfun _ hcomb, hAfun _ hφ', hAfun _ hψ']
    have he : (⟨α • φ + β • ψ, hcomb⟩ : Lsub) = α • ⟨φ, hφ'⟩ + β • ⟨ψ, hψ'⟩ := by
      apply Subtype.ext
      simp
    rw [he, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  · intro φ ψ hφ hψ hpoint
    have hφ' : φ ∈ Lsub := hφ
    have hψ' : ψ ∈ Lsub := hψ
    rw [hAfun _ hφ', hAfun _ hψ']
    apply hmono
    exact hpoint

theorem solution : Audit.A2599.claim_6 ↔ Audit.A2599s6.claim_1 := by
  constructor
  · intro h6
    unfold Audit.A2599.claim_6 at h6
    obtain ⟨h14, hopt⟩ := h6
    unfold Audit.A2599s6.claim_1
    constructor
    · intro T Lset f g h m M Afun hcfg
      unfold Audit.A2599s6.ConfigHyp at hcfg
      obtain ⟨hgood, hhL, hh0, hfgL, hfL, hgL, hm, hM, hiso, hpos⟩ := hcfg
      obtain ⟨Lsub, Alin, hmem, hmono, hAval⟩ := auxSetConv hgood ⟨h, hhL⟩ hiso
      have hfg : h * f * g ∈ Lsub := by
        rw [hmem]
        have he : h * f * g = f * g * h := by
          funext t
          simp only [Pi.mul_apply]
          ring
        rw [he]
        exact hfgL
      have hfsub : h * f ^ 2 ∈ Lsub := by
        rw [hmem]
        have he : h * f ^ 2 = f ^ 2 * h := by
          funext t
          simp only [Pi.mul_apply, Pi.pow_apply]
          ring
        rw [he]
        exact hfL
      have hgsub : h * g ^ 2 ∈ Lsub := by
        rw [hmem]
        have he : h * g ^ 2 = g ^ 2 * h := by
          funext t
          simp only [Pi.mul_apply, Pi.pow_apply]
          ring
        rw [he]
        exact hgL
      have hhLsub : h ∈ Lsub := (hmem h).mpr hhL
      have hposA : 0 < Alin ⟨h, hhLsub⟩ := by
        rw [hAval h hhLsub]
        exact hpos
      have hb := h14 T Lsub Alin hmono f g h hhLsub hposA hh0 hfsub hgsub hfg m M hm hM
      unfold Audit.A2599.auditRealBounds at hb
      obtain ⟨hb1, hb2⟩ := hb
      unfold Audit.A2599s6.BoundsIneq
      refine ⟨?_, ?_⟩
      · rw [← hAval (h * f ^ 2) hfsub, ← hAval (h * g ^ 2) hgsub, ← hAval (h * f * g) hfg]
        exact hb1
      · rw [← hAval (h * f ^ 2) hfsub, ← hAval (h * g ^ 2) hgsub, ← hAval (h * f * g) hfg]
        exact hb2
    · intro C hC
      have hnot : ¬ Audit.A2599.auditFunctionalBound C := by
        intro hbC
        exact (not_le_of_gt hC) (hopt C hbC)
      unfold Audit.A2599.auditFunctionalBound at hnot
      push_neg at hnot
      obtain ⟨T, Lsub, Alin, hmono, f, g, h, hhL, hpos0, hh0, hf0, hg0, hfg0, m, M, hm, hM, hb⟩ := hnot
      obtain ⟨Afun, hAval, hiso⟩ := auxSubConv Lsub Alin hmono
      have hfg : h * f * g ∈ Lsub := hfg0
      have hfsub : h * f ^ 2 ∈ Lsub := hf0
      have hgsub : h * g ^ 2 ∈ Lsub := hg0
      have hgood : Audit.A2599s6.GoodL (↑Lsub : Set (T → ℝ)) := by
        unfold Audit.A2599s6.GoodL
        refine ⟨?_, ?_⟩
        · intro φ hφ ψ hψ
          have hφ' : φ ∈ Lsub := hφ
          have hψ' : ψ ∈ Lsub := hψ
          exact add_mem hφ' hψ'
        · intro α φ hφ
          have hφ' : φ ∈ Lsub := hφ
          exact Lsub.smul_mem α hφ'
      refine ⟨T, ↑Lsub, f, g, h, m, M, Afun, ?_, ?_⟩
      · unfold Audit.A2599s6.ConfigHyp
        refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, hm, hM, hiso, ?_⟩
        · exact hhL
        · intro t
          exact hh0 t
        · have he : f * g * h = h * f * g := by
            funext t
            simp only [Pi.mul_apply]
            ring
          rw [he]
          exact hfg
        · have he : f ^ 2 * h = h * f ^ 2 := by
            funext t
            simp only [Pi.mul_apply, Pi.pow_apply]
            ring
          rw [he]
          exact hfsub
        · have he : g ^ 2 * h = h * g ^ 2 := by
            funext t
            simp only [Pi.mul_apply, Pi.pow_apply]
            ring
          rw [he]
          exact hgsub
        · rw [hAval h hhL]
          exact hpos0
      · intro hbnd
        apply hb
        unfold Audit.A2599s6.BoundsIneq at hbnd
        obtain ⟨hb1, hb2⟩ := hbnd
        unfold Audit.A2599.auditRealBounds
        refine ⟨?_, ?_⟩
        · rw [← hAval (h * f ^ 2) hfsub, ← hAval (h * g ^ 2) hgsub, ← hAval (h * f * g) hfg]
          exact hb1
        · rw [← hAval (h * f ^ 2) hfsub, ← hAval (h * g ^ 2) hgsub, ← hAval (h * f * g) hfg]
          exact hb2
  · intro h1
    unfold Audit.A2599s6.claim_1 at h1
    obtain ⟨hbound, hopt⟩ := h1
    unfold Audit.A2599.claim_6
    constructor
    · intro T Lsub Alin hmono f g h hhL hpos hh0 hf hg hfg m M hm hM
      obtain ⟨Afun, hAval, hiso⟩ := auxSubConv Lsub Alin hmono
      have hgood : Audit.A2599s6.GoodL (↑Lsub : Set (T → ℝ)) := by
        unfold Audit.A2599s6.GoodL
        refine ⟨?_, ?_⟩
        · intro φ hφ ψ hψ
          have hφ' : φ ∈ Lsub := hφ
          have hψ' : ψ ∈ Lsub := hψ
          exact add_mem hφ' hψ'
        · intro α φ hφ
          have hφ' : φ ∈ Lsub := hφ
          exact Lsub.smul_mem α hφ'
      have hcfg : Audit.A2599s6.ConfigHyp (↑Lsub : Set (T → ℝ)) f g h m M Afun := by
        unfold Audit.A2599s6.ConfigHyp
        refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, hm, hM, hiso, ?_⟩
        · exact hhL
        · intro t
          exact hh0 t
        · have he : f * g * h = h * f * g := by
            funext t
            simp only [Pi.mul_apply]
            ring
          rw [he]
          exact hfg
        · have he : f ^ 2 * h = h * f ^ 2 := by
            funext t
            simp only [Pi.mul_apply, Pi.pow_apply]
            ring
          rw [he]
          exact hf
        · have he : g ^ 2 * h = h * g ^ 2 := by
            funext t
            simp only [Pi.mul_apply, Pi.pow_apply]
            ring
          rw [he]
          exact hg
        · rw [hAval h hhL]
          exact hpos
      have hbnd := hbound T (↑Lsub : Set (T → ℝ)) f g h m M Afun hcfg
      unfold Audit.A2599s6.BoundsIneq at hbnd
      obtain ⟨hb1, hb2⟩ := hbnd
      unfold Audit.A2599.auditRealBounds
      refine ⟨?_, ?_⟩
      · rw [← hAval (h * f ^ 2) hf, ← hAval (h * g ^ 2) hg, ← hAval (h * f * g) hfg]
        exact hb1
      · rw [← hAval (h * f ^ 2) hf, ← hAval (h * g ^ 2) hg, ← hAval (h * f * g) hfg]
        exact hb2
    · intro C hCbound
      by_contra hnotle
      have hlt : C < 1 / 4 := not_le.mp hnotle
      obtain ⟨T, Lset, f, g, h, m, M, Afun, hcfg, hbndnot⟩ := hopt C hlt
      unfold Audit.A2599s6.ConfigHyp at hcfg
      obtain ⟨hgood, hhL, hh0, hfgL, hfL, hgL, hm, hM, hiso, hpos⟩ := hcfg
      obtain ⟨Lsub, Alin, hmem, hmono, hAval⟩ := auxSetConv hgood ⟨h, hhL⟩ hiso
      have hhLsub : h ∈ Lsub := (hmem h).mpr hhL
      have hfg : h * f * g ∈ Lsub := by
        rw [hmem]
        have he : h * f * g = f * g * h := by
          funext t
          simp only [Pi.mul_apply]
          ring
        rw [he]
        exact hfgL
      have hfsub : h * f ^ 2 ∈ Lsub := by
        rw [hmem]
        have he : h * f ^ 2 = f ^ 2 * h := by
          funext t
          simp only [Pi.mul_apply, Pi.pow_apply]
          ring
        rw [he]
        exact hfL
      have hgsub : h * g ^ 2 ∈ Lsub := by
        rw [hmem]
        have he : h * g ^ 2 = g ^ 2 * h := by
          funext t
          simp only [Pi.mul_apply, Pi.pow_apply]
          ring
        rw [he]
        exact hgL
      have hposA : 0 < Alin ⟨h, hhLsub⟩ := by
        rw [hAval h hhLsub]
        exact hpos
      have hb := hCbound T Lsub Alin hmono f g h hhLsub hposA hh0 hfsub hgsub hfg m M hm hM
      apply hbndnot
      unfold Audit.A2599.auditRealBounds at hb
      obtain ⟨hb1, hb2⟩ := hb
      unfold Audit.A2599s6.BoundsIneq
      refine ⟨?_, ?_⟩
      · rw [← hAval (h * f ^ 2) hfsub, ← hAval (h * g ^ 2) hgsub, ← hAval (h * f * g) hfg]
        exact hb1
      · rw [← hAval (h * f ^ 2) hfsub, ← hAval (h * g ^ 2) hgsub, ← hAval (h * f * g) hfg]
        exact hb2

end Sub.S2599s6
