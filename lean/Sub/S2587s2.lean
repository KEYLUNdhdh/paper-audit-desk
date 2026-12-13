import Mathlib
import Audit.A2587
import Audit.A2587s2

set_option autoImplicit false

namespace Sub.S2587s2

noncomputable def auxExtFun (G : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) →
    ↥(Set.Icc (0 : ℝ) 1)) (x y : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (0 : ℝ) 1 then
    if hy : y ∈ Set.Icc (0 : ℝ) 1 then (G ⟨x, hx⟩ ⟨y, hy⟩).1 else 0
  else 0

theorem auxExtFun_eq (G : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) →
    ↥(Set.Icc (0 : ℝ) 1)) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    auxExtFun G x y = (G ⟨x, hx⟩ ⟨y, hy⟩).1 := by
  unfold auxExtFun
  rw [dif_pos hx, dif_pos hy]

def auxResFun (G : ℝ → ℝ → ℝ)
    (hG : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      G x y ∈ Set.Icc (0 : ℝ) 1) :
    ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) :=
  fun a b => ⟨G a.1 b.1, hG a.1 b.1 a.2 b.2⟩

theorem auxContBridge (G : ℝ → ℝ → ℝ)
    (G' : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (0 : ℝ) 1) →
      ↥(Set.Icc (0 : ℝ) 1))
    (hcompat : ∀ x y : ℝ, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1,
      ∀ hy : y ∈ Set.Icc (0 : ℝ) 1, (G' ⟨x, hx⟩ ⟨y, hy⟩).1 = G x y) :
    ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ↔
      Continuous (fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(Set.Icc (0 : ℝ) 1) =>
        G' p.1 p.2) := by
  have hψ : Continuous (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
      ((⟨q.1.1, (Set.mem_prod.mp q.2).1⟩ : ↥(Set.Icc (0 : ℝ) 1)),
        (⟨q.1.2, (Set.mem_prod.mp q.2).2⟩ : ↥(Set.Icc (0 : ℝ) 1)))) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun q => (Set.mem_prod.mp q.2).1)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk
        (fun q => (Set.mem_prod.mp q.2).2))
  have hψinv : Continuous
      (fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(Set.Icc (0 : ℝ) 1) =>
        (⟨(p.1.1, p.2.1), Set.mem_prod.mpr ⟨p.1.2, p.2.2⟩⟩ :
          ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk
      (fun p => Set.mem_prod.mpr ⟨p.1.2, p.2.2⟩)
  constructor
  · intro hcont
    have hr : Continuous
        (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
          G q.1.1 q.1.2) :=
      continuousOn_iff_continuous_restrict.mp hcont
    have hcomp : Continuous
        (fun p : ↥(Set.Icc (0 : ℝ) 1) × ↥(Set.Icc (0 : ℝ) 1) =>
          (G' p.1 p.2).1) := by
      apply Continuous.congr (hr.comp hψinv)
      intro p
      exact (hcompat p.1.1 p.2.1 p.1.2 p.2.2).symm
    exact hcomp.subtype_mk (fun p => (G' p.1 p.2).2)
  · intro hcont'
    have hcomp : Continuous
        (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =>
          G q.1.1 q.1.2) := by
      apply Continuous.congr ((continuous_subtype_val.comp hcont').comp hψ)
      intro q
      exact hcompat q.1.1 q.1.2 (Set.mem_prod.mp q.2).1
        (Set.mem_prod.mp q.2).2
    exact continuousOn_iff_continuous_restrict.mpr hcomp

theorem solution : Audit.A2587.claim_2 ↔ Audit.A2587s2.claim_1 := by
  constructor
  · intro h2
    intro T F hTnorm hHomog
    unfold Audit.A2587s2.IsTNorm at hTnorm
    obtain ⟨hcomm, hassoc, hmono, hid⟩ := hTnorm
    have hTmapR : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
        y ∈ Set.Icc (0 : ℝ) 1 → auxExtFun T x y ∈ Set.Icc (0 : ℝ) 1 := by
      intro x y hx hy
      rw [auxExtFun_eq T hx hy]
      exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
    have hFmapR : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
        y ∈ Set.Icc (0 : ℝ) 1 → auxExtFun F x y ∈ Set.Icc (0 : ℝ) 1 := by
      intro x y hx hy
      rw [auxExtFun_eq F hx hy]
      exact (F ⟨x, hx⟩ ⟨y, hy⟩).2
    have hGen : Audit.A2587.GenPseudoHomog (auxExtFun T) (auxExtFun F) := by
      unfold Audit.A2587.GenPseudoHomog
      unfold Audit.A2587.IsTNorm
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro x y hx hy
        exact hTmapR x y hx hy
      · intro x y hx hy
        rw [auxExtFun_eq T hx hy, auxExtFun_eq T hy hx]
        exact congrArg (fun z : ↥(Set.Icc (0 : ℝ) 1) => z.1)
          (hcomm ⟨x, hx⟩ ⟨y, hy⟩)
      · intro a b c ha hb hc
        have ebc : auxExtFun T b c = (T ⟨b, hb⟩ ⟨c, hc⟩).1 :=
          auxExtFun_eq T hb hc
        have eab : auxExtFun T a b = (T ⟨a, ha⟩ ⟨b, hb⟩).1 :=
          auxExtFun_eq T ha hb
        have eL : auxExtFun T a (auxExtFun T b c) =
            (T ⟨a, ha⟩ (T ⟨b, hb⟩ ⟨c, hc⟩)).1 := by
          rw [ebc]
          exact auxExtFun_eq T ha (T ⟨b, hb⟩ ⟨c, hc⟩).2
        have eR : auxExtFun T (auxExtFun T a b) c =
            (T (T ⟨a, ha⟩ ⟨b, hb⟩) ⟨c, hc⟩).1 := by
          rw [eab]
          exact auxExtFun_eq T (T ⟨a, ha⟩ ⟨b, hb⟩).2 hc
        rw [eL, eR]
        exact congrArg (fun z : ↥(Set.Icc (0 : ℝ) 1) => z.1)
          (hassoc ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)
      · intro x y z hx hy hz hyz
        rw [auxExtFun_eq T hx hy, auxExtFun_eq T hx hz]
        exact hmono ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hyz
      · intro x hx
        rw [auxExtFun_eq T hx (Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩)]
        exact congrArg (fun z : ↥(Set.Icc (0 : ℝ) 1) => z.1) (hid ⟨x, hx⟩)
      · intro x y hx hy
        exact hFmapR x y hx hy
      · intro x y lam hx hy hlam
        have hlamx : lam * x ∈ Set.Icc (0 : ℝ) 1 :=
          Audit.A2587.icc01_mul_mem hlam hx
        have hlamy : lam * y ∈ Set.Icc (0 : ℝ) 1 :=
          Audit.A2587.icc01_mul_mem hlam hy
        have eTxy : auxExtFun T x y = (T ⟨x, hx⟩ ⟨y, hy⟩).1 :=
          auxExtFun_eq T hx hy
        have eL : auxExtFun T (lam * x) (lam * y) =
            (T ⟨lam * x, hlamx⟩ ⟨lam * y, hlamy⟩).1 :=
          auxExtFun_eq T hlamx hlamy
        have eR : auxExtFun F lam (auxExtFun T x y) =
            (F ⟨lam, hlam⟩ (T ⟨x, hx⟩ ⟨y, hy⟩)).1 := by
          rw [eTxy]
          exact auxExtFun_eq F hlam (T ⟨x, hx⟩ ⟨y, hy⟩).2
        rw [eL, eR]
        exact congrArg (fun z : ↥(Set.Icc (0 : ℝ) 1) => z.1)
          (hHomog ⟨x, hx⟩ ⟨y, hy⟩ ⟨lam, hlam⟩)
    have hiff := h2 (auxExtFun T) (auxExtFun F) hGen
    unfold Audit.A2587.ContOnSq at hiff
    exact (auxContBridge (auxExtFun T) T
        (fun x y hx hy => (auxExtFun_eq T hx hy).symm)).symm.trans
      (hiff.trans (auxContBridge (auxExtFun F) F
        (fun x y hx hy => (auxExtFun_eq F hx hy).symm)))
  · intro h1
    intro T F hGen
    unfold Audit.A2587.GenPseudoHomog at hGen
    obtain ⟨hTnormR, hFmap, hHom⟩ := hGen
    unfold Audit.A2587.IsTNorm at hTnormR
    obtain ⟨hTmap, hTcomm, hTassoc, hTmono, hTid⟩ := hTnormR
    have hTnormSub : Audit.A2587s2.IsTNorm (auxResFun T hTmap) := by
      unfold Audit.A2587s2.IsTNorm
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b
        apply Subtype.ext
        show T a.1 b.1 = T b.1 a.1
        exact hTcomm a.1 b.1 a.2 b.2
      · intro a b c
        apply Subtype.ext
        show T a.1 (T b.1 c.1) = T (T a.1 b.1) c.1
        exact hTassoc a.1 b.1 c.1 a.2 b.2 c.2
      · intro a b c hbc
        show T a.1 b.1 ≤ T a.1 c.1
        exact hTmono a.1 b.1 c.1 a.2 b.2 c.2 hbc
      · intro a
        apply Subtype.ext
        show T a.1 1 = a.1
        exact hTid a.1 a.2
    have hHomSub : Audit.A2587s2.IsGenPseudoHomogeneous (auxResFun T hTmap)
        (auxResFun F hFmap) := by
      unfold Audit.A2587s2.IsGenPseudoHomogeneous
      intro x y lam
      apply Subtype.ext
      show T (lam.1 * x.1) (lam.1 * y.1) = F lam.1 (T x.1 y.1)
      exact hHom x.1 y.1 lam.1 x.2 y.2 lam.2
    have hiff := h1 (auxResFun T hTmap) (auxResFun F hFmap) hTnormSub hHomSub
    unfold Audit.A2587.ContOnSq
    exact (auxContBridge T (auxResFun T hTmap)
        (fun x y hx hy => rfl)).trans
      (hiff.trans (auxContBridge F (auxResFun F hFmap)
        (fun x y hx hy => rfl)).symm)

end Sub.S2587s2
