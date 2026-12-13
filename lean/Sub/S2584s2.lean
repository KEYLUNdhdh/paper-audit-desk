import Mathlib
import Audit.A2584
import Audit.A2584s2

set_option autoImplicit false

namespace Sub.S2584s2

noncomputable def auxExt (G : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (x y : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (0 : ℝ) 1 then
    if hy : y ∈ Set.Icc (0 : ℝ) 1 then (G ⟨x, hx⟩ ⟨y, hy⟩).1 else 0
  else 0

def auxSub (G : ℝ → ℝ → ℝ)
    (hG : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      G x y ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨G x.1 y.1, hG x.1 y.1 x.2 y.2⟩

def auxSqSub (p : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)

def auxSubSq (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
  ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩

theorem auxContSqSub : Continuous auxSqSub :=
  ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p => p.2.1)).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p => p.2.2))

theorem auxContSubSq : Continuous auxSubSq :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk
    (fun p => ⟨p.1.2, p.2.2⟩)

theorem auxExt_apply {G : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    auxExt G x y = (G ⟨x, hx⟩ ⟨y, hy⟩).1 := by
  unfold auxExt
  rw [dif_pos hx, dif_pos hy]

theorem auxContEquiv {Gs : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    {Gr : ℝ → ℝ → ℝ}
    (hagr : ∀ x y : ℝ, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1,
      ∀ hy : y ∈ Set.Icc (0 : ℝ) 1, (Gs ⟨x, hx⟩ ⟨y, hy⟩).1 = Gr x y) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => Gs p.1 p.2) ↔
      Audit.A2584.ContOnSq Gr := by
  unfold Audit.A2584.ContOnSq
  rw [continuousOn_iff_continuous_restrict]
  constructor
  · intro hs
    have hc : Continuous
        (fun p : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =>
          (Gs (auxSqSub p).1 (auxSqSub p).2).1) :=
      (continuous_subtype_val.comp hs).comp auxContSqSub
    refine hc.congr (fun p => ?_)
    show (Gs ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩).1 = Gr p.1.1 p.1.2
    exact hagr p.1.1 p.1.2 p.2.1 p.2.2
  · intro hr
    have hcval : Continuous
        (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => (Gs p.1 p.2).1) := by
      have hc := hr.comp auxContSubSq
      refine hc.congr (fun p => ?_)
      show Gr p.1.1 p.2.1 = (Gs p.1 p.2).1
      exact (hagr p.1.1 p.2.1 p.1.2 p.2.2).symm
    have hcsub := hcval.subtype_mk (fun p => (Gs p.1 p.2).2)
    refine hcsub.congr (fun p => ?_)
    show (⟨(Gs p.1 p.2).1, (Gs p.1 p.2).2⟩ : Set.Icc (0 : ℝ) 1) = Gs p.1 p.2
    exact Subtype.ext rfl

theorem auxS_of_A (hAclaim : Audit.A2584.claim_2) : Audit.A2584s2.claim_1 := by
  intro Ts Fs hgen
  unfold Audit.A2584s2.IsGeneralPseudoHomogeneous Audit.A2584s2.IsTNorm at hgen
  obtain ⟨⟨hcomm, hassoc, hmono, hid⟩, hhom⟩ := hgen
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨by norm_num, le_refl 1⟩
  have htmap : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      auxExt Ts x y ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y hx hy
    rw [auxExt_apply hx hy]
    exact (Ts ⟨x, hx⟩ ⟨y, hy⟩).2
  have hfmap : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      auxExt Fs x y ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y hx hy
    rw [auxExt_apply hx hy]
    exact (Fs ⟨x, hx⟩ ⟨y, hy⟩).2
  have hgenA : Audit.A2584.GenPseudoHomog (auxExt Ts) (auxExt Fs) := by
    unfold Audit.A2584.GenPseudoHomog Audit.A2584.IsTNorm
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hfmap, ?_⟩
    · intro x y hx hy
      exact htmap x y hx hy
    · intro x y hx hy
      calc auxExt Ts x y = (Ts ⟨x, hx⟩ ⟨y, hy⟩).1 := auxExt_apply hx hy
        _ = (Ts ⟨y, hy⟩ ⟨x, hx⟩).1 :=
          congrArg Subtype.val (hcomm ⟨x, hx⟩ ⟨y, hy⟩)
        _ = auxExt Ts y x := (auxExt_apply hy hx).symm
    · intro x y z hx hy hz
      have hs1 : (⟨auxExt Ts y z, htmap y z hy hz⟩ : Set.Icc (0 : ℝ) 1) =
          Ts ⟨y, hy⟩ ⟨z, hz⟩ := Subtype.ext (auxExt_apply hy hz)
      have hs2 : (⟨auxExt Ts x y, htmap x y hx hy⟩ : Set.Icc (0 : ℝ) 1) =
          Ts ⟨x, hx⟩ ⟨y, hy⟩ := Subtype.ext (auxExt_apply hx hy)
      have h1 : auxExt Ts x (auxExt Ts y z) =
          (Ts ⟨x, hx⟩ (Ts ⟨y, hy⟩ ⟨z, hz⟩)).1 :=
        calc auxExt Ts x (auxExt Ts y z)
            = (Ts ⟨x, hx⟩ ⟨auxExt Ts y z, htmap y z hy hz⟩).1 :=
              auxExt_apply hx (htmap y z hy hz)
          _ = (Ts ⟨x, hx⟩ (Ts ⟨y, hy⟩ ⟨z, hz⟩)).1 :=
              congrArg (fun s => (Ts ⟨x, hx⟩ s).1) hs1
      have h2 : auxExt Ts (auxExt Ts x y) z =
          (Ts (Ts ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩).1 :=
        calc auxExt Ts (auxExt Ts x y) z
            = (Ts ⟨auxExt Ts x y, htmap x y hx hy⟩ ⟨z, hz⟩).1 :=
              auxExt_apply (htmap x y hx hy) hz
          _ = (Ts (Ts ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩).1 :=
              congrArg (fun s => (Ts s ⟨z, hz⟩).1) hs2
      rw [h1, h2]
      exact congrArg Subtype.val (hassoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
    · intro x y z hx hy hz hyz
      rw [auxExt_apply hx hy, auxExt_apply hx hz]
      exact hmono ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hyz
    · intro x hx
      have hs : (⟨(1 : ℝ), hone⟩ : Set.Icc (0 : ℝ) 1) =
          Audit.A2584s2.one01 := Subtype.ext rfl
      calc auxExt Ts x 1 = (Ts ⟨x, hx⟩ ⟨1, hone⟩).1 := auxExt_apply hx hone
        _ = (Ts ⟨x, hx⟩ Audit.A2584s2.one01).1 :=
            congrArg (fun s => (Ts ⟨x, hx⟩ s).1) hs
        _ = x := congrArg Subtype.val (hid ⟨x, hx⟩)
    · intro x y lam hx hy hlam
      have hmulx : lam * x ∈ Set.Icc (0 : ℝ) 1 :=
        Audit.A2584.icc01_mul_mem hlam hx
      have hmuly : lam * y ∈ Set.Icc (0 : ℝ) 1 :=
        Audit.A2584.icc01_mul_mem hlam hy
      have ex : (⟨lam * x, hmulx⟩ : Set.Icc (0 : ℝ) 1) =
          Audit.A2584s2.mul01 ⟨lam, hlam⟩ ⟨x, hx⟩ := Subtype.ext rfl
      have ey : (⟨lam * y, hmuly⟩ : Set.Icc (0 : ℝ) 1) =
          Audit.A2584s2.mul01 ⟨lam, hlam⟩ ⟨y, hy⟩ := Subtype.ext rfl
      have ez : (⟨auxExt Ts x y, htmap x y hx hy⟩ : Set.Icc (0 : ℝ) 1) =
          Ts ⟨x, hx⟩ ⟨y, hy⟩ := Subtype.ext (auxExt_apply hx hy)
      calc auxExt Ts (lam * x) (lam * y)
          = (Ts ⟨lam * x, hmulx⟩ ⟨lam * y, hmuly⟩).1 :=
            auxExt_apply hmulx hmuly
        _ = (Ts (Audit.A2584s2.mul01 ⟨lam, hlam⟩ ⟨x, hx⟩)
              ⟨lam * y, hmuly⟩).1 :=
            congrArg (fun s => (Ts s ⟨lam * y, hmuly⟩).1) ex
        _ = (Ts (Audit.A2584s2.mul01 ⟨lam, hlam⟩ ⟨x, hx⟩)
              (Audit.A2584s2.mul01 ⟨lam, hlam⟩ ⟨y, hy⟩)).1 :=
            congrArg
              (fun s => (Ts (Audit.A2584s2.mul01 ⟨lam, hlam⟩ ⟨x, hx⟩) s).1) ey
        _ = (Fs ⟨lam, hlam⟩ (Ts ⟨x, hx⟩ ⟨y, hy⟩)).1 :=
            congrArg Subtype.val (hhom ⟨x, hx⟩ ⟨y, hy⟩ ⟨lam, hlam⟩)
        _ = (Fs ⟨lam, hlam⟩ ⟨auxExt Ts x y, htmap x y hx hy⟩).1 :=
            congrArg (fun s => (Fs ⟨lam, hlam⟩ s).1) ez.symm
        _ = auxExt Fs lam (auxExt Ts x y) :=
            (auxExt_apply hlam (htmap x y hx hy)).symm
  have hcont := hAclaim (auxExt Ts) (auxExt Fs) hgenA
  have et : Continuous
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => Ts p.1 p.2) ↔
      Audit.A2584.ContOnSq (auxExt Ts) :=
    auxContEquiv (Gs := Ts) (Gr := auxExt Ts)
      (fun x y hx hy => (auxExt_apply hx hy).symm)
  have ef : Continuous
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => Fs p.1 p.2) ↔
      Audit.A2584.ContOnSq (auxExt Fs) :=
    auxContEquiv (Gs := Fs) (Gr := auxExt Fs)
      (fun x y hx hy => (auxExt_apply hx hy).symm)
  exact et.trans (hcont.trans ef.symm)

theorem auxA_of_S (hSclaim : Audit.A2584s2.claim_1) : Audit.A2584.claim_2 := by
  intro Tr Fr hgen
  unfold Audit.A2584.GenPseudoHomog Audit.A2584.IsTNorm at hgen
  obtain ⟨⟨htmap, htcomm, htassoc, htmono, htid⟩, hfmap, hhom⟩ := hgen
  have hgenS : Audit.A2584s2.IsGeneralPseudoHomogeneous
      (auxSub Tr htmap) (auxSub Fr hfmap) := by
    unfold Audit.A2584s2.IsGeneralPseudoHomogeneous Audit.A2584s2.IsTNorm
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a b
      apply Subtype.ext
      show Tr a.1 b.1 = Tr b.1 a.1
      exact htcomm a.1 b.1 a.2 b.2
    · intro a b c
      apply Subtype.ext
      show Tr a.1 (Tr b.1 c.1) = Tr (Tr a.1 b.1) c.1
      exact htassoc a.1 b.1 c.1 a.2 b.2 c.2
    · intro a b c hbc
      show Tr a.1 b.1 ≤ Tr a.1 c.1
      exact htmono a.1 b.1 c.1 a.2 b.2 c.2 hbc
    · intro a
      apply Subtype.ext
      show Tr a.1 1 = a.1
      exact htid a.1 a.2
    · intro a b lam
      apply Subtype.ext
      show Tr (lam.1 * a.1) (lam.1 * b.1) = Fr lam.1 (Tr a.1 b.1)
      exact hhom a.1 b.1 lam.1 a.2 b.2 lam.2
  have hcont := hSclaim (auxSub Tr htmap) (auxSub Fr hfmap) hgenS
  have et : Continuous
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
        auxSub Tr htmap p.1 p.2) ↔ Audit.A2584.ContOnSq Tr :=
    auxContEquiv (Gs := auxSub Tr htmap) (Gr := Tr) (fun x y hx hy => rfl)
  have ef : Continuous
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
        auxSub Fr hfmap p.1 p.2) ↔ Audit.A2584.ContOnSq Fr :=
    auxContEquiv (Gs := auxSub Fr hfmap) (Gr := Fr) (fun x y hx hy => rfl)
  exact et.symm.trans (hcont.trans ef)

theorem solution : Audit.A2584.claim_2 ↔ Audit.A2584s2.claim_1 := by
  exact ⟨auxS_of_A, auxA_of_S⟩

end Sub.S2584s2
