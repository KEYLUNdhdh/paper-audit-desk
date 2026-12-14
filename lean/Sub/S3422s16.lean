import Mathlib
import Audit.A3422
import Audit.A3422s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3422s16

theorem solution : Audit.A3422.claim_16 ↔ Audit.A3422s16.claim_1 := by
  have hclosed : ∀ {D : Type} {M : Set (D → D)}, Audit.A3422.IsClosedMonoid M ↔ Audit.A3422s16.IsClosedMonoid M := by
    intro D M
    constructor
    · rintro ⟨hid, hcomp, hdisc⟩
      refine ⟨hcomp, hid, hdisc⟩
    · rintro ⟨hcomp, hid, hdisc⟩
      exact ⟨hid, hcomp, hdisc⟩
  have hgen : ∀ {D : Type} {F : Set (D → D)}, Audit.A3422.closedMonoidGen F = Audit.A3422s16.SmallestClosedMonoidContaining F := by
    intro D F
    ext g
    constructor
    · intro hg
      apply Set.mem_sInter.mpr
      intro M hM
      obtain ⟨hMc, hMF⟩ := hM
      exact hg M (hclosed.mpr hMc) hMF
    · intro hg M hMc hMF
      apply Set.mem_sInter.mp hg M
      exact ⟨hclosed.mp hMc, hMF⟩
  constructor
  · intro h16 D Rel F hF g hg n a ha
    have hg' : g ∈ Audit.A3422.closedMonoidGen F := by
      rw [hgen]
      exact hg
    have hFq : ∀ f ∈ F, Audit.A3422.Preserves (fun t : Fin 1 → D => f (t 0)) {a | Rel n a} := by
      intro f hf mat hmat
      exact hF f hf n (mat 0) (hmat 0)
    have hpres := h16 D F n {a | Rel n a} hFq g hg'
    exact hpres (fun _ => a) (fun _ => ha)
  · intro h1 D F r R hF g hg mat hmat
    have hg' : g ∈ Audit.A3422s16.SmallestClosedMonoidContaining F := by
      rw [← hgen]
      exact hg
    have hF' : ∀ f ∈ F, Audit.A3422s16.PreservesAll (fun n a => if h : n = r then h ▸ a ∈ R else True) f := by
      intro f hf n a ha
      by_cases hn : n = r
      · subst hn
        simp at ha ⊢
        have hres := hF f hf (fun _ => a) (fun _ => ha)
        exact hres
      · simp [hn]
    have hgpres := h1 D (fun n a => if h : n = r then h ▸ a ∈ R else True) F hF' g hg'
    have hfinal := hgpres r (mat 0) (by simpa using hmat 0)
    have hmem : g ∘ mat 0 ∈ R := by simpa using hfinal
    exact hmem

end Sub.S3422s16
