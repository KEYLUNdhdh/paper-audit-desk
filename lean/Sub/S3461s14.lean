import Mathlib
import Audit.A3461
import Audit.A3461s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3461s14

theorem solution : Audit.A3461.claim_14 ↔ Audit.A3461s14.claim_1 := by
  constructor
  · intro _h14
    intro V _inst1 _inst2 G _hconn _hcard _hbip X Y hcover hdisj hcross
    have hvert : ∀ a : V × Bool, Audit.A3461s14.prismAdj G a (a.1, !a.2) := by
      intro a
      obtain ⟨v, b⟩ := a
      cases b <;> simp [Audit.A3461s14.prismAdj]
    have hflipX : ∀ a : V × Bool, a ∈ X → (a.1, !a.2) ∈ Y := by
      intro a ha
      rcases hcross a (a.1, !a.2) (hvert a) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exfalso
        exact hdisj a ha h
    have hflipY : ∀ a : V × Bool, a ∈ Y → (a.1, !a.2) ∈ X := by
      intro a ha
      rcases hcross a (a.1, !a.2) (hvert a) with ⟨h, _⟩ | ⟨_, h⟩
      · exfalso
        exact hdisj a h ha
      · exact h
    have hprism : ∀ w a : V × Bool, Audit.A3461s14.prismAdj G (w.1, !w.2) a ↔ Audit.A3461s14.prismAdj G w (a.1, !a.2) := by
      intro w a
      obtain ⟨wv, wb⟩ := w
      obtain ⟨av, ab⟩ := a
      cases wb <;> cases ab <;> simp [Audit.A3461s14.prismAdj]
    let f : {a // a ∈ X} ≃ {a // a ∈ Y} :=
      { toFun := fun a => ⟨(a.1.1, !a.1.2), hflipX a.1 a.2⟩
        invFun := fun a => ⟨(a.1.1, !a.1.2), hflipY a.1 a.2⟩
        left_inv := by intro a; apply Subtype.ext; simp
        right_inv := by intro a; apply Subtype.ext; simp }
    have hf : ∀ a : {a // a ∈ X}, (f a).1 = (a.1.1, !a.1.2) := fun a => rfl
    have hfsymm : ∀ a : {a // a ∈ Y}, (f.symm a).1 = (a.1.1, !a.1.2) := fun a => rfl
    refine ⟨f, ?_⟩
    intro E
    constructor
    · rintro ⟨w, hwY, hw⟩
      refine ⟨(w.1, !w.2), hflipY w hwY, ?_⟩
      intro a
      have hmem : a ∈ E.image f ↔ f.symm a ∈ E := by
        constructor
        · intro ha
          rw [Finset.mem_image] at ha
          obtain ⟨e, heE, heq⟩ := ha
          have he : e = f.symm a := by
            rw [← heq]
            simp
          rw [he] at heE
          exact heE
        · intro ha
          rw [Finset.mem_image]
          exact ⟨f.symm a, ha, by simp⟩
      rw [hmem, hw, hfsymm a]
      exact (hprism w a.1).symm
    · rintro ⟨u, huX, hu⟩
      refine ⟨(u.1, !u.2), hflipX u huX, ?_⟩
      intro a
      have hmem : f a ∈ E.image f ↔ a ∈ E := by
        constructor
        · intro ha
          rw [Finset.mem_image] at ha
          obtain ⟨e, heE, heq⟩ := ha
          have he : e = a := f.injective heq
          rw [he] at heE
          exact heE
        · intro ha
          exact Finset.mem_image_of_mem f ha
      have h2 := hu (f a)
      rw [hf a] at h2
      exact (hmem.symm.trans h2).trans (hprism u a.1).symm
  · intro _h1
    intro n G c p _hsc _hn _hcol
    constructor
    · intro v
      cases p <;> cases hc : c v <;> simp [Audit.A3461.pickLayer, hc]
    · intro v w
      cases p <;> cases hv : c v <;> cases hw : c w <;> simp [Audit.A3461.pickLayer, Audit.A3461.Prism, hv, hw]

end Sub.S3461s14
