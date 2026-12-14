import Mathlib
import Audit.A3748
import Audit.A3748s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3748s25

theorem solution : Audit.A3748.claim_25 ↔ Audit.A3748s25.claim_1 := by
  have h25 : ¬ Audit.A3748.claim_25 := by
    intro h
    have hgp : Audit.A3748.graphGP (Fin.elim0 : Fin 0 → Fin 0 → ZMod 2) := by
      intro I J _
      have hI : I = ∅ := Finset.ext fun x => Fin.elim0 x
      have hJ : J = ∅ := Finset.ext fun x => Fin.elim0 x
      subst hI
      subst hJ
      exact ⟨fun a b _ => funext fun i => Fin.elim0 i.val,
        fun b => ⟨0, funext fun i => Fin.elim0 i.val⟩⟩
    have hel : Audit.A3748.eliminated (Fin.elim0 : Fin 0 → Fin 0 → ZMod 2) ∅ ∅ := by
      refine ⟨0, ?_, ?_⟩ <;> apply Finset.ext <;> intro x <;> exact Fin.elim0 x
    have hcon := h (ZMod 2) (Fin 0) 0 Fin.elim0 hgp ∅ ∅ hel ∅ (Finset.Subset.refl _)
    have hn : Audit.A3748.nbr (Fin.elim0 : Fin 0 → Fin 0 → ZMod 2) ∅ ∅ = ∅ :=
      Finset.ext fun x => Fin.elim0 x
    rw [hn] at hcon
    simp at hcon
  have h1 : ¬ Audit.A3748s25.claim_1 := by
    intro h
    have hsupp : ∀ j : Fin 0,
        Audit.A3748s25.suppFinset (Fin.elim0 j : Fin 0 → ℚ) = Fin.elim0 j :=
      fun j => Fin.elim0 j
    have hgp : Audit.A3748s25.inGeneralPosition (Fin.elim0 : Fin 0 → Fin 0 → ℚ)
        Fin.elim0 := by
      intro I J _
      have hI : I = ∅ := Finset.ext fun x => Fin.elim0 x
      have hJ : J = ∅ := Finset.ext fun x => Fin.elim0 x
      subst hI
      subst hJ
      rw [Fintype.linearIndependent_iff]
      intro g _ i
      exact Fin.elim0 i.val
    have hel : Audit.A3748s25.isEliminated (Fin.elim0 : Fin 0 → Fin 0 → ℚ)
        Fin.elim0 ∅ 0 ∅ := by
      refine ⟨fun j _ => Fin.elim0 j, ?_⟩
      apply Finset.ext
      intro x
      exact Fin.elim0 x
    have hcon := h ℚ 0 0 Fin.elim0 Fin.elim0 hsupp hgp ∅ 0 ∅ hel ∅ (Finset.Subset.refl _)
    have hg : Audit.A3748s25.gammaJ (Fin.elim0 : Fin 0 → Finset (Fin 0)) ∅ ∅ = ∅ :=
      Finset.ext fun x => Fin.elim0 x
    rw [hg] at hcon
    simp at hcon
  exact iff_of_false h25 h1

end Sub.S3748s25
