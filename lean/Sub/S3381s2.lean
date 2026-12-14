import Mathlib
import Audit.A3381
import Audit.A3381s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3381s2

theorem solution : Audit.A3381.claim_2 ↔ Audit.A3381s2.claim_1 := by
  apply iff_of_false
  · intro hclaim
    set I : Finset (Fin 3) → Prop := fun S => (0 : Fin 3) ∉ S with hI
    set π : Fin 3 → ℕ := fun x => x.val with hπ
    have hcases : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by
      intro x hx
      have hv0 : x.val ≠ 0 := by
        intro hv
        apply hx
        apply Fin.ext
        simp [hv]
      have hv : x.val = 1 ∨ x.val = 2 := by
        have hlt := x.isLt
        omega
      rcases hv with hv | hv
      · left
        apply Fin.ext
        simp [hv]
      · right
        apply Fin.ext
        simp [hv]
    have hmat : Audit.A3381.IsMatroidIndep I := by
      refine ⟨?_, ?_, ?_⟩
      · simp [hI]
      · intro S T hT hsub
        rw [hI] at hT ⊢
        intro h0S
        exact hT (hsub h0S)
      · intro S T hS hT hcard
        rw [hI] at hS hT
        have hss : ¬ T ⊆ S := by
          intro hsub
          have hle := Finset.card_le_card hsub
          omega
        have hex : ∃ x ∈ T, x ∉ S := by
          by_contra hcon
          push_neg at hcon
          exact hss hcon
        obtain ⟨x, hxT, hxS⟩ := hex
        refine ⟨x, hxT, hxS, ?_⟩
        rw [hI]
        intro hmem
        rw [Finset.mem_insert] at hmem
        rcases hmem with h | h
        · rw [← h] at hxT
          exact hT hxT
        · exact hS h
    set v : Fin 3 → (Fin 2 → ℚ) := fun x => if x = 0 then 0 else if x = 1 then Pi.single 0 1 else Pi.single 1 1 with hv
    have hrep : Audit.A3381.RepCharZero I := by
      refine ⟨ℚ, inferInstance, inferInstance, 2, v, ?_⟩
      intro S
      rw [hI]
      constructor
      · intro hS
        set φ : S → Fin 2 := fun x => if x.1 = 1 then 0 else 1 with hφ
        have hcasesS : ∀ x : Fin 3, x ∈ S → x = 1 ∨ x = 2 := by
          intro x hx
          apply hcases
          intro hx0
          rw [hx0] at hx
          exact hS hx
        have hinj : Function.Injective φ := by
          intro a b hab
          have ha := hcasesS a.1 a.2
          have hb := hcasesS b.1 b.2
          apply Subtype.ext
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · rw [ha, hb]
          · simp [hφ, ha, hb] at hab
          · simp [hφ, ha, hb] at hab
          · rw [ha, hb]
        have hfam : (fun x : S => v x.1) = (fun x => Pi.basisFun ℚ (Fin 2) (φ x)) := by
          funext x
          have hx := hcasesS x.1 x.2
          rcases hx with hx | hx <;> simp [hv, hφ, hx]
        rw [hfam]
        exact (Pi.basisFun ℚ (Fin 2)).linearIndependent.comp φ hinj
      · intro hLI hmem
        have hne := hLI.ne_zero ⟨0, hmem⟩
        simp [hv] at hne
    have hrank : 1 < Audit.A3381.rankOf I := by
      simp only [Audit.A3381.rankOf]
      refine lt_of_lt_of_le (show (1 : ℕ) < ({1, 2} : Finset (Fin 3)).card by simp) ?_
      apply Finset.le_sup
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [hI]
      simp
    have hcirc : Audit.A3381.IsCircuit I ({0} : Finset (Fin 3)) := by
      constructor
      · rw [hI]
        simp
      · intro S hsub hne
        rw [hI]
        intro h0S
        apply hne
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h0S)
    have hbroken : Audit.A3381.brokenCirc π ({0} : Finset (Fin 3)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [Audit.A3381.brokenCirc, Finset.mem_filter] at hx
      obtain ⟨hx0, y, hy, hlt⟩ := hx
      have hx0' : x = 0 := Finset.mem_singleton.mp hx0
      have hy0' : y = 0 := Finset.mem_singleton.mp hy
      rw [hx0', hy0'] at hlt
      exact lt_irrefl _ hlt
    have hno : ∀ S : Finset (Fin 3), ¬ Audit.A3381.BCFace I π S := by
      intro S hface
      have hcon := hface {0} hcirc
      rw [hbroken] at hcon
      exact hcon (Finset.empty_subset S)
    have hfBC : ∀ i : ℕ, Audit.A3381.fBC I π i = 0 := by
      intro i
      classical
      simp only [Audit.A3381.fBC]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _
      intro hface
      exact hno S hface.1
    have hinjπ : Function.Injective π := by
      intro a b hab
      simp only [hπ] at hab
      exact Fin.ext hab
    have hres := hclaim 3 I π hinjπ hmat hrep
    have hlt := hres.2.1 1 (by norm_num) hrank
    simp only [hfBC] at hlt
    simp at hlt
  · intro hclaim
    have hres := hclaim ({ groundType := PUnit, matroidType := PUnit, representableCharZero := True, dim := 1, fMatroidComplex := fun _ => 0, fBrokenCircuitComplex := fun _ => 0 } : Audit.A3381s2.MatroidCharZeroData) trivial
    have hlt := hres.1.2.1 1 (by norm_num) (by norm_num)
    simp at hlt

end Sub.S3381s2
