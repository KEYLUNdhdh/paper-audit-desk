import Mathlib
import Audit.A3304
import Audit.A3304s1

set_option autoImplicit false

namespace Sub.S3304s1

theorem solution : Audit.A3304.claim_1 ↔ Audit.A3304s1.claim_1 := by
  constructor
  · intro h α _ _
    haveI : DecidableEq α := Classical.decEq α
    obtain ⟨φ, hinj, hsub⟩ := h α
    classical
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    refine ⟨fun x => (φ x).map e.toEmbedding, ?_, ?_⟩
    · intro x y hxy
      apply hinj
      have h1 : (φ x).map e.toEmbedding = (φ y).map e.toEmbedding := hxy
      have h2 := congrArg (Finset.map e.symm.toEmbedding) h1
      simpa [Finset.map_map] using h2
    · intro x y
      have hxy := hsub x y
      constructor
      · intro hle
        have hsub' : φ x ⊆ φ y := hxy.mpr hle
        intro a ha
        rw [Finset.mem_map] at ha ⊢
        obtain ⟨b, hb, rfl⟩ := ha
        exact ⟨b, hsub' hb, rfl⟩
      · intro hsub'
        apply hxy.mp
        intro a ha
        have hae : e a ∈ (φ x).map e.toEmbedding := by
          rw [Finset.mem_map]
          exact ⟨a, ha, rfl⟩
        have := hsub' hae
        rw [Finset.mem_map] at this
        obtain ⟨b, hb, hb_eq⟩ := this
        have : b = a := e.injective hb_eq
        subst this
        exact hb
  · intro h P _ _ _
    obtain ⟨ψ, hinj, hsub⟩ := h P
    classical
    let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    refine ⟨fun x => (ψ x).map e.symm.toEmbedding, ?_, ?_⟩
    · intro x y hxy
      apply hinj
      have h1 : (ψ x).map e.symm.toEmbedding = (ψ y).map e.symm.toEmbedding := hxy
      have h2 := congrArg (Finset.map e.toEmbedding) h1
      simpa [Finset.map_map] using h2
    · intro x y
      have hxy := hsub x y
      constructor
      · intro hsub'
        apply hxy.mpr
        intro a ha
        have hae : e.symm a ∈ (ψ x).map e.symm.toEmbedding := by
          rw [Finset.mem_map]
          exact ⟨a, ha, rfl⟩
        have := hsub' hae
        rw [Finset.mem_map] at this
        obtain ⟨b, hb, hb_eq⟩ := this
        have : b = a := e.symm.injective hb_eq
        subst this
        exact hb
      · intro hle
        have hsub' : ψ x ⊆ ψ y := hxy.mp hle
        intro a ha
        rw [Finset.mem_map] at ha ⊢
        obtain ⟨b, hb, rfl⟩ := ha
        exact ⟨b, hsub' hb, rfl⟩

end Sub.S3304s1
