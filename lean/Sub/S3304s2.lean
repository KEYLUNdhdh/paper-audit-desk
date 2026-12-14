import Mathlib
import Audit.A3304
import Audit.A3304s2

set_option autoImplicit false

namespace Sub.S3304s2

theorem disjoint_iff_subset_sdiff {n : ℕ} {A Y : Finset (Fin n)} :
    Disjoint Y A ↔ Y ⊆ Finset.univ \ A := by
  rw [Finset.disjoint_left]
  constructor
  · intro h a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h ha⟩
  · intro h a ha haA
    exact (Finset.mem_sdiff.mp (h ha)).2 haA

theorem solution : Audit.A3304.claim_2 ↔ Audit.A3304s2.claim_1 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    constructor
    · intro n r Fam A X B hXA hXr hPiv F hFA
      obtain ⟨Y, hYA, hYr, hBf, hB⟩ := hPiv
      have hw : Audit.A3304.PivotWitness n r Fam A X B :=
        ⟨hXr, hXA, hBf, Y, hYr, disjoint_iff_subset_sdiff.mpr hYA, hB⟩
      have hres := h1 n r Fam A X B hw F hFA
      rwa [Finset.disjoint_iff_inter_eq_empty] at hres
    · intro n r Fam A Y B hYA hYr hAnti F hAF
      obtain ⟨X, hXA, hXr, hBf, hB⟩ := hAnti
      have hw : Audit.A3304.AntiPivotWitness n r Fam A Y B :=
        ⟨hYr, disjoint_iff_subset_sdiff.mpr hYA, hBf, X, hXr, hXA, hB⟩
      exact h2 n r Fam A Y B hw F hAF
  · intro h
    obtain ⟨h1, h2⟩ := h
    constructor
    · intro n r f A X B hw F hFA
      obtain ⟨hXr, hXA, hBf, Y, hYr, hYA, hB⟩ := hw
      have hp : Audit.A3304s2.PivotWitness f A X B r :=
        ⟨Y, disjoint_iff_subset_sdiff.mp hYA, hYr, hBf, hB⟩
      have hres := h1 n r f A X B hXA hXr hp F hFA
      rwa [← Finset.disjoint_iff_inter_eq_empty] at hres
    · intro n r f A Y B hw F hAF
      obtain ⟨hYr, hYA, hBf, X, hXr, hXA, hB⟩ := hw
      have hp : Audit.A3304s2.AntiPivotWitness f A Y B r := ⟨X, hXA, hXr, hBf, hB⟩
      exact h2 n r f A Y B (disjoint_iff_subset_sdiff.mp hYA) hYr hp F hAF

end Sub.S3304s2
