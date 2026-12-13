import Mathlib
import Audit.A2708
import Audit.A2708s18

set_option autoImplicit false

namespace Sub.S2708s18

theorem solution : Audit.A2708.claim_18 ↔ Audit.A2708s18.claim_1 := by
  have h1 : Audit.A2708s18.claim_1 := by
    intro m k B
    rfl
  have h18 : Audit.A2708.claim_18 := by
    intro n G k B hB
    unfold Audit.A2708.Nbinof Audit.A2708.Ngeof
    have hle : k ≤ B * k := by
      have hmul : 1 * k ≤ B * k := Nat.mul_le_mul hB (le_refl k)
      simpa using hmul
    have hsub : Finset.univ.filter (fun v => B * k ≤ Audit.A2708.compSize G v) ⊆ Finset.univ.filter (fun v => k ≤ Audit.A2708.compSize G v) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact le_trans hle hv
    have hsdiff : Finset.univ.filter (fun v => k ≤ Audit.A2708.compSize G v) \ Finset.univ.filter (fun v => B * k ≤ Audit.A2708.compSize G v) = Finset.univ.filter (fun v => k ≤ Audit.A2708.compSize G v ∧ Audit.A2708.compSize G v < B * k) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨h.1, Nat.lt_of_not_ge h.2⟩
      · intro h
        exact ⟨h.1, not_le.mpr h.2⟩
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
  exact ⟨fun _ => h1, fun _ => h18⟩

end Sub.S2708s18
