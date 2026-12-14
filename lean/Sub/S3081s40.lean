import Mathlib
import Audit.A3081
import Audit.A3081s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s40

theorem solution : Audit.A3081.claim_40 ↔ Audit.A3081s40.claim_1 := by
  have h40 : ¬ Audit.A3081.claim_40 := by
    intro h
    have hspec := h 5 2 (by norm_num) (by norm_num) 1 (by decide) {2, 3} (by decide) (by decide) 4 (by decide) 2 (by decide) (by norm_num) (by decide)
    have hne : Audit.A3081.moveF 4 2 (Audit.A3081.hilton 5 2 1 {2, 3}) ≠ Audit.A3081.hilton 5 2 (Equiv.swap 4 2 1) (Audit.A3081.swapS 4 2 {2, 3}) := by decide
    exact hne hspec
  have h1 : ¬ Audit.A3081s40.claim_1 := by
    intro h
    have hswap : ∀ A : Finset ℕ, A ∈ ({{1}} : Finset (Finset ℕ)) ↔ Audit.A3081s40.swapSet 1 2 A ∈ ({{1}} : Finset (Finset ℕ)) ∨ A ∈ ({{1}} : Finset (Finset ℕ)) := by
      intro A
      have h2 : (2 : ℕ) ∈ Audit.A3081s40.swapSet 1 2 A := by
        simp [Audit.A3081s40.swapSet]
      constructor
      · intro hA
        exact Or.inr hA
      · intro hA
        rcases hA with hA | hA
        · exfalso
          have hEq : Audit.A3081s40.swapSet 1 2 A = {1} := Finset.mem_singleton.mp hA
          rw [hEq] at h2
          simp at h2
        · exact hA
    have hspec := h 2 0 {1} {2} 0 1 2 {{1}} {{1}} {{1}} {{1}} (by decide) (by decide) (by intro x hx; rcases hx with hx | hx <;> simp_all) (by decide) hswap (by decide) hswap
    obtain ⟨_, _, hcross, _, _, _, _, _, _, _⟩ := hspec
    have hEq := hcross ⟨by decide, by decide⟩
    have hne : ¬ ({{1}} : Finset (Finset ℕ)) = Audit.A3081s40.kFamFor 2 (insert 2 (({1} : Finset ℕ).erase 1)) := by decide
    exact hne hEq
  exact ⟨fun hh => (h40 hh).elim, fun hh => (h1 hh).elim⟩

end Sub.S3081s40
