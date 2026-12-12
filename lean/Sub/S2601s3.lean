import Mathlib
import Audit.A2601
import Audit.A2601s3

set_option autoImplicit false

namespace Sub.S2601s3

theorem solution : Audit.A2601.claim_3 ↔ Audit.A2601s3.claim_1 := by
  constructor
  · intro h B hB b hb x hx
    have hb' : 0 < b ∧ (Nat.totient b : ℝ) ≤ B := hb
    obtain ⟨hbpos, hbtot⟩ := hb'
    obtain ⟨k, hk1, hkb, rfl⟩ := hx
    have hmem := h B b hbtot k hk1 hkb
    have hmem2 : ∃ bb aa : ℕ, bb ∈ Audit.A2601.psiSet B ∧ 1 ≤ aa ∧ aa ≤ bb ∧
        Nat.Coprime aa bb ∧ (k : ℚ) / (b : ℚ) = (aa : ℚ) / (bb : ℚ) := hmem
    obtain ⟨b2, a2, hb2, ha1, hab, hcop, hq⟩ := hmem2
    show ∃ aa bb : ℕ, bb ∈ Audit.A2601s3.PsiB B ∧ 1 ≤ aa ∧ aa ≤ bb ∧
      Nat.gcd aa bb = 1 ∧ (k : ℚ) / (b : ℚ) = (aa : ℚ) / (bb : ℚ)
    refine ⟨a2, b2, ?_, ha1, hab, hcop, hq⟩
    show 0 < b2 ∧ (Nat.totient b2 : ℝ) ≤ B
    exact ⟨by omega, hb2⟩
  · intro h B b hb k hk1 hkb
    have hbpos : 0 < b := by omega
    have hbtot : (Nat.totient b : ℝ) ≤ B := hb
    have htot : 0 < Nat.totient b := Nat.totient_pos.mpr hbpos
    have hBpos : 0 < B := by
      have h1 : (0 : ℝ) < (Nat.totient b : ℝ) := by exact_mod_cast htot
      linarith
    have hbPsi : b ∈ Audit.A2601s3.PsiB B := ⟨hbpos, hbtot⟩
    have hxmem : (k : ℚ) / (b : ℚ) ∈
        {x : ℚ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ b ∧ x = (j : ℚ) / (b : ℚ)} :=
      ⟨k, hk1, hkb, rfl⟩
    have hmem := h B hBpos b hbPsi hxmem
    have hmem2 : ∃ aa bb : ℕ, bb ∈ Audit.A2601s3.PsiB B ∧ 1 ≤ aa ∧ aa ≤ bb ∧
        Nat.gcd aa bb = 1 ∧ (k : ℚ) / (b : ℚ) = (aa : ℚ) / (bb : ℚ) := hmem
    obtain ⟨a2, b2, hb2, ha1, hab, hgcd, hq⟩ := hmem2
    have hb2' : 0 < b2 ∧ (Nat.totient b2 : ℝ) ≤ B := hb2
    obtain ⟨hb2pos, hb2tot⟩ := hb2'
    show ∃ bb aa : ℕ, bb ∈ Audit.A2601.psiSet B ∧ 1 ≤ aa ∧ aa ≤ bb ∧
      Nat.Coprime aa bb ∧ (k : ℚ) / (b : ℚ) = (aa : ℚ) / (bb : ℚ)
    exact ⟨b2, a2, hb2tot, ha1, hab, hgcd, hq⟩

end Sub.S2601s3
