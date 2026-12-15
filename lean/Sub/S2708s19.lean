import Mathlib
import Audit.A2708
import Audit.A2708s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2708s19

theorem solution : Audit.A2708.claim_19 ↔ Audit.A2708s19.claim_1 := by
  constructor
  · intro hA
    intro P n k B m_k δ hL hM hℓ hk hB hδ hLnonneg hMnonneg hLlittle hMlittle
      hLbound hMbound
    constructor
    · rfl
    · unfold Audit.A2708s19.M
      have hx0 : 0 ≤ (P.Nge k m_k : ℝ) := Nat.cast_nonneg _
      have hy0 : 0 ≤ (P.Nge (B * k) m_k : ℝ) := Nat.cast_nonneg _
      have hxyR : (P.Nge (B * k) m_k : ℝ) ≤ (P.Nge k m_k : ℝ) := by
        nlinarith [hLbound, hMbound, hx0, hy0]
      have hxy : P.Nge (B * k) m_k ≤ P.Nge k m_k := by
        exact_mod_cast hxyR
      have hcast :
          ((P.Nge k m_k - P.Nge (B * k) m_k : Nat) : ℝ) =
            (P.Nge k m_k : ℝ) - (P.Nge (B * k) m_k : ℝ) := by
        rw [Nat.cast_sub hxy]
      rw [hcast]
      nlinarith [hLbound, hMbound, hx0, hy0]
  · intro hB
    intro n G k B hkB δ nn hLbound hMbound
    unfold Audit.A2708.Nbinof
    have hx0 : 0 ≤ (Audit.A2708.Ngeof G k : ℝ) := Nat.cast_nonneg _
    have hy0 : 0 ≤ (Audit.A2708.Ngeof G (B * k) : ℝ) := Nat.cast_nonneg _
    have hxyR :
        (Audit.A2708.Ngeof G (B * k) : ℝ) ≤
          (Audit.A2708.Ngeof G k : ℝ) := by
      nlinarith [hLbound, hMbound, hx0, hy0]
    have hxy :
        Audit.A2708.Ngeof G (B * k) ≤ Audit.A2708.Ngeof G k := by
      exact_mod_cast hxyR
    have hcast :
        ((Audit.A2708.Ngeof G k - Audit.A2708.Ngeof G (B * k) : Nat) : ℝ) =
          (Audit.A2708.Ngeof G k : ℝ) -
            (Audit.A2708.Ngeof G (B * k) : ℝ) := by
      rw [Nat.cast_sub hxy]
    rw [hcast]
    nlinarith [hLbound, hMbound, hx0, hy0]

end Sub.S2708s19
