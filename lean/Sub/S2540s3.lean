import Mathlib
import Audit.A2540
import Audit.A2540s3

set_option autoImplicit false

namespace Sub.S2540s3

theorem solution : Audit.A2540.claim_3 ↔ Audit.A2540s3.claim_1 := by
  constructor
  · intro h δ k hδ hk
    obtain ⟨N1, hN1⟩ := h δ hδ k hk
    have hex : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Audit.A2540s3.HoldsAt δ k N := by
      refine ⟨N1, fun N hN hprime A hA => ?_⟩
      obtain ⟨a, d, hd, _hinj, hmem⟩ := hN1 ⟨N, hprime⟩ hN A hA
      refine ⟨a, d, hd, fun i hi => ?_⟩
      exact hmem ⟨i, hi⟩
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm hAll => ?_⟩
    have hle := Nat.find_min' hex hAll
    omega
  · intro h δ hδ k hk
    obtain ⟨N0, hMain, _hmin⟩ := h δ k hδ hk
    refine ⟨max N0 k, fun N hN A hA => ?_⟩
    have hN0 : N0 ≤ N.val := (le_max_left N0 k).trans hN
    have hkN : k ≤ N.val := (le_max_right N0 k).trans hN
    obtain ⟨a, r, hr, hmem⟩ := hMain N.val hN0 N.property A hA
    refine ⟨a, r, hr, fun i j hij => ?_, fun i => hmem i.val i.isLt⟩
    have h1 : (i.val : Audit.A2540.gtMod N) * r = (j.val : Audit.A2540.gtMod N) * r :=
      add_left_cancel hij
    have h2 : (i.val : Audit.A2540.gtMod N) = (j.val : Audit.A2540.gtMod N) :=
      mul_right_cancel₀ hr h1
    have hv := congrArg ZMod.val h2
    have hi : i.val < N.val := lt_of_lt_of_le i.isLt hkN
    have hj : j.val < N.val := lt_of_lt_of_le j.isLt hkN
    simp only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
    exact Fin.ext hv

end Sub.S2540s3
