import Audit.A4011
import Audit.A4011s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4054

open Audit.A4011 Audit.A4011s17
open scoped Classical Topology
open Filter Finset

theorem solution : Audit.A4011.claim_17 ↔ Audit.A4011s17.claim_1 := by
  constructor
  · rintro ⟨e,he,h⟩
    have hlim := (tendsto_const_nhds (x := (1:ℝ))).add he
    rw [add_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 1 + e n / n = Real.log (Nat.lcmUpto n) / n
    rw [h,Real.log_exp,add_div,div_self (by exact_mod_cast hn.ne')]
  · intro h
    refine ⟨fun n => Real.log (Nat.lcmUpto n) - n,?_,?_⟩
    · have hl := h.sub (tendsto_const_nhds (x := (1:ℝ)))
      rw [sub_self] at hl
      refine hl.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change Real.log (Nat.lcmUpto n) / n - 1 = (Real.log (Nat.lcmUpto n) - n) / n
      rw [sub_div,div_self (by exact_mod_cast hn.ne')]
    · intro n
      rw [add_comm,sub_add_cancel,Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n)]

end Sub.S4054
