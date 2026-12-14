import Mathlib
import Audit.A2892
import Audit.A2892s77

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s77

theorem solution : Audit.A2892.claim_77 ↔ Audit.A2892s77.claim_1 := by
  have hA : ¬ Audit.A2892.claim_77 := by
    intro h
    let t : Audit.A2892.MxT := ⟨2, 0, 1, 1, 0⟩
    have hor : t ∈ Audit.A2892.mxOrd 2 1 (-8) := by
      change 0 < t.f ∧ 0 < t.l ∧ Audit.A2892.mxDisc t = -8 ∧
        (2 : ℤ) ∣ t.f ∧ (2 : ℤ) ∣ t.y ∧
        IsCoprime t.x t.y ∧ Audit.A2892.mxVal t = 2
      norm_num [t, Audit.A2892.mxDisc, Audit.A2892.mxVal]
    have hm : t ∈ Audit.A2892.mxMarked 2 1 1 (-8) := by
      exact (h 2 1 (-8) (by norm_num) (by norm_num) (by norm_num)).symm ▸ hor
    change 0 < t.f ∧ 0 < t.l ∧ Audit.A2892.mxDisc t = -8 ∧
      (2 : ℤ) ∣ t.f ∧ (2 : ℤ) ∣ t.y ∧
      IsCoprime t.x t.y ∧ (1 : ℤ) ∣ t.l - t.f / 2 ∧
      1 * Audit.A2892.mxVal t = 1 at hm
    norm_num [t, Audit.A2892.mxDisc, Audit.A2892.mxVal] at hm
  have hB : ¬ Audit.A2892s77.claim_1 := by
    intro h
    let q : ℚ × ℚ × ℚ × ℤ × ℤ :=
      (((2 : ℤ) : ℚ), 0, 1, 1, 0)
    have hqn : q ∈ Audit.A2892s77.QnSet 2 1 (-8) := by
      refine ⟨1, 0, 1, 1, 0, rfl, ?_⟩
      norm_num [Int.gcd]
    have hqh : q ∈ Audit.A2892s77.QnhSet 2 1 1 (-8) := by
      exact (h 2 1 (-8) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Int.gcd]) (by norm_num [Int.gcd])).symm ▸ hqn
    rcases hqh with
      ⟨α, β, γ, r, s, hshape, _, _, _, _, _, hval⟩
    change (((2 : ℤ) : ℚ), 0, 1, 1, 0) =
      (((2 * α : ℤ) : ℚ), (β : ℚ), (γ : ℚ) / (1 : ℚ), r, s) at hshape
    have haq : (2 : ℚ) = ((2 * α : ℤ) : ℚ) :=
      congrArg (fun z : ℚ × ℚ × ℚ × ℤ × ℤ => z.1) hshape
    have hbq : (0 : ℚ) = (β : ℚ) :=
      congrArg (fun z : ℚ × ℚ × ℚ × ℤ × ℤ => z.2.1) hshape
    have hcq : (1 : ℚ) = (γ : ℚ) / (1 : ℚ) :=
      congrArg (fun z : ℚ × ℚ × ℚ × ℤ × ℤ => z.2.2.1) hshape
    have hrq : (1 : ℤ) = r :=
      congrArg (fun z : ℚ × ℚ × ℚ × ℤ × ℤ => z.2.2.2.1) hshape
    have hsq : (0 : ℤ) = s :=
      congrArg (fun z : ℚ × ℚ × ℚ × ℤ × ℤ => z.2.2.2.2) hshape
    have ha : (2 : ℤ) = 2 * α := by
      exact_mod_cast haq
    have hb : (0 : ℤ) = β := by
      exact_mod_cast hbq
    have hc : (1 : ℤ) = γ := by
      norm_num at hcq
      exact_mod_cast hcq
    have hr : (1 : ℤ) = r := hrq
    have hs : (0 : ℤ) = s := hsq
    have ha' : α = 1 := by omega
    have hb' : β = 0 := by omega
    have hc' : γ = 1 := by omega
    have hr' : r = 1 := by omega
    have hs' : s = 0 := by omega
    subst α
    subst β
    subst γ
    subst r
    subst s
    norm_num at hval
  exact ⟨fun h => (hA h).elim, fun h => (hB h).elim⟩

end Sub.S2892s77
