import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s17

noncomputable def Lfun (δ : ℝ) : ℝ :=
  2 + ((Nat.ceil (Real.log (δ⁻¹)) : ℕ) : ℝ)
noncomputable def IndFun {G : Type*} [DecidableEq G] (S : Finset G) (x : G) : ℝ :=
  if x ∈ S then (1 : ℝ) else 0
noncomputable def ConvFun {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, f y * g (x - y)
noncomputable def InnerFun {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (A1 A2 A3 : Finset G) : ℝ :=
  ∑ x : G, ConvFun (IndFun A1) (IndFun A2) x * IndFun A3 x
noncomputable def BohrSpaceFun {G H : Type*} [Fintype G] [AddCommGroup G] (ev : H → G → ℂ) (Γ : Finset H) : Finset G :=
  Finset.univ.filter (fun x => ∀ γ ∈ Γ, ev γ x = 1)
noncomputable def claim_1 : Prop :=
  ∀ {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [AddCommGroup G] [AddCommGroup H]
    (ev : H → G → ℂ) (ΓB : Finset H) (A1 A2 A3 : Finset G) (α1 α2 α3 α : ℝ),
    A1 ⊆ BohrSpaceFun ev ΓB → A2 ⊆ BohrSpaceFun ev ΓB → A3 ⊆ BohrSpaceFun ev ΓB →
    α1 = ((A1.card : ℝ)) / (((BohrSpaceFun ev ΓB).card : ℝ)) →
    α2 = ((A2.card : ℝ)) / (((BohrSpaceFun ev ΓB).card : ℝ)) →
    α3 = ((A3.card : ℝ)) / (((BohrSpaceFun ev ΓB).card : ℝ)) →
    α = min α1 (min α2 α3) →
    (∃ C : ℝ, 0 < C ∧ InnerFun A1 A2 A3 ≥ C * α1 * α2 * α3 * (((BohrSpaceFun ev ΓB).card : ℝ)) ^ 2) ∨
    ∃ Γp : Finset H, BohrSpaceFun ev Γp ⊆ BohrSpaceFun ev ΓB ∧
      ∃ C : ℝ, 0 < C ∧ ((Γp.card : ℝ)) ≤ ((ΓB.card : ℝ)) + C * Lfun α * α⁻¹ ∧
      ∃ C2 : ℝ, 0 < C2 ∧ ∃ x : G,
        ((((A2.image (fun y => y - x)) ∩ BohrSpaceFun ev Γp).card : ℝ) ≥ (1 + C2) * α2 * (((BohrSpaceFun ev Γp).card : ℝ))) ∨
        ((((A3.image (fun y => y - x)) ∩ BohrSpaceFun ev Γp).card : ℝ) ≥ (1 + C2) * α3 * (((BohrSpaceFun ev Γp).card : ℝ)))

end Audit.A3491s17
