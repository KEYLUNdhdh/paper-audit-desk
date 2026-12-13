import Mathlib

set_option autoImplicit false

namespace Audit.A2948s9

inductive PolySub {G : Type} [Group G] : Subgroup G → Prop where
  | bot : PolySub ⊥
  | step {H K : Subgroup G} (h : PolySub H) (hle : H ≤ K)
      (hnorm : ∀ x : G, x ∈ K → ∀ y : G, y ∈ H → x * y * x⁻¹ ∈ H)
      (hcyc : ∃ x : G, x ∈ K ∧ ∀ y : G, y ∈ K →
        ∃ (n : ℤ) (hh : G), hh ∈ H ∧ y = hh * x ^ n) : PolySub K

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] (I J : ℕ),
    (∃ G' : Subgroup G, G'.index ≤ I ∧
      ∃ N : Subgroup G', N.Normal ∧ PolySub N ∧ N.index ≤ J) →
    ∃ N : Subgroup G, N.Normal ∧ PolySub N ∧ N.index ≤ (I * J).factorial

end Audit.A2948s9
