import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s19

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G]
    (AutΔ AutExpanded : Subgroup G)
    (FixesConstants : Subgroup G → Prop),
    FixesConstants AutExpanded → AutExpanded ≤ AutΔ ∧ IsOpen (AutExpanded : Set G)

end Audit.A3422s19
